import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-!
Step Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction
Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2.R1 — a complete linear space on 12 points
with a 6-point line `b`, all other lines of at most 4 points and one of 4 points, and every
point of `b` lying on at most one 3-point line (`s ≤ 1`), admits a proper 12-colouring.

Proof by a 986-state class-restricted `E19C` catalog (`s = 1`, witness `[q]` with `|q| = 4`)
and 12-colouring certificate stored in a depth-6 split Braun tree and verified by the kernel.
-/

-- Credit: @aren209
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


open Finset

namespace E19Cert

structure Row where
  blocks : List Nat
  colBits : Nat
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

def colorOK (n : ℕ) (blocks : List ℕ) (groups : List (List ℕ)) : Bool :=
  let assigned (a : ℕ) := groups.any fun g => g.contains a
  decide (groups.length ≤ n) &&
    groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits blocks pair) || assigned pair)

theorem row_colored_groups {n : ℕ} (hn : 0 < n) (blocks : List ℕ) (groups : List (List ℕ))
    (hb : blocks.all (· < 2^n) = true) (hc : colorOK n blocks groups = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, E19Catalog.eligible (blocks.toFinset.image (E19Mask.decode n)) A →
      E19Catalog.eligible (blocks.toFinset.image (E19Mask.decode n)) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,hbl⟩,pairs⟩ := hc
  have bound : ∀ u ∈ blocks, u < 2^n := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : E19Catalog.eligible (blocks.toFinset.image (E19Mask.decode n)) A) :
      ∃ g ∈ groups, E19Mask.encode A ∈ g := by
    have casted : (groups.any fun g => g.contains (E19Mask.encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [E19Mask.encode_decode (bound u inList)]
        exact hbl u inList
      · obtain ⟨i,j,lt,eq⟩ := (E19Mask.pair_mask_iff A).mp hpair
        have fit : fits blocks (E19Mask.encode A) = true := by
          simp only [fits,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : E19Mask.decode n u ∈ blocks.toFinset.image (E19Mask.decode n) :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← E19Mask.count_encode, E19Mask.encode_inter, E19Mask.encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq] at checked
        simp only [Bool.or_eq_true,Bool.not_eq_true'] at checked
        exact checked.resolve_left (by rw [fit]; decide)
    obtain ⟨g,hg,hmem⟩ := List.any_eq_true.mp casted
    exact ⟨g,hg,List.contains_iff_mem.mp hmem⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : E19Catalog.eligible (blocks.toFinset.image (E19Mask.decode n)) A then
      ⟨groups.idxOf (Classical.choose (covered A h)),
        lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (Classical.choose_spec (covered A h)).1) size⟩
    else ⟨0,hn⟩
  refine ⟨c,?_⟩
  intro A B hA hB ne meet
  simp only [c,dif_pos hA,dif_pos hB]
  intro heq
  have idx : groups.idxOf (Classical.choose (covered A hA)) = groups.idxOf (Classical.choose (covered B hB)) :=
    congrArg Fin.val heq
  have specA := Classical.choose_spec (covered A hA)
  have specB := Classical.choose_spec (covered B hB)
  have same : Classical.choose (covered A hA) = Classical.choose (covered B hB) := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specA.1),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specB.1)]
    simp only [idx]
  have pair := clean _ specA.1 _ specA.2 _ (same ▸ specB.2)
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (E19Mask.encode_injective h)) ((E19Mask.inter_nonzero_iff A B).mpr meet)

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19Mask.clear (b &&& u) == 0)

theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19Mask.clear_zero_test]

def addColor (c m : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | mask :: rest =>
    if c == 0 then
      if (mask &&& m) == 0 then some ((mask ||| m) :: rest) else none
    else
      match addColor (c - 1) m rest with
      | none => none
      | some r => some (mask :: r)

def assignBlocks : List ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  | [], cur, masks => some (cur, masks)
  | b :: bs, cur, masks =>
    let c := cur % 16
    if c < masks.length then
      match addColor c b masks with
      | none => none
      | some masks' => assignBlocks bs (cur >>> 4) masks'
    else none

def checkPairsI (n j blkJ : ℕ) (i cur : ℕ) (masks : List ℕ) : Option (ℕ × List ℕ) :=
  if _h : i < j then
    if blkJ.testBit i then checkPairsI n j blkJ (i + 1) cur masks
    else
      let c := cur % 16
      if c < n then
        match addColor c ((1 <<< i) ||| (1 <<< j)) masks with
        | none => none
        | some masks' => checkPairsI n j blkJ (i + 1) (cur >>> 4) masks'
      else none
  else some (cur, masks)
termination_by j - i

def checkPairsJ (n j : ℕ) (blocks : List ℕ) (cur : ℕ) (masks : List ℕ) : Bool :=
  if _h : j < n then
    let blkJ := (blocks.filter (fun u => u.testBit j)).foldr (· ||| ·) 0
    match checkPairsI n j blkJ 0 cur masks with
    | none => false
    | some (cur', masks') => checkPairsJ n (j + 1) blocks cur' masks'
  else true
termination_by n - j

def quickColorFast (n : ℕ) (row : Row) : Bool :=
  match assignBlocks row.blocks row.colBits (List.replicate n 0) with
  | none => false
  | some (cur', masks) => checkPairsJ n 0 row.blocks cur' masks

private def CleanCovers (mask : ℕ) (g : List ℕ) : Prop :=
  (∀ a ∈ g, ∀ b ∈ g, a = b ∨ (a &&& b) = 0) ∧
    (∀ a ∈ g, ∀ x, a.testBit x = true → mask.testBit x = true)

private def addGrp (c m : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | g :: gs => if c == 0 then (m :: g) :: gs else g :: addGrp (c - 1) m gs

private theorem testBit_and_zero_of_sub {a m mask : ℕ} (hdisj : (mask &&& m) = 0)
    (hcov : ∀ x, a.testBit x = true → mask.testBit x = true) : (a &&& m) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro x
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases ha : a.testBit x = true
  · have hm : mask.testBit x = true := hcov x ha
    have h0 := congrArg (fun k => k.testBit x) hdisj
    simp only [Nat.testBit_and, Nat.zero_testBit, hm, Bool.true_and] at h0
    simp [ha, h0]
  · simp [ha]

private theorem addColor_inv : ∀ {c m : ℕ} {masks masks' : List ℕ} {gs : List (List ℕ)},
    List.Forall₂ CleanCovers masks gs → addColor c m masks = some masks' →
    masks'.length = masks.length ∧
      List.Forall₂ CleanCovers masks' (addGrp c m gs) ∧
      (∀ x, (∃ g ∈ gs, x ∈ g) → ∃ g ∈ addGrp c m gs, x ∈ g) ∧
      (∃ g ∈ addGrp c m gs, m ∈ g)
  | _, _, [], _, _, _, h => by simp [addColor] at h
  | 0, m, mask :: ms, masks', g :: gs, hrel, h => by
    simp only [addColor, beq_self_eq_true, ↓reduceIte] at h
    split at h
    · cases h
      rename_i hdisj
      have hdisj' : (mask &&& m) = 0 := beq_iff_eq.mp hdisj
      obtain ⟨hclean, hcov⟩ := (List.forall₂_cons.mp hrel).1
      have hrest := (List.forall₂_cons.mp hrel).2
      refine ⟨rfl, List.forall₂_cons.mpr ⟨⟨?_, ?_⟩, hrest⟩, ?_, ?_⟩
      · intro a ha b hb
        rcases List.mem_cons.mp ha with rfl | ha'
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact Or.inl rfl
          · right
            rw [Nat.and_comm]
            exact testBit_and_zero_of_sub hdisj' (hcov b hb')
        · rcases List.mem_cons.mp hb with rfl | hb'
          · right
            exact testBit_and_zero_of_sub hdisj' (hcov a ha')
          · exact hclean a ha' b hb'
      · intro a ha x hx
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inr hx
        · exact Or.inl (hcov a ha' x hx)
      · rintro y ⟨g', hg', hy⟩
        rcases List.mem_cons.mp hg' with heq | hg'
        · exact ⟨m :: g, List.mem_cons_self .., List.mem_cons_of_mem m (heq ▸ hy)⟩
        · exact ⟨g', List.mem_cons_of_mem _ hg', hy⟩
      · exact ⟨m :: g, List.mem_cons_self .., List.mem_cons_self ..⟩
    · contradiction
  | c + 1, m, mask :: ms, masks', g :: gs, hrel, h => by
    simp only [addColor, Nat.add_sub_cancel] at h
    cases hsub : addColor c m ms with
    | none => rw [hsub] at h; contradiction
    | some ms' =>
      rw [hsub] at h
      cases h
      obtain ⟨h1, h2⟩ := List.forall₂_cons.mp hrel
      obtain ⟨r0, r1, r2, r3⟩ := addColor_inv h2 hsub
      refine ⟨by simp [r0], List.forall₂_cons.mpr ⟨h1, r1⟩, ?_, ?_⟩
      · rintro y ⟨g', hg', hy⟩
        rcases List.mem_cons.mp hg' with heq | hg'
        · exact ⟨g, List.mem_cons_self .., heq ▸ hy⟩
        · obtain ⟨g'', hg'', hy''⟩ := r2 y ⟨g', hg', hy⟩
          exact ⟨g'', List.mem_cons_of_mem _ hg'', hy''⟩
      · obtain ⟨g'', hg'', hm⟩ := r3
        exact ⟨g'', List.mem_cons_of_mem _ hg'', hm⟩

private theorem forall₂_replicate_clean (n : ℕ) :
    List.Forall₂ CleanCovers (List.replicate n 0) (List.replicate n []) := by
  induction n with
  | zero => simp
  | succ n ih => exact List.forall₂_cons.mpr ⟨⟨by simp, by simp⟩, ih⟩

private theorem clean_of_forall₂ : ∀ {masks : List ℕ} {gs : List (List ℕ)},
    List.Forall₂ CleanCovers masks gs → ∀ g ∈ gs, ∀ a ∈ g, ∀ b ∈ g, a = b ∨ (a &&& b) = 0
  | _, _, .nil => by simp
  | _, _, .cons h1 h2 => fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h1.1
    · exact clean_of_forall₂ h2 g hg

private theorem assignBlocks_inv : ∀ (bs : List ℕ) (cur : ℕ) {masks masks' : List ℕ} {gs : List (List ℕ)},
    List.Forall₂ CleanCovers masks gs → assignBlocks bs cur masks = some (cur', masks') →
    masks'.length = masks.length ∧
      ∃ gs', List.Forall₂ CleanCovers masks' gs' ∧ (∀ a ∈ bs, ∃ g ∈ gs', a ∈ g) ∧
        (∀ x, (∃ g ∈ gs, x ∈ g) → ∃ g ∈ gs', x ∈ g)
  | [], _, masks, masks', gs, hrel, h => by
    simp only [assignBlocks, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact ⟨rfl, gs, hrel, by simp, fun _ hx => hx⟩
  | b :: bs, cur, masks, masks', gs, hrel, h => by
    simp only [assignBlocks] at h
    split at h
    · cases hsub : addColor (cur % 16) b masks with
      | none => rw [hsub] at h; contradiction
      | some ms1 =>
        rw [hsub] at h
        obtain ⟨hlen1, hrel1, hkeep1, hmem1⟩ := addColor_inv hrel hsub
        obtain ⟨hlen2, gs', hrel', hcov', hkeep'⟩ := assignBlocks_inv bs (cur >>> 4) hrel1 h
        refine ⟨hlen2.trans hlen1, gs', hrel', fun a ha => ?_, fun x hx => hkeep' x (hkeep1 x hx)⟩
        rcases List.mem_cons.mp ha with heq | ha'
        · exact heq ▸ hkeep' b hmem1
        · exact hcov' a ha'
    · contradiction

theorem foldr_or_testBit (L : List ℕ) (x : ℕ) :
    (L.foldr (· ||| ·) 0).testBit x = true ↔ ∃ u ∈ L, u.testBit x = true := by
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨u, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, h⟩
    · rintro ⟨v, rfl | hv, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨v, hv, h⟩

private theorem fits_pair_of_blkJ {blocks : List ℕ} {i j : ℕ} (hij : i < j)
    (hfit : fits blocks (2^i ||| 2^j) = true) :
    ((blocks.filter (fun u : ℕ => u.testBit j)).foldr (· ||| ·) 0).testBit i = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨u, hu, hui⟩ := (foldr_or_testBit _ i).mp h
  obtain ⟨hub, huj⟩ := List.mem_filter.mp hu
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at hfit
  have hc := hfit u hub
  have hsub : ({i, j} : Finset ℕ) ⊆ ((2^i ||| 2^j) &&& u).bitIndices.toFinset := by
    intro k hk
    rw [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow,
      Nat.testBit_two_pow]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · simp [hui]
    · have hkj : k = j := Finset.mem_singleton.mp hk
      subst hkj
      simp [huj]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega), List.toFinset_card_of_nodup (Nat.bitIndices_nodup)] at hcard
  change 2 ≤ E19Mask.count ((2^i ||| 2^j) &&& u) at hcard
  omega

private theorem checkPairsI_inv (n j blkJ : ℕ) : ∀ d i cur {masks masks' : List ℕ} {gs : List (List ℕ)},
    j - i ≤ d → List.Forall₂ CleanCovers masks gs →
    checkPairsI n j blkJ i cur masks = some (cur', masks') →
    masks'.length = masks.length ∧
      ∃ gs' : List (List ℕ), List.Forall₂ CleanCovers masks' gs' ∧
        (∀ x, (∃ g ∈ gs, x ∈ g) → ∃ g ∈ gs', x ∈ g) ∧
        (∀ i', i ≤ i' → i' < j → blkJ.testBit i' = false → ∃ g ∈ gs', ((1 <<< i') ||| (1 <<< j)) ∈ g)
  | 0, i, cur, masks, masks', gs, hd, hrel, h => by
    have hij : ¬(i < j) := by omega
    rw [checkPairsI, dif_neg hij] at h
    cases h
    exact ⟨rfl, gs, hrel, fun _ hx => hx, fun i' hi1 hi2 => by omega⟩
  | d + 1, i, cur, masks, masks', gs, hd, hrel, h => by
    rw [checkPairsI] at h
    by_cases hij : i < j
    · rw [dif_pos hij] at h
      by_cases hbit : blkJ.testBit i = true
      · rw [if_pos hbit] at h
        obtain ⟨hlen, gs', hrel', hkeep', hcov'⟩ := checkPairsI_inv n j blkJ d (i + 1) cur (by omega) hrel h
        refine ⟨hlen, gs', hrel', hkeep', fun i' hi1 hi2 hbi => ?_⟩
        rcases eq_or_lt_of_le hi1 with rfl | hlt
        · rw [hbi] at hbit; contradiction
        · exact hcov' i' hlt hi2 hbi
      · rw [if_neg hbit] at h
        dsimp only at h
        by_cases hcn : cur % 16 < n
        · rw [if_pos hcn] at h
          cases hsub : addColor (cur % 16) ((1 <<< i) ||| (1 <<< j)) masks with
          | none => rw [hsub] at h; contradiction
          | some ms1 =>
            rw [hsub] at h
            obtain ⟨hlen1, hrel1, hkeep1, hmem1⟩ := addColor_inv hrel hsub
            obtain ⟨hlen2, gs', hrel', hkeep', hcov'⟩ :=
              checkPairsI_inv n j blkJ d (i + 1) (cur >>> 4) (by omega) hrel1 h
            refine ⟨hlen2.trans hlen1, gs', hrel', fun x hx => hkeep' x (hkeep1 x hx), fun i' hi1 hi2 hbi => ?_⟩
            rcases eq_or_lt_of_le hi1 with rfl | hlt
            · exact hkeep' _ hmem1
            · exact hcov' i' hlt hi2 hbi
        · rw [if_neg hcn] at h; contradiction
    · rw [dif_neg hij] at h
      cases h
      exact ⟨rfl, gs, hrel, fun _ hx => hx, fun i' hi1 hi2 => by omega⟩

private theorem checkPairsJ_inv (n : ℕ) (blocks : List ℕ) : ∀ d j cur {masks : List ℕ} {gs : List (List ℕ)},
    n - j ≤ d → List.Forall₂ CleanCovers masks gs →
    checkPairsJ n j blocks cur masks = true →
    ∃ gs' : List (List ℕ), gs'.length = masks.length ∧
      (∀ g ∈ gs', ∀ a ∈ g, ∀ b ∈ g, a = b ∨ (a &&& b) = 0) ∧
      (∀ x, (∃ g ∈ gs, x ∈ g) → ∃ g ∈ gs', x ∈ g) ∧
      (∀ j', j ≤ j' → j' < n → ∀ i < j', fits blocks (2^i ||| 2^j') = true → ∃ g ∈ gs', (2^i ||| 2^j') ∈ g)
  | 0, j, cur, masks, gs, hd, hrel, _ => by
    have hj : ¬(j < n) := by omega
    exact ⟨gs, hrel.length_eq.symm, clean_of_forall₂ hrel, fun _ hx => hx, fun j' hj1 hj2 => by omega⟩
  | d + 1, j, cur, masks, gs, hd, hrel, h => by
    rw [checkPairsJ] at h
    by_cases hjn : j < n
    · rw [dif_pos hjn] at h
      dsimp only at h
      cases hsub : checkPairsI n j ((blocks.filter (fun u => u.testBit j)).foldr (· ||| ·) 0) 0 cur masks with
      | none => rw [hsub] at h; contradiction
      | some res =>
        rcases res with ⟨cur', masks'⟩
        rw [hsub] at h
        obtain ⟨hlen1, gs1, hrel1, hkeep1, hcovI⟩ := checkPairsI_inv n j _ j 0 cur (by omega) hrel hsub
        obtain ⟨gs', hlen2, hclean', hkeep', hcovJ⟩ := checkPairsJ_inv n blocks d (j + 1) cur' (by omega) hrel1 h
        refine ⟨gs', hlen2.trans hlen1, hclean', fun x hx => hkeep' x (hkeep1 x hx), fun j' hj1 hj2 i hij hfit => ?_⟩
        rcases eq_or_lt_of_le hj1 with rfl | hlt
        · have hb := fits_pair_of_blkJ hij hfit
          have hmem := hcovI i (Nat.zero_le _) hij hb
          simp only [Nat.shiftLeft_eq, one_mul] at hmem
          exact hkeep' _ hmem
        · exact hcovJ j' hlt hj2 i hij hfit
    · rw [dif_neg hjn] at h
      exact ⟨gs, hrel.length_eq.symm, clean_of_forall₂ hrel, fun _ hx => hx, fun j' hj1 hj2 => by omega⟩

theorem row_colored {n : ℕ} (hn : 0 < n) (row : Row) (hb : bounded n row = true)
    (hc : quickColorFast n row = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, E19Catalog.eligible (state n row) A →
      E19Catalog.eligible (state n row) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  unfold quickColorFast at hc
  cases ha : assignBlocks row.blocks row.colBits (List.replicate n 0) with
  | none => rw [ha] at hc; contradiction
  | some res =>
    rcases res with ⟨cur', masks⟩
    rw [ha] at hc
    obtain ⟨hlen1, gs1, hrel1, hcovB, _⟩ := assignBlocks_inv row.blocks row.colBits (forall₂_replicate_clean n) ha
    obtain ⟨gs', hlen2, hclean, hkeep, hcovP⟩ := checkPairsJ_inv n row.blocks n 0 cur' (by omega) hrel1 hc
    have hlen : gs'.length = n := by rw [hlen2, hlen1, List.length_replicate]
    refine row_colored_groups hn row.blocks gs' hb ?_
    simp only [colorOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
      List.contains_iff_mem, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨le_of_eq hlen, fun g hg a ha b hb' => ?_⟩, fun u hu => ?_⟩, fun j hj i hij => ?_⟩
    · rcases hclean g hg a ha b hb' with rfl | h0
      · exact Or.inl (beq_self_eq_true a)
      · exact Or.inr (beq_iff_eq.mpr h0)
    · exact hkeep u (hcovB u hu)
    · by_cases hf : fits row.blocks (2^i ||| 2^j) = true
      · exact Or.inr (hcovP j (Nat.zero_le _) hj i hij hf)
      · exact Or.inl (Bool.eq_false_iff.mpr hf)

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


def bits (L : List ℕ) : ℕ := L.foldr (fun m acc => acc ||| (1 <<< m)) 0

def permFull (n w : ℕ) : Bool :=
  E19Mask.permuteFast n (pos w) ((1 <<< n) - 1) == (1 <<< n) - 1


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



def isEq (k b : ℕ) : Bool :=
  let r := clearN (k - 1) b
  r != 0 && E19Mask.clear r == 0

theorem isEq_iff {k b : ℕ} (hk : 1 ≤ k) :
    isEq k b = true ↔ E19Mask.count b = k := by
  dsimp only [isEq]
  rw [Bool.and_eq_true, bne_iff_ne, ne_eq, ← E19Mask.count_zero_iff, count_clearN,
    E19Mask.clear_zero_test, decide_eq_true_eq, count_clearN]
  omega

def InTree (T : Tree) := {r : Row // ∃ k, T.get k = some r}

def addBitList (bit k : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | m :: ms, a :: accs => (if m.testBit k then a ||| bit else a) :: addBitList bit k ms accs

def mapPermsGo : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ × List ℕ
  | 0, _, seen, _, _, accs => (seen, accs)
  | r + 1, k, seen, curW, ms, accs =>
    let bit := 1 <<< (curW % 16)
    mapPermsGo r (k + 1) (seen ||| bit) (curW >>> 4) ms (addBitList bit k ms accs)

def entryQ (n : ℕ) (T : Tree) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match T.get t.2.1 with
  | none => false
  | some dst =>
    let ms := t.1 :: blocks
    let res := mapPermsGo n 0 0 t.2.2 ms (List.replicate ms.length 0)
    (res.1 == (1 <<< n) - 1) && res.2.all dst.blocks.contains && dst.blocks.all res.2.contains

private theorem addBitList_map (w k : ℕ) (ms : List ℕ) :
    addBitList (1 <<< pos w k) k ms (ms.map (E19Mask.permuteFast k (pos w))) =
      ms.map (E19Mask.permuteFast (k + 1) (pos w)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, addBitList, ih]
    rfl

private theorem mapPermsGo_spec (w : ℕ) : ∀ r k seen (ms : List ℕ),
    let res := mapPermsGo r k seen (w >>> (4 * k)) ms (ms.map (E19Mask.permuteFast k (pos w)))
    (∀ j, res.1.testBit j = true ↔ seen.testBit j = true ∨ ∃ i, k ≤ i ∧ i < k + r ∧ pos w i = j) ∧
      res.2 = ms.map (E19Mask.permuteFast (k + r) (pos w))
  | 0, k, seen, ms => by
    simp only [mapPermsGo, Nat.add_zero]
    refine ⟨fun j => ?_, trivial⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨i, hi1, hi2, _⟩)
      · exact h
      · omega
  | r + 1, k, seen, ms => by
    dsimp only [mapPermsGo]
    have hsh : (w >>> (4 * k)) >>> 4 = w >>> (4 * (k + 1)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← Nat.pow_add, show 4 * k + 4 = 4 * (k + 1) by omega]
    have hpos : (w >>> (4 * k)) % 16 = pos w k := rfl
    rw [hpos, hsh, addBitList_map]
    obtain ⟨hs, hm⟩ := mapPermsGo_spec w r (k + 1) (seen ||| (1 <<< pos w k)) ms
    refine ⟨fun j => ?_, ?_⟩
    · rw [hs j, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨i, hi1, hi2, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, le_refl k, by omega, h⟩
        · exact Or.inr ⟨i, by omega, by omega, he⟩
      · rintro (h | ⟨i, hi1, hi2, he⟩)
        · exact Or.inl (Or.inl h)
        · rcases eq_or_lt_of_le hi1 with rfl | hlt
          · exact Or.inl (Or.inr he)
          · exact Or.inr ⟨i, hlt, by omega, he⟩
    · rw [hm, show k + 1 + r = k + (r + 1) by omega]

theorem entry_sound {n : ℕ} {T : Tree} {blocks : List ℕ} {b j w : ℕ}
    (hb : ∀ u ∈ b :: blocks, u < 2^n) (h : entryQ n T blocks (b,j,w) = true) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n), state n d.val =
      ((b :: blocks).toFinset.image (E19Mask.decode n)).image (Finset.map e.toEmbedding) := by
  classical
  unfold entryQ at h
  split at h
  · contradiction
  · rename_i dst hd
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hseen, hfwd⟩, hbwd⟩ := h
    have hspec := mapPermsGo_spec w n 0 0 (b :: blocks)
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.zero_add] at hspec
    have hmap0 : (b :: blocks).map (E19Mask.permuteFast 0 (pos w)) = List.replicate (b :: blocks).length 0 := by
      clear hspec hseen hfwd hbwd hd
      induction (b :: blocks) with
      | nil => rfl
      | cons _ _ _ => simp [E19Mask.permuteFast, List.replicate]
    rw [hmap0] at hspec
    obtain ⟨hs, hm⟩ := hspec
    rw [hm] at hfwd hbwd
    have key (q : ℕ) : (∃ i < n, pos w i = q) ↔ q < n := by
      have hseq : (mapPermsGo n 0 0 w (b :: blocks) (List.replicate (b :: blocks).length 0)).1 = 2^n - 1 := by
        simpa [Nat.shiftLeft_eq] using beq_iff_eq.mp hseen
      have htb := hs q
      rw [hseq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Nat.zero_testBit, Bool.false_eq_true,
        false_or] at htb
      simp only [Nat.zero_le, true_and] at htb
      exact htb.symm
    have bound (i : Fin n) : pos w i.val < n := (key _).mp ⟨i, i.isLt, rfl⟩
    let f (i : Fin n) : Fin n := ⟨pos w i.val, bound i⟩
    have surj : Function.Surjective f := by
      intro q
      obtain ⟨i, hi, he⟩ := (key q.val).mpr q.isLt
      exact ⟨⟨i, hi⟩, Fin.ext he⟩
    let e : Fin n ≃ Fin n := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
    have hpos : ∀ i : Fin n, pos w i.val = (e i).val := fun _ => rfl
    have same (m : ℕ) : m ∈ dst.blocks ↔ m ∈ (b :: blocks).map (E19Mask.permuteFast n (pos w)) := by
      constructor
      · intro hm'
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hbwd m hm')
      · intro hm'
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hfwd m hm')
    refine ⟨⟨dst, j, hd⟩, e, ?_⟩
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
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((same m).mp (List.mem_toFinset.mp hm))
      exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu), (decoder u hu).symm⟩
    · intro hA
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hU
      have hu' := List.mem_toFinset.mp hu
      have member := (same _).mpr (List.mem_map_of_mem hu')
      exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr member, decoder u hu'⟩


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



def digitSum : ℕ → ℕ → ℕ
  | _, 0 => 0
  | w, k+1 => w % 16 + digitSum (w >>> 4) k

def fullW (n w : ℕ) : ℕ := w ||| ((n * (n-1) / 2 - digitSum w (n-1)) <<< (4*(n-1)))

def exts (n jb : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | k+1, y => (y % (1 <<< n), (y >>> n) % (1 <<< jb),
      fullW n ((y >>> (n+jb)) % (1 <<< (4*(n-1))))) :: exts n jb k (y >>> (5*n + jb - 4))

def unpack2 (n jb : ℕ) (blocks : List ℕ) (ne y : ℕ) : Row :=
  ⟨blocks, y >>> (ne*(5*n+jb-4)), exts n jb ne y⟩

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



def confForBit (blocks : List ℕ) (i : ℕ) : ℕ :=
  (blocks.filter (fun u => u.testBit i)).foldr (· ||| ·) 0

def confMasks (blocks : List ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => confForBit blocks i :: confMasks blocks i

def genFast (M : ℕ) : List ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, cur, sz => if 3 ≤ sz then [(cur, sz)] else []
  | c :: cs, i + 1, cur, sz =>
    genFast M cs i cur sz ++
      (if sz < M && (cur &&& c) == 0 then genFast M cs i (cur ||| (1 <<< i)) (sz + 1) else [])
  | _ :: _, 0, _, _ => []

def badSPre (n s : ℕ) (kMask : ℕ) (threes : List ℕ) : Bool :=
  decide (s < threes.length) && kMask != 0 &&
    (List.range n).any fun x => kMask.testBit x && decide (s < (threes.filter (fun a => a.testBit x)).length)

def candPred (n s : ℕ) (kMask threesKMask : ℕ) (threes0 : List ℕ)
    (skipRowBad baseBad useFast1 : Bool) (K f t r : ℕ) (blocks : List ℕ) (b sz : ℕ) : Bool :=
  if useFast1 then (if sz == 3 then (b &&& threesKMask) == 0 else true)
  else if skipRowBad then (if sz == 3 then !badSPre n s kMask (b :: threes0) else !baseBad)
  else okD n K s f t r (b :: blocks)

def candsD (n K M s f t r : ℕ) (blocks : List ℕ) : List ℕ :=
  let threes0 := blocks.filter (isEq 3)
  let ks := blocks.filter (isEq K)
  let kMask := ks.foldr (· ||| ·) 0
  let skipRowBad := decide (M < K) && decide (blocks.length < f) && decide (n ≤ t)
  let baseBad := if skipRowBad then badSPre n s kMask threes0 else false
  let useFast1 := skipRowBad && decide (s = 1) && !baseBad
  let threesKMask := if useFast1 then kMask &&& (threes0.foldr (· ||| ·) 0) else 0
  ((genFast M (confMasks blocks n) n 0 0).filter (fun (b, sz) =>
    candPred n s kMask threesKMask threes0 skipRowBad baseBad useFast1 K f t r blocks b sz)).map Prod.fst

def rowD (n K M s f t r : ℕ) (T : Tree) (row : Row) : Bool :=
  (decide row.blocks.Nodup && row.blocks.all (· < (1 <<< n)) &&
    (row.extensions.map Prod.fst == candsD n K M s f t r row.blocks &&
      row.extensions.all (entryQ n T row.blocks))) && quickColorFast n row

private theorem and_foldr_or_eq_zero {a : ℕ} {L : List ℕ} :
    (a &&& L.foldr (· ||| ·) 0) = 0 ↔ ∀ u ∈ L, (a &&& u) = 0 := by
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [List.foldr_cons, List.mem_cons]
    constructor
    · intro h v hv
      have hsub : ∀ x, (a &&& u).testBit x = false ∧ (a &&& L.foldr (· ||| ·) 0).testBit x = false := by
        intro x
        have hx := congrArg (fun k => k.testBit x) h
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, Bool.and_eq_false_iff] at hx
        rcases hx with ha | huL
        · exact ⟨by simp [ha], by simp [ha]⟩
        · simp only [Bool.or_eq_false_iff] at huL
          exact ⟨by simp [huL.1], by simp [huL.2]⟩
      rcases hv with rfl | hv
      · apply Nat.eq_of_testBit_eq
        intro x; simp [(hsub x).1]
      · refine ih.mp ?_ v hv
        apply Nat.eq_of_testBit_eq
        intro x; simp [(hsub x).2]
    · intro h
      apply Nat.eq_of_testBit_eq
      intro x
      have hu : (a &&& u).testBit x = false := by simp [h u (Or.inl rfl)]
      have hl : (a &&& L.foldr (· ||| ·) 0).testBit x = false := by
        simp [ih.mpr (fun v hv => h v (Or.inr hv))]
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hu hl ⊢
      rcases Bool.and_eq_false_iff.mp hu with ha | hu'
      · simp [ha]
      · rcases Bool.and_eq_false_iff.mp hl with ha | hl'
        · simp [ha]
        · simp [hu', hl']

private theorem conf_of_quickFits {blocks : List ℕ} {cur m : ℕ} {i : ℕ}
    (hcur : cur.testBit i = false) (hm : m.testBit i = true)
    (hfit : quickFits blocks (cur ||| m) = true) :
    (cur &&& confForBit blocks i) = 0 := by
  rw [quickFits_eq] at hfit
  simp only [fits, List.all_eq_true, decide_eq_true_eq] at hfit
  apply and_foldr_or_eq_zero.mpr
  intro u hu
  obtain ⟨hub, hui⟩ := List.mem_filter.mp hu
  have hc := hfit u hub
  apply Nat.eq_of_testBit_eq
  intro x
  simp only [Nat.testBit_and, Nat.zero_testBit]
  by_cases hcx : cur.testBit x = true
  · by_cases hux : u.testBit x = true
    · have hne : x ≠ i := fun h => by subst h; rw [hcur] at hcx; contradiction
      have hsub : ({i, x} : Finset ℕ) ⊆ ((cur ||| m) &&& u).bitIndices.toFinset := by
        intro k hk
        rw [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_and, Nat.testBit_or]
        rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [hm, hui]
        · rw [Finset.mem_singleton.mp hk]
          simp [hcx, hux]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne.symm, List.toFinset_card_of_nodup (Nat.bitIndices_nodup)] at hcard
      change 2 ≤ E19Mask.count ((cur ||| m) &&& u) at hcard
      omega
    · simp [hcx, Bool.eq_false_iff.mpr hux]
  · simp [Bool.eq_false_iff.mpr hcx]

private theorem count_or_two_pow {cur i : ℕ} (hi : cur.testBit i = false) :
    E19Mask.count (cur ||| (1 <<< i)) = E19Mask.count cur + 1 := by
  have heq : (cur ||| (1 <<< i)).bitIndices.toFinset = insert i cur.bitIndices.toFinset := by
    ext x
    simp only [List.mem_toFinset, Nat.mem_bitIndices, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
    tauto
  have hnot : i ∉ cur.bitIndices.toFinset := by
    simp [List.mem_toFinset, Nat.mem_bitIndices, hi]
  have hcard := congrArg Finset.card heq
  rw [Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hcard
  exact hcard

theorem mem_genFast (blocks : List ℕ) (M : ℕ) : ∀ (i cur m sz : ℕ),
    (∀ j < i, cur.testBit j = false) → m < 2^i → quickFits blocks (cur ||| m) = true →
    sz = E19Mask.count cur → 3 ≤ sz + E19Mask.count m → sz + E19Mask.count m ≤ M →
    (cur ||| m, sz + E19Mask.count m) ∈ genFast M (confMasks blocks i) i cur sz := by
  intro i
  induction i with
  | zero =>
    intro cur m sz _ hm _ hsz h3 _
    have : m = 0 := by simpa using hm
    subst this
    have hc0 : E19Mask.count 0 = 0 := rfl
    have hsz3 : 3 ≤ sz := by omega
    simp [genFast, confMasks, hc0, hsz3]
  | succ i ih =>
    intro cur m sz hc hm hf hsz h3 hM
    have hr : m % 2^i < 2^i := Nat.mod_lt _ (Nat.two_pow_pos i)
    have high (j : ℕ) (hj : i < j) : m.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hj))
    simp only [confMasks, genFast, List.mem_append]
    by_cases hbit : m.testBit i = true
    · right
      have eq : cur ||| m = (cur ||| (1 <<< i)) ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow]
        rcases lt_trichotomy j i with h | rfl | h
        · simp [h, h.ne']
        · simp [hbit]
        · simp [Nat.lt_asymm h, h.ne, high j h]
      have hconf : (cur &&& confForBit blocks i) = 0 := conf_of_quickFits (hc i (by omega)) hbit hf
      have hmod_bit : (m % 2^i).testBit i = false := by
        rw [Nat.testBit_mod_two_pow]; simp
      have hm' : m = (m % 2^i) ||| (1 <<< i) := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        rcases lt_trichotomy j i with h | rfl | h
        · simp [h, h.ne']
        · simp [hbit]
        · simp [Nat.lt_asymm h, h.ne, high j h]
      have hcnt : E19Mask.count m = E19Mask.count (m % 2^i) + 1 := by
        conv_lhs => rw [hm']
        exact count_or_two_pow hmod_bit
      have hszlt : sz < M := by omega
      rw [if_pos (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hszlt, beq_iff_eq.mpr hconf⟩)]
      have hrec := ih (cur ||| (1 <<< i)) (m % 2^i) (sz + 1)
        (fun j hj => by
          simp only [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, hc j (by omega)]
          simp [hj.ne'])
        hr (eq ▸ hf) (by rw [count_or_two_pow (hc i (by omega)), hsz])
        (by omega) (by omega)
      have heq_pair : (cur ||| m, sz + E19Mask.count m) =
          ((cur ||| (1 <<< i)) ||| m % 2^i, sz + 1 + E19Mask.count (m % 2^i)) :=
        Prod.ext eq (by omega)
      rwa [heq_pair]
    · left
      have eq : cur ||| m = cur ||| m % 2^i := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_or, Nat.testBit_mod_two_pow]
        rcases lt_trichotomy j i with h | rfl | h
        · simp [h]
        · simp [hbit]
        · simp [Nat.lt_asymm h, high j h]
      have hcnt : E19Mask.count m = E19Mask.count (m % 2^i) := by
        have hm' : m = m % 2^i := by
          apply Nat.eq_of_testBit_eq
          intro j
          simp only [Nat.testBit_mod_two_pow]
          rcases lt_trichotomy j i with h | rfl | h
          · simp [h]
          · simp [hbit]
          · simp [Nat.lt_asymm h, high j h]
        conv_lhs => rw [hm']
      rw [eq, hcnt]
      exact ih cur (m % 2^i) sz (fun j hj => hc j (by omega)) hr (eq ▸ hf) hsz (by omega) (by omega)

theorem mem_genFast_zero {blocks : List ℕ} {n M m : ℕ} (hm : m < 2^n) (hf : quickFits blocks m = true)
    (h3 : 3 ≤ E19Mask.count m) (hM : E19Mask.count m ≤ M) :
    (m, E19Mask.count m) ∈ genFast M (confMasks blocks n) n 0 0 := by
  have h := mem_genFast blocks M n 0 m 0 (fun _ _ => Nat.zero_testBit _) hm (by rwa [Nat.zero_or])
    rfl (by simpa using h3) (by simpa using hM)
  simpa using h

private theorem badSPre_false {n K s f t r : ℕ} (hK : 1 ≤ K) {L : List ℕ}
    (bound : ∀ u ∈ L, u < 2^n) (hD : Dset K s f t r (L.toFinset.image (E19Mask.decode n)))
    {ks_mask : ℕ} (hkm : ∀ x < n, ks_mask.testBit x = true → ∃ A ∈ L, isEq K A = true ∧ A.testBit x = true)
    {threes : List ℕ} (hth : ∀ u ∈ threes, u ∈ L ∧ isEq 3 u = true) (hth_nd : threes.Nodup) :
    badSPre n s ks_mask threes = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [badSPre, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨⟨_, _⟩, x, hxn, hxk, hcnt⟩ := h
  obtain ⟨A, hAL, hKA, hAx⟩ := hkm x hxn hxk
  let xf : Fin n := ⟨x, hxn⟩
  have cA : (E19Mask.decode n A).card = K := by
    rw [← E19Mask.count_encode, E19Mask.encode_decode (bound A hAL)]
    exact (isEq_iff hK).mp hKA
  have hxfA : xf ∈ E19Mask.decode n A := by simp [E19Mask.decode, xf, hAx]
  have hcard : (threes.filter (fun a => a.testBit x)).length ≤
      ((L.toFinset.image (E19Mask.decode n)).filter fun a => a.card = 3 ∧ xf ∈ a).card := by
    rw [← List.toFinset_card_of_nodup (hth_nd.filter _)]
    refine Finset.card_le_card_of_injOn (E19Mask.decode n) ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha
      have haL := (hth a ha.1).1
      have ha3 := (hth a ha.1).2
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr haL), ?_, ?_⟩
      · rw [← E19Mask.count_encode, E19Mask.encode_decode (bound a haL)]
        exact (isEq_iff (by norm_num)).mp ha3
      · simp [E19Mask.decode, xf, ha.2]
    · intro a ha b hb he
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ha hb
      rw [← E19Mask.encode_decode (bound a (hth a ha.1).1), ← E19Mask.encode_decode (bound b (hth b hb.1).1), he]
  have hs := hD.1 xf ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hAL), cA, hxfA⟩
  omega

theorem tree_stepD {n K M s f t r : ℕ} {T : Tree} (hK : 1 ≤ K)
    (hall : T.all (rowD n K M s f t r T) = true) (i : InTree T) (B : Finset (Fin n))
    (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ state n i.val, (B ∩ U).card ≤ 1)
    (hD : Dset K s f t r (insert B (state n i.val))) :
    ∃ (j : InTree T) (e : Fin n ≃ Fin n),
      state n j.val = (insert B (state n i.val)).image (Finset.map e.toEmbedding) := by
  classical
  obtain ⟨row, k, hk⟩ := i
  change ∀ U ∈ state n row, (B ∩ U).card ≤ 1 at linear
  change Dset K s f t r (insert B (state n row)) at hD
  have q := Tree.all_get hall hk
  simp only [rowD, Bool.and_eq_true] at q
  obtain ⟨⟨⟨nd, hb⟩, keys, valid⟩, _⟩ := q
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
  have nd_row : row.blocks.Nodup := of_decide_eq_true nd
  have nd' : (E19Mask.encode B :: row.blocks).Nodup :=
    List.nodup_cons.mpr ⟨notin, nd_row⟩
  have bound' : ∀ u ∈ E19Mask.encode B :: row.blocks, u < 2^n := fun u hu =>
    (List.mem_cons.mp hu).elim (fun h => h ▸ E19Mask.encode_lt B) (bound u)
  have hst : (E19Mask.encode B :: row.blocks).toFinset.image (E19Mask.decode n) =
      insert B (state n row) := by
    simp [state, E19Mask.decode_encode, Finset.image_insert]
  have okB : okD n K s f t r (E19Mask.encode B :: row.blocks) = true :=
    okD_of_Dset hK nd' bound' (by rw [hst]; exact hD)
  have hgen : (E19Mask.encode B, B.card) ∈ genFast M (confMasks row.blocks n) n 0 0 := by
    have := mem_genFast_zero (n := n) (M := M) (E19Mask.encode_lt B) fitsB
      (by simpa [E19Mask.count_encode] using s3) (by simpa [E19Mask.count_encode] using sM)
    simpa [E19Mask.count_encode] using this
  have cand : E19Mask.encode B ∈ candsD n K M s f t r row.blocks := by
    dsimp only [candsD]
    refine List.mem_map.mpr ⟨(E19Mask.encode B, B.card), List.mem_filter.mpr ⟨hgen, ?_⟩, rfl⟩
    dsimp only
    let threes0 := row.blocks.filter (isEq 3)
    let ks := row.blocks.filter (isEq K)
    let kMask := ks.foldr (· ||| ·) 0
    let skipRowBad := decide (M < K) && decide (row.blocks.length < f) && decide (n ≤ t)
    let baseBad := if skipRowBad then badSPre n s kMask threes0 else false
    let useFast1 := skipRowBad && decide (s = 1) && !baseBad
    let threesKMask := if useFast1 then kMask &&& (threes0.foldr (· ||| ·) 0) else 0
    change candPred n s kMask threesKMask threes0 skipRowBad baseBad useFast1 K f t r row.blocks
      (E19Mask.encode B) B.card = true
    unfold candPred
    have hkm : ∀ x < n, kMask.testBit x = true →
        ∃ A ∈ E19Mask.encode B :: row.blocks, isEq K A = true ∧ A.testBit x = true := by
      intro x _ hxk
      obtain ⟨A, hA, hAx⟩ := (foldr_or_testBit ks x).mp hxk
      obtain ⟨hAr, hKA⟩ := List.mem_filter.mp hA
      exact ⟨A, List.mem_cons_of_mem _ hAr, hKA, hAx⟩
    by_cases huf : useFast1 = true
    · rw [if_pos huf]
      have htkm : threesKMask = kMask &&& (threes0.foldr (· ||| ·) 0) := if_pos huf
      by_cases h3 : B.card = 3
      · rw [if_pos (beq_iff_eq.mpr h3), beq_iff_eq, htkm]
        apply Nat.eq_of_testBit_eq
        intro x
        simp only [Nat.testBit_and, Nat.zero_testBit]
        by_cases hBx : (E19Mask.encode B).testBit x = true
        · have hxn : x < n := by
            by_contra hge
            have hlt : x ≥ n := Nat.le_of_not_lt hge
            have := Nat.testBit_lt_two_pow ((E19Mask.encode_lt B).trans_le
              (Nat.pow_le_pow_right (by decide) hlt))
            rw [this] at hBx
            contradiction
          by_cases hxk : kMask.testBit x = true
          · obtain ⟨A, hA, hKA, hAx⟩ := hkm x hxn hxk
            have hAr : A ∈ row.blocks := by
              rcases List.mem_cons.mp hA with rfl | hAr
              · exfalso
                have := (isEq_iff hK).mp hKA
                rw [E19Mask.count_encode] at this
                have hMK : M < K := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
                  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp huf).1).1).1).1
                omega
              · exact hAr
            have hth : (threes0.foldr (· ||| ·) 0).testBit x = false := by
              rw [Bool.eq_false_iff]
              intro htf
              obtain ⟨C, hC, hCx⟩ := (foldr_or_testBit threes0 x).mp htf
              obtain ⟨hCr, h3C⟩ := List.mem_filter.mp hC
              let xf : Fin n := ⟨x, hxn⟩
              have cA : (E19Mask.decode n A).card = K := by
                rw [← E19Mask.count_encode, E19Mask.encode_decode (bound A hAr)]
                exact (isEq_iff hK).mp hKA
              have hxfA : xf ∈ E19Mask.decode n A := by simp [E19Mask.decode, xf, hAx]
              have cC : (E19Mask.decode n C).card = 3 := by
                rw [← E19Mask.count_encode, E19Mask.encode_decode (bound C hCr)]
                exact (isEq_iff (by norm_num)).mp h3C
              have hxfC : xf ∈ E19Mask.decode n C := by simp [E19Mask.decode, xf, hCx]
              have hxfB : xf ∈ B := (E19Mask.testBit_encode B xf).mp hBx
              have hne : B ≠ E19Mask.decode n C := by
                intro heq
                apply notin
                rw [heq, E19Mask.encode_decode (bound C hCr)]
                exact hCr
              have hmA : E19Mask.decode n A ∈ insert B (state n row) :=
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hAr))
              have hmC : E19Mask.decode n C ∈ insert B (state n row) :=
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hCr))
              have hpair : ({B, E19Mask.decode n C} : Finset (Finset (Fin n))).card ≤
                  ((insert B (state n row)).filter fun a => a.card = 3 ∧ xf ∈ a).card := by
                refine Finset.card_le_card ?_
                intro Z hZ
                rw [Finset.mem_filter]
                rcases Finset.mem_insert.mp hZ with rfl | hZ
                · exact ⟨Finset.mem_insert_self .., h3, hxfB⟩
                · rw [Finset.mem_singleton.mp hZ]
                  exact ⟨hmC, cC, hxfC⟩
              rw [Finset.card_pair hne] at hpair
              have hs1 : s = 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp huf).1).2
              have hD1 := hD.1 xf ⟨E19Mask.decode n A, hmA, cA, hxfA⟩
              omega
            simp [hBx, hxk, hth]
          · simp [hBx, hxk]
        · simp [hBx]
      · simp [beq_iff_eq, h3]
    · rw [if_neg huf]
      by_cases hsk : skipRowBad = true
      · rw [if_pos hsk]
        by_cases h3 : B.card = 3
        · rw [if_pos (beq_iff_eq.mpr h3), Bool.not_eq_true']
          refine badSPre_false hK bound' (by rw [hst]; exact hD) hkm ?_ ?_
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact ⟨List.mem_cons_self .., (isEq_iff (by norm_num)).mpr (by simpa [E19Mask.count_encode] using h3)⟩
            · have hf := List.mem_filter.mp hu
              exact ⟨List.mem_cons_of_mem _ hf.1, hf.2⟩
          · refine List.nodup_cons.mpr ⟨?_, nd_row.filter _⟩
            intro hmem
            exact notin (List.mem_filter.mp hmem).1
        · rw [if_neg (by simp [beq_iff_eq, h3]), Bool.not_eq_true']
          have hbb : baseBad = badSPre n s kMask threes0 := if_pos hsk
          rw [hbb]
          refine badSPre_false hK bound' (by rw [hst]; exact hD) hkm ?_ (nd_row.filter _)
          · intro u hu
            have hf := List.mem_filter.mp hu
            exact ⟨List.mem_cons_of_mem _ hf.1, hf.2⟩
      · rw [if_neg hsk]
        exact okB
  rw [← beq_iff_eq.mp keys] at cand
  obtain ⟨⟨b, j, w⟩, he, eq⟩ := List.mem_map.mp cand
  change b = E19Mask.encode B at eq
  subst b
  have check := List.all_eq_true.mp valid _ he
  obtain ⟨d, e, hd⟩ := entry_sound bound' check
  refine ⟨d, e, ?_⟩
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
  refine row_colored hn row ?_ hc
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


end E19C

private abbrev e1N := E19B.Tree.node
private abbrev e1Z := E19B.Tree.leaf
private abbrev e1U := E19B.unpack2 12 10

private def e1h1TLLLLLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2192,2336] 2 0x5786148715462074186745465353432326109b876325140d7b006e61d8c950435ea01) e1Z) (e1U [63,388,833,1218,2177,2568] 16 0x6702385503472807643154652647351412307b6982543107c3481eda61490c41f0d10a978654321095b4026a1d8d50841e0c209a876534210783042a5e18d5084193920a978653421064e442a5e1950c84191902a9876354210776182a61d94d0841dd850a897635421096d882a25d94d08425b6109a7863542107a548269e194d0841e9510a897625431062ca82a25d9490c418b290) (e1N e1Z (e1U [63,449,578,644,1096,1537,2192,3104] 2 0x63045782057605177864565447612433210b7689541230eaac22a61d950c843c9b00) e1Z)) (e1U [63,449,1602,2692,3336] 6 0x2615061530145632654526536443210ba98645213050a182ea6195084c1428507a968452310509281ea5a1508c4142490a7698453210508c829da6150c84142310) (e1N (e1N e1Z (e1U [63,960,1089,1154,1284,2120,2576] 4 0x8703654046324576586426574114761212530a9876543210e3b082a5e1914c4838b920a9876453210e2e2829e2585508c388620) e1Z) (e1U [63,449,578,772,1096,1168,2688] 10 0x40619872307561861473654264774553223107b698132450bbb481eda614c9006edd02a9786543210bb34026a1d94850c2eac209a876521430b9f006a5e1950c842e1920a9876543210b76182a61d950c842da620a9876543210b5980669e188c55028b520) (e1N e1Z (e1U [63,449,578,1092,1664,2312,2576,3104] 0 0x50763635485216747387634265414202310) e1Z))) (e1U [63,449,578,1092,1537] 47 0x201519cc4a69c085961d94c518a4cc961951d0c8422da5c5508c0e1d208b6975142303874422da5d5048c0e1d088b69754321038340a69e1950c480dfd008b9671542303872822e59d4508c0e1c908b9675412303872222e59d50c840e0c829a87654312037f2026a1d8d50480dec209a87653412037b0426a1d950c480dec08b8697154320386c82e1a5d450c80e1b10b8697541320386c22e1a5d50c480e0b04a978654321037ec02e259c550c80e1aa0b8967514320386a42e259d504c80e1a88b8967543120382a12a61d950c840dfa80a987635421037a882a61d94d0840dea10a987654321037a822a5e18d50840dd920a9786534210376442a5e1950c840dd908a9876354210376282a61d94d0840dd890a9876543210376222a61d8d50840dc860a9876534210372142a61d950c840dc8489a78625413025948269e194904c0965109a7865421302594226a1d89504c0964a09a8765241302592426a1d95084c096488a9786254310258c82a5e19490c4096310a9786542310258c22a61d8950c40962a0a9876524310258a42a61d9508c4096288) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2192,2816] 6 0x63748155023877453664823365456702142109a876543120ddb0826a1d950c48375c01ba876125430ce218269e189504c3275209a876254130c89282a61d8950c431f2a0) e1Z) (e1U [63,449,1602,2116,2688,3328] 6 0x2176571358634615752678843256544032108a9762543109dd2822a5d9490c42774908a9765423109dd222a1e58950c4277320a87965243109dcc42a1e59508c4277308) (e1N e1Z (e1U [63,449,578,772,1096,1664,2192,2592] 3 0xd421924205d5115d0dd94e1d95049888c426da2948d007d2d02a9786543210f53402a61d950c843d3c01) e1Z)) (e1U [63,449,578,644,1537,2816] 28 0x1735428696502879365183425426876540432109b86715423087b2826e19d4508c21ec909b86754123087b2226e19d50c8421dc82a98675431208732026e1d8550c821ec609b87651432087b1426e1d9504c821ec489b876543120877112a61d950c8421cc40a987635421086f082a61d94d08421bc10a987654321086f022e619cd50481a78a0b986753412069e242e619d50c481a7888b987635421069e182e61d94d0841a7850b987654321069e122a5a1cd50841f4520a96875342107d1442a5a1d50c841f4508a9867354120625282a619d4d048189490a9867543120625222a61d8d5084189460a9876534210625142a61d950c84189448) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1792,2144] 2 0x615098374512764587236446565203423109a876521430e97006a61d950c843a5a01) e1Z) (e1U [63,449,578,644,1096,2128,3584] 5 0x1d18d60c09da15215d9609d8d951944908c42e61d90d4842df920b9876435210b22282a61d914c842df520a9876453210b21282e61d8d14842a0320) (e1N e1Z (e1U [63,388,648,833,1218,1296,2144,2562,3073] 0 0x206710165236756615537354421430) e1Z))))

private def e1h1TLLLLLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,648,833,1218,2177,3328] 7 0x9c4e1915d184d19e149cd84d5201484d02a25d9148c4317a20a8976542310c5e842a25d9508c4313a02a9876453210cea182a61d950c8433a850a8976452310d41882a25d9508c4350610) e1Z) (e1U [63,388,705,1346,2568,3073] 13 0x1142098d80d14811d6095d8591d4d91c448c269e18d50841e19209a786534210786442a61d8d50841d98a0a9876534210766242a61d950c841d7882a9876354210826182a61d94d08420985087a962543108c98821ea59490c42326108a9762543107a52822a5d9490c41e9490a87962543107b4c82a1e59490c41ed310) (e1N e1Z (e1U [63,449,578,644,1096,1552,2208,2816] 1 0x1019c4a0215d8d19c90d9dd159514c488c42a61d950c843cdc01) e1Z)) (e1U [63,449,578,644,1096,2816] 18 0x3509871260764195815673285673485464223108b96715234079f2822e59d448d01e7c908b96754230179b20aa61d950c841e5c80a9876453210793082a61d950c841e4c10a987654321078f006e619cd50481a58a0b9867534120696242e61d8d50841a4860b9876534210692142a61d914c84199620a9876543210665842a61d950c84189601a97864532105fd482a5e1950c8417f510a98764532105c9282a61d950c84172490) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,2208,3073] 2 0x7625305176625724566578441321430a8976542310e5680aa61d950c84395902) e1Z) (e1U [63,388,705,1346,2120,2192,2336] 4 0x506744037618623758845456654123213087ba6543021cd7812a61d950c84333e009a786453210a6f006a61d950c8069ba02) (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2306,2592] 0 0x206710546713616627435453312540) e1Z))) (e1U [63,449,578,1537,3200] 33 0x6014dd1a55d205a4121d9650c9cda1d5950c8c842ddaa0550c8102b20b76a851432040ac42ddaa1504c8102b08b76a854312040ac12a5e1950c84130b00a98762543104b6882a61d9490c412da10a98765423104b6822a61d950c8412da04b9786254310476482e5e19490c411d910b9786542310476422e5e1950c8411d904b98762543103ea182e61d9490c40fa850b98765423103ea122e61d950c840fa8449a68715432042948269a1d450c810a5109a68754132042942269a1d50c4810a5049a87615432037d1826a1d9450c80df4509a87654132037d1226a1d950c480df444a9786254310314c82a5e19490c40c5310a9786542310314c22a5e1950c840c5304a9867154320308a82a619d450c80c2290a9867541320308a22a619d50c480c2284) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1537,2312,2576] 9 0x1140d9e01461d9c119558d1d20d9cd048c8841eea5854c902a4c60a9876543210e07102a61d950c84380c20ba768142530d6e282e9e185094c3268609a678154230d5d4826a1d85508c305460b9687143520c94c82a619c550c83042a0) e1Z) (e1U [63,449,578,644,776,1537,2576] 19 0x19c810e1664104e09d8994d6190dd58550c8426d9e0548d02b3d209b678542130acb4126da1d508c42b2d02a9678541230ac74026e19c5508c2b3ca09b768541230acb2226e19d50c842b2c82a9867543120ac72026e1d8550c82b3c609b786541320acb1226e1d950c482b2c44a9876543210ac7102a61d950c842b0c20b9678451230a5e482e619d14c482978a0b9876453210a5e182a59e11448c291520a9867453120a45282a61d914c84291460) (e1N e1Z (e1U [63,449,578,772,1160,1537,2192,3136] 4 0x6241780317671654735564726453422310a9876543210f56882e99e0494d03be9209a678152340eb9482a619c550c83932a0) e1Z)) (e1U [63,449,578,1092,1537,2688] 23 0x195d04e25e194c4059d4c96114d1d91d8908c422da5c5508c237d208b6975142308df4422da5d5048c237d088b6975432108db40aa61d950c84235d009a8763541208d30826a1d94d048234c109a8765431208d3022a5e18d5084230920a97865342108c2442a5e1950c84230908a98763542108ba182a61d94d08422e850a98765432108ba12269e189504c1905209a78652413064144269e195084c1905089a8762541306352826a1d94904c18d4909a876542130635222a5e18950c4189320a9786524310624c42a5e19508c4189308) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2144,3584] 0 0x30754687358605467476565346712242310) e1Z) (e1U [63,449,578,644,1096,2576,3328] 6 0x7043628406871305672374636547455122310b9867345120c8a282e61d8d148431d860a9876453210cbd882a61d950c8430b601a9876453210b45282a5e18950c42ad320) e1Z)))

private def e1h1TLLLLL : E19B.Tree :=
  e1N e1h1TLLLLLL (e1U [63,386,705,3392] 20 0x742156850218647674328185746543562473120b987625431016a882e61d9490c405aa10b987654231016a822e61d950c8405aa04ba87625431012a282ea1d9490c404a890ba87654231012a222ea1d950c8404a884a9876254310169882a61d9490c405a610a9876542310169822a61d950c8405a6049a8762543101292826a1d9490c404a4909a8765423101292226a1d950c8404a484a97862543100f8c82a5e19490c403e310a97865423100f8c22a5e1950c8403e304) e1h1TLLLLLR

private def e1h1TLLLLRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,642,772,1096,2624,3088] 6 0x2754168850671414754867365475633023210b9687354120d06482e619cd50843418a0a9876453210dad882a61d950c843626019a687152340ba94826a19c5490c2ea4a0) e1Z) (e1U [63,449,578,1156,1544,2816] 16 0x4051728698065737546872954436536743122107ba8605423179f181eea194108c5e7c50a98765432109bf1026a19d14c4826dc209a8675431209b70426a19d50c4826ac01a9867453210976282a619d50c8425d890b978625431093e182e5e19490c424f8509a6781542307f5482699e14508c1fd5109a8761542306811826a1d94508c1a0450a9867154320664a82a619d450c8199290) (e1N e1Z (e1U [63,449,578,644,1096,1537,2816,3088] 4 0x56273483057615662547364847510422310a9876453210f26282a61d914c843c28609a786251430ec14826a1d89450c3a14a0) e1Z)) (e1U [63,450,1601,2116,2177,2312] 14 0x7062540258636543278375876315461431209a8764532105a30826a1d950c84168c109a87654320158b00aa61d914c84168a20a98765432105a2842a61d950c80562a028a79625431056948229e59490c415a5108a9762543105652822a5d9490c4159490a8796254310568c82a1e59490c415a310a8976254310564a82a25d9490c4159290) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1537,2144] 6 0x460591387608271175247764365253324108b6a7324051e574122da9cc9140794d02a9786542310e4f4022e99cc8114795c888ba67325401e5320aa61d950c84393c80) e1Z) (e1U [63,388,705,1346,2120,2192,2305] 9 0x815d980d1d615cc5209d991515904c48c21ee9850d48319e2087ba6543021c57812a61d950c84312e009a786543210a6b082a61d950c84296a20a9876543210a5680aa61d8d50843086209a876354210b6d282a5e18d50842d8320) (e1N e1Z (e1U [63,449,578,644,776,1104,1184,1537,3328] 0 0x65821479861615726574367352443210) e1Z))) (e1U [63,449,578,1156,2312] 34 0x5097314684807691336158796794547343652221097a8615432046b8825ea19450c811ae1097a86543210467806a61d950c84118e008b9761532404571822e5d944c90115c509b8765421304431026dda0d485010bc209b76853214042f0426dda15084c107c01b8967153420456a82e259d44d08115a90b9867542310442a02e5e18d490410ba20b978653241042e842e5e19508c4107a01ab768152340272282adda1448d009c890ba786152430272182e9e194490c09c850a8697154320455c82a1a5d450c8115710a9687543210441c02a61d8d508410b620a987653421042d842a61d950c841076019b6781532402714826d9e144c9009c5109a8761542302711826a1d94508c09c450b9687153420270c82e5a1d44d0809c310a9867154320270a82a619d450c809c290) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2312,2576] 6 0x3085674018762746383654248736531254210a9876543210dff0826a1d950c4837ec01ba867142530d96282e9e185094c31d8609a786254130cf5482e5a1c50d4831f320) e1Z) (e1U [63,449,578,644,776,1104,1184] 8 0x5068279314a7018636154537375567242431096a87435210a3b806a61d950c8428de007b689234051a33411eda60c914068cd02a9876543210a2f402a61d950c8428ac01a9876543210a26806a61d950c84288601) (e1N e1Z (e1U [63,584,898,1168,1348,1537,2241,2336] 2 0x61275316723365246164434251509b768435210ef700ae5e1914c483bda04) e1Z)) (e1U [63,449,578,644,1544,3328] 13 0x158205ca4c1cc9960119d949cc915d4d9104c842a61d914c84225a20a9876543210896842e61d950c84218a01b986735412077e282e619d4d0481df890b987635421077e182e61d94d0841df850a9867354120681282a619d4d0481a0490a9876354210681182a61d94d0841a0450a967815423059cc82a59e14508c167310) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2306,2576,3073] 4 0x6327705236653146265735441512430a9876453210e92282a61d914c8439286097a86352401ead88269e18d50807aa520) e1Z) (e1U [63,449,578,644,1096,2320,3584] 5 0x11e0d94188d1e5d5920d9511cd5a1c4948c42e619cd14482e48a0b9876345210b7e18269e189450c2e4520a9876453210b2d282a5e18950c42a5320) (e1N e1Z (e1U [63,449,578,772,1096,1664,2192,2561,3104] 0 0x56373456765176543745476142022310) e1Z))))

private def e1h1TLLLLRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1537,2184,2576] 10 0x34056786028710746373825365465312542107b6a8153240c8f481edaa150c80701d02a9876543210dc7402a61d950c84370c20b9876342510d92482ea1d85094c31b8609a786254130c154826a1d89504c2ff4a0a9786254310c10c82a61d8950c42fb2a0) e1Z) (e1U [63,449,578,1537,2688,3136] 16 0x751326802765184176565283348758376403210b97862543109ce482e5e19490c4273910b97865423109ce422e5e1950c84273904a9786254310995482a5e19490c4265510a9786542310995422a5e1950c84265504a9876254310991282a61d9490c4264490a9876542310991222a61d950c84264484a9786254310870c82a5e19490c421c310a9786542310870c22a5e1950c8421c304) (e1N e1Z (e1U [63,449,578,644,1096,1552,2592,3328] 0 0x7863127362805673246653482554142310) e1Z)) (e1U [63,449,578,644,1288,1537] 27 0x5e141098e6811961c0594d1d49e0d4dd8c90841ee1a4548d01ddca07b869512340777241ee1a5508c41d4c82a98675431207db201ee2585490c1ddc607b896512430777141ee2595084c1d4c44a98765432107db102a61d914c841f5c20a98765432107d7042dda60550c81b9b20b76985143206e6c42a5a1d50c841f4b00a98764532107ce882a61d950c841f3a10a96874532107ca482a5a1d50c841f2910a9867453120722282a619d50c481c8890a9876453210722182a61d950c841c8850a98673541205e5282a619d4d048179490a98763542105e5182a61d94d084179450a9678154230540c82a59e14508c150310) (e1N (e1N e1Z (e1U [63,388,706,1345,2120,2192,2561,3104] 1 0x55d4105d809cd1d9511954d8d89084c269e1950c8439b902) e1Z) (e1U [63,388,648,833,1218,1296,2177] 10 0x420369187015677456265815647532134076a98243510d4b881daa6150c48351e04a9876543210d438026a1d94d0842c6c20a9876543210bfa882a61d950c842fda02a9876543210bd2482a61d950c842f3902a9876543210b7a182a61d950c842c3620) (e1N e1Z (e1U [63,388,648,833,1218,1296,2144,2177,2562] 0 0x107620456752762516475453321340) e1Z))) (e1U [63,449,578,1664,3328] 21 0x1500dc5a25d50c5a0d05a1dd95260c9d5950c80842e61d8950c413aa20b98765243104ea842e61d9508c413aa08b98765432104ea812e61d950c84130a01ba867154320496282ea19d450c8125890ba867541320496222ea19d50c48125884b9876254310406182e61d9490c4101850b9876542310406122e61d950c841018449a8761543203b51826a1d9450c80ed4509a8765413203b51226a1d950c480ed444a9687154320350c82a5a1d450c80d4310a9687541320350c22a5a1d50c480d4304) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2816,3136] 6 0x1285670367575468257844365675343122109b867254130df22826e19d4904c37c8909a687154230db148269a1d4508c36c510a9867154320cc8a82a619d450c8332290) e1Z) (e1U [63,449,578,644,1096,1168,2336] 6 0x514098763068419865273457765562223341096a87543210b33806a61d950c842cbe009a876521430b2b006a61d950c842caa01a9876543210b01c02a61d950c842b7601) (e1N e1Z (e1U [63,449,578,1092,1537,2120,2688,3328] 4 0x538125126753187267437432865064432109a876254130f0d2826a1d94904c3c3490a9786254310f0cc82a5e19490c43c3310) e1Z)) (e1U [63,388,705,1346,2184,2816] 9 0x1948c61cc11d4a05195dd491854d9d01048c2a61d914c84257c20a987654321095f042a61d950c84253c01a98763542106b6182a61d94d0841ad850a9876354210935882a61d94d08424d6109a8763542018ad2826a1d94d08062b490) (e1N (e1N e1Z (e1U [63,584,897,1168,1346,2244,2562,3073] 3 0x4980c598c918d5c9145914c94502e9a1cd50843bd920a9876543210ee5882a61d950c843b4604) e1Z) (e1U [63,388,648,833,1218,2320,3584] 4 0x517286057264615771526543673412430a9876453210cda282a61d950c84317881a9876453210bba18269e18d5080753520) e1Z)))

private def e1h1TLLLLR : E19B.Tree :=
  e1N e1h1TLLLLRL (e1U [63,449,578,644,1537] 47 0x144d820a5d2a01d8c4a41d9495d191c9550d90c8426da1c550c80c7d209b68751432031f4426da1d504c80c7d089b67854312031b4126da1d50c840c6d02a98765432103174022e59c5508c0c4ca08b9675142303132422e59d5048c0c4c888b96754321030f20aa619d50c480c2c808b9761543203131822e5d9450c80c4c508b9765413203131222e5d950c480c3c44a987654321030b102a61d8d50840c1c20a9876534210307042a61d950c840c1c08b7698154320302c82dda61450c80c0b10b7698541320302c22a61d950c840bfb00a98763542102fa882a61d94d0840bea10a98765432102fa822e61d8d50840b2920b98765342102ca442e61d950c840b2908b9867354120276282e619d4d04809d890b9867543120276222e61d8d508409d860b9876534210276142e61d950c8409d848a98763542102bd482a61d94d0840af510a98765432102bd422a619cd50480964a0a9867534120259242a619d50c48096488a9876354210259182a61d94d084096450a9876543210259122a61d8d508408a320a9876534210228c42a61d950c8408a308) e1h1TLLLLRR

private def e1h1TLLLL : E19B.Tree :=
  e1N e1h1TLLLLL (e1U [63,449,578,1092] 68 0x1524078396a04687259984316756873327596543210986a754321012bc026299d50c8404ae8087ab60543210f78821ead9410c843de1087ab65403210f78221ead950c8403ce01a98765432101278022da5c5508c048d208b6975142301234422da5d5048c048d088b69754320111f40a69e1950c48046d008b9671542301232822e59d4508c048c908b9675412301232222e59d50c80447c829a87654312011b2026a1d8d5048045c209a8765341201170426a1d950c48045c089a876543120113006e1a5c550c8048b20b8697514320122c42e1a5d504c8048b08b869754302111ec12a5e1950c84046b00b8967154320122a82e259d450c8048a90b8967541320122a22e259d50c08447a84a987654321011aa02a61d8d5084045a20a9876534210116842a61d950c84045a08a9876543210112806a5e18d5084043920a978653421010e442a5e1950c84043908a987635421010e282a61d94d084043890a987654321010e222a61d8d5084042860a987653421010a142a61d950c84042848986a70543210c9c8261a9d410c8432710986a75403210c9c22a5e1950c8404170098a670543210c9a826299d410c843269098a675403210c9a22a61d950c84041680a9876354210101882a61d94d084040610a9876543210101822a61d950c8403f6019a7862541300b548269e194904c02d5109a7865421300b54226a1d89504c02d4a09a8765241300b52426a1d95084c02d488a97862543100b4c82a5e19490c402d310a97865423100b4c22a61d8950c402d2a0a98765243100b4a42a61d9508c402d288) e1h1TLLLLR

private def e1h1TLLLRLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1288,2561,3136] 10 0x628371041637876514365375872645422310b9786354210d7e482e5e194d08435f910b9867354120c1a282e619d4d048306890a9876453210d9d882a61d950c84367610a9867354120b9d282a619d4d0482e7490a9687154320aa0c82a5a1d450c82a8310) e1Z) (e1U [63,449,578,1156,1537,2312] 22 0x573814697815640467814365365854972322107ba86153240737181eea1944c901cdc509a8765431209831026a19d14c4825fc209a86754312097f042de9a054d081cdaa0b7a68513420736a42a619d50c84260a80a987645321097e882a61d950c8425fa10ab76815234072a282adda1448d01ca890ba78615243072a182e9e194490c1ca8509a678154230721482699e14508c1c85109a87615423061d1826a1d94508c187450a9687154320720c82a5a1d450c81c8310a986715432061ca82a619d450c8187290) (e1N e1Z (e1U [63,388,705,1346,1544,2128,2178,2305] 4 0x26716154704657741275546543321309a786543201e5f082a61d950c84397a208a976254301ebd282a1e58950c43af320) e1Z)) (e1U [63,960,1089,2178,3076] 18 0x4376587085436432685627853354768765412210b7968154302536882de5a1450c094da10b7968541302536822e5da0550c094d920b9768514302536442e5da1504c094d908b987605431252a182e61d9410c494a850b987654031252a1229e618550c814d620a79865143205358429e619504c814d608a9786154320535482a5e19450c814d510a9786541320535422a619c150c854a4a0a9867504321529242a619d500c854a488) (e1N (e1N e1Z (e1U [63,960,1089,1154,2308,2568,3088] 4 0x4065770465284657651415876527643122130b8769052134e3a282e1e5814850f8e860a6978053412e39882a59e0150c4b8e520) e1Z) (e1U [63,449,578,644,1096,1537,2320] 10 0x60354791805183775613654674874624223108b967132450c232822e59d4c904307c82a9876543210c1b202a61d950c84305c20a9876543210c12882e619cd14482e08a0b9876345210b7218269e189450c2d4520a9876453210add282a5e18950c4290320) (e1N e1Z (e1U [63,584,897,1168,1346,2244,2336,3584] 0 0x62171653326553725661504324140) e1Z))) (e1U [63,388,706,1345,2177] 32 0x6508327194083157728396415665257464213087a962543104178821ea59490c4105e1087a965423104178221ea5950c48104e04a987654321040b8026a1d8d50840ffc209a8765342103ff0426a1d950c840ffc089a8765432103ef00adda60950c40dab20b769852431036ac42dda61508c40dab08a98765432103bac02a61d8d50840a8a20a98765342102a2842a61d950c840a8a089a78635421038648269e194d0840e19109a78654321038642269e1950c840e0902a9876354210296182a61d94d0840a5850a9876543210296122a61d8d50840f5620a98765342103d5842a61d950c840f56089a8763542103012826a1d94d0840c04909a876543210301222a5e18d50840a0320a9786534210280c42a5e1950c840a0308) (e1N (e1N (e1N e1Z (e1U [63,705,1346,1544,2436,2576,3104] 0 0x654035605634615245665341234210) e1Z) (e1U [63,960,1089,1154,1284,3584] 9 0x9960c525d950995c4d45e185cd60c9a1c0c8502a59e0d5004a81920a9678534012a06442a59e150c04a81908a9867354201a06282a619d4d080681890a9867543201a06222a61d8d5084281860a9876534210a06142a61d950c84281848) (e1N e1Z (e1U [63,388,705,1346,2120,2178,2816,3073] 4 0x26130176442765715465254750432130a9876354210f45882a61d94d0843d16108a976254301ec92822a5d9490c07b2490) e1Z)) (e1U [63,449,1602,2180,2312,2561] 12 0x805623025764054287715634676734341120a987645321086b082a61d950c8421ac10a978625341058e182a5e1948d041638508a79625341076548229e5948d041d95108a9762543107652822a5d9490c41d9490a879625341064cc82a1e5948d04193310a897625431064ca82a25d9490c4193290) (e1N (e1N e1Z (e1U [63,388,706,776,1168,1345,2208,2561] 2 0x205187604637165625167346431532409a876534210eaf00aa5e1950c807a0902) e1Z) (e1U [63,386,644,833,1288,2576,3264] 2 0x781250617535464651567325674321230ba786245310b264825ea189504c2c9620) (e1N e1Z (e1U [63,388,705,1346,1544,2178,2305,2576,3104] 0 0x36067303564716525364125442130) e1Z))))

private def e1h1TLLLRLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1544,2816,3073] 10 0x3614857405367865323965527647382014210b9867354120d26282e619d4d048349890b9876354210d26182e61d94d084349850a9687354210da9482a5a1d4d08436a510a9867354120cc1282a619d4d048330490a9876354210cc1182a61d94d084330450) e1Z) (e1U [63,388,705,1346,2568,3200] 9 0x140c9e18c95da011d59909c595d4d910448c269e18d50806579209a78653420195e442a61d950c84256901a987635421084a182a61d94d08421285087a962543109358821ea59490c424d610a87962543107bcc82a1e59490c41ef310) (e1N e1Z (e1U [63,449,578,644,1096,1552,2336,3200] 1 0x18d2145dd4d181cd1950cd5191d808489442a61d950c843cea01) e1Z)) (e1U [63,449,578,644,1096,3328] 14 0x706413829073461841856627385364754522310a987645321077e882a61d950c841dfa10a987654321075a806a61d914c841c38a0a987654321070e242a61d914c841bb860a98765432106ee142a61d914c841a0620a9876543210681842a61d950c841906019a8762514305c92826a1d94850c172490a9786254310560c82a5e19490c4158310) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2561,3104] 0 0x24018760576148168367593865435242310) e1Z) (e1U [63,449,578,644,1096,1792,2561] 14 0x36509871264175815632854734854640223108b967152340d232822e59d448d0348c908b967542310d1f20aa61d950c84346c80a9876453210d17082a61d950c84345c10a9786453210cfa482a5e1950c8433e910b9867354120bf2282e619d4d0482fc890b9876354210bca182e61d94d0842f2850a9876453210b05282a61d950c842c1490) (e1N e1Z (e1U [63,449,578,644,1096,1168,1792,2561,3104] 0 0x350826756751626475874654140233210) e1Z))) (e1U [63,449,578,1540,3200] 26 0x53087149647635890836477289545673543621210b76a805432140ec82ddaa1410c8503b10b76a854032140ec22a5e1950c8413ab00a98763542104da882a61d94d084136a10a98765432104da822e61d950c8412da01b978625431048a482e5e19490c4122910b978654231048a422e61d8950c40fe860b98765243103fa142e61d9508c40fe8489a68715432043d48269a1d450c810f5109a68754132043d4226a1d8550c80e64609a8765143203991426a1d9504c80e6448a978625431033cc82a5e19490c40cf310a978654231033cc22a619c550c80cd2a0a9867514320334a42a619d504c80cd288) (e1N (e1N (e1N e1Z (e1U [63,449,642,1092,1544,2320,2624] 8 0x54136870327687453636545687632502142107ba68035241d13282a619d50c84384c809a876543120e0f0826de194904c381c01ba867125430d0628269a1c5508c35c5209a867154230c9d282e5a1c4d50833f320) e1Z) (e1U [63,449,578,644,776,1552,3136] 6 0x741526898047526655246376526573132410a9876543210ad6882e61d950c842b1a01b9687451320ab6482e619d14c482ad8a0a9687451320a65482a619d14c482994a0) (e1N e1Z (e1U [63,449,578,644,1288,1552,2561,3136] 4 0x3281670436775636546475728454122310b9786354210f56482e619cd50483ca8a0a9867354120ed9282a5a1c550c839c320) e1Z)) (e1U [63,388,705,1346,2184,2320] 11 0x1900d61cc11d460161c9a115d1594d04884c21ea58950c4247e2076ba85430218eb812a61d950c84246e009a78653420168f08269e194d0841a2c01a987654321068e882a61d950c805a2a02a987635421067e182a61d8d50842406209a87635420166d282a5e18d148419b320) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2561,3200] 4 0x61782304716756134652467754542332109a786521430efa482a61d950c843ba860a9876543210ed9882a5e18950c4391320) e1Z) (e1U [63,388,705,1346,2120,2192,3584] 4 0x2648702476301647357644567855131230a9876543210cce482a61d950c843129018a976254301ced282a5e18d50842ee320) e1Z)))

private def e1h1TLLLRL : E19B.Tree :=
  e1N e1h1TLLLRLL (e1U [63,960,1089,1154] 38 0x358719624a8765435216744321867154324356210076b9805432112b881dae61410c844ae1076b9854032112b821dae6150c0844ae04a8976543210213801eda60150c844ad207b69850432112b441eda61500c844ad087b69854302112b412a61d950c84084d00a987625431020f082a61d9490c4083c10a987654231020f022a61d950c84083c04a897625431020a882a25d9490c4082a10a897654231020a822a25d950c84082a04a987625431020a482a61d9490c4082910a987654231020a422a61d950c84082904a9867254301206282a619d490c0481890a9867542301206222a619d50c80481884a9876254310206182a61d9490c4081850a9876542310206122a61d950c84081844a8976254310201882a25d9490c4080610a8976542310201822a25d950c84080604a9876254310201482a61d9490c4080510a9876542310201422a61d950c84080504) e1h1TLLLRLR

private def e1h1TLLLRRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1537,2568,3136] 10 0x7652348651738206534258438726540142310b9876354210d9e482e61d94d084367910b9867354120ca6282e619d4d048329890a9876354210d85482a61d94d084361510a9867354120c29282a619d4d04830a490a9876354210ac4c82a61d94d0842b1310) e1Z) (e1U [63,584,897,1168,1346,2244] 9 0x1581c4a10185ccc95d0d58994594c905025aa1cd508427be20a98765432109e38026a19d4d080615c209a867534210853006a61d950c84215a20a987654320185280aa61d950c84279920a98765432106d5882a61d950c085b4604) (e1N e1Z (e1U [63,388,648,833,1218,2177,2320,3584] 2 0x6247052674176545626347531512430a9876453210ece182a61d914c843c5520) e1Z)) (e1U [63,449,578,644,1096,1552] 20 0x3750829641a07465868457483236546571223108b69714253068f4822da5d5080c5a2d048b69753240168740aa61d950c841a0d008b96715234067f281ee9a1508c058fc82a987654321067b202a61d950c8419dc20a9876543210673006dda60514c819bb20b769854032166ac22a61d950c84199b00a9876543210662882a61d950c84197a01a987654321065a482a61d950c841958a0a9876543210652182a61d914c8417a520a98764532105ad282a61d8d5084151320) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1568,2561] 6 0x423091867603758637585864654512423108b697523140e774122da5d08d4439bd02a9786542310e734022e59d484d039dc888b967425310e6f20aa61d950c8439cc80) e1Z) (e1U [63,449,578,644,1096,1552,2561] 14 0x56301978240376805627538654746541223108b697142530cb34822da5d5084c32bd048b697532410c3740aa61d950c8432ad007ba68142350a6f281ee9a1508c0695c82a9876543210ca7202a61d950c84328c20a9876543210c96482e619cd50482fb8a0b9876354210bc6182a61d914c842d9520a9876453210af1282a61d8d5084297320) (e1N e1Z (e1U [63,388,705,1346,1544,2128,2178,2305,2592] 0 0x276056470476256471645145331230) e1Z))) (e1U [63,449,578,1156,3584] 21 0x11c1a604c81d0c5a181c520c9d4e0d59150d948842a61d8d5084118920a9876534210462442a61d950c841189089b8672541303de2826e19d4904c0f78909b8675421303de222e61d8950c40f7860b98765243103de142e61d9508c40f78489a7682541302ed48269da14904c0bb5109a7685421302ed4226a1d85508c0ab4609a8765142302ad1426a1d95048c0ab448a97862543102ecc82a5e19490c40bb310a97865423102ecc22a619c550c80ab2a0a98675143202aca42a619d504c80ab288) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2184,2816,3088] 3 0x5d5815185d48d9d9c55d18d950d0884c2a61d8d508434d860a9876354210df58822a5d8950c07364a0) e1Z) (e1U [63,449,578,644,776,1104,3104] 2 0x645827397806453615475273563761232410a9876543210a9e806a61d950c84292601) (e1N e1Z (e1U [63,449,578,644,1288,1537,2128,3104] 1 0x5418de1815c41d960990dd15894910c8c42e5e194d0843cfb00) e1Z)) (e1U [63,388,648,833,1218,3073] 14 0x240615879074615346782656145374321530a89764523107b6882a25d9508c41eda10a89765423107a280aa61d914c841ed920a98765432107b6442a61d950c841e8902a98764532106f6282a61d950c841bd890a9876453210806182a61d950c8420185097a863524106c58825ea194c9041b16109a7863542106c548269e194d0841b1510) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,2177,2306] 7 0x409d981cd1611c9594858d5cd5084d021ae5c90d407b5e2086b97543102ed3812a61d950c843b2e00a9876543210e53082a61d950c84390a20a8976452310ebd882a61d914c843ad520) e1Z) (e1U [63,388,705,1346,2178,2568,3073] 10 0x5026740576203567427661573453141230a9876354210c36482a61d94d08430d910a9876354210aa6182a61d94d0842a985087a96254310c098821ea59490c43026108a976254301be12822a5d9490c06f8490a9786354210b3cc82a5e194d0842cf310) (e1N e1Z (e1U [63,449,578,644,1096,1296,1537,2144,2816,3200] 0 0x7154616751643767645843024252310) e1Z))))

private def e1h1TLLLRRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2184,2305,3584] 6 0x652704276505164826584573453411230a9876354210c4a182a61d94d0843128509a876354210cd12826a1d94d084334490a9786354210c5cc82a5e194d084317310) e1Z) (e1U [63,449,578,1540,2688,3073] 18 0x471863568047535364783279627545436201210ba6871543209ca482e9a1d450c8272910ba6875413209ca422ea1d8550c8250860ba876514320942142ea1d9504c82508489a6871543209a948269a1d450c826a5109a6875413209a94226a19c550c82694a09a8675143209a52426a19d504c82694889a8761543209091826a1d9450c82424509a876541320909122a5e18950c4227320a978652431089cc42a5e19508c4227308) (e1N e1Z (e1U [63,449,578,644,1096,1792,2128,3073] 4 0x65087127416515472734636546534022310b9876435210f2e882e9e188550c3ba920ba876215430ea62826a1d89450c3a54a0) e1Z)) (e1U [63,449,578,644,1288,3088] 12 0x652014879087415647518687357643654323210b769815432080ac82a5a1d50c8420fb00a987645321082e882a61d950c84206a019b6872315407fe482e619cd50481cb8a0b987635421072e182a61d914c841fc620a98765432107d580669da0548d017e4a09a7861524305f9182a59e05508c157320) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1537,2336] 0 0x3567814976510716654384634724322510) e1Z) (e1U [63,449,578,644,1096,2128,3104] 6 0x1408756805761269457783528364583242310b86a7530421bfac22e61d94d084338b00b9876534210bd680661a9d40d086fe710a9876543210ce1c02a61d950c842f5601) (e1N e1Z (e1U [63,449,578,644,1096,1296,1568,2816,3200] 0 0x28617374665737657426654541233210) e1Z))) (e1U [63,449,1537,2562,3136] 28 0x27548634387615058467365378284967352401210ba6871543204de482e9a1d450c8137910ba6875413204de422e9a1d50c48137904ba8671543204de282ea19d450c8137890ba8675413204de222ea19d50c481378849a6871543204b948269a1d450c812e5109a6875413204b942269a1d50c4812e5049a8671543204b92826a19d450c812e4909a8675413204b92226a19d50c4812e484a96871543204b4c82a5a1d450c812d310a96875413204b4c22a5a1d50c4812d304a98671543204b4a82a619d450c812d290a98675413204b4a22a619d50c4812d284a98761543204b0982a61d9450c812c250a98765413204b0922a61d950c4812c244) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2816,3200] 2 0x5127653416823678165742756540432130a9876354210e19882a61d94d084386610) e1Z) (e1U [63,196,328,656,800,1409,2626] 0 0x5406273880362476547655464561123320) (e1N e1Z (e1U [63,449,578,1092,1664,2184,2561,3088] 4 0x20567524676731539874642546514303210ba867251430f56482ea1d85490c3c08609a876254130f4d482a61d8950c43cf320) e1Z)) (e1U [63,449,578,1092,2184,3584] 12 0x705186307356185082716268344365674422310ba87625143080e482ea1d94850c203910ab8761523406fe182ae1d9448d01bf8509a78625413073d48269e194904c1cf5109a8762541307192826a1d94904c1c6490a978625431073cc82a5e19490c41cf310a9876254310718a82a61d9490c41c6290) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,3328] 4 0x63217588365151876234747565604422310a9876543210f06882e61d90d4843a98a09a876251430e79282a5e18950c4393320) e1Z) (e1U [63,449,642,772,1096,1552,2144] 6 0x4983615724567806757546395765421332108b6a7352401ba740aa5a1d50c48365d008ba67352041ba7212a619d50c84365c809a786541230d93006e61d8d508435da01) e1Z)))

private def e1h1TLLLRR : E19B.Tree :=
  e1N e1h1TLLLRRL (e1U [63,449,1602,2116,2184] 23 0x1950a1cd195ca014a0d245a1d0de195184c4822de98150c84dbd208b7a650432136f4426a1d950c840d6d008a97645321033b0822a5d950c840cec108a976543210313006e1e98150c84dbb20b87a650432136ec42a61d950c840d6b00a897645321033a882a25d950c840cea10a8976543210312806a61d914c84090920a9876543210242442a5e1950c8048f9028a7962543102e948229e59490c40ba5108a9762543102992822a5d9490c40a6490a87962543102e8c82a1e59490c40ba310a8976254310298a82a25d9490c40a6290) e1h1TLLLRRR

private def e1h1TLLLR : E19B.Tree :=
  e1N e1h1TLLLRL (e1U [63,449,578,3136] 54 0x1329876545783942168047639652947654353870210b86a70543211aac82e1a9d410c846ab10b86a75403211aac22e1a9d50c0846ab04b97865432101b6c02e299c150c846aaa0b8a675043211aaa42e299d500c846aa88b8a675430211aaa12e61d950c8406da80b987625431019a882e61d9490c4066a10b987654231019a822e61d950c84066a04b987654321017a806e9e18550c8052920ba78651432014a442e9e19504c8052908ba78654312014a412ea1d8550c80528a0ba87651432014a242ea1d9504c8052888ba87654312014a21261a9c150c846a720986a75043211a9c4261a9d500c846a708986a75430211a9c12a5e1950c8406d70098a670543211a9a826299d410c846a69098a675403211a9a226299d50c0846a684a98765432101b5a02a61d8950c4066620a9876524310199842a61d9508c4066608a9876543210199812a61d950c8405e6019a78615432014948269e19450c80525109a78654132014942269e1950c480525049a8761543201492826a1d9450c80524909a8765413201492226a1d950c48052484a97862543100d4c82a5e19490c4035310a97865423100d4c22a5e1950c84035304a98762543100d4a82a61d9490c4035290a98765423100d4a22a61d950c84035284) e1h1TLLLRR

private def e1h1TLLL : E19B.Tree :=
  e1N e1h1TLLLL (e1U [63,449,3584] 45 0x160d9c92641d5098e0c826151da099d51ce19950c8442e9a1c550c801c920ba687514320072442e9a1d504c801c908ba687543120072412e9a1d50c8401c902ba867154320072282ea19d450c801c890ba867541320072222ea19d50c4801c884ba86754321007220aea1d8550c801c860ba876514320072142ea1d9504c801c848ba876543120072112ea1d950c8401c8429a68715432007148269a1d450c801c5109a68754132007142269a1d50c4801c5049a68754321007140a6a19c550c801c4a09a8675143200712426a19d504c801c4889a8675431200712126a19d50c8401c4829a8761543200711826a1d9450c801c4509a8765413200711226a1d950c4801c4449a87654321007110aa5a1c550c801c320a9687514320070c42a5a1d504c801c308a9687543120070c12a5a1d50c8401c302a9867154320070a82a619d450c801c290a9867541320070a22a619d50c4801c284a9867543210070a0aa61d8550c801c260a9876514320070942a61d9504c801c248a9876543120070912a61d950c8401c242) e1h1TLLLR

private def e1h1TLLRLLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,642,772,1096,2128,3584] 5 0x1d509a10195e0c11d94a1d4d951d504c8c842e9a1c494d02e4920ba867125430b9228269a1c548d02e45209a867152430b91282e5e185148c2a0260) e1Z) (e1U [63,388,705,1346,2184,3584] 9 0x140c9e1819cc94055d8c991d2154d910448c2a61d914c84246920a987654321091a442a61d950c84237901a987635421079e182a61d94d0841e78508a9762543018ad2822a5d9490c062b490a97863542107bcc82a5e194d0841ef310) (e1N e1Z (e1U [63,388,705,1346,1544,2192,2305,2592] 0 0x60724042570465362516654315331240) e1Z)) (e1U [63,960,1089,1154,3076] 18 0x6875234970654432865875423267543486513210a8976254310536882a25d9490c414da10a8976542310536822a61d8950c414d920a9876524310536442a61d9508c414d908a986725430152a282a619d490c054a890a986754230152a222a61d8950c414a860a987652431052a142a61d9508c414a848a8976254310519882a25d9490c4146610a8976542310519822a61d8950c4146520a9876524310519442a61d9508c4146508) (e1N (e1N e1Z (e1U [63,960,1089,1154,2116,2184,3088] 4 0x754670465384265263854754864571233210b8976251043e32882e61d894410f8c920a8976254310e31882a61d8950c438c520) e1Z) (e1U [63,194,324,648,1296,1601,2433] 5 0xd0061d941d948095d99455c6188850cd0269e194d0482e5c20a9876543210b96882ea1d8d50842a68608a967245310a39282a1a5c9504c28e320) (e1N e1Z (e1U [63,449,578,1156,1544,2320,2592,3136] 0 0x76548076146074343756543547631252210) e1Z))) (e1U [63,449,578,1092,2184] 41 0x1cd58661125cd58608261459521d90d95d9088c4261a9d50c840f8f0087ba60543212f78821ee99410c84bde1087ba65432102f3806a61d950c840f7e008b6971532403db4822da5d44c900f6d108b6975432013d740a6e1d95084c0f4d009b8763521403cf0826e1d94c8500f3c109b8765421303cb006e1a5c54d080f6b20b86975134203dac42e1a5d50c084f5b04b98765423103d2c02e61d8d49040f3a20b98765324103ce842e61d9508c40f2a01ba8762514302c6482ea1d94850c0b1910ab87615234026a182ae1d9448d009a850986a7054321361c8261a9d410c84d8710986a754032135dc22a5e1950c840ea70098a670543212d5a826299d410c84b5690a98765432103a5a02a61d8d50840e3620a987653421038d842a61d950c840dd6019a78625413027148269e194904c09c5109a87625413026d2826a1d94904c09b490a9786254310270c82a5e19490c409c310a987625431026ca82a61d9490c409b290) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2576,3104] 0 0x4506817084567046556823372466542313210) e1Z) (e1U [63,960,1089,1154,1284,1544] 10 0x763421a5986513256547127614532576432100a98764532109f7082a61d950c8427dc10a68794502139f28829a1e550084e7ca10a96784530129f2482a59e150c04a7c910a98674532019f2282a619d50c8067c890a98764532109f2182a61d950c8427c850) (e1N e1Z (e1U [63,388,706,1345,1544,2128,2177,2816] 3 0x9c59c5951d099851d49915950cc84c1e2699508c43d2c20789a6542310f4700a2a5d8950c43bc4a0) e1Z)) (e1U [63,705,1346,2116,2178,2305] 22 0x10762604357832574878146623554654321087ba62543108838821ee99490c4220e1087ba6542310883822a25d950c8421de008a79635420158b08229e594d080562c108a79654320158b022a25d8d5084162a20a897653421058a842a25d950c84162a0887a962543108218821ea59490c420861087a965423108218222a5d8950c05d44a08a9765243017512422a5d9508c05d4488a8796254310750c82a1e59490c41d4310a8796542310750c22a61d8950c418e1a0a9876524310638642a61d9508c418e188) (e1N (e1N e1Z (e1U [63,388,648,833,1218,1296,1568,2177] 2 0x5268713961582664771345744321350a8976452310ea280aa61d950c843a8902) e1Z) (e1U [63,449,578,644,1096,2192,3328] 7 0x14051ce0409d2141a1d0d095d1595a188cc842e619d0d448322a20b9867534120c02806ea1d84950c2c5860a9876453210c89882a61d950c843006019a867152340b15282a61d8d50842a3320) (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,2816,3200] 1 0x945d9461d95850e18995d1d4c11088c42a61d914c843d7520) e1Z))))

private def e1h1TLLRLLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1544,2576,3104] 0 0x3607548605318705674825452737642143210) e1Z) (e1U [63,388,705,1346,2568,3088] 8 0x4502638305476042561567642736541721309a78634520178a48269e194d0841e0901a987635421078a282a61d950c805e0882a98763542108361821ea58950c42406208a9762453017b9282a1e58950c41ee320) (e1N e1Z (e1U [63,388,706,1345,1544,2177,2320,2592] 1 0x141c501059c115dc54dc9950c8d8c8501e2699148c43c8c02) e1Z)) (e1U [63,449,578,644,1096,3088] 15 0x1901d460a601d14595c6509e0d8d951950c88c42dda60550c81eeb20b76985403217a6c22a61d950c841e4b00a987645321076e882a61d950c841d2a01a987645321072e482a61d914c841c28a0a98764532106de18261a9c14d085b2720a98765432106a9c02a61d914c8419d620a987654321063180669e189450c17e5209a8762514305c5282a61d8d5084157320) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2208,3328] 2 0x50721680658714167785253765434242310b9867453120e5a806a61d950c84396601) e1Z) (e1U [63,388,705,1346,2184,2320,2592] 1 0x1015d8215d88d91c55d151598d50c8448c2a61d950c8432cc01) (e1N e1Z (e1U [63,449,578,644,1096,1168,1568,2561,3328] 0 0x708162374606543267546645541233210) e1Z))) (e1U [63,449,578,1540,2688] 31 0xd1c594a256018a51dce1924ca18951cd50d8048426da1c550c813bd209b6875143204ef4426da1d504c813bd087b6a95432014cb40aa61d950c8413ad007ba9605432135b181eea59410c84d6c507ba9654032135b122a61d950c84139c40a98763542104e3082a61d94d084138c10a98765432104e3022a61d950c84137c01b978625431044a482e5e19490c4112910b978654231044a422e61d8950c40ec860b98765243103b2142e61d9508c40ec848a978625431043d482a5e19490c410f510a978654231043d422a619c950c410e4a0a9867524310439242a619d508c410e488a9876254310399182a61d9490c40e6450a9876542310399122a5e18950c40c9320a9786524310324c42a5e19508c40c9308) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1537,2568,3328] 10 0x74265386174870546426356354358701322109b768254130dfa2826dda14904c37e890b9876253410dd6182e61d948d043758509a876154230c3d1826a1d94508c30f450a9687154320d84c82a5a1d450c8361310a9867154320c2ca82a619d450c830b290) e1Z) (e1U [63,449,1602,2116,2184,2320,2561] 5 0x990d59ca018dc9459cde115915144c482a61d950c842b3c208a796245310aad4822a5d8950c42ab4a0a8796245310a58c82a25d8950c42962a0) (e1N e1Z (e1U [63,449,578,772,1160,1537,2688,3136] 4 0x51346780517675134686245467520432310b9687354120f42482e5a1d4d0483d0910a9687354120ec5482a5a1d4d0483b1510) e1Z)) (e1U [63,449,578,1092,1544,2192] 16 0x346179858745366027485937236547342125108b697135240903481edaa14d080632d029a8765431208ff4026a1d950c4823ec209a8765431208f7006e1a5c4d508240b20b76a85340218cac12a61d950c8423fb00a98765432108fa882a61d950c8423da01a98765432107fe482ae1d8494d01b78609a7862541306594826a1d89504c1954a0a9786254310658c82a61d8950c41952a0) (e1N (e1N e1Z (e1U [63,449,578,772,1096,1168,2208,2561] 2 0x650873110457807656734645546423223107b689423510eff40a6a1d94850c3bed00) e1Z) (e1U [63,449,578,644,1096,2816,3073] 10 0x7412568570481671462483553646573022310b9867354120cf2282e619d4d04833c890b9876354210cde182e61d94d084337850a9876453210cc1882a61d950c843306109a786251430b9d48269e194850c2e75109a876251430b392826a1d94850c2ce490) e1Z)))

private def e1h1TLLRLL : E19B.Tree :=
  e1N e1h1TLLRLLL (e1U [63,449,1538,2624] 43 0x10dd9460a581c8e56161098de6091d50c98e51940441edaa4150c8471d207b6a95043211c7441edaa5500c8471d087b6a95430211c7412a5e1950c8407bd007ba690543211c7281ee9a5410c8471c907ba695403211c7221ee9a550c08471c84a98765432101ef2026a1d8950c407ac209a8765243101eb0426a1d9508c407ac089a8765432101eb0126e1d950c84077c01ba6871543201b2482e9a1d450c806c910ba6875413201b2422e9a1d50c4806c904ba8671543201b2282ea19d450c806c890ba8675413201b2222ea19d50c4806c8849a68715432019d48269a1d450c80675109a68754132019d42269a1d50c480675049a86715432019d2826a19d450c80674909a86754132019d2226a19d50c480674849a8761543201991826a1d9450c80664509a8765413201991226a1d950c48066444a968715432018cc82a5a1d450c8063310a968754132018cc22a5a1d50c48063304a986715432018ca82a619d450c8063290a986754132018ca22a619d50c48063284) e1h1TLLRLLR

private def e1h1TLLRLRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,3328] 5 0x141a085c1451d9099c95d8595d4cd084d02a25d9508c42eea20a8976542301bb680aa61d950c8433b8a0a9876543210cea206a25d9148c434e620) e1Z) (e1U [63,449,642,1092,1792,2624] 17 0x1582461d09d0c5a059d50c951d50d99520c088422e59c5508c277ca08b9675142309df2422e59d5048c277c88a98675432109db2026a1d8d5048275c209a8765341209d70426a1d950c48275c089a8765431209cf006a5e18d5084270920a97865342109c2442a5e1950c84270908b986725431092e282e619d490c424b890b986754231092e2226a19c5508c1ab4a09a8675142306ad2426a19d5048c1ab488) (e1N e1Z (e1U [63,388,648,833,1218,2177,2306,3584] 4 0x1276046157572625661735434521430a9876453210eca182a61d950c843b2850a9876453210f11482a61d950c843c4510) e1Z)) (e1U [63,196,328,592,897,3138] 6 0x306582747504368228597246357465114320b789652341057a882e5e19508c415e920b987654321057a2829e25948d0415e620a9786542310579482a61d950c8415e4a0) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1537,3200] 4 0x6751482906174167435256748535224310a9876543210e66882a5e19508c4396920a9876543210e4e182a5e19508c438f520) e1Z) (e1U [63,388,705,1346,2184,2305,2576] 5 0x1d949195cca0055d899dd14d590d0448c2a61d950c8430ec20a9876354210a5a182a61d8d50843036209a876354210be9282a5e18d50842bb320) (e1N e1Z (e1U [63,449,578,644,776,1104,1537,2144,3200] 0 0x64851701347614375754652235623410) e1Z))) (e1U [63,388,705,1346,2120] 28 0x6092415875073184732846164565745463213078ab60534124ab881e2ad940d0492ae1087ba65430214a7812a61d950c84128e008b96715430245f2822e59d450c0917c909a87654320145320269e1914c804bac209a7865432012eb04269e1950c840b9c01b869715432045ec82e1a5d450c8117b10a9786543210452c02a61d914c840baa20a98765432102ea842a61d950c804b9a029a78645320129a48269e1950c804a69109a786543210296406a61d914c840a68a0a987654321029a242a61d950c804a5882a9876354210455882a61d94d0841156109a8763542012d52826a1d94d0804b5490a97863542102d4c82a5e194d0840b5310) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2184,2816,3073] 6 0x672560247531587762545653643411230a9876354210d22182a61d94d084348850a9876354210de9882a61d94d08437a6108a976254310cd12822a5d9490c4334490) e1Z) (e1U [63,449,578,644,776,1104,2208] 8 0x5640192877084316918456377426543225310a6987543210a9b806a61d950c842a5e00ab678234051a934126da1cc91406a4d02a9876543210a8f402a61d950c842a2c01b9867453120a42806a61d950c84290601) (e1N e1Z (e1U [63,388,648,833,1218,1296,2208,3584] 1 0x15d88605d5898dd8945dd0d90cc8550269e194d0807c5902) e1Z)) (e1U [63,449,578,644,1792,3080] 13 0x15d80920e49cd9521c611a0c951d614d9040c842e61d8d5084228a20b98765342108a2842e61d950c8421ba01b968735421083e482e5a1d4d08420f910b9867354120792282e619d4d0481e4890b9876354210792182e61d94d0841e4850a98673541206a9282a619d4d0481aa490a98763542106a9182a61d94d0841aa450) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,1537,2144] 4 0x602385179057158716784746565443223107b968432510eb720a6a1d94850c3acc80b7698451320eb6c22a5e1950c843acb00) e1Z) (e1U [63,449,578,644,1096,2561,3200] 13 0x821d459d9056240559ce611a115518d088c42e61d8d5084358920b9876534210d62442e61d8d50842f6860b9876534210bda1429da60550c8350720a7698514320d41c42a61d950c84346700a9876453210ca5882a61d950c84329610a9876453210b9d482a61d950c842e7510a9876354210aa0c82a61d94d0842a8310) (e1N e1Z (e1U [63,449,578,772,1096,1664,2192,2592,3073] 0 0x706520376147665342476564413522310) e1Z))))

private def e1h1TLLRLRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1537,2568,3088] 7 0x18c1d5214059c14e18921cd9d0a1194850c842a5e18d5084370920a9876354210dc2282a61d8d508436d8609a786245130c254826a1d89144c3094a0a9786254310c24c82a61d8950c43092a0) e1Z) (e1U [63,449,578,1540,2568,3073] 16 0x807264342071860457632765653874365513210ba6871534209a2482e9a1d44d08268910ba8671534209a2282ea19d44d08268890ba876153420906182ea1d944d082418509a6871543209a148269a1d450c82685109a8671543209a12826a19d450c82684909a8761543209051826a1d9450c8241450b9786253410888c82e5e1948d04222310b9876253410888a82e61d948d04222290) (e1N e1Z (e1U [63,388,705,1346,2120,2192,2336,3584] 0 0x65463741542365767845865401232130) e1Z)) (e1U [63,449,578,644,1288,2576] 16 0x5076234980481963774563654628553471232108b769152340837281ee1a9508c0609c82a98675431208332022de585490c20dc607b8a6542031827112a61d950c8420cc40a987654321082f082a61d950c8420ac01b96873452107de482e619cd14481968a0b987634521065a182a61d914c841f9620a98765432107cd806a619cd504817e4a0a98763542105f9182a59e05508c155320) (e1N (e1N e1Z (e1U [63,449,1602,2116,2184,2320,2561,3104] 0 0x64073560536727613436764524513120) e1Z) (e1U [63,388,648,833,1218,1296,3584] 5 0x1410e1c8654c5dc94c99c5958d5d90850c269e194d0807539209a786534201d4240aa61d950c843538a0a9876543210d42206a61d950c8434e860) (e1N e1Z (e1U [63,388,648,833,1218,2128,2177,2336,3584] 0 0x274045627516745662734315612430) e1Z))) (e1U [63,388,705,1346,3584] 17 0x114205e5881505a009d160595d099d94d0c84c269e18d50805039209a78653420140e44269e1950c805039089a78654321040a406a61d8d50841038a0a987653421040e242a61d950c84103888a987654320140a20aa61d8d5084128860a98765342104a2142a61d950c841288488a9762543013652822a5d9490c04d94908a976542301365222a1e58950c40d9320a8796524310364c42a1e59508c40d9308) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1792,2561,3136] 9 0x10049a1e0c519d05599c94d50d9d90d4c08842e5e18950c4382920b9786524310e0a442e5e19508c4382908ab867154230de2282ae19d4508c378890ab867541230de2222a619c550c83462a0a9867514320d18a42a619d504c8346288) e1Z) (e1U [63,388,648,834,1217,2305,2576] 7 0x1018c9e1c160c9994c518995cd5054490c2a61d950c842d2c20a9876543201b3f00aa61d914c842be8a0a9876543201aea20aa61d914c8428c860a7986452310b1d882a5e1914c842c6520) (e1N e1Z (e1U [63,449,578,1092,1544,2128,2688,3328] 2 0x127537428543567287536352456604132109a876254130f31282a5e18950c43cc320) e1Z)) (e1U [63,449,578,1156,1544,2128] 18 0x3560897128065740743685274336547354122107b69813425097b4822da9d490c065bd029a8765431209774026a1d950c4825cc209b876524130963006e1a9c0d1485eeb20b86a75340217b6c12e5e19490c424fb00b8a67035421606a82e61d9490c424aa80b98763254108fa882e61d9490c422fa01ba78621543072e482ea1d88550c1c28a09a8762541307dd4826a1d85508c194460a9786254310724c82a619c550c81952a0) (e1N (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2306] 7 0x1c2145894c5a1891c9c591d4cd1084d419e6a08d1443b9e20679a8534210ed3812a61d950c843c4e009a786534201e7f082a61d950c8439fa20a9876543210eb6182a61d950c843a8620) e1Z) (e1U [63,449,578,644,1288,1537,2576] 13 0x15d80d0a2411da04159158c9cd5a14c4c90841ee1a8508d42aeca07b86a542301aa720aa619d50c48361c807b8a6142530abb181ee2995080c6a9c44a9876543210d87102a61d950c84360c20a9687453210d76482e619cd14483258a0b9876345210c96182a619cd50482d54a0a9876354210b55182a59e05508c291320) e1Z)))

private def e1h1TLLRLR : E19B.Tree :=
  e1N e1h1TLLRLRL (e1U [63,449,578,644,3073] 35 0x14c11d86606240d15d821d8d8916494dd4dd890842dda60550c80d7b20b769851432035ec42dda61504c80d7b08b987654321034ac02e61d8d50840cba20b987653421032e842e61d950c840cba08b98763542102da482e61d94d0840b6910b98765432102da422e619cd50480a28a0b986753412028a242e619d50c480a2888b987635421028a182e61d94d0840a2850b987654321028a1229da60550c80d7720a769851432035dc429da61504c80d7708a9876543210349c02a61d8d50840cb620a987653421032d842a61d950c840cb608a98763542102d9482a61d94d0840b6510a98765432102d9422a619cd50480a24a0a9867534120289242a619d50c480a2488a9876354210289182a61d94d0840a2450a9876543210289122a61d8d508408c320a9876534210230c42a61d950c8408c308) e1h1TLLRLRR

private def e1h1TLLRL : E19B.Tree :=
  e1N e1h1TLLRLL (e1U [63,449,578,1664] 50 0x643802a9517275431897831659658432645654302109b6871543201c74826da1d450c8071d109b6875413201c74226da1d50c48071d049b6875432011c340aa61d950c8406fd008b9761543201bb1822e5d9450c806ec508b9765413201bb1222e5d950c4806ec44a98765432101b7102a61d8950c406cc20a98765243101b3042a61d9508c406cc08a98765432101b3012a61d950c8406bc01b76981543201aac82dda61450c806ab10b76985413201aac22dda6150c4806ab04a98765432101a6c02e61d8950c4063a20b987652431018e842e61d9508c4063a08b987654321018e812e61d950c8405ca01b9786254310152482e5e19490c4054910b9786542310152422e5e1950c84054904b986725431014a282e619d490c4052890b986754231014a222e619d50c84052884b987625431011a182e61d9490c4046850b987654231011a122e61d950c84046844a9786254310135482a5e19490c404d510a9786542310135422a5e1950c8404d504a9876254310105182a61d9490c4041450a9876542310105122a61d950c84041444a97862543100c4c82a5e19490c4031310a97865423100c4c22a5e1950c84031304) e1h1TLLRLR

private def e1h1TLLRRLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1288,2576,3104] 1 0x14805da041d5a101d590e1d9d1558d0d08c842a61d950c84360601) e1Z) (e1U [63,449,578,1156,1544,2320] 14 0x3708194657046580425863654583764272123107ba8603524173b1826a1d950c48267c409a86754312099b0826dda14904c25fc01b7a6803542173aa82a619d50c84267a80a987654321099a882e5e19490c425fa01ab76812534072e282e9e184950c1cb8609a6781542307254826a1d85508c196460a9687154320724c82a619c550c81962a0) (e1N e1Z (e1U [63,449,578,644,1096,1537,2576,3328] 4 0x60247580165805665742345747631422310a9876453210f1a282a61d914c843c1860a9876453210e85282a5e18950c4399320) e1Z)) (e1U [63,449,578,644,776,1552] 22 0x5076418329a82049736652356597437561432109b6781523405a74826d9e15080c568d049b6875423015a340aa59e15048c167d009b8671542305a72826dda15008c568c889b8675432015a320aa619d50c48167c809b8761543205a71826de19500c8568c489b8765430215a3112a61d950c84167c40a987654321059b082a61d950c84165c01a9876543210592882e61d950c8415fa01b9678451230556482e619d14c481558a0b9876453210556182a59e11448c151520a9867453120545282a61d914c84151460) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1184,3328] 2 0x4692158778614615572686573432543210a9876543210e46806a61d950c8438f601) e1Z) (e1U [63,388,648,833,1218,2177,2320] 9 0x1811c8e1410dca051d994c98dd945448d021aa5c94d04319e2086a97543120c63812a61d950c84317e00a9876543210c5b082a61d950c842bba20a8976542310aea80aa61d914c842d8860a8976452310bf9882a61d914c842f4520) (e1N e1Z (e1U [63,960,1089,1154,1284,2120,2192,2592] 0 0x70643065463571376255726137621513240) e1Z))) (e1U [63,449,578,1156,1537] 45 0x5d96508e2921945c11d96148e58de150d9cc8841eda245508c0ffd207b6895142303ff441eda255048c0ffd087b6895432103ef40a6a19d50c4810ad007ba86154230297181eea194508c0a5c507ba865412302971226a1d950c48109c409a8673541204230826a19d4d048108c109a867543120423022dda60550c80ffb20b76985143203fec42dda61504c80ffb08b76985431203eec12a61d950c8410ab00b7a68154320296a82de9a1450c80a5a90b7a68541320296a22a619d50c84109a80a9876354210422882a61d94d084108a10a9876543210422822a61d8d5084107920a987653421041e442a61d950c841079089a8673541203ca2826a19d4d0480f28909a8675431203ca222a61d8d50840f2860a98765342103ca142a61d950c840f28489a7682541302bd48269da14904c0af5109a7685421302bd4226a1d85508c0964609a8765142302591426a1d95048c096448a97862543102bcc82a5e19490c40af310a97865423102bcc22a619c550c80962a0a9867514320258a42a619d504c8096288) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2184,2816] 7 0x142051d818e05c59d60d51d9c9955188d08c426a1d914c4837cc209a876543120df30426a1d950c48378c01ba876152430ce6182ea1d94490c3398509a786254130d0948269e194904c342510) e1Z) (e1U [63,960,1089,1154,2116,3328] 9 0x11a0dc95d50d8594a61849d51c9165159c0448c2a25d8d5084286a20a8976534210a1a842a25d950c84286a08a9876354210a12282a61d94d084284890a9876543210a12222a25d8950c4281620a8976524310a05842a25d9508c4281608) (e1N e1Z (e1U [63,449,578,644,1096,1792,2576,3200] 2 0x40236781374656467532347646551022310a9876453210f52482e61d8d14843cc860) e1Z)) (e1U [63,449,578,644,1544,3073] 19 0xd505a61c19cd255d94d099621c8d4e18850842dda60550c81bdb20b76985143206f6c42a61d950c84227b00a987645321088a882a61d950c84222a10b987635421082a482e61d94d08420a910b986735412076a282e619d4d0481da890b987635421076a182e61d94d0841da850a98763542107ed482a61d94d0841fb510a9867354120671282a619d4d04819c490a9876354210671182a61d94d08419c450a9876354210594c82a61d94d084165310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,2336,3584] 0 0x60587137615803715654354774342322610) e1Z) (e1U [63,449,578,644,1096,2320,3104] 3 0x1e15059141c4a1a05d520dd94d0914c988c42e61d94d084357a01a9786543210d05c02a61d950c84305601) (e1N e1Z (e1U [63,449,578,644,1096,1552,2144,2816,3073] 0 0x734614073245636275653445502162310) e1Z))))

private def e1h1TLLRRLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,648,833,1218,2192,3328] 4 0x647238714683265437266553475121340a8976542310cda882a25d9508c0734a02a9876453210cee182a25d9148c4353620) e1Z) (e1U [63,449,578,1537,2564,3080] 16 0x840356705416877054642365237986753213210b97862543109a2482e5e19490c4268910b98762543109a2282e61d9490c4268890b9876254310906182e61d9490c4241850a9786254310985482a5e19490c4261510a9876254310985282a61d9490c4261490a98762543108cd182a61d9490c4233450a9786254310858c82a5e19490c4216310a9876254310858a82a61d9490c4216290) (e1N e1Z (e1U [63,388,705,1346,2184,2320,2562,3073] 4 0x6550184702376465546365434122130a9876354210e761821ea58950c43c76208a976254301e91282a1e58914c43a4320) e1Z)) (e1U [63,449,578,644,1096,3584] 12 0x706183529073561867185245385364478422310a987645321073e482a61d950c841cf910a987645321071a282a61d950c841c6890a98764532106fe182a61d950c841bf850a9876453210609482a61d950c84182510a98764532105d5282a61d950c84175490a9876354210570c82a61d94d08415c310) (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2192,2592,3073] 0 0x6230784247658265751665451431230) e1Z) (e1U [63,449,578,644,1096,1792,3200] 7 0x15c04e6189c9855059cd096099d595100cc842a61d914c8434ba20a9876543210d2e842a61d950c84346a01a9876453210d0a482a61d950c84342910a9876453210ce6182a61d950c84339850) (e1N e1Z (e1U [63,388,648,833,1218,1296,2208,2562,3073] 0 0x47620418247625633576531321540) e1Z))) (e1U [63,449,578,1664,3073] 33 0x19e00e5450dd505a21c4d150a5588d9d5950c80842ddaa0550c8126b20b76a851432049ac42ddaa1504c8126b08b76a854312049ac12a61d950c8413cb00b98762543104de882e61d9490c4137a10b98765423104de822e61d950c84137a04ba687154320476482e9a1d450c811d910ba687541320476422e9a1d50c4811d904ba867154320472282ea19d450c811c890ba867541320472222ea19d50c4811c884ba8761543203ea182ea1d9450c80fa850ba8765413203ea122ea1d950c480fa8449a68715432044548269a1d450c81115109a68754132044542269a1d50c481115049a8761543203ad1826a1d9450c80eb4509a8765413203ad1226a1d950c480eb444a9786254310348c82a5e19490c40d2310a9786542310348c22a5e1950c840d2304) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2576,3104] 0 0x5068712046588365742763576473583412210) e1Z) (e1U [63,449,578,644,1096,1168,1568] 8 0x453607a9812576804678642745865412332107b689423051afb411eda610c9406bed029a876521430af74026a1d94850c2bcc01b7689405231afac42dda61140c86beb08a9876543210af6c02a61d950c842bca01) (e1N e1Z (e1U [63,449,642,772,1096,1552,2624,3104] 0 0x60821740725646727546534726335143210) e1Z)) (e1U [63,449,578,1092,1664,2561] 23 0xdd821065605d5191459c98d650de09950808c422da5c5508c253d208b69751423094f4422da5d5048c253d088b69754321094b40aa61d950c84251d00a9876354210943082a61d94d084250c10a9876543210943022a61d8d508424e920a987653421093a442a61d950c8424e908a9876354210926282a61d94d084249890a9876543210926222e61d8950c422e860b98765243108ba142e61d9508c422e8489a7862541306a548269e194904c1a95109a7865421306a5422a5e18950c41a7320a978652431069cc42a5e19508c41a7308) (e1N (e1N e1Z (e1U [63,388,648,834,1217,2128,2305,3104] 1 0x1409d98150dd1ca0995854d944d084d02a61d950c80794882) e1Z) (e1U [63,584,897,1220,1538,2370,3073] 7 0x14859c04dd88d509918ddd590d48502e5e1914c84315a20b9786543210c56842e5e1950c84314a04b9876453210bbe282e61d950c842ef8909a687354210d4548269a1d4d084351510) e1Z)))

private def e1h1TLLRRL : E19B.Tree :=
  e1N e1h1TLLRRLL (e1U [63,960,1089,3200] 25 0xd961ca4521d950c85a51d550c625cc551921d8c04829e618550c8088a20a79865143202228429e619504c8088a08a79865431202228129e61950c84088a02a9786154320222482a5e19450c8088910a9786541320222422a5e1950c48088904a978654321022240aa61d8550c8086860a987651432021a142a61d9504c8086848a987654312021a112a61d950c84086842a79861543202118829e619450c8084610a79865413202118229e61950c48084604a798654321021180aa5e18550c8084520a9786514320211442a5e19504c8084508a9786543120211412a5e1950c84084502) e1h1TLLRRLR

private def e1h1TLLRRRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1537,2816,3080] 10 0x6342857650237851634527782465741043210b9867354120d16282e619d4d048345890b9876354210d16182e61d94d084345850a9687354210d89482a5a1d4d084362510a9867354120c3d282a619d4d04830f490a9876354210c3d182a61d94d08430f450) e1Z) (e1U [63,449,578,1156,2561,3080] 19 0x181e05505c151a011961cc9214995d20d88cc842e9a1c550c825f920ba68751432097e442ae19c54c9023d8a0ab8675132408f6242ea1d8550c822f860ba8765143208be1421daa4550c81c4720876a9514320711c42a61d950c84272700a98763542109a1882a61d94d0842686109a76825413082948269da14904c20a5109a8761542307691826a1d94508c1da450a9786254310818c82a5e19490c4206310a9867154320748a82a619d450c81d2290) (e1N e1Z (e1U [63,449,578,644,1096,1552,2144,3073] 2 0x80627514067565478753275348634122310b86a7350421e82c22a61d950c843cbb00) e1Z)) (e1U [63,449,578,644,1096,2192] 25 0x1a100a5c55420c525dc51a5a14c9519194c88c429da6150c841c7f0096b870543216138825ae1d50c84183e01a987654321071b8026da1c4c9501c5d20ab6785230417134126da1d4c9005c4d02a987654321070f402a61d950c841c2c20a9876543210707006dda245148c1b2b20b76895402316c6c22e619d4d0481a5b00b9867435120656882e619d4d048186a01b98674351205f2482e61d8d148416e860a76981543206c9c829da61410c85b1710a9876543210695c02a61d914c84195620a9876543210619806a61d914c8417c520a98673541205b9282a61d8d5084153320) (e1N (e1N e1Z (e1U [63,388,706,1345,2120,2192,2336,2561] 1 0x159c18e1c51c8d9591515d951048c84c269e1914c8439dc02) e1Z) (e1U [63,388,648,833,1218,2192,2336] 4 0x504768370164384526357653765212134076b98543012c67812a61d950c84336e00a9876543210c7b006a25d9508c06bea02) (e1N e1Z (e1U [63,388,705,1346,2120,2178,2320,2592,3073] 0 0x630746106547546652475521432130) e1Z))) (e1U [63,449,578,1537,2564] 41 0x161c090da40905da61c19510c994d961161cc4c841edaa45508c0d0d207b6a9514230343441edaa55048c0d0d087b6a954320131b40aa5e1950c8412dd007ba69154230343281ee9a54508c0d0c907ba69541230343221ee9a550c804c6c82a98765432104b7201eea58550c808fc607ba9651432023f141eea59504c808fc48a98765432104b3102a61d8d508412bc20a98765342104af042a61d950c8412bc08b9786254310432482e5e19490c410c910b9786542310432422e61d8950c410c8a0b9876524310432242e61d9508c410c888b9876254310392182e61d9490c40e4850b9876542310392122a5e18950c4108520a9786524310421442a5e19508c4108508a9876254310421282a61d9490c4108490a9876542310421222a61d8950c40de460a9876524310379142a61d9508c40de448a97862543102f8c82a5e19490c40be310a97865423102f8c22a61d8950c40be2a0a98765243102f8a42a61d9508c40be288) (e1N (e1N (e1N e1Z (e1U [63,644,833,1218,1288,2177,2320] 8 0x2053678745685416065426573841431230679a8253410bc388225e99508c437ae007a896452310c930829e61914c84303a20a7986543210c0680aa61d914c8435a860789a6253410d59882a61d8950c42f41a0) e1Z) (e1U [63,388,705,1346,2120,2192,2592] 2 0x4278550283670714976545464353161230a9876543210aaf006a61d950c84296901) (e1N e1Z (e1U [63,449,578,644,1288,1552,2144,3073] 1 0x18c21d45c0d94115d51d994d1d9108488c42e5e18d50843d3b00) e1Z)) (e1U [63,584,897,1218,1552,2372] 6 0x580723460627436543561465265113240a98765432107c7082a61d950c841ecc01a98765432108b2882a61d950c80621a02b9876453120856282a5e1914c841b5520) (e1N (e1N e1Z (e1U [63,388,648,834,1217,2128,2208,2305] 3 0x10099d821d44d509cc999591544c84d021ae5d50c483b9e04a9876543210ee3802a61d950c80795c02) e1Z) (e1U [63,449,578,644,1096,2576,3104] 2 0x3067458805631945678756268347252142310a9876543210d29c02a61d950c84309601) e1Z)))

private def e1h1TLLRRRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2128,2592] 5 0x1815205d40d1e0e15d9da10909d8d948c490422da9d4d0806bbd02a9786543210dcb4022e99d4d0806bbc82a9876543210dcb2026e1d94904c36dc01) e1Z) (e1U [63,449,1602,2180,2568,3328] 8 0x87460714650756346524734564365312210a98762543108aa182a61d9490c422a8508a97625431095d2822a5d9490c4257490978a625340195cc825e29948d00657310a8976254310918a82a25d9490c4246290) (e1N e1Z (e1U [63,388,648,833,1218,2128,2208,3328] 1 0x915d95058de11d9894d955d804c84d02a25d9508c07b8a02) e1Z)) (e1U [63,449,578,644,1288,3584] 12 0x57623189038157671568436524765684423210a968745321080e482a5a1d50c84203910b986735412073e282e619d4d0481cf890b987635421073e182e61d94d0841cf850a9867354120609282a619d4d048182490a9876354210609182a61d94d084182450a9678154230570c82a59e14508c15c310) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2177,2320,2592] 0 0x60723307524867551662375614512430) e1Z) (e1U [63,449,578,644,1096,2128,3328] 7 0x1d05961c09461920595609d8d95194c908c42e61d90d48431da20b9876534210bde806ea1d88550c2c58a0a9876453210c75882a61d950c842f76019a876251430b15282e5e18914c429d320) (e1N e1Z (e1U [63,449,578,644,1096,1296,2144,2816,3200] 1 0x194c5d85d4d45e0e15994d1d8108908c42a61d950c843d7601) e1Z))) (e1U [63,449,1538,2624,3200] 20 0x84165377635248056347954326267897853402110ab6781543204f6482ad9e1450c813d910ab6785413204f6422ad9e150c4813d9049a6781543204e9482699e1450c813a5109a6785413204e9422699e150c4813a5049a8761543204e51826a1d9450c81394509a8765413204e51226a1d950c48139444a96871543204e8c82a5a1d450c813a310a96875413204e8c22a5a1d50c4813a304a98671543204e4a82a619d450c8139290a98675413204e4a22a619d50c48139284) (e1N (e1N (e1N e1Z (e1U [63,208,800,1345,1666,2436,2632] 0 0x126534653176244162634321550) e1Z) (e1U [63,449,578,644,1096,1296,2144] 9 0x6100e5d941cd9615059e60dd94d1948908c421ee98d49042a6e01a9876543210b7f8022e99cd09406dec829a876521430b7720269e194850c2dcc01b86a7350421b7ac22a5e1950c842ddb00a9876543210b72806a61d950c842d3601) (e1N e1Z (e1U [63,449,578,1092,1664,2184,2576,3104] 0 0x40567547163457898267562465421303210) e1Z)) (e1U [63,388,833,1218,2177,2562] 22 0x1207658503764802476654751848353421307b6982543017af481eda61490c05ebd107b6985423017af4226a1d950c80652d009a87635420175f0826a1d94d0805d7c109a87654320175f022a5e18d5084192920a978653421064a442a5e1950c84192908a9876354210752182a61d94d0841d4850a9876543210752122a25d8d508425a620a8976534210969842a25d950c8425a6089a7863542017a148269e194d0805e85109a7865432017a1422a25d8950c418a2a0a8976524310628a42a25d9508c418a288) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1537,2192,2592] 3 0x15d90a0e1c594196091d95d19144d088c42ad9e508c543c8d048b697532410f1f40aa61d950c843c6d00) e1Z) (e1U [63,449,578,644,1288,1552,3073] 9 0x191426049c1d1581d154da09d90d950c48c842dda60550c829fb20a9687543210daac02a61d950c84368a209a678541230d92482a619d50c4835b8a0a9876543210d6e18269da0548d02d94a09a786152430b65182a59e05508c298320) e1Z)))

private def e1h1TLLRRR : E19B.Tree :=
  e1N e1h1TLLRRRL (e1U [63,449,578,644,3584] 21 0x25d4d09a1582109ce6119d4c9a5c9d5194d04c842e61d8d50840bb920b98765342102ee442e61d950c840bb908b98673541202ae282e619d4d0480ab890b98675431202ae222e61d8d50840ab860b98765342102ae142e61d950c840ab848a98763542102ed482a61d94d0840bb510a98765432102ed422a619cd50480ab4a0a98675341202ad242a619d50c480ab488a98763542102ad182a61d94d0840ab450a98765432102ad122a61d8d5084091320a9876534210244c42a61d950c84091308) e1h1TLLRRRR

private def e1h1TLLRR : E19B.Tree :=
  e1N e1h1TLLRRL (e1U [63,449,1602,2180] 35 0x1a101c964c1d0c960c09d916185d4d51950d844822da5c550c8075d208b6975143201d74422da5d504c8075d089a8765432101c74022a5d8d5084068c208a9765342101a30422a5d950c84068c088a976543210187006e1a5c550c8075b20b86975143201d6c42e1a5d504c8075b08a98765432101c6c02a25d8d5084068a20a89765342101a2842a25d950c84068a08a8976543210186806a61d8d508403a920a98765342100ea442a61d950c8403a908a97865432010e640aa61d8950c4037860a98765243100de142a61d9508c40378488a79625431015948229e59490c40565108a7965423101594222a5d8950c40484a08a9765243101212422a5d9508c4048488a8796254310158c82a1e59490c4056310a8796542310158c22a25d8950c40482a0a8976524310120a42a25d9508c4048288) e1h1TLLRRR

private def e1h1TLLR : E19B.Tree :=
  e1N e1h1TLLRL (e1U [63,960,1089] 58 0x426871a935987654321357623614575432182765410076ab805432107f881daae1410c841fe1076ab854032107f821daae150c0841fe0476ab854320107f80a9e61950c8402be007a6b805432107f481e9ae1410c841fd107a6b854032107f421e9ae150c0841fd047a6b854320107f40aa5e1950c8402bd007ab6805432107f281eada1410c841fc907ab6854032107f221eada150c0841fc847ab6854320107f20aa61d950c8402bc80a98761543200ab082a61d9450c802ac10a98765413200ab022a61d950c4802ac04a98765432100ab00a9e618550c8029a20a79865143200a68429e619504c8029a08a79865431200a68129e61950c84029a02a97861543200a6482a5e19450c8029910a97865413200a6422a5e1950c48029904a97865432100a640aa61d8550c80298a0a98765143200a6242a61d9504c8029888a98765431200a6212a61d950c84029882a98761543200a2182a61d9450c8028850a98765413200a2122a61d950c48028844a98765432100a210a9e618550c8027620a798651432009d8429e619504c8027608a798654312009d8129e61950c84027602a978615432009d482a5e19450c8027510a978654132009d422a5e1950c48027504a978654321009d40aa61d8550c80274a0a987651432009d242a61d9504c8027488a987654312009d212a61d950c84027482) e1h1TLLRR

private def e1h1TLL : E19B.Tree :=
  e1N e1h1TLLL (e1U [63,449,1537] 91 0x4150aa61d8e1811ce550d661d84e98a54a61dd90e0841eda68550c801ad207b69a51432006b441eda69504c801ad087b69a54312006b411eda6950c8401ad029a687543210087401ee5a8550c801aca07b96a51432006b241ee5a9504c801ac887b96a54312006b211ee5a950c8401ac829a867543210087201ee698550c801ac607b9a651432006b141ee699504c801ac487b9a654312006b111ee69950c8401ac429a8765432100871026a1d8550c8020c209a8765143200830426a1d9504c8020c089a8765431200830126a1d950c84020c02b769a15432006ac82dda69450c801ab10b769a54132006ac22dda6950c4801ab04b769a54321006ac0aa5a1d50c84021b00b796a15432006aa82de5a9450c801aa90b796a54132006aa22de5a950c4801aa84b796a54321006aa0aa619d50c84021a80b79a615432006a982de699450c801aa50b79a654132006a922de69950c4801aa44b79a654321006a90aa61d950c84021a40a9876154320082882a61d9450c8020a10a9876541320082822a61d950c48020a04a987654321008280aada1c550c8015920ab687514320056442ada1d504c8015908ab687543120056412ada1d50c84015902ab867154320056282ae19d450c8015890ab867541320056222ae19d50c48015884ab86754321005620aae1d8550c8015860ab876514320056142ae1d9504c8015848ab876543120056112ae1d950c840158429a68715432004548269a1d450c80115109a68754132004542269a1d50c480115049a68754321004540a6a19c550c80114a09a8675143200452426a19d504c80114889a8675431200452126a19d50c840114829a8761543200451826a1d9450c80114509a8765413200451226a1d950c480114449a87654321004510aa5a1c550c8011320a9687514320044c42a5a1d504c8011308a9687543120044c12a5a1d50c84011302a9867154320044a82a619d450c8011290a9867541320044a22a619d50c48011284a9867543210044a0aa61d8550c8011260a9876514320044942a61d9504c8011248a9876543120044912a61d950c84011242) e1h1TLLR

private def e1h1TLRLLLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,3073] 7 0x1581e0841584dcc99d1ca05955910c850c2a25d9508c42e9a20a8976542310ba280aa61d950c842e9920a9876543210ba240aa61d950c8429f8a097a86352410b8988269e18d50842e2520) e1Z) (e1U [63,449,578,1092,2688,3328] 13 0x1c60994185c96215059c8d95d095e19510cc842ade185508c248860ab786514230922142ade195048c248848a9876354210915882a61d94d084245610a9876543210915822a61d950c842356019a8762541307952826a1d94904c1e54909a876542130795222a5e18950c41e5320a9786524310794c42a5e19508c41e5308) (e1N e1Z (e1U [63,388,705,1346,1544,2178,2305,2576] 4 0x20687047680546742156364515431230a9876543210f1f082a61d914c843978608a976254301ea9282a1e58950c43a0320) e1Z)) (e1U [63,960,1089,1154,2116] 26 0x536284978754361763244152867324565731120086ba70542312bb8821ae9d4108c4aee1086ba75402312bb822a25d950c8414be008b6a70542312bb4822da9d4108c4aed108b6a75402312bb422a61d950c8414bd00a987635421052b082a61d94d08414ac10a987654321052b022a25d8d5084149a20a8976534210526842a25d950c84149a08a9876354210526482a61d94d084149910a9876543210526422a61d8d50841488a0a9876534210522242a61d950c84148888a8976254310511882a25d9490c4144610a8976542310511822a61d8950c4144520a9876524310511442a61d9508c4144508) (e1N (e1N e1Z (e1U [63,960,1089,1154,1284,2120,3584] 4 0x5467283835256174167287285654760141230a9786453120e36482a5e1950c4838d910a9876453210e36282a61d950c8438d890) e1Z) (e1U [63,388,648,833,1218,2128,2336] 5 0x941d9200e115d91c5959d895d144c48d021ee994d004af0e04a9876543210bbb802a61d950c842e9c01a8976542301a3280aa61d950c842d8881) (e1N e1Z (e1U [63,449,578,1156,1537,2312,2576,3136] 4 0x83465417650648565735374764301232210ab867152340f4e2826da1c54c903cf520b9687143520f38c82a619c550c83ca2a0) e1Z))) (e1U [63,449,578,1092,1664] 33 0x95a02a450ddc59524d05da150a61c8d599500c8422da5c5508c0efd208b6975142303bf4422da5d5048c0efd088b6975432013bb40a6a1d950c480edd009a8763541203b30826a1d94d0480ecc109a8765431203b30226a1d950c480ebc01b86971543203bec82e1a5d450c80efb10b86975413203bec22e1a5d50c084eeb04a98765432103b6c02a61d8d50840eca20a98765342103b2842a61d950c840eca08a98765432103ae806a61d8d50840ea920a98765342103aa442a61d950c840ea908a98763542103a6282a61d94d0840e9890a98765432103a6222a61d8d50840e8860a98765342103a2142a61d950c840e88489a78625413026148269e194904c0985109a786542130261422a5e18950c4098320a9786524310260c42a5e19508c4098308) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2561,3088] 7 0x15c0610c1951d00d5d9cca08d215194984c842a5e1914c84374920a9876453210dd2282e61d8950c436d8609a786254130cb54826a1d89504c32d4a0a9786254310ca0c82a61d8950c43282a0) e1Z) (e1U [63,584,897,1218,2372,3584] 4 0x642157413576762325675734615032140b98764531209e2282e61d950c48278890a97864532109e1482a5e1950c84278510) (e1N e1Z (e1U [63,449,578,772,1096,1664,2192,3104] 1 0x1016059dd145945a194d114ddd90c8088c42a61d950c843cfa01) e1Z)) (e1U [63,449,578,644,1537,3080] 19 0x540dd92259c04e14195c921cd49191d9490c842dda60550c81bcb20b76985143206f2c42a61d950c8421bb00a987635421085a882a61d94d084216a10b987635421081a482e61d94d084206910b986735412074a282e619d4d0481d2890b987635421074a182e61d94d0841d2850a98763542107d5482a61d94d0841f5510a9867354120631282a619d4d04818c490a9876354210631182a61d94d08418c450a9876354210580c82a61d94d084160310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1792,2561] 4 0x17508963264571652538447654640322310a9876543210e9f082a61d950c843a6920a9867534120e96282a61d950c843a5860) e1Z) (e1U [63,449,578,644,1096,2192,3073] 13 0x1d41a04e1809d4405518d0a1d19559108cc842dda245148c356b20b7689541230d56c22e619d4d04833cb00b9867435120c86882ea19c854d02e3920ba876125430b121829da60550c8356720a7698514320d55c42a61d950c8433c700a9876453210c858826a1d89450c2e35209a867152340b11282a61d8d50842a2320) (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,2592,3328] 0 0x736280371606572634634557514422310) e1Z))))

private def e1h1TLRLLLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,584,898,1217,1552,2372,2561] 4 0x4027360625736435615647255113240a9876543210c67082a61d950c80715c02b9876453210d52282a5e1914c84352520) e1Z) (e1U [63,449,578,1156,2568,3136] 16 0x573264846573192068757493843652574012310ba78615342099e482e9e1944d08267910ab86715423092a282ae19d4508c24a890976a8054321935c825daa1410c864d710a98765432109d5c02a61d8d508426c620a98765342109b1842a61d950c842626019a87625413083d4826a1d94904c20f510a9786254310830c82a5e19490c420c310a9867154320770a82a619d450c81dc290) (e1N e1Z (e1U [63,449,578,644,1096,1552,2208,3073] 2 0x76031585072605464827365465442133210b7689451230eaec22a61d950c843cdb00) e1Z)) (e1U [63,388,648,833,1218,2320] 12 0x65087423907582341476658265376511234086a972534017c78821aa5d50c049f0e04a98765432107bf802a61d950c841eec20a98765432107b7006a61d950c84174a20a89765423015ce80aa61d914c8419b8a0a987654321062e206a61d914c84181860a89764523106c988269e18d50805b0520) (e1N (e1N e1Z (e1U [63,194,324,584,897,1168,2208,3137] 0 0x7516450761323764652726123414350) e1Z) (e1U [63,388,706,1345,2177,2312,2576] 6 0x30567506187407346465256374521421309a786453210c3b082a61d950c8070dc02a9876354210a6a182a61d8d50843236209a876354210c59282a5e18d50842be320) (e1N e1Z (e1U [63,449,578,644,1096,1168,1537,2592,3328] 0 0x704623867106583247546475514233210) e1Z))) (e1U [63,705,1346,2180,2305] 26 0x6405287072358458713606427463535643112076ba8154320417881daea1450c8105e1076ba8541320417822a25d950c84132e008a79625431034308229e59490c40d0c108a796542310343022a25d8d50840c7a20a897653421031e842a25d950c840c7a08a798654321031a80aa61d8950c40c4860a9876524310312142a61d9508c40c484887a9625431047d8821ea59490c411f61087a9654231047d8222a5d8950c40fc4a08a9765243103f12422a5d9508c40fc488a87962543103fcc82a1e59490c40ff310a87965423103fcc22a61d8950c40e11a0a9876524310384642a61d9508c40e1188) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1537,2568,3088] 7 0x140c9da181d441d194ca11d4d91952104c8842a61d8d50843809209b867235140dd2282e61d894d043748609a768245130d814826a1d85148c309460a9786254310d80c82a619c550c83092a0) e1Z) (e1U [63,449,578,644,776,1537,3136] 10 0x634795187016483612548547638562532410a9876453210ac6882a61d950c842b1a10b9687451320aa2482e5a1d504c82a8910b9867453120aa2282e619d50c482a8890a9687451320a4d482a5a1d504c8293510a9867453120a4d282a619d50c48293490) (e1N e1Z (e1U [63,449,578,644,1288,1537,2576,3136] 4 0x56274384657105647363857723501322410a9786453210f56482e619cd14483ce8a0a9867354120ec1282a5a1c550c8399320) e1Z)) (e1U [63,388,705,1346,2184,2305] 17 0xe0995d14dd8a01c561949d92114d90448c21ea58950c423ae2087a965243108eb8421ae5d50c48239e04a98765432108df80269e1914c841a1c209a786543210687042a61d914c84193a20a987654321064e842a61d950c84192a02a987635421063e182a61d94d08418f850a98763542108c9882a61d94d0842326109a8763542106692826a1d94d08419a490a978635421062cc82a5e194d08418b310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2208,2816] 2 0x17865425087641746456247565403322310a9876543210efb006a61d950c843ae601) e1Z) (e1U [63,388,706,1345,2184,2561,3088] 6 0x50716501764062374167546365434221309a786354210cb248269e1950c8430d902a9876354210abe1821ea58914c43236208a976254310c79282a1e58950c42d2320) e1Z)))

private def e1h1TLRLLL : E19B.Tree :=
  e1N e1h1TLRLLLL (e1U [63,449,1537,2624] 52 0x14298765307865439357419887652398465392402107b6a91543201c3481edaa5450c8070d107b6a95413201c3421edaa550c48070d047b6a95432101c340aa5e1950c84078d007ba691543201c3281ee9a5450c8070c907ba695413201c3221ee9a550c48070c847ba695432101c320aa61d950c84078c809a8761543201df0826a1d9450c8077c109a8765413201df0226a1d950c48077c049a8765432101df00ae9a1c550c806b920ba6875143201ae442e9a1d504c806b908ba6875431201ae412e9a1d50c8406b902ba8671543201ae282ea19d450c806b890ba8675413201ae222ea19d50c4806b884ba8675432101ae20a69a1c550c805f5209a68751432017d44269a1d504c805f5089a68754312017d41269a1d50c8405f5029a86715432017d2826a19d450c805f4909a86754132017d2226a19d50c4805f4849a86754321017d20a6a1d8550c805e4609a8765143201791426a1d9504c805e4489a8765431201791126a1d950c8405e442a9687154320170c82a5a1d450c805c310a9687541320170c22a5a1d50c4805c304a9687543210170c0aa619c550c805c2a0a9867514320170a42a619d504c805c288a9867543120170a12a619d50c8405c282) e1h1TLRLLLR

private def e1h1TLRLLRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,706,1345,2120,2561,3200] 7 0x5095dcc521408d5195d1d89151818c84c269e1914c843489209a786543210d2244269e1950c8434790287a96254310d0d8821ea59490c4343610a8796254310bb4c82a1e59490c42ed310) e1Z) (e1U [63,449,578,1156,1792,2561] 22 0x4605129876351877415673254543687433022107ba86154230847181eea194508c211c507ba86541230847122a61d950c84273c40a98763542109cb082a61d94d084272c10a98765432109cb022e5a1c950c4260920b9687524310982442e5a1d508c4260908b9867254310966282e619d490c4259890b9867542310966222e61d8950c4230860b98765243108c2142e61d9508c42308489a8761542306a51826a1d94508c1a94509a8765412306a5122a619c550c81a72a0a986751432069ca42a619d504c81a7288) (e1N e1Z (e1U [63,388,705,1346,2120,2178,2305,3584] 4 0x216534176473256176627564054321309a876354201ec92826a1d94d0807b2490a9786354210ec8c82a5e194d0843b2310) e1Z)) (e1U [63,449,578,644,776,3584] 12 0x764523819685147293615235847253687043210b9678451230572482e59e15048c15c910b9867453120572282e619d50c4815c890b9876453210572182e61d950c8415c850a9678451230571482a59e15048c15c510a9867453120571282a619d50c4815c490a9876453210571182a61d950c8415c450) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1537,2592] 6 0x520748369038167663487564548142523107b6a8523041e6f4122da5d48d0439ad02a9786542310e67401ee9a1480d079bc888b967524310e6b20aa61d950c84399c80) e1Z) (e1U [63,388,705,1346,2178,2305,2568] 10 0x763235426780754627416734561541230a9876453210c33082a61d950c8430cc10a9876354210a52182a61d94d084294850a9876354210c05882a61d94d0843016109a876354201be12826a1d94d0806f8490a9786354210ae8c82a5e194d0842ba310) (e1N e1Z (e1U [63,449,578,644,776,1104,1184,2561,3328] 0 0x206837101657817536657465453224310) e1Z))) (e1U [63,449,578,1156,2568] 30 0x540327689039168478734565279643656547122108b67915423048f4822d9e54508c123d107b68a54320147f40aa61d950c84122d007ba860542312eb181eea194108c4bac50a9876543210487102a61d914c84120c20a98765432104830426a19d50c4811bc01b978625341042e482e5e1948d0410b910ba8671534203ce282ea19d44d080f3890b987625341038e182e61d948d040e3850976a80543213d9c825daa1410c84f6710a9876543210449c02a61d8d508410d620a9876534210435842a61d950c841086019a7682541302dd48269da14904c0b75109a87615423028d1826a1d94508c0a3450a97862543102ccc82a5e19490c40b3310a9867154320278a82a619d450c809e290) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2561,3328] 9 0x1421851d05d6005e1550dd9cca119508d8c842a61d8d50843788a0a9876534210de2242a61d950c84378888b9876254310dbe182e61d9490c436f850b9876542310dbe122a5e18950c4346320a9786524310d18c42a5e19508c4346308) e1Z) (e1U [63,449,578,644,776,1104,1568] 8 0x45730a19682603758673852576465412423108b697523041a6f4122da5d08d4069ad02a9786542310a674022e59d480d069bc888b967425301a6b20aa61d950c84299c80a9876543210a63006a61d950c84297a01) (e1N e1Z (e1U [63,584,900,1168,1345,1538,2242,2561] 3 0x11449c4d88cdd599d5d958d4905026a19d4d0843b5c209a867534120ed3012a61d950c843bd920) e1Z)) (e1U [63,449,1602,2180,2312,2576] 7 0x1409d901c98e01d894c5d954d18d9510c4482a61d950c84226c209a87654321086b006a5e1894d041698608a7962534107894822a5d8950c41e24a0a879624351068cc82a25d8914c41a32a0) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,2592,3328] 1 0x180ca1d415c59519e19c8d161951048cc842a61d950c843a1601) e1Z) (e1U [63,196,328,656,1409,2626,3104] 0 0x6047154076350126732574365162315420) (e1N e1Z (e1U [63,388,705,1346,1544,2128,2178,2816,3073] 1 0x188405d109954590995d15410cc84c1e6a1894d043d84a0) e1Z))))

private def e1h1TLRLLRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,1544,2178,2305] 10 0x62037810415706547741265534654321309a786453201c0708269e1950c80701c10a9876453210c06882a61d950c84301a10a9876453210c1e182a61d950c843078508a976254301bf52822a5d9490c06fd490a8796254310bf4c82a1e59490c42fd310) e1Z) (e1U [63,449,1602,2178,2561,3328] 16 0x527614817353065175246776523984043210a9876254310876182a61d9490c421d850a9876542310876122a61d950c8421d8448a9762543109492822a5d9490c42524908a9765423109492222a5d950c84252484978a6254301948c825e299490c0652310978a6542301948c225e29950c80652304a89762543108d8a82a25d9490c4236290a89765423108d8a22a25d950c84236284) (e1N e1Z (e1U [63,449,578,644,1096,1552,2816,3104] 0 0x5724180752647524537653472636142310) e1Z)) (e1U [63,449,642,772,1096,2128] 20 0x509743168620197838741565743654563243210a69871543208178829a61d50c84204e01a987654321080f8022da9c0c914602d208b6a753240180740aa5a1d50c48200d008ba6703254180b2822e99d4c810601c84a98675432108032026de18c85141ffc209b8765214307fb006e61d90d4841f7a20b98765342107ca806e9a1c494d017c920ba8671254305f2282a61d914c841f7620a98765432107c980669a1c548d017c5209a8671524305f1282e5e185148c152260) (e1N (e1N e1Z (e1U [63,449,578,644,776,1537,2576,3136] 4 0x60425780418762652483765265731532410b9687451320e72482e619d14c4839c8a0a9687451320e65482a619d14c483994a0) e1Z) (e1U [63,388,648,834,1217,1296,2561] 7 0x4194e1ca4195d149899455dd90d0c84d0269e194d084356c209a786534210d5700aa5e1950c842c7920a9876543210c82282a61d950c806fd882a9876543210b8a1825ea18d49042c3620) (e1N e1Z (e1U [63,449,578,644,1096,1296,1537,2816,3200] 1 0x18c5d1605d9584918d915d1d48114cc842a61d950c843d7860) e1Z))) (e1U [63,449,1602,2180,2816] 16 0x407268505237860452781654767435436311209a8763542104ef0826a1d94d08413bc109a8765432104ef0226a1d950c84132c01a987625431035a182a61d9490c40d6850a987654231035a12229e58950c41275208a79652431049d44229e59508c41275088a97625431040d2822a5d9490c41034908a97654231040d222a25d8950c40ef2a0a89765243103bca42a25d9508c40ef288) (e1N (e1N (e1N e1Z (e1U [63,644,833,1218,1288,2128,2432] 7 0x188551e0105d55d909195d4519140cc84c19e6a094d04387e20a7986543210e1b801ea259508c0744c207a896542310d0f0069e61950c84344a20a7986543201d0e809e269894d0434e620) e1Z) (e1U [63,449,578,644,1096,1168,2592] 6 0x17605834950876468179432557246523243107b689523041b4b411eda614c9006d2d02a9876543210b474026a1d94850c2cdc01a9876543210b09c02a61d950c842b8601) (e1N e1Z (e1U [63,449,578,1092,1537,2184,2576,3328] 4 0x46873753162075647835365485601242310ba876142530f2e1826a1d89504c3c94a0a9786254310f28c82a61d8950c43c62a0) e1Z)) (e1U [63,386,644,1160,1856,2241] 6 0x26354987367151254841657657324510432089a76451230703082269d95048c1c0c10a8976453120702882a25d950c481c0a10a9876453210702482a61d950c841c0910) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,2592] 5 0x15c118a191e60419608d14d59d944cc890422da9d4c8107a4d048b6a7432501e8b40aa61d950c843c1d008ba67532401e4320aa61d950c843c0c80) e1Z) (e1U [63,584,897,1218,1552,2372,3104] 1 0x141cd181950dd90dd49159854488c502a61d950c80719a02) e1Z)))

private def e1h1TLRLLR : E19B.Tree :=
  e1N e1h1TLRLLRL (e1U [63,449,578,644,1792] 33 0x1921424868dc9d4d0625c5949159d21d994d00c8426e19c5508c0d6ca09b86751423035b2426e19d5048c0d6c889b86754320135720aa619d50c480d4c809b87615432035b1826e1d9450c80d6c509b87654132035b1226e1d950c084d5c44a9876543210353102a61d8d50840d3c20a987653421034f042a61d950c840d3c08a987654321034b006e61d8d50840c9a20b9876534210326842e61d950c840c9a08b98765432102fe806e5a1cd50840b4920b96875342102d2442e5a1d50c840b4908b986735412027e282e619d4d04809f890b986754312027e222e61d8d508409f860b987653421027e142e61d950c8409f848a9867354120261282a619d4d048098490a9867543120261222a61d8d5084098460a9876534210261142a61d950c84098448) e1h1TLRLLRR

private def e1h1TLRLL : E19B.Tree :=
  e1N e1h1TLRLLL (e1U [63,449,578,1537] 67 0x1c4114e09a6a24149059021d9594c9c995cd0de0c8422da5c550c8061d208b6975143201874422da5d504c8061d088b6975431201874122da5d50c84060d02a978654321017f4022e59c550c8061ca08b9675143201872422e59d504c8061c888b9675431201872122e59d50c84060c82a987654321017f201ee698550c8036c607b9a65143200db141ee699504c8036c487b9a65431200db112a61d950c8405ec40a9876254310177082a61d9490c405dc10a9876542310177022a61d950c8405dc04b76a815432011ec82ddaa1450c8047b10b76a854132011ec22ddaa150c48047b04a9786543210172c02de9a0550c8047aa0b7a6851432011ea42de9a1504c8047a88b7a6854312011ea12a61d950c8405ca80a987625431016e882a61d9490c405ba10a987654231016e822a61d950c8405ba04b9786254310142482e5e19490c4050910b9786542310142422e5e1950c84050904b9876254310142282e61d9490c4050890b9876542310142222e61d950c84050884b9876254310112182e61d9490c4044850b9876542310112122e61d950c84044844a978625431012d482a5e19490c404b510a978654231012d422a5e1950c8404b504a987625431012d282a61d9490c404b490a987654231012d222a61d950c8404b484a98762543100fd182a61d9490c403f450a98765423100fd122a61d950c8403f444a97862543100bcc82a5e19490c402f310a97865423100bcc22a5e1950c8402f304a98762543100bca82a61d9490c402f290a98765423100bca22a61d950c8402f284) e1h1TLRLLR

private def e1h1TLRLRLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2576,3073] 6 0x1627607234418752657576435653412309a786453210abe482a61d914c842ab8a0a9876543210aa620a1ea58950c43086208a976254310bad282a1e58950c42e9320) e1Z) (e1U [63,449,642,1092,1537,2624] 27 0x18905ce5601d45211945dd960e618d0dd80c88422da5c5508c256d208b69751423095b4422da5d5048c256d087b6a854320194b40a6a1d950c48265d007ba681542306b3281ee9a14508c1acc907ba685412306b3222a619d50c84264c809a87635412098b0826a1d94d048262c109a87654312098b022a61d8d5084260920a9876534210982442a61d950c84260908b9867254310926282e619d490c4249890b986754231092622269e189504c1f65209a7865241307d944269e195084c1f65089a8671542306352826a19d4508c18d4909a867541230635222a61d8950c41f4320a98765243107d0c42a61d9508c41f4308) (e1N e1Z (e1U [63,449,578,644,1096,1537,2576,3104] 0 0x64075285067106572438573645631422310) e1Z)) (e1U [63,449,578,644,776,1104] 22 0x365401a27895806194771826375736465242310a698715432057b8829a61d50c8415de01a98765432105738022da5c48d5015bd208b69752304156b4122da5d48d00559d02a97865423105634022e59c494d015bca08b96752034156b2222e59d490c0559c82a9876543210563202a61d950c84157c20a987654321055b006a61d950c84155a20a9876543210552806a5e19508c4153920a987654321054e282a61d950c84152860a9876543210545882a61d950c84150601a978654231053d482a61d950c8414f4a0) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1184,2561] 3 0x18c80661d01d056185521995d1954c890c41eda248d054392d047b698324510e4b40aa61d950c84391d00) e1Z) (e1U [63,449,578,644,1096,1537,2816] 14 0x15742836930658771526745376454604223108b967152340c4b2822e59d448d0312c908b967542310c4720aa61d950c84310c80a9876453210c3f082a61d950c8430fc10a9876453210bf2282a61d950c842fc890a9876453210bca182a61d950c842f2850a9786453210b59482a5e1950c842d6510a9876453210ae5282a61d950c842b9490) (e1N e1Z (e1U [63,960,1089,1154,1284,1544,2128,3104] 0 0x87065347753618634513746456721415320) e1Z))) (e1U [63,449,578,1092,3584] 21 0x19c0c965201619e4a0150d9d0c95ca190d9504c842a5e18d50840f7920a97865342103de442a5e1950c840f7908a98763542103de282a61d94d0840f7890a98765432103de222a61d8d50840f0860a98765342103c2142a61d950c840f08489a7862541302ad48269e194904c0ab5109a7865421302ad4226a1d89504c0ab4a09a8765241302ad2426a1d95084c0ab488a97862543102acc82a5e19490c40ab310a97865423102acc22a61d8950c40ab2a0a98765243102aca42a61d9508c40ab288) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2184,2561] 14 0x53017866318475261782749436554642023108b697153240deb4822da5d44c9037ad108b697543210de740aa61d950c84378d00a9876453210ddf082a61d950c84377c10ba867251430d7e482ea19d4850c35f910ba876152430bda182ea1d94490c2f68509a876254130d014826a1d94904c340510a9876254310cf8c82a61d9490c433e310) e1Z) (e1U [63,960,1089,1154,2116,2312] 13 0x1d409a0c210d944a1d91509d9d49a185d45048c21ae9c1508c5c7e2086ba750423171f842a61d950c84286e00a9876453210a17082a61d950c84285c10b87962510439fe882e1e5948410e7fa10b98761520439fa282e61d944810e7e890a89762543109fd882a25d9490c427f610a97861543209f9482a5e19450c827e510) (e1N e1Z (e1U [63,449,578,644,1096,1792,2576,3073] 4 0x30428767436174652647365467551022310a9786453210f4e482e619cd14483cd8a0b9876345210f2e1826a1d89450c3a74a0) e1Z)) (e1U [63,449,578,644,1544,2816] 21 0x91da4d461d80d216515a0918c9d614d9004c8426e19c5508c22aca09b8675142308ab241ee9a550c8061ec82a98675431208a72026e1d8550c822ac609b8765143208ab141eea5950c0861ec44a98765432108a7102a61d914c84228c20a98765432108a3042a61d950c84227c01b98673541206a2282e619d4d0481a8890b98763542106a2182e61d94d0841a8850a96873542107e9482a5a1d4d0841fa510a9867354120665282a619d4d048199490a9876354210665182a61d94d084199450) (e1N (e1N e1Z (e1U [63,386,644,1217,1288,1552,2208,2880] 0 0x5612865451761637472756343321250) e1Z) (e1U [63,449,578,644,1288,1552,2144] 5 0x19d00c6165420d1c1158d59dd0d99148488c422e99c94d0075ac82a9876543210d73202a61d950c8435bc01b9786354210cfec02e61d8d5084304a01) (e1N e1Z (e1U [63,449,578,644,1096,1537,2192,2816,3104] 0 0x643273076561552746364745105422310) e1Z))))

private def e1h1TLRLRLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1544,2816,3136] 6 0x7345618504786376428347536465472012310b9867354120d2e282e619d4d04834b890a9786354210db1482a5e194d08436c510a9867354120cc9282a619d4d048332490) e1Z) (e1U [63,584,897,1218,2372,3073] 10 0x601275063517235757247436615432140b97864531207b2882e5e1950c481eca10b97865432107ae80aea19cd50482148a0ba867534120852242a61d914c841ec620a98765432107b1842a61d950c481eb6049a68735421085148269a1d4d084214510) (e1N e1Z (e1U [63,449,578,644,1096,1552,2561,3200] 4 0x60183724386705625837637446554122310a9876543210f3a482e61d8d50843c0860a9876453210ed9482a61d8d508439c320) e1Z)) (e1U [63,388,706,1345,2184,2561] 14 0x507821606437287641525645173654341230a9876453210787082a61d950c841e1c10a987654320176300aa61d914c841a2920a987654321068a442a61d950c80592902a987635421056a182a61d94d08415a85097a862543107118825ea19490c41c46109a8763542106f52826a1d94d0841bd490a87962543105ccc82a1e59490c4173310) (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2178,2576,3073] 4 0x2630674257648462715784551431230a9876453210e6e4821ea58950c43986208a976254301e51282a5e18d5084392320) e1Z) (e1U [63,449,578,644,1096,1792,3073] 10 0x4705219687148565173245653644673022310a9876453210d26882a61d950c84349a10a9786453210d02482a5e1950c84340910a9876453210cf2282a61d950c8433c890a9876453210cde182a61d950c843378509a876251430b052826a1d94850c2c1490) (e1N e1Z (e1U [63,449,578,644,1096,1168,2144,2561,3328] 0 0x13870146745713876265465564322310) e1Z))) (e1U [63,449,578,1664,2816] 26 0x627583149807129541475632647475686543032109b8761543204ff1826e1d9450c813fc509b8765413204ff1226e1d950c4813fc44a98765432104fb102a61d8950c413dc20a98765243104f7042a61d9508c413dc08a98765432104f7012a61d950c8413cc01b986725431044e282e619d490c4113890b986754231044e222e619d50c84113884b97862543103b6182e5e19490c40ed850b97865423103b6122e5e1950c840ed844a968725431044d482a5a1d490c4113510a968754231044d422a5a1d50c84113504a98762543103b5182a61d9490c40ed450a98765423103b5122a61d950c840ed444) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2561,3136] 10 0x5021876635870754682437436576354312210b9786254310e06482e5e19490c4381910ab867154230dde282ae19d4508c3778909a876254130da94826a1d94904c36a510a9786254310d9cc82a5e19490c4367310a9867154320ca4a82a619d450c8329290) e1Z) (e1U [63,449,1602,2116,2184,2320,2592] 1 0x1d9414c9920c19d51d4610d9d950904c4826a1d950c842b3c01) (e1N e1Z (e1U [63,449,578,644,1288,1552,2592,3136] 0 0x60713284678305638545637724654122310) e1Z)) (e1U [63,449,578,1092,1664,2184] 22 0x7450183694315966721582739853646542023108b6971532409374822da5d44c9024dd108b69754320193340a6a1d950c4824bd009a87645312092b0826a1d950c4824ac109a876543120927006e1a5c54d0824db20b8697513420936c42e1a5d50c0864cb04a987654321092ec02a61d914c8424aa20a987654321092a842a61d950c84249a01ba867251430802482ea19d4850c200910ab8761523406e2182ae1d9448d01b88509a8762541306994826a1d94904c1a6510a9876254310698c82a61d9490c41a6310) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,2336,3073] 1 0x141c900dd0951c5959d89551984c48d02a25d9508c4392a02) e1Z) (e1U [63,388,648,834,1217,2305,3088] 6 0x6074258507463248752616568531321340a9876453210b4a882a61d914c842fa8a0a9876543201be220aa61d914c842eb86097a86352410d5988269e18d50842fe520) e1Z)))

private def e1h1TLRLRL : E19B.Tree :=
  e1N e1h1TLRLRLL (e1U [63,960,1089,2178] 38 0x53698247879543261346722165844253635872110076ba805432116b881daea1410c845ae1076ba854032116b821daea150c0845ae04a8976543210223801edaa0150c845ad207b6a850432116b441edaa1500c845ad087b6a854302116b412a61d950c84088d00a987625431021f082a61d9490c4087c10a987654231021f022a61d950c84087c04b796815430220a882de5a1450c0882a10b796854130220a822de5a150c40882a04b976815430220a482e5da1450c0882910b976854130220a422e5da150c40882904b9876054312206182e61d9410c4881850b9876540312206122e61d950c04881844a79861543202098829e619450c8082610a79865413202098229e61950c48082604a9786154320209482a5e19450c8082510a9786541320209422a5e1950c48082504a9867054321205282a619d410c8481490a9867540321205222a619d50c08481484) e1h1TLRLRLR

private def e1h1TLRLRRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,1602,2178,2308,2561,3080] 10 0x650573463016575467427637451423210a9876254310aca182a61d9490c42b28508a796254310cad48229e59490c432b5108a976253410c352822a5d948d0430d490978a6254301c34c825e299490c070d310a8976254310c30a82a25d9490c430c290) e1Z) (e1U [63,194,772,1345,2689,3080] 12 0x407851048526461870276516575276321330986ab15324074248261aad44c901d09108ba971524307421822ea5d4490c1d0850768ba153240741881da2e944c901d06106ab79152430741281aade54490c1d0490a68971542307409829a25d4508c1d0250b8679154230740682e19e54508c1d0190) (e1N e1Z (e1U [63,584,898,1217,1552,2372,2561,3104] 0 0x4360654364356652451715223140) e1Z)) (e1U [63,388,648,833,1218,1296] 13 0x19201d4648e81c611895c994594d158c84d019e6a08d1441b5e20679a85340216d3812a61d950c841b3e009a7865342016cb08269e194d0841b1c01a98765432106ca882a61d950c805b1a029a7865342016c248269e194d0805af902a98765432106c2282a61d950c841af881a98765432106ba182a61d950c8416d620) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1568,3200] 1 0x1909461e42191d9610d59d49d94c4890c42a61d950c8439ca01) e1Z) (e1U [63,449,578,644,1096,1552,2816] 9 0x14c061d8a580de1159c8e6159d511950488c422e59c548d0333ca07ba68542301c4b20aa61d950c84332c80a9876543210cc7082a61d950c84330c01a9876543210c7e282a61d950c8431a860a9786453210b69482a61d914c842bd4a0) (e1N e1Z (e1U [63,449,578,644,776,1104,1537,2592,3200] 0 0x675324853761684376342564014225310) e1Z))) (e1U [63,196,776,1345,2690] 14 0x43027658036287573465056477546435611220a987645321046b082a61d950c8411ac10b769a3524012f6482dda694c9004bd910b9a763542012f6182e69d94d0804bd850867a93524102f588219ea54c9040bd6108a9673542102f52822a59d4d0840bd490a68972534102b49829a25d48d040ad250a97682543102b4682a5da1490c40ad190) (e1N (e1N (e1N e1Z (e1U [63,449,642,1092,1537,2120,2816] 13 0x1d5085a2005195145d89950dcd2195c0cc88422e99c54c902edca08ba67513240bb72426e1d95084c378c809b876352140dd70826e1d94c850375c10ba867152430cf2282ea19d4490c33c8909a786254130d6148269e194904c3585109a867154230c012826a19d4508c300490a9876154320bc8982a61d9450c82f2250) e1Z) (e1U [63,388,706,1345,2120,2177,2576] 7 0x1409d8c19c9219d161095c55951850c48c2a61d950c842aec20a9876543201aa700aa61d914c8429a920a9876543201a5240aa25d8d50842a46209a876354210a79282a5e18d508428c320) (e1N e1Z (e1U [63,644,833,1218,1288,2128,2177,2306] 6 0x1268704865576402481657455433213078ab6234510ef788225e99508c43d1e007a896542301e630829e61950c84398a20789a6253410efd882a61d8950c43ad1a0) e1Z)) (e1U [63,388,648,833,1218,3328] 10 0x507126849054716472626576153546321340a89764523107be882a25d9508c41efa10a89765423017aa80aa61d914c8422b8a0a98765432108ae242a61d950c8421f881a987645321084e182a61d950c84213850a89764523106cd882a25d9508c41b3610) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,1568,2561] 2 0x830926175564708574566427574412332107b968532410e5720aa61d950c843b6c80) e1Z) (e1U [63,388,705,1346,2184,2576,3073] 5 0x14189d8094dc05d51099d518d9510c448c2a61d914c8432c920a9876354210aae1821ea58914c43036208a976254310be9282a5e18d50842d0320) (e1N e1Z (e1U [63,584,897,1168,1346,1540,2244,2336,2562,3073] 0 0x2113234674256154653526140) e1Z))))

private def e1h1TLRLRRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,705,1346,1544,2436,2562,3073] 6 0x762024803576254436551465411320ba876354210c62182ea1d94d0843188509a867354201c552826a19d4d080715490a9687354210c54c82a5a1d4d084315310) e1Z) (e1U [63,449,578,1540,2688,3136] 12 0x426185707652185137687623325645847304210b97862543109d6482e5e19490c4275910b97865423109d6422a5e18950c426f520a97865243109bd442a5e19508c426f508a98762543109b9282a61d9490c426e490a98765423109b9222a5e18950c4229320a97865243108a4c42a5e19508c4229308) (e1N e1Z (e1U [63,449,578,644,1096,1792,2128,3200] 3 0x15884de145d8c619dc8e14d9519411088c42e61d90d4843cca20b9876534210f0e806e61d90d4843bb920) e1Z)) (e1U [63,388,706,1345,2120,2561] 17 0x184109e114de0641cd8995d0991d5194c84c22e9d854d08214ca08ba76513420853242a61d950c84211c809a78645321082708269e1950c84209c109a78654321082300aa5e1914c841d5920a9786543210756442a5e1950c805d4902a987645321056a282a61d950c8415a89087a962543107358821ea59490c41cd6109a8763542108052826a1d94d084201490a8796254310600c82a1e59490c4180310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1537,2816] 4 0x146785329568715632864576475043223109a876521430e87082a619d4d04839e8a0a9876543210e7a1826a1d8c855038f520) e1Z) (e1U [63,388,648,833,1218,2128,2177] 13 0x14099c618104de0ca11519c59d150c854c21ae5c90d44354e2086b97543021d47812a25d9508c433ae008b697245310d534822da5d500c8751d08a9876543210ceb402a61d950c8429ec20a8976542310b62882a25d9508c42d7a02a9876543210b62482a61d950c842d7902a8976452310b79882a61d914c842de520) (e1N e1Z (e1U [63,584,897,1168,1346,1568,2244,2562,3073] 0 0x63262634156734526451135240) e1Z))) (e1U [63,449,1538,2564,3080] 18 0x4867528075346560814746723253783265413210ba6871532404d2482e9a1d44c90134910ba8671532404d2282ea19d44c90134890ba8761532404d2182ea1d944c901348509b6871524304d14826da1d4490c1345109b8671524304d12826e19d4490c1344909b8761524304d11826e1d94490c134450b96871542304d0c82e5a1d4508c134310b98671542304d0a82e619d4508c134290b98761542304d0982e61d94508c134250) (e1N (e1N (e1N e1Z (e1U [63,584,897,1168,1346,2244,2336] 4 0x1056725378626737357256154324140a9876543210e1f8026dda10d48434fc01b9786453201d3e80aa61d950c0874f604) e1Z) (e1U [63,449,578,644,1096,1296,1537] 13 0x185d40ca6128055c15d99509d0d91590c88c41ee5a04c9142d8ca07b968532410b5f20a6a1d94850c2d6c809a786521430b57082dda60514c82d8b20b7698541320b5ec22a5e1950c842d6b00a9876543210b5688269e194850c2d4920a9876543210b52282a61d950c842d38609a876231540a21282a5e18950c4288320) (e1N e1Z (e1U [63,388,705,1346,1544,2178,2816,3073] 4 0x51627057132564156256637430442130a9876453210f46182a61d950c843d185079a86253410f11281e6a1948d043c4490) e1Z)) (e1U [63,449,578,1092,2561,3080] 22 0x240675887042560615473689423587546133210ba786154320962482e9e19450c8258910ba876154320962282ea1d9450c8258890ba8761543208b6182ea1d9450c822d850986a71543205cdc8261a9d450c8173710a9786543210941c026299c550c81736a098a675143205cda42a61d950c84250680a9876354210905882a61d94d0842416109a78625413076948269e194904c1da5109a8762541307692826a1d94904c1da490a9786254310748c82a5e19490c41d2310a9876254310748a82a61d9490c41d2290) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2192,2306,3073] 4 0x7246401865572632765465335121340a9876543210e92882a61d914c84395860a8976452310ead88269e18d50807a0520) e1Z) (e1U [63,449,578,644,1288,1552,2592] 5 0x19d42048e41215cc1598d15c9195cd9048c841ee1a9508c06abc82a9867543120da7201ee2995080c6abc44a9876543210da7102a61d950c84368c01) e1Z)))

private def e1h1TLRLRR : E19B.Tree :=
  e1N e1h1TLRLRRL (e1U [63,450,1601,2177,2308] 23 0x19c20951c08d21410d896194d1459d21cc4c4826a1d8d50840d0c209a8765342103430426a1d950c840d0c089a87654320131b00aa61d8d50840d0a20a9876534210342842a61d950c840d0a08a987654320131a80aa61d8950c408f860a987652431023e142a61d9508c408f8488a7962543102a548229e59490c40a95108a7965423102a54222a5d8950c40a84a08a9765243102a12422a5d9508c40a8488a87962543102a4c82a1e59490c40a9310a87965423102a4c22a25d8950c40a82a0a89765243102a0a42a25d9508c40a8288) e1h1TLRLRRR

private def e1h1TLRLR : E19B.Tree :=
  e1N e1h1TLRLRL (e1U [63,449,578,3200] 44 0x975431683701865946581749432853786465432210b86971543201cec82e1a5d450c8073b10b86975413201cec22e1a5d50c48073b04b97865432101bec02e61d8950c4067a20b987652431019e842e61d9508c4067a08b987654321019e812e61d950c8405fa01ba687154320152482e9a1d450c8054910ba687541320152422e9a1d50c48054904ba87615432011a182ea1d9450c8046850ba87654132011a122ea1d950c48046844a86971543201cdc82a1a5d450c8073710a86975413201cdc22a1a5d50c48073704a97865432101bdc02a61d8950c4067620a987652431019d842a61d9508c4067608a987654321019d812a61d950c8405f6019a68715432015148269a1d450c80545109a68754132015142269a1d50c480545049a8761543201191826a1d9450c80464509a8765413201191226a1d950c48046444a97862543100e0c82a5e19490c4038310a97865423100e0c22a5e1950c84038304a98671543200d4a82a619d450c8035290a98675413200d4a22a619d50c48035284) e1h1TLRLRR

private def e1h1TLRL : E19B.Tree :=
  e1N e1h1TLRLL (e1U [63,449,3586] 36 0x38257698074253662073854372458647954326110ba69825431007a482e9a61490c401e910ba69854231007a422e9a6150c8401e904ba96825431007a282ea5a1490c401e890ba96854231007a222ea5a150c8401e884ba98625431007a182ea619490c401e850ba98654231007a122ea61950c8401e8447a698254310079481e9a61490c401e5107a698542310079421e9a6150c8401e5047a968254310079281ea5a1490c401e4907a968542310079221ea5a150c8401e4847a986254310079181ea619490c401e4507a986542310079121ea61950c8401e444a7698254310078c829da61490c401e310a7698542310078c229da6150c8401e304a7968254310078a829e5a1490c401e290a7968542310078a229e5a150c8401e284a79862543100789829e619490c401e250a79865423100789229e61950c8401e244) e1h1TLRLR

private def e1h1TLRRLLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,324,584,897,1168,2208,3138] 0 0x752464065372765534606544651321320) e1Z) (e1U [63,706,1345,1544,2436,2561] 9 0x80d9d4151d81a0c9d510d945519044c8269e1914c8423ac209a7865432108eb04269e1950c84239c02ba8763541207c2182ea1d94d0481f08509a8673542107b12826a19d4d0841ec490a9687354210884c82a5a1d4d084221310) (e1N e1Z (e1U [63,449,578,644,1096,1537,2320,3104] 0 0x5863473057665188745634774512422310) e1Z)) (e1U [63,960,1089,2114,3076] 18 0x40287658706534362957534826745368487513210b798615430252a882de619450c094aa10b798654130252a822e5e18550c094a920b978651430252a442e5e19504c094a908b987615430252a282e61d9450c094a890b987654130252a2229e618550c814a620a79865143205298429e619504c814a608a9786154320529482a5e19450c814a510a9786541320529422a61d8550c814a4a0a9876514320529242a61d9504c814a488) (e1N (e1N e1Z (e1U [63,960,1089,1154,2116,2312,3088] 4 0x3075607465658147583643746516572141320b8796251043e3a882e61d854810f8c8a0a8976254310e39882a5e18550c838c520) e1Z) (e1U [63,449,578,644,1096,1537,2128] 17 0x1a0109d46541061dc594e19099cd558cc890422da9c4c9502fad208b6a7532041be74122da9d4c9006f8d02a9876543210bdf4022e99c4c9142dbca08ba67532401b5f20aa61d950c842f6c80a9876543210bd7082dda60514c82f4b20b7698541320bcec22a61d950c842f2b00a9876543210bc6882e61d90d4842dc920b9876435210b12282a61d914c842d3520a9876453210ad9282a61d8d508428f320) (e1N e1Z (e1U [63,449,578,1156,1792,2312,2688,3136] 0 0x37615714561657854866537436504232210) e1Z))) (e1U [63,449,578,1092,2568] 34 0x324076859065987148742563549723968546123108b6a70542314034822da9d4108c500d108b6a75432013ff40aa5e1950c840fed008ba670542314032822e99d4108c500c908ba675432013ff20aa61d950c840fec80a98764532103f7082a61d950c840fdc109a8765431203e7006e5e1894d040f3920b97865234103ce442e61d894d040f38a0b98765234103ce242e61d894d040e2860b987652341038a14261a9c150c84a1720986a7504321285c42a5e1950c840ec70098a67054321285a826299d410c84a1690a98765432103b1a02a61d8d50840e5620a9876534210395842a61d950c840de6019a78625413028d48269e194904c0a35109a87625413028d2826a1d94904c0a3490a9786254310278c82a5e19490c409e310a9876254310278a82a61d9490c409e290) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2688,3328] 6 0x168732027560436735726623475464513210a9876453210dce182a61d950c843738509a876254130cc92826a1d94904c332490a9786254310cc8c82a5e19490c4332310) e1Z) (e1U [63,960,1089,1154,1284,2568] 10 0x987032654024643567517466584316387131520a9876453210a0b082a61d950c84282c10a96783540129fe482a59e14d004a7f910a98673542019fe282a619d4d08067f890a98763542109fe182a61d94d08427f850a68790542139f18829a1e541084e7c610) (e1N e1Z (e1U [63,449,578,644,1096,1792,2561,3088] 4 0x70523683745616538452576464714022310a9786453210f3e482e619cd50483c98a0b9876354210f0a182a61d914c843a74a0) e1Z)) (e1U [63,449,578,644,1537,3328] 18 0x160328749076312807652764345275436543210a9876354210862882a61d94d084218a10a9876543210862822e619cd50481d68a0b986753412075a242e619d50c481d6888b987635421075a182e61d94d0841d6850b987654321075a122a619cd50481904a0a9867534120641242a619d50c48190488a9876354210641182a61d94d084190450a9876543210641122a59e05508c161320a9678514230584c42a59e15048c161308) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,2144,2816] 2 0x103756805487616278762365446422335109a876521430ea7006a61d950c8439e601) e1Z) (e1U [63,449,644,1288,1602,2192,2336] 2 0x5861276572307624156175653434143208a796452310c0f006a25d950c84303a01) (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2336,3584] 0 0x462375426415665623576015312340) e1Z))))

private def e1h1TLRRLLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1544,2576,3328] 5 0x1d0c9a081a05cc1588dd91d194d951450c842e619cd144832f8a0b9876345210cbe182a619cd504832f4a0a9876354210cbd182e59e05148c2b5320) e1Z) (e1U [63,449,578,1156,2816,3136] 13 0x1cd5186115d860c18561d0da5d50d8a1d0088c42ae19c5508c24b8a0ab86751423092e242ae19d5048c24b888a98763542109bd882a61d94d08426f610a98765432109bd822a61d950c842656019a68715423084148269a1d4508c2105109a687541230841422a619c550c81e52a0a9867514320794a42a619d504c81e5288) (e1N e1Z (e1U [63,449,578,644,1096,1552,2336,2561] 2 0x560874130486706546575743356321224107ba68352401e6320aa61d950c843cec80) e1Z)) (e1U [63,388,706,1345,2120,2177] 21 0x48195e1820d15d4de12505d89955190c84c21ee9854d081f0e2087ba65134207c38421ee9950c085ebe04a987654321079b8026a1d914c841ddc209a8765432107770426a1d950c841d4c02b86972543106d2c82e1a5d490c41b4b10a98765432106b2c02a61d914c84159a20a987654321056684269e1914c8418f9209a78654321063e44269e1950c8418e902a9876354210735882a61d94d0841cd6109a8763542106e52826a1d94d0841b9490a9786354210600c82a5e194d084180310) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2208,3584] 0 0x50876130653178167743638465442225310) e1Z) (e1U [63,449,578,644,1096,1792,2192] 7 0x141da1064c099c619c54d609919561090cc842a61d950c8433dc20a9876543210cf3006e619d0d44831fa20b9867534120bf2806e619d0d4482e1920b9876345210b16182a619cd50482bf4a0) (e1N e1Z (e1U [63,449,578,644,1096,1168,1792,2144,2561] 0 0x530861747161628574265446420233510) e1Z))) (e1U [63,449,578,1540,3080] 25 0x11580c5e2421d518cc195e09921dc94d10d9484842ddaa0150c84aab20b76a85043212aac42a5e1950c84138b00b7a680543212aaa82de9a1410c84aaa90a98765432104e2a02a61d8d5084134a20a98765342104d2842e61d950c8412ba01b9786254310482482e5e19490c4120910b9876254310482282e61d9490c4120890b98762543103f6182e61d9490c40fd8509a68715432043548269a1d450c810d5109a8671543204352826a19d450c810d4909a8761543203951826a1d9450c80e5450a9786254310330c82a5e19490c40cc310a9876254310330a82a61d9490c40cc290) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1537,2816,3136] 9 0x14519ce11d854145d994e1cdd18a14c08c90426e19c9504c3788a09b867524130de22426e19d5084c3788889a687154230d8d48269a1d4508c3635109a687541230d8d422a619c550c83102a0a9867514320c40a42a619d504c8310288) e1Z) (e1U [63,449,578,644,776,1552,3073] 7 0x10d4661d9d80e5518c9a0dd4a11d8c8550842a61d950c842b4a20b9678451230ab2482e619d14c482ac8a0b9876453210ab2182a59e11448c298520a9867453120a61282a61d914c84298460) (e1N e1Z (e1U [63,449,578,772,1160,1552,2208,3136] 1 0x1421d851d4da0119d94d09d5d9508c508c42e61d8d50843d5a01) e1Z)) (e1U [63,449,578,1092,1544,2576] 15 0x1a1c04e51500d5e01159da5cc88e159194848c41edaa014c905a3d207b6a854320164f40aa5e1950c84244d007ba6805324168f281ee9a150c80593c82a9876543210913202a61d950c84243c209a876543120907006a5e1914c8423e920a98764532108fa282a61d914c8423b8609a7862541306754826a1d89504c19d4a0a9786254310660c82a61d8950c41982a0) (e1N (e1N e1Z (e1U [63,194,324,648,1296,1601,2433,2592] 0 0x40751607652062717551665232134430) e1Z) (e1U [63,449,578,644,1096,2816,3200] 7 0x1c60ca40d1e058559c99d618d1d5195088c42e61d8d5084339860b9876534210ce6142a61d914c84332620a9876543210cc9842a61d950c84310601a9876453210bb1482a61d950c842ec510) e1Z)))

private def e1h1TLRRLL : E19B.Tree :=
  e1N e1h1TLRRLLL (e1U [63,705,1346,2432] 31 0x25c098521500de05820d4990595d5099d950cc8421ea58950c407ee2087a965243101fb8421ea59508c407ee0887a965432101fb812a25d950c8407de007a8962543011c7081ea259490c0471c107a8965423011c7021ea25950c80471c047a8965432101c30069e618950c4071a20a79865243101c68429e619508c4071a08a79865432101c68129e61950c80470a02a98762543101ba182a61d9490c406e850a98765423101ba122a61d950c8406e84487a962543101cd8821ea59490c407361087a965423101cd8221ea5950c840736048a9762543011a92822a5d9490c046a4908a9765423011a92222a5d950c8046a484a87962543101a8c82a1e59490c406a310a87965423101a8c22a1e5950c8406a304) e1h1TLRRLLR

private def e1h1TLRRLRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,584,897,1168,1346,2244,2592] 2 0x2065740367535647366152561314240a9876543210bc3006a61d950c08754604) e1Z) (e1U [63,388,705,1346,1544,2128] 14 0x40523718906175742651846576475463213069a782534109e7281e6a19508c4271c80789a654230173b081e2699508c41cdc01a76982543109e6c82a1e5950c84271b0087a9654231073a8821ea59508c05cda029a78654320173a48269e1950c841cd901a987654321073a282a61d950c805cd88279a862534106b9282a1e58950c41ae320) (e1N e1Z (e1U [63,584,897,1218,1552,2372,2562,3073] 2 0x2370562364536165462545113240b9876453210ed6282a5e1914c843b9520) e1Z)) (e1U [63,449,578,644,1096,1296] 20 0x4620571938a075618718454685365467432231087a961534206138821ea59508c4183e01a987654321060b801ee5a04c914181ca07b96853240160320a6a1d94850c17fc809a7865214305fb08269e194850c17dc01b7698145320606c82dda61500c8580b08a97865432105fec02a61d950c8417ea20a98765432105f680669e194850c17c920a98765432105f2282a61d950c8417b860a98765432105e9882a61d950c841796019a87623154053d282a5e18950c414f320) (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2192,2305,2562] 4 0x26653842701374562467645541312309a786543201e6f082a61d8d50843986209a876354201e55282a1e58950c4390320) e1Z) (e1U [63,449,578,644,1096,1552,2208] 7 0x12025c558d81c961591e109cd95115884cc8422da5cd4810724d048b697342501c8f40aa61d950c84322d00a9876543210c87006dda251408c720b08a9876543210c7ec02e619cd50482fba01) (e1N e1Z (e1U [63,388,648,833,1218,2128,2208,2306,3073] 0 0x26605713452732665645451321340) e1Z))) (e1U [63,388,706,1345,2561] 27 0x141d8524a01921c4d1d895459c9520dd50c84c22a59c950c4129ca08a9675243104a72422a59d508c4129c88a987654321049b20269e18d508411fc209a78653421047f04269e1950c8411fc089a78654321047b00aa5e18d50840fc920a97865342103f2442a5e1950c840fc908a97865432013ee40aa61d8d50840a98a0a98765342102a6242a61d950c840a9888a98763542102e6182a61d94d0840b9850a98765432102e61221ea58950c40f562087a965243103d58421ea59508c40f56089a87635421035d2826a1d94d0840d74909a87654321035d222a1e58950c40a0320a8796524310280c42a1e59508c40a0308) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2568,3328] 6 0x5061487174580751443576327845462363210a9876354210df2282a61d94d08437c890b9876253410dce182e61d948d04373850a9786254310d2cc82a5e19490c434b310) e1Z) (e1U [63,449,578,644,776,1104,2592] 8 0x36508274967091854572358473665412423108b697523041abf4122da5d48d006aed02a9786542310ab74022e59d480d06afc888b967524301abb20aa61d950c842adc80a9876543210ab3006a61d950c84291601) (e1N e1Z (e1U [63,388,648,833,1218,1296,2562,3073] 4 0x207416806152365761653854354214309a786534201eae482a61d950c843ab8a0a9876543210efe181e26988d1443a8620) e1Z)) (e1U [63,450,1601,2116,2177,2816] 13 0x49d59814dd20c6119508d5d949dd1810c841e2a58d508421ec2078a9653421087b041e2a5950c8421ec0878a9654321087700a29e58950c42115208a79652431084544229e59508c42115088a9762543107992822a5d9490c41e64908a976542310799222a25d8950c41ac2a0a89765243106b0a42a25d9508c41ac288) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,1537,2592] 2 0x72685439657106834658574475142332107b968532410e5320aa61d950c843b0c80) e1Z) (e1U [63,388,834,1217,2120,2192,2561] 8 0x5627561347803726247846556441321308b7a6153420d4b4826a1d950c84348d009a876543210aaf0826a1d950c842aac02a9786453210a6e4825ea18950c435a6209a786354210ba5482a25d8950c42db2a0) (e1N e1Z (e1U [63,449,578,772,1160,1537,2192,2592,3136] 0 0x465275316706587366452547013422310) e1Z))))

private def e1h1TLRRLRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1537,2688,3328] 9 0x90615c049e01459dcd4911895d9518d0c842a61d8d508436f860a9876534210dbe142a61d950c8436f8489a876254130c412826a1d94904c3104909a876542130c41222a5e18950c4310320a9786524310c40c42a5e19508c4310308) e1Z) (e1U [63,449,578,1540,2568,3136] 12 0x327685467425188065729754548638364013210b97862534109b2482e5e1948d0426c910b98762534109b2282e61d948d0426c890a97862543109b1482a5e19490c426c510a98762543109b1282a61d9490c426c490b9786253410890c82e5e1948d04224310b9876253410890a82e61d948d04224290) (e1N e1Z (e1U [63,584,897,1218,1552,2372,2592,3073] 0 0x5370563564615245663541221340) e1Z)) (e1U [63,388,648,833,1218,2128] 16 0x56072149807683143275542616546532143086b971435028578821ae5d50c04a14e04a897654231084f8022da5c514c0a15d208b697540312853422a61d950c84213d00a987654321080b082a61d950c84201c01a8976542310606882a25d9508c0580a02a9876543210606482a61d950c80580902a98765432106ea282a61d950c841b9881a89764523106b9882a61d914c841ae520) (e1N (e1N e1Z (e1U [63,449,578,644,776,1552,2592,3136] 0 0x40581730574368526754763835626132410) e1Z) (e1U [63,584,897,1168,1346,1568,2244] 2 0x6523784256537471635662511342409a867534210d4b006a61d950c80752a02) (e1N e1Z (e1U [63,584,897,1168,1348,1538,2242,2592,3073] 0 0x52423634356516625613514240) e1Z))) (e1U [63,705,1346,1544,2436] 12 0x460237580627503457762445365164113209a78645320141b08269e1950c80506c109a786543210417006a61d914c84106a20a987654321041a842a61d950c80505a02ab7863540124aa182ade194d00492a8509a86735420136d2826a19d4d0804db490a968735421036cc82a5a1d4d0840db310) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1792,2568,3136] 6 0x4052678714657345626573436565743102210b9786253410e12482e5e1948d04384910ab867154230df2282ae19d4508c37c890a9867154320d2ca82a619d450c834b290) e1Z) (e1U [63,449,578,644,1096,1168,3584] 5 0x2141c658c95a05c05d588d9d11d959108cc842a61d950c842cb920a9867534120b22282a61d950c842c88609a876321540a35482a61d8d508428d320) (e1N e1Z (e1U [63,449,578,1092,1544,2192,2561,3328] 4 0x41576528467046534265634757603213210ba876125430f0a1826a1d89504c3cd4a0a9786254310f38c82e619c4d5083c62a0) e1Z)) (e1U [63,388,706,1345,1544,2177] 17 0x5940de0a4195d01095c519c9954d190c84c22a5d914c8425bc208a97654321096f0422a5d950c8425ac02a7698254310852c829da61490c4214b10a9876543210932c02a25d914c841c4a20a897654321071284269e1914c842329209a7865432108ca44269e1950c84231902a9876453210736182a61d950c841cd8508a9762543106bd2822a5d9490c41af490a87962543106c4c82a1e59490c41b1310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,3104] 2 0x75061280516761588273447366534422310b86a7530421e7ec22a61d950c843c2b00) e1Z) (e1U [63,449,578,644,1288,1537,3088] 9 0x540dd1a25c055815d8a11d9095195c90cc842dda60550c829eb20a9687543210d8ac02a61d914c84360a209a678451230d7a482a619d14c483578a0a9876453210d5e18269da0548d02d54a09a786152430b55182a59e05508c292320) e1Z)))

private def e1h1TLRRLR : E19B.Tree :=
  e1N e1h1TLRRLRL (e1U [63,449,578,644,3136] 31 0x241d4d18618c1d05625c615109a1594d219d088c42dda60550c80d9b20b7698514320366c42dda61504c80d9b08b9876543210352c02e61d8d50840cda20b9876534210336842e61d950c840cda08b987654321030a806e61d8d50840b8920b98765342102e2442e61d950c840b8908b9867354120292282e619d4d0480a4890b98675431202922229da60550c80d9720a7698514320365c429da61504c80d9708a9876543210351c02a61d8d50840cd620a9876534210335842a61d950c840cd608a9876543210309806a61d8d50840b8520a98765342102e1442a61d950c840b8508a9867354120291282a619d4d0480a4490a9867543120291222a61d8d508408e320a9876534210238c42a61d950c8408e308) e1h1TLRRLRR

private def e1h1TLRRL : E19B.Tree :=
  e1N e1h1TLRRLL (e1U [63,449,578,3073] 60 0x9875431614703865936875492687a4329565432210b76a8154320156c82ddaa1450c8055b10b76a8541320156c22ddaa150c48055b04b97865432101aec02de9a0550c8055aa0b7a68514320156a42de9a1504c8055a88b7a68543120156a12e61d950c8406ba80b9876254310192882e61d9490c4064a10b9876542310192822e61d950c84064a04ba687154320142482e9a1d450c8050910ba687541320142422e9a1d50c48050904ba867154320142282ea19d450c8050890ba867541320142222ea19d50c48050884ba876154320112182ea1d9450c8044850ba876541320112122ea1d950c48044844976a8154320155c825daa1450c8055710976a8541320155c225daa150c48055704a97865432101adc025e9a0550c80556a097a68514320155a425e9a1504c805568897a68543120155a12a61d950c8406b680a9876254310191882a61d9490c4064610a9876542310191822a61d950c840646049a68715432014148269a1d450c80505109a68754132014142269a1d50c480505049a8671543201412826a19d450c80504909a8675413201412226a19d50c480504849a8761543201111826a1d9450c80444509a8765413201111226a1d950c48044444a97862543100ccc82a5e19490c4033310a97865423100ccc22a5e1950c84033304a98762543100cca82a61d9490c4033290a98765423100cca22a61d950c84033284) e1h1TLRRLR

private def e1h1TLRRRLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2576,3104] 2 0x52786604753052474167765435613421309a786453210aba406a61d950c806ae882) e1Z) (e1U [63,449,578,1156,1544,2576] 14 0x3506179844057680745673862365425472123107b68a04325178b481eda2950c805d9d02a98765432109b7401eea181508c55bc60a98765432109b3102a61d950c8426bc209a8675431209a3006a61d914c84266920a9867453210972282e61d88d50423e8609a7682541307f14826a1d85508c19d460a97862543107e4c82a619c550c81982a0) (e1N e1Z (e1U [63,388,705,1346,2178,2312,2576,3073] 4 0x5606174553647467257643732142130a9876354210e6e182a61d8d50843c86208a976254301e89282a5e18d50843a4320) e1Z)) (e1U [63,449,578,644,776,3088] 10 0x750369482078653249165826324654758143210b987645321059a882e61d950c84160a01b967845123055e482e619d14c481578a0b987645321055e182a61d914c84166620a9876543210581806a59e11448c157520a986745312055d282a61d914c84157460) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1184,3584] 0 0x47286351967143615583735646702524310) e1Z) (e1U [63,449,578,644,1096,1537,3200] 14 0x1208349676127806573784576245465433210b7698154320c5ec82dda61450c8317b10b7698541320c4ec22a61d950c84310b00a9876453210c2a882a61d950c8430aa10a9876453210c1a482a61d950c84306910a9876453210bda182a61d950c842f68509a876251430b594826a1d94850c2d6510a9876354210a4cc82a61d94d084293310) (e1N e1Z (e1U [63,960,1089,1154,1284,2120,2192,3584] 1 0x18dd511948dd855d4a0c595d5cd80844c902a61d950c843d6920) e1Z))) (e1U [63,449,578,1156,1792] 31 0x158dc04a2a51d0c5a20c551dd8951950d50d808841ee6185508c114c607b986514230453141ee6195048c114c489a87654312044f1026a19cd5048112c209a86753412044b0426a19d50c48112c089a867543120447006de5a0550c8114aa0b7968514320452a42de5a1504c8114a88a986754321044ea02a61d8d5084112a20a987653421044a842a61d950c84112a08a9876543210446806a5a1cd5084110920a9687534210442442a5a1d50c841109089a8673541203d22826a19d4d0480f48909a8675431203d2222a61d8d50840f4860a98765342103d2142a61d950c840f48489a8761542302611826a1d94508c0984509a876541230261122a619c550c80982a0a9867514320260a42a619d504c8098288) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,1544,2192,2816] 4 0x5067283024671576526875436454131230a9876543210df7082a61d950c8437ac01a9876453210d121822a5d8950c07534a0) e1Z) (e1U [63,960,1089,1154,2308,3080] 10 0x87436560784143857564736175435864213120a9876354210a1e882a61d94d084287a10a9867254301a16282a619d490c0685890a9876254310a16182a61d9490c4285850a8976254310a09882a25d9490c4282610a9678054312a01482a59e1410c4a80510) (e1N e1Z (e1U [63,388,705,1346,2120,2192,2816,3104] 0 0x64530645754627781445665410232130) e1Z)) (e1U [63,449,578,644,1544,3136] 16 0x580619374573486904679734253647546212310b76981543208aec82dda61450c822bb10a98765432108a6c02a61d914c84224a20a9876543210892842e61d950c84217a01b9876354210832482e61d94d08420c910b9867354120772282e619d4d0481dc890a98763542107f5482a61d94d0841fd510a9867354120679282a619d4d04819e490a987635421059cc82a61d94d084167310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,2561,3104] 1 0x1419e04c59d601d94e109d49a150910cc842a61d950c843a7700) e1Z) (e1U [63,388,706,1345,1544,2128,2177] 9 0x15885e1c59501909d05d5499d510cc84c22a5d950c8435ac208a976543210d6700ae1a5c914c434fb20a9876543210d0ec02a25d950c842a4a209a786543210c2248269e1950c843079028a976254310b79282a1e58950c42e2320) (e1N e1Z (e1U [63,449,578,644,1096,1552,2208,2816,3073] 0 0x67123057646728467754654453122310) e1Z))))

private def e1h1TLRRRLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1537,2120,2576] 13 0x20991d650055d814a19a14dcdd209584cc90422da9c54c902bed208b6a7543201aeb40aa5e1950c8436ed008ba67153240afb2822e99d50c806bac82a9876543210dbb202a61d950c8436dc20ba786241530c6e482ea1d89054c31b8a09a786254130bd54826a1d89504c2f54a0a9786254310bc4c82a61d8950c42f12a0) e1Z) (e1U [63,449,578,1537,2564,3200] 18 0x674328980761290765427543326845436513210b97862543109aa482e5e19490c426a910b97865423109aa422e61d8950c4242860b987652431090a142e61d9508c4242848a978625431098d482a5e19490c4263510a978654231098d422a61d8950c4234460a98765243108d1142a61d9508c4234448a9786254310860c82a5e19490c4218310a9786542310860c22a619c550c82172a0a986751432085ca42a619d504c8217288) (e1N e1Z (e1U [63,449,578,644,1096,1552,2592,3073] 0 0x58067313067505678642573482524142310) e1Z)) (e1U [63,196,328,656,1409,2626] 6 0x305248670456728743563546764675112230a9876543210747082e61d950c80584920b8a6743520157a282a259d4d0841846209a876453210579182a61d950c84177320) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2592,3200] 1 0x140dc92200d055d911cd9d0c995184894c42a61d950c84399601) e1Z) (e1U [63,388,705,1346,2120,2192,2816] 4 0x5267440376281375664254585640131230a9876543210d37082a61d950c84348c01a9876354210d118826a1d8d508073b4a0) (e1N e1Z (e1U [63,388,648,833,1218,1296,2144,2177,2306] 2 0x702166341854272661653354521340679a8534210f67812a61d950c843d8e00) e1Z))) (e1U [63,449,578,1664,3136] 26 0x40765281974612585876132846352834749530210b8697154320502c82e1a5d450c8140b10b8697541320502c22e1a5d50c48140b04a98765432104fac02e61d8950c4139a20b98765243104e6842e61d9508c4139a08b98765432104e6812e61d950c8412fa01b9786254310496482e5e19490c4125910b9786542310496422e5e1950c84125904b9876254310492282e61d9490c4124890b9876542310492222e61d950c841248849a78615432044d48269e19450c81135109a78654132044d42269e1950c48113504a9786254310350c82a5e19490c40d4310a9786542310350c22a5e1950c840d4304) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2576,3328] 5 0x1009a05dd51a181cd10a15d8dd4d950d4488426dda09504c37f8a0b9876235410dda1826a1d85508c331460a9687154320da4c82a619c550c832f2a0) e1Z) (e1U [63,388,648,833,1218,1296,1568] 4 0x586037214a971652682561547653421430798a6325410b0f0065ea18d49006c3a029a786534201b0e40aa61d950c842c3881) (e1N e1Z (e1U [63,449,578,1092,1537,2120,2576,3104] 0 0x35687506710635778246843276521443210) e1Z)) (e1U [63,449,578,1092,1664,2816] 13 0x11c0d960641cc61505d6150dda248d1950988c426a1d8d5048255c209a8765341209570426a1d950c48255c089a876543120947006a61d8d508424b8a0a987653421092e242a61d950c8424b888a9876354210922182a61d94d084248850a987654321092212269e189504c1ab5209a7865241306ad44269e195084c1ab508) (e1N (e1N e1Z (e1U [63,388,648,834,1217,2128,2305,3584] 3 0x9c5818551dd4990985954d8d50850c2a61d950c843b88a0a9876543201eca20a69e18d50843bc520) e1Z) (e1U [63,388,648,833,1218,2320,3073] 6 0x5087423054273147668726537656112340a9876543210b42882a25d9508c42cfa02a9876453210c7a282a61d914c842e9860a8976452310d5988269e18d5084320520) e1Z)))

private def e1h1TLRRRL : E19B.Tree :=
  e1N e1h1TLRRRLL (e1U [63,449,578,644,1096] 42 0x5170642389a907346185678486432536475422310a76985432102bbc025aa1c550c80ade2096a875143202b78425aa1d50c840ace01a98765432102af8022da5c5490c0aad208b6975124302ab4422da5d5080c4a9d048b6975423012a340aa61d950c840a7d008b96715234029b2822e59d448d00a6c908b96754230129720aa61d950c840a4c80a987645321028f082a61d950c840a3c10a987654321028b006dda60550c80a1b20b7698514320286c42dda61500c84a0b08a987654321027ec02a61d914c8409ea20a987654321027a842a61d950c8409da01a9876453210272482a61d950c8409c910a987645321026e282a61d950c8409b890a987645321026a182a61d950c8409a850a7698154320265c829da61450c8099710a9876543210261c02a61d914c84097620a987654321025d842a61d950c84096601a9876453210255482a61d950c84095510a9876453210251282a61d950c84094490a9876354210224c82a61d94d084089310) e1h1TLRRRLR

private def e1h1TLRRRRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,1602,2116,2178,2561,3328] 9 0x4a0dc5950c119c49d195949e114150c8422a5d8950c43474a08a976524310d1d2422a5d9508c4347488978a6254301d1cc825e299490c0747310978a6542301d1cc22a25d8950c43112a0a8976524310c44a42a25d9508c4311288) e1Z) (e1U [63,449,578,1156,2561,3328] 18 0x578164910457684076583789568245436233210ab76815423093a282adda14508c24e890ab76854123093a222ea1d8550c8230860ba8765143208c2142ea1d9504c8230848a98763542109a9882a61d94d08426a610a98765432109a98226a1d85508c1e34609a87651423078d1426a1d95048c1e3448a968715432081cc82a5a1d450c8207310a968754132081cc22a619c550c81d62a0a9867514320758a42a619d504c81d6288) (e1N e1Z (e1U [63,449,578,644,1096,1552,2144,3328] 1 0x1c0c6159cd8a011955c8d994d19108548c42e61d8d50843c1a01) e1Z)) (e1U [63,449,578,644,1096,2561] 28 0x536027a910673184971564285983455464223108b6971524307674822da5d4490c1d9d108b6975421307634122da5d508c41d7d02a987654321075b4022e99c548d01d5ca08ba675123407572422e99d508c05d4c82a987654321074f202a61d914c841d2c20a987654321074b042e61d8d50841c8920b9876534210722442e619cd50481868a0b986753412061a242e61d8d5084185860b98765342106161429da60550c81af720a76985143206bdc42a61d950c841a7700a987645321065d882a61d950c84197610a98764532105f5482a61d950c8417d510a98764532105c1282a61d950c84170490a9876354210550c82a61d94d084154310) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2144,3200] 2 0x70586130651278615475376526742323410b9876453210e4e806a61d950c84393601) e1Z) (e1U [63,449,578,644,1096,1552,3104] 3 0x1815ca10650195e11d54d9c99cd2114c488c42dda61500c86fab08a9876543210cc6c02a61d950c84328a01) (e1N e1Z (e1U [63,388,705,1346,2120,2192,2336,2562,3073] 0 0x606374172365456475654541232130) e1Z))) (e1U [63,449,578,1537,3076] 35 0x4158dd2261c1059501d961948dc90e594dd08c842ddaa0550c80a8b20b76a85143202a2c42ddaa1504c80a8b08a97865432104bac02de9a0550c80a8aa0b7a685143202a2a42de9a1504c80a8a88a98765432104baa02a61d8950c412ba20a98765243104ae842a61d9508c412ba08b978625431046e482e5e19490c411b910b978654231046e422e61d8950c411b8a0b987652431046e242e61d9508c411b888b98762543103e6182e61d9490c40f9850b98765423103e612269a1c550c81085209a68751432042144269a1d504c81085089a8671543204212826a19d450c81084909a8675413204212226a1d8550c80de4609a8765143203791426a1d9504c80de448a9786254310304c82a5e19490c40c1310a9786542310304c22a61d8950c40c12a0a9876524310304a42a61d9508c40c1288) (e1N (e1N (e1N e1Z (e1U [63,449,642,1092,1544,2128,2816] 8 0x47561387085625437628354365464702132108ba67035241bbb2826e1d94904c37cc809b876325140ddb0826e1d94904c371c01ba867125430cf628269e189504c35c5209a867154230c89282a61d8550c831a260) e1Z) (e1U [63,194,324,584,897,1168,3137] 5 0x1141c618dc20514ca19909c994588c54d02a25d9508c42a6a20a9876543210a9a482a61d950c842a18a098a76432510a398826a1d90d48428e520) (e1N e1Z (e1U [63,449,642,772,1096,1537,2128,2592] 4 0x25647887361507575468436654134232108b6a7532401e4b40aa5a1d50c483d5d008ba67532041e4b212a619d50c843d5c80) e1Z)) (e1U [63,449,578,1092,1537,2184] 24 0x635871498735612078155497643659642423108b6971532408cb4822da5d44c90232d108b6975432108c740a6a1d950c48230d009a8764531208bf0826a1d950c4822fc10b86971534208cac82e1a5d44d08232b10b86975431208c6c12a61d950c84230b00a98764532108be882a61d950c8422fa10a98764532107fa482a61d950c841fe910ab8761523406da182ae1d9448d01b68509a78625413061d48269e194904c1875109a8762541306192826a1d94904c186490a978625431061cc82a5e19490c4187310a9876254310618a82a61d9490c4186290) (e1N (e1N e1Z (e1U [63,449,578,772,1096,1168,2144,2688] 4 0x573461810872346576534523674024623108b6a7342501ef340aa5e1950c843bbd009a876521430eeb006a61d950c843ac601) e1Z) (e1U [63,388,833,1218,2120,2177,2576] 8 0x50627043726865473157672546514312308b7a6153420d53482a5e1950c8434cd009a876453210abb082a5e1914c84296920a9786543210a5240aa25d8d508435a6209a786354210bad482a25d8950c42d82a0) e1Z)))

private def e1h1TLRRRRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2192,2561] 10 0x54018677024860746558326364565432132107b6a8134250c93481edaa14d080702d02a9876543210dd7402a61d950c84374c20b9876325410d7a482ea1d84950c2f58609a786254130c994826a1d89504c3214a0a9786254310c94c82e619c4d5082fb2a0) e1Z) (e1U [63,449,578,1664,2816,3076] 12 0x476325880427651654727453756285436103210ba8671543209d6282ea19d450c8275890ba8675413209d6222e9e18550c8255860ba786514320956142e9e19504c82558489a6871543209d548269a1d450c82755109a6875413209d54226a1d8550c82554609a8765143209551426a1d9504c8255448) (e1N e1Z (e1U [63,449,578,644,1096,1792,2192,3104] 1 0x195d0e01499d5c5a0c95d95119c490cc842e619d4d0483c9a01) e1Z)) (e1U [63,196,328,897,1552,3138] 6 0x43286750764387354676525489456121320a7986543210816882e9e19148c41d1920ba87645321074628229a5cd49041845208a9673542106112829e25894d0415e260) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1568,2816] 1 0x15825e0c48119d96148d9d1d591504c88c426a1d94850c3a3c01) e1Z) (e1U [63,388,648,833,1218,2192,3073] 7 0x821195c1461d0d9d09d199150d8c4854c2a25d9508c431ea20a8976542310be680aa61d950c8431e920a9876543210be640aa61d914c8429f86098a76352410b1d8826a1d8d50842c7520) (e1N e1Z (e1U [63,584,900,1168,1345,1538,2242,2336,2561] 1 0x85458c8d4d989545990d4905026dda10d4843d9c04) e1Z))) (e1U [63,449,1602,2688,3328] 12 0x2165870137650541763752676245654343210a98762543104fe182a61d9490c413f850a98765423104fe122a61d950c8413f8448a9762543105012822a5d9490c41404908a9765423105012222a5d950c84140484a8796254310500c82a1e59490c4140310a8796542310500c22a1e5950c84140304) (e1N (e1N (e1N e1Z (e1U [63,960,1089,1154,1284,1544,3088] 4 0x42635a9876267133517648215176541543200a6879450213e26882a59e114c04b89920a9867453201e26282a61d914c84389860) e1Z) (e1U [63,449,578,644,1096,1296,2561] 10 0x10652987360754871853465542767442332107b968132450ba7281ee5a14c9042e8c82a9876543210b9f202a61d950c842e6c20a9786543210b8e482a61d950c842e08a0a9876543210b72182a61d950c842d96209a876231540a29282a5e18950c4289320) (e1N e1Z (e1U [63,388,705,1346,1544,2192,2816,3104] 0 0x6537047323677615546653414252130) e1Z)) (e1U [63,449,578,1092,2568,3088] 13 0x21815cd1d80521414d2189cd15ce09119484c842ade184d49025c920ab876135240972282ae1d84d49023b860986a70543215d1c82a5e1950c8425470098a670543215d1a82a61d950c84254680a987635421090d882a61d950c842336019a78624513076d4826a1d89144c1db4a0a978625431076cc82a61d8950c41db2a0) (e1N (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2562] 4 0x10736280745652626517645345321340a9876543210eab082a61d950c843a0920a9876543210ebe182a25d9148c43a8620) e1Z) (e1U [63,449,578,644,1288,1552,3136] 8 0x7501968237635805467346365425764122310b7698154320ceec82a5e1950c8436cb00a9876543210da6882a61d950c84367a01a9786543210d96482a619d50c4835c8a09a867152340b69282a5a1c550c8299320) e1Z)))

private def e1h1TLRRRR : E19B.Tree :=
  e1N e1h1TLRRRRL (e1U [63,196,328,897,3138] 14 0x8734256360425784657822745534676511320b98764532102f6882e61d950c840bda10ba7864523102b6482e9e19508c40ad910ba8764532102b6282ea1d950c840ad890a98764532102f5882a61d950c840bd6109a7864523102b548269e19508c40ad5109a8764532102b52826a1d950c840ad490a987645321024c982a61d950c84093250) e1h1TLRRRRR

private def e1h1TLRRR : E19B.Tree :=
  e1N e1h1TLRRRL (e1U [63,194,833,3201] 32 0x8701543605438671453267062348765127852130b8a76254310162882e29d9490c4058a10b8a76542310162822e29d950c84058a04ba876254310162482ea1d9490c4058910ba876542310162422ea1d950c840589049ab762543100f21826add9490c403c8509ab765423100f21226add950c8403c84498a76254310161882629d9490c405861098a76542310161822629d950c840586049a8762543101614826a1d9490c40585109a8765423101614226a1d950c840585048ab762543100f11822add9490c403c4508ab765423100f11222add950c8403c444a89672543100f0a82a259d490c403c290a89675423100f0a22a259d50c8403c284a98672543100f0682a619d490c403c190a98675423100f0622a619d50c8403c184) e1h1TLRRRR

private def e1h1TLRR : E19B.Tree :=
  e1N e1h1TLRRL (e1U [63,960,3136] 36 0x256983417987654321465873397246542938738562010b69870543210ae882da61d410c842ba10b69875403210ae822da61d50c0842ba04b69875432010ae80ada61d50c8402ba01b96870543210ae482e5a1d410c842b910b96875403210ae422e5a1d50c0842b904b96875432010ae40ae5a1d50c8402b901b98670543210ae282e619d410c842b890b98675403210ae222e619d50c0842b884b98675432010ae20ae619d50c8402b881a69870543210ad8829a61d410c842b610a69875403210ad8229a61d50c0842b604a69875432010ad80a9a61d50c8402b601a96870543210ad482a5a1d410c842b510a96875403210ad422a5a1d50c0842b504a96875432010ad40aa5a1d50c8402b501a98670543210ad282a619d410c842b490a98675403210ad222a619d50c0842b484a98675432010ad20aa619d50c8402b481) e1h1TLRRR

private def e1h1TLR : E19B.Tree :=
  e1N e1h1TLRL (e1U [63,449,1600] 71 0x558124dca28e1d8a5149e10c5a52561d950c89d94c0422da5c550c8025d208b6975143200974422da5d504c8025d088b6975431200974122da5d50c84025d029a7865432100934022e59c550c8025ca08b9675143200972422e59d504c8025c888b9675431200972122e59d50c84025c829a8765432100932026e1d8550c8023c209b87651432008f0426e1d9504c8023c089b87654312008f0126e1d950c84023c029b876543210087006e1a5c550c8025b20b8697514320096c42e1a5d504c8025b08b8697543120096c12e1a5d50c84025b02a9786543210092c02e259c550c8025aa0b8967514320096a42e259d504c8025a88b8967543120096a12e259d50c84025a82a9876543210092a02e61d8550c8023a20b987651432008e842e61d9504c8023a08b987654312008e812e61d950c84023a02b9876543210086806ada1c550c8019920ab687514320066442ada1d504c8019908ab687543120066412ada1d50c84019902ab867154320066282ae19d450c8019890ab867541320066222ae19d50c48019884ab86754321006620aae1d8550c8017860ab87651432005e142ae1d9504c8017848ab87654312005e112ae1d950c840178429a68715432004d48269a1d450c80135109a68754132004d42269a1d50c480135049a68754321004d40a6a19c550c80134a09a86751432004d2426a19d504c80134889a86754312004d2126a19d50c84013482a968715432004cc82a5a1d450c8013310a968754132004cc22a5a1d50c48013304a968754321004cc0aa619c550c80132a0a986751432004ca42a619d504c8013288a986754312004ca12a619d50c84013282) e1h1TLRR

private def e1h1TL : E19B.Tree :=
  e1N e1h1TLL (e1U [63,960] 82 0x7546a29813a98765432136125421743613276554318200769ba05432102b881da6e9410c840ae10769ba54032102b821da6e950c0840ae04769ba54320102b809da6e950c8400ae01a6987543210037801e5ae8150c840ad20796ba50432102b441e5ae9500c840ad08796ba54302102b411e5ae950c8040ad02796ba54321002b406a5a1d50c8400dd0079b6a05432102b281e6da9410c840ac9079b6a54032102b221e6da950c0840ac8479b6a54320102b209e6da950c8400ac81a9867543210037201e6e98150c840ac6079ba650432102b141e6e99500c840ac4879ba654302102b111e6e9950c8040ac4279ba654321002b106a61d950c8400dc40a9876054321033082a61d9410c840cc10a9876540321033022a61d950c0840cc04a987654320103300aa61d950c8400cc01b698705432102e882da61d410c840ba10b698754032102e822da61d50c0840ba04b698754320102e80ada61d50c8400ba01b968705432102e482e5a1d410c840b910b968754032102e422e5a1d50c0840b904b968754320102e40ae5a1d50c8400b901b986705432102e282e619d410c840b890b986754032102e222e619d50c0840b884b986754320102e20ae619d50c8400b881b987605432102e182e61d9410c840b850b987654032102e122e61d950c0840b844b987654320102e10ae61d950c8400b841a698705432102d8829a61d410c840b610a698754032102d8229a61d50c0840b604a698754320102d80a9a61d50c8400b601a968705432102d482a5a1d410c840b510a968754032102d422a5a1d50c0840b504a968754320102d40aa5a1d50c8400b501a986705432102d282a619d410c840b490a986754032102d222a619d50c0840b484a986754320102d20aa619d50c8400b481a987605432102d182a61d9410c840b450a987654032102d122a61d950c0840b444a987654320102d10aa61d950c8400b441) e1h1TLR

private def e1h1TRLLLLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,772,1160,2192,3136] 7 0x1d8615041d4da551da0d95099d61d08d08c42e61d90d484365a20b9876534210d7e806e99e0494d02e1920a9876453210d95882a61d950c8435f6019a678152340b85482e619c514c829d2a0) e1Z) (e1U [63,388,833,1218,2184,2576] 10 0x5701286603471804257265471565343421307b6981543027c74826a1d950c80657d009a87645320178b0826a1d950c841e1c01a978635421068e482a5e1950c805a1902a987635421077a182a25d8d508425e6209a7863542017b9482a25d8950c419b2a0) (e1N e1Z (e1U [63,449,578,644,1096,1537,2192,3328] 4 0x8315670612761472857346556442533210a9876543210f1a882e61d8d14843a98609a867152340e79282a61d8d5084396320) e1Z)) (e1U [63,960,1089,1154,1284] 22 0x46732185a976543218654751256314742653210076a980543213c7881daa61410c84f1e1076a985403213c7822a61d950c84147e00a987635421051b082a61d94d084146c10a987654321051b022a61d8d5084145a20a9876534210516842a61d950c84145a08a9678354012512482a59e14d004944910a9678543012512422a619cd50805448a0a9867534201512242a619d50c80544888a9876354210512182a61d94d084144850a9876543210512122a61d8d5084143620a987653421050d842a61d950c84143608) (e1N (e1N e1Z (e1U [63,960,1089,1154,1284,2120,3088] 4 0x873654567134786573614863576542141320a9876453210e3a882a5e1914c4838c920a9876453210e32282a61d8d5084389620) e1Z) (e1U [63,388,648,834,1217,2128,2305] 10 0x720641850481367486326165576532134086b97143520bc38821ae5d50c482efe04a9876543210bb7802a61d950c842ebc20a9876543201ba300aa61d950c8428ca20a9876543210b6e282a61d950c806d7882a8976452310b8988269e18d50842de520) (e1N e1Z (e1U [63,449,578,1156,1537,2312,2576,3104] 0 0x50762068514057626576743358441332210) e1Z))) (e1U [63,449,578,1092,1544] 36 0x65470812a930578428043673275626843546132108b69715423039f4822da5d4508c0e7d107b6a854320138740a69e1950c480e6d008b96715423039f2822e59d4508c0e7c907ba6854320138720a6a1d950c480e6c809a8764531203970826a1d950c480e5c109a876543120393006e1a5c550c80e7b20b869751432039ec42ddaa150c084e1b04a978654321039ac02e259c550c80e7aa0b896751432039ea42de9a150c084e1a84a987654321039aa02a61d914c840e5a20a9876543210396842a61d950c840e4a01a978645321038e482a5e1950c840e3910a987645321038e282a61d950c840e3890a987645321038a182a61d950c840e28509a78625413025d48269e194904c0975109a87625413025d2826a1d94904c097490a978625431025cc82a5e19490c4097310a987625431025ca82a61d9490c4097290) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,1544,2192,2336] 2 0x75061480165402467715753654332321409a786453210c93006a61d950c80724a02) e1Z) (e1U [63,388,705,1346,2816,3200] 6 0x13268704167332756571626476534542130a98763542109de182a61d94d084277850a98765432109de122a61d8d508427a620a98765342109e9842a61d950c8427a608) (e1N e1Z (e1U [63,449,578,772,1096,1664,2192,3073] 4 0x40718367436165173654738558452022310a9876543210f4e882e5a1cd14483be920ba876125430eea18269e189450c3a6520) e1Z)) (e1U [63,388,648,833,1218,2177] 22 0x30791426850478163276265461536452143086a972534108878821aa5d48d04221e1086a97543120883812a25d9508c421fe008a69725431088748229a5d490c4221d108a697541320883422a61d950c8421fd00a98764532106f3082a61d950c841bcc10a897645231062e882a25d9508c418ba10a897654231062a80aa61d914c8418b920a987654321062e442a61d950c8418a902a98764532106e6182a61d950c841b9850a89764523106bd882a25d9508c41af610a98764532106bd482a61d950c841af510) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1792,2336] 2 0x514098763461865273457765562202334109a876521430e9b006a61d950c843a6a01) e1Z) (e1U [63,386,644,1160,1856,2241,2320] 2 0x70365453168157236175472653721426309b876432510b27082e61d90d4842c9a20) (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,2592,3200] 0 0x635275371606582437436556014422310) e1Z))))

private def e1h1TRLLLLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,584,900,1217,1538,2370,2561] 7 0x1d504904d9cc899d514d98558d48502a61d914c84318c20a9876543210c63042e5e1950c04b14c04b9876453201d46282e61d950c80751890a9786453210d45482a5e1950c84351510) e1Z) (e1U [63,449,578,1156,2568,3088] 11 0xc1d1a15a00651c114de09d159a094d95084c842ad9e04d490266920ab8671352408fa282ea1d854d0823e860876a9054321715c82a61d950c84274700a98763542109ad882a61d950c842616019a76824513082d4826a1d85148c1db460a978625431082cc82a619c550c81db2a0) (e1N e1Z (e1U [63,388,648,834,1217,1296,2208,2561] 1 0x140dd0a011c5a09589595d15984c84d02a61d950c807abc02) e1Z)) (e1U [63,388,648,834,1217,2305] 18 0x67041825907358144265265615536732134086a972534107b38821aa5d48d041ece1086a975431207af812a61d950c841eae00a98764532107a7082a61d950c841e9c10a98765432017a300aa61d914c84173a20a98765432105ce842a61d914c8419a8a0a987654321066a242a61d950c8058a882a9876453210602182a61d950c84180850a89764523106c5882a25d9508c41b16109a7863542106bd48269e194d0841af510) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2144,3584] 0 0x56473182481756615486775836502332410) e1Z) (e1U [63,449,578,644,1096,1552,3328] 6 0x4071968257465805762745636546543122310a9876543210cbe882a61d950c8432aa01a9876543210c8a282a61d950c8431d8609a876251430af5282a5e18950c4299320) (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2336,2562] 0 0x36277452651665726745415312340) e1Z))) (e1U [63,705,1346,2178,2305] 33 0x4821d941194de0dd95200625949e2a50d0c841daea0950c4104e2076ba8524310413841daea1508c4104e0876ba8543210413812a25d950c84131e008a79625430131b08229e59490c04c6c108a79654230131b02229e5950c804c6c04a897625431031a882a25d9490c40c6a10a897654231031a822a25d950c840c6a04a987625431030e182a61d9490c40c3850a987654231030e122a61d950c840c384487a962543104798821ea59490c411e61087a965423104798221ea5950c8411e6048a9762543013ed2822a5d9490c04fb4908a9765423013ed2222a5d950c804fb484a87962543103ecc82a1e59490c40fb310a87965423103ecc22a1e5950c840fb304a9876254310380682a61d9490c40e0190a9876542310380622a61d950c840e0184) (e1N (e1N (e1N e1Z (e1U [63,449,642,1092,1537,2312,2624] 13 0x194d1c601145e1c55910d95da0d9d0c08c8841ee9a054c90343ca07ba68513240d0f242a619d50c84382c809a876453120e070826a1d950c48381c10ba867152430d02282ea19d4490c3408909a687154230d6148269a1d4508c3585109a867154230c192826a19d4508c306490b9687153420cf8c82e5a1d44d0833e310) e1Z) (e1U [63,449,578,644,776,1537,3088] 7 0x915da0e5d820c9058d5a1609d8dd0550c842a61d914c842b0a20b9678451230a9e482e619d14c482a78a0b9876453210a9e182a59e11448c292520a9867453120a49282a61d914c84292460) (e1N e1Z (e1U [63,449,578,644,1288,1537,2576,3104] 0 0x60573287065405145736345723414322610) e1Z)) (e1U [63,388,705,1346,2178,2305] 23 0xa1d8c4d451a1c1215da1c589cd5195084c21ea58950c4239e2087a965243108e78421ea59508c4239e0887a965432108e3812a61d950c84236e009a78635420164708269e194d080591c109a786543201647022a61d8d5084191a20a9876534210646842a61d950c84191a08a987635421063a182a61d94d08418e850a987654321063a122a61d8d5084231620a98765342108c5842a61d950c842316089a8763542016292826a1d94d08058a4909a876543201629222a5e18d508418a320a9786534210628c42a5e1950c8418a308) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2208,2561] 0 0x50731680748167165645386485442233210) e1Z) (e1U [63,388,706,1345,2177,2568,3088] 6 0x70365306478047565416265753412421309a786345210c3a48269e194d08430c902a9876354210aba1821ea58950c43246208a976245310c59282a5e18d50842d2320) e1Z)))

private def e1h1TRLLLL : E19B.Tree :=
  e1N e1h1TRLLLLL (e1U [63,449,1537,2562] 55 0x10a1d964d50e61c59e4190e2098e94e19d1c9644841edaa4550c8039d207b6a95143200e7441edaa5504c8039d087b6a95431200e7412a5a1d50c84077d007ba691543200e7281ee9a5450c8039c907ba695413200e7221ee9a550c48039c84a98675432101df201eea58550c8039c607ba965143200e7141eea59504c8039c487ba965431200e7112a61d950c84077c40a98762543101db082a61d9490c4076c10a98765423101db022a61d950c84076c04ba687154320192482e9a1d450c8064910ba687541320192422e9a1d50c48064904ba867154320192282ea19d450c8064890ba867541320192222ea19d50c48064884ba876154320192182ea1d9450c8064850ba876541320192122ea1d950c480648449a68715432017548269a1d450c805d5109a68754132017542269a1d50c4805d5049a8671543201752826a19d450c805d4909a8675413201752226a19d50c4805d4849a8761543201751826a1d9450c805d4509a8765413201751226a1d950c4805d444a968715432016cc82a5a1d450c805b310a968754132016cc22a5a1d50c4805b304a986715432016ca82a619d450c805b290a986754132016ca22a619d50c4805b284a987615432016c982a61d9450c805b250a987654132016c922a61d950c4805b244) e1h1TRLLLLR

private def e1h1TRLLLRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,772,1160,2688,3136] 7 0x1cd15861410619dd8514d909d15951c80c8c42e5a1cd5048342920b9687534120d0a442a61d914c8436c620a9876543210db1842a61d950c84363601a9687354120bb1482a5a1d4d0482ec510) e1Z) (e1U [63,449,642,1284,1600,2120] 20 0x5160749837314684659375783436586452022107b9681532409c7281ee5a144c90271c909a8675431209c32026de18d4850267c209b78653214099f0426de195084c260c01b76981534209c6c82dda6144d08271b10a96875432109c2c02e61d8d4904267a20b987653241099e842e61d9508c4260a01ab687152340732482ada1d448d01cc910ba867152430732282ea19d4490c1cc8909a8671542306992826a19d4508c1a6490a9687154320698c82a5a1d450c81a6310) (e1N e1Z (e1U [63,449,578,644,1096,1537,2816,3200] 4 0x72451685618717836742586445630422310a9876453210f0e182a61d950c843c3850a9876453210ec5482a61d950c843b1510) e1Z)) (e1U [63,449,1602,2116,2184,2320] 8 0x562767254838032764135753464654131209a8765432105a70826a1d950c84163c01a98765432105a6882a61d950c84163a018a79624531056d4822a5d8950c415b4a0a879624531056cc82a25d8950c415b2a0) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1537,2208] 3 0xc19e1146540619d85d20d9520d09088d4422da5cc9054398d048b697324510e5f40aa61d950c84396d00) e1Z) (e1U [63,449,578,644,1096,1537,3328] 10 0x1095247685186706572758474384653422310a9876453210c2e882a61d950c8430ba10a9876453210c02282a61d950c84300890a9876453210bde182a61d950c842f78509a876251430ae52826a1d94850c2b9490a9786254310a4cc82a5e19490c4293310) (e1N e1Z (e1U [63,388,648,833,1218,2128,2177,2306,2592] 0 0x276307564875656162457145312430) e1Z))) (e1U [63,449,578,1156,2561] 40 0x490672185065137898741563527454368743322108b67915423047f4822d9e54508c11fd108b67954123047f4222d9e550c8411ed02a9876543210477401eea185508c0b9c607ba865142302e7141eea195048c0b9c48a9876543210473102a61d8d508411bc20a987653421046f042a61d950c8411bc08b978625431041e482e5e19490c4107910b978654231041e422ea19c550c80f28a0ba8675143203ca242ea19d504c80f2888b9876254310376182e61d9490c40dd850b98765423103761225daa0550c80f5720976a85143203d5c425daa1504c80f5708a9876543210445c02a61d8d508410c620a9876534210431842a61d950c8410c6089a7682541302d948269da14904c0b65109a7685421302d94226a1d85508c0a24609a8765142302891426a1d95048c0a2448a97862543102c8c82a5e19490c40b2310a97865423102c8c22a619c550c809d2a0a9867514320274a42a619d504c809d288) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2561,3080] 10 0x2703568542676173573984265435461403210a9876354210dfa482a61d94d08437e910a9876354210dde282a61d94d084377890ba876154320dba182ea1d9450c836e8509a786254130d2548269e194904c349510a9786254310d14c82a5e19490c4345310) e1Z) (e1U [63,449,578,644,776,1104,1537] 15 0x1408dd86522818c61c5a0d91d2151950948c422da5c48d50296d208b697523140a574122da5d48d04294d02a9786542310a4f4022e59c494d0296ca08b967521340a572222e59d490c4294c82a9876543210a4f202a61d950c84292c20a9876543210a46882a5e19508c4290920a9876543210a42282a61d950c8428f860a9786542310a21482a61d950c842884a0) (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,3584] 3 0x1d8860c559d5c98995c4d91514c84d02a61d950c843c5920a9876543210f1240aa61d950c843bc860) e1Z)) (e1U [63,450,1601,2177,2308,2568] 13 0x10215c15861cdc0d1594d91c919194c48c8421ea58d490421ac2087a9653241086b041e2a59508c4219c02a98762543105a2182a61d9490c41688508a79625431078548229e59490c41e15108a9762543107812822a5d9490c41e0490a8796254310688c82a1e59490c41a2310a8976253410684a82a25d948d041a1290) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2320,2592,3073] 0 0x4327507324763416625367561512430) e1Z) (e1U [63,194,324,648,1409,2625,3088] 5 0x101d58501609c055d89d95896184c84cd02e9e18d50482e5920b9a67253410a9a2825e9a0d45082e56208a976254310a99182a61d914c842cc320) (e1N e1Z (e1U [63,449,578,644,1096,1792,2320,2561,3200] 1 0x1cd844dd194599cd4dd19195508088c42e61d8d14843d7860) e1Z))))

private def e1h1TRLLLRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1537,2184,2816] 10 0x64517382087517356164357436576802432109a876453120dc70826a1d950c48371c10ba876152430cde182ea1d94490c3378509a786254130c1948269e194904c3065109a876254130c012826a1d94904c300490a9876254310bf0a82a61d9490c42fc290) e1Z) (e1U [63,449,578,1537,2688,3328] 16 0x784135640765184176565387387265346203210b9876254310946182e61d9490c4251850b9876542310946122e61d950c842518449a8671543209952826a19d450c82654909a8675413209952226a19d50c48265484a98762543108d5182a61d9490c4235450a98765423108d5122a61d950c84235444a9687154320870c82a5a1d450c821c310a9687541320870c22a5a1d50c4821c304) (e1N e1Z (e1U [63,449,578,644,1096,1552,2816,3073] 4 0x6148520746564525386365457437122310a9876543210f36282a61d950c843cb8609a786251430ed94826a1d89450c3a34a0) e1Z)) (e1U [63,449,578,644,1288,1552] 18 0x540731a928680467375683654254667541232107b86914235077b281ee1a5508c05d5c82a98675431207f7201ee2585094c1dec607b896542031757112a61d950c841fdc40a98765432107f3082a61d950c841fbc01b76981543206eac82a5a1d50c841fab00a98765432107e6882a61d950c841f8a01a96875432107de482a619d50c481c98a0a9876543210726182a619cd504817a4a0a98763542105e9182a59e05508c151320) (e1N (e1N e1Z (e1U [63,449,578,644,776,1537,2576,3104] 0 0x6735483064817652764725385421543210) e1Z) (e1U [63,388,648,833,1218,1296,2208] 5 0x14819d0e6011c59d59189594d15c4c84d01daa6150c04b54e04a9876543210d4f8026a1d94d0842c7c01a9876543201c8280a69e194d0806f4902) (e1N e1Z (e1U [63,449,578,644,1096,1296,1537,2592,3200] 0 0x354287657106574562564476014233210) e1Z))) (e1U [63,450,1601,2177,2816] 21 0x5194a1cc1d9521060dd609d515d88e6180c841e2a58950c4132c2078a965243104cb041e2a59508c4132c0878a965432104cb011e2a5950c84131c02a9876254310356182a61d9490c40d5850a9876542310356122a61d950c840d58448a79625431049948229e59490c41265108a79654231049942229e5950c841265048a9762543104092822a5d9490c41024908a9765423104092222a5d950c84102484a89762543103b8a82a25d9490c40ee290a89765423103b8a22a25d950c840ee284) (e1N (e1N (e1N e1Z (e1U [63,449,770,1092,1664,2184,2624] 10 0x57314680278161536743655673624502432108b697153240e1b4822da5d44c90386d10a9687543210e174026e1d8d4850384c209b876532140e130426e1d95084c382c01ba678152430d0a482e99e14490c3429109a687154230d0948269a1d4508c342510) e1Z) (e1U [63,449,578,644,1096,1168,2561] 13 0x5940e61c941a11e05d894d1d1d95190c88c41eda604c9502d0d207b689523140b3f411eda614c9042cfd02a9876543210b3b402a61d950c842cdc20a9876543210b2a482a619d4d0482c48a0a9876543210b121829da60550c82c3720a9876543210b05c02a61d950c842bc6209a876321540a29482a61d8d5084289320) (e1N e1Z (e1U [63,449,578,1092,1537,2184,2576,3104] 0 0x70346038572071664385874656415242310) e1Z)) (e1U [63,449,578,1092,2120,3584] 12 0x671329526471594351768389572459865043210ba7862514306fe482e9e194850c1bf910ba8762514306fe282ea1d94850c1bf8909b7862531406fd4826de1948c501bf5109b8762531406fd2826e1d948c501bf490b97862534106fcc82e5e1948d041bf310b98762534106fca82e61d948d041bf290) (e1N (e1N e1Z (e1U [63,584,897,1168,1346,2244,2592,3073] 1 0x194808dcd94d19505989504c54902a61d950c483b5604) e1Z) (e1U [63,584,898,1220,1537,2369,3088] 4 0x452670374263426563571561352140b9786453210c66882e5e1950c48318a04ba867354210bc228269a1cd5048354520) e1Z)))

private def e1h1TRLLLR : E19B.Tree :=
  e1N e1h1TRLLLRL (e1U [63,449,578,644,1544] 36 0x59820a637140973426854767246365745364132109b6871543203474826da1d450c80d1d109b6785430213434126da1d50c804d0d02a987654321033f4022e59c5508c0ceca08b96751423033b241ee9a150c804c4c82a98675431203372022e5d8550c80cec608b97651432033b141eea1950c084c4c44a9876543210337102a61d914c840ccc20a9876543210333042a61d950c840cbc01b769815432032ac82dda61450c80cab10a9876543210326c02a61d914c840c8a20a9876543210322842e61d950c840bea01b98763542102ce482e61d94d0840b3910b986735412027a282e619d4d04809e890b987635421027a182e61d94d08409e850a98763542102c1482a61d94d0840b0510a986735412025d282a619d4d048097490a987635421025d182a61d94d084097450a987635421022cc82a61d94d08408b310) e1h1TRLLLRR

private def e1h1TRLLL : E19B.Tree :=
  e1N e1h1TRLLLL (e1U [63,449,578,1156] 61 0x14d202a485d825d0c5a19c61164ca1d5964d50d88842a1a5d50c8405af0097a861543201678825ea19450c8059e1097a865413201678225ea1950c84058e01a987654321015f8022d9e45508c056d208b67951423015b4422d9e55048c056d088b67954320115740a6a19d50c48054d008b97615423014f1822e5d94508c053c508b97654123014f1226a1d950c48052c409a8673541201470826a19d4d048051c109a8675431201470226a19d50c48050c01b869715432015ac82e1a5d450c8056b10b869754132015ac22e1a5d50c08455b04a9876543210152c02e259c550c8053aa0b896751432014ea42e259d504c8053a88a986754321014aa02a61d8d5084051a20a9876534210146842a61d950c84051a08a9876543210142806a61d8d508404f920a987653421013e442a61d950c8404f9089b86725413010e2826e19d4904c0438909b86754213010e222e61d8950c4043860b987652431010e142e61d9508c4043848a8697154320139c82a1a5d450c804e710a8697541320139c22a61d950c8404d700a9876354210131882a61d94d08404c610a9876543210131822a61d950c8404b6019a7682541300b948269da14904c02e5109a7685421300b94226a1d85508c02d4609a8765142300b51426a1d95048c02d448a97862543100b8c82a5e19490c402e310a97865423100b8c22a619c550c802d2a0a98675143200b4a42a619d504c802d288) e1h1TRLLLR

private def e1h1TRLLRLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2562,3073] 10 0x6127043761523764617582765454321309a786453201aaa48269e1950c806aa910a9876453210aaa282a61d950c842aa89087a96254310c1d8821ea59490c43076108a976254301ba12822a5d9490c06e8490a8796254310ba0c82a1e59490c42e8310) e1Z) (e1U [63,449,578,1156,1537,2568] 23 0x1941e08d250055e01d5199ca0d0d94d9504c8841eda2854c901e0d207b68a513240783441eda2950c805d7d02a987654321098f401eea185508c159c607ba86514230567142a61d950c84262c40a9876453210987082a61d950c84261c10a987635421097e482a61d94d08425f910a9867354210962282a619d4d084258890b98762534108f6182e61d948d0423d8509a7682541307d548269da14904c1f55109a8761542306311826a1d94508c18c450a97862543107ccc82a5e19490c41f3310a9867154320620a82a619d450c8188290) (e1N e1Z (e1U [63,388,705,1346,1544,2128,2208,2305] 1 0x5c955099c1d9508d5c5958d8d0c4902a61d950c84398a02) e1Z)) (e1U [63,960,1089,2178,3328] 16 0x54826737854326631498417356364577856301120b796815430253a882de5a1450c094ea10b796854130253a822de5a150c4094ea04b987605431252e182e61d9410c494b850b987654031252e122e61d950c0494b844a79861543205398829e619450c814e610a79865413205398229e61950c4814e604a986705432152d282a619d410c854b490a986754032152d222a619d50c0854b484) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1184,1537] 3 0xc19c86255281c598514dd8d559d49090c41eda248d054390d047b698324510e4340aa61d950c8438fd00) e1Z) (e1U [63,449,578,644,1096,1537,2576] 14 0x4852367936157805668752375446814223108b697152430c3b481edaa15080c70dd048b697542310c3340aa61d950c8430bd007ba68152340a6b281ee9a1508c0694c82a9876543210c2b202a61d950c84309c20a9876453210c12482a61d914c842fb8a0a9876453210bc6182a61d914c842d5520a9876453210ae1282a61d8d5084291320) (e1N e1Z (e1U [63,960,1089,1154,1284,1544,2128,2208] 0 0x87065436386425154764761527621125430) e1Z))) (e1U [63,388,705,1346,2184] 24 0x3067452894072856836517247567458341123087a9625431041b8821ea59490c4106e1086b97543021417812a61d950c84103e009a8764532014030826a1d950c80500c109a8765432103f3006dda60550c80dbb20b769851432036ec42a61d950c840efb00a98764532102aa882a61d950c840aaa10a98765432012a680aa61d914c840e7920a987654321039e442a61d950c840e1901a987635421029a182a61d94d0840a6850a98763542103d9882a61d94d0840f66109a8763542013292826a1d94d0804ca490a9786354210284c82a5e194d0840a1310) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2120,2816] 7 0x191461e550e05c595cdd18e0c9d95948c090426e1d8d4850373c209b876532140dcf0426e1d95084c36fc01ba876251430ce6282ea1d94850c3398909a786254130ce548269e194904c339510) e1Z) (e1U [63,960,1089,1154,2116,2184] 16 0x80435767043655281647658128465674512213086ba70542315e38821ae9d4108c578e10a8976543210a138022da9c1508c578d208b6a75042315e3442a61d950c84284d00a9876453210a0f082a61d950c84283c10b89762510439fa882e25d948410e7ea10b98762510439fa482e61d948410e7e910a89762543109f9882a25d9490c427e610a98762543109f9482a61d9490c427e510) (e1N e1Z (e1U [63,388,705,1346,2120,2192,2816,3073] 2 0x65250376213467247545656440131230a9876354210f498822a5d8950c43b84a0) e1Z)) (e1U [63,449,578,644,1544,2576] 19 0x1425d0c9a1c804e6199d49214d5d90d95050c8426da1c550c8226d207b69a53204186b411edaa54c90061ad02a9876543210897401ee9a410c94569ca07ba6954320158f20aa619d50c48224c807ba960435215a7181eea5950c08563c44a9876543210893102a61d950c84223c20a987654321088b006e61d8d14841f9920b9867345120662282e61d8d1484198860a98763542107e5482a619cd50481984a0a9876354210661182e61d8d1484164320) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,2144,3584] 0 0x60473187168204617583426545752342310) e1Z) (e1U [63,449,578,644,1288,1537,2128] 12 0x71503846960148505767863435763523224107b968132450d6b281ee5a14c904359c82a9876543210d63202a61d950c84357c20b7698145320b7ac82e5e194d08433eb00b9876435210c96882e5e190d4842e3920b9876435210b2a282a619cd50482d44a0a9876354210b4d182a5a1c550c8290320) (e1N e1Z (e1U [63,388,705,1346,1544,2178,2320,2592,3073] 0 0x65057103654567626534321442130) e1Z))))

private def e1h1TRLLRLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1544,2816,3088] 5 0x11c4e195d8114e15198d094961cd950804c842e619cd504834a8a0b9876354210d2a182a5a1cd508436b520a9867354120cc5282a61d8d5084331460) e1Z) (e1U [63,388,705,1346,2120,3584] 10 0x241786073614437826165765745465321309a78645320179e48269e1950c805e79109a78654321079a406a61d914c841e78a0a987654321079e242a61d950c805e68828a97625430184d2822a5d9490c0613490a879625431084cc82a1e59490c4213310) (e1N e1Z (e1U [63,449,578,644,1096,1552,2561,3104] 0 0x56031876038506537842483552624142310) e1Z)) (e1U [63,388,706,1345,2177,2568] 14 0x508276340362787635842565167534141230a9876453210783082a61d950c841e0c10a987654320175f00aa61d8d50841a1920a9876534210686442a61d950c80591902a9876354210566182a61d94d084159850a8976354210711882a25d94d0841c46109a8763542106f12826a1d94d0841bc490a97863542105ccc82a5e194d084173310) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2561,3200] 4 0x60148727064158815734265746535224310b9687451320e5a482e61d914c84393860a9876543210e71882a5e19508c4391520) e1Z) (e1U [63,449,578,644,1096,1792,2576] 9 0xdd409a12586115d5d1950c8d21d1944088c422e59c548d034dca07ba68542301d3320aa61d950c8434bc80a9876543210d2b082a61d950c84349c01a9786453210cfe482e619cd144831f8a0b9876345210c6a182a61d914c842c24a0) (e1N e1Z (e1U [63,388,648,833,1218,1296,1568,2177,2306] 0 0x106872457662528134573353421460) e1Z))) (e1U [63,705,1346,2180,2312] 19 0x1500d9e0c205d181c95a1d94d150d90d94488419eae014d04906e2067ab850341241b842a25d950c8413be008a79635240134708229e594c9004d1c107a896542310343006a25d8d50840d1a20a89765342103468429e61950c804d0a02a987625431033a182a61d9490c40ce85087a9625431048d8821ea59490c41236108a9762543014012822a5d9490c0500490a8796253410400c82a1e5948d04100310a987625431039c682a61d9490c40e7190) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2561,3088] 7 0x1811d60501a141d1954e09c9194d5d88c4c842e5e18950c4380920ab867135240dd2282e61d8950c43708609a768254130da14826a1d85508c32d460a9786254310d98c82a619c550c83282a0) e1Z) (e1U [63,450,1601,2116,2177,2312,2576] 6 0x65631547870534634852765465124321087a96435210acf081e2a594d0842b2c028a796254310abd4822a5d8950c42ae4a0a8796254310a6cc82a25d8914c429a2a0) (e1N e1Z (e1U [63,449,578,644,1288,1552,2592,3073] 0 0x60458717065404653474652376232123510) e1Z)) (e1U [63,449,578,1092,1664,2120] 22 0x3106548792175865428678673423475652043108b6a70532418af4822da9d40c9062bd108b6a754320187f40a6a1d950c48248d009b8763521408f30826e1d94c85023cc109b8765421308bb006e1a9c14d0862bb20b86a75034218aec42e1a9d50c0861fb04a9876543210922c02e61d8d490423ca20b98765324108f2842e61d9508c422ea01ba7862514306ee482e9e194850c1bb910ba8762514306e2282ea1d94850c1b88909a78625413069148269e194904c1a4510a9786254310690c82a5e19490c41a4310) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,2306,3073] 4 0x60217506173472832616554645321340a9876543210e4a882a61d950c843958a0a8976452310efd88269e18d50807af520) e1Z) (e1U [63,388,648,833,1218,2306,3073] 10 0x2041687064571745637261553683521340a9876453210b3e882a61d950c842cfa10a9876453210be6282a61d950c842f9890a9876453210ba2182a61d950c842e8850a8976452310d55882a25d9508c43556109a786354201bf548269e194d0806fd510) e1Z)))

private def e1h1TRLLRL : E19B.Tree :=
  e1N e1h1TRLLRLL (e1U [63,960,1089,2114] 43 0x4d21d96550a61d8dc8e5216608598c615cd95084021ae9c150c843ee2086ba75043210fb8421ae9d500c843ee0886ba75430210fb8129e61950c84086e008b6a70543210fb4822da9d410c843ed108b6a75403210fb4222da9d50c0843ed04a978654321021b4022e99c150c843eca08ba675043210fb2422e99d500c843ec888ba675430210fb212a61d950c84086c80a9876254310217082a61d9490c4085c10a9876542310217022a61d950c84085c04b7986154302206882de619450c0881a10b7986541302206822de61950c40881a04b9786154302206482e5e19450c0881910b9786541302206422e5e1950c40881904b9876154302206282e61d9450c0881890b9876541302206222e61d950c40881884a79861543202058829e619450c8081610a79865413202058229e61950c48081604a9786154320205482a5e19450c8081510a9786541320205422a5e1950c48081504a9876154320205282a61d9450c8081490a9876541320205222a61d950c48081484) e1h1TRLLRLR

private def e1h1TRLLRRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1537,2568,3328] 10 0x6034578051687306558346274543762143210b9867354120caa282e619d4d04832a890b9876354210caa182e61d94d08432a850a9867354120c2d282a619d4d04830b490a9876354210c2d182a61d94d08430b450a9678154230ac4c82a59e14508c2b1310) e1Z) (e1U [63,449,578,1156,2312,3584] 12 0x73146830761840614873658457434365522210ab76815234073e282adda1448d01cf890ba78615243073e182e9e194490c1cf8509b67815324073d4826d9e144c901cf5109a87615423073d1826a1d94508c1cf450b968715342073cc82e5a1d44d081cf310a986715432073ca82a619d450c81cf290) (e1N e1Z (e1U [63,584,900,1217,1538,2370,2561,3088] 2 0x4250634235264345615616352140ba867354201ed628269a1cd50843b5520) e1Z)) (e1U [63,449,578,644,1096,1792] 18 0x5630472918a73461817542648553646570223108b9671523406b72822e59d448d01adc908b9675423016b320aa61d950c841abc80a98764532106ab082a61d950c841aac10a98765432106a7006a61d914c841a8a20a98765432106a2842a61d950c841a7a01a978645321069a482a5e1950c841a6910a9876453210696282a61d950c841a5890a9876453210692182a61d950c841a4850a98764532105b1282a61d950c8416c490) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1568,3073] 0 0x40569783170654836543423724721326510) e1Z) (e1U [63,449,578,644,1096,1552,2592] 6 0x56408317908436774653824376265421253107b6a8532041cb3411edaa10c94070ed02a9876543210cbf401ee9a1508c0696c82a9876543210cbb202a61d950c8432dc01) (e1N e1Z (e1U [63,388,705,1346,1544,2128,2208,2305,2562] 0 0x276065470561724456465451331230) e1Z))) (e1U [63,194,772,1345,2689] 21 0xc11461d90194a1c059e120995e0549d5884cc2a61d8d5084119c20a9876534210467042a61d950c84119c08b769a2541302f2482dda694904c0bc910b769a5421302f2422e69d8950c40bc860b9a765243102f2142e69d9508c40bc848867a92541302f188219ea54904c0bc610867a95421302f18222a59c950c40bc4a08a9675243102f12422a59d508c40bc488a68971542302b09829a25d4508c0ac250a68975412302b0922e19e45508c0ac1a0b86795142302b0642e19e55048c0ac188) (e1N (e1N (e1N e1Z (e1U [63,449,642,1092,1537,2120,2576] 12 0x6524784715860746538275634856413322108b6a7143250b4b4822da9d50c806cfd029b786542130dfb4022e99c54c9028cca09b876542130ddf2026e1d8d4850374c20ba786241530d6e482ea19c5094c3218a09a786254130d5d4826a19c5508c2ff4a0a9876254310d74c82a61d8550c82f1260) e1Z) (e1U [63,449,578,644,776,1104,3200] 7 0x118a5461dc1618505959cd61589d14c890c42a61d950c842ada20a9876543210aa2806a5e19508c42a3920a9876543210a76182a61d950c84299620a9876543210a4d806a5e19508c428b520) (e1N e1Z (e1U [63,449,578,644,1288,1537,2128,3200] 6 0x65712484617501754637256357603324210b7698145320ef2c82e61d94d0843d0b00b9876435210f3a882e9e188550c3be9209a876152430eb1182a5a1c550c8396320) e1Z)) (e1U [63,388,648,833,1218,3088] 9 0x1941c8e125c1214d608d909c594d5904850c2a25d9148c41eea20a89765423017a680aa61d914c841ee920a98765432017a640aa61d914c841be8a0a98765432106f2206a61d914c8420286097a863524016c988269e18d50805b2520) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,2177,2336] 3 0x18109d41d08e11c5958d895d854c48d021ee994d0087b5e04a9876543210ecf802a25d9508c4390a02) e1Z) (e1U [63,388,705,1346,2184,2562,3073] 10 0x5062760358201475264747553644311230a9876453210cae482a61d950c8432b910a9876354210aaa182a61d94d0842aa85087a96254310c058821ea59490c43016108a976254301be52822a5d9490c06f9490a8796254310b3cc82a1e59490c42cf310) (e1N e1Z (e1U [63,388,648,833,1218,1296,2144,2177,2306,3584] 0 0x2163416542626616530354521340) e1Z))))

private def e1h1TRLLRRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,705,1346,1540,2436,2562,3073] 9 0x5c8145c0c99d450995190d594d0842ade18d5004b14860ab786534012c52142ade1950c04b148489a867354201c512826a19d4d0807144909a867543201c51222a5a1cd5084314320a9687534210c50c42a5a1d50c84314308) e1Z) (e1U [63,449,578,1540,2688,3080] 12 0x375426848062756154728795362744365103210b97862543109d2482e5e19490c4274910b9876254310952182e61d9490c42548509a6871543209b548269a1d450c826d5109a8671543209b12826a19d450c826c4909a8761543209111826a1d9450c8244450a97862543108a0c82a5e19490c4228310) (e1N e1Z (e1U [63,449,578,644,1096,1792,2128,3104] 1 0x18c1d161cd4991c54915d994d15848108c42e61d94d0843c2a01) e1Z)) (e1U [63,449,578,644,1288,3136] 17 0x1d00e245941c51961506189a1d4d91951c8c8c42dda60550c8213b20b769851432084ec42a5e1950c84210b00a9876453210832882a61d950c8420ca10a987654321081e806a5e1914c84200920a9786543210802442e619cd50481cc8a0b9867534120732242a61d914c841fd620a98765432107f5842a61d950c841f66019a8671523405fd2826a19d448d017f490a9687154320560c82a5a1d450c8158310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1537,2592] 3 0x95a0d1e595c419615cd1219d1450c88c41eda2548c503a2d047b698532410e8b40aa61d950c843a1d00) e1Z) (e1U [63,449,578,644,1096,2128,3200] 13 0x1584d1e0549cda41a1d0d21c90d95580908c42e1a9c0d508753b20b86a7530421d42c22e61d94d084339b00b9876435210c72882e61d94d0842f6a01ba876215430b7648261a9c14d08753720986a7503421d41c42a61d950c84339700a9876453210c71882a61d950c842f66019a876251430b75482e61d8d148429d320) (e1N e1Z (e1U [63,388,648,834,1217,2128,2208,2305,3584] 0 0x624635147526374265457051321430) e1Z))) (e1U [63,449,1537,2624,3200] 25 0x9961c4c0c61d950dd94621d94d64a1e8925900842ad9e0550c813c920ab6785143204f2442ad9e1504c813c908ab6785431204f2412ad9e150c8413c9029a6781543204c1482699e1450c81305109a6785413204c1422699e150c481305049a6785432104c140a6a1d8550c812f4609a8765143204bd1426a1d9504c812f4489a8765431204bd1126a1d950c8412f442a96871543204c0c82a5a1d450c8130310a96875413204c0c22a5a1d50c48130304a96875432104c0c0aa619c550c812f2a0a98675143204bca42a619d504c812f288a98675431204bca12a619d50c8412f282) (e1N (e1N (e1N e1Z (e1U [63,584,897,1168,1346,2244,3584] 1 0x8591d9c4cc9d90d5949c5954c90502a61d950c84387920) e1Z) (e1U [63,386,644,833,1288,1552,3264] 2 0x503126786715764564157623856423132097a86524130b2688269e19508c42c9920) (e1N e1Z (e1U [63,449,578,1092,1664,2184,2561,3328] 4 0x1648715480431835476825754625363210ba876152430f0e182ea1d94490c3c3850a9786254310f40c82a5e19490c43d0310) e1Z)) (e1U [63,386,644,1217,2880,3080] 6 0x15764704365546182175676362547231240b9a76154230702282e69d94508c1c089097a8625413071d8825ea194904c1c76109a78625431071d48269e19490c41c7510) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2177,2306,3088] 4 0x7462406537275675216534613521340a9876453210e8a882a61d914c84394860a8976452310ea988269e18d508079f520) e1Z) (e1U [63,449,578,644,1288,1552,2561] 13 0xc19461ca41d1961d58d950951d8e11048c841ee1a8508d42afca07b86a542301aab20aa619d50c48367c807b8a6142530abf181ee2995080c6aac44a9876543210d9f102a61d950c84366c20b9687354210d76482e619cd50483048a0b9876354210c12182a619cd50482d94a0a9876354210b65182a59e05508c297320) e1Z)))

private def e1h1TRLLRR : E19B.Tree :=
  e1N e1h1TRLLRRL (e1U [63,449,578,644,3328] 23 0x11c615a4d580d05e25905e15d20dca1594d08c842e61d8d50840cfa20b987653421033e842e61d950c840cfa08b9876543210316806e619cd50480a78a0b986753412029e242e619d50c480a7888b987635421029e182e61d94d0840a7850b987654321029e122a61d8d50840cf620a987653421033d842a61d950c840cf608a9876543210315806a619cd50480a74a0a986753412029d242a619d50c480a7488a987635421029d182a61d94d0840a7450a987654321029d122a59e05508c08e320a9678514230238c42a59e15048c08e308) e1h1TRLLRRR

private def e1h1TRLLR : E19B.Tree :=
  e1N e1h1TRLLRL (e1U [63,449,1602,2116] 44 0x98704216565873140451673235843672865432107a8b60543121cb481ea2d9410c4872d107a8b65403121cb42229e5950c8406ed007ab860543121cb281eae19410c4872c907ab865403121cb2222a5d950c8406ec80789a63542010df081e26994d080437c10789a65432010df021e269950c84036c01a78b60543121cac829e2d9410c4872b10a78b65403121cac22a1e5950c8406eb00a7b860543121caa829ee19410c4872a90a7b865403121caa22a25d950c8406ea80879a63542010de8821e6994d080437a10879a65432010de8221e69950c84036a01a97863542100de482a5e194d084037910a97865432100de422a5e1950c80436902a98763542100de282a61d94d084037890a98765432100de222a61d950c804368828a79625431014d48229e59490c40535108a79654231014d4222a5d8950c40534a08a97652431014d2422a5d9508c4053488a879625431014cc82a1e59490c4053310a879654231014cc22a25d8950c40532a0a897652431014ca42a25d9508c4053288) e1h1TRLLRR

private def e1h1TRLL : E19B.Tree :=
  e1N e1h1TRLLL (e1U [63,449,3585] 45 0x211d944dc18d06610c21d9454a0d99509ca0dd4842e9a60550c801d920ba698514320076442e9a61504c801d908ba698543120076412e9a6150c8401d902ba968154320076282ea5a1450c801d890ba968541320076222ea5a150c4801d884ba96854321007620aea618550c801d860ba986514320076142ea619504c801d848ba986543120076112ea61950c8401d8427a698154320075481e9a61450c801d5107a698541320075421e9a6150c4801d5047a698543210075409ea5a0550c801d4a07a968514320075241ea5a1504c801d4887a968543120075211ea5a150c8401d4827a986154320075181ea619450c801d4507a986541320075121ea61950c4801d4447a98654321007510a9da60550c801d320a7698514320074c429da61504c801d308a7698543120074c129da6150c8401d302a7968154320074a829e5a1450c801d290a7968541320074a229e5a150c4801d284a7968543210074a0a9e618550c801d260a79865143200749429e619504c801d248a79865431200749129e61950c8401d242) e1h1TRLLR

private def e1h1TRLRLLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,322,580,897,1160,2192,3137] 5 0x140c5d8115d848d9d89d41c9459490c50c2daa604d4902e5a20ab789124530b96481daa6054c902e56206b789142530b95482e25d85148c2a10e0) e1Z) (e1U [63,708,1345,1538,2434,2561] 13 0x10859d4dc5820c8552189d1d8d54d08426da1cd5084239c209b6875342108e70426da1d50c84239c089b6875432108e3012ea1d8d50805eb860ba8765342017ae142ea1d950c805eb8489a8673542107ad2826a19d4d0841eb4909a8675432107ad222a5a1cd5084220320a9687534210880c42a5a1d50c84220308) (e1N e1Z (e1U [63,449,578,644,1096,1537,2320,2592] 2 0x340756860817505658346357746124223107ba68532401e5f20aa61d950c843cac80) e1Z)) (e1U [63,960,1089,1154,3328] 16 0x57618294376543421698215476596147482502130a897625431053a882a25d9490c414ea10a897654231053a822a25d950c8414ea04a986725430152e282a619d490c054b890a986754230152e222a619d50c8054b884a987625431052e182a61d9490c414b850a987654231052e122a61d950c8414b844a897625431051d882a25d9490c4147610a897654231051d822a25d950c84147604) (e1N (e1N e1Z (e1U [63,960,1089,1154,2116,2184,3328] 4 0x4357674365862159218645678454760122130b8976251043e36882e25d948410f8da10a8976254310e35882a25d9490c438d610) e1Z) (e1U [63,196,328,656,1312,1601,2434] 0 0x4023756803675753466534756571122430) (e1N e1Z (e1U [63,449,578,1156,1544,2320,2688,3136] 2 0x173657435602567365456376724042123109b678135240f51482e5a1c4d5083d4320) e1Z))) (e1U [63,449,578,1092,2561] 45 0x24e01c595015860dd21d50591ca58c952595088c422da9c5508c0fcd208b6a75142303f34422da9d5048c0fcd088b6a75432013ef40aa5e1950c840fad008ba671542303f32822e99d4508c0fcc908ba675412303f32222e99d50c804fbc82a98765432103eb202a61d8d50840f9c20a98765342103e7042a61d950c840f9c08b97862543103ca482e5e19490c40f2910b97865423103ca422e61d8950c40f28a0b98765243103ca242e61d9508c40f2888b9876254310372182e61d9490c40dc850b987654231037212261a9c550c80a0720986a7514320281c4261a9d504c80a0708a97865432103adc026299c550c80a06a098a67514320281a426299d504c80a0688a98765432103ada02a61d8d50840e4620a9876534210391842a61d950c840e46089a78625413028948269e194904c0a25109a7865421302894226a1d89504c0a24a09a8765241302892426a1d95084c0a2488a9786254310274c82a5e19490c409d310a9786542310274c22a61d8950c409d2a0a9876524310274a42a61d9508c409d288) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2576,3200] 5 0x80595e0096198151cd21d589e0d1950c4c842a5e1914c84376920a9876453210dca18269e189504c331520a9786254310cbcc82a61d8950c432e2a0) e1Z) (e1U [63,960,1089,1154,1284,2120] 13 0x951da60d951c5e10d485920c959d0d584c4801daa60150c85c0e2076a98504321703842a61d950c84281e00a9876453210a03082a61d950c84280c10a98764532109fe882a61d950c8427fa10a97864531209fa482a5e1950c4827e910a98764532109fa282a61d950c8427e890a98763542109f1882a61d94d08427c610) (e1N e1Z (e1U [63,388,705,1346,1544,2128,2208,2816] 1 0x9d9141d951145c9d1915959004cc48c2a61d950c843d2c01) e1Z)) (e1U [63,705,1346,2116,2184,2305] 16 0x80527473962537158602576435864841312087ba61543208878821ee99450c8221e10a897654321087b80229e58d5084168c208a7965342105a3042a25d914c84163a20a897654321058e8429e61950c84162a0287a962543108258821ea59490c42096108a9762543107552822a5d9490c41d5490a8796254310774c82a1e59490c41dd310a987625431063c682a61d9490c418f190) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,2144,2561] 5 0x14c205d819d060859e5d16195119088cd4422da9cd08147abd048b6a7342501eab40aa61d950c843a9d00a7698154320ea1c82a61d950c843a5700) e1Z) (e1U [63,450,644,1288,1601,2177,2320] 7 0x141cc9a01d09989d1515c5954d90504cc8229e59508c4324c208a796542301c0b00aa25d914c84323a20a8976543201c0680aa61d914c842a48608a976253410b19282a1e58950c42c7320) (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2306,3584] 1 0x9c58dc5949d988590d950d5484d02a61d950c843d8860) e1Z))))

private def e1h1TRLRLLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1544,2576,3136] 5 0x1d18d60c0561d9e1560918d95191d48508c42e61d8d1484369920b9867345120cba282a61d8d5084369520a9867354120cb9282e61d8d14842b5320) e1Z) (e1U [63,449,578,1156,2688,3136] 17 0x92605594191c6104d9e5d960e14d15d18c08842ae19c5508c270920ab8675142309c2442ae19d5048c270908a86971543209e9c82a1a5d450c827a710a86975413209e9c22a61d950c84276700a98763542109b9882a61d94d08426e610a98765432109b9822a61d950c842646019a8672541308414826a19d4904c2105109a867542130841422a61d8950c4210320a9876524310840c42a61d9508c4210308) (e1N e1Z (e1U [63,388,706,1345,1544,2192,2336,2561] 1 0x181c941055c149994c995950d04cc8501e2699148c43c7c02) e1Z)) (e1U [63,449,578,644,1096,3200] 21 0x480e1651d5c852241da119520d1c955198cc842dda60550c81efb20b76985143207bec42dda61500c85eab08a9876543210796c02a61d914c841dca20a9876543210772842a61d950c841d3a01a9876453210732482a61d950c841cc910a98764532106e2182a61d950c841b8850a76981543206cdc829da61450c81b3710a98765432106adc02a61d914c8419e620a9876543210679842a61d950c8418d6019a8762514305fd4826a1d94850c17f510a9876354210560c82a61d94d084158310) (e1N (e1N e1Z (e1U [63,450,644,1288,1601,2128,2177,2336] 2 0x205760654764275457561746143133208a796542301e6300aa25d950c80797a02) e1Z) (e1U [63,449,578,644,1096,1792,2128] 10 0x51702986374361875645843236546540223108ba67032451cef2822e99d4c90073ac82a9876543210ce7202a61d950c84338c20a9876543210cdf006e61d90d48431aa20b9876534210bca806e5e190d4842dd920b9876435210b16282a61d914c842bf4a0) (e1N e1Z (e1U [63,388,648,833,1218,2192,2306,2592,3073] 0 0x67701635563427653754425121430) e1Z))) (e1U [63,449,578,1540,3073] 35 0x150825c61819d096200d91d8c9d615d0d50d8c4842ddaa0550c80a9b20b76a85143202a6c42ddaa1504c80a9b08a97865432104dec02de9a0550c80a9aa0b7a685143202a6a42de9a1504c80a9a88a98765432104dea02a61d8d5084133a20a98765342104ce842a61d950c84133a08ba68715432046e482e9a1d450c811b910ba68754132046e422ea19c550c811b8a0ba86751432046e242ea19d504c811b888ba8761543203e6182ea1d9450c80f9850ba8765413203e612269a1c550c810c5209a68751432043144269a1d504c810c5089a8671543204312826a19d450c810c4909a8675413204312226a1d8550c80e44609a8765143203911426a1d9504c80e4448a978625431032cc82a5e19490c40cb310a978654231032cc22a61d8950c40cb2a0a987652431032ca42a61d9508c40cb288) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1537,2688,3136] 9 0x9c4d9600595d1945e1d94ce1194de100c8842a61d8d5084382920a9876534210e0a442a61d950c843829089a867254130d8d4826a19d4904c3635109a867542130d8d422a61d8950c4363320a9876524310d8cc42a61d9508c4363308) e1Z) (e1U [63,449,578,644,776,1552,2592] 10 0x43057981276085239552684825763461432107b69a432051acf411edaa50c9406b3d02a9678541230ad7401ee5a90c0946b3c887ba69435201acf20aa619d50c482b5c807b9a6430521acf121eea590d4086b3c44a9876543210ad7102a61d950c842b4c01) (e1N e1Z (e1U [63,449,578,1156,1288,1552,2144,2561] 0 0x64087310457073267256654335752132410) e1Z)) (e1U [63,449,578,1092,1544,2561] 24 0x5340169878043670768425764392585462123107b6a815324068b481edaa144c901a2d107b6a854320164b40aa5e1950c84242d007ba6815324068b281ee9a144c901a2c907ba6854320164b20aa61d950c84242c80a9876453210907082a61d950c84241c10a97864532108f6482a5e1950c8423d910a98764532108f6282a61d950c8423d890b98762543108b6182e61d9490c422d8509a78625413067148269e194904c19c5109a8762541306712826a1d94904c19c490a978625431065cc82a5e19490c4197310a987625431065ca82a61d9490c4197290) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2208,3584] 0 0x6874530476575628645345775212233410) e1Z) (e1U [63,449,578,644,1096,2816,3088] 6 0x7423568680435717845364236546571022310b9867354120cf6282e61d8d5084338860a9876453210cc5882a61d950c8430f6019a786251430ba94826a1d89450c2d14a0) e1Z)))

private def e1h1TRLRLL : E19B.Tree :=
  e1N e1h1TRLRLLL (e1U [63,449,1600,2688] 37 0x19cd50a064160dc6521d850d5950c8dd891215d808426da1c550c807dd209b6875143201f74426da1d504c807dd089b6875431201f74126da1d50c8407dd02a98765432101f34026e1d8550c807bc209b8765143201ef0426e1d9504c807bc089b8765431201ef0126e1d950c8407bc029b8765432101e3006e99e0550c806f920ba6785143201be442e99e1504c806f908ba6785431201be412e99e150c8406f902ba8761543201b6182ea1d9450c806d850ba8765413201b6122ea1d950c4806d844ba8765432101b610a69a1c550c806f5209a6875143201bd44269a1d504c806f5089a6875431201bd41269a1d50c8406f5029a8671543201b52826a19d450c806d4909a8675413201b52226a19d50c4806d4849a8675432101b520ae59e0550c8069320b96785143201a4c42e59e1504c8069308b96785431201a4c12e59e150c84069302) e1h1TRLRLLR

private def e1h1TRLRLRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,584,898,1168,1345,2244,2561] 5 0x140589c185ccdc94d189950590c905426a19d4d0842f0c209a867534210bbf00ae5e1914c8434f920a9876543210d49882a61d950c48351604) e1Z) (e1U [63,388,833,1218,2120,2688] 13 0x1890561dc04d520c921595d1d8515180c84c22da5c550c0a78d208b6975143029e3442a5e1950c84277d009a87645320184b0826a1d950c80612c109a876543210847006a5e1914c841ad920a97865432106b6442a5e1950c805ac902a89763542109c5882a25d94d0842716109a78635420184d48269e194d080613510) (e1N e1Z (e1U [63,584,897,1218,1540,2372,2562,3073] 4 0x2150136324625543665746352140b9876453120ed2282e61d950c483b4890a9786453210ed1482a5e1950c843b4510) e1Z)) (e1U [63,449,578,644,1096,1168] 25 0x5e594d0aa15061d81a1d09618dd511d48cc8429da6150c84178f0096a871543205df8825aa1d50c84176e01a98765432105d7801eda604c950174d207b6895230415cf411eda614c900573d029a8765214305cb4026a1d94850c171c209a8765214305c3006dda60550c8174b20b76895042315cec42dda61500c8573b08a98765432105cac02a61d950c84171a20a98765432105c2806a61d950c8416f920a98675341205ba282a61d950c8416e860a76981543205b5c82a61d950c8416c700a98765432105ad882a61d950c8416a6019a87632154053d482a61d8d508414f320) (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2178,2305,2576] 4 0x2665734280354747216754715431230a9876543210e6b082a61d8d50843976209a876354201e51282a5e18d5084390320) e1Z) (e1U [63,449,578,644,1096,1552,2144] 9 0x21cc9946518dd601d15960c961d1d90488c422da9cd481071ed048b6a7342501c5b40aa61d950c8431dd008ba67352401b6320aa61d950c8431cc80a9876543210c6f006e1a9cd41086f4b08a9876543210c6ac02e61d8d50842f1a01) (e1N e1Z (e1U [63,388,648,833,1218,2128,2177,2306,3104] 0 0x26503476472626561563135421340) e1Z))) (e1U [63,449,578,1156,2816] 27 0x1c14a61058218d4651d055a1c995150da1d0cc88422e5d85508c128c608b9765142304a31422e5d95048c128c48a98765432104971026a19cd5048122c209a86753412048b0426a19d50c48122c089a867543120477006ea19c550c80f48a0ba8675143203d2242ea19d504c80f4888b97862543103aa182e5e19490c40ea850b97865423103aa122a61d8d508410f620a987653421043d842a61d950c8410f608a9876543210429806699e05508c0b85209a6785142302e1442699e15048c0b85089a87615423029d1826a1d94508c0a74509a87654123029d122a619c550c809f2a0a986751432027ca42a619d504c809f288) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2568,3088] 5 0x18c1d521451d9d950c9260d61c99194840c842a61d8d508437f920a9876354210dee282ae1d84d4903728609a786245130d29482a5e18950c434a320) e1Z) (e1U [63,449,578,644,776,1104,2561] 15 0xd90064a1d9c1452264614c9d8d51954908c422da5c48d502abd208b697523140aab4122da5d48d042a9d02a9786542310aa34022e59c494d02abca08b967521340aab2222e59d490c42a9c82a9876543210aa3202a61d950c842a7c20b9687451320a42482e619d14c482908a0b9876453210a3e182a61d950c84297620a9786542310a25482a61d950c842894a0) (e1N e1Z (e1U [63,584,898,1168,1348,1537,2241,2592] 1 0x1499d188d8d0dd94589584d450902a61d950c807b5c02) e1Z)) (e1U [63,449,578,644,1792,3136] 13 0x1140c5a61dd4d18605d58920d994d119d4808c42e61d8d5084229a20b98765342108a6842e61d950c84229a08b9876543210872806e5e18d5084210920b9786534210842442e5e1950c84210908b9867354120796282e619d4d0481e5890b9867543120796222a619cd50481ab4a0a98675341206ad242a619d50c481ab488) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,1537,2208] 2 0x70385146905815176846765464524233210b7689451230ebec22a61d950c843aeb00) e1Z) (e1U [63,388,833,1218,2120,2177,2562] 13 0x49da1c0d15a008e1195d14591d550c84c22de9894d00751d208b7a6523401d474426a1d950c80747d009a876453201aa70826a1d950c806a9c10a9786453210a56482a5e1950c84295910a8976354210d65882a25d94d0843596109a786354201ba148269e194d0806e8510a8976254310b5ca82a25d9490c42d7290) (e1N e1Z (e1U [63,449,578,644,1096,1792,2320,2592,3200] 0 0x37643164745674354367654512022310) e1Z))))

private def e1h1TRLRLRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1537,2568,3200] 10 0x6043587016575037672843653745462143210a9786354210dc6482a5e194d084371910a9876354210dba182a61d94d08436e8509a786254130c3d48269e194904c30f510a9786254310c2cc82a5e19490c430b310a9876254310c28a82a61d9490c430a290) e1Z) (e1U [63,449,578,1540,2568,3088] 8 0x807453645017680654727365738243654213210b97862534109ae482e61d894d0426b8a0b987625341090e182a5e18950c426b520a98762543109ad282a61d8950c4243460b978625341088cc82e61d894d042232a0) (e1N e1Z (e1U [63,388,648,834,1217,2192,2305,3584] 2 0x63572514367562327665437504121430a9876453210ee218269e18d50843c5520) e1Z)) (e1U [63,449,642,772,1096,2624] 22 0x1068293455407698314686375274535467223108b69715234084b4822da5d448d0212d108b69754230184740aa5a1d50c48210d008b96715243084b2822e59d4490c212c908b967542031847212a619d50c84210c80a987645321083f082a61d950c8420fc10a987654321083b006e5a1cd50481a6920b968753412069a442e619cd50841a68a0b986753421069a242a61d914c841fa620a98765432107e9842a61d950c841f4601a96873541205fd482a5a1d4d04817f510a98673542105fd282a619d4d08417f490) (e1N (e1N e1Z (e1U [63,449,578,644,776,1552,2592,3073] 0 0x30581765703864384272643637424165210) e1Z) (e1U [63,584,898,1168,1348,1537,2241] 5 0x4190961cdd898d5cd1895c54d4905026a19d4d048354c209a867534201d4700aa61d950c84354a20a9876543021d46812a61d950c8434f920) (e1N e1Z (e1U [63,584,897,1168,1346,1540,2244,2562,3073] 1 0x498c48d18d589145914d894502a61d950c843d9920) e1Z))) (e1U [63,706,1348,1537,2433] 17 0x4819521c1d8d414dda05511c94d194d08426da1cd5048105c209b6875341204170426da1d50c48105c089b68754321041300ae619cd5084105a20b9867534210416842e619d50c84105a08b9867543120412812ea1d8d5084129860ba8765342104a6142ea1d950c841298489a8673541203692826a19d4d0480da4909a867543120369222a5a1cd50840da320a9687534210368c42a5a1d50c840da308) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1792,2568,3088] 5 0x14c0a19dd0d59c4d95908dd6190d9505008842ad9e04d490383920ab867135240dda282ea1d854d083768609a876145230d29182a619c550c834a2a0) e1Z) (e1U [63,388,648,833,1218,2320,2592] 2 0x6048273507324876341662536751512430a9876543210b43006a61d950c842bb881) (e1N e1Z (e1U [63,449,578,1092,1544,2192,2561,3104] 0 0x7654568726051887243437564513243210) e1Z)) (e1U [63,449,578,1156,1792,2120] 17 0x191c261449145e0dcd45a0914d90d95da0c088426e1d8d485025dc209b8765321409770426e1d95084c259c01b8a6705342184ea82e299d40d08613a90b987654231092ea02e61d8d490423fa20b98765324108fe842e61d9508c4230a01ba786251430732482e9e194850c1cc910ba87625143070e282ea1d94850c1c38909a8761542306911826a1d94508c1a4450a9867154320694a82a619d450c81a5290) (e1N (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2336] 3 0x80d95e1d61191459918a1d1850c48d419e6a14d0483b5e04a9876543210f17802a61d950c843a0a02) e1Z) (e1U [63,449,642,772,1096,1537,2624] 18 0x16734528904658717682735386463503242108b697152340d334822da5d448d034cd107b6a8542301d1f40aa5a1d50c48363d008b967152430d332822e59d4490c34cc907ba68542031d1f212a619d50c84363c80a9876453210d8b082a61d950c84362c10b9687354120cfa482e5a1d4d04833e910b9867354210cfa282e619d4d08433e890a9687354120b59482a5a1d4d0482d6510a9867354210b59282a619d4d0842d6490) e1Z)))

private def e1h1TRLRLR : E19B.Tree :=
  e1N e1h1TRLRLRL (e1U [63,449,578,644,3080] 26 0x2479853653804269761748749852576536413210b7698154320362c82dda61450c80d8b10b987654321034ec02e61d8d50840cca20b9876534210332842e61d950c840c1a01b98763542102de482e61d94d0840b7910b986735412028e282e619d4d0480a3890b987635421028e182e61d94d0840a3850a7698154320361c829da61450c80d8710a987654321034dc02a61d8d50840cc620a9876534210331842a61d950c840c1601a98763542102dd482a61d94d0840b7510a986735412028d282a619d4d0480a3490a987635421028d182a61d94d0840a3450a9876354210234c82a61d94d08408d310) e1h1TRLRLRR

private def e1h1TRLRL : E19B.Tree :=
  e1N e1h1TRLRLL (e1U [63,388,705,1346] 41 0xc196091c6a5021c55a14d89dc5152098d95084c21ea58950c4075e2087a965243101d78421ea59508c4075e0887a965430211d3812a61d950c84073e008a9672543011cb2822a59d490c0472c908a9675423011cb2226a1d950c8046ac809a78635420115b08269e194d080456c109a78654320115b02269e1950c84055c01a86972543101cac82a1a5d490c4072b10a86975423101cac22a5e1950c8406ab00a987635421015a882a61d94d084056a10a987654321015a822a61d950c80455a029a78635420112248269e194d0804489109a78654320112242269e1950c84047901a9876354210122282a61d94d084048890a9876543210122222a61d950c80447882a987635421014e182a61d94d084053850a987654321014e122a61d8d508404e620a9876534210139842a61d950c8404e6089a8763542010c92826a1d94d0804324909a8765432010c9222a5e18d5084032320a97865342100c8c42a5e1950c84032308) e1h1TRLRLR

private def e1h1TRLRRLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1288,2576,3136] 6 0x473682036481774563654587627645122310b9786345210d96482e619cd14483278a0a9876453210da5882a61d950c84361601a9867354120ba9282a5a1c550c82ad320) e1Z) (e1U [63,449,578,1156,1544,2561] 23 0x1142086a5cc1d5a01d5198a1d10d94d950c48841eda2854c901e1d207b68a513240787441eda2950c805d8d02a98765432109ab401eea185508c15ac607ba8651423056b142a61d950c84269c40a98764532109a3082a61d950c84268c10b978625431097e482e5e19490c425f910b9867254310962282e619d490c4258890b98762543108be182e61d9490c422f8509a7682541307ed48269da14904c1fb5109a8761542306711826a1d94508c19c450a97862543107e0c82a5e19490c41f8310a986715432065ca82a619d450c8197290) (e1N e1Z (e1U [63,388,705,1346,2178,2305,2568,3088] 4 0x3630645705746146265453712542130a9876354210e6a182a61d8d50843c76209a876345201e89282a5e18d50843a2320) e1Z)) (e1U [63,449,578,644,776,3073] 16 0x706485319043516987613327627857863254210b9876453210596882e61d950c84165a10b967845123055a482e59e15048c156910b986745312055a282e619d50c48156890b987645321055a182e61d950c84156850a9876453210595882a61d950c84165610a9678451230559482a59e15048c156510a9867453120559282a619d50c48156490a9876453210559182a61d950c84156450) (e1N (e1N e1Z (e1U [63,388,648,834,1217,2128,2305,2592] 2 0x20674308475656746162575415312430a9876543201e4b00aa61d950c80790882) e1Z) (e1U [63,449,578,644,1096,1537,3088] 10 0x1260748595019605764637834576543422310b7698154320c5ac82dda61504c82f8b08a9876543210c3ec02a61d914c84309a20a9876453210c16482a61d914c842ff8a0a9876453210bd618269e189450c2d55209a876251430ae1282a61d8d5084292320) (e1N e1Z (e1U [63,960,1089,1154,1284,2120,2192,3104] 0 0x70654065643815354767651574623114320) e1Z))) (e1U [63,449,578,1156,1544] 34 0x3478021a6950754683075866284536544365122107b689153240403481eda2544c90100d107b6895432013f340a6a19d50c4810fd007ba8605423129b181eea194108c4a6c509a87654312043b1026a19d14c4810dc209a8675431204370426a19d50c4810cc01b7698153420402c82dda6144d08100b10b76985430213f2c12a61d950c8410fb00b7a6805432129aa82de9a1410c84a6a90a986754321043aa02a61d914c8410da20a9876543210436842a61d950c8410ca01a987645321042e482a61d950c8410b9109a8674531203ce2826a19d50c480f3890a98764532103ce182a61d950c840f38509a7682541302c148269da14904c0b05109a87615423025d1826a1d94508c097450a97862543102c0c82a5e19490c40b0310a986715432025ca82a619d450c8097290) (e1N (e1N (e1N e1Z (e1U [63,388,706,1345,1544,2177,2816] 7 0x180c9c601c51495d85d599094d1914c84c1e2699148c437ac20789a6542310deb041e2699508c4379c02a9876453210d0e182a61d950c843438508a976254310d412822a5d9490c4350490) e1Z) (e1U [63,960,1089,1154,2308,2568] 10 0x34658787436551473243651657432765212100a9876453210a1f082a61d950c84287c10b87690521349fe282e1da54084d27f890b87960521439fe182e1e5940850e7f850a69780534129fd8829a5e140d04a7f610a96780543129fd482a59e1410c4a7f510) (e1N e1Z (e1U [63,388,705,1346,2120,2305,2576,3200] 2 0x5724635270365725716454760143123087a96254310f49882a1e58950c43b3320) e1Z)) (e1U [63,449,578,644,1544,3088] 11 0x15180a1c6421d0959da1148da1d490d950c4c842dda60550c81beb20a98765432108a2c02a61d914c84223a20b987654321085a806e61d8d508420b920b986735412076e282e61d8d50841db860a98763542107f1482a619cd504819d4a0a9876354210675182a61d8d5084166320) (e1N (e1N e1Z (e1U [63,194,324,648,784,1409,2625,3104] 0 0x60417550762471652725661532134430) e1Z) (e1U [63,449,578,644,1096,2320,3200] 9 0x19061d4d1d58c6021c54d9510d599600888c42e61d90d48435ca20b9876534210d62806ea1d84950c2dd860a7698154320d39c82a61d950c84342700a9876453210c9d882a61d950c843066019a786251430b85482a5e18950c42a3320) (e1N e1Z (e1U [63,449,578,644,1096,1552,2144,2816,3200] 0 0x261576571861535742765475304422310) e1Z))))

private def e1h1TRLRRLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,584,897,1218,1552,2372,2592] 1 0x181cd500c91d89059c915d8d44944d02a61d950c84335c01) e1Z) (e1U [63,449,578,1537,2564,3136] 18 0x682357427418657065454398362548763013210b97862543109a6482e5e19490c4269910b97865423109a6422e61d8950c42698a0b98765243109a6242e61d9508c4269888a9786254310989482a5e19490c4262510a9786542310989422a61d8950c42624a0a9876524310989242a61d9508c4262488a978625431085cc82a5e19490c4217310a978654231085cc22a61d8950c42172a0a987652431085ca42a61d9508c4217288) (e1N e1Z (e1U [63,388,705,1346,2184,2320,2592,3073] 0 0x5660573204517745465637443211230) e1Z)) (e1U [63,194,324,648,1409,2625] 12 0x340187654052876061582567872761213340a9876453210743082a61d950c841d0c10b987645321060e482e61d950c84183910b8a67352410576282e299d4c90415d890a896745231060d882a259d508c41836109a8763542105751826a1d94d08415d450a98764532105d8c82a61d950c84176310) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2592,3073] 0 0x25087648704156568635346765431242310) e1Z) (e1U [63,388,706,1345,2120,2177,2816] 7 0x549d8c1d952091d95059594a1d410c84c269e1914c8434cc209a786543210d33042a61d950c80747c02a9876354210d0d882a61d94d0843436109a876354210ce92826a1d94d08433a490) (e1N e1Z (e1U [63,449,578,772,1096,1168,1537,2144,2688] 2 0x6375128057165174652746650443223107b698432510f6340aa5e1950c843d7d00) e1Z))) (e1U [63,449,578,1664,3076] 26 0x42306578957432686318758749326547543610210b76a805432149ec82ddaa1410c8527b10b76a854032149ec22a61d950c8413db00b98762543104e2882e61d9490c4138a10b98765423104e2822e61d950c8412ea01ba68715432048a482e9a1d450c8122910ba68754132048a422ea19c550c81218a0ba867514320486242ea19d504c8121888ba8761543203fa182ea1d9450c80fe850ba8765413203fa12269a1c550c81125209a68751432044944269a1d504c81125089a8761543203b11826a1d9450c80ec4509a8765413203b1122a5e18950c40d3320a978652431034cc42a5e19508c40d3308) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2576,3136] 5 0x141a05ccd5da01d15a11d88d950959d0848c42a61d914c843839209b867254130dee2826a1d89504c36b520a9786254310da4c82a619c550c832e2a0) e1Z) (e1U [63,449,578,644,1096,1168,1792] 7 0x519409e60e99d506159cc9511d959008cc8426a1d94850c2c2c209a876521430b07006a61d950c842c2a20a9876543210b06806a61d950c842c0920a9867534120afe282a61d950c842bf860) (e1N e1Z (e1U [63,449,578,772,1160,1552,2688,3136] 2 0x1823567562846536542546627547132310b9687354120f52482a5a1cd50483b7520) e1Z)) (e1U [63,449,578,1092,1664,2568] 17 0x1c900da165854d215099dce5219d4c9518408c422da5c5508c257d208b69751423095f441edaa150c80656d02a9876543210957402a61d914c84254c20a98765432109530426a1d950c48250c01a987635421093e482a61d94d08424f910a987635421092a282a61d94d08424a890b98762534108f2182e61d948d0423c8509a7862541306a948269e194904c1aa510a97862543106a0c82a5e19490c41a8310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2816,3200] 3 0x609cd81c521945cd59c91d9591508cc842a61d950c843bb860a9876543210edd882a61d950c843b1601) e1Z) (e1U [63,584,897,1218,1552,2372,3073] 4 0x635720526635473614572654113240a9876543210cd6882a61d950c84315a02b9876453120bc228269a1cd5084352520) e1Z)))

private def e1h1TRLRRL : E19B.Tree :=
  e1N e1h1TRLRRLL (e1U [63,449,578,644,776] 40 0x6730415a982075342981a61586252476786543210a698715432024f8829a61d450c8093e10a698754321024b806a61d950c84091e009b6781523402434826d9e1448d0090d109b67854203123f4126da1d508c048fd02a967854123023b4026e19c5508c090ca09b8675142302432426dda15008c48fc889b86754320123f20aa619d50c4808ec809b8761543202431826e1d9450c8090c509b78654032123f1226e1d950c0848fc44a987654321023b102a61d914c8408dc20a9876543210237042a61d950c8408cc01b987645321022e882e61d950c8408ba10b987654321022a806e59e11448c089920b9678541230226442e619d14c480898a0b9867543120226242e61d914c84089860b9876543210226142a61d914c8408b620a987654321022d842a61d950c8408a601a9678451230225482a59e15048c089510a9867453120225282a619d50c48089490a9876453210225182a61d950c84089450) e1h1TRLRRLR

private def e1h1TRLRRRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1537,2816,3136] 9 0x1c58d520c19461dc589d51a0d1551d88108c42e619cd50483468a0b9867534120d1a242e619d50c48346888a9786354210d8d482a5e194d084363510a9786543210d8d422a619cd50483104a0a9867534120c41242a619d50c48310488) e1Z) (e1U [63,449,578,1156,2561,3136] 22 0x574268167314584017859826354366354032210ba786154320982482e9e19450c8260910ba786541320982422ae19c5508c2498a0ab867514230926242ae19d5048c249888976a8154320931c825daa1450c824c710976a8541320931c22a61d950c84273700a98763542109a5882a61d94d084269610a98765432109a58226a1d89504c20e5209a8765241308394426a1d95084c20e508a978625431081cc82a5e19490c4207310a978654231081cc22a619c550c81d32a0a986751432074ca42a619d504c81d3288) (e1N e1Z (e1U [63,449,578,644,1096,1552,2144,3200] 3 0x14de18498dd50191d61d09cd519410488c42e1a9cd41087c5b08a9876543210f32c02e61d8d50843c0a01) e1Z)) (e1U [63,449,578,644,1096,2320] 19 0x200d51e4590145cda5d5860d951a11dd18888c425aa1c550c81d1e2096a87543210743806a61d950c841cfe008b96713245073b2822e59d4c9005cdc82a9876543210733202a61d950c841cbc20a987654321072b006e61d90d4841c9a20b9876534210722806e619cd144817c8a0b98763452105ee1829da60550c81ae720a9786543210699c02a61d914c84196620a987654321061d80669e189450c17c520a98764532105bd282a5e18950c4153320) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2144,3073] 0 0x78041650461278615765257436332532410) e1Z) (e1U [63,449,578,644,1096,1552,3073] 10 0x5604291870746546785387236547853122310b7698145320c7ac82dda61504c82f9b08a9876543210cc2c02a61d950c8432da20a9876543210c9a482a61d950c843218a0a9876543210c6e18269e189450c2d95209a876251430af1282a61d8d5084298320) (e1N e1Z (e1U [63,449,578,644,776,1104,1568,2561,3200] 0 0x508712604657674382864654341225310) e1Z))) (e1U [63,449,578,1537,2688] 39 0x109da04d641d8560a51d9461d94e4c91950e00c8426da1c550c8132d209b6875143204cb4426da1d504c8132d089b6875431204cb4126da1d50c84131d02a98765432104c3401eea58550c80d5c607ba96514320357141eea59504c80d5c487ba96543120357112a61d950c8412fc40a98762543104bb082a61d9490c412ec10a98765423104bb022a61d950c8412ec04b9786254310446482e5e19490c4111910b9786542310446422e5e1950c84111904b98762543103ae182e61d9490c40eb850b98765423103ae122e61d950c840eb844a9786254310429482a5e19490c410a510a9786542310429422a5e1950c8410a504a9867254310425282a619d490c4109490a9867542310425222a619d50c84109484a987625431037d182a61d9490c40df450a987654231037d122a61d950c840df444a97862543102fcc82a5e19490c40bf310a97865423102fcc22a5e1950c840bf304) (e1N (e1N (e1N e1Z (e1U [63,449,642,1092,1544,2128,2592] 4 0x4376586587128035675293486765412432108b6a7534201b4340a6de194904c37fd009b876524130def2026e1d94904c370c01) e1Z) (e1U [63,449,578,644,776,1104,3584] 5 0x1901cca065c20590c59ca0d55cd91954908c42a5e19508c42a5920a9876543210a96282a61d950c842a0860a9786542310a35482a61d950c8428d4a0) (e1N e1Z (e1U [63,449,578,644,1288,1552,2144,3200] 2 0x50872160567374686543725664543123210b9876354210f52c02e61d8d50843caa01) e1Z)) (e1U [63,449,578,1092,1537,2120] 32 0x735841965713680841562687432496652243108b6a715324066b4822da9d44c9019ad108b6a754320162b40a69e1950c4822ed008ba6715324066b2822e99d44c9019ac908ba6754320162b20a6a1d950c4822ec809a8764531208b70826a1d950c4822dc10b86a715342066ac82e1a9d44d0819ab10b86a754302162ac12a5e1950c8422eb00b8a6715342066aa82e299d44d0819aa90b8a6754302162aa12a61d950c8422ea80a98764532108b6882a61d950c8422da10ba7862514306da482e9e194850c1b6910ba8762514306da282ea1d94850c1b68909a78625413061548269e194904c1855109a8762541306152826a1d94904c185490a9786254310614c82a5e19490c4185310a9876254310614a82a61d9490c4185290) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2144,2561] 2 0x38512747615801757456562486642332108ba67342501ebf20aa61d950c843bac80) e1Z) (e1U [63,449,578,644,1096,2576,3200] 8 0x5067328031867575462489637654654122310b9876345210d72482e61d8d148431c860a7698154320d4dc82a61d950c8434b700a9876453210cb9882a61d950c8430a601a9876453210ba9482a61d8d50842ad320) e1Z)))

private def e1h1TRLRRRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2128,2688] 9 0x15861c9010dda1ca18d148e189d4d580c490422da9c0d490736d208b6a7534201c5f40aa61d950c84373d009a876543120dcb0826e1d94904c36ec01ba786215430ce248269e189504c31d5209a876254130c71282a5e18950c431a320) e1Z) (e1U [63,449,578,1664,2816,3073] 16 0x475361860741854175682347285766543203210ba8671543209ce282ea19d450c8273890ba8675413209ce222ea19d50c48273884ba786154320946182e9e19450c8251850ba786541320946122e9e1950c482518449a6871543209cd48269a1d450c82735109a6875413209cd42269a1d50c482735049a8761543209451826a1d9450c82514509a8765413209451226a1d950c48251444) (e1N e1Z (e1U [63,449,578,644,1096,1792,2192,3073] 4 0x3761480762117562587646554652433210b9867435120f36882e619d0d4483be920ba876125430ea61826a19c548d03a54a0) e1Z)) (e1U [63,194,324,897,1544,3137] 12 0x430518760418670728567522675851231430a79864532108128829e61950c84204a10ba786354120742482e9e194d0481d0910ba876354210742282ea1d94d0841d08908a69725413060d48229a5d4904c1835108a96725431060d2822a59d490c4183490a78961542305749829e2594508c15d250) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1568,2561] 3 0x149825e0c4119de1a14d9115d91504c88c41eda2508c543a4d047b698432510e9340aa61d950c843a3d00) e1Z) (e1U [63,388,648,833,1218,2177,3088] 7 0x11d8ca18121cc9d4d49d858d15854850c2a25d9148c4316a20a8976542310be280aa61d914c84316920a9876543210be240aa61d914c8429e86098a76352410b198826a1d8d50842c6520) (e1N e1Z (e1U [63,388,648,833,1218,1296,2144,2177,3584] 1 0x5c99585c959d89459d1514cc84d02a61d950c843d8902) e1Z))) (e1U [63,449,1600,2688,3328] 15 0x1d5061a5a0495d152584dc9e190e1d15950c8c8042ea1d8550c813e860ba8765143204fa142ea1d9504c813e848ba8765431204fa112ea1d950c8413e8429a8671543204f92826a19d450c813e4909a8675413204f92226a19d50c4813e4849a8675432104f920aa5a1c550c813e320a96875143204f8c42a5a1d504c813e308a96875431204f8c12a5a1d50c8413e302) (e1N (e1N (e1N e1Z (e1U [63,960,1089,1154,1284,1544,2128] 4 0x9870265437367215485261426757461415230a9876543210e270829e2595048c388a20a9786543120e22482a61d950c843888a0) e1Z) (e1U [63,449,578,644,1096,1296,2208] 7 0x54125a1cc21519dd1861914d1d5d5888cc8425ae1d14c842e5e01a9876543210b938026a1d94850c2e3c01b7689450231b8ac22a61d950c842e1b00a9876543210b82806a61d950c842d4601) (e1N e1Z (e1U [63,449,578,1092,1664,2184,2576,3328] 2 0x5617176480317663457284646524353210ba876142530f32182a5e18950c43d4320) e1Z)) (e1U [63,388,834,1217,2184,2561] 16 0x7084526063481546275274556773543121307b6981543207b3481eda61450c81ecd109a87654321094f4026a1d914c841d9c209a8765432107670426a1d950c841d8c02a978635421068a482a5e194d0841a2910a9876354210756182a61d94d0841d585097a8625431096d8825ea19490c425b6109a7863542107b548269e194d0841ed510a8976254310668a82a25d9490c419a290) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1537,2192,2816] 4 0x17286453058761566254774546503422310a9876543210f27082e61d8d14843a5860a9876453210eb9482a619cd504839e4a0) e1Z) (e1U [63,449,578,644,1288,1552,3104] 2 0x6540318790753604753268572665342143210a9687543210daec02a61d950c84366a01) e1Z)))

private def e1h1TRLRRR : E19B.Tree :=
  e1N e1h1TRLRRRL (e1U [63,194,324,897,3137] 21 0x101c58d6158205cd008da1cdc950959944850c2e61d8d50840bca20b98765342102f2842e61d950c840bca08ba7863541202b2482e9e194d0480ac910ba7865431202b2422ea1d8d50840ac8a0ba8765342102b2242ea1d950c840ac888a98763542102f1882a61d94d0840bc610a98765432102f182269e18d50480ac5209a7865341202b144269e1950c480ac5089a8763542102b12826a1d94d0840ac4909a8765432102b1222a61d8d5084092260a9876534210248942a61d950c84092248) e1h1TRLRRRR

private def e1h1TRLRR : E19B.Tree :=
  e1N e1h1TRLRRL (e1U [63,449,578,3584] 32 0x9075432686408325970546873275433276865431210b978625431015e482e5e19490c4057910b978654231015e422e5e1950c84057904b987625431015e282e61d9490c4057890b987654231015e222e61d950c84057884b9876254310126182e61d9490c4049850b9876542310126122e61d950c84049844a978625431015d482a5e19490c4057510a978654231015d422a5e1950c84057504a987625431015d282a61d9490c4057490a987654231015d222a61d950c84057484a9876254310125182a61d9490c4049450a9876542310125122a61d950c84049444a97862543100ecc82a5e19490c403b310a97865423100ecc22a5e1950c8403b304a98762543100eca82a61d9490c403b290a98765423100eca22a61d950c8403b284) e1h1TRLRRR

private def e1h1TRLR : E19B.Tree :=
  e1N e1h1TRLRL (e1U [63,960,3073] 40 0x450297386987065432286753367249542638835476110b69870543210aa882da61d410c842aa10b69875403210aa822da61d50c0842aa04b69875432010aa80ae5a1c150c842a920b96875043210aa442e5a1d500c842a908b96875430210aa412e5a1d50c8042a902b98670543210aa282e619d410c842a890b98675403210aa222e619d50c0842a884b98675432010aa20ae61d8150c842a860b98765043210aa142e61d9500c842a848b98765430210aa112e61d950c8042a842a69870543210a98829a61d410c842a610a69875403210a98229a61d50c0842a604a69875432010a980aa5a1c150c842a520a96875043210a9442a5a1d500c842a508a96875430210a9412a5a1d50c8042a502a98670543210a9282a619d410c842a490a98675403210a9222a619d50c0842a484a98675432010a920aa61d8150c842a460a98765043210a9142a61d9500c842a448a98765430210a9112a61d950c8042a442) e1h1TRLRR

private def e1h1TRL : E19B.Tree :=
  e1N e1h1TRLL (e1U [63,449,1538] 76 0x354209186a705867249907426388375236478543261107b69a05432106f481eda69410c841bd107b69a54032106f421eda6950c0841bd049a68754321008f401ee5a8150c841bca07b96a50432106f241ee5a9500c841bc887b96a54302106f2126a19d50c84023c807b9a605432106f181ee699410c841bc507b9a654032106f121ee69950c0841bc449a87654321008f1026a1d8950c4022c209a87652431008b0426a1d9508c4022c089a87654321008b0126e1d950c84020c01b769a05432106ec82dda69410c841bb10b769a54032106ec22dda6950c0841bb04a968754321008ec02de5a8150c841baa0b796a50432106ea42de5a9500c841ba88b796a54302106ea12a619d50c84023a80b79a605432106e982de699410c841ba50b79a654032106e922de69950c0841ba44a987654321008e902a61d8950c4022a20a987652431008a842a61d9508c4022a08a987654321008a812e61d950c84020a01ab68715432005a482ada1d450c8016910ab68754132005a422ada1d50c48016904ab86715432005a282ae19d450c8016890ab86754132005a222ae19d50c48016884ab87615432005a182ae1d9450c8016850ab87654132005a122ae1d950c480168449a68715432004948269a1d450c80125109a68754132004942269a1d50c480125049a8671543200492826a19d450c80124909a8675413200492226a19d50c480124849a8761543200491826a1d9450c80124509a8765413200491226a1d950c48012444a9687154320048c82a5a1d450c8012310a9687541320048c22a5a1d50c48012304a9867154320048a82a619d450c8012290a9867541320048a22a619d50c48012284a9876154320048982a61d9450c8012250a9876541320048922a61d950c48012244) e1h1TRLR

private def e1h1TRRLLLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,3104] 3 0x9419d21815d0cdd61189d855d584c850c2a25d9508c06eba02a9876543201bae40aa61d950c8429e881) e1Z) (e1U [63,388,706,1345,2177,3584] 13 0x41949e010595c09d19551d9ca0d950d084c269e18d50842379209a7865342108de44269e1950c842379089a7865432108da40aa61d8d50841e6860a987653421079a142a61d950c841e68488a97625431087d2822a5d9490c421f4908a97654231087d222a5e18d50841ea320a97865342107a8c42a5e1950c841ea308) (e1N e1Z (e1U [63,388,705,1346,1544,2192,2305,2562] 4 0x627554627015662536757434313124087a96452310f23082a61d914c843988608a976254301ead282a1e58950c439f320) e1Z)) (e1U [63,960,1089,1154,2308] 22 0x7098432655024681643783875471546653741312076b980543213e3881dae61410c84f8e1076b985403213e3822a61d950c8414ee00a9876354210537082a61d94d08414dc10a9876543210537022a61d8d508414ca20a9876534210532842a61d950c8414ca08a9867254301526282a619d490c0549890a9867542301526222a61d8950c4149860a9876524310526142a61d9508c4149848a8976254310515882a25d9490c4145610a8976542310515822a59e0150c4944520a9678504312511442a59e1500c4944508) (e1N (e1N e1Z (e1U [63,960,1089,1154,1284,2568,3088] 4 0x8703654078435671754658643614732131520a9678354012e3a482a619cd508078e8a0a9876354210e3a1829a1e415084f89620) e1Z) (e1U [63,449,578,644,1096,1296,3584] 5 0x8195e604dc59601d459915cd95121d0c88c4269e194850c2e4920a9876543210b92282a61d950c842df8609a876231540a35282a5e18950c428d320) (e1N e1Z (e1U [63,449,578,1156,1537,2312,2688,3136] 4 0x371657156405187436576536435042322109b678153240f414826d9e144c903d0510b9687153420f40c82e5a1d44d083d0310) e1Z))) (e1U [63,449,578,1092,2120] 51 0x42149a4dd181ca615d8c56264c91520c9d950c84261add50c840f1f0098b675432103c7a021ee98150c8493e2087ba650432124f8421ee9950c84092e01a98765432103c38022da9c14c904cad208b6a750324132b4422da9d50c804c0d029b7865421303a34022e99c14c904caca08ba6750324132b2422e99d50c804c0c829b8765421303a32026e1d8d48500e2c209b87653214038b0426e1d95084c0dcc01b86a705342132ac82e1a9d40d084cab10b86a7543021302c12e5e19508c40e8b00b8a6705342132aa82e299d40d084caa90b8a67543021302a12e61d9508c40e8a80b987635241038a882e61d94c9040e2a10b9876542310372806e9e189450c09a920ba78652143026a442ea1d89450c09a8a0ba87652143026a24261a9c150c84ca720986a7504321329c4261a9d500c84c0708a97865432103a1c026299c150c84ca6a098a67504321329a426299d500c84c0688a98765432103a1a02a61d8d50840e2620a9876534210389842a61d950c840dc6019b7862531402694826de1948c5009a5109b8762531402692826e1d948c5009a490b9786253410268c82e5e1948d0409a310b9876253410268a82e61d948d0409a290) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2561,3200] 10 0x4017983576480743632876653485462513210a9786453210dd6482a5e1950c84375910b9876254310dba182e61d9490c436e8509a786254130cc148269e194904c330510a9786254310ca8c82a5e19490c432a310a9876254310ca4a82a61d9490c4329290) e1Z) (e1U [63,208,833,1410,2692,3144] 2 0x16520315642565364614263432150ba8765431209ee482629d950c8427b620) (e1N e1Z (e1U [63,449,578,644,1096,1792,2320,3200] 3 0x18115c61d059455d0d9519d15590c8088c42a61d950c843d4a20a9876543210f42806e61d8d14843bb860) e1Z)) (e1U [63,449,578,644,1537,3136] 22 0x140356879678319507652783954364875242310b769815432087ec82dda61450c821fb10b769854132087ec22a61d950c8421cb00a987635421085e882a61d94d084217a10a987654321085e822e61d8d5084207920b987653421081e442e61d950c84207908b986735412074e282e619d4d0481d3890b986754312074e222a61d8d50841f6520a98765342107d9442a61d950c841f6508a9867354120635282a619d4d04818d490a9867543120635222a61d8d5084161320a9876534210584c42a61d950c84161308) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1792,2592] 1 0x1094218de55c5951dd8d151d991440c88c426a1d94850c3a7c01) e1Z) (e1U [63,449,578,644,1096,2192,3104] 6 0x5408716170526808764682534575363243210b867a530241d5ac22e619d4d04833db00b9867534120bfe80661a9d40d08756710a9876543210cf5c02a61d950c842ff601) (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,2816,3104] 0 0x571265086116523674473665304422310) e1Z))))

private def e1h1TRRLLLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1544,2576,3073] 7 0xc1461d99c214d018d6109c98e0dd909054842e61d8d1484368920b9867345120cb6282e61d8d148432d860a9876354210da1482a619cd504832d4a0a9876354210cb5182e61d8d14842b4320) e1Z) (e1U [63,449,578,1156,2568,3328] 13 0x1cc91a0c1861d019521c991cdd4d10d95448842adda05508c24f8a0ab76851423093e242ea1d854d0823f860ba8765134208fe142a61d8d508426d620a98765342109b5842a61d950c842636019a8761542307911826a1d94508c1e4450a9687154320830c82a5a1d450c820c310a986715432077ca82a619d450c81df290) (e1N e1Z (e1U [63,449,578,644,1096,1552,2208,3328] 1 0x15c58e0189d5d51a0c95995121d084cc842e619cd50483c6a01) e1Z)) (e1U [63,449,578,644,1096,3073] 23 0x5c1908e2601cd18559e52190c94d91d51488c42dda60550c81edb20b76985143207b6c42dda61504c81e8b08a987654321078ec02a61d914c841daa20a987654321076a842a61d914c841ca920a987654321072a442a61d914c841c18a0a9876543210706242a61d914c841b6860a98765432106da14261a9c54d081b1720986a75134206c5c42a61d950c841a9700a9876453210671882a61d950c8419c6109a7862514305f548269e194850c17d5109a8762514305c12826a1d94850c170490a9876354210558c82a61d94d084156310) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,2208,3073] 0 0x70865140457861615837573646532224310) e1Z) (e1U [63,388,706,1345,2184,2320,2561] 6 0x60457045871352746764657365431221309a786534210cb308269e194d08432bc02a9876354210a6e182a61d8d50843246209a876354210c79282a1e58914c42be320) (e1N e1Z (e1U [63,388,648,833,1218,2177,2306,2576,3104] 0 0x76305647756265615437124521430) e1Z))) (e1U [63,449,578,1540,2568] 30 0x490735268570812960578462743263844365132107b6a9053241347481edaa540c904d1d107b6a954320131f40aa5e1950c84136d007ba69053241347281ee9a540c904d1c907ba6954320131f20aa61d950c84136c807ba96054321243181eea59410c8490c50a98765432104d7102a61d914c84134c20a98765432104d3042a61d950c84133c01b9786253410436482e5e1948d0410d910b9876253410436282e61d948d0410d890b9876253410396182e61d948d040e5850a9786254310435482a5e19490c410d510a9876254310435282a61d9490c410d490a9876254310395182a61d9490c40e5450b9786253410320c82e5e1948d040c8310b9876253410320a82e61d948d040c8290) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1537,2568,3136] 10 0x2436758451760547665837786383540132210a9876354210e06482a61d94d0843819109b867254130dde2826e19d4904c3778909a876254130d894826a1d94904c362510a9786254310d84c82a5e19490c4361310a9867154320c28a82a619d450c830a290) e1Z) (e1U [63,449,1602,2116,2178,2312,2561] 10 0x624356827602374375815674855143120a9876453210acb082a61d950c842b2c108a796254310aa948229e59490c42aa5108a976254310aa52822a5d9490c42a9490a8796254310a54c82a1e59490c4295310a8976254310a50a82a25d9490c4294290) (e1N e1Z (e1U [63,449,642,772,1096,1537,2624,3088] 4 0x23746585037616564785764485310423210b9687354120f3e482e619cd50843cf8a09a687152340ec14826a19c5490c3b04a0) e1Z)) (e1U [63,449,578,1092,1544,2128] 22 0x9605183742835674027586837543762562143108b6a703524166f4822da9d4d08058bd029a7865431208f34022e99c0d49059bca08ba6753420162f20a6a1d950c4823cc809a8765431208ef0826e1d94904c22dc01b86a703542166ec82e1a9d4d00858bb04a97865432108f2c02e299c0d50859baa0b8a6753402162ea12a61d950c8423ca80a98765432108ee882e61d9490c422da01ba7862154306de482ea1d88550c1b78a09a7862541306514826a1d89504c1944a0a9786254310650c82a61d8950c41942a0) (e1N (e1N e1Z (e1U [63,388,648,834,1217,1296,2144,2561] 2 0x605187207415275625167456433213409a786534210eff00aa61d950c807af882) e1Z) (e1U [63,388,705,1346,2184,2576,3104] 1 0x815d9418c9c19c515d91d14e1510c448c2a61d950c8430e901) e1Z)))

private def e1h1TRRLLL : E19B.Tree :=
  e1N e1h1TRRLLLL (e1U [63,449,1538,2564] 43 0x1411cca1a58c21c651c2150d89520dd94a10c9944841edaa4150c843ad207b6a95043210eb441edaa5500c843ad08a96875432101eb401ee9a4150c843aca07ba695043210eb241ee9a5500c843ac88a98675432101eb201eea58150c843ac607ba965043210eb141eea59500c843ac48a98765432101eb102a61d8d5084079c20a98765342101e7042a61d950c84079c089b8765432101db006e9a1c5508c065920ba687514230196442e9a1d5048c065908ba867154230196282ea19d4508c065890ba867541230196222ea1d85508c065860ba876514230196142ea1d95048c0658489a68715432019548269a1d450c80655109a6875413201954226a19c550c80654a09a8675143201952426a19d504c80654889a8761543201951826a1d9450c80654509a876541320195122e5a1c5508c062320b9687514230188c42e5a1d5048c062308b9867154230188a82e619d4508c062290b9867541230188a22e61d85508c062260b9876514230188942e61d95048c062248) e1h1TRRLLLR

private def e1h1TRRLLRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2576,3200] 4 0x26547523746034765764145745601312309a786453201d36482a61d950c8434c90187a96254310d11882a1e58950c42ee320) e1Z) (e1U [63,449,578,1156,1792,2568] 16 0x3504628796715487546326743436535871022107ba8605423184b181eea194108c612c50a98765432109d7102a61d914c84274c20a98765432109d30426a19d50c48272c01b968725341099e482e5a1d48d04267910b9867253410976282e619d48d0425d890b98762534108fe182e61d948d0423f8509a8761542306a91826a1d94508c1aa450a98671543206a0a82a619d450c81a8290) (e1N e1Z (e1U [63,388,705,1346,2120,2192,2305,3584] 2 0x572734256563147276456756041312309a876354210ee1282a5e18d50843b3320) e1Z)) (e1U [63,194,324,584,897,3137] 12 0x304569816501473848273726256761215430b7896451230576882de2595048c15da10b9786453120576482e5e1950c4815d910b9876453210576282e61d950c8415d890a78964512305758829e2595048c15d610a9786453120575482a5e1950c4815d510a9876453210575282a61d950c8415d490) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1537,3104] 0 0x7465832903647612456867535715232410) e1Z) (e1U [63,388,705,1346,2184,2305,2562] 10 0x7265453762806157527746453634112309a786453201c3708269e1950c8070dc10a9876354210a56182a61d94d084295850a9876354210c09882a61d94d0843026109a876354201be52826a1d94d0806f9490a8796254310ae8c82a1e59490c42ba310) (e1N e1Z (e1U [63,388,648,833,1218,2128,2306,2592,3073] 0 0x24307452567461625567615312430) e1Z))) (e1U [63,449,642,1092,2624] 36 0x357426189540167986371849827354366354022108b69715423049f4822da5d4508c127d108b69754123049f4222da5d50c80526d029a8765431204974022e99c1508c514ca08ba675042314532422e99d5008c514c88a98675432104932026a1d8d5048121c209a8765341204870426a1d950c48121c089a876543120473006e61d8950c4110920b9876524310442442e61d9508c4110908b98672543103a6282e619d490c40e9890b98675423103a62229da60550c8116720a7698514320459c429da61504c8116708a987654321044dc02a61d8d508410e620a9876534210439842a61d950c8410e608a987654321042580669e189504c0b85209a7865241302e144269e195084c0b85089a8671542302912826a19d4508c0a44909a867541230291222a61d8950c40b4320a98765243102d0c42a61d9508c40b4308) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2178,2816,3073] 9 0x14859dc05158c915914595c9d8d0c1084c2a61d8d5084347860a9876534210d1e142a61d950c84347848a9876354210de5882a61d94d084379610a9876543210de58222a5d8950c07134a08a976524301c4d2422a5d9508c0713488) e1Z) (e1U [63,449,578,644,776,1104,2144] 11 0x11e421944c1966049d855491dd90d588cc90429a61d50c842a1e01a9876543210a838022da9cc901469fd048b6a7324501a7b40aa5e19508c429dd008ba67320451a7f2222e99cc950069ec82a9876543210a77202a61d950c8429cc01b9876453210a3e806a61d950c8428f601) (e1N e1Z (e1U [63,584,898,1168,1345,1568,2244,2561] 1 0x141c8d899dcd145cd94991044d09426a19d4d0843b9c02) e1Z)) (e1U [63,449,578,644,1792,3073] 18 0x180743695381745676539273465275436204210b987635421089e882e61d94d084227a10b987654321089e822e5a1cd508420e920b968753421083a442e5a1d50c8420e908b986735412078e282e619d4d0481e3890b986754312078e222e61d8d50841e3860b987653421078e142e61d950c841e3848a98673541206a5282a619d4d0481a9490a98675431206a5222a61d8d50841a9460a98765342106a5142a61d950c841a9448) (e1N (e1N e1Z (e1U [63,388,648,834,1217,2305,2576,3104] 1 0x15c99c1590d618995855d0d84d0850c2a61d950c807a2882) e1Z) (e1U [63,449,578,644,1096,2561,3088] 9 0x15c204d8580d5e015d90e1c990d49589108c42e61d8d5084357920b9867354120bfe282e61d8d50842f5860976a8153420b19c82a61d950c84345700a9876453210ca1882a61d914c842e6520a9876453210b35282a61d8d50842a7320) (e1N e1Z (e1U [63,388,705,1346,1544,2128,2208,2816,3073] 0 0x627026541655426546654401331230) e1Z))))

private def e1h1TRRLLRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,1544,2192,2305] 6 0x65078230254701476572457364541312309a786543210c8f082a61d950c84303a20a9876543210c0a80aa61d914c843088608a976254310c81282a1e58950c42fe320) e1Z) (e1U [63,449,1602,2180,2561,3328] 12 0x572463275644065271635854674378031120a987625431087a182a61d9490c421e850a987654231087a1222a5d8950c42534a08a97652431094d2422a5d9508c4253488a8796254310958c82a1e59490c4256310a8796542310958c22a25d8950c42372a0a89765243108dca42a25d9508c4237288) (e1N e1Z (e1U [63,449,578,644,1096,1552,2816,3200] 2 0x1836720346856723785678446554122310a9876543210f32182a61d914c843b7520) e1Z)) (e1U [63,449,578,644,1288,2561] 24 0x3025871960561478975164365964738744232108b7691523408272822dda5448d0209c908b76954231082320aa619d50c48207c808b7961524308271822de594490c209c508b796542130823112a61d950c84207c40a987645321081b082a61d950c84206c10b96873542107ca482e5a1d4d0841f2910b986735412061e282e619d4d048187890b987635421061e182e61d94d084187850a98764532107e1882a61d950c841f8610a98673541205f5282a619d4d04817d490a98763542105f5182a61d94d08417d450a9678154230550c82a59e14508c154310) (e1N (e1N e1Z (e1U [63,449,1602,2116,2178,2312,2561,3088] 4 0x607564340138735672635475152432108a796254310e754822a5d8914c439b4a0978a6254301e6cc82a25d8950c439a2a0) e1Z) (e1U [63,388,648,833,1218,1296,2592] 3 0x1015c9a24c15c9915985499d214c4c48d02a61d950c84356c01a9786543201b1a40aa61d950c842fe881) (e1N e1Z (e1U [63,388,648,833,1218,2128,2177,2306,3584] 1 0x4a14d059d588c9d98515c114c850c2a61d914c843d8520) e1Z))) (e1U [63,584,897,1218,2372] 16 0x7612548673518423584625573461532140a698735421050b8829a61d4d084142e10a9876543210507802a61d914c8412ac20a98765432104ab042a61d950c84129c01b978645312036e882e5e1950c480dba10b978654320136a80ae61d914c481178a0b987654312045e242a61d914c840db620a987654321036d842a61d950c084da604a978645321045d482a5e1950c84117510) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1792,2561,3080] 10 0x4062578564374517672635365747381302210ba687154320e06482e9a1d450c8381910ab867153240dd6282ae19d44c90375890ba876154320dc6182ea1d9450c83718509a876154230d251826a1d94508c349450a9867154320d14a82a619d450c8345290) e1Z) (e1U [63,449,578,644,1096,1168,2816] 7 0x640d6189d41a1d061d9c98d55191950c88c426a1d94850c2d1c209a876521430b3b006a619d4d0482c58a0a9876543210b16182a61d950c842bd620a9876543210ae58066a1d8c855028b520) (e1N e1Z (e1U [63,449,578,1092,1544,2128,2592,3200] 0 0x26715427580754676853534266503413210) e1Z)) (e1U [63,449,578,1156,1537,2120] 27 0x1409a05d25005a1da115c4dd661cd15518cc8841eda6054c9025bd207b69851324096f441eda6150c8425ad029a8765431209674026a1d914c48258c209a876543120963042e1a9c54d081e9b20b86a75134207a6c42e1a9d50c085e8b04b978654231093ac02e299c54d08180aa0b8a67513420602a42e61d9508c4249a80b98763524108f6882e61d94c90423da10ba78625143072a482e9e194850c1ca910ba876251430706282ea1d94850c1c18909a8762541307c94826a1d94904c1f25109a8761542306151826a1d94508c185450a9786254310720c82a5e19490c41c8310a9867154320618a82a619d450c8186290) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,2816] 7 0x1949d06141205c558d91c9d0d9580cc890422e99c4c9143b8ca08ba67532401ecb20aa61d950c843c3c80a9876543210f0b082e61d90d4843a58a0a9786453210eb1482a61d914c8439e4a0) e1Z) (e1U [63,449,642,772,1096,1537,2128] 13 0x1900d605e5c060901d8495199d5119494cc8422da9c4c9142ebd208b6a7532401ba340aa5a1d50c4835fd008ba67132540baf2822e99d4c8106e8c84a9867543210d7f20269e195048c35ec20a9876543210d76882e5a1cd14482e3920b9867345210b8e28269a1c548d02d45209a867152430b51282a5e185508c28f260) e1Z)))

private def e1h1TRRLLR : E19B.Tree :=
  e1N e1h1TRRLLRL (e1U [63,388,648,833,1218] 26 0x38709142a5604568173256256861543562143086a9725340136f8821aa5d48d004dbe1086a9754301236b812a25d9508c40d9e008a69725430136f48229a5d490c04dbd108a69754031236b422a61d950c840d9d00a9876453210363082a61d950c840d8c10a987654321035f006a25d9148c40a1a20a8976542310286842a25d9508c04a0a02a9876453210286482a61d950c840a1910a987654320128240aa61d914c840ca8a0a987654321032a242a61d950c840c0881a98764532102d6182a61d950c840b5850a8976452310265882a25d9508c4099610a9876453210265482a61d950c84099510) e1h1TRRLLRR

private def e1h1TRRLL : E19B.Tree :=
  e1N e1h1TRRLLL (e1U [63,449,578,1540] 54 0x592801763a4907432680386756547372594543612108b6971543201a34822da5d450c8068d108b6975413201a3421edaa150c80461d02a978654321019f4022e59c550c8068ca08b9675143201a32422e59d504c8068c887ba6854320118720aa61d950c84067c807b9a60543210df181ee699410c8437c507b9a65403210df122a61d950c84066c40a9876354210197082a61d94d084065c10a9876543210197022a61d950c84064c01b76a8054321122c82ddaa1410c8448b10b76a8540321122c22a5e1950c84063b00b7a68054321122a82de9a1410c8448a90b7a68540321122a22a61d950c84063a80a987635421018a882a61d94d084062a10a987654321018a822e61d950c8405ba01b9786254310146482e5e19490c4051910b9786542310146422e61d8950c40518a0b9876524310146242e61d9508c4051888b9876254310116182e61d9490c4045850b9876542310116122a5e18950c404c520a9786524310131442a5e19508c404c508a9876254310131282a61d9490c404c490a9876542310131222a61d8950c4040460a9876524310101142a61d9508c4040448a97862543100c0c82a5e19490c4030310a97865423100c0c22a61d8950c40302a0a98765243100c0a42a61d9508c4030288) e1h1TRRLLR

private def e1h1TRRLRLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1288,2576,3073] 7 0x201c559050161d8119cd15d95c898d0c88d442e99e05148c364920b9867345120c9a282e61d8d1484326860a9876453210da188269da0548d02e64a09a786152430b99182a59e05508c2ac320) e1Z) (e1U [63,449,578,1156,1537,2816] 22 0x1365728494076587481625673648583450322107ba8615423079b181eea194508c1e6c507ba8654123079b122a61d950c84265c409a86735412098f0826a19d4d048263c109a86754312098f022a619cd50842598a0a9867534210966242a619d50c84259888b978625431093a182e5e19490c424e850b978654231093a122699e05508c1f65209a6785142307d9442699e15048c1f65089a8761542306411826a1d94508c1904509a876541230641122a619c550c81892a0a9867514320624a42a619d504c8189288) (e1N e1Z (e1U [63,449,578,644,1096,1537,2576,3200] 4 0x35674287183505626458345647601422310a9876453210f2a482a61d914c843c0860a9876453210ec1482a61d8d5084399320) e1Z)) (e1U [63,449,578,644,776,1537] 31 0x1c0d950a606a10064c9984959d5ca0d19d50c8426d9e0548d0163d209b67851234058f4426d9e15084c162d049b68754231058b40aa59e15048c161d009b86715423058f2826e19d4508c163c909b76854123058b2226e19d50c84162c82a98675431205872026e1d8550c8163c609b87651432058f1426de19504c8162c489b87654312058b112a61d950c84161c40a9876453210583082a61d950c84160c10a987645321057e882a61d950c8415fa10b9678451230552482e59e15048c154910b9867453120552282e619d50c48154890b9876453210552182e61d950c84154850a9678451230541482a59e15048c150510a9867453120541282a619d50c48150490a9876453210541182a61d950c84150450) (e1N (e1N e1Z (e1U [63,449,578,644,776,1104,1184,3073] 0 0x7524981670165615835463756732424310) e1Z) (e1U [63,388,648,833,1218,2177,2306] 14 0x407168260351784257275615346352134086a97253401c578821aa5d48d00715e1086a97543201c53812a61d950c84313e00a9876453210be3082a61d950c842f8c10a9876453210aea882a61d950c842baa10a9876453210b5e182a61d950c842d7850a8976452310bf5882a25d9508c42fd610a9876453210bcd482a61d950c842f3510) (e1N e1Z (e1U [63,960,1089,1154,1284,2120,2192,2336] 1 0x1d619019504a18dd9c55d94e1c9484cc8502a61d950c843d6e00) e1Z))) (e1U [63,386,644,1217,2880] 12 0x20573168604378572185315676542865341320a98763542103e3082a61d94d0840f8c10a98765432103e3022e61d8d50840f18a0b98765342103c6242e61d950c840f188897a862541302b98825ea194904c0ae61097a865421302b982269e18950c40ae5209a7865243102b944269e19508c40ae508) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2184,2576] 9 0x1c81a15194c5214919ce611dc9591944c08c422da5c54c9037dd209b68a542301deb40aa61d950c8437cd00a9876543210def0826a1d950c48377c01ba867241530d96482ea1d85094c31c8609a876254130d05482a61d8950c433f320) e1Z) (e1U [63,960,1089,1154,2116,3080] 10 0x54368770546428365276438735866547122310a8976354210a16882a25d94d084285a10a9876354210a16482a61d94d084285910a9876354210a0e282a61d94d084283890a8976254310a01882a25d9490c4280610a9876254310a01482a61d9490c4280510) (e1N e1Z (e1U [63,449,578,644,1096,1792,2576,3104] 0 0x30674587681345674652653452721042310) e1Z)) (e1U [63,388,648,833,1218,2192] 15 0x1481921ce41060d9cde14995d954dd04850c21aa5c94d0062ce2076b98543012887812a25d9508c422be008a6972543018b3481eda61500c4a21d08a98765432108af402a61d950c841bec20a98765432106f7006a25d9508c419ba20a897654230166a80aa61d950c8419b920a987654320166a40aa61d914c841ba860a89764523106c1882a61d914c841b0520) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,2336,2561] 1 0x1c1a0550551a241d94d1d8d95520c88d0842a61d950c843a6700) e1Z) (e1U [63,449,578,644,1096,2320,3073] 9 0x1e10d858c051e11605dda14d9519514888c42e61d90d48435ba20ba867125340b8e282e9e184950c2dc860986a7153420b89c82a5e1950c84340700a9876453210c9988269e189450c2e05209a876251430b29282a5e18950c42a2320) (e1N e1Z (e1U [63,449,578,644,1096,1537,2320,2592,3200] 0 0x36570732176465432576345412563210) e1Z))))

private def e1h1TRRLRLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,1602,2116,2184,2576,3328] 3 0x159144dd18c191d49d950d19d194048c8422a5d8950c434d4a0978a6245301d34c82a25d8950c43332a0) e1Z) (e1U [63,584,897,1218,2372,3088] 6 0x605247056374325724764356165132140b97864531207c6882e5e1950c805f0a02ba867354021856282a61d914c841f1620a98765430217c181269a1cd5080615520) (e1N e1Z (e1U [63,449,578,644,1096,1552,2561,3328] 4 0x7185627648505624785354646534122310b9867354120f1a282e61d8d50843c1860a9876453210e8d282a5e18950c439c320) e1Z)) (e1U [63,388,705,1346,2184,2576] 8 0x520718608346276415758741656534341230a987654321078b082a61d950c841d9c01a987645321068e482a61d950c84193901a987635421056e182a25d8d50841c56209a8763542016f9282a5e18d5084174320) (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2192,2562,3073] 4 0x6207342661375254745656454131230a9876543210e764821ea58950c43976208a976254301e55282a1e58950c4392320) e1Z) (e1U [63,449,578,644,1096,1792,3088] 6 0x7406281597451668147536236545473022310a9876453210d2a882a61d950c84345a01a9786453210d06482a61d914c8433d8a0a9876453210ce21826a1d89450c2c24a0) (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2562,3104] 0 0x58720654256625517643146321340) e1Z))) (e1U [63,388,833,1218,2688] 21 0x151860c9e600d185d8914dd8951c554dd0084c229a5c950c0541d208a69752430150744229a5d508c0541d08a97865432105034026a1d8d5080527c209a87653420149f0426a1d950c80527c089a87654321049b006a5e18d50840ef920a97865342103be442a5e1950c840ef908a97865432013ba40aa61d8d5084114860a9876534210452142a61d950c84114848a8976354210459882a25d94d084116610a897654321045982269e18d50804d95209a78653420136544269e1950c804d9508) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2561,3328] 10 0x5012786735867054686235674343654312210ab768154230dfa282adda14508c37e890b9876254310dc6182e61d9490c43718509a876154230cc11826a1d94508c330450a9687154320d9cc82a5a1d450c8367310a9867154320ca8a82a619d450c832a290) e1Z) (e1U [63,449,578,644,1096,1168,1537] 15 0x1915c8c626945d81461a1c8dd9119508cc841eda604c9502bbd207b689523140aeb411eda614c9042bad029a876521430ae74026a1d94850c2b8c20b7698154320aeec82dda254508c2bab10b7698541320aeac22a61d950c842b9b00a9876543210ae2882a61d950c842b7920a9867534120ada282a61d950c842b68609a876321540a21482a61d8d5084288320) (e1N e1Z (e1U [63,449,642,772,1096,1552,2624,3073] 4 0x60728130752646784253654276445133210b9687354120f4e482e619cd50843d38a09a687152340ed94826a19c5490c3b64a0) e1Z)) (e1U [63,449,578,1092,1664,2312] 14 0x587169347546180827164365259466832324109a87645312093f0826a1d950c4824fc109a87654312093b006a61d914c8424fa20a987654321093e842a61d950c8424ea01ab867152340802282ae19d448d0200890ab7861523406ee182ade19448d01bb8509a78625413069548269e194904c1a5510a9786254310694c82a5e19490c41a5310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2592,3200] 1 0x15e0d881585dcd59914cd59c99d048c9042a61d950c843b0601) e1Z) (e1U [63,388,648,834,1217,2305,3584] 7 0x1059ca015059c95d9099854de14d4850c2a61d914c843348a0a9876543210cd2242a61d950c80713882a9876453210bb6182a61d950c842ed8509a786354210d4148269e194d084350510) e1Z)))

private def e1h1TRRLRL : E19B.Tree :=
  e1N e1h1TRRLRLL (e1U [63,960,1089,3074] 28 0x6074832598706543275493543286426835368751210a798615432021e8829e619450c8087a10a798654132021e8229e61950c48087a04a978615432021e482a5e19450c8087910a978654132021e422a5e1950c48087904a987615432021e282a61d9450c8087890a987654132021e222a61d950c48087884a9876154320216182a61d9450c8085850a9876541320216122a61d950c48085844a798615432020d8829e619450c8083610a798654132020d8229e61950c48083604a978615432020d482a5e19450c8083510a978654132020d422a5e1950c48083504a987615432020d282a61d9450c8083490a987654132020d222a61d950c48083484) e1h1TRRLRLR

private def e1h1TRRLRRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,1602,2180,2312,2561,3088] 5 0x1d5c0d950159d0914d858dd4dd88c50482a5e1894d042b38608a796243510cb14822a5d8914c432c4a0a8796253410c38c82a25d8950c430e2a0) e1Z) (e1U [63,196,776,1345,2690,3088] 6 0x74563406735076524287953673546211320897ba2345107464822ea5c8d5041d1860768ba243510745881ee9a0914c41d14a0a6897253410744982a5da0950c41d11a0) (e1N e1Z (e1U [63,449,578,644,1096,1552,2144,2816] 3 0x15cd1861021c8d1595c8d994d11408588c422e99cd49007b3c82a9876543210f33202a61d950c843cbc01) e1Z)) (e1U [63,449,578,644,1096,2128] 28 0x590743618160237897586484235365465242310986b7532410703c021ee9810d4855ee2087ba6532410577806a61d950c841bfe008b6a70325416fb4822da9d4c8105bdd048b6a75324016f340aa61d950c841bbd008ba670324516eb2822e99d4c9005b9c82a98765432106e3202a61d950c841b7c20a98765432106db006e1a9c0d5085b0b20b86a75304216bec22e61d94d0841a4b00b9876435210652882e61d94d084185a01b98764352105ee482e61d90d48416e8a0986a70534216c1c8261a9d40d085af710a9876543210691c02a61d914c84194620a9876543210615806a61d914c8417b520a98764532105b9282e61d8d1484152320) (e1N (e1N e1Z (e1U [63,388,706,1345,2120,2177,2320,2592] 1 0x159d821d04c0d51d1d5499914850c84c2a61d950c8079bc02) e1Z) (e1U [63,388,648,834,1217,2192,2305] 9 0x141909e18061cd1509c95994dd14c484d021aa5c94d04335e2076b98543120c57812a61d950c84334e00a9876543210beb082a61d950c806f9c02a9876543210afa882a61d914c842db860a8976452310c8188269e18d50842f4520) (e1N e1Z (e1U [63,388,705,1346,2120,2178,2305,2576,3104] 0 0x630645706547471256547125432130) e1Z))) (e1U [63,386,705,1540,3392] 12 0x5012784674156803647756145436672453212087ba62541303e28821ee994904c0f8a1087ba65421303e2822ea1d8950c40f88a0ba8765243103e2242ea1d9508c40f888879a861542302b9281e6a194508c0ae49079a865412302b9222a1e58550c80ae320a87965143202b8c42a1e59504c80ae308) (e1N (e1N (e1N e1Z (e1U [63,644,833,1218,1288,2177,2306] 13 0x14805da00c59d915c0995d454dd0d1084c19e6a094d042efe20679a8523410bbf84225e99508c4379e007a896452301c0b081ea259508c0702c10a7986453210c0a8829e61950c84302a10a9876453210d66182a61d950c84359850789a6253410d55881e269948d04355610a9876254310bcc682a61d9490c42f3190) e1Z) (e1U [63,388,706,1345,2120,2192,2561] 7 0x1499e0c0a119c059d55d91159d5104c48c2a61d950c842afc20a9876543201aab00aa61d950c8429b920a9876543201a5640a5ea18950c42a46209a876354210a7d282a1e58950c428c320) (e1N e1Z (e1U [63,644,833,1218,1288,2128,2177,2336] 2 0x50627472685716047565247514331230897a6542310f4b8029e61950c84397a02) e1Z)) (e1U [63,584,898,1220,1537,2369] 10 0x405271860316762354264376165352140a98764532107c3082a61d950c841f0c10a98765432017af00ae5e1914c84221a20b9786543210886842e5e1950c48220a04b9876453210852282e61d950c84214890a97864532106d1482a5e1950c841b4510) (e1N (e1N e1Z (e1U [63,449,578,772,1096,1168,1568,2688] 3 0x141a084de5d8a19d594d149d89d504d08c41eda614c9007b8d02a9786543210edf4026a1d94850c3b6c01) e1Z) (e1U [63,449,578,644,1096,2576,3073] 9 0x1e10d890c061d995e09215cd9519514488c42e61d8d148435b920b9867345120c86282e61d8d148431b860976a8153420b1dc82a61d950c84349700a9876453210cb588269e189450c2e65209a876251430b35282a61d8d50842ac320) e1Z)))

private def e1h1TRRLRRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,705,1346,1544,2436,2576,3073] 3 0x18d414d8115cd9145158959104884c2ea1d8d14483198609a867354210c65282a5a1cd5084335320) e1Z) (e1U [63,449,578,1540,2688,3328] 12 0x743156870814564167535678625435436203210b9876254310956182e61d9490c4255850b98765423109561226a19c550c826f4a09a8675143209bd2426a19d504c826f488a9876254310915182a61d9490c4245450a9876542310915122a5a1c550c8229320a96875143208a4c42a5a1d504c8229308) (e1N e1Z (e1U [63,388,648,833,1218,2128,2177,3328] 3 0x9185d4c519dd21949cc59a1414c84d02a25d9508c43b3a20a8976542310eca80aa25d9148c43bc620) e1Z)) (e1U [63,388,705,1346,2120,2576] 11 0x1804961d4108de105e19d8955d90d58d048c22e9d814d04a15ca0a987654321084b202a61d950c8420dc20a9876543210827006a5e1914c841de920a9786543210776406a61d914c8415b8a0a987654320156620a1ea58950c41ce6209a876354201809282a1e58950c4181320) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2177,2306,2576] 4 0x20376304765857665126735414512430a9876543210e8b082a61d914c84390860a8976452310e81882a61d914c8439f520) e1Z) (e1U [63,388,648,833,1218,2128,2208] 7 0x1d49a1190dc561608e099d599504c850c21ae5d50c04b52e04a8976542310cef8022da5d500c4b52d08a9876543210cef402a61d950c8429fc01a8976542301b6e80aa61d950c806db902) (e1N e1Z (e1U [63,449,578,644,1096,1296,2144,2561,3200] 0 0x761341465707326453356247052234610) e1Z))) (e1U [63,449,1538,2564,3136] 21 0x160c5d189d950e0c12195dd1a250c9949cd5808442e9a1c5508c138920ba6875142304e2442e9a1d5048c138908ba8671542304e2282ea19d4508c138890ba8675412304e222269a1c550c81385209a6875143204e144269a1d504c81385089a8671543204e12826a19d450c81384909a8675413204e1222e5a1c5508c136320b96875142304d8c42e5a1d5048c136308b98671542304d8a82e619d4508c136290b98675412304d8a22e61d85508c135260b98765142304d4942e61d95048c135248) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,1544,2816,3200] 2 0x361782146727567156428753645432130a9876453210e1a182a61d950c84386850) e1Z) (e1U [63,449,578,644,1096,1296,1568] 6 0x3540621897a765804767536653458712423107b968532401b6f20a6a1d94850c2dac809a786521430b67006dda61500c86dbb08a9786543210b6ac02a61d950c842d9a01) (e1N e1Z (e1U [63,388,705,1346,1544,2192,2816,3073] 2 0x6273074215675267475365454131230a9876453210f4a181e6a1894d043c54a0) e1Z)) (e1U [63,449,578,1092,2561,3200] 22 0x507164880541674016572876347385654233210ba786154320966482e9e19450c8259910ba786541320966422ea1d8550c822e860ba8765143208ba142ea1d9504c822e848986a71543207a9c8261a9d450c81ea710986a75413207a9c22a5e1950c84251700a9876354210909882a61d94d084242610a987654321090982269e189504c1e35209a78652413078d44269e195084c1e3508a9786254310758c82a5e19490c41d6310a9786542310758c22a61d8950c41d32a0a987652431074ca42a61d9508c41d3288) (e1N (e1N e1Z (e1U [63,388,648,834,1217,2192,2305,3104] 0 0x7264504716472623665564335121340) e1Z) (e1U [63,449,642,772,1096,1552,2624] 12 0x56719342880436768354732346365401225107b6a8042351d37481edaa1508c0748d02a9687543120db3401ee9a01094c74dca07ba68542031d23212a619d50c8436cc80a9876543210daf082a61d950c8436ac01b9687354120cfe482e619cd508433f8a0a9687354120b69482a619cd50842da4a0) e1Z)))

private def e1h1TRRLRR : E19B.Tree :=
  e1N e1h1TRRLRRL (e1U [63,449,1602,2180,2312] 16 0x540278607642386052783714535464365311209a8764532103470826a1d950c840d1c109a87654321031f006a61d914c840d1a20a9876543210346842a61d950c840c7a01a9786253410242182a5e1948d040908508a7962534102a948229e5948d040aa5108a9762543102a92822a5d9490c40aa490a87962534102a8c82a1e5948d040aa310a89762543102a8a82a25d9490c40aa290) e1h1TRRLRRR

private def e1h1TRRLR : E19B.Tree :=
  e1N e1h1TRRLRL (e1U [63,450,1601,2177] 44 0x18092654750643783671459876244528587332108b6972543101d34822da5d490c4074d108b6975423101d34222da5d50c84074d049a8765432101c3401e6a18950c4061c2079a86524310187041e6a19508c4061c0879a86543210187011e6a1950c84060c02b86972543101d2c82e1a5d490c4074b10b86975423101d2c22e1a5d50c84074b04a98765432101c2c025ea18950c4061a2097a865243101868425ea19508c4061a0897a865432101868125ea1950c84060a02a98762543100e6482a61d9490c4039910a98765423100e6422a61d950c84039904a98762543100da182a61d9490c4036850a98765423100da122a61d950c840368448a79625431015548229e59490c40555108a79654231015542229e5950c840555048a97625431011d2822a5d9490c40474908a97654231011d2222a5d950c84047484a8796254310154c82a1e59490c4055310a8796542310154c22a1e5950c84055304a897625431011ca82a25d9490c4047290a897654231011ca22a25d950c84047284) e1h1TRRLRR

private def e1h1TRRL : E19B.Tree :=
  e1N e1h1TRRLL (e1U [63,449,3648] 30 0x581674390754316830418576872646543273685210ba79615432007e482e9e59450c801f910ba79654132007e422e9e5950c4801f904ba79654321007e40aea5d8550c801f8a0ba97651432007e242ea5d9504c801f888ba97654312007e212ea5d950c8401f8828a79615432007d48229e59450c801f5108a79654132007d42229e5950c4801f5048a79654321007d40a2a5d8550c801f4a08a97651432007d2422a5d9504c801f4888a97654312007d2122a5d950c8401f482a879615432007cc82a1e59450c801f310a879654132007cc22a1e5950c4801f304a879654321007cc0aa25d8550c801f2a0a897651432007ca42a25d9504c801f288a897654312007ca12a25d950c8401f282) e1h1TRRLR

private def e1h1TRRRLLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1288,2561,3088] 7 0x95c61815c5219d458d951921d20d8d08c842e99e05508c35e920b9867354120c16282e61d8d5084305860a9876453210d99882a619cd50482e64a0a9876354210b99182a59e05508c2a7320) e1Z) (e1U [63,705,1346,1544,2436,2576] 5 0x140d1d810d9c1951d4d1505899504884c2a61d950c84247c20a98765432108eb006ea1d8d14085f18609a8673542017c5282a5a1cd508422c320) (e1N e1Z (e1U [63,449,578,644,1096,1537,2320,3200] 4 0x56437187163506173654734657402422310a9876543210f2a882e61d8d14843ba8609a786251430eb9482a5e18950c4396320) e1Z)) (e1U [63,960,1089,2114,3200] 16 0x16438758765423276549542198821654765402130b798615430252e882de619450c094ba10b798654130252e822de61950c4094ba04b978615430252e482e5e19450c094b910b978654130252e422e5e1950c4094b904a798615432052d8829e619450c814b610a798654132052d8229e61950c4814b604a978615432052d482a5e19450c814b510a978654132052d422a5e1950c4814b504) (e1N (e1N e1Z (e1U [63,960,1089,1154,2116,2312,3584] 4 0x5623774365164725542862786471560141230b9876152043e36282e61d944810f8d890a9786154320e35482a5e19450c838d510) e1Z) (e1U [63,449,578,644,1096,1537,2192] 14 0x10783564950682761572948346556424332108b697132540c0f4822da5d4c850302d048b697532410c0740aa61d950c84300d00a9876543210bff082dda245148c2feb20b7689541230bf6c22a61d950c842fcb00a9876543210bee882e619d0d4482e0920b9876345210b12182a61d914c842d4520a9867354120ad9282a61d8d5084290320) (e1N e1Z (e1U [63,388,705,1346,1544,2128,2816,3200] 0 0x12657715645266415265756440332130) e1Z))) (e1U [63,449,578,1092,2688] 32 0x470136859065793188541673254948736654223108b69715423040f4822da5d4508c103d108b69754123040f4222da5d50c80502d02a98765432104074026a1d8d50480fec209a8765341203fb0426a1d950c480fec089a8765431203eb006e5e18950c40f4920b97865243103d2442e5e19508c40f4908b98762543103a2182e61d9490c40e8850b98765423103a212261a9c150c84d9720986a7504321365c4261a9d500c84d9708a97865432103b5c02a61d8d50840e6620a9876534210399842a61d950c840e6608a987654321037d80669e189504c0a75209a78652413029d44269e195084c0a75089a8762541302912826a1d94904c0a44909a876542130291222a5e18950c409f320a978652431027cc42a5e19508c409f308) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2184,2320,3584] 3 0x1214c054dd008dd51915518d95184884c2a61d8d50843338609a876354201cd9282a5e18d1484336320) e1Z) (e1U [63,960,1089,1154,1284,3080] 10 0x206537984065569347723562475843876143210a9876354210a0a882a61d94d084282a10a9678354012a02482a59e14d004a80910a9867354201a02282a619d4d080680890a9876354210a02182a61d94d084280850a98763542109f5882a61d94d08427d610) (e1N e1Z (e1U [63,449,578,644,1096,1792,2561,3200] 4 0x30268713714615672546634754654022310a9876453210f42482a61d950c843d0910b9876354210f0e182e61d94d0843c3850) e1Z)) (e1U [63,449,1602,2178,2308,2561] 18 0x75266423578506723347876154536413120a9876354210867082a61d94d084219c10a9876543210867022a61d8950c4162860a987652431058a142a61d9508c41628488a79625431076148229e59490c41d85108a7965423107614222a5d8950c41d74a08a97652431075d2422a5d9508c41d7488a8796254310648c82a1e59490c4192310a8796542310648c22a25d8950c41912a0a8976524310644a42a25d9508c4191288) (e1N (e1N e1Z (e1U [63,388,706,776,1168,1345,2177,2592] 2 0x504872307264457625815763161332409a876534210eab00aa5e1950c8079f902) e1Z) (e1U [63,449,578,644,1096,2192,3584] 5 0x14185ca018c61d5c6158920d95d11950c88c42e619d0d4482e4920b9876345210b22182a61d914c842e4520a9867354120b21282a61d8d50842a5320) (e1N e1Z (e1U [63,449,578,644,1096,1537,2192,2592,3328] 0 0x64270713606532764547645513422310) e1Z))))

private def e1h1TRRRLLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,1602,2180,2312,2576,3104] 0 0x560731654056732657345665434132210) e1Z) (e1U [63,388,706,1345,2561,3200] 13 0x180855e1459e0c11c99d055499d94d10c84c269e18d50842539209a78653421094e44269e1950c842539089a78654321094a40aa61d8d5084211860a9876534210846142a61d950c8421184887a962543109318821ea59490c424c61087a96542310931822a1e58950c41ea320a87965243107a8c42a1e59508c41ea308) (e1N e1Z (e1U [63,449,578,644,1096,1552,2336,3073] 0 0x50648714785606476537453857432122310) e1Z)) (e1U [63,388,705,1346,2120,2192] 14 0x45267983026759018467576445675413123087ba60435217c78821ee9950c085ece04a987654321079f8026a1d950c805dec209a876543210757006e1a5c550c81b5b20a98765432106b6c02a61d950c8415ba20a987654320156a80aa61d950c8419f920a987654321063e406a61d8d50841ce6209a8763542016e9282a5e18d5084181320) (e1N (e1N e1Z (e1U [63,194,324,584,897,1168,2336,3137] 0 0x50476104761527466276528123313540) e1Z) (e1U [63,449,578,772,1096,1664,2192] 10 0x15046987372465817464526564376520332108b697132450d134822da5d4c900743d02a9786543210d0b402a61d950c84341c20a9876543210d03006a61d950c8433fa20a9876543210cfa806e5a1cd14482e1920b9876345210b76182a5e1914c842c0520) (e1N e1Z (e1U [63,449,578,644,1096,1168,1792,2336,2561] 0 0x604581717455167435653765320234210) e1Z))) (e1U [63,449,578,1540,3136] 30 0x46738251932876548076355297465483435601210b76a80543213bec82ddaa1410c84efb10b76a85403213bec22a5e1950c84139b00b7a680543213bea82de9a1410c84efa90b7a685403213bea22a61d950c84139a80a98763542104d6882a61d94d084135a10a98765432104d6822e61d950c8412ca01b9786254310486482e5e19490c4121910b9786542310486422e61d8950c41218a0b9876524310486242e61d9508c41218889a78615432043948269e19450c810e5109a7865413204394226a1d8550c810e4a09a8765143204392426a1d9504c810e488a9786254310334c82a5e19490c40cd310a9786542310334c22a61d8950c40cd2a0a9876524310334a42a61d9508c40cd288) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2320,2592] 2 0x6075148504387047567346657354633212210a9876543210e0f1026dda14904c380c01) e1Z) (e1U [63,449,578,644,776,1552,3104] 1 0xd952605dd40d9219558a1209cdd90850c842e61d950c842b0a01) (e1N e1Z (e1U [63,449,578,644,1288,1552,2561,3104] 0 0x52081760754606547837645543634123210) e1Z)) (e1U [63,449,578,1092,1544,2688] 17 0x1580c661d0210d9d1d9609d4e194dd1518848c422da5c5508c246d208b69751423091b441edaa150c80637d02a98765432109174026a1d914c48244c209a8765431209130426a1d950c48242c01a97864532108fe482a5e1950c8423f910a98764532108f2182a61d950c8423c8509a78625413068148269e194904c1a05109a8762541306792826a1d94904c19e490a9786254310664c82a5e19490c4199310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1296,2561,3104] 0 0x65078311056707654275346752624342310) e1Z) (e1U [63,388,706,1345,2120,2177,3584] 7 0x495d94d059d90d49e1d1589d59010c84c269e1914c843129209a786543210c4a44269e1950c843119028a976254310ce92822a5d9490c433a490a9786354210bb4c82a5e194d0842ed310) e1Z)))

private def e1h1TRRRLL : E19B.Tree :=
  e1N e1h1TRRRLLL (e1U [63,705,1346,2436] 25 0x19015c86140c5e1008d9e05915095994d0c842a25d8d508407fe20a89765342101ff842a25d950c8407fe08a98765432101fb8026da1cd5040875c209b6875341021d70426da1d50c40875c089b6875432101d3006e619cd5048075a20b98675341201d6842e619d50c48075a08b98675432011d280aade18d5004872860ab7865340121ca142ade1950c04872848a98763542101d5882a61d94d084075610a98765432101d5822a61d950c084746049a8673542011c92826a19d4d0804724909a8675432011c9222a5a1cd5084072320a96875342101c8c42a5a1d50c84072308) e1h1TRRRLLR

private def e1h1TRRRLRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,644,1537,2568,3088] 7 0x101cd5a160059cc1598e09c91d514d8850c842e61d8d5084366920b9867354120ca2282e61d8d5084328860a9876354210d81482a619cd50483094a0a9876354210c25182a61d8d50842b0320) e1Z) (e1U [63,644,833,1218,1288,2432] 13 0x1580c85e601c59095d19c94595d4d910c84c19e6a094d04278e20679a85234109e38429e61950c8427ae007a896452301937081ea259508c064dc107a8965423109330069e61914c8424da20a79865432109368429e61950c8064ca02a98764532109c6182a61d950c84271850789a62534106cd881e269948d041b3610) (e1N e1Z (e1U [63,388,648,833,1218,2177,2320,3104] 1 0x101cd80dd159589dd95850d5849484d02a25d9508c43a2a02) e1Z)) (e1U [63,449,578,644,1096,1537] 29 0x184dc24a1529404de0195c9e51918d5519088c422da5c5490c193d208b69751243064f4422da5d5084c192d048b69754231064740aa61d950c84190d008b96715234063f2822e59d448d018fc908b96754231063b20aa61d950c8418dc80a9876453210633082a61d950c8418cc10b769815432062ec82dda61450c818bb10b769854132062ac22a61d950c84189b00a9876453210622882a61d950c84188a10a987645321061e482a61d950c84187910a987645321061a282a61d950c84186890a9876453210616182a61d950c84185850a98764532105e5482a61d950c84179510a98764532105a9282a61d950c8416a490a9876354210540c82a61d94d084150310) (e1N (e1N e1Z (e1U [63,388,705,1346,2120,2192,2305,2592] 0 0x67250473280416725654663434151230) e1Z) (e1U [63,449,578,644,1096,1552,2336] 4 0x15049876307624881674753823576323542107ba68352401c2320aa61d950c84327c80a9876543210c9b006a61d950c84325a01) (e1N e1Z (e1U [63,449,578,644,776,1104,1537,2208,3328] 0 0x65741807126618265654537325443210) e1Z))) (e1U [63,388,705,1346,2568] 20 0x524087196806342704156547815673654312308a9672543014ab2822a59d490c052ac90a987654321049f202a61d914c84123c20a987654321048f042a61d950c8411fc01a9786354210402482a5e194d084100910a97865432103fe406a61d8d50840aa8a0a98765342102aa242a61d950c804a8882a98763542102ea182a61d94d0840ba85087a962543103d98821ea59490c40f66109a8763542013612826a1d94d0804d8490a8796254310284c82a1e59490c40a1310) (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2305,2568,3200] 6 0x3526773452606345256714646750141230a9876354210d32182a61d94d08434c85087a96254310de98821ea59490c437a610a8796254310c5cc82a1e59490c4317310) e1Z) (e1U [63,449,578,644,776,1104,3073] 7 0x16180e5d05811461c5e0958dca151948d0c842a61d950c842aca20a9786542310a8a482a61d950c842a28a0a9876543210a72182a61d950c84298620a9786542310a29482a61d950c8428a4a0) (e1N e1Z (e1U [63,388,648,833,1218,1296,2592,3073] 1 0x181521c809d8d5905d895d8d0c54490c269e194d0807aa902) e1Z)) (e1U [63,449,1602,2116,2184,2816] 9 0x189d6014c921c19608c59d4d0d9d51904c4826a1d914c8422ac209a8765432108ab0426a1d950c8421ec018a79625431084948229e59490c42125108a97625431079d2822a5d9490c41e7490a89762543106b4a82a25d9490c41ad290) (e1N (e1N e1Z (e1U [63,449,578,772,1096,1168,1537,2688] 7 0x558920de415d8559d8d195091d410c88c41eda604c9143b3d207b698532410ecb40aa5e1950c843b1d009a876521430ec3082a5e1950c843ae920a9876543210eb218269e188c55038f520) e1Z) (e1U [63,449,578,644,1096,2561,3328] 10 0x5021938104375806577235436475466422310b9867354120c02282e619d4d048300890b9876354210bde182e61d94d0842f7850a9876453210ca9882a61d950c8432a610a9876453210b39282a61d950c842ce490a9786254310aa0c82a5e19490c42a8310) (e1N e1Z (e1U [63,960,1089,1154,1284,2120,2192,2336,3584] 0 0x574654136257671575635276021332140) e1Z))))

private def e1h1TRRRLRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,388,705,1346,2178,2305,3584] 9 0xc9c5944d2190c95d985dd8a159015084c2a61d8d5084311860a9876534210c46142a61d950c843118489a876354201c4d2826a1d94d0807134909a876543201c4d222a5e18d5084313320a9786534210c4cc42a5e1950c84313308) e1Z) (e1U [63,449,578,1540,2568,3200] 12 0x72643840718627054632568673244365513210b97862534109b6482e5e1948d0426d910b9876253410912182e61d948d04244850a97862543109b5482a5e19490c426d510a9876254310911182a61d9490c4244450b9786253410894c82e5e1948d04225310b9867153420890a82e619d44d08224290) (e1N e1Z (e1U [63,388,648,833,1218,2192,2336,3584] 0 0x3746043167362745665756452121430) e1Z)) (e1U [63,449,578,644,1288,3073] 19 0x18c81065e021cd059c5521a615d9514d9148c842dda60550c8201b20b7698514320806c42a5a1d50c8420eb00a987645321082a882a61d950c8420aa109b6872514307fa4826da1d4850c1fe910b986735412072a282e619d4d0481ca890b987635421072a182e61d94d0841ca850a98764532107ed882a61d950c841fb6109a7681523405f528269da1448d017d4909a7861524305f518269e194490c17d450a9678154230558c82a59e14508c156310) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,1537,2144] 6 0x603475189017276415268487565253423107b698432150e83411eda610c94439fd029a876521430e7b402dda61054c83a0b10b7698451320e7ec22a61d950c8439eb00) e1Z) (e1U [63,449,578,644,1096,2128,3073] 13 0x11d861458161c95d1a0a60dcd95214c908c42e1a9c4d508320b20b86a7530421bf6c22e61d94d084337b00b9876435210c6e882e9e188550c2dc920ba876215430b1228261a9c54d08320720986a7503421bf5c42a61d950c84337700a9876453210c6d88269e189450c2dc5209a876251430b11282e61d8d148429c320) (e1N e1Z (e1U [63,449,578,644,1096,1296,1568,2561,3200] 0 0x68372165776264535762257451233410) e1Z))) (e1U [63,449,1537,2562,3076] 27 0x21c1948d40c5da015219cc90d9ce1249c961904842ada1c5508c133920ab6875142304ce442ada1d5048c133908ab8671542304ce282ae19d4508c133890ab8675412304ce222ae1d85508c133860ab8765142304ce142ae1d95048c1338489a6871542304ad48269a1d4508c12b5109a6875412304ad4226a19c5508c12b4a09a8675142304ad2426a19d5048c12b4889a8761542304ad1826a1d94508c12b4509a8765412304ad122a5a1c550c812b320a96875143204acc42a5a1d504c812b308a98671543204aca82a619d450c812b290a98675413204aca22a61d8550c812b260a98765143204ac942a61d9504c812b248) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1792,2688,3136] 3 0x14ca059d205585d960991e18d5d50d810c8842a61d8d5084385920a9876534210e16442a61d950c84385908) e1Z) (e1U [63,194,324,648,784,1409,2625] 5 0x1240c615d41e18c85d989495958484d10c2a61d950c842ccc20b8697524130a3a482e259d508c428e8a0a6879521430a39882a61d950c8428e460) (e1N e1Z (e1U [63,449,578,1092,1544,2192,2592,3328] 0 0x36175735463075226475654354704212610) e1Z)) (e1U [63,388,705,1346,1544,2192] 11 0x1d50218a4c09518051d9609d1d4d9144c48c1e6a19148c425ec2079a8654231096f0069da60950c4215b20a9876543210936c02a25d950c841c5a2097a8654230171280aa61d950c84240920a98765432108ca406a61d914c841ce8608a9762543016c1282a1e58950c41b2320) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1537,2128,3200] 7 0x1588c5e14c5d805d921cc98d515811088c42dda60514c83c5b20b7698541320f12c22a61d950c843c3b00a9876543210f02882e61d90d4843ba9209a876251430eb1482a61d8d5084393320) e1Z) (e1U [63,449,578,644,1288,1537,3136] 13 0x5d908e26804d9c195d50d8dd50991d5088c42dda60550c833ab20b7698514320ceac42a5e1950c84363b00a9876453210d86882a61d950c84361a10a9786453210d7e482a5e1950c8435f910a9867453120d62282a619d50c483588909a867152340b592826a19d448d02d6490a9687154320a4cc82a5a1d450c8293310) e1Z)))

private def e1h1TRRRLR : E19B.Tree :=
  e1N e1h1TRRRLRL (e1U [63,450,1601,2116,2177] 31 0x21d458a41d0c55980c561209d0d94c95190c8422de98550c80dad208b7a651432036b4422de99504c80dad089a876543210357401e6a18d50840c4c2079a86534210313041e6a1950c840c4c0879a8654321030f00ae1e98550c80dab20b87a651432036ac42e1e99504c80dab08a9876543210356c025ea18d50840c4a2097a865342103128425ea1950c840c4a0897a8654321030e80aa61d8d508408f920a987653421023e442a61d950c8408f9088a7962543102e548229e59490c40b95108a7965423102e54222a5d8950c40a54a08a9765243102952422a5d9508c40a5488a87962543102e4c82a1e59490c40b9310a87965423102e4c22a25d8950c40a52a0a8976524310294a42a25d9508c40a5288) e1h1TRRRLRR

private def e1h1TRRRL : E19B.Tree :=
  e1N e1h1TRRRLL (e1U [63,449,578,3076] 48 0x987432568350976424635197625872947354361210b76a805432115ac82ddaa1410c8456b10b76a854032115ac22e5e1950c8406cb00b7a6805432115aa82de9a1410c8456a90b7a6854032115aa22e61d950c8406ca80b9876254310196882e61d9490c4065a10b9876542310196822e61d950c8405da01ba687154320146482e9a1d450c8051910ba687541320146422ea19c550c80518a0ba867514320146242ea19d504c8051888ba876154320116182ea1d9450c8045850ba8765413201161225daa0150c8456720976a8504321159c425daa1500c8456708a97865432101b1c025e9a0150c84566a097a68504321159a425e9a1500c8456688a98765432101b1a02a61d8950c4065620a9876524310195842a61d9508c4065608a987654321017580669a1c550c80515209a68751432014544269a1d504c80515089a8671543201452826a19d450c80514909a8675413201452226a1d8550c80454609a8765143201151426a1d9504c8045448a97862543100d0c82a5e19490c4034310a97865423100d0c22a61d8950c40342a0a98765243100d0a42a61d9508c4034288) e1h1TRRRLR

private def e1h1TRRRRLL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,642,772,1096,2624,3073] 10 0x2716485460785161754758536434763023210b9687354120d02482e5a1d4d048340910b9867354210d02282e619d4d084340890a9876453210da9882a61d950c8436a6109a687152340b9d48269a1d448d02e75109a867152430b9d2826a19d4490c2e7490) e1Z) (e1U [63,449,642,1092,1544,2624] 20 0x3608197520754687658332548436576834122107b6a805324195f481edaa140c90657d107b6a854320194f40a6a1d950c4826fd007ba680542316b7281ee9a14108c5adc90a98675432109bb2026a1d914c4826cc209a8765431209b30426a1d950c48269c01a987645321099e482a61d950c84267910b986725431092a282e619d490c424a8909a7862541307f548269e194904c1fd5109a8671542306792826a19d4508c19e490a98762543107e8c82a61d9490c41fa310) (e1N e1Z (e1U [63,388,705,1346,2184,2305,2576,3104] 0 0x6560734501754562456345723411230) e1Z)) (e1U [63,449,578,644,776,3136] 14 0x790148653064537189615457276533765232410b987645321059e882e61d950c84167a10b9876543210586806e5a1d144c8158920b9687541320562442e619d14c481588a0b9867543120562242a61d914c84167620a987654321059d842a61d950c84161601a9687451320561482a5a1d504c8158510a9867453120561282a619d50c48158490) (e1N (e1N e1Z (e1U [63,194,324,648,784,1120,1409,2625] 0 0x63081475075425612676526121343540) e1Z) (e1U [63,388,705,1346,2120,2178,2305] 14 0x106277034658423568167752574543213087ba6253410c638821ee9948d04318e1078ab6543012c53812a61d950c84311e009a786453201a5308269e1950c80694c10a9876453210a52882a61d950c84294a10a9876354210c1d882a61d94d0843076109a876354201b5d2826a1d94d0806d7490a9786354210b5cc82a5e194d0842d7310) (e1N e1Z (e1U [63,960,1089,1154,1284,2120,2576,3104] 0 0x70654028475268654257421647131216530) e1Z))) (e1U [63,388,705,1346,1544] 24 0x7265038a91406158045681457264753643213069a7825341045f281a69e148d04117c9079a8654231045b201e2699148c04f6c20789a65423013db041e2699508c40f5c01a769825431045ec829da61490c4117b10a879654321045ac021ea59148c40f6a2087a965423103da8421ea59508c04f5a029a7864532013da48269e1950c804f69109a7865432103d6406a61d914c840f68a0a98765432103da242a61d950c804f5882a9876453210456182a61d950c8411585079a86253410265281e6a1948d04099490a8796254310264c82a1e59490c4099310) (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1664,2312,2561] 10 0x1406587524687618453794527634653203210a9876453210dfb082a61d950c8437ec10ba867152430d7e282ea19d4490c35f890ba786152430bde182e9e194490c2f78509a786254130cf148269e194904c33c510b9687153420bf0c82e5a1d44d082fc310) e1Z) (e1U [63,960,1089,1154,2308,3584] 9 0x21d0c995609d9c5914cd91e0515d994e1004c482a619c950c06868a0a9867524301a1a242a619d508c0686888a9876254310a1a182a61d9490c4286850a9876542310a1a122a59e0150c4a81520a9678504312a05442a59e1500c4a81508) (e1N e1Z (e1U [63,388,648,833,1218,1296,2144,3584] 2 0x762158473152563625517654034214309a786534201ef240aa61d950c843bc881) e1Z)) (e1U [63,705,1346,2116,2184,2320] 10 0x67549051347832584606754346746512321078ab60453128b3882a25d950c8422ae008a7964352015a7081ea2594d084168c01a89764532105a68829e61950c80568a0287a962543108358822a5d8950c05de4a0a8796245310778c82a61d8950c419f1a0) (e1N (e1N e1Z (e1U [63,449,578,644,1096,1168,2561,3328] 4 0x60138271684705762674374545654233210a9867534120ea6282a61d950c843a9860a9876543210e8d882a61d8d5084391320) e1Z) (e1U [63,388,705,1346,1544,2128,2208] 4 0x16728554276076542357716563343124079a86542310d6b006a61d950c84344b0097a86542301a9280aa61d950c84308901) (e1N e1Z (e1U [63,449,578,644,1096,1552,2336,2561,3200] 0 0x451766427505647353258765032134210) e1Z))))

private def e1h1TRRRRLR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1537,2120,2688] 14 0x62845170541878125673645364726503324108b6a7153240cd34822da9d44c90334d108b6a7543201c4f40aa61d950c8436fd009a876453120dbb0826a1d950c4836ec10ba786251430cde482e9e194850c3379109a786254130bdd48269e194904c2f75109a876254130bd92826a1d94904c2f6490a9786254310bc8c82a5e19490c42f2310) e1Z) (e1U [63,449,578,1537,2688,3076] 18 0x265437807542684651776583234653874103210b97862543109ca482e5e19490c4272910b97865423109ca422e61d8950c4250860b9876524310942142e61d9508c42508489a68715432098d48269a1d450c82635109a68754132098d4226a19c550c82624a09a8675143209892426a19d504c82624889a8761543208d11826a1d9450c82344509a8765413208d1122a5e18950c421b320a978652431086cc42a5e19508c421b308) (e1N e1Z (e1U [63,449,578,644,1096,1552,2592,3200] 0 0x70356180536767448325376265442125310) e1Z)) (e1U [63,386,644,833,1288,3264] 6 0x51287637316585364764671525387421230a987645321071e882a61d950c841c7a109b7863524107024826de194c9041c0910a98764532105e1882a61d950c84178610) (e1N (e1N e1Z (e1U [63,388,706,1345,2120,2177,2576,3104] 1 0x1d9500d9e00dd590559949590490c84c269e1914c8439a902) e1Z) (e1U [63,388,648,833,1218,1296,2144] 6 0x4590261870176574266244166543321350679a8534021d3f812a61d950c8434ee009a786534210b8b006a61d950c806e2a029a786534201b7a40aa61d950c842de881) (e1N e1Z (e1U [63,449,578,644,1096,1296,1537,2208,2816] 0 0x403176805174177643654645526233210) e1Z))) (e1U [63,705,1346,2116,2432] 21 0x14905da020d851d950de1cd4509d94d9500c841e2ad8150c4941e2078ab6504312507841e2ad9500c4941e08a89765432104ff801ea258d50804d6c207a89653420135b041ea25950c804d6c087a8965432103570069e618d50840d6a20a798653421035a8429e61950c840d6a08a798654320135680a1ea58950c412862087a965243104a18421ea59508c41286088a9762543014512822a5d9490c05144908a976542301451222a1e58950c4114320a8796524310450c42a1e59508c4114308) (e1N (e1N (e1N e1Z (e1U [63,449,578,1156,1544,2688,3136] 6 0x4627518076546438525873375454963012210a9876453210e12482a61d950c843849109a867254130db14826a19d4904c36c510a9876254310db0c82a61d9490c436c310) e1Z) (e1U [63,449,578,644,1096,1168,2144] 14 0x5740931866718290541886235654562342310986a7542310b27c021ee59508c428ee01a9876543210b238022da5d0c8146c7d048b697432501b1b40a6a1d94850c2c5d009a876521430b13006e1a5d014c86c7b10b8697450321b1ac22a61d950c842c5b00a9876543210b1280661a9c14d086c3720a9876543210afdc02a61d950c842b6601) (e1N e1Z (e1U [63,449,578,1092,1537,2120,2576,3200] 4 0x72853612570537645328672435601443210ba786241530f2e48269e189504c3c2520a9786254310f04c82a61d8950c43c02a0) e1Z)) (e1U [63,388,706,1345,2177,2816] 13 0x4d949e201cd51890d94591549d1d941084c269e18d5084256c209a78653421095b04269e1950c84256c08a987654320194b00aa61d8d50841ac860a98765342106b2142a61d950c841ac848a9876354210931882a61d94d08424c610a98765432109318226a1d8d508421f4a09a87653421087d2426a1d950c8421f488) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,2336,3584] 1 0x589c1d1498595c595894dd0d14490c2a61d950c843b3881) e1Z) (e1U [63,388,648,833,1218,2320,3104] 2 0x5067348037564462756861573451221340a8976542301b4a80aa61d950c84316881) e1Z)))

private def e1h1TRRRRL : E19B.Tree :=
  e1N e1h1TRRRRLL (e1U [63,449,578,644,1288] 36 0x3405628a917087514967156843657246843523210a69871543202f78829a61d450c80bde10a69875432102f3806a61d950c840bbe008b7691523402eb2822dda5448d00bac908b7695423012e720aa619d50c480b8c808b7961524302eb1822de594490c0bac508b7965420312e7112a61d950c840b8c40a98764532102df082a61d950c840b7c10a98765432102db006dda60550c80b5b20b76985143202d6c42a5a1d50c840b4b00a98764532102ce882a61d950c840b3a10a98765432102ca806a5a1d14c840b1920a96875432102c6442e619cd504809c8a0b9867534120272242e61d8d508409c860b9876534210272142a61d914c840b0620a98765432102c1842a61d950c840af601a9867354120255282a619d4d048095490a9876354210255182a61d94d084095450a9678154230224c82a59e14508c089310) e1h1TRRRRLR

private def e1h1TRRRRRL : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,1602,2116,2184,2561,3328] 6 0x25854362730527671456364764504131208a976254310d212822a5d9490c4348490a8796254310d30c82a1e59490c434c310a8976254310c48a82a25d9490c4312290) e1Z) (e1U [63,388,705,1346,2562,3073] 18 0x1507628708315024565746426765344321309a78635420176248269e194d0805d89109a786543201762422a61d8d50841d88a0a9876534210762242a61d950c841d8888a9876354210822182a61d94d084208850a98765432108221221ea58950c423162087a965243108c58421ea59508c42316088a9762543017a12822a5d9490c05e84908a9765423017a1222a1e58950c41e8320a87965243107a0c42a1e59508c41e8308) (e1N e1Z (e1U [63,388,648,833,1218,2192,2336,3073] 1 0x1c18d40c5d5914999e194e11508484d02a25d9508c43a4a02) e1Z)) (e1U [63,449,578,644,1096,2576] 19 0x1d180a0d650c065a14159da15c8d5d1194488c422da5c5490c1e2d208b6975420317874122da5d508c05e0d02a987654321077f4022e99c148d05deca08ba6754230177720aa61d950c841dcc80a987654321076f082a61d950c841dac01b9876345210726482e619cd14481958a0b98763452106521829da60550c81b0720a98765432106a1c02a61d914c84198620a9876543210621806a61d914c8417e520a98764532105c5282a61d8d5084155320) (e1N (e1N e1Z (e1U [63,388,648,833,1218,2128,2177,3104] 2 0x4267605347275372656145715321430a8976542310e5280aa61d950c84394902) e1Z) (e1U [63,449,578,644,1096,1552,3200] 9 0x1580609ce5ca194119cd2095895d59104cc842dda60514c8336b20b7698540321cd2c22a61d950c84332b00a9876543210cba882a61d950c84329a01a9876543210c9e482a61d950c8431c8609a876251430b69482a61d8d5084299320) (e1N e1Z (e1U [63,449,578,644,1096,1168,1537,2144,2816] 0 0x167523858766512376454765044233210) e1Z))) (e1U [63,449,578,1537,3136] 38 0x17854326926891748076546543942753378603210b76a81543203bac82ddaa1450c80eeb10b76a85413203bac22ddaa150c480eeb04a97865432104bec02de9a0550c80eeaa0b7a685143203baa42de9a1504c80eea88b7a685431203baa12a61d950c8412fa80a98762543104b2882a61d9490c412ca10a98765423104b2822a61d950c8412ca04b9786254310472482e5e19490c411c910b9786542310472422e5e1950c8411c904b9876254310472282e61d9490c411c890b9876542310472222e61d950c8411c8849a78615432042548269e19450c81095109a78654132042542269e1950c481095049a8761543204252826a1d9450c81094909a8765413204252226a1d950c48109484a9786254310308c82a5e19490c40c2310a9786542310308c22a5e1950c840c2304a9876254310308a82a61d9490c40c2290a9876542310308a22a61d950c840c2284) (e1N (e1N (e1N e1Z (e1U [63,644,833,1218,1288,2192,2336] 3 0x115c86194c5e149c09585519cd0d9084c225e99148c437de007a896452310c8f0069e61950c80723a02) e1Z) (e1U [63,196,328,592,897,1184,3138] 0 0x5403276830654776286375546561214230) (e1N e1Z (e1U [63,449,578,1156,1288,1537,2128,2592] 0 0x10357680765508714267576462524432310) e1Z)) (e1U [63,449,578,1092,1537,2568] 24 0x546328798753610685764732283594751423107b6a8154230687481edaa14508c1a1d107b6a854320164740aa5e1950c84234d007ba68154230687281ee9a14508c1a1c907ba6854320164720aa61d950c84234c80a98764532108cf082a61d950c84233c10a97863542108be482a5e194d08422f910a98763542108be282a61d94d08422f890a98763542108b6182a61d94d08422d8509a78625413063148269e194904c18c5109a8762541306312826a1d94904c18c490a9786254310620c82a5e19490c4188310a9876254310620a82a61d9490c4188290) (e1N (e1N e1Z (e1U [63,388,648,833,1218,1296,2144,2177] 4 0x1602478047567524625164565332134076a98543120ef7812a61d950c843bce00a9876543210ebe80aa61d950c843ad902) e1Z) (e1U [63,388,833,1218,2120,2192,2592] 3 0x18961d405cd2011c99d9511954d8c5084c26a1d950c8074dd009a876543210abf006a5e1950c8069a902) e1Z)))

private def e1h1TRRRRRR : E19B.Tree :=
  (e1N (e1N (e1N (e1N e1Z (e1U [63,449,578,1092,1544,2192,2592] 3 0x118161cc81c5a0215d20dd15518cd1848d4841edaa14d080703d02a9876543210ddb4026a1d950c48374c01) e1Z) (e1U [63,449,578,1664,2816,3136] 8 0x632817557412695176828673472586543043210b98762543109da282e61d9490c4276890b98765423109da222e61d950c84276884a97862543109d9482a5e19490c4276510a97865423109d9422a5e1950c84276504) (e1N e1Z (e1U [63,449,578,772,1096,1664,2192,2561] 7 0xd41a1c586115d458dd21cd9119508088c422da5c4c9143d2d208b697532410f4740aa5e1950c843d0d00a9876543210f3f082e5a1cd14483ae920b9876345210eb2182a5e1914c843a6520) e1Z)) (e1U [63,449,578,644,1537,2568] 29 0x1c980d2164c20499641955a1d09d210d5850c8426da1c550c821ad209b68751432086b4426d9e150c48219d049b68754321086740aa61d950c84218d007ba691532405a3281ee9a544c90168c907ba6954320158b20aa619d50c48217c807ba961534205a3181eea5944d08168c507ba9654302158b112a61d950c84217c40a987645321085b082a61d950c84216c10b98763542107e2482e61d94d0841f8910b986735412065e282e619d4d048197890b987635421065e182e61d94d084197850a98763542107cd482a61d94d0841f3510a9867354120621282a619d4d048188490a9876354210621182a61d94d084188450a987635421057cc82a61d94d08415f310) (e1N (e1N e1Z (e1U [63,388,648,834,1217,2192,2305,2592] 1 0xc191d8215c50d5d1899550d8944850c2a61d950c807a4c02) e1Z) (e1U [63,388,648,833,1218,2192,3104] 2 0x265748605714235747656558343121430a8976542301bea80aa61d950c806fa902) (e1N e1Z (e1U [63,449,578,644,1096,1296,2208,2816,3073] 0 0x76130416771563856675654542233210) e1Z))) (e1U [63,705,1346,2436,3584] 9 0x985d40c595c14c9d85d1909d594d10c842ade18d5004941860ab786534012506142ade1950c049418489a8673542015052826a19d4d0805414909a867543201505222a5a1cd5084141320a9687534210504c42a5a1d50c84141308) (e1N (e1N (e1N e1Z (e1U [63,960,1089,1154,1284,2120,2192] 6 0x730586404656827517382516573567211324076b98043521b27882a61d950c8438de00a9876543210e33082a61d950c8438ba20a9876543210e2a482a61d8d5084388620) e1Z) (e1U [63,449,578,644,1096,1296,2592] 4 0x73809165460541801577456642785222334107b968532401baf20aa61d950c842eac809a786521430b9b006a61d950c842d5601) (e1N e1Z (e1U [63,449,578,1092,1664,2312,2561,3088] 4 0x7465067424186735872734656413253210ba867152430f56282e9e185490c3c18609b687143250f35482e5a1c54d083c9320) e1Z)) (e1U [63,449,578,1092,2568,3200] 16 0x407683580415676035742385767345546213210ba786153420976482e9e1944d0825d910ba8761534208f2182ea1d944d0823c850986a70543217bdc8261a9d410c85ef710a9786543210955c02a61d8d5084244620a9876534210911842a61d950c842346019a78625413079148269e194904c1e4510a978625431077cc82a5e19490c41df310a9876254310770a82a61d9490c41dc290) (e1N (e1N e1Z (e1U [63,388,648,833,1218,1296,2177,2592] 1 0x100c99e015c995918549a1d1454c48d02a61d950c8439f902) e1Z) (e1U [63,449,578,1092,1537,2184,2320] 7 0x19d60521d058c805e0d951cd19614cc9490426e1d90c854364c20b9876432510d92882ae1d84c91429c8609b687134250b814826e19c50c942e04a0b9687134520b80c82e619c50d482e02a0) e1Z)))

private def e1h1TRRRRR : E19B.Tree :=
  e1N e1h1TRRRRRL (e1U [63,386,644,833,3264] 12 0x7231658501728364276653451673652741320b89763541202ba882e25d94d0480aea10b89765431202ba822e61d8d50840ae920b98765342102ba442e61d950c840ae908a89763541202b9882a25d94d0480ae610a89765431202b9822a61d8d50840ae520a98765342102b9442a61d950c840ae508) e1h1TRRRRRR

private def e1h1TRRRR : E19B.Tree :=
  e1N e1h1TRRRRL (e1U [63,196,833,3202] 24 0x8074325663082547027435475682367554361120b8a76354210166882e29d94d084059a10b8a76543210166822ea1d8d5084059920ba876534210166442ea1d950c840599089ab763542010f61826add94d08043d8509ab765432010f6122629d8d508405962098a76534210165842629d950c840596089a8763542101654826a1d94d0840595109a8765432101654222add8d508043d4608ab765342010f51422add950c8043d448a89673542100f4a82a259d4d08403d290a89675432100f4a22a619cd508403d1a0a98675342100f4642a619d50c8403d188) e1h1TRRRRR

private def e1h1TRRR : E19B.Tree :=
  e1N e1h1TRRRL (e1U [63,449,578,644] 63 0x18209d4d06690d424869e1e0594a559121d994d0c8429da6150c8403ef00a69871543200f78829a61d450c803de10a69875413200f78229a61d50c8403ce01a98765432100ef8026da1c550c803ad209b6875143200eb4426da1d504c803ad089b6785430210e74126da1d50c80439d02a98765432100e34026e19c5508c037ca09b8675142300df2426e19d5048c037c889b8675432010db20aa619d50c48035c809b8761543200df1826e1d9450c8037c509b8765413200df1226e1d950c08436c44a98765432100d7102a61d8d5084034c20a98765342100d3042a61d950c84034c08a98765432100cf006dda60550c8032b20b76985143200cac42dda61504c8032b08b98765432100c6c02e61d8d5084030a20b98765342100c2842e61d950c84030a08b98765432100be806e61d8d508402e920b98765342100ba442e61d950c8402e908b98673541200b6282e619d4d04802d890b98675431200b6222e61d8d508402d860b98765342100b6142e61d950c8402d848a76981543200c9c829da61450c8032710a76985413200c9c22a61d950c84031700a98763542100c1882a61d94d084030610a98765432100c1822a61d950c8402f601a98763542100b9482a61d94d08402e510a98765432100b9422a619cd504802d4a0a98675341200b5242a619d50c4802d488a98763542100b5182a61d94d08402d450a98765432100b5122a61d8d508402c320a98765342100b0c42a61d950c8402c308) e1h1TRRRR

private def e1h1TRR : E19B.Tree :=
  e1N e1h1TRRL (e1U [63,449,1602] 60 0x59760a1248308431673016574286545432765432108a79625431009b48229e59490c4026d108a79654231009b42229e5950c84026d048a7965432100974022a5d8950c4026ca08a97652431009b2422a5d9508c4026c888a97654321009b2122a5d950c84025c80789a625430106f081e2699490c041bc10789a654230106f021e269950c8041bc04789a654321006b006a1e58950c4026b20a879652431009ac42a1e59508c4026b08a879654321009ac12a1e5950c84025b00a897625431009aa82a25d9490c4026a90a897654231009aa22a25d950c84026a84a8976543210096a021e698950c041ba20879a652430106e8421e699508c041ba08879a654320106e8121e69950c8401aa01a978625431006e482a5e19490c401b910a978654231006e422a5e1950c8401b904a978654320106a40aa61d8950c401b8a0a987652431006e242a61d9508c401b888a987654321006e212a61d950c8041a882a9876254310062182a61d9490c4018850a9876542310062122a61d950c840188448a79625431005148229e59490c40145108a79654231005142229e5950c840145048a9762543100512822a5d9490c40144908a9765423100512222a5d950c84014484a8796254310050c82a1e59490c4014310a8796542310050c22a1e5950c84014304a8976254310050a82a25d9490c4014290a8976542310050a22a25d950c84014284) e1h1TRRR

private def e1h1TR : E19B.Tree :=
  e1N e1h1TRL (e1U [63,449,578] 92 0x50a97432168634087921a857419352647263786543210a869754321007fc02a259d50c8401fe80a798615432007b8829e619450c801ee10a798654132007b8229e61950c4801ee04a7986543210077806a61d950c8401ce009b68715432006f4826da1d450c801bd109b68754132006f4226da1d50c4801bd049b68754320106b40aa5e1950c84019d009b86715432006f2826e19d450c801bc909b86754132006f2226e19d50c4801bc849b86754320106b20aa61d950c84019c809b8761543200631826e1d9450c8018c509b8765413200631226e1d950c48018c44a987654321005f102a61d8950c4016c20a987652431005b042a61d9508c4016c08a987654321005b012a61d950c84015c01b8697154320052c82e1a5d450c8014b10b8697541320052c22e1a5d50c48014b04b978654321004ec02e259c550c8014aa0b8967514320052a42e259d504c8014a88b8967543120052a12e61d950c84013a80b987625431004a882e61d9490c4012a10b987654231004a822e61d950c84012a04b9876543210046806e5e18950c4010920b9786524310042442e5e19508c4010908b9786543210042412e61d8950c40108a0b9876524310042242e61d9508c4010888b9876543210042212e61d8950c400f860b987652431003e142e61d9508c400f848b987654321003e112a1a5c550c8014720a8697514320051c42a1a5d504c8014708a8697543120051c12a5e1950c84013700a8967154320051a82a259d450c8014690a8967541320051a22a259d50c48014684a987654321004da02a61d8950c4012620a9876524310049842a61d9508c4012608a9876543210049812a61d950c84011601a9786254310041482a5e19490c4010510a9786542310041422a5e1950c84010504a9876254310041282a61d9490c4010490a9876542310041222a61d950c84010484a987625431003d182a61d9490c400f450a987654231003d122a61d950c8400f444a9786254310038c82a5e19490c400e310a9786542310038c22a5e1950c8400e304a9876254310038a82a61d9490c400e290a9876542310038a22a61d950c8400e284) e1h1TRR

private def e1h1T : E19B.Tree :=
  e1N e1h1TL (e1U [63,449] 127 0x5161e498eda61d50c8688c229651cdda149a51d950c842a5a1d50c8400af00a986754321002ba02a61d950c8400ae40a9876154320027882a61d9450c8009e10a9876541320027822a61d950c48009e04a987654321002780aa61d950c84008e01a987654321001f8026da1c550c8006d209b68751432001b4426da1d504c8006d089b68754312001b4126da1d50c84006d029b6875432100174026e19c550c8006ca09b86751432001b2426e19d504c8006c889b86754312001b2126e19d50c84006c829b8675432100172026e1d8550c8006c609b87651432001b1426e1d9504c8006c489b87654312001b1126e1d950c84006c429b8765432100171026e1d8550c8004c209b8765143200130426e1d9504c8004c089b8765431200130126e1d950c84004c029b87654321000f006e5a1c550c8006b20b968751432001ac42e5a1d504c8006b08b968754312001ac12e5a1d50c84006b02b9687543210016c02e619c550c8006aa0b986751432001aa42e619d504c8006a88b986754312001aa12e619d50c84006a82b9867543210016a02e61d8550c8006a60b987651432001a942e61d9504c8006a48b987654312001a912e61d950c84006a42b9876543210016902e61d8550c8004a20b9876514320012842e61d9504c8004a08b9876543120012812e61d950c84004a02b987654321000e806e9a1c550c8002920ba68751432000a442e9a1d504c8002908ba68754312000a412e9a1d50c84002902ba86715432000a282ea19d450c8002890ba86754132000a222ea19d50c48002884ba86754321000a20aea1d8550c8002860ba87651432000a142ea1d9504c8002848ba87654312000a112ea1d950c84002842a9687154320019c82a5a1d450c8006710a9687541320019c22a5a1d50c48006704a9687543210019c0aa5a1d50c84005700a9867154320019a82a619d450c8006690a9867541320019a22a619d50c48006684a9867543210019a0aa619d50c84005680a9876154320019982a61d9450c8006650a9876541320019922a61d950c48006644a987654321001990aa61d950c84005640a9876154320011882a61d9450c8004610a9876541320011822a61d950c48004604a987654321001180aa61d950c840036019a68715432000948269a1d450c80025109a68754132000942269a1d50c480025049a68754321000940a6a19c550c80024a09a8675143200092426a19d504c80024889a8675431200092126a19d50c840024829a8761543200091826a1d9450c80024509a8765413200091226a1d950c480024449a87654321000910aa5a1c550c8002320a9687514320008c42a5a1d504c8002308a9687543120008c12a5a1d50c84002302a9867154320008a82a619d450c8002290a9867541320008a22a619d50c48002284a9867543210008a0aa61d8550c8002260a9876514320008942a61d9504c8002248a9876543120008912a61d950c84002242) e1h1TR

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLLLLL : e1h1TLLLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLLLLR : e1h1TLLLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLLLRL : e1h1TLLLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLLLRR : e1h1TLLLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLLRLL : e1h1TLLLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLLRLR : e1h1TLLLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLLRRL : e1h1TLLLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLLRRR : e1h1TLLLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLRLLL : e1h1TLLRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLRLLR : e1h1TLLRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLRLRL : e1h1TLLRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLRLRR : e1h1TLLRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLRRLL : e1h1TLLRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLRRLR : e1h1TLLRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLRRRL : e1h1TLLRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLLRRRR : e1h1TLLRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRLLLL : e1h1TLRLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRLLLR : e1h1TLRLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRLLRL : e1h1TLRLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRLLRR : e1h1TLRLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRLRLL : e1h1TLRLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRLRLR : e1h1TLRLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRLRRL : e1h1TLRLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRLRRR : e1h1TLRLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRRLLL : e1h1TLRRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRRLLR : e1h1TLRRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRRLRL : e1h1TLRRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRRLRR : e1h1TLRRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRRRLL : e1h1TLRRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRRRLR : e1h1TLRRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRRRRL : e1h1TLRRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TLRRRRR : e1h1TLRRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLLLLL : e1h1TRLLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLLLLR : e1h1TRLLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLLLRL : e1h1TRLLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLLLRR : e1h1TRLLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLLRLL : e1h1TRLLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLLRLR : e1h1TRLLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLLRRL : e1h1TRLLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLLRRR : e1h1TRLLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLRLLL : e1h1TRLRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLRLLR : e1h1TRLRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLRLRL : e1h1TRLRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLRLRR : e1h1TRLRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLRRLL : e1h1TRLRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLRRLR : e1h1TRLRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLRRRL : e1h1TRLRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRLRRRR : e1h1TRLRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRLLLL : e1h1TRRLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRLLLR : e1h1TRRLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRLLRL : e1h1TRRLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRLLRR : e1h1TRRLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRLRLL : e1h1TRRLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRLRLR : e1h1TRRLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRLRRL : e1h1TRRLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRLRRR : e1h1TRRLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRRLLL : e1h1TRRRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRRLLR : e1h1TRRRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRRLRL : e1h1TRRRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRRLRR : e1h1TRRRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRRRLL : e1h1TRRRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRRRLR : e1h1TRRRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRRRRL : e1h1TRRRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem hk_e1h1TRRRRRR : e1h1TRRRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by decide +kernel

private def e1h1pre : List E19Cert.Row :=
  [⟨[63],0,[(449,0,205163983024656),(450,0,205163983024641),(452,0,205163983024161),(456,0,205163983012641),(464,0,205163982766881),(480,0,205163977851681),(705,0,205099558515216),(706,0,205099558515201),(708,0,205099558514721),(712,0,205099558503201),(720,0,205099558257441),(736,0,205099553342241),(833,0,205091505451536),(834,0,205091505451521),(836,0,205091505451041),(840,0,205091505439521),(848,0,205091505193761),(864,0,205091500278561),(897,0,205090750476816),(898,0,205090750476801),(900,0,205090750476321),(904,0,205090750464801),(912,0,205090750219041),(928,0,205090745303841),(960,1,205163983024656),(1217,0,203037974213136),(1218,0,203037974213121),(1220,0,203037974212641),(1224,0,203037974201121),(1232,0,203037973955361),(1248,0,203037969040161),(1345,0,203029921149456),(1346,0,203029921149441),(1348,0,203029921148961),(1352,0,203029921137441),(1360,0,203029920891681),(1376,0,203029915976481),(1409,0,203029166174736),(1410,0,203029166174721),(1412,0,203029166174241),(1416,0,203029166162721),(1424,0,203029165916961),(1440,0,203029161001761),(1472,1,204133190873616),(1601,0,202836647621136),(1602,0,202836647621121),(1604,0,202836647620641),(1608,0,202836647609121),(1616,0,202836647363361),(1632,0,202836642448161),(1665,0,202835892646416),(1666,0,202835892646401),(1668,0,202835892645921),(1672,0,202835892634401),(1680,0,202835892388641),(1696,0,202835887473441),(1728,1,204004341854736),(1793,0,202819786519056),(1794,0,202819786519041),(1796,0,202819786518561),(1800,0,202819786507041),(1808,0,202819786261281),(1824,0,202819781346081),(1856,1,203992262259216),(1920,1,203991255626256),(2241,0,153559950963216),(2242,0,153559950963201),(2244,0,153559950962721),(2248,0,153559950951201),(2256,0,153559950705441),(2272,0,153559945790241),(2369,0,153551897899536),(2370,0,153551897899521),(2372,0,153551897899041),(2376,0,153551897887521),(2384,0,153551897641761),(2400,0,153551892726561),(2433,0,153551142924816),(2434,0,153551142924801),(2436,0,153551142924321),(2440,0,153551142912801),(2448,0,153551142667041),(2464,0,153551137751841),(2496,1,171147842040336),(2625,0,153358624371216),(2626,0,153358624371201),(2628,0,153358624370721),(2632,0,153358624359201),(2640,0,153358624113441),(2656,0,153358619198241),(2689,0,153357869396496),(2690,0,153357869396481),(2692,0,153357869396001),(2696,0,153357869384481),(2704,0,153357869138721),(2720,0,153357864223521),(2752,1,171018993021456),(2817,0,153341763269136),(2818,0,153341763269121),(2820,0,153341763268641),(2824,0,153341763257121),(2832,0,153341763011361),(2848,0,153341758096161),(2880,1,171006913425936),(2944,1,171005906792976),(3137,0,149235455767056),(3138,0,149235455767041),(3140,0,149235455766561),(3144,0,149235455755041),(3152,0,149235455509281),(3168,0,149235450594081),(3201,0,149234700792336),(3202,0,149234700792321),(3204,0,149234700791841),(3208,0,149234700780321),(3216,0,149234700534561),(3232,0,149234695619361),(3264,1,167926616568336),(3329,0,149218594664976),(3330,0,149218594664961),(3332,0,149218594664481),(3336,0,149218594652961),(3344,0,149218594407201),(3360,0,149218589492001),(3392,1,167914536972816),(3456,1,167913530339856),(3585,0,148896472117776),(3586,0,148896472117761),(3588,0,148896472117281),(3592,0,148896472105761),(3600,0,148896471860001),(3616,0,148896466944801),(3648,1,167656838935056),(3712,1,167655832302096),(3840,1,167635699642896)]⟩]

private def e1h1start0 : List (ℕ × ℕ × ℕ) :=
  [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726)]

private def e1h1start1 : List (ℕ × ℕ × ℕ) :=
  [(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926)]

private def e1h1start2 : List (ℕ × ℕ × ℕ) :=
  [(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806)]

private def e1h1start3 : List (ℕ × ℕ × ℕ) :=
  [(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646)]

private def e1h1start4 : List (ℕ × ℕ × ℕ) :=
  [(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736)]

private def e1h1start5 : List (ℕ × ℕ × ℕ) :=
  [(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

private def e1h1start : List (ℕ × ℕ × ℕ) :=
  e1h1start0 ++ e1h1start1 ++ e1h1start2 ++ e1h1start3 ++ e1h1start4 ++ e1h1start5

set_option maxHeartbeats 8000000 in
private theorem chk_e1h1T : e1h1T.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
  have he1h1TLLLLL : e1h1TLLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLLLL
    exact E19B.Tree.all_node_of hk_e1h1TLLLLLL (by decide +kernel) hk_e1h1TLLLLLR
  have he1h1TLLLLR : e1h1TLLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLLLR
    exact E19B.Tree.all_node_of hk_e1h1TLLLLRL (by decide +kernel) hk_e1h1TLLLLRR
  have he1h1TLLLL : e1h1TLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLLL
    exact E19B.Tree.all_node_of he1h1TLLLLL (by decide +kernel) he1h1TLLLLR
  have he1h1TLLLRL : e1h1TLLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLLRL
    exact E19B.Tree.all_node_of hk_e1h1TLLLRLL (by decide +kernel) hk_e1h1TLLLRLR
  have he1h1TLLLRR : e1h1TLLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLLRR
    exact E19B.Tree.all_node_of hk_e1h1TLLLRRL (by decide +kernel) hk_e1h1TLLLRRR
  have he1h1TLLLR : e1h1TLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLLR
    exact E19B.Tree.all_node_of he1h1TLLLRL (by decide +kernel) he1h1TLLLRR
  have he1h1TLLL : e1h1TLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLL
    exact E19B.Tree.all_node_of he1h1TLLLL (by decide +kernel) he1h1TLLLR
  have he1h1TLLRLL : e1h1TLLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLRLL
    exact E19B.Tree.all_node_of hk_e1h1TLLRLLL (by decide +kernel) hk_e1h1TLLRLLR
  have he1h1TLLRLR : e1h1TLLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLRLR
    exact E19B.Tree.all_node_of hk_e1h1TLLRLRL (by decide +kernel) hk_e1h1TLLRLRR
  have he1h1TLLRL : e1h1TLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLRL
    exact E19B.Tree.all_node_of he1h1TLLRLL (by decide +kernel) he1h1TLLRLR
  have he1h1TLLRRL : e1h1TLLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLRRL
    exact E19B.Tree.all_node_of hk_e1h1TLLRRLL (by decide +kernel) hk_e1h1TLLRRLR
  have he1h1TLLRRR : e1h1TLLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLRRR
    exact E19B.Tree.all_node_of hk_e1h1TLLRRRL (by decide +kernel) hk_e1h1TLLRRRR
  have he1h1TLLRR : e1h1TLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLRR
    exact E19B.Tree.all_node_of he1h1TLLRRL (by decide +kernel) he1h1TLLRRR
  have he1h1TLLR : e1h1TLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLLR
    exact E19B.Tree.all_node_of he1h1TLLRL (by decide +kernel) he1h1TLLRR
  have he1h1TLL : e1h1TLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLL
    exact E19B.Tree.all_node_of he1h1TLLL (by decide +kernel) he1h1TLLR
  have he1h1TLRLLL : e1h1TLRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRLLL
    exact E19B.Tree.all_node_of hk_e1h1TLRLLLL (by decide +kernel) hk_e1h1TLRLLLR
  have he1h1TLRLLR : e1h1TLRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRLLR
    exact E19B.Tree.all_node_of hk_e1h1TLRLLRL (by decide +kernel) hk_e1h1TLRLLRR
  have he1h1TLRLL : e1h1TLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRLL
    exact E19B.Tree.all_node_of he1h1TLRLLL (by decide +kernel) he1h1TLRLLR
  have he1h1TLRLRL : e1h1TLRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRLRL
    exact E19B.Tree.all_node_of hk_e1h1TLRLRLL (by decide +kernel) hk_e1h1TLRLRLR
  have he1h1TLRLRR : e1h1TLRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRLRR
    exact E19B.Tree.all_node_of hk_e1h1TLRLRRL (by decide +kernel) hk_e1h1TLRLRRR
  have he1h1TLRLR : e1h1TLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRLR
    exact E19B.Tree.all_node_of he1h1TLRLRL (by decide +kernel) he1h1TLRLRR
  have he1h1TLRL : e1h1TLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRL
    exact E19B.Tree.all_node_of he1h1TLRLL (by decide +kernel) he1h1TLRLR
  have he1h1TLRRLL : e1h1TLRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRRLL
    exact E19B.Tree.all_node_of hk_e1h1TLRRLLL (by decide +kernel) hk_e1h1TLRRLLR
  have he1h1TLRRLR : e1h1TLRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRRLR
    exact E19B.Tree.all_node_of hk_e1h1TLRRLRL (by decide +kernel) hk_e1h1TLRRLRR
  have he1h1TLRRL : e1h1TLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRRL
    exact E19B.Tree.all_node_of he1h1TLRRLL (by decide +kernel) he1h1TLRRLR
  have he1h1TLRRRL : e1h1TLRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRRRL
    exact E19B.Tree.all_node_of hk_e1h1TLRRRLL (by decide +kernel) hk_e1h1TLRRRLR
  have he1h1TLRRRR : e1h1TLRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRRRR
    exact E19B.Tree.all_node_of hk_e1h1TLRRRRL (by decide +kernel) hk_e1h1TLRRRRR
  have he1h1TLRRR : e1h1TLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRRR
    exact E19B.Tree.all_node_of he1h1TLRRRL (by decide +kernel) he1h1TLRRRR
  have he1h1TLRR : e1h1TLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLRR
    exact E19B.Tree.all_node_of he1h1TLRRL (by decide +kernel) he1h1TLRRR
  have he1h1TLR : e1h1TLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TLR
    exact E19B.Tree.all_node_of he1h1TLRL (by decide +kernel) he1h1TLRR
  have he1h1TL : e1h1TL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TL
    exact E19B.Tree.all_node_of he1h1TLL (by decide +kernel) he1h1TLR
  have he1h1TRLLLL : e1h1TRLLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLLLL
    exact E19B.Tree.all_node_of hk_e1h1TRLLLLL (by decide +kernel) hk_e1h1TRLLLLR
  have he1h1TRLLLR : e1h1TRLLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLLLR
    exact E19B.Tree.all_node_of hk_e1h1TRLLLRL (by decide +kernel) hk_e1h1TRLLLRR
  have he1h1TRLLL : e1h1TRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLLL
    exact E19B.Tree.all_node_of he1h1TRLLLL (by decide +kernel) he1h1TRLLLR
  have he1h1TRLLRL : e1h1TRLLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLLRL
    exact E19B.Tree.all_node_of hk_e1h1TRLLRLL (by decide +kernel) hk_e1h1TRLLRLR
  have he1h1TRLLRR : e1h1TRLLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLLRR
    exact E19B.Tree.all_node_of hk_e1h1TRLLRRL (by decide +kernel) hk_e1h1TRLLRRR
  have he1h1TRLLR : e1h1TRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLLR
    exact E19B.Tree.all_node_of he1h1TRLLRL (by decide +kernel) he1h1TRLLRR
  have he1h1TRLL : e1h1TRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLL
    exact E19B.Tree.all_node_of he1h1TRLLL (by decide +kernel) he1h1TRLLR
  have he1h1TRLRLL : e1h1TRLRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLRLL
    exact E19B.Tree.all_node_of hk_e1h1TRLRLLL (by decide +kernel) hk_e1h1TRLRLLR
  have he1h1TRLRLR : e1h1TRLRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLRLR
    exact E19B.Tree.all_node_of hk_e1h1TRLRLRL (by decide +kernel) hk_e1h1TRLRLRR
  have he1h1TRLRL : e1h1TRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLRL
    exact E19B.Tree.all_node_of he1h1TRLRLL (by decide +kernel) he1h1TRLRLR
  have he1h1TRLRRL : e1h1TRLRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLRRL
    exact E19B.Tree.all_node_of hk_e1h1TRLRRLL (by decide +kernel) hk_e1h1TRLRRLR
  have he1h1TRLRRR : e1h1TRLRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLRRR
    exact E19B.Tree.all_node_of hk_e1h1TRLRRRL (by decide +kernel) hk_e1h1TRLRRRR
  have he1h1TRLRR : e1h1TRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLRR
    exact E19B.Tree.all_node_of he1h1TRLRRL (by decide +kernel) he1h1TRLRRR
  have he1h1TRLR : e1h1TRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRLR
    exact E19B.Tree.all_node_of he1h1TRLRL (by decide +kernel) he1h1TRLRR
  have he1h1TRL : e1h1TRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRL
    exact E19B.Tree.all_node_of he1h1TRLL (by decide +kernel) he1h1TRLR
  have he1h1TRRLLL : e1h1TRRLLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRLLL
    exact E19B.Tree.all_node_of hk_e1h1TRRLLLL (by decide +kernel) hk_e1h1TRRLLLR
  have he1h1TRRLLR : e1h1TRRLLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRLLR
    exact E19B.Tree.all_node_of hk_e1h1TRRLLRL (by decide +kernel) hk_e1h1TRRLLRR
  have he1h1TRRLL : e1h1TRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRLL
    exact E19B.Tree.all_node_of he1h1TRRLLL (by decide +kernel) he1h1TRRLLR
  have he1h1TRRLRL : e1h1TRRLRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRLRL
    exact E19B.Tree.all_node_of hk_e1h1TRRLRLL (by decide +kernel) hk_e1h1TRRLRLR
  have he1h1TRRLRR : e1h1TRRLRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRLRR
    exact E19B.Tree.all_node_of hk_e1h1TRRLRRL (by decide +kernel) hk_e1h1TRRLRRR
  have he1h1TRRLR : e1h1TRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRLR
    exact E19B.Tree.all_node_of he1h1TRRLRL (by decide +kernel) he1h1TRRLRR
  have he1h1TRRL : e1h1TRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRL
    exact E19B.Tree.all_node_of he1h1TRRLL (by decide +kernel) he1h1TRRLR
  have he1h1TRRRLL : e1h1TRRRLL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRRLL
    exact E19B.Tree.all_node_of hk_e1h1TRRRLLL (by decide +kernel) hk_e1h1TRRRLLR
  have he1h1TRRRLR : e1h1TRRRLR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRRLR
    exact E19B.Tree.all_node_of hk_e1h1TRRRLRL (by decide +kernel) hk_e1h1TRRRLRR
  have he1h1TRRRL : e1h1TRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRRL
    exact E19B.Tree.all_node_of he1h1TRRRLL (by decide +kernel) he1h1TRRRLR
  have he1h1TRRRRL : e1h1TRRRRL.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRRRL
    exact E19B.Tree.all_node_of hk_e1h1TRRRRLL (by decide +kernel) hk_e1h1TRRRRLR
  have he1h1TRRRRR : e1h1TRRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRRRR
    exact E19B.Tree.all_node_of hk_e1h1TRRRRRL (by decide +kernel) hk_e1h1TRRRRRR
  have he1h1TRRRR : e1h1TRRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRRR
    exact E19B.Tree.all_node_of he1h1TRRRRL (by decide +kernel) he1h1TRRRRR
  have he1h1TRRR : e1h1TRRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRRR
    exact E19B.Tree.all_node_of he1h1TRRRL (by decide +kernel) he1h1TRRRR
  have he1h1TRR : e1h1TRR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TRR
    exact E19B.Tree.all_node_of he1h1TRRL (by decide +kernel) he1h1TRRR
  have he1h1TR : e1h1TR.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1TR
    exact E19B.Tree.all_node_of he1h1TRL (by decide +kernel) he1h1TRR
  have he1h1T : e1h1T.all (E19C.rowD 12 6 4 1 4096 4096 2 e1h1T) = true := by
    unfold e1h1T
    exact E19B.Tree.all_node_of he1h1TL (by decide +kernel) he1h1TR
  exact he1h1T

set_option maxHeartbeats 8000000 in
private theorem chk_e1h1pre : e1h1pre.all (E19C.preQ 12 4 1 [4] e1h1pre e1h1T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private theorem chk_e1h1start : E19C.startP 12 6 e1h1pre e1h1start = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 1 4096 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha =>
        Finset.mem_filter.mpr ⟨(hS a ha).1, (hS a ha).2.1, (hS a ha).2.2⟩) (hs x hx))
      (fun S _ => E19C.card_le_big (by norm_num) S)
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  have wsnd : ([b, q] : List (Finset (Fin 12))).Nodup := by
    simp [List.nodup_cons, qb.symm]
  refine E19C.solveW (by norm_num) (by norm_num) chk_e1h1pre chk_e1h1start chk_e1h1T
    L hsize hlin b hb hcard (by norm_num) rest hD [q] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    subst hB
    exact hq
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    subst hB
    omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show q.card = 4
      exact cq
    | _ + 1, hk =>
      exfalso
      simp at hk
