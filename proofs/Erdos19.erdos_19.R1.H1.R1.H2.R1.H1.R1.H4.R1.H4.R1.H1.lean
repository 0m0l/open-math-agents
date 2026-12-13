import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1

/-!
Step H1 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H4.R1: a complete linear space on 12 points with a 6-point line `b`, all lines of at most 6 points and a second line of at least 5 points, has a proper colouring of its intersecting lines with 12
colours.

Here s is the largest number of 3-point lines through one point of `b`, t the number of points of
`b` on at least two 3-point lines, u the number on at least one.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. Two full catalogs: a second 6-point line (all lines of 3 or 6 points), and a second 5-point line with all other lines of at most 5 points. Each catalog row is checked by the
kernel (`decide +kernel`); the covering hypothesis is not used.
-/

-- Credit: @zarnab222-dev (catalog/colouring machinery, from PR #1617)


open Finset

namespace E19Catalog

/-- A state admits its large supports and all pairs compatible with them. -/
def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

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

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode,fold_map,permute,decode_encode]
  apply fold_congr
  intro i hi
  simp [hp]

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

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => E19Mask.count (b &&& u) ≤ 1)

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

end E19Cert

namespace E19Cert

def quickFits (blocks : List ℕ) (b : ℕ) : Bool :=
  blocks.all (fun u => E19Mask.clear (b &&& u) == 0)

def quickColor (n : ℕ) (row : Row) : Bool :=
  let assigned (a : ℕ) := row.groups.any fun g => g.contains a
  decide (row.groups.length ≤ n) &&
    row.groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    row.blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := (1 <<< i) ||| (1 <<< j)
      !(quickFits row.blocks pair) || assigned pair)

private theorem quickFits_eq (blocks : List ℕ) (b : ℕ) : quickFits blocks b = fits blocks b := by
  simp only [quickFits,fits,E19Mask.clear_zero_test]

private theorem quickColor_eq (n : ℕ) (row : Row) : quickColor n row = colorOK n row := by
  simp only [quickColor,colorOK,quickFits_eq,Nat.shiftLeft_eq,one_mul]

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

private abbrev n12cN := E19B.Tree.node

private abbrev n12cZ := E19B.Tree.leaf

private abbrev n12cU := E19B.unpack 12 9

set_option maxRecDepth 100000 in
private def n12cTLLLLL : E19B.Tree :=
 (n12cN (n12cN (n12cN (n12cN n12cZ
 (n12cU 0xe28c6c644caac8c4a86a864218054212111090c0c40a2091088878407e00b) n12cZ)
 (n12cU 0x6e2c80ec2a8eca6e6c4aca8e4a486421512ec86a420b9888a897652413052441544bb292081a92206a259d0d484173091512cea48260a4842a896752410352420dcc3b2299082e5242e61d95084c148905730eca84206a4481b98674532105ca285cc33aa109829110ae619d50840d48883809421240c40a1078807e187) n12cZ)
 (n12cU 0x23aba1ab2312c1bbb0a8aa1c2b19209910054bc32a1908205282a5e19148c40fa90952f0c8a42607d482a98763542103c9884d43b1922881a8c126a1d8c90540d4605530eca68420602a09a8763452103a9444d3c311a288164a1269e188d0540b2505c83241120a1038007e146) (n12cN n12cZ
 (n12cU 0xa383b2b1bba93aa339a2b192190854c3b2a1900bbb00699e610c8541da885441221105088c20a4091078207e049) n12cZ))
 (n12cU 0x403b0aa2a043b0c239b1a29ba9322b1919108544bb1922880f6412a25d8c905407b205512ec64820a3d901a97864532101bc48543cb211a880be212a1e5908c5405f10550f2c84620a2f881a97684532101bc28543b4a11a880be112a1da508c5405f08550ed284620a2f841b98762345101eb025cc3b11a0a80f580ae61d88d04147ac036f30ca86420374a0b789624351017a425bc4b1218a80bd20ade25890c4145e9036f2d0a8642037460b786924351017a225bc349218a80bd10ade1a490c4145e883811440a2079007e2c5) (n12cN (n12cN n12cZ
 (n12cU 0x2e0ae2cc4886ea8ac648ce8a466421512cea82640d5910a87964351206c244543b4a8a190335122a5da10c8541a28858094111050c0c20a4078207e088) n12cZ)
 (n12cU 0x63757054656236454736524731423210a87965243105944154bc321a9082c2122a5a1d4d08412d085730eca86420ab510b987654132052a815cc33aa118826d142e619d5084c122885809421240c4091078207e0e7) (n12cN n12cZ
 (n12cU 0x2a0c2864ca8e84cca868c46a6421512ce6a8240f1842a896735410278c20dcc3b1aa0903c520ae61d8d50409e2903809411221140c20a108c078807e089) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLLLLR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0xb3b40aa13229b23293aa1aa19190854c3b2a190831f00aa61d950c8058d803530eca84620c3484a98765412305fa4154c33aa190830d122a619d5084c17e885441221111088c20a4078207e0c8) n12cZ)
 (n12cU 0xc0e26e082cca6864acae84ca86a4864214ed30648a2091884a768932541048c245cc3b229908245842e25d950c84122a4180544122091088878207e087) (n12cN n12cZ
 (n12cU 0xed00c2ac46ca4ae8c68aa8648642150f2ca86420f9c02a98765432017c600d43b4a192883dd11299e254d0481d68854212111090c0c40a2091078207e089) n12cZ))
 (n12cU 0x70615054876135273746563465372342210a879632415034441543cb1920829a2206a619d0c9440cd08950ed28642a063842a876943210531c20d4c3b229188179842a61d94c4900aec05530eca6240857601a89765423102f290544bb1a892015d40aa25d8d44810aea0352ed0a8462053460a796845231029a2854c33aa091813910aa619d50480c9c88381144122090879007e1e6) (n12cN (n12cN n12cZ
 (n12cU 0x2ce02ca84eae68ac86c8a48a466421530eca86240e5902a987654310272c80d434ba9a10837d222a5e191484c1ae90552f0c8a4206d7481a97684532106922454bb422909831110aa5da114840d888838094111210c0c20a4078807e108) n12cZ)
 (n12cU 0x62ec80ec24aeec6ab086eca48a84642152f0ca84620b9884a97865421305cc4154bc32a1081ae6206a5e19148c413508952f0c8a42609a842a97864521034d420dcc3b2291882e5412e61d91484c172a05730ec8a4206b9501b98765423104d2225cc3b2a109826910ae61d950840d34883811421240c4092079007e187) (n12cN n12cZ
 (n12cU 0x83091aab231ab2a12b121a190854b43aa1018be910a9e61914804df68838094032051210c0c40a2091078807e04a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLLLL : E19B.Tree :=
  n12cN n12cTLLLLL (n12cU 0x2c21b13b8411aa032a18c92342a0b3932bc09184d43b2990a00964826a1d8d485004b221350ec64a280259089a87632154012c824d43b2190a808e40a69e194c85003314134f0c6a4280198909a7863251400cc444d3c3190aa0066212ea1d94c85004aa41750ec6a428025510ba87632514012a845d43b190aa0095412ea1d90c854046a0574f0ca64280194a0ba7863521400ca485d3c31928a0065222e9e18c8550032909370eca642801d3209b8763521400e9884dc3b1928a0074c226e1d8c855003a609c8250438007e2c4) n12cTLLLLR

set_option maxRecDepth 100000 in
private def n12cTLLLRL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x24a8130e266ce8506cc4ae6c8aca8642152d0e4a8620b6610a98672453105b30454c3b121a882d9812a61d94c85016ac034d30ea48620b6520a89674253105b284544bb211a882d9412a25d8d485016aa034d12ea84620b64a0a86974523105b248543cb2192882d9212a1e58c945016a9034d0f2a86420b6460a86794532105b228543b4a1a9082d9122a1da4c855016a88380544122111108878407e207) n12cZ)
 (n12cU 0x6168039471258232456563462547543210a876943215043c21543b4a19082a1e106a5e18d50840eec21530ec68a42077608a98765324103430154c3b2992009a18069e6194d0840eea41512ec86a42077508a897635241034281544bb1a92009a14069e25950c840ee94150f2c8a642077490a879632541034241543cb192a009a12069e61950c840cc8c152f0c8a642066450a98764352103322454c3b2a190818d10aa61d950c804c688380944122111078807e266) (n12cN n12cZ
 (n12cU 0x3302ba132329b9229aa30aa191908543cb2a11883c9212a1da550c841e4891805441221111088c20a4078207e049) n12cZ))
 (n12cU 0x3832a0ba9342b98b29b92c3109b990b2990a04c3d321928812e21261e990c85409710530f4c86420a4b8819876a43251025c224c3b52190a812e10a61da90c841497083841421210f8007e0c5) (n12cN (n12cN n12cZ
 (n12cU 0x581854990958d89594d094d0d042a5e194c9041bc909883441209110c20a4078407e028) n12cZ)
 (n12cU 0xac0ace870a6c48c6eae486a8c284642150ed2a86240b7842a97685342105830454bb429892027d80a9e5a150c84160a214f2d0a264809f502a76985423104da48533cc29218826d2229da614c8501229058094212111408c078207e107) (n12cN n12cZ
 (n12cU 0xce202cac6ca4c8aae648a48686421512eca86240f5842a89765431027ac20dc3cb2298903d510ae1e5914c409ea883809421211140c40a2091078807e089) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLLLRR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x18b3bb0ab11ba933aa321aaa121908544bb22990834700aa25d914c805a180352f0c8a6420cf888a9786453120654415cbb42a118833d112e5da1504c81948854412090a0c20a1094078207e0c8) n12cZ)
 (n12cU 0x2b8b283b0aa3a33932a1993b22119908543cb129a08292242a5e1890540d4310352f0c4a682095850a97862435104f42254b43821289a36106e25d9490c4148a41730ec84a206a1501b98765243104aa305cc3b212988279122e619d01484d1a883805441210c2090878407e147) (n12cN n12cZ
 (n12cU 0x2c0c2ae4c8a6ca8ca46a648864214f12c6a8420f8888a879645312077c40dc3b49a92083e1112de1a5144c81de8838054092410a0c40a1092078407e089) n12cZ))
 (n12cU 0x1c185540e1d858dd1149d914dd491908c842a1e59508c40ef10950f2ca8426077882a87965421033bc40d43b4a9920819a112a1da54c8500cd08550ed2a6420866841a978653241039b0254bc32990a01cd80aa5e194c8410e6c03512ec8a64206f510b79865324102f2825bcc32990a017940ade6194c8410bca03530ce8a64206c450b689753241029a225b44ba990a014d10ada25d4c8410a688381142124094079007e226) (n12cN (n12cN n12cZ
 (n12cU 0x6045673885343626357742614523210a89765342107328454c33a89218355412a1e5950c841cc92152d0ea42860d5484a87694521306aa285433ca12898355122a1da54c90418e8898054092211110c0c4078207e0e8) n12cZ)
 (n12cU 0x186011cc598d5950d5c914d9c9508c842a5da14c85016d08552ed0a64208b6841a98765342105ca84544bb2899202c540aa25d944c81162a0350f2c8a6420b9490a879653421055244543cb2990a029120aa1e594c84114890352cf08a6420af450a96784352104d22454bb42990a025510aa5da14c84112a883809411221140c4078807e1a7) (n12cN n12cZ
 (n12cU 0x3a0b31a139a2932292b1aa190854c3b2a190840300aa61d950c805ff8034212111090c0c40a2091088878207e04a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLLLR : E19B.Tree :=
  n12cN n12cTLLLRL (n12cU 0xa0ec30c0e324a68ae4a86eec64846c8a8642150f2c864a2047884a879643215023c41543cb21908291e206a1da50c94408f08950ed28642a047842a876943210523c20d4c3b229908109842a61d94d08407ac09530eca682403d602a98765341021eb00d44bb2a1908109482a25d8d508407aa09512ec6a82403d502a89763541021ea80d44bb2a19080dd282a61d914c8406e921530eca864202f484a987654312017a4154c3b2a18810bd206a259d50c8406e8c1530ce8a642037450a986754321017a2254c33aa18900bd10aa619d50c4085e88381144122079007e305) n12cTLLLRR

set_option maxRecDepth 100000 in
private def n12cTLLL : E19B.Tree :=
  n12cN n12cTLLLL (n12cU 0x9064ace0e864ac604ec8b0c2eaa862cca8624174d300a864210920ba698504321084885d34c2a0190842422e9a6150c08421209752d00a8642108a0ba968504321084485d4b42a0190842222ea5a150c08421108f4d300a8642105207a698504321082883d34c2a0190841421e9a6150c08420a08f52d00a8642104a07a968504321082483d4b42a0190841221ea5a150c084209094ed300a864210320a76985043210818853b4c2a0190840c229da6150c084206094f2d00a8642102a0a79685043210814853cb42a0190840a229e5a150c08420509c8438207e303) n12cTLLLR

set_option maxRecDepth 100000 in
private def n12cTLLRLL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x42e680ea28c4a6ee6c4aae68cca86421512eca84620aa884a897654213055441544bb2a1081aaa206a259d508c4155089512cea84260aa842a896754210355420dcc3b2a11882a9212e61d95084c154905730eca84206aa481b9867542310552225cc33aa10982a910ae619d50840d54883811421240c40a2079007e187) n12cZ)
 (n12cU 0x1499e1c0d5195cd8915950c908d9c50c842a5e194c9040f110952f0ca6428078882a97685324103c42254bb42990a01e210aa25d914c84108a21712eca6482080504b8976532140402815cbc32299081c1242a61d9508c40be909530eca842605f482b97684532103822854c33aa118817d112a619d5084c0be885811421240c4078207e1a6) (n12cN n12cZ
 (n12cU 0xf040c2aea6c84ac8e64aca688642150f2ca86420f2c02a987654320178e00d4c33aa11883c111299e250d4481da885441221109090c20a4091078207e089) n12cZ))
 (n12cU 0xe904d0eca64690ecaa2e8cca830a486e2640152f0ca8642044890a97865342102244454bc3299208112212a5e194c850089105730eca8642044510b9876534210222845cc3b299208111412e61d94c850088a05370eca86420393109b8765342101c9844dc3b2992080e4c126e1d94c85007260556f0ca8642039290ab7865342101c94455bc32992080e4a12ade194c850072505c8324094038007e205) (n12cN (n12cN n12cZ
 (n12cU 0x2ce700eca6b0a6ec84e486a84a48621530eca86402dec427ab964532106ee20544bb22990837300aa25d914c805b780352f0c86a420cf848a79864532105ec215bcc31a128833d112e5e19508c417a885441209120c10a2094078207e108) n12cZ)
 (n12cU 0x30832438a9ba1129bbb299ab21aa1108543b4990a02ad6106a59e094c5012ac2152ed046a28095608a976803215446b00d34bc2918a02554829e5a0c945012aa114f2d06042a88d501a67985321404aa5053b4c1a90a02552429da60c805511a90380944122111088478807e147) (n12cN n12cZ
 (n12cU 0xca84a68ec82a2aca8c64264c84601c83211108a2094064052038007e009) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLLRLR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x1d854c59dc8d94918d5d9510c950842a61d95084c19b805530cea86204ccc01a879645231065c42543cb2a09902f620ae619d50c84194885441221090c20a0894078207e0a8) n12cZ)
 (n12cU 0x3828b38328a31aaa3133922ba1a11990853cb421a90826a4229a5e14d04812b2054d2f0a6820495901a68795341204f4215343ca9a08127a106e5e1914c84134c2172d0ea8624095602b96875431024ab00dc34baa189027920ae1a5d50c4093c903809441120a4089078807e147) (n12cN n12cZ
 (n12cU 0x1b032b1abb11a2b9b120922a1908543cb29a0903e620ade1a4d50481f28858094112210c0c40a1092078207e049) n12cZ))
 (n12cU 0xa82ed10eca28a6c8c84ac48eeb06466421530eca864206dc08a987654231036e0254c3b2a10981b700aa61d950840cd98034cf308a64205c888a67984523102e442533cc22909817220a9da2550c840b90914ed12a846205c844a76895421302e4215cc33a29908171822e619d148c40b8c09730ce8a42605c602b89765432102e2845c4bb2a1188171412e25d95084c0b8a054412209408a078207e206) (n12cN (n12cN n12cZ
 (n12cU 0x5745625743615676146425313243200b98765342106e94454bc321928838ca12ae1d9484d01b4505c83211120a0894064038007e068) n12cZ)
 (n12cU 0xae2ca0ec2a8e8c6ac8e4d06488466421512eca86420b9910a987654123058c8154c3b2a0901ac6406a619d50c8415f0a1530cea842609e842a98675421034f420dc3cb29a1082e5222e5e194508c16290572f0ca28406b1481b968753421057a245cb43a9209827910ae5a1d49040d3c883809411140c20a4078807e187) (n12cN n12cZ
 (n12cU 0x505995090cc99d50d948950c42a61d950c841fd8034092211110c0c04a4092089078207e02a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLLRL : E19B.Tree :=
  n12cN n12cTLLRLL (n12cU 0x120145d8150d99c920e05d658d5115d888c482a5e19500c847529152f0ca860423a944a97865432011d4a15d3cb2a19080e6502629d950c84071211314eca846203890498a765421301c4814c53b2a10818de40661e9950c8406d11130f4ca8462036884987a65421301b4414c3b529a1080b612261da94c90405b08930ed4a642802d842b79865342101aa845bcc32992080d5412de6194c85006aa05134ec8a6420343107ba86534210159843dd432992080acc11eea194c850056605314ce8a64203315086b79534210148a4435bca992080a45121ade54c850052285821440d8234007e325) n12cTLLRLR

set_option maxRecDepth 100000 in
private def n12cTLLRRL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x206ae0eca4caaecac686a8484c68421530eca86204c1c01a8976513240604415cbb42289902f5142de5a14c90417e8894212090c0c04a4091078207e088) n12cZ)
 (n12cU 0x3293398ba10b18b3a323919309a3a190a84c3b52190a822610a61da90c841513083841421211108f8007e046) (n12cN n12cZ
 (n12cU 0x1671642646326456543543235210a98765432107b60154c3b2a1900bd70069e1a550c841e6885411221141088c20a4091078207e069) n12cZ))
 (n12cU 0x149c41d8d61421d90dd91194d94d090c4882a61d950c084c2c89530eca8640261642789a6534210303205d43b2a190817d812ea1d950c480bec05750eca862045e601ba7965342102ea425d3cb29a09017520ae9a1d0d4840b889174d0ea4862050444ba6875241302822155c3b2a190816cc42ae1d950c840ac609570eca8624056302ab8674532102892855c33aa1188134912ae19d5084c09a485821441382a4051007e226) (n12cN (n12cN n12cZ
 (n12cU 0xca08c6eec48aeac68ce64a2864a421530cea84260c7842a87964531207124154c3b1a2908381122e259d5084c192885809441221110c20a4078207e088) n12cZ)
 (n12cU 0x2cc4aace480468ce83086ac86a426130f4c6a4820b4290987a6235410539444bc532992082d06825e298c950414e311811441221182e8490807e087) (n12cN n12cZ
 (n12cU 0x545914c98d58991590c8950c42a25d914c841f5803441205121090c08a209108c078207e02a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLLRRR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0xace0c8ac4e86acca86ac8428466421530ec8a6420d5902a879643251069a4254bc32a190833520aa1da51448c1a2885811441121088c20a4078207e088) n12cZ)
 (n12cU 0x41d9419d0e0d8995d58d0dd0950c94842a61d950c0855b889530eca86402adc427ba965432105662054c3b2a19082af012a61d950c48157805530eca86204aac01a986754231047c2254c33aa109823e10aa1e5914c8415290950f2c8a6240a9482a98763452105422454c3b229908249112a61d914c48124885441221110c20a4078207e1a7) (n12cN n12cZ
 (n12cU 0xce202cca4ca6c8aa46e8a684846214f30c68a420f8848a978654301276420dcbc32192883e1112de619140c49d8883805409221140c40a1092078407e089) n12cZ))
 (n12cU 0x8323ac2843b222bab2213b19c2a111990845d33a9a1009fb209ee9a54d0840fb901174eca684027ec427ba965342103ee2054c3b2a19081f300aa61d950c804f7803512ec64a8205d888a98762345102ec4254c3b11a28815620aa259cc95040bb091530ce468a205d844a98672345102ac215c4bb2a1908175282e61d9148c40ba921730ec8a462055482b89675432102ea305cc33a29188175142e619d148c40aa885441220c10a0878207e246) (n12cN (n12cN n12cZ
 (n12cU 0x5466255647361571467453213243200b9786534210749444d43b2a1188374a126a1d95084c1ba505c83211140a4092062038007e068) n12cZ)
 (n12cU 0xae2ca0ec2a8eac86e8c4c84e68466421512ec62a840b1888a987613452058c4254c3b11a280a86206a259cc5508163091530ce268a40b1844a986723450150c20dc4bb2a18902c5282e61d9144c8162921730ec8a4602a1481b896754312058a305cc33a289902c5142e619d148c0542883805441220c10a0878407e187) (n12cN n12cZ
 (n12cU 0x22c486ca6c4ca8c68a4a486218034052411110a0c40a0892089078207e00b) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLLRR : E19B.Tree :=
  n12cN n12cTLLRRL (n12cU 0xe0b02c50e02ca6a8cca6488650a4c86e86421530ec8a642042910a98765243101ec8254c3b2920980f640aa61d949040c7b20352f0c8a642042890a97865243101ec4254bc32920980f620aa5e1949040c7b10352ed08a642042850a97685243101ec2254bb42920980f610aa5da149040c7b083730eca8642042520b98762543101ea825cc3b12a0980f540ae61d895040c7aa0372f0ca86420424a0b97862543101ea425cbc312a0980f520ae5e1895040c7a90372ed0a8642042460b97682543101ea225cbb412a0980f510ae5da095040c7a883811440c2079007e305) n12cTLLRRR

set_option maxRecDepth 100000 in
private def n12cTLLR : E19B.Tree :=
  n12cN n12cTLLRL (n12cU 0x74618505429876135474237639852576383210a89764352100bc84544bb21928805e412a25d90c85402f205512ec86420a17901a87964352100bc44543cb21928805e212a1e590c85402f10550f2c86420a17881a87694352100bc24543b4a1928805e112a1da50c85402f08550ed286420a17841b98764352100db045cc3b21928806d812e61d90c854036c05730ec86420a1b601b8976543210102905c4bb21a90807d422e25d90c94403ea09712ec8642a01f502b89764321050fa80dc3cb2a1908081282e1e590d48403e91170f2c864a201f484b87964321500fa415c3cb21908287d206e1da550c840408c170ed286a4201f448b87694325100fa225c3b4a190a807d10ae1da50c84143e8838214407a007e3e4) n12cTLLRR

set_option maxRecDepth 100000 in
private def n12cTLL : E19B.Tree :=
  n12cN n12cTLLL (n12cU 0x45360a217989765238432670276545431765431208ba671543200865045d33a8a1900432422e99d504c8021911174cea8624010c846ba7954320107e404bb5429908203b0825daa0d484101d8212ed5064a2080ec08976a8321504076024bb54219082837006e299c550c8021541714cea2864010a90b8a67541320085445c533aa1890042a12da9e550c8041f500f2d50a642080ea20796a8352104075083cb5419288203a821e5aa0c854101d408f2d5086420a0da01ba867154320084d05d433a8a190042642ea19d504c8021311750cea8624010984ba67954320107cc03b4d429908203a481da6a0d484101d220ed35064a2080e908769a8321504074823b4d42190828364061dae54c8410191410ed726a42080c890876b93251040644443b5c990a820322121dae4c84114171050ed36a642080a8608769b3521040542843b4d99288202a1221da6cc85410150894ed72a64208094a0a76b935210404a4853b5c9928820252229dae4c8541012908f4d72a64208092a07a6b9352104049483d35c992882024a21e9ae4c8541012508ed572a64208091a076ab9352104048c83b55c992882024621daae4c8541012308e8418207e663) n12cTLLR

set_option maxRecDepth 100000 in
private def n12cTLRLLL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x429aa329c233938a33b0ab1a12892190054c3b29a1082ecc22a61d950c8414c609530eca86240a6302b97865432105d9485cbc329a108298a12e5e194d04814c505c83221140a4091038007e0c7) n12cZ)
 (n12cU 0xe42c70a90e2c850e6a5068d06caea86421174cea8064286c888ba675430214364245d33aa1900a1b209ee9a550c8410b901174eca8064286c488ba765430214362245d3b2a1900a1b109eea5950c8410b881530eca8642084c08a98765423104260254c3b2a109821300aa61d950840d07803512eca864205b888a89765423102dc42544bb2a109816e20aa259d50c840b7091512cea846205b844a89675421302dc215cc3b2a190816d222e61d9508c40b6909730eca842605b482b98675432102da245cc33aa118816d112e619d5084c0b6885421240c40a2078207e306) (n12cN n12cZ
 (n12cU 0x4106175453263544625526334210a897651320477c40dcbb42290983b1142de5a14c8501dc8858094212050c0c02a4091078807e069) n12cZ))
 (n12cU 0xec02a900a90e2ca8ceca86e9064a6e4c64421512ec64a8203e904a89763251401f48154bc32299080e2242a1e5908d4406110950f2c8462a030882a97684532101c428543b4a11a880c2112a1da508c54061085730ec46a8203e604b98762351401f3015bcc32a19080e1282de25890d440609096f12c4862a030482b79685432101c2305bc34921a880c1112de1a490c54060885811440a2078207e205) (n12cN (n12cN n12cZ
 (n12cU 0x170576142754664537642345323210a987654301267430544bb22818933a1429e6190944c1b291152f0c482a60d9484b987614503260a245c4bb208299305112a61d848d141ac885803409211104c20a4078207e0e8) n12cZ)
 (n12cU 0x265014606152436652434653412530ba7965342105a24255c3b2a19082b4c42ae1d950c8414e609821441384c82a4051007e067) (n12cN n12cZ
 (n12cU 0xae202cc8a864ea8e4c8686c44a6214f12ca84620f1844a789654031277420dbcc32a19083c5122de61950c049dc883805411221140c08a4092078407e089) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLRLLR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x637054667254636435723414253210a987654321063c88543cb219288315212a1da50d48418a891805441111088c20a4078207e068) n12cZ)
 (n12cU 0x280bb30420bb12b29a3a29a2b1211990854c3b22918826f012a61d91484c137805530ec8a62049ac01a89764523104cc82544bb22909826640aa1e58d148413091152f0c8a642093484a978645312049a4154bb422918825d112a5da11484c12e885421141090c40a2078207e147) (n12cN n12cZ
 (n12cU 0x32032ba291b3229b2a109299a10854c3b2a19083e6222e619d148c41f28898054092210c0c10a4092078207e049) n12cZ))
 (n12cU 0x106c4a0a86e0ca86e2ca2ca8ee8ac428446134f0c6a842060890a98763542102cc4254c3b1aa09016620ae9e194d0840c0941730eca6842059484b98765341202ca414dc3b2a11881a8c126e1d95084c0d4605c83240a2051038007e106) (n12cN (n12cN n12cZ
 (n12cU 0x2c0aec2c8a8e4e6a8ec48686a44621530cea84260e5850a986754320167420d4bc3212898385222a25d94c8501b69054f12ca46028d9481a986753412068224544b3a990a031110aa619d40490d82883809405211140c20a4078807e108) n12cZ)
 (n12cU 0x13aab21b9baa33b0ab0a3a39a90a191005cbc32a19082ed222e5e19508c417690972f0ca84260bb4829b8764532105d9844dc3b2291882ecc126e1d91484c176605c83221140a4052038007e0c7) (n12cN n12cZ
 (n12cU 0x80b29923aab192b22b121a190854c33aa11883f111299e610d4409f6883805441221109090c20a4091078407e04a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLRLL : E19B.Tree :=
  n12cN n12cTLRLLL (n12cU 0x10e0ca868aec2a48f0ea2c490c842a84e2ac4261314ec86a4202790898a7643251013c824c53b2190a809e40a629d90c84144f20330f4c86a42027888987a643251013c424c3d32190a809e20a61e990c84144f10330ed486a420278489876a43251013c224c3b52190a809e10a61da90c84144f083841420f8007e184) n12cTLRLLR

set_option maxRecDepth 100000 in
private def n12cTLRLRL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0xc4c2682ac464a8c2c628a6c8a4a864201841421211109084f8007e007) n12cZ)
 (n12cU 0x6ac4ed08a48ae6cc2ae522b04ca86286401350ec6a842079890a98763452103cc4454c3b1aa1081aa212a61d8d50480d5105750eca68420794a0b98764352103ca445cc3b29a1081a9212e61d94d0480d4905570eca86420792a09b8764532103c9484dc3b2a19081a8a126e1d950c480d4505c83240a2061038007e186) (n12cN n12cZ
 (n12cU 0x8c0ca46cac88ca4ca862a4686421805441221110c20a4088878207e009) n12cZ))
 (n12cU 0x15c2184e01059d590d94d1cc959148908c429da6150c840a98094ed30a8624054c02a769854310229e00d3cb429a10814a4129e5a14d0480a52054d0f2a6842051848a78695342102842253c34a9a09014210ae5e1950c840a4c0972f0ca8624052602b869754321028a485c3cb2a1908141212e1e5950c480a0905421140a108c078207e1a6) (n12cN (n12cN n12cZ
 (n12cU 0x8e2aa2ceca84a6e8af0c646c448621530eca86402e4c427ba9654321071e2054c3b2a190838b00aa61d950c805c38034f12ca84620c3844a78965413205fc215bcc32a190830d122de61950c4817e885411221140c08a4092078207e108) n12cZ)
 (n12cU 0xeac08e6b0ca8e46aa8c66a4ec2684421530ec2486a0b7842a987635214052a8854c3b1892a02c9412a5e18d449014a92152f0c62a480b2488a976815324048a2854b3c11a8a027d122a5da08c55013e889841421211108c0478207e107) (n12cN n12cZ
 (n12cU 0xe4cea6c8a28cc2a8ac642a6486401c83211140a4092062051038007e009) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLRLRR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x167681544626535246753454323210a89764512306ae01544bb229900b53006a61d914c841969114f12c684a20cf484a98765421305ea41544b3a2990833d122a259d1484c194885411241121088c40a2078207e0e8) n12cZ)
 (n12cU 0x8ce0ac480ca86ea2ca2ce46eca246648152f0c64a820a6488a9786514230512414d43b11a288298c126a1d85490c144605c83211108a4052038007e087) (n12cN n12cZ
 (n12cU 0xce202c8caca46ace4a86a46868421512ec8a4602f4850a789643150277c225cc3b212818bd1122e1e5904c149de885803441211104c20a4090878207e089) n12cZ))
 (n12cU 0x1abb22412bb2a418a2bba8b4231b90919004d43b29a1081d62226a1d94c9040eb109350eca6428075882b987645321038a485cc3b2a1908181222e61d9508c40c0909730eca84260604829b8765432103c9844dc3b2a11881e4c126e1d95084c0f2605c83220a4054038007e146) (n12cN (n12cN n12cZ
 (n12cU 0x2c08ec2ae4a8ee8a6ec46aa8646421530eca86240d4842a98765431026a420d43cb21a90839d2229e6191484c1b69054f30c8a4206db481a9867534210692245cc33aa091833110ae619d50480d98883809421211140c40a2078807e108) n12cZ)
 (n12cU 0x537756434675261535168673241422300b98764352105da445cc3b2992082cd212e61d94c850166905350eca86420bb2909b876534210561444d43b292188298a126a1d94904c14c505c83211140a2064038007e0e7) (n12cN n12cZ
 (n12cU 0x181954d990995188d4494d10c842a5da0c95042008898054092211110c0c10a4092078207e02a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLRLR : E19B.Tree :=
  n12cN n12cTLRLRL (n12cU 0xea50868ecae84ca71082a30ca52a864c26401530ec8a642044890a98765342101fc4454c3b2992080fe212a61d94c85007f105730eca86420444a0b98763542101fa445cc3b1a92080fd212e61d8d485007e905370ec86a420493089b876432510249824dc3b2190a8124c0ae61d950c84072541530ec8a642039290a98765432101894454c3b2a11880c4a12a61d95084c062505c83240a2038007e205) n12cTLRLRR

set_option maxRecDepth 100000 in
private def n12cTLRL : E19B.Tree :=
  n12cN n12cTLRLL (n12cU 0x80b0e2ca84cee86b10032c474a6e844e86c642152ed0a806421a988a97685430210d4c254bb42a190086a60ae9da550c8403330152f0ca806421a948a97865430210d4a254bc32a190086a50ae9e5950c84033281314eca864201890898a765423100c4824c53b2a109806240a629d950840c2f20330f4c86a42016888987a64325100b4424c3d32190a805a20a61da90d48402d09130ed4864a20168449876a4321500b421544bb229908055442a25d8d5084028a11512ec6a482014504a89763521400a281454bb2a1908054c822a5d94d084028611152eca64820143048a9765321400a1814d43b2a190804c682a61d914c84026321530eca8642012188a9876542310090c254c3b2a109804860a6a19d50c840262c1530ce8a642013150a9867543210090a454c33aa1188048512a619d5084c024285841420d8207e484) n12cTLRLR

set_option maxRecDepth 100000 in
private def n12cTLRRLL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x11b2ba11c23b28a3b328bab2118aa19005cc3b2a19082b0c22e61d9508c4158609730eca84260ac302a97865432105614454bc32a11882b0a12a5e195084c158505c83221140a4092038007e0c7) n12cZ)
 (n12cU 0x4e60c2808a4cac26e468ceae68a2864170f2ca684207a488b87965324103d242454bb229908218c422e5d94d084104611172eca6482082304a7b86453210390c8544bb2a1908184622a25d9508c40c2309821585240c40a8207e106) (n12cN n12cZ
 (n12cU 0x230329ab3213b1ab12a0929a190854c3b1aa1083ca222e259d4c9041e48898054092210c0c40a1092078207e049) n12cZ))
 (n12cU 0x1ac233b1aa32299438a1ac43b0aba2918910054bc321a9080fe222a5e190c94407f10952f0c8642a03f882b98763452101fa845cc3b1a12880fd412e61d8d085407ea05350ec8a6420393109b876435210189844dc3b2192880c4c126e1d90c85406260574f0ca86420392a0ab7863452101894455bc31a12880c4a12ade18d0854062505c8324092038007e1c5) (n12cN (n12cN n12cZ
 (n12cU 0xac0ac8ea6cc8ac84ae6c8428464621530ce8a6240d5850a87964315206e242544b3a09a90335112a259d4c4901b0885811441209104c20a4078207e088) n12cZ)
 (n12cU 0x2d0e668ce50a86ce4ac8c82b28a4624130ed4a86420b78429876a5432015b420c4bb529a1082b8922259e90c94413248912ed4a26480942428796a543210570a8434bd211a882645121e5a94c4901282852ed14a84620990d09678a5243104c86443b4d29920823c3121da694c850118185809421211140f028c007e187) (n12cN n12cZ
 (n12cU 0xb80b2a39321b29a2923232919908543cb1aa1083c52229e6194c9041f0909512eca82046ef481a97683542107c22453c34a992083c5112a619d14048dde8838054112091210c0c20a4078407e0c9) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLRRLR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x30b830aa13aa1b32a11ab222991908544bb2a099033a406e5e194c50819890950f2ca68240c1481b8769435120662245433ca91a08321112a1da5484c117c8838054091110c0c40a2078407e0c8) n12cZ)
 (n12cU 0x5d961421d9149dd51d90d0958d0c8c841eea5950c84145881530eca86420a1c01a98765421304a430544bb2289182521429e6190944c14091152f0c482a60a0484b987624513045a245c4bb210a9822d112a61d848d14138885409211104c20a4078207e127) (n12cN n12cZ
 (n12cU 0x67064572643765436542145233210a79864315207ca42544bb2a09183d920aa1da55048c1f2885811421205141088c40a2078207e069) n12cZ))
 (n12cU 0x2b2302ba0c3840aa22b9922b2319391899054c3b2a18109d9912a61d950c804ecc850f52ca8642075640ba8765432103a3025d43b2a18901d180aea1d950c408e6c03752eca864206e510ba8765423102ea825d43b2a109817540aea1d950c840b88a1750cea8462052444ba8675421302922155bcb29a1081b8a22ade19490c40ba50956f0ca482605d282ab7865342102e12455b43a92188148912ada1d4904c0a448581142138294064007e246) (n12cN (n12cN n12cZ
 (n12cU 0x5c16058d519094c8d199cd10d948842a61d9404c9184a41530ce046a28ce504a98760231546728154bc3281892309282a5a1c094c519c91152f0c0426a8ce482a97685032146123054b3c01289a339122a5da00854d19c889821441211109084c027a007e128) n12cZ)
 (n12cU 0x2b2343a92ba1b20ac320ba3291899190054c3b2299082ed442a61d950c84166a09530eca86240b35029a7864352105d9444d3c329a1082cca1269e194d048166505c8321112094064038007e0c7) (n12cN n12cZ
 (n12cU 0x4051189cd9915950d950c8d48429e1a550c805fc883805411221141088c20a4091078407e02a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLRRL : E19B.Tree :=
  n12cN n12cTLRRLL (n12cU 0x84312bc1bc182bb2492a32b23923929a19085c4b3aa0190916a22e259d50c0848b509712cea8640245a82b7a69543210225405c4bb2a0190916922e25d950c0848b489712eca8640245a42b7a96543210225204d43b2a190810e8226a1d9508c4087409350eca8426043a029a87654210321500d3c4b29a1080da2229e2594c90406d1094f12ca6428036882a78695342101b42453c34a992080da1129e1a54c85006d085152ec8a6420413108b9765342101e18445cbb2992080f0c122e5d94c85007860536f0c8a642034290b9876543210159445cc3b2a11880aca12e61d95084c05650536ed08a642034250b9867543210159245cc33aa11880ac912e619d5084c056485821240c40b8207e3c5) n12cTLRRLR

set_option maxRecDepth 100000 in
private def n12cTLRRRL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x5815d859154d1dd08d1c99094cc842a25d914c8058522152f0c602a48c1484a97862431055f240d4bb4182892305122a5da0904c157c883805403111088c20a4078407e0a8) n12cZ)
 (n12cU 0xa0e2d002c8ea4c8ca66c8aca848466421530eca8642091c02a987654320148600d4c3b2a190823e442a61d950c8411920552f0ca648208e484b869752134045a4154bb429a108239122e19e548c50116885441111088c20a4078207e107) (n12cN n12cZ
 (n12cU 0x19411898d51c995190d450c948c42a1e591448c1ed105811441221088c20a0494078207e029) n12cZ))
 (n12cU 0x50167053626435776524983145643423120987a654321033c424c3d32a189019e20a61e9950c408cd10330ed4a86420658449876a54312032c214b3d429a1081712225daa148d040a49092ed50a4628052482697a85432102e1483cb54299208148a11e5aa14c8500a4504ed3508a642051190679a8435210288c43b4d4299208134611da6a14c85009a305821411240e821c007e1e6) (n12cN (n12cN n12cZ
 (n12cU 0x58051508c9958951158c950d8c42a1e5914c841c8909883441221110c20a4078407e028) n12cZ)
 (n12cU 0xe08ac80aceaec6a8e4ca488c6e24664214ed308a4620b0884a769845213058441533c4aa11882c211299e255084c161085730ec8a4620b0604b9876452130583015c4b3aa11882c1412e259d5084c160a058114412209408a078207e107) (n12cN n12cZ
 (n12cU 0x5059590c918c9194d948950c42a25d950c841f78034412051110a0c08a4092089078207e02a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLRRRR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x28a3bb0aa29329ba1b1322b119a108544bb2a190836300aa25d950c805af80350f2c6a8420cf888a7896453120604415bc349a920833d112e1da5144c81808854412090a0c10a4092078207e0c8) n12cZ)
 (n12cU 0x2ecb0a10ec88cf0a4e6c8c8a466844621530eca86402b4c427ba9654231059e2054c3b2a10982cb00aa61d950c40963803530cea84620ae850a98675421304a42154bc32129882a5222a61d90c9441469094f12ca46280a0482a89674352104ba2454c33a19288239112a619d4490c116885409211140c20a4078207e187) (n12cN n12cZ
 (n12cU 0xea4ca68ecc2a2acac648268844601c83209140a2091064052038007e009) n12cZ))
 (n12cU 0x141d8601854dd159950dd8c914d1c90c8842a61d8c91440ef10952f0ca8426068882a978654210334440d4c339922881de112a5da15084c0d108552ed0a8420668841a89765243103fa90544bb20a9181ed40aa25d905480cf6a0372f0ca468205e4a0a978632541039a445cbc320929815d20ae5e1904940cae90372ed0a468205e460a976832541039a245cbb420929815d10ae5da104940cae883821441210c087a007e226) (n12cN (n12cN n12cZ
 (n12cU 0xbb03b2a9bb2131a932292a1a190854c3b2a1810bb30069da60d49041d6889409241121084c40a2091078207e049) n12cZ)
 (n12cU 0x242b2a229c3b10bb2a30bab12189199005cc3b129a082ccc42a61d8d0944166609530ec486a20a2302b97865243105995054bc321a9082cca22a5e19094c4144505c83241120a1090838007e0c7) (n12cN n12cZ
 (n12cU 0x6c486c6a4c8a6c2c4a8a86421805441221109090c20a4091088878207e00b) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTLRRR : E19B.Tree :=
  n12cN n12cTLRRRL (n12cU 0xca908ce64ae6b08c4a482cea2d048f0626401530ec8a642044510a98765432101fa8454c3b2a11880fd412a61d95084c07ea0552f0ca86420444a0a97864532101fa4454bc32291880fd212a5e191484c07e905350ec8a6420443109a8765432101f9844d43b2a11880fcc126a1d95084c07e60534f0ca86420442a09a7864532101f9444d3c32291880fca1269e191484c07e505c8324112038007e205) n12cTLRRRR

set_option maxRecDepth 100000 in
private def n12cTLRR : E19B.Tree :=
  n12cN n12cTLRRL (n12cU 0x1802765494309876559283465547824653732108ba675043211264845d33aa01908932222e99d50c08449909174cea8640224c827ba6954321011e4045d3b2821908931422e9d9500c8449891174eca8604224c448ba76543201126213dd4b2a190808f102a61d950c84045821530eca6842022c08a98765324101160254c3b2990a008b00aa61d94c841041803314eca864201591098a765342100ac844c53b299208056412629d94c85002b20512f4ca8642013890897a653421009c4444bd329920804e21225e994c85002710512ed4a86420138508976a53421009c2444bb529920804e11225da94c850027085750eca8642015610ba8765342100ab045d43b299208055812ea1d94c85002ac056f34ca8642013490b79a653421009a445bcd329920804d212de6994c8500269056f2d4a8642013450b796a53421009a245bcb529920804d112de5a94c850026885440a4078207e4e4) n12cTLRRR

set_option maxRecDepth 100000 in
private def n12cTLR : E19B.Tree :=
  n12cN n12cTLRL (n12cU 0x1284aed10c6e48a050c8e6e0a864c84a6ce70b22210ed7486420a0c8a0876ba3421050644843b5d1920828322221dae8c85014191090ed5686420a0c860876ab3421050642843b559920828321221daacc85014190892ed7486420a0c4a0976ba342105062484bb5d1920828312225dae8c85014189092ed5686420a0c460976ab342105062284bb559920828311225daacc8501418888f2d7486420a0c2a0796ba342105061483cb5d192082830a21e5ae8c8501418508f2d5686420a0c260796ab342105061283cb55992082830921e5aacc8501418488ed37486420a0c1a0769ba342105060c83b4dd192082830621da6e8c8501418308ed35686420a0c160769ab342105060a83b4d5992082830521da6acc8501418289e0418207e403) n12cTLRR

set_option maxRecDepth 100000 in
private def n12cTL : E19B.Tree :=
  n12cN n12cTLL (n12cU 0x35483aa190c11a8438ca521ab3933a29c13b32a19083b5d482a19081f881daea5410c840fc20ed752a8064207e0876ba954302103f023b5d4aa190081f809daea550c8400dc00f6d520a864207d207b6a950432103e883db54aa019081f421edaa550c0840fa08f6d52a8640207d027b6a9543210036803dd3482a19081f281ee9a5410c840f920f74d2a8064207c887ba6954302103e423dd34aa190081f209ee9a550c8400d900f752c0a864207c607ba9650432103e283dd4b2a019081f121eea5950c0840f888f752ca8640207c427ba965432100362035d4c02a190817081aea61410c840b820d7530a8064205c086ba9854302102e0235d4c2a1900817009aea6150c840098036d5300a864203a20b6a9850432101d085b54c2a019080e822daa6150c084074096d530a8640203a02ba69805432101c905d34c28219080e442e9a61500c840721174d30a8604203904ba69854320101c815d4b402a19080e282ea5a1410c8407121752d0a8064203888ba96854302101c425d4b42a190080e20aea618150c84070c17530ca0864203850ba98654032101c245d4c32a181080e112ea61950c80407084ed5300a86420362076a9850432101b083b54c2a019080d821daa6150c08406c08ed530a86402036027a69805432101a903d34c28219080d441e9a61500c8406a10f4d30a86042035047a69854320101a813d4b402a19080d281ea5a1410c8406920f52d0a80642034887a96854302101a423d4b42a190080d209ea618150c84068c0f530ca08642034507a98654032101a243d4c32a181080d111ea61950c8040688478207e8c2) n12cTLR

set_option maxRecDepth 100000 in
private def n12cTRLLLL : E19B.Tree :=
 (n12cN (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x8cc8646c8a4c8a24ac6a864218054212111090c0c40a2091088878207e00b) n12cZ)
 (n12cU 0xca6ee0a8c8acc6ea6c84e864a2486421530ec84a620ba888a897652431052c4154c33a129882ea122a259d490c414b085712ec8a4620ba490b987654231052a415c4b3a291882e9142e619d508c414a885809421240c40a1078207e107) n12cZ)
 (n12cU 0x62506150524641657275634573413320b97865432103d2505c3cb121a881ad2122a5d90d484104611152eca486207e304a79864532103b0c84bd4321a9081846229ee18d09440b4309811585240c20a8207e0e6) (n12cN n12cZ
 (n12cU 0x14707652656757437324326543210a987654301277e00d3c4b2291883b5112a1a5d1484c1d68854092051210c0c40a2091078207e069) n12cZ))
 (n12cU 0x100e2ca40a70ec2e508a8e68c64f04a8c86421512eca6842042908a897653241021482544bb2990a010a40aa25d94c84108520350f2ca6842037888a87965324101bc42543cb2990a00de20aa1e594c84106f10350ed2a6842037848a87695324101bc22543b4a990a00de10aa1da54c84106f083730eca6842042608b9876532410213025cc3b2990a010980ae61d94c841084c036f12ca6842037488b78965324101ba425bc4b2990a00dd20ade2594c84106e9036f0d2a6842037448b78695324101ba225bc34a990a00dd10ade1a54c84106e883821440a407a007e305) (n12cN (n12cN n12cZ
 (n12cU 0xb23c03b2a33b1ab3aba9a12919a1083dd4b2a190836b102a61d950c841b3803530ec8a4620ca850a7896431520604225c4bb212898329122e1e5904c94180885441211104c20a4090878207e0c8) n12cZ)
 (n12cU 0x15c99d4d15cd19d850c55d9094c4d08802e5e19508c416690972f0ca84260b34829a876534210561844dc3b291a08298c126e1d948c5014c605c83241110a2054038007e0a7) (n12cN n12cZ
 (n12cU 0x3202b29ba31132a32a18929a190853c349aa0903ca10ae1e58d50481e4905809411221140c20a108c078207e049) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRLLLR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x30b038a132aa1b2ba13229aa19190854c3b2a190831a442a61d950c8058520350f2c864a20c4484b869751032460a40d43b4a1a908311122e19e544c09182883805441111088c20a4078407e0c8) n12cZ)
 (n12cU 0xa26f0eca28e84f08cca68c64ac486421530eca8264096c02a98765432014ae00d44bb2a190825240ae5a1d4c90412690950f2ca684208b482b867943521049a245433ca11a88249112a1da5484d01148854091110c0c40a2078207e107) (n12cN n12cZ
 (n12cU 0x2c0c2ea4c4ac8a6ca68a864684214f30ca86420f8888a78965430127a440dbcb42291883e1112de1a5140c49e88838054092210c0c10a4092078407e089) n12cZ))
 (n12cU 0x300ab82b0ba4192b3b219aa3aa3991a1108543cb1928a01a620aa619d0c9440cf08950ed28642a064842a98764523102fb0854c3b29892016180aa25d9508c40bea41512ec6a248058502a97685423102a23053cb4229188151142a619d5048c09e88581144122090878207e146) (n12cN (n12cN n12cZ
 (n12cU 0x1950195d5c914dd9d4d4990508cc842a61d950c481cd20550d2ea68420e0488a97864521306c24154bb422990834d122a5da11484c18a8858094111210c0c20a4078207e0a8) n12cZ)
 (n12cU 0xc6eae0a8cce46a8c86caea846284642150f2ca86420ba884a87965431205d44154bc322990826e112a5e1914c48137085712ec8a6420ba504b89764531205d2815cc3b2a190826d112e61d950c48136885811421240c4092078207e107) (n12cN n12cZ
 (n12cU 0x398b3992b193239ab12a2a190854c3b2a19083f700aa61d950c805f9803441221109090c20a4091088878207e04a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRLLL : E19B.Tree :=
  n12cN n12cTRLLLL (n12cU 0x14c91d901948dd95ce050d6091d5d85048c1e5aa14c84104d440f2d506a420826a10796a8325104135043cb542190828928061da6d4c8410350c10ed366a42081a8508769b3251040d4245cb54299082099882e5aa0d484104cc2172d5064a20826608b96a843210512300d3b4da990820691829da6cd48410348a14ed3664a2081a4487a6b95321040f1503d35c9a9082078a41e9ae4c944103c511b0868418207e224) n12cTRLLLR

set_option maxRecDepth 100000 in
private def n12cTRLLRL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0xcc6804b30e648ecae4e4ac6c8a2a8642152d0e4a8620b7610a98672453105bb0454c3b121a882dd8129a61d490c416ea41512ce84a620b7508a89764235105ba825344baa11882dd282a1a5d148c416e92150f2c864a20b7484a68795432105ba305433ca299082dd142a1da50d48416e89180544122111108878207e187) n12cZ)
 (n12cU 0x32b2813c1a4ab991323aa319b23a8a1908543b4a190a822210aa5e18d50840f0c21530ec68a42078608a987643251034b0153cc329a1081e1482a25d90d4840f0a11512ec684a2069502a78965432103c250543cb2299081e1242a1e58c91440d29054f30ca8642067460a978645321033a2854c3b21a90819d122a61d950c840c888580944122111078207e1c6) (n12cN n12cZ
 (n12cU 0xa03091aaa322b12b21ab11a190854c33aa11883ba106e25d950c841dc903805441221110c20a4088878407e049) n12cZ))
 (n12cU 0x2a03409c020b39ab21922bb2932a193990854c3b2a190813f00aa61d950c8049d8034ed30648a204d884a76983245102644153b44992a081361229da24c9504099085730ec8a64204d610b9876453210263015c4bb2a1908135482e25d950c84098a0544122091088878207e146) (n12cN (n12cN n12cZ
 (n12cU 0x6014805175364627425654325343210a98765432107060254c3b2a189038300aa61d950c409bf803512ce6a8420c3844a896735412061c215cc3b1aa10830d212e61d8d5048186905411221140c20a108c078207e0e8) n12cZ)
 (n12cU 0xc206b0e2d0a88c64c8ae4ce8686a4421530ec4286a0b6842a97685421035ac20d4c3b2891a0291482a61d848d50162a09530ec40628aa1501a97865132405225054bc30929a02c5222a5e18804d154290352ed0a2648090460a96782153404f22454bb4109aa0279112a5da004c9151a883821441211108c047a007e187) (n12cN n12cZ
 (n12cU 0x313832993932b2a392a18aa1a1908544bb2a18903da10ae1e5914c481ec885809421211140c40a2091078207e049) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRLLRR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x316776157236525647643554243210a987654321069e0254c3b2a189034f00aa61d950c409a5803530eca68420cf884a987653412067c415c4b39aa10833d112e259cd504819e8854112210c0c40a1092078207e0e8) n12cZ)
 (n12cU 0x380b282b8b22ba2b93229993a32119908543cb128a18296242a5e18d450812d0a152f0c682a409f844b897652413052a905cc3b29a090259182e61d90d44813e891805441210c2090878207e0c7) (n12cN n12cZ
 (n12cU 0x3a032ab1b21329a122b0929a190854bc31aa1083e6222de5a0d49041f28898054092410a0c40a1092078207e049) n12cZ))
 (n12cU 0xe08ac0c6ea90a86c904ecb068aec424642150f2ca8462078884a87965421303c441543b4a9920819e112a1da54c8500cf08552f0ca6482074604a97865321403a301544bb2299081c1442de6194c9040bea096f30ca642805f502a986745321036a285b44ba99208151112da25d4c8500a888581142124094078207e186) (n12cN (n12cN n12cZ
 (n12cU 0xba2c03b2ab1a93b2a32a19131a190854c3b2a1810bab112a61d950c805d5884f572c8a6420e9c40a98765432107460254c3b2a18903a300aa61d950c409cf803512eca86420cb844a897654312065c215c3cb22990832d112e1e5914c48196885421211140c40a2091078207e148) n12cZ)
 (n12cU 0x158c15d92194d15d9491dd0d88508c842a5da14c85016f085512eca48620ba508a89765123405928154bc32291882e9242a1e594d08415691150f2ca24680a5482a96784532105822854b3c21298826d122a5da144c9012c885809411221140c4078207e127) (n12cN n12cZ
 (n12cU 0x80b192ab132a2329ab21921908543b4a192883fd11299e610d4409f48838054212111090c0c40a2091078407e04a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRLLR : E19B.Tree :=
  n12cN n12cTRLLRL (n12cU 0x2b8b2cb8099342133a3a9ab1a113b1a21908543cb219288122212a1e590c85409110550ed2864a2048844a87694321502442154c3b22990810d842a61d90d48407cc09530ec86a2403e602a897654321021a90544bb1a29080f9412a25d8d144807ca05512eca86420384a0a98764532101c24854c3b2a19080c1212a61d950c48060905512cea8642038460a98674532101c22854c33aa19080c1112a619d50c4806088581144122078207e245) n12cTRLLRR

set_option maxRecDepth 100000 in
private def n12cTRLL : E19B.Tree :=
  n12cN n12cTRLLL (n12cU 0x12e2ca8702ca86eea862d00702ce8ca86486f0a4210ed72a64208118a0876b935210408c4843b5c9928820462221dae4c85410231090ed726420a811882a76b953210408a5053b5c9a90820452429dae4c94410229114ed72642a0811484a76b932105408a413d35ca99082044a81e9ae4d4841022520f4d7264a208112887a6b9321504089423d35c99082a044a09daae54c841022340ed5726a42081119076ab9325104088c43b55c990a82044611daae4c8415022305e8018207e283) n12cTRLLR

set_option maxRecDepth 100000 in
private def n12cTRLRLL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0xc46ee0a8c4ec6cec6a844e86a2a86421512eca84620ab884a897654213055c41544b3aa11882ae112a259d5084c157085730eca84620ab484b987654213055a415cc33aa11882ad112e619d5084c156885811421240c40a2078207e107) n12cZ)
 (n12cU 0x52676483368724576152154845632143200a978645321042a485cbc329a108205222e5e194c90410290972f0ca64280814829a8765342103c9844d43b2992081e4c126a1d94c8500f260534f0c8a6420712909a786534210301444d3c3299208180a1269e194c8500c0505c83221140a4038007e166) (n12cN n12cZ
 (n12cU 0x2c0c2ea6ca4ac68c48aa486864214f30c6a8420f1888a978654302177c40dcbb42992083c5112de5a1140c85de8838054092210c0c40a1092078407e089) n12cZ))
 (n12cU 0xc6e4a04ae86ec2a082ae4a8ceac6828641314eca864204591098a7653421022c844c53b299208116412ea1d950c8408ac21750eca6842045608ba87653241022b0245bd32a19080e8a422de994d08407451116f4ca648203a28497ba65432101d0c84bdd329a1080e86225ee994c904074309985440a4068207e185) (n12cN (n12cN n12cZ
 (n12cU 0x160476157376465427623554232310a98674523106a42854c33aa1081b0a106a1e590c9441b6909530eca82604d9481a89675342106ba24544bb209a90331112a619d504c097c883805441209110c20a4078407e0e8) n12cZ)
 (n12cU 0x324382a1b3122a32991b232a1899290854b3c1a8920259842a5da0c549012cc114d2f0a6248096520a79681352404b284533cc2899202592829da6054c9012c92180944122111088478207e0c7) (n12cN n12cZ
 (n12cU 0x2a2cc4aa464c8a6c848c668a21883411221140c08a4092078407e009) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRLRLR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0xbb2843b2322ab3bb1a21b11a12918854c3b2a098133b0069e6194c9041949094f30ca62480c0482a78694352106522453c34a992082fd1129e5a14c49017a8854052091110c0c20a4078207e0c8) n12cZ)
 (n12cU 0x2bb13822b12b1b2292b13b39a0a1990853cb421298826e4229a5e14508c12d2054d0f2a284609f842b97864523104db085cb43aa091825980ae1a5d5048c13e905809441120a4089078207e0c7) (n12cN n12cZ
 (n12cU 0x5c059149914d8d1595095188cc842a25d950c841ea91150f2c864a20f8484a897645021376240d4c33aa19083e1122a259d50804de8883805421211141088c40a2078407e0a9) n12cZ))
 (n12cU 0x300ca6e08ecb04f0b068a68cc6a4e846421530eca8064272c48a98765430213962254c3b2a19009cb109eea5950c840e3881530eca8642070c08a98765423103860254c3b2a10981c300aa61d950840cdf80352f0ca864206e888a97865423103744254bc32a10981ba20aa5e1950c840a309152f0ca8462051844a978654213028c215cc3b2299081b9422e61d9148c40dca09730ec8a42606e502b987645321028a245cc3b229188145112e61d91484c0a2885421240c4092078207e286) (n12cN (n12cN n12cZ
 (n12cU 0xb030a92b392b11a1aa3121a9a0854bc3212988391222a61d90c9441bc909883409211140c20a4078407e048) n12cZ)
 (n12cU 0xc02ae0ae2c8ae8ae6a84ce46c88466421530eca84620ba910a98765413205948154c33aa19082c2142a619d50c8413f08572f0ca48620ba488b9786514320592415cb43a9a1082c1122e5a1d4d08413e885809411140c20a4078207e107) (n12cN n12cZ
 (n12cU 0x80b11ab2a32a32992b11a219085434b9a8a013f9112a5e18d48411f48838054092211030c0c20a4091078407e04a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRLRL : E19B.Tree :=
  n12cN n12cTRLRLL (n12cU 0x43aa0b32a431ba0accb39aa39924293191085c4b3a29810902a12e259d14c804815056f4d268a4203fa80b8976453021205225c4bb22990090290adea58d148407f481350ec648a203ea049a8763241501f5014d43b1928820f68069e61914c8406d1214f12c846a202e884a78964231501744153cb42299080da1429e1a508d4405d0894f0d28462a02e8428a9764352101e184454bb2921880ecc122a5d94904c07660572f0ca86420352a0ba786345210159444dbc32192880a8a126de190c85405450572ed0a8642035260ba768345210159244dbb42192880a89126dda10c854054485811240c20b8207e345) n12cTRLRLR

set_option maxRecDepth 100000 in
private def n12cTRLRRL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x591a1c54d95915cc995c91094c8c42a61d950c841858034f12c864a20c0484a78964321505ea4153c34a1a9083011229e1a50c49417a885441205111088c20a4078207e0a8) n12cZ)
 (n12cU 0x2030b82c38b23121ab9ab23923291990854c3b2a1900a37006a25d914c8411922152f0c624a808b484a97862431504524154bb418a92022d122a5da0904d4114885405111088c20a4078207e0c7) (n12cN n12cZ
 (n12cU 0x1606175375265346425543224310a87694521307ac21543b4aa10983b2106e25d950c481e8903809441221110c20a048c078807e069) n12cZ))
 (n12cU 0xa0e2d2c6a504a8c0e86a62c8eca8686424130f4ca8624064882987a654310231c40cc3b52a189018a10a59ea094d040a09212ed5046a82050488976a81325402624134bd4291a08140a81e5aa0c95040a0510f2d50624a804c282679a8532410280d03b4d41a9208140641da6a0c8550098305841421210e8218807e186) (n12cN (n12cN n12cZ
 (n12cU 0x193aa323b1ab0ab09b9ba290a2991004dc3b22990838ca126e1d914c481c6505c83241120a2094061038007e048) n12cZ)
 (n12cU 0xe02cae0ca2906cc48eca48a8e684664214ed308a4620af884a769845213057c4153b4c229081abe20699e25508c415f0894cf12a84260af842a678954210357c20dcc3b2291882bd812e61d91484c15ec05730ec8a4206af601b896754231057a825c4b3aa10982bd40ae259d50840d5ea038114412209408a079007e187) (n12cN n12cZ
 (n12cU 0x41854c991594d59095890d0c8429da24d08415f4883805403241121088c40a2091078407e02a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRLRRR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x4195c1d95949d158c9d50d8c910c842a61d950c841ad80350ed2a42860ca844a7869512340654215c3cb2a1908329242de2594d048194911421211140c08a048c078207e0a8) n12cZ)
 (n12cU 0x51678765145274783526463454323210a98675432105860254c33aa18902c300aa619d50c4095f803530cea86420ae904a98675431205748154bc3229908261222a1e59508c411c90950f2ca842608e482a867953421054224543b4a29188275112a1da51484c13a8854111410a0c20a4078207e167) (n12cN n12cZ
 (n12cU 0x31b832b299ab3213921a8922a118854c3b1a29083e6122e25d90c9441f2889805409221140c40a1092078207e049) n12cZ))
 (n12cU 0x14c205d81a105da14d59591c89d4d090c8422e99d50c08505909174cea8640282c827ba6954321040e4045d3b2a1810a0b1122e9d950c80505884f752ca8642081c40a98765432104060254c3b2a189020300aa61d950c408ff803512ec86a4206e888a89765243102b442544bb29209815a20aa259d0d4840dd091512cea4862056844a89675241302b4215cc3b2299081b9242e61d9508c40ac909730eca8426056482b9867453210372285cc33aa1188159112e619d5084c0ac885421240c40a1078207e2a6) (n12cN (n12cN n12cZ
 (n12cU 0xb00b291b312932a2b1a12a1a188543cb21a9083a92229e259508c41bc909883421211140c40a2078407e048) n12cZ)
 (n12cU 0x80aec0a8ceea8c8aa4c6e68ec42466421512ec42a860b2888a987612453059442544b390aa182ca122a619c4914c165089712eca84260b24a0b9876451230592485c4b3aa10982c9182e619d1448c1648a1805441220c10a0878207e107) (n12cN n12cZ
 (n12cU 0xe24c8c6ac84ac6c64a8a86421805441221109090c20a4091088878407e00b) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRLRR : E19B.Tree :=
  n12cN n12cTRLRRL (n12cU 0x203412b83ab21c32a129b3aa11b41a390990854c3b22990810e442a61d9094c407d209530ec84a2603e902a978645321021c4854bc32129880fa212a5e190944c07d10552ed08a642043850a97684253101f42254bb42128980fa10ae61d950c84086a41730ec48a6203e504b98762451301f2815cbc32a190810d282e5e18914c407c90972f0c48a2603e482b976854321021a305cbb41229880f9112e5da09144c07c885811440c2078207e245) n12cTRLRRR

set_option maxRecDepth 100000 in
private def n12cTRLR : E19B.Tree :=
  n12cN n12cTRLRL (n12cU 0x80b0e2cad002e85286cf2a47048ca6e684c6421512ec68a42018908a89763425100c482544bb1a10a806240aa1e58d148403111150f2c684a2018884a87963421500c441543b49a2908062122a1da4d094403108950ed26842a018842b98763452100e3045cc3b1a1288071812e61d8d0854038c05712ec8a642022510b897634521010a845c4bb1a1288085412e25d8d0854042a0570f2c8a642022490b879634521010a445c3cb1a1288085212e1e58d085404290570ed28a642022450b876934521010a245c3b49a1288085112e1da4d085404288584142078207e304) n12cTRLRR

set_option maxRecDepth 100000 in
private def n12cTRL : E19B.Tree :=
  n12cN n12cTRLL (n12cU 0x8a52c70086d2a4a6c904e60e4b090e32d30ec22410ed74a642080b8a0876ba35210405c4843b5d19288202e2221dae8c85410171090ed746420a80b882876ab53210405c3043b559a908202e1421daacc94410170910ed56642a080b844876ab32105405c214bb5d29908202d2825dae8d48410169212ed7464a2080b488976ba32150405a424bb5d19082a02d20a5daad4c8410168c12ed566a42080b450976ab32510405a244bb55990a8202d1125daacc8415016884f2d74a642080b2a0796ba352104059483cb5d19288202ca21e5ae8c8541016508f2d746420a80b282796ab532104059303cb559a908202c941e5aacc9441016490f2d56642a080b244796ab321054059213b4dd29908202c681da6e8d4841016320ed37464a2080b188769ba321504058c23b4dd19082a02c609da6ad4c8410162c0ed3566a42080b150769ab325104058a43b4d5990a8202c511da6acc8415016285e0218207e503) n12cTRLR

set_option maxRecDepth 100000 in
private def n12cTRRLLL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0xc484acae2c02c84c86e6ea826a8641374ec86a420bc2889ba7652431053942455bb2299082f06422add9508c414e309985421240c40a1068207e087) n12cZ)
 (n12cU 0x38309021c3b09ab923aab411ba9232a190854bc32992081de212a5e194c8500ef10552f0ca6420877881a97685324103bc2254bb42990a01de10aa5da14c8410ef083512ec8a642083510b89765324103fa825c4bb2990a01fd40ae25d94c8410fea0372f0c8a64206f490a98765423102f24254c3b2a109817920aa61d950840cbc90372ed08a64206f450a98675423102f22254c33aa109817910aa619d50840cbc883811421240c4079007e246) (n12cN n12cZ
 (n12cU 0x2082ec6cee8a4a86ec4aa84c646214f12c860a24ef484a78964302517624153c34a1a8093bd1229e1a50c8145d8885803441205111088c20a4078207e089) n12cZ))
 (n12cU 0x40123ab39832a424313aa1ab143a2b9b09908544bb29a10810e422a25d94c904087209512eca6428043902a87965342101c444543cb2992080e2212a1e594c85007110550ed2a6842038848a87695324101c422543b4a990a00e210ae61d94d084086c11730eca6482043604b987653214021b015bc4b29a1080e1222de2594c9040709096f12ca6428038482b78695342101c2245bc34a992080e1112de1a54c850070885821440a4078207e245) (n12cN (n12cN n12cZ
 (n12cU 0x293b2a2a3b1b0aa0b3ba2918a1991005d43b212898368a226a1d89054c1b4509c83209120a1094060438007e048) n12cZ)
 (n12cU 0xb32a33992193b2aa1bb0cc239aa10904c3b5190a822d6106619e894c501284a130ed446a280942489876a132540461224b43d2918a02505825e1a8c94501282912f0d4624a808c1449678a5321404a0704bb451a90a02503425da28c8550118189809441221110f0288407e147) (n12cN n12cZ
 (n12cU 0x22b82b32a11ba3b193b289b11218854bc32a11883ca112e61d950c841e4891805411221140c08a4092078207e049) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRRLLR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x826eec2aa64e8c68caca6eca486421512eca86420c9c02a897654320164600d44b3aa11882fe10ae61d950c8417e905421241110c40a2088878207e088) n12cZ)
 (n12cU 0x14185200519d915194d499160c88dcc842a61d9504c813f805530eca864029ec01a98674523104cc8854c3b2a189025240aa5e190c94413a90950d2ea286409c482a87695342104ba24543b4a91a0824d112e59e150c481168854091110c0c20a4078207e127) (n12cN n12cZ
 (n12cU 0x2c0c2e6aca4ac86ca48a48686421530eca68240f8882a98765341027c440dc4b39aa0903e110ae259cd50409f08838094112210c0c40a1092078807e089) n12cZ))
 (n12cU 0x1c55d948c0991549905159950d0c84c2629d9508c40d720970f2c8a642061490987a63542102d24245bcb2a1908184a8225e994d0840b4509841421182e8431007e0a6) (n12cN (n12cN n12cZ
 (n12cU 0x1941591dd1519548d98dd084c908c42a619d5048c1cd0a152f0c842a60e2484a89765312406e24154c33a98a10345112a259d4c49018a885811405209140c20a4078207e0a8) n12cZ)
 (n12cU 0x28e0a2c64c48cac4a8a8c64a6862152f0ca86420bc888a97865423105e4425cc3b2299082f1422e61d9148c4178a09883421240c4092078407e087) (n12cN n12cZ
 (n12cU 0x18194d59d098d589504950d0c842a1da48d5041fa889805409241121090c10a2094078207e02a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRRLL : E19B.Tree :=
  n12cN n12cTRRLLL (n12cU 0x160051d91d4981518da0dc6594d1d0d48c8482a5e1950c0846528952f0ca8640232942ba79654321018ca04c53b2a11880c2412629d95084c061205314eca842062f901987a6542310174424c3d32a10980ba20aa5da10d48405b09130ed4864a202c8449876a432150164215c4bb2299080ad442629d8d5084054a09314ec6a82402a5028b9765432101599044d3b29a1080a8c12269d94d048054604f350ca864202916097a86453210148a84c533aa11880a05126299d5084c050285841420d8231007e2a5) n12cTRRLLR

set_option maxRecDepth 100000 in
private def n12cTRRLRL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x1064707654627356534246552334210a98765432105f600d44bb2a11882f6242e619d4904c17a891441211084c20a4090878207e068) n12cZ)
 (n12cU 0x580d891895cd5099e1c50d950d50c842a25d8d50840f4921530ec68a4207a488a987635421035a42454bb29a1081e8a826a1d90d4840f4511350eca684206b28489a765432103d0d04c53b2299081e8642629d950c840d6309841421211182e8407e126) (n12cN n12cZ
 (n12cU 0x14707653577546544632623543210a89765432017a600d3b4c218a903cd1129e258d08541d68854212091050c0c40a2091078207e069) n12cZ))
 (n12cU 0x238309c02c38b3a11b2a31a29ba1329190854c3b2a190096b109eea5950c840b3881530ec64a82058c02a98763254012be00d43cb1a128815a212a5e185490c0ab10552f0c6a482052850a97863425102842254b43928a1813210ae25d90d4840aca11730eca2846055502b9876534210292305cc3b21a908141122e619d4904c098885411240c0892078207e1c6) (n12cN (n12cN n12cZ
 (n12cU 0x160374132756474356745254326210a98675421306342154c33aa1081b1a106a1e5914c481c290550f2c8a6204e1481a98763452106fa245c4b3aa109832110ae259d50840d90883809441221110c20a4078807e0e8) n12cZ)
 (n12cU 0x32a33a9901a32b8b0a39c39923099212854c3b129a082cd242e61d9094c414c911530ec6248a0a24829a876523410599504dc3b122988298a226a1d84c914144505c83211108a4062038007e0c7) (n12cN n12cZ
 (n12cU 0xe62c48646ea4cc68a4ca8a8621883421211140c40a2091078407e009) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRRLRR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x617061475265436435542654233210a98764521306a48154c3b229081b52406a1e590d4841a491152d0ea86420cc482a968754320166240d43b4a2909834110aa1da514840da0883809441121090c20a4078807e0e8) n12cZ)
 (n12cU 0xb2030a931aa13a12b2a31929a188543cb1a128829e212e25d90d48414ea11883411240c0892078407e047) (n12cN n12cZ
 (n12cU 0xcea86cca82ca28c6ca842864a6401c83241120a1094060450838007e009) n12cZ))
 (n12cU 0x516724560237562475164546334213098a765432103d4844c53b2a11881ea412de2594d0840ec9116f12ca6482076484897a6453210391483dc5329a108184a21ee2994c9040c2509821441182e8434007e0e6) (n12cN (n12cN n12cZ
 (n12cU 0x15819d151d94dd91495c90c490cc842a25d950c481ab08552f0c6a4820e8484a97864512306e241544b3a9920834d112e25d950c4819a885811409221140c20a4078207e0a8) n12cZ)
 (n12cU 0x5891d9d094148d9c55150d94d084c261e994d08417851112f4ca46820b4284879a64532105e0c843cd329a1082b46221e6994c90414e309811421241182e8494007e0a7) (n12cN n12cZ
 (n12cU 0x2246c8c6ca4c8ac8a64a48621803405221141090c40a089108a078207e00b) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRRLR : E19B.Tree :=
  n12cN n12cTRRLRL (n12cU 0xc2aea64c0a4e8a4e8c66c290c8a686421314ec86a4204a90898a76432510254825cbc3229908115242e5e18d148408091172f0c684a20404849b786543210229504dbc321a908100a226de190c944080509350eca864203a1a0a98764532101d0c854c3b2a19080c8622a61d9508c4064309841421182e8407e185) n12cTRRLRR

set_option maxRecDepth 100000 in
private def n12cTRRL : E19B.Tree :=
  n12cN n12cTRRLL (n12cU 0xca80ac902e5330ea862c48ec72648f0c64a642152d0ea806421e708a96875430210f38254b43aa1900879c0a1daa550c8403ae01530cea806421e688a98675430210f34254c33aa1900879a0a1e9a550c8403ad01530eca806421e648a98765430210f32254c3b2a190087990a1ea5950c8403ac81750eca864201c608ba8765423100e3025d43b2a109807180aea1d950840c36c03730ec8a642015510b98763452100a2845cc3b1a1288051412e61d8d0854028a0572f0c8a642015490b97863452100a2445cbc31a1288051212e5e18d085402890572ed08a642015450b97683452100a2245cbb41a1288051112e5da0d0854028885370eca86420153209b8764352100a1844dc3b219288050c126e1d90c85402860536f0ca86420152a09b7864352100a1444dbc3219288050a126de190c85402850536ed0a86420152609b7684352100a1244dbb42192880509126dda10c85402848584142138207e504) n12cTRRLR

set_option maxRecDepth 100000 in
private def n12cTRRRLL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x486c4a026a8e2c64acec86a2ca8641374eca86420ad2889ba7654231056942455bb2a19082b46222add9508c415a309985421240c40a2068207e087) n12cZ)
 (n12cU 0xb4193a39329a3932a9ba330c9952a19084c3b52a190822210a61da950c8050f0834f30c4a862065450a978624531032a2454c3b121a88195112a61d8950c40c4884f530ca48620652609a786425310329244d43b211a881949126a1d9490c40c4484f350ca846206516097a86452310328a84c53b219288194512629d9508c40c4284f314ca86420650e0978a6453210328684c3d321a90819432261e9950c840c4185841421211108f0207e246) (n12cN n12cZ
 (n12cU 0x2a0e284ecac6ce846c8aca8646421530eca84620f1484a987654021377240d4c33aa19083c5122a619d50804ddc883805441221111088c20a4078407e089) n12cZ))
 (n12cU 0x3ac120313ab8aa300a32a11ab2a31899904c53b2a1908102422629d9508c4081209750ec8a642040608ba8764523102030245bcb2299080e8a422de990d48406451116f4c864a2032284a7b965432101d0d04bdd31a29080c86225ee98d0944064309985440a2068207e145) (n12cN (n12cN n12cZ
 (n12cU 0x2313a99bb2a30aa0b3b11a289aa110055c3b229908374a42e61d94d0481b4505c83221140a4091060838007e048) n12cZ)
 (n12cU 0xc2c0b062e8e46c6a8ec848a6c8a4642150ed2a86240b6842a87695431025b420d4bb429a1082bd822a5da148c5013cc0552ed0a462089e601a796854321057a8853cb42990a027940a9e5a14c84113ca034ed30a864209a490a67985342104d24453b4c2990a024120a9da614c8411209038094212111408c078807e187) (n12cN n12cZ
 (n12cU 0xae0ca8a4c8a6c68aa4e828c4664214f30c6a8420f2488a98765324107ca42544b39aa1083e5122a5da14c9041e48898054112091210c0c20a4078207e089) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRRRLR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x160614756245365462734554323210b968752431066a445433ca92098325122e19e5084d419a8858094111050c0c40a2078207e068) n12cZ)
 (n12cU 0x678157041585637646542542364232310a987654320153e213d5cb29920829b102a61d95048c14b805530eca86402a4c01a89675423104cc2854c33aa109823210aa5e194c904146909530eca82640a0482a98675342104ea24544b3a11a8824d112a619d504c8114885441209110c20a4078207e167) (n12cN n12cZ
 (n12cU 0xc20c2a6cca48ae46ca8a4868642152ed0a40862f4844a79685023417a4215cbc32a1900bd1242de6194d0085e8911803421211140c08a048c078207e089) n12cZ))
 (n12cU 0x10765653976450756265734854327423120a98765430213d46254c3b2a19009ea30aea5d950c840f318130f4ca8642078884987a65431203c4414c3d32a18811de206a1da54c9040cb08950ed2a6428065842987a65342103714444bd3291a08174a1225e9948c500ba5050f34c8a64206e190879a65342102d8c443cd32992081586121e6994c8500ac3052ed508a64205c0d0967a8534210288644bb542992081403125daa14c8500a0185811421240e8294007e266) (n12cN (n12cN n12cZ
 (n12cU 0x83243899b3a1a93a1a92bb2a311908544bb29a108395422a619d4c9041a8a09512eca02648ce501a879654321072a4854b43a91a08351212a1e59440c919c90350ed28a4620d4450a86794253106a224543b4a99208319112a1da54c8411848838054092211110c0c4078407e148) n12cZ)
 (n12cU 0x4ca0e2a02acca48a46ca6c86824861752eca86420bc510ba8765423105a28255bcb29a1082f0a22ade19490c4168509811421384c8294064007e087) (n12cN n12cZ
 (n12cU 0xc0c848cc64ca8ca862a8646a421805411221141088c20a4091078207e00a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRRRL : E19B.Tree :=
  n12cN n12cTRRRLL (n12cU 0x41d949cd941509d5d90da61cd28d21490c842a61d950c08495189530eca864024a8c2ba97654321024c604c3d32a190812221261e9950c4809110530f4ca86204478819876a432510234224c3b52190a811a10aa25d8d508406c921530ec68a42036488a98763542101724254c3b1aa0900b920a2a5d94d08406c541350ec86a420362889a876534210171424d43b29a0900b8a0a269d950c8406c341314ec8a64203619098a76543210170c24c53b2a18900b860a2a5d950c8405a1c1512ec8a64202d0d0a98764352101686454c3b2a19080b0312a61d950c48058185841421210e8207e325) n12cTRRRLR

set_option maxRecDepth 100000 in
private def n12cTRRRRL : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x30abbb0aa932b11baa32a1a191a108544bb22990831700aa25d914c8058980352f0ca68420c3888a7986453210604415bcb41a920830d112e5da1508c41808854412090a0c10a2094078207e0c8) n12cZ)
 (n12cU 0xa0e2ce0ca28ac6ac8504e86c8a84664214ed30648a2090884a769832451046c40d3b44992a082421229da24c950411b083730ec8a642090610b987645321046b00dc4bb2a1908241482e25d950c8411aa0380544122091088878407e107) (n12cN n12cZ
 (n12cU 0x5c19454d11c99490d195194c88c429e2594d0481e89114f30ca60428ef481a78695341207722453cb42190a83d110a9e5a14c0491d88838094032111050c0c20a4078807e0a9) n12cZ))
 (n12cU 0xc0a2eca80ca64e6c8aa29072468ec684241530eca864026b8c2ba976543210354604c3d31920a81a620a61e98c94410d1103530ce864a2065844a8769432150314214c3d31a9208174a4261e988d5040ac51130f4c6248a055282978a65324102e8d04bc53192a081586225e2984c9140aa3052cf50a64820520e0976a8352410290684bb54192a081343225daa0c8514098185811441220e8290807e206) (n12cN (n12cN n12cZ
 (n12cU 0x10cee0ca28ec48eaca86c4e8864a6421530eca86420e6c02a987654320172e00d43cb1aa10830d2229e6194c90419e909512eca82460c0482a976835421067a2453c34a9920830d112a619d1484c1808854112091210c0c20a4078207e108) n12cZ)
 (n12cU 0x83b2833aa4313a32b2a1baa19219190854c3b2a1810af3112a61d950c80579884f572c8a6420bbc40a89765423105d602544bb2a10982eb00aa61d950c40973803512ec8a642099844a89764531204cc21543cb21a9082e12229e259508c41469094f12ca84260a3482a98675342104c2245cc3b2a118824d112e61d95084c126885421211140c40a2078207e1c7) (n12cN n12cZ
 (n12cU 0x4059c8d9154d919495890d0c84299e250c8415f6883805441221103088c20a4091078407e02a) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRRRRR : E19B.Tree :=
 (n12cN (n12cN (n12cN n12cZ
 (n12cU 0x617061564273464563257445233210a89675423106a48854c3b2a0811b3a406a1e590c9441ae90950d2ea28604d6481a9768435210682245433ca89a10331112e59e150c085828838054091110c0c20a4078407e0e8) n12cZ)
 (n12cU 0x37167016562765435374674524523210a879653421058c41543cb29a100ac6206a5e190d48415f09152d0ea4826095842a96875241034ac20dcc3b2a19082a9442e61d950c48148a05730eca86204a4501b98675432104d2285cc33aa109824110ae619d50840d20883809421240c4091078807e167) (n12cN n12cZ
 (n12cU 0x2a2c4a864cc4aac864c866a821883441209120c10a2094078407e009) n12cZ))
 (n12cU 0xcea9080ac6eca8e86ca46ce6e8a4264421530ec468a2078884a978654213034c4154c3391a2881e2112a5da15084c0d3085512ec4a862080510a89761452303e2815cbc3129a0817d242a5e188d5040e891172f0c284a6058482b97682534102fa2854bb411aa081d1122e5da05094c0b0885841421210c0878207e186) (n12cN (n12cN n12cZ
 (n12cU 0xb030ba292b2b21b291a91a1a108544bb2a0190bb2242e619d4108c5d8891803441211084c20a4090878207e049) n12cZ)
 (n12cU 0xe4cc4ace2a02ac4a68e86ca2688641374ec6a4820b42908ba762435105a1424d5bb29a1082d06822add9094c4168311985441220c10a0868207e087) (n12cN n12cZ
 (n12cU 0x228ca8a6648e8c864ca4ca6218034092211110c0c04a4092089078207e00b) n12cZ)))

set_option maxRecDepth 100000 in
private def n12cTRRRR : E19B.Tree :=
  n12cN n12cTRRRRL (n12cU 0xc4a0ce62ae0a28c6c4a848a6eea8c86241512ec8a642045510a897635421020284544bb1a9208101412a1e5914c8408a92150f2c6a842040488a879635241020242454bb2a1908114c822a5d94d084080611152eca64820403048a79654321022950453cb29a108100a2229e594c904080509841421384c8207e185) n12cTRRRRR

set_option maxRecDepth 100000 in
private def n12cTRRR : E19B.Tree :=
  n12cN n12cTRRRL (n12cU 0x34828a1bc240498abab3c1aa332129a1bb1110845d33aa019089b2222e99d50c0844d909174cea8640226c827ba6954321012e4045d3b2a019089b1222e9d950c0844d889174eca8640226c427ba9654321012e2054c3b2a1908087022a61d9508c4043809530eca8426021c02a98765421030fe00cc53b2a1908052422629d9508c4029209314eca84260149028a79645321009c4844bd321a90804a22225e990c94402510912f4c8642a0128828a76945321009c2844bb521a90804a12225da90c94402508912ed48642a012842ba8764532100a3045d43b229188051812ea1d91484c028c056f52ca86420134a0b79a6345210092445bcd31a1288049212de698d08540249056f4d2a8642013460b796a345210092245bcb51a1288049112de5a8d0854024885440a2078207e444) n12cTRRRR

set_option maxRecDepth 100000 in
private def n12cTRR : E19B.Tree :=
  n12cN n12cTRRL (n12cU 0x4aa13b181c312bb832a192a18b43c320cc9aba0905d3c30aa19003e482e9e19450c801f22174f0ca826400f908ba78654312007c825d3c32a190803e40aea1d8550c801f141750eca286400f890ba87654132007c445d43b2a189003e212ea1d950c8401f10534f0c2a86400f5209a78651432007a884d3c32a099003d42269e1950c4801ea0934f0ca864200f5029a87615432007a504d43b28a19003d2426a1d9504c801e911350eca862400f4849a87654321007a4154bc30aa19003cc82a5e19450c801e62152f0ca826400f308a97865431200798254bc32a190803cc0aa61d8550c801e541530eca286400f290a98765413200794454c3b2a189003ca12a61d950c8401e505c8238007e3c3) n12cTRRR

set_option maxRecDepth 100000 in
private def n12cTR : E19B.Tree :=
  n12cN n12cTRL (n12cU 0x54c3832a1909baa31391b2a133aa1aa141b21b13a8835d4c02a190823081aea61410c8411820d7530a8064208c086ba985430210460235d4c2a1900823009aea6150c840118036d5300a864208a20b6a98504321045085b54c2a0190822822daa6150c084114096d530a8640208a02b6a9854321004500dd34c02a190822482e9a61410c841122174d30a8064208908ba698543021044825d34c2a190082240ae9a6150c84011203752d00a8642088a0ba968504321044485d4b42a0190822222ea5a150c08411109752d0a8640208882ba96854321004440dd4c302a190822182ea619410c84110a17530ca8064208848ba986543021044225d4c32a190082210aea61950c84011082f8007e3c2) n12cTRR

set_option maxRecDepth 100000 in
private def n12cT : E19B.Tree :=
  n12cN n12cTL (n12cU 0x923470a4ced0b2854e26050e634b2cea86344152f068ca8642130ed6a8642002f80987b6543210017a043b5d02a190807c821dae9410c8403e210ed74a8064201f08876ba54302100f8243b5d2a1900807c0a1dae950c84003e03316eca8642002ec087b6a05432100f5043db5282190807a421eda9500c8403d110f6d4a8604201e8487b6a54320100f4143db52a1908007a061ee98150c8403cc10f74ca0864201e5087ba654032100f2443dd32a18108079121ee9950c80403c850f74ca8642001e419b876543210016e045bb502a1908076822dda9410c8403b2116ed4a8064201d888b76a54302100ec245bb52a190080760a2dda950c84003b0316f4c0a864201d608b7a650432100ea845bd32a01908075222de9950c08403a8916f4ca8640201d428b7a654321000ea0c5d3b02a1908073822e9d9410c84039a1174eca8064201cc88ba7654302100e6245d3b2a190080730a2e9d950c84003983730eca8642002bc0b876a05432100dd05c3b5282190806e42e1da9500c840371170ed4a8604201b84b876a54320100dc15c3b52a1908006e06e1e98150c84036c170f4ca0864201b50b87a654032100da45c3d32a1810806d12e1e9950c8040368570f4ca8642001b41b8a7605432100d705c53b282190806b42e29d9500c8403591714eca8604201ac4b8a7654320100d615c53b2a1908006b06ea1d8150c84033c1750eca08642019d0ba87654032100ce45d43b2a1810806712ea1d950c80403385750eca86420019c1a9876543210013e04c3b502a190805e8261da9410c8402f2130ed4a80642017889876a54302100bc24c3b52a1900805e0a61da950c84002f0330f4c0a864201760987a650432100ba84c3d32a0190805d2261e9950c08402e8930f4ca8640201742987a654321000ba0cc53b02a190805b82629d9410c8402da1314eca80642016c898a7654302100b624c53b2a1900805b0a629d950c84002d83350ec0a8642015e09a87650432100ae84d43b2a01908057226a1d950c08402b89350eca86402015c29a87654321000ae0d4c3b02a190804f82a61d9410c84027a1530eca80642013c8a9876543021009e254c3b2a1900804f0aa61d950c8400278207ec01) n12cTR

set_option maxRecDepth 100000 in
private def n12cstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_n12cT : n12cT.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
  have hn12cTLLLLL : n12cTLLLLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLLLLR : n12cTLLLLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLLLL : n12cTLLLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLLLL
    exact E19B.Tree.all_node_of hn12cTLLLLL (by decide +kernel) hn12cTLLLLR
  have hn12cTLLLRL : n12cTLLLRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLLLRR : n12cTLLLRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLLLR : n12cTLLLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLLLR
    exact E19B.Tree.all_node_of hn12cTLLLRL (by decide +kernel) hn12cTLLLRR
  have hn12cTLLL : n12cTLLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLLL
    exact E19B.Tree.all_node_of hn12cTLLLL (by decide +kernel) hn12cTLLLR
  have hn12cTLLRLL : n12cTLLRLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLLRLR : n12cTLLRLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLLRL : n12cTLLRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLLRL
    exact E19B.Tree.all_node_of hn12cTLLRLL (by decide +kernel) hn12cTLLRLR
  have hn12cTLLRRL : n12cTLLRRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLLRRR : n12cTLLRRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLLRR : n12cTLLRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLLRR
    exact E19B.Tree.all_node_of hn12cTLLRRL (by decide +kernel) hn12cTLLRRR
  have hn12cTLLR : n12cTLLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLLR
    exact E19B.Tree.all_node_of hn12cTLLRL (by decide +kernel) hn12cTLLRR
  have hn12cTLL : n12cTLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLL
    exact E19B.Tree.all_node_of hn12cTLLL (by decide +kernel) hn12cTLLR
  have hn12cTLRLLL : n12cTLRLLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLRLLR : n12cTLRLLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLRLL : n12cTLRLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLRLL
    exact E19B.Tree.all_node_of hn12cTLRLLL (by decide +kernel) hn12cTLRLLR
  have hn12cTLRLRL : n12cTLRLRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLRLRR : n12cTLRLRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLRLR : n12cTLRLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLRLR
    exact E19B.Tree.all_node_of hn12cTLRLRL (by decide +kernel) hn12cTLRLRR
  have hn12cTLRL : n12cTLRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLRL
    exact E19B.Tree.all_node_of hn12cTLRLL (by decide +kernel) hn12cTLRLR
  have hn12cTLRRLL : n12cTLRRLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLRRLR : n12cTLRRLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLRRL : n12cTLRRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLRRL
    exact E19B.Tree.all_node_of hn12cTLRRLL (by decide +kernel) hn12cTLRRLR
  have hn12cTLRRRL : n12cTLRRRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLRRRR : n12cTLRRRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTLRRR : n12cTLRRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLRRR
    exact E19B.Tree.all_node_of hn12cTLRRRL (by decide +kernel) hn12cTLRRRR
  have hn12cTLRR : n12cTLRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLRR
    exact E19B.Tree.all_node_of hn12cTLRRL (by decide +kernel) hn12cTLRRR
  have hn12cTLR : n12cTLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTLR
    exact E19B.Tree.all_node_of hn12cTLRL (by decide +kernel) hn12cTLRR
  have hn12cTL : n12cTL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTL
    exact E19B.Tree.all_node_of hn12cTLL (by decide +kernel) hn12cTLR
  have hn12cTRLLLL : n12cTRLLLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRLLLR : n12cTRLLLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRLLL : n12cTRLLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRLLL
    exact E19B.Tree.all_node_of hn12cTRLLLL (by decide +kernel) hn12cTRLLLR
  have hn12cTRLLRL : n12cTRLLRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRLLRR : n12cTRLLRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRLLR : n12cTRLLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRLLR
    exact E19B.Tree.all_node_of hn12cTRLLRL (by decide +kernel) hn12cTRLLRR
  have hn12cTRLL : n12cTRLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRLL
    exact E19B.Tree.all_node_of hn12cTRLLL (by decide +kernel) hn12cTRLLR
  have hn12cTRLRLL : n12cTRLRLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRLRLR : n12cTRLRLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRLRL : n12cTRLRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRLRL
    exact E19B.Tree.all_node_of hn12cTRLRLL (by decide +kernel) hn12cTRLRLR
  have hn12cTRLRRL : n12cTRLRRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRLRRR : n12cTRLRRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRLRR : n12cTRLRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRLRR
    exact E19B.Tree.all_node_of hn12cTRLRRL (by decide +kernel) hn12cTRLRRR
  have hn12cTRLR : n12cTRLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRLR
    exact E19B.Tree.all_node_of hn12cTRLRL (by decide +kernel) hn12cTRLRR
  have hn12cTRL : n12cTRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRL
    exact E19B.Tree.all_node_of hn12cTRLL (by decide +kernel) hn12cTRLR
  have hn12cTRRLLL : n12cTRRLLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRRLLR : n12cTRRLLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRRLL : n12cTRRLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRRLL
    exact E19B.Tree.all_node_of hn12cTRRLLL (by decide +kernel) hn12cTRRLLR
  have hn12cTRRLRL : n12cTRRLRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRRLRR : n12cTRRLRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRRLR : n12cTRRLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRRLR
    exact E19B.Tree.all_node_of hn12cTRRLRL (by decide +kernel) hn12cTRRLRR
  have hn12cTRRL : n12cTRRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRRL
    exact E19B.Tree.all_node_of hn12cTRRLL (by decide +kernel) hn12cTRRLR
  have hn12cTRRRLL : n12cTRRRLL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRRRLR : n12cTRRRLR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRRRL : n12cTRRRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRRRL
    exact E19B.Tree.all_node_of hn12cTRRRLL (by decide +kernel) hn12cTRRRLR
  have hn12cTRRRRL : n12cTRRRRL.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRRRRR : n12cTRRRRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by decide +kernel
  have hn12cTRRRR : n12cTRRRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRRRR
    exact E19B.Tree.all_node_of hn12cTRRRRL (by decide +kernel) hn12cTRRRRR
  have hn12cTRRR : n12cTRRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRRR
    exact E19B.Tree.all_node_of hn12cTRRRL (by decide +kernel) hn12cTRRRR
  have hn12cTRR : n12cTRR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTRR
    exact E19B.Tree.all_node_of hn12cTRRL (by decide +kernel) hn12cTRRR
  have hn12cTR : n12cTR.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cTR
    exact E19B.Tree.all_node_of hn12cTRL (by decide +kernel) hn12cTRR
  have hn12cT : n12cT.all (E19B.rowQ 12 5 5 5 n12cT) = true := by
    unfold n12cT
    exact E19B.Tree.all_node_of hn12cTL (by decide +kernel) hn12cTR
  exact hn12cT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_n12cstart : E19B.startQ 12 6 n12cT n12cstart = true := by
  decide +kernel

private theorem solve_n12c (H : Finset (Finset (Fin 12))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin 12)) (hA0 : A0 ∈ H) (cA0 : A0.card = 6)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ 5)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ 5 ≤ A1.card ∧ A1.card ≤ 5) ∨ (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin 12, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19B.solve2 (by decide) (by decide) (by decide) n12cT n12cstart chk_n12cT chk_n12cstart
    H size linear A0 hA0 cA0 rest first

private abbrev n12dN := E19B.Tree.node

private abbrev n12dZ := E19B.Tree.leaf

private abbrev n12dU := E19B.unpack 12 3

set_option maxRecDepth 100000 in
private def n12dTLLL : E19B.Tree :=
  n12dN n12dZ (n12dU 0xe8a4646c864ac8c4aa6c8ca8642188144122111100cf060fa007) n12dZ

set_option maxRecDepth 100000 in
private def n12dTLL : E19B.Tree :=
  n12dN n12dTLLL (n12dU 0xce4c8b24eac70864ace6ce480caa8866220504214a872f711060841690e5ee210c1082a51cbdc4118210543a97b881250214a872f70904a041690e5ee11094082a51cbdc2112810543a97b841243014a872f705048601690e5ee09090c02a51cbdc1112180543a97b821242114a872f703048421690e5ee05090842a51cbdc0912108543a97b8113f090f400e203) n12dZ

set_option maxRecDepth 100000 in
private def n12dTLR : E19B.Tree :=
  n12dN n12dZ (n12dU 0xae0c2c6a44c8a6caa84a8e8466c86420ed530a48063a029daa6149004f404bb54c290218e80676a98520413d00ba015010c0c783a6085) n12dZ

set_option maxRecDepth 100000 in
private def n12dTL : E19B.Tree :=
  n12dN n12dTLL (n12dU 0xa82765937654826348754273664534532210102a98165437068825530c2a86e0d084aa619450dc1a08954c32a09b834092a986543170680b45302ca86e0c9068a618550dc1910d14c328a1b83211a298654137064134530ca862e0c816a4a05950dc18a0d49430aa1b83121a928651437062235250ca826e0c426a4a1950c5c1882d4c10b2a1b830c1a982615437061435304ca286e0c246a6099504dc1844d4c132a18b83085a98716543206087530ec2a8640c08ea61d9450c81809d4c3b2a0990300ba9876543120600ff050f8322) n12dTLR

set_option maxRecDepth 100000 in
private def n12dTRL : E19B.Tree :=
  n12dN n12dZ (n12dU 0x687041545676534765653234342726321089a74610532b049134e8c206a5608a269d1840c96c10c4d3a0b0299581489a74160352b025134e82c064b6046269d04194cac0644d3a0831a9580a89a74106325b013a015009f068e124) n12dZ

set_option maxRecDepth 100000 in
private def n12dTRR : E19B.Tree :=
  n12dN n12dZ (n12dU 0x601364225634256366542354543210654a9873021f007901481241030e1c1ea026) n12dZ

set_option maxRecDepth 100000 in
private def n12dTR : E19B.Tree :=
  n12dN n12dTRL (n12dU 0x6248ac462c8a2ca46884ca26a862c4ca864201f020fc002) n12dTRR

set_option maxRecDepth 100000 in
private def n12dT : E19B.Tree :=
  n12dN n12dTL (n12dU 0x491a385267685942a713028731a59675431a20a97834654321054321ba98705f80a86417530e27e8150c82ae61c4fc82a19054dc389f8854320a98b713f08a8641530f627e0950c82a61c6cfc0aa1815d4c389f6054302ab98713ea0a86055370e27d2150c0aa62dc4fa22a18154c3d89f4254302a9871b3e82a80657530e27b81500caae61c4f682a01954dc389ec854032a98b713d88a8065530f627b09500caa61c6cf60a82195d4c389de050432ab98713ba0a08655370e27721410caa62dc4ee22821954c3d89dc250432a9871b3b820a8657530e26f80150caae61c4de802a1954dc389bc805432a98b7137880a865530f626f08150caa61c6cde0b2a195d4c3897e065432ab98712fa0ca8655370e25f21950caa62dc4be232a1954c3d897c265432a9871b2f8207e4a1) n12dTR

set_option maxRecDepth 100000 in
private def n12dstart : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_n12dT : n12dT.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
  have hn12dTLLL : n12dTLLL.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
    unfold n12dTLLL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hn12dTLL : n12dTLL.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
    unfold n12dTLL
    exact E19B.Tree.all_node_of hn12dTLLL (by decide +kernel) rfl
  have hn12dTLR : n12dTLR.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
    unfold n12dTLR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hn12dTL : n12dTL.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
    unfold n12dTL
    exact E19B.Tree.all_node_of hn12dTLL (by decide +kernel) hn12dTLR
  have hn12dTRL : n12dTRL.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
    unfold n12dTRL
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hn12dTRR : n12dTRR.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
    unfold n12dTRR
    exact E19B.Tree.all_node_of rfl (by decide +kernel) rfl
  have hn12dTR : n12dTR.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
    unfold n12dTR
    exact E19B.Tree.all_node_of hn12dTRL (by decide +kernel) hn12dTRR
  have hn12dT : n12dT.all (E19B.rowQ 12 6 6 6 n12dT) = true := by
    unfold n12dT
    exact E19B.Tree.all_node_of hn12dTL (by decide +kernel) hn12dTR
  exact hn12dT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_n12dstart : E19B.startQ 12 6 n12dT n12dstart = true := by
  decide +kernel

private theorem solve_n12d (H : Finset (Finset (Fin 12))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (A0 : Finset (Fin 12)) (hA0 : A0 ∈ H) (cA0 : A0.card = 6)
    (rest : ∀ A ∈ H, A ≠ A0 → 3 ≤ A.card → A.card ≤ 6)
    (first : (∃ A1 ∈ H, A1 ≠ A0 ∧ 6 ≤ A1.card ∧ A1.card ≤ 6) ∨ (∀ A ∈ H, A ≠ A0 → A.card < 3)) :
    ∃ c : H → Fin 12, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  E19B.solve2 (by decide) (by decide) (by decide) n12dT n12dstart chk_n12dT chk_n12dstart
    H size linear A0 hA0 cA0 rest first

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro L b hb hcard hmax _hbig hsize hlin _hcov h5
  classical
  by_cases h6 : ∃ a ∈ L, a ≠ b ∧ a.card = 6
  · obtain ⟨c, hc, hne, cc⟩ := h6
    exact solve_n12d L hsize hlin b hb hcard (fun A hA _ _ => hmax A hA)
      (Or.inl ⟨c, hc, hne, by omega, by omega⟩)
  · obtain ⟨c, hc, hne, cc⟩ := h5
    have le5 : ∀ A ∈ L, A ≠ b → A.card ≤ 5 := fun A hA hA0 => by
      have := hmax A hA
      by_contra h
      exact h6 ⟨A, hA, hA0, by omega⟩
    exact solve_n12c L hsize hlin b hb hcard (fun A hA hA0 _ => le5 A hA hA0)
      (Or.inl ⟨c, hc, hne, cc, le5 c hc hne⟩)
