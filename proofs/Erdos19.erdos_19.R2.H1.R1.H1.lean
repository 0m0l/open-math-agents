import OMAReductions.R_Erdos19_erdos_19_R2_H1_R1
import Mathlib

/-!
Kernel certificates for the three-large-line finite residual of Erdős Problem 19.
The exact finite enumeration, canonical witness chains, and colorings were generated for
this submission. The underlying E19C kernel certificate framework is adapted from the
work of @aren209 and @zarnab222-dev.
-/

-- Credit: @aren209
-- Credit: @zarnab222-dev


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

theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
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

def CleanCovers (mask : ℕ) (g : List ℕ) : Prop :=
  (∀ a ∈ g, ∀ b ∈ g, a = b ∨ (a &&& b) = 0) ∧
    (∀ a ∈ g, ∀ x, a.testBit x = true → mask.testBit x = true)

def addGrp (c m : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => []
  | g :: gs => if c == 0 then (m :: g) :: gs else g :: addGrp (c - 1) m gs

theorem testBit_and_zero_of_sub {a m mask : ℕ} (hdisj : (mask &&& m) = 0)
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

theorem addColor_inv : ∀ {c m : ℕ} {masks masks' : List ℕ} {gs : List (List ℕ)},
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

theorem forall₂_replicate_clean (n : ℕ) :
    List.Forall₂ CleanCovers (List.replicate n 0) (List.replicate n []) := by
  induction n with
  | zero => simp
  | succ n ih => exact List.forall₂_cons.mpr ⟨⟨by simp, by simp⟩, ih⟩

theorem clean_of_forall₂ : ∀ {masks : List ℕ} {gs : List (List ℕ)},
    List.Forall₂ CleanCovers masks gs → ∀ g ∈ gs, ∀ a ∈ g, ∀ b ∈ g, a = b ∨ (a &&& b) = 0
  | _, _, .nil => by simp
  | _, _, .cons h1 h2 => fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h1.1
    · exact clean_of_forall₂ h2 g hg

theorem assignBlocks_inv : ∀ (bs : List ℕ) (cur : ℕ) {masks masks' : List ℕ} {gs : List (List ℕ)},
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

theorem fits_pair_of_blkJ {blocks : List ℕ} {i j : ℕ} (hij : i < j)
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

theorem checkPairsI_inv (n j blkJ : ℕ) : ∀ d i cur {masks masks' : List ℕ} {gs : List (List ℕ)},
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

theorem checkPairsJ_inv (n : ℕ) (blocks : List ℕ) : ∀ d j cur {masks : List ℕ} {gs : List (List ℕ)},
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

theorem addBitList_map (w k : ℕ) (ms : List ℕ) :
    addBitList (1 <<< pos w k) k ms (ms.map (E19Mask.permuteFast k (pos w))) =
      ms.map (E19Mask.permuteFast (k + 1) (pos w)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, addBitList, ih]
    rfl

theorem mapPermsGo_spec (w : ℕ) : ∀ r k seen (ms : List ℕ),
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

def tn (l : E19B.Tree) (v : E19Cert.Row) (r : E19B.Tree) : E19B.Tree := E19B.Tree.node l v r
def tl : E19B.Tree := E19B.Tree.leaf


namespace E19C

open E19Cert E19B

/- Prefix rows: witness lines added first, in role order. Role 0 is the `K`-line. -/

theorem disj_enc {n : ℕ} (U V : Finset (Fin n)) :
    ((E19Mask.encode U &&& E19Mask.encode V) == 0) = true ↔ Disjoint U V := by
  rw [beq_iff_eq, ← E19Mask.encode_inter, E19Mask.encode_eq_zero,
    Finset.disjoint_iff_inter_eq_empty]


/-- Witness kinds (role 0 is the `K`-line `k`): `4` a 4-point line; otherwise a 3-point line which
`0` meets `k` in one point, `2` misses `k`, `3` meets `k` in one point lying on no earlier 3-point
witness line, and `10 + r` meets `k` where the line of role `r` does. -/
def pred (code : ℕ) (bl : List ℕ) (c : ℕ) : Bool :=
  match bl with
  | [] => false
  | k :: rest =>
    if code = 4 then isIn 4 4 c
    else if code = 1 then true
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
    else if code = 1 then True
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
    by_cases h1 : code = 1
    · subst code
      rfl
    rw [if_neg h1] at h ⊢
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

/-- Terminal rows need only be bounded and carry a valid colouring; no extensions are needed
when the witness chain already contains every large line. -/
def rowT (n : ℕ) (row : Row) : Bool :=
  row.blocks.all (· < (1 <<< n)) && quickColorFast n row

theorem coloredT {n : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowT n) = true) (i : InTree T) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      E19Catalog.eligible (state n i.val) A → E19Catalog.eligible (state n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowT, Bool.and_eq_true] at q
  obtain ⟨hb,hc⟩ := q
  refine row_colored hn row ?_ hc
  simpa [bounded, Nat.shiftLeft_eq] using hb


end E19C


theorem witness_list_of_card_three {α : Type*} [DecidableEq α] {F : Finset α} {b : α}
    (hcard : F.card = 3) (hb : b ∈ F) :
    ∃ ws : List α, ws.length = 2 ∧ (b :: ws).Nodup ∧
      (∀ x ∈ ws, x ∈ F) ∧ (b :: ws).toFinset = F := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · refine ⟨[y,z], by simp, ?_, ?_, ?_⟩
    · simp [hxy, hxz, hyz]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl <;> simp
    · ext a
      simp
  · refine ⟨[x,z], by simp, ?_, ?_, ?_⟩
    · simp [hxy.symm, hxz, hyz]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl <;> simp
    · ext a
      simp
      tauto
  · refine ⟨[x,y], by simp, ?_, ?_, ?_⟩
    · simp [hxz.symm, hyz.symm, hxy]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl <;> simp
    · ext a
      simp
      tauto

theorem reach_exact {n M : ℕ} (pre : List E19Cert.Row) (start : List (ℕ × ℕ × ℕ))
    (T : E19B.Tree)
    (hM : 3 ≤ M)
    (chkpre : pre.all (E19C.preQ n M 2 [1,1] pre T) = true)
    (chkstart : E19C.startP n M pre start = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = 3)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ (d : E19B.InTree T) (e : Fin n ≃ Fin n),
      E19Cert.state n d.val = (L.filter fun a => 3 ≤ a.card).image (Finset.map e.toEmbedding) := by
  classical
  let F := L.filter fun a => 3 ≤ a.card
  have hbF : b ∈ F := Finset.mem_filter.mpr ⟨hbL, by omega⟩
  obtain ⟨ws,hlen,wsnd,wsF,wsEq⟩ := witness_list_of_card_three hlarge hbF
  have wsH : ∀ B ∈ ws, B ∈ L := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).1
  have ws3 : ∀ B ∈ ws, 3 ≤ B.card := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).2
  have wsize : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M := by
    intro B hB
    have hbig := ws3 B hB
    have hle := hbmax B (wsH B hB) hbig
    omega
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have wlinear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k,
      (ws[k] ∩ U).card ≤ 1 := by
    intro k hk U hU
    have mk := List.getElem_mem hk
    rcases List.mem_cons.mp hU with rfl | hU
    · exact hlinear _ (wsH _ mk) _ hbL (fun h => bnot (h ▸ mk))
    · exact hlinear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
        (fun h => E19C.not_mem_take wnd k hk (h ▸ hU))
  have whp : ∀ k (hk : k < ws.length), E19C.spred ([1,1].getD k 0) (b :: ws.take k) ws[k] := by
    intro k hk
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp [E19C.spred]
  have base := E19C.pre_chain (by omega) chkpre chkstart b hbM ws hlen
    (by norm_num) wsize wlinear whp
  rwa [wsEq] at base

theorem color_exact {n M : ℕ} (pre : List E19Cert.Row) (start : List (ℕ × ℕ × ℕ))
    (T : E19B.Tree) (hn : 0 < n) (hM : 3 ≤ M)
    (chkpre : pre.all (E19C.preQ n M 2 [1,1] pre T) = true)
    (chkstart : E19C.startP n M pre start = true)
    (chkT : T.all (E19C.rowT n) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = 3)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have reached := reach_exact pre start T hM chkpre chkstart L b hlinear hlarge hbL hbM hbmax
  exact E19Catalog.color_of_reached (fun d : E19B.InTree T => E19Cert.state n d.val)
    (E19C.coloredT hn chkT) L hsize hlinear reached

theorem vacuum_exact {n M : ℕ} (pre : List E19Cert.Row) (start : List (ℕ × ℕ × ℕ))
    (hM : 3 ≤ M)
    (chkpre : pre.all (E19C.preQ n M 2 [1,1] pre E19B.Tree.leaf) = true)
    (chkstart : E19C.startP n M pre start = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = 3)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨d,e,hd⟩ := reach_exact pre start E19B.Tree.leaf hM chkpre chkstart L b hlinear hlarge hbL hbM hbmax
  obtain ⟨k,hk⟩ := d.property
  simp [E19B.Tree.get] at hk

def c4_3_start0 : List (ℕ × ℕ × ℕ) :=
  [(7,0,12816),(11,0,8976),(13,0,8496),(14,0,8451)]

def c4_3_pre : List E19Cert.Row :=
  [⟨[7],0,[]⟩]

def c4_3_start : List (ℕ × ℕ × ℕ) :=
  c4_3_start0

def c4_3_T : E19B.Tree :=
  tl

set_option maxHeartbeats 8000000 in
theorem chk_c4_3_pre : c4_3_pre.all (E19C.preQ 4 3 2 [1,1] c4_3_pre c4_3_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c4_3_start : E19C.startP 4 3 c4_3_pre c4_3_start = true := by
  decide +kernel

def c5_3_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(25,1,205060),(26,1,205120),(28,1,205840)]

def c5_3_start0 : List (ℕ × ℕ × ℕ) :=
  [(7,0,274960),(11,0,271120),(13,0,270640),(14,0,270595),(19,0,148240),(21,0,147760),(22,0,147715),(25,0,136240),(26,0,136195),(28,0,135235)]

def c5_3_pre : List E19Cert.Row :=
  [⟨[7],0,c5_3_pre0e0⟩,⟨[19,28],0,[]⟩]

def c5_3_start : List (ℕ × ℕ × ℕ) :=
  c5_3_start0

def c5_3_T : E19B.Tree :=
  tl

set_option maxHeartbeats 8000000 in
theorem chk_c5_3_pre : c5_3_pre.all (E19C.preQ 5 3 2 [1,1] c5_3_pre c5_3_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c5_3_start : E19C.startP 5 3 c5_3_pre c5_3_start = true := by
  decide +kernel

def c6_3_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(25,1,5447940),(26,1,5448000),(28,1,5448720),(41,1,3481860),(42,1,3481920),(44,1,3482640),(49,1,3297540),(50,1,3297600),(52,1,3298320),(56,2,5517840)]

def c6_3_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(37,0,3282180),(38,0,3282240),(41,0,3297540),(42,0,3297600)]

def c6_3_start0 : List (ℕ × ℕ × ℕ) :=
  [(7,0,5517840),(11,0,5514000),(13,0,5513520),(14,0,5513475),(19,0,5391120),(21,0,5390640),(22,0,5390595),(25,0,5379120),(26,0,5379075),(28,0,5378115),(35,0,2442000),(37,0,2441520),(38,0,2441475),(41,0,2430000),(42,0,2429955),(44,0,2428995),(49,0,2184240),(50,0,2184195),(52,0,2183235),(56,0,2164035)]

def c6_3_pre : List E19Cert.Row :=
  [⟨[7],0,c6_3_pre0e0⟩,⟨[19,28],0,c6_3_pre1e0⟩,⟨[7,56],0,[]⟩]

def c6_3_start : List (ℕ × ℕ × ℕ) :=
  c6_3_start0

def c6_3_T : E19B.Tree :=
  (E19B.Tree.node tl ⟨[21,38,56],4580324128,[]⟩ tl)

set_option maxHeartbeats 8000000 in
theorem chk_c6_3_pre : c6_3_pre.all (E19C.preQ 6 3 2 [1,1] c6_3_pre c6_3_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c6_3_start : E19C.startP 6 3 c6_3_pre c6_3_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c6_3_T : c6_3_T.all (E19C.rowT 6) = true := by
  decide +kernel

def c6_4_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(49,1,4399365),(50,1,4399440),(52,1,4400400),(56,1,4411920)]

def c6_4_start0 : List (ℕ × ℕ × ℕ) :=
  [(15,0,5517840),(23,0,5456400),(27,0,5448720),(29,0,5448000),(30,0,5447940),(39,0,3490320),(43,0,3482640),(45,0,3481920),(46,0,3481860),(51,0,3298320),(53,0,3297600),(54,0,3297540),(57,0,3282240),(58,0,3282180),(60,0,3280980)]

def c6_4_pre : List E19Cert.Row :=
  [⟨[15],0,c6_4_pre0e0⟩,⟨[39,56],0,[]⟩]

def c6_4_start : List (ℕ × ℕ × ℕ) :=
  c6_4_start0

def c6_4_T : E19B.Tree :=
  tl

set_option maxHeartbeats 8000000 in
theorem chk_c6_4_pre : c6_4_pre.all (E19C.preQ 6 4 2 [1,1] c6_4_pre c6_4_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c6_4_start : E19C.startP 6 4 c6_4_pre c6_4_start = true := by
  decide +kernel

def c7_3_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(25,1,106111236),(26,1,106111296),(28,1,106112016),(41,1,104145156),(42,1,104145216),(44,1,104145936),(49,1,103960836),(50,1,103960896),(52,1,103961616),(56,2,106181136),(73,1,56959236),(74,1,56959296),(76,1,56960016),(81,1,56774916),(82,1,56774976),(84,1,56775696),(88,2,90452496),(97,1,52842756),(98,1,52842816),(100,1,52843536),(104,2,88486416),(112,2,88302096)]

def c7_3_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(37,0,103945476),(38,0,103945536),(41,0,103960836),(42,0,103960896),(69,0,56759556),(70,0,56759616),(73,0,56774916),(74,0,56774976),(97,1,88285446),(98,1,88285536),(100,2,88286736),(104,2,88302096),(112,3,88486416)]

def c7_3_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(73,4,70410501),(74,4,70410576),(76,4,70411536),(81,4,70656261),(82,4,70656336),(84,4,70657296),(97,4,73605381),(98,4,73605456),(100,4,73606416)]

def c7_3_start0 : List (ℕ × ℕ × ℕ) :=
  [(7,0,106181136),(11,0,106177296),(13,0,106176816),(14,0,106176771),(19,0,106054416),(21,0,106053936),(22,0,106053891),(25,0,106042416),(26,0,106042371),(28,0,106041411),(35,0,103105296),(37,0,103104816),(38,0,103104771),(41,0,103093296),(42,0,103093251),(44,0,103092291),(49,0,102847536),(50,0,102847491),(52,0,102846531),(56,0,102827331),(67,0,40190736),(69,0,40190256),(70,0,40190211),(73,0,40178736),(74,0,40178691),(76,0,40177731),(81,0,39932976),(82,0,39932931),(84,0,39931971),(88,0,39912771),(97,0,35017776),(98,0,35017731),(100,0,35016771),(104,0,34997571),(112,0,34628931)]

def c7_3_pre : List E19Cert.Row :=
  [⟨[7],0,c7_3_pre0e0⟩,⟨[19,28],0,c7_3_pre1e0⟩,⟨[7,56],0,c7_3_pre2e0⟩]

def c7_3_start : List (ℕ × ℕ × ℕ) :=
  c7_3_start0

def c7_3_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[67,76,112],0x214354260430061,[]⟩ tl) ⟨[73,14,112],0x232014310235540,[]⟩ tl) ⟨[21,38,56],0x631025303604456,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[35,76,112],90410806195590400,[]⟩ tl) ⟨[11,76,112],91236444435383894,[]⟩ tl))

set_option maxHeartbeats 8000000 in
theorem chk_c7_3_pre : c7_3_pre.all (E19C.preQ 7 3 2 [1,1] c7_3_pre c7_3_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c7_3_start : E19C.startP 7 3 c7_3_pre c7_3_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c7_3_T : c7_3_T.all (E19C.rowT 7) = true := by
  decide +kernel

def c7_4_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(49,1,105062661),(50,1,105062736),(52,1,105063696),(56,1,105075216),(81,1,73605381),(82,1,73605456),(84,1,73606416),(88,1,73617936),(97,1,70656261),(98,1,70656336),(100,1,70657296),(104,1,70668816),(112,2,106181136),(113,3,88285446),(114,3,88285536),(116,3,88286736),(120,3,88302096)]

def c7_4_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(73,0,70410501),(74,0,70410576),(76,0,70411536),(81,0,70656261),(82,0,70656336),(84,0,70657296)]

def c7_4_start0 : List (ℕ × ℕ × ℕ) :=
  [(15,0,106181136),(23,0,106119696),(27,0,106112016),(29,0,106111296),(30,0,106111236),(39,0,104153616),(43,0,104145936),(45,0,104145216),(46,0,104145156),(51,0,103961616),(53,0,103960896),(54,0,103960836),(57,0,103945536),(58,0,103945476),(60,0,103944276),(71,0,56967696),(75,0,56960016),(77,0,56959296),(78,0,56959236),(83,0,56775696),(85,0,56774976),(86,0,56774916),(89,0,56759616),(90,0,56759556),(92,0,56758356),(99,0,52843536),(101,0,52842816),(102,0,52842756),(105,0,52827456),(106,0,52827396),(108,0,52826196),(113,0,52520256),(114,0,52520196),(116,0,52518996),(120,0,52495956)]

def c7_4_pre : List E19Cert.Row :=
  [⟨[15],0,c7_4_pre0e0⟩,⟨[39,56],0,c7_4_pre1e0⟩,⟨[15,112],0,[]⟩,⟨[71,120],0,[]⟩]

def c7_4_start : List (ℕ × ℕ × ℕ) :=
  c7_4_start0

def c7_4_T : E19B.Tree :=
  (E19B.Tree.node tl ⟨[43,76,112],54095134348640,[]⟩ tl)

set_option maxHeartbeats 8000000 in
theorem chk_c7_4_pre : c7_4_pre.all (E19C.preQ 7 4 2 [1,1] c7_4_pre c7_4_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c7_4_start : E19C.startP 7 4 c7_4_pre c7_4_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c7_4_T : c7_4_T.all (E19C.rowT 7) = true := by
  decide +kernel

def c8_3_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(25,1,1985159428),(26,1,1985159488),(28,1,1985160208),(41,1,1983193348),(42,1,1983193408),(44,1,1983194128),(49,1,1983009028),(50,1,1983009088),(52,1,1983009808),(56,2,1985229328),(73,1,1936007428),(74,1,1936007488),(76,1,1936008208),(81,1,1935823108),(82,1,1935823168),(84,1,1935823888),(88,2,1969500688),(97,1,1931890948),(98,1,1931891008),(100,1,1931891728),(104,2,1967534608),(112,2,1967350288),(137,1,929374468),(138,1,929374528),(140,1,929375248),(145,1,929190148),(146,1,929190208),(148,1,929190928),(152,2,1466184208),(161,1,925257988),(162,1,925258048),(164,1,925258768),(168,2,1464218128),(176,2,1464033808),(193,1,846614788),(194,1,846614848),(196,1,846615568),(200,2,1417032208),(208,2,1416847888),(224,2,1412915728)]

def c8_3_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(37,0,1982993668),(38,0,1982993728),(41,0,1983009028),(42,0,1983009088),(69,0,1935807748),(70,0,1935807808),(73,0,1935823108),(74,0,1935823168),(97,1,1967333638),(98,1,1967333728),(100,2,1967334928),(104,2,1967350288),(112,3,1967534608),(133,0,929174788),(134,0,929174848),(137,0,929190148),(138,0,929190208),(161,1,1464017158),(162,1,1464017248),(164,2,1464018448),(168,2,1464033808),(176,3,1464218128),(193,1,1416831238),(194,1,1416831328),(196,2,1416832528),(200,2,1416847888),(208,3,1417032208),(224,4,1985229328)]

def c8_3_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(73,5,1949458693),(74,5,1949458768),(76,5,1949459728),(81,5,1949704453),(82,5,1949704528),(84,5,1949705488),(97,5,1952653573),(98,5,1952653648),(100,5,1952654608),(137,5,1194483973),(138,5,1194484048),(140,5,1194485008),(145,5,1194729733),(146,5,1194729808),(148,5,1194730768),(161,5,1197678853),(162,5,1197678928),(164,5,1197679888),(193,6,1698898183),(194,6,1698898288),(196,6,1698899728),(200,7,1698918928),(208,7,1699164688),(224,7,1702113808)]

def c8_3_start0 : List (ℕ × ℕ × ℕ) :=
  [(7,0,1985229328),(11,0,1985225488),(13,0,1985225008),(14,0,1985224963),(19,0,1985102608),(21,0,1985102128),(22,0,1985102083),(25,0,1985090608),(26,0,1985090563),(28,0,1985089603),(35,0,1982153488),(37,0,1982153008),(38,0,1982152963),(41,0,1982141488),(42,0,1982141443),(44,0,1982140483),(49,0,1981895728),(50,0,1981895683),(52,0,1981894723),(56,0,1981875523),(67,0,1919238928),(69,0,1919238448),(70,0,1919238403),(73,0,1919226928),(74,0,1919226883),(76,0,1919225923),(81,0,1918981168),(82,0,1918981123),(84,0,1918980163),(88,0,1918960963),(97,0,1914065968),(98,0,1914065923),(100,0,1914064963),(104,0,1914045763),(112,0,1913677123),(131,0,660947728),(133,0,660947248),(134,0,660947203),(137,0,660935728),(138,0,660935683),(140,0,660934723),(145,0,660689968),(146,0,660689923),(148,0,660688963),(152,0,660669763),(161,0,655774768),(162,0,655774723),(164,0,655773763),(168,0,655754563),(176,0,655385923),(193,0,561402928),(194,0,561402883),(196,0,561401923),(200,0,561382723),(208,0,561014083),(224,0,554132803)]

def c8_3_pre : List E19Cert.Row :=
  [⟨[7],0,c8_3_pre0e0⟩,⟨[19,28],0,c8_3_pre1e0⟩,⟨[7,56],0,c8_3_pre2e0⟩]

def c8_3_start : List (ℕ × ℕ × ℕ) :=
  c8_3_start0

def c8_3_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[7,152,224],0x4253574240173251314676,[]⟩ tl) ⟨[67,76,112],0x4127360375245360541067,[]⟩ tl) ⟨[73,14,112],0x4715236624312346054507,[]⟩ (E19B.Tree.node tl ⟨[35,76,112],0x7051462532347203615607,[]⟩ tl)) ⟨[21,38,56],0x7261543346015152342067,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[19,28,224],0x3215414305256433172706,[]⟩ tl) ⟨[11,76,112],0x7312045301406036412567,[]⟩ (E19B.Tree.node tl ⟨[131,28,224],0x5364510634265277234701,[]⟩ tl)))

set_option maxHeartbeats 8000000 in
theorem chk_c8_3_pre : c8_3_pre.all (E19C.preQ 8 3 2 [1,1] c8_3_pre c8_3_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c8_3_start : E19C.startP 8 3 c8_3_pre c8_3_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c8_3_T : c8_3_T.all (E19C.rowT 8) = true := by
  decide +kernel

def c8_4_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(49,1,1984110853),(50,1,1984110928),(52,1,1984111888),(56,1,1984123408),(81,1,1952653573),(82,1,1952653648),(84,1,1952654608),(88,1,1952666128),(97,1,1949704453),(98,1,1949704528),(100,1,1949705488),(104,1,1949717008),(112,2,1985229328),(113,3,1967333638),(114,3,1967333728),(116,3,1967334928),(120,3,1967350288),(145,1,1197678853),(146,1,1197678928),(148,1,1197679888),(152,1,1197691408),(161,1,1194729733),(162,1,1194729808),(164,1,1194730768),(168,1,1194742288),(176,2,1733571088),(177,3,1464017158),(178,3,1464017248),(180,3,1464018448),(184,3,1464033808),(193,1,1131815173),(194,1,1131815248),(196,1,1131816208),(200,1,1131827728),(208,2,1702113808),(209,3,1416831238),(210,3,1416831328),(212,3,1416832528),(216,3,1416847888),(224,2,1699164688),(225,3,1412899078),(226,3,1412899168),(228,3,1412900368),(232,3,1412915728),(240,4,1985229328)]

def c8_4_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(73,0,1949458693),(74,0,1949458768),(76,0,1949459728),(81,0,1949704453),(82,0,1949704528),(84,0,1949705488),(137,0,1194483973),(138,0,1194484048),(140,0,1194485008),(145,0,1194729733),(146,0,1194729808),(148,0,1194730768),(193,1,1698898183),(194,1,1698898288),(196,1,1698899728),(200,2,1698918928),(201,3,1412591878),(202,3,1412591968),(204,3,1412593168),(208,2,1699164688),(209,3,1412899078),(210,3,1412899168),(212,3,1412900368),(224,4,1702113808)]

def c8_4_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(145,5,1412899078),(146,5,1412899168),(148,5,1412900368),(152,5,1412915728),(161,5,1416831238),(162,5,1416831328),(164,5,1416832528),(168,5,1416847888),(193,5,1464017158),(194,5,1464017248),(196,5,1464018448),(200,5,1464033808)]

def c8_4_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(137,6,1412591878),(138,6,1412591968),(140,6,1412593168),(145,6,1412899078),(146,6,1412899168),(148,6,1412900368),(161,6,1416831238),(162,6,1416831328),(164,6,1416832528)]

def c8_4_start0 : List (ℕ × ℕ × ℕ) :=
  [(15,0,1985229328),(23,0,1985167888),(27,0,1985160208),(29,0,1985159488),(30,0,1985159428),(39,0,1983201808),(43,0,1983194128),(45,0,1983193408),(46,0,1983193348),(51,0,1983009808),(53,0,1983009088),(54,0,1983009028),(57,0,1982993728),(58,0,1982993668),(60,0,1982992468),(71,0,1936015888),(75,0,1936008208),(77,0,1936007488),(78,0,1936007428),(83,0,1935823888),(85,0,1935823168),(86,0,1935823108),(89,0,1935807808),(90,0,1935807748),(92,0,1935806548),(99,0,1931891728),(101,0,1931891008),(102,0,1931890948),(105,0,1931875648),(106,0,1931875588),(108,0,1931874388),(113,0,1931568448),(114,0,1931568388),(116,0,1931567188),(120,0,1931544148),(135,0,929382928),(139,0,929375248),(141,0,929374528),(142,0,929374468),(147,0,929190928),(149,0,929190208),(150,0,929190148),(153,0,929174848),(154,0,929174788),(156,0,929173588),(163,0,925258768),(165,0,925258048),(166,0,925257988),(169,0,925242688),(170,0,925242628),(172,0,925241428),(177,0,924935488),(178,0,924935428),(180,0,924934228),(184,0,924911188),(195,0,846615568),(197,0,846614848),(198,0,846614788),(201,0,846599488),(202,0,846599428),(204,0,846598228),(209,0,846292288),(210,0,846292228),(212,0,846291028),(216,0,846267988),(225,0,840394048),(226,0,840393988),(228,0,840392788),(232,0,840369748),(240,0,839939668)]

def c8_4_pre : List E19Cert.Row :=
  [⟨[15],0,c8_4_pre0e0⟩,⟨[39,56],0,c8_4_pre1e0⟩,⟨[15,112],0,c8_4_pre2e0⟩,⟨[71,120],0,c8_4_pre3e0⟩,⟨[15,240],0,[]⟩]

def c8_4_start : List (ℕ × ℕ × ℕ) :=
  c8_4_start0

def c8_4_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[75,140,240],0x3222346476154067,[]⟩ tl) ⟨[147,28,224],0x4320145310543226651,[]⟩ (E19B.Tree.node tl ⟨[71,152,224],0x3454536152521734706,[]⟩ tl)) ⟨[43,76,112],0x413256213203514650,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[135,152,224],0x4572326147315430076,[]⟩ tl) ⟨[23,152,224],0x1242134512453736050,[]⟩ (E19B.Tree.node tl ⟨[83,156,224],0x2110027640532567,[]⟩ tl)))

set_option maxHeartbeats 8000000 in
theorem chk_c8_4_pre : c8_4_pre.all (E19C.preQ 8 4 2 [1,1] c8_4_pre c8_4_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c8_4_start : E19C.startP 8 4 c8_4_pre c8_4_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c8_4_T : c8_4_T.all (E19C.rowT 8) = true := by
  decide +kernel

def c8_5_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(97,1,1967333638),(98,1,1967333728),(100,1,1967334928),(104,1,1967350288),(112,1,1967534608),(161,1,1464017158),(162,1,1464017248),(164,1,1464018448),(168,1,1464033808),(176,1,1464218128),(193,1,1416831238),(194,1,1416831328),(196,1,1416832528),(200,1,1416847888),(208,1,1417032208),(224,2,1985229328),(225,3,1698898183),(226,3,1698898288),(228,3,1698899728),(232,3,1698918928),(240,3,1699164688)]

def c8_5_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(145,0,1412899078),(146,0,1412899168),(148,0,1412900368),(152,0,1412915728),(161,0,1416831238),(162,0,1416831328),(164,0,1416832528),(168,0,1416847888)]

def c8_5_start0 : List (ℕ × ℕ × ℕ) :=
  [(31,0,1985229328),(47,0,1984246288),(55,0,1984123408),(59,0,1984111888),(61,0,1984110928),(62,0,1984110853),(79,0,1952789008),(87,0,1952666128),(91,0,1952654608),(93,0,1952653648),(94,0,1952653573),(103,0,1949717008),(107,0,1949705488),(109,0,1949704528),(110,0,1949704453),(115,0,1949459728),(117,0,1949458768),(118,0,1949458693),(121,0,1949439568),(122,0,1949439493),(124,0,1949438053),(143,0,1197814288),(151,0,1197691408),(155,0,1197679888),(157,0,1197678928),(158,0,1197678853),(167,0,1194742288),(171,0,1194730768),(173,0,1194729808),(174,0,1194729733),(179,0,1194485008),(181,0,1194484048),(182,0,1194483973),(185,0,1194464848),(186,0,1194464773),(188,0,1194463333),(199,0,1131827728),(203,0,1131816208),(205,0,1131815248),(206,0,1131815173),(211,0,1131570448),(213,0,1131569488),(214,0,1131569413),(217,0,1131550288),(218,0,1131550213),(220,0,1131548773),(227,0,1126655248),(229,0,1126654288),(230,0,1126654213),(233,0,1126635088),(234,0,1126635013),(236,0,1126633573),(241,0,1126266448),(242,0,1126266373),(244,0,1126264933),(248,0,1126238053)]

def c8_5_pre : List E19Cert.Row :=
  [⟨[31],0,c8_5_pre0e0⟩,⟨[79,112],0,c8_5_pre1e0⟩,⟨[31,224],0,[]⟩,⟨[143,240],0,[]⟩]

def c8_5_start : List (ℕ × ℕ × ℕ) :=
  c8_5_start0

def c8_5_T : E19B.Tree :=
  (E19B.Tree.node tl ⟨[87,152,224],0x602223076564571,[]⟩ tl)

set_option maxHeartbeats 8000000 in
theorem chk_c8_5_pre : c8_5_pre.all (E19C.preQ 8 5 2 [1,1] c8_5_pre c8_5_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c8_5_start : E19C.startP 8 5 c8_5_pre c8_5_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c8_5_T : c8_5_T.all (E19C.rowT 8) = true := by
  decide +kernel

def c9_3_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(25,1,36344897796),(26,1,36344897856),(28,1,36344898576),(41,1,36342931716),(42,1,36342931776),(44,1,36342932496),(49,1,36342747396),(50,1,36342747456),(52,1,36342748176),(56,2,36344967696),(73,1,36295745796),(74,1,36295745856),(76,1,36295746576),(81,1,36295561476),(82,1,36295561536),(84,1,36295562256),(88,2,36329239056),(97,1,36291629316),(98,1,36291629376),(100,1,36291630096),(104,2,36327272976),(112,2,36327088656),(137,1,35289112836),(138,1,35289112896),(140,1,35289113616),(145,1,35288928516),(146,1,35288928576),(148,1,35288929296),(152,2,35825922576),(161,1,35284996356),(162,1,35284996416),(164,1,35284997136),(168,2,35823956496),(176,2,35823772176),(193,1,35206353156),(194,1,35206353216),(196,1,35206353936),(200,2,35776770576),(208,2,35776586256),(224,2,35772654096),(265,1,15156453636),(266,1,15156453696),(268,1,15156454416),(273,1,15156269316),(274,1,15156269376),(276,1,15156270096),(280,2,23746327056),(289,1,15152337156),(290,1,15152337216),(292,1,15152337936),(296,2,23744360976),(304,2,23744176656),(321,1,15073693956),(322,1,15073694016),(324,1,15073694736),(328,2,23697175056),(336,2,23696990736),(352,2,23693058576),(385,1,13563744516),(386,1,13563744576),(388,1,13563745296),(392,2,22690542096),(400,2,22690357776),(416,2,22686425616),(448,2,22607782416)]

def c9_3_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(37,0,36342732036),(38,0,36342732096),(41,0,36342747396),(42,0,36342747456),(69,0,36295546116),(70,0,36295546176),(73,0,36295561476),(74,0,36295561536),(97,1,36327072006),(98,1,36327072096),(100,2,36327073296),(104,2,36327088656),(112,3,36327272976),(133,0,35288913156),(134,0,35288913216),(137,0,35288928516),(138,0,35288928576),(161,1,35823755526),(162,1,35823755616),(164,2,35823756816),(168,2,35823772176),(176,3,35823956496),(193,1,35776569606),(194,1,35776569696),(196,2,35776570896),(200,2,35776586256),(208,3,35776770576),(224,4,36344967696),(261,0,15156253956),(262,0,15156254016),(265,0,15156269316),(266,0,15156269376),(289,1,23744160006),(290,1,23744160096),(292,2,23744161296),(296,2,23744176656),(304,3,23744360976),(321,1,23696974086),(322,1,23696974176),(324,2,23696975376),(328,2,23696990736),(336,3,23697175056),(352,4,32318435856),(385,1,22690341126),(386,1,22690341216),(388,2,22690342416),(392,2,22690357776),(400,3,22690542096),(416,4,31815119376),(448,4,31767933456)]

def c9_3_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(73,5,36309197061),(74,5,36309197136),(76,5,36309198096),(81,5,36309442821),(82,5,36309442896),(84,5,36309443856),(97,5,36312391941),(98,5,36312392016),(100,5,36312392976),(137,5,35554222341),(138,5,35554222416),(140,5,35554223376),(145,5,35554468101),(146,5,35554468176),(148,5,35554469136),(161,5,35557417221),(162,5,35557417296),(164,5,35557418256),(193,6,36058636551),(194,6,36058636656),(196,6,36058638096),(200,7,36058657296),(208,7,36058903056),(224,7,36061852176),(265,5,19448094981),(266,5,19448095056),(268,5,19448096016),(273,5,19448340741),(274,5,19448340816),(276,5,19448341776),(289,5,19451289861),(290,5,19451289936),(292,5,19451290896),(321,6,28005572871),(322,6,28005572976),(324,6,28005574416),(328,7,28005593616),(336,7,28005839376),(352,7,28008788496),(385,6,27250598151),(386,6,27250598256),(388,6,27250599696),(392,7,27250618896),(400,7,27250864656),(416,7,27253813776),(448,8,36344967696)]

def c9_3_start0 : List (ℕ × ℕ × ℕ) :=
  [(7,0,36344967696),(11,0,36344963856),(13,0,36344963376),(14,0,36344963331),(19,0,36344840976),(21,0,36344840496),(22,0,36344840451),(25,0,36344828976),(26,0,36344828931),(28,0,36344827971),(35,0,36341891856),(37,0,36341891376),(38,0,36341891331),(41,0,36341879856),(42,0,36341879811),(44,0,36341878851),(49,0,36341634096),(50,0,36341634051),(52,0,36341633091),(56,0,36341613891),(67,0,36278977296),(69,0,36278976816),(70,0,36278976771),(73,0,36278965296),(74,0,36278965251),(76,0,36278964291),(81,0,36278719536),(82,0,36278719491),(84,0,36278718531),(88,0,36278699331),(97,0,36273804336),(98,0,36273804291),(100,0,36273803331),(104,0,36273784131),(112,0,36273415491),(131,0,35020686096),(133,0,35020685616),(134,0,35020685571),(137,0,35020674096),(138,0,35020674051),(140,0,35020673091),(145,0,35020428336),(146,0,35020428291),(148,0,35020427331),(152,0,35020408131),(161,0,35015513136),(162,0,35015513091),(164,0,35015512131),(168,0,35015492931),(176,0,35015124291),(193,0,34921141296),(194,0,34921141251),(196,0,34921140291),(200,0,34921121091),(208,0,34920752451),(224,0,34913871171),(259,0,10861495056),(261,0,10861494576),(262,0,10861494531),(265,0,10861483056),(266,0,10861483011),(268,0,10861482051),(273,0,10861237296),(274,0,10861237251),(276,0,10861236291),(280,0,10861217091),(289,0,10856322096),(290,0,10856322051),(292,0,10856321091),(296,0,10856301891),(304,0,10855933251),(321,0,10761950256),(322,0,10761950211),(324,0,10761949251),(328,0,10761930051),(336,0,10761561411),(352,0,10754680131),(385,0,9000342576),(386,0,9000342531),(388,0,9000341571)]

def c9_3_start1 : List (ℕ × ℕ × ℕ) :=
  [(392,0,9000322371),(400,0,8999953731),(416,0,8993072451),(448,0,8867243331)]

def c9_3_pre : List E19Cert.Row :=
  [⟨[7],0,c9_3_pre0e0⟩,⟨[19,28],0,c9_3_pre1e0⟩,⟨[7,56],0,c9_3_pre2e0⟩]

def c9_3_start : List (ℕ × ℕ × ℕ) :=
  c9_3_start0 ++ c9_3_start1

def c9_3_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[7,152,224],0x867145236423280161034458360577,[]⟩ tl) ⟨[67,76,112],0x642387510182573306512064034768,[]⟩ tl) ⟨[73,14,112],0x36415272764381452143503286870,[]⟩ (E19B.Tree.node tl ⟨[35,76,112],0x786215343148620164338655247708,[]⟩ tl)) ⟨[21,38,56],0x63584175214386831270166354708,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[7,56,448],0x213874468321834712156548265070,[]⟩ tl) ⟨[19,28,224],0x670248353104742510651240662878,[]⟩ tl) ⟨[11,76,112],0x641528733245107164765623054808,[]⟩ (E19B.Tree.node tl ⟨[131,28,224],0x125740363566031712743546125880,[]⟩ tl)))

set_option maxHeartbeats 8000000 in
theorem chk_c9_3_pre : c9_3_pre.all (E19C.preQ 9 3 2 [1,1] c9_3_pre c9_3_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c9_3_start : E19C.startP 9 3 c9_3_pre c9_3_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c9_3_T : c9_3_T.all (E19C.rowT 9) = true := by
  decide +kernel

def c9_4_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(49,1,36343849221),(50,1,36343849296),(52,1,36343850256),(56,1,36343861776),(81,1,36312391941),(82,1,36312392016),(84,1,36312392976),(88,1,36312404496),(97,1,36309442821),(98,1,36309442896),(100,1,36309443856),(104,1,36309455376),(112,2,36344967696),(113,3,36327072006),(114,3,36327072096),(116,3,36327073296),(120,3,36327088656),(145,1,35557417221),(146,1,35557417296),(148,1,35557418256),(152,1,35557429776),(161,1,35554468101),(162,1,35554468176),(164,1,35554469136),(168,1,35554480656),(176,2,36093309456),(177,3,35823755526),(178,3,35823755616),(180,3,35823756816),(184,3,35823772176),(193,1,35491553541),(194,1,35491553616),(196,1,35491554576),(200,1,35491566096),(208,2,36061852176),(209,3,35776569606),(210,3,35776569696),(212,3,35776570896),(216,3,35776586256),(224,2,36058903056),(225,3,35772637446),(226,3,35772637536),(228,3,35772638736),(232,3,35772654096),(240,4,36344967696),(273,1,19451289861),(274,1,19451289936),(276,1,19451290896),(280,1,19451302416),(289,1,19448340741),(290,1,19448340816),(292,1,19448341776),(296,1,19448353296),(304,2,28040245776),(305,3,23744160006),(306,3,23744160096),(308,3,23744161296),(312,3,23744176656),(321,1,19385426181),(322,1,19385426256),(324,1,19385427216),(328,1,19385438736),(336,2,28008788496),(337,3,23696974086),(338,3,23696974176),(340,3,23696975376),(344,3,23696990736),(352,2,28005839376),(353,3,23693041926),(354,3,23693042016),(356,3,23693043216),(360,3,23693058576),(368,4,32318435856),(385,1,18127134981),(386,1,18127135056),(388,1,18127136016),(392,1,18127147536),(400,2,27253813776),(401,3,22690341126),(402,3,22690341216)]

def c9_4_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(404,3,22690342416),(408,3,22690357776),(416,2,27250864656),(417,3,22686408966),(418,3,22686409056),(420,3,22686410256),(424,3,22686425616),(432,4,31815119376),(448,2,27187950096),(449,3,22607765766),(450,3,22607765856),(452,3,22607767056),(456,3,22607782416),(464,4,31767933456),(480,4,31764001296)]

def c9_4_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(73,0,36309197061),(74,0,36309197136),(76,0,36309198096),(81,0,36309442821),(82,0,36309442896),(84,0,36309443856),(137,0,35554222341),(138,0,35554222416),(140,0,35554223376),(145,0,35554468101),(146,0,35554468176),(148,0,35554469136),(193,1,36058636551),(194,1,36058636656),(196,1,36058638096),(200,2,36058657296),(201,3,35772330246),(202,3,35772330336),(204,3,35772331536),(208,2,36058903056),(209,3,35772637446),(210,3,35772637536),(212,3,35772638736),(224,4,36061852176),(265,0,19448094981),(266,0,19448095056),(268,0,19448096016),(273,0,19448340741),(274,0,19448340816),(276,0,19448341776),(321,1,28005572871),(322,1,28005572976),(324,1,28005574416),(328,2,28005593616),(329,3,23692734726),(330,3,23692734816),(332,3,23692736016),(336,2,28005839376),(337,3,23693041926),(338,3,23693042016),(340,3,23693043216),(352,4,28008788496),(385,1,27250598151),(386,1,27250598256),(388,1,27250599696),(392,2,27250618896),(393,3,22686101766),(394,3,22686101856),(396,3,22686103056),(400,2,27250864656),(401,3,22686408966),(402,3,22686409056),(404,3,22686410256),(416,4,27253813776),(448,5,36344967696),(449,6,31763669256),(450,6,31763669376),(452,6,31763671056),(456,7,31763694096),(464,7,31764001296),(480,8,31767933456)]

def c9_4_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(145,9,35772637446),(146,9,35772637536),(148,9,35772638736),(152,9,35772654096),(161,9,35776569606),(162,9,35776569696),(164,9,35776570896),(168,9,35776586256),(193,9,35823755526),(194,9,35823755616),(196,9,35823756816),(200,9,35823772176),(273,9,23693041926),(274,9,23693042016),(276,9,23693043216),(280,9,23693058576),(289,9,23696974086),(290,9,23696974176),(292,9,23696975376),(296,9,23696990736),(321,9,23744160006),(322,9,23744160096),(324,9,23744161296),(328,9,23744176656),(385,10,31763669256),(386,10,31763669376),(388,10,31763671056),(392,10,31763694096),(400,11,31764001296),(401,12,27182768391),(402,12,27182768496),(404,12,27182769936),(408,12,27182789136),(416,11,31767933456),(417,12,27187683591),(418,12,27187683696),(420,12,27187685136),(424,12,27187704336),(448,11,31815119376),(449,12,27250598151),(450,12,27250598256),(452,12,27250599696),(456,12,27250618896)]

def c9_4_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(137,13,35772330246),(138,13,35772330336),(140,13,35772331536),(145,13,35772637446),(146,13,35772637536),(148,13,35772638736),(161,13,35776569606),(162,13,35776569696),(164,13,35776570896),(265,13,23692734726),(266,13,23692734816),(268,13,23692736016),(273,13,23693041926),(274,13,23693042016),(276,13,23693043216),(289,13,23696974086),(290,13,23696974176),(292,13,23696975376),(385,14,31763669256),(386,14,31763669376),(388,14,31763671056),(392,15,31763694096),(393,16,27182399751),(394,16,27182399856),(396,16,27182401296),(400,15,31764001296),(401,16,27182768391),(402,16,27182768496),(404,16,27182769936),(416,15,31767933456),(417,16,27187683591),(418,16,27187683696),(420,16,27187685136),(448,17,31815119376)]

def c9_4_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(273,18,27182768391),(274,18,27182768496),(276,18,27182769936),(280,18,27182789136),(289,18,27187683591),(290,18,27187683696),(292,18,27187685136),(296,18,27187704336),(321,18,27250598151),(322,18,27250598256),(324,18,27250599696),(328,18,27250618896),(385,18,28005572871),(386,18,28005572976),(388,18,28005574416),(392,18,28005593616)]

def c9_4_start0 : List (ℕ × ℕ × ℕ) :=
  [(15,0,36344967696),(23,0,36344906256),(27,0,36344898576),(29,0,36344897856),(30,0,36344897796),(39,0,36342940176),(43,0,36342932496),(45,0,36342931776),(46,0,36342931716),(51,0,36342748176),(53,0,36342747456),(54,0,36342747396),(57,0,36342732096),(58,0,36342732036),(60,0,36342730836),(71,0,36295754256),(75,0,36295746576),(77,0,36295745856),(78,0,36295745796),(83,0,36295562256),(85,0,36295561536),(86,0,36295561476),(89,0,36295546176),(90,0,36295546116),(92,0,36295544916),(99,0,36291630096),(101,0,36291629376),(102,0,36291629316),(105,0,36291614016),(106,0,36291613956),(108,0,36291612756),(113,0,36291306816),(114,0,36291306756),(116,0,36291305556),(120,0,36291282516),(135,0,35289121296),(139,0,35289113616),(141,0,35289112896),(142,0,35289112836),(147,0,35288929296),(149,0,35288928576),(150,0,35288928516),(153,0,35288913216),(154,0,35288913156),(156,0,35288911956),(163,0,35284997136),(165,0,35284996416),(166,0,35284996356),(169,0,35284981056),(170,0,35284980996),(172,0,35284979796),(177,0,35284673856),(178,0,35284673796),(180,0,35284672596),(184,0,35284649556),(195,0,35206353936),(197,0,35206353216),(198,0,35206353156),(201,0,35206337856),(202,0,35206337796),(204,0,35206336596),(209,0,35206030656),(210,0,35206030596),(212,0,35206029396),(216,0,35206006356),(225,0,35200132416),(226,0,35200132356),(228,0,35200131156),(232,0,35200108116),(240,0,35199678036),(263,0,15156462096),(267,0,15156454416),(269,0,15156453696),(270,0,15156453636),(275,0,15156270096),(277,0,15156269376),(278,0,15156269316),(281,0,15156254016),(282,0,15156253956),(284,0,15156252756)]

def c9_4_start1 : List (ℕ × ℕ × ℕ) :=
  [(291,0,15152337936),(293,0,15152337216),(294,0,15152337156),(297,0,15152321856),(298,0,15152321796),(300,0,15152320596),(305,0,15152014656),(306,0,15152014596),(308,0,15152013396),(312,0,15151990356),(323,0,15073694736),(325,0,15073694016),(326,0,15073693956),(329,0,15073678656),(330,0,15073678596),(332,0,15073677396),(337,0,15073371456),(338,0,15073371396),(340,0,15073370196),(344,0,15073347156),(353,0,15067473216),(354,0,15067473156),(356,0,15067471956),(360,0,15067448916),(368,0,15067018836),(387,0,13563745296),(389,0,13563744576),(390,0,13563744516),(393,0,13563729216),(394,0,13563729156),(396,0,13563727956),(401,0,13563422016),(402,0,13563421956),(404,0,13563420756),(408,0,13563397716),(417,0,13557523776),(418,0,13557523716),(420,0,13557522516),(424,0,13557499476),(432,0,13557069396),(449,0,13447423296),(450,0,13447423236),(452,0,13447422036),(456,0,13447398996),(464,0,13446968916),(480,0,13439104596)]

def c9_4_pre : List E19Cert.Row :=
  [⟨[15],0,c9_4_pre0e0 ++ c9_4_pre0e1⟩,⟨[39,56],0,c9_4_pre1e0⟩,⟨[15,112],0,c9_4_pre2e0⟩,⟨[71,120],0,c9_4_pre3e0⟩,⟨[15,240],0,c9_4_pre4e0⟩]

def c9_4_start : List (ℕ × ℕ × ℕ) :=
  c9_4_start0 ++ c9_4_start1

def c9_4_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[39,312,448],0x453637240145036185861807,[]⟩ tl) ⟨[23,280,480],0x251368140246843105540787,[]⟩ tl) ⟨[75,140,240],0x876534106511854634726078,[]⟩ (E19B.Tree.node tl ⟨[15,304,448],0x504646215771456262188725833,[]⟩ tl)) ⟨[147,28,224],0x782654303251307478134271608,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[263,312,448],0x745621187243854532108067,[]⟩ tl) ⟨[71,152,224],0x350824611541064523305816877,[]⟩ tl) ⟨[39,56,448],0x42831273104837052285540667,[]⟩ (E19B.Tree.node tl ⟨[83,156,224],0x834615270520102735431678,[]⟩ tl))) ⟨[43,76,112],0x316247054561072233581054768,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[147,284,480],0x366431687453682450071,[]⟩ tl) ⟨[263,280,480],0x138658253638412604140057,[]⟩ tl) ⟨[135,152,224],0x24635817185357208142420687,[]⟩ (E19B.Tree.node tl ⟨[135,280,480],0x561320425326304146815877,[]⟩ tl)) ⟨[23,152,224],0x703215486234713665412864807,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[135,312,448],0x514431142386825260608077,[]⟩ tl) ⟨[263,56,448],0x548763582271458863315624007,[]⟩ tl) ⟨[275,28,480],0x342034117234425735817860,[]⟩ (E19B.Tree.node tl ⟨[291,60,448],0x245815423756842843776001,[]⟩ tl))))

set_option maxHeartbeats 8000000 in
theorem chk_c9_4_pre : c9_4_pre.all (E19C.preQ 9 4 2 [1,1] c9_4_pre c9_4_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c9_4_start : E19C.startP 9 4 c9_4_pre c9_4_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c9_4_T : c9_4_T.all (E19C.rowT 9) = true := by
  decide +kernel

def c9_5_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(97,1,36327072006),(98,1,36327072096),(100,1,36327073296),(104,1,36327088656),(112,1,36327272976),(161,1,35823755526),(162,1,35823755616),(164,1,35823756816),(168,1,35823772176),(176,1,35823956496),(193,1,35776569606),(194,1,35776569696),(196,1,35776570896),(200,1,35776586256),(208,1,35776770576),(224,2,36344967696),(225,3,36058636551),(226,3,36058636656),(228,3,36058638096),(232,3,36058657296),(240,3,36058903056),(289,1,23744160006),(290,1,23744160096),(292,1,23744161296),(296,1,23744176656),(304,1,23744360976),(321,1,23696974086),(322,1,23696974176),(324,1,23696975376),(328,1,23696990736),(336,1,23697175056),(352,2,32318435856),(353,3,28005572871),(354,3,28005572976),(356,3,28005574416),(360,3,28005593616),(368,3,28005839376),(385,1,22690341126),(386,1,22690341216),(388,1,22690342416),(392,1,22690357776),(400,1,22690542096),(416,2,31815119376),(417,3,27250598151),(418,3,27250598256),(420,3,27250599696),(424,3,27250618896),(432,3,27250864656),(448,2,31767933456),(449,3,27187683591),(450,3,27187683696),(452,3,27187685136),(456,3,27187704336),(464,3,27187950096),(480,4,36344967696),(481,5,31763669256),(482,5,31763669376),(484,5,31763671056),(488,5,31763694096),(496,5,31764001296)]

def c9_5_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(145,0,35772637446),(146,0,35772637536),(148,0,35772638736),(152,0,35772654096),(161,0,35776569606),(162,0,35776569696),(164,0,35776570896),(168,0,35776586256),(273,0,23693041926),(274,0,23693042016),(276,0,23693043216),(280,0,23693058576),(289,0,23696974086),(290,0,23696974176),(292,0,23696975376),(296,0,23696990736),(385,1,31763669256),(386,1,31763669376),(388,1,31763671056),(392,1,31763694096),(400,2,31764001296),(401,3,27182768391),(402,3,27182768496),(404,3,27182769936),(408,3,27182789136),(416,2,31767933456),(417,3,27187683591),(418,3,27187683696),(420,3,27187685136),(424,3,27187704336),(448,4,31815119376)]

def c9_5_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(289,5,27187683591),(290,5,27187683696),(292,5,27187685136),(296,5,27187704336),(304,5,27187950096),(321,5,27250598151),(322,5,27250598256),(324,5,27250599696),(328,5,27250618896),(336,5,27250864656),(385,5,28005572871),(386,5,28005572976),(388,5,28005574416),(392,5,28005593616),(400,5,28005839376)]

def c9_5_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(273,6,27182768391),(274,6,27182768496),(276,6,27182769936),(280,6,27182789136),(289,6,27187683591),(290,6,27187683696),(292,6,27187685136),(296,6,27187704336),(321,6,27250598151),(322,6,27250598256),(324,6,27250599696),(328,6,27250618896)]

def c9_5_start0 : List (ℕ × ℕ × ℕ) :=
  [(31,0,36344967696),(47,0,36343984656),(55,0,36343861776),(59,0,36343850256),(61,0,36343849296),(62,0,36343849221),(79,0,36312527376),(87,0,36312404496),(91,0,36312392976),(93,0,36312392016),(94,0,36312391941),(103,0,36309455376),(107,0,36309443856),(109,0,36309442896),(110,0,36309442821),(115,0,36309198096),(117,0,36309197136),(118,0,36309197061),(121,0,36309177936),(122,0,36309177861),(124,0,36309176421),(143,0,35557552656),(151,0,35557429776),(155,0,35557418256),(157,0,35557417296),(158,0,35557417221),(167,0,35554480656),(171,0,35554469136),(173,0,35554468176),(174,0,35554468101),(179,0,35554223376),(181,0,35554222416),(182,0,35554222341),(185,0,35554203216),(186,0,35554203141),(188,0,35554201701),(199,0,35491566096),(203,0,35491554576),(205,0,35491553616),(206,0,35491553541),(211,0,35491308816),(213,0,35491307856),(214,0,35491307781),(217,0,35491288656),(218,0,35491288581),(220,0,35491287141),(227,0,35486393616),(229,0,35486392656),(230,0,35486392581),(233,0,35486373456),(234,0,35486373381),(236,0,35486371941),(241,0,35486004816),(242,0,35486004741),(244,0,35486003301),(248,0,35485976421),(271,0,19451425296),(279,0,19451302416),(283,0,19451290896),(285,0,19451289936),(286,0,19451289861),(295,0,19448353296),(299,0,19448341776),(301,0,19448340816),(302,0,19448340741),(307,0,19448096016),(309,0,19448095056),(310,0,19448094981),(313,0,19448075856),(314,0,19448075781),(316,0,19448074341),(327,0,19385438736),(331,0,19385427216),(333,0,19385426256),(334,0,19385426181),(339,0,19385181456),(341,0,19385180496),(342,0,19385180421),(345,0,19385161296),(346,0,19385161221)]

def c9_5_start1 : List (ℕ × ℕ × ℕ) :=
  [(348,0,19385159781),(355,0,19380266256),(357,0,19380265296),(358,0,19380265221),(361,0,19380246096),(362,0,19380246021),(364,0,19380244581),(369,0,19379877456),(370,0,19379877381),(372,0,19379875941),(376,0,19379849061),(391,0,18127147536),(395,0,18127136016),(397,0,18127135056),(398,0,18127134981),(403,0,18126890256),(405,0,18126889296),(406,0,18126889221),(409,0,18126870096),(410,0,18126870021),(412,0,18126868581),(419,0,18121975056),(421,0,18121974096),(422,0,18121974021),(425,0,18121954896),(426,0,18121954821),(428,0,18121953381),(433,0,18121586256),(434,0,18121586181),(436,0,18121584741),(440,0,18121557861),(451,0,18027603216),(453,0,18027602256),(454,0,18027602181),(457,0,18027583056),(458,0,18027582981),(460,0,18027581541),(465,0,18027214416),(466,0,18027214341),(468,0,18027212901),(472,0,18027186021),(481,0,18020333136),(482,0,18020333061),(484,0,18020331621),(488,0,18020304741),(496,0,18019813221)]

def c9_5_pre : List E19Cert.Row :=
  [⟨[31],0,c9_5_pre0e0⟩,⟨[79,112],0,c9_5_pre1e0⟩,⟨[31,224],0,c9_5_pre2e0⟩,⟨[143,240],0,c9_5_pre3e0⟩,⟨[31,480],0,[]⟩,⟨[271,496],0,[]⟩]

def c9_5_start : List (ℕ × ℕ × ℕ) :=
  c9_5_start0 ++ c9_5_start1

def c9_5_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[151,280,480],0x21324132530142834650,[]⟩ tl) ⟨[295,56,448],0x84512863651482324635007,[]⟩ (E19B.Tree.node tl ⟨[143,304,448],0x58176551764212388724300,[]⟩ tl)) ⟨[87,152,224],0x72185360438357203846607,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[271,304,448],0x26187410746836478731352,[]⟩ tl) ⟨[47,304,448],0x18764570281624578741303,[]⟩ (E19B.Tree.node tl ⟨[167,312,448],0x32080123684051842567,[]⟩ tl)))

set_option maxHeartbeats 8000000 in
theorem chk_c9_5_pre : c9_5_pre.all (E19C.preQ 9 5 2 [1,1] c9_5_pre c9_5_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c9_5_start : E19C.startP 9 5 c9_5_pre c9_5_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c9_5_T : c9_5_T.all (E19C.rowT 9) = true := by
  decide +kernel

def c10_4_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(49,1,654819139845),(50,1,654819139920),(52,1,654819140880),(56,1,654819152400),(81,1,654787682565),(82,1,654787682640),(84,1,654787683600),(88,1,654787695120),(97,1,654784733445),(98,1,654784733520),(100,1,654784734480),(104,1,654784746000),(112,2,654820258320),(113,3,654802362630),(114,3,654802362720),(116,3,654802363920),(120,3,654802379280),(145,1,654032707845),(146,1,654032707920),(148,1,654032708880),(152,1,654032720400),(161,1,654029758725),(162,1,654029758800),(164,1,654029759760),(168,1,654029771280),(176,2,654568600080),(177,3,654299046150),(178,3,654299046240),(180,3,654299047440),(184,3,654299062800),(193,1,653966844165),(194,1,653966844240),(196,1,653966845200),(200,1,653966856720),(208,2,654537142800),(209,3,654251860230),(210,3,654251860320),(212,3,654251861520),(216,3,654251876880),(224,2,654534193680),(225,3,654247928070),(226,3,654247928160),(228,3,654247929360),(232,3,654247944720),(240,4,654820258320),(273,1,637926580485),(274,1,637926580560),(276,1,637926581520),(280,1,637926593040),(289,1,637923631365),(290,1,637923631440),(292,1,637923632400),(296,1,637923643920),(304,2,646515536400),(305,3,642219450630),(306,3,642219450720),(308,3,642219451920),(312,3,642219467280),(321,1,637860716805),(322,1,637860716880),(324,1,637860717840),(328,1,637860729360),(336,2,646484079120),(337,3,642172264710),(338,3,642172264800),(340,3,642172266000),(344,3,642172281360),(352,2,646481130000),(353,3,642168332550),(354,3,642168332640),(356,3,642168333840),(360,3,642168349200),(368,4,650793726480),(385,1,636602425605),(386,1,636602425680),(388,1,636602426640),(392,1,636602438160),(400,2,645729104400),(401,3,641165631750),(402,3,641165631840)]

def c10_4_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(404,3,641165633040),(408,3,641165648400),(416,2,645726155280),(417,3,641161699590),(418,3,641161699680),(420,3,641161700880),(424,3,641161716240),(432,4,650290410000),(448,2,645663240720),(449,3,641083056390),(450,3,641083056480),(452,3,641083057680),(456,3,641083073040),(464,4,650243224080),(480,4,650239291920),(529,1,315804033285),(530,1,315804033360),(532,1,315804034320),(536,1,315804045840),(545,1,315801084165),(546,1,315801084240),(548,1,315801085200),(552,1,315801096720),(560,2,453242008080),(561,3,384521412870),(562,3,384521412960),(564,3,384521414160),(568,3,384521429520),(577,1,315738169605),(578,1,315738169680),(580,1,315738170640),(584,1,315738182160),(592,2,453210550800),(593,3,384474226950),(594,3,384474227040),(596,3,384474228240),(600,3,384474243600),(608,2,453207601680),(609,3,384470294790),(610,3,384470294880),(612,3,384470296080),(616,3,384470311440),(624,4,521944707600),(641,1,314479878405),(642,1,314479878480),(644,1,314479879440),(648,1,314479890960),(656,2,452455576080),(657,3,383467593990),(658,3,383467594080),(660,3,383467595280),(664,3,383467610640),(672,2,452452626960),(673,3,383463661830),(674,3,383463661920),(676,3,383463663120),(680,3,383463678480),(688,4,521441391120),(704,2,452389712400),(705,3,383385018630),(706,3,383385018720),(708,3,383385019920),(712,3,383385035280),(720,4,521394205200),(736,4,521390273040),(769,1,290320687365),(770,1,290320687440),(772,1,290320688400),(776,1,290320699920),(784,2,436349448720),(785,3,363334934790),(786,3,363334934880),(788,3,363334936080),(792,3,363334951440),(800,2,436346499600),(801,3,363331002630),(802,3,363331002720),(804,3,363331003920),(808,3,363331019280),(816,4,509361795600)]

def c10_4_pre0e2 : List (ℕ × ℕ × ℕ) :=
  [(832,2,436283585040),(833,3,363252359430),(834,3,363252359520),(836,3,363252360720),(840,3,363252376080),(848,4,509314609680),(864,4,509310677520),(896,2,435025293840),(897,3,361742409990),(898,3,361742410080),(900,3,361742411280),(904,3,361742426640),(912,4,508307976720),(928,4,508304044560),(960,4,508225401360)]

def c10_4_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(73,0,654784487685),(74,0,654784487760),(76,0,654784488720),(81,0,654784733445),(82,0,654784733520),(84,0,654784734480),(137,0,654029512965),(138,0,654029513040),(140,0,654029514000),(145,0,654029758725),(146,0,654029758800),(148,0,654029759760),(193,1,654533927175),(194,1,654533927280),(196,1,654533928720),(200,2,654533947920),(201,3,654247620870),(202,3,654247620960),(204,3,654247622160),(208,2,654534193680),(209,3,654247928070),(210,3,654247928160),(212,3,654247929360),(224,4,654537142800),(265,0,637923385605),(266,0,637923385680),(268,0,637923386640),(273,0,637923631365),(274,0,637923631440),(276,0,637923632400),(321,1,646480863495),(322,1,646480863600),(324,1,646480865040),(328,2,646480884240),(329,3,642168025350),(330,3,642168025440),(332,3,642168026640),(336,2,646481130000),(337,3,642168332550),(338,3,642168332640),(340,3,642168333840),(352,4,646484079120),(385,1,645725888775),(386,1,645725888880),(388,1,645725890320),(392,2,645725909520),(393,3,641161392390),(394,3,641161392480),(396,3,641161393680),(400,2,645726155280),(401,3,641161699590),(402,3,641161699680),(404,3,641161700880),(416,4,645729104400),(448,5,654820258320),(449,6,650238959880),(450,6,650238960000),(452,6,650238961680),(456,7,650238984720),(464,7,650239291920),(480,8,650243224080),(521,0,315800838405),(522,0,315800838480),(524,0,315800839440),(529,0,315801084165),(530,0,315801084240),(532,0,315801085200),(577,1,453207335175),(578,1,453207335280),(580,1,453207336720),(584,2,453207355920),(585,3,384469987590),(586,3,384469987680),(588,3,384469988880),(592,2,453207601680),(593,3,384470294790),(594,3,384470294880),(596,3,384470296080),(608,4,453210550800),(641,1,452452360455)]

def c10_4_pre1e1 : List (ℕ × ℕ × ℕ) :=
  [(642,1,452452360560),(644,1,452452362000),(648,2,452452381200),(649,3,383463354630),(650,3,383463354720),(652,3,383463355920),(656,2,452452626960),(657,3,383463661830),(658,3,383463661920),(660,3,383463663120),(672,4,452455576080),(704,5,590395748880),(705,6,521389941000),(706,6,521389941120),(708,6,521389942800),(712,7,521389965840),(720,7,521390273040),(736,8,521394205200),(769,1,436346233095),(770,1,436346233200),(772,1,436346234640),(776,2,436346253840),(777,3,363330695430),(778,3,363330695520),(780,3,363330696720),(784,2,436346499600),(785,3,363331002630),(786,3,363331002720),(788,3,363331003920),(800,4,436349448720),(832,5,582342685200),(833,6,509310345480),(834,6,509310345600),(836,6,509310347280),(840,7,509310370320),(848,7,509310677520),(864,8,509314609680),(896,5,581587710480),(897,6,508303712520),(898,6,508303712640),(900,6,508303714320),(904,7,508303737360),(912,7,508304044560),(928,8,508307976720),(960,9,654820258320)]

def c10_4_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(145,10,654247928070),(146,10,654247928160),(148,10,654247929360),(152,10,654247944720),(161,10,654251860230),(162,10,654251860320),(164,10,654251861520),(168,10,654251876880),(193,10,654299046150),(194,10,654299046240),(196,10,654299047440),(200,10,654299062800),(273,10,642168332550),(274,10,642168332640),(276,10,642168333840),(280,10,642168349200),(289,10,642172264710),(290,10,642172264800),(292,10,642172266000),(296,10,642172281360),(321,10,642219450630),(322,10,642219450720),(324,10,642219451920),(328,10,642219467280),(385,11,650238959880),(386,11,650238960000),(388,11,650238961680),(392,11,650238984720),(400,12,650239291920),(401,13,645658059015),(402,13,645658059120),(404,13,645658060560),(408,13,645658079760),(416,12,650243224080),(417,13,645662974215),(418,13,645662974320),(420,13,645662975760),(424,13,645662994960),(448,12,650290410000),(449,13,645725888775),(450,13,645725888880),(452,13,645725890320),(456,13,645725909520),(529,10,384470294790),(530,10,384470294880),(532,10,384470296080),(536,10,384470311440),(545,10,384474226950),(546,10,384474227040),(548,10,384474228240),(552,10,384474243600),(577,10,384521412870),(578,10,384521412960),(580,10,384521414160),(584,10,384521429520),(641,11,521389941000),(642,11,521389941120),(644,11,521389942800),(648,11,521389965840),(656,12,521390273040),(657,13,452384530695),(658,13,452384530800),(660,13,452384532240),(664,13,452384551440),(672,12,521394205200),(673,13,452389445895),(674,13,452389446000),(676,13,452389447440),(680,13,452389466640),(704,12,521441391120),(705,13,452452360455),(706,13,452452360560),(708,13,452452362000),(712,13,452452381200),(769,11,509310345480),(770,11,509310345600),(772,11,509310347280),(776,11,509310370320),(784,12,509310677520),(785,13,436278403335)]

def c10_4_pre2e1 : List (ℕ × ℕ × ℕ) :=
  [(786,13,436278403440),(788,13,436278404880),(792,13,436278424080),(800,12,509314609680),(801,13,436283318535),(802,13,436283318640),(804,13,436283320080),(808,13,436283339280),(832,12,509361795600),(833,13,436346233095),(834,13,436346233200),(836,13,436346234640),(840,13,436346253840),(896,14,654820258320),(897,15,581519483145),(898,15,581519483280),(900,15,581519485200),(904,15,581519512080),(912,16,581519880720),(928,16,581524795920),(960,16,581587710480)]

def c10_4_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(137,17,654247620870),(138,17,654247620960),(140,17,654247622160),(145,17,654247928070),(146,17,654247928160),(148,17,654247929360),(161,17,654251860230),(162,17,654251860320),(164,17,654251861520),(265,17,642168025350),(266,17,642168025440),(268,17,642168026640),(273,17,642168332550),(274,17,642168332640),(276,17,642168333840),(289,17,642172264710),(290,17,642172264800),(292,17,642172266000),(385,18,650238959880),(386,18,650238960000),(388,18,650238961680),(392,19,650238984720),(393,20,645657690375),(394,20,645657690480),(396,20,645657691920),(400,19,650239291920),(401,20,645658059015),(402,20,645658059120),(404,20,645658060560),(416,19,650243224080),(417,20,645662974215),(418,20,645662974320),(420,20,645662975760),(448,21,650290410000),(521,17,384469987590),(522,17,384469987680),(524,17,384469988880),(529,17,384470294790),(530,17,384470294880),(532,17,384470296080),(545,17,384474226950),(546,17,384474227040),(548,17,384474228240),(641,18,521389941000),(642,18,521389941120),(644,18,521389942800),(648,19,521389965840),(649,20,452384162055),(650,20,452384162160),(652,20,452384163600),(656,19,521390273040),(657,20,452384530695),(658,20,452384530800),(660,20,452384532240),(672,19,521394205200),(673,20,452389445895),(674,20,452389446000),(676,20,452389447440),(704,21,521441391120),(769,18,509310345480),(770,18,509310345600),(772,18,509310347280),(776,19,509310370320),(777,20,436278034695),(778,20,436278034800),(780,20,436278036240),(784,19,509310677520),(785,20,436278403335),(786,20,436278403440),(788,20,436278404880),(800,19,509314609680),(801,20,436283318535),(802,20,436283318640),(804,20,436283320080),(832,21,509361795600),(896,22,654820258320),(897,23,581519483145),(898,23,581519483280),(900,23,581519485200),(904,24,581519512080)]

def c10_4_pre3e1 : List (ℕ × ℕ × ℕ) :=
  [(912,24,581519880720),(928,24,581524795920),(960,25,581587710480)]

def c10_4_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(273,26,645658059015),(274,26,645658059120),(276,26,645658060560),(280,26,645658079760),(289,26,645662974215),(290,26,645662974320),(292,26,645662975760),(296,26,645662994960),(321,26,645725888775),(322,26,645725888880),(324,26,645725890320),(328,26,645725909520),(385,26,646480863495),(386,26,646480863600),(388,26,646480865040),(392,26,646480884240),(529,26,452384530695),(530,26,452384530800),(532,26,452384532240),(536,26,452384551440),(545,26,452389445895),(546,26,452389446000),(548,26,452389447440),(552,26,452389466640),(577,26,452452360455),(578,26,452452360560),(580,26,452452362000),(584,26,452452381200),(641,26,453207335175),(642,26,453207335280),(644,26,453207336720),(648,26,453207355920),(769,27,581519483145),(770,27,581519483280),(772,27,581519485200),(776,27,581519512080),(784,28,581519880720),(785,29,508219171080),(786,29,508219171200),(788,29,508219172880),(792,29,508219195920),(800,28,581524795920),(801,29,508225069320),(802,29,508225069440),(804,29,508225071120),(808,29,508225094160),(832,28,581587710480),(833,29,508303712520),(834,29,508303712640),(836,29,508303714320),(840,29,508303737360),(896,28,582342685200),(897,29,509310345480),(898,29,509310345600),(900,29,509310347280),(904,29,509310370320)]

def c10_4_start0 : List (ℕ × ℕ × ℕ) :=
  [(15,0,654820258320),(23,0,654820196880),(27,0,654820189200),(29,0,654820188480),(30,0,654820188420),(39,0,654818230800),(43,0,654818223120),(45,0,654818222400),(46,0,654818222340),(51,0,654818038800),(53,0,654818038080),(54,0,654818038020),(57,0,654818022720),(58,0,654818022660),(60,0,654818021460),(71,0,654771044880),(75,0,654771037200),(77,0,654771036480),(78,0,654771036420),(83,0,654770852880),(85,0,654770852160),(86,0,654770852100),(89,0,654770836800),(90,0,654770836740),(92,0,654770835540),(99,0,654766920720),(101,0,654766920000),(102,0,654766919940),(105,0,654766904640),(106,0,654766904580),(108,0,654766903380),(113,0,654766597440),(114,0,654766597380),(116,0,654766596180),(120,0,654766573140),(135,0,653764411920),(139,0,653764404240),(141,0,653764403520),(142,0,653764403460),(147,0,653764219920),(149,0,653764219200),(150,0,653764219140),(153,0,653764203840),(154,0,653764203780),(156,0,653764202580),(163,0,653760287760),(165,0,653760287040),(166,0,653760286980),(169,0,653760271680),(170,0,653760271620),(172,0,653760270420),(177,0,653759964480),(178,0,653759964420),(180,0,653759963220),(184,0,653759940180),(195,0,653681644560),(197,0,653681643840),(198,0,653681643780),(201,0,653681628480),(202,0,653681628420),(204,0,653681627220),(209,0,653681321280),(210,0,653681321220),(212,0,653681320020),(216,0,653681296980),(225,0,653675423040),(226,0,653675422980),(228,0,653675421780),(232,0,653675398740),(240,0,653674968660),(263,0,633631752720),(267,0,633631745040),(269,0,633631744320),(270,0,633631744260),(275,0,633631560720),(277,0,633631560000),(278,0,633631559940),(281,0,633631544640),(282,0,633631544580),(284,0,633631543380)]

def c10_4_start1 : List (ℕ × ℕ × ℕ) :=
  [(291,0,633627628560),(293,0,633627627840),(294,0,633627627780),(297,0,633627612480),(298,0,633627612420),(300,0,633627611220),(305,0,633627305280),(306,0,633627305220),(308,0,633627304020),(312,0,633627280980),(323,0,633548985360),(325,0,633548984640),(326,0,633548984580),(329,0,633548969280),(330,0,633548969220),(332,0,633548968020),(337,0,633548662080),(338,0,633548662020),(340,0,633548660820),(344,0,633548637780),(353,0,633542763840),(354,0,633542763780),(356,0,633542762580),(360,0,633542739540),(368,0,633542309460),(387,0,632039035920),(389,0,632039035200),(390,0,632039035140),(393,0,632039019840),(394,0,632039019780),(396,0,632039018580),(401,0,632038712640),(402,0,632038712580),(404,0,632038711380),(408,0,632038688340),(417,0,632032814400),(418,0,632032814340),(420,0,632032813140),(424,0,632032790100),(432,0,632032360020),(449,0,631922713920),(450,0,631922713860),(452,0,631922712660),(456,0,631922689620),(464,0,631922259540),(480,0,631914395220),(519,0,247084696080),(523,0,247084688400),(525,0,247084687680),(526,0,247084687620),(531,0,247084504080),(533,0,247084503360),(534,0,247084503300),(537,0,247084488000),(538,0,247084487940),(540,0,247084486740),(547,0,247080571920),(549,0,247080571200),(550,0,247080571140),(553,0,247080555840),(554,0,247080555780),(556,0,247080554580),(561,0,247080248640),(562,0,247080248580),(564,0,247080247380),(568,0,247080224340),(579,0,247001928720),(581,0,247001928000),(582,0,247001927940),(585,0,247001912640),(586,0,247001912580),(588,0,247001911380),(593,0,247001605440),(594,0,247001605380),(596,0,247001604180),(600,0,247001581140),(609,0,246995707200),(610,0,246995707140),(612,0,246995705940),(616,0,246995682900)]

def c10_4_start2 : List (ℕ × ℕ × ℕ) :=
  [(624,0,246995252820),(643,0,245491979280),(645,0,245491978560),(646,0,245491978500),(649,0,245491963200),(650,0,245491963140),(652,0,245491961940),(657,0,245491656000),(658,0,245491655940),(660,0,245491654740),(664,0,245491631700),(673,0,245485757760),(674,0,245485757700),(676,0,245485756500),(680,0,245485733460),(688,0,245485303380),(705,0,245375657280),(706,0,245375657220),(708,0,245375656020),(712,0,245375632980),(720,0,245375202900),(736,0,245367338580),(771,0,217306256400),(773,0,217306255680),(774,0,217306255620),(777,0,217306240320),(778,0,217306240260),(780,0,217306239060),(785,0,217305933120),(786,0,217305933060),(788,0,217305931860),(792,0,217305908820),(801,0,217300034880),(802,0,217300034820),(804,0,217300033620),(808,0,217300010580),(816,0,217299580500),(833,0,217189934400),(834,0,217189934340),(836,0,217189933140),(840,0,217189910100),(848,0,217189480020),(864,0,217181615700),(897,0,215176668480),(898,0,215176668420),(900,0,215176667220),(904,0,215176644180),(912,0,215176214100),(928,0,215168349780),(960,0,215026792020)]

def c10_4_pre : List E19Cert.Row :=
  [⟨[15],0,c10_4_pre0e0 ++ c10_4_pre0e1 ++ c10_4_pre0e2⟩,⟨[39,56],0,c10_4_pre1e0 ++ c10_4_pre1e1⟩,⟨[15,112],0,c10_4_pre2e0 ++ c10_4_pre2e1⟩,⟨[71,120],0,c10_4_pre3e0 ++ c10_4_pre3e1⟩,⟨[15,240],0,c10_4_pre4e0⟩]

def c10_4_start : List (ℕ × ℕ × ℕ) :=
  c10_4_start0 ++ c10_4_start1 ++ c10_4_start2

def c10_4_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[519,56,960],0x709531907163249492075396524460881,[]⟩ tl) ⟨[23,280,480],0x253967410731149235619401572305898,[]⟩ (E19B.Tree.node tl ⟨[547,60,960],0x758207658842507520746356420991,[]⟩ tl)) ⟨[75,140,240],0x617953408982475102461785617332089,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[39,312,448],0x98673241354734528501793462975680,[]⟩ tl) ⟨[263,56,448],0x634152790371769412236579965124357088,[]⟩ (E19B.Tree.node tl ⟨[519,120,896],0x592782913742718430967516645259608,[]⟩ tl))) ⟨[147,28,224],0x51264378621734591240563350842617780,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[83,156,224],0x584963201682491371353816507284709,[]⟩ tl) ⟨[39,56,960],0x123645049761265307490172850216879,[]⟩ (E19B.Tree.node tl ⟨[519,568,960],0x362945284597573269671452718190,[]⟩ tl)) ⟨[39,56,448],0x697582413354927021736169204341560878,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[263,312,448],0x127658490734615826534953749371908,[]⟩ tl) ⟨[135,280,480],0x846950372543931873937624207915068,[]⟩ (E19B.Tree.node tl ⟨[263,568,960],0x749354729635267514960401123088,[]⟩ tl)))) ⟨[43,76,112],0x397502648526741801027864357641352809,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[15,560,960],0x891613924032516889052474521875703,[]⟩ tl) ⟨[263,280,480],0x682540197329545834681263609435078,[]⟩ (E19B.Tree.node tl ⟨[39,568,960],0x34042975531720619407569653878,[]⟩ tl)) ⟨[135,152,224],0x846372510041653970193280426253674798,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[147,284,480],0x563742180641467251359420675089,[]⟩ tl) ⟨[15,304,448],0x123905684894634915786172904727891053,[]⟩ (E19B.Tree.node tl ⟨[15,624,896],0x105470124354728910920665980869637,[]⟩ tl))) ⟨[23,152,224],0x648273590578914237125236135604976908,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[291,60,448],0x93861275261635810598624814257709,[]⟩ tl) ⟨[71,152,224],0x742968051968532106353541567129902078,[]⟩ (E19B.Tree.node tl ⟨[135,312,448],0x903674215107415129074930596723688,[]⟩ tl)) ⟨[275,28,480],0x897436251757138569412126733007089,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[71,120,896],0x726504953491271457260956371612808,[]⟩ tl) ⟨[15,112,896],0x364927525961436984532785117285317000,[]⟩ tl))))

set_option maxHeartbeats 8000000 in
theorem chk_c10_4_pre : c10_4_pre.all (E19C.preQ 10 4 2 [1,1] c10_4_pre c10_4_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c10_4_start : E19C.startP 10 4 c10_4_pre c10_4_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c10_4_T : c10_4_T.all (E19C.rowT 10) = true := by
  decide +kernel

def c10_5_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(97,1,654802362630),(98,1,654802362720),(100,1,654802363920),(104,1,654802379280),(112,1,654802563600),(161,1,654299046150),(162,1,654299046240),(164,1,654299047440),(168,1,654299062800),(176,1,654299247120),(193,1,654251860230),(194,1,654251860320),(196,1,654251861520),(200,1,654251876880),(208,1,654252061200),(224,2,654820258320),(225,3,654533927175),(226,3,654533927280),(228,3,654533928720),(232,3,654533947920),(240,3,654534193680),(289,1,642219450630),(290,1,642219450720),(292,1,642219451920),(296,1,642219467280),(304,1,642219651600),(321,1,642172264710),(322,1,642172264800),(324,1,642172266000),(328,1,642172281360),(336,1,642172465680),(352,2,650793726480),(353,3,646480863495),(354,3,646480863600),(356,3,646480865040),(360,3,646480884240),(368,3,646481130000),(385,1,641165631750),(386,1,641165631840),(388,1,641165633040),(392,1,641165648400),(400,1,641165832720),(416,2,650290410000),(417,3,645725888775),(418,3,645725888880),(420,3,645725890320),(424,3,645725909520),(432,3,645726155280),(448,2,650243224080),(449,3,645662974215),(450,3,645662974320),(452,3,645662975760),(456,3,645662994960),(464,3,645663240720),(480,4,654820258320),(481,5,650238959880),(482,5,650238960000),(484,5,650238961680),(488,5,650238984720),(496,5,650239291920),(545,1,384521412870),(546,1,384521412960),(548,1,384521414160),(552,1,384521429520),(560,1,384521613840),(577,1,384474226950),(578,1,384474227040),(580,1,384474228240),(584,1,384474243600),(592,1,384474427920),(608,2,521944707600),(609,3,453207335175),(610,3,453207335280),(612,3,453207336720),(616,3,453207355920),(624,3,453207601680),(641,1,383467593990),(642,1,383467594080),(644,1,383467595280),(648,1,383467610640)]

def c10_5_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(656,1,383467794960),(672,2,521441391120),(673,3,452452360455),(674,3,452452360560),(676,3,452452362000),(680,3,452452381200),(688,3,452452626960),(704,2,521394205200),(705,3,452389445895),(706,3,452389446000),(708,3,452389447440),(712,3,452389466640),(720,3,452389712400),(736,4,590395748880),(737,5,521389941000),(738,5,521389941120),(740,5,521389942800),(744,5,521389965840),(752,5,521390273040),(769,1,363334934790),(770,1,363334934880),(772,1,363334936080),(776,1,363334951440),(784,1,363335135760),(800,2,509361795600),(801,3,436346233095),(802,3,436346233200),(804,3,436346234640),(808,3,436346253840),(816,3,436346499600),(832,2,509314609680),(833,3,436283318535),(834,3,436283318640),(836,3,436283320080),(840,3,436283339280),(848,3,436283585040),(864,4,582342685200),(865,5,509310345480),(866,5,509310345600),(868,5,509310347280),(872,5,509310370320),(880,5,509310677520),(896,2,508307976720),(897,3,435025027335),(898,3,435025027440),(900,3,435025028880),(904,3,435025048080),(912,3,435025293840),(928,4,581587710480),(929,5,508303712520),(930,5,508303712640),(932,5,508303714320),(936,5,508303737360),(944,5,508304044560),(960,4,581524795920),(961,5,508225069320),(962,5,508225069440),(964,5,508225071120),(968,5,508225094160),(976,5,508225401360),(992,6,654820258320)]

def c10_5_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(145,0,654247928070),(146,0,654247928160),(148,0,654247929360),(152,0,654247944720),(161,0,654251860230),(162,0,654251860320),(164,0,654251861520),(168,0,654251876880),(273,0,642168332550),(274,0,642168332640),(276,0,642168333840),(280,0,642168349200),(289,0,642172264710),(290,0,642172264800),(292,0,642172266000),(296,0,642172281360),(385,1,650238959880),(386,1,650238960000),(388,1,650238961680),(392,1,650238984720),(400,2,650239291920),(401,3,645658059015),(402,3,645658059120),(404,3,645658060560),(408,3,645658079760),(416,2,650243224080),(417,3,645662974215),(418,3,645662974320),(420,3,645662975760),(424,3,645662994960),(448,4,650290410000),(529,0,384470294790),(530,0,384470294880),(532,0,384470296080),(536,0,384470311440),(545,0,384474226950),(546,0,384474227040),(548,0,384474228240),(552,0,384474243600),(641,1,521389941000),(642,1,521389941120),(644,1,521389942800),(648,1,521389965840),(656,2,521390273040),(657,3,452384530695),(658,3,452384530800),(660,3,452384532240),(664,3,452384551440),(672,2,521394205200),(673,3,452389445895),(674,3,452389446000),(676,3,452389447440),(680,3,452389466640),(704,4,521441391120),(769,1,509310345480),(770,1,509310345600),(772,1,509310347280),(776,1,509310370320),(784,2,509310677520),(785,3,436278403335),(786,3,436278403440),(788,3,436278404880),(792,3,436278424080),(800,2,509314609680),(801,3,436283318535),(802,3,436283318640),(804,3,436283320080),(808,3,436283339280),(832,4,509361795600),(896,5,654820258320),(897,6,581519483145),(898,6,581519483280),(900,6,581519485200),(904,6,581519512080),(912,7,581519880720),(913,8,508219171080),(914,8,508219171200),(916,8,508219172880),(920,8,508219195920),(928,7,581524795920)]

def c10_5_pre1e1 : List (ℕ × ℕ × ℕ) :=
  [(929,8,508225069320),(930,8,508225069440),(932,8,508225071120),(936,8,508225094160),(960,9,581587710480)]

def c10_5_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(289,10,645662974215),(290,10,645662974320),(292,10,645662975760),(296,10,645662994960),(304,10,645663240720),(321,10,645725888775),(322,10,645725888880),(324,10,645725890320),(328,10,645725909520),(336,10,645726155280),(385,10,646480863495),(386,10,646480863600),(388,10,646480865040),(392,10,646480884240),(400,10,646481130000),(545,10,452389445895),(546,10,452389446000),(548,10,452389447440),(552,10,452389466640),(560,10,452389712400),(577,10,452452360455),(578,10,452452360560),(580,10,452452362000),(584,10,452452381200),(592,10,452452626960),(641,10,453207335175),(642,10,453207335280),(644,10,453207336720),(648,10,453207355920),(656,10,453207601680),(769,11,581519483145),(770,11,581519483280),(772,11,581519485200),(776,11,581519512080),(784,11,581519880720),(800,12,581524795920),(801,13,508225069320),(802,13,508225069440),(804,13,508225071120),(808,13,508225094160),(816,13,508225401360),(832,12,581587710480),(833,13,508303712520),(834,13,508303712640),(836,13,508303714320),(840,13,508303737360),(848,13,508304044560),(896,12,582342685200),(897,13,509310345480),(898,13,509310345600),(900,13,509310347280),(904,13,509310370320),(912,13,509310677520)]

def c10_5_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(273,14,645658059015),(274,14,645658059120),(276,14,645658060560),(280,14,645658079760),(289,14,645662974215),(290,14,645662974320),(292,14,645662975760),(296,14,645662994960),(321,14,645725888775),(322,14,645725888880),(324,14,645725890320),(328,14,645725909520),(529,14,452384530695),(530,14,452384530800),(532,14,452384532240),(536,14,452384551440),(545,14,452389445895),(546,14,452389446000),(548,14,452389447440),(552,14,452389466640),(577,14,452452360455),(578,14,452452360560),(580,14,452452362000),(584,14,452452381200),(769,15,581519483145),(770,15,581519483280),(772,15,581519485200),(776,15,581519512080),(784,16,581519880720),(785,17,508219171080),(786,17,508219171200),(788,17,508219172880),(792,17,508219195920),(800,16,581524795920),(801,17,508225069320),(802,17,508225069440),(804,17,508225071120),(808,17,508225094160),(832,16,581587710480),(833,17,508303712520),(834,17,508303712640),(836,17,508303714320),(840,17,508303737360),(896,18,582342685200)]

def c10_5_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(545,19,508225069320),(546,19,508225069440),(548,19,508225071120),(552,19,508225094160),(560,19,508225401360),(577,19,508303712520),(578,19,508303712640),(580,19,508303714320),(584,19,508303737360),(592,19,508304044560),(641,19,509310345480),(642,19,509310345600),(644,19,509310347280),(648,19,509310370320),(656,19,509310677520),(769,19,521389941000),(770,19,521389941120),(772,19,521389942800),(776,19,521389965840),(784,19,521390273040)]

def c10_5_pre5e0 : List (ℕ × ℕ × ℕ) :=
  [(529,20,508219171080),(530,20,508219171200),(532,20,508219172880),(536,20,508219195920),(545,20,508225069320),(546,20,508225069440),(548,20,508225071120),(552,20,508225094160),(577,20,508303712520),(578,20,508303712640),(580,20,508303714320),(584,20,508303737360),(641,20,509310345480),(642,20,509310345600),(644,20,509310347280),(648,20,509310370320)]

def c10_5_start0 : List (ℕ × ℕ × ℕ) :=
  [(31,0,654820258320),(47,0,654819275280),(55,0,654819152400),(59,0,654819140880),(61,0,654819139920),(62,0,654819139845),(79,0,654787818000),(87,0,654787695120),(91,0,654787683600),(93,0,654787682640),(94,0,654787682565),(103,0,654784746000),(107,0,654784734480),(109,0,654784733520),(110,0,654784733445),(115,0,654784488720),(117,0,654784487760),(118,0,654784487685),(121,0,654784468560),(122,0,654784468485),(124,0,654784467045),(143,0,654032843280),(151,0,654032720400),(155,0,654032708880),(157,0,654032707920),(158,0,654032707845),(167,0,654029771280),(171,0,654029759760),(173,0,654029758800),(174,0,654029758725),(179,0,654029514000),(181,0,654029513040),(182,0,654029512965),(185,0,654029493840),(186,0,654029493765),(188,0,654029492325),(199,0,653966856720),(203,0,653966845200),(205,0,653966844240),(206,0,653966844165),(211,0,653966599440),(213,0,653966598480),(214,0,653966598405),(217,0,653966579280),(218,0,653966579205),(220,0,653966577765),(227,0,653961684240),(229,0,653961683280),(230,0,653961683205),(233,0,653961664080),(234,0,653961664005),(236,0,653961662565),(241,0,653961295440),(242,0,653961295365),(244,0,653961293925),(248,0,653961267045),(271,0,637926715920),(279,0,637926593040),(283,0,637926581520),(285,0,637926580560),(286,0,637926580485),(295,0,637923643920),(299,0,637923632400),(301,0,637923631440),(302,0,637923631365),(307,0,637923386640),(309,0,637923385680),(310,0,637923385605),(313,0,637923366480),(314,0,637923366405),(316,0,637923364965),(327,0,637860729360),(331,0,637860717840),(333,0,637860716880),(334,0,637860716805),(339,0,637860472080),(341,0,637860471120),(342,0,637860471045),(345,0,637860451920),(346,0,637860451845)]

def c10_5_start1 : List (ℕ × ℕ × ℕ) :=
  [(348,0,637860450405),(355,0,637855556880),(357,0,637855555920),(358,0,637855555845),(361,0,637855536720),(362,0,637855536645),(364,0,637855535205),(369,0,637855168080),(370,0,637855168005),(372,0,637855166565),(376,0,637855139685),(391,0,636602438160),(395,0,636602426640),(397,0,636602425680),(398,0,636602425605),(403,0,636602180880),(405,0,636602179920),(406,0,636602179845),(409,0,636602160720),(410,0,636602160645),(412,0,636602159205),(419,0,636597265680),(421,0,636597264720),(422,0,636597264645),(425,0,636597245520),(426,0,636597245445),(428,0,636597244005),(433,0,636596876880),(434,0,636596876805),(436,0,636596875365),(440,0,636596848485),(451,0,636502893840),(453,0,636502892880),(454,0,636502892805),(457,0,636502873680),(458,0,636502873605),(460,0,636502872165),(465,0,636502505040),(466,0,636502504965),(468,0,636502503525),(472,0,636502476645),(481,0,636495623760),(482,0,636495623685),(484,0,636495622245),(488,0,636495595365),(496,0,636495103845),(527,0,315804168720),(535,0,315804045840),(539,0,315804034320),(541,0,315804033360),(542,0,315804033285),(551,0,315801096720),(555,0,315801085200),(557,0,315801084240),(558,0,315801084165),(563,0,315800839440),(565,0,315800838480),(566,0,315800838405),(569,0,315800819280),(570,0,315800819205),(572,0,315800817765),(583,0,315738182160),(587,0,315738170640),(589,0,315738169680),(590,0,315738169605),(595,0,315737924880),(597,0,315737923920),(598,0,315737923845),(601,0,315737904720),(602,0,315737904645),(604,0,315737903205),(611,0,315733009680),(613,0,315733008720),(614,0,315733008645),(617,0,315732989520),(618,0,315732989445),(620,0,315732988005),(625,0,315732620880),(626,0,315732620805),(628,0,315732619365)]

def c10_5_start2 : List (ℕ × ℕ × ℕ) :=
  [(632,0,315732592485),(647,0,314479890960),(651,0,314479879440),(653,0,314479878480),(654,0,314479878405),(659,0,314479633680),(661,0,314479632720),(662,0,314479632645),(665,0,314479613520),(666,0,314479613445),(668,0,314479612005),(675,0,314474718480),(677,0,314474717520),(678,0,314474717445),(681,0,314474698320),(682,0,314474698245),(684,0,314474696805),(689,0,314474329680),(690,0,314474329605),(692,0,314474328165),(696,0,314474301285),(707,0,314380346640),(709,0,314380345680),(710,0,314380345605),(713,0,314380326480),(714,0,314380326405),(716,0,314380324965),(721,0,314379957840),(722,0,314379957765),(724,0,314379956325),(728,0,314379929445),(737,0,314373076560),(738,0,314373076485),(740,0,314373075045),(744,0,314373048165),(752,0,314372556645),(775,0,290320699920),(779,0,290320688400),(781,0,290320687440),(782,0,290320687365),(787,0,290320442640),(789,0,290320441680),(790,0,290320441605),(793,0,290320422480),(794,0,290320422405),(796,0,290320420965),(803,0,290315527440),(805,0,290315526480),(806,0,290315526405),(809,0,290315507280),(810,0,290315507205),(812,0,290315505765),(817,0,290315138640),(818,0,290315138565),(820,0,290315137125),(824,0,290315110245),(835,0,290221155600),(837,0,290221154640),(838,0,290221154565),(841,0,290221135440),(842,0,290221135365),(844,0,290221133925),(849,0,290220766800),(850,0,290220766725),(852,0,290220765285),(856,0,290220738405),(865,0,290213885520),(866,0,290213885445),(868,0,290213884005),(872,0,290213857125),(880,0,290213365605),(899,0,288459547920),(901,0,288459546960),(902,0,288459546885),(905,0,288459527760),(906,0,288459527685),(908,0,288459526245),(913,0,288459159120),(914,0,288459159045),(916,0,288459157605)]

def c10_5_start3 : List (ℕ × ℕ × ℕ) :=
  [(920,0,288459130725),(929,0,288452277840),(930,0,288452277765),(932,0,288452276325),(936,0,288452249445),(944,0,288451757925),(961,0,288326448720),(962,0,288326448645),(964,0,288326447205),(968,0,288326420325),(976,0,288325928805),(992,0,288317081445)]

def c10_5_pre : List E19Cert.Row :=
  [⟨[31],0,c10_5_pre0e0 ++ c10_5_pre0e1⟩,⟨[79,112],0,c10_5_pre1e0 ++ c10_5_pre1e1⟩,⟨[31,224],0,c10_5_pre2e0⟩,⟨[143,240],0,c10_5_pre3e0⟩,⟨[31,480],0,c10_5_pre4e0⟩,⟨[271,496],0,c10_5_pre5e0⟩,⟨[31,992],0,[]⟩]

def c10_5_start : List (ℕ × ℕ × ℕ) :=
  c10_5_start0 ++ c10_5_start1 ++ c10_5_start2 ++ c10_5_start3

def c10_5_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[583,120,896],0x45645307126248375930621194978,[]⟩ tl) ⟨[47,560,960],0x53063197245430670549726839821,[]⟩ tl) ⟨[151,280,480],0x52894760113959127572364943068,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[271,624,896],0x68506141425689942825068097733,[]⟩ tl) ⟨[527,112,896],0x49202834161372694937240676903558,[]⟩ tl)) ⟨[295,56,448],0x96318524736321975540712691834870,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[295,568,960],0x57407072951548103236460698,[]⟩ tl) ⟨[527,560,960],0x16932775261462397152831839840,[]⟩ tl) ⟨[79,112,896],0x83794613167294640318989271843550,[]⟩ (E19B.Tree.node tl ⟨[271,560,960],0x53095094356017402524389813867,[]⟩ tl))) ⟨[87,152,224],0x91673245050418372743765031916908,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[79,624,896],0x14374217385863071431799852906,[]⟩ tl) ⟨[279,536,992],0x242189455143606213750798,[]⟩ tl) ⟨[271,304,448],0x91826537442953664190537898097752,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[327,632,896],0x6325134138765906429210078,[]⟩ tl) ⟨[31,608,896],0x39768935614762813544703198470052,[]⟩ tl)) ⟨[47,304,448],0x46283709562812149081086549876753,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[527,624,896],0x39745624863157902663412903058,[]⟩ tl) ⟨[143,304,448],0x43127059630527540527886059843611,[]⟩ tl) ⟨[551,56,960],0x2018923985612560294349436778,[]⟩ (E19B.Tree.node tl ⟨[167,312,448],0x17642059336014283457639912978,[]⟩ tl))))

set_option maxHeartbeats 8000000 in
theorem chk_c10_5_pre : c10_5_pre.all (E19C.preQ 10 5 2 [1,1] c10_5_pre c10_5_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c10_5_start : E19C.startP 10 5 c10_5_pre c10_5_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c10_5_T : c10_5_T.all (E19C.rowT 10) = true := by
  decide +kernel

def c10_6_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(193,1,654533927175),(194,1,654533927280),(196,1,654533928720),(200,1,654533947920),(208,1,654534193680),(224,1,654537142800),(321,1,646480863495),(322,1,646480863600),(324,1,646480865040),(328,1,646480884240),(336,1,646481130000),(352,1,646484079120),(385,1,645725888775),(386,1,645725888880),(388,1,645725890320),(392,1,645725909520),(400,1,645726155280),(416,1,645729104400),(448,2,654820258320),(449,3,650238959880),(450,3,650238960000),(452,3,650238961680),(456,3,650238984720),(464,3,650239291920),(480,3,650243224080),(577,1,453207335175),(578,1,453207335280),(580,1,453207336720),(584,1,453207355920),(592,1,453207601680),(608,1,453210550800),(641,1,452452360455),(642,1,452452360560),(644,1,452452362000),(648,1,452452381200),(656,1,452452626960),(672,1,452455576080),(704,2,590395748880),(705,3,521389941000),(706,3,521389941120),(708,3,521389942800),(712,3,521389965840),(720,3,521390273040),(736,3,521394205200),(769,1,436346233095),(770,1,436346233200),(772,1,436346234640),(776,1,436346253840),(784,1,436346499600),(800,1,436349448720),(832,2,582342685200),(833,3,509310345480),(834,3,509310345600),(836,3,509310347280),(840,3,509310370320),(848,3,509310677520),(864,3,509314609680),(896,2,581587710480),(897,3,508303712520),(898,3,508303712640),(900,3,508303714320),(904,3,508303737360),(912,3,508304044560),(928,3,508307976720),(960,4,654820258320),(961,5,581519483145),(962,5,581519483280),(964,5,581519485200),(968,5,581519512080),(976,5,581519880720),(992,5,581524795920)]

def c10_6_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(289,0,645662974215),(290,0,645662974320),(292,0,645662975760),(296,0,645662994960),(304,0,645663240720),(321,0,645725888775),(322,0,645725888880),(324,0,645725890320),(328,0,645725909520),(336,0,645726155280),(545,0,452389445895),(546,0,452389446000),(548,0,452389447440),(552,0,452389466640),(560,0,452389712400),(577,0,452452360455),(578,0,452452360560),(580,0,452452362000),(584,0,452452381200),(592,0,452452626960),(769,1,581519483145),(770,1,581519483280),(772,1,581519485200),(776,1,581519512080),(784,1,581519880720),(800,2,581524795920),(801,3,508225069320),(802,3,508225069440),(804,3,508225071120),(808,3,508225094160),(816,3,508225401360),(832,2,581587710480),(833,3,508303712520),(834,3,508303712640),(836,3,508303714320),(840,3,508303737360),(848,3,508304044560),(896,4,582342685200)]

def c10_6_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(577,5,508303712520),(578,5,508303712640),(580,5,508303714320),(584,5,508303737360),(592,5,508304044560),(608,5,508307976720),(641,5,509310345480),(642,5,509310345600),(644,5,509310347280),(648,5,509310370320),(656,5,509310677520),(672,5,509314609680),(769,5,521389941000),(770,5,521389941120),(772,5,521389942800),(776,5,521389965840),(784,5,521390273040),(800,5,521394205200)]

def c10_6_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(545,6,508225069320),(546,6,508225069440),(548,6,508225071120),(552,6,508225094160),(560,6,508225401360),(577,6,508303712520),(578,6,508303712640),(580,6,508303714320),(584,6,508303737360),(592,6,508304044560),(641,6,509310345480),(642,6,509310345600),(644,6,509310347280),(648,6,509310370320),(656,6,509310677520)]

def c10_6_start0 : List (ℕ × ℕ × ℕ) :=
  [(63,0,654820258320),(95,0,654804529680),(111,0,654802563600),(119,0,654802379280),(123,0,654802363920),(125,0,654802362720),(126,0,654802362630),(159,0,654301213200),(175,0,654299247120),(183,0,654299062800),(187,0,654299047440),(189,0,654299046240),(190,0,654299046150),(207,0,654252061200),(215,0,654251876880),(219,0,654251861520),(221,0,654251860320),(222,0,654251860230),(231,0,654247944720),(235,0,654247929360),(237,0,654247928160),(238,0,654247928070),(243,0,654247622160),(245,0,654247620960),(246,0,654247620870),(249,0,654247597920),(250,0,654247597830),(252,0,654247596150),(287,0,642221617680),(303,0,642219651600),(311,0,642219467280),(315,0,642219451920),(317,0,642219450720),(318,0,642219450630),(335,0,642172465680),(343,0,642172281360),(347,0,642172266000),(349,0,642172264800),(350,0,642172264710),(359,0,642168349200),(363,0,642168333840),(365,0,642168332640),(366,0,642168332550),(371,0,642168026640),(373,0,642168025440),(374,0,642168025350),(377,0,642168002400),(378,0,642168002310),(380,0,642168000630),(399,0,641165832720),(407,0,641165648400),(411,0,641165633040),(413,0,641165631840),(414,0,641165631750),(423,0,641161716240),(427,0,641161700880),(429,0,641161699680),(430,0,641161699590),(435,0,641161393680),(437,0,641161392480),(438,0,641161392390),(441,0,641161369440),(442,0,641161369350),(444,0,641161367670),(455,0,641083073040),(459,0,641083057680),(461,0,641083056480),(462,0,641083056390),(467,0,641082750480),(469,0,641082749280),(470,0,641082749190),(473,0,641082726240),(474,0,641082726150),(476,0,641082724470),(483,0,641076852240),(485,0,641076851040),(486,0,641076850950),(489,0,641076828000),(490,0,641076827910),(492,0,641076826230)]

def c10_6_start1 : List (ℕ × ℕ × ℕ) :=
  [(497,0,641076397920),(498,0,641076397830),(500,0,641076396150),(504,0,641076365430),(543,0,384523579920),(559,0,384521613840),(567,0,384521429520),(571,0,384521414160),(573,0,384521412960),(574,0,384521412870),(591,0,384474427920),(599,0,384474243600),(603,0,384474228240),(605,0,384474227040),(606,0,384474226950),(615,0,384470311440),(619,0,384470296080),(621,0,384470294880),(622,0,384470294790),(627,0,384469988880),(629,0,384469987680),(630,0,384469987590),(633,0,384469964640),(634,0,384469964550),(636,0,384469962870),(655,0,383467794960),(663,0,383467610640),(667,0,383467595280),(669,0,383467594080),(670,0,383467593990),(679,0,383463678480),(683,0,383463663120),(685,0,383463661920),(686,0,383463661830),(691,0,383463355920),(693,0,383463354720),(694,0,383463354630),(697,0,383463331680),(698,0,383463331590),(700,0,383463329910),(711,0,383385035280),(715,0,383385019920),(717,0,383385018720),(718,0,383385018630),(723,0,383384712720),(725,0,383384711520),(726,0,383384711430),(729,0,383384688480),(730,0,383384688390),(732,0,383384686710),(739,0,383378814480),(741,0,383378813280),(742,0,383378813190),(745,0,383378790240),(746,0,383378790150),(748,0,383378788470),(753,0,383378360160),(754,0,383378360070),(756,0,383378358390),(760,0,383378327670),(783,0,363335135760),(791,0,363334951440),(795,0,363334936080),(797,0,363334934880),(798,0,363334934790),(807,0,363331019280),(811,0,363331003920),(813,0,363331002720),(814,0,363331002630),(819,0,363330696720),(821,0,363330695520),(822,0,363330695430),(825,0,363330672480),(826,0,363330672390),(828,0,363330670710),(839,0,363252376080),(843,0,363252360720),(845,0,363252359520),(846,0,363252359430),(851,0,363252053520)]

def c10_6_start2 : List (ℕ × ℕ × ℕ) :=
  [(853,0,363252052320),(854,0,363252052230),(857,0,363252029280),(858,0,363252029190),(860,0,363252027510),(867,0,363246155280),(869,0,363246154080),(870,0,363246153990),(873,0,363246131040),(874,0,363246130950),(876,0,363246129270),(881,0,363245700960),(882,0,363245700870),(884,0,363245699190),(888,0,363245668470),(903,0,361742426640),(907,0,361742411280),(909,0,361742410080),(910,0,361742409990),(915,0,361742104080),(917,0,361742102880),(918,0,361742102790),(921,0,361742079840),(922,0,361742079750),(924,0,361742078070),(931,0,361736205840),(933,0,361736204640),(934,0,361736204550),(937,0,361736181600),(938,0,361736181510),(940,0,361736179830),(945,0,361735751520),(946,0,361735751430),(948,0,361735749750),(952,0,361735719030),(963,0,361626105360),(965,0,361626104160),(966,0,361626104070),(969,0,361626081120),(970,0,361626081030),(972,0,361626079350),(977,0,361625651040),(978,0,361625650950),(980,0,361625649270),(984,0,361625618550),(993,0,361617786720),(994,0,361617786630),(996,0,361617784950),(1000,0,361617754230),(1008,0,361617201270)]

def c10_6_pre : List E19Cert.Row :=
  [⟨[63],0,c10_6_pre0e0⟩,⟨[159,224],0,c10_6_pre1e0⟩,⟨[63,448],0,c10_6_pre2e0⟩,⟨[287,480],0,c10_6_pre3e0⟩,⟨[63,960],0,[]⟩,⟨[543,992],0,[]⟩]

def c10_6_start : List (ℕ × ℕ × ℕ) :=
  c10_6_start0 ++ c10_6_start1 ++ c10_6_start2

def c10_6_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[303,560,960],0x192316581398026919864475,[]⟩ tl) ⟨[591,112,896],0x929654172420695773459864810,[]⟩ (E19B.Tree.node tl ⟨[287,608,896],0x890545825983460463960427711,[]⟩ tl)) ⟨[175,304,448],0x352781946051701743059154968,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[543,608,896],0x463529173491521392698514807,[]⟩ tl) ⟨[95,608,896],0x397212415370302794598213856,[]⟩ (E19B.Tree.node tl ⟨[335,624,896],0x231414453198282409851067,[]⟩ tl)))

set_option maxHeartbeats 8000000 in
theorem chk_c10_6_pre : c10_6_pre.all (E19C.preQ 10 6 2 [1,1] c10_6_pre c10_6_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c10_6_start : E19C.startP 10 6 c10_6_pre c10_6_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c10_6_T : c10_6_T.all (E19C.rowT 10) = true := by
  decide +kernel

def c11_5_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(97,1,0xa9875432106),(98,1,0xa9875432160),(100,1,0xa9875432610),(104,1,0xa9875436210),(112,1,0xa9875463210),(161,1,0xa9857432106),(162,1,0xa9857432160),(164,1,0xa9857432610),(168,1,0xa9857436210),(176,1,0xa9857463210),(193,1,0xa9854732106),(194,1,0xa9854732160),(196,1,0xa9854732610),(200,1,0xa9854736210),(208,1,0xa9854763210),(224,2,0xa9876543210),(225,3,0xa9865432107),(226,3,0xa9865432170),(228,3,0xa9865432710),(232,3,0xa9865437210),(240,3,0xa9865473210),(289,1,0xa9587432106),(290,1,0xa9587432160),(292,1,0xa9587432610),(296,1,0xa9587436210),(304,1,0xa9587463210),(321,1,0xa9584732106),(322,1,0xa9584732160),(324,1,0xa9584732610),(328,1,0xa9584736210),(336,1,0xa9584763210),(352,2,0xa9786543210),(353,3,0xa9685432107),(354,3,0xa9685432170),(356,3,0xa9685432710),(360,3,0xa9685437210),(368,3,0xa9685473210),(385,1,0xa9548732106),(386,1,0xa9548732160),(388,1,0xa9548732610),(392,1,0xa9548736210),(400,1,0xa9548763210),(416,2,0xa9768543210),(417,3,0xa9658432107),(418,3,0xa9658432170),(420,3,0xa9658432710),(424,3,0xa9658437210),(432,3,0xa9658473210),(448,2,0xa9765843210),(449,3,0xa9654832107),(450,3,0xa9654832170),(452,3,0xa9654832710),(456,3,0xa9654837210),(464,3,0xa9654873210),(480,4,0xa9876543210),(481,5,0xa9765432108),(482,5,0xa9765432180),(484,5,0xa9765432810),(488,5,0xa9765438210),(496,5,0xa9765483210),(545,1,0xa5987432106),(546,1,0xa5987432160),(548,1,0xa5987432610),(552,1,0xa5987436210),(560,1,0xa5987463210),(577,1,0xa5984732106),(578,1,0xa5984732160),(580,1,0xa5984732610),(584,1,0xa5984736210),(592,1,0xa5984763210),(608,2,0xa7986543210),(609,3,0xa6985432107),(610,3,0xa6985432170),(612,3,0xa6985432710),(616,3,0xa6985437210),(624,3,0xa6985473210),(641,1,0xa5948732106),(642,1,0xa5948732160),(644,1,0xa5948732610),(648,1,0xa5948736210)]

def c11_5_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(656,1,0xa5948763210),(672,2,0xa7968543210),(673,3,0xa6958432107),(674,3,0xa6958432170),(676,3,0xa6958432710),(680,3,0xa6958437210),(688,3,0xa6958473210),(704,2,0xa7965843210),(705,3,0xa6954832107),(706,3,0xa6954832170),(708,3,0xa6954832710),(712,3,0xa6954837210),(720,3,0xa6954873210),(736,4,0xa8976543210),(737,5,0xa7965432108),(738,5,0xa7965432180),(740,5,0xa7965432810),(744,5,0xa7965438210),(752,5,0xa7965483210),(769,1,0xa5498732106),(770,1,0xa5498732160),(772,1,0xa5498732610),(776,1,0xa5498736210),(784,1,0xa5498763210),(800,2,0xa7698543210),(801,3,0xa6598432107),(802,3,0xa6598432170),(804,3,0xa6598432710),(808,3,0xa6598437210),(816,3,0xa6598473210),(832,2,0xa7695843210),(833,3,0xa6594832107),(834,3,0xa6594832170),(836,3,0xa6594832710),(840,3,0xa6594837210),(848,3,0xa6594873210),(864,4,0xa8796543210),(865,5,0xa7695432108),(866,5,0xa7695432180),(868,5,0xa7695432810),(872,5,0xa7695438210),(880,5,0xa7695483210),(896,2,0xa7659843210),(897,3,0xa6549832107),(898,3,0xa6549832170),(900,3,0xa6549832710),(904,3,0xa6549837210),(912,3,0xa6549873210),(928,4,0xa8769543210),(929,5,0xa7659432108),(930,5,0xa7659432180),(932,5,0xa7659432810),(936,5,0xa7659438210),(944,5,0xa7659483210),(960,4,0xa8765943210),(961,5,0xa7654932108),(962,5,0xa7654932180),(964,5,0xa7654932810),(968,5,0xa7654938210),(976,5,0xa7654983210),(992,6,0xa9876543210),(1057,1,6225676935430),(1058,1,6225676935520),(1060,1,6225676936720),(1064,1,6225676952080),(1072,1,6225677136400),(1089,1,6225629749510),(1090,1,6225629749600),(1092,1,6225629750800),(1096,1,6225629766160),(1104,1,6225629950480),(1120,2,8424684532240),(1121,3,7325155008775),(1122,3,7325155008880),(1124,3,7325155010320),(1128,3,7325155029520),(1136,3,7325155275280),(1153,1,6224623116550),(1154,1,6224623116640),(1156,1,6224623117840)]

def c11_5_pre0e2 : List (ℕ × ℕ × ℕ) :=
  [(1160,1,6224623133200),(1168,1,6224623317520),(1184,2,8424181215760),(1185,3,7324400034055),(1186,3,7324400034160),(1188,3,7324400035600),(1192,3,7324400054800),(1200,3,7324400300560),(1216,2,8424134029840),(1217,3,7324337119495),(1218,3,7324337119600),(1220,3,7324337121040),(1224,3,7324337140240),(1232,3,7324337386000),(1248,4,9523927724560),(1249,5,8424129765640),(1250,5,8424129765760),(1252,5,8424129767440),(1256,5,8424129790480),(1264,5,8424130097680),(1281,1,6204490457350),(1282,1,6204490457440),(1284,1,6204490458640),(1288,1,6204490474000),(1296,1,6204490658320),(1312,2,8412101620240),(1313,3,7308293906695),(1314,3,7308293906800),(1316,3,7308293908240),(1320,3,7308293927440),(1328,3,7308294173200),(1344,2,8412054434320),(1345,3,7308230992135),(1346,3,7308230992240),(1348,3,7308230993680),(1352,3,7308231012880),(1360,3,7308231258640),(1376,4,9515874660880),(1377,5,8412050170120),(1378,5,8412050170240),(1380,5,8412050171920),(1384,5,8412050194960),(1392,5,8412050502160),(1408,2,8411047801360),(1409,3,7306972700935),(1410,3,7306972701040),(1412,3,7306972702480),(1416,3,7306972721680),(1424,3,7306972967440),(1440,4,9515119686160),(1441,5,8411043537160),(1442,5,8411043537280),(1444,5,8411043538960),(1448,5,8411043562000),(1456,5,8411043869200),(1472,4,9515056771600),(1473,5,8410964893960),(1474,5,8410964894080),(1476,5,8410964895760),(1480,5,8410964918800),(1488,5,8410965226000),(1504,6,0x9a876543210),(1537,1,5817943400710),(1538,1,5817943400800),(1540,1,5817943402000),(1544,1,5817943417360),(1552,1,5817943601680),(1568,2,8154403582480),(1569,3,6986171359495),(1570,3,6986171359600),(1572,3,6986171361040),(1576,3,6986171380240),(1584,3,6986171626000),(1600,2,8154356396560),(1601,3,6986108444935),(1602,3,6986108445040),(1604,3,6986108446480),(1608,3,6986108465680),(1616,3,6986108711440),(1632,4,9322601132560)]

def c11_5_pre0e3 : List (ℕ × ℕ × ℕ) :=
  [(1633,5,8154352132360),(1634,5,8154352132480),(1636,5,8154352134160),(1640,5,8154352157200),(1648,5,8154352464400),(1664,2,8153349763600),(1665,3,6984850153735),(1666,3,6984850153840),(1668,3,6984850155280),(1672,3,6984850174480),(1680,3,6984850420240),(1696,4,9321846157840),(1697,5,8153345499400),(1698,5,8153345499520),(1700,5,8153345501200),(1704,5,8153345524240),(1712,5,8153345831440),(1728,4,9321783243280),(1729,5,8153266856200),(1730,5,8153266856320),(1732,5,8153266858000),(1736,5,8153266881040),(1744,5,8153267188240),(1760,6,0x98a76543210),(1792,2,8133217104400),(1793,3,6960690962695),(1794,3,6960690962800),(1796,3,6960690964240),(1800,3,6960690983440),(1808,3,6960691229200),(1824,4,9305740030480),(1825,5,8133212840200),(1826,5,8133212840320),(1828,5,8133212842000),(1832,5,8133212865040),(1840,5,8133213172240),(1856,4,9305677115920),(1857,5,8133134197000),(1858,5,8133134197120),(1860,5,8133134198800),(1864,5,8133134221840),(1872,5,8133134529040),(1888,6,0x987a6543210),(1920,4,9304418824720),(1921,5,8131624247560),(1922,5,8131624247680),(1924,5,8131624249360),(1928,5,8131624272400),(1936,5,8131624579600),(1952,6,0x9876a543210),(1984,6,0x98765a43210)]

def c11_5_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(145,0,0xa9854372106),(146,0,0xa9854372160),(148,0,0xa9854372610),(152,0,0xa9854376210),(161,0,0xa9854732106),(162,0,0xa9854732160),(164,0,0xa9854732610),(168,0,0xa9854736210),(273,0,0xa9584372106),(274,0,0xa9584372160),(276,0,0xa9584372610),(280,0,0xa9584376210),(289,0,0xa9584732106),(290,0,0xa9584732160),(292,0,0xa9584732610),(296,0,0xa9584736210),(385,1,0xa9765432108),(386,1,0xa9765432180),(388,1,0xa9765432810),(392,1,0xa9765438210),(400,2,0xa9765483210),(401,3,0xa9654382107),(402,3,0xa9654382170),(404,3,0xa9654382710),(408,3,0xa9654387210),(416,2,0xa9765843210),(417,3,0xa9654832107),(418,3,0xa9654832170),(420,3,0xa9654832710),(424,3,0xa9654837210),(448,4,0xa9768543210),(529,0,0xa5984372106),(530,0,0xa5984372160),(532,0,0xa5984372610),(536,0,0xa5984376210),(545,0,0xa5984732106),(546,0,0xa5984732160),(548,0,0xa5984732610),(552,0,0xa5984736210),(641,1,0xa7965432108),(642,1,0xa7965432180),(644,1,0xa7965432810),(648,1,0xa7965438210),(656,2,0xa7965483210),(657,3,0xa6954382107),(658,3,0xa6954382170),(660,3,0xa6954382710),(664,3,0xa6954387210),(672,2,0xa7965843210),(673,3,0xa6954832107),(674,3,0xa6954832170),(676,3,0xa6954832710),(680,3,0xa6954837210),(704,4,0xa7968543210),(769,1,0xa7695432108),(770,1,0xa7695432180),(772,1,0xa7695432810),(776,1,0xa7695438210),(784,2,0xa7695483210),(785,3,0xa6594382107),(786,3,0xa6594382170),(788,3,0xa6594382710),(792,3,0xa6594387210),(800,2,0xa7695843210),(801,3,0xa6594832107),(802,3,0xa6594832170),(804,3,0xa6594832710),(808,3,0xa6594837210),(832,4,0xa7698543210),(896,5,0xa9876543210),(897,6,0xa8765432109),(898,6,0xa8765432190),(900,6,0xa8765432910),(904,6,0xa8765439210),(912,7,0xa8765493210),(913,8,0xa7654392108),(914,8,0xa7654392180),(916,8,0xa7654392810),(920,8,0xa7654398210),(928,7,0xa8765943210)]

def c11_5_pre1e1 : List (ℕ × ℕ × ℕ) :=
  [(929,8,0xa7654932108),(930,8,0xa7654932180),(932,8,0xa7654932810),(936,8,0xa7654938210),(960,9,0xa8769543210),(1041,0,6225625817350),(1042,0,6225625817440),(1044,0,6225625818640),(1048,0,6225625834000),(1057,0,6225629749510),(1058,0,6225629749600),(1060,0,6225629750800),(1064,0,6225629766160),(1153,1,8424129765640),(1154,1,8424129765760),(1156,1,8424129767440),(1160,1,8424129790480),(1168,2,8424130097680),(1169,3,7324332204295),(1170,3,7324332204400),(1172,3,7324332205840),(1176,3,7324332225040),(1184,2,8424134029840),(1185,3,7324337119495),(1186,3,7324337119600),(1188,3,7324337121040),(1192,3,7324337140240),(1216,4,8424181215760),(1281,1,8412050170120),(1282,1,8412050170240),(1284,1,8412050171920),(1288,1,8412050194960),(1296,2,8412050502160),(1297,3,7308226076935),(1298,3,7308226077040),(1300,3,7308226078480),(1304,3,7308226097680),(1312,2,8412054434320),(1313,3,7308230992135),(1314,3,7308230992240),(1316,3,7308230993680),(1320,3,7308231012880),(1344,4,8412101620240),(1408,5,0x9a876543210),(1409,6,9515051458825),(1410,6,9515051458960),(1412,6,9515051460880),(1416,6,9515051487760),(1424,7,9515051856400),(1425,8,8410958995720),(1426,8,8410958995840),(1428,8,8410958997520),(1432,8,8410959020560),(1440,7,9515056771600),(1441,8,8410964893960),(1442,8,8410964894080),(1444,8,8410964895760),(1448,8,8410964918800),(1472,9,9515119686160),(1537,1,8154352132360),(1538,1,8154352132480),(1540,1,8154352134160),(1544,1,8154352157200),(1552,2,8154352464400),(1553,3,6986103529735),(1554,3,6986103529840),(1556,3,6986103531280),(1560,3,6986103550480),(1568,2,8154356396560),(1569,3,6986108444935),(1570,3,6986108445040),(1572,3,6986108446480),(1576,3,6986108465680),(1600,4,8154403582480),(1664,5,0x98a76543210),(1665,6,9321777930505),(1666,6,9321777930640),(1668,6,9321777932560),(1672,6,9321777959440),(1680,7,9321778328080)]

def c11_5_pre1e2 : List (ℕ × ℕ × ℕ) :=
  [(1681,8,8153260957960),(1682,8,8153260958080),(1684,8,8153260959760),(1688,8,8153260982800),(1696,7,9321783243280),(1697,8,8153266856200),(1698,8,8153266856320),(1700,8,8153266858000),(1704,8,8153266881040),(1728,9,9321846157840),(1792,5,0x987a6543210),(1793,6,9305671803145),(1794,6,9305671803280),(1796,6,9305671805200),(1800,6,9305671832080),(1808,7,9305672200720),(1809,8,8133128298760),(1810,8,8133128298880),(1812,8,8133128300560),(1816,8,8133128323600),(1824,7,9305677115920),(1825,8,8133134197000),(1826,8,8133134197120),(1828,8,8133134198800),(1832,8,8133134221840),(1856,9,9305740030480),(1920,10,0xa9876543210),(1921,11,0x9876543210a),(1922,11,0x987654321a0),(1924,11,0x98765432a10),(1928,11,0x9876543a210),(1936,12,0x987654a3210),(1952,12,0x98765a43210),(1984,13,0x9876a543210)]

def c11_5_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(289,14,0xa9654832107),(290,14,0xa9654832170),(292,14,0xa9654832710),(296,14,0xa9654837210),(304,14,0xa9654873210),(321,14,0xa9658432107),(322,14,0xa9658432170),(324,14,0xa9658432710),(328,14,0xa9658437210),(336,14,0xa9658473210),(385,14,0xa9685432107),(386,14,0xa9685432170),(388,14,0xa9685432710),(392,14,0xa9685437210),(400,14,0xa9685473210),(545,14,0xa6954832107),(546,14,0xa6954832170),(548,14,0xa6954832710),(552,14,0xa6954837210),(560,14,0xa6954873210),(577,14,0xa6958432107),(578,14,0xa6958432170),(580,14,0xa6958432710),(584,14,0xa6958437210),(592,14,0xa6958473210),(641,14,0xa6985432107),(642,14,0xa6985432170),(644,14,0xa6985432710),(648,14,0xa6985437210),(656,14,0xa6985473210),(769,15,0xa8765432109),(770,15,0xa8765432190),(772,15,0xa8765432910),(776,15,0xa8765439210),(784,15,0xa8765493210),(800,16,0xa8765943210),(801,17,0xa7654932108),(802,17,0xa7654932180),(804,17,0xa7654932810),(808,17,0xa7654938210),(816,17,0xa7654983210),(832,16,0xa8769543210),(833,17,0xa7659432108),(834,17,0xa7659432180),(836,17,0xa7659432810),(840,17,0xa7659438210),(848,17,0xa7659483210),(896,16,0xa8796543210),(897,17,0xa7695432108),(898,17,0xa7695432180),(900,17,0xa7695432810),(904,17,0xa7695438210),(912,17,0xa7695483210),(1057,14,7324337119495),(1058,14,7324337119600),(1060,14,7324337121040),(1064,14,7324337140240),(1072,14,7324337386000),(1089,14,7324400034055),(1090,14,7324400034160),(1092,14,7324400035600),(1096,14,7324400054800),(1104,14,7324400300560),(1153,14,7325155008775),(1154,14,7325155008880),(1156,14,7325155010320),(1160,14,7325155029520),(1168,14,7325155275280),(1281,15,9515051458825),(1282,15,9515051458960),(1284,15,9515051460880),(1288,15,9515051487760),(1296,15,9515051856400),(1312,16,9515056771600),(1313,17,8410964893960),(1314,17,8410964894080),(1316,17,8410964895760),(1320,17,8410964918800),(1328,17,8410965226000),(1344,16,9515119686160)]

def c11_5_pre2e1 : List (ℕ × ℕ × ℕ) :=
  [(1345,17,8411043537160),(1346,17,8411043537280),(1348,17,8411043538960),(1352,17,8411043562000),(1360,17,8411043869200),(1408,16,9515874660880),(1409,17,8412050170120),(1410,17,8412050170240),(1412,17,8412050171920),(1416,17,8412050194960),(1424,17,8412050502160),(1537,15,9321777930505),(1538,15,9321777930640),(1540,15,9321777932560),(1544,15,9321777959440),(1552,15,9321778328080),(1568,16,9321783243280),(1569,17,8153266856200),(1570,17,8153266856320),(1572,17,8153266858000),(1576,17,8153266881040),(1584,17,8153267188240),(1600,16,9321846157840),(1601,17,8153345499400),(1602,17,8153345499520),(1604,17,8153345501200),(1608,17,8153345524240),(1616,17,8153345831440),(1664,16,9322601132560),(1665,17,8154352132360),(1666,17,8154352132480),(1668,17,8154352134160),(1672,17,8154352157200),(1680,17,8154352464400),(1792,18,0xa9876543210),(1793,19,0x9876543210a),(1794,19,0x987654321a0),(1796,19,0x98765432a10),(1800,19,0x9876543a210),(1808,19,0x987654a3210),(1824,20,0x98765a43210),(1825,21,9304319140105),(1826,21,9304319140240),(1828,21,9304319142160),(1832,21,9304319169040),(1840,21,9304319537680),(1856,20,0x9876a543210),(1857,21,9304413511945),(1858,21,9304413512080),(1860,21,9304413514000),(1864,21,9304413540880),(1872,21,9304413909520),(1920,20,0x987a6543210),(1921,21,9305671803145),(1922,21,9305671803280),(1924,21,9305671805200),(1928,21,9305671832080),(1936,21,9305672200720)]

def c11_5_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(273,22,0xa9654382107),(274,22,0xa9654382170),(276,22,0xa9654382710),(280,22,0xa9654387210),(289,22,0xa9654832107),(290,22,0xa9654832170),(292,22,0xa9654832710),(296,22,0xa9654837210),(321,22,0xa9658432107),(322,22,0xa9658432170),(324,22,0xa9658432710),(328,22,0xa9658437210),(529,22,0xa6954382107),(530,22,0xa6954382170),(532,22,0xa6954382710),(536,22,0xa6954387210),(545,22,0xa6954832107),(546,22,0xa6954832170),(548,22,0xa6954832710),(552,22,0xa6954837210),(577,22,0xa6958432107),(578,22,0xa6958432170),(580,22,0xa6958432710),(584,22,0xa6958437210),(769,23,0xa8765432109),(770,23,0xa8765432190),(772,23,0xa8765432910),(776,23,0xa8765439210),(784,24,0xa8765493210),(785,25,0xa7654392108),(786,25,0xa7654392180),(788,25,0xa7654392810),(792,25,0xa7654398210),(800,24,0xa8765943210),(801,25,0xa7654932108),(802,25,0xa7654932180),(804,25,0xa7654932810),(808,25,0xa7654938210),(832,24,0xa8769543210),(833,25,0xa7659432108),(834,25,0xa7659432180),(836,25,0xa7659432810),(840,25,0xa7659438210),(896,26,0xa8796543210),(1041,22,7324332204295),(1042,22,7324332204400),(1044,22,7324332205840),(1048,22,7324332225040),(1057,22,7324337119495),(1058,22,7324337119600),(1060,22,7324337121040),(1064,22,7324337140240),(1089,22,7324400034055),(1090,22,7324400034160),(1092,22,7324400035600),(1096,22,7324400054800),(1281,23,9515051458825),(1282,23,9515051458960),(1284,23,9515051460880),(1288,23,9515051487760),(1296,24,9515051856400),(1297,25,8410958995720),(1298,25,8410958995840),(1300,25,8410958997520),(1304,25,8410959020560),(1312,24,9515056771600),(1313,25,8410964893960),(1314,25,8410964894080),(1316,25,8410964895760),(1320,25,8410964918800),(1344,24,9515119686160),(1345,25,8411043537160),(1346,25,8411043537280),(1348,25,8411043538960),(1352,25,8411043562000),(1408,26,9515874660880),(1537,23,9321777930505),(1538,23,9321777930640),(1540,23,9321777932560),(1544,23,9321777959440)]

def c11_5_pre3e1 : List (ℕ × ℕ × ℕ) :=
  [(1552,24,9321778328080),(1553,25,8153260957960),(1554,25,8153260958080),(1556,25,8153260959760),(1560,25,8153260982800),(1568,24,9321783243280),(1569,25,8153266856200),(1570,25,8153266856320),(1572,25,8153266858000),(1576,25,8153266881040),(1600,24,9321846157840),(1601,25,8153345499400),(1602,25,8153345499520),(1604,25,8153345501200),(1608,25,8153345524240),(1664,26,9322601132560),(1792,27,0xa9876543210),(1793,28,0x9876543210a),(1794,28,0x987654321a0),(1796,28,0x98765432a10),(1800,28,0x9876543a210),(1808,29,0x987654a3210),(1809,30,9304312258825),(1810,30,9304312258960),(1812,30,9304312260880),(1816,30,9304312287760),(1824,29,0x98765a43210),(1825,30,9304319140105),(1826,30,9304319140240),(1828,30,9304319142160),(1832,30,9304319169040),(1856,29,0x9876a543210),(1857,30,9304413511945),(1858,30,9304413512080),(1860,30,9304413514000),(1864,30,9304413540880),(1920,31,0x987a6543210)]

def c11_5_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(545,32,0xa7654932108),(546,32,0xa7654932180),(548,32,0xa7654932810),(552,32,0xa7654938210),(560,32,0xa7654983210),(577,32,0xa7659432108),(578,32,0xa7659432180),(580,32,0xa7659432810),(584,32,0xa7659438210),(592,32,0xa7659483210),(641,32,0xa7695432108),(642,32,0xa7695432180),(644,32,0xa7695432810),(648,32,0xa7695438210),(656,32,0xa7695483210),(769,32,0xa7965432108),(770,32,0xa7965432180),(772,32,0xa7965432810),(776,32,0xa7965438210),(784,32,0xa7965483210),(1057,32,8410964893960),(1058,32,8410964894080),(1060,32,8410964895760),(1064,32,8410964918800),(1072,32,8410965226000),(1089,32,8411043537160),(1090,32,8411043537280),(1092,32,8411043538960),(1096,32,8411043562000),(1104,32,8411043869200),(1153,32,8412050170120),(1154,32,8412050170240),(1156,32,8412050171920),(1160,32,8412050194960),(1168,32,8412050502160),(1281,32,8424129765640),(1282,32,8424129765760),(1284,32,8424129767440),(1288,32,8424129790480),(1296,32,8424130097680),(1537,33,0x9876543210a),(1538,33,0x987654321a0),(1540,33,0x98765432a10),(1544,33,0x9876543a210),(1552,33,0x987654a3210),(1568,34,0x98765a43210),(1569,35,9304319140105),(1570,35,9304319140240),(1572,35,9304319142160),(1576,35,9304319169040),(1584,35,9304319537680),(1600,34,0x9876a543210),(1601,35,9304413511945),(1602,35,9304413512080),(1604,35,9304413514000),(1608,35,9304413540880),(1616,35,9304413909520),(1664,34,0x987a6543210),(1665,35,9305671803145),(1666,35,9305671803280),(1668,35,9305671805200),(1672,35,9305671832080),(1680,35,9305672200720),(1792,34,0x98a76543210),(1793,35,9321777930505),(1794,35,9321777930640),(1796,35,9321777932560),(1800,35,9321777959440),(1808,35,9321778328080)]

def c11_5_pre5e0 : List (ℕ × ℕ × ℕ) :=
  [(529,36,0xa7654392108),(530,36,0xa7654392180),(532,36,0xa7654392810),(536,36,0xa7654398210),(545,36,0xa7654932108),(546,36,0xa7654932180),(548,36,0xa7654932810),(552,36,0xa7654938210),(577,36,0xa7659432108),(578,36,0xa7659432180),(580,36,0xa7659432810),(584,36,0xa7659438210),(641,36,0xa7695432108),(642,36,0xa7695432180),(644,36,0xa7695432810),(648,36,0xa7695438210),(1041,36,8410958995720),(1042,36,8410958995840),(1044,36,8410958997520),(1048,36,8410959020560),(1057,36,8410964893960),(1058,36,8410964894080),(1060,36,8410964895760),(1064,36,8410964918800),(1089,36,8411043537160),(1090,36,8411043537280),(1092,36,8411043538960),(1096,36,8411043562000),(1153,36,8412050170120),(1154,36,8412050170240),(1156,36,8412050171920),(1160,36,8412050194960),(1537,37,0x9876543210a),(1538,37,0x987654321a0),(1540,37,0x98765432a10),(1544,37,0x9876543a210),(1552,38,0x987654a3210),(1553,39,9304312258825),(1554,39,9304312258960),(1556,39,9304312260880),(1560,39,9304312287760),(1568,38,0x98765a43210),(1569,39,9304319140105),(1570,39,9304319140240),(1572,39,9304319142160),(1576,39,9304319169040),(1600,38,0x9876a543210),(1601,39,9304413511945),(1602,39,9304413512080),(1604,39,9304413514000),(1608,39,9304413540880),(1664,38,0x987a6543210),(1665,39,9305671803145),(1666,39,9305671803280),(1668,39,9305671805200),(1672,39,9305671832080),(1792,40,0x98a76543210)]

def c11_5_pre6e0 : List (ℕ × ℕ × ℕ) :=
  [(1057,41,9304319140105),(1058,41,9304319140240),(1060,41,9304319142160),(1064,41,9304319169040),(1072,41,9304319537680),(1089,41,9304413511945),(1090,41,9304413512080),(1092,41,9304413514000),(1096,41,9304413540880),(1104,41,9304413909520),(1153,41,9305671803145),(1154,41,9305671803280),(1156,41,9305671805200),(1160,41,9305671832080),(1168,41,9305672200720),(1281,41,9321777930505),(1282,41,9321777930640),(1284,41,9321777932560),(1288,41,9321777959440),(1296,41,9321778328080),(1537,41,9515051458825),(1538,41,9515051458960),(1540,41,9515051460880),(1544,41,9515051487760),(1552,41,9515051856400)]

def c11_5_start0 : List (ℕ × ℕ × ℕ) :=
  [(31,0,0xa9876543210),(47,0,0xa9876453210),(55,0,0xa9876435210),(59,0,0xa9876432510),(61,0,0xa9876432150),(62,0,0xa9876432105),(79,0,0xa9874653210),(87,0,0xa9874635210),(91,0,0xa9874632510),(93,0,0xa9874632150),(94,0,0xa9874632105),(103,0,0xa9874365210),(107,0,0xa9874362510),(109,0,0xa9874362150),(110,0,0xa9874362105),(115,0,0xa9874326510),(117,0,0xa9874326150),(118,0,0xa9874326105),(121,0,0xa9874321650),(122,0,0xa9874321605),(124,0,0xa9874321065),(143,0,0xa9847653210),(151,0,0xa9847635210),(155,0,0xa9847632510),(157,0,0xa9847632150),(158,0,0xa9847632105),(167,0,0xa9847365210),(171,0,0xa9847362510),(173,0,0xa9847362150),(174,0,0xa9847362105),(179,0,0xa9847326510),(181,0,0xa9847326150),(182,0,0xa9847326105),(185,0,0xa9847321650),(186,0,0xa9847321605),(188,0,0xa9847321065),(199,0,0xa9843765210),(203,0,0xa9843762510),(205,0,0xa9843762150),(206,0,0xa9843762105),(211,0,0xa9843726510),(213,0,0xa9843726150),(214,0,0xa9843726105),(217,0,0xa9843721650),(218,0,0xa9843721605),(220,0,0xa9843721065),(227,0,0xa9843276510),(229,0,0xa9843276150),(230,0,0xa9843276105),(233,0,0xa9843271650),(234,0,0xa9843271605),(236,0,0xa9843271065),(241,0,0xa9843217650),(242,0,0xa9843217605),(244,0,0xa9843217065),(248,0,0xa9843210765),(271,0,0xa9487653210),(279,0,0xa9487635210),(283,0,0xa9487632510),(285,0,0xa9487632150),(286,0,0xa9487632105),(295,0,0xa9487365210),(299,0,0xa9487362510),(301,0,0xa9487362150),(302,0,0xa9487362105),(307,0,0xa9487326510),(309,0,0xa9487326150),(310,0,0xa9487326105),(313,0,0xa9487321650),(314,0,0xa9487321605),(316,0,0xa9487321065),(327,0,0xa9483765210),(331,0,0xa9483762510),(333,0,0xa9483762150),(334,0,0xa9483762105),(339,0,0xa9483726510),(341,0,0xa9483726150),(342,0,0xa9483726105),(345,0,0xa9483721650),(346,0,0xa9483721605)]

def c11_5_start1 : List (ℕ × ℕ × ℕ) :=
  [(348,0,0xa9483721065),(355,0,0xa9483276510),(357,0,0xa9483276150),(358,0,0xa9483276105),(361,0,0xa9483271650),(362,0,0xa9483271605),(364,0,0xa9483271065),(369,0,0xa9483217650),(370,0,0xa9483217605),(372,0,0xa9483217065),(376,0,0xa9483210765),(391,0,0xa9438765210),(395,0,0xa9438762510),(397,0,0xa9438762150),(398,0,0xa9438762105),(403,0,0xa9438726510),(405,0,0xa9438726150),(406,0,0xa9438726105),(409,0,0xa9438721650),(410,0,0xa9438721605),(412,0,0xa9438721065),(419,0,0xa9438276510),(421,0,0xa9438276150),(422,0,0xa9438276105),(425,0,0xa9438271650),(426,0,0xa9438271605),(428,0,0xa9438271065),(433,0,0xa9438217650),(434,0,0xa9438217605),(436,0,0xa9438217065),(440,0,0xa9438210765),(451,0,0xa9432876510),(453,0,0xa9432876150),(454,0,0xa9432876105),(457,0,0xa9432871650),(458,0,0xa9432871605),(460,0,0xa9432871065),(465,0,0xa9432817650),(466,0,0xa9432817605),(468,0,0xa9432817065),(472,0,0xa9432810765),(481,0,0xa9432187650),(482,0,0xa9432187605),(484,0,0xa9432187065),(488,0,0xa9432180765),(496,0,0xa9432108765),(527,0,0xa4987653210),(535,0,0xa4987635210),(539,0,0xa4987632510),(541,0,0xa4987632150),(542,0,0xa4987632105),(551,0,0xa4987365210),(555,0,0xa4987362510),(557,0,0xa4987362150),(558,0,0xa4987362105),(563,0,0xa4987326510),(565,0,0xa4987326150),(566,0,0xa4987326105),(569,0,0xa4987321650),(570,0,0xa4987321605),(572,0,0xa4987321065),(583,0,0xa4983765210),(587,0,0xa4983762510),(589,0,0xa4983762150),(590,0,0xa4983762105),(595,0,0xa4983726510),(597,0,0xa4983726150),(598,0,0xa4983726105),(601,0,0xa4983721650),(602,0,0xa4983721605),(604,0,0xa4983721065),(611,0,0xa4983276510),(613,0,0xa4983276150),(614,0,0xa4983276105),(617,0,0xa4983271650),(618,0,0xa4983271605),(620,0,0xa4983271065),(625,0,0xa4983217650),(626,0,0xa4983217605),(628,0,0xa4983217065)]

def c11_5_start2 : List (ℕ × ℕ × ℕ) :=
  [(632,0,0xa4983210765),(647,0,0xa4938765210),(651,0,0xa4938762510),(653,0,0xa4938762150),(654,0,0xa4938762105),(659,0,0xa4938726510),(661,0,0xa4938726150),(662,0,0xa4938726105),(665,0,0xa4938721650),(666,0,0xa4938721605),(668,0,0xa4938721065),(675,0,0xa4938276510),(677,0,0xa4938276150),(678,0,0xa4938276105),(681,0,0xa4938271650),(682,0,0xa4938271605),(684,0,0xa4938271065),(689,0,0xa4938217650),(690,0,0xa4938217605),(692,0,0xa4938217065),(696,0,0xa4938210765),(707,0,0xa4932876510),(709,0,0xa4932876150),(710,0,0xa4932876105),(713,0,0xa4932871650),(714,0,0xa4932871605),(716,0,0xa4932871065),(721,0,0xa4932817650),(722,0,0xa4932817605),(724,0,0xa4932817065),(728,0,0xa4932810765),(737,0,0xa4932187650),(738,0,0xa4932187605),(740,0,0xa4932187065),(744,0,0xa4932180765),(752,0,0xa4932108765),(775,0,0xa4398765210),(779,0,0xa4398762510),(781,0,0xa4398762150),(782,0,0xa4398762105),(787,0,0xa4398726510),(789,0,0xa4398726150),(790,0,0xa4398726105),(793,0,0xa4398721650),(794,0,0xa4398721605),(796,0,0xa4398721065),(803,0,0xa4398276510),(805,0,0xa4398276150),(806,0,0xa4398276105),(809,0,0xa4398271650),(810,0,0xa4398271605),(812,0,0xa4398271065),(817,0,0xa4398217650),(818,0,0xa4398217605),(820,0,0xa4398217065),(824,0,0xa4398210765),(835,0,0xa4392876510),(837,0,0xa4392876150),(838,0,0xa4392876105),(841,0,0xa4392871650),(842,0,0xa4392871605),(844,0,0xa4392871065),(849,0,0xa4392817650),(850,0,0xa4392817605),(852,0,0xa4392817065),(856,0,0xa4392810765),(865,0,0xa4392187650),(866,0,0xa4392187605),(868,0,0xa4392187065),(872,0,0xa4392180765),(880,0,0xa4392108765),(899,0,0xa4329876510),(901,0,0xa4329876150),(902,0,0xa4329876105),(905,0,0xa4329871650),(906,0,0xa4329871605),(908,0,0xa4329871065),(913,0,0xa4329817650),(914,0,0xa4329817605),(916,0,0xa4329817065)]

def c11_5_start3 : List (ℕ × ℕ × ℕ) :=
  [(920,0,0xa4329810765),(929,0,0xa4329187650),(930,0,0xa4329187605),(932,0,0xa4329187065),(936,0,0xa4329180765),(944,0,0xa4329108765),(961,0,0xa4321987650),(962,0,0xa4321987605),(964,0,0xa4321987065),(968,0,0xa4321980765),(976,0,0xa4321908765),(992,0,0xa4321098765),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565)]

def c11_5_start4 : List (ℕ × ℕ × ℕ) :=
  [(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080)]

def c11_5_start5 : List (ℕ × ℕ × ℕ) :=
  [(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

def c11_5_pre : List E19Cert.Row :=
  [⟨[31],0,c11_5_pre0e0 ++ c11_5_pre0e1 ++ c11_5_pre0e2 ++ c11_5_pre0e3⟩,⟨[79,112],0,c11_5_pre1e0 ++ c11_5_pre1e1 ++ c11_5_pre1e2⟩,⟨[31,224],0,c11_5_pre2e0 ++ c11_5_pre2e1⟩,⟨[143,240],0,c11_5_pre3e0 ++ c11_5_pre3e1⟩,⟨[31,480],0,c11_5_pre4e0⟩,⟨[271,496],0,c11_5_pre5e0⟩,⟨[31,992],0,c11_5_pre6e0⟩]

def c11_5_start : List (ℕ × ℕ × ℕ) :=
  c11_5_start0 ++ c11_5_start1 ++ c11_5_start2 ++ c11_5_start3 ++ c11_5_start4 ++ c11_5_start5

def c11_5_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1039,1136,1920],0x439a816257649a693215759a17a624625083,[]⟩ tl) ⟨[527,112,896],0x9275183a6437278360919610423a612520a79a0548,[]⟩ tl) ⟨[47,560,960],0x3012587a49907871a59205273447815a49206a6,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[583,1144,1920],0xa103a0659423a194532a74607716789,[]⟩ tl) ⟨[583,120,896],0x19a685472363aa5486025923846a31178517709,[]⟩ tl)) ⟨[151,280,480],0x9a821647537258410a61345a98717346aa27089,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[527,1136,1920],0x85215311825639845139aa267275660a3094,[]⟩ tl) ⟨[1039,112,1920],0x65a4a61905579806a8315a74a21961282847203,[]⟩ tl) ⟨[1063,56,1984],0x588235a907524858476a4398761040121a3,[]⟩ (E19B.Tree.node tl ⟨[143,240,1792],0x1047896237241a068263901aa851513726a8594,[]⟩ tl))) ⟨[295,56,448],0x902754183a731a5046236694a500a23456015a3879,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1039,240,1792],0x786297a46132167028a3a520590180957a68534,[]⟩ tl) ⟨[271,560,960],0x21896054734169a8419637378a510798a946052,[]⟩ tl) ⟨[527,560,960],0x12698347a505a149215a30a2360493517968742,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[527,1264,1792],0x8a1620a1169824a5a849593865233054377,[]⟩ tl) ⟨[295,568,960],0x1823a967452a35a380a1610487a324581970,[]⟩ tl)) ⟨[79,112,896],0x9763a02814436a15221a463514735a862808921057,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1159,248,1792],0x1528a49732651365978aa768a4318627009,[]⟩ tl) ⟨[527,1072,1984],0x98a67027a49806174aa2457186393914352,[]⟩ tl) ⟨[1039,1072,1984],0x27a609640927a340163a174294755261803,[]⟩ (E19B.Tree.node tl ⟨[79,1136,1920],0x7309194a738857169a743956031a28925264,[]⟩ tl)))) ⟨[87,152,224],0x3847950a6112a74605896a734257301143065728a9,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[271,624,896],0x150234679a235731212856a9a5464a653971408,[]⟩ tl) ⟨[31,608,896],0x87326914505207901a5893508a9121874a79a25436,[]⟩ tl) ⟨[279,536,992],0x934a678125436009a6357314357a06418a9,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[1039,1264,1792],0x453a18965a178349a783297175a83154260,[]⟩ tl) ⟨[79,624,896],0x469a5287316879125048a68410a23164a917305,[]⟩ tl)) ⟨[271,304,448],0x36a75418919287365402a378437061159389405a2,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[327,632,896],0x3a08679425274763529736aa38152516809,[]⟩ tl) ⟨[31,1120,1920],0x573624a35604530987036a87987695791281a4,[]⟩ tl) ⟨[47,1072,1984],0x257898a70461095a52761047982154a6303,[]⟩ (E19B.Tree.node tl ⟨[1095,120,1920],0x7302105a37321a784402765349656a349981,[]⟩ tl))) ⟨[47,304,448],0x6a107293582748305a94713a8503425319aa941606,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[31,1248,1792],0x859a7507614897915a846a061447a613905a322,[]⟩ tl) ⟨[31,224,1792],0x12495676597231442135698a7285948a68645aa30,[]⟩ tl) ⟨[79,112,1920],0x507629432140762407915154276391a73a52868,[]⟩ (E19B.Tree.node tl ⟨[527,624,896],0x48062319a505974169458763a18490314a08a72,[]⟩ tl)) ⟨[551,56,960],0x837241056a65678a123862455417833594379a0,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[143,1264,1792],0x91589625841361a72589a89513606a02047,[]⟩ tl) ⟨[167,312,448],0x5a027498618694230a7523a1618350638a42709,[]⟩ tl) ⟨[143,304,448],0x768925134a014a8952351a850836a103096a961247,[]⟩ (E19B.Tree.node tl ⟨[551,1080,1984],0x4625a542a73a267156975a163a354809,[]⟩ tl)))))

set_option maxHeartbeats 8000000 in
theorem chk_c11_5_pre : c11_5_pre.all (E19C.preQ 11 5 2 [1,1] c11_5_pre c11_5_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c11_5_start : E19C.startP 11 5 c11_5_pre c11_5_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c11_5_T : c11_5_T.all (E19C.rowT 11) = true := by
  decide +kernel

def c11_6_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(193,1,0xa9865432107),(194,1,0xa9865432170),(196,1,0xa9865432710),(200,1,0xa9865437210),(208,1,0xa9865473210),(224,1,0xa9865743210),(321,1,0xa9685432107),(322,1,0xa9685432170),(324,1,0xa9685432710),(328,1,0xa9685437210),(336,1,0xa9685473210),(352,1,0xa9685743210),(385,1,0xa9658432107),(386,1,0xa9658432170),(388,1,0xa9658432710),(392,1,0xa9658437210),(400,1,0xa9658473210),(416,1,0xa9658743210),(448,2,0xa9876543210),(449,3,0xa9765432108),(450,3,0xa9765432180),(452,3,0xa9765432810),(456,3,0xa9765438210),(464,3,0xa9765483210),(480,3,0xa9765843210),(577,1,0xa6985432107),(578,1,0xa6985432170),(580,1,0xa6985432710),(584,1,0xa6985437210),(592,1,0xa6985473210),(608,1,0xa6985743210),(641,1,0xa6958432107),(642,1,0xa6958432170),(644,1,0xa6958432710),(648,1,0xa6958437210),(656,1,0xa6958473210),(672,1,0xa6958743210),(704,2,0xa8976543210),(705,3,0xa7965432108),(706,3,0xa7965432180),(708,3,0xa7965432810),(712,3,0xa7965438210),(720,3,0xa7965483210),(736,3,0xa7965843210),(769,1,0xa6598432107),(770,1,0xa6598432170),(772,1,0xa6598432710),(776,1,0xa6598437210),(784,1,0xa6598473210),(800,1,0xa6598743210),(832,2,0xa8796543210),(833,3,0xa7695432108),(834,3,0xa7695432180),(836,3,0xa7695432810),(840,3,0xa7695438210),(848,3,0xa7695483210),(864,3,0xa7695843210),(896,2,0xa8769543210),(897,3,0xa7659432108),(898,3,0xa7659432180),(900,3,0xa7659432810),(904,3,0xa7659438210),(912,3,0xa7659483210),(928,3,0xa7659843210),(960,4,0xa9876543210),(961,5,0xa8765432109),(962,5,0xa8765432190),(964,5,0xa8765432910),(968,5,0xa8765439210),(976,5,0xa8765493210),(992,5,0xa8765943210),(1089,1,7325155008775),(1090,1,7325155008880),(1092,1,7325155010320),(1096,1,7325155029520),(1104,1,7325155275280),(1120,1,7325158224400),(1153,1,7324400034055),(1154,1,7324400034160),(1156,1,7324400035600)]

def c11_6_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(1160,1,7324400054800),(1168,1,7324400300560),(1184,1,7324403249680),(1216,2,9523927724560),(1217,3,8424129765640),(1218,3,8424129765760),(1220,3,8424129767440),(1224,3,8424129790480),(1232,3,8424130097680),(1248,3,8424134029840),(1281,1,7308293906695),(1282,1,7308293906800),(1284,1,7308293908240),(1288,1,7308293927440),(1296,1,7308294173200),(1312,1,7308297122320),(1344,2,9515874660880),(1345,3,8412050170120),(1346,3,8412050170240),(1348,3,8412050171920),(1352,3,8412050194960),(1360,3,8412050502160),(1376,3,8412054434320),(1408,2,9515119686160),(1409,3,8411043537160),(1410,3,8411043537280),(1412,3,8411043538960),(1416,3,8411043562000),(1424,3,8411043869200),(1440,3,8411047801360),(1472,4,0x9a876543210),(1473,5,9515051458825),(1474,5,9515051458960),(1476,5,9515051460880),(1480,5,9515051487760),(1488,5,9515051856400),(1504,5,9515056771600),(1537,1,6986171359495),(1538,1,6986171359600),(1540,1,6986171361040),(1544,1,6986171380240),(1552,1,6986171626000),(1568,1,6986174575120),(1600,2,9322601132560),(1601,3,8154352132360),(1602,3,8154352132480),(1604,3,8154352134160),(1608,3,8154352157200),(1616,3,8154352464400),(1632,3,8154356396560),(1664,2,9321846157840),(1665,3,8153345499400),(1666,3,8153345499520),(1668,3,8153345501200),(1672,3,8153345524240),(1680,3,8153345831440),(1696,3,8153349763600),(1728,4,0x98a76543210),(1729,5,9321777930505),(1730,5,9321777930640),(1732,5,9321777932560),(1736,5,9321777959440),(1744,5,9321778328080),(1760,5,9321783243280),(1792,2,9305740030480),(1793,3,8133212840200),(1794,3,8133212840320),(1796,3,8133212842000),(1800,3,8133212865040),(1808,3,8133213172240),(1824,3,8133217104400),(1856,4,0x987a6543210),(1857,5,9305671803145),(1858,5,9305671803280),(1860,5,9305671805200),(1864,5,9305671832080),(1872,5,9305672200720),(1888,5,9305677115920),(1920,4,0x9876a543210),(1921,5,9304413511945)]

def c11_6_pre0e2 : List (ℕ × ℕ × ℕ) :=
  [(1922,5,9304413512080),(1924,5,9304413514000),(1928,5,9304413540880),(1936,5,9304413909520),(1952,5,9304418824720),(1984,6,0xa9876543210),(1985,7,0x9876543210a),(1986,7,0x987654321a0),(1988,7,0x98765432a10),(1992,7,0x9876543a210),(2000,7,0x987654a3210),(2016,7,0x98765a43210)]

def c11_6_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(289,0,0xa9654832107),(290,0,0xa9654832170),(292,0,0xa9654832710),(296,0,0xa9654837210),(304,0,0xa9654873210),(321,0,0xa9658432107),(322,0,0xa9658432170),(324,0,0xa9658432710),(328,0,0xa9658437210),(336,0,0xa9658473210),(545,0,0xa6954832107),(546,0,0xa6954832170),(548,0,0xa6954832710),(552,0,0xa6954837210),(560,0,0xa6954873210),(577,0,0xa6958432107),(578,0,0xa6958432170),(580,0,0xa6958432710),(584,0,0xa6958437210),(592,0,0xa6958473210),(769,1,0xa8765432109),(770,1,0xa8765432190),(772,1,0xa8765432910),(776,1,0xa8765439210),(784,1,0xa8765493210),(800,2,0xa8765943210),(801,3,0xa7654932108),(802,3,0xa7654932180),(804,3,0xa7654932810),(808,3,0xa7654938210),(816,3,0xa7654983210),(832,2,0xa8769543210),(833,3,0xa7659432108),(834,3,0xa7659432180),(836,3,0xa7659432810),(840,3,0xa7659438210),(848,3,0xa7659483210),(896,4,0xa8796543210),(1057,0,7324337119495),(1058,0,7324337119600),(1060,0,7324337121040),(1064,0,7324337140240),(1072,0,7324337386000),(1089,0,7324400034055),(1090,0,7324400034160),(1092,0,7324400035600),(1096,0,7324400054800),(1104,0,7324400300560),(1281,1,9515051458825),(1282,1,9515051458960),(1284,1,9515051460880),(1288,1,9515051487760),(1296,1,9515051856400),(1312,2,9515056771600),(1313,3,8410964893960),(1314,3,8410964894080),(1316,3,8410964895760),(1320,3,8410964918800),(1328,3,8410965226000),(1344,2,9515119686160),(1345,3,8411043537160),(1346,3,8411043537280),(1348,3,8411043538960),(1352,3,8411043562000),(1360,3,8411043869200),(1408,4,9515874660880),(1537,1,9321777930505),(1538,1,9321777930640),(1540,1,9321777932560),(1544,1,9321777959440),(1552,1,9321778328080),(1568,2,9321783243280),(1569,3,8153266856200),(1570,3,8153266856320),(1572,3,8153266858000),(1576,3,8153266881040),(1584,3,8153267188240),(1600,2,9321846157840),(1601,3,8153345499400),(1602,3,8153345499520)]

def c11_6_pre1e1 : List (ℕ × ℕ × ℕ) :=
  [(1604,3,8153345501200),(1608,3,8153345524240),(1616,3,8153345831440),(1664,4,9322601132560),(1792,5,0xa9876543210),(1793,6,0x9876543210a),(1794,6,0x987654321a0),(1796,6,0x98765432a10),(1800,6,0x9876543a210),(1808,6,0x987654a3210),(1824,7,0x98765a43210),(1825,8,9304319140105),(1826,8,9304319140240),(1828,8,9304319142160),(1832,8,9304319169040),(1840,8,9304319537680),(1856,7,0x9876a543210),(1857,8,9304413511945),(1858,8,9304413512080),(1860,8,9304413514000),(1864,8,9304413540880),(1872,8,9304413909520),(1920,9,0x987a6543210)]

def c11_6_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(577,10,0xa7659432108),(578,10,0xa7659432180),(580,10,0xa7659432810),(584,10,0xa7659438210),(592,10,0xa7659483210),(608,10,0xa7659843210),(641,10,0xa7695432108),(642,10,0xa7695432180),(644,10,0xa7695432810),(648,10,0xa7695438210),(656,10,0xa7695483210),(672,10,0xa7695843210),(769,10,0xa7965432108),(770,10,0xa7965432180),(772,10,0xa7965432810),(776,10,0xa7965438210),(784,10,0xa7965483210),(800,10,0xa7965843210),(1089,10,8411043537160),(1090,10,8411043537280),(1092,10,8411043538960),(1096,10,8411043562000),(1104,10,8411043869200),(1120,10,8411047801360),(1153,10,8412050170120),(1154,10,8412050170240),(1156,10,8412050171920),(1160,10,8412050194960),(1168,10,8412050502160),(1184,10,8412054434320),(1281,10,8424129765640),(1282,10,8424129765760),(1284,10,8424129767440),(1288,10,8424129790480),(1296,10,8424130097680),(1312,10,8424134029840),(1537,11,0x9876543210a),(1538,11,0x987654321a0),(1540,11,0x98765432a10),(1544,11,0x9876543a210),(1552,11,0x987654a3210),(1568,11,0x98765a43210),(1600,12,0x9876a543210),(1601,13,9304413511945),(1602,13,9304413512080),(1604,13,9304413514000),(1608,13,9304413540880),(1616,13,9304413909520),(1632,13,9304418824720),(1664,12,0x987a6543210),(1665,13,9305671803145),(1666,13,9305671803280),(1668,13,9305671805200),(1672,13,9305671832080),(1680,13,9305672200720),(1696,13,9305677115920),(1792,12,0x98a76543210),(1793,13,9321777930505),(1794,13,9321777930640),(1796,13,9321777932560),(1800,13,9321777959440),(1808,13,9321778328080),(1824,13,9321783243280)]

def c11_6_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(545,14,0xa7654932108),(546,14,0xa7654932180),(548,14,0xa7654932810),(552,14,0xa7654938210),(560,14,0xa7654983210),(577,14,0xa7659432108),(578,14,0xa7659432180),(580,14,0xa7659432810),(584,14,0xa7659438210),(592,14,0xa7659483210),(641,14,0xa7695432108),(642,14,0xa7695432180),(644,14,0xa7695432810),(648,14,0xa7695438210),(656,14,0xa7695483210),(1057,14,8410964893960),(1058,14,8410964894080),(1060,14,8410964895760),(1064,14,8410964918800),(1072,14,8410965226000),(1089,14,8411043537160),(1090,14,8411043537280),(1092,14,8411043538960),(1096,14,8411043562000),(1104,14,8411043869200),(1153,14,8412050170120),(1154,14,8412050170240),(1156,14,8412050171920),(1160,14,8412050194960),(1168,14,8412050502160),(1537,15,0x9876543210a),(1538,15,0x987654321a0),(1540,15,0x98765432a10),(1544,15,0x9876543a210),(1552,15,0x987654a3210),(1568,16,0x98765a43210),(1569,17,9304319140105),(1570,17,9304319140240),(1572,17,9304319142160),(1576,17,9304319169040),(1584,17,9304319537680),(1600,16,0x9876a543210),(1601,17,9304413511945),(1602,17,9304413512080),(1604,17,9304413514000),(1608,17,9304413540880),(1616,17,9304413909520),(1664,16,0x987a6543210),(1665,17,9305671803145),(1666,17,9305671803280),(1668,17,9305671805200),(1672,17,9305671832080),(1680,17,9305672200720),(1792,18,0x98a76543210)]

def c11_6_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(1089,19,9304413511945),(1090,19,9304413512080),(1092,19,9304413514000),(1096,19,9304413540880),(1104,19,9304413909520),(1120,19,9304418824720),(1153,19,9305671803145),(1154,19,9305671803280),(1156,19,9305671805200),(1160,19,9305671832080),(1168,19,9305672200720),(1184,19,9305677115920),(1281,19,9321777930505),(1282,19,9321777930640),(1284,19,9321777932560),(1288,19,9321777959440),(1296,19,9321778328080),(1312,19,9321783243280),(1537,19,9515051458825),(1538,19,9515051458960),(1540,19,9515051460880),(1544,19,9515051487760),(1552,19,9515051856400),(1568,19,9515056771600)]

def c11_6_pre5e0 : List (ℕ × ℕ × ℕ) :=
  [(1057,20,9304319140105),(1058,20,9304319140240),(1060,20,9304319142160),(1064,20,9304319169040),(1072,20,9304319537680),(1089,20,9304413511945),(1090,20,9304413512080),(1092,20,9304413514000),(1096,20,9304413540880),(1104,20,9304413909520),(1153,20,9305671803145),(1154,20,9305671803280),(1156,20,9305671805200),(1160,20,9305671832080),(1168,20,9305672200720),(1281,20,9321777930505),(1282,20,9321777930640),(1284,20,9321777932560),(1288,20,9321777959440),(1296,20,9321778328080)]

def c11_6_start0 : List (ℕ × ℕ × ℕ) :=
  [(63,0,0xa9876543210),(95,0,0xa9875643210),(111,0,0xa9875463210),(119,0,0xa9875436210),(123,0,0xa9875432610),(125,0,0xa9875432160),(126,0,0xa9875432106),(159,0,0xa9857643210),(175,0,0xa9857463210),(183,0,0xa9857436210),(187,0,0xa9857432610),(189,0,0xa9857432160),(190,0,0xa9857432106),(207,0,0xa9854763210),(215,0,0xa9854736210),(219,0,0xa9854732610),(221,0,0xa9854732160),(222,0,0xa9854732106),(231,0,0xa9854376210),(235,0,0xa9854372610),(237,0,0xa9854372160),(238,0,0xa9854372106),(243,0,0xa9854327610),(245,0,0xa9854327160),(246,0,0xa9854327106),(249,0,0xa9854321760),(250,0,0xa9854321706),(252,0,0xa9854321076),(287,0,0xa9587643210),(303,0,0xa9587463210),(311,0,0xa9587436210),(315,0,0xa9587432610),(317,0,0xa9587432160),(318,0,0xa9587432106),(335,0,0xa9584763210),(343,0,0xa9584736210),(347,0,0xa9584732610),(349,0,0xa9584732160),(350,0,0xa9584732106),(359,0,0xa9584376210),(363,0,0xa9584372610),(365,0,0xa9584372160),(366,0,0xa9584372106),(371,0,0xa9584327610),(373,0,0xa9584327160),(374,0,0xa9584327106),(377,0,0xa9584321760),(378,0,0xa9584321706),(380,0,0xa9584321076),(399,0,0xa9548763210),(407,0,0xa9548736210),(411,0,0xa9548732610),(413,0,0xa9548732160),(414,0,0xa9548732106),(423,0,0xa9548376210),(427,0,0xa9548372610),(429,0,0xa9548372160),(430,0,0xa9548372106),(435,0,0xa9548327610),(437,0,0xa9548327160),(438,0,0xa9548327106),(441,0,0xa9548321760),(442,0,0xa9548321706),(444,0,0xa9548321076),(455,0,0xa9543876210),(459,0,0xa9543872610),(461,0,0xa9543872160),(462,0,0xa9543872106),(467,0,0xa9543827610),(469,0,0xa9543827160),(470,0,0xa9543827106),(473,0,0xa9543821760),(474,0,0xa9543821706),(476,0,0xa9543821076),(483,0,0xa9543287610),(485,0,0xa9543287160),(486,0,0xa9543287106),(489,0,0xa9543281760),(490,0,0xa9543281706),(492,0,0xa9543281076)]

def c11_6_start1 : List (ℕ × ℕ × ℕ) :=
  [(497,0,0xa9543218760),(498,0,0xa9543218706),(500,0,0xa9543218076),(504,0,0xa9543210876),(543,0,0xa5987643210),(559,0,0xa5987463210),(567,0,0xa5987436210),(571,0,0xa5987432610),(573,0,0xa5987432160),(574,0,0xa5987432106),(591,0,0xa5984763210),(599,0,0xa5984736210),(603,0,0xa5984732610),(605,0,0xa5984732160),(606,0,0xa5984732106),(615,0,0xa5984376210),(619,0,0xa5984372610),(621,0,0xa5984372160),(622,0,0xa5984372106),(627,0,0xa5984327610),(629,0,0xa5984327160),(630,0,0xa5984327106),(633,0,0xa5984321760),(634,0,0xa5984321706),(636,0,0xa5984321076),(655,0,0xa5948763210),(663,0,0xa5948736210),(667,0,0xa5948732610),(669,0,0xa5948732160),(670,0,0xa5948732106),(679,0,0xa5948376210),(683,0,0xa5948372610),(685,0,0xa5948372160),(686,0,0xa5948372106),(691,0,0xa5948327610),(693,0,0xa5948327160),(694,0,0xa5948327106),(697,0,0xa5948321760),(698,0,0xa5948321706),(700,0,0xa5948321076),(711,0,0xa5943876210),(715,0,0xa5943872610),(717,0,0xa5943872160),(718,0,0xa5943872106),(723,0,0xa5943827610),(725,0,0xa5943827160),(726,0,0xa5943827106),(729,0,0xa5943821760),(730,0,0xa5943821706),(732,0,0xa5943821076),(739,0,0xa5943287610),(741,0,0xa5943287160),(742,0,0xa5943287106),(745,0,0xa5943281760),(746,0,0xa5943281706),(748,0,0xa5943281076),(753,0,0xa5943218760),(754,0,0xa5943218706),(756,0,0xa5943218076),(760,0,0xa5943210876),(783,0,0xa5498763210),(791,0,0xa5498736210),(795,0,0xa5498732610),(797,0,0xa5498732160),(798,0,0xa5498732106),(807,0,0xa5498376210),(811,0,0xa5498372610),(813,0,0xa5498372160),(814,0,0xa5498372106),(819,0,0xa5498327610),(821,0,0xa5498327160),(822,0,0xa5498327106),(825,0,0xa5498321760),(826,0,0xa5498321706),(828,0,0xa5498321076),(839,0,0xa5493876210),(843,0,0xa5493872610),(845,0,0xa5493872160),(846,0,0xa5493872106),(851,0,0xa5493827610)]

def c11_6_start2 : List (ℕ × ℕ × ℕ) :=
  [(853,0,0xa5493827160),(854,0,0xa5493827106),(857,0,0xa5493821760),(858,0,0xa5493821706),(860,0,0xa5493821076),(867,0,0xa5493287610),(869,0,0xa5493287160),(870,0,0xa5493287106),(873,0,0xa5493281760),(874,0,0xa5493281706),(876,0,0xa5493281076),(881,0,0xa5493218760),(882,0,0xa5493218706),(884,0,0xa5493218076),(888,0,0xa5493210876),(903,0,0xa5439876210),(907,0,0xa5439872610),(909,0,0xa5439872160),(910,0,0xa5439872106),(915,0,0xa5439827610),(917,0,0xa5439827160),(918,0,0xa5439827106),(921,0,0xa5439821760),(922,0,0xa5439821706),(924,0,0xa5439821076),(931,0,0xa5439287610),(933,0,0xa5439287160),(934,0,0xa5439287106),(937,0,0xa5439281760),(938,0,0xa5439281706),(940,0,0xa5439281076),(945,0,0xa5439218760),(946,0,0xa5439218706),(948,0,0xa5439218076),(952,0,0xa5439210876),(963,0,0xa5432987610),(965,0,0xa5432987160),(966,0,0xa5432987106),(969,0,0xa5432981760),(970,0,0xa5432981706),(972,0,0xa5432981076),(977,0,0xa5432918760),(978,0,0xa5432918706),(980,0,0xa5432918076),(984,0,0xa5432910876),(993,0,0xa5432198760),(994,0,0xa5432198706),(996,0,0xa5432198076),(1000,0,0xa5432190876),(1008,0,0xa5432109876),(1055,0,6225679102480),(1071,0,6225677136400),(1079,0,6225676952080),(1083,0,6225676936720),(1085,0,6225676935520),(1086,0,6225676935430),(1103,0,6225629950480),(1111,0,6225629766160),(1115,0,6225629750800),(1117,0,6225629749600),(1118,0,6225629749510),(1127,0,6225625834000),(1131,0,6225625818640),(1133,0,6225625817440),(1134,0,6225625817350),(1139,0,6225625511440),(1141,0,6225625510240),(1142,0,6225625510150),(1145,0,6225625487200),(1146,0,6225625487110),(1148,0,6225625485430),(1167,0,6224623317520),(1175,0,6224623133200),(1179,0,6224623117840),(1181,0,6224623116640),(1182,0,6224623116550),(1191,0,6224619201040),(1195,0,6224619185680),(1197,0,6224619184480),(1198,0,6224619184390)]

def c11_6_start3 : List (ℕ × ℕ × ℕ) :=
  [(1203,0,6224618878480),(1205,0,6224618877280),(1206,0,6224618877190),(1209,0,6224618854240),(1210,0,6224618854150),(1212,0,6224618852470),(1223,0,6224540557840),(1227,0,6224540542480),(1229,0,6224540541280),(1230,0,6224540541190),(1235,0,6224540235280),(1237,0,6224540234080),(1238,0,6224540233990),(1241,0,6224540211040),(1242,0,6224540210950),(1244,0,6224540209270),(1251,0,6224534337040),(1253,0,6224534335840),(1254,0,6224534335750),(1257,0,6224534312800),(1258,0,6224534312710),(1260,0,6224534311030),(1265,0,6224533882720),(1266,0,6224533882630),(1268,0,6224533880950),(1272,0,6224533850230),(1295,0,6204490658320),(1303,0,6204490474000),(1307,0,6204490458640),(1309,0,6204490457440),(1310,0,6204490457350),(1319,0,6204486541840),(1323,0,6204486526480),(1325,0,6204486525280),(1326,0,6204486525190),(1331,0,6204486219280),(1333,0,6204486218080),(1334,0,6204486217990),(1337,0,6204486195040),(1338,0,6204486194950),(1340,0,6204486193270),(1351,0,6204407898640),(1355,0,6204407883280),(1357,0,6204407882080),(1358,0,6204407881990),(1363,0,6204407576080),(1365,0,6204407574880),(1366,0,6204407574790),(1369,0,6204407551840),(1370,0,6204407551750),(1372,0,6204407550070),(1379,0,6204401677840),(1381,0,6204401676640),(1382,0,6204401676550),(1385,0,6204401653600),(1386,0,6204401653510),(1388,0,6204401651830),(1393,0,6204401223520),(1394,0,6204401223430),(1396,0,6204401221750),(1400,0,6204401191030),(1415,0,6202897949200),(1419,0,6202897933840),(1421,0,6202897932640),(1422,0,6202897932550),(1427,0,6202897626640),(1429,0,6202897625440),(1430,0,6202897625350),(1433,0,6202897602400),(1434,0,6202897602310),(1436,0,6202897600630),(1443,0,6202891728400),(1445,0,6202891727200),(1446,0,6202891727110),(1449,0,6202891704160),(1450,0,6202891704070),(1452,0,6202891702390),(1457,0,6202891274080),(1458,0,6202891273990),(1460,0,6202891272310)]

def c11_6_start4 : List (ℕ × ℕ × ℕ) :=
  [(1464,0,6202891241590),(1475,0,6202781627920),(1477,0,6202781626720),(1478,0,6202781626630),(1481,0,6202781603680),(1482,0,6202781603590),(1484,0,6202781601910),(1489,0,6202781173600),(1490,0,6202781173510),(1492,0,6202781171830),(1496,0,6202781141110),(1505,0,6202773309280),(1506,0,6202773309190),(1508,0,6202773307510),(1512,0,6202773276790),(1520,0,6202772723830),(1551,0,5817943601680),(1559,0,5817943417360),(1563,0,5817943402000),(1565,0,5817943400800),(1566,0,5817943400710),(1575,0,5817939485200),(1579,0,5817939469840),(1581,0,5817939468640),(1582,0,5817939468550),(1587,0,5817939162640),(1589,0,5817939161440),(1590,0,5817939161350),(1593,0,5817939138400),(1594,0,5817939138310),(1596,0,5817939136630),(1607,0,5817860842000),(1611,0,5817860826640),(1613,0,5817860825440),(1614,0,5817860825350),(1619,0,5817860519440),(1621,0,5817860518240),(1622,0,5817860518150),(1625,0,5817860495200),(1626,0,5817860495110),(1628,0,5817860493430),(1635,0,5817854621200),(1637,0,5817854620000),(1638,0,5817854619910),(1641,0,5817854596960),(1642,0,5817854596870),(1644,0,5817854595190),(1649,0,5817854166880),(1650,0,5817854166790),(1652,0,5817854165110),(1656,0,5817854134390),(1671,0,5816350892560),(1675,0,5816350877200),(1677,0,5816350876000),(1678,0,5816350875910),(1683,0,5816350570000),(1685,0,5816350568800),(1686,0,5816350568710),(1689,0,5816350545760),(1690,0,5816350545670),(1692,0,5816350543990),(1699,0,5816344671760),(1701,0,5816344670560),(1702,0,5816344670470),(1705,0,5816344647520),(1706,0,5816344647430),(1708,0,5816344645750),(1713,0,5816344217440),(1714,0,5816344217350),(1716,0,5816344215670),(1720,0,5816344184950),(1731,0,5816234571280),(1733,0,5816234570080),(1734,0,5816234569990),(1737,0,5816234547040),(1738,0,5816234546950),(1740,0,5816234545270),(1745,0,5816234116960),(1746,0,5816234116870),(1748,0,5816234115190)]

def c11_6_start5 : List (ℕ × ℕ × ℕ) :=
  [(1752,0,5816234084470),(1761,0,5816226252640),(1762,0,5816226252550),(1764,0,5816226250870),(1768,0,5816226220150),(1776,0,5816225667190),(1799,0,5788165169680),(1803,0,5788165154320),(1805,0,5788165153120),(1806,0,5788165153030),(1811,0,5788164847120),(1813,0,5788164845920),(1814,0,5788164845830),(1817,0,5788164822880),(1818,0,5788164822790),(1820,0,5788164821110),(1827,0,5788158948880),(1829,0,5788158947680),(1830,0,5788158947590),(1833,0,5788158924640),(1834,0,5788158924550),(1836,0,5788158922870),(1841,0,5788158494560),(1842,0,5788158494470),(1844,0,5788158492790),(1848,0,5788158462070),(1859,0,5788048848400),(1861,0,5788048847200),(1862,0,5788048847110),(1865,0,5788048824160),(1866,0,5788048824070),(1868,0,5788048822390),(1873,0,5788048394080),(1874,0,5788048393990),(1876,0,5788048392310),(1880,0,5788048361590),(1889,0,5788040529760),(1890,0,5788040529670),(1892,0,5788040527990),(1896,0,5788040497270),(1904,0,5788039944310),(1923,0,5786035582480),(1925,0,5786035581280),(1926,0,5786035581190),(1929,0,5786035558240),(1930,0,5786035558150),(1932,0,5786035556470),(1937,0,5786035128160),(1938,0,5786035128070),(1940,0,5786035126390),(1944,0,5786035095670),(1953,0,5786027263840),(1954,0,5786027263750),(1956,0,5786027262070),(1960,0,5786027231350),(1968,0,5786026678390),(1985,0,5785885706080),(1986,0,5785885705990),(1988,0,5785885704310),(1992,0,5785885673590),(2000,0,5785885120630),(2016,0,5785875290230)]

def c11_6_pre : List E19Cert.Row :=
  [⟨[63],0,c11_6_pre0e0 ++ c11_6_pre0e1 ++ c11_6_pre0e2⟩,⟨[159,224],0,c11_6_pre1e0 ++ c11_6_pre1e1⟩,⟨[63,448],0,c11_6_pre2e0⟩,⟨[287,480],0,c11_6_pre3e0⟩,⟨[63,960],0,c11_6_pre4e0⟩,⟨[543,992],0,c11_6_pre5e0⟩,⟨[63,1984],0,[]⟩,⟨[1055,2016],0,[]⟩]

def c11_6_start : List (ℕ × ℕ × ℕ) :=
  c11_6_start0 ++ c11_6_start1 ++ c11_6_start2 ++ c11_6_start3 ++ c11_6_start4 ++ c11_6_start5

def c11_6_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1167,240,1792],0x96572a4695818594736a17518948a07032,[]⟩ tl) ⟨[95,1120,1920],0x4120603a41788452017412675a79a20953,[]⟩ tl) ⟨[303,560,960],0x5764201893034a4a85401862517a972916,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[543,1248,1792],0x905414251945762aa82657540629780833,[]⟩ tl) ⟨[1055,224,1792],0x7362a3758965906732aa69018061229578144,[]⟩ tl)) ⟨[591,112,896],0x81574396a25a095a243a2403896a377906681,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[591,1136,1920],0x1657066427103061279a5218a970834,[]⟩ tl) ⟨[1055,1120,1920],0x4a7985562387938954a616748795321a0,[]⟩ tl) ⟨[159,224,1792],0x458a236739548672276835493a82679a34010,[]⟩ (E19B.Tree.node tl ⟨[543,1120,1920],0x5249828150682432715809a765a9147a03,[]⟩ tl))) ⟨[175,304,448],0xa9156702833297681046a288327861a940415,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[159,1248,1792],0x7160202763a18974863211056aa9850534,[]⟩ tl) ⟨[559,1072,1984],0x7420001a38586257352386a8954931,[]⟩ tl) ⟨[543,608,896],0x648971a25052a8976a54762180742690a4013,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[655,1264,1792],0x138a915982a4513a20136502968647,[]⟩ tl) ⟨[63,1216,1792],0x236508358a9467970253465607a2a92830141,[]⟩ tl)) ⟨[95,608,896],0x750619342828a4997468a3847a265a9386150,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1055,1248,1792],0x5a74291373a65489a31629052839605047,[]⟩ tl) ⟨[287,608,896],0x37a02681955264a94374591226a74a9536810,[]⟩ tl) ⟨[1103,112,1920],0x7641a59297a4258a980764632a2936351,[]⟩ (E19B.Tree.node tl ⟨[335,624,896],0x24a6705198901a8291534824206a961637,[]⟩ tl))))

set_option maxHeartbeats 8000000 in
theorem chk_c11_6_pre : c11_6_pre.all (E19C.preQ 11 6 2 [1,1] c11_6_pre c11_6_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c11_6_start : E19C.startP 11 6 c11_6_pre c11_6_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c11_6_T : c11_6_T.all (E19C.rowT 11) = true := by
  decide +kernel

def c12_6_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(193,1,0xba9865432107),(194,1,0xba9865432170),(196,1,0xba9865432710),(200,1,0xba9865437210),(208,1,0xba9865473210),(224,1,0xba9865743210),(321,1,0xba9685432107),(322,1,0xba9685432170),(324,1,0xba9685432710),(328,1,0xba9685437210),(336,1,0xba9685473210),(352,1,0xba9685743210),(385,1,0xba9658432107),(386,1,0xba9658432170),(388,1,0xba9658432710),(392,1,0xba9658437210),(400,1,0xba9658473210),(416,1,0xba9658743210),(448,2,0xba9876543210),(449,3,0xba9765432108),(450,3,0xba9765432180),(452,3,0xba9765432810),(456,3,0xba9765438210),(464,3,0xba9765483210),(480,3,0xba9765843210),(577,1,0xba6985432107),(578,1,0xba6985432170),(580,1,0xba6985432710),(584,1,0xba6985437210),(592,1,0xba6985473210),(608,1,0xba6985743210),(641,1,0xba6958432107),(642,1,0xba6958432170),(644,1,0xba6958432710),(648,1,0xba6958437210),(656,1,0xba6958473210),(672,1,0xba6958743210),(704,2,0xba8976543210),(705,3,0xba7965432108),(706,3,0xba7965432180),(708,3,0xba7965432810),(712,3,0xba7965438210),(720,3,0xba7965483210),(736,3,0xba7965843210),(769,1,0xba6598432107),(770,1,0xba6598432170),(772,1,0xba6598432710),(776,1,0xba6598437210),(784,1,0xba6598473210),(800,1,0xba6598743210),(832,2,0xba8796543210),(833,3,0xba7695432108),(834,3,0xba7695432180),(836,3,0xba7695432810),(840,3,0xba7695438210),(848,3,0xba7695483210),(864,3,0xba7695843210),(896,2,0xba8769543210),(897,3,0xba7659432108),(898,3,0xba7659432180),(900,3,0xba7659432810),(904,3,0xba7659438210),(912,3,0xba7659483210),(928,3,0xba7659843210),(960,4,0xba9876543210),(961,5,0xba8765432109),(962,5,0xba8765432190),(964,5,0xba8765432910),(968,5,0xba8765439210),(976,5,0xba8765493210),(992,5,0xba8765943210),(1089,1,0xb6a985432107),(1090,1,0xb6a985432170),(1092,1,0xb6a985432710),(1096,1,0xb6a985437210),(1104,1,0xb6a985473210),(1120,1,0xb6a985743210),(1153,1,0xb6a958432107),(1154,1,0xb6a958432170),(1156,1,0xb6a958432710)]

def c12_6_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(1160,1,0xb6a958437210),(1168,1,0xb6a958473210),(1184,1,0xb6a958743210),(1216,2,0xb8a976543210),(1217,3,0xb7a965432108),(1218,3,0xb7a965432180),(1220,3,0xb7a965432810),(1224,3,0xb7a965438210),(1232,3,0xb7a965483210),(1248,3,0xb7a965843210),(1281,1,0xb6a598432107),(1282,1,0xb6a598432170),(1284,1,0xb6a598432710),(1288,1,0xb6a598437210),(1296,1,0xb6a598473210),(1312,1,0xb6a598743210),(1344,2,0xb8a796543210),(1345,3,0xb7a695432108),(1346,3,0xb7a695432180),(1348,3,0xb7a695432810),(1352,3,0xb7a695438210),(1360,3,0xb7a695483210),(1376,3,0xb7a695843210),(1408,2,0xb8a769543210),(1409,3,0xb7a659432108),(1410,3,0xb7a659432180),(1412,3,0xb7a659432810),(1416,3,0xb7a659438210),(1424,3,0xb7a659483210),(1440,3,0xb7a659843210),(1472,4,0xb9a876543210),(1473,5,0xb8a765432109),(1474,5,0xb8a765432190),(1476,5,0xb8a765432910),(1480,5,0xb8a765439210),(1488,5,0xb8a765493210),(1504,5,0xb8a765943210),(1537,1,0xb65a98432107),(1538,1,0xb65a98432170),(1540,1,0xb65a98432710),(1544,1,0xb65a98437210),(1552,1,0xb65a98473210),(1568,1,0xb65a98743210),(1600,2,0xb87a96543210),(1601,3,0xb76a95432108),(1602,3,0xb76a95432180),(1604,3,0xb76a95432810),(1608,3,0xb76a95438210),(1616,3,0xb76a95483210),(1632,3,0xb76a95843210),(1664,2,0xb87a69543210),(1665,3,0xb76a59432108),(1666,3,0xb76a59432180),(1668,3,0xb76a59432810),(1672,3,0xb76a59438210),(1680,3,0xb76a59483210),(1696,3,0xb76a59843210),(1728,4,0xb98a76543210),(1729,5,0xb87a65432109),(1730,5,0xb87a65432190),(1732,5,0xb87a65432910),(1736,5,0xb87a65439210),(1744,5,0xb87a65493210),(1760,5,0xb87a65943210),(1792,2,0xb876a9543210),(1793,3,0xb765a9432108),(1794,3,0xb765a9432180),(1796,3,0xb765a9432810),(1800,3,0xb765a9438210),(1808,3,0xb765a9483210),(1824,3,0xb765a9843210),(1856,4,0xb987a6543210),(1857,5,0xb876a5432109),(1858,5,0xb876a5432190),(1860,5,0xb876a5432910),(1864,5,0xb876a5439210),(1872,5,0xb876a5493210),(1888,5,0xb876a5943210),(1920,4,0xb9876a543210),(1921,5,0xb8765a432109)]

def c12_6_pre0e2 : List (ℕ × ℕ × ℕ) :=
  [(1922,5,0xb8765a432190),(1924,5,0xb8765a432910),(1928,5,0xb8765a439210),(1936,5,0xb8765a493210),(1952,5,0xb8765a943210),(1984,6,0xba9876543210),(1985,7,0xb9876543210a),(1986,7,0xb987654321a0),(1988,7,0xb98765432a10),(1992,7,0xb9876543a210),(2000,7,0xb987654a3210),(2016,7,0xb98765a43210),(2113,1,0x6ba985432107),(2114,1,0x6ba985432170),(2116,1,0x6ba985432710),(2120,1,0x6ba985437210),(2128,1,0x6ba985473210),(2144,1,0x6ba985743210),(2177,1,0x6ba958432107),(2178,1,0x6ba958432170),(2180,1,0x6ba958432710),(2184,1,0x6ba958437210),(2192,1,0x6ba958473210),(2208,1,0x6ba958743210),(2240,2,0x8ba976543210),(2241,3,0x7ba965432108),(2242,3,0x7ba965432180),(2244,3,0x7ba965432810),(2248,3,0x7ba965438210),(2256,3,0x7ba965483210),(2272,3,0x7ba965843210),(2305,1,0x6ba598432107),(2306,1,0x6ba598432170),(2308,1,0x6ba598432710),(2312,1,0x6ba598437210),(2320,1,0x6ba598473210),(2336,1,0x6ba598743210),(2368,2,0x8ba796543210),(2369,3,0x7ba695432108),(2370,3,0x7ba695432180),(2372,3,0x7ba695432810),(2376,3,0x7ba695438210),(2384,3,0x7ba695483210),(2400,3,0x7ba695843210),(2432,2,0x8ba769543210),(2433,3,0x7ba659432108),(2434,3,0x7ba659432180),(2436,3,0x7ba659432810),(2440,3,0x7ba659438210),(2448,3,0x7ba659483210),(2464,3,0x7ba659843210),(2496,4,0x9ba876543210),(2497,5,0x8ba765432109),(2498,5,0x8ba765432190),(2500,5,0x8ba765432910),(2504,5,0x8ba765439210),(2512,5,0x8ba765493210),(2528,5,0x8ba765943210),(2561,1,0x6b5a98432107),(2562,1,0x6b5a98432170),(2564,1,0x6b5a98432710),(2568,1,0x6b5a98437210),(2576,1,0x6b5a98473210),(2592,1,0x6b5a98743210),(2624,2,0x8b7a96543210),(2625,3,0x7b6a95432108),(2626,3,0x7b6a95432180),(2628,3,0x7b6a95432810),(2632,3,0x7b6a95438210),(2640,3,0x7b6a95483210),(2656,3,0x7b6a95843210),(2688,2,0x8b7a69543210),(2689,3,0x7b6a59432108),(2690,3,0x7b6a59432180),(2692,3,0x7b6a59432810),(2696,3,0x7b6a59438210),(2704,3,0x7b6a59483210),(2720,3,0x7b6a59843210),(2752,4,0x9b8a76543210),(2753,5,0x8b7a65432109)]

def c12_6_pre0e3 : List (ℕ × ℕ × ℕ) :=
  [(2754,5,0x8b7a65432190),(2756,5,0x8b7a65432910),(2760,5,0x8b7a65439210),(2768,5,0x8b7a65493210),(2784,5,0x8b7a65943210),(2816,2,0x8b76a9543210),(2817,3,0x7b65a9432108),(2818,3,0x7b65a9432180),(2820,3,0x7b65a9432810),(2824,3,0x7b65a9438210),(2832,3,0x7b65a9483210),(2848,3,0x7b65a9843210),(2880,4,0x9b87a6543210),(2881,5,0x8b76a5432109),(2882,5,0x8b76a5432190),(2884,5,0x8b76a5432910),(2888,5,0x8b76a5439210),(2896,5,0x8b76a5493210),(2912,5,0x8b76a5943210),(2944,4,0x9b876a543210),(2945,5,0x8b765a432109),(2946,5,0x8b765a432190),(2948,5,0x8b765a432910),(2952,5,0x8b765a439210),(2960,5,0x8b765a493210),(2976,5,0x8b765a943210),(3008,6,0xab9876543210),(3009,7,0x9b876543210a),(3010,7,0x9b87654321a0),(3012,7,0x9b8765432a10),(3016,7,0x9b876543a210),(3024,7,0x9b87654a3210),(3040,7,0x9b8765a43210),(3073,1,0x65ba98432107),(3074,1,0x65ba98432170),(3076,1,0x65ba98432710),(3080,1,0x65ba98437210),(3088,1,0x65ba98473210),(3104,1,0x65ba98743210),(3136,2,0x87ba96543210),(3137,3,0x76ba95432108),(3138,3,0x76ba95432180),(3140,3,0x76ba95432810),(3144,3,0x76ba95438210),(3152,3,0x76ba95483210),(3168,3,0x76ba95843210),(3200,2,0x87ba69543210),(3201,3,0x76ba59432108),(3202,3,0x76ba59432180),(3204,3,0x76ba59432810),(3208,3,0x76ba59438210),(3216,3,0x76ba59483210),(3232,3,0x76ba59843210),(3264,4,0x98ba76543210),(3265,5,0x87ba65432109),(3266,5,0x87ba65432190),(3268,5,0x87ba65432910),(3272,5,0x87ba65439210),(3280,5,0x87ba65493210),(3296,5,0x87ba65943210),(3328,2,0x87b6a9543210),(3329,3,0x76b5a9432108),(3330,3,0x76b5a9432180),(3332,3,0x76b5a9432810),(3336,3,0x76b5a9438210),(3344,3,0x76b5a9483210),(3360,3,0x76b5a9843210),(3392,4,0x98b7a6543210),(3393,5,0x87b6a5432109),(3394,5,0x87b6a5432190),(3396,5,0x87b6a5432910),(3400,5,0x87b6a5439210),(3408,5,0x87b6a5493210),(3424,5,0x87b6a5943210),(3456,4,0x98b76a543210),(3457,5,0x87b65a432109),(3458,5,0x87b65a432190),(3460,5,0x87b65a432910),(3464,5,0x87b65a439210),(3472,5,0x87b65a493210)]

def c12_6_pre0e4 : List (ℕ × ℕ × ℕ) :=
  [(3488,5,0x87b65a943210),(3520,6,0xa9b876543210),(3521,7,0x98b76543210a),(3522,7,0x98b7654321a0),(3524,7,0x98b765432a10),(3528,7,0x98b76543a210),(3536,7,0x98b7654a3210),(3552,7,0x98b765a43210),(3584,2,0x876ba9543210),(3585,3,0x765ba9432108),(3586,3,0x765ba9432180),(3588,3,0x765ba9432810),(3592,3,0x765ba9438210),(3600,3,0x765ba9483210),(3616,3,0x765ba9843210),(3648,4,0x987ba6543210),(3649,5,0x876ba5432109),(3650,5,0x876ba5432190),(3652,5,0x876ba5432910),(3656,5,0x876ba5439210),(3664,5,0x876ba5493210),(3680,5,0x876ba5943210),(3712,4,0x987b6a543210),(3713,5,0x876b5a432109),(3714,5,0x876b5a432190),(3716,5,0x876b5a432910),(3720,5,0x876b5a439210),(3728,5,0x876b5a493210),(3744,5,0x876b5a943210),(3776,6,0xa98b76543210),(3777,7,0x987b6543210a),(3778,7,0x987b654321a0),(3780,7,0x987b65432a10),(3784,7,0x987b6543a210),(3792,7,0x987b654a3210),(3808,7,0x987b65a43210),(3840,4,0x9876ba543210),(3841,5,0x8765ba432109),(3842,5,0x8765ba432190),(3844,5,0x8765ba432910),(3848,5,0x8765ba439210),(3856,5,0x8765ba493210),(3872,5,0x8765ba943210),(3904,6,0xa987b6543210),(3905,7,0x9876b543210a),(3906,7,0x9876b54321a0),(3908,7,0x9876b5432a10),(3912,7,0x9876b543a210),(3920,7,0x9876b54a3210),(3936,7,0x9876b5a43210),(3968,6,0xa9876b543210),(3969,7,0x98765b43210a),(3970,7,0x98765b4321a0),(3972,7,0x98765b432a10),(3976,7,0x98765b43a210),(3984,7,0x98765b4a3210),(4000,7,0x98765ba43210),(4032,8,0xba9876543210)]

def c12_6_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(289,0,0xba9654832107),(290,0,0xba9654832170),(292,0,0xba9654832710),(296,0,0xba9654837210),(304,0,0xba9654873210),(321,0,0xba9658432107),(322,0,0xba9658432170),(324,0,0xba9658432710),(328,0,0xba9658437210),(336,0,0xba9658473210),(545,0,0xba6954832107),(546,0,0xba6954832170),(548,0,0xba6954832710),(552,0,0xba6954837210),(560,0,0xba6954873210),(577,0,0xba6958432107),(578,0,0xba6958432170),(580,0,0xba6958432710),(584,0,0xba6958437210),(592,0,0xba6958473210),(769,1,0xba8765432109),(770,1,0xba8765432190),(772,1,0xba8765432910),(776,1,0xba8765439210),(784,1,0xba8765493210),(800,2,0xba8765943210),(801,3,0xba7654932108),(802,3,0xba7654932180),(804,3,0xba7654932810),(808,3,0xba7654938210),(816,3,0xba7654983210),(832,2,0xba8769543210),(833,3,0xba7659432108),(834,3,0xba7659432180),(836,3,0xba7659432810),(840,3,0xba7659438210),(848,3,0xba7659483210),(896,4,0xba8796543210),(1057,0,0xb6a954832107),(1058,0,0xb6a954832170),(1060,0,0xb6a954832710),(1064,0,0xb6a954837210),(1072,0,0xb6a954873210),(1089,0,0xb6a958432107),(1090,0,0xb6a958432170),(1092,0,0xb6a958432710),(1096,0,0xb6a958437210),(1104,0,0xb6a958473210),(1281,1,0xb8a765432109),(1282,1,0xb8a765432190),(1284,1,0xb8a765432910),(1288,1,0xb8a765439210),(1296,1,0xb8a765493210),(1312,2,0xb8a765943210),(1313,3,0xb7a654932108),(1314,3,0xb7a654932180),(1316,3,0xb7a654932810),(1320,3,0xb7a654938210),(1328,3,0xb7a654983210),(1344,2,0xb8a769543210),(1345,3,0xb7a659432108),(1346,3,0xb7a659432180),(1348,3,0xb7a659432810),(1352,3,0xb7a659438210),(1360,3,0xb7a659483210),(1408,4,0xb8a796543210),(1537,1,0xb87a65432109),(1538,1,0xb87a65432190),(1540,1,0xb87a65432910),(1544,1,0xb87a65439210),(1552,1,0xb87a65493210),(1568,2,0xb87a65943210),(1569,3,0xb76a54932108),(1570,3,0xb76a54932180),(1572,3,0xb76a54932810),(1576,3,0xb76a54938210),(1584,3,0xb76a54983210),(1600,2,0xb87a69543210),(1601,3,0xb76a59432108),(1602,3,0xb76a59432180)]

def c12_6_pre1e1 : List (ℕ × ℕ × ℕ) :=
  [(1604,3,0xb76a59432810),(1608,3,0xb76a59438210),(1616,3,0xb76a59483210),(1664,4,0xb87a96543210),(1792,5,0xba9876543210),(1793,6,0xb9876543210a),(1794,6,0xb987654321a0),(1796,6,0xb98765432a10),(1800,6,0xb9876543a210),(1808,6,0xb987654a3210),(1824,7,0xb98765a43210),(1825,8,0xb87654a32109),(1826,8,0xb87654a32190),(1828,8,0xb87654a32910),(1832,8,0xb87654a39210),(1840,8,0xb87654a93210),(1856,7,0xb9876a543210),(1857,8,0xb8765a432109),(1858,8,0xb8765a432190),(1860,8,0xb8765a432910),(1864,8,0xb8765a439210),(1872,8,0xb8765a493210),(1920,9,0xb987a6543210),(2081,0,0x6ba954832107),(2082,0,0x6ba954832170),(2084,0,0x6ba954832710),(2088,0,0x6ba954837210),(2096,0,0x6ba954873210),(2113,0,0x6ba958432107),(2114,0,0x6ba958432170),(2116,0,0x6ba958432710),(2120,0,0x6ba958437210),(2128,0,0x6ba958473210),(2305,1,0x8ba765432109),(2306,1,0x8ba765432190),(2308,1,0x8ba765432910),(2312,1,0x8ba765439210),(2320,1,0x8ba765493210),(2336,2,0x8ba765943210),(2337,3,0x7ba654932108),(2338,3,0x7ba654932180),(2340,3,0x7ba654932810),(2344,3,0x7ba654938210),(2352,3,0x7ba654983210),(2368,2,0x8ba769543210),(2369,3,0x7ba659432108),(2370,3,0x7ba659432180),(2372,3,0x7ba659432810),(2376,3,0x7ba659438210),(2384,3,0x7ba659483210),(2432,4,0x8ba796543210),(2561,1,0x8b7a65432109),(2562,1,0x8b7a65432190),(2564,1,0x8b7a65432910),(2568,1,0x8b7a65439210),(2576,1,0x8b7a65493210),(2592,2,0x8b7a65943210),(2593,3,0x7b6a54932108),(2594,3,0x7b6a54932180),(2596,3,0x7b6a54932810),(2600,3,0x7b6a54938210),(2608,3,0x7b6a54983210),(2624,2,0x8b7a69543210),(2625,3,0x7b6a59432108),(2626,3,0x7b6a59432180),(2628,3,0x7b6a59432810),(2632,3,0x7b6a59438210),(2640,3,0x7b6a59483210),(2688,4,0x8b7a96543210),(2816,5,0xab9876543210),(2817,6,0x9b876543210a),(2818,6,0x9b87654321a0),(2820,6,0x9b8765432a10),(2824,6,0x9b876543a210),(2832,6,0x9b87654a3210),(2848,7,0x9b8765a43210),(2849,8,0x8b7654a32109),(2850,8,0x8b7654a32190),(2852,8,0x8b7654a32910),(2856,8,0x8b7654a39210)]

def c12_6_pre1e2 : List (ℕ × ℕ × ℕ) :=
  [(2864,8,0x8b7654a93210),(2880,7,0x9b876a543210),(2881,8,0x8b765a432109),(2882,8,0x8b765a432190),(2884,8,0x8b765a432910),(2888,8,0x8b765a439210),(2896,8,0x8b765a493210),(2944,9,0x9b87a6543210),(3073,1,0x87ba65432109),(3074,1,0x87ba65432190),(3076,1,0x87ba65432910),(3080,1,0x87ba65439210),(3088,1,0x87ba65493210),(3104,2,0x87ba65943210),(3105,3,0x76ba54932108),(3106,3,0x76ba54932180),(3108,3,0x76ba54932810),(3112,3,0x76ba54938210),(3120,3,0x76ba54983210),(3136,2,0x87ba69543210),(3137,3,0x76ba59432108),(3138,3,0x76ba59432180),(3140,3,0x76ba59432810),(3144,3,0x76ba59438210),(3152,3,0x76ba59483210),(3200,4,0x87ba96543210),(3328,5,0xa9b876543210),(3329,6,0x98b76543210a),(3330,6,0x98b7654321a0),(3332,6,0x98b765432a10),(3336,6,0x98b76543a210),(3344,6,0x98b7654a3210),(3360,7,0x98b765a43210),(3361,8,0x87b654a32109),(3362,8,0x87b654a32190),(3364,8,0x87b654a32910),(3368,8,0x87b654a39210),(3376,8,0x87b654a93210),(3392,7,0x98b76a543210),(3393,8,0x87b65a432109),(3394,8,0x87b65a432190),(3396,8,0x87b65a432910),(3400,8,0x87b65a439210),(3408,8,0x87b65a493210),(3456,9,0x98b7a6543210),(3584,5,0xa98b76543210),(3585,6,0x987b6543210a),(3586,6,0x987b654321a0),(3588,6,0x987b65432a10),(3592,6,0x987b6543a210),(3600,6,0x987b654a3210),(3616,7,0x987b65a43210),(3617,8,0x876b54a32109),(3618,8,0x876b54a32190),(3620,8,0x876b54a32910),(3624,8,0x876b54a39210),(3632,8,0x876b54a93210),(3648,7,0x987b6a543210),(3649,8,0x876b5a432109),(3650,8,0x876b5a432190),(3652,8,0x876b5a432910),(3656,8,0x876b5a439210),(3664,8,0x876b5a493210),(3712,9,0x987ba6543210),(3840,10,0xba9876543210),(3841,11,0xa9876543210b),(3842,11,0xa987654321b0),(3844,11,0xa98765432b10),(3848,11,0xa9876543b210),(3856,11,0xa987654b3210),(3872,12,0xa98765b43210),(3873,13,0x987654b3210a),(3874,13,0x987654b321a0),(3876,13,0x987654b32a10),(3880,13,0x987654b3a210),(3888,13,0x987654ba3210),(3904,12,0xa9876b543210),(3905,13,0x98765b43210a),(3906,13,0x98765b4321a0),(3908,13,0x98765b432a10)]

def c12_6_pre1e3 : List (ℕ × ℕ × ℕ) :=
  [(3912,13,0x98765b43a210),(3920,13,0x98765b4a3210),(3968,14,0xa987b6543210)]

def c12_6_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(577,15,0xba7659432108),(578,15,0xba7659432180),(580,15,0xba7659432810),(584,15,0xba7659438210),(592,15,0xba7659483210),(608,15,0xba7659843210),(641,15,0xba7695432108),(642,15,0xba7695432180),(644,15,0xba7695432810),(648,15,0xba7695438210),(656,15,0xba7695483210),(672,15,0xba7695843210),(769,15,0xba7965432108),(770,15,0xba7965432180),(772,15,0xba7965432810),(776,15,0xba7965438210),(784,15,0xba7965483210),(800,15,0xba7965843210),(1089,15,0xb7a659432108),(1090,15,0xb7a659432180),(1092,15,0xb7a659432810),(1096,15,0xb7a659438210),(1104,15,0xb7a659483210),(1120,15,0xb7a659843210),(1153,15,0xb7a695432108),(1154,15,0xb7a695432180),(1156,15,0xb7a695432810),(1160,15,0xb7a695438210),(1168,15,0xb7a695483210),(1184,15,0xb7a695843210),(1281,15,0xb7a965432108),(1282,15,0xb7a965432180),(1284,15,0xb7a965432810),(1288,15,0xb7a965438210),(1296,15,0xb7a965483210),(1312,15,0xb7a965843210),(1537,16,0xb9876543210a),(1538,16,0xb987654321a0),(1540,16,0xb98765432a10),(1544,16,0xb9876543a210),(1552,16,0xb987654a3210),(1568,16,0xb98765a43210),(1600,17,0xb9876a543210),(1601,18,0xb8765a432109),(1602,18,0xb8765a432190),(1604,18,0xb8765a432910),(1608,18,0xb8765a439210),(1616,18,0xb8765a493210),(1632,18,0xb8765a943210),(1664,17,0xb987a6543210),(1665,18,0xb876a5432109),(1666,18,0xb876a5432190),(1668,18,0xb876a5432910),(1672,18,0xb876a5439210),(1680,18,0xb876a5493210),(1696,18,0xb876a5943210),(1792,17,0xb98a76543210),(1793,18,0xb87a65432109),(1794,18,0xb87a65432190),(1796,18,0xb87a65432910),(1800,18,0xb87a65439210),(1808,18,0xb87a65493210),(1824,18,0xb87a65943210),(2113,15,0x7ba659432108),(2114,15,0x7ba659432180),(2116,15,0x7ba659432810),(2120,15,0x7ba659438210),(2128,15,0x7ba659483210),(2144,15,0x7ba659843210),(2177,15,0x7ba695432108),(2178,15,0x7ba695432180),(2180,15,0x7ba695432810),(2184,15,0x7ba695438210),(2192,15,0x7ba695483210),(2208,15,0x7ba695843210),(2305,15,0x7ba965432108),(2306,15,0x7ba965432180),(2308,15,0x7ba965432810),(2312,15,0x7ba965438210),(2320,15,0x7ba965483210)]

def c12_6_pre2e1 : List (ℕ × ℕ × ℕ) :=
  [(2336,15,0x7ba965843210),(2561,16,0x9b876543210a),(2562,16,0x9b87654321a0),(2564,16,0x9b8765432a10),(2568,16,0x9b876543a210),(2576,16,0x9b87654a3210),(2592,16,0x9b8765a43210),(2624,17,0x9b876a543210),(2625,18,0x8b765a432109),(2626,18,0x8b765a432190),(2628,18,0x8b765a432910),(2632,18,0x8b765a439210),(2640,18,0x8b765a493210),(2656,18,0x8b765a943210),(2688,17,0x9b87a6543210),(2689,18,0x8b76a5432109),(2690,18,0x8b76a5432190),(2692,18,0x8b76a5432910),(2696,18,0x8b76a5439210),(2704,18,0x8b76a5493210),(2720,18,0x8b76a5943210),(2816,17,0x9b8a76543210),(2817,18,0x8b7a65432109),(2818,18,0x8b7a65432190),(2820,18,0x8b7a65432910),(2824,18,0x8b7a65439210),(2832,18,0x8b7a65493210),(2848,18,0x8b7a65943210),(3073,16,0x98b76543210a),(3074,16,0x98b7654321a0),(3076,16,0x98b765432a10),(3080,16,0x98b76543a210),(3088,16,0x98b7654a3210),(3104,16,0x98b765a43210),(3136,17,0x98b76a543210),(3137,18,0x87b65a432109),(3138,18,0x87b65a432190),(3140,18,0x87b65a432910),(3144,18,0x87b65a439210),(3152,18,0x87b65a493210),(3168,18,0x87b65a943210),(3200,17,0x98b7a6543210),(3201,18,0x87b6a5432109),(3202,18,0x87b6a5432190),(3204,18,0x87b6a5432910),(3208,18,0x87b6a5439210),(3216,18,0x87b6a5493210),(3232,18,0x87b6a5943210),(3328,17,0x98ba76543210),(3329,18,0x87ba65432109),(3330,18,0x87ba65432190),(3332,18,0x87ba65432910),(3336,18,0x87ba65439210),(3344,18,0x87ba65493210),(3360,18,0x87ba65943210),(3584,19,0xba9876543210),(3585,20,0xa9876543210b),(3586,20,0xa987654321b0),(3588,20,0xa98765432b10),(3592,20,0xa9876543b210),(3600,20,0xa987654b3210),(3616,20,0xa98765b43210),(3648,21,0xa9876b543210),(3649,22,0x98765b43210a),(3650,22,0x98765b4321a0),(3652,22,0x98765b432a10),(3656,22,0x98765b43a210),(3664,22,0x98765b4a3210),(3680,22,0x98765ba43210),(3712,21,0xa987b6543210),(3713,22,0x9876b543210a),(3714,22,0x9876b54321a0),(3716,22,0x9876b5432a10),(3720,22,0x9876b543a210),(3728,22,0x9876b54a3210),(3744,22,0x9876b5a43210),(3840,21,0xa98b76543210),(3841,22,0x987b6543210a),(3842,22,0x987b654321a0),(3844,22,0x987b65432a10)]

def c12_6_pre2e2 : List (ℕ × ℕ × ℕ) :=
  [(3848,22,0x987b6543a210),(3856,22,0x987b654a3210),(3872,22,0x987b65a43210)]

def c12_6_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(545,23,0xba7654932108),(546,23,0xba7654932180),(548,23,0xba7654932810),(552,23,0xba7654938210),(560,23,0xba7654983210),(577,23,0xba7659432108),(578,23,0xba7659432180),(580,23,0xba7659432810),(584,23,0xba7659438210),(592,23,0xba7659483210),(641,23,0xba7695432108),(642,23,0xba7695432180),(644,23,0xba7695432810),(648,23,0xba7695438210),(656,23,0xba7695483210),(1057,23,0xb7a654932108),(1058,23,0xb7a654932180),(1060,23,0xb7a654932810),(1064,23,0xb7a654938210),(1072,23,0xb7a654983210),(1089,23,0xb7a659432108),(1090,23,0xb7a659432180),(1092,23,0xb7a659432810),(1096,23,0xb7a659438210),(1104,23,0xb7a659483210),(1153,23,0xb7a695432108),(1154,23,0xb7a695432180),(1156,23,0xb7a695432810),(1160,23,0xb7a695438210),(1168,23,0xb7a695483210),(1537,24,0xb9876543210a),(1538,24,0xb987654321a0),(1540,24,0xb98765432a10),(1544,24,0xb9876543a210),(1552,24,0xb987654a3210),(1568,25,0xb98765a43210),(1569,26,0xb87654a32109),(1570,26,0xb87654a32190),(1572,26,0xb87654a32910),(1576,26,0xb87654a39210),(1584,26,0xb87654a93210),(1600,25,0xb9876a543210),(1601,26,0xb8765a432109),(1602,26,0xb8765a432190),(1604,26,0xb8765a432910),(1608,26,0xb8765a439210),(1616,26,0xb8765a493210),(1664,25,0xb987a6543210),(1665,26,0xb876a5432109),(1666,26,0xb876a5432190),(1668,26,0xb876a5432910),(1672,26,0xb876a5439210),(1680,26,0xb876a5493210),(1792,27,0xb98a76543210),(2081,23,0x7ba654932108),(2082,23,0x7ba654932180),(2084,23,0x7ba654932810),(2088,23,0x7ba654938210),(2096,23,0x7ba654983210),(2113,23,0x7ba659432108),(2114,23,0x7ba659432180),(2116,23,0x7ba659432810),(2120,23,0x7ba659438210),(2128,23,0x7ba659483210),(2177,23,0x7ba695432108),(2178,23,0x7ba695432180),(2180,23,0x7ba695432810),(2184,23,0x7ba695438210),(2192,23,0x7ba695483210),(2561,24,0x9b876543210a),(2562,24,0x9b87654321a0),(2564,24,0x9b8765432a10),(2568,24,0x9b876543a210),(2576,24,0x9b87654a3210),(2592,25,0x9b8765a43210),(2593,26,0x8b7654a32109),(2594,26,0x8b7654a32190),(2596,26,0x8b7654a32910),(2600,26,0x8b7654a39210),(2608,26,0x8b7654a93210)]

def c12_6_pre3e1 : List (ℕ × ℕ × ℕ) :=
  [(2624,25,0x9b876a543210),(2625,26,0x8b765a432109),(2626,26,0x8b765a432190),(2628,26,0x8b765a432910),(2632,26,0x8b765a439210),(2640,26,0x8b765a493210),(2688,25,0x9b87a6543210),(2689,26,0x8b76a5432109),(2690,26,0x8b76a5432190),(2692,26,0x8b76a5432910),(2696,26,0x8b76a5439210),(2704,26,0x8b76a5493210),(2816,27,0x9b8a76543210),(3073,24,0x98b76543210a),(3074,24,0x98b7654321a0),(3076,24,0x98b765432a10),(3080,24,0x98b76543a210),(3088,24,0x98b7654a3210),(3104,25,0x98b765a43210),(3105,26,0x87b654a32109),(3106,26,0x87b654a32190),(3108,26,0x87b654a32910),(3112,26,0x87b654a39210),(3120,26,0x87b654a93210),(3136,25,0x98b76a543210),(3137,26,0x87b65a432109),(3138,26,0x87b65a432190),(3140,26,0x87b65a432910),(3144,26,0x87b65a439210),(3152,26,0x87b65a493210),(3200,25,0x98b7a6543210),(3201,26,0x87b6a5432109),(3202,26,0x87b6a5432190),(3204,26,0x87b6a5432910),(3208,26,0x87b6a5439210),(3216,26,0x87b6a5493210),(3328,27,0x98ba76543210),(3584,28,0xba9876543210),(3585,29,0xa9876543210b),(3586,29,0xa987654321b0),(3588,29,0xa98765432b10),(3592,29,0xa9876543b210),(3600,29,0xa987654b3210),(3616,30,0xa98765b43210),(3617,31,0x987654b3210a),(3618,31,0x987654b321a0),(3620,31,0x987654b32a10),(3624,31,0x987654b3a210),(3632,31,0x987654ba3210),(3648,30,0xa9876b543210),(3649,31,0x98765b43210a),(3650,31,0x98765b4321a0),(3652,31,0x98765b432a10),(3656,31,0x98765b43a210),(3664,31,0x98765b4a3210),(3712,30,0xa987b6543210),(3713,31,0x9876b543210a),(3714,31,0x9876b54321a0),(3716,31,0x9876b5432a10),(3720,31,0x9876b543a210),(3728,31,0x9876b54a3210),(3840,32,0xa98b76543210)]

def c12_6_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(1089,33,0xb8765a432109),(1090,33,0xb8765a432190),(1092,33,0xb8765a432910),(1096,33,0xb8765a439210),(1104,33,0xb8765a493210),(1120,33,0xb8765a943210),(1153,33,0xb876a5432109),(1154,33,0xb876a5432190),(1156,33,0xb876a5432910),(1160,33,0xb876a5439210),(1168,33,0xb876a5493210),(1184,33,0xb876a5943210),(1281,33,0xb87a65432109),(1282,33,0xb87a65432190),(1284,33,0xb87a65432910),(1288,33,0xb87a65439210),(1296,33,0xb87a65493210),(1312,33,0xb87a65943210),(1537,33,0xb8a765432109),(1538,33,0xb8a765432190),(1540,33,0xb8a765432910),(1544,33,0xb8a765439210),(1552,33,0xb8a765493210),(1568,33,0xb8a765943210),(2113,33,0x8b765a432109),(2114,33,0x8b765a432190),(2116,33,0x8b765a432910),(2120,33,0x8b765a439210),(2128,33,0x8b765a493210),(2144,33,0x8b765a943210),(2177,33,0x8b76a5432109),(2178,33,0x8b76a5432190),(2180,33,0x8b76a5432910),(2184,33,0x8b76a5439210),(2192,33,0x8b76a5493210),(2208,33,0x8b76a5943210),(2305,33,0x8b7a65432109),(2306,33,0x8b7a65432190),(2308,33,0x8b7a65432910),(2312,33,0x8b7a65439210),(2320,33,0x8b7a65493210),(2336,33,0x8b7a65943210),(2561,33,0x8ba765432109),(2562,33,0x8ba765432190),(2564,33,0x8ba765432910),(2568,33,0x8ba765439210),(2576,33,0x8ba765493210),(2592,33,0x8ba765943210),(3073,34,0xa9876543210b),(3074,34,0xa987654321b0),(3076,34,0xa98765432b10),(3080,34,0xa9876543b210),(3088,34,0xa987654b3210),(3104,34,0xa98765b43210),(3136,35,0xa9876b543210),(3137,36,0x98765b43210a),(3138,36,0x98765b4321a0),(3140,36,0x98765b432a10),(3144,36,0x98765b43a210),(3152,36,0x98765b4a3210),(3168,36,0x98765ba43210),(3200,35,0xa987b6543210),(3201,36,0x9876b543210a),(3202,36,0x9876b54321a0),(3204,36,0x9876b5432a10),(3208,36,0x9876b543a210),(3216,36,0x9876b54a3210),(3232,36,0x9876b5a43210),(3328,35,0xa98b76543210),(3329,36,0x987b6543210a),(3330,36,0x987b654321a0),(3332,36,0x987b65432a10),(3336,36,0x987b6543a210),(3344,36,0x987b654a3210),(3360,36,0x987b65a43210),(3584,35,0xa9b876543210),(3585,36,0x98b76543210a),(3586,36,0x98b7654321a0),(3588,36,0x98b765432a10),(3592,36,0x98b76543a210)]

def c12_6_pre4e1 : List (ℕ × ℕ × ℕ) :=
  [(3600,36,0x98b7654a3210),(3616,36,0x98b765a43210)]

def c12_6_pre5e0 : List (ℕ × ℕ × ℕ) :=
  [(1057,37,0xb87654a32109),(1058,37,0xb87654a32190),(1060,37,0xb87654a32910),(1064,37,0xb87654a39210),(1072,37,0xb87654a93210),(1089,37,0xb8765a432109),(1090,37,0xb8765a432190),(1092,37,0xb8765a432910),(1096,37,0xb8765a439210),(1104,37,0xb8765a493210),(1153,37,0xb876a5432109),(1154,37,0xb876a5432190),(1156,37,0xb876a5432910),(1160,37,0xb876a5439210),(1168,37,0xb876a5493210),(1281,37,0xb87a65432109),(1282,37,0xb87a65432190),(1284,37,0xb87a65432910),(1288,37,0xb87a65439210),(1296,37,0xb87a65493210),(2081,37,0x8b7654a32109),(2082,37,0x8b7654a32190),(2084,37,0x8b7654a32910),(2088,37,0x8b7654a39210),(2096,37,0x8b7654a93210),(2113,37,0x8b765a432109),(2114,37,0x8b765a432190),(2116,37,0x8b765a432910),(2120,37,0x8b765a439210),(2128,37,0x8b765a493210),(2177,37,0x8b76a5432109),(2178,37,0x8b76a5432190),(2180,37,0x8b76a5432910),(2184,37,0x8b76a5439210),(2192,37,0x8b76a5493210),(2305,37,0x8b7a65432109),(2306,37,0x8b7a65432190),(2308,37,0x8b7a65432910),(2312,37,0x8b7a65439210),(2320,37,0x8b7a65493210),(3073,38,0xa9876543210b),(3074,38,0xa987654321b0),(3076,38,0xa98765432b10),(3080,38,0xa9876543b210),(3088,38,0xa987654b3210),(3104,39,0xa98765b43210),(3105,40,0x987654b3210a),(3106,40,0x987654b321a0),(3108,40,0x987654b32a10),(3112,40,0x987654b3a210),(3120,40,0x987654ba3210),(3136,39,0xa9876b543210),(3137,40,0x98765b43210a),(3138,40,0x98765b4321a0),(3140,40,0x98765b432a10),(3144,40,0x98765b43a210),(3152,40,0x98765b4a3210),(3200,39,0xa987b6543210),(3201,40,0x9876b543210a),(3202,40,0x9876b54321a0),(3204,40,0x9876b5432a10),(3208,40,0x9876b543a210),(3216,40,0x9876b54a3210),(3328,39,0xa98b76543210),(3329,40,0x987b6543210a),(3330,40,0x987b654321a0),(3332,40,0x987b65432a10),(3336,40,0x987b6543a210),(3344,40,0x987b654a3210),(3584,41,0xa9b876543210)]

def c12_6_pre6e0 : List (ℕ × ℕ × ℕ) :=
  [(2113,42,0x98765b43210a),(2114,42,0x98765b4321a0),(2116,42,0x98765b432a10),(2120,42,0x98765b43a210),(2128,42,0x98765b4a3210),(2144,42,0x98765ba43210),(2177,42,0x9876b543210a),(2178,42,0x9876b54321a0),(2180,42,0x9876b5432a10),(2184,42,0x9876b543a210),(2192,42,0x9876b54a3210),(2208,42,0x9876b5a43210),(2305,42,0x987b6543210a),(2306,42,0x987b654321a0),(2308,42,0x987b65432a10),(2312,42,0x987b6543a210),(2320,42,0x987b654a3210),(2336,42,0x987b65a43210),(2561,42,0x98b76543210a),(2562,42,0x98b7654321a0),(2564,42,0x98b765432a10),(2568,42,0x98b76543a210),(2576,42,0x98b7654a3210),(2592,42,0x98b765a43210),(3073,42,0x9b876543210a),(3074,42,0x9b87654321a0),(3076,42,0x9b8765432a10),(3080,42,0x9b876543a210),(3088,42,0x9b87654a3210),(3104,42,0x9b8765a43210)]

def c12_6_pre7e0 : List (ℕ × ℕ × ℕ) :=
  [(2081,43,0x987654b3210a),(2082,43,0x987654b321a0),(2084,43,0x987654b32a10),(2088,43,0x987654b3a210),(2096,43,0x987654ba3210),(2113,43,0x98765b43210a),(2114,43,0x98765b4321a0),(2116,43,0x98765b432a10),(2120,43,0x98765b43a210),(2128,43,0x98765b4a3210),(2177,43,0x9876b543210a),(2178,43,0x9876b54321a0),(2180,43,0x9876b5432a10),(2184,43,0x9876b543a210),(2192,43,0x9876b54a3210),(2305,43,0x987b6543210a),(2306,43,0x987b654321a0),(2308,43,0x987b65432a10),(2312,43,0x987b6543a210),(2320,43,0x987b654a3210),(2561,43,0x98b76543210a),(2562,43,0x98b7654321a0),(2564,43,0x98b765432a10),(2568,43,0x98b76543a210),(2576,43,0x98b7654a3210)]

def c12_6_start0 : List (ℕ × ℕ × ℕ) :=
  [(63,0,0xba9876543210),(95,0,0xba9875643210),(111,0,0xba9875463210),(119,0,0xba9875436210),(123,0,0xba9875432610),(125,0,0xba9875432160),(126,0,0xba9875432106),(159,0,0xba9857643210),(175,0,0xba9857463210),(183,0,0xba9857436210),(187,0,0xba9857432610),(189,0,0xba9857432160),(190,0,0xba9857432106),(207,0,0xba9854763210),(215,0,0xba9854736210),(219,0,0xba9854732610),(221,0,0xba9854732160),(222,0,0xba9854732106),(231,0,0xba9854376210),(235,0,0xba9854372610),(237,0,0xba9854372160),(238,0,0xba9854372106),(243,0,0xba9854327610),(245,0,0xba9854327160),(246,0,0xba9854327106),(249,0,0xba9854321760),(250,0,0xba9854321706),(252,0,0xba9854321076),(287,0,0xba9587643210),(303,0,0xba9587463210),(311,0,0xba9587436210),(315,0,0xba9587432610),(317,0,0xba9587432160),(318,0,0xba9587432106),(335,0,0xba9584763210),(343,0,0xba9584736210),(347,0,0xba9584732610),(349,0,0xba9584732160),(350,0,0xba9584732106),(359,0,0xba9584376210),(363,0,0xba9584372610),(365,0,0xba9584372160),(366,0,0xba9584372106),(371,0,0xba9584327610),(373,0,0xba9584327160),(374,0,0xba9584327106),(377,0,0xba9584321760),(378,0,0xba9584321706),(380,0,0xba9584321076),(399,0,0xba9548763210),(407,0,0xba9548736210),(411,0,0xba9548732610),(413,0,0xba9548732160),(414,0,0xba9548732106),(423,0,0xba9548376210),(427,0,0xba9548372610),(429,0,0xba9548372160),(430,0,0xba9548372106),(435,0,0xba9548327610),(437,0,0xba9548327160),(438,0,0xba9548327106),(441,0,0xba9548321760),(442,0,0xba9548321706),(444,0,0xba9548321076),(455,0,0xba9543876210),(459,0,0xba9543872610),(461,0,0xba9543872160),(462,0,0xba9543872106),(467,0,0xba9543827610),(469,0,0xba9543827160),(470,0,0xba9543827106),(473,0,0xba9543821760),(474,0,0xba9543821706),(476,0,0xba9543821076),(483,0,0xba9543287610),(485,0,0xba9543287160),(486,0,0xba9543287106),(489,0,0xba9543281760),(490,0,0xba9543281706),(492,0,0xba9543281076)]

def c12_6_start1 : List (ℕ × ℕ × ℕ) :=
  [(497,0,0xba9543218760),(498,0,0xba9543218706),(500,0,0xba9543218076),(504,0,0xba9543210876),(543,0,0xba5987643210),(559,0,0xba5987463210),(567,0,0xba5987436210),(571,0,0xba5987432610),(573,0,0xba5987432160),(574,0,0xba5987432106),(591,0,0xba5984763210),(599,0,0xba5984736210),(603,0,0xba5984732610),(605,0,0xba5984732160),(606,0,0xba5984732106),(615,0,0xba5984376210),(619,0,0xba5984372610),(621,0,0xba5984372160),(622,0,0xba5984372106),(627,0,0xba5984327610),(629,0,0xba5984327160),(630,0,0xba5984327106),(633,0,0xba5984321760),(634,0,0xba5984321706),(636,0,0xba5984321076),(655,0,0xba5948763210),(663,0,0xba5948736210),(667,0,0xba5948732610),(669,0,0xba5948732160),(670,0,0xba5948732106),(679,0,0xba5948376210),(683,0,0xba5948372610),(685,0,0xba5948372160),(686,0,0xba5948372106),(691,0,0xba5948327610),(693,0,0xba5948327160),(694,0,0xba5948327106),(697,0,0xba5948321760),(698,0,0xba5948321706),(700,0,0xba5948321076),(711,0,0xba5943876210),(715,0,0xba5943872610),(717,0,0xba5943872160),(718,0,0xba5943872106),(723,0,0xba5943827610),(725,0,0xba5943827160),(726,0,0xba5943827106),(729,0,0xba5943821760),(730,0,0xba5943821706),(732,0,0xba5943821076),(739,0,0xba5943287610),(741,0,0xba5943287160),(742,0,0xba5943287106),(745,0,0xba5943281760),(746,0,0xba5943281706),(748,0,0xba5943281076),(753,0,0xba5943218760),(754,0,0xba5943218706),(756,0,0xba5943218076),(760,0,0xba5943210876),(783,0,0xba5498763210),(791,0,0xba5498736210),(795,0,0xba5498732610),(797,0,0xba5498732160),(798,0,0xba5498732106),(807,0,0xba5498376210),(811,0,0xba5498372610),(813,0,0xba5498372160),(814,0,0xba5498372106),(819,0,0xba5498327610),(821,0,0xba5498327160),(822,0,0xba5498327106),(825,0,0xba5498321760),(826,0,0xba5498321706),(828,0,0xba5498321076),(839,0,0xba5493876210),(843,0,0xba5493872610),(845,0,0xba5493872160),(846,0,0xba5493872106),(851,0,0xba5493827610)]

def c12_6_start2 : List (ℕ × ℕ × ℕ) :=
  [(853,0,0xba5493827160),(854,0,0xba5493827106),(857,0,0xba5493821760),(858,0,0xba5493821706),(860,0,0xba5493821076),(867,0,0xba5493287610),(869,0,0xba5493287160),(870,0,0xba5493287106),(873,0,0xba5493281760),(874,0,0xba5493281706),(876,0,0xba5493281076),(881,0,0xba5493218760),(882,0,0xba5493218706),(884,0,0xba5493218076),(888,0,0xba5493210876),(903,0,0xba5439876210),(907,0,0xba5439872610),(909,0,0xba5439872160),(910,0,0xba5439872106),(915,0,0xba5439827610),(917,0,0xba5439827160),(918,0,0xba5439827106),(921,0,0xba5439821760),(922,0,0xba5439821706),(924,0,0xba5439821076),(931,0,0xba5439287610),(933,0,0xba5439287160),(934,0,0xba5439287106),(937,0,0xba5439281760),(938,0,0xba5439281706),(940,0,0xba5439281076),(945,0,0xba5439218760),(946,0,0xba5439218706),(948,0,0xba5439218076),(952,0,0xba5439210876),(963,0,0xba5432987610),(965,0,0xba5432987160),(966,0,0xba5432987106),(969,0,0xba5432981760),(970,0,0xba5432981706),(972,0,0xba5432981076),(977,0,0xba5432918760),(978,0,0xba5432918706),(980,0,0xba5432918076),(984,0,0xba5432910876),(993,0,0xba5432198760),(994,0,0xba5432198706),(996,0,0xba5432198076),(1000,0,0xba5432190876),(1008,0,0xba5432109876),(1055,0,0xb5a987643210),(1071,0,0xb5a987463210),(1079,0,0xb5a987436210),(1083,0,0xb5a987432610),(1085,0,0xb5a987432160),(1086,0,0xb5a987432106),(1103,0,0xb5a984763210),(1111,0,0xb5a984736210),(1115,0,0xb5a984732610),(1117,0,0xb5a984732160),(1118,0,0xb5a984732106),(1127,0,0xb5a984376210),(1131,0,0xb5a984372610),(1133,0,0xb5a984372160),(1134,0,0xb5a984372106),(1139,0,0xb5a984327610),(1141,0,0xb5a984327160),(1142,0,0xb5a984327106),(1145,0,0xb5a984321760),(1146,0,0xb5a984321706),(1148,0,0xb5a984321076),(1167,0,0xb5a948763210),(1175,0,0xb5a948736210),(1179,0,0xb5a948732610),(1181,0,0xb5a948732160),(1182,0,0xb5a948732106),(1191,0,0xb5a948376210),(1195,0,0xb5a948372610),(1197,0,0xb5a948372160),(1198,0,0xb5a948372106)]

def c12_6_start3 : List (ℕ × ℕ × ℕ) :=
  [(1203,0,0xb5a948327610),(1205,0,0xb5a948327160),(1206,0,0xb5a948327106),(1209,0,0xb5a948321760),(1210,0,0xb5a948321706),(1212,0,0xb5a948321076),(1223,0,0xb5a943876210),(1227,0,0xb5a943872610),(1229,0,0xb5a943872160),(1230,0,0xb5a943872106),(1235,0,0xb5a943827610),(1237,0,0xb5a943827160),(1238,0,0xb5a943827106),(1241,0,0xb5a943821760),(1242,0,0xb5a943821706),(1244,0,0xb5a943821076),(1251,0,0xb5a943287610),(1253,0,0xb5a943287160),(1254,0,0xb5a943287106),(1257,0,0xb5a943281760),(1258,0,0xb5a943281706),(1260,0,0xb5a943281076),(1265,0,0xb5a943218760),(1266,0,0xb5a943218706),(1268,0,0xb5a943218076),(1272,0,0xb5a943210876),(1295,0,0xb5a498763210),(1303,0,0xb5a498736210),(1307,0,0xb5a498732610),(1309,0,0xb5a498732160),(1310,0,0xb5a498732106),(1319,0,0xb5a498376210),(1323,0,0xb5a498372610),(1325,0,0xb5a498372160),(1326,0,0xb5a498372106),(1331,0,0xb5a498327610),(1333,0,0xb5a498327160),(1334,0,0xb5a498327106),(1337,0,0xb5a498321760),(1338,0,0xb5a498321706),(1340,0,0xb5a498321076),(1351,0,0xb5a493876210),(1355,0,0xb5a493872610),(1357,0,0xb5a493872160),(1358,0,0xb5a493872106),(1363,0,0xb5a493827610),(1365,0,0xb5a493827160),(1366,0,0xb5a493827106),(1369,0,0xb5a493821760),(1370,0,0xb5a493821706),(1372,0,0xb5a493821076),(1379,0,0xb5a493287610),(1381,0,0xb5a493287160),(1382,0,0xb5a493287106),(1385,0,0xb5a493281760),(1386,0,0xb5a493281706),(1388,0,0xb5a493281076),(1393,0,0xb5a493218760),(1394,0,0xb5a493218706),(1396,0,0xb5a493218076),(1400,0,0xb5a493210876),(1415,0,0xb5a439876210),(1419,0,0xb5a439872610),(1421,0,0xb5a439872160),(1422,0,0xb5a439872106),(1427,0,0xb5a439827610),(1429,0,0xb5a439827160),(1430,0,0xb5a439827106),(1433,0,0xb5a439821760),(1434,0,0xb5a439821706),(1436,0,0xb5a439821076),(1443,0,0xb5a439287610),(1445,0,0xb5a439287160),(1446,0,0xb5a439287106),(1449,0,0xb5a439281760),(1450,0,0xb5a439281706),(1452,0,0xb5a439281076),(1457,0,0xb5a439218760),(1458,0,0xb5a439218706),(1460,0,0xb5a439218076)]

def c12_6_start4 : List (ℕ × ℕ × ℕ) :=
  [(1464,0,0xb5a439210876),(1475,0,0xb5a432987610),(1477,0,0xb5a432987160),(1478,0,0xb5a432987106),(1481,0,0xb5a432981760),(1482,0,0xb5a432981706),(1484,0,0xb5a432981076),(1489,0,0xb5a432918760),(1490,0,0xb5a432918706),(1492,0,0xb5a432918076),(1496,0,0xb5a432910876),(1505,0,0xb5a432198760),(1506,0,0xb5a432198706),(1508,0,0xb5a432198076),(1512,0,0xb5a432190876),(1520,0,0xb5a432109876),(1551,0,0xb54a98763210),(1559,0,0xb54a98736210),(1563,0,0xb54a98732610),(1565,0,0xb54a98732160),(1566,0,0xb54a98732106),(1575,0,0xb54a98376210),(1579,0,0xb54a98372610),(1581,0,0xb54a98372160),(1582,0,0xb54a98372106),(1587,0,0xb54a98327610),(1589,0,0xb54a98327160),(1590,0,0xb54a98327106),(1593,0,0xb54a98321760),(1594,0,0xb54a98321706),(1596,0,0xb54a98321076),(1607,0,0xb54a93876210),(1611,0,0xb54a93872610),(1613,0,0xb54a93872160),(1614,0,0xb54a93872106),(1619,0,0xb54a93827610),(1621,0,0xb54a93827160),(1622,0,0xb54a93827106),(1625,0,0xb54a93821760),(1626,0,0xb54a93821706),(1628,0,0xb54a93821076),(1635,0,0xb54a93287610),(1637,0,0xb54a93287160),(1638,0,0xb54a93287106),(1641,0,0xb54a93281760),(1642,0,0xb54a93281706),(1644,0,0xb54a93281076),(1649,0,0xb54a93218760),(1650,0,0xb54a93218706),(1652,0,0xb54a93218076),(1656,0,0xb54a93210876),(1671,0,0xb54a39876210),(1675,0,0xb54a39872610),(1677,0,0xb54a39872160),(1678,0,0xb54a39872106),(1683,0,0xb54a39827610),(1685,0,0xb54a39827160),(1686,0,0xb54a39827106),(1689,0,0xb54a39821760),(1690,0,0xb54a39821706),(1692,0,0xb54a39821076),(1699,0,0xb54a39287610),(1701,0,0xb54a39287160),(1702,0,0xb54a39287106),(1705,0,0xb54a39281760),(1706,0,0xb54a39281706),(1708,0,0xb54a39281076),(1713,0,0xb54a39218760),(1714,0,0xb54a39218706),(1716,0,0xb54a39218076),(1720,0,0xb54a39210876),(1731,0,0xb54a32987610),(1733,0,0xb54a32987160),(1734,0,0xb54a32987106),(1737,0,0xb54a32981760),(1738,0,0xb54a32981706),(1740,0,0xb54a32981076),(1745,0,0xb54a32918760),(1746,0,0xb54a32918706),(1748,0,0xb54a32918076)]

def c12_6_start5 : List (ℕ × ℕ × ℕ) :=
  [(1752,0,0xb54a32910876),(1761,0,0xb54a32198760),(1762,0,0xb54a32198706),(1764,0,0xb54a32198076),(1768,0,0xb54a32190876),(1776,0,0xb54a32109876),(1799,0,0xb543a9876210),(1803,0,0xb543a9872610),(1805,0,0xb543a9872160),(1806,0,0xb543a9872106),(1811,0,0xb543a9827610),(1813,0,0xb543a9827160),(1814,0,0xb543a9827106),(1817,0,0xb543a9821760),(1818,0,0xb543a9821706),(1820,0,0xb543a9821076),(1827,0,0xb543a9287610),(1829,0,0xb543a9287160),(1830,0,0xb543a9287106),(1833,0,0xb543a9281760),(1834,0,0xb543a9281706),(1836,0,0xb543a9281076),(1841,0,0xb543a9218760),(1842,0,0xb543a9218706),(1844,0,0xb543a9218076),(1848,0,0xb543a9210876),(1859,0,0xb543a2987610),(1861,0,0xb543a2987160),(1862,0,0xb543a2987106),(1865,0,0xb543a2981760),(1866,0,0xb543a2981706),(1868,0,0xb543a2981076),(1873,0,0xb543a2918760),(1874,0,0xb543a2918706),(1876,0,0xb543a2918076),(1880,0,0xb543a2910876),(1889,0,0xb543a2198760),(1890,0,0xb543a2198706),(1892,0,0xb543a2198076),(1896,0,0xb543a2190876),(1904,0,0xb543a2109876),(1923,0,0xb5432a987610),(1925,0,0xb5432a987160),(1926,0,0xb5432a987106),(1929,0,0xb5432a981760),(1930,0,0xb5432a981706),(1932,0,0xb5432a981076),(1937,0,0xb5432a918760),(1938,0,0xb5432a918706),(1940,0,0xb5432a918076),(1944,0,0xb5432a910876),(1953,0,0xb5432a198760),(1954,0,0xb5432a198706),(1956,0,0xb5432a198076),(1960,0,0xb5432a190876),(1968,0,0xb5432a109876),(1985,0,0xb54321a98760),(1986,0,0xb54321a98706),(1988,0,0xb54321a98076),(1992,0,0xb54321a90876),(2000,0,0xb54321a09876),(2016,0,0xb543210a9876),(2079,0,0x5ba987643210),(2095,0,0x5ba987463210),(2103,0,0x5ba987436210),(2107,0,0x5ba987432610),(2109,0,0x5ba987432160),(2110,0,0x5ba987432106),(2127,0,0x5ba984763210),(2135,0,0x5ba984736210),(2139,0,0x5ba984732610),(2141,0,0x5ba984732160),(2142,0,0x5ba984732106),(2151,0,0x5ba984376210),(2155,0,0x5ba984372610),(2157,0,0x5ba984372160),(2158,0,0x5ba984372106),(2163,0,0x5ba984327610),(2165,0,0x5ba984327160),(2166,0,0x5ba984327106)]

def c12_6_start6 : List (ℕ × ℕ × ℕ) :=
  [(2169,0,0x5ba984321760),(2170,0,0x5ba984321706),(2172,0,0x5ba984321076),(2191,0,0x5ba948763210),(2199,0,0x5ba948736210),(2203,0,0x5ba948732610),(2205,0,0x5ba948732160),(2206,0,0x5ba948732106),(2215,0,0x5ba948376210),(2219,0,0x5ba948372610),(2221,0,0x5ba948372160),(2222,0,0x5ba948372106),(2227,0,0x5ba948327610),(2229,0,0x5ba948327160),(2230,0,0x5ba948327106),(2233,0,0x5ba948321760),(2234,0,0x5ba948321706),(2236,0,0x5ba948321076),(2247,0,0x5ba943876210),(2251,0,0x5ba943872610),(2253,0,0x5ba943872160),(2254,0,0x5ba943872106),(2259,0,0x5ba943827610),(2261,0,0x5ba943827160),(2262,0,0x5ba943827106),(2265,0,0x5ba943821760),(2266,0,0x5ba943821706),(2268,0,0x5ba943821076),(2275,0,0x5ba943287610),(2277,0,0x5ba943287160),(2278,0,0x5ba943287106),(2281,0,0x5ba943281760),(2282,0,0x5ba943281706),(2284,0,0x5ba943281076),(2289,0,0x5ba943218760),(2290,0,0x5ba943218706),(2292,0,0x5ba943218076),(2296,0,0x5ba943210876),(2319,0,0x5ba498763210),(2327,0,0x5ba498736210),(2331,0,0x5ba498732610),(2333,0,0x5ba498732160),(2334,0,0x5ba498732106),(2343,0,0x5ba498376210),(2347,0,0x5ba498372610),(2349,0,0x5ba498372160),(2350,0,0x5ba498372106),(2355,0,0x5ba498327610),(2357,0,0x5ba498327160),(2358,0,0x5ba498327106),(2361,0,0x5ba498321760),(2362,0,0x5ba498321706),(2364,0,0x5ba498321076),(2375,0,0x5ba493876210),(2379,0,0x5ba493872610),(2381,0,0x5ba493872160),(2382,0,0x5ba493872106),(2387,0,0x5ba493827610),(2389,0,0x5ba493827160),(2390,0,0x5ba493827106),(2393,0,0x5ba493821760),(2394,0,0x5ba493821706),(2396,0,0x5ba493821076),(2403,0,0x5ba493287610),(2405,0,0x5ba493287160),(2406,0,0x5ba493287106),(2409,0,0x5ba493281760),(2410,0,0x5ba493281706),(2412,0,0x5ba493281076),(2417,0,0x5ba493218760),(2418,0,0x5ba493218706),(2420,0,0x5ba493218076),(2424,0,0x5ba493210876),(2439,0,0x5ba439876210),(2443,0,0x5ba439872610),(2445,0,0x5ba439872160),(2446,0,0x5ba439872106),(2451,0,0x5ba439827610),(2453,0,0x5ba439827160),(2454,0,0x5ba439827106)]

def c12_6_start7 : List (ℕ × ℕ × ℕ) :=
  [(2457,0,0x5ba439821760),(2458,0,0x5ba439821706),(2460,0,0x5ba439821076),(2467,0,0x5ba439287610),(2469,0,0x5ba439287160),(2470,0,0x5ba439287106),(2473,0,0x5ba439281760),(2474,0,0x5ba439281706),(2476,0,0x5ba439281076),(2481,0,0x5ba439218760),(2482,0,0x5ba439218706),(2484,0,0x5ba439218076),(2488,0,0x5ba439210876),(2499,0,0x5ba432987610),(2501,0,0x5ba432987160),(2502,0,0x5ba432987106),(2505,0,0x5ba432981760),(2506,0,0x5ba432981706),(2508,0,0x5ba432981076),(2513,0,0x5ba432918760),(2514,0,0x5ba432918706),(2516,0,0x5ba432918076),(2520,0,0x5ba432910876),(2529,0,0x5ba432198760),(2530,0,0x5ba432198706),(2532,0,0x5ba432198076),(2536,0,0x5ba432190876),(2544,0,0x5ba432109876),(2575,0,0x5b4a98763210),(2583,0,0x5b4a98736210),(2587,0,0x5b4a98732610),(2589,0,0x5b4a98732160),(2590,0,0x5b4a98732106),(2599,0,0x5b4a98376210),(2603,0,0x5b4a98372610),(2605,0,0x5b4a98372160),(2606,0,0x5b4a98372106),(2611,0,0x5b4a98327610),(2613,0,0x5b4a98327160),(2614,0,0x5b4a98327106),(2617,0,0x5b4a98321760),(2618,0,0x5b4a98321706),(2620,0,0x5b4a98321076),(2631,0,0x5b4a93876210),(2635,0,0x5b4a93872610),(2637,0,0x5b4a93872160),(2638,0,0x5b4a93872106),(2643,0,0x5b4a93827610),(2645,0,0x5b4a93827160),(2646,0,0x5b4a93827106),(2649,0,0x5b4a93821760),(2650,0,0x5b4a93821706),(2652,0,0x5b4a93821076),(2659,0,0x5b4a93287610),(2661,0,0x5b4a93287160),(2662,0,0x5b4a93287106),(2665,0,0x5b4a93281760),(2666,0,0x5b4a93281706),(2668,0,0x5b4a93281076),(2673,0,0x5b4a93218760),(2674,0,0x5b4a93218706),(2676,0,0x5b4a93218076),(2680,0,0x5b4a93210876),(2695,0,0x5b4a39876210),(2699,0,0x5b4a39872610),(2701,0,0x5b4a39872160),(2702,0,0x5b4a39872106),(2707,0,0x5b4a39827610),(2709,0,0x5b4a39827160),(2710,0,0x5b4a39827106),(2713,0,0x5b4a39821760),(2714,0,0x5b4a39821706),(2716,0,0x5b4a39821076),(2723,0,0x5b4a39287610),(2725,0,0x5b4a39287160),(2726,0,0x5b4a39287106),(2729,0,0x5b4a39281760),(2730,0,0x5b4a39281706),(2732,0,0x5b4a39281076),(2737,0,0x5b4a39218760)]

def c12_6_start8 : List (ℕ × ℕ × ℕ) :=
  [(2738,0,0x5b4a39218706),(2740,0,0x5b4a39218076),(2744,0,0x5b4a39210876),(2755,0,0x5b4a32987610),(2757,0,0x5b4a32987160),(2758,0,0x5b4a32987106),(2761,0,0x5b4a32981760),(2762,0,0x5b4a32981706),(2764,0,0x5b4a32981076),(2769,0,0x5b4a32918760),(2770,0,0x5b4a32918706),(2772,0,0x5b4a32918076),(2776,0,0x5b4a32910876),(2785,0,0x5b4a32198760),(2786,0,0x5b4a32198706),(2788,0,0x5b4a32198076),(2792,0,0x5b4a32190876),(2800,0,0x5b4a32109876),(2823,0,0x5b43a9876210),(2827,0,0x5b43a9872610),(2829,0,0x5b43a9872160),(2830,0,0x5b43a9872106),(2835,0,0x5b43a9827610),(2837,0,0x5b43a9827160),(2838,0,0x5b43a9827106),(2841,0,0x5b43a9821760),(2842,0,0x5b43a9821706),(2844,0,0x5b43a9821076),(2851,0,0x5b43a9287610),(2853,0,0x5b43a9287160),(2854,0,0x5b43a9287106),(2857,0,0x5b43a9281760),(2858,0,0x5b43a9281706),(2860,0,0x5b43a9281076),(2865,0,0x5b43a9218760),(2866,0,0x5b43a9218706),(2868,0,0x5b43a9218076),(2872,0,0x5b43a9210876),(2883,0,0x5b43a2987610),(2885,0,0x5b43a2987160),(2886,0,0x5b43a2987106),(2889,0,0x5b43a2981760),(2890,0,0x5b43a2981706),(2892,0,0x5b43a2981076),(2897,0,0x5b43a2918760),(2898,0,0x5b43a2918706),(2900,0,0x5b43a2918076),(2904,0,0x5b43a2910876),(2913,0,0x5b43a2198760),(2914,0,0x5b43a2198706),(2916,0,0x5b43a2198076),(2920,0,0x5b43a2190876),(2928,0,0x5b43a2109876),(2947,0,0x5b432a987610),(2949,0,0x5b432a987160),(2950,0,0x5b432a987106),(2953,0,0x5b432a981760),(2954,0,0x5b432a981706),(2956,0,0x5b432a981076),(2961,0,0x5b432a918760),(2962,0,0x5b432a918706),(2964,0,0x5b432a918076),(2968,0,0x5b432a910876),(2977,0,0x5b432a198760),(2978,0,0x5b432a198706),(2980,0,0x5b432a198076),(2984,0,0x5b432a190876),(2992,0,0x5b432a109876),(3009,0,0x5b4321a98760),(3010,0,0x5b4321a98706),(3012,0,0x5b4321a98076),(3016,0,0x5b4321a90876),(3024,0,0x5b4321a09876),(3040,0,0x5b43210a9876),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656)]

def c12_6_start9 : List (ℕ × ℕ × ℕ) :=
  [(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326)]

def c12_6_start10 : List (ℕ × ℕ × ℕ) :=
  [(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086)]

def c12_6_start11 : List (ℕ × ℕ × ℕ) :=
  [(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

def c12_6_pre : List E19Cert.Row :=
  [⟨[63],0,c12_6_pre0e0 ++ c12_6_pre0e1 ++ c12_6_pre0e2 ++ c12_6_pre0e3 ++ c12_6_pre0e4⟩,⟨[159,224],0,c12_6_pre1e0 ++ c12_6_pre1e1 ++ c12_6_pre1e2 ++ c12_6_pre1e3⟩,⟨[63,448],0,c12_6_pre2e0 ++ c12_6_pre2e1 ++ c12_6_pre2e2⟩,⟨[287,480],0,c12_6_pre3e0 ++ c12_6_pre3e1⟩,⟨[63,960],0,c12_6_pre4e0 ++ c12_6_pre4e1⟩,⟨[543,992],0,c12_6_pre5e0⟩,⟨[63,1984],0,c12_6_pre6e0⟩,⟨[1055,2016],0,c12_6_pre7e0⟩,⟨[63,4032],0,[]⟩]

def c12_6_start : List (ℕ × ℕ × ℕ) :=
  c12_6_start0 ++ c12_6_start1 ++ c12_6_start2 ++ c12_6_start3 ++ c12_6_start4 ++ c12_6_start5 ++ c12_6_start6 ++ c12_6_start7 ++ c12_6_start8 ++ c12_6_start9 ++ c12_6_start10 ++ c12_6_start11

def c12_6_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1103,2160,3968],0x960b39943b07ab6148a94b5819729816a28275,[]⟩ tl) ⟨[287,608,896],0x837614b92525a9718b635634a8432958b4a4217ba589100,[]⟩ tl) ⟨[95,1120,1920],0xb391805624a2951819b8056b715432028b9656a8b4a37,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[287,2528,3584],0x1753b09b276354457b32610b1a47934210a179a68,[]⟩ tl) ⟨[335,624,896],0x84b6a027391b941a750269287280b981521738ba63354,[]⟩ tl)) ⟨[303,560,960],0xb4a28139750796154302a521b87581434673a5ba72096,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[63,2496,3584],0x2765b32964b37a151976243ab47396834a673a5b14800,[]⟩ tl) ⟨[63,448,3584],0x6985a7413069381a2448371659ab3985147b13562574bba0,[]⟩ tl) ⟨[2127,112,3968],0x6b487a165321785a57216948349ab7b40905860a2,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[1295,2544,3584],0xa529a093a92683b54b0625a3b08132695147,[]⟩ tl) ⟨[1055,1248,1792],0x5b896321a701370462802476159b27645740b6a0b5a83,[]⟩ tl))) ⟨[591,112,896],0x57a029348168367129b4a24168b4274b712a8738460b19a5,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[543,1248,1792],0xb4a8596723a4b3651383951a67b20914b6a20a2b4278,[]⟩ tl) ⟨[63,1216,1792],0x56b73a48291261b7428b74915354167a910b6587a042b093,[]⟩ tl) ⟨[1055,1120,1920],0x72a4108b96593b6718781239b0127a39348b27ab54560,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[2079,2528,3584],0x6013947ba5749a8b31b01424a91505a977120b286,[]⟩ tl) ⟨[159,1248,1792],0x7490652b83a32408a2157396617852a3a407bba642b91,[]⟩ tl)) ⟨[159,224,1792],0x3b7a9085461065b987a2a390586b582601907b426a29b413,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[655,1264,1792],0x2931a675b839575188475213bb67a8069ab01a24,[]⟩ tl) ⟨[63,2240,3840],0x5107a397b6a03515479a600295b376a8354b3a4918862,[]⟩ tl) ⟨[1071,2096,4032],0x62b924b0650b9a861683b26319a82157784,[]⟩ (E19B.Tree.node tl ⟨[2191,240,3840],0x75892a3b847a10457928397052a4ab51b78a150663,[]⟩ tl)))) ⟨[175,304,448],0x2510793b6487a9b385064ba4290386829311a95206b02647,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2079,2272,3840],0x5081a79ba597b42878b25614b324932ab6a4362310,[]⟩ tl) ⟨[1055,224,1792],0x16097425b386522b5483104381265ab05a306a896a90b917,[]⟩ tl) ⟨[559,1072,1984],0xb83a92165404387007b6954b97683604ab8a32251,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[1167,2288,3840],0x198428101625b4787b69a21b458459070b53a6,[]⟩ tl) ⟨[1167,240,1792],0x926853b71a0678549380b73a470295b7386b812a16104,[]⟩ tl)) ⟨[543,608,896],0xb38a549127685137ba4202b7965b7306a9253760a4b1198,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1055,2272,3840],0x79426694963418b714b98635b57422ba515a198a00,[]⟩ tl) ⟨[2079,224,3840],0x3815b92a870a4758b018520179bb6129739168ba65604,[]⟩ tl) ⟨[95,2144,3968],0x120b418b7435924ab875b79a182401853531706a6,[]⟩ (E19B.Tree.node tl ⟨[287,480,3584],0x97851a40623a78016919520374ab86a14731b94a83b05,[]⟩ tl))) ⟨[95,608,896],0xb28601a4753165a43029878439235ba1747923b1ba980056,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2079,480,3584],0x5b1a81a23b4567285416b3b92615a0499452760794038,[]⟩ tl) ⟨[543,1120,1920],0xa1b9675438243520a286092a35012b4827031ba154796,[]⟩ tl) ⟨[159,224,3840],0x2a5b91680365a8b971b809a2523a108b65b9727a14483,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[1055,2528,3584],0x16a92187071a92368bb49606a37982036482b3455,[]⟩ tl) ⟨[591,1136,1920],0xa3674b85193971514a9b058b75480a13920a43286,[]⟩ tl)) ⟨[1103,112,1920],0x18ab920743573a95b613589176260751293b4a2ab6418,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2319,496,3584],0x458603657a148763a14b95b5727a8b62072054293,[]⟩ tl) ⟨[1055,2144,3968],0x9a470884b3901764213867283a9a15b45a29b536,[]⟩ tl) ⟨[2079,2144,3968],0x5b3471326a18073580ba84ab51791a65176989b2,[]⟩ (E19B.Tree.node tl ⟨[159,2272,3840],0xa9104789b205ab7805a1320b8473521b494a371656,[]⟩ tl)))))

set_option maxHeartbeats 8000000 in
theorem chk_c12_6_pre : c12_6_pre.all (E19C.preQ 12 6 2 [1,1] c12_6_pre c12_6_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c12_6_start : E19C.startP 12 6 c12_6_pre c12_6_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c12_6_T : c12_6_T.all (E19C.rowT 12) = true := by
  decide +kernel

def c12_7_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(385,1,0xba9765432108),(386,1,0xba9765432180),(388,1,0xba9765432810),(392,1,0xba9765438210),(400,1,0xba9765483210),(416,1,0xba9765843210),(448,1,0xba9768543210),(641,1,0xba7965432108),(642,1,0xba7965432180),(644,1,0xba7965432810),(648,1,0xba7965438210),(656,1,0xba7965483210),(672,1,0xba7965843210),(704,1,0xba7968543210),(769,1,0xba7695432108),(770,1,0xba7695432180),(772,1,0xba7695432810),(776,1,0xba7695438210),(784,1,0xba7695483210),(800,1,0xba7695843210),(832,1,0xba7698543210),(896,2,0xba9876543210),(897,3,0xba8765432109),(898,3,0xba8765432190),(900,3,0xba8765432910),(904,3,0xba8765439210),(912,3,0xba8765493210),(928,3,0xba8765943210),(960,3,0xba8769543210),(1153,1,0xb7a965432108),(1154,1,0xb7a965432180),(1156,1,0xb7a965432810),(1160,1,0xb7a965438210),(1168,1,0xb7a965483210),(1184,1,0xb7a965843210),(1216,1,0xb7a968543210),(1281,1,0xb7a695432108),(1282,1,0xb7a695432180),(1284,1,0xb7a695432810),(1288,1,0xb7a695438210),(1296,1,0xb7a695483210),(1312,1,0xb7a695843210),(1344,1,0xb7a698543210),(1408,2,0xb9a876543210),(1409,3,0xb8a765432109),(1410,3,0xb8a765432190),(1412,3,0xb8a765432910),(1416,3,0xb8a765439210),(1424,3,0xb8a765493210),(1440,3,0xb8a765943210),(1472,3,0xb8a769543210),(1537,1,0xb76a95432108),(1538,1,0xb76a95432180),(1540,1,0xb76a95432810),(1544,1,0xb76a95438210),(1552,1,0xb76a95483210),(1568,1,0xb76a95843210),(1600,1,0xb76a98543210),(1664,2,0xb98a76543210),(1665,3,0xb87a65432109),(1666,3,0xb87a65432190),(1668,3,0xb87a65432910),(1672,3,0xb87a65439210),(1680,3,0xb87a65493210),(1696,3,0xb87a65943210),(1728,3,0xb87a69543210),(1792,2,0xb987a6543210),(1793,3,0xb876a5432109),(1794,3,0xb876a5432190),(1796,3,0xb876a5432910),(1800,3,0xb876a5439210),(1808,3,0xb876a5493210),(1824,3,0xb876a5943210),(1856,3,0xb876a9543210),(1920,4,0xba9876543210),(1921,5,0xb9876543210a),(1922,5,0xb987654321a0),(1924,5,0xb98765432a10),(1928,5,0xb9876543a210),(1936,5,0xb987654a3210)]

def c12_7_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(1952,5,0xb98765a43210),(1984,5,0xb9876a543210),(2177,1,0x7ba965432108),(2178,1,0x7ba965432180),(2180,1,0x7ba965432810),(2184,1,0x7ba965438210),(2192,1,0x7ba965483210),(2208,1,0x7ba965843210),(2240,1,0x7ba968543210),(2305,1,0x7ba695432108),(2306,1,0x7ba695432180),(2308,1,0x7ba695432810),(2312,1,0x7ba695438210),(2320,1,0x7ba695483210),(2336,1,0x7ba695843210),(2368,1,0x7ba698543210),(2432,2,0x9ba876543210),(2433,3,0x8ba765432109),(2434,3,0x8ba765432190),(2436,3,0x8ba765432910),(2440,3,0x8ba765439210),(2448,3,0x8ba765493210),(2464,3,0x8ba765943210),(2496,3,0x8ba769543210),(2561,1,0x7b6a95432108),(2562,1,0x7b6a95432180),(2564,1,0x7b6a95432810),(2568,1,0x7b6a95438210),(2576,1,0x7b6a95483210),(2592,1,0x7b6a95843210),(2624,1,0x7b6a98543210),(2688,2,0x9b8a76543210),(2689,3,0x8b7a65432109),(2690,3,0x8b7a65432190),(2692,3,0x8b7a65432910),(2696,3,0x8b7a65439210),(2704,3,0x8b7a65493210),(2720,3,0x8b7a65943210),(2752,3,0x8b7a69543210),(2816,2,0x9b87a6543210),(2817,3,0x8b76a5432109),(2818,3,0x8b76a5432190),(2820,3,0x8b76a5432910),(2824,3,0x8b76a5439210),(2832,3,0x8b76a5493210),(2848,3,0x8b76a5943210),(2880,3,0x8b76a9543210),(2944,4,0xab9876543210),(2945,5,0x9b876543210a),(2946,5,0x9b87654321a0),(2948,5,0x9b8765432a10),(2952,5,0x9b876543a210),(2960,5,0x9b87654a3210),(2976,5,0x9b8765a43210),(3008,5,0x9b876a543210),(3073,1,0x76ba95432108),(3074,1,0x76ba95432180),(3076,1,0x76ba95432810),(3080,1,0x76ba95438210),(3088,1,0x76ba95483210),(3104,1,0x76ba95843210),(3136,1,0x76ba98543210),(3200,2,0x98ba76543210),(3201,3,0x87ba65432109),(3202,3,0x87ba65432190),(3204,3,0x87ba65432910),(3208,3,0x87ba65439210),(3216,3,0x87ba65493210),(3232,3,0x87ba65943210),(3264,3,0x87ba69543210),(3328,2,0x98b7a6543210),(3329,3,0x87b6a5432109),(3330,3,0x87b6a5432190),(3332,3,0x87b6a5432910),(3336,3,0x87b6a5439210),(3344,3,0x87b6a5493210),(3360,3,0x87b6a5943210),(3392,3,0x87b6a9543210),(3456,4,0xa9b876543210),(3457,5,0x98b76543210a)]

def c12_7_pre0e2 : List (ℕ × ℕ × ℕ) :=
  [(3458,5,0x98b7654321a0),(3460,5,0x98b765432a10),(3464,5,0x98b76543a210),(3472,5,0x98b7654a3210),(3488,5,0x98b765a43210),(3520,5,0x98b76a543210),(3584,2,0x987ba6543210),(3585,3,0x876ba5432109),(3586,3,0x876ba5432190),(3588,3,0x876ba5432910),(3592,3,0x876ba5439210),(3600,3,0x876ba5493210),(3616,3,0x876ba5943210),(3648,3,0x876ba9543210),(3712,4,0xa98b76543210),(3713,5,0x987b6543210a),(3714,5,0x987b654321a0),(3716,5,0x987b65432a10),(3720,5,0x987b6543a210),(3728,5,0x987b654a3210),(3744,5,0x987b65a43210),(3776,5,0x987b6a543210),(3840,4,0xa987b6543210),(3841,5,0x9876b543210a),(3842,5,0x9876b54321a0),(3844,5,0x9876b5432a10),(3848,5,0x9876b543a210),(3856,5,0x9876b54a3210),(3872,5,0x9876b5a43210),(3904,5,0x9876ba543210),(3968,6,0xba9876543210),(3969,7,0xa9876543210b),(3970,7,0xa987654321b0),(3972,7,0xa98765432b10),(3976,7,0xa9876543b210),(3984,7,0xa987654b3210),(4000,7,0xa98765b43210),(4032,7,0xa9876b543210)]

def c12_7_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(577,0,0xba7659432108),(578,0,0xba7659432180),(580,0,0xba7659432810),(584,0,0xba7659438210),(592,0,0xba7659483210),(608,0,0xba7659843210),(641,0,0xba7695432108),(642,0,0xba7695432180),(644,0,0xba7695432810),(648,0,0xba7695438210),(656,0,0xba7695483210),(672,0,0xba7695843210),(1089,0,0xb7a659432108),(1090,0,0xb7a659432180),(1092,0,0xb7a659432810),(1096,0,0xb7a659438210),(1104,0,0xb7a659483210),(1120,0,0xb7a659843210),(1153,0,0xb7a695432108),(1154,0,0xb7a695432180),(1156,0,0xb7a695432810),(1160,0,0xb7a695438210),(1168,0,0xb7a695483210),(1184,0,0xb7a695843210),(1537,1,0xb9876543210a),(1538,1,0xb987654321a0),(1540,1,0xb98765432a10),(1544,1,0xb9876543a210),(1552,1,0xb987654a3210),(1568,1,0xb98765a43210),(1600,2,0xb9876a543210),(1601,3,0xb8765a432109),(1602,3,0xb8765a432190),(1604,3,0xb8765a432910),(1608,3,0xb8765a439210),(1616,3,0xb8765a493210),(1632,3,0xb8765a943210),(1664,2,0xb987a6543210),(1665,3,0xb876a5432109),(1666,3,0xb876a5432190),(1668,3,0xb876a5432910),(1672,3,0xb876a5439210),(1680,3,0xb876a5493210),(1696,3,0xb876a5943210),(1792,4,0xb98a76543210),(2113,0,0x7ba659432108),(2114,0,0x7ba659432180),(2116,0,0x7ba659432810),(2120,0,0x7ba659438210),(2128,0,0x7ba659483210),(2144,0,0x7ba659843210),(2177,0,0x7ba695432108),(2178,0,0x7ba695432180),(2180,0,0x7ba695432810),(2184,0,0x7ba695438210),(2192,0,0x7ba695483210),(2208,0,0x7ba695843210),(2561,1,0x9b876543210a),(2562,1,0x9b87654321a0),(2564,1,0x9b8765432a10),(2568,1,0x9b876543a210),(2576,1,0x9b87654a3210),(2592,1,0x9b8765a43210),(2624,2,0x9b876a543210),(2625,3,0x8b765a432109),(2626,3,0x8b765a432190),(2628,3,0x8b765a432910),(2632,3,0x8b765a439210),(2640,3,0x8b765a493210),(2656,3,0x8b765a943210),(2688,2,0x9b87a6543210),(2689,3,0x8b76a5432109),(2690,3,0x8b76a5432190),(2692,3,0x8b76a5432910),(2696,3,0x8b76a5439210),(2704,3,0x8b76a5493210),(2720,3,0x8b76a5943210),(2816,4,0x9b8a76543210),(3073,1,0x98b76543210a),(3074,1,0x98b7654321a0)]

def c12_7_pre1e1 : List (ℕ × ℕ × ℕ) :=
  [(3076,1,0x98b765432a10),(3080,1,0x98b76543a210),(3088,1,0x98b7654a3210),(3104,1,0x98b765a43210),(3136,2,0x98b76a543210),(3137,3,0x87b65a432109),(3138,3,0x87b65a432190),(3140,3,0x87b65a432910),(3144,3,0x87b65a439210),(3152,3,0x87b65a493210),(3168,3,0x87b65a943210),(3200,2,0x98b7a6543210),(3201,3,0x87b6a5432109),(3202,3,0x87b6a5432190),(3204,3,0x87b6a5432910),(3208,3,0x87b6a5439210),(3216,3,0x87b6a5493210),(3232,3,0x87b6a5943210),(3328,4,0x98ba76543210),(3584,5,0xba9876543210),(3585,6,0xa9876543210b),(3586,6,0xa987654321b0),(3588,6,0xa98765432b10),(3592,6,0xa9876543b210),(3600,6,0xa987654b3210),(3616,6,0xa98765b43210),(3648,7,0xa9876b543210),(3649,8,0x98765b43210a),(3650,8,0x98765b4321a0),(3652,8,0x98765b432a10),(3656,8,0x98765b43a210),(3664,8,0x98765b4a3210),(3680,8,0x98765ba43210),(3712,7,0xa987b6543210),(3713,8,0x9876b543210a),(3714,8,0x9876b54321a0),(3716,8,0x9876b5432a10),(3720,8,0x9876b543a210),(3728,8,0x9876b54a3210),(3744,8,0x9876b5a43210),(3840,9,0xa98b76543210)]

def c12_7_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(1153,10,0xb876a5432109),(1154,10,0xb876a5432190),(1156,10,0xb876a5432910),(1160,10,0xb876a5439210),(1168,10,0xb876a5493210),(1184,10,0xb876a5943210),(1216,10,0xb876a9543210),(1281,10,0xb87a65432109),(1282,10,0xb87a65432190),(1284,10,0xb87a65432910),(1288,10,0xb87a65439210),(1296,10,0xb87a65493210),(1312,10,0xb87a65943210),(1344,10,0xb87a69543210),(1537,10,0xb8a765432109),(1538,10,0xb8a765432190),(1540,10,0xb8a765432910),(1544,10,0xb8a765439210),(1552,10,0xb8a765493210),(1568,10,0xb8a765943210),(1600,10,0xb8a769543210),(2177,10,0x8b76a5432109),(2178,10,0x8b76a5432190),(2180,10,0x8b76a5432910),(2184,10,0x8b76a5439210),(2192,10,0x8b76a5493210),(2208,10,0x8b76a5943210),(2240,10,0x8b76a9543210),(2305,10,0x8b7a65432109),(2306,10,0x8b7a65432190),(2308,10,0x8b7a65432910),(2312,10,0x8b7a65439210),(2320,10,0x8b7a65493210),(2336,10,0x8b7a65943210),(2368,10,0x8b7a69543210),(2561,10,0x8ba765432109),(2562,10,0x8ba765432190),(2564,10,0x8ba765432910),(2568,10,0x8ba765439210),(2576,10,0x8ba765493210),(2592,10,0x8ba765943210),(2624,10,0x8ba769543210),(3073,11,0xa9876543210b),(3074,11,0xa987654321b0),(3076,11,0xa98765432b10),(3080,11,0xa9876543b210),(3088,11,0xa987654b3210),(3104,11,0xa98765b43210),(3136,11,0xa9876b543210),(3200,12,0xa987b6543210),(3201,13,0x9876b543210a),(3202,13,0x9876b54321a0),(3204,13,0x9876b5432a10),(3208,13,0x9876b543a210),(3216,13,0x9876b54a3210),(3232,13,0x9876b5a43210),(3264,13,0x9876ba543210),(3328,12,0xa98b76543210),(3329,13,0x987b6543210a),(3330,13,0x987b654321a0),(3332,13,0x987b65432a10),(3336,13,0x987b6543a210),(3344,13,0x987b654a3210),(3360,13,0x987b65a43210),(3392,13,0x987b6a543210),(3584,12,0xa9b876543210),(3585,13,0x98b76543210a),(3586,13,0x98b7654321a0),(3588,13,0x98b765432a10),(3592,13,0x98b76543a210),(3600,13,0x98b7654a3210),(3616,13,0x98b765a43210),(3648,13,0x98b76a543210)]

def c12_7_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(1089,14,0xb8765a432109),(1090,14,0xb8765a432190),(1092,14,0xb8765a432910),(1096,14,0xb8765a439210),(1104,14,0xb8765a493210),(1120,14,0xb8765a943210),(1153,14,0xb876a5432109),(1154,14,0xb876a5432190),(1156,14,0xb876a5432910),(1160,14,0xb876a5439210),(1168,14,0xb876a5493210),(1184,14,0xb876a5943210),(1281,14,0xb87a65432109),(1282,14,0xb87a65432190),(1284,14,0xb87a65432910),(1288,14,0xb87a65439210),(1296,14,0xb87a65493210),(1312,14,0xb87a65943210),(2113,14,0x8b765a432109),(2114,14,0x8b765a432190),(2116,14,0x8b765a432910),(2120,14,0x8b765a439210),(2128,14,0x8b765a493210),(2144,14,0x8b765a943210),(2177,14,0x8b76a5432109),(2178,14,0x8b76a5432190),(2180,14,0x8b76a5432910),(2184,14,0x8b76a5439210),(2192,14,0x8b76a5493210),(2208,14,0x8b76a5943210),(2305,14,0x8b7a65432109),(2306,14,0x8b7a65432190),(2308,14,0x8b7a65432910),(2312,14,0x8b7a65439210),(2320,14,0x8b7a65493210),(2336,14,0x8b7a65943210),(3073,15,0xa9876543210b),(3074,15,0xa987654321b0),(3076,15,0xa98765432b10),(3080,15,0xa9876543b210),(3088,15,0xa987654b3210),(3104,15,0xa98765b43210),(3136,16,0xa9876b543210),(3137,17,0x98765b43210a),(3138,17,0x98765b4321a0),(3140,17,0x98765b432a10),(3144,17,0x98765b43a210),(3152,17,0x98765b4a3210),(3168,17,0x98765ba43210),(3200,16,0xa987b6543210),(3201,17,0x9876b543210a),(3202,17,0x9876b54321a0),(3204,17,0x9876b5432a10),(3208,17,0x9876b543a210),(3216,17,0x9876b54a3210),(3232,17,0x9876b5a43210),(3328,16,0xa98b76543210),(3329,17,0x987b6543210a),(3330,17,0x987b654321a0),(3332,17,0x987b65432a10),(3336,17,0x987b6543a210),(3344,17,0x987b654a3210),(3360,17,0x987b65a43210),(3584,18,0xa9b876543210)]

def c12_7_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(2177,19,0x9876b543210a),(2178,19,0x9876b54321a0),(2180,19,0x9876b5432a10),(2184,19,0x9876b543a210),(2192,19,0x9876b54a3210),(2208,19,0x9876b5a43210),(2240,19,0x9876ba543210),(2305,19,0x987b6543210a),(2306,19,0x987b654321a0),(2308,19,0x987b65432a10),(2312,19,0x987b6543a210),(2320,19,0x987b654a3210),(2336,19,0x987b65a43210),(2368,19,0x987b6a543210),(2561,19,0x98b76543210a),(2562,19,0x98b7654321a0),(2564,19,0x98b765432a10),(2568,19,0x98b76543a210),(2576,19,0x98b7654a3210),(2592,19,0x98b765a43210),(2624,19,0x98b76a543210),(3073,19,0x9b876543210a),(3074,19,0x9b87654321a0),(3076,19,0x9b8765432a10),(3080,19,0x9b876543a210),(3088,19,0x9b87654a3210),(3104,19,0x9b8765a43210),(3136,19,0x9b876a543210)]

def c12_7_pre5e0 : List (ℕ × ℕ × ℕ) :=
  [(2113,20,0x98765b43210a),(2114,20,0x98765b4321a0),(2116,20,0x98765b432a10),(2120,20,0x98765b43a210),(2128,20,0x98765b4a3210),(2144,20,0x98765ba43210),(2177,20,0x9876b543210a),(2178,20,0x9876b54321a0),(2180,20,0x9876b5432a10),(2184,20,0x9876b543a210),(2192,20,0x9876b54a3210),(2208,20,0x9876b5a43210),(2305,20,0x987b6543210a),(2306,20,0x987b654321a0),(2308,20,0x987b65432a10),(2312,20,0x987b6543a210),(2320,20,0x987b654a3210),(2336,20,0x987b65a43210),(2561,20,0x98b76543210a),(2562,20,0x98b7654321a0),(2564,20,0x98b765432a10),(2568,20,0x98b76543a210),(2576,20,0x98b7654a3210),(2592,20,0x98b765a43210)]

def c12_7_start0 : List (ℕ × ℕ × ℕ) :=
  [(127,0,0xba9876543210),(191,0,0xba9867543210),(223,0,0xba9865743210),(239,0,0xba9865473210),(247,0,0xba9865437210),(251,0,0xba9865432710),(253,0,0xba9865432170),(254,0,0xba9865432107),(319,0,0xba9687543210),(351,0,0xba9685743210),(367,0,0xba9685473210),(375,0,0xba9685437210),(379,0,0xba9685432710),(381,0,0xba9685432170),(382,0,0xba9685432107),(415,0,0xba9658743210),(431,0,0xba9658473210),(439,0,0xba9658437210),(443,0,0xba9658432710),(445,0,0xba9658432170),(446,0,0xba9658432107),(463,0,0xba9654873210),(471,0,0xba9654837210),(475,0,0xba9654832710),(477,0,0xba9654832170),(478,0,0xba9654832107),(487,0,0xba9654387210),(491,0,0xba9654382710),(493,0,0xba9654382170),(494,0,0xba9654382107),(499,0,0xba9654328710),(501,0,0xba9654328170),(502,0,0xba9654328107),(505,0,0xba9654321870),(506,0,0xba9654321807),(508,0,0xba9654321087),(575,0,0xba6987543210),(607,0,0xba6985743210),(623,0,0xba6985473210),(631,0,0xba6985437210),(635,0,0xba6985432710),(637,0,0xba6985432170),(638,0,0xba6985432107),(671,0,0xba6958743210),(687,0,0xba6958473210),(695,0,0xba6958437210),(699,0,0xba6958432710),(701,0,0xba6958432170),(702,0,0xba6958432107),(719,0,0xba6954873210),(727,0,0xba6954837210),(731,0,0xba6954832710),(733,0,0xba6954832170),(734,0,0xba6954832107),(743,0,0xba6954387210),(747,0,0xba6954382710),(749,0,0xba6954382170),(750,0,0xba6954382107),(755,0,0xba6954328710),(757,0,0xba6954328170),(758,0,0xba6954328107),(761,0,0xba6954321870),(762,0,0xba6954321807),(764,0,0xba6954321087),(799,0,0xba6598743210),(815,0,0xba6598473210),(823,0,0xba6598437210),(827,0,0xba6598432710),(829,0,0xba6598432170),(830,0,0xba6598432107),(847,0,0xba6594873210),(855,0,0xba6594837210),(859,0,0xba6594832710),(861,0,0xba6594832170),(862,0,0xba6594832107),(871,0,0xba6594387210),(875,0,0xba6594382710),(877,0,0xba6594382170),(878,0,0xba6594382107),(883,0,0xba6594328710)]

def c12_7_start1 : List (ℕ × ℕ × ℕ) :=
  [(885,0,0xba6594328170),(886,0,0xba6594328107),(889,0,0xba6594321870),(890,0,0xba6594321807),(892,0,0xba6594321087),(911,0,0xba6549873210),(919,0,0xba6549837210),(923,0,0xba6549832710),(925,0,0xba6549832170),(926,0,0xba6549832107),(935,0,0xba6549387210),(939,0,0xba6549382710),(941,0,0xba6549382170),(942,0,0xba6549382107),(947,0,0xba6549328710),(949,0,0xba6549328170),(950,0,0xba6549328107),(953,0,0xba6549321870),(954,0,0xba6549321807),(956,0,0xba6549321087),(967,0,0xba6543987210),(971,0,0xba6543982710),(973,0,0xba6543982170),(974,0,0xba6543982107),(979,0,0xba6543928710),(981,0,0xba6543928170),(982,0,0xba6543928107),(985,0,0xba6543921870),(986,0,0xba6543921807),(988,0,0xba6543921087),(995,0,0xba6543298710),(997,0,0xba6543298170),(998,0,0xba6543298107),(1001,0,0xba6543291870),(1002,0,0xba6543291807),(1004,0,0xba6543291087),(1009,0,0xba6543219870),(1010,0,0xba6543219807),(1012,0,0xba6543219087),(1016,0,0xba6543210987),(1087,0,0xb6a987543210),(1119,0,0xb6a985743210),(1135,0,0xb6a985473210),(1143,0,0xb6a985437210),(1147,0,0xb6a985432710),(1149,0,0xb6a985432170),(1150,0,0xb6a985432107),(1183,0,0xb6a958743210),(1199,0,0xb6a958473210),(1207,0,0xb6a958437210),(1211,0,0xb6a958432710),(1213,0,0xb6a958432170),(1214,0,0xb6a958432107),(1231,0,0xb6a954873210),(1239,0,0xb6a954837210),(1243,0,0xb6a954832710),(1245,0,0xb6a954832170),(1246,0,0xb6a954832107),(1255,0,0xb6a954387210),(1259,0,0xb6a954382710),(1261,0,0xb6a954382170),(1262,0,0xb6a954382107),(1267,0,0xb6a954328710),(1269,0,0xb6a954328170),(1270,0,0xb6a954328107),(1273,0,0xb6a954321870),(1274,0,0xb6a954321807),(1276,0,0xb6a954321087),(1311,0,0xb6a598743210),(1327,0,0xb6a598473210),(1335,0,0xb6a598437210),(1339,0,0xb6a598432710),(1341,0,0xb6a598432170),(1342,0,0xb6a598432107),(1359,0,0xb6a594873210),(1367,0,0xb6a594837210),(1371,0,0xb6a594832710),(1373,0,0xb6a594832170),(1374,0,0xb6a594832107),(1383,0,0xb6a594387210)]

def c12_7_start2 : List (ℕ × ℕ × ℕ) :=
  [(1387,0,0xb6a594382710),(1389,0,0xb6a594382170),(1390,0,0xb6a594382107),(1395,0,0xb6a594328710),(1397,0,0xb6a594328170),(1398,0,0xb6a594328107),(1401,0,0xb6a594321870),(1402,0,0xb6a594321807),(1404,0,0xb6a594321087),(1423,0,0xb6a549873210),(1431,0,0xb6a549837210),(1435,0,0xb6a549832710),(1437,0,0xb6a549832170),(1438,0,0xb6a549832107),(1447,0,0xb6a549387210),(1451,0,0xb6a549382710),(1453,0,0xb6a549382170),(1454,0,0xb6a549382107),(1459,0,0xb6a549328710),(1461,0,0xb6a549328170),(1462,0,0xb6a549328107),(1465,0,0xb6a549321870),(1466,0,0xb6a549321807),(1468,0,0xb6a549321087),(1479,0,0xb6a543987210),(1483,0,0xb6a543982710),(1485,0,0xb6a543982170),(1486,0,0xb6a543982107),(1491,0,0xb6a543928710),(1493,0,0xb6a543928170),(1494,0,0xb6a543928107),(1497,0,0xb6a543921870),(1498,0,0xb6a543921807),(1500,0,0xb6a543921087),(1507,0,0xb6a543298710),(1509,0,0xb6a543298170),(1510,0,0xb6a543298107),(1513,0,0xb6a543291870),(1514,0,0xb6a543291807),(1516,0,0xb6a543291087),(1521,0,0xb6a543219870),(1522,0,0xb6a543219807),(1524,0,0xb6a543219087),(1528,0,0xb6a543210987),(1567,0,0xb65a98743210),(1583,0,0xb65a98473210),(1591,0,0xb65a98437210),(1595,0,0xb65a98432710),(1597,0,0xb65a98432170),(1598,0,0xb65a98432107),(1615,0,0xb65a94873210),(1623,0,0xb65a94837210),(1627,0,0xb65a94832710),(1629,0,0xb65a94832170),(1630,0,0xb65a94832107),(1639,0,0xb65a94387210),(1643,0,0xb65a94382710),(1645,0,0xb65a94382170),(1646,0,0xb65a94382107),(1651,0,0xb65a94328710),(1653,0,0xb65a94328170),(1654,0,0xb65a94328107),(1657,0,0xb65a94321870),(1658,0,0xb65a94321807),(1660,0,0xb65a94321087),(1679,0,0xb65a49873210),(1687,0,0xb65a49837210),(1691,0,0xb65a49832710),(1693,0,0xb65a49832170),(1694,0,0xb65a49832107),(1703,0,0xb65a49387210),(1707,0,0xb65a49382710),(1709,0,0xb65a49382170),(1710,0,0xb65a49382107),(1715,0,0xb65a49328710),(1717,0,0xb65a49328170),(1718,0,0xb65a49328107),(1721,0,0xb65a49321870),(1722,0,0xb65a49321807),(1724,0,0xb65a49321087)]

def c12_7_start3 : List (ℕ × ℕ × ℕ) :=
  [(1735,0,0xb65a43987210),(1739,0,0xb65a43982710),(1741,0,0xb65a43982170),(1742,0,0xb65a43982107),(1747,0,0xb65a43928710),(1749,0,0xb65a43928170),(1750,0,0xb65a43928107),(1753,0,0xb65a43921870),(1754,0,0xb65a43921807),(1756,0,0xb65a43921087),(1763,0,0xb65a43298710),(1765,0,0xb65a43298170),(1766,0,0xb65a43298107),(1769,0,0xb65a43291870),(1770,0,0xb65a43291807),(1772,0,0xb65a43291087),(1777,0,0xb65a43219870),(1778,0,0xb65a43219807),(1780,0,0xb65a43219087),(1784,0,0xb65a43210987),(1807,0,0xb654a9873210),(1815,0,0xb654a9837210),(1819,0,0xb654a9832710),(1821,0,0xb654a9832170),(1822,0,0xb654a9832107),(1831,0,0xb654a9387210),(1835,0,0xb654a9382710),(1837,0,0xb654a9382170),(1838,0,0xb654a9382107),(1843,0,0xb654a9328710),(1845,0,0xb654a9328170),(1846,0,0xb654a9328107),(1849,0,0xb654a9321870),(1850,0,0xb654a9321807),(1852,0,0xb654a9321087),(1863,0,0xb654a3987210),(1867,0,0xb654a3982710),(1869,0,0xb654a3982170),(1870,0,0xb654a3982107),(1875,0,0xb654a3928710),(1877,0,0xb654a3928170),(1878,0,0xb654a3928107),(1881,0,0xb654a3921870),(1882,0,0xb654a3921807),(1884,0,0xb654a3921087),(1891,0,0xb654a3298710),(1893,0,0xb654a3298170),(1894,0,0xb654a3298107),(1897,0,0xb654a3291870),(1898,0,0xb654a3291807),(1900,0,0xb654a3291087),(1905,0,0xb654a3219870),(1906,0,0xb654a3219807),(1908,0,0xb654a3219087),(1912,0,0xb654a3210987),(1927,0,0xb6543a987210),(1931,0,0xb6543a982710),(1933,0,0xb6543a982170),(1934,0,0xb6543a982107),(1939,0,0xb6543a928710),(1941,0,0xb6543a928170),(1942,0,0xb6543a928107),(1945,0,0xb6543a921870),(1946,0,0xb6543a921807),(1948,0,0xb6543a921087),(1955,0,0xb6543a298710),(1957,0,0xb6543a298170),(1958,0,0xb6543a298107),(1961,0,0xb6543a291870),(1962,0,0xb6543a291807),(1964,0,0xb6543a291087),(1969,0,0xb6543a219870),(1970,0,0xb6543a219807),(1972,0,0xb6543a219087),(1976,0,0xb6543a210987),(1987,0,0xb65432a98710),(1989,0,0xb65432a98170),(1990,0,0xb65432a98107),(1993,0,0xb65432a91870),(1994,0,0xb65432a91807)]

def c12_7_start4 : List (ℕ × ℕ × ℕ) :=
  [(1996,0,0xb65432a91087),(2001,0,0xb65432a19870),(2002,0,0xb65432a19807),(2004,0,0xb65432a19087),(2008,0,0xb65432a10987),(2017,0,0xb654321a9870),(2018,0,0xb654321a9807),(2020,0,0xb654321a9087),(2024,0,0xb654321a0987),(2032,0,0xb6543210a987),(2111,0,0x6ba987543210),(2143,0,0x6ba985743210),(2159,0,0x6ba985473210),(2167,0,0x6ba985437210),(2171,0,0x6ba985432710),(2173,0,0x6ba985432170),(2174,0,0x6ba985432107),(2207,0,0x6ba958743210),(2223,0,0x6ba958473210),(2231,0,0x6ba958437210),(2235,0,0x6ba958432710),(2237,0,0x6ba958432170),(2238,0,0x6ba958432107),(2255,0,0x6ba954873210),(2263,0,0x6ba954837210),(2267,0,0x6ba954832710),(2269,0,0x6ba954832170),(2270,0,0x6ba954832107),(2279,0,0x6ba954387210),(2283,0,0x6ba954382710),(2285,0,0x6ba954382170),(2286,0,0x6ba954382107),(2291,0,0x6ba954328710),(2293,0,0x6ba954328170),(2294,0,0x6ba954328107),(2297,0,0x6ba954321870),(2298,0,0x6ba954321807),(2300,0,0x6ba954321087),(2335,0,0x6ba598743210),(2351,0,0x6ba598473210),(2359,0,0x6ba598437210),(2363,0,0x6ba598432710),(2365,0,0x6ba598432170),(2366,0,0x6ba598432107),(2383,0,0x6ba594873210),(2391,0,0x6ba594837210),(2395,0,0x6ba594832710),(2397,0,0x6ba594832170),(2398,0,0x6ba594832107),(2407,0,0x6ba594387210),(2411,0,0x6ba594382710),(2413,0,0x6ba594382170),(2414,0,0x6ba594382107),(2419,0,0x6ba594328710),(2421,0,0x6ba594328170),(2422,0,0x6ba594328107),(2425,0,0x6ba594321870),(2426,0,0x6ba594321807),(2428,0,0x6ba594321087),(2447,0,0x6ba549873210),(2455,0,0x6ba549837210),(2459,0,0x6ba549832710),(2461,0,0x6ba549832170),(2462,0,0x6ba549832107),(2471,0,0x6ba549387210),(2475,0,0x6ba549382710),(2477,0,0x6ba549382170),(2478,0,0x6ba549382107),(2483,0,0x6ba549328710),(2485,0,0x6ba549328170),(2486,0,0x6ba549328107),(2489,0,0x6ba549321870),(2490,0,0x6ba549321807),(2492,0,0x6ba549321087),(2503,0,0x6ba543987210),(2507,0,0x6ba543982710),(2509,0,0x6ba543982170),(2510,0,0x6ba543982107),(2515,0,0x6ba543928710),(2517,0,0x6ba543928170)]

def c12_7_start5 : List (ℕ × ℕ × ℕ) :=
  [(2518,0,0x6ba543928107),(2521,0,0x6ba543921870),(2522,0,0x6ba543921807),(2524,0,0x6ba543921087),(2531,0,0x6ba543298710),(2533,0,0x6ba543298170),(2534,0,0x6ba543298107),(2537,0,0x6ba543291870),(2538,0,0x6ba543291807),(2540,0,0x6ba543291087),(2545,0,0x6ba543219870),(2546,0,0x6ba543219807),(2548,0,0x6ba543219087),(2552,0,0x6ba543210987),(2591,0,0x6b5a98743210),(2607,0,0x6b5a98473210),(2615,0,0x6b5a98437210),(2619,0,0x6b5a98432710),(2621,0,0x6b5a98432170),(2622,0,0x6b5a98432107),(2639,0,0x6b5a94873210),(2647,0,0x6b5a94837210),(2651,0,0x6b5a94832710),(2653,0,0x6b5a94832170),(2654,0,0x6b5a94832107),(2663,0,0x6b5a94387210),(2667,0,0x6b5a94382710),(2669,0,0x6b5a94382170),(2670,0,0x6b5a94382107),(2675,0,0x6b5a94328710),(2677,0,0x6b5a94328170),(2678,0,0x6b5a94328107),(2681,0,0x6b5a94321870),(2682,0,0x6b5a94321807),(2684,0,0x6b5a94321087),(2703,0,0x6b5a49873210),(2711,0,0x6b5a49837210),(2715,0,0x6b5a49832710),(2717,0,0x6b5a49832170),(2718,0,0x6b5a49832107),(2727,0,0x6b5a49387210),(2731,0,0x6b5a49382710),(2733,0,0x6b5a49382170),(2734,0,0x6b5a49382107),(2739,0,0x6b5a49328710),(2741,0,0x6b5a49328170),(2742,0,0x6b5a49328107),(2745,0,0x6b5a49321870),(2746,0,0x6b5a49321807),(2748,0,0x6b5a49321087),(2759,0,0x6b5a43987210),(2763,0,0x6b5a43982710),(2765,0,0x6b5a43982170),(2766,0,0x6b5a43982107),(2771,0,0x6b5a43928710),(2773,0,0x6b5a43928170),(2774,0,0x6b5a43928107),(2777,0,0x6b5a43921870),(2778,0,0x6b5a43921807),(2780,0,0x6b5a43921087),(2787,0,0x6b5a43298710),(2789,0,0x6b5a43298170),(2790,0,0x6b5a43298107),(2793,0,0x6b5a43291870),(2794,0,0x6b5a43291807),(2796,0,0x6b5a43291087),(2801,0,0x6b5a43219870),(2802,0,0x6b5a43219807),(2804,0,0x6b5a43219087),(2808,0,0x6b5a43210987),(2831,0,0x6b54a9873210),(2839,0,0x6b54a9837210),(2843,0,0x6b54a9832710),(2845,0,0x6b54a9832170),(2846,0,0x6b54a9832107),(2855,0,0x6b54a9387210),(2859,0,0x6b54a9382710),(2861,0,0x6b54a9382170),(2862,0,0x6b54a9382107),(2867,0,0x6b54a9328710)]

def c12_7_start6 : List (ℕ × ℕ × ℕ) :=
  [(2869,0,0x6b54a9328170),(2870,0,0x6b54a9328107),(2873,0,0x6b54a9321870),(2874,0,0x6b54a9321807),(2876,0,0x6b54a9321087),(2887,0,0x6b54a3987210),(2891,0,0x6b54a3982710),(2893,0,0x6b54a3982170),(2894,0,0x6b54a3982107),(2899,0,0x6b54a3928710),(2901,0,0x6b54a3928170),(2902,0,0x6b54a3928107),(2905,0,0x6b54a3921870),(2906,0,0x6b54a3921807),(2908,0,0x6b54a3921087),(2915,0,0x6b54a3298710),(2917,0,0x6b54a3298170),(2918,0,0x6b54a3298107),(2921,0,0x6b54a3291870),(2922,0,0x6b54a3291807),(2924,0,0x6b54a3291087),(2929,0,0x6b54a3219870),(2930,0,0x6b54a3219807),(2932,0,0x6b54a3219087),(2936,0,0x6b54a3210987),(2951,0,0x6b543a987210),(2955,0,0x6b543a982710),(2957,0,0x6b543a982170),(2958,0,0x6b543a982107),(2963,0,0x6b543a928710),(2965,0,0x6b543a928170),(2966,0,0x6b543a928107),(2969,0,0x6b543a921870),(2970,0,0x6b543a921807),(2972,0,0x6b543a921087),(2979,0,0x6b543a298710),(2981,0,0x6b543a298170),(2982,0,0x6b543a298107),(2985,0,0x6b543a291870),(2986,0,0x6b543a291807),(2988,0,0x6b543a291087),(2993,0,0x6b543a219870),(2994,0,0x6b543a219807),(2996,0,0x6b543a219087),(3000,0,0x6b543a210987),(3011,0,0x6b5432a98710),(3013,0,0x6b5432a98170),(3014,0,0x6b5432a98107),(3017,0,0x6b5432a91870),(3018,0,0x6b5432a91807),(3020,0,0x6b5432a91087),(3025,0,0x6b5432a19870),(3026,0,0x6b5432a19807),(3028,0,0x6b5432a19087),(3032,0,0x6b5432a10987),(3041,0,0x6b54321a9870),(3042,0,0x6b54321a9807),(3044,0,0x6b54321a9087),(3048,0,0x6b54321a0987),(3056,0,0x6b543210a987),(3103,0,0x65ba98743210),(3119,0,0x65ba98473210),(3127,0,0x65ba98437210),(3131,0,0x65ba98432710),(3133,0,0x65ba98432170),(3134,0,0x65ba98432107),(3151,0,0x65ba94873210),(3159,0,0x65ba94837210),(3163,0,0x65ba94832710),(3165,0,0x65ba94832170),(3166,0,0x65ba94832107),(3175,0,0x65ba94387210),(3179,0,0x65ba94382710),(3181,0,0x65ba94382170),(3182,0,0x65ba94382107),(3187,0,0x65ba94328710),(3189,0,0x65ba94328170),(3190,0,0x65ba94328107),(3193,0,0x65ba94321870),(3194,0,0x65ba94321807)]

def c12_7_start7 : List (ℕ × ℕ × ℕ) :=
  [(3196,0,0x65ba94321087),(3215,0,0x65ba49873210),(3223,0,0x65ba49837210),(3227,0,0x65ba49832710),(3229,0,0x65ba49832170),(3230,0,0x65ba49832107),(3239,0,0x65ba49387210),(3243,0,0x65ba49382710),(3245,0,0x65ba49382170),(3246,0,0x65ba49382107),(3251,0,0x65ba49328710),(3253,0,0x65ba49328170),(3254,0,0x65ba49328107),(3257,0,0x65ba49321870),(3258,0,0x65ba49321807),(3260,0,0x65ba49321087),(3271,0,0x65ba43987210),(3275,0,0x65ba43982710),(3277,0,0x65ba43982170),(3278,0,0x65ba43982107),(3283,0,0x65ba43928710),(3285,0,0x65ba43928170),(3286,0,0x65ba43928107),(3289,0,0x65ba43921870),(3290,0,0x65ba43921807),(3292,0,0x65ba43921087),(3299,0,0x65ba43298710),(3301,0,0x65ba43298170),(3302,0,0x65ba43298107),(3305,0,0x65ba43291870),(3306,0,0x65ba43291807),(3308,0,0x65ba43291087),(3313,0,0x65ba43219870),(3314,0,0x65ba43219807),(3316,0,0x65ba43219087),(3320,0,0x65ba43210987),(3343,0,0x65b4a9873210),(3351,0,0x65b4a9837210),(3355,0,0x65b4a9832710),(3357,0,0x65b4a9832170),(3358,0,0x65b4a9832107),(3367,0,0x65b4a9387210),(3371,0,0x65b4a9382710),(3373,0,0x65b4a9382170),(3374,0,0x65b4a9382107),(3379,0,0x65b4a9328710),(3381,0,0x65b4a9328170),(3382,0,0x65b4a9328107),(3385,0,0x65b4a9321870),(3386,0,0x65b4a9321807),(3388,0,0x65b4a9321087),(3399,0,0x65b4a3987210),(3403,0,0x65b4a3982710),(3405,0,0x65b4a3982170),(3406,0,0x65b4a3982107),(3411,0,0x65b4a3928710),(3413,0,0x65b4a3928170),(3414,0,0x65b4a3928107),(3417,0,0x65b4a3921870),(3418,0,0x65b4a3921807),(3420,0,0x65b4a3921087),(3427,0,0x65b4a3298710),(3429,0,0x65b4a3298170),(3430,0,0x65b4a3298107),(3433,0,0x65b4a3291870),(3434,0,0x65b4a3291807),(3436,0,0x65b4a3291087),(3441,0,0x65b4a3219870),(3442,0,0x65b4a3219807),(3444,0,0x65b4a3219087),(3448,0,0x65b4a3210987),(3463,0,0x65b43a987210),(3467,0,0x65b43a982710),(3469,0,0x65b43a982170),(3470,0,0x65b43a982107),(3475,0,0x65b43a928710),(3477,0,0x65b43a928170),(3478,0,0x65b43a928107),(3481,0,0x65b43a921870),(3482,0,0x65b43a921807)]

def c12_7_start8 : List (ℕ × ℕ × ℕ) :=
  [(3484,0,0x65b43a921087),(3491,0,0x65b43a298710),(3493,0,0x65b43a298170),(3494,0,0x65b43a298107),(3497,0,0x65b43a291870),(3498,0,0x65b43a291807),(3500,0,0x65b43a291087),(3505,0,0x65b43a219870),(3506,0,0x65b43a219807),(3508,0,0x65b43a219087),(3512,0,0x65b43a210987),(3523,0,0x65b432a98710),(3525,0,0x65b432a98170),(3526,0,0x65b432a98107),(3529,0,0x65b432a91870),(3530,0,0x65b432a91807),(3532,0,0x65b432a91087),(3537,0,0x65b432a19870),(3538,0,0x65b432a19807),(3540,0,0x65b432a19087),(3544,0,0x65b432a10987),(3553,0,0x65b4321a9870),(3554,0,0x65b4321a9807),(3556,0,0x65b4321a9087),(3560,0,0x65b4321a0987),(3568,0,0x65b43210a987),(3599,0,0x654ba9873210),(3607,0,0x654ba9837210),(3611,0,0x654ba9832710),(3613,0,0x654ba9832170),(3614,0,0x654ba9832107),(3623,0,0x654ba9387210),(3627,0,0x654ba9382710),(3629,0,0x654ba9382170),(3630,0,0x654ba9382107),(3635,0,0x654ba9328710),(3637,0,0x654ba9328170),(3638,0,0x654ba9328107),(3641,0,0x654ba9321870),(3642,0,0x654ba9321807),(3644,0,0x654ba9321087),(3655,0,0x654ba3987210),(3659,0,0x654ba3982710),(3661,0,0x654ba3982170),(3662,0,0x654ba3982107),(3667,0,0x654ba3928710),(3669,0,0x654ba3928170),(3670,0,0x654ba3928107),(3673,0,0x654ba3921870),(3674,0,0x654ba3921807),(3676,0,0x654ba3921087),(3683,0,0x654ba3298710),(3685,0,0x654ba3298170),(3686,0,0x654ba3298107),(3689,0,0x654ba3291870),(3690,0,0x654ba3291807),(3692,0,0x654ba3291087),(3697,0,0x654ba3219870),(3698,0,0x654ba3219807),(3700,0,0x654ba3219087),(3704,0,0x654ba3210987),(3719,0,0x654b3a987210),(3723,0,0x654b3a982710),(3725,0,0x654b3a982170),(3726,0,0x654b3a982107),(3731,0,0x654b3a928710),(3733,0,0x654b3a928170),(3734,0,0x654b3a928107),(3737,0,0x654b3a921870),(3738,0,0x654b3a921807),(3740,0,0x654b3a921087),(3747,0,0x654b3a298710),(3749,0,0x654b3a298170),(3750,0,0x654b3a298107),(3753,0,0x654b3a291870),(3754,0,0x654b3a291807),(3756,0,0x654b3a291087),(3761,0,0x654b3a219870),(3762,0,0x654b3a219807),(3764,0,0x654b3a219087)]

def c12_7_start9 : List (ℕ × ℕ × ℕ) :=
  [(3768,0,0x654b3a210987),(3779,0,0x654b32a98710),(3781,0,0x654b32a98170),(3782,0,0x654b32a98107),(3785,0,0x654b32a91870),(3786,0,0x654b32a91807),(3788,0,0x654b32a91087),(3793,0,0x654b32a19870),(3794,0,0x654b32a19807),(3796,0,0x654b32a19087),(3800,0,0x654b32a10987),(3809,0,0x654b321a9870),(3810,0,0x654b321a9807),(3812,0,0x654b321a9087),(3816,0,0x654b321a0987),(3824,0,0x654b3210a987),(3847,0,0x6543ba987210),(3851,0,0x6543ba982710),(3853,0,0x6543ba982170),(3854,0,0x6543ba982107),(3859,0,0x6543ba928710),(3861,0,0x6543ba928170),(3862,0,0x6543ba928107),(3865,0,0x6543ba921870),(3866,0,0x6543ba921807),(3868,0,0x6543ba921087),(3875,0,0x6543ba298710),(3877,0,0x6543ba298170),(3878,0,0x6543ba298107),(3881,0,0x6543ba291870),(3882,0,0x6543ba291807),(3884,0,0x6543ba291087),(3889,0,0x6543ba219870),(3890,0,0x6543ba219807),(3892,0,0x6543ba219087),(3896,0,0x6543ba210987),(3907,0,0x6543b2a98710),(3909,0,0x6543b2a98170),(3910,0,0x6543b2a98107),(3913,0,0x6543b2a91870),(3914,0,0x6543b2a91807),(3916,0,0x6543b2a91087),(3921,0,0x6543b2a19870),(3922,0,0x6543b2a19807),(3924,0,0x6543b2a19087),(3928,0,0x6543b2a10987),(3937,0,0x6543b21a9870),(3938,0,0x6543b21a9807),(3940,0,0x6543b21a9087),(3944,0,0x6543b21a0987),(3952,0,0x6543b210a987),(3971,0,0x65432ba98710),(3973,0,0x65432ba98170),(3974,0,0x65432ba98107),(3977,0,0x65432ba91870),(3978,0,0x65432ba91807),(3980,0,0x65432ba91087),(3985,0,0x65432ba19870),(3986,0,0x65432ba19807),(3988,0,0x65432ba19087),(3992,0,0x65432ba10987),(4001,0,0x65432b1a9870),(4002,0,0x65432b1a9807),(4004,0,0x65432b1a9087),(4008,0,0x65432b1a0987),(4016,0,0x65432b10a987),(4033,0,0x654321ba9870),(4034,0,0x654321ba9807),(4036,0,0x654321ba9087),(4040,0,0x654321ba0987),(4048,0,0x654321b0a987),(4064,0,0x6543210ba987)]

def c12_7_pre : List E19Cert.Row :=
  [⟨[127],0,c12_7_pre0e0 ++ c12_7_pre0e1 ++ c12_7_pre0e2⟩,⟨[319,448],0,c12_7_pre1e0 ++ c12_7_pre1e1⟩,⟨[127,896],0,c12_7_pre2e0⟩,⟨[575,960],0,c12_7_pre3e0⟩,⟨[127,1920],0,c12_7_pre4e0⟩,⟨[1087,1984],0,c12_7_pre5e0⟩,⟨[127,3968],0,[]⟩,⟨[2111,4032],0,[]⟩]

def c12_7_start : List (ℕ × ℕ × ℕ) :=
  c12_7_start0 ++ c12_7_start1 ++ c12_7_start2 ++ c12_7_start3 ++ c12_7_start4 ++ c12_7_start5 ++ c12_7_start6 ++ c12_7_start7 ++ c12_7_start8 ++ c12_7_start9

def c12_7_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2335,480,3584],0x6a1807629a53371b826a0b3521652b44a305497,[]⟩ tl) ⟨[191,2240,3840],0x19705312b709a4039416b56135b7406a5b78842,[]⟩ tl) ⟨[607,1120,1920],0x8a59b076321190a591698a076425870ba753b24,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[1087,2496,3584],0xa5714b1427b854a362b09426615a071a4579938,[]⟩ tl) ⟨[2111,448,3584],0x84b3682b9a14721648395b124a615a0b30a5632097,[]⟩ tl)) ⟨[1183,224,1792],0x6720a8159b304480b2a69a190b54697b525a721338,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1183,2272,3840],0x470b814b461378a763854a95832bba512296,[]⟩ tl) ⟨[2111,2240,3840],0xa5b28764617045924b267a50932b758a9427301,[]⟩ tl) ⟨[319,448,3584],0xa79b56423b6451739a3079b16454352ab8a2536810,[]⟩ (E19B.Tree.node tl ⟨[1087,2240,3840],0x627a48a70629ab84249b365754b869ba1295130,[]⟩ tl))) ⟨[351,608,896],0xba0867493152a38657941354864720b569ba198102,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[319,2496,3584],0x58721a78541a0b2ab3104827952a61ba8196943,[]⟩ tl) ⟨[1119,2144,3968],0xa6589863b475a2543ab880356921a2761b0,[]⟩ tl) ⟨[1087,1216,1792],0x983b025461a37b12506296b57404970a15ab432a68,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[1311,2528,3584],0xa32984592a914867bb5723270ba5ab87061,[]⟩ tl) ⟨[127,2432,3584],0x62b9417b893762a5812543b7a176a594ba54762038,[]⟩ tl)) ⟨[191,1216,1792],0x32854796a012b061a0197b3a49314a06bba9520578,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2111,2496,3584],0xa1b752396579213ab8b46931468ba53a7584420,[]⟩ tl) ⟨[575,1216,1792],0x2b8719a6354b9a567a5594627ba84392b6374a2100,[]⟩ tl) ⟨[2207,224,3840],0xb751b92482a78609501854a762738b4a923361,[]⟩ (E19B.Tree.node tl ⟨[671,1248,1792],0x648125379b95827899732806ab034947b80ba1,[]⟩ tl))))

set_option maxHeartbeats 8000000 in
theorem chk_c12_7_pre : c12_7_pre.all (E19C.preQ 12 7 2 [1,1] c12_7_pre c12_7_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c12_7_start : E19C.startP 12 7 c12_7_pre c12_7_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c12_7_T : c12_7_T.all (E19C.rowT 12) = true := by
  decide +kernel

def c13_7_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(385,1,0xcba9765432108),(386,1,0xcba9765432180),(388,1,0xcba9765432810),(392,1,0xcba9765438210),(400,1,0xcba9765483210),(416,1,0xcba9765843210),(448,1,0xcba9768543210),(641,1,0xcba7965432108),(642,1,0xcba7965432180),(644,1,0xcba7965432810),(648,1,0xcba7965438210),(656,1,0xcba7965483210),(672,1,0xcba7965843210),(704,1,0xcba7968543210),(769,1,0xcba7695432108),(770,1,0xcba7695432180),(772,1,0xcba7695432810),(776,1,0xcba7695438210),(784,1,0xcba7695483210),(800,1,0xcba7695843210),(832,1,0xcba7698543210),(896,2,0xcba9876543210),(897,3,0xcba8765432109),(898,3,0xcba8765432190),(900,3,0xcba8765432910),(904,3,0xcba8765439210),(912,3,0xcba8765493210),(928,3,0xcba8765943210),(960,3,0xcba8769543210),(1153,1,0xcb7a965432108),(1154,1,0xcb7a965432180),(1156,1,0xcb7a965432810),(1160,1,0xcb7a965438210),(1168,1,0xcb7a965483210),(1184,1,0xcb7a965843210),(1216,1,0xcb7a968543210),(1281,1,0xcb7a695432108),(1282,1,0xcb7a695432180),(1284,1,0xcb7a695432810),(1288,1,0xcb7a695438210),(1296,1,0xcb7a695483210),(1312,1,0xcb7a695843210),(1344,1,0xcb7a698543210),(1408,2,0xcb9a876543210),(1409,3,0xcb8a765432109),(1410,3,0xcb8a765432190),(1412,3,0xcb8a765432910),(1416,3,0xcb8a765439210),(1424,3,0xcb8a765493210),(1440,3,0xcb8a765943210),(1472,3,0xcb8a769543210),(1537,1,0xcb76a95432108),(1538,1,0xcb76a95432180),(1540,1,0xcb76a95432810),(1544,1,0xcb76a95438210),(1552,1,0xcb76a95483210),(1568,1,0xcb76a95843210),(1600,1,0xcb76a98543210),(1664,2,0xcb98a76543210),(1665,3,0xcb87a65432109),(1666,3,0xcb87a65432190),(1668,3,0xcb87a65432910),(1672,3,0xcb87a65439210),(1680,3,0xcb87a65493210),(1696,3,0xcb87a65943210),(1728,3,0xcb87a69543210),(1792,2,0xcb987a6543210),(1793,3,0xcb876a5432109),(1794,3,0xcb876a5432190),(1796,3,0xcb876a5432910),(1800,3,0xcb876a5439210),(1808,3,0xcb876a5493210),(1824,3,0xcb876a5943210),(1856,3,0xcb876a9543210),(1920,4,0xcba9876543210),(1921,5,0xcb9876543210a),(1922,5,0xcb987654321a0),(1924,5,0xcb98765432a10),(1928,5,0xcb9876543a210),(1936,5,0xcb987654a3210)]

def c13_7_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(1952,5,0xcb98765a43210),(1984,5,0xcb9876a543210),(2177,1,0xc7ba965432108),(2178,1,0xc7ba965432180),(2180,1,0xc7ba965432810),(2184,1,0xc7ba965438210),(2192,1,0xc7ba965483210),(2208,1,0xc7ba965843210),(2240,1,0xc7ba968543210),(2305,1,0xc7ba695432108),(2306,1,0xc7ba695432180),(2308,1,0xc7ba695432810),(2312,1,0xc7ba695438210),(2320,1,0xc7ba695483210),(2336,1,0xc7ba695843210),(2368,1,0xc7ba698543210),(2432,2,0xc9ba876543210),(2433,3,0xc8ba765432109),(2434,3,0xc8ba765432190),(2436,3,0xc8ba765432910),(2440,3,0xc8ba765439210),(2448,3,0xc8ba765493210),(2464,3,0xc8ba765943210),(2496,3,0xc8ba769543210),(2561,1,0xc7b6a95432108),(2562,1,0xc7b6a95432180),(2564,1,0xc7b6a95432810),(2568,1,0xc7b6a95438210),(2576,1,0xc7b6a95483210),(2592,1,0xc7b6a95843210),(2624,1,0xc7b6a98543210),(2688,2,0xc9b8a76543210),(2689,3,0xc8b7a65432109),(2690,3,0xc8b7a65432190),(2692,3,0xc8b7a65432910),(2696,3,0xc8b7a65439210),(2704,3,0xc8b7a65493210),(2720,3,0xc8b7a65943210),(2752,3,0xc8b7a69543210),(2816,2,0xc9b87a6543210),(2817,3,0xc8b76a5432109),(2818,3,0xc8b76a5432190),(2820,3,0xc8b76a5432910),(2824,3,0xc8b76a5439210),(2832,3,0xc8b76a5493210),(2848,3,0xc8b76a5943210),(2880,3,0xc8b76a9543210),(2944,4,0xcab9876543210),(2945,5,0xc9b876543210a),(2946,5,0xc9b87654321a0),(2948,5,0xc9b8765432a10),(2952,5,0xc9b876543a210),(2960,5,0xc9b87654a3210),(2976,5,0xc9b8765a43210),(3008,5,0xc9b876a543210),(3073,1,0xc76ba95432108),(3074,1,0xc76ba95432180),(3076,1,0xc76ba95432810),(3080,1,0xc76ba95438210),(3088,1,0xc76ba95483210),(3104,1,0xc76ba95843210),(3136,1,0xc76ba98543210),(3200,2,0xc98ba76543210),(3201,3,0xc87ba65432109),(3202,3,0xc87ba65432190),(3204,3,0xc87ba65432910),(3208,3,0xc87ba65439210),(3216,3,0xc87ba65493210),(3232,3,0xc87ba65943210),(3264,3,0xc87ba69543210),(3328,2,0xc98b7a6543210),(3329,3,0xc87b6a5432109),(3330,3,0xc87b6a5432190),(3332,3,0xc87b6a5432910),(3336,3,0xc87b6a5439210),(3344,3,0xc87b6a5493210),(3360,3,0xc87b6a5943210),(3392,3,0xc87b6a9543210),(3456,4,0xca9b876543210),(3457,5,0xc98b76543210a)]

def c13_7_pre0e2 : List (ℕ × ℕ × ℕ) :=
  [(3458,5,0xc98b7654321a0),(3460,5,0xc98b765432a10),(3464,5,0xc98b76543a210),(3472,5,0xc98b7654a3210),(3488,5,0xc98b765a43210),(3520,5,0xc98b76a543210),(3584,2,0xc987ba6543210),(3585,3,0xc876ba5432109),(3586,3,0xc876ba5432190),(3588,3,0xc876ba5432910),(3592,3,0xc876ba5439210),(3600,3,0xc876ba5493210),(3616,3,0xc876ba5943210),(3648,3,0xc876ba9543210),(3712,4,0xca98b76543210),(3713,5,0xc987b6543210a),(3714,5,0xc987b654321a0),(3716,5,0xc987b65432a10),(3720,5,0xc987b6543a210),(3728,5,0xc987b654a3210),(3744,5,0xc987b65a43210),(3776,5,0xc987b6a543210),(3840,4,0xca987b6543210),(3841,5,0xc9876b543210a),(3842,5,0xc9876b54321a0),(3844,5,0xc9876b5432a10),(3848,5,0xc9876b543a210),(3856,5,0xc9876b54a3210),(3872,5,0xc9876b5a43210),(3904,5,0xc9876ba543210),(3968,6,0xcba9876543210),(3969,7,0xca9876543210b),(3970,7,0xca987654321b0),(3972,7,0xca98765432b10),(3976,7,0xca9876543b210),(3984,7,0xca987654b3210),(4000,7,0xca98765b43210),(4032,7,0xca9876b543210),(4225,1,0x7cba965432108),(4226,1,0x7cba965432180),(4228,1,0x7cba965432810),(4232,1,0x7cba965438210),(4240,1,0x7cba965483210),(4256,1,0x7cba965843210),(4288,1,0x7cba968543210),(4353,1,0x7cba695432108),(4354,1,0x7cba695432180),(4356,1,0x7cba695432810),(4360,1,0x7cba695438210),(4368,1,0x7cba695483210),(4384,1,0x7cba695843210),(4416,1,0x7cba698543210),(4480,2,0x9cba876543210),(4481,3,0x8cba765432109),(4482,3,0x8cba765432190),(4484,3,0x8cba765432910),(4488,3,0x8cba765439210),(4496,3,0x8cba765493210),(4512,3,0x8cba765943210),(4544,3,0x8cba769543210),(4609,1,0x7cb6a95432108),(4610,1,0x7cb6a95432180),(4612,1,0x7cb6a95432810),(4616,1,0x7cb6a95438210),(4624,1,0x7cb6a95483210),(4640,1,0x7cb6a95843210),(4672,1,0x7cb6a98543210),(4736,2,0x9cb8a76543210),(4737,3,0x8cb7a65432109),(4738,3,0x8cb7a65432190),(4740,3,0x8cb7a65432910),(4744,3,0x8cb7a65439210),(4752,3,0x8cb7a65493210),(4768,3,0x8cb7a65943210),(4800,3,0x8cb7a69543210),(4864,2,0x9cb87a6543210),(4865,3,0x8cb76a5432109),(4866,3,0x8cb76a5432190),(4868,3,0x8cb76a5432910),(4872,3,0x8cb76a5439210)]

def c13_7_pre0e3 : List (ℕ × ℕ × ℕ) :=
  [(4880,3,0x8cb76a5493210),(4896,3,0x8cb76a5943210),(4928,3,0x8cb76a9543210),(4992,4,0xacb9876543210),(4993,5,0x9cb876543210a),(4994,5,0x9cb87654321a0),(4996,5,0x9cb8765432a10),(5000,5,0x9cb876543a210),(5008,5,0x9cb87654a3210),(5024,5,0x9cb8765a43210),(5056,5,0x9cb876a543210),(5121,1,0x7c6ba95432108),(5122,1,0x7c6ba95432180),(5124,1,0x7c6ba95432810),(5128,1,0x7c6ba95438210),(5136,1,0x7c6ba95483210),(5152,1,0x7c6ba95843210),(5184,1,0x7c6ba98543210),(5248,2,0x9c8ba76543210),(5249,3,0x8c7ba65432109),(5250,3,0x8c7ba65432190),(5252,3,0x8c7ba65432910),(5256,3,0x8c7ba65439210),(5264,3,0x8c7ba65493210),(5280,3,0x8c7ba65943210),(5312,3,0x8c7ba69543210),(5376,2,0x9c8b7a6543210),(5377,3,0x8c7b6a5432109),(5378,3,0x8c7b6a5432190),(5380,3,0x8c7b6a5432910),(5384,3,0x8c7b6a5439210),(5392,3,0x8c7b6a5493210),(5408,3,0x8c7b6a5943210),(5440,3,0x8c7b6a9543210),(5504,4,0xac9b876543210),(5505,5,0x9c8b76543210a),(5506,5,0x9c8b7654321a0),(5508,5,0x9c8b765432a10),(5512,5,0x9c8b76543a210),(5520,5,0x9c8b7654a3210),(5536,5,0x9c8b765a43210),(5568,5,0x9c8b76a543210),(5632,2,0x9c87ba6543210),(5633,3,0x8c76ba5432109),(5634,3,0x8c76ba5432190),(5636,3,0x8c76ba5432910),(5640,3,0x8c76ba5439210),(5648,3,0x8c76ba5493210),(5664,3,0x8c76ba5943210),(5696,3,0x8c76ba9543210),(5760,4,0xac98b76543210),(5761,5,0x9c87b6543210a),(5762,5,0x9c87b654321a0),(5764,5,0x9c87b65432a10),(5768,5,0x9c87b6543a210),(5776,5,0x9c87b654a3210),(5792,5,0x9c87b65a43210),(5824,5,0x9c87b6a543210),(5888,4,0xac987b6543210),(5889,5,0x9c876b543210a),(5890,5,0x9c876b54321a0),(5892,5,0x9c876b5432a10),(5896,5,0x9c876b543a210),(5904,5,0x9c876b54a3210),(5920,5,0x9c876b5a43210),(5952,5,0x9c876ba543210),(6016,6,0xbca9876543210),(6017,7,0xac9876543210b),(6018,7,0xac987654321b0),(6020,7,0xac98765432b10),(6024,7,0xac9876543b210),(6032,7,0xac987654b3210),(6048,7,0xac98765b43210),(6080,7,0xac9876b543210),(6145,1,0x76cba95432108),(6146,1,0x76cba95432180),(6148,1,0x76cba95432810),(6152,1,0x76cba95438210),(6160,1,0x76cba95483210),(6176,1,0x76cba95843210)]

def c13_7_pre0e4 : List (ℕ × ℕ × ℕ) :=
  [(6208,1,0x76cba98543210),(6272,2,0x98cba76543210),(6273,3,0x87cba65432109),(6274,3,0x87cba65432190),(6276,3,0x87cba65432910),(6280,3,0x87cba65439210),(6288,3,0x87cba65493210),(6304,3,0x87cba65943210),(6336,3,0x87cba69543210),(6400,2,0x98cb7a6543210),(6401,3,0x87cb6a5432109),(6402,3,0x87cb6a5432190),(6404,3,0x87cb6a5432910),(6408,3,0x87cb6a5439210),(6416,3,0x87cb6a5493210),(6432,3,0x87cb6a5943210),(6464,3,0x87cb6a9543210),(6528,4,0xa9cb876543210),(6529,5,0x98cb76543210a),(6530,5,0x98cb7654321a0),(6532,5,0x98cb765432a10),(6536,5,0x98cb76543a210),(6544,5,0x98cb7654a3210),(6560,5,0x98cb765a43210),(6592,5,0x98cb76a543210),(6656,2,0x98c7ba6543210),(6657,3,0x87c6ba5432109),(6658,3,0x87c6ba5432190),(6660,3,0x87c6ba5432910),(6664,3,0x87c6ba5439210),(6672,3,0x87c6ba5493210),(6688,3,0x87c6ba5943210),(6720,3,0x87c6ba9543210),(6784,4,0xa9c8b76543210),(6785,5,0x98c7b6543210a),(6786,5,0x98c7b654321a0),(6788,5,0x98c7b65432a10),(6792,5,0x98c7b6543a210),(6800,5,0x98c7b654a3210),(6816,5,0x98c7b65a43210),(6848,5,0x98c7b6a543210),(6912,4,0xa9c87b6543210),(6913,5,0x98c76b543210a),(6914,5,0x98c76b54321a0),(6916,5,0x98c76b5432a10),(6920,5,0x98c76b543a210),(6928,5,0x98c76b54a3210),(6944,5,0x98c76b5a43210),(6976,5,0x98c76ba543210),(7040,6,0xbac9876543210),(7041,7,0xa9c876543210b),(7042,7,0xa9c87654321b0),(7044,7,0xa9c8765432b10),(7048,7,0xa9c876543b210),(7056,7,0xa9c87654b3210),(7072,7,0xa9c8765b43210),(7104,7,0xa9c876b543210),(7168,2,0x987cba6543210),(7169,3,0x876cba5432109),(7170,3,0x876cba5432190),(7172,3,0x876cba5432910),(7176,3,0x876cba5439210),(7184,3,0x876cba5493210),(7200,3,0x876cba5943210),(7232,3,0x876cba9543210),(7296,4,0xa98cb76543210),(7297,5,0x987cb6543210a),(7298,5,0x987cb654321a0),(7300,5,0x987cb65432a10),(7304,5,0x987cb6543a210),(7312,5,0x987cb654a3210),(7328,5,0x987cb65a43210),(7360,5,0x987cb6a543210),(7424,4,0xa98c7b6543210),(7425,5,0x987c6b543210a),(7426,5,0x987c6b54321a0),(7428,5,0x987c6b5432a10),(7432,5,0x987c6b543a210),(7440,5,0x987c6b54a3210),(7456,5,0x987c6b5a43210)]

def c13_7_pre0e5 : List (ℕ × ℕ × ℕ) :=
  [(7488,5,0x987c6ba543210),(7552,6,0xba9c876543210),(7553,7,0xa98c76543210b),(7554,7,0xa98c7654321b0),(7556,7,0xa98c765432b10),(7560,7,0xa98c76543b210),(7568,7,0xa98c7654b3210),(7584,7,0xa98c765b43210),(7616,7,0xa98c76b543210),(7680,4,0xa987cb6543210),(7681,5,0x9876cb543210a),(7682,5,0x9876cb54321a0),(7684,5,0x9876cb5432a10),(7688,5,0x9876cb543a210),(7696,5,0x9876cb54a3210),(7712,5,0x9876cb5a43210),(7744,5,0x9876cba543210),(7808,6,0xba98c76543210),(7809,7,0xa987c6543210b),(7810,7,0xa987c654321b0),(7812,7,0xa987c65432b10),(7816,7,0xa987c6543b210),(7824,7,0xa987c654b3210),(7840,7,0xa987c65b43210),(7872,7,0xa987c6b543210),(7936,6,0xba987c6543210),(7937,7,0xa9876c543210b),(7938,7,0xa9876c54321b0),(7940,7,0xa9876c5432b10),(7944,7,0xa9876c543b210),(7952,7,0xa9876c54b3210),(7968,7,0xa9876c5b43210),(8000,7,0xa9876cb543210),(8064,8,0xcba9876543210),(8065,9,0xba9876543210c),(8066,9,0xba987654321c0),(8068,9,0xba98765432c10),(8072,9,0xba9876543c210),(8080,9,0xba987654c3210),(8096,9,0xba98765c43210),(8128,9,0xba9876c543210)]

def c13_7_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(577,0,0xcba7659432108),(578,0,0xcba7659432180),(580,0,0xcba7659432810),(584,0,0xcba7659438210),(592,0,0xcba7659483210),(608,0,0xcba7659843210),(641,0,0xcba7695432108),(642,0,0xcba7695432180),(644,0,0xcba7695432810),(648,0,0xcba7695438210),(656,0,0xcba7695483210),(672,0,0xcba7695843210),(1089,0,0xcb7a659432108),(1090,0,0xcb7a659432180),(1092,0,0xcb7a659432810),(1096,0,0xcb7a659438210),(1104,0,0xcb7a659483210),(1120,0,0xcb7a659843210),(1153,0,0xcb7a695432108),(1154,0,0xcb7a695432180),(1156,0,0xcb7a695432810),(1160,0,0xcb7a695438210),(1168,0,0xcb7a695483210),(1184,0,0xcb7a695843210),(1537,1,0xcb9876543210a),(1538,1,0xcb987654321a0),(1540,1,0xcb98765432a10),(1544,1,0xcb9876543a210),(1552,1,0xcb987654a3210),(1568,1,0xcb98765a43210),(1600,2,0xcb9876a543210),(1601,3,0xcb8765a432109),(1602,3,0xcb8765a432190),(1604,3,0xcb8765a432910),(1608,3,0xcb8765a439210),(1616,3,0xcb8765a493210),(1632,3,0xcb8765a943210),(1664,2,0xcb987a6543210),(1665,3,0xcb876a5432109),(1666,3,0xcb876a5432190),(1668,3,0xcb876a5432910),(1672,3,0xcb876a5439210),(1680,3,0xcb876a5493210),(1696,3,0xcb876a5943210),(1792,4,0xcb98a76543210),(2113,0,0xc7ba659432108),(2114,0,0xc7ba659432180),(2116,0,0xc7ba659432810),(2120,0,0xc7ba659438210),(2128,0,0xc7ba659483210),(2144,0,0xc7ba659843210),(2177,0,0xc7ba695432108),(2178,0,0xc7ba695432180),(2180,0,0xc7ba695432810),(2184,0,0xc7ba695438210),(2192,0,0xc7ba695483210),(2208,0,0xc7ba695843210),(2561,1,0xc9b876543210a),(2562,1,0xc9b87654321a0),(2564,1,0xc9b8765432a10),(2568,1,0xc9b876543a210),(2576,1,0xc9b87654a3210),(2592,1,0xc9b8765a43210),(2624,2,0xc9b876a543210),(2625,3,0xc8b765a432109),(2626,3,0xc8b765a432190),(2628,3,0xc8b765a432910),(2632,3,0xc8b765a439210),(2640,3,0xc8b765a493210),(2656,3,0xc8b765a943210),(2688,2,0xc9b87a6543210),(2689,3,0xc8b76a5432109),(2690,3,0xc8b76a5432190),(2692,3,0xc8b76a5432910),(2696,3,0xc8b76a5439210),(2704,3,0xc8b76a5493210),(2720,3,0xc8b76a5943210),(2816,4,0xc9b8a76543210),(3073,1,0xc98b76543210a),(3074,1,0xc98b7654321a0)]

def c13_7_pre1e1 : List (ℕ × ℕ × ℕ) :=
  [(3076,1,0xc98b765432a10),(3080,1,0xc98b76543a210),(3088,1,0xc98b7654a3210),(3104,1,0xc98b765a43210),(3136,2,0xc98b76a543210),(3137,3,0xc87b65a432109),(3138,3,0xc87b65a432190),(3140,3,0xc87b65a432910),(3144,3,0xc87b65a439210),(3152,3,0xc87b65a493210),(3168,3,0xc87b65a943210),(3200,2,0xc98b7a6543210),(3201,3,0xc87b6a5432109),(3202,3,0xc87b6a5432190),(3204,3,0xc87b6a5432910),(3208,3,0xc87b6a5439210),(3216,3,0xc87b6a5493210),(3232,3,0xc87b6a5943210),(3328,4,0xc98ba76543210),(3584,5,0xcba9876543210),(3585,6,0xca9876543210b),(3586,6,0xca987654321b0),(3588,6,0xca98765432b10),(3592,6,0xca9876543b210),(3600,6,0xca987654b3210),(3616,6,0xca98765b43210),(3648,7,0xca9876b543210),(3649,8,0xc98765b43210a),(3650,8,0xc98765b4321a0),(3652,8,0xc98765b432a10),(3656,8,0xc98765b43a210),(3664,8,0xc98765b4a3210),(3680,8,0xc98765ba43210),(3712,7,0xca987b6543210),(3713,8,0xc9876b543210a),(3714,8,0xc9876b54321a0),(3716,8,0xc9876b5432a10),(3720,8,0xc9876b543a210),(3728,8,0xc9876b54a3210),(3744,8,0xc9876b5a43210),(3840,9,0xca98b76543210),(4161,0,0x7cba659432108),(4162,0,0x7cba659432180),(4164,0,0x7cba659432810),(4168,0,0x7cba659438210),(4176,0,0x7cba659483210),(4192,0,0x7cba659843210),(4225,0,0x7cba695432108),(4226,0,0x7cba695432180),(4228,0,0x7cba695432810),(4232,0,0x7cba695438210),(4240,0,0x7cba695483210),(4256,0,0x7cba695843210),(4609,1,0x9cb876543210a),(4610,1,0x9cb87654321a0),(4612,1,0x9cb8765432a10),(4616,1,0x9cb876543a210),(4624,1,0x9cb87654a3210),(4640,1,0x9cb8765a43210),(4672,2,0x9cb876a543210),(4673,3,0x8cb765a432109),(4674,3,0x8cb765a432190),(4676,3,0x8cb765a432910),(4680,3,0x8cb765a439210),(4688,3,0x8cb765a493210),(4704,3,0x8cb765a943210),(4736,2,0x9cb87a6543210),(4737,3,0x8cb76a5432109),(4738,3,0x8cb76a5432190),(4740,3,0x8cb76a5432910),(4744,3,0x8cb76a5439210),(4752,3,0x8cb76a5493210),(4768,3,0x8cb76a5943210),(4864,4,0x9cb8a76543210),(5121,1,0x9c8b76543210a),(5122,1,0x9c8b7654321a0),(5124,1,0x9c8b765432a10),(5128,1,0x9c8b76543a210),(5136,1,0x9c8b7654a3210),(5152,1,0x9c8b765a43210)]

def c13_7_pre1e2 : List (ℕ × ℕ × ℕ) :=
  [(5184,2,0x9c8b76a543210),(5185,3,0x8c7b65a432109),(5186,3,0x8c7b65a432190),(5188,3,0x8c7b65a432910),(5192,3,0x8c7b65a439210),(5200,3,0x8c7b65a493210),(5216,3,0x8c7b65a943210),(5248,2,0x9c8b7a6543210),(5249,3,0x8c7b6a5432109),(5250,3,0x8c7b6a5432190),(5252,3,0x8c7b6a5432910),(5256,3,0x8c7b6a5439210),(5264,3,0x8c7b6a5493210),(5280,3,0x8c7b6a5943210),(5376,4,0x9c8ba76543210),(5632,5,0xbca9876543210),(5633,6,0xac9876543210b),(5634,6,0xac987654321b0),(5636,6,0xac98765432b10),(5640,6,0xac9876543b210),(5648,6,0xac987654b3210),(5664,6,0xac98765b43210),(5696,7,0xac9876b543210),(5697,8,0x9c8765b43210a),(5698,8,0x9c8765b4321a0),(5700,8,0x9c8765b432a10),(5704,8,0x9c8765b43a210),(5712,8,0x9c8765b4a3210),(5728,8,0x9c8765ba43210),(5760,7,0xac987b6543210),(5761,8,0x9c876b543210a),(5762,8,0x9c876b54321a0),(5764,8,0x9c876b5432a10),(5768,8,0x9c876b543a210),(5776,8,0x9c876b54a3210),(5792,8,0x9c876b5a43210),(5888,9,0xac98b76543210),(6145,1,0x98cb76543210a),(6146,1,0x98cb7654321a0),(6148,1,0x98cb765432a10),(6152,1,0x98cb76543a210),(6160,1,0x98cb7654a3210),(6176,1,0x98cb765a43210),(6208,2,0x98cb76a543210),(6209,3,0x87cb65a432109),(6210,3,0x87cb65a432190),(6212,3,0x87cb65a432910),(6216,3,0x87cb65a439210),(6224,3,0x87cb65a493210),(6240,3,0x87cb65a943210),(6272,2,0x98cb7a6543210),(6273,3,0x87cb6a5432109),(6274,3,0x87cb6a5432190),(6276,3,0x87cb6a5432910),(6280,3,0x87cb6a5439210),(6288,3,0x87cb6a5493210),(6304,3,0x87cb6a5943210),(6400,4,0x98cba76543210),(6656,5,0xbac9876543210),(6657,6,0xa9c876543210b),(6658,6,0xa9c87654321b0),(6660,6,0xa9c8765432b10),(6664,6,0xa9c876543b210),(6672,6,0xa9c87654b3210),(6688,6,0xa9c8765b43210),(6720,7,0xa9c876b543210),(6721,8,0x98c765b43210a),(6722,8,0x98c765b4321a0),(6724,8,0x98c765b432a10),(6728,8,0x98c765b43a210),(6736,8,0x98c765b4a3210),(6752,8,0x98c765ba43210),(6784,7,0xa9c87b6543210),(6785,8,0x98c76b543210a),(6786,8,0x98c76b54321a0),(6788,8,0x98c76b5432a10),(6792,8,0x98c76b543a210),(6800,8,0x98c76b54a3210),(6816,8,0x98c76b5a43210),(6912,9,0xa9c8b76543210)]

def c13_7_pre1e3 : List (ℕ × ℕ × ℕ) :=
  [(7168,5,0xba9c876543210),(7169,6,0xa98c76543210b),(7170,6,0xa98c7654321b0),(7172,6,0xa98c765432b10),(7176,6,0xa98c76543b210),(7184,6,0xa98c7654b3210),(7200,6,0xa98c765b43210),(7232,7,0xa98c76b543210),(7233,8,0x987c65b43210a),(7234,8,0x987c65b4321a0),(7236,8,0x987c65b432a10),(7240,8,0x987c65b43a210),(7248,8,0x987c65b4a3210),(7264,8,0x987c65ba43210),(7296,7,0xa98c7b6543210),(7297,8,0x987c6b543210a),(7298,8,0x987c6b54321a0),(7300,8,0x987c6b5432a10),(7304,8,0x987c6b543a210),(7312,8,0x987c6b54a3210),(7328,8,0x987c6b5a43210),(7424,9,0xa98cb76543210),(7680,10,0xcba9876543210),(7681,11,0xba9876543210c),(7682,11,0xba987654321c0),(7684,11,0xba98765432c10),(7688,11,0xba9876543c210),(7696,11,0xba987654c3210),(7712,11,0xba98765c43210),(7744,12,0xba9876c543210),(7745,13,0xa98765c43210b),(7746,13,0xa98765c4321b0),(7748,13,0xa98765c432b10),(7752,13,0xa98765c43b210),(7760,13,0xa98765c4b3210),(7776,13,0xa98765cb43210),(7808,12,0xba987c6543210),(7809,13,0xa9876c543210b),(7810,13,0xa9876c54321b0),(7812,13,0xa9876c5432b10),(7816,13,0xa9876c543b210),(7824,13,0xa9876c54b3210),(7840,13,0xa9876c5b43210),(7936,14,0xba98c76543210)]

def c13_7_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(1153,15,0xcb876a5432109),(1154,15,0xcb876a5432190),(1156,15,0xcb876a5432910),(1160,15,0xcb876a5439210),(1168,15,0xcb876a5493210),(1184,15,0xcb876a5943210),(1216,15,0xcb876a9543210),(1281,15,0xcb87a65432109),(1282,15,0xcb87a65432190),(1284,15,0xcb87a65432910),(1288,15,0xcb87a65439210),(1296,15,0xcb87a65493210),(1312,15,0xcb87a65943210),(1344,15,0xcb87a69543210),(1537,15,0xcb8a765432109),(1538,15,0xcb8a765432190),(1540,15,0xcb8a765432910),(1544,15,0xcb8a765439210),(1552,15,0xcb8a765493210),(1568,15,0xcb8a765943210),(1600,15,0xcb8a769543210),(2177,15,0xc8b76a5432109),(2178,15,0xc8b76a5432190),(2180,15,0xc8b76a5432910),(2184,15,0xc8b76a5439210),(2192,15,0xc8b76a5493210),(2208,15,0xc8b76a5943210),(2240,15,0xc8b76a9543210),(2305,15,0xc8b7a65432109),(2306,15,0xc8b7a65432190),(2308,15,0xc8b7a65432910),(2312,15,0xc8b7a65439210),(2320,15,0xc8b7a65493210),(2336,15,0xc8b7a65943210),(2368,15,0xc8b7a69543210),(2561,15,0xc8ba765432109),(2562,15,0xc8ba765432190),(2564,15,0xc8ba765432910),(2568,15,0xc8ba765439210),(2576,15,0xc8ba765493210),(2592,15,0xc8ba765943210),(2624,15,0xc8ba769543210),(3073,16,0xca9876543210b),(3074,16,0xca987654321b0),(3076,16,0xca98765432b10),(3080,16,0xca9876543b210),(3088,16,0xca987654b3210),(3104,16,0xca98765b43210),(3136,16,0xca9876b543210),(3200,17,0xca987b6543210),(3201,18,0xc9876b543210a),(3202,18,0xc9876b54321a0),(3204,18,0xc9876b5432a10),(3208,18,0xc9876b543a210),(3216,18,0xc9876b54a3210),(3232,18,0xc9876b5a43210),(3264,18,0xc9876ba543210),(3328,17,0xca98b76543210),(3329,18,0xc987b6543210a),(3330,18,0xc987b654321a0),(3332,18,0xc987b65432a10),(3336,18,0xc987b6543a210),(3344,18,0xc987b654a3210),(3360,18,0xc987b65a43210),(3392,18,0xc987b6a543210),(3584,17,0xca9b876543210),(3585,18,0xc98b76543210a),(3586,18,0xc98b7654321a0),(3588,18,0xc98b765432a10),(3592,18,0xc98b76543a210),(3600,18,0xc98b7654a3210),(3616,18,0xc98b765a43210),(3648,18,0xc98b76a543210),(4225,15,0x8cb76a5432109),(4226,15,0x8cb76a5432190),(4228,15,0x8cb76a5432910),(4232,15,0x8cb76a5439210),(4240,15,0x8cb76a5493210),(4256,15,0x8cb76a5943210),(4288,15,0x8cb76a9543210)]

def c13_7_pre2e1 : List (ℕ × ℕ × ℕ) :=
  [(4353,15,0x8cb7a65432109),(4354,15,0x8cb7a65432190),(4356,15,0x8cb7a65432910),(4360,15,0x8cb7a65439210),(4368,15,0x8cb7a65493210),(4384,15,0x8cb7a65943210),(4416,15,0x8cb7a69543210),(4609,15,0x8cba765432109),(4610,15,0x8cba765432190),(4612,15,0x8cba765432910),(4616,15,0x8cba765439210),(4624,15,0x8cba765493210),(4640,15,0x8cba765943210),(4672,15,0x8cba769543210),(5121,16,0xac9876543210b),(5122,16,0xac987654321b0),(5124,16,0xac98765432b10),(5128,16,0xac9876543b210),(5136,16,0xac987654b3210),(5152,16,0xac98765b43210),(5184,16,0xac9876b543210),(5248,17,0xac987b6543210),(5249,18,0x9c876b543210a),(5250,18,0x9c876b54321a0),(5252,18,0x9c876b5432a10),(5256,18,0x9c876b543a210),(5264,18,0x9c876b54a3210),(5280,18,0x9c876b5a43210),(5312,18,0x9c876ba543210),(5376,17,0xac98b76543210),(5377,18,0x9c87b6543210a),(5378,18,0x9c87b654321a0),(5380,18,0x9c87b65432a10),(5384,18,0x9c87b6543a210),(5392,18,0x9c87b654a3210),(5408,18,0x9c87b65a43210),(5440,18,0x9c87b6a543210),(5632,17,0xac9b876543210),(5633,18,0x9c8b76543210a),(5634,18,0x9c8b7654321a0),(5636,18,0x9c8b765432a10),(5640,18,0x9c8b76543a210),(5648,18,0x9c8b7654a3210),(5664,18,0x9c8b765a43210),(5696,18,0x9c8b76a543210),(6145,16,0xa9c876543210b),(6146,16,0xa9c87654321b0),(6148,16,0xa9c8765432b10),(6152,16,0xa9c876543b210),(6160,16,0xa9c87654b3210),(6176,16,0xa9c8765b43210),(6208,16,0xa9c876b543210),(6272,17,0xa9c87b6543210),(6273,18,0x98c76b543210a),(6274,18,0x98c76b54321a0),(6276,18,0x98c76b5432a10),(6280,18,0x98c76b543a210),(6288,18,0x98c76b54a3210),(6304,18,0x98c76b5a43210),(6336,18,0x98c76ba543210),(6400,17,0xa9c8b76543210),(6401,18,0x98c7b6543210a),(6402,18,0x98c7b654321a0),(6404,18,0x98c7b65432a10),(6408,18,0x98c7b6543a210),(6416,18,0x98c7b654a3210),(6432,18,0x98c7b65a43210),(6464,18,0x98c7b6a543210),(6656,17,0xa9cb876543210),(6657,18,0x98cb76543210a),(6658,18,0x98cb7654321a0),(6660,18,0x98cb765432a10),(6664,18,0x98cb76543a210),(6672,18,0x98cb7654a3210),(6688,18,0x98cb765a43210),(6720,18,0x98cb76a543210),(7168,19,0xcba9876543210),(7169,20,0xba9876543210c),(7170,20,0xba987654321c0),(7172,20,0xba98765432c10)]

def c13_7_pre2e2 : List (ℕ × ℕ × ℕ) :=
  [(7176,20,0xba9876543c210),(7184,20,0xba987654c3210),(7200,20,0xba98765c43210),(7232,20,0xba9876c543210),(7296,21,0xba987c6543210),(7297,22,0xa9876c543210b),(7298,22,0xa9876c54321b0),(7300,22,0xa9876c5432b10),(7304,22,0xa9876c543b210),(7312,22,0xa9876c54b3210),(7328,22,0xa9876c5b43210),(7360,22,0xa9876cb543210),(7424,21,0xba98c76543210),(7425,22,0xa987c6543210b),(7426,22,0xa987c654321b0),(7428,22,0xa987c65432b10),(7432,22,0xa987c6543b210),(7440,22,0xa987c654b3210),(7456,22,0xa987c65b43210),(7488,22,0xa987c6b543210),(7680,21,0xba9c876543210),(7681,22,0xa98c76543210b),(7682,22,0xa98c7654321b0),(7684,22,0xa98c765432b10),(7688,22,0xa98c76543b210),(7696,22,0xa98c7654b3210),(7712,22,0xa98c765b43210),(7744,22,0xa98c76b543210)]

def c13_7_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(1089,23,0xcb8765a432109),(1090,23,0xcb8765a432190),(1092,23,0xcb8765a432910),(1096,23,0xcb8765a439210),(1104,23,0xcb8765a493210),(1120,23,0xcb8765a943210),(1153,23,0xcb876a5432109),(1154,23,0xcb876a5432190),(1156,23,0xcb876a5432910),(1160,23,0xcb876a5439210),(1168,23,0xcb876a5493210),(1184,23,0xcb876a5943210),(1281,23,0xcb87a65432109),(1282,23,0xcb87a65432190),(1284,23,0xcb87a65432910),(1288,23,0xcb87a65439210),(1296,23,0xcb87a65493210),(1312,23,0xcb87a65943210),(2113,23,0xc8b765a432109),(2114,23,0xc8b765a432190),(2116,23,0xc8b765a432910),(2120,23,0xc8b765a439210),(2128,23,0xc8b765a493210),(2144,23,0xc8b765a943210),(2177,23,0xc8b76a5432109),(2178,23,0xc8b76a5432190),(2180,23,0xc8b76a5432910),(2184,23,0xc8b76a5439210),(2192,23,0xc8b76a5493210),(2208,23,0xc8b76a5943210),(2305,23,0xc8b7a65432109),(2306,23,0xc8b7a65432190),(2308,23,0xc8b7a65432910),(2312,23,0xc8b7a65439210),(2320,23,0xc8b7a65493210),(2336,23,0xc8b7a65943210),(3073,24,0xca9876543210b),(3074,24,0xca987654321b0),(3076,24,0xca98765432b10),(3080,24,0xca9876543b210),(3088,24,0xca987654b3210),(3104,24,0xca98765b43210),(3136,25,0xca9876b543210),(3137,26,0xc98765b43210a),(3138,26,0xc98765b4321a0),(3140,26,0xc98765b432a10),(3144,26,0xc98765b43a210),(3152,26,0xc98765b4a3210),(3168,26,0xc98765ba43210),(3200,25,0xca987b6543210),(3201,26,0xc9876b543210a),(3202,26,0xc9876b54321a0),(3204,26,0xc9876b5432a10),(3208,26,0xc9876b543a210),(3216,26,0xc9876b54a3210),(3232,26,0xc9876b5a43210),(3328,25,0xca98b76543210),(3329,26,0xc987b6543210a),(3330,26,0xc987b654321a0),(3332,26,0xc987b65432a10),(3336,26,0xc987b6543a210),(3344,26,0xc987b654a3210),(3360,26,0xc987b65a43210),(3584,27,0xca9b876543210),(4161,23,0x8cb765a432109),(4162,23,0x8cb765a432190),(4164,23,0x8cb765a432910),(4168,23,0x8cb765a439210),(4176,23,0x8cb765a493210),(4192,23,0x8cb765a943210),(4225,23,0x8cb76a5432109),(4226,23,0x8cb76a5432190),(4228,23,0x8cb76a5432910),(4232,23,0x8cb76a5439210),(4240,23,0x8cb76a5493210),(4256,23,0x8cb76a5943210),(4353,23,0x8cb7a65432109),(4354,23,0x8cb7a65432190),(4356,23,0x8cb7a65432910),(4360,23,0x8cb7a65439210)]

def c13_7_pre3e1 : List (ℕ × ℕ × ℕ) :=
  [(4368,23,0x8cb7a65493210),(4384,23,0x8cb7a65943210),(5121,24,0xac9876543210b),(5122,24,0xac987654321b0),(5124,24,0xac98765432b10),(5128,24,0xac9876543b210),(5136,24,0xac987654b3210),(5152,24,0xac98765b43210),(5184,25,0xac9876b543210),(5185,26,0x9c8765b43210a),(5186,26,0x9c8765b4321a0),(5188,26,0x9c8765b432a10),(5192,26,0x9c8765b43a210),(5200,26,0x9c8765b4a3210),(5216,26,0x9c8765ba43210),(5248,25,0xac987b6543210),(5249,26,0x9c876b543210a),(5250,26,0x9c876b54321a0),(5252,26,0x9c876b5432a10),(5256,26,0x9c876b543a210),(5264,26,0x9c876b54a3210),(5280,26,0x9c876b5a43210),(5376,25,0xac98b76543210),(5377,26,0x9c87b6543210a),(5378,26,0x9c87b654321a0),(5380,26,0x9c87b65432a10),(5384,26,0x9c87b6543a210),(5392,26,0x9c87b654a3210),(5408,26,0x9c87b65a43210),(5632,27,0xac9b876543210),(6145,24,0xa9c876543210b),(6146,24,0xa9c87654321b0),(6148,24,0xa9c8765432b10),(6152,24,0xa9c876543b210),(6160,24,0xa9c87654b3210),(6176,24,0xa9c8765b43210),(6208,25,0xa9c876b543210),(6209,26,0x98c765b43210a),(6210,26,0x98c765b4321a0),(6212,26,0x98c765b432a10),(6216,26,0x98c765b43a210),(6224,26,0x98c765b4a3210),(6240,26,0x98c765ba43210),(6272,25,0xa9c87b6543210),(6273,26,0x98c76b543210a),(6274,26,0x98c76b54321a0),(6276,26,0x98c76b5432a10),(6280,26,0x98c76b543a210),(6288,26,0x98c76b54a3210),(6304,26,0x98c76b5a43210),(6400,25,0xa9c8b76543210),(6401,26,0x98c7b6543210a),(6402,26,0x98c7b654321a0),(6404,26,0x98c7b65432a10),(6408,26,0x98c7b6543a210),(6416,26,0x98c7b654a3210),(6432,26,0x98c7b65a43210),(6656,27,0xa9cb876543210),(7168,28,0xcba9876543210),(7169,29,0xba9876543210c),(7170,29,0xba987654321c0),(7172,29,0xba98765432c10),(7176,29,0xba9876543c210),(7184,29,0xba987654c3210),(7200,29,0xba98765c43210),(7232,30,0xba9876c543210),(7233,31,0xa98765c43210b),(7234,31,0xa98765c4321b0),(7236,31,0xa98765c432b10),(7240,31,0xa98765c43b210),(7248,31,0xa98765c4b3210),(7264,31,0xa98765cb43210),(7296,30,0xba987c6543210),(7297,31,0xa9876c543210b),(7298,31,0xa9876c54321b0),(7300,31,0xa9876c5432b10),(7304,31,0xa9876c543b210),(7312,31,0xa9876c54b3210),(7328,31,0xa9876c5b43210),(7424,30,0xba98c76543210)]

def c13_7_pre3e2 : List (ℕ × ℕ × ℕ) :=
  [(7425,31,0xa987c6543210b),(7426,31,0xa987c654321b0),(7428,31,0xa987c65432b10),(7432,31,0xa987c6543b210),(7440,31,0xa987c654b3210),(7456,31,0xa987c65b43210),(7680,32,0xba9c876543210)]

def c13_7_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(2177,33,0xc9876b543210a),(2178,33,0xc9876b54321a0),(2180,33,0xc9876b5432a10),(2184,33,0xc9876b543a210),(2192,33,0xc9876b54a3210),(2208,33,0xc9876b5a43210),(2240,33,0xc9876ba543210),(2305,33,0xc987b6543210a),(2306,33,0xc987b654321a0),(2308,33,0xc987b65432a10),(2312,33,0xc987b6543a210),(2320,33,0xc987b654a3210),(2336,33,0xc987b65a43210),(2368,33,0xc987b6a543210),(2561,33,0xc98b76543210a),(2562,33,0xc98b7654321a0),(2564,33,0xc98b765432a10),(2568,33,0xc98b76543a210),(2576,33,0xc98b7654a3210),(2592,33,0xc98b765a43210),(2624,33,0xc98b76a543210),(3073,33,0xc9b876543210a),(3074,33,0xc9b87654321a0),(3076,33,0xc9b8765432a10),(3080,33,0xc9b876543a210),(3088,33,0xc9b87654a3210),(3104,33,0xc9b8765a43210),(3136,33,0xc9b876a543210),(4225,33,0x9c876b543210a),(4226,33,0x9c876b54321a0),(4228,33,0x9c876b5432a10),(4232,33,0x9c876b543a210),(4240,33,0x9c876b54a3210),(4256,33,0x9c876b5a43210),(4288,33,0x9c876ba543210),(4353,33,0x9c87b6543210a),(4354,33,0x9c87b654321a0),(4356,33,0x9c87b65432a10),(4360,33,0x9c87b6543a210),(4368,33,0x9c87b654a3210),(4384,33,0x9c87b65a43210),(4416,33,0x9c87b6a543210),(4609,33,0x9c8b76543210a),(4610,33,0x9c8b7654321a0),(4612,33,0x9c8b765432a10),(4616,33,0x9c8b76543a210),(4624,33,0x9c8b7654a3210),(4640,33,0x9c8b765a43210),(4672,33,0x9c8b76a543210),(5121,33,0x9cb876543210a),(5122,33,0x9cb87654321a0),(5124,33,0x9cb8765432a10),(5128,33,0x9cb876543a210),(5136,33,0x9cb87654a3210),(5152,33,0x9cb8765a43210),(5184,33,0x9cb876a543210),(6145,34,0xba9876543210c),(6146,34,0xba987654321c0),(6148,34,0xba98765432c10),(6152,34,0xba9876543c210),(6160,34,0xba987654c3210),(6176,34,0xba98765c43210),(6208,34,0xba9876c543210),(6272,35,0xba987c6543210),(6273,36,0xa9876c543210b),(6274,36,0xa9876c54321b0),(6276,36,0xa9876c5432b10),(6280,36,0xa9876c543b210),(6288,36,0xa9876c54b3210),(6304,36,0xa9876c5b43210),(6336,36,0xa9876cb543210),(6400,35,0xba98c76543210),(6401,36,0xa987c6543210b),(6402,36,0xa987c654321b0),(6404,36,0xa987c65432b10),(6408,36,0xa987c6543b210),(6416,36,0xa987c654b3210),(6432,36,0xa987c65b43210),(6464,36,0xa987c6b543210),(6656,35,0xba9c876543210)]

def c13_7_pre4e1 : List (ℕ × ℕ × ℕ) :=
  [(6657,36,0xa98c76543210b),(6658,36,0xa98c7654321b0),(6660,36,0xa98c765432b10),(6664,36,0xa98c76543b210),(6672,36,0xa98c7654b3210),(6688,36,0xa98c765b43210),(6720,36,0xa98c76b543210),(7168,35,0xbac9876543210),(7169,36,0xa9c876543210b),(7170,36,0xa9c87654321b0),(7172,36,0xa9c8765432b10),(7176,36,0xa9c876543b210),(7184,36,0xa9c87654b3210),(7200,36,0xa9c8765b43210),(7232,36,0xa9c876b543210)]

def c13_7_pre5e0 : List (ℕ × ℕ × ℕ) :=
  [(2113,37,0xc98765b43210a),(2114,37,0xc98765b4321a0),(2116,37,0xc98765b432a10),(2120,37,0xc98765b43a210),(2128,37,0xc98765b4a3210),(2144,37,0xc98765ba43210),(2177,37,0xc9876b543210a),(2178,37,0xc9876b54321a0),(2180,37,0xc9876b5432a10),(2184,37,0xc9876b543a210),(2192,37,0xc9876b54a3210),(2208,37,0xc9876b5a43210),(2305,37,0xc987b6543210a),(2306,37,0xc987b654321a0),(2308,37,0xc987b65432a10),(2312,37,0xc987b6543a210),(2320,37,0xc987b654a3210),(2336,37,0xc987b65a43210),(2561,37,0xc98b76543210a),(2562,37,0xc98b7654321a0),(2564,37,0xc98b765432a10),(2568,37,0xc98b76543a210),(2576,37,0xc98b7654a3210),(2592,37,0xc98b765a43210),(4161,37,0x9c8765b43210a),(4162,37,0x9c8765b4321a0),(4164,37,0x9c8765b432a10),(4168,37,0x9c8765b43a210),(4176,37,0x9c8765b4a3210),(4192,37,0x9c8765ba43210),(4225,37,0x9c876b543210a),(4226,37,0x9c876b54321a0),(4228,37,0x9c876b5432a10),(4232,37,0x9c876b543a210),(4240,37,0x9c876b54a3210),(4256,37,0x9c876b5a43210),(4353,37,0x9c87b6543210a),(4354,37,0x9c87b654321a0),(4356,37,0x9c87b65432a10),(4360,37,0x9c87b6543a210),(4368,37,0x9c87b654a3210),(4384,37,0x9c87b65a43210),(4609,37,0x9c8b76543210a),(4610,37,0x9c8b7654321a0),(4612,37,0x9c8b765432a10),(4616,37,0x9c8b76543a210),(4624,37,0x9c8b7654a3210),(4640,37,0x9c8b765a43210),(6145,38,0xba9876543210c),(6146,38,0xba987654321c0),(6148,38,0xba98765432c10),(6152,38,0xba9876543c210),(6160,38,0xba987654c3210),(6176,38,0xba98765c43210),(6208,39,0xba9876c543210),(6209,40,0xa98765c43210b),(6210,40,0xa98765c4321b0),(6212,40,0xa98765c432b10),(6216,40,0xa98765c43b210),(6224,40,0xa98765c4b3210),(6240,40,0xa98765cb43210),(6272,39,0xba987c6543210),(6273,40,0xa9876c543210b),(6274,40,0xa9876c54321b0),(6276,40,0xa9876c5432b10),(6280,40,0xa9876c543b210),(6288,40,0xa9876c54b3210),(6304,40,0xa9876c5b43210),(6400,39,0xba98c76543210),(6401,40,0xa987c6543210b),(6402,40,0xa987c654321b0),(6404,40,0xa987c65432b10),(6408,40,0xa987c6543b210),(6416,40,0xa987c654b3210),(6432,40,0xa987c65b43210),(6656,39,0xba9c876543210),(6657,40,0xa98c76543210b),(6658,40,0xa98c7654321b0),(6660,40,0xa98c765432b10),(6664,40,0xa98c76543b210)]

def c13_7_pre5e1 : List (ℕ × ℕ × ℕ) :=
  [(6672,40,0xa98c7654b3210),(6688,40,0xa98c765b43210),(7168,41,0xbac9876543210)]

def c13_7_pre6e0 : List (ℕ × ℕ × ℕ) :=
  [(4225,42,0xa9876c543210b),(4226,42,0xa9876c54321b0),(4228,42,0xa9876c5432b10),(4232,42,0xa9876c543b210),(4240,42,0xa9876c54b3210),(4256,42,0xa9876c5b43210),(4288,42,0xa9876cb543210),(4353,42,0xa987c6543210b),(4354,42,0xa987c654321b0),(4356,42,0xa987c65432b10),(4360,42,0xa987c6543b210),(4368,42,0xa987c654b3210),(4384,42,0xa987c65b43210),(4416,42,0xa987c6b543210),(4609,42,0xa98c76543210b),(4610,42,0xa98c7654321b0),(4612,42,0xa98c765432b10),(4616,42,0xa98c76543b210),(4624,42,0xa98c7654b3210),(4640,42,0xa98c765b43210),(4672,42,0xa98c76b543210),(5121,42,0xa9c876543210b),(5122,42,0xa9c87654321b0),(5124,42,0xa9c8765432b10),(5128,42,0xa9c876543b210),(5136,42,0xa9c87654b3210),(5152,42,0xa9c8765b43210),(5184,42,0xa9c876b543210),(6145,42,0xac9876543210b),(6146,42,0xac987654321b0),(6148,42,0xac98765432b10),(6152,42,0xac9876543b210),(6160,42,0xac987654b3210),(6176,42,0xac98765b43210),(6208,42,0xac9876b543210)]

def c13_7_pre7e0 : List (ℕ × ℕ × ℕ) :=
  [(4161,43,0xa98765c43210b),(4162,43,0xa98765c4321b0),(4164,43,0xa98765c432b10),(4168,43,0xa98765c43b210),(4176,43,0xa98765c4b3210),(4192,43,0xa98765cb43210),(4225,43,0xa9876c543210b),(4226,43,0xa9876c54321b0),(4228,43,0xa9876c5432b10),(4232,43,0xa9876c543b210),(4240,43,0xa9876c54b3210),(4256,43,0xa9876c5b43210),(4353,43,0xa987c6543210b),(4354,43,0xa987c654321b0),(4356,43,0xa987c65432b10),(4360,43,0xa987c6543b210),(4368,43,0xa987c654b3210),(4384,43,0xa987c65b43210),(4609,43,0xa98c76543210b),(4610,43,0xa98c7654321b0),(4612,43,0xa98c765432b10),(4616,43,0xa98c76543b210),(4624,43,0xa98c7654b3210),(4640,43,0xa98c765b43210),(5121,43,0xa9c876543210b),(5122,43,0xa9c87654321b0),(5124,43,0xa9c8765432b10),(5128,43,0xa9c876543b210),(5136,43,0xa9c87654b3210),(5152,43,0xa9c8765b43210)]

def c13_7_start0 : List (ℕ × ℕ × ℕ) :=
  [(127,0,0xcba9876543210),(191,0,0xcba9867543210),(223,0,0xcba9865743210),(239,0,0xcba9865473210),(247,0,0xcba9865437210),(251,0,0xcba9865432710),(253,0,0xcba9865432170),(254,0,0xcba9865432107),(319,0,0xcba9687543210),(351,0,0xcba9685743210),(367,0,0xcba9685473210),(375,0,0xcba9685437210),(379,0,0xcba9685432710),(381,0,0xcba9685432170),(382,0,0xcba9685432107),(415,0,0xcba9658743210),(431,0,0xcba9658473210),(439,0,0xcba9658437210),(443,0,0xcba9658432710),(445,0,0xcba9658432170),(446,0,0xcba9658432107),(463,0,0xcba9654873210),(471,0,0xcba9654837210),(475,0,0xcba9654832710),(477,0,0xcba9654832170),(478,0,0xcba9654832107),(487,0,0xcba9654387210),(491,0,0xcba9654382710),(493,0,0xcba9654382170),(494,0,0xcba9654382107),(499,0,0xcba9654328710),(501,0,0xcba9654328170),(502,0,0xcba9654328107),(505,0,0xcba9654321870),(506,0,0xcba9654321807),(508,0,0xcba9654321087),(575,0,0xcba6987543210),(607,0,0xcba6985743210),(623,0,0xcba6985473210),(631,0,0xcba6985437210),(635,0,0xcba6985432710),(637,0,0xcba6985432170),(638,0,0xcba6985432107),(671,0,0xcba6958743210),(687,0,0xcba6958473210),(695,0,0xcba6958437210),(699,0,0xcba6958432710),(701,0,0xcba6958432170),(702,0,0xcba6958432107),(719,0,0xcba6954873210),(727,0,0xcba6954837210),(731,0,0xcba6954832710),(733,0,0xcba6954832170),(734,0,0xcba6954832107),(743,0,0xcba6954387210),(747,0,0xcba6954382710),(749,0,0xcba6954382170),(750,0,0xcba6954382107),(755,0,0xcba6954328710),(757,0,0xcba6954328170),(758,0,0xcba6954328107),(761,0,0xcba6954321870),(762,0,0xcba6954321807),(764,0,0xcba6954321087),(799,0,0xcba6598743210),(815,0,0xcba6598473210),(823,0,0xcba6598437210),(827,0,0xcba6598432710),(829,0,0xcba6598432170),(830,0,0xcba6598432107),(847,0,0xcba6594873210),(855,0,0xcba6594837210),(859,0,0xcba6594832710),(861,0,0xcba6594832170),(862,0,0xcba6594832107),(871,0,0xcba6594387210),(875,0,0xcba6594382710),(877,0,0xcba6594382170),(878,0,0xcba6594382107),(883,0,0xcba6594328710)]

def c13_7_start1 : List (ℕ × ℕ × ℕ) :=
  [(885,0,0xcba6594328170),(886,0,0xcba6594328107),(889,0,0xcba6594321870),(890,0,0xcba6594321807),(892,0,0xcba6594321087),(911,0,0xcba6549873210),(919,0,0xcba6549837210),(923,0,0xcba6549832710),(925,0,0xcba6549832170),(926,0,0xcba6549832107),(935,0,0xcba6549387210),(939,0,0xcba6549382710),(941,0,0xcba6549382170),(942,0,0xcba6549382107),(947,0,0xcba6549328710),(949,0,0xcba6549328170),(950,0,0xcba6549328107),(953,0,0xcba6549321870),(954,0,0xcba6549321807),(956,0,0xcba6549321087),(967,0,0xcba6543987210),(971,0,0xcba6543982710),(973,0,0xcba6543982170),(974,0,0xcba6543982107),(979,0,0xcba6543928710),(981,0,0xcba6543928170),(982,0,0xcba6543928107),(985,0,0xcba6543921870),(986,0,0xcba6543921807),(988,0,0xcba6543921087),(995,0,0xcba6543298710),(997,0,0xcba6543298170),(998,0,0xcba6543298107),(1001,0,0xcba6543291870),(1002,0,0xcba6543291807),(1004,0,0xcba6543291087),(1009,0,0xcba6543219870),(1010,0,0xcba6543219807),(1012,0,0xcba6543219087),(1016,0,0xcba6543210987),(1087,0,0xcb6a987543210),(1119,0,0xcb6a985743210),(1135,0,0xcb6a985473210),(1143,0,0xcb6a985437210),(1147,0,0xcb6a985432710),(1149,0,0xcb6a985432170),(1150,0,0xcb6a985432107),(1183,0,0xcb6a958743210),(1199,0,0xcb6a958473210),(1207,0,0xcb6a958437210),(1211,0,0xcb6a958432710),(1213,0,0xcb6a958432170),(1214,0,0xcb6a958432107),(1231,0,0xcb6a954873210),(1239,0,0xcb6a954837210),(1243,0,0xcb6a954832710),(1245,0,0xcb6a954832170),(1246,0,0xcb6a954832107),(1255,0,0xcb6a954387210),(1259,0,0xcb6a954382710),(1261,0,0xcb6a954382170),(1262,0,0xcb6a954382107),(1267,0,0xcb6a954328710),(1269,0,0xcb6a954328170),(1270,0,0xcb6a954328107),(1273,0,0xcb6a954321870),(1274,0,0xcb6a954321807),(1276,0,0xcb6a954321087),(1311,0,0xcb6a598743210),(1327,0,0xcb6a598473210),(1335,0,0xcb6a598437210),(1339,0,0xcb6a598432710),(1341,0,0xcb6a598432170),(1342,0,0xcb6a598432107),(1359,0,0xcb6a594873210),(1367,0,0xcb6a594837210),(1371,0,0xcb6a594832710),(1373,0,0xcb6a594832170),(1374,0,0xcb6a594832107),(1383,0,0xcb6a594387210)]

def c13_7_start2 : List (ℕ × ℕ × ℕ) :=
  [(1387,0,0xcb6a594382710),(1389,0,0xcb6a594382170),(1390,0,0xcb6a594382107),(1395,0,0xcb6a594328710),(1397,0,0xcb6a594328170),(1398,0,0xcb6a594328107),(1401,0,0xcb6a594321870),(1402,0,0xcb6a594321807),(1404,0,0xcb6a594321087),(1423,0,0xcb6a549873210),(1431,0,0xcb6a549837210),(1435,0,0xcb6a549832710),(1437,0,0xcb6a549832170),(1438,0,0xcb6a549832107),(1447,0,0xcb6a549387210),(1451,0,0xcb6a549382710),(1453,0,0xcb6a549382170),(1454,0,0xcb6a549382107),(1459,0,0xcb6a549328710),(1461,0,0xcb6a549328170),(1462,0,0xcb6a549328107),(1465,0,0xcb6a549321870),(1466,0,0xcb6a549321807),(1468,0,0xcb6a549321087),(1479,0,0xcb6a543987210),(1483,0,0xcb6a543982710),(1485,0,0xcb6a543982170),(1486,0,0xcb6a543982107),(1491,0,0xcb6a543928710),(1493,0,0xcb6a543928170),(1494,0,0xcb6a543928107),(1497,0,0xcb6a543921870),(1498,0,0xcb6a543921807),(1500,0,0xcb6a543921087),(1507,0,0xcb6a543298710),(1509,0,0xcb6a543298170),(1510,0,0xcb6a543298107),(1513,0,0xcb6a543291870),(1514,0,0xcb6a543291807),(1516,0,0xcb6a543291087),(1521,0,0xcb6a543219870),(1522,0,0xcb6a543219807),(1524,0,0xcb6a543219087),(1528,0,0xcb6a543210987),(1567,0,0xcb65a98743210),(1583,0,0xcb65a98473210),(1591,0,0xcb65a98437210),(1595,0,0xcb65a98432710),(1597,0,0xcb65a98432170),(1598,0,0xcb65a98432107),(1615,0,0xcb65a94873210),(1623,0,0xcb65a94837210),(1627,0,0xcb65a94832710),(1629,0,0xcb65a94832170),(1630,0,0xcb65a94832107),(1639,0,0xcb65a94387210),(1643,0,0xcb65a94382710),(1645,0,0xcb65a94382170),(1646,0,0xcb65a94382107),(1651,0,0xcb65a94328710),(1653,0,0xcb65a94328170),(1654,0,0xcb65a94328107),(1657,0,0xcb65a94321870),(1658,0,0xcb65a94321807),(1660,0,0xcb65a94321087),(1679,0,0xcb65a49873210),(1687,0,0xcb65a49837210),(1691,0,0xcb65a49832710),(1693,0,0xcb65a49832170),(1694,0,0xcb65a49832107),(1703,0,0xcb65a49387210),(1707,0,0xcb65a49382710),(1709,0,0xcb65a49382170),(1710,0,0xcb65a49382107),(1715,0,0xcb65a49328710),(1717,0,0xcb65a49328170),(1718,0,0xcb65a49328107),(1721,0,0xcb65a49321870),(1722,0,0xcb65a49321807),(1724,0,0xcb65a49321087)]

def c13_7_start3 : List (ℕ × ℕ × ℕ) :=
  [(1735,0,0xcb65a43987210),(1739,0,0xcb65a43982710),(1741,0,0xcb65a43982170),(1742,0,0xcb65a43982107),(1747,0,0xcb65a43928710),(1749,0,0xcb65a43928170),(1750,0,0xcb65a43928107),(1753,0,0xcb65a43921870),(1754,0,0xcb65a43921807),(1756,0,0xcb65a43921087),(1763,0,0xcb65a43298710),(1765,0,0xcb65a43298170),(1766,0,0xcb65a43298107),(1769,0,0xcb65a43291870),(1770,0,0xcb65a43291807),(1772,0,0xcb65a43291087),(1777,0,0xcb65a43219870),(1778,0,0xcb65a43219807),(1780,0,0xcb65a43219087),(1784,0,0xcb65a43210987),(1807,0,0xcb654a9873210),(1815,0,0xcb654a9837210),(1819,0,0xcb654a9832710),(1821,0,0xcb654a9832170),(1822,0,0xcb654a9832107),(1831,0,0xcb654a9387210),(1835,0,0xcb654a9382710),(1837,0,0xcb654a9382170),(1838,0,0xcb654a9382107),(1843,0,0xcb654a9328710),(1845,0,0xcb654a9328170),(1846,0,0xcb654a9328107),(1849,0,0xcb654a9321870),(1850,0,0xcb654a9321807),(1852,0,0xcb654a9321087),(1863,0,0xcb654a3987210),(1867,0,0xcb654a3982710),(1869,0,0xcb654a3982170),(1870,0,0xcb654a3982107),(1875,0,0xcb654a3928710),(1877,0,0xcb654a3928170),(1878,0,0xcb654a3928107),(1881,0,0xcb654a3921870),(1882,0,0xcb654a3921807),(1884,0,0xcb654a3921087),(1891,0,0xcb654a3298710),(1893,0,0xcb654a3298170),(1894,0,0xcb654a3298107),(1897,0,0xcb654a3291870),(1898,0,0xcb654a3291807),(1900,0,0xcb654a3291087),(1905,0,0xcb654a3219870),(1906,0,0xcb654a3219807),(1908,0,0xcb654a3219087),(1912,0,0xcb654a3210987),(1927,0,0xcb6543a987210),(1931,0,0xcb6543a982710),(1933,0,0xcb6543a982170),(1934,0,0xcb6543a982107),(1939,0,0xcb6543a928710),(1941,0,0xcb6543a928170),(1942,0,0xcb6543a928107),(1945,0,0xcb6543a921870),(1946,0,0xcb6543a921807),(1948,0,0xcb6543a921087),(1955,0,0xcb6543a298710),(1957,0,0xcb6543a298170),(1958,0,0xcb6543a298107),(1961,0,0xcb6543a291870),(1962,0,0xcb6543a291807),(1964,0,0xcb6543a291087),(1969,0,0xcb6543a219870),(1970,0,0xcb6543a219807),(1972,0,0xcb6543a219087),(1976,0,0xcb6543a210987),(1987,0,0xcb65432a98710),(1989,0,0xcb65432a98170),(1990,0,0xcb65432a98107),(1993,0,0xcb65432a91870),(1994,0,0xcb65432a91807)]

def c13_7_start4 : List (ℕ × ℕ × ℕ) :=
  [(1996,0,0xcb65432a91087),(2001,0,0xcb65432a19870),(2002,0,0xcb65432a19807),(2004,0,0xcb65432a19087),(2008,0,0xcb65432a10987),(2017,0,0xcb654321a9870),(2018,0,0xcb654321a9807),(2020,0,0xcb654321a9087),(2024,0,0xcb654321a0987),(2032,0,0xcb6543210a987),(2111,0,0xc6ba987543210),(2143,0,0xc6ba985743210),(2159,0,0xc6ba985473210),(2167,0,0xc6ba985437210),(2171,0,0xc6ba985432710),(2173,0,0xc6ba985432170),(2174,0,0xc6ba985432107),(2207,0,0xc6ba958743210),(2223,0,0xc6ba958473210),(2231,0,0xc6ba958437210),(2235,0,0xc6ba958432710),(2237,0,0xc6ba958432170),(2238,0,0xc6ba958432107),(2255,0,0xc6ba954873210),(2263,0,0xc6ba954837210),(2267,0,0xc6ba954832710),(2269,0,0xc6ba954832170),(2270,0,0xc6ba954832107),(2279,0,0xc6ba954387210),(2283,0,0xc6ba954382710),(2285,0,0xc6ba954382170),(2286,0,0xc6ba954382107),(2291,0,0xc6ba954328710),(2293,0,0xc6ba954328170),(2294,0,0xc6ba954328107),(2297,0,0xc6ba954321870),(2298,0,0xc6ba954321807),(2300,0,0xc6ba954321087),(2335,0,0xc6ba598743210),(2351,0,0xc6ba598473210),(2359,0,0xc6ba598437210),(2363,0,0xc6ba598432710),(2365,0,0xc6ba598432170),(2366,0,0xc6ba598432107),(2383,0,0xc6ba594873210),(2391,0,0xc6ba594837210),(2395,0,0xc6ba594832710),(2397,0,0xc6ba594832170),(2398,0,0xc6ba594832107),(2407,0,0xc6ba594387210),(2411,0,0xc6ba594382710),(2413,0,0xc6ba594382170),(2414,0,0xc6ba594382107),(2419,0,0xc6ba594328710),(2421,0,0xc6ba594328170),(2422,0,0xc6ba594328107),(2425,0,0xc6ba594321870),(2426,0,0xc6ba594321807),(2428,0,0xc6ba594321087),(2447,0,0xc6ba549873210),(2455,0,0xc6ba549837210),(2459,0,0xc6ba549832710),(2461,0,0xc6ba549832170),(2462,0,0xc6ba549832107),(2471,0,0xc6ba549387210),(2475,0,0xc6ba549382710),(2477,0,0xc6ba549382170),(2478,0,0xc6ba549382107),(2483,0,0xc6ba549328710),(2485,0,0xc6ba549328170),(2486,0,0xc6ba549328107),(2489,0,0xc6ba549321870),(2490,0,0xc6ba549321807),(2492,0,0xc6ba549321087),(2503,0,0xc6ba543987210),(2507,0,0xc6ba543982710),(2509,0,0xc6ba543982170),(2510,0,0xc6ba543982107),(2515,0,0xc6ba543928710),(2517,0,0xc6ba543928170)]

def c13_7_start5 : List (ℕ × ℕ × ℕ) :=
  [(2518,0,0xc6ba543928107),(2521,0,0xc6ba543921870),(2522,0,0xc6ba543921807),(2524,0,0xc6ba543921087),(2531,0,0xc6ba543298710),(2533,0,0xc6ba543298170),(2534,0,0xc6ba543298107),(2537,0,0xc6ba543291870),(2538,0,0xc6ba543291807),(2540,0,0xc6ba543291087),(2545,0,0xc6ba543219870),(2546,0,0xc6ba543219807),(2548,0,0xc6ba543219087),(2552,0,0xc6ba543210987),(2591,0,0xc6b5a98743210),(2607,0,0xc6b5a98473210),(2615,0,0xc6b5a98437210),(2619,0,0xc6b5a98432710),(2621,0,0xc6b5a98432170),(2622,0,0xc6b5a98432107),(2639,0,0xc6b5a94873210),(2647,0,0xc6b5a94837210),(2651,0,0xc6b5a94832710),(2653,0,0xc6b5a94832170),(2654,0,0xc6b5a94832107),(2663,0,0xc6b5a94387210),(2667,0,0xc6b5a94382710),(2669,0,0xc6b5a94382170),(2670,0,0xc6b5a94382107),(2675,0,0xc6b5a94328710),(2677,0,0xc6b5a94328170),(2678,0,0xc6b5a94328107),(2681,0,0xc6b5a94321870),(2682,0,0xc6b5a94321807),(2684,0,0xc6b5a94321087),(2703,0,0xc6b5a49873210),(2711,0,0xc6b5a49837210),(2715,0,0xc6b5a49832710),(2717,0,0xc6b5a49832170),(2718,0,0xc6b5a49832107),(2727,0,0xc6b5a49387210),(2731,0,0xc6b5a49382710),(2733,0,0xc6b5a49382170),(2734,0,0xc6b5a49382107),(2739,0,0xc6b5a49328710),(2741,0,0xc6b5a49328170),(2742,0,0xc6b5a49328107),(2745,0,0xc6b5a49321870),(2746,0,0xc6b5a49321807),(2748,0,0xc6b5a49321087),(2759,0,0xc6b5a43987210),(2763,0,0xc6b5a43982710),(2765,0,0xc6b5a43982170),(2766,0,0xc6b5a43982107),(2771,0,0xc6b5a43928710),(2773,0,0xc6b5a43928170),(2774,0,0xc6b5a43928107),(2777,0,0xc6b5a43921870),(2778,0,0xc6b5a43921807),(2780,0,0xc6b5a43921087),(2787,0,0xc6b5a43298710),(2789,0,0xc6b5a43298170),(2790,0,0xc6b5a43298107),(2793,0,0xc6b5a43291870),(2794,0,0xc6b5a43291807),(2796,0,0xc6b5a43291087),(2801,0,0xc6b5a43219870),(2802,0,0xc6b5a43219807),(2804,0,0xc6b5a43219087),(2808,0,0xc6b5a43210987),(2831,0,0xc6b54a9873210),(2839,0,0xc6b54a9837210),(2843,0,0xc6b54a9832710),(2845,0,0xc6b54a9832170),(2846,0,0xc6b54a9832107),(2855,0,0xc6b54a9387210),(2859,0,0xc6b54a9382710),(2861,0,0xc6b54a9382170),(2862,0,0xc6b54a9382107),(2867,0,0xc6b54a9328710)]

def c13_7_start6 : List (ℕ × ℕ × ℕ) :=
  [(2869,0,0xc6b54a9328170),(2870,0,0xc6b54a9328107),(2873,0,0xc6b54a9321870),(2874,0,0xc6b54a9321807),(2876,0,0xc6b54a9321087),(2887,0,0xc6b54a3987210),(2891,0,0xc6b54a3982710),(2893,0,0xc6b54a3982170),(2894,0,0xc6b54a3982107),(2899,0,0xc6b54a3928710),(2901,0,0xc6b54a3928170),(2902,0,0xc6b54a3928107),(2905,0,0xc6b54a3921870),(2906,0,0xc6b54a3921807),(2908,0,0xc6b54a3921087),(2915,0,0xc6b54a3298710),(2917,0,0xc6b54a3298170),(2918,0,0xc6b54a3298107),(2921,0,0xc6b54a3291870),(2922,0,0xc6b54a3291807),(2924,0,0xc6b54a3291087),(2929,0,0xc6b54a3219870),(2930,0,0xc6b54a3219807),(2932,0,0xc6b54a3219087),(2936,0,0xc6b54a3210987),(2951,0,0xc6b543a987210),(2955,0,0xc6b543a982710),(2957,0,0xc6b543a982170),(2958,0,0xc6b543a982107),(2963,0,0xc6b543a928710),(2965,0,0xc6b543a928170),(2966,0,0xc6b543a928107),(2969,0,0xc6b543a921870),(2970,0,0xc6b543a921807),(2972,0,0xc6b543a921087),(2979,0,0xc6b543a298710),(2981,0,0xc6b543a298170),(2982,0,0xc6b543a298107),(2985,0,0xc6b543a291870),(2986,0,0xc6b543a291807),(2988,0,0xc6b543a291087),(2993,0,0xc6b543a219870),(2994,0,0xc6b543a219807),(2996,0,0xc6b543a219087),(3000,0,0xc6b543a210987),(3011,0,0xc6b5432a98710),(3013,0,0xc6b5432a98170),(3014,0,0xc6b5432a98107),(3017,0,0xc6b5432a91870),(3018,0,0xc6b5432a91807),(3020,0,0xc6b5432a91087),(3025,0,0xc6b5432a19870),(3026,0,0xc6b5432a19807),(3028,0,0xc6b5432a19087),(3032,0,0xc6b5432a10987),(3041,0,0xc6b54321a9870),(3042,0,0xc6b54321a9807),(3044,0,0xc6b54321a9087),(3048,0,0xc6b54321a0987),(3056,0,0xc6b543210a987),(3103,0,0xc65ba98743210),(3119,0,0xc65ba98473210),(3127,0,0xc65ba98437210),(3131,0,0xc65ba98432710),(3133,0,0xc65ba98432170),(3134,0,0xc65ba98432107),(3151,0,0xc65ba94873210),(3159,0,0xc65ba94837210),(3163,0,0xc65ba94832710),(3165,0,0xc65ba94832170),(3166,0,0xc65ba94832107),(3175,0,0xc65ba94387210),(3179,0,0xc65ba94382710),(3181,0,0xc65ba94382170),(3182,0,0xc65ba94382107),(3187,0,0xc65ba94328710),(3189,0,0xc65ba94328170),(3190,0,0xc65ba94328107),(3193,0,0xc65ba94321870),(3194,0,0xc65ba94321807)]

def c13_7_start7 : List (ℕ × ℕ × ℕ) :=
  [(3196,0,0xc65ba94321087),(3215,0,0xc65ba49873210),(3223,0,0xc65ba49837210),(3227,0,0xc65ba49832710),(3229,0,0xc65ba49832170),(3230,0,0xc65ba49832107),(3239,0,0xc65ba49387210),(3243,0,0xc65ba49382710),(3245,0,0xc65ba49382170),(3246,0,0xc65ba49382107),(3251,0,0xc65ba49328710),(3253,0,0xc65ba49328170),(3254,0,0xc65ba49328107),(3257,0,0xc65ba49321870),(3258,0,0xc65ba49321807),(3260,0,0xc65ba49321087),(3271,0,0xc65ba43987210),(3275,0,0xc65ba43982710),(3277,0,0xc65ba43982170),(3278,0,0xc65ba43982107),(3283,0,0xc65ba43928710),(3285,0,0xc65ba43928170),(3286,0,0xc65ba43928107),(3289,0,0xc65ba43921870),(3290,0,0xc65ba43921807),(3292,0,0xc65ba43921087),(3299,0,0xc65ba43298710),(3301,0,0xc65ba43298170),(3302,0,0xc65ba43298107),(3305,0,0xc65ba43291870),(3306,0,0xc65ba43291807),(3308,0,0xc65ba43291087),(3313,0,0xc65ba43219870),(3314,0,0xc65ba43219807),(3316,0,0xc65ba43219087),(3320,0,0xc65ba43210987),(3343,0,0xc65b4a9873210),(3351,0,0xc65b4a9837210),(3355,0,0xc65b4a9832710),(3357,0,0xc65b4a9832170),(3358,0,0xc65b4a9832107),(3367,0,0xc65b4a9387210),(3371,0,0xc65b4a9382710),(3373,0,0xc65b4a9382170),(3374,0,0xc65b4a9382107),(3379,0,0xc65b4a9328710),(3381,0,0xc65b4a9328170),(3382,0,0xc65b4a9328107),(3385,0,0xc65b4a9321870),(3386,0,0xc65b4a9321807),(3388,0,0xc65b4a9321087),(3399,0,0xc65b4a3987210),(3403,0,0xc65b4a3982710),(3405,0,0xc65b4a3982170),(3406,0,0xc65b4a3982107),(3411,0,0xc65b4a3928710),(3413,0,0xc65b4a3928170),(3414,0,0xc65b4a3928107),(3417,0,0xc65b4a3921870),(3418,0,0xc65b4a3921807),(3420,0,0xc65b4a3921087),(3427,0,0xc65b4a3298710),(3429,0,0xc65b4a3298170),(3430,0,0xc65b4a3298107),(3433,0,0xc65b4a3291870),(3434,0,0xc65b4a3291807),(3436,0,0xc65b4a3291087),(3441,0,0xc65b4a3219870),(3442,0,0xc65b4a3219807),(3444,0,0xc65b4a3219087),(3448,0,0xc65b4a3210987),(3463,0,0xc65b43a987210),(3467,0,0xc65b43a982710),(3469,0,0xc65b43a982170),(3470,0,0xc65b43a982107),(3475,0,0xc65b43a928710),(3477,0,0xc65b43a928170),(3478,0,0xc65b43a928107),(3481,0,0xc65b43a921870),(3482,0,0xc65b43a921807)]

def c13_7_start8 : List (ℕ × ℕ × ℕ) :=
  [(3484,0,0xc65b43a921087),(3491,0,0xc65b43a298710),(3493,0,0xc65b43a298170),(3494,0,0xc65b43a298107),(3497,0,0xc65b43a291870),(3498,0,0xc65b43a291807),(3500,0,0xc65b43a291087),(3505,0,0xc65b43a219870),(3506,0,0xc65b43a219807),(3508,0,0xc65b43a219087),(3512,0,0xc65b43a210987),(3523,0,0xc65b432a98710),(3525,0,0xc65b432a98170),(3526,0,0xc65b432a98107),(3529,0,0xc65b432a91870),(3530,0,0xc65b432a91807),(3532,0,0xc65b432a91087),(3537,0,0xc65b432a19870),(3538,0,0xc65b432a19807),(3540,0,0xc65b432a19087),(3544,0,0xc65b432a10987),(3553,0,0xc65b4321a9870),(3554,0,0xc65b4321a9807),(3556,0,0xc65b4321a9087),(3560,0,0xc65b4321a0987),(3568,0,0xc65b43210a987),(3599,0,0xc654ba9873210),(3607,0,0xc654ba9837210),(3611,0,0xc654ba9832710),(3613,0,0xc654ba9832170),(3614,0,0xc654ba9832107),(3623,0,0xc654ba9387210),(3627,0,0xc654ba9382710),(3629,0,0xc654ba9382170),(3630,0,0xc654ba9382107),(3635,0,0xc654ba9328710),(3637,0,0xc654ba9328170),(3638,0,0xc654ba9328107),(3641,0,0xc654ba9321870),(3642,0,0xc654ba9321807),(3644,0,0xc654ba9321087),(3655,0,0xc654ba3987210),(3659,0,0xc654ba3982710),(3661,0,0xc654ba3982170),(3662,0,0xc654ba3982107),(3667,0,0xc654ba3928710),(3669,0,0xc654ba3928170),(3670,0,0xc654ba3928107),(3673,0,0xc654ba3921870),(3674,0,0xc654ba3921807),(3676,0,0xc654ba3921087),(3683,0,0xc654ba3298710),(3685,0,0xc654ba3298170),(3686,0,0xc654ba3298107),(3689,0,0xc654ba3291870),(3690,0,0xc654ba3291807),(3692,0,0xc654ba3291087),(3697,0,0xc654ba3219870),(3698,0,0xc654ba3219807),(3700,0,0xc654ba3219087),(3704,0,0xc654ba3210987),(3719,0,0xc654b3a987210),(3723,0,0xc654b3a982710),(3725,0,0xc654b3a982170),(3726,0,0xc654b3a982107),(3731,0,0xc654b3a928710),(3733,0,0xc654b3a928170),(3734,0,0xc654b3a928107),(3737,0,0xc654b3a921870),(3738,0,0xc654b3a921807),(3740,0,0xc654b3a921087),(3747,0,0xc654b3a298710),(3749,0,0xc654b3a298170),(3750,0,0xc654b3a298107),(3753,0,0xc654b3a291870),(3754,0,0xc654b3a291807),(3756,0,0xc654b3a291087),(3761,0,0xc654b3a219870),(3762,0,0xc654b3a219807),(3764,0,0xc654b3a219087)]

def c13_7_start9 : List (ℕ × ℕ × ℕ) :=
  [(3768,0,0xc654b3a210987),(3779,0,0xc654b32a98710),(3781,0,0xc654b32a98170),(3782,0,0xc654b32a98107),(3785,0,0xc654b32a91870),(3786,0,0xc654b32a91807),(3788,0,0xc654b32a91087),(3793,0,0xc654b32a19870),(3794,0,0xc654b32a19807),(3796,0,0xc654b32a19087),(3800,0,0xc654b32a10987),(3809,0,0xc654b321a9870),(3810,0,0xc654b321a9807),(3812,0,0xc654b321a9087),(3816,0,0xc654b321a0987),(3824,0,0xc654b3210a987),(3847,0,0xc6543ba987210),(3851,0,0xc6543ba982710),(3853,0,0xc6543ba982170),(3854,0,0xc6543ba982107),(3859,0,0xc6543ba928710),(3861,0,0xc6543ba928170),(3862,0,0xc6543ba928107),(3865,0,0xc6543ba921870),(3866,0,0xc6543ba921807),(3868,0,0xc6543ba921087),(3875,0,0xc6543ba298710),(3877,0,0xc6543ba298170),(3878,0,0xc6543ba298107),(3881,0,0xc6543ba291870),(3882,0,0xc6543ba291807),(3884,0,0xc6543ba291087),(3889,0,0xc6543ba219870),(3890,0,0xc6543ba219807),(3892,0,0xc6543ba219087),(3896,0,0xc6543ba210987),(3907,0,0xc6543b2a98710),(3909,0,0xc6543b2a98170),(3910,0,0xc6543b2a98107),(3913,0,0xc6543b2a91870),(3914,0,0xc6543b2a91807),(3916,0,0xc6543b2a91087),(3921,0,0xc6543b2a19870),(3922,0,0xc6543b2a19807),(3924,0,0xc6543b2a19087),(3928,0,0xc6543b2a10987),(3937,0,0xc6543b21a9870),(3938,0,0xc6543b21a9807),(3940,0,0xc6543b21a9087),(3944,0,0xc6543b21a0987),(3952,0,0xc6543b210a987),(3971,0,0xc65432ba98710),(3973,0,0xc65432ba98170),(3974,0,0xc65432ba98107),(3977,0,0xc65432ba91870),(3978,0,0xc65432ba91807),(3980,0,0xc65432ba91087),(3985,0,0xc65432ba19870),(3986,0,0xc65432ba19807),(3988,0,0xc65432ba19087),(3992,0,0xc65432ba10987),(4001,0,0xc65432b1a9870),(4002,0,0xc65432b1a9807),(4004,0,0xc65432b1a9087),(4008,0,0xc65432b1a0987),(4016,0,0xc65432b10a987),(4033,0,0xc654321ba9870),(4034,0,0xc654321ba9807),(4036,0,0xc654321ba9087),(4040,0,0xc654321ba0987),(4048,0,0xc654321b0a987),(4064,0,0xc6543210ba987),(4159,0,0x6cba987543210),(4191,0,0x6cba985743210),(4207,0,0x6cba985473210),(4215,0,0x6cba985437210),(4219,0,0x6cba985432710),(4221,0,0x6cba985432170),(4222,0,0x6cba985432107),(4255,0,0x6cba958743210)]

def c13_7_start10 : List (ℕ × ℕ × ℕ) :=
  [(4271,0,0x6cba958473210),(4279,0,0x6cba958437210),(4283,0,0x6cba958432710),(4285,0,0x6cba958432170),(4286,0,0x6cba958432107),(4303,0,0x6cba954873210),(4311,0,0x6cba954837210),(4315,0,0x6cba954832710),(4317,0,0x6cba954832170),(4318,0,0x6cba954832107),(4327,0,0x6cba954387210),(4331,0,0x6cba954382710),(4333,0,0x6cba954382170),(4334,0,0x6cba954382107),(4339,0,0x6cba954328710),(4341,0,0x6cba954328170),(4342,0,0x6cba954328107),(4345,0,0x6cba954321870),(4346,0,0x6cba954321807),(4348,0,0x6cba954321087),(4383,0,0x6cba598743210),(4399,0,0x6cba598473210),(4407,0,0x6cba598437210),(4411,0,0x6cba598432710),(4413,0,0x6cba598432170),(4414,0,0x6cba598432107),(4431,0,0x6cba594873210),(4439,0,0x6cba594837210),(4443,0,0x6cba594832710),(4445,0,0x6cba594832170),(4446,0,0x6cba594832107),(4455,0,0x6cba594387210),(4459,0,0x6cba594382710),(4461,0,0x6cba594382170),(4462,0,0x6cba594382107),(4467,0,0x6cba594328710),(4469,0,0x6cba594328170),(4470,0,0x6cba594328107),(4473,0,0x6cba594321870),(4474,0,0x6cba594321807),(4476,0,0x6cba594321087),(4495,0,0x6cba549873210),(4503,0,0x6cba549837210),(4507,0,0x6cba549832710),(4509,0,0x6cba549832170),(4510,0,0x6cba549832107),(4519,0,0x6cba549387210),(4523,0,0x6cba549382710),(4525,0,0x6cba549382170),(4526,0,0x6cba549382107),(4531,0,0x6cba549328710),(4533,0,0x6cba549328170),(4534,0,0x6cba549328107),(4537,0,0x6cba549321870),(4538,0,0x6cba549321807),(4540,0,0x6cba549321087),(4551,0,0x6cba543987210),(4555,0,0x6cba543982710),(4557,0,0x6cba543982170),(4558,0,0x6cba543982107),(4563,0,0x6cba543928710),(4565,0,0x6cba543928170),(4566,0,0x6cba543928107),(4569,0,0x6cba543921870),(4570,0,0x6cba543921807),(4572,0,0x6cba543921087),(4579,0,0x6cba543298710),(4581,0,0x6cba543298170),(4582,0,0x6cba543298107),(4585,0,0x6cba543291870),(4586,0,0x6cba543291807),(4588,0,0x6cba543291087),(4593,0,0x6cba543219870),(4594,0,0x6cba543219807),(4596,0,0x6cba543219087),(4600,0,0x6cba543210987),(4639,0,0x6cb5a98743210),(4655,0,0x6cb5a98473210),(4663,0,0x6cb5a98437210),(4667,0,0x6cb5a98432710)]

def c13_7_start11 : List (ℕ × ℕ × ℕ) :=
  [(4669,0,0x6cb5a98432170),(4670,0,0x6cb5a98432107),(4687,0,0x6cb5a94873210),(4695,0,0x6cb5a94837210),(4699,0,0x6cb5a94832710),(4701,0,0x6cb5a94832170),(4702,0,0x6cb5a94832107),(4711,0,0x6cb5a94387210),(4715,0,0x6cb5a94382710),(4717,0,0x6cb5a94382170),(4718,0,0x6cb5a94382107),(4723,0,0x6cb5a94328710),(4725,0,0x6cb5a94328170),(4726,0,0x6cb5a94328107),(4729,0,0x6cb5a94321870),(4730,0,0x6cb5a94321807),(4732,0,0x6cb5a94321087),(4751,0,0x6cb5a49873210),(4759,0,0x6cb5a49837210),(4763,0,0x6cb5a49832710),(4765,0,0x6cb5a49832170),(4766,0,0x6cb5a49832107),(4775,0,0x6cb5a49387210),(4779,0,0x6cb5a49382710),(4781,0,0x6cb5a49382170),(4782,0,0x6cb5a49382107),(4787,0,0x6cb5a49328710),(4789,0,0x6cb5a49328170),(4790,0,0x6cb5a49328107),(4793,0,0x6cb5a49321870),(4794,0,0x6cb5a49321807),(4796,0,0x6cb5a49321087),(4807,0,0x6cb5a43987210),(4811,0,0x6cb5a43982710),(4813,0,0x6cb5a43982170),(4814,0,0x6cb5a43982107),(4819,0,0x6cb5a43928710),(4821,0,0x6cb5a43928170),(4822,0,0x6cb5a43928107),(4825,0,0x6cb5a43921870),(4826,0,0x6cb5a43921807),(4828,0,0x6cb5a43921087),(4835,0,0x6cb5a43298710),(4837,0,0x6cb5a43298170),(4838,0,0x6cb5a43298107),(4841,0,0x6cb5a43291870),(4842,0,0x6cb5a43291807),(4844,0,0x6cb5a43291087),(4849,0,0x6cb5a43219870),(4850,0,0x6cb5a43219807),(4852,0,0x6cb5a43219087),(4856,0,0x6cb5a43210987),(4879,0,0x6cb54a9873210),(4887,0,0x6cb54a9837210),(4891,0,0x6cb54a9832710),(4893,0,0x6cb54a9832170),(4894,0,0x6cb54a9832107),(4903,0,0x6cb54a9387210),(4907,0,0x6cb54a9382710),(4909,0,0x6cb54a9382170),(4910,0,0x6cb54a9382107),(4915,0,0x6cb54a9328710),(4917,0,0x6cb54a9328170),(4918,0,0x6cb54a9328107),(4921,0,0x6cb54a9321870),(4922,0,0x6cb54a9321807),(4924,0,0x6cb54a9321087),(4935,0,0x6cb54a3987210),(4939,0,0x6cb54a3982710),(4941,0,0x6cb54a3982170),(4942,0,0x6cb54a3982107),(4947,0,0x6cb54a3928710),(4949,0,0x6cb54a3928170),(4950,0,0x6cb54a3928107),(4953,0,0x6cb54a3921870),(4954,0,0x6cb54a3921807),(4956,0,0x6cb54a3921087),(4963,0,0x6cb54a3298710),(4965,0,0x6cb54a3298170),(4966,0,0x6cb54a3298107)]

def c13_7_start12 : List (ℕ × ℕ × ℕ) :=
  [(4969,0,0x6cb54a3291870),(4970,0,0x6cb54a3291807),(4972,0,0x6cb54a3291087),(4977,0,0x6cb54a3219870),(4978,0,0x6cb54a3219807),(4980,0,0x6cb54a3219087),(4984,0,0x6cb54a3210987),(4999,0,0x6cb543a987210),(5003,0,0x6cb543a982710),(5005,0,0x6cb543a982170),(5006,0,0x6cb543a982107),(5011,0,0x6cb543a928710),(5013,0,0x6cb543a928170),(5014,0,0x6cb543a928107),(5017,0,0x6cb543a921870),(5018,0,0x6cb543a921807),(5020,0,0x6cb543a921087),(5027,0,0x6cb543a298710),(5029,0,0x6cb543a298170),(5030,0,0x6cb543a298107),(5033,0,0x6cb543a291870),(5034,0,0x6cb543a291807),(5036,0,0x6cb543a291087),(5041,0,0x6cb543a219870),(5042,0,0x6cb543a219807),(5044,0,0x6cb543a219087),(5048,0,0x6cb543a210987),(5059,0,0x6cb5432a98710),(5061,0,0x6cb5432a98170),(5062,0,0x6cb5432a98107),(5065,0,0x6cb5432a91870),(5066,0,0x6cb5432a91807),(5068,0,0x6cb5432a91087),(5073,0,0x6cb5432a19870),(5074,0,0x6cb5432a19807),(5076,0,0x6cb5432a19087),(5080,0,0x6cb5432a10987),(5089,0,0x6cb54321a9870),(5090,0,0x6cb54321a9807),(5092,0,0x6cb54321a9087),(5096,0,0x6cb54321a0987),(5104,0,0x6cb543210a987),(5151,0,0x6c5ba98743210),(5167,0,0x6c5ba98473210),(5175,0,0x6c5ba98437210),(5179,0,0x6c5ba98432710),(5181,0,0x6c5ba98432170),(5182,0,0x6c5ba98432107),(5199,0,0x6c5ba94873210),(5207,0,0x6c5ba94837210),(5211,0,0x6c5ba94832710),(5213,0,0x6c5ba94832170),(5214,0,0x6c5ba94832107),(5223,0,0x6c5ba94387210),(5227,0,0x6c5ba94382710),(5229,0,0x6c5ba94382170),(5230,0,0x6c5ba94382107),(5235,0,0x6c5ba94328710),(5237,0,0x6c5ba94328170),(5238,0,0x6c5ba94328107),(5241,0,0x6c5ba94321870),(5242,0,0x6c5ba94321807),(5244,0,0x6c5ba94321087),(5263,0,0x6c5ba49873210),(5271,0,0x6c5ba49837210),(5275,0,0x6c5ba49832710),(5277,0,0x6c5ba49832170),(5278,0,0x6c5ba49832107),(5287,0,0x6c5ba49387210),(5291,0,0x6c5ba49382710),(5293,0,0x6c5ba49382170),(5294,0,0x6c5ba49382107),(5299,0,0x6c5ba49328710),(5301,0,0x6c5ba49328170),(5302,0,0x6c5ba49328107),(5305,0,0x6c5ba49321870),(5306,0,0x6c5ba49321807),(5308,0,0x6c5ba49321087),(5319,0,0x6c5ba43987210),(5323,0,0x6c5ba43982710)]

def c13_7_start13 : List (ℕ × ℕ × ℕ) :=
  [(5325,0,0x6c5ba43982170),(5326,0,0x6c5ba43982107),(5331,0,0x6c5ba43928710),(5333,0,0x6c5ba43928170),(5334,0,0x6c5ba43928107),(5337,0,0x6c5ba43921870),(5338,0,0x6c5ba43921807),(5340,0,0x6c5ba43921087),(5347,0,0x6c5ba43298710),(5349,0,0x6c5ba43298170),(5350,0,0x6c5ba43298107),(5353,0,0x6c5ba43291870),(5354,0,0x6c5ba43291807),(5356,0,0x6c5ba43291087),(5361,0,0x6c5ba43219870),(5362,0,0x6c5ba43219807),(5364,0,0x6c5ba43219087),(5368,0,0x6c5ba43210987),(5391,0,0x6c5b4a9873210),(5399,0,0x6c5b4a9837210),(5403,0,0x6c5b4a9832710),(5405,0,0x6c5b4a9832170),(5406,0,0x6c5b4a9832107),(5415,0,0x6c5b4a9387210),(5419,0,0x6c5b4a9382710),(5421,0,0x6c5b4a9382170),(5422,0,0x6c5b4a9382107),(5427,0,0x6c5b4a9328710),(5429,0,0x6c5b4a9328170),(5430,0,0x6c5b4a9328107),(5433,0,0x6c5b4a9321870),(5434,0,0x6c5b4a9321807),(5436,0,0x6c5b4a9321087),(5447,0,0x6c5b4a3987210),(5451,0,0x6c5b4a3982710),(5453,0,0x6c5b4a3982170),(5454,0,0x6c5b4a3982107),(5459,0,0x6c5b4a3928710),(5461,0,0x6c5b4a3928170),(5462,0,0x6c5b4a3928107),(5465,0,0x6c5b4a3921870),(5466,0,0x6c5b4a3921807),(5468,0,0x6c5b4a3921087),(5475,0,0x6c5b4a3298710),(5477,0,0x6c5b4a3298170),(5478,0,0x6c5b4a3298107),(5481,0,0x6c5b4a3291870),(5482,0,0x6c5b4a3291807),(5484,0,0x6c5b4a3291087),(5489,0,0x6c5b4a3219870),(5490,0,0x6c5b4a3219807),(5492,0,0x6c5b4a3219087),(5496,0,0x6c5b4a3210987),(5511,0,0x6c5b43a987210),(5515,0,0x6c5b43a982710),(5517,0,0x6c5b43a982170),(5518,0,0x6c5b43a982107),(5523,0,0x6c5b43a928710),(5525,0,0x6c5b43a928170),(5526,0,0x6c5b43a928107),(5529,0,0x6c5b43a921870),(5530,0,0x6c5b43a921807),(5532,0,0x6c5b43a921087),(5539,0,0x6c5b43a298710),(5541,0,0x6c5b43a298170),(5542,0,0x6c5b43a298107),(5545,0,0x6c5b43a291870),(5546,0,0x6c5b43a291807),(5548,0,0x6c5b43a291087),(5553,0,0x6c5b43a219870),(5554,0,0x6c5b43a219807),(5556,0,0x6c5b43a219087),(5560,0,0x6c5b43a210987),(5571,0,0x6c5b432a98710),(5573,0,0x6c5b432a98170),(5574,0,0x6c5b432a98107),(5577,0,0x6c5b432a91870),(5578,0,0x6c5b432a91807),(5580,0,0x6c5b432a91087),(5585,0,0x6c5b432a19870)]

def c13_7_start14 : List (ℕ × ℕ × ℕ) :=
  [(5586,0,0x6c5b432a19807),(5588,0,0x6c5b432a19087),(5592,0,0x6c5b432a10987),(5601,0,0x6c5b4321a9870),(5602,0,0x6c5b4321a9807),(5604,0,0x6c5b4321a9087),(5608,0,0x6c5b4321a0987),(5616,0,0x6c5b43210a987),(5647,0,0x6c54ba9873210),(5655,0,0x6c54ba9837210),(5659,0,0x6c54ba9832710),(5661,0,0x6c54ba9832170),(5662,0,0x6c54ba9832107),(5671,0,0x6c54ba9387210),(5675,0,0x6c54ba9382710),(5677,0,0x6c54ba9382170),(5678,0,0x6c54ba9382107),(5683,0,0x6c54ba9328710),(5685,0,0x6c54ba9328170),(5686,0,0x6c54ba9328107),(5689,0,0x6c54ba9321870),(5690,0,0x6c54ba9321807),(5692,0,0x6c54ba9321087),(5703,0,0x6c54ba3987210),(5707,0,0x6c54ba3982710),(5709,0,0x6c54ba3982170),(5710,0,0x6c54ba3982107),(5715,0,0x6c54ba3928710),(5717,0,0x6c54ba3928170),(5718,0,0x6c54ba3928107),(5721,0,0x6c54ba3921870),(5722,0,0x6c54ba3921807),(5724,0,0x6c54ba3921087),(5731,0,0x6c54ba3298710),(5733,0,0x6c54ba3298170),(5734,0,0x6c54ba3298107),(5737,0,0x6c54ba3291870),(5738,0,0x6c54ba3291807),(5740,0,0x6c54ba3291087),(5745,0,0x6c54ba3219870),(5746,0,0x6c54ba3219807),(5748,0,0x6c54ba3219087),(5752,0,0x6c54ba3210987),(5767,0,0x6c54b3a987210),(5771,0,0x6c54b3a982710),(5773,0,0x6c54b3a982170),(5774,0,0x6c54b3a982107),(5779,0,0x6c54b3a928710),(5781,0,0x6c54b3a928170),(5782,0,0x6c54b3a928107),(5785,0,0x6c54b3a921870),(5786,0,0x6c54b3a921807),(5788,0,0x6c54b3a921087),(5795,0,0x6c54b3a298710),(5797,0,0x6c54b3a298170),(5798,0,0x6c54b3a298107),(5801,0,0x6c54b3a291870),(5802,0,0x6c54b3a291807),(5804,0,0x6c54b3a291087),(5809,0,0x6c54b3a219870),(5810,0,0x6c54b3a219807),(5812,0,0x6c54b3a219087),(5816,0,0x6c54b3a210987),(5827,0,0x6c54b32a98710),(5829,0,0x6c54b32a98170),(5830,0,0x6c54b32a98107),(5833,0,0x6c54b32a91870),(5834,0,0x6c54b32a91807),(5836,0,0x6c54b32a91087),(5841,0,0x6c54b32a19870),(5842,0,0x6c54b32a19807),(5844,0,0x6c54b32a19087),(5848,0,0x6c54b32a10987),(5857,0,0x6c54b321a9870),(5858,0,0x6c54b321a9807),(5860,0,0x6c54b321a9087),(5864,0,0x6c54b321a0987),(5872,0,0x6c54b3210a987),(5895,0,0x6c543ba987210),(5899,0,0x6c543ba982710)]

def c13_7_start15 : List (ℕ × ℕ × ℕ) :=
  [(5901,0,0x6c543ba982170),(5902,0,0x6c543ba982107),(5907,0,0x6c543ba928710),(5909,0,0x6c543ba928170),(5910,0,0x6c543ba928107),(5913,0,0x6c543ba921870),(5914,0,0x6c543ba921807),(5916,0,0x6c543ba921087),(5923,0,0x6c543ba298710),(5925,0,0x6c543ba298170),(5926,0,0x6c543ba298107),(5929,0,0x6c543ba291870),(5930,0,0x6c543ba291807),(5932,0,0x6c543ba291087),(5937,0,0x6c543ba219870),(5938,0,0x6c543ba219807),(5940,0,0x6c543ba219087),(5944,0,0x6c543ba210987),(5955,0,0x6c543b2a98710),(5957,0,0x6c543b2a98170),(5958,0,0x6c543b2a98107),(5961,0,0x6c543b2a91870),(5962,0,0x6c543b2a91807),(5964,0,0x6c543b2a91087),(5969,0,0x6c543b2a19870),(5970,0,0x6c543b2a19807),(5972,0,0x6c543b2a19087),(5976,0,0x6c543b2a10987),(5985,0,0x6c543b21a9870),(5986,0,0x6c543b21a9807),(5988,0,0x6c543b21a9087),(5992,0,0x6c543b21a0987),(6000,0,0x6c543b210a987),(6019,0,0x6c5432ba98710),(6021,0,0x6c5432ba98170),(6022,0,0x6c5432ba98107),(6025,0,0x6c5432ba91870),(6026,0,0x6c5432ba91807),(6028,0,0x6c5432ba91087),(6033,0,0x6c5432ba19870),(6034,0,0x6c5432ba19807),(6036,0,0x6c5432ba19087),(6040,0,0x6c5432ba10987),(6049,0,0x6c5432b1a9870),(6050,0,0x6c5432b1a9807),(6052,0,0x6c5432b1a9087),(6056,0,0x6c5432b1a0987),(6064,0,0x6c5432b10a987),(6081,0,0x6c54321ba9870),(6082,0,0x6c54321ba9807),(6084,0,0x6c54321ba9087),(6088,0,0x6c54321ba0987),(6096,0,0x6c54321b0a987),(6112,0,0x6c543210ba987),(6175,0,0x65cba98743210),(6191,0,0x65cba98473210),(6199,0,0x65cba98437210),(6203,0,0x65cba98432710),(6205,0,0x65cba98432170),(6206,0,0x65cba98432107),(6223,0,0x65cba94873210),(6231,0,0x65cba94837210),(6235,0,0x65cba94832710),(6237,0,0x65cba94832170),(6238,0,0x65cba94832107),(6247,0,0x65cba94387210),(6251,0,0x65cba94382710),(6253,0,0x65cba94382170),(6254,0,0x65cba94382107),(6259,0,0x65cba94328710),(6261,0,0x65cba94328170),(6262,0,0x65cba94328107),(6265,0,0x65cba94321870),(6266,0,0x65cba94321807),(6268,0,0x65cba94321087),(6287,0,0x65cba49873210),(6295,0,0x65cba49837210),(6299,0,0x65cba49832710),(6301,0,0x65cba49832170),(6302,0,0x65cba49832107)]

def c13_7_start16 : List (ℕ × ℕ × ℕ) :=
  [(6311,0,0x65cba49387210),(6315,0,0x65cba49382710),(6317,0,0x65cba49382170),(6318,0,0x65cba49382107),(6323,0,0x65cba49328710),(6325,0,0x65cba49328170),(6326,0,0x65cba49328107),(6329,0,0x65cba49321870),(6330,0,0x65cba49321807),(6332,0,0x65cba49321087),(6343,0,0x65cba43987210),(6347,0,0x65cba43982710),(6349,0,0x65cba43982170),(6350,0,0x65cba43982107),(6355,0,0x65cba43928710),(6357,0,0x65cba43928170),(6358,0,0x65cba43928107),(6361,0,0x65cba43921870),(6362,0,0x65cba43921807),(6364,0,0x65cba43921087),(6371,0,0x65cba43298710),(6373,0,0x65cba43298170),(6374,0,0x65cba43298107),(6377,0,0x65cba43291870),(6378,0,0x65cba43291807),(6380,0,0x65cba43291087),(6385,0,0x65cba43219870),(6386,0,0x65cba43219807),(6388,0,0x65cba43219087),(6392,0,0x65cba43210987),(6415,0,0x65cb4a9873210),(6423,0,0x65cb4a9837210),(6427,0,0x65cb4a9832710),(6429,0,0x65cb4a9832170),(6430,0,0x65cb4a9832107),(6439,0,0x65cb4a9387210),(6443,0,0x65cb4a9382710),(6445,0,0x65cb4a9382170),(6446,0,0x65cb4a9382107),(6451,0,0x65cb4a9328710),(6453,0,0x65cb4a9328170),(6454,0,0x65cb4a9328107),(6457,0,0x65cb4a9321870),(6458,0,0x65cb4a9321807),(6460,0,0x65cb4a9321087),(6471,0,0x65cb4a3987210),(6475,0,0x65cb4a3982710),(6477,0,0x65cb4a3982170),(6478,0,0x65cb4a3982107),(6483,0,0x65cb4a3928710),(6485,0,0x65cb4a3928170),(6486,0,0x65cb4a3928107),(6489,0,0x65cb4a3921870),(6490,0,0x65cb4a3921807),(6492,0,0x65cb4a3921087),(6499,0,0x65cb4a3298710),(6501,0,0x65cb4a3298170),(6502,0,0x65cb4a3298107),(6505,0,0x65cb4a3291870),(6506,0,0x65cb4a3291807),(6508,0,0x65cb4a3291087),(6513,0,0x65cb4a3219870),(6514,0,0x65cb4a3219807),(6516,0,0x65cb4a3219087),(6520,0,0x65cb4a3210987),(6535,0,0x65cb43a987210),(6539,0,0x65cb43a982710),(6541,0,0x65cb43a982170),(6542,0,0x65cb43a982107),(6547,0,0x65cb43a928710),(6549,0,0x65cb43a928170),(6550,0,0x65cb43a928107),(6553,0,0x65cb43a921870),(6554,0,0x65cb43a921807),(6556,0,0x65cb43a921087),(6563,0,0x65cb43a298710),(6565,0,0x65cb43a298170),(6566,0,0x65cb43a298107),(6569,0,0x65cb43a291870),(6570,0,0x65cb43a291807)]

def c13_7_start17 : List (ℕ × ℕ × ℕ) :=
  [(6572,0,0x65cb43a291087),(6577,0,0x65cb43a219870),(6578,0,0x65cb43a219807),(6580,0,0x65cb43a219087),(6584,0,0x65cb43a210987),(6595,0,0x65cb432a98710),(6597,0,0x65cb432a98170),(6598,0,0x65cb432a98107),(6601,0,0x65cb432a91870),(6602,0,0x65cb432a91807),(6604,0,0x65cb432a91087),(6609,0,0x65cb432a19870),(6610,0,0x65cb432a19807),(6612,0,0x65cb432a19087),(6616,0,0x65cb432a10987),(6625,0,0x65cb4321a9870),(6626,0,0x65cb4321a9807),(6628,0,0x65cb4321a9087),(6632,0,0x65cb4321a0987),(6640,0,0x65cb43210a987),(6671,0,0x65c4ba9873210),(6679,0,0x65c4ba9837210),(6683,0,0x65c4ba9832710),(6685,0,0x65c4ba9832170),(6686,0,0x65c4ba9832107),(6695,0,0x65c4ba9387210),(6699,0,0x65c4ba9382710),(6701,0,0x65c4ba9382170),(6702,0,0x65c4ba9382107),(6707,0,0x65c4ba9328710),(6709,0,0x65c4ba9328170),(6710,0,0x65c4ba9328107),(6713,0,0x65c4ba9321870),(6714,0,0x65c4ba9321807),(6716,0,0x65c4ba9321087),(6727,0,0x65c4ba3987210),(6731,0,0x65c4ba3982710),(6733,0,0x65c4ba3982170),(6734,0,0x65c4ba3982107),(6739,0,0x65c4ba3928710),(6741,0,0x65c4ba3928170),(6742,0,0x65c4ba3928107),(6745,0,0x65c4ba3921870),(6746,0,0x65c4ba3921807),(6748,0,0x65c4ba3921087),(6755,0,0x65c4ba3298710),(6757,0,0x65c4ba3298170),(6758,0,0x65c4ba3298107),(6761,0,0x65c4ba3291870),(6762,0,0x65c4ba3291807),(6764,0,0x65c4ba3291087),(6769,0,0x65c4ba3219870),(6770,0,0x65c4ba3219807),(6772,0,0x65c4ba3219087),(6776,0,0x65c4ba3210987),(6791,0,0x65c4b3a987210),(6795,0,0x65c4b3a982710),(6797,0,0x65c4b3a982170),(6798,0,0x65c4b3a982107),(6803,0,0x65c4b3a928710),(6805,0,0x65c4b3a928170),(6806,0,0x65c4b3a928107),(6809,0,0x65c4b3a921870),(6810,0,0x65c4b3a921807),(6812,0,0x65c4b3a921087),(6819,0,0x65c4b3a298710),(6821,0,0x65c4b3a298170),(6822,0,0x65c4b3a298107),(6825,0,0x65c4b3a291870),(6826,0,0x65c4b3a291807),(6828,0,0x65c4b3a291087),(6833,0,0x65c4b3a219870),(6834,0,0x65c4b3a219807),(6836,0,0x65c4b3a219087),(6840,0,0x65c4b3a210987),(6851,0,0x65c4b32a98710),(6853,0,0x65c4b32a98170),(6854,0,0x65c4b32a98107),(6857,0,0x65c4b32a91870),(6858,0,0x65c4b32a91807)]

def c13_7_start18 : List (ℕ × ℕ × ℕ) :=
  [(6860,0,0x65c4b32a91087),(6865,0,0x65c4b32a19870),(6866,0,0x65c4b32a19807),(6868,0,0x65c4b32a19087),(6872,0,0x65c4b32a10987),(6881,0,0x65c4b321a9870),(6882,0,0x65c4b321a9807),(6884,0,0x65c4b321a9087),(6888,0,0x65c4b321a0987),(6896,0,0x65c4b3210a987),(6919,0,0x65c43ba987210),(6923,0,0x65c43ba982710),(6925,0,0x65c43ba982170),(6926,0,0x65c43ba982107),(6931,0,0x65c43ba928710),(6933,0,0x65c43ba928170),(6934,0,0x65c43ba928107),(6937,0,0x65c43ba921870),(6938,0,0x65c43ba921807),(6940,0,0x65c43ba921087),(6947,0,0x65c43ba298710),(6949,0,0x65c43ba298170),(6950,0,0x65c43ba298107),(6953,0,0x65c43ba291870),(6954,0,0x65c43ba291807),(6956,0,0x65c43ba291087),(6961,0,0x65c43ba219870),(6962,0,0x65c43ba219807),(6964,0,0x65c43ba219087),(6968,0,0x65c43ba210987),(6979,0,0x65c43b2a98710),(6981,0,0x65c43b2a98170),(6982,0,0x65c43b2a98107),(6985,0,0x65c43b2a91870),(6986,0,0x65c43b2a91807),(6988,0,0x65c43b2a91087),(6993,0,0x65c43b2a19870),(6994,0,0x65c43b2a19807),(6996,0,0x65c43b2a19087),(7000,0,0x65c43b2a10987),(7009,0,0x65c43b21a9870),(7010,0,0x65c43b21a9807),(7012,0,0x65c43b21a9087),(7016,0,0x65c43b21a0987),(7024,0,0x65c43b210a987),(7043,0,0x65c432ba98710),(7045,0,0x65c432ba98170),(7046,0,0x65c432ba98107),(7049,0,0x65c432ba91870),(7050,0,0x65c432ba91807),(7052,0,0x65c432ba91087),(7057,0,0x65c432ba19870),(7058,0,0x65c432ba19807),(7060,0,0x65c432ba19087),(7064,0,0x65c432ba10987),(7073,0,0x65c432b1a9870),(7074,0,0x65c432b1a9807),(7076,0,0x65c432b1a9087),(7080,0,0x65c432b1a0987),(7088,0,0x65c432b10a987),(7105,0,0x65c4321ba9870),(7106,0,0x65c4321ba9807),(7108,0,0x65c4321ba9087),(7112,0,0x65c4321ba0987),(7120,0,0x65c4321b0a987),(7136,0,0x65c43210ba987),(7183,0,0x654cba9873210),(7191,0,0x654cba9837210),(7195,0,0x654cba9832710),(7197,0,0x654cba9832170),(7198,0,0x654cba9832107),(7207,0,0x654cba9387210),(7211,0,0x654cba9382710),(7213,0,0x654cba9382170),(7214,0,0x654cba9382107),(7219,0,0x654cba9328710),(7221,0,0x654cba9328170),(7222,0,0x654cba9328107),(7225,0,0x654cba9321870),(7226,0,0x654cba9321807)]

def c13_7_start19 : List (ℕ × ℕ × ℕ) :=
  [(7228,0,0x654cba9321087),(7239,0,0x654cba3987210),(7243,0,0x654cba3982710),(7245,0,0x654cba3982170),(7246,0,0x654cba3982107),(7251,0,0x654cba3928710),(7253,0,0x654cba3928170),(7254,0,0x654cba3928107),(7257,0,0x654cba3921870),(7258,0,0x654cba3921807),(7260,0,0x654cba3921087),(7267,0,0x654cba3298710),(7269,0,0x654cba3298170),(7270,0,0x654cba3298107),(7273,0,0x654cba3291870),(7274,0,0x654cba3291807),(7276,0,0x654cba3291087),(7281,0,0x654cba3219870),(7282,0,0x654cba3219807),(7284,0,0x654cba3219087),(7288,0,0x654cba3210987),(7303,0,0x654cb3a987210),(7307,0,0x654cb3a982710),(7309,0,0x654cb3a982170),(7310,0,0x654cb3a982107),(7315,0,0x654cb3a928710),(7317,0,0x654cb3a928170),(7318,0,0x654cb3a928107),(7321,0,0x654cb3a921870),(7322,0,0x654cb3a921807),(7324,0,0x654cb3a921087),(7331,0,0x654cb3a298710),(7333,0,0x654cb3a298170),(7334,0,0x654cb3a298107),(7337,0,0x654cb3a291870),(7338,0,0x654cb3a291807),(7340,0,0x654cb3a291087),(7345,0,0x654cb3a219870),(7346,0,0x654cb3a219807),(7348,0,0x654cb3a219087),(7352,0,0x654cb3a210987),(7363,0,0x654cb32a98710),(7365,0,0x654cb32a98170),(7366,0,0x654cb32a98107),(7369,0,0x654cb32a91870),(7370,0,0x654cb32a91807),(7372,0,0x654cb32a91087),(7377,0,0x654cb32a19870),(7378,0,0x654cb32a19807),(7380,0,0x654cb32a19087),(7384,0,0x654cb32a10987),(7393,0,0x654cb321a9870),(7394,0,0x654cb321a9807),(7396,0,0x654cb321a9087),(7400,0,0x654cb321a0987),(7408,0,0x654cb3210a987),(7431,0,0x654c3ba987210),(7435,0,0x654c3ba982710),(7437,0,0x654c3ba982170),(7438,0,0x654c3ba982107),(7443,0,0x654c3ba928710),(7445,0,0x654c3ba928170),(7446,0,0x654c3ba928107),(7449,0,0x654c3ba921870),(7450,0,0x654c3ba921807),(7452,0,0x654c3ba921087),(7459,0,0x654c3ba298710),(7461,0,0x654c3ba298170),(7462,0,0x654c3ba298107),(7465,0,0x654c3ba291870),(7466,0,0x654c3ba291807),(7468,0,0x654c3ba291087),(7473,0,0x654c3ba219870),(7474,0,0x654c3ba219807),(7476,0,0x654c3ba219087),(7480,0,0x654c3ba210987),(7491,0,0x654c3b2a98710),(7493,0,0x654c3b2a98170),(7494,0,0x654c3b2a98107),(7497,0,0x654c3b2a91870)]

def c13_7_start20 : List (ℕ × ℕ × ℕ) :=
  [(7498,0,0x654c3b2a91807),(7500,0,0x654c3b2a91087),(7505,0,0x654c3b2a19870),(7506,0,0x654c3b2a19807),(7508,0,0x654c3b2a19087),(7512,0,0x654c3b2a10987),(7521,0,0x654c3b21a9870),(7522,0,0x654c3b21a9807),(7524,0,0x654c3b21a9087),(7528,0,0x654c3b21a0987),(7536,0,0x654c3b210a987),(7555,0,0x654c32ba98710),(7557,0,0x654c32ba98170),(7558,0,0x654c32ba98107),(7561,0,0x654c32ba91870),(7562,0,0x654c32ba91807),(7564,0,0x654c32ba91087),(7569,0,0x654c32ba19870),(7570,0,0x654c32ba19807),(7572,0,0x654c32ba19087),(7576,0,0x654c32ba10987),(7585,0,0x654c32b1a9870),(7586,0,0x654c32b1a9807),(7588,0,0x654c32b1a9087),(7592,0,0x654c32b1a0987),(7600,0,0x654c32b10a987),(7617,0,0x654c321ba9870),(7618,0,0x654c321ba9807),(7620,0,0x654c321ba9087),(7624,0,0x654c321ba0987),(7632,0,0x654c321b0a987),(7648,0,0x654c3210ba987),(7687,0,0x6543cba987210),(7691,0,0x6543cba982710),(7693,0,0x6543cba982170),(7694,0,0x6543cba982107),(7699,0,0x6543cba928710),(7701,0,0x6543cba928170),(7702,0,0x6543cba928107),(7705,0,0x6543cba921870),(7706,0,0x6543cba921807),(7708,0,0x6543cba921087),(7715,0,0x6543cba298710),(7717,0,0x6543cba298170),(7718,0,0x6543cba298107),(7721,0,0x6543cba291870),(7722,0,0x6543cba291807),(7724,0,0x6543cba291087),(7729,0,0x6543cba219870),(7730,0,0x6543cba219807),(7732,0,0x6543cba219087),(7736,0,0x6543cba210987),(7747,0,0x6543cb2a98710),(7749,0,0x6543cb2a98170),(7750,0,0x6543cb2a98107),(7753,0,0x6543cb2a91870),(7754,0,0x6543cb2a91807),(7756,0,0x6543cb2a91087),(7761,0,0x6543cb2a19870),(7762,0,0x6543cb2a19807),(7764,0,0x6543cb2a19087),(7768,0,0x6543cb2a10987),(7777,0,0x6543cb21a9870),(7778,0,0x6543cb21a9807),(7780,0,0x6543cb21a9087),(7784,0,0x6543cb21a0987),(7792,0,0x6543cb210a987),(7811,0,0x6543c2ba98710),(7813,0,0x6543c2ba98170),(7814,0,0x6543c2ba98107),(7817,0,0x6543c2ba91870),(7818,0,0x6543c2ba91807),(7820,0,0x6543c2ba91087),(7825,0,0x6543c2ba19870),(7826,0,0x6543c2ba19807),(7828,0,0x6543c2ba19087),(7832,0,0x6543c2ba10987),(7841,0,0x6543c2b1a9870),(7842,0,0x6543c2b1a9807),(7844,0,0x6543c2b1a9087)]

def c13_7_start21 : List (ℕ × ℕ × ℕ) :=
  [(7848,0,0x6543c2b1a0987),(7856,0,0x6543c2b10a987),(7873,0,0x6543c21ba9870),(7874,0,0x6543c21ba9807),(7876,0,0x6543c21ba9087),(7880,0,0x6543c21ba0987),(7888,0,0x6543c21b0a987),(7904,0,0x6543c210ba987),(7939,0,0x65432cba98710),(7941,0,0x65432cba98170),(7942,0,0x65432cba98107),(7945,0,0x65432cba91870),(7946,0,0x65432cba91807),(7948,0,0x65432cba91087),(7953,0,0x65432cba19870),(7954,0,0x65432cba19807),(7956,0,0x65432cba19087),(7960,0,0x65432cba10987),(7969,0,0x65432cb1a9870),(7970,0,0x65432cb1a9807),(7972,0,0x65432cb1a9087),(7976,0,0x65432cb1a0987),(7984,0,0x65432cb10a987),(8001,0,0x65432c1ba9870),(8002,0,0x65432c1ba9807),(8004,0,0x65432c1ba9087),(8008,0,0x65432c1ba0987),(8016,0,0x65432c1b0a987),(8032,0,0x65432c10ba987),(8065,0,0x654321cba9870),(8066,0,0x654321cba9807),(8068,0,0x654321cba9087),(8072,0,0x654321cba0987),(8080,0,0x654321cb0a987),(8096,0,0x654321c0ba987),(8128,0,0x6543210cba987)]

def c13_7_pre : List E19Cert.Row :=
  [⟨[127],0,c13_7_pre0e0 ++ c13_7_pre0e1 ++ c13_7_pre0e2 ++ c13_7_pre0e3 ++ c13_7_pre0e4 ++ c13_7_pre0e5⟩,⟨[319,448],0,c13_7_pre1e0 ++ c13_7_pre1e1 ++ c13_7_pre1e2 ++ c13_7_pre1e3⟩,⟨[127,896],0,c13_7_pre2e0 ++ c13_7_pre2e1 ++ c13_7_pre2e2⟩,⟨[575,960],0,c13_7_pre3e0 ++ c13_7_pre3e1 ++ c13_7_pre3e2⟩,⟨[127,1920],0,c13_7_pre4e0 ++ c13_7_pre4e1⟩,⟨[1087,1984],0,c13_7_pre5e0 ++ c13_7_pre5e1⟩,⟨[127,3968],0,c13_7_pre6e0⟩,⟨[2111,4032],0,c13_7_pre7e0⟩,⟨[127,8064],0,[]⟩,⟨[4159,8128],0,[]⟩]

def c13_7_start : List (ℕ × ℕ × ℕ) :=
  c13_7_start0 ++ c13_7_start1 ++ c13_7_start2 ++ c13_7_start3 ++ c13_7_start4 ++ c13_7_start5 ++ c13_7_start6 ++ c13_7_start7 ++ c13_7_start8 ++ c13_7_start9 ++ c13_7_start10 ++ c13_7_start11 ++ c13_7_start12 ++ c13_7_start13 ++ c13_7_start14 ++ c13_7_start15 ++ c13_7_start16 ++ c13_7_start17 ++ c13_7_start18 ++ c13_7_start19 ++ c13_7_start20 ++ c13_7_start21

def c13_7_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2207,4320,7936],0x3978156837ca5029a472658a132507997c6bab81cb04,[]⟩ tl) ⟨[575,1216,1792],0x4c1576a23809a2b3709156c450b23694a31c29628b95acb4038817,[]⟩ tl) ⟨[191,2240,3840],0x8b7c21a603599c71a445c1207318049abc7a43b9053b4c27608,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[575,5056,7168],0xb36540052346189784a921b375c906388c905b0b8261c7a,[]⟩ tl) ⟨[671,1248,1792],0x9b81a60234570a78145623b1a7c22149abc826a4b7ccb698530,[]⟩ tl)) ⟨[607,1120,1920],0x9b0176823a45746023acb51126031a405cb2ba3641ccb726859,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[127,4992,7168],0x7936cabb49518a732897b3c2a65c0695138673051ab506c8024,[]⟩ tl) ⟨[127,896,7168],0x5683b91c4a0b1a5623981c926a4835c928a6b9a43512425cba6770,[]⟩ tl) ⟨[4255,224,7936],0x357b9c65146987b2315043819c320b57c94ac572c36ba10,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[2591,5088,7168],0x9830a8437c936027154c107b8b2a90274814c82b56,[]⟩ tl) ⟨[2111,2496,3584],0x1846b2a793c0905b346a2138960a5bc2a0357ac5210b6c19748,[]⟩ tl))) ⟨[1183,224,1792],0x36b018c25a4926ac195748bc3570c49a14b7362c59a5344b85a820,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1087,2496,3584],0x58ab410c2379187c434798c2b14957ca923195ba10ab078c066,[]⟩ tl) ⟨[127,2432,3584],0x1234567a8bc12476a802c45876b10456ba872784bc63b16c7a359,[]⟩ tl) ⟨[2111,2240,3840],0x8a40b762513c94c5672101237a98ca91268578145a8b3569b20,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[4159,5056,7168],0x6a179c82b3b8246a379cc908a15b2106a0b9c5b2ca19534,[]⟩ tl) ⟨[319,2496,3584],0x357b82194a6c95ac170c68179a49305c168aa26751cb9178b43,[]⟩ tl)) ⟨[319,448,3584],0x120734568abc402c756a861045789b521684b797465ca3b9765382,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[1311,2528,3584],0xacb3018496253cb98b67814a672c9c4576983075bc6152a,[]⟩ tl) ⟨[127,4480,7680],0xc83b1513cab760831280c5a702163875cb7a5c927b968ca944,[]⟩ tl) ⟨[2143,4192,8064],0xb3608b43c70abca9b32685369c7a90427c68c42175,[]⟩ (E19B.Tree.node tl ⟨[4383,480,7680],0x5b806a57bc89540768a918ac195736c12b853862b26a3294,[]⟩ tl)))) ⟨[351,608,896],0x59763b8ca2147638a412b9c280cab564384cb1c41795cb2b357a90,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[4159,4544,7680],0x978ab251ca257418b3b079a4325c65138659bc112bca9640,[]⟩ tl) ⟨[2111,448,3584],0xa47920853b617056539a71205a46109bcc028abb38c97ab67c9814,[]⟩ tl) ⟨[1119,2144,3968],0x5a38b264197a23b1639c1b86c859612a075c291b5c4470,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[2335,4576,7680],0x65349764983ca251b69875c4b2c305a7ab011b6a5028,[]⟩ tl) ⟨[2335,480,3584],0x480193c576a22717043a1956872a654c9c4168b908c2b704b53,[]⟩ tl)) ⟨[1087,1216,1792],0x9140387c5a2bc37201684b516c2b98789b365c2594bac4b3c5aa70,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2111,4544,7680],0x936a2c253816790c359375c12a0c1360706b8928b251ab44,[]⟩ tl) ⟨[4159,448,7680],0x8a60142b378aa87b26304bc978a263c6547140765b81ca30529,[]⟩ tl) ⟨[191,4288,7936],0xc28b393c48b06587b326081b20795203854cb9a457ca61,[]⟩ (E19B.Tree.node tl ⟨[575,960,7168],0x97356b084a497b513a802397b8a016c45b62468c258c26a9c17,[]⟩ tl))) ⟨[191,1216,1792],0x5ab36847c216b5a37128c9a7029b9513640242968073cba147c85,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[4159,960,7168],0x7901b14739a6c8a48c6793b1c68102ab072552cb1a0852ab534,[]⟩ tl) ⟨[1087,2240,3840],0x9850c3b71a6264a8c545374962a0615a94281075bacb4906b23,[]⟩ tl) ⟨[319,448,7680],0x924ca73b545c9ba1687b265193ca13b79284384ac7798b1a060,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[2111,5056,7168],0x20876b97b37915b238a6c156308ba0130675c96cb971c44,[]⟩ tl) ⟨[1183,2272,3840],0x27413b06c9a51acb8a3107c23895c849a7b718239b51a640,[]⟩ tl)) ⟨[2207,224,3840],0x5794b28ac3663891c73a2ba9180233c875b1042158ab475409,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[4639,992,7168],0x8605398172c65a0754812a93c10363b72c8526b961c2ba4,[]⟩ tl) ⟨[2111,4288,7936],0x61a73c1374c216baca13596ba1b743928594265b6879800,[]⟩ tl) ⟨[4159,4288,7936],0x42c108abc84b631061784a052a175b365ab198b5c479902,[]⟩ (E19B.Tree.node tl ⟨[319,4544,7680],0xb7a40c281c597b0a1956708b9c07a68422435974bc2a5361,[]⟩ tl)))))

set_option maxHeartbeats 8000000 in
theorem chk_c13_7_pre : c13_7_pre.all (E19C.preQ 13 7 2 [1,1] c13_7_pre c13_7_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c13_7_start : E19C.startP 13 7 c13_7_pre c13_7_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c13_7_T : c13_7_T.all (E19C.rowT 13) = true := by
  decide +kernel

def c14_8_pre0e0 : List (ℕ × ℕ × ℕ) :=
  [(769,1,0xdcba8765432109),(770,1,0xdcba8765432190),(772,1,0xdcba8765432910),(776,1,0xdcba8765439210),(784,1,0xdcba8765493210),(800,1,0xdcba8765943210),(832,1,0xdcba8769543210),(896,1,0xdcba8796543210),(1281,1,0xdcb8a765432109),(1282,1,0xdcb8a765432190),(1284,1,0xdcb8a765432910),(1288,1,0xdcb8a765439210),(1296,1,0xdcb8a765493210),(1312,1,0xdcb8a765943210),(1344,1,0xdcb8a769543210),(1408,1,0xdcb8a796543210),(1537,1,0xdcb87a65432109),(1538,1,0xdcb87a65432190),(1540,1,0xdcb87a65432910),(1544,1,0xdcb87a65439210),(1552,1,0xdcb87a65493210),(1568,1,0xdcb87a65943210),(1600,1,0xdcb87a69543210),(1664,1,0xdcb87a96543210),(1792,2,0xdcba9876543210),(1793,3,0xdcb9876543210a),(1794,3,0xdcb987654321a0),(1796,3,0xdcb98765432a10),(1800,3,0xdcb9876543a210),(1808,3,0xdcb987654a3210),(1824,3,0xdcb98765a43210),(1856,3,0xdcb9876a543210),(1920,3,0xdcb987a6543210),(2305,1,0xdc8ba765432109),(2306,1,0xdc8ba765432190),(2308,1,0xdc8ba765432910),(2312,1,0xdc8ba765439210),(2320,1,0xdc8ba765493210),(2336,1,0xdc8ba765943210),(2368,1,0xdc8ba769543210),(2432,1,0xdc8ba796543210),(2561,1,0xdc8b7a65432109),(2562,1,0xdc8b7a65432190),(2564,1,0xdc8b7a65432910),(2568,1,0xdc8b7a65439210),(2576,1,0xdc8b7a65493210),(2592,1,0xdc8b7a65943210),(2624,1,0xdc8b7a69543210),(2688,1,0xdc8b7a96543210),(2816,2,0xdcab9876543210),(2817,3,0xdc9b876543210a),(2818,3,0xdc9b87654321a0),(2820,3,0xdc9b8765432a10),(2824,3,0xdc9b876543a210),(2832,3,0xdc9b87654a3210),(2848,3,0xdc9b8765a43210),(2880,3,0xdc9b876a543210),(2944,3,0xdc9b87a6543210),(3073,1,0xdc87ba65432109),(3074,1,0xdc87ba65432190),(3076,1,0xdc87ba65432910),(3080,1,0xdc87ba65439210),(3088,1,0xdc87ba65493210),(3104,1,0xdc87ba65943210),(3136,1,0xdc87ba69543210),(3200,1,0xdc87ba96543210),(3328,2,0xdca9b876543210),(3329,3,0xdc98b76543210a),(3330,3,0xdc98b7654321a0),(3332,3,0xdc98b765432a10),(3336,3,0xdc98b76543a210),(3344,3,0xdc98b7654a3210),(3360,3,0xdc98b765a43210),(3392,3,0xdc98b76a543210),(3456,3,0xdc98b7a6543210),(3584,2,0xdca98b76543210),(3585,3,0xdc987b6543210a),(3586,3,0xdc987b654321a0),(3588,3,0xdc987b65432a10),(3592,3,0xdc987b6543a210)]

def c14_8_pre0e1 : List (ℕ × ℕ × ℕ) :=
  [(3600,3,0xdc987b654a3210),(3616,3,0xdc987b65a43210),(3648,3,0xdc987b6a543210),(3712,3,0xdc987ba6543210),(3840,4,0xdcba9876543210),(3841,5,0xdca9876543210b),(3842,5,0xdca987654321b0),(3844,5,0xdca98765432b10),(3848,5,0xdca9876543b210),(3856,5,0xdca987654b3210),(3872,5,0xdca98765b43210),(3904,5,0xdca9876b543210),(3968,5,0xdca987b6543210),(4353,1,0xd8cba765432109),(4354,1,0xd8cba765432190),(4356,1,0xd8cba765432910),(4360,1,0xd8cba765439210),(4368,1,0xd8cba765493210),(4384,1,0xd8cba765943210),(4416,1,0xd8cba769543210),(4480,1,0xd8cba796543210),(4609,1,0xd8cb7a65432109),(4610,1,0xd8cb7a65432190),(4612,1,0xd8cb7a65432910),(4616,1,0xd8cb7a65439210),(4624,1,0xd8cb7a65493210),(4640,1,0xd8cb7a65943210),(4672,1,0xd8cb7a69543210),(4736,1,0xd8cb7a96543210),(4864,2,0xdacb9876543210),(4865,3,0xd9cb876543210a),(4866,3,0xd9cb87654321a0),(4868,3,0xd9cb8765432a10),(4872,3,0xd9cb876543a210),(4880,3,0xd9cb87654a3210),(4896,3,0xd9cb8765a43210),(4928,3,0xd9cb876a543210),(4992,3,0xd9cb87a6543210),(5121,1,0xd8c7ba65432109),(5122,1,0xd8c7ba65432190),(5124,1,0xd8c7ba65432910),(5128,1,0xd8c7ba65439210),(5136,1,0xd8c7ba65493210),(5152,1,0xd8c7ba65943210),(5184,1,0xd8c7ba69543210),(5248,1,0xd8c7ba96543210),(5376,2,0xdac9b876543210),(5377,3,0xd9c8b76543210a),(5378,3,0xd9c8b7654321a0),(5380,3,0xd9c8b765432a10),(5384,3,0xd9c8b76543a210),(5392,3,0xd9c8b7654a3210),(5408,3,0xd9c8b765a43210),(5440,3,0xd9c8b76a543210),(5504,3,0xd9c8b7a6543210),(5632,2,0xdac98b76543210),(5633,3,0xd9c87b6543210a),(5634,3,0xd9c87b654321a0),(5636,3,0xd9c87b65432a10),(5640,3,0xd9c87b6543a210),(5648,3,0xd9c87b654a3210),(5664,3,0xd9c87b65a43210),(5696,3,0xd9c87b6a543210),(5760,3,0xd9c87ba6543210),(5888,4,0xdbca9876543210),(5889,5,0xdac9876543210b),(5890,5,0xdac987654321b0),(5892,5,0xdac98765432b10),(5896,5,0xdac9876543b210),(5904,5,0xdac987654b3210),(5920,5,0xdac98765b43210),(5952,5,0xdac9876b543210),(6016,5,0xdac987b6543210),(6145,1,0xd87cba65432109),(6146,1,0xd87cba65432190),(6148,1,0xd87cba65432910),(6152,1,0xd87cba65439210),(6160,1,0xd87cba65493210),(6176,1,0xd87cba65943210),(6208,1,0xd87cba69543210)]

def c14_8_pre0e2 : List (ℕ × ℕ × ℕ) :=
  [(6272,1,0xd87cba96543210),(6400,2,0xda9cb876543210),(6401,3,0xd98cb76543210a),(6402,3,0xd98cb7654321a0),(6404,3,0xd98cb765432a10),(6408,3,0xd98cb76543a210),(6416,3,0xd98cb7654a3210),(6432,3,0xd98cb765a43210),(6464,3,0xd98cb76a543210),(6528,3,0xd98cb7a6543210),(6656,2,0xda9c8b76543210),(6657,3,0xd98c7b6543210a),(6658,3,0xd98c7b654321a0),(6660,3,0xd98c7b65432a10),(6664,3,0xd98c7b6543a210),(6672,3,0xd98c7b654a3210),(6688,3,0xd98c7b65a43210),(6720,3,0xd98c7b6a543210),(6784,3,0xd98c7ba6543210),(6912,4,0xdbac9876543210),(6913,5,0xda9c876543210b),(6914,5,0xda9c87654321b0),(6916,5,0xda9c8765432b10),(6920,5,0xda9c876543b210),(6928,5,0xda9c87654b3210),(6944,5,0xda9c8765b43210),(6976,5,0xda9c876b543210),(7040,5,0xda9c87b6543210),(7168,2,0xda98cb76543210),(7169,3,0xd987cb6543210a),(7170,3,0xd987cb654321a0),(7172,3,0xd987cb65432a10),(7176,3,0xd987cb6543a210),(7184,3,0xd987cb654a3210),(7200,3,0xd987cb65a43210),(7232,3,0xd987cb6a543210),(7296,3,0xd987cba6543210),(7424,4,0xdba9c876543210),(7425,5,0xda98c76543210b),(7426,5,0xda98c7654321b0),(7428,5,0xda98c765432b10),(7432,5,0xda98c76543b210),(7440,5,0xda98c7654b3210),(7456,5,0xda98c765b43210),(7488,5,0xda98c76b543210),(7552,5,0xda98c7b6543210),(7680,4,0xdba98c76543210),(7681,5,0xda987c6543210b),(7682,5,0xda987c654321b0),(7684,5,0xda987c65432b10),(7688,5,0xda987c6543b210),(7696,5,0xda987c654b3210),(7712,5,0xda987c65b43210),(7744,5,0xda987c6b543210),(7808,5,0xda987cb6543210),(7936,6,0xdcba9876543210),(7937,7,0xdba9876543210c),(7938,7,0xdba987654321c0),(7940,7,0xdba98765432c10),(7944,7,0xdba9876543c210),(7952,7,0xdba987654c3210),(7968,7,0xdba98765c43210),(8000,7,0xdba9876c543210),(8064,7,0xdba987c6543210),(8449,1,0x8dcba765432109),(8450,1,0x8dcba765432190),(8452,1,0x8dcba765432910),(8456,1,0x8dcba765439210),(8464,1,0x8dcba765493210),(8480,1,0x8dcba765943210),(8512,1,0x8dcba769543210),(8576,1,0x8dcba796543210),(8705,1,0x8dcb7a65432109),(8706,1,0x8dcb7a65432190),(8708,1,0x8dcb7a65432910),(8712,1,0x8dcb7a65439210),(8720,1,0x8dcb7a65493210),(8736,1,0x8dcb7a65943210),(8768,1,0x8dcb7a69543210),(8832,1,0x8dcb7a96543210)]

def c14_8_pre0e3 : List (ℕ × ℕ × ℕ) :=
  [(8960,2,0xadcb9876543210),(8961,3,0x9dcb876543210a),(8962,3,0x9dcb87654321a0),(8964,3,0x9dcb8765432a10),(8968,3,0x9dcb876543a210),(8976,3,0x9dcb87654a3210),(8992,3,0x9dcb8765a43210),(9024,3,0x9dcb876a543210),(9088,3,0x9dcb87a6543210),(9217,1,0x8dc7ba65432109),(9218,1,0x8dc7ba65432190),(9220,1,0x8dc7ba65432910),(9224,1,0x8dc7ba65439210),(9232,1,0x8dc7ba65493210),(9248,1,0x8dc7ba65943210),(9280,1,0x8dc7ba69543210),(9344,1,0x8dc7ba96543210),(9472,2,0xadc9b876543210),(9473,3,0x9dc8b76543210a),(9474,3,0x9dc8b7654321a0),(9476,3,0x9dc8b765432a10),(9480,3,0x9dc8b76543a210),(9488,3,0x9dc8b7654a3210),(9504,3,0x9dc8b765a43210),(9536,3,0x9dc8b76a543210),(9600,3,0x9dc8b7a6543210),(9728,2,0xadc98b76543210),(9729,3,0x9dc87b6543210a),(9730,3,0x9dc87b654321a0),(9732,3,0x9dc87b65432a10),(9736,3,0x9dc87b6543a210),(9744,3,0x9dc87b654a3210),(9760,3,0x9dc87b65a43210),(9792,3,0x9dc87b6a543210),(9856,3,0x9dc87ba6543210),(9984,4,0xbdca9876543210),(9985,5,0xadc9876543210b),(9986,5,0xadc987654321b0),(9988,5,0xadc98765432b10),(9992,5,0xadc9876543b210),(10000,5,0xadc987654b3210),(10016,5,0xadc98765b43210),(10048,5,0xadc9876b543210),(10112,5,0xadc987b6543210),(10241,1,0x8d7cba65432109),(10242,1,0x8d7cba65432190),(10244,1,0x8d7cba65432910),(10248,1,0x8d7cba65439210),(10256,1,0x8d7cba65493210),(10272,1,0x8d7cba65943210),(10304,1,0x8d7cba69543210),(10368,1,0x8d7cba96543210),(10496,2,0xad9cb876543210),(10497,3,0x9d8cb76543210a),(10498,3,0x9d8cb7654321a0),(10500,3,0x9d8cb765432a10),(10504,3,0x9d8cb76543a210),(10512,3,0x9d8cb7654a3210),(10528,3,0x9d8cb765a43210),(10560,3,0x9d8cb76a543210),(10624,3,0x9d8cb7a6543210),(10752,2,0xad9c8b76543210),(10753,3,0x9d8c7b6543210a),(10754,3,0x9d8c7b654321a0),(10756,3,0x9d8c7b65432a10),(10760,3,0x9d8c7b6543a210),(10768,3,0x9d8c7b654a3210),(10784,3,0x9d8c7b65a43210),(10816,3,0x9d8c7b6a543210),(10880,3,0x9d8c7ba6543210),(11008,4,0xbdac9876543210),(11009,5,0xad9c876543210b),(11010,5,0xad9c87654321b0),(11012,5,0xad9c8765432b10),(11016,5,0xad9c876543b210),(11024,5,0xad9c87654b3210),(11040,5,0xad9c8765b43210),(11072,5,0xad9c876b543210),(11136,5,0xad9c87b6543210),(11264,2,0xad98cb76543210)]

def c14_8_pre0e4 : List (ℕ × ℕ × ℕ) :=
  [(11265,3,0x9d87cb6543210a),(11266,3,0x9d87cb654321a0),(11268,3,0x9d87cb65432a10),(11272,3,0x9d87cb6543a210),(11280,3,0x9d87cb654a3210),(11296,3,0x9d87cb65a43210),(11328,3,0x9d87cb6a543210),(11392,3,0x9d87cba6543210),(11520,4,0xbda9c876543210),(11521,5,0xad98c76543210b),(11522,5,0xad98c7654321b0),(11524,5,0xad98c765432b10),(11528,5,0xad98c76543b210),(11536,5,0xad98c7654b3210),(11552,5,0xad98c765b43210),(11584,5,0xad98c76b543210),(11648,5,0xad98c7b6543210),(11776,4,0xbda98c76543210),(11777,5,0xad987c6543210b),(11778,5,0xad987c654321b0),(11780,5,0xad987c65432b10),(11784,5,0xad987c6543b210),(11792,5,0xad987c654b3210),(11808,5,0xad987c65b43210),(11840,5,0xad987c6b543210),(11904,5,0xad987cb6543210),(12032,6,0xcdba9876543210),(12033,7,0xbda9876543210c),(12034,7,0xbda987654321c0),(12036,7,0xbda98765432c10),(12040,7,0xbda9876543c210),(12048,7,0xbda987654c3210),(12064,7,0xbda98765c43210),(12096,7,0xbda9876c543210),(12160,7,0xbda987c6543210),(12289,1,0x87dcba65432109),(12290,1,0x87dcba65432190),(12292,1,0x87dcba65432910),(12296,1,0x87dcba65439210),(12304,1,0x87dcba65493210),(12320,1,0x87dcba65943210),(12352,1,0x87dcba69543210),(12416,1,0x87dcba96543210),(12544,2,0xa9dcb876543210),(12545,3,0x98dcb76543210a),(12546,3,0x98dcb7654321a0),(12548,3,0x98dcb765432a10),(12552,3,0x98dcb76543a210),(12560,3,0x98dcb7654a3210),(12576,3,0x98dcb765a43210),(12608,3,0x98dcb76a543210),(12672,3,0x98dcb7a6543210),(12800,2,0xa9dc8b76543210),(12801,3,0x98dc7b6543210a),(12802,3,0x98dc7b654321a0),(12804,3,0x98dc7b65432a10),(12808,3,0x98dc7b6543a210),(12816,3,0x98dc7b654a3210),(12832,3,0x98dc7b65a43210),(12864,3,0x98dc7b6a543210),(12928,3,0x98dc7ba6543210),(13056,4,0xbadc9876543210),(13057,5,0xa9dc876543210b),(13058,5,0xa9dc87654321b0),(13060,5,0xa9dc8765432b10),(13064,5,0xa9dc876543b210),(13072,5,0xa9dc87654b3210),(13088,5,0xa9dc8765b43210),(13120,5,0xa9dc876b543210),(13184,5,0xa9dc87b6543210),(13312,2,0xa9d8cb76543210),(13313,3,0x98d7cb6543210a),(13314,3,0x98d7cb654321a0),(13316,3,0x98d7cb65432a10),(13320,3,0x98d7cb6543a210),(13328,3,0x98d7cb654a3210),(13344,3,0x98d7cb65a43210),(13376,3,0x98d7cb6a543210),(13440,3,0x98d7cba6543210),(13568,4,0xbad9c876543210)]

def c14_8_pre0e5 : List (ℕ × ℕ × ℕ) :=
  [(13569,5,0xa9d8c76543210b),(13570,5,0xa9d8c7654321b0),(13572,5,0xa9d8c765432b10),(13576,5,0xa9d8c76543b210),(13584,5,0xa9d8c7654b3210),(13600,5,0xa9d8c765b43210),(13632,5,0xa9d8c76b543210),(13696,5,0xa9d8c7b6543210),(13824,4,0xbad98c76543210),(13825,5,0xa9d87c6543210b),(13826,5,0xa9d87c654321b0),(13828,5,0xa9d87c65432b10),(13832,5,0xa9d87c6543b210),(13840,5,0xa9d87c654b3210),(13856,5,0xa9d87c65b43210),(13888,5,0xa9d87c6b543210),(13952,5,0xa9d87cb6543210),(14080,6,0xcbda9876543210),(14081,7,0xbad9876543210c),(14082,7,0xbad987654321c0),(14084,7,0xbad98765432c10),(14088,7,0xbad9876543c210),(14096,7,0xbad987654c3210),(14112,7,0xbad98765c43210),(14144,7,0xbad9876c543210),(14208,7,0xbad987c6543210),(14336,2,0xa98dcb76543210),(14337,3,0x987dcb6543210a),(14338,3,0x987dcb654321a0),(14340,3,0x987dcb65432a10),(14344,3,0x987dcb6543a210),(14352,3,0x987dcb654a3210),(14368,3,0x987dcb65a43210),(14400,3,0x987dcb6a543210),(14464,3,0x987dcba6543210),(14592,4,0xba9dc876543210),(14593,5,0xa98dc76543210b),(14594,5,0xa98dc7654321b0),(14596,5,0xa98dc765432b10),(14600,5,0xa98dc76543b210),(14608,5,0xa98dc7654b3210),(14624,5,0xa98dc765b43210),(14656,5,0xa98dc76b543210),(14720,5,0xa98dc7b6543210),(14848,4,0xba9d8c76543210),(14849,5,0xa98d7c6543210b),(14850,5,0xa98d7c654321b0),(14852,5,0xa98d7c65432b10),(14856,5,0xa98d7c6543b210),(14864,5,0xa98d7c654b3210),(14880,5,0xa98d7c65b43210),(14912,5,0xa98d7c6b543210),(14976,5,0xa98d7cb6543210),(15104,6,0xcbad9876543210),(15105,7,0xba9d876543210c),(15106,7,0xba9d87654321c0),(15108,7,0xba9d8765432c10),(15112,7,0xba9d876543c210),(15120,7,0xba9d87654c3210),(15136,7,0xba9d8765c43210),(15168,7,0xba9d876c543210),(15232,7,0xba9d87c6543210),(15360,4,0xba98dc76543210),(15361,5,0xa987dc6543210b),(15362,5,0xa987dc654321b0),(15364,5,0xa987dc65432b10),(15368,5,0xa987dc6543b210),(15376,5,0xa987dc654b3210),(15392,5,0xa987dc65b43210),(15424,5,0xa987dc6b543210),(15488,5,0xa987dcb6543210),(15616,6,0xcba9d876543210),(15617,7,0xba98d76543210c),(15618,7,0xba98d7654321c0),(15620,7,0xba98d765432c10),(15624,7,0xba98d76543c210),(15632,7,0xba98d7654c3210),(15648,7,0xba98d765c43210),(15680,7,0xba98d76c543210),(15744,7,0xba98d7c6543210)]

def c14_8_pre0e6 : List (ℕ × ℕ × ℕ) :=
  [(15872,6,0xcba98d76543210),(15873,7,0xba987d6543210c),(15874,7,0xba987d654321c0),(15876,7,0xba987d65432c10),(15880,7,0xba987d6543c210),(15888,7,0xba987d654c3210),(15904,7,0xba987d65c43210),(15936,7,0xba987d6c543210),(16000,7,0xba987dc6543210),(16128,8,0xdcba9876543210),(16129,9,0xcba9876543210d),(16130,9,0xcba987654321d0),(16132,9,0xcba98765432d10),(16136,9,0xcba9876543d210),(16144,9,0xcba987654d3210),(16160,9,0xcba98765d43210),(16192,9,0xcba9876d543210),(16256,9,0xcba987d6543210)]

def c14_8_pre1e0 : List (ℕ × ℕ × ℕ) :=
  [(1153,0,0xdcb876a5432109),(1154,0,0xdcb876a5432190),(1156,0,0xdcb876a5432910),(1160,0,0xdcb876a5439210),(1168,0,0xdcb876a5493210),(1184,0,0xdcb876a5943210),(1216,0,0xdcb876a9543210),(1281,0,0xdcb87a65432109),(1282,0,0xdcb87a65432190),(1284,0,0xdcb87a65432910),(1288,0,0xdcb87a65439210),(1296,0,0xdcb87a65493210),(1312,0,0xdcb87a65943210),(1344,0,0xdcb87a69543210),(2177,0,0xdc8b76a5432109),(2178,0,0xdc8b76a5432190),(2180,0,0xdc8b76a5432910),(2184,0,0xdc8b76a5439210),(2192,0,0xdc8b76a5493210),(2208,0,0xdc8b76a5943210),(2240,0,0xdc8b76a9543210),(2305,0,0xdc8b7a65432109),(2306,0,0xdc8b7a65432190),(2308,0,0xdc8b7a65432910),(2312,0,0xdc8b7a65439210),(2320,0,0xdc8b7a65493210),(2336,0,0xdc8b7a65943210),(2368,0,0xdc8b7a69543210),(3073,1,0xdca9876543210b),(3074,1,0xdca987654321b0),(3076,1,0xdca98765432b10),(3080,1,0xdca9876543b210),(3088,1,0xdca987654b3210),(3104,1,0xdca98765b43210),(3136,1,0xdca9876b543210),(3200,2,0xdca987b6543210),(3201,3,0xdc9876b543210a),(3202,3,0xdc9876b54321a0),(3204,3,0xdc9876b5432a10),(3208,3,0xdc9876b543a210),(3216,3,0xdc9876b54a3210),(3232,3,0xdc9876b5a43210),(3264,3,0xdc9876ba543210),(3328,2,0xdca98b76543210),(3329,3,0xdc987b6543210a),(3330,3,0xdc987b654321a0),(3332,3,0xdc987b65432a10),(3336,3,0xdc987b6543a210),(3344,3,0xdc987b654a3210),(3360,3,0xdc987b65a43210),(3392,3,0xdc987b6a543210),(3584,4,0xdca9b876543210),(4225,0,0xd8cb76a5432109),(4226,0,0xd8cb76a5432190),(4228,0,0xd8cb76a5432910),(4232,0,0xd8cb76a5439210),(4240,0,0xd8cb76a5493210),(4256,0,0xd8cb76a5943210),(4288,0,0xd8cb76a9543210),(4353,0,0xd8cb7a65432109),(4354,0,0xd8cb7a65432190),(4356,0,0xd8cb7a65432910),(4360,0,0xd8cb7a65439210),(4368,0,0xd8cb7a65493210),(4384,0,0xd8cb7a65943210),(4416,0,0xd8cb7a69543210),(5121,1,0xdac9876543210b),(5122,1,0xdac987654321b0),(5124,1,0xdac98765432b10),(5128,1,0xdac9876543b210),(5136,1,0xdac987654b3210),(5152,1,0xdac98765b43210),(5184,1,0xdac9876b543210),(5248,2,0xdac987b6543210),(5249,3,0xd9c876b543210a),(5250,3,0xd9c876b54321a0),(5252,3,0xd9c876b5432a10),(5256,3,0xd9c876b543a210),(5264,3,0xd9c876b54a3210),(5280,3,0xd9c876b5a43210)]

def c14_8_pre1e1 : List (ℕ × ℕ × ℕ) :=
  [(5312,3,0xd9c876ba543210),(5376,2,0xdac98b76543210),(5377,3,0xd9c87b6543210a),(5378,3,0xd9c87b654321a0),(5380,3,0xd9c87b65432a10),(5384,3,0xd9c87b6543a210),(5392,3,0xd9c87b654a3210),(5408,3,0xd9c87b65a43210),(5440,3,0xd9c87b6a543210),(5632,4,0xdac9b876543210),(6145,1,0xda9c876543210b),(6146,1,0xda9c87654321b0),(6148,1,0xda9c8765432b10),(6152,1,0xda9c876543b210),(6160,1,0xda9c87654b3210),(6176,1,0xda9c8765b43210),(6208,1,0xda9c876b543210),(6272,2,0xda9c87b6543210),(6273,3,0xd98c76b543210a),(6274,3,0xd98c76b54321a0),(6276,3,0xd98c76b5432a10),(6280,3,0xd98c76b543a210),(6288,3,0xd98c76b54a3210),(6304,3,0xd98c76b5a43210),(6336,3,0xd98c76ba543210),(6400,2,0xda9c8b76543210),(6401,3,0xd98c7b6543210a),(6402,3,0xd98c7b654321a0),(6404,3,0xd98c7b65432a10),(6408,3,0xd98c7b6543a210),(6416,3,0xd98c7b654a3210),(6432,3,0xd98c7b65a43210),(6464,3,0xd98c7b6a543210),(6656,4,0xda9cb876543210),(7168,5,0xdcba9876543210),(7169,6,0xdba9876543210c),(7170,6,0xdba987654321c0),(7172,6,0xdba98765432c10),(7176,6,0xdba9876543c210),(7184,6,0xdba987654c3210),(7200,6,0xdba98765c43210),(7232,6,0xdba9876c543210),(7296,7,0xdba987c6543210),(7297,8,0xda9876c543210b),(7298,8,0xda9876c54321b0),(7300,8,0xda9876c5432b10),(7304,8,0xda9876c543b210),(7312,8,0xda9876c54b3210),(7328,8,0xda9876c5b43210),(7360,8,0xda9876cb543210),(7424,7,0xdba98c76543210),(7425,8,0xda987c6543210b),(7426,8,0xda987c654321b0),(7428,8,0xda987c65432b10),(7432,8,0xda987c6543b210),(7440,8,0xda987c654b3210),(7456,8,0xda987c65b43210),(7488,8,0xda987c6b543210),(7680,9,0xdba9c876543210),(8321,0,0x8dcb76a5432109),(8322,0,0x8dcb76a5432190),(8324,0,0x8dcb76a5432910),(8328,0,0x8dcb76a5439210),(8336,0,0x8dcb76a5493210),(8352,0,0x8dcb76a5943210),(8384,0,0x8dcb76a9543210),(8449,0,0x8dcb7a65432109),(8450,0,0x8dcb7a65432190),(8452,0,0x8dcb7a65432910),(8456,0,0x8dcb7a65439210),(8464,0,0x8dcb7a65493210),(8480,0,0x8dcb7a65943210),(8512,0,0x8dcb7a69543210),(9217,1,0xadc9876543210b),(9218,1,0xadc987654321b0),(9220,1,0xadc98765432b10),(9224,1,0xadc9876543b210),(9232,1,0xadc987654b3210),(9248,1,0xadc98765b43210),(9280,1,0xadc9876b543210)]

def c14_8_pre1e2 : List (ℕ × ℕ × ℕ) :=
  [(9344,2,0xadc987b6543210),(9345,3,0x9dc876b543210a),(9346,3,0x9dc876b54321a0),(9348,3,0x9dc876b5432a10),(9352,3,0x9dc876b543a210),(9360,3,0x9dc876b54a3210),(9376,3,0x9dc876b5a43210),(9408,3,0x9dc876ba543210),(9472,2,0xadc98b76543210),(9473,3,0x9dc87b6543210a),(9474,3,0x9dc87b654321a0),(9476,3,0x9dc87b65432a10),(9480,3,0x9dc87b6543a210),(9488,3,0x9dc87b654a3210),(9504,3,0x9dc87b65a43210),(9536,3,0x9dc87b6a543210),(9728,4,0xadc9b876543210),(10241,1,0xad9c876543210b),(10242,1,0xad9c87654321b0),(10244,1,0xad9c8765432b10),(10248,1,0xad9c876543b210),(10256,1,0xad9c87654b3210),(10272,1,0xad9c8765b43210),(10304,1,0xad9c876b543210),(10368,2,0xad9c87b6543210),(10369,3,0x9d8c76b543210a),(10370,3,0x9d8c76b54321a0),(10372,3,0x9d8c76b5432a10),(10376,3,0x9d8c76b543a210),(10384,3,0x9d8c76b54a3210),(10400,3,0x9d8c76b5a43210),(10432,3,0x9d8c76ba543210),(10496,2,0xad9c8b76543210),(10497,3,0x9d8c7b6543210a),(10498,3,0x9d8c7b654321a0),(10500,3,0x9d8c7b65432a10),(10504,3,0x9d8c7b6543a210),(10512,3,0x9d8c7b654a3210),(10528,3,0x9d8c7b65a43210),(10560,3,0x9d8c7b6a543210),(10752,4,0xad9cb876543210),(11264,5,0xcdba9876543210),(11265,6,0xbda9876543210c),(11266,6,0xbda987654321c0),(11268,6,0xbda98765432c10),(11272,6,0xbda9876543c210),(11280,6,0xbda987654c3210),(11296,6,0xbda98765c43210),(11328,6,0xbda9876c543210),(11392,7,0xbda987c6543210),(11393,8,0xad9876c543210b),(11394,8,0xad9876c54321b0),(11396,8,0xad9876c5432b10),(11400,8,0xad9876c543b210),(11408,8,0xad9876c54b3210),(11424,8,0xad9876c5b43210),(11456,8,0xad9876cb543210),(11520,7,0xbda98c76543210),(11521,8,0xad987c6543210b),(11522,8,0xad987c654321b0),(11524,8,0xad987c65432b10),(11528,8,0xad987c6543b210),(11536,8,0xad987c654b3210),(11552,8,0xad987c65b43210),(11584,8,0xad987c6b543210),(11776,9,0xbda9c876543210),(12289,1,0xa9dc876543210b),(12290,1,0xa9dc87654321b0),(12292,1,0xa9dc8765432b10),(12296,1,0xa9dc876543b210),(12304,1,0xa9dc87654b3210),(12320,1,0xa9dc8765b43210),(12352,1,0xa9dc876b543210),(12416,2,0xa9dc87b6543210),(12417,3,0x98dc76b543210a),(12418,3,0x98dc76b54321a0),(12420,3,0x98dc76b5432a10),(12424,3,0x98dc76b543a210),(12432,3,0x98dc76b54a3210),(12448,3,0x98dc76b5a43210)]

def c14_8_pre1e3 : List (ℕ × ℕ × ℕ) :=
  [(12480,3,0x98dc76ba543210),(12544,2,0xa9dc8b76543210),(12545,3,0x98dc7b6543210a),(12546,3,0x98dc7b654321a0),(12548,3,0x98dc7b65432a10),(12552,3,0x98dc7b6543a210),(12560,3,0x98dc7b654a3210),(12576,3,0x98dc7b65a43210),(12608,3,0x98dc7b6a543210),(12800,4,0xa9dcb876543210),(13312,5,0xcbda9876543210),(13313,6,0xbad9876543210c),(13314,6,0xbad987654321c0),(13316,6,0xbad98765432c10),(13320,6,0xbad9876543c210),(13328,6,0xbad987654c3210),(13344,6,0xbad98765c43210),(13376,6,0xbad9876c543210),(13440,7,0xbad987c6543210),(13441,8,0xa9d876c543210b),(13442,8,0xa9d876c54321b0),(13444,8,0xa9d876c5432b10),(13448,8,0xa9d876c543b210),(13456,8,0xa9d876c54b3210),(13472,8,0xa9d876c5b43210),(13504,8,0xa9d876cb543210),(13568,7,0xbad98c76543210),(13569,8,0xa9d87c6543210b),(13570,8,0xa9d87c654321b0),(13572,8,0xa9d87c65432b10),(13576,8,0xa9d87c6543b210),(13584,8,0xa9d87c654b3210),(13600,8,0xa9d87c65b43210),(13632,8,0xa9d87c6b543210),(13824,9,0xbad9c876543210),(14336,5,0xcbad9876543210),(14337,6,0xba9d876543210c),(14338,6,0xba9d87654321c0),(14340,6,0xba9d8765432c10),(14344,6,0xba9d876543c210),(14352,6,0xba9d87654c3210),(14368,6,0xba9d8765c43210),(14400,6,0xba9d876c543210),(14464,7,0xba9d87c6543210),(14465,8,0xa98d76c543210b),(14466,8,0xa98d76c54321b0),(14468,8,0xa98d76c5432b10),(14472,8,0xa98d76c543b210),(14480,8,0xa98d76c54b3210),(14496,8,0xa98d76c5b43210),(14528,8,0xa98d76cb543210),(14592,7,0xba9d8c76543210),(14593,8,0xa98d7c6543210b),(14594,8,0xa98d7c654321b0),(14596,8,0xa98d7c65432b10),(14600,8,0xa98d7c6543b210),(14608,8,0xa98d7c654b3210),(14624,8,0xa98d7c65b43210),(14656,8,0xa98d7c6b543210),(14848,9,0xba9dc876543210),(15360,10,0xdcba9876543210),(15361,11,0xcba9876543210d),(15362,11,0xcba987654321d0),(15364,11,0xcba98765432d10),(15368,11,0xcba9876543d210),(15376,11,0xcba987654d3210),(15392,11,0xcba98765d43210),(15424,11,0xcba9876d543210),(15488,12,0xcba987d6543210),(15489,13,0xba9876d543210c),(15490,13,0xba9876d54321c0),(15492,13,0xba9876d5432c10),(15496,13,0xba9876d543c210),(15504,13,0xba9876d54c3210),(15520,13,0xba9876d5c43210),(15552,13,0xba9876dc543210),(15616,12,0xcba98d76543210),(15617,13,0xba987d6543210c),(15618,13,0xba987d654321c0),(15620,13,0xba987d65432c10)]

def c14_8_pre1e4 : List (ℕ × ℕ × ℕ) :=
  [(15624,13,0xba987d6543c210),(15632,13,0xba987d654c3210),(15648,13,0xba987d65c43210),(15680,13,0xba987d6c543210),(15872,14,0xcba9d876543210)]

def c14_8_pre2e0 : List (ℕ × ℕ × ℕ) :=
  [(2305,15,0xdc987b6543210a),(2306,15,0xdc987b654321a0),(2308,15,0xdc987b65432a10),(2312,15,0xdc987b6543a210),(2320,15,0xdc987b654a3210),(2336,15,0xdc987b65a43210),(2368,15,0xdc987b6a543210),(2432,15,0xdc987ba6543210),(2561,15,0xdc98b76543210a),(2562,15,0xdc98b7654321a0),(2564,15,0xdc98b765432a10),(2568,15,0xdc98b76543a210),(2576,15,0xdc98b7654a3210),(2592,15,0xdc98b765a43210),(2624,15,0xdc98b76a543210),(2688,15,0xdc98b7a6543210),(3073,15,0xdc9b876543210a),(3074,15,0xdc9b87654321a0),(3076,15,0xdc9b8765432a10),(3080,15,0xdc9b876543a210),(3088,15,0xdc9b87654a3210),(3104,15,0xdc9b8765a43210),(3136,15,0xdc9b876a543210),(3200,15,0xdc9b87a6543210),(4353,15,0xd9c87b6543210a),(4354,15,0xd9c87b654321a0),(4356,15,0xd9c87b65432a10),(4360,15,0xd9c87b6543a210),(4368,15,0xd9c87b654a3210),(4384,15,0xd9c87b65a43210),(4416,15,0xd9c87b6a543210),(4480,15,0xd9c87ba6543210),(4609,15,0xd9c8b76543210a),(4610,15,0xd9c8b7654321a0),(4612,15,0xd9c8b765432a10),(4616,15,0xd9c8b76543a210),(4624,15,0xd9c8b7654a3210),(4640,15,0xd9c8b765a43210),(4672,15,0xd9c8b76a543210),(4736,15,0xd9c8b7a6543210),(5121,15,0xd9cb876543210a),(5122,15,0xd9cb87654321a0),(5124,15,0xd9cb8765432a10),(5128,15,0xd9cb876543a210),(5136,15,0xd9cb87654a3210),(5152,15,0xd9cb8765a43210),(5184,15,0xd9cb876a543210),(5248,15,0xd9cb87a6543210),(6145,16,0xdba9876543210c),(6146,16,0xdba987654321c0),(6148,16,0xdba98765432c10),(6152,16,0xdba9876543c210),(6160,16,0xdba987654c3210),(6176,16,0xdba98765c43210),(6208,16,0xdba9876c543210),(6272,16,0xdba987c6543210),(6400,17,0xdba98c76543210),(6401,18,0xda987c6543210b),(6402,18,0xda987c654321b0),(6404,18,0xda987c65432b10),(6408,18,0xda987c6543b210),(6416,18,0xda987c654b3210),(6432,18,0xda987c65b43210),(6464,18,0xda987c6b543210),(6528,18,0xda987cb6543210),(6656,17,0xdba9c876543210),(6657,18,0xda98c76543210b),(6658,18,0xda98c7654321b0),(6660,18,0xda98c765432b10),(6664,18,0xda98c76543b210),(6672,18,0xda98c7654b3210),(6688,18,0xda98c765b43210),(6720,18,0xda98c76b543210),(6784,18,0xda98c7b6543210),(7168,17,0xdbac9876543210),(7169,18,0xda9c876543210b),(7170,18,0xda9c87654321b0),(7172,18,0xda9c8765432b10),(7176,18,0xda9c876543b210),(7184,18,0xda9c87654b3210)]

def c14_8_pre2e1 : List (ℕ × ℕ × ℕ) :=
  [(7200,18,0xda9c8765b43210),(7232,18,0xda9c876b543210),(7296,18,0xda9c87b6543210),(8449,15,0x9dc87b6543210a),(8450,15,0x9dc87b654321a0),(8452,15,0x9dc87b65432a10),(8456,15,0x9dc87b6543a210),(8464,15,0x9dc87b654a3210),(8480,15,0x9dc87b65a43210),(8512,15,0x9dc87b6a543210),(8576,15,0x9dc87ba6543210),(8705,15,0x9dc8b76543210a),(8706,15,0x9dc8b7654321a0),(8708,15,0x9dc8b765432a10),(8712,15,0x9dc8b76543a210),(8720,15,0x9dc8b7654a3210),(8736,15,0x9dc8b765a43210),(8768,15,0x9dc8b76a543210),(8832,15,0x9dc8b7a6543210),(9217,15,0x9dcb876543210a),(9218,15,0x9dcb87654321a0),(9220,15,0x9dcb8765432a10),(9224,15,0x9dcb876543a210),(9232,15,0x9dcb87654a3210),(9248,15,0x9dcb8765a43210),(9280,15,0x9dcb876a543210),(9344,15,0x9dcb87a6543210),(10241,16,0xbda9876543210c),(10242,16,0xbda987654321c0),(10244,16,0xbda98765432c10),(10248,16,0xbda9876543c210),(10256,16,0xbda987654c3210),(10272,16,0xbda98765c43210),(10304,16,0xbda9876c543210),(10368,16,0xbda987c6543210),(10496,17,0xbda98c76543210),(10497,18,0xad987c6543210b),(10498,18,0xad987c654321b0),(10500,18,0xad987c65432b10),(10504,18,0xad987c6543b210),(10512,18,0xad987c654b3210),(10528,18,0xad987c65b43210),(10560,18,0xad987c6b543210),(10624,18,0xad987cb6543210),(10752,17,0xbda9c876543210),(10753,18,0xad98c76543210b),(10754,18,0xad98c7654321b0),(10756,18,0xad98c765432b10),(10760,18,0xad98c76543b210),(10768,18,0xad98c7654b3210),(10784,18,0xad98c765b43210),(10816,18,0xad98c76b543210),(10880,18,0xad98c7b6543210),(11264,17,0xbdac9876543210),(11265,18,0xad9c876543210b),(11266,18,0xad9c87654321b0),(11268,18,0xad9c8765432b10),(11272,18,0xad9c876543b210),(11280,18,0xad9c87654b3210),(11296,18,0xad9c8765b43210),(11328,18,0xad9c876b543210),(11392,18,0xad9c87b6543210),(12289,16,0xbad9876543210c),(12290,16,0xbad987654321c0),(12292,16,0xbad98765432c10),(12296,16,0xbad9876543c210),(12304,16,0xbad987654c3210),(12320,16,0xbad98765c43210),(12352,16,0xbad9876c543210),(12416,16,0xbad987c6543210),(12544,17,0xbad98c76543210),(12545,18,0xa9d87c6543210b),(12546,18,0xa9d87c654321b0),(12548,18,0xa9d87c65432b10),(12552,18,0xa9d87c6543b210),(12560,18,0xa9d87c654b3210),(12576,18,0xa9d87c65b43210),(12608,18,0xa9d87c6b543210),(12672,18,0xa9d87cb6543210),(12800,17,0xbad9c876543210)]

def c14_8_pre2e2 : List (ℕ × ℕ × ℕ) :=
  [(12801,18,0xa9d8c76543210b),(12802,18,0xa9d8c7654321b0),(12804,18,0xa9d8c765432b10),(12808,18,0xa9d8c76543b210),(12816,18,0xa9d8c7654b3210),(12832,18,0xa9d8c765b43210),(12864,18,0xa9d8c76b543210),(12928,18,0xa9d8c7b6543210),(13312,17,0xbadc9876543210),(13313,18,0xa9dc876543210b),(13314,18,0xa9dc87654321b0),(13316,18,0xa9dc8765432b10),(13320,18,0xa9dc876543b210),(13328,18,0xa9dc87654b3210),(13344,18,0xa9dc8765b43210),(13376,18,0xa9dc876b543210),(13440,18,0xa9dc87b6543210),(14336,19,0xdcba9876543210),(14337,20,0xcba9876543210d),(14338,20,0xcba987654321d0),(14340,20,0xcba98765432d10),(14344,20,0xcba9876543d210),(14352,20,0xcba987654d3210),(14368,20,0xcba98765d43210),(14400,20,0xcba9876d543210),(14464,20,0xcba987d6543210),(14592,21,0xcba98d76543210),(14593,22,0xba987d6543210c),(14594,22,0xba987d654321c0),(14596,22,0xba987d65432c10),(14600,22,0xba987d6543c210),(14608,22,0xba987d654c3210),(14624,22,0xba987d65c43210),(14656,22,0xba987d6c543210),(14720,22,0xba987dc6543210),(14848,21,0xcba9d876543210),(14849,22,0xba98d76543210c),(14850,22,0xba98d7654321c0),(14852,22,0xba98d765432c10),(14856,22,0xba98d76543c210),(14864,22,0xba98d7654c3210),(14880,22,0xba98d765c43210),(14912,22,0xba98d76c543210),(14976,22,0xba98d7c6543210),(15360,21,0xcbad9876543210),(15361,22,0xba9d876543210c),(15362,22,0xba9d87654321c0),(15364,22,0xba9d8765432c10),(15368,22,0xba9d876543c210),(15376,22,0xba9d87654c3210),(15392,22,0xba9d8765c43210),(15424,22,0xba9d876c543210),(15488,22,0xba9d87c6543210)]

def c14_8_pre3e0 : List (ℕ × ℕ × ℕ) :=
  [(2177,23,0xdc9876b543210a),(2178,23,0xdc9876b54321a0),(2180,23,0xdc9876b5432a10),(2184,23,0xdc9876b543a210),(2192,23,0xdc9876b54a3210),(2208,23,0xdc9876b5a43210),(2240,23,0xdc9876ba543210),(2305,23,0xdc987b6543210a),(2306,23,0xdc987b654321a0),(2308,23,0xdc987b65432a10),(2312,23,0xdc987b6543a210),(2320,23,0xdc987b654a3210),(2336,23,0xdc987b65a43210),(2368,23,0xdc987b6a543210),(2561,23,0xdc98b76543210a),(2562,23,0xdc98b7654321a0),(2564,23,0xdc98b765432a10),(2568,23,0xdc98b76543a210),(2576,23,0xdc98b7654a3210),(2592,23,0xdc98b765a43210),(2624,23,0xdc98b76a543210),(4225,23,0xd9c876b543210a),(4226,23,0xd9c876b54321a0),(4228,23,0xd9c876b5432a10),(4232,23,0xd9c876b543a210),(4240,23,0xd9c876b54a3210),(4256,23,0xd9c876b5a43210),(4288,23,0xd9c876ba543210),(4353,23,0xd9c87b6543210a),(4354,23,0xd9c87b654321a0),(4356,23,0xd9c87b65432a10),(4360,23,0xd9c87b6543a210),(4368,23,0xd9c87b654a3210),(4384,23,0xd9c87b65a43210),(4416,23,0xd9c87b6a543210),(4609,23,0xd9c8b76543210a),(4610,23,0xd9c8b7654321a0),(4612,23,0xd9c8b765432a10),(4616,23,0xd9c8b76543a210),(4624,23,0xd9c8b7654a3210),(4640,23,0xd9c8b765a43210),(4672,23,0xd9c8b76a543210),(6145,24,0xdba9876543210c),(6146,24,0xdba987654321c0),(6148,24,0xdba98765432c10),(6152,24,0xdba9876543c210),(6160,24,0xdba987654c3210),(6176,24,0xdba98765c43210),(6208,24,0xdba9876c543210),(6272,25,0xdba987c6543210),(6273,26,0xda9876c543210b),(6274,26,0xda9876c54321b0),(6276,26,0xda9876c5432b10),(6280,26,0xda9876c543b210),(6288,26,0xda9876c54b3210),(6304,26,0xda9876c5b43210),(6336,26,0xda9876cb543210),(6400,25,0xdba98c76543210),(6401,26,0xda987c6543210b),(6402,26,0xda987c654321b0),(6404,26,0xda987c65432b10),(6408,26,0xda987c6543b210),(6416,26,0xda987c654b3210),(6432,26,0xda987c65b43210),(6464,26,0xda987c6b543210),(6656,25,0xdba9c876543210),(6657,26,0xda98c76543210b),(6658,26,0xda98c7654321b0),(6660,26,0xda98c765432b10),(6664,26,0xda98c76543b210),(6672,26,0xda98c7654b3210),(6688,26,0xda98c765b43210),(6720,26,0xda98c76b543210),(7168,27,0xdbac9876543210),(8321,23,0x9dc876b543210a),(8322,23,0x9dc876b54321a0),(8324,23,0x9dc876b5432a10),(8328,23,0x9dc876b543a210),(8336,23,0x9dc876b54a3210),(8352,23,0x9dc876b5a43210)]

def c14_8_pre3e1 : List (ℕ × ℕ × ℕ) :=
  [(8384,23,0x9dc876ba543210),(8449,23,0x9dc87b6543210a),(8450,23,0x9dc87b654321a0),(8452,23,0x9dc87b65432a10),(8456,23,0x9dc87b6543a210),(8464,23,0x9dc87b654a3210),(8480,23,0x9dc87b65a43210),(8512,23,0x9dc87b6a543210),(8705,23,0x9dc8b76543210a),(8706,23,0x9dc8b7654321a0),(8708,23,0x9dc8b765432a10),(8712,23,0x9dc8b76543a210),(8720,23,0x9dc8b7654a3210),(8736,23,0x9dc8b765a43210),(8768,23,0x9dc8b76a543210),(10241,24,0xbda9876543210c),(10242,24,0xbda987654321c0),(10244,24,0xbda98765432c10),(10248,24,0xbda9876543c210),(10256,24,0xbda987654c3210),(10272,24,0xbda98765c43210),(10304,24,0xbda9876c543210),(10368,25,0xbda987c6543210),(10369,26,0xad9876c543210b),(10370,26,0xad9876c54321b0),(10372,26,0xad9876c5432b10),(10376,26,0xad9876c543b210),(10384,26,0xad9876c54b3210),(10400,26,0xad9876c5b43210),(10432,26,0xad9876cb543210),(10496,25,0xbda98c76543210),(10497,26,0xad987c6543210b),(10498,26,0xad987c654321b0),(10500,26,0xad987c65432b10),(10504,26,0xad987c6543b210),(10512,26,0xad987c654b3210),(10528,26,0xad987c65b43210),(10560,26,0xad987c6b543210),(10752,25,0xbda9c876543210),(10753,26,0xad98c76543210b),(10754,26,0xad98c7654321b0),(10756,26,0xad98c765432b10),(10760,26,0xad98c76543b210),(10768,26,0xad98c7654b3210),(10784,26,0xad98c765b43210),(10816,26,0xad98c76b543210),(11264,27,0xbdac9876543210),(12289,24,0xbad9876543210c),(12290,24,0xbad987654321c0),(12292,24,0xbad98765432c10),(12296,24,0xbad9876543c210),(12304,24,0xbad987654c3210),(12320,24,0xbad98765c43210),(12352,24,0xbad9876c543210),(12416,25,0xbad987c6543210),(12417,26,0xa9d876c543210b),(12418,26,0xa9d876c54321b0),(12420,26,0xa9d876c5432b10),(12424,26,0xa9d876c543b210),(12432,26,0xa9d876c54b3210),(12448,26,0xa9d876c5b43210),(12480,26,0xa9d876cb543210),(12544,25,0xbad98c76543210),(12545,26,0xa9d87c6543210b),(12546,26,0xa9d87c654321b0),(12548,26,0xa9d87c65432b10),(12552,26,0xa9d87c6543b210),(12560,26,0xa9d87c654b3210),(12576,26,0xa9d87c65b43210),(12608,26,0xa9d87c6b543210),(12800,25,0xbad9c876543210),(12801,26,0xa9d8c76543210b),(12802,26,0xa9d8c7654321b0),(12804,26,0xa9d8c765432b10),(12808,26,0xa9d8c76543b210),(12816,26,0xa9d8c7654b3210),(12832,26,0xa9d8c765b43210),(12864,26,0xa9d8c76b543210),(13312,27,0xbadc9876543210),(14336,28,0xdcba9876543210)]

def c14_8_pre3e2 : List (ℕ × ℕ × ℕ) :=
  [(14337,29,0xcba9876543210d),(14338,29,0xcba987654321d0),(14340,29,0xcba98765432d10),(14344,29,0xcba9876543d210),(14352,29,0xcba987654d3210),(14368,29,0xcba98765d43210),(14400,29,0xcba9876d543210),(14464,30,0xcba987d6543210),(14465,31,0xba9876d543210c),(14466,31,0xba9876d54321c0),(14468,31,0xba9876d5432c10),(14472,31,0xba9876d543c210),(14480,31,0xba9876d54c3210),(14496,31,0xba9876d5c43210),(14528,31,0xba9876dc543210),(14592,30,0xcba98d76543210),(14593,31,0xba987d6543210c),(14594,31,0xba987d654321c0),(14596,31,0xba987d65432c10),(14600,31,0xba987d6543c210),(14608,31,0xba987d654c3210),(14624,31,0xba987d65c43210),(14656,31,0xba987d6c543210),(14848,30,0xcba9d876543210),(14849,31,0xba98d76543210c),(14850,31,0xba98d7654321c0),(14852,31,0xba98d765432c10),(14856,31,0xba98d76543c210),(14864,31,0xba98d7654c3210),(14880,31,0xba98d765c43210),(14912,31,0xba98d76c543210),(15360,32,0xcbad9876543210)]

def c14_8_pre4e0 : List (ℕ × ℕ × ℕ) :=
  [(4353,33,0xda987c6543210b),(4354,33,0xda987c654321b0),(4356,33,0xda987c65432b10),(4360,33,0xda987c6543b210),(4368,33,0xda987c654b3210),(4384,33,0xda987c65b43210),(4416,33,0xda987c6b543210),(4480,33,0xda987cb6543210),(4609,33,0xda98c76543210b),(4610,33,0xda98c7654321b0),(4612,33,0xda98c765432b10),(4616,33,0xda98c76543b210),(4624,33,0xda98c7654b3210),(4640,33,0xda98c765b43210),(4672,33,0xda98c76b543210),(4736,33,0xda98c7b6543210),(5121,33,0xda9c876543210b),(5122,33,0xda9c87654321b0),(5124,33,0xda9c8765432b10),(5128,33,0xda9c876543b210),(5136,33,0xda9c87654b3210),(5152,33,0xda9c8765b43210),(5184,33,0xda9c876b543210),(5248,33,0xda9c87b6543210),(6145,33,0xdac9876543210b),(6146,33,0xdac987654321b0),(6148,33,0xdac98765432b10),(6152,33,0xdac9876543b210),(6160,33,0xdac987654b3210),(6176,33,0xdac98765b43210),(6208,33,0xdac9876b543210),(6272,33,0xdac987b6543210),(8449,33,0xad987c6543210b),(8450,33,0xad987c654321b0),(8452,33,0xad987c65432b10),(8456,33,0xad987c6543b210),(8464,33,0xad987c654b3210),(8480,33,0xad987c65b43210),(8512,33,0xad987c6b543210),(8576,33,0xad987cb6543210),(8705,33,0xad98c76543210b),(8706,33,0xad98c7654321b0),(8708,33,0xad98c765432b10),(8712,33,0xad98c76543b210),(8720,33,0xad98c7654b3210),(8736,33,0xad98c765b43210),(8768,33,0xad98c76b543210),(8832,33,0xad98c7b6543210),(9217,33,0xad9c876543210b),(9218,33,0xad9c87654321b0),(9220,33,0xad9c8765432b10),(9224,33,0xad9c876543b210),(9232,33,0xad9c87654b3210),(9248,33,0xad9c8765b43210),(9280,33,0xad9c876b543210),(9344,33,0xad9c87b6543210),(10241,33,0xadc9876543210b),(10242,33,0xadc987654321b0),(10244,33,0xadc98765432b10),(10248,33,0xadc9876543b210),(10256,33,0xadc987654b3210),(10272,33,0xadc98765b43210),(10304,33,0xadc9876b543210),(10368,33,0xadc987b6543210),(12289,34,0xcba9876543210d),(12290,34,0xcba987654321d0),(12292,34,0xcba98765432d10),(12296,34,0xcba9876543d210),(12304,34,0xcba987654d3210),(12320,34,0xcba98765d43210),(12352,34,0xcba9876d543210),(12416,34,0xcba987d6543210),(12544,35,0xcba98d76543210),(12545,36,0xba987d6543210c),(12546,36,0xba987d654321c0),(12548,36,0xba987d65432c10),(12552,36,0xba987d6543c210),(12560,36,0xba987d654c3210),(12576,36,0xba987d65c43210),(12608,36,0xba987d6c543210)]

def c14_8_pre4e1 : List (ℕ × ℕ × ℕ) :=
  [(12672,36,0xba987dc6543210),(12800,35,0xcba9d876543210),(12801,36,0xba98d76543210c),(12802,36,0xba98d7654321c0),(12804,36,0xba98d765432c10),(12808,36,0xba98d76543c210),(12816,36,0xba98d7654c3210),(12832,36,0xba98d765c43210),(12864,36,0xba98d76c543210),(12928,36,0xba98d7c6543210),(13312,35,0xcbad9876543210),(13313,36,0xba9d876543210c),(13314,36,0xba9d87654321c0),(13316,36,0xba9d8765432c10),(13320,36,0xba9d876543c210),(13328,36,0xba9d87654c3210),(13344,36,0xba9d8765c43210),(13376,36,0xba9d876c543210),(13440,36,0xba9d87c6543210),(14336,35,0xcbda9876543210),(14337,36,0xbad9876543210c),(14338,36,0xbad987654321c0),(14340,36,0xbad98765432c10),(14344,36,0xbad9876543c210),(14352,36,0xbad987654c3210),(14368,36,0xbad98765c43210),(14400,36,0xbad9876c543210),(14464,36,0xbad987c6543210)]

def c14_8_pre5e0 : List (ℕ × ℕ × ℕ) :=
  [(4225,37,0xda9876c543210b),(4226,37,0xda9876c54321b0),(4228,37,0xda9876c5432b10),(4232,37,0xda9876c543b210),(4240,37,0xda9876c54b3210),(4256,37,0xda9876c5b43210),(4288,37,0xda9876cb543210),(4353,37,0xda987c6543210b),(4354,37,0xda987c654321b0),(4356,37,0xda987c65432b10),(4360,37,0xda987c6543b210),(4368,37,0xda987c654b3210),(4384,37,0xda987c65b43210),(4416,37,0xda987c6b543210),(4609,37,0xda98c76543210b),(4610,37,0xda98c7654321b0),(4612,37,0xda98c765432b10),(4616,37,0xda98c76543b210),(4624,37,0xda98c7654b3210),(4640,37,0xda98c765b43210),(4672,37,0xda98c76b543210),(5121,37,0xda9c876543210b),(5122,37,0xda9c87654321b0),(5124,37,0xda9c8765432b10),(5128,37,0xda9c876543b210),(5136,37,0xda9c87654b3210),(5152,37,0xda9c8765b43210),(5184,37,0xda9c876b543210),(8321,37,0xad9876c543210b),(8322,37,0xad9876c54321b0),(8324,37,0xad9876c5432b10),(8328,37,0xad9876c543b210),(8336,37,0xad9876c54b3210),(8352,37,0xad9876c5b43210),(8384,37,0xad9876cb543210),(8449,37,0xad987c6543210b),(8450,37,0xad987c654321b0),(8452,37,0xad987c65432b10),(8456,37,0xad987c6543b210),(8464,37,0xad987c654b3210),(8480,37,0xad987c65b43210),(8512,37,0xad987c6b543210),(8705,37,0xad98c76543210b),(8706,37,0xad98c7654321b0),(8708,37,0xad98c765432b10),(8712,37,0xad98c76543b210),(8720,37,0xad98c7654b3210),(8736,37,0xad98c765b43210),(8768,37,0xad98c76b543210),(9217,37,0xad9c876543210b),(9218,37,0xad9c87654321b0),(9220,37,0xad9c8765432b10),(9224,37,0xad9c876543b210),(9232,37,0xad9c87654b3210),(9248,37,0xad9c8765b43210),(9280,37,0xad9c876b543210),(12289,38,0xcba9876543210d),(12290,38,0xcba987654321d0),(12292,38,0xcba98765432d10),(12296,38,0xcba9876543d210),(12304,38,0xcba987654d3210),(12320,38,0xcba98765d43210),(12352,38,0xcba9876d543210),(12416,39,0xcba987d6543210),(12417,40,0xba9876d543210c),(12418,40,0xba9876d54321c0),(12420,40,0xba9876d5432c10),(12424,40,0xba9876d543c210),(12432,40,0xba9876d54c3210),(12448,40,0xba9876d5c43210),(12480,40,0xba9876dc543210),(12544,39,0xcba98d76543210),(12545,40,0xba987d6543210c),(12546,40,0xba987d654321c0),(12548,40,0xba987d65432c10),(12552,40,0xba987d6543c210),(12560,40,0xba987d654c3210),(12576,40,0xba987d65c43210),(12608,40,0xba987d6c543210),(12800,39,0xcba9d876543210)]

def c14_8_pre5e1 : List (ℕ × ℕ × ℕ) :=
  [(12801,40,0xba98d76543210c),(12802,40,0xba98d7654321c0),(12804,40,0xba98d765432c10),(12808,40,0xba98d76543c210),(12816,40,0xba98d7654c3210),(12832,40,0xba98d765c43210),(12864,40,0xba98d76c543210),(13312,39,0xcbad9876543210),(13313,40,0xba9d876543210c),(13314,40,0xba9d87654321c0),(13316,40,0xba9d8765432c10),(13320,40,0xba9d876543c210),(13328,40,0xba9d87654c3210),(13344,40,0xba9d8765c43210),(13376,40,0xba9d876c543210),(14336,41,0xcbda9876543210)]

def c14_8_pre6e0 : List (ℕ × ℕ × ℕ) :=
  [(8449,42,0xba987d6543210c),(8450,42,0xba987d654321c0),(8452,42,0xba987d65432c10),(8456,42,0xba987d6543c210),(8464,42,0xba987d654c3210),(8480,42,0xba987d65c43210),(8512,42,0xba987d6c543210),(8576,42,0xba987dc6543210),(8705,42,0xba98d76543210c),(8706,42,0xba98d7654321c0),(8708,42,0xba98d765432c10),(8712,42,0xba98d76543c210),(8720,42,0xba98d7654c3210),(8736,42,0xba98d765c43210),(8768,42,0xba98d76c543210),(8832,42,0xba98d7c6543210),(9217,42,0xba9d876543210c),(9218,42,0xba9d87654321c0),(9220,42,0xba9d8765432c10),(9224,42,0xba9d876543c210),(9232,42,0xba9d87654c3210),(9248,42,0xba9d8765c43210),(9280,42,0xba9d876c543210),(9344,42,0xba9d87c6543210),(10241,42,0xbad9876543210c),(10242,42,0xbad987654321c0),(10244,42,0xbad98765432c10),(10248,42,0xbad9876543c210),(10256,42,0xbad987654c3210),(10272,42,0xbad98765c43210),(10304,42,0xbad9876c543210),(10368,42,0xbad987c6543210),(12289,42,0xbda9876543210c),(12290,42,0xbda987654321c0),(12292,42,0xbda98765432c10),(12296,42,0xbda9876543c210),(12304,42,0xbda987654c3210),(12320,42,0xbda98765c43210),(12352,42,0xbda9876c543210),(12416,42,0xbda987c6543210)]

def c14_8_pre7e0 : List (ℕ × ℕ × ℕ) :=
  [(8321,43,0xba9876d543210c),(8322,43,0xba9876d54321c0),(8324,43,0xba9876d5432c10),(8328,43,0xba9876d543c210),(8336,43,0xba9876d54c3210),(8352,43,0xba9876d5c43210),(8384,43,0xba9876dc543210),(8449,43,0xba987d6543210c),(8450,43,0xba987d654321c0),(8452,43,0xba987d65432c10),(8456,43,0xba987d6543c210),(8464,43,0xba987d654c3210),(8480,43,0xba987d65c43210),(8512,43,0xba987d6c543210),(8705,43,0xba98d76543210c),(8706,43,0xba98d7654321c0),(8708,43,0xba98d765432c10),(8712,43,0xba98d76543c210),(8720,43,0xba98d7654c3210),(8736,43,0xba98d765c43210),(8768,43,0xba98d76c543210),(9217,43,0xba9d876543210c),(9218,43,0xba9d87654321c0),(9220,43,0xba9d8765432c10),(9224,43,0xba9d876543c210),(9232,43,0xba9d87654c3210),(9248,43,0xba9d8765c43210),(9280,43,0xba9d876c543210),(10241,43,0xbad9876543210c),(10242,43,0xbad987654321c0),(10244,43,0xbad98765432c10),(10248,43,0xbad9876543c210),(10256,43,0xbad987654c3210),(10272,43,0xbad98765c43210),(10304,43,0xbad9876c543210)]

def c14_8_start0 : List (ℕ × ℕ × ℕ) :=
  [(255,0,0xdcba9876543210),(383,0,0xdcba9786543210),(447,0,0xdcba9768543210),(479,0,0xdcba9765843210),(495,0,0xdcba9765483210),(503,0,0xdcba9765438210),(507,0,0xdcba9765432810),(509,0,0xdcba9765432180),(510,0,0xdcba9765432108),(639,0,0xdcba7986543210),(703,0,0xdcba7968543210),(735,0,0xdcba7965843210),(751,0,0xdcba7965483210),(759,0,0xdcba7965438210),(763,0,0xdcba7965432810),(765,0,0xdcba7965432180),(766,0,0xdcba7965432108),(831,0,0xdcba7698543210),(863,0,0xdcba7695843210),(879,0,0xdcba7695483210),(887,0,0xdcba7695438210),(891,0,0xdcba7695432810),(893,0,0xdcba7695432180),(894,0,0xdcba7695432108),(927,0,0xdcba7659843210),(943,0,0xdcba7659483210),(951,0,0xdcba7659438210),(955,0,0xdcba7659432810),(957,0,0xdcba7659432180),(958,0,0xdcba7659432108),(975,0,0xdcba7654983210),(983,0,0xdcba7654938210),(987,0,0xdcba7654932810),(989,0,0xdcba7654932180),(990,0,0xdcba7654932108),(999,0,0xdcba7654398210),(1003,0,0xdcba7654392810),(1005,0,0xdcba7654392180),(1006,0,0xdcba7654392108),(1011,0,0xdcba7654329810),(1013,0,0xdcba7654329180),(1014,0,0xdcba7654329108),(1017,0,0xdcba7654321980),(1018,0,0xdcba7654321908),(1020,0,0xdcba7654321098),(1151,0,0xdcb7a986543210),(1215,0,0xdcb7a968543210),(1247,0,0xdcb7a965843210),(1263,0,0xdcb7a965483210),(1271,0,0xdcb7a965438210),(1275,0,0xdcb7a965432810),(1277,0,0xdcb7a965432180),(1278,0,0xdcb7a965432108),(1343,0,0xdcb7a698543210),(1375,0,0xdcb7a695843210),(1391,0,0xdcb7a695483210),(1399,0,0xdcb7a695438210),(1403,0,0xdcb7a695432810),(1405,0,0xdcb7a695432180),(1406,0,0xdcb7a695432108),(1439,0,0xdcb7a659843210),(1455,0,0xdcb7a659483210),(1463,0,0xdcb7a659438210),(1467,0,0xdcb7a659432810),(1469,0,0xdcb7a659432180),(1470,0,0xdcb7a659432108),(1487,0,0xdcb7a654983210),(1495,0,0xdcb7a654938210),(1499,0,0xdcb7a654932810),(1501,0,0xdcb7a654932180),(1502,0,0xdcb7a654932108),(1511,0,0xdcb7a654398210),(1515,0,0xdcb7a654392810),(1517,0,0xdcb7a654392180),(1518,0,0xdcb7a654392108),(1523,0,0xdcb7a654329810),(1525,0,0xdcb7a654329180),(1526,0,0xdcb7a654329108),(1529,0,0xdcb7a654321980),(1530,0,0xdcb7a654321908)]

def c14_8_start1 : List (ℕ × ℕ × ℕ) :=
  [(1532,0,0xdcb7a654321098),(1599,0,0xdcb76a98543210),(1631,0,0xdcb76a95843210),(1647,0,0xdcb76a95483210),(1655,0,0xdcb76a95438210),(1659,0,0xdcb76a95432810),(1661,0,0xdcb76a95432180),(1662,0,0xdcb76a95432108),(1695,0,0xdcb76a59843210),(1711,0,0xdcb76a59483210),(1719,0,0xdcb76a59438210),(1723,0,0xdcb76a59432810),(1725,0,0xdcb76a59432180),(1726,0,0xdcb76a59432108),(1743,0,0xdcb76a54983210),(1751,0,0xdcb76a54938210),(1755,0,0xdcb76a54932810),(1757,0,0xdcb76a54932180),(1758,0,0xdcb76a54932108),(1767,0,0xdcb76a54398210),(1771,0,0xdcb76a54392810),(1773,0,0xdcb76a54392180),(1774,0,0xdcb76a54392108),(1779,0,0xdcb76a54329810),(1781,0,0xdcb76a54329180),(1782,0,0xdcb76a54329108),(1785,0,0xdcb76a54321980),(1786,0,0xdcb76a54321908),(1788,0,0xdcb76a54321098),(1823,0,0xdcb765a9843210),(1839,0,0xdcb765a9483210),(1847,0,0xdcb765a9438210),(1851,0,0xdcb765a9432810),(1853,0,0xdcb765a9432180),(1854,0,0xdcb765a9432108),(1871,0,0xdcb765a4983210),(1879,0,0xdcb765a4938210),(1883,0,0xdcb765a4932810),(1885,0,0xdcb765a4932180),(1886,0,0xdcb765a4932108),(1895,0,0xdcb765a4398210),(1899,0,0xdcb765a4392810),(1901,0,0xdcb765a4392180),(1902,0,0xdcb765a4392108),(1907,0,0xdcb765a4329810),(1909,0,0xdcb765a4329180),(1910,0,0xdcb765a4329108),(1913,0,0xdcb765a4321980),(1914,0,0xdcb765a4321908),(1916,0,0xdcb765a4321098),(1935,0,0xdcb7654a983210),(1943,0,0xdcb7654a938210),(1947,0,0xdcb7654a932810),(1949,0,0xdcb7654a932180),(1950,0,0xdcb7654a932108),(1959,0,0xdcb7654a398210),(1963,0,0xdcb7654a392810),(1965,0,0xdcb7654a392180),(1966,0,0xdcb7654a392108),(1971,0,0xdcb7654a329810),(1973,0,0xdcb7654a329180),(1974,0,0xdcb7654a329108),(1977,0,0xdcb7654a321980),(1978,0,0xdcb7654a321908),(1980,0,0xdcb7654a321098),(1991,0,0xdcb76543a98210),(1995,0,0xdcb76543a92810),(1997,0,0xdcb76543a92180),(1998,0,0xdcb76543a92108),(2003,0,0xdcb76543a29810),(2005,0,0xdcb76543a29180),(2006,0,0xdcb76543a29108),(2009,0,0xdcb76543a21980),(2010,0,0xdcb76543a21908),(2012,0,0xdcb76543a21098),(2019,0,0xdcb765432a9810),(2021,0,0xdcb765432a9180),(2022,0,0xdcb765432a9108),(2025,0,0xdcb765432a1980),(2026,0,0xdcb765432a1908)]

def c14_8_start2 : List (ℕ × ℕ × ℕ) :=
  [(2028,0,0xdcb765432a1098),(2033,0,0xdcb7654321a980),(2034,0,0xdcb7654321a908),(2036,0,0xdcb7654321a098),(2040,0,0xdcb76543210a98),(2175,0,0xdc7ba986543210),(2239,0,0xdc7ba968543210),(2271,0,0xdc7ba965843210),(2287,0,0xdc7ba965483210),(2295,0,0xdc7ba965438210),(2299,0,0xdc7ba965432810),(2301,0,0xdc7ba965432180),(2302,0,0xdc7ba965432108),(2367,0,0xdc7ba698543210),(2399,0,0xdc7ba695843210),(2415,0,0xdc7ba695483210),(2423,0,0xdc7ba695438210),(2427,0,0xdc7ba695432810),(2429,0,0xdc7ba695432180),(2430,0,0xdc7ba695432108),(2463,0,0xdc7ba659843210),(2479,0,0xdc7ba659483210),(2487,0,0xdc7ba659438210),(2491,0,0xdc7ba659432810),(2493,0,0xdc7ba659432180),(2494,0,0xdc7ba659432108),(2511,0,0xdc7ba654983210),(2519,0,0xdc7ba654938210),(2523,0,0xdc7ba654932810),(2525,0,0xdc7ba654932180),(2526,0,0xdc7ba654932108),(2535,0,0xdc7ba654398210),(2539,0,0xdc7ba654392810),(2541,0,0xdc7ba654392180),(2542,0,0xdc7ba654392108),(2547,0,0xdc7ba654329810),(2549,0,0xdc7ba654329180),(2550,0,0xdc7ba654329108),(2553,0,0xdc7ba654321980),(2554,0,0xdc7ba654321908),(2556,0,0xdc7ba654321098),(2623,0,0xdc7b6a98543210),(2655,0,0xdc7b6a95843210),(2671,0,0xdc7b6a95483210),(2679,0,0xdc7b6a95438210),(2683,0,0xdc7b6a95432810),(2685,0,0xdc7b6a95432180),(2686,0,0xdc7b6a95432108),(2719,0,0xdc7b6a59843210),(2735,0,0xdc7b6a59483210),(2743,0,0xdc7b6a59438210),(2747,0,0xdc7b6a59432810),(2749,0,0xdc7b6a59432180),(2750,0,0xdc7b6a59432108),(2767,0,0xdc7b6a54983210),(2775,0,0xdc7b6a54938210),(2779,0,0xdc7b6a54932810),(2781,0,0xdc7b6a54932180),(2782,0,0xdc7b6a54932108),(2791,0,0xdc7b6a54398210),(2795,0,0xdc7b6a54392810),(2797,0,0xdc7b6a54392180),(2798,0,0xdc7b6a54392108),(2803,0,0xdc7b6a54329810),(2805,0,0xdc7b6a54329180),(2806,0,0xdc7b6a54329108),(2809,0,0xdc7b6a54321980),(2810,0,0xdc7b6a54321908),(2812,0,0xdc7b6a54321098),(2847,0,0xdc7b65a9843210),(2863,0,0xdc7b65a9483210),(2871,0,0xdc7b65a9438210),(2875,0,0xdc7b65a9432810),(2877,0,0xdc7b65a9432180),(2878,0,0xdc7b65a9432108),(2895,0,0xdc7b65a4983210),(2903,0,0xdc7b65a4938210),(2907,0,0xdc7b65a4932810),(2909,0,0xdc7b65a4932180),(2910,0,0xdc7b65a4932108)]

def c14_8_start3 : List (ℕ × ℕ × ℕ) :=
  [(2919,0,0xdc7b65a4398210),(2923,0,0xdc7b65a4392810),(2925,0,0xdc7b65a4392180),(2926,0,0xdc7b65a4392108),(2931,0,0xdc7b65a4329810),(2933,0,0xdc7b65a4329180),(2934,0,0xdc7b65a4329108),(2937,0,0xdc7b65a4321980),(2938,0,0xdc7b65a4321908),(2940,0,0xdc7b65a4321098),(2959,0,0xdc7b654a983210),(2967,0,0xdc7b654a938210),(2971,0,0xdc7b654a932810),(2973,0,0xdc7b654a932180),(2974,0,0xdc7b654a932108),(2983,0,0xdc7b654a398210),(2987,0,0xdc7b654a392810),(2989,0,0xdc7b654a392180),(2990,0,0xdc7b654a392108),(2995,0,0xdc7b654a329810),(2997,0,0xdc7b654a329180),(2998,0,0xdc7b654a329108),(3001,0,0xdc7b654a321980),(3002,0,0xdc7b654a321908),(3004,0,0xdc7b654a321098),(3015,0,0xdc7b6543a98210),(3019,0,0xdc7b6543a92810),(3021,0,0xdc7b6543a92180),(3022,0,0xdc7b6543a92108),(3027,0,0xdc7b6543a29810),(3029,0,0xdc7b6543a29180),(3030,0,0xdc7b6543a29108),(3033,0,0xdc7b6543a21980),(3034,0,0xdc7b6543a21908),(3036,0,0xdc7b6543a21098),(3043,0,0xdc7b65432a9810),(3045,0,0xdc7b65432a9180),(3046,0,0xdc7b65432a9108),(3049,0,0xdc7b65432a1980),(3050,0,0xdc7b65432a1908),(3052,0,0xdc7b65432a1098),(3057,0,0xdc7b654321a980),(3058,0,0xdc7b654321a908),(3060,0,0xdc7b654321a098),(3064,0,0xdc7b6543210a98),(3135,0,0xdc76ba98543210),(3167,0,0xdc76ba95843210),(3183,0,0xdc76ba95483210),(3191,0,0xdc76ba95438210),(3195,0,0xdc76ba95432810),(3197,0,0xdc76ba95432180),(3198,0,0xdc76ba95432108),(3231,0,0xdc76ba59843210),(3247,0,0xdc76ba59483210),(3255,0,0xdc76ba59438210),(3259,0,0xdc76ba59432810),(3261,0,0xdc76ba59432180),(3262,0,0xdc76ba59432108),(3279,0,0xdc76ba54983210),(3287,0,0xdc76ba54938210),(3291,0,0xdc76ba54932810),(3293,0,0xdc76ba54932180),(3294,0,0xdc76ba54932108),(3303,0,0xdc76ba54398210),(3307,0,0xdc76ba54392810),(3309,0,0xdc76ba54392180),(3310,0,0xdc76ba54392108),(3315,0,0xdc76ba54329810),(3317,0,0xdc76ba54329180),(3318,0,0xdc76ba54329108),(3321,0,0xdc76ba54321980),(3322,0,0xdc76ba54321908),(3324,0,0xdc76ba54321098),(3359,0,0xdc76b5a9843210),(3375,0,0xdc76b5a9483210),(3383,0,0xdc76b5a9438210),(3387,0,0xdc76b5a9432810),(3389,0,0xdc76b5a9432180),(3390,0,0xdc76b5a9432108),(3407,0,0xdc76b5a4983210)]

def c14_8_start4 : List (ℕ × ℕ × ℕ) :=
  [(3415,0,0xdc76b5a4938210),(3419,0,0xdc76b5a4932810),(3421,0,0xdc76b5a4932180),(3422,0,0xdc76b5a4932108),(3431,0,0xdc76b5a4398210),(3435,0,0xdc76b5a4392810),(3437,0,0xdc76b5a4392180),(3438,0,0xdc76b5a4392108),(3443,0,0xdc76b5a4329810),(3445,0,0xdc76b5a4329180),(3446,0,0xdc76b5a4329108),(3449,0,0xdc76b5a4321980),(3450,0,0xdc76b5a4321908),(3452,0,0xdc76b5a4321098),(3471,0,0xdc76b54a983210),(3479,0,0xdc76b54a938210),(3483,0,0xdc76b54a932810),(3485,0,0xdc76b54a932180),(3486,0,0xdc76b54a932108),(3495,0,0xdc76b54a398210),(3499,0,0xdc76b54a392810),(3501,0,0xdc76b54a392180),(3502,0,0xdc76b54a392108),(3507,0,0xdc76b54a329810),(3509,0,0xdc76b54a329180),(3510,0,0xdc76b54a329108),(3513,0,0xdc76b54a321980),(3514,0,0xdc76b54a321908),(3516,0,0xdc76b54a321098),(3527,0,0xdc76b543a98210),(3531,0,0xdc76b543a92810),(3533,0,0xdc76b543a92180),(3534,0,0xdc76b543a92108),(3539,0,0xdc76b543a29810),(3541,0,0xdc76b543a29180),(3542,0,0xdc76b543a29108),(3545,0,0xdc76b543a21980),(3546,0,0xdc76b543a21908),(3548,0,0xdc76b543a21098),(3555,0,0xdc76b5432a9810),(3557,0,0xdc76b5432a9180),(3558,0,0xdc76b5432a9108),(3561,0,0xdc76b5432a1980),(3562,0,0xdc76b5432a1908),(3564,0,0xdc76b5432a1098),(3569,0,0xdc76b54321a980),(3570,0,0xdc76b54321a908),(3572,0,0xdc76b54321a098),(3576,0,0xdc76b543210a98),(3615,0,0xdc765ba9843210),(3631,0,0xdc765ba9483210),(3639,0,0xdc765ba9438210),(3643,0,0xdc765ba9432810),(3645,0,0xdc765ba9432180),(3646,0,0xdc765ba9432108),(3663,0,0xdc765ba4983210),(3671,0,0xdc765ba4938210),(3675,0,0xdc765ba4932810),(3677,0,0xdc765ba4932180),(3678,0,0xdc765ba4932108),(3687,0,0xdc765ba4398210),(3691,0,0xdc765ba4392810),(3693,0,0xdc765ba4392180),(3694,0,0xdc765ba4392108),(3699,0,0xdc765ba4329810),(3701,0,0xdc765ba4329180),(3702,0,0xdc765ba4329108),(3705,0,0xdc765ba4321980),(3706,0,0xdc765ba4321908),(3708,0,0xdc765ba4321098),(3727,0,0xdc765b4a983210),(3735,0,0xdc765b4a938210),(3739,0,0xdc765b4a932810),(3741,0,0xdc765b4a932180),(3742,0,0xdc765b4a932108),(3751,0,0xdc765b4a398210),(3755,0,0xdc765b4a392810),(3757,0,0xdc765b4a392180),(3758,0,0xdc765b4a392108),(3763,0,0xdc765b4a329810)]

def c14_8_start5 : List (ℕ × ℕ × ℕ) :=
  [(3765,0,0xdc765b4a329180),(3766,0,0xdc765b4a329108),(3769,0,0xdc765b4a321980),(3770,0,0xdc765b4a321908),(3772,0,0xdc765b4a321098),(3783,0,0xdc765b43a98210),(3787,0,0xdc765b43a92810),(3789,0,0xdc765b43a92180),(3790,0,0xdc765b43a92108),(3795,0,0xdc765b43a29810),(3797,0,0xdc765b43a29180),(3798,0,0xdc765b43a29108),(3801,0,0xdc765b43a21980),(3802,0,0xdc765b43a21908),(3804,0,0xdc765b43a21098),(3811,0,0xdc765b432a9810),(3813,0,0xdc765b432a9180),(3814,0,0xdc765b432a9108),(3817,0,0xdc765b432a1980),(3818,0,0xdc765b432a1908),(3820,0,0xdc765b432a1098),(3825,0,0xdc765b4321a980),(3826,0,0xdc765b4321a908),(3828,0,0xdc765b4321a098),(3832,0,0xdc765b43210a98),(3855,0,0xdc7654ba983210),(3863,0,0xdc7654ba938210),(3867,0,0xdc7654ba932810),(3869,0,0xdc7654ba932180),(3870,0,0xdc7654ba932108),(3879,0,0xdc7654ba398210),(3883,0,0xdc7654ba392810),(3885,0,0xdc7654ba392180),(3886,0,0xdc7654ba392108),(3891,0,0xdc7654ba329810),(3893,0,0xdc7654ba329180),(3894,0,0xdc7654ba329108),(3897,0,0xdc7654ba321980),(3898,0,0xdc7654ba321908),(3900,0,0xdc7654ba321098),(3911,0,0xdc7654b3a98210),(3915,0,0xdc7654b3a92810),(3917,0,0xdc7654b3a92180),(3918,0,0xdc7654b3a92108),(3923,0,0xdc7654b3a29810),(3925,0,0xdc7654b3a29180),(3926,0,0xdc7654b3a29108),(3929,0,0xdc7654b3a21980),(3930,0,0xdc7654b3a21908),(3932,0,0xdc7654b3a21098),(3939,0,0xdc7654b32a9810),(3941,0,0xdc7654b32a9180),(3942,0,0xdc7654b32a9108),(3945,0,0xdc7654b32a1980),(3946,0,0xdc7654b32a1908),(3948,0,0xdc7654b32a1098),(3953,0,0xdc7654b321a980),(3954,0,0xdc7654b321a908),(3956,0,0xdc7654b321a098),(3960,0,0xdc7654b3210a98),(3975,0,0xdc76543ba98210),(3979,0,0xdc76543ba92810),(3981,0,0xdc76543ba92180),(3982,0,0xdc76543ba92108),(3987,0,0xdc76543ba29810),(3989,0,0xdc76543ba29180),(3990,0,0xdc76543ba29108),(3993,0,0xdc76543ba21980),(3994,0,0xdc76543ba21908),(3996,0,0xdc76543ba21098),(4003,0,0xdc76543b2a9810),(4005,0,0xdc76543b2a9180),(4006,0,0xdc76543b2a9108),(4009,0,0xdc76543b2a1980),(4010,0,0xdc76543b2a1908),(4012,0,0xdc76543b2a1098),(4017,0,0xdc76543b21a980),(4018,0,0xdc76543b21a908),(4020,0,0xdc76543b21a098),(4024,0,0xdc76543b210a98)]

def c14_8_start6 : List (ℕ × ℕ × ℕ) :=
  [(4035,0,0xdc765432ba9810),(4037,0,0xdc765432ba9180),(4038,0,0xdc765432ba9108),(4041,0,0xdc765432ba1980),(4042,0,0xdc765432ba1908),(4044,0,0xdc765432ba1098),(4049,0,0xdc765432b1a980),(4050,0,0xdc765432b1a908),(4052,0,0xdc765432b1a098),(4056,0,0xdc765432b10a98),(4065,0,0xdc7654321ba980),(4066,0,0xdc7654321ba908),(4068,0,0xdc7654321ba098),(4072,0,0xdc7654321b0a98),(4080,0,0xdc76543210ba98),(4223,0,0xd7cba986543210),(4287,0,0xd7cba968543210),(4319,0,0xd7cba965843210),(4335,0,0xd7cba965483210),(4343,0,0xd7cba965438210),(4347,0,0xd7cba965432810),(4349,0,0xd7cba965432180),(4350,0,0xd7cba965432108),(4415,0,0xd7cba698543210),(4447,0,0xd7cba695843210),(4463,0,0xd7cba695483210),(4471,0,0xd7cba695438210),(4475,0,0xd7cba695432810),(4477,0,0xd7cba695432180),(4478,0,0xd7cba695432108),(4511,0,0xd7cba659843210),(4527,0,0xd7cba659483210),(4535,0,0xd7cba659438210),(4539,0,0xd7cba659432810),(4541,0,0xd7cba659432180),(4542,0,0xd7cba659432108),(4559,0,0xd7cba654983210),(4567,0,0xd7cba654938210),(4571,0,0xd7cba654932810),(4573,0,0xd7cba654932180),(4574,0,0xd7cba654932108),(4583,0,0xd7cba654398210),(4587,0,0xd7cba654392810),(4589,0,0xd7cba654392180),(4590,0,0xd7cba654392108),(4595,0,0xd7cba654329810),(4597,0,0xd7cba654329180),(4598,0,0xd7cba654329108),(4601,0,0xd7cba654321980),(4602,0,0xd7cba654321908),(4604,0,0xd7cba654321098),(4671,0,0xd7cb6a98543210),(4703,0,0xd7cb6a95843210),(4719,0,0xd7cb6a95483210),(4727,0,0xd7cb6a95438210),(4731,0,0xd7cb6a95432810),(4733,0,0xd7cb6a95432180),(4734,0,0xd7cb6a95432108),(4767,0,0xd7cb6a59843210),(4783,0,0xd7cb6a59483210),(4791,0,0xd7cb6a59438210),(4795,0,0xd7cb6a59432810),(4797,0,0xd7cb6a59432180),(4798,0,0xd7cb6a59432108),(4815,0,0xd7cb6a54983210),(4823,0,0xd7cb6a54938210),(4827,0,0xd7cb6a54932810),(4829,0,0xd7cb6a54932180),(4830,0,0xd7cb6a54932108),(4839,0,0xd7cb6a54398210),(4843,0,0xd7cb6a54392810),(4845,0,0xd7cb6a54392180),(4846,0,0xd7cb6a54392108),(4851,0,0xd7cb6a54329810),(4853,0,0xd7cb6a54329180),(4854,0,0xd7cb6a54329108),(4857,0,0xd7cb6a54321980),(4858,0,0xd7cb6a54321908),(4860,0,0xd7cb6a54321098),(4895,0,0xd7cb65a9843210)]

def c14_8_start7 : List (ℕ × ℕ × ℕ) :=
  [(4911,0,0xd7cb65a9483210),(4919,0,0xd7cb65a9438210),(4923,0,0xd7cb65a9432810),(4925,0,0xd7cb65a9432180),(4926,0,0xd7cb65a9432108),(4943,0,0xd7cb65a4983210),(4951,0,0xd7cb65a4938210),(4955,0,0xd7cb65a4932810),(4957,0,0xd7cb65a4932180),(4958,0,0xd7cb65a4932108),(4967,0,0xd7cb65a4398210),(4971,0,0xd7cb65a4392810),(4973,0,0xd7cb65a4392180),(4974,0,0xd7cb65a4392108),(4979,0,0xd7cb65a4329810),(4981,0,0xd7cb65a4329180),(4982,0,0xd7cb65a4329108),(4985,0,0xd7cb65a4321980),(4986,0,0xd7cb65a4321908),(4988,0,0xd7cb65a4321098),(5007,0,0xd7cb654a983210),(5015,0,0xd7cb654a938210),(5019,0,0xd7cb654a932810),(5021,0,0xd7cb654a932180),(5022,0,0xd7cb654a932108),(5031,0,0xd7cb654a398210),(5035,0,0xd7cb654a392810),(5037,0,0xd7cb654a392180),(5038,0,0xd7cb654a392108),(5043,0,0xd7cb654a329810),(5045,0,0xd7cb654a329180),(5046,0,0xd7cb654a329108),(5049,0,0xd7cb654a321980),(5050,0,0xd7cb654a321908),(5052,0,0xd7cb654a321098),(5063,0,0xd7cb6543a98210),(5067,0,0xd7cb6543a92810),(5069,0,0xd7cb6543a92180),(5070,0,0xd7cb6543a92108),(5075,0,0xd7cb6543a29810),(5077,0,0xd7cb6543a29180),(5078,0,0xd7cb6543a29108),(5081,0,0xd7cb6543a21980),(5082,0,0xd7cb6543a21908),(5084,0,0xd7cb6543a21098),(5091,0,0xd7cb65432a9810),(5093,0,0xd7cb65432a9180),(5094,0,0xd7cb65432a9108),(5097,0,0xd7cb65432a1980),(5098,0,0xd7cb65432a1908),(5100,0,0xd7cb65432a1098),(5105,0,0xd7cb654321a980),(5106,0,0xd7cb654321a908),(5108,0,0xd7cb654321a098),(5112,0,0xd7cb6543210a98),(5183,0,0xd7c6ba98543210),(5215,0,0xd7c6ba95843210),(5231,0,0xd7c6ba95483210),(5239,0,0xd7c6ba95438210),(5243,0,0xd7c6ba95432810),(5245,0,0xd7c6ba95432180),(5246,0,0xd7c6ba95432108),(5279,0,0xd7c6ba59843210),(5295,0,0xd7c6ba59483210),(5303,0,0xd7c6ba59438210),(5307,0,0xd7c6ba59432810),(5309,0,0xd7c6ba59432180),(5310,0,0xd7c6ba59432108),(5327,0,0xd7c6ba54983210),(5335,0,0xd7c6ba54938210),(5339,0,0xd7c6ba54932810),(5341,0,0xd7c6ba54932180),(5342,0,0xd7c6ba54932108),(5351,0,0xd7c6ba54398210),(5355,0,0xd7c6ba54392810),(5357,0,0xd7c6ba54392180),(5358,0,0xd7c6ba54392108),(5363,0,0xd7c6ba54329810),(5365,0,0xd7c6ba54329180),(5366,0,0xd7c6ba54329108)]

def c14_8_start8 : List (ℕ × ℕ × ℕ) :=
  [(5369,0,0xd7c6ba54321980),(5370,0,0xd7c6ba54321908),(5372,0,0xd7c6ba54321098),(5407,0,0xd7c6b5a9843210),(5423,0,0xd7c6b5a9483210),(5431,0,0xd7c6b5a9438210),(5435,0,0xd7c6b5a9432810),(5437,0,0xd7c6b5a9432180),(5438,0,0xd7c6b5a9432108),(5455,0,0xd7c6b5a4983210),(5463,0,0xd7c6b5a4938210),(5467,0,0xd7c6b5a4932810),(5469,0,0xd7c6b5a4932180),(5470,0,0xd7c6b5a4932108),(5479,0,0xd7c6b5a4398210),(5483,0,0xd7c6b5a4392810),(5485,0,0xd7c6b5a4392180),(5486,0,0xd7c6b5a4392108),(5491,0,0xd7c6b5a4329810),(5493,0,0xd7c6b5a4329180),(5494,0,0xd7c6b5a4329108),(5497,0,0xd7c6b5a4321980),(5498,0,0xd7c6b5a4321908),(5500,0,0xd7c6b5a4321098),(5519,0,0xd7c6b54a983210),(5527,0,0xd7c6b54a938210),(5531,0,0xd7c6b54a932810),(5533,0,0xd7c6b54a932180),(5534,0,0xd7c6b54a932108),(5543,0,0xd7c6b54a398210),(5547,0,0xd7c6b54a392810),(5549,0,0xd7c6b54a392180),(5550,0,0xd7c6b54a392108),(5555,0,0xd7c6b54a329810),(5557,0,0xd7c6b54a329180),(5558,0,0xd7c6b54a329108),(5561,0,0xd7c6b54a321980),(5562,0,0xd7c6b54a321908),(5564,0,0xd7c6b54a321098),(5575,0,0xd7c6b543a98210),(5579,0,0xd7c6b543a92810),(5581,0,0xd7c6b543a92180),(5582,0,0xd7c6b543a92108),(5587,0,0xd7c6b543a29810),(5589,0,0xd7c6b543a29180),(5590,0,0xd7c6b543a29108),(5593,0,0xd7c6b543a21980),(5594,0,0xd7c6b543a21908),(5596,0,0xd7c6b543a21098),(5603,0,0xd7c6b5432a9810),(5605,0,0xd7c6b5432a9180),(5606,0,0xd7c6b5432a9108),(5609,0,0xd7c6b5432a1980),(5610,0,0xd7c6b5432a1908),(5612,0,0xd7c6b5432a1098),(5617,0,0xd7c6b54321a980),(5618,0,0xd7c6b54321a908),(5620,0,0xd7c6b54321a098),(5624,0,0xd7c6b543210a98),(5663,0,0xd7c65ba9843210),(5679,0,0xd7c65ba9483210),(5687,0,0xd7c65ba9438210),(5691,0,0xd7c65ba9432810),(5693,0,0xd7c65ba9432180),(5694,0,0xd7c65ba9432108),(5711,0,0xd7c65ba4983210),(5719,0,0xd7c65ba4938210),(5723,0,0xd7c65ba4932810),(5725,0,0xd7c65ba4932180),(5726,0,0xd7c65ba4932108),(5735,0,0xd7c65ba4398210),(5739,0,0xd7c65ba4392810),(5741,0,0xd7c65ba4392180),(5742,0,0xd7c65ba4392108),(5747,0,0xd7c65ba4329810),(5749,0,0xd7c65ba4329180),(5750,0,0xd7c65ba4329108),(5753,0,0xd7c65ba4321980),(5754,0,0xd7c65ba4321908),(5756,0,0xd7c65ba4321098)]

def c14_8_start9 : List (ℕ × ℕ × ℕ) :=
  [(5775,0,0xd7c65b4a983210),(5783,0,0xd7c65b4a938210),(5787,0,0xd7c65b4a932810),(5789,0,0xd7c65b4a932180),(5790,0,0xd7c65b4a932108),(5799,0,0xd7c65b4a398210),(5803,0,0xd7c65b4a392810),(5805,0,0xd7c65b4a392180),(5806,0,0xd7c65b4a392108),(5811,0,0xd7c65b4a329810),(5813,0,0xd7c65b4a329180),(5814,0,0xd7c65b4a329108),(5817,0,0xd7c65b4a321980),(5818,0,0xd7c65b4a321908),(5820,0,0xd7c65b4a321098),(5831,0,0xd7c65b43a98210),(5835,0,0xd7c65b43a92810),(5837,0,0xd7c65b43a92180),(5838,0,0xd7c65b43a92108),(5843,0,0xd7c65b43a29810),(5845,0,0xd7c65b43a29180),(5846,0,0xd7c65b43a29108),(5849,0,0xd7c65b43a21980),(5850,0,0xd7c65b43a21908),(5852,0,0xd7c65b43a21098),(5859,0,0xd7c65b432a9810),(5861,0,0xd7c65b432a9180),(5862,0,0xd7c65b432a9108),(5865,0,0xd7c65b432a1980),(5866,0,0xd7c65b432a1908),(5868,0,0xd7c65b432a1098),(5873,0,0xd7c65b4321a980),(5874,0,0xd7c65b4321a908),(5876,0,0xd7c65b4321a098),(5880,0,0xd7c65b43210a98),(5903,0,0xd7c654ba983210),(5911,0,0xd7c654ba938210),(5915,0,0xd7c654ba932810),(5917,0,0xd7c654ba932180),(5918,0,0xd7c654ba932108),(5927,0,0xd7c654ba398210),(5931,0,0xd7c654ba392810),(5933,0,0xd7c654ba392180),(5934,0,0xd7c654ba392108),(5939,0,0xd7c654ba329810),(5941,0,0xd7c654ba329180),(5942,0,0xd7c654ba329108),(5945,0,0xd7c654ba321980),(5946,0,0xd7c654ba321908),(5948,0,0xd7c654ba321098),(5959,0,0xd7c654b3a98210),(5963,0,0xd7c654b3a92810),(5965,0,0xd7c654b3a92180),(5966,0,0xd7c654b3a92108),(5971,0,0xd7c654b3a29810),(5973,0,0xd7c654b3a29180),(5974,0,0xd7c654b3a29108),(5977,0,0xd7c654b3a21980),(5978,0,0xd7c654b3a21908),(5980,0,0xd7c654b3a21098),(5987,0,0xd7c654b32a9810),(5989,0,0xd7c654b32a9180),(5990,0,0xd7c654b32a9108),(5993,0,0xd7c654b32a1980),(5994,0,0xd7c654b32a1908),(5996,0,0xd7c654b32a1098),(6001,0,0xd7c654b321a980),(6002,0,0xd7c654b321a908),(6004,0,0xd7c654b321a098),(6008,0,0xd7c654b3210a98),(6023,0,0xd7c6543ba98210),(6027,0,0xd7c6543ba92810),(6029,0,0xd7c6543ba92180),(6030,0,0xd7c6543ba92108),(6035,0,0xd7c6543ba29810),(6037,0,0xd7c6543ba29180),(6038,0,0xd7c6543ba29108),(6041,0,0xd7c6543ba21980),(6042,0,0xd7c6543ba21908),(6044,0,0xd7c6543ba21098)]

def c14_8_start10 : List (ℕ × ℕ × ℕ) :=
  [(6051,0,0xd7c6543b2a9810),(6053,0,0xd7c6543b2a9180),(6054,0,0xd7c6543b2a9108),(6057,0,0xd7c6543b2a1980),(6058,0,0xd7c6543b2a1908),(6060,0,0xd7c6543b2a1098),(6065,0,0xd7c6543b21a980),(6066,0,0xd7c6543b21a908),(6068,0,0xd7c6543b21a098),(6072,0,0xd7c6543b210a98),(6083,0,0xd7c65432ba9810),(6085,0,0xd7c65432ba9180),(6086,0,0xd7c65432ba9108),(6089,0,0xd7c65432ba1980),(6090,0,0xd7c65432ba1908),(6092,0,0xd7c65432ba1098),(6097,0,0xd7c65432b1a980),(6098,0,0xd7c65432b1a908),(6100,0,0xd7c65432b1a098),(6104,0,0xd7c65432b10a98),(6113,0,0xd7c654321ba980),(6114,0,0xd7c654321ba908),(6116,0,0xd7c654321ba098),(6120,0,0xd7c654321b0a98),(6128,0,0xd7c6543210ba98),(6207,0,0xd76cba98543210),(6239,0,0xd76cba95843210),(6255,0,0xd76cba95483210),(6263,0,0xd76cba95438210),(6267,0,0xd76cba95432810),(6269,0,0xd76cba95432180),(6270,0,0xd76cba95432108),(6303,0,0xd76cba59843210),(6319,0,0xd76cba59483210),(6327,0,0xd76cba59438210),(6331,0,0xd76cba59432810),(6333,0,0xd76cba59432180),(6334,0,0xd76cba59432108),(6351,0,0xd76cba54983210),(6359,0,0xd76cba54938210),(6363,0,0xd76cba54932810),(6365,0,0xd76cba54932180),(6366,0,0xd76cba54932108),(6375,0,0xd76cba54398210),(6379,0,0xd76cba54392810),(6381,0,0xd76cba54392180),(6382,0,0xd76cba54392108),(6387,0,0xd76cba54329810),(6389,0,0xd76cba54329180),(6390,0,0xd76cba54329108),(6393,0,0xd76cba54321980),(6394,0,0xd76cba54321908),(6396,0,0xd76cba54321098),(6431,0,0xd76cb5a9843210),(6447,0,0xd76cb5a9483210),(6455,0,0xd76cb5a9438210),(6459,0,0xd76cb5a9432810),(6461,0,0xd76cb5a9432180),(6462,0,0xd76cb5a9432108),(6479,0,0xd76cb5a4983210),(6487,0,0xd76cb5a4938210),(6491,0,0xd76cb5a4932810),(6493,0,0xd76cb5a4932180),(6494,0,0xd76cb5a4932108),(6503,0,0xd76cb5a4398210),(6507,0,0xd76cb5a4392810),(6509,0,0xd76cb5a4392180),(6510,0,0xd76cb5a4392108),(6515,0,0xd76cb5a4329810),(6517,0,0xd76cb5a4329180),(6518,0,0xd76cb5a4329108),(6521,0,0xd76cb5a4321980),(6522,0,0xd76cb5a4321908),(6524,0,0xd76cb5a4321098),(6543,0,0xd76cb54a983210),(6551,0,0xd76cb54a938210),(6555,0,0xd76cb54a932810),(6557,0,0xd76cb54a932180),(6558,0,0xd76cb54a932108),(6567,0,0xd76cb54a398210)]

def c14_8_start11 : List (ℕ × ℕ × ℕ) :=
  [(6571,0,0xd76cb54a392810),(6573,0,0xd76cb54a392180),(6574,0,0xd76cb54a392108),(6579,0,0xd76cb54a329810),(6581,0,0xd76cb54a329180),(6582,0,0xd76cb54a329108),(6585,0,0xd76cb54a321980),(6586,0,0xd76cb54a321908),(6588,0,0xd76cb54a321098),(6599,0,0xd76cb543a98210),(6603,0,0xd76cb543a92810),(6605,0,0xd76cb543a92180),(6606,0,0xd76cb543a92108),(6611,0,0xd76cb543a29810),(6613,0,0xd76cb543a29180),(6614,0,0xd76cb543a29108),(6617,0,0xd76cb543a21980),(6618,0,0xd76cb543a21908),(6620,0,0xd76cb543a21098),(6627,0,0xd76cb5432a9810),(6629,0,0xd76cb5432a9180),(6630,0,0xd76cb5432a9108),(6633,0,0xd76cb5432a1980),(6634,0,0xd76cb5432a1908),(6636,0,0xd76cb5432a1098),(6641,0,0xd76cb54321a980),(6642,0,0xd76cb54321a908),(6644,0,0xd76cb54321a098),(6648,0,0xd76cb543210a98),(6687,0,0xd76c5ba9843210),(6703,0,0xd76c5ba9483210),(6711,0,0xd76c5ba9438210),(6715,0,0xd76c5ba9432810),(6717,0,0xd76c5ba9432180),(6718,0,0xd76c5ba9432108),(6735,0,0xd76c5ba4983210),(6743,0,0xd76c5ba4938210),(6747,0,0xd76c5ba4932810),(6749,0,0xd76c5ba4932180),(6750,0,0xd76c5ba4932108),(6759,0,0xd76c5ba4398210),(6763,0,0xd76c5ba4392810),(6765,0,0xd76c5ba4392180),(6766,0,0xd76c5ba4392108),(6771,0,0xd76c5ba4329810),(6773,0,0xd76c5ba4329180),(6774,0,0xd76c5ba4329108),(6777,0,0xd76c5ba4321980),(6778,0,0xd76c5ba4321908),(6780,0,0xd76c5ba4321098),(6799,0,0xd76c5b4a983210),(6807,0,0xd76c5b4a938210),(6811,0,0xd76c5b4a932810),(6813,0,0xd76c5b4a932180),(6814,0,0xd76c5b4a932108),(6823,0,0xd76c5b4a398210),(6827,0,0xd76c5b4a392810),(6829,0,0xd76c5b4a392180),(6830,0,0xd76c5b4a392108),(6835,0,0xd76c5b4a329810),(6837,0,0xd76c5b4a329180),(6838,0,0xd76c5b4a329108),(6841,0,0xd76c5b4a321980),(6842,0,0xd76c5b4a321908),(6844,0,0xd76c5b4a321098),(6855,0,0xd76c5b43a98210),(6859,0,0xd76c5b43a92810),(6861,0,0xd76c5b43a92180),(6862,0,0xd76c5b43a92108),(6867,0,0xd76c5b43a29810),(6869,0,0xd76c5b43a29180),(6870,0,0xd76c5b43a29108),(6873,0,0xd76c5b43a21980),(6874,0,0xd76c5b43a21908),(6876,0,0xd76c5b43a21098),(6883,0,0xd76c5b432a9810),(6885,0,0xd76c5b432a9180),(6886,0,0xd76c5b432a9108),(6889,0,0xd76c5b432a1980),(6890,0,0xd76c5b432a1908)]

def c14_8_start12 : List (ℕ × ℕ × ℕ) :=
  [(6892,0,0xd76c5b432a1098),(6897,0,0xd76c5b4321a980),(6898,0,0xd76c5b4321a908),(6900,0,0xd76c5b4321a098),(6904,0,0xd76c5b43210a98),(6927,0,0xd76c54ba983210),(6935,0,0xd76c54ba938210),(6939,0,0xd76c54ba932810),(6941,0,0xd76c54ba932180),(6942,0,0xd76c54ba932108),(6951,0,0xd76c54ba398210),(6955,0,0xd76c54ba392810),(6957,0,0xd76c54ba392180),(6958,0,0xd76c54ba392108),(6963,0,0xd76c54ba329810),(6965,0,0xd76c54ba329180),(6966,0,0xd76c54ba329108),(6969,0,0xd76c54ba321980),(6970,0,0xd76c54ba321908),(6972,0,0xd76c54ba321098),(6983,0,0xd76c54b3a98210),(6987,0,0xd76c54b3a92810),(6989,0,0xd76c54b3a92180),(6990,0,0xd76c54b3a92108),(6995,0,0xd76c54b3a29810),(6997,0,0xd76c54b3a29180),(6998,0,0xd76c54b3a29108),(7001,0,0xd76c54b3a21980),(7002,0,0xd76c54b3a21908),(7004,0,0xd76c54b3a21098),(7011,0,0xd76c54b32a9810),(7013,0,0xd76c54b32a9180),(7014,0,0xd76c54b32a9108),(7017,0,0xd76c54b32a1980),(7018,0,0xd76c54b32a1908),(7020,0,0xd76c54b32a1098),(7025,0,0xd76c54b321a980),(7026,0,0xd76c54b321a908),(7028,0,0xd76c54b321a098),(7032,0,0xd76c54b3210a98),(7047,0,0xd76c543ba98210),(7051,0,0xd76c543ba92810),(7053,0,0xd76c543ba92180),(7054,0,0xd76c543ba92108),(7059,0,0xd76c543ba29810),(7061,0,0xd76c543ba29180),(7062,0,0xd76c543ba29108),(7065,0,0xd76c543ba21980),(7066,0,0xd76c543ba21908),(7068,0,0xd76c543ba21098),(7075,0,0xd76c543b2a9810),(7077,0,0xd76c543b2a9180),(7078,0,0xd76c543b2a9108),(7081,0,0xd76c543b2a1980),(7082,0,0xd76c543b2a1908),(7084,0,0xd76c543b2a1098),(7089,0,0xd76c543b21a980),(7090,0,0xd76c543b21a908),(7092,0,0xd76c543b21a098),(7096,0,0xd76c543b210a98),(7107,0,0xd76c5432ba9810),(7109,0,0xd76c5432ba9180),(7110,0,0xd76c5432ba9108),(7113,0,0xd76c5432ba1980),(7114,0,0xd76c5432ba1908),(7116,0,0xd76c5432ba1098),(7121,0,0xd76c5432b1a980),(7122,0,0xd76c5432b1a908),(7124,0,0xd76c5432b1a098),(7128,0,0xd76c5432b10a98),(7137,0,0xd76c54321ba980),(7138,0,0xd76c54321ba908),(7140,0,0xd76c54321ba098),(7144,0,0xd76c54321b0a98),(7152,0,0xd76c543210ba98),(7199,0,0xd765cba9843210),(7215,0,0xd765cba9483210),(7223,0,0xd765cba9438210),(7227,0,0xd765cba9432810),(7229,0,0xd765cba9432180)]

def c14_8_start13 : List (ℕ × ℕ × ℕ) :=
  [(7230,0,0xd765cba9432108),(7247,0,0xd765cba4983210),(7255,0,0xd765cba4938210),(7259,0,0xd765cba4932810),(7261,0,0xd765cba4932180),(7262,0,0xd765cba4932108),(7271,0,0xd765cba4398210),(7275,0,0xd765cba4392810),(7277,0,0xd765cba4392180),(7278,0,0xd765cba4392108),(7283,0,0xd765cba4329810),(7285,0,0xd765cba4329180),(7286,0,0xd765cba4329108),(7289,0,0xd765cba4321980),(7290,0,0xd765cba4321908),(7292,0,0xd765cba4321098),(7311,0,0xd765cb4a983210),(7319,0,0xd765cb4a938210),(7323,0,0xd765cb4a932810),(7325,0,0xd765cb4a932180),(7326,0,0xd765cb4a932108),(7335,0,0xd765cb4a398210),(7339,0,0xd765cb4a392810),(7341,0,0xd765cb4a392180),(7342,0,0xd765cb4a392108),(7347,0,0xd765cb4a329810),(7349,0,0xd765cb4a329180),(7350,0,0xd765cb4a329108),(7353,0,0xd765cb4a321980),(7354,0,0xd765cb4a321908),(7356,0,0xd765cb4a321098),(7367,0,0xd765cb43a98210),(7371,0,0xd765cb43a92810),(7373,0,0xd765cb43a92180),(7374,0,0xd765cb43a92108),(7379,0,0xd765cb43a29810),(7381,0,0xd765cb43a29180),(7382,0,0xd765cb43a29108),(7385,0,0xd765cb43a21980),(7386,0,0xd765cb43a21908),(7388,0,0xd765cb43a21098),(7395,0,0xd765cb432a9810),(7397,0,0xd765cb432a9180),(7398,0,0xd765cb432a9108),(7401,0,0xd765cb432a1980),(7402,0,0xd765cb432a1908),(7404,0,0xd765cb432a1098),(7409,0,0xd765cb4321a980),(7410,0,0xd765cb4321a908),(7412,0,0xd765cb4321a098),(7416,0,0xd765cb43210a98),(7439,0,0xd765c4ba983210),(7447,0,0xd765c4ba938210),(7451,0,0xd765c4ba932810),(7453,0,0xd765c4ba932180),(7454,0,0xd765c4ba932108),(7463,0,0xd765c4ba398210),(7467,0,0xd765c4ba392810),(7469,0,0xd765c4ba392180),(7470,0,0xd765c4ba392108),(7475,0,0xd765c4ba329810),(7477,0,0xd765c4ba329180),(7478,0,0xd765c4ba329108),(7481,0,0xd765c4ba321980),(7482,0,0xd765c4ba321908),(7484,0,0xd765c4ba321098),(7495,0,0xd765c4b3a98210),(7499,0,0xd765c4b3a92810),(7501,0,0xd765c4b3a92180),(7502,0,0xd765c4b3a92108),(7507,0,0xd765c4b3a29810),(7509,0,0xd765c4b3a29180),(7510,0,0xd765c4b3a29108),(7513,0,0xd765c4b3a21980),(7514,0,0xd765c4b3a21908),(7516,0,0xd765c4b3a21098),(7523,0,0xd765c4b32a9810),(7525,0,0xd765c4b32a9180),(7526,0,0xd765c4b32a9108),(7529,0,0xd765c4b32a1980)]

def c14_8_start14 : List (ℕ × ℕ × ℕ) :=
  [(7530,0,0xd765c4b32a1908),(7532,0,0xd765c4b32a1098),(7537,0,0xd765c4b321a980),(7538,0,0xd765c4b321a908),(7540,0,0xd765c4b321a098),(7544,0,0xd765c4b3210a98),(7559,0,0xd765c43ba98210),(7563,0,0xd765c43ba92810),(7565,0,0xd765c43ba92180),(7566,0,0xd765c43ba92108),(7571,0,0xd765c43ba29810),(7573,0,0xd765c43ba29180),(7574,0,0xd765c43ba29108),(7577,0,0xd765c43ba21980),(7578,0,0xd765c43ba21908),(7580,0,0xd765c43ba21098),(7587,0,0xd765c43b2a9810),(7589,0,0xd765c43b2a9180),(7590,0,0xd765c43b2a9108),(7593,0,0xd765c43b2a1980),(7594,0,0xd765c43b2a1908),(7596,0,0xd765c43b2a1098),(7601,0,0xd765c43b21a980),(7602,0,0xd765c43b21a908),(7604,0,0xd765c43b21a098),(7608,0,0xd765c43b210a98),(7619,0,0xd765c432ba9810),(7621,0,0xd765c432ba9180),(7622,0,0xd765c432ba9108),(7625,0,0xd765c432ba1980),(7626,0,0xd765c432ba1908),(7628,0,0xd765c432ba1098),(7633,0,0xd765c432b1a980),(7634,0,0xd765c432b1a908),(7636,0,0xd765c432b1a098),(7640,0,0xd765c432b10a98),(7649,0,0xd765c4321ba980),(7650,0,0xd765c4321ba908),(7652,0,0xd765c4321ba098),(7656,0,0xd765c4321b0a98),(7664,0,0xd765c43210ba98),(7695,0,0xd7654cba983210),(7703,0,0xd7654cba938210),(7707,0,0xd7654cba932810),(7709,0,0xd7654cba932180),(7710,0,0xd7654cba932108),(7719,0,0xd7654cba398210),(7723,0,0xd7654cba392810),(7725,0,0xd7654cba392180),(7726,0,0xd7654cba392108),(7731,0,0xd7654cba329810),(7733,0,0xd7654cba329180),(7734,0,0xd7654cba329108),(7737,0,0xd7654cba321980),(7738,0,0xd7654cba321908),(7740,0,0xd7654cba321098),(7751,0,0xd7654cb3a98210),(7755,0,0xd7654cb3a92810),(7757,0,0xd7654cb3a92180),(7758,0,0xd7654cb3a92108),(7763,0,0xd7654cb3a29810),(7765,0,0xd7654cb3a29180),(7766,0,0xd7654cb3a29108),(7769,0,0xd7654cb3a21980),(7770,0,0xd7654cb3a21908),(7772,0,0xd7654cb3a21098),(7779,0,0xd7654cb32a9810),(7781,0,0xd7654cb32a9180),(7782,0,0xd7654cb32a9108),(7785,0,0xd7654cb32a1980),(7786,0,0xd7654cb32a1908),(7788,0,0xd7654cb32a1098),(7793,0,0xd7654cb321a980),(7794,0,0xd7654cb321a908),(7796,0,0xd7654cb321a098),(7800,0,0xd7654cb3210a98),(7815,0,0xd7654c3ba98210),(7819,0,0xd7654c3ba92810),(7821,0,0xd7654c3ba92180),(7822,0,0xd7654c3ba92108)]

def c14_8_start15 : List (ℕ × ℕ × ℕ) :=
  [(7827,0,0xd7654c3ba29810),(7829,0,0xd7654c3ba29180),(7830,0,0xd7654c3ba29108),(7833,0,0xd7654c3ba21980),(7834,0,0xd7654c3ba21908),(7836,0,0xd7654c3ba21098),(7843,0,0xd7654c3b2a9810),(7845,0,0xd7654c3b2a9180),(7846,0,0xd7654c3b2a9108),(7849,0,0xd7654c3b2a1980),(7850,0,0xd7654c3b2a1908),(7852,0,0xd7654c3b2a1098),(7857,0,0xd7654c3b21a980),(7858,0,0xd7654c3b21a908),(7860,0,0xd7654c3b21a098),(7864,0,0xd7654c3b210a98),(7875,0,0xd7654c32ba9810),(7877,0,0xd7654c32ba9180),(7878,0,0xd7654c32ba9108),(7881,0,0xd7654c32ba1980),(7882,0,0xd7654c32ba1908),(7884,0,0xd7654c32ba1098),(7889,0,0xd7654c32b1a980),(7890,0,0xd7654c32b1a908),(7892,0,0xd7654c32b1a098),(7896,0,0xd7654c32b10a98),(7905,0,0xd7654c321ba980),(7906,0,0xd7654c321ba908),(7908,0,0xd7654c321ba098),(7912,0,0xd7654c321b0a98),(7920,0,0xd7654c3210ba98),(7943,0,0xd76543cba98210),(7947,0,0xd76543cba92810),(7949,0,0xd76543cba92180),(7950,0,0xd76543cba92108),(7955,0,0xd76543cba29810),(7957,0,0xd76543cba29180),(7958,0,0xd76543cba29108),(7961,0,0xd76543cba21980),(7962,0,0xd76543cba21908),(7964,0,0xd76543cba21098),(7971,0,0xd76543cb2a9810),(7973,0,0xd76543cb2a9180),(7974,0,0xd76543cb2a9108),(7977,0,0xd76543cb2a1980),(7978,0,0xd76543cb2a1908),(7980,0,0xd76543cb2a1098),(7985,0,0xd76543cb21a980),(7986,0,0xd76543cb21a908),(7988,0,0xd76543cb21a098),(7992,0,0xd76543cb210a98),(8003,0,0xd76543c2ba9810),(8005,0,0xd76543c2ba9180),(8006,0,0xd76543c2ba9108),(8009,0,0xd76543c2ba1980),(8010,0,0xd76543c2ba1908),(8012,0,0xd76543c2ba1098),(8017,0,0xd76543c2b1a980),(8018,0,0xd76543c2b1a908),(8020,0,0xd76543c2b1a098),(8024,0,0xd76543c2b10a98),(8033,0,0xd76543c21ba980),(8034,0,0xd76543c21ba908),(8036,0,0xd76543c21ba098),(8040,0,0xd76543c21b0a98),(8048,0,0xd76543c210ba98),(8067,0,0xd765432cba9810),(8069,0,0xd765432cba9180),(8070,0,0xd765432cba9108),(8073,0,0xd765432cba1980),(8074,0,0xd765432cba1908),(8076,0,0xd765432cba1098),(8081,0,0xd765432cb1a980),(8082,0,0xd765432cb1a908),(8084,0,0xd765432cb1a098),(8088,0,0xd765432cb10a98),(8097,0,0xd765432c1ba980),(8098,0,0xd765432c1ba908),(8100,0,0xd765432c1ba098),(8104,0,0xd765432c1b0a98)]

def c14_8_start16 : List (ℕ × ℕ × ℕ) :=
  [(8112,0,0xd765432c10ba98),(8129,0,0xd7654321cba980),(8130,0,0xd7654321cba908),(8132,0,0xd7654321cba098),(8136,0,0xd7654321cb0a98),(8144,0,0xd7654321c0ba98),(8160,0,0xd76543210cba98),(8319,0,0x7dcba986543210),(8383,0,0x7dcba968543210),(8415,0,0x7dcba965843210),(8431,0,0x7dcba965483210),(8439,0,0x7dcba965438210),(8443,0,0x7dcba965432810),(8445,0,0x7dcba965432180),(8446,0,0x7dcba965432108),(8511,0,0x7dcba698543210),(8543,0,0x7dcba695843210),(8559,0,0x7dcba695483210),(8567,0,0x7dcba695438210),(8571,0,0x7dcba695432810),(8573,0,0x7dcba695432180),(8574,0,0x7dcba695432108),(8607,0,0x7dcba659843210),(8623,0,0x7dcba659483210),(8631,0,0x7dcba659438210),(8635,0,0x7dcba659432810),(8637,0,0x7dcba659432180),(8638,0,0x7dcba659432108),(8655,0,0x7dcba654983210),(8663,0,0x7dcba654938210),(8667,0,0x7dcba654932810),(8669,0,0x7dcba654932180),(8670,0,0x7dcba654932108),(8679,0,0x7dcba654398210),(8683,0,0x7dcba654392810),(8685,0,0x7dcba654392180),(8686,0,0x7dcba654392108),(8691,0,0x7dcba654329810),(8693,0,0x7dcba654329180),(8694,0,0x7dcba654329108),(8697,0,0x7dcba654321980),(8698,0,0x7dcba654321908),(8700,0,0x7dcba654321098),(8767,0,0x7dcb6a98543210),(8799,0,0x7dcb6a95843210),(8815,0,0x7dcb6a95483210),(8823,0,0x7dcb6a95438210),(8827,0,0x7dcb6a95432810),(8829,0,0x7dcb6a95432180),(8830,0,0x7dcb6a95432108),(8863,0,0x7dcb6a59843210),(8879,0,0x7dcb6a59483210),(8887,0,0x7dcb6a59438210),(8891,0,0x7dcb6a59432810),(8893,0,0x7dcb6a59432180),(8894,0,0x7dcb6a59432108),(8911,0,0x7dcb6a54983210),(8919,0,0x7dcb6a54938210),(8923,0,0x7dcb6a54932810),(8925,0,0x7dcb6a54932180),(8926,0,0x7dcb6a54932108),(8935,0,0x7dcb6a54398210),(8939,0,0x7dcb6a54392810),(8941,0,0x7dcb6a54392180),(8942,0,0x7dcb6a54392108),(8947,0,0x7dcb6a54329810),(8949,0,0x7dcb6a54329180),(8950,0,0x7dcb6a54329108),(8953,0,0x7dcb6a54321980),(8954,0,0x7dcb6a54321908),(8956,0,0x7dcb6a54321098),(8991,0,0x7dcb65a9843210),(9007,0,0x7dcb65a9483210),(9015,0,0x7dcb65a9438210),(9019,0,0x7dcb65a9432810),(9021,0,0x7dcb65a9432180),(9022,0,0x7dcb65a9432108),(9039,0,0x7dcb65a4983210),(9047,0,0x7dcb65a4938210),(9051,0,0x7dcb65a4932810)]

def c14_8_start17 : List (ℕ × ℕ × ℕ) :=
  [(9053,0,0x7dcb65a4932180),(9054,0,0x7dcb65a4932108),(9063,0,0x7dcb65a4398210),(9067,0,0x7dcb65a4392810),(9069,0,0x7dcb65a4392180),(9070,0,0x7dcb65a4392108),(9075,0,0x7dcb65a4329810),(9077,0,0x7dcb65a4329180),(9078,0,0x7dcb65a4329108),(9081,0,0x7dcb65a4321980),(9082,0,0x7dcb65a4321908),(9084,0,0x7dcb65a4321098),(9103,0,0x7dcb654a983210),(9111,0,0x7dcb654a938210),(9115,0,0x7dcb654a932810),(9117,0,0x7dcb654a932180),(9118,0,0x7dcb654a932108),(9127,0,0x7dcb654a398210),(9131,0,0x7dcb654a392810),(9133,0,0x7dcb654a392180),(9134,0,0x7dcb654a392108),(9139,0,0x7dcb654a329810),(9141,0,0x7dcb654a329180),(9142,0,0x7dcb654a329108),(9145,0,0x7dcb654a321980),(9146,0,0x7dcb654a321908),(9148,0,0x7dcb654a321098),(9159,0,0x7dcb6543a98210),(9163,0,0x7dcb6543a92810),(9165,0,0x7dcb6543a92180),(9166,0,0x7dcb6543a92108),(9171,0,0x7dcb6543a29810),(9173,0,0x7dcb6543a29180),(9174,0,0x7dcb6543a29108),(9177,0,0x7dcb6543a21980),(9178,0,0x7dcb6543a21908),(9180,0,0x7dcb6543a21098),(9187,0,0x7dcb65432a9810),(9189,0,0x7dcb65432a9180),(9190,0,0x7dcb65432a9108),(9193,0,0x7dcb65432a1980),(9194,0,0x7dcb65432a1908),(9196,0,0x7dcb65432a1098),(9201,0,0x7dcb654321a980),(9202,0,0x7dcb654321a908),(9204,0,0x7dcb654321a098),(9208,0,0x7dcb6543210a98),(9279,0,0x7dc6ba98543210),(9311,0,0x7dc6ba95843210),(9327,0,0x7dc6ba95483210),(9335,0,0x7dc6ba95438210),(9339,0,0x7dc6ba95432810),(9341,0,0x7dc6ba95432180),(9342,0,0x7dc6ba95432108),(9375,0,0x7dc6ba59843210),(9391,0,0x7dc6ba59483210),(9399,0,0x7dc6ba59438210),(9403,0,0x7dc6ba59432810),(9405,0,0x7dc6ba59432180),(9406,0,0x7dc6ba59432108),(9423,0,0x7dc6ba54983210),(9431,0,0x7dc6ba54938210),(9435,0,0x7dc6ba54932810),(9437,0,0x7dc6ba54932180),(9438,0,0x7dc6ba54932108),(9447,0,0x7dc6ba54398210),(9451,0,0x7dc6ba54392810),(9453,0,0x7dc6ba54392180),(9454,0,0x7dc6ba54392108),(9459,0,0x7dc6ba54329810),(9461,0,0x7dc6ba54329180),(9462,0,0x7dc6ba54329108),(9465,0,0x7dc6ba54321980),(9466,0,0x7dc6ba54321908),(9468,0,0x7dc6ba54321098),(9503,0,0x7dc6b5a9843210),(9519,0,0x7dc6b5a9483210),(9527,0,0x7dc6b5a9438210),(9531,0,0x7dc6b5a9432810),(9533,0,0x7dc6b5a9432180)]

def c14_8_start18 : List (ℕ × ℕ × ℕ) :=
  [(9534,0,0x7dc6b5a9432108),(9551,0,0x7dc6b5a4983210),(9559,0,0x7dc6b5a4938210),(9563,0,0x7dc6b5a4932810),(9565,0,0x7dc6b5a4932180),(9566,0,0x7dc6b5a4932108),(9575,0,0x7dc6b5a4398210),(9579,0,0x7dc6b5a4392810),(9581,0,0x7dc6b5a4392180),(9582,0,0x7dc6b5a4392108),(9587,0,0x7dc6b5a4329810),(9589,0,0x7dc6b5a4329180),(9590,0,0x7dc6b5a4329108),(9593,0,0x7dc6b5a4321980),(9594,0,0x7dc6b5a4321908),(9596,0,0x7dc6b5a4321098),(9615,0,0x7dc6b54a983210),(9623,0,0x7dc6b54a938210),(9627,0,0x7dc6b54a932810),(9629,0,0x7dc6b54a932180),(9630,0,0x7dc6b54a932108),(9639,0,0x7dc6b54a398210),(9643,0,0x7dc6b54a392810),(9645,0,0x7dc6b54a392180),(9646,0,0x7dc6b54a392108),(9651,0,0x7dc6b54a329810),(9653,0,0x7dc6b54a329180),(9654,0,0x7dc6b54a329108),(9657,0,0x7dc6b54a321980),(9658,0,0x7dc6b54a321908),(9660,0,0x7dc6b54a321098),(9671,0,0x7dc6b543a98210),(9675,0,0x7dc6b543a92810),(9677,0,0x7dc6b543a92180),(9678,0,0x7dc6b543a92108),(9683,0,0x7dc6b543a29810),(9685,0,0x7dc6b543a29180),(9686,0,0x7dc6b543a29108),(9689,0,0x7dc6b543a21980),(9690,0,0x7dc6b543a21908),(9692,0,0x7dc6b543a21098),(9699,0,0x7dc6b5432a9810),(9701,0,0x7dc6b5432a9180),(9702,0,0x7dc6b5432a9108),(9705,0,0x7dc6b5432a1980),(9706,0,0x7dc6b5432a1908),(9708,0,0x7dc6b5432a1098),(9713,0,0x7dc6b54321a980),(9714,0,0x7dc6b54321a908),(9716,0,0x7dc6b54321a098),(9720,0,0x7dc6b543210a98),(9759,0,0x7dc65ba9843210),(9775,0,0x7dc65ba9483210),(9783,0,0x7dc65ba9438210),(9787,0,0x7dc65ba9432810),(9789,0,0x7dc65ba9432180),(9790,0,0x7dc65ba9432108),(9807,0,0x7dc65ba4983210),(9815,0,0x7dc65ba4938210),(9819,0,0x7dc65ba4932810),(9821,0,0x7dc65ba4932180),(9822,0,0x7dc65ba4932108),(9831,0,0x7dc65ba4398210),(9835,0,0x7dc65ba4392810),(9837,0,0x7dc65ba4392180),(9838,0,0x7dc65ba4392108),(9843,0,0x7dc65ba4329810),(9845,0,0x7dc65ba4329180),(9846,0,0x7dc65ba4329108),(9849,0,0x7dc65ba4321980),(9850,0,0x7dc65ba4321908),(9852,0,0x7dc65ba4321098),(9871,0,0x7dc65b4a983210),(9879,0,0x7dc65b4a938210),(9883,0,0x7dc65b4a932810),(9885,0,0x7dc65b4a932180),(9886,0,0x7dc65b4a932108),(9895,0,0x7dc65b4a398210),(9899,0,0x7dc65b4a392810),(9901,0,0x7dc65b4a392180)]

def c14_8_start19 : List (ℕ × ℕ × ℕ) :=
  [(9902,0,0x7dc65b4a392108),(9907,0,0x7dc65b4a329810),(9909,0,0x7dc65b4a329180),(9910,0,0x7dc65b4a329108),(9913,0,0x7dc65b4a321980),(9914,0,0x7dc65b4a321908),(9916,0,0x7dc65b4a321098),(9927,0,0x7dc65b43a98210),(9931,0,0x7dc65b43a92810),(9933,0,0x7dc65b43a92180),(9934,0,0x7dc65b43a92108),(9939,0,0x7dc65b43a29810),(9941,0,0x7dc65b43a29180),(9942,0,0x7dc65b43a29108),(9945,0,0x7dc65b43a21980),(9946,0,0x7dc65b43a21908),(9948,0,0x7dc65b43a21098),(9955,0,0x7dc65b432a9810),(9957,0,0x7dc65b432a9180),(9958,0,0x7dc65b432a9108),(9961,0,0x7dc65b432a1980),(9962,0,0x7dc65b432a1908),(9964,0,0x7dc65b432a1098),(9969,0,0x7dc65b4321a980),(9970,0,0x7dc65b4321a908),(9972,0,0x7dc65b4321a098),(9976,0,0x7dc65b43210a98),(9999,0,0x7dc654ba983210),(10007,0,0x7dc654ba938210),(10011,0,0x7dc654ba932810),(10013,0,0x7dc654ba932180),(10014,0,0x7dc654ba932108),(10023,0,0x7dc654ba398210),(10027,0,0x7dc654ba392810),(10029,0,0x7dc654ba392180),(10030,0,0x7dc654ba392108),(10035,0,0x7dc654ba329810),(10037,0,0x7dc654ba329180),(10038,0,0x7dc654ba329108),(10041,0,0x7dc654ba321980),(10042,0,0x7dc654ba321908),(10044,0,0x7dc654ba321098),(10055,0,0x7dc654b3a98210),(10059,0,0x7dc654b3a92810),(10061,0,0x7dc654b3a92180),(10062,0,0x7dc654b3a92108),(10067,0,0x7dc654b3a29810),(10069,0,0x7dc654b3a29180),(10070,0,0x7dc654b3a29108),(10073,0,0x7dc654b3a21980),(10074,0,0x7dc654b3a21908),(10076,0,0x7dc654b3a21098),(10083,0,0x7dc654b32a9810),(10085,0,0x7dc654b32a9180),(10086,0,0x7dc654b32a9108),(10089,0,0x7dc654b32a1980),(10090,0,0x7dc654b32a1908),(10092,0,0x7dc654b32a1098),(10097,0,0x7dc654b321a980),(10098,0,0x7dc654b321a908),(10100,0,0x7dc654b321a098),(10104,0,0x7dc654b3210a98),(10119,0,0x7dc6543ba98210),(10123,0,0x7dc6543ba92810),(10125,0,0x7dc6543ba92180),(10126,0,0x7dc6543ba92108),(10131,0,0x7dc6543ba29810),(10133,0,0x7dc6543ba29180),(10134,0,0x7dc6543ba29108),(10137,0,0x7dc6543ba21980),(10138,0,0x7dc6543ba21908),(10140,0,0x7dc6543ba21098),(10147,0,0x7dc6543b2a9810),(10149,0,0x7dc6543b2a9180),(10150,0,0x7dc6543b2a9108),(10153,0,0x7dc6543b2a1980),(10154,0,0x7dc6543b2a1908),(10156,0,0x7dc6543b2a1098),(10161,0,0x7dc6543b21a980),(10162,0,0x7dc6543b21a908)]

def c14_8_start20 : List (ℕ × ℕ × ℕ) :=
  [(10164,0,0x7dc6543b21a098),(10168,0,0x7dc6543b210a98),(10179,0,0x7dc65432ba9810),(10181,0,0x7dc65432ba9180),(10182,0,0x7dc65432ba9108),(10185,0,0x7dc65432ba1980),(10186,0,0x7dc65432ba1908),(10188,0,0x7dc65432ba1098),(10193,0,0x7dc65432b1a980),(10194,0,0x7dc65432b1a908),(10196,0,0x7dc65432b1a098),(10200,0,0x7dc65432b10a98),(10209,0,0x7dc654321ba980),(10210,0,0x7dc654321ba908),(10212,0,0x7dc654321ba098),(10216,0,0x7dc654321b0a98),(10224,0,0x7dc6543210ba98),(10303,0,0x7d6cba98543210),(10335,0,0x7d6cba95843210),(10351,0,0x7d6cba95483210),(10359,0,0x7d6cba95438210),(10363,0,0x7d6cba95432810),(10365,0,0x7d6cba95432180),(10366,0,0x7d6cba95432108),(10399,0,0x7d6cba59843210),(10415,0,0x7d6cba59483210),(10423,0,0x7d6cba59438210),(10427,0,0x7d6cba59432810),(10429,0,0x7d6cba59432180),(10430,0,0x7d6cba59432108),(10447,0,0x7d6cba54983210),(10455,0,0x7d6cba54938210),(10459,0,0x7d6cba54932810),(10461,0,0x7d6cba54932180),(10462,0,0x7d6cba54932108),(10471,0,0x7d6cba54398210),(10475,0,0x7d6cba54392810),(10477,0,0x7d6cba54392180),(10478,0,0x7d6cba54392108),(10483,0,0x7d6cba54329810),(10485,0,0x7d6cba54329180),(10486,0,0x7d6cba54329108),(10489,0,0x7d6cba54321980),(10490,0,0x7d6cba54321908),(10492,0,0x7d6cba54321098),(10527,0,0x7d6cb5a9843210),(10543,0,0x7d6cb5a9483210),(10551,0,0x7d6cb5a9438210),(10555,0,0x7d6cb5a9432810),(10557,0,0x7d6cb5a9432180),(10558,0,0x7d6cb5a9432108),(10575,0,0x7d6cb5a4983210),(10583,0,0x7d6cb5a4938210),(10587,0,0x7d6cb5a4932810),(10589,0,0x7d6cb5a4932180),(10590,0,0x7d6cb5a4932108),(10599,0,0x7d6cb5a4398210),(10603,0,0x7d6cb5a4392810),(10605,0,0x7d6cb5a4392180),(10606,0,0x7d6cb5a4392108),(10611,0,0x7d6cb5a4329810),(10613,0,0x7d6cb5a4329180),(10614,0,0x7d6cb5a4329108),(10617,0,0x7d6cb5a4321980),(10618,0,0x7d6cb5a4321908),(10620,0,0x7d6cb5a4321098),(10639,0,0x7d6cb54a983210),(10647,0,0x7d6cb54a938210),(10651,0,0x7d6cb54a932810),(10653,0,0x7d6cb54a932180),(10654,0,0x7d6cb54a932108),(10663,0,0x7d6cb54a398210),(10667,0,0x7d6cb54a392810),(10669,0,0x7d6cb54a392180),(10670,0,0x7d6cb54a392108),(10675,0,0x7d6cb54a329810),(10677,0,0x7d6cb54a329180),(10678,0,0x7d6cb54a329108),(10681,0,0x7d6cb54a321980),(10682,0,0x7d6cb54a321908)]

def c14_8_start21 : List (ℕ × ℕ × ℕ) :=
  [(10684,0,0x7d6cb54a321098),(10695,0,0x7d6cb543a98210),(10699,0,0x7d6cb543a92810),(10701,0,0x7d6cb543a92180),(10702,0,0x7d6cb543a92108),(10707,0,0x7d6cb543a29810),(10709,0,0x7d6cb543a29180),(10710,0,0x7d6cb543a29108),(10713,0,0x7d6cb543a21980),(10714,0,0x7d6cb543a21908),(10716,0,0x7d6cb543a21098),(10723,0,0x7d6cb5432a9810),(10725,0,0x7d6cb5432a9180),(10726,0,0x7d6cb5432a9108),(10729,0,0x7d6cb5432a1980),(10730,0,0x7d6cb5432a1908),(10732,0,0x7d6cb5432a1098),(10737,0,0x7d6cb54321a980),(10738,0,0x7d6cb54321a908),(10740,0,0x7d6cb54321a098),(10744,0,0x7d6cb543210a98),(10783,0,0x7d6c5ba9843210),(10799,0,0x7d6c5ba9483210),(10807,0,0x7d6c5ba9438210),(10811,0,0x7d6c5ba9432810),(10813,0,0x7d6c5ba9432180),(10814,0,0x7d6c5ba9432108),(10831,0,0x7d6c5ba4983210),(10839,0,0x7d6c5ba4938210),(10843,0,0x7d6c5ba4932810),(10845,0,0x7d6c5ba4932180),(10846,0,0x7d6c5ba4932108),(10855,0,0x7d6c5ba4398210),(10859,0,0x7d6c5ba4392810),(10861,0,0x7d6c5ba4392180),(10862,0,0x7d6c5ba4392108),(10867,0,0x7d6c5ba4329810),(10869,0,0x7d6c5ba4329180),(10870,0,0x7d6c5ba4329108),(10873,0,0x7d6c5ba4321980),(10874,0,0x7d6c5ba4321908),(10876,0,0x7d6c5ba4321098),(10895,0,0x7d6c5b4a983210),(10903,0,0x7d6c5b4a938210),(10907,0,0x7d6c5b4a932810),(10909,0,0x7d6c5b4a932180),(10910,0,0x7d6c5b4a932108),(10919,0,0x7d6c5b4a398210),(10923,0,0x7d6c5b4a392810),(10925,0,0x7d6c5b4a392180),(10926,0,0x7d6c5b4a392108),(10931,0,0x7d6c5b4a329810),(10933,0,0x7d6c5b4a329180),(10934,0,0x7d6c5b4a329108),(10937,0,0x7d6c5b4a321980),(10938,0,0x7d6c5b4a321908),(10940,0,0x7d6c5b4a321098),(10951,0,0x7d6c5b43a98210),(10955,0,0x7d6c5b43a92810),(10957,0,0x7d6c5b43a92180),(10958,0,0x7d6c5b43a92108),(10963,0,0x7d6c5b43a29810),(10965,0,0x7d6c5b43a29180),(10966,0,0x7d6c5b43a29108),(10969,0,0x7d6c5b43a21980),(10970,0,0x7d6c5b43a21908),(10972,0,0x7d6c5b43a21098),(10979,0,0x7d6c5b432a9810),(10981,0,0x7d6c5b432a9180),(10982,0,0x7d6c5b432a9108),(10985,0,0x7d6c5b432a1980),(10986,0,0x7d6c5b432a1908),(10988,0,0x7d6c5b432a1098),(10993,0,0x7d6c5b4321a980),(10994,0,0x7d6c5b4321a908),(10996,0,0x7d6c5b4321a098),(11000,0,0x7d6c5b43210a98),(11023,0,0x7d6c54ba983210),(11031,0,0x7d6c54ba938210),(11035,0,0x7d6c54ba932810)]

def c14_8_start22 : List (ℕ × ℕ × ℕ) :=
  [(11037,0,0x7d6c54ba932180),(11038,0,0x7d6c54ba932108),(11047,0,0x7d6c54ba398210),(11051,0,0x7d6c54ba392810),(11053,0,0x7d6c54ba392180),(11054,0,0x7d6c54ba392108),(11059,0,0x7d6c54ba329810),(11061,0,0x7d6c54ba329180),(11062,0,0x7d6c54ba329108),(11065,0,0x7d6c54ba321980),(11066,0,0x7d6c54ba321908),(11068,0,0x7d6c54ba321098),(11079,0,0x7d6c54b3a98210),(11083,0,0x7d6c54b3a92810),(11085,0,0x7d6c54b3a92180),(11086,0,0x7d6c54b3a92108),(11091,0,0x7d6c54b3a29810),(11093,0,0x7d6c54b3a29180),(11094,0,0x7d6c54b3a29108),(11097,0,0x7d6c54b3a21980),(11098,0,0x7d6c54b3a21908),(11100,0,0x7d6c54b3a21098),(11107,0,0x7d6c54b32a9810),(11109,0,0x7d6c54b32a9180),(11110,0,0x7d6c54b32a9108),(11113,0,0x7d6c54b32a1980),(11114,0,0x7d6c54b32a1908),(11116,0,0x7d6c54b32a1098),(11121,0,0x7d6c54b321a980),(11122,0,0x7d6c54b321a908),(11124,0,0x7d6c54b321a098),(11128,0,0x7d6c54b3210a98),(11143,0,0x7d6c543ba98210),(11147,0,0x7d6c543ba92810),(11149,0,0x7d6c543ba92180),(11150,0,0x7d6c543ba92108),(11155,0,0x7d6c543ba29810),(11157,0,0x7d6c543ba29180),(11158,0,0x7d6c543ba29108),(11161,0,0x7d6c543ba21980),(11162,0,0x7d6c543ba21908),(11164,0,0x7d6c543ba21098),(11171,0,0x7d6c543b2a9810),(11173,0,0x7d6c543b2a9180),(11174,0,0x7d6c543b2a9108),(11177,0,0x7d6c543b2a1980),(11178,0,0x7d6c543b2a1908),(11180,0,0x7d6c543b2a1098),(11185,0,0x7d6c543b21a980),(11186,0,0x7d6c543b21a908),(11188,0,0x7d6c543b21a098),(11192,0,0x7d6c543b210a98),(11203,0,0x7d6c5432ba9810),(11205,0,0x7d6c5432ba9180),(11206,0,0x7d6c5432ba9108),(11209,0,0x7d6c5432ba1980),(11210,0,0x7d6c5432ba1908),(11212,0,0x7d6c5432ba1098),(11217,0,0x7d6c5432b1a980),(11218,0,0x7d6c5432b1a908),(11220,0,0x7d6c5432b1a098),(11224,0,0x7d6c5432b10a98),(11233,0,0x7d6c54321ba980),(11234,0,0x7d6c54321ba908),(11236,0,0x7d6c54321ba098),(11240,0,0x7d6c54321b0a98),(11248,0,0x7d6c543210ba98),(11295,0,0x7d65cba9843210),(11311,0,0x7d65cba9483210),(11319,0,0x7d65cba9438210),(11323,0,0x7d65cba9432810),(11325,0,0x7d65cba9432180),(11326,0,0x7d65cba9432108),(11343,0,0x7d65cba4983210),(11351,0,0x7d65cba4938210),(11355,0,0x7d65cba4932810),(11357,0,0x7d65cba4932180),(11358,0,0x7d65cba4932108),(11367,0,0x7d65cba4398210),(11371,0,0x7d65cba4392810)]

def c14_8_start23 : List (ℕ × ℕ × ℕ) :=
  [(11373,0,0x7d65cba4392180),(11374,0,0x7d65cba4392108),(11379,0,0x7d65cba4329810),(11381,0,0x7d65cba4329180),(11382,0,0x7d65cba4329108),(11385,0,0x7d65cba4321980),(11386,0,0x7d65cba4321908),(11388,0,0x7d65cba4321098),(11407,0,0x7d65cb4a983210),(11415,0,0x7d65cb4a938210),(11419,0,0x7d65cb4a932810),(11421,0,0x7d65cb4a932180),(11422,0,0x7d65cb4a932108),(11431,0,0x7d65cb4a398210),(11435,0,0x7d65cb4a392810),(11437,0,0x7d65cb4a392180),(11438,0,0x7d65cb4a392108),(11443,0,0x7d65cb4a329810),(11445,0,0x7d65cb4a329180),(11446,0,0x7d65cb4a329108),(11449,0,0x7d65cb4a321980),(11450,0,0x7d65cb4a321908),(11452,0,0x7d65cb4a321098),(11463,0,0x7d65cb43a98210),(11467,0,0x7d65cb43a92810),(11469,0,0x7d65cb43a92180),(11470,0,0x7d65cb43a92108),(11475,0,0x7d65cb43a29810),(11477,0,0x7d65cb43a29180),(11478,0,0x7d65cb43a29108),(11481,0,0x7d65cb43a21980),(11482,0,0x7d65cb43a21908),(11484,0,0x7d65cb43a21098),(11491,0,0x7d65cb432a9810),(11493,0,0x7d65cb432a9180),(11494,0,0x7d65cb432a9108),(11497,0,0x7d65cb432a1980),(11498,0,0x7d65cb432a1908),(11500,0,0x7d65cb432a1098),(11505,0,0x7d65cb4321a980),(11506,0,0x7d65cb4321a908),(11508,0,0x7d65cb4321a098),(11512,0,0x7d65cb43210a98),(11535,0,0x7d65c4ba983210),(11543,0,0x7d65c4ba938210),(11547,0,0x7d65c4ba932810),(11549,0,0x7d65c4ba932180),(11550,0,0x7d65c4ba932108),(11559,0,0x7d65c4ba398210),(11563,0,0x7d65c4ba392810),(11565,0,0x7d65c4ba392180),(11566,0,0x7d65c4ba392108),(11571,0,0x7d65c4ba329810),(11573,0,0x7d65c4ba329180),(11574,0,0x7d65c4ba329108),(11577,0,0x7d65c4ba321980),(11578,0,0x7d65c4ba321908),(11580,0,0x7d65c4ba321098),(11591,0,0x7d65c4b3a98210),(11595,0,0x7d65c4b3a92810),(11597,0,0x7d65c4b3a92180),(11598,0,0x7d65c4b3a92108),(11603,0,0x7d65c4b3a29810),(11605,0,0x7d65c4b3a29180),(11606,0,0x7d65c4b3a29108),(11609,0,0x7d65c4b3a21980),(11610,0,0x7d65c4b3a21908),(11612,0,0x7d65c4b3a21098),(11619,0,0x7d65c4b32a9810),(11621,0,0x7d65c4b32a9180),(11622,0,0x7d65c4b32a9108),(11625,0,0x7d65c4b32a1980),(11626,0,0x7d65c4b32a1908),(11628,0,0x7d65c4b32a1098),(11633,0,0x7d65c4b321a980),(11634,0,0x7d65c4b321a908),(11636,0,0x7d65c4b321a098),(11640,0,0x7d65c4b3210a98),(11655,0,0x7d65c43ba98210),(11659,0,0x7d65c43ba92810)]

def c14_8_start24 : List (ℕ × ℕ × ℕ) :=
  [(11661,0,0x7d65c43ba92180),(11662,0,0x7d65c43ba92108),(11667,0,0x7d65c43ba29810),(11669,0,0x7d65c43ba29180),(11670,0,0x7d65c43ba29108),(11673,0,0x7d65c43ba21980),(11674,0,0x7d65c43ba21908),(11676,0,0x7d65c43ba21098),(11683,0,0x7d65c43b2a9810),(11685,0,0x7d65c43b2a9180),(11686,0,0x7d65c43b2a9108),(11689,0,0x7d65c43b2a1980),(11690,0,0x7d65c43b2a1908),(11692,0,0x7d65c43b2a1098),(11697,0,0x7d65c43b21a980),(11698,0,0x7d65c43b21a908),(11700,0,0x7d65c43b21a098),(11704,0,0x7d65c43b210a98),(11715,0,0x7d65c432ba9810),(11717,0,0x7d65c432ba9180),(11718,0,0x7d65c432ba9108),(11721,0,0x7d65c432ba1980),(11722,0,0x7d65c432ba1908),(11724,0,0x7d65c432ba1098),(11729,0,0x7d65c432b1a980),(11730,0,0x7d65c432b1a908),(11732,0,0x7d65c432b1a098),(11736,0,0x7d65c432b10a98),(11745,0,0x7d65c4321ba980),(11746,0,0x7d65c4321ba908),(11748,0,0x7d65c4321ba098),(11752,0,0x7d65c4321b0a98),(11760,0,0x7d65c43210ba98),(11791,0,0x7d654cba983210),(11799,0,0x7d654cba938210),(11803,0,0x7d654cba932810),(11805,0,0x7d654cba932180),(11806,0,0x7d654cba932108),(11815,0,0x7d654cba398210),(11819,0,0x7d654cba392810),(11821,0,0x7d654cba392180),(11822,0,0x7d654cba392108),(11827,0,0x7d654cba329810),(11829,0,0x7d654cba329180),(11830,0,0x7d654cba329108),(11833,0,0x7d654cba321980),(11834,0,0x7d654cba321908),(11836,0,0x7d654cba321098),(11847,0,0x7d654cb3a98210),(11851,0,0x7d654cb3a92810),(11853,0,0x7d654cb3a92180),(11854,0,0x7d654cb3a92108),(11859,0,0x7d654cb3a29810),(11861,0,0x7d654cb3a29180),(11862,0,0x7d654cb3a29108),(11865,0,0x7d654cb3a21980),(11866,0,0x7d654cb3a21908),(11868,0,0x7d654cb3a21098),(11875,0,0x7d654cb32a9810),(11877,0,0x7d654cb32a9180),(11878,0,0x7d654cb32a9108),(11881,0,0x7d654cb32a1980),(11882,0,0x7d654cb32a1908),(11884,0,0x7d654cb32a1098),(11889,0,0x7d654cb321a980),(11890,0,0x7d654cb321a908),(11892,0,0x7d654cb321a098),(11896,0,0x7d654cb3210a98),(11911,0,0x7d654c3ba98210),(11915,0,0x7d654c3ba92810),(11917,0,0x7d654c3ba92180),(11918,0,0x7d654c3ba92108),(11923,0,0x7d654c3ba29810),(11925,0,0x7d654c3ba29180),(11926,0,0x7d654c3ba29108),(11929,0,0x7d654c3ba21980),(11930,0,0x7d654c3ba21908),(11932,0,0x7d654c3ba21098),(11939,0,0x7d654c3b2a9810),(11941,0,0x7d654c3b2a9180)]

def c14_8_start25 : List (ℕ × ℕ × ℕ) :=
  [(11942,0,0x7d654c3b2a9108),(11945,0,0x7d654c3b2a1980),(11946,0,0x7d654c3b2a1908),(11948,0,0x7d654c3b2a1098),(11953,0,0x7d654c3b21a980),(11954,0,0x7d654c3b21a908),(11956,0,0x7d654c3b21a098),(11960,0,0x7d654c3b210a98),(11971,0,0x7d654c32ba9810),(11973,0,0x7d654c32ba9180),(11974,0,0x7d654c32ba9108),(11977,0,0x7d654c32ba1980),(11978,0,0x7d654c32ba1908),(11980,0,0x7d654c32ba1098),(11985,0,0x7d654c32b1a980),(11986,0,0x7d654c32b1a908),(11988,0,0x7d654c32b1a098),(11992,0,0x7d654c32b10a98),(12001,0,0x7d654c321ba980),(12002,0,0x7d654c321ba908),(12004,0,0x7d654c321ba098),(12008,0,0x7d654c321b0a98),(12016,0,0x7d654c3210ba98),(12039,0,0x7d6543cba98210),(12043,0,0x7d6543cba92810),(12045,0,0x7d6543cba92180),(12046,0,0x7d6543cba92108),(12051,0,0x7d6543cba29810),(12053,0,0x7d6543cba29180),(12054,0,0x7d6543cba29108),(12057,0,0x7d6543cba21980),(12058,0,0x7d6543cba21908),(12060,0,0x7d6543cba21098),(12067,0,0x7d6543cb2a9810),(12069,0,0x7d6543cb2a9180),(12070,0,0x7d6543cb2a9108),(12073,0,0x7d6543cb2a1980),(12074,0,0x7d6543cb2a1908),(12076,0,0x7d6543cb2a1098),(12081,0,0x7d6543cb21a980),(12082,0,0x7d6543cb21a908),(12084,0,0x7d6543cb21a098),(12088,0,0x7d6543cb210a98),(12099,0,0x7d6543c2ba9810),(12101,0,0x7d6543c2ba9180),(12102,0,0x7d6543c2ba9108),(12105,0,0x7d6543c2ba1980),(12106,0,0x7d6543c2ba1908),(12108,0,0x7d6543c2ba1098),(12113,0,0x7d6543c2b1a980),(12114,0,0x7d6543c2b1a908),(12116,0,0x7d6543c2b1a098),(12120,0,0x7d6543c2b10a98),(12129,0,0x7d6543c21ba980),(12130,0,0x7d6543c21ba908),(12132,0,0x7d6543c21ba098),(12136,0,0x7d6543c21b0a98),(12144,0,0x7d6543c210ba98),(12163,0,0x7d65432cba9810),(12165,0,0x7d65432cba9180),(12166,0,0x7d65432cba9108),(12169,0,0x7d65432cba1980),(12170,0,0x7d65432cba1908),(12172,0,0x7d65432cba1098),(12177,0,0x7d65432cb1a980),(12178,0,0x7d65432cb1a908),(12180,0,0x7d65432cb1a098),(12184,0,0x7d65432cb10a98),(12193,0,0x7d65432c1ba980),(12194,0,0x7d65432c1ba908),(12196,0,0x7d65432c1ba098),(12200,0,0x7d65432c1b0a98),(12208,0,0x7d65432c10ba98),(12225,0,0x7d654321cba980),(12226,0,0x7d654321cba908),(12228,0,0x7d654321cba098),(12232,0,0x7d654321cb0a98),(12240,0,0x7d654321c0ba98),(12256,0,0x7d6543210cba98),(12351,0,0x76dcba98543210)]

def c14_8_start26 : List (ℕ × ℕ × ℕ) :=
  [(12383,0,0x76dcba95843210),(12399,0,0x76dcba95483210),(12407,0,0x76dcba95438210),(12411,0,0x76dcba95432810),(12413,0,0x76dcba95432180),(12414,0,0x76dcba95432108),(12447,0,0x76dcba59843210),(12463,0,0x76dcba59483210),(12471,0,0x76dcba59438210),(12475,0,0x76dcba59432810),(12477,0,0x76dcba59432180),(12478,0,0x76dcba59432108),(12495,0,0x76dcba54983210),(12503,0,0x76dcba54938210),(12507,0,0x76dcba54932810),(12509,0,0x76dcba54932180),(12510,0,0x76dcba54932108),(12519,0,0x76dcba54398210),(12523,0,0x76dcba54392810),(12525,0,0x76dcba54392180),(12526,0,0x76dcba54392108),(12531,0,0x76dcba54329810),(12533,0,0x76dcba54329180),(12534,0,0x76dcba54329108),(12537,0,0x76dcba54321980),(12538,0,0x76dcba54321908),(12540,0,0x76dcba54321098),(12575,0,0x76dcb5a9843210),(12591,0,0x76dcb5a9483210),(12599,0,0x76dcb5a9438210),(12603,0,0x76dcb5a9432810),(12605,0,0x76dcb5a9432180),(12606,0,0x76dcb5a9432108),(12623,0,0x76dcb5a4983210),(12631,0,0x76dcb5a4938210),(12635,0,0x76dcb5a4932810),(12637,0,0x76dcb5a4932180),(12638,0,0x76dcb5a4932108),(12647,0,0x76dcb5a4398210),(12651,0,0x76dcb5a4392810),(12653,0,0x76dcb5a4392180),(12654,0,0x76dcb5a4392108),(12659,0,0x76dcb5a4329810),(12661,0,0x76dcb5a4329180),(12662,0,0x76dcb5a4329108),(12665,0,0x76dcb5a4321980),(12666,0,0x76dcb5a4321908),(12668,0,0x76dcb5a4321098),(12687,0,0x76dcb54a983210),(12695,0,0x76dcb54a938210),(12699,0,0x76dcb54a932810),(12701,0,0x76dcb54a932180),(12702,0,0x76dcb54a932108),(12711,0,0x76dcb54a398210),(12715,0,0x76dcb54a392810),(12717,0,0x76dcb54a392180),(12718,0,0x76dcb54a392108),(12723,0,0x76dcb54a329810),(12725,0,0x76dcb54a329180),(12726,0,0x76dcb54a329108),(12729,0,0x76dcb54a321980),(12730,0,0x76dcb54a321908),(12732,0,0x76dcb54a321098),(12743,0,0x76dcb543a98210),(12747,0,0x76dcb543a92810),(12749,0,0x76dcb543a92180),(12750,0,0x76dcb543a92108),(12755,0,0x76dcb543a29810),(12757,0,0x76dcb543a29180),(12758,0,0x76dcb543a29108),(12761,0,0x76dcb543a21980),(12762,0,0x76dcb543a21908),(12764,0,0x76dcb543a21098),(12771,0,0x76dcb5432a9810),(12773,0,0x76dcb5432a9180),(12774,0,0x76dcb5432a9108),(12777,0,0x76dcb5432a1980),(12778,0,0x76dcb5432a1908),(12780,0,0x76dcb5432a1098),(12785,0,0x76dcb54321a980)]

def c14_8_start27 : List (ℕ × ℕ × ℕ) :=
  [(12786,0,0x76dcb54321a908),(12788,0,0x76dcb54321a098),(12792,0,0x76dcb543210a98),(12831,0,0x76dc5ba9843210),(12847,0,0x76dc5ba9483210),(12855,0,0x76dc5ba9438210),(12859,0,0x76dc5ba9432810),(12861,0,0x76dc5ba9432180),(12862,0,0x76dc5ba9432108),(12879,0,0x76dc5ba4983210),(12887,0,0x76dc5ba4938210),(12891,0,0x76dc5ba4932810),(12893,0,0x76dc5ba4932180),(12894,0,0x76dc5ba4932108),(12903,0,0x76dc5ba4398210),(12907,0,0x76dc5ba4392810),(12909,0,0x76dc5ba4392180),(12910,0,0x76dc5ba4392108),(12915,0,0x76dc5ba4329810),(12917,0,0x76dc5ba4329180),(12918,0,0x76dc5ba4329108),(12921,0,0x76dc5ba4321980),(12922,0,0x76dc5ba4321908),(12924,0,0x76dc5ba4321098),(12943,0,0x76dc5b4a983210),(12951,0,0x76dc5b4a938210),(12955,0,0x76dc5b4a932810),(12957,0,0x76dc5b4a932180),(12958,0,0x76dc5b4a932108),(12967,0,0x76dc5b4a398210),(12971,0,0x76dc5b4a392810),(12973,0,0x76dc5b4a392180),(12974,0,0x76dc5b4a392108),(12979,0,0x76dc5b4a329810),(12981,0,0x76dc5b4a329180),(12982,0,0x76dc5b4a329108),(12985,0,0x76dc5b4a321980),(12986,0,0x76dc5b4a321908),(12988,0,0x76dc5b4a321098),(12999,0,0x76dc5b43a98210),(13003,0,0x76dc5b43a92810),(13005,0,0x76dc5b43a92180),(13006,0,0x76dc5b43a92108),(13011,0,0x76dc5b43a29810),(13013,0,0x76dc5b43a29180),(13014,0,0x76dc5b43a29108),(13017,0,0x76dc5b43a21980),(13018,0,0x76dc5b43a21908),(13020,0,0x76dc5b43a21098),(13027,0,0x76dc5b432a9810),(13029,0,0x76dc5b432a9180),(13030,0,0x76dc5b432a9108),(13033,0,0x76dc5b432a1980),(13034,0,0x76dc5b432a1908),(13036,0,0x76dc5b432a1098),(13041,0,0x76dc5b4321a980),(13042,0,0x76dc5b4321a908),(13044,0,0x76dc5b4321a098),(13048,0,0x76dc5b43210a98),(13071,0,0x76dc54ba983210),(13079,0,0x76dc54ba938210),(13083,0,0x76dc54ba932810),(13085,0,0x76dc54ba932180),(13086,0,0x76dc54ba932108),(13095,0,0x76dc54ba398210),(13099,0,0x76dc54ba392810),(13101,0,0x76dc54ba392180),(13102,0,0x76dc54ba392108),(13107,0,0x76dc54ba329810),(13109,0,0x76dc54ba329180),(13110,0,0x76dc54ba329108),(13113,0,0x76dc54ba321980),(13114,0,0x76dc54ba321908),(13116,0,0x76dc54ba321098),(13127,0,0x76dc54b3a98210),(13131,0,0x76dc54b3a92810),(13133,0,0x76dc54b3a92180),(13134,0,0x76dc54b3a92108),(13139,0,0x76dc54b3a29810),(13141,0,0x76dc54b3a29180)]

def c14_8_start28 : List (ℕ × ℕ × ℕ) :=
  [(13142,0,0x76dc54b3a29108),(13145,0,0x76dc54b3a21980),(13146,0,0x76dc54b3a21908),(13148,0,0x76dc54b3a21098),(13155,0,0x76dc54b32a9810),(13157,0,0x76dc54b32a9180),(13158,0,0x76dc54b32a9108),(13161,0,0x76dc54b32a1980),(13162,0,0x76dc54b32a1908),(13164,0,0x76dc54b32a1098),(13169,0,0x76dc54b321a980),(13170,0,0x76dc54b321a908),(13172,0,0x76dc54b321a098),(13176,0,0x76dc54b3210a98),(13191,0,0x76dc543ba98210),(13195,0,0x76dc543ba92810),(13197,0,0x76dc543ba92180),(13198,0,0x76dc543ba92108),(13203,0,0x76dc543ba29810),(13205,0,0x76dc543ba29180),(13206,0,0x76dc543ba29108),(13209,0,0x76dc543ba21980),(13210,0,0x76dc543ba21908),(13212,0,0x76dc543ba21098),(13219,0,0x76dc543b2a9810),(13221,0,0x76dc543b2a9180),(13222,0,0x76dc543b2a9108),(13225,0,0x76dc543b2a1980),(13226,0,0x76dc543b2a1908),(13228,0,0x76dc543b2a1098),(13233,0,0x76dc543b21a980),(13234,0,0x76dc543b21a908),(13236,0,0x76dc543b21a098),(13240,0,0x76dc543b210a98),(13251,0,0x76dc5432ba9810),(13253,0,0x76dc5432ba9180),(13254,0,0x76dc5432ba9108),(13257,0,0x76dc5432ba1980),(13258,0,0x76dc5432ba1908),(13260,0,0x76dc5432ba1098),(13265,0,0x76dc5432b1a980),(13266,0,0x76dc5432b1a908),(13268,0,0x76dc5432b1a098),(13272,0,0x76dc5432b10a98),(13281,0,0x76dc54321ba980),(13282,0,0x76dc54321ba908),(13284,0,0x76dc54321ba098),(13288,0,0x76dc54321b0a98),(13296,0,0x76dc543210ba98),(13343,0,0x76d5cba9843210),(13359,0,0x76d5cba9483210),(13367,0,0x76d5cba9438210),(13371,0,0x76d5cba9432810),(13373,0,0x76d5cba9432180),(13374,0,0x76d5cba9432108),(13391,0,0x76d5cba4983210),(13399,0,0x76d5cba4938210),(13403,0,0x76d5cba4932810),(13405,0,0x76d5cba4932180),(13406,0,0x76d5cba4932108),(13415,0,0x76d5cba4398210),(13419,0,0x76d5cba4392810),(13421,0,0x76d5cba4392180),(13422,0,0x76d5cba4392108),(13427,0,0x76d5cba4329810),(13429,0,0x76d5cba4329180),(13430,0,0x76d5cba4329108),(13433,0,0x76d5cba4321980),(13434,0,0x76d5cba4321908),(13436,0,0x76d5cba4321098),(13455,0,0x76d5cb4a983210),(13463,0,0x76d5cb4a938210),(13467,0,0x76d5cb4a932810),(13469,0,0x76d5cb4a932180),(13470,0,0x76d5cb4a932108),(13479,0,0x76d5cb4a398210),(13483,0,0x76d5cb4a392810),(13485,0,0x76d5cb4a392180),(13486,0,0x76d5cb4a392108),(13491,0,0x76d5cb4a329810)]

def c14_8_start29 : List (ℕ × ℕ × ℕ) :=
  [(13493,0,0x76d5cb4a329180),(13494,0,0x76d5cb4a329108),(13497,0,0x76d5cb4a321980),(13498,0,0x76d5cb4a321908),(13500,0,0x76d5cb4a321098),(13511,0,0x76d5cb43a98210),(13515,0,0x76d5cb43a92810),(13517,0,0x76d5cb43a92180),(13518,0,0x76d5cb43a92108),(13523,0,0x76d5cb43a29810),(13525,0,0x76d5cb43a29180),(13526,0,0x76d5cb43a29108),(13529,0,0x76d5cb43a21980),(13530,0,0x76d5cb43a21908),(13532,0,0x76d5cb43a21098),(13539,0,0x76d5cb432a9810),(13541,0,0x76d5cb432a9180),(13542,0,0x76d5cb432a9108),(13545,0,0x76d5cb432a1980),(13546,0,0x76d5cb432a1908),(13548,0,0x76d5cb432a1098),(13553,0,0x76d5cb4321a980),(13554,0,0x76d5cb4321a908),(13556,0,0x76d5cb4321a098),(13560,0,0x76d5cb43210a98),(13583,0,0x76d5c4ba983210),(13591,0,0x76d5c4ba938210),(13595,0,0x76d5c4ba932810),(13597,0,0x76d5c4ba932180),(13598,0,0x76d5c4ba932108),(13607,0,0x76d5c4ba398210),(13611,0,0x76d5c4ba392810),(13613,0,0x76d5c4ba392180),(13614,0,0x76d5c4ba392108),(13619,0,0x76d5c4ba329810),(13621,0,0x76d5c4ba329180),(13622,0,0x76d5c4ba329108),(13625,0,0x76d5c4ba321980),(13626,0,0x76d5c4ba321908),(13628,0,0x76d5c4ba321098),(13639,0,0x76d5c4b3a98210),(13643,0,0x76d5c4b3a92810),(13645,0,0x76d5c4b3a92180),(13646,0,0x76d5c4b3a92108),(13651,0,0x76d5c4b3a29810),(13653,0,0x76d5c4b3a29180),(13654,0,0x76d5c4b3a29108),(13657,0,0x76d5c4b3a21980),(13658,0,0x76d5c4b3a21908),(13660,0,0x76d5c4b3a21098),(13667,0,0x76d5c4b32a9810),(13669,0,0x76d5c4b32a9180),(13670,0,0x76d5c4b32a9108),(13673,0,0x76d5c4b32a1980),(13674,0,0x76d5c4b32a1908),(13676,0,0x76d5c4b32a1098),(13681,0,0x76d5c4b321a980),(13682,0,0x76d5c4b321a908),(13684,0,0x76d5c4b321a098),(13688,0,0x76d5c4b3210a98),(13703,0,0x76d5c43ba98210),(13707,0,0x76d5c43ba92810),(13709,0,0x76d5c43ba92180),(13710,0,0x76d5c43ba92108),(13715,0,0x76d5c43ba29810),(13717,0,0x76d5c43ba29180),(13718,0,0x76d5c43ba29108),(13721,0,0x76d5c43ba21980),(13722,0,0x76d5c43ba21908),(13724,0,0x76d5c43ba21098),(13731,0,0x76d5c43b2a9810),(13733,0,0x76d5c43b2a9180),(13734,0,0x76d5c43b2a9108),(13737,0,0x76d5c43b2a1980),(13738,0,0x76d5c43b2a1908),(13740,0,0x76d5c43b2a1098),(13745,0,0x76d5c43b21a980),(13746,0,0x76d5c43b21a908),(13748,0,0x76d5c43b21a098),(13752,0,0x76d5c43b210a98)]

def c14_8_start30 : List (ℕ × ℕ × ℕ) :=
  [(13763,0,0x76d5c432ba9810),(13765,0,0x76d5c432ba9180),(13766,0,0x76d5c432ba9108),(13769,0,0x76d5c432ba1980),(13770,0,0x76d5c432ba1908),(13772,0,0x76d5c432ba1098),(13777,0,0x76d5c432b1a980),(13778,0,0x76d5c432b1a908),(13780,0,0x76d5c432b1a098),(13784,0,0x76d5c432b10a98),(13793,0,0x76d5c4321ba980),(13794,0,0x76d5c4321ba908),(13796,0,0x76d5c4321ba098),(13800,0,0x76d5c4321b0a98),(13808,0,0x76d5c43210ba98),(13839,0,0x76d54cba983210),(13847,0,0x76d54cba938210),(13851,0,0x76d54cba932810),(13853,0,0x76d54cba932180),(13854,0,0x76d54cba932108),(13863,0,0x76d54cba398210),(13867,0,0x76d54cba392810),(13869,0,0x76d54cba392180),(13870,0,0x76d54cba392108),(13875,0,0x76d54cba329810),(13877,0,0x76d54cba329180),(13878,0,0x76d54cba329108),(13881,0,0x76d54cba321980),(13882,0,0x76d54cba321908),(13884,0,0x76d54cba321098),(13895,0,0x76d54cb3a98210),(13899,0,0x76d54cb3a92810),(13901,0,0x76d54cb3a92180),(13902,0,0x76d54cb3a92108),(13907,0,0x76d54cb3a29810),(13909,0,0x76d54cb3a29180),(13910,0,0x76d54cb3a29108),(13913,0,0x76d54cb3a21980),(13914,0,0x76d54cb3a21908),(13916,0,0x76d54cb3a21098),(13923,0,0x76d54cb32a9810),(13925,0,0x76d54cb32a9180),(13926,0,0x76d54cb32a9108),(13929,0,0x76d54cb32a1980),(13930,0,0x76d54cb32a1908),(13932,0,0x76d54cb32a1098),(13937,0,0x76d54cb321a980),(13938,0,0x76d54cb321a908),(13940,0,0x76d54cb321a098),(13944,0,0x76d54cb3210a98),(13959,0,0x76d54c3ba98210),(13963,0,0x76d54c3ba92810),(13965,0,0x76d54c3ba92180),(13966,0,0x76d54c3ba92108),(13971,0,0x76d54c3ba29810),(13973,0,0x76d54c3ba29180),(13974,0,0x76d54c3ba29108),(13977,0,0x76d54c3ba21980),(13978,0,0x76d54c3ba21908),(13980,0,0x76d54c3ba21098),(13987,0,0x76d54c3b2a9810),(13989,0,0x76d54c3b2a9180),(13990,0,0x76d54c3b2a9108),(13993,0,0x76d54c3b2a1980),(13994,0,0x76d54c3b2a1908),(13996,0,0x76d54c3b2a1098),(14001,0,0x76d54c3b21a980),(14002,0,0x76d54c3b21a908),(14004,0,0x76d54c3b21a098),(14008,0,0x76d54c3b210a98),(14019,0,0x76d54c32ba9810),(14021,0,0x76d54c32ba9180),(14022,0,0x76d54c32ba9108),(14025,0,0x76d54c32ba1980),(14026,0,0x76d54c32ba1908),(14028,0,0x76d54c32ba1098),(14033,0,0x76d54c32b1a980),(14034,0,0x76d54c32b1a908),(14036,0,0x76d54c32b1a098),(14040,0,0x76d54c32b10a98)]

def c14_8_start31 : List (ℕ × ℕ × ℕ) :=
  [(14049,0,0x76d54c321ba980),(14050,0,0x76d54c321ba908),(14052,0,0x76d54c321ba098),(14056,0,0x76d54c321b0a98),(14064,0,0x76d54c3210ba98),(14087,0,0x76d543cba98210),(14091,0,0x76d543cba92810),(14093,0,0x76d543cba92180),(14094,0,0x76d543cba92108),(14099,0,0x76d543cba29810),(14101,0,0x76d543cba29180),(14102,0,0x76d543cba29108),(14105,0,0x76d543cba21980),(14106,0,0x76d543cba21908),(14108,0,0x76d543cba21098),(14115,0,0x76d543cb2a9810),(14117,0,0x76d543cb2a9180),(14118,0,0x76d543cb2a9108),(14121,0,0x76d543cb2a1980),(14122,0,0x76d543cb2a1908),(14124,0,0x76d543cb2a1098),(14129,0,0x76d543cb21a980),(14130,0,0x76d543cb21a908),(14132,0,0x76d543cb21a098),(14136,0,0x76d543cb210a98),(14147,0,0x76d543c2ba9810),(14149,0,0x76d543c2ba9180),(14150,0,0x76d543c2ba9108),(14153,0,0x76d543c2ba1980),(14154,0,0x76d543c2ba1908),(14156,0,0x76d543c2ba1098),(14161,0,0x76d543c2b1a980),(14162,0,0x76d543c2b1a908),(14164,0,0x76d543c2b1a098),(14168,0,0x76d543c2b10a98),(14177,0,0x76d543c21ba980),(14178,0,0x76d543c21ba908),(14180,0,0x76d543c21ba098),(14184,0,0x76d543c21b0a98),(14192,0,0x76d543c210ba98),(14211,0,0x76d5432cba9810),(14213,0,0x76d5432cba9180),(14214,0,0x76d5432cba9108),(14217,0,0x76d5432cba1980),(14218,0,0x76d5432cba1908),(14220,0,0x76d5432cba1098),(14225,0,0x76d5432cb1a980),(14226,0,0x76d5432cb1a908),(14228,0,0x76d5432cb1a098),(14232,0,0x76d5432cb10a98),(14241,0,0x76d5432c1ba980),(14242,0,0x76d5432c1ba908),(14244,0,0x76d5432c1ba098),(14248,0,0x76d5432c1b0a98),(14256,0,0x76d5432c10ba98),(14273,0,0x76d54321cba980),(14274,0,0x76d54321cba908),(14276,0,0x76d54321cba098),(14280,0,0x76d54321cb0a98),(14288,0,0x76d54321c0ba98),(14304,0,0x76d543210cba98),(14367,0,0x765dcba9843210),(14383,0,0x765dcba9483210),(14391,0,0x765dcba9438210),(14395,0,0x765dcba9432810),(14397,0,0x765dcba9432180),(14398,0,0x765dcba9432108),(14415,0,0x765dcba4983210),(14423,0,0x765dcba4938210),(14427,0,0x765dcba4932810),(14429,0,0x765dcba4932180),(14430,0,0x765dcba4932108),(14439,0,0x765dcba4398210),(14443,0,0x765dcba4392810),(14445,0,0x765dcba4392180),(14446,0,0x765dcba4392108),(14451,0,0x765dcba4329810),(14453,0,0x765dcba4329180),(14454,0,0x765dcba4329108),(14457,0,0x765dcba4321980)]

def c14_8_start32 : List (ℕ × ℕ × ℕ) :=
  [(14458,0,0x765dcba4321908),(14460,0,0x765dcba4321098),(14479,0,0x765dcb4a983210),(14487,0,0x765dcb4a938210),(14491,0,0x765dcb4a932810),(14493,0,0x765dcb4a932180),(14494,0,0x765dcb4a932108),(14503,0,0x765dcb4a398210),(14507,0,0x765dcb4a392810),(14509,0,0x765dcb4a392180),(14510,0,0x765dcb4a392108),(14515,0,0x765dcb4a329810),(14517,0,0x765dcb4a329180),(14518,0,0x765dcb4a329108),(14521,0,0x765dcb4a321980),(14522,0,0x765dcb4a321908),(14524,0,0x765dcb4a321098),(14535,0,0x765dcb43a98210),(14539,0,0x765dcb43a92810),(14541,0,0x765dcb43a92180),(14542,0,0x765dcb43a92108),(14547,0,0x765dcb43a29810),(14549,0,0x765dcb43a29180),(14550,0,0x765dcb43a29108),(14553,0,0x765dcb43a21980),(14554,0,0x765dcb43a21908),(14556,0,0x765dcb43a21098),(14563,0,0x765dcb432a9810),(14565,0,0x765dcb432a9180),(14566,0,0x765dcb432a9108),(14569,0,0x765dcb432a1980),(14570,0,0x765dcb432a1908),(14572,0,0x765dcb432a1098),(14577,0,0x765dcb4321a980),(14578,0,0x765dcb4321a908),(14580,0,0x765dcb4321a098),(14584,0,0x765dcb43210a98),(14607,0,0x765dc4ba983210),(14615,0,0x765dc4ba938210),(14619,0,0x765dc4ba932810),(14621,0,0x765dc4ba932180),(14622,0,0x765dc4ba932108),(14631,0,0x765dc4ba398210),(14635,0,0x765dc4ba392810),(14637,0,0x765dc4ba392180),(14638,0,0x765dc4ba392108),(14643,0,0x765dc4ba329810),(14645,0,0x765dc4ba329180),(14646,0,0x765dc4ba329108),(14649,0,0x765dc4ba321980),(14650,0,0x765dc4ba321908),(14652,0,0x765dc4ba321098),(14663,0,0x765dc4b3a98210),(14667,0,0x765dc4b3a92810),(14669,0,0x765dc4b3a92180),(14670,0,0x765dc4b3a92108),(14675,0,0x765dc4b3a29810),(14677,0,0x765dc4b3a29180),(14678,0,0x765dc4b3a29108),(14681,0,0x765dc4b3a21980),(14682,0,0x765dc4b3a21908),(14684,0,0x765dc4b3a21098),(14691,0,0x765dc4b32a9810),(14693,0,0x765dc4b32a9180),(14694,0,0x765dc4b32a9108),(14697,0,0x765dc4b32a1980),(14698,0,0x765dc4b32a1908),(14700,0,0x765dc4b32a1098),(14705,0,0x765dc4b321a980),(14706,0,0x765dc4b321a908),(14708,0,0x765dc4b321a098),(14712,0,0x765dc4b3210a98),(14727,0,0x765dc43ba98210),(14731,0,0x765dc43ba92810),(14733,0,0x765dc43ba92180),(14734,0,0x765dc43ba92108),(14739,0,0x765dc43ba29810),(14741,0,0x765dc43ba29180),(14742,0,0x765dc43ba29108),(14745,0,0x765dc43ba21980)]

def c14_8_start33 : List (ℕ × ℕ × ℕ) :=
  [(14746,0,0x765dc43ba21908),(14748,0,0x765dc43ba21098),(14755,0,0x765dc43b2a9810),(14757,0,0x765dc43b2a9180),(14758,0,0x765dc43b2a9108),(14761,0,0x765dc43b2a1980),(14762,0,0x765dc43b2a1908),(14764,0,0x765dc43b2a1098),(14769,0,0x765dc43b21a980),(14770,0,0x765dc43b21a908),(14772,0,0x765dc43b21a098),(14776,0,0x765dc43b210a98),(14787,0,0x765dc432ba9810),(14789,0,0x765dc432ba9180),(14790,0,0x765dc432ba9108),(14793,0,0x765dc432ba1980),(14794,0,0x765dc432ba1908),(14796,0,0x765dc432ba1098),(14801,0,0x765dc432b1a980),(14802,0,0x765dc432b1a908),(14804,0,0x765dc432b1a098),(14808,0,0x765dc432b10a98),(14817,0,0x765dc4321ba980),(14818,0,0x765dc4321ba908),(14820,0,0x765dc4321ba098),(14824,0,0x765dc4321b0a98),(14832,0,0x765dc43210ba98),(14863,0,0x765d4cba983210),(14871,0,0x765d4cba938210),(14875,0,0x765d4cba932810),(14877,0,0x765d4cba932180),(14878,0,0x765d4cba932108),(14887,0,0x765d4cba398210),(14891,0,0x765d4cba392810),(14893,0,0x765d4cba392180),(14894,0,0x765d4cba392108),(14899,0,0x765d4cba329810),(14901,0,0x765d4cba329180),(14902,0,0x765d4cba329108),(14905,0,0x765d4cba321980),(14906,0,0x765d4cba321908),(14908,0,0x765d4cba321098),(14919,0,0x765d4cb3a98210),(14923,0,0x765d4cb3a92810),(14925,0,0x765d4cb3a92180),(14926,0,0x765d4cb3a92108),(14931,0,0x765d4cb3a29810),(14933,0,0x765d4cb3a29180),(14934,0,0x765d4cb3a29108),(14937,0,0x765d4cb3a21980),(14938,0,0x765d4cb3a21908),(14940,0,0x765d4cb3a21098),(14947,0,0x765d4cb32a9810),(14949,0,0x765d4cb32a9180),(14950,0,0x765d4cb32a9108),(14953,0,0x765d4cb32a1980),(14954,0,0x765d4cb32a1908),(14956,0,0x765d4cb32a1098),(14961,0,0x765d4cb321a980),(14962,0,0x765d4cb321a908),(14964,0,0x765d4cb321a098),(14968,0,0x765d4cb3210a98),(14983,0,0x765d4c3ba98210),(14987,0,0x765d4c3ba92810),(14989,0,0x765d4c3ba92180),(14990,0,0x765d4c3ba92108),(14995,0,0x765d4c3ba29810),(14997,0,0x765d4c3ba29180),(14998,0,0x765d4c3ba29108),(15001,0,0x765d4c3ba21980),(15002,0,0x765d4c3ba21908),(15004,0,0x765d4c3ba21098),(15011,0,0x765d4c3b2a9810),(15013,0,0x765d4c3b2a9180),(15014,0,0x765d4c3b2a9108),(15017,0,0x765d4c3b2a1980),(15018,0,0x765d4c3b2a1908),(15020,0,0x765d4c3b2a1098),(15025,0,0x765d4c3b21a980),(15026,0,0x765d4c3b21a908)]

def c14_8_start34 : List (ℕ × ℕ × ℕ) :=
  [(15028,0,0x765d4c3b21a098),(15032,0,0x765d4c3b210a98),(15043,0,0x765d4c32ba9810),(15045,0,0x765d4c32ba9180),(15046,0,0x765d4c32ba9108),(15049,0,0x765d4c32ba1980),(15050,0,0x765d4c32ba1908),(15052,0,0x765d4c32ba1098),(15057,0,0x765d4c32b1a980),(15058,0,0x765d4c32b1a908),(15060,0,0x765d4c32b1a098),(15064,0,0x765d4c32b10a98),(15073,0,0x765d4c321ba980),(15074,0,0x765d4c321ba908),(15076,0,0x765d4c321ba098),(15080,0,0x765d4c321b0a98),(15088,0,0x765d4c3210ba98),(15111,0,0x765d43cba98210),(15115,0,0x765d43cba92810),(15117,0,0x765d43cba92180),(15118,0,0x765d43cba92108),(15123,0,0x765d43cba29810),(15125,0,0x765d43cba29180),(15126,0,0x765d43cba29108),(15129,0,0x765d43cba21980),(15130,0,0x765d43cba21908),(15132,0,0x765d43cba21098),(15139,0,0x765d43cb2a9810),(15141,0,0x765d43cb2a9180),(15142,0,0x765d43cb2a9108),(15145,0,0x765d43cb2a1980),(15146,0,0x765d43cb2a1908),(15148,0,0x765d43cb2a1098),(15153,0,0x765d43cb21a980),(15154,0,0x765d43cb21a908),(15156,0,0x765d43cb21a098),(15160,0,0x765d43cb210a98),(15171,0,0x765d43c2ba9810),(15173,0,0x765d43c2ba9180),(15174,0,0x765d43c2ba9108),(15177,0,0x765d43c2ba1980),(15178,0,0x765d43c2ba1908),(15180,0,0x765d43c2ba1098),(15185,0,0x765d43c2b1a980),(15186,0,0x765d43c2b1a908),(15188,0,0x765d43c2b1a098),(15192,0,0x765d43c2b10a98),(15201,0,0x765d43c21ba980),(15202,0,0x765d43c21ba908),(15204,0,0x765d43c21ba098),(15208,0,0x765d43c21b0a98),(15216,0,0x765d43c210ba98),(15235,0,0x765d432cba9810),(15237,0,0x765d432cba9180),(15238,0,0x765d432cba9108),(15241,0,0x765d432cba1980),(15242,0,0x765d432cba1908),(15244,0,0x765d432cba1098),(15249,0,0x765d432cb1a980),(15250,0,0x765d432cb1a908),(15252,0,0x765d432cb1a098),(15256,0,0x765d432cb10a98),(15265,0,0x765d432c1ba980),(15266,0,0x765d432c1ba908),(15268,0,0x765d432c1ba098),(15272,0,0x765d432c1b0a98),(15280,0,0x765d432c10ba98),(15297,0,0x765d4321cba980),(15298,0,0x765d4321cba908),(15300,0,0x765d4321cba098),(15304,0,0x765d4321cb0a98),(15312,0,0x765d4321c0ba98),(15328,0,0x765d43210cba98),(15375,0,0x7654dcba983210),(15383,0,0x7654dcba938210),(15387,0,0x7654dcba932810),(15389,0,0x7654dcba932180),(15390,0,0x7654dcba932108),(15399,0,0x7654dcba398210),(15403,0,0x7654dcba392810)]

def c14_8_start35 : List (ℕ × ℕ × ℕ) :=
  [(15405,0,0x7654dcba392180),(15406,0,0x7654dcba392108),(15411,0,0x7654dcba329810),(15413,0,0x7654dcba329180),(15414,0,0x7654dcba329108),(15417,0,0x7654dcba321980),(15418,0,0x7654dcba321908),(15420,0,0x7654dcba321098),(15431,0,0x7654dcb3a98210),(15435,0,0x7654dcb3a92810),(15437,0,0x7654dcb3a92180),(15438,0,0x7654dcb3a92108),(15443,0,0x7654dcb3a29810),(15445,0,0x7654dcb3a29180),(15446,0,0x7654dcb3a29108),(15449,0,0x7654dcb3a21980),(15450,0,0x7654dcb3a21908),(15452,0,0x7654dcb3a21098),(15459,0,0x7654dcb32a9810),(15461,0,0x7654dcb32a9180),(15462,0,0x7654dcb32a9108),(15465,0,0x7654dcb32a1980),(15466,0,0x7654dcb32a1908),(15468,0,0x7654dcb32a1098),(15473,0,0x7654dcb321a980),(15474,0,0x7654dcb321a908),(15476,0,0x7654dcb321a098),(15480,0,0x7654dcb3210a98),(15495,0,0x7654dc3ba98210),(15499,0,0x7654dc3ba92810),(15501,0,0x7654dc3ba92180),(15502,0,0x7654dc3ba92108),(15507,0,0x7654dc3ba29810),(15509,0,0x7654dc3ba29180),(15510,0,0x7654dc3ba29108),(15513,0,0x7654dc3ba21980),(15514,0,0x7654dc3ba21908),(15516,0,0x7654dc3ba21098),(15523,0,0x7654dc3b2a9810),(15525,0,0x7654dc3b2a9180),(15526,0,0x7654dc3b2a9108),(15529,0,0x7654dc3b2a1980),(15530,0,0x7654dc3b2a1908),(15532,0,0x7654dc3b2a1098),(15537,0,0x7654dc3b21a980),(15538,0,0x7654dc3b21a908),(15540,0,0x7654dc3b21a098),(15544,0,0x7654dc3b210a98),(15555,0,0x7654dc32ba9810),(15557,0,0x7654dc32ba9180),(15558,0,0x7654dc32ba9108),(15561,0,0x7654dc32ba1980),(15562,0,0x7654dc32ba1908),(15564,0,0x7654dc32ba1098),(15569,0,0x7654dc32b1a980),(15570,0,0x7654dc32b1a908),(15572,0,0x7654dc32b1a098),(15576,0,0x7654dc32b10a98),(15585,0,0x7654dc321ba980),(15586,0,0x7654dc321ba908),(15588,0,0x7654dc321ba098),(15592,0,0x7654dc321b0a98),(15600,0,0x7654dc3210ba98),(15623,0,0x7654d3cba98210),(15627,0,0x7654d3cba92810),(15629,0,0x7654d3cba92180),(15630,0,0x7654d3cba92108),(15635,0,0x7654d3cba29810),(15637,0,0x7654d3cba29180),(15638,0,0x7654d3cba29108),(15641,0,0x7654d3cba21980),(15642,0,0x7654d3cba21908),(15644,0,0x7654d3cba21098),(15651,0,0x7654d3cb2a9810),(15653,0,0x7654d3cb2a9180),(15654,0,0x7654d3cb2a9108),(15657,0,0x7654d3cb2a1980),(15658,0,0x7654d3cb2a1908),(15660,0,0x7654d3cb2a1098),(15665,0,0x7654d3cb21a980)]

def c14_8_start36 : List (ℕ × ℕ × ℕ) :=
  [(15666,0,0x7654d3cb21a908),(15668,0,0x7654d3cb21a098),(15672,0,0x7654d3cb210a98),(15683,0,0x7654d3c2ba9810),(15685,0,0x7654d3c2ba9180),(15686,0,0x7654d3c2ba9108),(15689,0,0x7654d3c2ba1980),(15690,0,0x7654d3c2ba1908),(15692,0,0x7654d3c2ba1098),(15697,0,0x7654d3c2b1a980),(15698,0,0x7654d3c2b1a908),(15700,0,0x7654d3c2b1a098),(15704,0,0x7654d3c2b10a98),(15713,0,0x7654d3c21ba980),(15714,0,0x7654d3c21ba908),(15716,0,0x7654d3c21ba098),(15720,0,0x7654d3c21b0a98),(15728,0,0x7654d3c210ba98),(15747,0,0x7654d32cba9810),(15749,0,0x7654d32cba9180),(15750,0,0x7654d32cba9108),(15753,0,0x7654d32cba1980),(15754,0,0x7654d32cba1908),(15756,0,0x7654d32cba1098),(15761,0,0x7654d32cb1a980),(15762,0,0x7654d32cb1a908),(15764,0,0x7654d32cb1a098),(15768,0,0x7654d32cb10a98),(15777,0,0x7654d32c1ba980),(15778,0,0x7654d32c1ba908),(15780,0,0x7654d32c1ba098),(15784,0,0x7654d32c1b0a98),(15792,0,0x7654d32c10ba98),(15809,0,0x7654d321cba980),(15810,0,0x7654d321cba908),(15812,0,0x7654d321cba098),(15816,0,0x7654d321cb0a98),(15824,0,0x7654d321c0ba98),(15840,0,0x7654d3210cba98),(15879,0,0x76543dcba98210),(15883,0,0x76543dcba92810),(15885,0,0x76543dcba92180),(15886,0,0x76543dcba92108),(15891,0,0x76543dcba29810),(15893,0,0x76543dcba29180),(15894,0,0x76543dcba29108),(15897,0,0x76543dcba21980),(15898,0,0x76543dcba21908),(15900,0,0x76543dcba21098),(15907,0,0x76543dcb2a9810),(15909,0,0x76543dcb2a9180),(15910,0,0x76543dcb2a9108),(15913,0,0x76543dcb2a1980),(15914,0,0x76543dcb2a1908),(15916,0,0x76543dcb2a1098),(15921,0,0x76543dcb21a980),(15922,0,0x76543dcb21a908),(15924,0,0x76543dcb21a098),(15928,0,0x76543dcb210a98),(15939,0,0x76543dc2ba9810),(15941,0,0x76543dc2ba9180),(15942,0,0x76543dc2ba9108),(15945,0,0x76543dc2ba1980),(15946,0,0x76543dc2ba1908),(15948,0,0x76543dc2ba1098),(15953,0,0x76543dc2b1a980),(15954,0,0x76543dc2b1a908),(15956,0,0x76543dc2b1a098),(15960,0,0x76543dc2b10a98),(15969,0,0x76543dc21ba980),(15970,0,0x76543dc21ba908),(15972,0,0x76543dc21ba098),(15976,0,0x76543dc21b0a98),(15984,0,0x76543dc210ba98),(16003,0,0x76543d2cba9810),(16005,0,0x76543d2cba9180),(16006,0,0x76543d2cba9108),(16009,0,0x76543d2cba1980),(16010,0,0x76543d2cba1908),(16012,0,0x76543d2cba1098)]

def c14_8_start37 : List (ℕ × ℕ × ℕ) :=
  [(16017,0,0x76543d2cb1a980),(16018,0,0x76543d2cb1a908),(16020,0,0x76543d2cb1a098),(16024,0,0x76543d2cb10a98),(16033,0,0x76543d2c1ba980),(16034,0,0x76543d2c1ba908),(16036,0,0x76543d2c1ba098),(16040,0,0x76543d2c1b0a98),(16048,0,0x76543d2c10ba98),(16065,0,0x76543d21cba980),(16066,0,0x76543d21cba908),(16068,0,0x76543d21cba098),(16072,0,0x76543d21cb0a98),(16080,0,0x76543d21c0ba98),(16096,0,0x76543d210cba98),(16131,0,0x765432dcba9810),(16133,0,0x765432dcba9180),(16134,0,0x765432dcba9108),(16137,0,0x765432dcba1980),(16138,0,0x765432dcba1908),(16140,0,0x765432dcba1098),(16145,0,0x765432dcb1a980),(16146,0,0x765432dcb1a908),(16148,0,0x765432dcb1a098),(16152,0,0x765432dcb10a98),(16161,0,0x765432dc1ba980),(16162,0,0x765432dc1ba908),(16164,0,0x765432dc1ba098),(16168,0,0x765432dc1b0a98),(16176,0,0x765432dc10ba98),(16193,0,0x765432d1cba980),(16194,0,0x765432d1cba908),(16196,0,0x765432d1cba098),(16200,0,0x765432d1cb0a98),(16208,0,0x765432d1c0ba98),(16224,0,0x765432d10cba98),(16257,0,0x7654321dcba980),(16258,0,0x7654321dcba908),(16260,0,0x7654321dcba098),(16264,0,0x7654321dcb0a98),(16272,0,0x7654321dc0ba98),(16288,0,0x7654321d0cba98),(16320,0,0x76543210dcba98)]

def c14_8_pre : List E19Cert.Row :=
  [⟨[255],0,c14_8_pre0e0 ++ c14_8_pre0e1 ++ c14_8_pre0e2 ++ c14_8_pre0e3 ++ c14_8_pre0e4 ++ c14_8_pre0e5 ++ c14_8_pre0e6⟩,⟨[639,896],0,c14_8_pre1e0 ++ c14_8_pre1e1 ++ c14_8_pre1e2 ++ c14_8_pre1e3 ++ c14_8_pre1e4⟩,⟨[255,1792],0,c14_8_pre2e0 ++ c14_8_pre2e1 ++ c14_8_pre2e2⟩,⟨[1151,1920],0,c14_8_pre3e0 ++ c14_8_pre3e1 ++ c14_8_pre3e2⟩,⟨[255,3840],0,c14_8_pre4e0 ++ c14_8_pre4e1⟩,⟨[2175,3968],0,c14_8_pre5e0 ++ c14_8_pre5e1⟩,⟨[255,7936],0,c14_8_pre6e0⟩,⟨[4223,8064],0,c14_8_pre7e0⟩,⟨[255,16128],0,[]⟩,⟨[8319,16256],0,[]⟩]

def c14_8_start : List (ℕ × ℕ × ℕ) :=
  c14_8_start0 ++ c14_8_start1 ++ c14_8_start2 ++ c14_8_start3 ++ c14_8_start4 ++ c14_8_start5 ++ c14_8_start6 ++ c14_8_start7 ++ c14_8_start8 ++ c14_8_start9 ++ c14_8_start10 ++ c14_8_start11 ++ c14_8_start12 ++ c14_8_start13 ++ c14_8_start14 ++ c14_8_start15 ++ c14_8_start16 ++ c14_8_start17 ++ c14_8_start18 ++ c14_8_start19 ++ c14_8_start20 ++ c14_8_start21 ++ c14_8_start22 ++ c14_8_start23 ++ c14_8_start24 ++ c14_8_start25 ++ c14_8_start26 ++ c14_8_start27 ++ c14_8_start28 ++ c14_8_start29 ++ c14_8_start30 ++ c14_8_start31 ++ c14_8_start32 ++ c14_8_start33 ++ c14_8_start34 ++ c14_8_start35 ++ c14_8_start36 ++ c14_8_start37

def c14_8_T : E19B.Tree :=
  (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[4415,8640,15872],0xc1925872b83d6152c3a682d1b96bd908c733d24957c591440a,[]⟩ tl) ⟨[1151,2432,3584],0xdc24186b953a085093b1a672c103b5d669a692531bd034cb75dc0745a728,[]⟩ tl) ⟨[383,4480,7680],0xc0385169bd74208a9b6178d592c1a869bda125621d70abcbc549704d3,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[1151,10112,14336],0x81d642063a072b4d512746bd89315d512c86380d7cb1c75bd3c9a,[]⟩ tl) ⟨[1343,2496,3584],0x7036ca84d2b915c026a31bd848643bd101375984da08d245dc1562297,[]⟩ tl)) ⟨[1215,2240,3840],0x904ba81652c7342adc05837b692b35d553079824472b5069dc4682ca1,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[255,9984,14336],0x7d2ab1c56d4b197532c71d6bc4953ad530acb2a209346b2cb61950088,[]⟩ tl) ⟨[255,1792,14336],0x40a3c2861b7a96284075130598ba2364cd16c28756d1a87c212754c30db9,[]⟩ tl) ⟨[8511,448,15872],0x43a96d1704bd046ca78982ab0d614b7c8a6193cb1ad6189b70552,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[5183,10176,14336],0xad3c0b60da0cb5d17a394d08a516c573d04b1685316c0892,[]⟩ tl) ⟨[4223,4992,7168],0xd60bc914532a89d4327b51c4a529bdc31d03ca757504389ac18db0826,[]⟩ tl))) ⟨[2367,448,3584],0x685bd071a3c42c873d0b49a219d0a3d9cb1643908d65c5264b86c48ab217,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2175,4992,7168],0xd5a76938b24c1765a1236c753d428b71cd420c3aa54d0b7bca5260089,[]⟩ tl) ⟨[255,4864,7168],0x164c98a5b3d723209c54820d184b3ac8690215adb0db57913bc3d47857a6,[]⟩ tl) ⟨[4223,4480,7680],0x12ca48395d6b7ad5b2c89b9760c1d41529db876c4605920c17b2d38a,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[8319,10112,14336],0x94cb7386d5417d63c52b9d2b9a510c563a73162d0b7a10593a84,[]⟩ tl) ⟨[639,4992,7168],0xc54ba8976132165c87d830624b957b67241d38075d94c1dc61548a2a,[]⟩ tl)) ⟨[639,896,7168],0xbd8035496a1c271ad0c5498bc2048975a543c71da09a65b82d1c76b40693,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[2623,5056,7168],0xc5d1842760a933a4b2d12d0cb8436215d2b3491d903a0c35a6978,[]⟩ tl) ⟨[255,8960,15360],0x51c2b73a23dab785415b3d204a16c1a6d35802b83461d72ca57468909,[]⟩ tl) ⟨[4287,8384,16128],0xadc146d62da70c1914c567aa90bd8140b916a8d8743a0352,[]⟩ (E19B.Tree.node tl ⟨[8767,960,15360],0x216d103bc67827028a3b91c9bad278c34d9a6c79b58d65291ba540,[]⟩ tl)))) ⟨[703,1216,1792],0xacb8456d93127956b3087dc42016834a27d528967d90d537a987c5281c4b,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[8319,9088,15360],0x123c57d68123056879b201537698cd6438a7643ca7d47896b0451,[]⟩ tl) ⟨[4223,896,7168],0x958a1d7b643c20622c987d301453a9d2c140d381c9602578db3c75b81b4a,[]⟩ tl) ⟨[2239,4288,7936],0xc2805a1649d7b5a4b02467db204523adb167b6081ad42ca5bd983,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[4671,9152,15360],0x27ad48158187935426d873d465a12db3524b4d8c0ac073bb69,[]⟩ tl) ⟨[4671,960,7168],0x34ba8d067195c0c56598710bd27c165d9230d6237a328a671c7d23ab4,[]⟩ tl)) ⟨[2175,2432,3584],0x512436897acd62134578c9da05d46879c50467dc8929a6d787c298a631b,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[4223,9088,15360],0x2580bc71b054b6d1293886739215b0da7620c1803d7aac65382a94,[]⟩ tl) ⟨[8319,896,15360],0xc4d1875cab09479c20d148507b4a582d3db398621362b5c34165206a7,[]⟩ tl) ⟨[383,8576,15872],0x9db72c05ad904cb672bc45d69b1609842a6d52ab90847c3b95381,[]⟩ (E19B.Tree.node tl ⟨[1151,1920,14336],0xd7084c592362359c8bd67430872a965bdd54b1c26472b9c561c32b1a0,[]⟩ tl))) ⟨[383,2432,3584],0x28d6795b4c13ac01a43659d8719d654262a48b71c908527ba4dc158633b0,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[8319,1920,14336],0x4bcdad73c2946b163b529a1cd8dbc85175c8a9766459a0d760b14c023,[]⟩ tl) ⟨[2175,4480,7680],0xc368d24b7591a3127ad88b23a48bc91307ab6142b76c5a4dc5a476590,[]⟩ tl) ⟨[639,896,15360],0xa39d067c4bd9b7c15304b240a7913d952a1b40c64b8a67138ad7508c2,[]⟩ (E19B.Tree.node (E19B.Tree.node tl ⟨[4223,10112,14336],0xb324a685342b128a4d5673d89214a4c86d926a593d715b39c4c00,[]⟩ tl) ⟨[2367,4544,7680],0x27bdc36185940abd054b3025d7483a45790638b0a14dc4cba18192,[]⟩ tl)) ⟨[4415,448,7680],0x7a453d1689cb2b4b32d916807a61d835b698b702432178640cb73dc5a,[]⟩ (E19B.Tree.node (E19B.Tree.node (E19B.Tree.node tl ⟨[9279,1984,14336],0x31d681342976c5d38bc56d4791d4c5628c7d245316704809c7aab,[]⟩ tl) ⟨[4223,8576,15872],0x3dca04570c2d7816a42d6a1473c674308c12a1d3b588c451b3b99,[]⟩ tl) ⟨[8319,8576,15872],0x3ad94052b649c3ba022860ba1dc012d956a45ac9471b763c957d8,[]⟩ (E19B.Tree.node tl ⟨[639,9088,15360],0x50a69810b9da135241058234d6ad93a672158c18d6351c284a6c7b,[]⟩ tl)))))

set_option maxHeartbeats 8000000 in
theorem chk_c14_8_pre : c14_8_pre.all (E19C.preQ 14 8 2 [1,1] c14_8_pre c14_8_T) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c14_8_start : E19C.startP 14 8 c14_8_pre c14_8_start = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem chk_c14_8_T : c14_8_T.all (E19C.rowT 14) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H1_R1.H1 := by
  intro n L b hs hlin hcov hk hb hb3 hmax hdef hn hd
  have hsle : b.card ≤ n := by
    simpa using Finset.card_le_univ b
  have hm : (n, b.card) ∈ [(4,3),(5,3),(6,3),(6,4),(7,3),(7,4),(8,3),(8,4),(8,5),(9,3),(9,4),(9,5),(10,4),(10,5),(10,6),(11,5),(11,6),(12,6),(12,7),(13,7),(14,8)] := by
    have hnlo : 4 ≤ n := by omega
    have hshi : b.card ≤ 14 := by omega
    interval_cases n <;> interval_cases b.card <;> first | omega | decide
  simp at hm
  rcases hm with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase
  · obtain ⟨rfl, hbs⟩ := hcase
    exact vacuum_exact c4_3_pre c4_3_start (by norm_num) chk_c4_3_pre chk_c4_3_start L b hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact vacuum_exact c5_3_pre c5_3_start (by norm_num) chk_c5_3_pre chk_c5_3_start L b hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c6_3_pre c6_3_start c6_3_T (by norm_num) (by norm_num) chk_c6_3_pre chk_c6_3_start chk_c6_3_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact vacuum_exact c6_4_pre c6_4_start (by norm_num) chk_c6_4_pre chk_c6_4_start L b hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c7_3_pre c7_3_start c7_3_T (by norm_num) (by norm_num) chk_c7_3_pre chk_c7_3_start chk_c7_3_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c7_4_pre c7_4_start c7_4_T (by norm_num) (by norm_num) chk_c7_4_pre chk_c7_4_start chk_c7_4_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c8_3_pre c8_3_start c8_3_T (by norm_num) (by norm_num) chk_c8_3_pre chk_c8_3_start chk_c8_3_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c8_4_pre c8_4_start c8_4_T (by norm_num) (by norm_num) chk_c8_4_pre chk_c8_4_start chk_c8_4_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c8_5_pre c8_5_start c8_5_T (by norm_num) (by norm_num) chk_c8_5_pre chk_c8_5_start chk_c8_5_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c9_3_pre c9_3_start c9_3_T (by norm_num) (by norm_num) chk_c9_3_pre chk_c9_3_start chk_c9_3_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c9_4_pre c9_4_start c9_4_T (by norm_num) (by norm_num) chk_c9_4_pre chk_c9_4_start chk_c9_4_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c9_5_pre c9_5_start c9_5_T (by norm_num) (by norm_num) chk_c9_5_pre chk_c9_5_start chk_c9_5_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c10_4_pre c10_4_start c10_4_T (by norm_num) (by norm_num) chk_c10_4_pre chk_c10_4_start chk_c10_4_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c10_5_pre c10_5_start c10_5_T (by norm_num) (by norm_num) chk_c10_5_pre chk_c10_5_start chk_c10_5_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c10_6_pre c10_6_start c10_6_T (by norm_num) (by norm_num) chk_c10_6_pre chk_c10_6_start chk_c10_6_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c11_5_pre c11_5_start c11_5_T (by norm_num) (by norm_num) chk_c11_5_pre chk_c11_5_start chk_c11_5_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c11_6_pre c11_6_start c11_6_T (by norm_num) (by norm_num) chk_c11_6_pre chk_c11_6_start chk_c11_6_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c12_6_pre c12_6_start c12_6_T (by norm_num) (by norm_num) chk_c12_6_pre chk_c12_6_start chk_c12_6_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c12_7_pre c12_7_start c12_7_T (by norm_num) (by norm_num) chk_c12_7_pre chk_c12_7_start chk_c12_7_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c13_7_pre c13_7_start c13_7_T (by norm_num) (by norm_num) chk_c13_7_pre chk_c13_7_start chk_c13_7_T L b hs hlin hk hb hbs hmax
  · obtain ⟨rfl, hbs⟩ := hcase
    exact color_exact c14_8_pre c14_8_start c14_8_T (by norm_num) (by norm_num) chk_c14_8_pre chk_c14_8_start chk_c14_8_T L b hs hlin hk hb hbs hmax
