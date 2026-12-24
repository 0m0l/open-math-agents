import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
Step H3 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1: a complete linear space on 11 points, a 5-point line `b`, all other lines of at most 4 points and one of them of 4 points, every point of `b` on at most two 3-point lines, no 3-point line missing `b`, and at least three points of `b` on two 3-point lines, has a proper colouring of its
intersecting lines with 11 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. `E19C`: class-restricted catalogs. A
class is cut out by a part closed under subfamilies, checked on every candidate (`E19C.okD`), and a
part closed under adding lines, reached by witness lines added first in a fixed role order
(`E19C.pre_chain`). Here: at most two 3-point lines through a point of `b` and none missing `b`, checked on every candidate; witness lines: a 4-point line and two 3-point lines through each of three points of `b`. Each catalog row is checked by the kernel (`decide +kernel`); the
covering hypothesis is not used.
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

def entryQ (n : ℕ) (T : Tree) (blocks : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  match T.get t.2.1 with
  | none => false
  | some dst =>
    permFull n t.2.2 &&
      bits ((t.1 :: blocks).map (E19Mask.permuteFast n (pos t.2.2))) == bits dst.blocks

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

private abbrev b3N := E19B.Tree.node

private abbrev b3Z := E19B.Tree.leaf

private abbrev b3U := E19B.unpack 11 10

set_option maxRecDepth 100000 in
private def b3TLLLLL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xc20a806e8a8cc8aa86426442112cea62481599428976531240a8c9150192111214308504940c20e103e04a) b3Z)
 (b3U 0x901854d159d591d49504cc848261d950c8425d344f30ca26841391827a865243109a4c0c4bab0a118398489e25950c84235184f12ac86420fb8a2c0544244424610a413094403e0c9) b3Z)
 (b3U 0x38092280a320b3a929ab2118990533c2992083e560625d58c9005f1a030f2ca46802f8c8179865324107bcc154c32a19083da6066195c8d041612452d0ea64820b08c2c0512218308520984a20a403e0e9) (b3N (b3N b3Z
 (b3U 0x26017053665764354133422109786532140b2611601a1121228304504920c816103e02a) b3Z)
 (b3U 0xac0c2a0c8c6a68a24866844212ecb064209572217958612403a78a0d1090311214302510940920e203e04a) b3Z))
 (b3U 0x60520546751462544614323321089657412305b68144b2ba19082d5406a5d58d08056e60334aec86420b3942c2121224244444640940e103e089) (b3N (b3N (b3N b3Z
 (b3U 0x332033aab9a229a9a1099108602a21212243045108c0c10e103e00a) b3Z)
 (b3U 0xc0c62ac8a46c8aa28684642114cea482074b3017a58621304a50a0e02a1111210a884a0640920e203e04a) b3Z)
 (b3U 0x2b1280ba3b2a32312a0991990844bb2921882f520aa5d94c90424960352eca68240c1222c11442122844a0620a10e103e069) (b3N (b3N b3Z
 (b3U 0x85811588cdcc5150d4884282490891089882814888a0c116103e00b) b3Z)
 (b3U 0x1562035624656445231342109867531420af70150191114212308520910910e103e02a) b3Z)))
 (b3U 0xe0c4c2ac04a6ea4a88e6a2868642130eca8640293e22987654321049b014c3b2a1900a4b80661d9508c40cb84550cea4862065a22987652341044cc15433a9920822650a61d950c840b324544242448610a41220e103e108) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x1558581514d50d84d08d088425e158d040aae442d2f0a82407559417985612304ac890d1090311214302510940c20e203e06a) b3Z)
 (b3U 0xac8e20ac8c8a6ec6462844a62112eca684030a421a876542301a1120d43ab21180c8c88625d9490c0678282f50ac864031e921c0544242448608a40c40e203e0a9) b3Z)
 (b3U 0x154188195150dc90d50d884c842a1d94c85018d48550eac46280f4a22c0940a28428610a40c20e103e049) (b3N (b3N b3Z
 (b3U 0x18410c5c855d8950d9450c8300d049110c1882823425086206803e00b) b3Z)
 (b3U 0x61054402656542553241233108967513240a90a150192111214310504920920e103e02a) b3Z))
 (b3U 0x1b02980a93b1ba32a3120aa099054b3aa1188374c0669a148d0419a282ed50a68420d90c2c1144250c44508940c412203e069) (b3N (b3N (b3N b3Z
 (b3U 0x6561601557343643523422109785643102ad910d0191111218302520920c20e203e02a) b3Z)
 (b3U 0xa0208cac6a4ce4428668a42130cae862414e4228a57631420a5891601a0924224310484890c40e103e04a) b3Z)
 (b3U 0x300a8289ba8a2321a2a11b119084c2bb219084bd406a1d58d08425e60334ace6482119122c0521214244460640a40e103e069) (b3N b3Z
 (b3U 0x3605104554654641252332108975623410ae241601a21112142884a0610910e103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLLLLR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x606053652544635143432210a867524130b2921601a05242223045108c0a40e103e02a) b3Z)
 (b3U 0x194558d4099591d0c908c508c42269950c8427ec434f0ca684213ee01987653420166a10d43b29920840088629d9508c0674283152ca84620c9921a0521228304520920c40e203e0c9) b3Z)
 (b3U 0xc02a0a8ce8ac6a86ca86462442150cea8462102e019786523140806414bc329a1083ff20629e5450c81ab1852f0ca82640b38a2a1111218302520920c216103e0a9) (b3N (b3N b3Z
 (b3U 0x40d590951d990c8550c84300c8888509181284460640a40e103e00b) b3Z)
 (b3U 0x206556473342535416324210a786543210ac540e02a1121228310490890c116103e02a) b3Z))
 (b3U 0x601505343657635665432124210a56782341068700cc2b38992034140a6159c90c419fa0312cea28640b394290914214308488888c80e103e089) (b3N (b3N (b3N b3Z
 (b3U 0x4515754634367264153322109867543210b2d514bc32892185a2a0a61d94904c2bb4450d2ea24681618c28795623410a5451601a0524224424610940c216103e0aa) b3Z)
 (b3U 0x2a0811ab21b3aa3218a91890601a11212283045108c0d086203e00a) b3Z)
 (b3U 0x2b02ba80b192bb13218921a1908543ab2118847e60a619d50c8415628550cae48620c6922c0542242450620a21120e103e069) (b3N (b3N b3Z
 (b3U 0xc051911994d05494c88c430451090908980a90488620a10e103e00b) b3Z)
 (b3U 0x3009b2232ab3aa2118a91890601a11212283045208a0d086203e00a) b3Z)))
 (b3U 0x82b031311ab2389aa211a9a09053c32992082a180a9e194c90414fc032ed0a86420a7441a2122212308520910d086203e069) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x15c09915510d0d90c9944c842619d490c42cd44530cea42681651429857621430adc91601a1120a22430608a41240e103e06a) b3Z)
 (b3U 0x158154dd589951d188c490d0c8425e1950c8068b8434ed0a6840345a21c0542242450620a21221e003e049) b3Z)
 (b3U 0x3021bbaa31aa1ab1ba9a1091084c33a91a084794069e1944d081e650512cea842611d142c2121224422610910c80e103e069) (b3N (b3N b3Z
 (b3U 0x4194cd55951450c908c84300d0290914214308484890c80e103e00b) b3Z)
 (b3U 0x3026421556431524354130a896542310ae940e04a2128a24302450610b08d003e02a) b3Z))
 (b3U 0x50562652356458147142334120976584321071a10d3c329a100ba88866195c490c1442452b0ce82460b20a2c0541248448620a20e086403e089) (b3N (b3N (b3N b3Z
 (b3U 0x312ba3aab1b9b429920a1908601a0922228422610a41221c103e00a) b3Z)
 (b3U 0x28b0993283b21191a2a30990453ab2189055190661d94d0842a7c02cf12a8264153441a879514320a9920d029090c182282450684a40d003e08a) b3Z)
 (b3U 0x556545640463453413231220c0950a48428610a852818403e009) (b3N b3Z
 (b3U 0xa26c4808c8a86ac482a6642130eac8642163e018976542310b1e80c828890a1812844a0620980e103e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLLLL : E19B.Tree :=
  b3N b3TLLLLL (b3U 0xc06802a6c4e8cd0a8486aa42864214f0ca486206ee02a78652430137300cc3ab1218815308a99e1490c40aa4854cf0a4860251a41a876524310120a153c3291a0809030a9e19490c402f0c542242450608a21181a103e108) b3TLLLLR

set_option maxRecDepth 100000 in
private def b3TLLLRL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x208ca88c46aeecc6a84622414caf08624160a229578612430a9061601a0522218308508940d086403e04a) b3Z)
 (b3U 0x2028190b3a2a33b2a0a91a19084c3b2992084e460aa19d50c841e928530cae68420f4922c0544244424610a41220e103e069) b3Z)
 (b3U 0x191505901c9594914c48d4c9842a1d9490c41fcc0330eac84260c1422a21212243025208a0a20e103e049) (b3N (b3N b3Z
 (b3U 0x12aa11319320a998aa0a190051090311214302520921121e003e00a) b3Z)
 (b3U 0xc1841951d8d4d154508c908426195c490c2af6052ead064281582228975632140a88c1601a2121221428520920920e103e06a) b3Z))
 (b3U 0x200b32ba0329b2a2a19a90919085433a9218831b80aa19d490c418cc0350cae86420c1222a1121218310510910a10e103e069) (b3N (b3N (b3N b3Z
 (b3U 0x1841415898d150d90d484c904261d9504c0ad188314eca426094c9418a75621304ad090e02a1121218304502920c80e203e06a) b3Z)
 (b3U 0x6480a2a0cac88cac82a4662410f2ac642814ac22a785621430a4111601a0922228310490608b08a403e04a) b3Z)
 (b3U 0x1d18d90118909161d94c8548c42a19d490c424ec0330eca8624122482a2112212302510940c20e103e049) (b3N (b3N b3Z
 (b3U 0x41d51954c99490c590c84300c8289109181284460620a80e103e00b) b3Z)
 (b3U 0x28ca60e8ac8c4ac8a626442130eca8642160602a786532410afd1150190912218304510940c10e103e04a) b3Z)))
 (b3U 0xca8e0a8ae4e2aac6ce46226464280d350a6840294e2269a85342104a710cc3b2a190825f80a61d950c8052fc032f0ca8642095c2297865432014ae10d3b429a10825688a9da14d08052b44342242450620a21221e003e108) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2ae0c46a8a46a886a42486214eb0c6842157142a756832410ab89150192112212310504911140e103e04a) b3Z)
 (b3U 0x1948159d18c958d08d5050c41ea5948d0067c30314d2a648033e141c4344242448610a41220e203e049) b3Z)
 (b3U 0x19501c814d9d89d150cc5095884261d950c842256032d0ea64280a8222c0940a48448510940920e103e049) (b3N (b3N b3Z
 (b3U 0x1444d501d914d88d11484c8300d029090a182282460684a80c803e00b) b3Z)
 (b3U 0xc0c2a8a8ca8c868a246442610f2ca642815c422a786521430acd21601a0922228310450608b08c403e04a) b3Z))
 (b3U 0x159809cc1d159d509d9048d4c842619d50c841c96032ed0a64280e6242c0940a444505208a0a20e103e049) (b3N (b3N (b3N b3Z
 (b3U 0xa08408aeac68e4cc684a2642130eca4862168a429875624310b4111601a0521228428608a40c40e103e04a) b3Z)
 (b3U 0x20c80c482c4caa8a46a86642130eac26841526018976512430a8e80c828910c188284484620920e103e04a) b3Z)
 (b3U 0x1818480549551491490d0cc429e5588d042595054d0ae48620f5222c0950a44430620920c20e103e049) (b3N b3Z
 (b3U 0x8020ac8aca6c86a26468442150eca4820762a819865732401b1090e04a2122220b024a08a0c20e203e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLLLRR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x1004d95114dd58958c508c4829da14d0842cc4854ed0a264815c8c2a758613240a4031601a05212283045208a0d094803e06a) b3Z)
 (b3U 0x4554171372076476251253342606a975234109dca0bd4b289a102f0489a69d490c4277182f34ca28640bc0a2c4342242450608a212119003e089) b3Z)
 (b3U 0x18118551d90d54d5c9450cc884261d948d00612a0330cea46821082a1a68753240183d40d2b3c12180c0e88659e148d005791832f0ca48602b60a1c0522228424610910c816203e0c9) (b3N (b3N b3Z
 (b3U 0x815d94490d4595090cc483025028910c1842814a0610b08a203e00b) b3Z)
 (b3U 0x206154367424564513322150a687532410ad521601a1120a22310450610b08d003e02a) b3Z))
 (b3U 0xa0c62204cac4ec8a864826a86414ed2a64802d8241a9675324015a510bd34aa1180b3c506295d908c05342430f4ca86402d88c1c1141251450604a40c406403e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x19015195851990d4508c848c1ea1944c902cf30514cea284615594278a5631420aa851602a1120622304510984980d003e06a) b3Z)
 (b3U 0x13128292a1b2b0a21909860890514212310508988d094803e00a) b3Z)
 (b3U 0x9cd894151518d945108cc4225d94c90065da0330cea84602abc41c0924214310542920c216203e049) (b3N (b3N b3Z
 (b3U 0xd4948455114d450c90c840300d0890910a18310510911111e003e00b) b3Z)
 (b3U 0x3525054154312454321308967524310b0a80e0890910a18304520984d114803e02a) b3Z)))
 (b3U 0x194d0058194915950c8514cc84225d9490c414890552cea84620af301c11442222844a0620910e103e049) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2c0208aaece6caca6484682414caf0482615da229758612430b38a1601a2120a14308508940d086403e04a) b3Z)
 (b3U 0x60ac2ac8a4e4c642c886642114cea4620949b01a865731402a4110e02a1110612290490610980e203e04a) b3Z)
 (b3U 0xc220c4a0ec68c4aa68a8466842130cea86402acc21a87652430190d80d343aa1900c128865e1950c805f63032ed0a68402a3941c0544244444520920920e203e0a9) (b3N (b3N b3Z
 (b3U 0x411594d4d954490cd0884300d0292111214310504890a40e103e00b) b3Z)
 (b3U 0x2c2c8caac7026ea86464824130ace286415dc22a785632140a8051601a0924224308508908e093003e04a) b3Z))
 (b3U 0x60450456751446655413223321098765142307868144bb29a1083bf4065e194904c1a590552cea86402f0301c1111218284444640a40e103e089) (b3N (b3N (b3N b3Z
 (b3U 0xa046cca2cae6c82486a862412f0ca8624156c22a867523410aad11604a1120628310490610b08c203e04a) b3Z)
 (b3U 0x195418d4059154d0490d08c4829e1950840eac5034ed0a2680555a4187a5634102a8c50e04a0320a24308460640b10c403e06a) b3Z)
 (b3U 0x2b0293a8b21aa92318a191a10844bb2a19084dd406259d4c85021628512cae46280c1122c0522228424610910c80e103e069) (b3N b3Z
 (b3U 0x64501304662554321534632109876543120b2180e08a2120a22290484620920e103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLLLR : E19B.Tree :=
  b3N b3TLLLRL (b3U 0xc02ae0a86a8e6c6e8aa6c8642442130cea4862081e02986752430140b00c4bb2a118820740a25d9508c0502a032ed0a6482047a42986752431013d113cc3291a0811e60a25d9508c404f24522228424608a40a40e103e108) b3TLLLRR

set_option maxRecDepth 100000 in
private def b3TLLL : E19B.Tree :=
  b3N b3TLLLL (b3U 0x762501670634544524354133221098675432101ea214c32b9a10809308aa1d58d08409f60550eac684024f301a785643210275414c3b2a118813650a61d5908c408c245812884884a08a0c20e103e0e8) b3TLLLR

set_option maxRecDepth 100000 in
private def b3TLLRLL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xc082a08a6ea8c6aa8264644212f0ca2468164a828796512430b0c61601a1124222422620920c216103e04a) b3Z)
 (b3U 0x29832230b9bb32a298a192910844bb2a19084e7406259d4c85020128512cae46280d0122c0521228428610910c80e103e069) b3Z)
 (b3U 0x32025524502354145341320c45412242844a0704940b003e009) (b3N (b3N b3Z
 (b3U 0x184181195589c8d48d144d084261d9504c82d084514eca842616a1428a76521340ab091601a1121228304504920c80e103e06a) b3Z)
 (b3U 0x602ca66ca8aa8ea8424862414acf04682157a22a756821340aa891601a2120a14308508940e086403e04a) b3Z))
 (b3U 0x418dd54191d9c5150d50848cc82a1d950c8417e982f12ca68420bc48297865423105da40cbb42992082f7106a61d50c8057d182f12ca24860b78a2c1144212321520910c414203e0c9) (b3N (b3N (b3N b3Z
 (b3U 0x667603745627535134423210a875623140a7111601a0521228304520920940e103e02a) b3Z)
 (b3U 0x1250315064776646453243120a865732140a4511601a2111214304490608b08b003e02a) b3Z)
 (b3U 0x33233ab009ba3aa2920919a89044bb2a1188494605e6194d04817a184f30ac68240a40a2c0940a44430610a413094403e069) (b3N (b3N b3Z
 (b3U 0xd19459199d0514c894c8430150190914214290490608a20e103e00b) b3Z)
 (b3U 0xe82cac840690e286ca6a4240d0eb2468214f8a26857932410a383151091111210b02520920e092403e04a) b3Z)))
 (b3U 0x109a81221bb2b391bab232a0990844bb2a190823d10a25d590c8411e84550eca486208f242a87562431047911453b2a118823c50a29d5908c411e24582288484608a40c40e103e0c8) (b3N (b3N (b3N (b3N b3Z
 (b3U 0xa08ea08e26c84ac28ca6644212d0ea68421568c29786541320a5451602a1120628424620920c216103e04a) b3Z)
 (b3U 0xa0ca40ac26ca848e628466842130eca864031e42198675432019d520cc33a9a10831288625d9508c068330312eca68402af121c0940a44450610a40a20e203e0a9) b3Z)
 (b3U 0x28caca08e4e86cca66a842642130eca8640314601986573240189d10cc3b2a1900b14606619d4d08058a28330eca86402a7121a0524224424608a21280e203e0a9) (b3N (b3N b3Z
 (b3U 0x419519550d950c8490c84300c8888908981284460640a40e103e00b) b3Z)
 (b3U 0x6401655716546454322331208796514320ae241601a2111214304444620b08d003e02a) b3Z))
 (b3U 0x2c28e4e6804ca6c8a4a86a62412ceb068402e3601976854320170d20cbb2c1a100b80885e1964c900562242eb0d286402a10a1a1121228422620a20e106403e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x80aaa3309ba29aa19192090601a0922218310508908d094803e00a) b3Z)
 (b3U 0x1106255467542652344331209768524130a8121601a2111214304460608b08c803e02a) b3Z)
 (b3U 0x8acae2c0a6ae8a6c826486442150cea8462130e01987653421087e40d42bb11a00c52885e9a550c8065728334cea86420f0121a1111218302520920c20e203e0a9) (b3N b3Z
 (b3U 0xa0c06c2c8a88ac2864a6442130ace284075ec21a876541302a9490e04a05222283104828a0c20e203e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLLRLR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xe40c208acaa66c4268a6844212f0ca842075fa217985621304a5c90d1091110612302520920c20e203e04a) b3Z)
 (b3U 0x42ea8cc068a8ae8c6a86264420f52ca864213e622a876534210a0701543b29a10850180661d94c90421684550eca6842122222a0924224308508940c10e103e0a9) b3Z)
 (b3U 0xc02a0a4aa8e6c4cc6a68482642150cea84621076019786532140836414bc32a190841920625e944d081b21850f2ac82460b88a2a1111218302510940c216103e0a9) (b3N (b3N b3Z
 (b3U 0x8041950d149855108cc8430451088509180a90444620a20e103e00b) b3Z)
 (b3U 0x5606244614378341323515207a96523401ad0c0e04a1120a10b10510988a20d003e02a) b3Z))
 (b3U 0xc0a6c08caea28a8ac6824462640f30ca64280d4c82879654321069e40c4bab1218834b08a2a5950c805943034ed2a82460d58c2c0942228302520984a20a803e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x15809d0d150dd191498c4c84261d9504c82d244530cea24681681429865712340abc91601a2120a22428608a41240e103e06a) b3Z)
 (b3U 0xc02ca6ac4ca86ea8624862414ead0846214e222a576812340a3c51601a0522218308508940e086403e04a) b3Z)
 (b3U 0x33b083aa02393b19b211a298a9044b3a9a1084b5406619d48d042582c4f2d0a862411d142796854320187ca0c4b2b918a030a489da25448d01781850ed2a84260d2862c0521228428610a852219003e0e9) (b3N (b3N b3Z
 (b3U 0x4819151519484d0c84c300d0292112212304510988d095003e00b) b3Z)
 (b3U 0x184054d90d589c51d50d08c482a195c4c902bf444cf0b2246814e8a26758913240a383150290912210b04510940e093003e06a) b3Z)))
 (b3U 0xaace246ac0c4c8ea84826862412cf0a86420ace019768543120549214bb42a1900a98905e1658d084144284eb12c846209e0c2a1121228422620a20d086403e0a9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x1415915584d918c48d0c904829e5948500ecf50350cea428075e24187a5634102b3850e04a0320a24310450610b10d003e06a) b3Z)
 (b3U 0xa20624a8c2eecc4c4868a62412f0ca86421482829867534120a4521601a0912211310448620b08d003e04a) b3Z)
 (b3U 0x158dc05181d5d4d150c508c9884261d950c84241c0530eca8642120601a2121224308520910910e103e049) (b3N (b3N b3Z
 (b3U 0x410d915119550c84c8944300c8489108981290488620a80e103e00b) b3Z)
 (b3U 0xc048624a46a82a648a682112eca684034d4817968534201aea20e10a0509190a84490620a80e203e04a) b3Z))
 (b3U 0x4d9955885c1d91d1550850cc82a1d950c841b8982f12ca48620ee482978654231076640cbb42a11883bb106a61d50c805bc1832f0ca42680b08a2c1144212321508940c414203e0c9) (b3N (b3N (b3N b3Z
 (b3U 0xc02808acac8aca6a28646442130cea4862164a429856724310add11601a0521228428610a40a20e103e04a) b3Z)
 (b3U 0x4418d5591d5cd948d108c4825e19508c42a950530cea64821502429765814320a9851601a0512212310450610b08d003e06a) b3Z)
 (b3U 0x22c884cc640cb0ae6a8646a42130eca8640335e01a5678342019a910cc3b299200b844865a1d490c05c21432ed0a86402e1061a0922228422610a41221c203e0a9) (b3N b3Z
 (b3U 0x3032661462536515245432108a67534210aa4a1602a03122122884a0610980e103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLLRL : E19B.Tree :=
  b3N b3TLLRLL (b3U 0xec02ae0a864aec88ca8e68462642152eca4862078b02a9765243013c180d3cab211881e2a0a9e55908c04f050330eca486205c94298756243102b8914bc32a118815c30a5e15908c40b9145812844908c29211818403e108) b3TLLRLR

set_option maxRecDepth 100000 in
private def b3TLLRRL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xa0a062ac4a88ac2c8686442152eca8420756181a957621304a9490e01a05242223045108c0a40e203e04a) b3Z)
 (b3U 0x30b9231182918a291aa2a1884c3b29a10835848a5a1d48d041ac1452ed0a84620d6062c4342242450620a21221c103e069) b3Z)
 (b3U 0x28309b1aa391a292b10a1aa108543b292180bf6c0625d94c8501f730530cae82460b6922c05442424485208a0a20e103e069) (b3N (b3N b3Z
 (b3U 0x230a3118a92131a92a189a880601a0922228422610a41221e003e00a) b3Z)
 (b3U 0xca0cc02ac8a6a86286468442150eca6420958a818965723401a9490e04a1124220b024a08a0c20e203e04a) b3Z))
 (b3U 0x637045503658134346145232120986753421064220d433aa189031e90aa19d50c8058848330eca68240bc0c2c0944244422610a40d094403e089) (b3N (b3N (b3N b3Z
 (b3U 0x6642403667375454233125109786542103b3220e02a1121218304502920c816203e02a) b3Z)
 (b3U 0xcc86c408ae28a8286aa4624150cea682414a142a687543120a5061604a2122220b08520888d086403e04a) b3Z)
 (b3U 0x298b1281b3b1b22328a19229084c3b2a19084a180661d950c8421630530cea8642122142a2122222422608a41240e103e069) (b3N (b3N b3Z
 (b3U 0x4818d518cd48511484c300d0291114212308520988d094403e00b) b3Z)
 (b3U 0x5015453672646364133522109876542310b0611601a1124222310490890c116103e02a) b3Z)))
 (b3U 0x60530562751452364514243321098765421305028144bb2a190827d4065e159084c13c90552cea684029fb01c2112212284444620a80e103e089) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x62015054665462315343422109786524103ab910d0192112212302510940c20e203e02a) b3Z)
 (b3U 0x1558c5594854d190c90c849040261d950c8428bc032ceb08642145221a0922228422610a41221e003e049) b3Z)
 (b3U 0xa0c60ca8a8e2ca8e6a2844662410f2ca824611ac8278965432108d240cc33a891a03b910aa1d9490c06335030f4ac26841190a2c2142212302488640b08c803e0a9) (b3N (b3N b3Z
 (b3U 0xc151545918c5508c9048c30850491108984284482684a80c203e00b) b3Z)
 (b3U 0xcac0a806ac2ac8a2648486240d314a4682159941789a532410acc60e21a0922228310508920c106203e04a) b3Z))
 (b3U 0x2c4ce206ce8aa6ca8a688462414f0ca68420ea601967584321072210d33c299200ba69062959cc9005412430d4ae86402b00a1a0924224310510888e106403e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x1d1890d881590614550c8d48426195cc9042be2452b0ce486215f0a29658743210af831602a0922228421610a41221c103e06a) b3Z)
 (b3U 0xc0ce2ac8a46c8aa28684642114aec4620952b017a58621304a78a0e02a1111210a90490610980e203e04a) b3Z)
 (b3U 0x1323aaa380aa319b109a2991085343a9a100cc2a061a5d448d02351852f0ac24680f08a2c0521228428610910c816103e069) (b3N b3Z
 (b3U 0x3555626144612454321309876532410b1a20e04a2120a14308520988d094403e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLLRRR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2820a833a1ab2193209a991084c33a9a108584a8a5e194490c2cc50530eca8426160a229786541320a6051601a1124221424620920c216103e08a) b3Z)
 (b3U 0x181185559d0d91cd49504cc884261d950c8060384330eca8642142aa198765234019fd40cc3b2a1180b7488661d950c8067618330eca86402d40a1c0542248444620920c216203e0c9) b3Z)
 (b3U 0x1ab3009022aa2b2132091a990844b3a9a1082db08aa5d94c90421860352eca482610b282c1144242250448620a10e103e069) (b3N (b3N b3Z
 (b3U 0x8194cc915155188c50c8430250192112211302510940920e103e00b) b3Z)
 (b3U 0x1c418c099159594d48d0508c429e1584c902b644512eca86241599428976543120a409150190512212304510940c80e103e06a) b3Z))
 (b3U 0x506202735645654142334120c4541248448620a20e086403e009) (b3N (b3N (b3N b3Z
 (b3U 0x40aa8c6ae2cc842ca68462412f0ca24609558c19867523401a5030e01a0922218308508908d115003e04a) b3Z)
 (b3U 0x3405106554246561542332107a58624310a5ca1601a21112142824a0620920e103e02a) b3Z)
 (b3U 0x245466530534642514331220c0950a48428620a852418403e009) (b3N b3Z
 (b3U 0xaa0c4ace2a8a8424868662412d0ea6824161c42a875643120ac911604a1120618310490608b08c403e04a) b3Z)))
 (b3U 0x1818d5805195c914d054c890c42a1d9450c815648514eca82640ab142c2142222422608a20c80e103e049) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x208aa8e6c8ca6ca8646244212f0ca48621684829785623140b3851601a0912218310508908c416103e04a) b3Z)
 (b3U 0x1182892a2b3bb31b0aa219908601a21112143044a0620b08a203e00a) b3Z)
 (b3U 0x657051256447343723126432109876541230522214c3ab2091835308aa5d9490c064760352eca4286122242c0944244290450608a20e103e089) (b3N (b3N b3Z
 (b3U 0x55519ccd9595048cd0884300d08909142113104888a0c116103e00b) b3Z)
 (b3U 0x41959d4d51d5894c910c4482a15d884d02bb4452cf0a28461598c29758614230a3c31601a0521218304510940d094803e06a) b3Z))
 (b3U 0x4c02aa8068aeacc84826a6442130cea68420f52a2a7865124307a54153c3291a00bc6a06559e04d081d04452f0ca62840b68a2c2121221428610910c816103e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x6260155476378323145243210a876532410acd11601a05212242884a0640a20e103e02a) b3Z)
 (b3U 0x24a0c2a82ce4caa486826640d0f2a4682156c428976542310a9831604a0322218310542920c10c403e04a) b3Z)
 (b3U 0x159d09019cdd9d550c50c94c84261d950c84270c0330ace4268128a22a0522222430608a41240e103e049) (b3N b3Z
 (b3U 0x20a0ac84c8ac4646a828642152eca2460964181a865712403a9490e01a0521218304510940a40e203e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLLRR : E19B.Tree :=
  b3N b3TLLRRL (b3U 0x617201537662556479824543432109876543210433114c3b2a190821788661d950c8410ac0530eca8640284e0197865432103ea114bc32a19009e70869da14d0840fa4454ed0a6840279a2198765342101a4914b43a91a080d228a5da1508c40690c542242450620a21221c103e168) b3TLLRRR

set_option maxRecDepth 100000 in
private def b3TLLR : E19B.Tree :=
  b3N b3TLLRL (b3U 0x140981d8515191cd55d89450cc884261d948d040cac0530eca4680264e018967543210322814c33aa190812aa8a5e1950c840c75052f0ca864026328198765234102b1113b4c2a190815630a1e5950c8402b14524224424610940c216103e128) b3TLLRR

set_option maxRecDepth 100000 in
private def b3TLL : E19B.Tree :=
  b3N b3TLLL (b3U 0x1815015c9500d9060dd9484c90c4829e194d0840708c52cf0a8642033c42967854320119220cc3ab192080d508aa1d94d08407660550cea648203aa42a8675324011d120d3c329a1080e430a5e1950c840360c5812884885208a0d094403e128) b3TLLR

set_option maxRecDepth 100000 in
private def b3TLRLLL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x6645036456445754321322109876512430b2700d1091110a12304520920c10e103e02a) b3Z)
 (b3U 0x11814818dd15cd1148548d0c84225d94490c27230512eac28460ab122c0544244424610a40a20e103e049) b3Z)
 (b3U 0x300a810b3a8a32bb1a1a12299084c2bb121883e7406a1d5908c41ee60334ace84620b8922c0524212244450620a80e103e069) (b3N (b3N b3Z
 (b3U 0x3310232a9b13a9a9a109a108602a2121224304510940c10e103e00a) b3Z)
 (b3U 0x1546046354653652341322108976513240aa4c150192111214310510908920e103e02a) b3Z))
 (b3U 0xa02c2ce480ec8a6a64648a862412f0ca46280bd48278965342105e640cbb42892182f110aa1d9490c05775030f4ac82460b38a2c2141214302488620b08d003e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x3182022b2b39aa1a8a1193108602a2121224308520910910e103e00a) b3Z)
 (b3U 0x60248c2a0ac86acc482a6684152eac268414bb026a97513240a38a1610a1120a30a44450604920d003e04a) b3Z)
 (b3U 0x1809d55d1018d94dc9114cc8448225d94c90064ba02f30ca682410b442c2122212308508984c115003e049) (b3N (b3N b3Z
 (b3U 0x550d9d49919904d4d4884300d04921122113104888a0c116103e00b) b3Z)
 (b3U 0x6020576457326454321432109857643210af611604a03242243024a08a0c20e103e02a) b3Z)))
 (b3U 0x2521076307615564724631543432069a85342104a4f04c3b2a1900a1870a61d950c8410b3832ed0a84620939a29876542310444c14c3b2a1180a1c6065a1d48d041272c52ed0a46820889429768523401438a0cc3b29a1080a848a61d94d0841271c52d0ea68420888c2968753420143860cb43a91a080a828a5da1508c40540c5886844848a0c414424403e1e8) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x61054026353656452431324108976531240b1c9150191114212308520908c20e103e02a) b3Z)
 (b3U 0xaa0c8602cc4868a284646a2152cea648213d242c2141251448610a10c816103e029) b3Z)
 (b3U 0x9919d45d4c0c55c91518cc4882259d4d080623a0330cea68420ab9617968543201888a0c4bab21900b0848659e148d0057b1830eb2c864029d061c2122221424610a892219003e0c9) (b3N (b3N b3Z
 (b3U 0x48480c9058914c5550c301521911111822c1450608a80b003e00b) b3Z)
 (b3U 0xc02c8a6ca8ca8ea6424862414ead0486215ba22a576821340a8c51601a0524214308508940e086403e04a) b3Z))
 (b3U 0x40ce2e8ac6caa8eaca2864642130cae68402dcc21a87654230168980d33c292180b769065e1950c805a730330cae684029b121c05422424505208a0a20e203e0a9) (b3N (b3N (b3N b3Z
 (b3U 0xc20c80ecae8a8a68a4626442152eca2460967981a857621304b1090e01a05212283045108c0a40e203e04a) b3Z)
 (b3U 0x30b9200aaab9a1329a10b219053c32a1908543505ea19508c42a0a030cf2a248614ec417a89543120a7ca0e029090a1842a1488608980d003e08a) b3Z)
 (b3U 0x46045565404554123321320c45412242844a0704980a803e009) (b3N b3Z
 (b3U 0x5051665445365331422432109876543210b1180e10a1111211284450608a80e103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLRLLR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x3125054545352144321309876542301b2e80e0290914214304520984d114803e02a) b3Z)
 (b3U 0x3ab9ab32b900a293a30921a19083544a9a1084f6505e2a550c8427b18330eca86420d5862c4341244450620a112418203e069) b3Z)
 (b3U 0x602701437645766554143523210a67854321082700d433a91a00c10c06a1d95048c13130552aec26840f7942a21212242884a0888920e103e089) (b3N (b3N b3Z
 (b3U 0x54499851d4d95d10c84c8300d0292109184284444684a80c803e00b) b3Z)
 (b3U 0x50670616651355332423441209876534201acb00d088890c188282490610b10a103e02a) b3Z))
 (b3U 0xa2ce2cea404cec88a4868266412f0ac46820d354189576312406968144abb211883494061da550c841a388312cea68402c8941c2121214308542910c806203e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x6564075232566535241432109876543210b4b00d1090912211308520909120e103e02a) b3Z)
 (b3U 0x1564602353647654231234108967531240a40a150192111214308504940920e103e02a) b3Z)
 (b3U 0x3092228b3838aa9322a191899053b4291a084ad60625d94c900655a030f2ac468032ac8178956324108c8c1544ab2190843a605e596104c816f244ed30a28640b78c2c0514214308520984a20a403e0e9) (b3N (b3N b3Z
 (b3U 0x41590d959098508cd5084300d0291111218308508908c80e103e00b) b3Z)
 (b3U 0x1122a0b1b3c3b2b21a9a8908601a2121224308520910e092203e00a) b3Z)))
 (b3U 0x300902a01b2ab2a31221a8919085433a9a1082ad80aa19d4d084155c0350eac84620a9222a1124212310508920a10e103e069) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x5065327623746361542432109856721340b3511601a0524224424608a21280e103e02a) b3Z)
 (b3U 0xc02a0486ecaecc848626a842130eac26841486018976512430a3e80c828a10a188284484620920e103e04a) b3Z)
 (b3U 0x1940c59018d9550d19504c948842a19d50c481e948512eac248611f982c0944244422610a40a20e103e049) (b3N (b3N b3Z
 (b3U 0x19101954dd50d4d1884c88430150192112212304510940c10e103e00b) b3Z)
 (b3U 0xaec0820a242ac682486ac8640f52ca682414e92289a6514320a3851621a2122221308508940c086403e04a) b3Z))
 (b3U 0x2b8b0831383b23212a211a998904c3b29920837d20661d944d0816484550eca64820ed281c1141228310448620b08c203e069) (b3N (b3N (b3N b3Z
 (b3U 0x28ca086a8c6e4aac8626442130eca4260965441a875623104b2910e02a1121218304510940c08e203e04a) b3Z)
 (b3U 0xc02a0a4ce664ac8486286a42130eac68421556018976524310aa680c828a109181284490620980e103e04a) b3Z)
 (b3U 0x2a0313328ba2b9a310a11a990843cab192084cf2061e59448d023a1850f2ac24681220a2c0542228424620a20c216103e069) (b3N b3Z
 (b3U 0x4409d519d5cdd989150cc4825e1950c806c75034ed0a86403502419865712403a7450e02a0312212304460620b10d003e06a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLRLL : E19B.Tree :=
  b3N b3TLRLLL (b3U 0x141891a05d51c14d994d484d0c884261d94c9040ebc0530eca6480275601896753421034e8144bb291a009cca8a5e1950c840e55052f0ca8640271a819876532410291113b4c29a1081a430a1e5950c8407714522222430620920c216103e128) b3TLRLLR

set_option maxRecDepth 100000 in
private def b3TLRLRL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x20cac46cac8ea8a8466822412eb0c24861639429578612430a4061601a2122211308508940d086403e04a) b3Z)
 (b3U 0x2c026aec4aac8e9124a486864212f0ca8640337c21a7685342019bd10cc3b29a100ba24865a1d48d005d11432ed0a84602e8861c0542242450620a21221c203e0a9) b3Z)
 (b3U 0xc0a402a4aece8468a66828642c150eca84620ff60198657241306161153b4291a083f4905aa5d4c4901b21854eb2c86420b3862a11212283025208a0d094403e0a9) (b3N (b3N b3Z
 (b3U 0x5762136625356141532321409765812430b5911601a0524224424608a21281e003e02a) b3Z)
 (b3U 0x104057653256435324132410a867532104ab0a0e04a0522228310490884c20e203e02a) b3Z))
 (b3U 0x430160476563545635123422109867532140635814c33aa1900b16c065da14c85018f48512ace46820b6922c09422414505208a0a20e103e089) (b3N (b3N (b3N b3Z
 (b3U 0x8e02c0a6e88aa6ca26484642130cae8624157c229a76541320ab0c1601a0924224308508908980e103e04a) b3Z)
 (b3U 0x4026321564531325544130a796523410a6940e08a2128a22302460610b08c803e02a) b3Z)
 (b3U 0x9810550115cd58995450cc884261d948d0064fa0330cea6482108aa1a68753420193940d2b4391a00c6e88659e148d006341832f0ca468029f0a1c0521224430610910c816203e0c9) (b3N (b3N b3Z
 (b3U 0x100d91519951950c84c884300d0290912218310504910c40e103e00b) b3Z)
 (b3U 0x206064543623544163352210a876534120b0141604a05242243014a08a0c20e103e02a) b3Z)))
 (b3U 0x60350562751462455614234321098657231404e28144b2b9a10826d406a5d590c8053760334aec6842098942c1121228244444640940e103e089) (b3N (b3N (b3N (b3N b3Z
 (b3U 0xe20c8c068ea8a6ea4682644214ead026841572228976541320aa8c150191110a12308520910980e103e04a) b3Z)
 (b3U 0x162135514454532053243210e4121228290490620a20e103e009) b3Z)
 (b3U 0xc802a6c50a88eccae4a4628642130eca864211860195678214308b91152b3c1920844e88661d950c841852452f0ca68420c28a2a2122221424610a41221c103e0a9) (b3N (b3N b3Z
 (b3U 0x4195195518d48d0508c84300c828890a181290448620a80e103e00b) b3Z)
 (b3U 0x63406501656434515422332109876534120ad180e04a2120a24290484620920e103e02a) b3Z))
 (b3U 0xc02428ea84c6cf0eca86a6a424130eca86420d6621987654321074b014c3b2a19083a3806619d508c41c284350eca48620e1221a2121224308520910e092203e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x5140d951949d19914c4c884261d58904c2c084552eca6284167942a975631420b2091604a03242243105048a0c20e103e06a) b3Z)
 (b3U 0x2204caae8cc4a8a4868662412f0ac86421522829768513420a7461601a0912211310488620b08b003e04a) b3Z)
 (b3U 0x3b2830a2aa323b1ab9a1891891044b3a9a1084cd405e5a14d08065f28312eac86240db122c2121221428610a852219003e069) (b3N b3Z
 (b3U 0x10302b22a2b131a89a192108602a1121228310490890c10e103e00a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLRLRR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x20e0ac868a86c4c6482a642134eca26841641828a76514320a4c91601a0922218308508908a80e103e04a) b3Z)
 (b3U 0x280b2338321b2a3929921899288543b291a0850980661d94490c20d84514eca286411a922a0922228308508908c80e103e069) b3Z)
 (b3U 0x2832a1a138b329aba0a1191a884bc2b12188429206a1d590c481cc4450f2ac42861068a2c0944221428610a40c216103e069) (b3N (b3N b3Z
 (b3U 0xc8140509591455910c88c430150890914180a88448640a10e103e00b) b3Z)
 (b3U 0xc202a68ecca6e2aa48686424150ace268415b2226785912340a7c5150491110a10b08520910e093003e04a) b3Z))
 (b3U 0x1a8b103b23291a290a29a188453b299200b66c05e619490c4149304f2d0a86420d7942c4541244450520910940e103e069) (b3N (b3N (b3N b3Z
 (b3U 0x1312809a329b18a2a28918602a2121214308520984d114403e00a) b3Z)
 (b3U 0x18494d91c9995514508cd0842615d848d029c60512eac462814a9829867541230a60a1601a2121224422510940920e103e06a) b3Z)
 (b3U 0x25064567448137562145332120986753421088e20cc3b291a00cb69065e1950c8417818530cea624809e062c0544244424610a40d094403e089) (b3N b3Z
 (b3U 0x1510265567464365424133207a86532140a8091604a0324214308542940c20c203e02a) b3Z)))
 (b3U 0x501713725042764654623451320986753421057220cc33a98a1027908aa19d50c8415c48350cea268409e222c0944244308520684a106403e089) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x61054036464564554321322108976531240b389150191111218308520908c20e103e02a) b3Z)
 (b3U 0x10240656571234656323441209876534201a5300d088a109188282490610b10a103e02a) b3Z)
 (b3U 0x660150534275656563243134120a97653241091580d4c32990a0488a0aa61950c84221503512ac62480f78a2c11442424614a0890c414203e089) (b3N (b3N b3Z
 (b3U 0x411589598d190c8494d04300c848850a181290488620a80e103e00b) b3Z)
 (b3U 0x1851158dd59d9154490cc884261d5848d02b76052ecb0462815da228957623140ae0a1601a2120a22428520920920e103e06a) b3Z))
 (b3U 0x280b0320232a9aa1b29a10919085433a9a1083d380aa19d4d0841e8c0350eac86420d0222a1124212310510910a10e103e069) (b3N (b3N (b3N b3Z
 (b3U 0x56020651345743213424532109876543120ac611604a0324224302510940c20e103e02a) b3Z)
 (b3U 0xcc028a8ae8aca4a8264662410d2ea4286156c42a786521430a9111601a0922218310490608b08c403e04a) b3Z)
 (b3U 0x2a8313289b9b22b120a11a190844bb2a19084db406259d4c85020d28512cae64280a9122c0521224430610910c80e103e069) (b3N b3Z
 (b3U 0xc20a60ac4ca8c688a642846214f0ac248615fa228976543120aa49150190910a14304510940c80e103e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLRLR : E19B.Tree :=
  b3N b3TLRLRL (b3U 0x60140450746324543665252313210987652431041f014c3b292180a0d806619d50c840a888550cae846205422298765243103f8c14c3b291a080f250aa1d5890c407924542242430608a21280e103e0e8) b3TLRLRR

set_option maxRecDepth 100000 in
private def b3TLRL : E19B.Tree :=
  b3N b3TLRLL (b3U 0x6754601250347765433423124521098765432100d2214c32ba190816908aa1d94d0840be60550eca684025eb01a8675324102f1214c3b2a190817660a61d5908c4038245812884885208a0a20e103e0e8) b3TLRLR

set_option maxRecDepth 100000 in
private def b3TLRRLL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x18055518d91d1d54c850c84829da150c842c94854ed0a26481598c2a758613240a9031601a05212283045108c0d094803e06a) b3Z)
 (b3U 0x1581855015d5cd1950d04c8c884229d9450c823f30512eac28460f4922c0544242428610a40a20e103e049) b3Z)
 (b3U 0xc04ac068cea28a88ec826a62440f30ca64280fbc8287965432107d240c4bab192082c908a2a59490c05f83032ed4a62480d90c2c0944224302520984a20a803e0a9) (b3N (b3N b3Z
 (b3U 0x112812099a298aa20a990602a1124222310542920c216203e00a) b3Z)
 (b3U 0xe82cac680c86ea84626a424130cae48621586019865724310ab910d1091110a12308520910e092203e04a) b3Z))
 (b3U 0xd85d0055d15592190d50488cc82a1d950c8417e64352eca84620c3301a9765341206151154bb29a10830888669d948d0418024334eac24680b78a2c1144260c24520910c414203e0c9) (b3N (b3N (b3N b3Z
 (b3U 0x20cc68caeacea4a8466284212f0ca8462168c829785632140b1c51601a0912218308508908c816103e04a) b3Z)
 (b3U 0x3062155463526452144331209785641320a6211601a1124222310450610b08c203e02a) b3Z)
 (b3U 0x32820b183232aa19b298a1291085433aa109831a90a61d590c4824144512eac28460c6922c0944241428610a40a20e103e069) (b3N (b3N b3Z
 (b3U 0x100d1d551519590c84c88430150191111218304520920c10e103e00b) b3Z)
 (b3U 0x195d9c550d50cdc4c95108842619d4d0842bd6052ecb0682415f2229867514230ae0a1604a0320a28428520920920e103e06a) b3Z)))
 (b3U 0x302282a3932b0b2992b09899190a04c3b2a190825b80a61d950c8052dc0330eca846209644298765423014b220d3c2b1218825888a9e15890c052c44341244430620a11241e003e0c8) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x5206065432544634163352210a867543210a6d11604a0524224301510940920e103e02a) b3Z)
 (b3U 0x28cc06ae84a8eaec4a4862642130eca8460328421a86752430194110d43b292180d00606619d508c068028330eca8640320121c0544242448610a41220e203e0a9) b3Z)
 (b3U 0x12228b3b2983a9a312a099891044b3a9a108459405e5a150c8062b28312eac86240c2922c2122221424610a852219003e069) (b3N (b3N b3Z
 (b3U 0x80419149551450d08cc8430451088908980a824a0620920e103e00b) b3Z)
 (b3U 0xae20e4c0ec8a8a4846ca662412f0ac426815c4819875614230ac940e10a1110a12302450610b08d003e04a) b3Z))
 (b3U 0x31665250235467734452341120a867534210733015433a9a1083978065da14c9041c788350eac84620e5222a1124212310508920d094203e089) (b3N (b3N (b3N b3Z
 (b3U 0xc08aa0ae288cec6286a4644212d0ea68421618c29786541320ae051602a1120622430620920c216103e04a) b3Z)
 (b3U 0x12015023621552643144309a67521430a84a1610a4321224308582888c806403e02a) b3Z)
 (b3U 0x1d19590118d19159cd4c84c8842a19d508c4264c0330eca682411d482a1111218302520920c20e103e049) (b3N b3Z
 (b3U 0x3015346576553654123422109876542310aee11601a0922228310490890c116103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLRRLR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x28caa0e8a8c6c4c86a26442112cea624815a9428976531240a3c9150192112212308504940c20e103e04a) b3Z)
 (b3U 0x4082caace868cae64a8266442112cea486213d2a2a786532140a054153c32a19084f0a0661d94d0481cc4452f0ca28640fb8a2c0944244442610940c216103e0a9) b3Z)
 (b3U 0x418d9494150518c9510c84c261d9508c0611c0312cea468210850291114212308520988d094403e049) (b3N (b3N b3Z
 (b3U 0xd8918549958548d114c8430250190514214290484620920e103e00b) b3Z)
 (b3U 0x36572201554643154243312087a6534210a4051602a1120612310490610b08d003e02a) b3Z))
 (b3U 0x19d584058d5011958c9144c8d08225d9490c41af4c352cea64802d7241a8675234015a110cd4329a10835a606699d4d08419d28352cea8642098061c1144251444604a40920c803e0c9) (b3N (b3N (b3N b3Z
 (b3U 0x1c41049595051559508d8cc4825e1590c806ce5032ecb08620553a219867512403a9860e02a03122123044a0620b10b003e06a) b3Z)
 (b3U 0x4010563546324661354232109867541230a7211601a1124222310490890c10e103e02a) b3Z)
 (b3U 0x42ce60ca0a8ae8264ca8264864152eca648212db01a9685342108ad20cd3ab11a00b00485a25d50c8417d18352cea864209c861c1144251444520890c414203e0a9) (b3N (b3N b3Z
 (b3U 0x10495594d8c8550850c300d02911111882844c4684a40d003e00b) b3Z)
 (b3U 0x3031baab92a323aa18921890601a2122211308508940e086403e00a) b3Z)))
 (b3U 0xca08c46c40a8a830ae2846a62412ecb086420ac421a7856321405411153c2b219082968866195cc50813c2452d0ae268409e0a2c0944244442610a40e086403e0a9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x4501646765465221534332109876543120b3d80e08a2120a12290484620a20e103e02a) b3Z)
 (b3U 0x3206104225615264314530a967523410a48a1604a4322228308582888c806403e02a) b3Z)
 (b3U 0x1895585815148d9d0c4d0d08842299d50c841b3c4350eca4862121601987654321053210d43b291a084108862a594d0805f530334d0a68420a3141a2122222302520920920e203e0c9) (b3N (b3N b3Z
 (b3U 0x408d19955914d0850d484300c8289109181290488620a80e103e00b) b3Z)
 (b3U 0x61015662554671454324321306875932410a745151090912210b08520908e092403e02a) b3Z))
 (b3U 0x81d9150d951d9d095450cc88429e19490c41c15032ad0e26480e8222c2120a24424610910c816103e049) (b3N (b3N (b3N b3Z
 (b3U 0x84100d51519d195590c4c884261d94c8502c584552eca642816a142a976541320a6491604a0324224308504940c20e103e06a) b3Z)
 (b3U 0x675614065546434512233120a786512430aa911601a1124212310490610b08c203e02a) b3Z)
 (b3U 0xd41d18d1d95d1994d1448c848225d588d0426830312eac28460f3122c0944241428610a413094403e049) (b3N b3Z
 (b3U 0x133028a9baa3212a0992099044bb2a1908574689e6994904c2c8304f50ca628416392287a5612430a5c51602a0322212308520984a80c403e08a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLRRL : E19B.Tree :=
  b3N b3TLRRLL (b3U 0xc0a802ac4eac86904e8ac6428642150eca486207ee02a8765243013f300cbc2b211881a108a9da1490c40fb4854ed0a486027a241a8765243101e0a153c32992080ca30aa1d9490c40680c542242450608a41141a103e108) b3TLRRLR

set_option maxRecDepth 100000 in
private def b3TLRRRL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x5613506246345212434523109876512340b2b00d1090910a14304520920c10e103e02a) b3Z)
 (b3U 0x1c94191411d84d8958c50d4c884261d950c8059084330eca864213d2a197865342019e540cc3b2a190831088661d950c8067718330eca68402ae8a1c0942241450620920c216203e0c9) b3Z)
 (b3U 0x765406150646537354431231220896753421080e80bcb429a090402509e5a14d0806002830cf2a42860ee0c2c2121224422610a852219003e089) (b3N (b3N b3Z
 (b3U 0x5625136563652141523321409865721430b5d11601a0522222430608a41241e003e02a) b3Z)
 (b3U 0x338328322a1b229a8991a1108602a0922228310490890c10e103e00a) b3Z))
 (b3U 0x6a4ca2a0ece8a6c8a2c886442150eca84620ce601987563421066210d433a99200b369066a1950c8419430334eac864209b921a11212283025208a0a20e203e0a9) (b3N (b3N (b3N b3Z
 (b3U 0xa0a0a268aacc482c6884642150eca4280767981a857612304a5890e01a05212283045208a0a40e203e04a) b3Z)
 (b3U 0xa80260c8a8acc84c264a8642130cea642814c9429865731420a5891604a2120a243014a08a0c20e103e04a) b3Z)
 (b3U 0x670546027354764546425313210987654321094f00cc3b2a09904a288a619d50c8423a28530eca84620c1122a2120a22428608a41240e103e089) (b3N (b3N b3Z
 (b3U 0x180d51c95499548d9050c84300d1091110a12308520911110e103e00b) b3Z)
 (b3U 0x6125346726655451423342109756832140b0511601a0521228428520920920e103e02a) b3Z)))
 (b3U 0x194dd541c81c51599088510c4c8225d948d04149944f30ca64280a4482879654321051e40c4bab1218827908a2a5950c80546302f14ca28460988a2c0942228302520984920c803e0c9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x10098194d94914d150d884c84261d94904c2c050530ace284614da228976543120adc91604a0324221428620920c20e103e06a) b3Z)
 (b3U 0x181558d94550dd9450850d0c4825da1508c068d8834ceb04860346a21c0541244430620a11241e003e049) b3Z)
 (b3U 0x329a80b233aa22ab1a0911990844bb29a10846b20aa5d9508c423860352eca68240d0222c1144212290488620a10e103e069) (b3N (b3N b3Z
 (b3U 0x195c8055589905094d0cc8430150191114212290490608a20e103e00b) b3Z)
 (b3U 0x8831aaaba33212a3192099044bb2a190857498659e1508c06b94832f0ca62805502219876514203a3830e02a0322212308520688a80c403e08a) b3Z))
 (b3U 0x30090ba2b211b2422ba1a9a90904c3b2a1908369886a1d9490c41d6c0330eca86240e5422987654321070e10d43b291a083a68869e5584d0816114530aec6824099062a2122222302520920e092403e0e9) (b3N (b3N (b3N b3Z
 (b3U 0xc02406ac4c8aac8a28648642130cea46821652429856724310a7111601a0521224430610a40a20e103e04a) b3Z)
 (b3U 0x2031565454236561542432109876543210a9580e08a21112112824a0620920e103e02a) b3Z)
 (b3U 0x764567565408135346143232120986753421099620cc3b292180cc09065e1950c841dc18530aec62480d2862c0544242428610a40d094403e089) (b3N b3Z
 (b3U 0x6c02a04822aacc64c8268a64152cb0268414fa229a68531420a7ca1608a2120a30b01488490640b003e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLRRRR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x4c02a0c822aa48c6a8248664152cb042861532229a68512430a98a1610a1120a30b01488490640b003e04a) b3Z)
 (b3U 0xd88159d194558d14508c50c225d948d0067e30352cea648213f142c0942248461620a89240c403e049) b3Z)
 (b3U 0xcc048aa8c6e86eecaa846624210f2ca468210d481a87652314063d21543ab190a03cc88a1e594850c2011850f2ac428610b0a2c0940a24430610a40c216103e0a9) (b3N (b3N b3Z
 (b3U 0x1841059885558950cd450c8300d08921091882823425106406203e00b) b3Z)
 (b3U 0x360152547546232514433120a786532401a8d10e02a1120612310490610b10d003e02a) b3Z))
 (b3U 0x1985d005499115a195c904d4cc82a1d950c841b864352eca64820dbb01a9765341206d91154bb29a10836a88669d948d0419924350eac62480b08a2c1144260c24508940c414203e0c9) (b3N (b3N (b3N b3Z
 (b3U 0x11228b3121aa89a320918602a2122212308520984d114403e00a) b3Z)
 (b3U 0x2b3019280a921b20921a29890604a21206243084a0610b08a203e00a) b3Z)
 (b3U 0x5036375643812764514325241097685432108a220d433aa190831e50a9a1d4d08418f1854f0ca64820a8062c0544244424610a41221a103e089) (b3N b3Z
 (b3U 0x2a20c8aaec8c68ca84426640d0f2a4682161c428976542310a7431604a0324214310542920c10c403e04a) b3Z)))
 (b3U 0x1841d99150189dc5551054c8cc8261d950c841655834d2ea46820b4a81a6785324105a120d4b4290a182c250a9a6144c90167184ed34a46802b30c1c2148642448610888c806403e0c9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x46015506434665353124322109785632410b3c51610a11212213045028a0c816103e02a) b3Z)
 (b3U 0x23019030a10a9b128aa218604a21286243415208a0c206203e00a) b3Z)
 (b3U 0xe20c4a0ac8c486c8e686a42642112eca4860324441a86753420153520d432b9a10843888625d9508c424730312eac68402af921c0940a44430610a40a20e203e0a9) (b3N (b3N b3Z
 (b3U 0x18c1859151185148d48c8430250191110a18302520920920e103e00b) b3Z)
 (b3U 0xce80aca0c2a8a8628a46442612f0ac824615c422a768531420af121604a1120628310450608b08c403e04a) b3Z))
 (b3U 0xc0260e24ea82aca86aa84c8642112cea86402f750197586432105ca20d4bb29a100bdcc069e158d0841725030ecb486402f6921c0521214244460620a80e203e0a9) (b3N (b3N (b3N b3Z
 (b3U 0xac02c08ca4ee4c6462886a4212f0ca682056a0c19786542301ad050e01a1121228304504920c816203e04a) b3Z)
 (b3U 0x48c0280842a2ca62ac84a664112d4a46209559418a96523104a9890e22a2121224308502940c106403e04a) b3Z)
 (b3U 0x3056253465812776314523241097685432109b220d433a921883cc50a9a1d48d041cc18550eca64820e8062c0542242430620a21221a103e089) (b3N b3Z
 (b3U 0x402aa8e6c4ceaca82668442130eac8246160c22a785614230aa851601a0924224310484890c416103e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TLRRR : E19B.Tree :=
  b3N b3TLRRRL (b3U 0xe0c640ca886e2cac6e4a88246a24112eca648208ac4298765342102ca11453b292188242689ea59490c4120304f52ca486028f9818a75642310264913d4b29920823230a61d950c840ba14581284490620a213094403e108) b3TLRRRR

set_option maxRecDepth 100000 in
private def b3TLRR : E19B.Tree :=
  b3N b3TLRRL (b3U 0xc024820ea8caeb2e70c84a866244130eca864206dd42978564320136aa0c4bb2992081b340a25d94c9004d8a0330eca6482052c42987653240128620cc3b2a19081ae58aa1d9508c40d628550eca846026a941a875642310114914bc32a118808630a61d94c90402a0c581248428620a852418403e188) b3TLRRR

set_option maxRecDepth 100000 in
private def b3TLR : E19B.Tree :=
  b3N b3TLRL (b3U 0xc0a40ea28ac4c86ea886e826642412f0ca8642045e02978654320122b00cbab41a10808d08a5e1950c840875052f0ca86402432819768543210225213cc32a190810a60a1e5950c8403f145412484486208a0b08c403e108) b3TLRR

set_option maxRecDepth 100000 in
private def b3TL : E19B.Tree :=
  b3N b3TLL (b3U 0xc0a6e0a28aeca88c4eac6842642612ed0a8642031602976854320118700cbab41a1080bd08a5e1950c840605052ed0a8642028242976854320113520bcb42a19080a650a1da550c840290c5412484486208a0d08c403e108) b3TLR

set_option maxRecDepth 100000 in
private def b3TRLLLL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x5461506434663514323522106987542301af0a0d1091111210b02520920c20e203e02a) b3Z)
 (b3U 0xc20aec08c68ae68ce48a462642112eca4860316c41987652340186520cc3ab12180c7088625d5890c066930312eac48620aa121c0544244424610a40a20e203e0a9) b3Z)
 (b3U 0xce220ecace8a50ac6a8468642112cea68402f9d0197685342107c620d43ab21180be0c069e19508c05735030ecb448602b8121c0524212244450620a80e203e0a9) (b3N (b3N b3Z
 (b3U 0x28a0a8ea68ce46c68a26442130eca2468168c22a876532140b3111601a2121224304510940c10e103e04a) b3Z)
 (b3U 0xc202aae86ac82c8ea4684624150cae24861572226785913240a985150491110a10b08508940e093003e04a) b3Z))
 (b3U 0x300aaa8389b8b229aa121a1891053b2c192082e960625d58c904173a030f2ac64802b948178956423105c4c154c32921882e0605e9964d084161244ed50a64820b78c2c0512218304510984a80a403e0e9) (b3N (b3N (b3N b3Z
 (b3U 0x3180b02a3a9a2a1a8a1193108601a2121224308520910910e103e00a) b3Z)
 (b3U 0x6601204542536531425432109876543210a5980e10a1111211282450610a80e103e02a) b3Z)
 (b3U 0xa04ca0c2cae8ea6c6462884264112eca6480325501798653421084e20bd42b19200bf24861e99508c057c183134ac86402a50a1c2122212308508988c115003e0a9) (b3N (b3N b3Z
 (b3U 0x188c1d15594915908c4d08430150190912218304510940c10e103e00b) b3Z)
 (b3U 0xb0903389b3922a9219a290850192111214302510940920e103e00a) b3Z)))
 (b3U 0x1b128232b21a3c09b2b90a2990904d3b2a1180a4318a619d50c8411088530cea8640286c41987653421012e11453b292180a4298aa19d4d08411048550cea6840286a41a87654321012d11454b29920822e30a61d950c8403a0c581284490620a20d094403e148) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x59011595cd0d954d084c884261d58904c2b184552eca2864156142a975614320ad091604a03222283105048a0c20e103e06a) b3Z)
 (b3U 0x15980501195cd51d8c8c50894c4225d944c9028128512eca264811f922c0544242448608a40c40e103e049) b3Z)
 (b3U 0x9551c59d50190cd890c54c4882259d4d08421ba0330cea64820eb9627968534120858a13cb429a100c2650625d59084c1ca2450eb2c86240a2062c2120a24424610a852219003e0c9) (b3N (b3N b3Z
 (b3U 0x459555d18d949910c84c8300d029090c184282448684a80c803e00b) b3Z)
 (b3U 0x5413306445735612435622109875614230adf00d1091110a12308520910910e103e02a) b3Z))
 (b3U 0xc0a602aaaec8e4cac648286426150eca48620dde0198756421306da1153b4299208336905aa614c4901ab1854eb2c6842098862a21212243025208a0d094403e0a9) (b3N (b3N (b3N b3Z
 (b3U 0xc80ae0acae288c62a648462412f0ca246095e0c19867532401ac830e01a0922218310508908d114803e04a) b3Z)
 (b3U 0xc204c0acc2aeac6a48268684152eca864214f3026a95723140a7491610a1120a30a44450604a80a403e04a) b3Z)
 (b3U 0xb00a94138312891a218a18434baa1900cad206a59d4d080656602d0b52468032b061c45412242844a0708980a803e069) (b3N b3Z
 (b3U 0xaa0c20c88c8aa8824646642114cea28407623017a58621304ac8a0e02a1111210a884a0610980e203e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRLLLR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x3125054543552144321308967523410b2e80e0290912218308520984d114403e02a) b3Z)
 (b3U 0x8119d54d1d8d159c95058c88429e1950c8427950330eca86240c7a22c0942241450620920c216103e049) b3Z)
 (b3U 0x106206554657132346453342210a56782431081f00cc2b3891a039540a961d908c42065034b0ec48260b38c291114212308488888c816103e089) (b3N (b3N b3Z
 (b3U 0x1441c1914d989890c514c84300c8489108981290448620a80e103e00b) b3Z)
 (b3U 0xa8cac8ea286ce6286a4644212f0ca6824158a829786543120ab461604a1120628422620920c216103e04a) b3Z))
 (b3U 0x1418c0581949491514c5090c8c42a1d9508c41a2c0330cae48260d0422a11212283025208a0a20e103e049) (b3N (b3N (b3N b3Z
 (b3U 0x2406acecaa88caa28648642130eca24681661829867512340b44a1601a2122222422608a41240e103e04a) b3Z)
 (b3U 0x264023465317541435523120a678514320a6d20e02a11212283045108c0d086203e02a) b3Z)
 (b3U 0xc402a6c44caca90a8ea8628642130eca864212a601975684213094511532bc2118844c88661d9490c41ca2452d0ea46820db0a2a1121221430620a21221c103e0a9) (b3N (b3N b3Z
 (b3U 0x1015915918d18d1484c884300d0291114212308508908c80e103e00b) b3Z)
 (b3U 0x504364546617541234523120a768514320af520e02a11212283045208a0d086203e02a) b3Z)))
 (b3U 0x601505256743356245432143210a56782431054f00cc2b3891a02a540a6159c8d04151a0312cea286409894291114212308488888c80e103e089) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x4d49d9115895a1588c50c842559e0850c2cd44530cae48621581229685742310ac051601a2122221424610a41221c103e06a) b3Z)
 (b3U 0x6015024131576363246541320a768541203a3920e02a1114188224308588640a103e02a) b3Z)
 (b3U 0x31656730645674645542132210a8756423108ff01543ab21180c7d80661d5890c420184550eca846211d242a1121228310510890c10e103e089) (b3N (b3N b3Z
 (b3U 0x55914dcd1d99048cd4884300d04911142113104888a0c116103e00b) b3Z)
 (b3U 0x466053501256563125342314087a5634210a3c51602a0920624308460640b08c403e02a) b3Z))
 (b3U 0x14d9415095850d8490d084c25e1950c841d89052f0ca84602ebc41c0942218310510988d08c403e049) (b3N (b3N (b3N b3Z
 (b3U 0x6203567574556451432432109856721340b4911601a0522222430608a41240e103e02a) b3Z)
 (b3U 0xcc02a0c622aa4c66a8248864152cb0284614ea229a67534120a98a1608a2120a30b014884a0680a403e04a) b3Z)
 (b3U 0x20c84a8ace66ace48a846624212f0ca8460333c81987653240191520cc3ab21180c768861e5948d006391830f2ac46803108a1c0542228424620a20c216203e0a9) (b3N b3Z
 (b3U 0x606135465236545143423210a865732410b1d11601a0511214290490610980e103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRLLL : E19B.Tree :=
  b3N b3TRLLLL (b3U 0x1607450456775144568473223321087a95423013878143d4aa11809c1c06615d890c40dfc0530aec486026f6018a6574321037e814532ba19009bd405e15a508c40d184534cea846206fb029a6754230137980d42cb219081a2909ea59490c40d130521228288460520920e103e168) b3TRLLLR

set_option maxRecDepth 100000 in
private def b3TRLLRL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2c8a0a688cc4a8ca8624642112eca86205639818967543102a3ca0d0290912210b04510940980e203e04a) b3Z)
 (b3U 0x195d905140951055148c84cc2295d890c05eb28334ace84620f5922c0944250c48610b091818403e049) b3Z)
 (b3U 0x660520156372425564345114320a9765423107f580d4ab39209839488a6a1948d041f9303350ca24680b88a2c1144242461520910a112803e089) (b3N (b3N b3Z
 (b3U 0x1553612451346225434321009876543210b5b00d1091110a12308520911111e003e02a) b3Z)
 (b3U 0x405345716753461532432210a867523401aac60e04a1120a28310490884c216203e02a) b3Z))
 (b3U 0x31664550435674437452321120a86753421063f015433a9a10831d8065da14d08418a88350eac86420c2a22a1124212310510910d094203e089) (b3N (b3N (b3N b3Z
 (b3U 0x98411594d9559d4508cd084261d94c5082d150530cea826414e2228965712340af491601a1124221424620920c20e103e06a) b3Z)
 (b3U 0x5056431627654612433254109876534120a6580e04a2120a24290444620a20e103e02a) b3Z)
 (b3U 0x32aa838a02b131ba3a920998a1044b3aa190849f406619d48d042102c4f2d0a86241221427968543201890a0c4b2b918a036c489da25448d01dc1850eb2c842609e062c0522228424610a852219003e0e9) (b3N (b3N b3Z
 (b3U 0x188180518950c514d490c8430451090910980a90488620910e103e00b) b3Z)
 (b3U 0x72015605454326313653242109765832104afd10d0192111214302510940920e203e02a) b3Z)))
 (b3U 0x98054d5841d49d199104d48d08261d950c841355834b0ec846209a281a6795432104cd20d3b4a909a026450a962588c50131184ed52a86402980c1c0948644450610888c806403e0c9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x14195c4c91d51884950d0c84261d950c842b130530cea68421589429876543120a6c91602a0324224424608a21280e103e06a) b3Z)
 (b3U 0x650456501243645372143232610a876512430a0521543ab0921847e88a29d94850c28128514eac428611f922c2142241444608a20c80e103e089) b3Z)
 (b3U 0x67054602745746353632541321098765432108bf00cc33a9218845c88a619d4d08420d28530cea48620d0122a1120a22430608a41240e103e089) (b3N (b3N b3Z
 (b3U 0x48840c5498c9055114c3025029830a190a824a0610a40b003e00b) b3Z)
 (b3U 0x1b2030a82b322b22a09119890601a1124222310490610b08a203e00a) b3Z))
 (b3U 0x303a80a1b2a2b30baa21191a890543b2992083a180aa1d94c9041cfc032cf0a48620dfc41a1121218310510910d086203e069) (b3N (b3N (b3N b3Z
 (b3U 0x265605614326431345432210a786543120b1521604a2120a243085028c0c216103e02a) b3Z)
 (b3U 0x2a20c6ae8cac6c8a64462840f30ca86421519828a67543120a80a1608a0311211304520984980c803e04a) b3Z)
 (b3U 0x54551d811d95d21cd14c8c4882259d4d080665a0330cea68420f51617968534201988a0c4bab21900b6a48659e148d005dd1830ed2a86402d1861c2121221428610a892219003e0c9) (b3N b3Z
 (b3U 0x6010654546525351343242109867541230ade11601a1121228310490890c10e103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRLLRR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xa020c866c8a8e4c246a8642130eca86241664829a67523410a9491601a0912218308508908c80e103e04a) b3Z)
 (b3U 0x115815c08d95c51cd90494cd0841ea2550c84274283134ca864213f0e268a9514230a086143d4a9a1084ec30626994850c1dc14530eca86420d9062c4340a42450608a412418803e0c9) b3Z)
 (b3U 0x1303a2a028b9b1a390a29991085343a99200c16a061a5d448d017a1850f2ac26480b68a2c0522228424610910c816103e069) (b3N (b3N b3Z
 (b3U 0x141c41910954c854d190c84300d1090511214290484620920e103e00b) b3Z)
 (b3U 0x4ac2e0ca64a68c2a866844212ead0462095b2217985612403ac8c0d1090910614302510940920e203e04a) b3Z))
 (b3U 0x2b02983393990a2aa192098a29053b4a9920835c905e9a5508c4197282f12ca84260d90c2c1141250c50604a40c406403e069) (b3N (b3N (b3N b3Z
 (b3U 0x1125054165452434321309876532401b4e80e0290914214308520984d114403e02a) b3Z)
 (b3U 0x1894d85d5d951145148d0c84261d950c8429b60530eca284614a9829867541230a54a1604a0324224422510940920e103e06a) b3Z)
 (b3U 0x90145591d605cd891914cc8482619d4d08062c88330eca864212ea61987652340197120cc3ab12180b0c88625d9490c057618330cea846029d861c0544244424610a40d114403e0c9) (b3N b3Z
 (b3U 0x3525466143515244321308967523401b0a20e04a0522218308520988d094403e02a) b3Z)))
 (b3U 0x312a00b033b2b229a18a1299084c2bb1a09028108aa5d9508c415f60352ace48260a9222c1144242290488508940e103e069) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2ac08c68aacc868a4626442130eac862415bc229a76531420b3cc1601a0924224310508908940e103e04a) b3Z)
 (b3U 0x2031665456765451434232109876543210a4d80e08a2110a12290444620a20e103e02a) b3Z)
 (b3U 0x283293289ba2b129a0a119a108543b292180c84c0661d95048c1f730512cea46280a4142c0544244444520920920e103e069) (b3N (b3N b3Z
 (b3U 0x1519945115905148c8cc8430250190512218290484620920e103e00b) b3Z)
 (b3U 0x16136205216532545144309876521340a8451608a4321228310582890c414203e02a) b3Z))
 (b3U 0x601505454565736643432321120a86752431079b015433a921883cb8065da150c841e488350cae86420db222a1121218310510910d094203e089) (b3N (b3N (b3N b3Z
 (b3U 0x4c0a0ac268aec6828a668442130eca6428160422a876524310b2091604a0322228308520908c20e103e04a) b3Z)
 (b3U 0xae24e6a80ec8c6ac4688a26412ed0a8642156c419876532140aad20e02a1124212310510684a10c403e04a) b3Z)
 (b3U 0x2048cc8ae66ea8ecaa8462642130cea4680337501a68753420185d40d2b4391a00b06886259d50c8060c28312cae86402a8921c0521224430610910c80e203e0a9) (b3N b3Z
 (b3U 0x1c1d45195149d0d9450c884c21e99448c12c85034d0ea682055ca4178a6524103a7850e02a0321224304460620b10d003e06a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRLLR : E19B.Tree :=
  b3N b3TRLLRL (b3U 0xac480acc0a2ea8e64c86268644210f2ac468206a48297856234101ee11543b2a19081ced0aa5d94c90410560552eca6480282301a876532410311214c3b2a118811c50a61d5908c40bf245812884485108c0c20e103e108) b3TRLLRR

set_option maxRecDepth 100000 in
private def b3TRLL : E19B.Tree :=
  b3N b3TRLLL (b3U 0x185455d89588115cd8dd0c910c4825da1508c4059c452cf0a684205c60296785342012df00cbc329a10806708a59e14d0840b64852cf0a684025aa419768534210245113cb42a190805a509da614d08408418541248448620a20d086403e128) b3TRLLR

set_option maxRecDepth 100000 in
private def b3TRLRLL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2ca80ca6aa86a886c424642134eca286415a1828a75641320a9491601a0922218310508908a40e103e04a) b3Z)
 (b3U 0xaace280acae6c8a8682646442112eca4680326441987652430181120cc3ab11a00c9288625d5890c062030312eac48620f1921c0544242428610a40a20e203e0a9) b3Z)
 (b3U 0x9595814d451d19d8d04c8c508225d9490c41af944f12ca82460fbc8287965432107da40c4bab1a10828908a6a194d0841f5302f34ac26840f78a2c1144222302520984920c803e0c9) (b3N (b3N b3Z
 (b3U 0xc20a04ca6c86ae886a424682150eca26841652229a76534210b3c91601a1124221310510910c20e103e04a) b3Z)
 (b3U 0x61015367556371452434321206875932410a985151091111210b08520908e092403e02a) b3Z))
 (b3U 0x601505245637366562423134210a56872341060f00cc2b38992030540a615d890c4181a0330aec82460b894290912218308488888c80e103e089) (b3N (b3N (b3N b3Z
 (b3U 0x5416306267552612435324109876512340b4700d1090912211304510940c10e103e02a) b3Z)
 (b3U 0xc4a0c6a0e2864a828a64862410f2ac284614c4819876512430a5d40e08a2110a12302488620b08b003e04a) b3Z)
 (b3U 0x640526047155436763135234210987652341093280d3c328921831ea0a9961c50c81d044512eac86240c1122c2121221428610910c80e103e089) (b3N (b3N b3Z
 (b3U 0x18041991511544c908cc8430850888908980a84450608a80e103e00b) b3Z)
 (b3U 0x1409515d84d8d8850c8d5084261d590c482be84550cea628415e0c2a876534210a5c51604a21206243024a08a0c216103e06a) b3Z)))
 (b3U 0x322b00901b39bab212a1989229084c2bb1a10818b10a2559cc9040c584550eac8642062a82a96572341031511453b2a118818a60a699d490c40c528581284490620920920e103e0c8) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x95841950d59c8c54d0d088425e1949040eb6442d2f0a842075e1417985612304a5090d1090312212302510940c20e203e06a) b3Z)
 (b3U 0x14099c19d18d511cd5048cd4842a19d4d04828148530cea68240c6a22c0940a44450610a40a20e103e049) b3Z)
 (b3U 0x106206554657142336354342210a5678234108ab00cc2b38992030b40a961d908c42295034d2ea68240b88c290914214308488888c816103e089) (b3N (b3N b3Z
 (b3U 0x4095195958948d050cc84300c848850a181290448620a80e103e00b) b3Z)
 (b3U 0x291023383b2328a0a1b299908601a2111214304460620b08c203e00a) b3Z))
 (b3U 0xa0a4ced0a2a8c6a6426486842130cae68402e2c21986754320170580cbb42a1900b889065e1950c805bd30312ace46802ad921c0940a444505208a0a20e203e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x105056742744364365132210a867524130b4121601a05212283045108c0a40e103e02a) b3Z)
 (b3U 0xae20a4c0ec8a8a4c4688662412f0ac26481514819875641230a7940e08a2110a12302460620b08c403e04a) b3Z)
 (b3U 0x1980540519511c4d94d0c48c8942a5d9508c426360352d0a8642131241c1144250c445088c0c414203e049) (b3N b3Z
 (b3U 0x2a8c80c6aacc86a86426442130eca8642162e02a786534210ad91150191111218304520920c10e103e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRLRLR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xa06c0ae2c4c8c8628a644862130eca62481602428976541320b28a1608a0321228422608a40c40e103e04a) b3Z)
 (b3U 0x2010b029baa2a3a1b2899219084c3b292098502a0a61d950c4815644512cea82640f4922c0942248442620920c20e103e069) b3Z)
 (b3U 0x1815c14811954d894d8d0850c842a19d508c420fc0330eca6824106c82a1111218302510940c20e103e049) (b3N (b3N b3Z
 (b3U 0x815958491cc559090cc48301510891091842814a0610b08a203e00b) b3Z)
 (b3U 0x1415854d9519951084cc904821e9950480eb45034d0ea6280559a4178a6521403ac850e02a0322222310450610b10d003e06a) b3Z))
 (b3U 0xc8c02a20ea88e6c6ac286464a4130eca86420d61c19a76532401648c0c533a91a00b245065a1d50c841ab18514eca86420d50c1c4344242448610a412212203e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x4d95c9919594a1490c50c8425d5a1084c2d244530cae84621609229685724310aec51601a1121221430620a21221c103e06a) b3Z)
 (b3U 0x2040ac68aa6c84a86428642130aec284074dc21a875641302a4c90e04a05242243104828a0c20e203e04a) b3Z)
 (b3U 0x18d58050114dcd15cd91448c848261d950c84259344f30ac268411f9827a86523410880c0c4bab0a11831e489e25950c8417a184f12ac86420d48a2c0544242428610a413094403e0c9) (b3N (b3N b3Z
 (b3U 0x8d841515d4d1459108cc8430250292112180a824a0620a20e103e00b) b3Z)
 (b3U 0xccaa6c0468ae2828a648624150cae684034f121a685743102a5c50e01a2122211308508940e106403e04a) b3Z)))
 (b3U 0x6250163064776544524153232109867532140559814c33aa190829ac0661d95048c14830530ace62840a0122c09442444425208a0a20e103e089) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x4ace2808ca884a8a264662410f2ca2468161c42a786512430b3911601a1124212310490608b08c403e04a) b3Z)
 (b3U 0x24aa0620ec8a8c48c6a462840f30ca86421479828965713420a3851608a0310a12304520984980c803e04a) b3Z)
 (b3U 0x6530167065443545434123522109867542130905814c3b2a1900c38c065a1d5084c1d044530cea82460d4942c0944241448510940920e103e089) (b3N (b3N b3Z
 (b3U 0x18804158d1d0cc515148c8430150890914180a88488640910e103e00b) b3Z)
 (b3U 0x2248a4046c2a4ac886a2614f2ca24861508a28a67532140a4831621a2122222302520920e092403e04a) b3Z))
 (b3U 0x1c119551d458cd99c8514cc884261d9490c05dea0330cea64820ebaa1a78652430172540cb2c39218839c88659e148d005db1830f2ac84602ad0a1c2120a24424610910c816203e0c9) (b3N (b3N (b3N b3Z
 (b3U 0x101b0a2b32bb2928a192190843b4aa1900daac8a69d9504c82d460550eca628415aa226a87524310af091601a11212212884a0640a20e103e08a) b3Z)
 (b3U 0x240284a084a2648aa28660f52ca46821509829658734120aa031602a4324222308582890a80a803e04a) b3Z)
 (b3U 0x2ca8a08ec44c86e6a68a42642130eca8640336601985673240189910cc3b2a1900bc8606619d50c805c728330cea48602df921a0522222430608a41240e203e0a9) (b3N b3Z
 (b3U 0xc0ac286c4e4ca8842664a2810f2ca6428151422a786512430ad521601a0924224310450608b08c403e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRLRL : E19B.Tree :=
  b3N b3TRLRLL (b3U 0xc02a0ae84c8a6e8a6cec44862642130cea468207ce0298675234013e300c4bb2a19081ef40a25d950c804f6a032ed0a864204d2429867523410111113cc3291a0812660a25d950c8403024522228424610a40a20e103e108) b3TRLRLR

set_option maxRecDepth 100000 in
private def b3TRLRRL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xc20a806c4aa8c4aa46826482112cea624815c9428976531240aa89150191111218308504940c20e103e04a) b3Z)
 (b3U 0x253626250465274154343210c4542242450620a21221c103e009) b3Z)
 (b3U 0x1aba80b0322a232a32091919084c33a9a1083c308aa5d9508c420260352eca4826100a82c1144242244460620a10e103e069) (b3N (b3N b3Z
 (b3U 0x3552616234153414524321009876543210b5f00d0890910a18310510911111e003e02a) b3Z)
 (b3U 0x64015064543645351323422109875632140abe11601a0922228310490890c10e103e02a) b3Z))
 (b3U 0x1419040499515d8e1c88c514d08225d948d041494c352cea48602cba41a9675342014cd10c54b2a1900b2c605e9a550c8059528334cea46820b3061c0942251450604a40920c803e0c9) (b3N (b3N (b3N b3Z
 (b3U 0x188cc18591d950c50d495084261d95084c2b150530aec824615ea228967543120abc91604a0324221428610940c20e103e06a) b3Z)
 (b3U 0xe40c20ac8a4c668268a684420f30ac428074b9817958612403a50a0d1091111210b02520920920e203e04a) b3Z)
 (b3U 0x670546027437453456524313210987654321094b00cc2bb211884a288a619d50c8420128530cea86420a9122a2120a24424608a21280e103e089) (b3N (b3N b3Z
 (b3U 0x4158d5198918508d0d484300d0290912218308504910c80e103e00b) b3Z)
 (b3U 0x206543567572765413324210a786523410b0140e02a1124222310490890c116103e02a) b3Z)))
 (b3U 0x499595c4c0d9159d114c84d08261d950c84135a4312cae42860a2502896573241050e80c3ab4a1908285086295d90c8413228550ace46820a0921c0922228308582888c806403e0c9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x5145346574676264153322109876542130ac111601a1120a28424620920c216103e02a) b3Z)
 (b3U 0x3382a130b0aab9b2992990990a04bb42a190851b8065d960c85028c4452acf08460343221a1121221430620a21221e003e069) b3Z)
 (b3U 0x105606554654175376324342210a5687234108df00cc2b38992036d40a9619d08c42365034b0ec86241190c290912218308488888c816103e089) (b3N (b3N b3Z
 (b3U 0x158418990d50c509148d443015089090c180a88488640a10e103e00b) b3Z)
 (b3U 0x38903121332892a1a1a898621a2121224308520910e092203e00a) b3Z))
 (b3U 0x180540499c94d915c5108d50c4829e194d0841d5c032ceb086420e0421a0924224310510888e086403e049) (b3N (b3N (b3N b3Z
 (b3U 0x15815c48950d8d04d1490c84261d950c842c530530cea86421601429876543120af491602a0322222430608a41240e103e06a) b3Z)
 (b3U 0x3064156454463551242332108975632410a8a41601a2111214290490610910e103e02a) b3Z)
 (b3U 0x1d005959514de0590d50c8c8482619d4d08066688330eca864212ca61987652430198d20cc3ab11a00b6e88625d948d005d918330aec84602d2061c0544242428610a40d114403e0c9) (b3N b3Z
 (b3U 0x2b22a1b38b2bb20a2991910844bb2a1180d8ca8a5e194d0482c550530eac842615f2229786514320a8851604a2120621428610940c216103e08a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRLRRR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xac020ac886ecc8682466a442150eca264095ea219867532104ad0a0e04a2120624302510940920e203e04a) b3Z)
 (b3U 0x32b00a2829a393392192099a9084c3b291a00cfaa061e594c8502821852f0ca82640d48a2c0542248444620920c216103e069) b3Z)
 (b3U 0x131a00b032aa1b322a8a11990844bb29a1083ef20a61d950c4813884552eca648210cb01c1144222290448620a10e103e069) (b3N (b3N b3Z
 (b3U 0x41591514d894490cd9084300d0290914214310504890a40e103e00b) b3Z)
 (b3U 0x20a0a8e46a846c46a828642152eca842075a181a856712403a4c90e01a0524212304510940a40e203e04a) b3Z))
 (b3U 0x74601510754432775614353262098765432106d0e0c54b29a100b5a60669a14d08419628314cea86420d98e296785421306c8615343aa190836230662994490c161144f2d4a4268099062c4344244444604a412412403e109) (b3N (b3N (b3N b3Z
 (b3U 0x3021b2a21abab12a11b18890601a0922218308508908d095003e00a) b3Z)
 (b3U 0x6cc0a4a0e284ca8248a8662412f0ca824614ac22a876543120a5111604a1120628310490608b08a403e04a) b3Z)
 (b3U 0x2066a4e8cca50868aa864c42212ed0a8640318c41a7856432018c110d433aa1900b1c5069a1d4d08058e1834f0ca64802a7861c0544244424610a41221a203e0a9) (b3N b3Z
 (b3U 0x680aca8ce2a86a28a44626412ed0a8642161c419876531240af120e02a0924214310510684a10c403e04a) b3Z)))
 (b3U 0x1459545d8814991d9090d04cc8261d950c84165a4312ace82460b2502895674231058e80c3b2c91a082c5086695d8c50816128550cae86420b0121c2121224308582888c806403e0c9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0xa08c0ac2868c8c628a646442130cea6428162a428976543120b40c1604a0322228422610a40a20e103e04a) b3Z)
 (b3U 0x6a0c4a8e2cc4a624a88662412f0ca426814ac819876514230a5140e10a1110a12302490610b08b003e04a) b3Z)
 (b3U 0x60642546735462735534213210896753421092280d32bc0a1183a088a259d5084c24428512eac84260a9122c2120a24424610910c80e103e089) (b3N (b3N b3Z
 (b3U 0xc191545918c55088d04c830850491108984282482684a80c403e00b) b3Z)
 (b3U 0xc8c02808c2a2ca62a484a664112d4a462095e1418a96512304a7c90e22a0924224308502940c106403e04a) b3Z))
 (b3U 0x190195591561c4cd9050c8c8482619d50c841ec88330eca86420f5a62a867542130799215433aa1900bc490661d590c481d244530aec82640b2062c0944241428610a40d094403e0c9) (b3N (b3N (b3N b3Z
 (b3U 0x23111b12b9a98aaa09218602a09221882844c2688a40d003e00a) b3Z)
 (b3U 0xa0c8aaac2a6c8628646442814f2ca486215628287a5634120aa451604a1120621310450610b08d003e04a) b3Z)
 (b3U 0x208c4e8ca6af04a8ca864642212ed0a8640338441a78562340195110d433a92180bca5069a1d48d005cb18350eca64802e7861c0542242430620a21221a203e0a9) (b3N b3Z
 (b3U 0x105056426646322354143210a867524130abd11601a0521218304510940a40e103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRLRR : E19B.Tree :=
  b3N b3TRLRRL (b3U 0x3392aa823b1838a2a3129a09918904c33aa1900a3b28a1e59490c411c9050f2ca486028dc819687523410236114c3b2a1908234689e2994c904112304f14ca6480287981986a523410460a14c3b29a1080a448a9a1d490c405f14581284450620a21308c403e148) b3TRLRRR

set_option maxRecDepth 100000 in
private def b3TRLR : E19B.Tree :=
  b3N b3TRLRL (b3U 0x50160640756425243546334213210a87564231033f01543ab2118099d8066195d0c840cd84550cea4682066242a8756423102c0c1543b2a118808e50a61d58c90403124544242448608a21180e103e0e8) b3TRLRR

set_option maxRecDepth 100000 in
private def b3TRL : E19B.Tree :=
  b3N b3TRLL (b3U 0x65013710752076437525424433210789a54230120f813c4d2a1180905c06615d88d04081c0530aec468024060189756432102068144bab21900901405e15a508c407f84534cea846203f3029a675423011f580d3b4aa1908080909ea5948d0404030524222288460520920e103e168) b3TRLR

set_option maxRecDepth 100000 in
private def b3TRRLLL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x28ea0c6a88cca6a86426442130eca8624164c828a67532410b1091601a0912218310508908c40e103e04a) b3Z)
 (b3U 0x2068e8aec66ccaec8a8642442130cea4680339d01a68753420181540d2b3c11a00b42886259d50c805ff28312cae68402cf921c0521228428610910c80e203e0a9) b3Z)
 (b3U 0xb018a9120118a91aaa0a1832d43a1900ae92066961cd080574602f0b5264802f9061c45412242844a0708940b003e069) (b3N (b3N b3Z
 (b3U 0x5031656425746221435432108976521430b5180e08a21212212824a0620a20e103e02a) b3Z)
 (b3U 0x5516065456536414233242109865713240abf00d1090512212308520910910e103e02a) b3Z))
 (b3U 0x50625647507145465241323132078965431205ea4143cb2a11882eb20629d948d0417c302f14ac26480b88a2c0944214308520984a10c403e089) (b3N (b3N (b3N b3Z
 (b3U 0xacaa0268cc46a82c6884642150eca4280764181a967542103a64a0e01a0521228304520920940e203e04a) b3Z)
 (b3U 0x220ea8ac8ec46a4a68c862412f0ca462814c4829768532410a3861601a0914214302488620b08b003e04a) b3Z)
 (b3U 0x9959c5c0d9150c915504cc848225d9490c061b88330eca86420ec1a1897654231092cc0c4bab1a100bfa48625d9490c057518312eac48602a28a1c0940a44430610a413114403e0c9) (b3N (b3N b3Z
 (b3U 0x54149510d890550c84c300d1090512212308520988d094403e00b) b3Z)
 (b3U 0x1162502746376845233451209865743210afb0151090912210b04510940e092203e02a) b3Z)))
 (b3U 0x3029810b02b233aa1b39a2091a90844bb2a118822910a61d94d0840b184552eca486208a242a8765432102c5114d3b2a190825060a69d950c8403b24581284490620a20a20e103e0c8) (b3N (b3N (b3N (b3N b3Z
 (b3U 0xa0b300911bb299aa129920850192112212302510940c20e103e00a) b3Z)
 (b3U 0xc08595d18d4d9cd955048d0842259d508c42855452f0ca6824140a82a7865432109d540cc3b2a18903cc88a5e19450c82821850f2ca64820a40a2c0940a44450620920c216103e0c9) b3Z)
 (b3U 0xa8ce40aec26cc8a862684a642130eca86402ac421a86754320189580cb43aa1900a968865e194d08055c3032ed0a86402ae141c0940a48448510940920e203e0a9) (b3N (b3N b3Z
 (b3U 0x140c8185891505094d18c8430450190511218290484620920e103e00b) b3Z)
 (b3U 0x102054635547365324143210a856723140add11601a0524212304510940a40e103e02a) b3Z))
 (b3U 0x2b00981a2b91aa12b10a1aa108543b2a1180b38c0625d94c8501a930530ace284609c122c05422424505208a0a20e103e069) (b3N (b3N (b3N b3Z
 (b3U 0x1ab23829aa331a322909910850191111218302520920c20e103e00a) b3Z)
 (b3U 0xc20c26aa28e8ac6a8644862410f2ca48261514829765842310a7c51601a0914214302460620b08c403e04a) b3Z)
 (b3U 0xa02c6ca2a4c0ce88e448268a64152eca8462130301a96854321097d20cd3ab11a00b32485a25d48d041bc18352cea86420c8861c11442514445088c0c414203e0a9) (b3N b3Z
 (b3U 0xa0c6a8ec26c6ac2864a8442130eca482075f421a876543102a7850e04a1120a283104828a0c216203e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRRLLR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x4155754634376264153322108976523401b2d514bc3290a18594a0a61d58d0482c14450f2ca42861568c28795623410a8851601a0522222430610940c216103e0aa) b3Z)
 (b3U 0x1c598d5418951950c908c508c429e194d08427fc0350eca6284100a22a0521228304520920c40e103e049) b3Z)
 (b3U 0xc06a0e208eca8a4ca6284a4662150cea8462105e01987653421082a40d42bb19200c0c885e9a1508c417728334cea86420b5921a1111218302510940c20e203e0a9) (b3N (b3N b3Z
 (b3U 0x4884104959c9054d14c30451098308990a82488610a40b003e00b) b3Z)
 (b3U 0x1436041417565354321235206798542301acc60e04a1120a10b22510940c814403e02a) b3Z))
 (b3U 0x29b3ab03a838a2a322a091909183c4b2a189035320a1e59508c41a890334eca64802c9981c0944224308520984910c403e069) (b3N (b3N (b3N b3Z
 (b3U 0x40c995d19599514490d0c842615d908c42d244530cea24861649429857612430a7091601a2120a24424608a21280e103e06a) b3Z)
 (b3U 0x6612036556625412434352109875612430a7300d1091110a12304520920910e103e02a) b3Z)
 (b3U 0xc84a0c888c2e8aa4c2a64662412f0ca642811ac82789654321087a40cc33a891a02f110aa5d94d0842575032f4ca28640b88a2c2141214302488640b08c803e0a9) (b3N (b3N b3Z
 (b3U 0x14191c9c9954d4d89050c84300d1090912211308520909120e103e00b) b3Z)
 (b3U 0x4c8a84c6c90e2a286a6a424130ace846215f421a865724310af910e02a2121224308520910e092203e04a) b3Z)))
 (b3U 0x4c02aa80a86e6cc8482a66442130cea68420abaa2a7865142305594153c3292180aa8a06559e050c81504452f0ac682409c0a2c2122221424610910c816103e0a9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x802c0caac888ca8a46246642130eac84621676018976543210b3a80c828890a1812884a0610980e103e04a) b3Z)
 (b3U 0x9928b1203b232ab22190990453ab11a0852590661d9484d0291c02d0f2a4628147441a789532410a3920d089050c182290450684a10c403e08a) b3Z)
 (b3U 0x32830a22b39b29a39a289190903d432891a047e60a25d5908c423d302f30ca682411a8c2c0944244422610a413094403e069) (b3N (b3N b3Z
 (b3U 0x1941580551550508c90cc483015108890a1842814a0610b08a203e00b) b3Z)
 (b3U 0x4ac0a408c62aca626a8846240f314a628415a941689a521430ae460e21a0521228304520920c406203e04a) b3Z))
 (b3U 0x516167264507644524235313209786534120772414c33aa19083b7106a19d4d0841bd48350cea62840d2a22c0942218310510684a10c403e089) (b3N (b3N (b3N b3Z
 (b3U 0x1021ab3a3229323229899108602a1121218304510940c10e103e00a) b3Z)
 (b3U 0x1c41c59995048d90950d14c4825e1590c806aa5034ecb06840353a219867513402a7c60e02a03122123044a0640b10a803e06a) b3Z)
 (b3U 0x5441195a1d0d1d14d14c8c848225d948d005ec88330eca86420f59a18a765243019a0c0c4bab121883c448625d9490c05da18312eac46802df0a1c0944241428610a413114403e0c9) (b3N b3Z
 (b3U 0x24026480c4c2c4a6a2886130eca8642150982a658743210a8431602a43222223045828a0a80b003e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRRLL : E19B.Tree :=
  b3N b3TRRLLL (b3U 0xca2ea20e8a08c90e6ca6e8646244130eca8642077d4297856432013baa0c4bb291a081db40a25d948d004eca0330eca4682074c4298765234013a220d3c2b219009ce58aa1d9490c40e428550eca4860271141a875624310174914bc32a11880e630a61d948d040510c581248428610a852818403e188) b3TRRLLR

set_option maxRecDepth 100000 in
private def b3TRRLRL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x958501954d98c84d50d088425e1590c40abf442d30ea82605559417985612304a7890d1090311214302520920c20e203e06a) b3Z)
 (b3U 0xc40a4c6ea48cf302a62a86864212f0ca8642135c21a7685342109ad10cc3b29a1083a448a5a1d48d041d21452ed0a84620e9062c0542242450620a21221c103e0a9) b3Z)
 (b3U 0xac0a20ae864ca8c6442866842130eac86402c3c21a8765243017f180d33c2a1180bfc9065e1950c805f430330cae86402b5121c05442424485208a0a20e203e0a9) (b3N (b3N b3Z
 (b3U 0x31b1a1a1109b2a10a98aa10050291111218301520921121e003e00a) b3Z)
 (b3U 0x2a8c80aca6cc8668a426442130eca8642158e02a786542310ab91150192112212304510940c10e103e04a) b3Z))
 (b3U 0x1a38b2a3029b9aa31a8a11910853c3289a1031aa0a9e1948d005895032d0ea42860bd0c2c2121224422610910c816103e069) (b3N (b3N (b3N b3Z
 (b3U 0x4caa802cec6a6426a88644212f0ca84621560c29785642310a6451602a1121218304502920c816103e04a) b3Z)
 (b3U 0xcac0e2a048c4a8664288462a12f4ca468214ca8278a6512340a5c51601a0922221308460640b08c403e04a) b3Z)
 (b3U 0x1323aaa380aa31bb109a2991085343a9a100c9aa065a1d4850c2351852f0ac42680a00a2c0521224430610910c816103e069) (b3N (b3N b3Z
 (b3U 0x140d91589951950c84d084300d0291114212308504910c80e103e00b) b3Z)
 (b3U 0xc4028ac486c8e8a86a26a424130cae4682160e019865723410afd10d1091110a12304520920e092203e04a) b3Z)))
 (b3U 0x26caace24048ec8a64a88266412f0ac486209ed4189675312404f28144b3aa11882774061d6590c8413a88312cea684029c941c2122212308542910c806203e0a9) (b3N (b3N (b3N (b3N b3Z
 (b3U 0xc20e0a8aec68e6aa6484622414caf068241582229578612430aa461601a0524214308508940d086403e04a) b3Z)
 (b3U 0x3382a130b1abb1b2892891990a04bb42a190851380661d590c482884452acf06480343a21a2122221424610a41221e003e069) b3Z)
 (b3U 0x18c11c0d19c90994d5855094c84261d950c84231c0330ace4268117222a0524224424608a21280e103e049) (b3N (b3N b3Z
 (b3U 0x40d591515cd48d0508c84300c828890a181284460640a40e103e00b) b3Z)
 (b3U 0x300a9a80a2b09a32190a91218610a1108990a84490640a20c103e00a) b3Z))
 (b3U 0xa08aca8ea6ac902c62684462412acf046820e2c2198765142307498152c3b099203a088a9a1d490c05ce4432d0ae82640d28a2c2142242442510910e093003e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x3098238b33a93b2a1912a18850290912218301510941120e103e00a) b3Z)
 (b3U 0x340160564565545142322310a865712430a8d11601a21112142884a0608920e103e02a) b3Z)
 (b3U 0x19418550119cd154dd04c8c884261d9490c065aa0330cea468212c2a1a68753420199140d2b3c11a00c5488659e148d0061e1832f0ca46802ef8a1c0521228428610910c816203e0c9) (b3N b3Z
 (b3U 0x12928290a2a0a29a1909860890511218310508988d094803e00a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRRLRR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2a1301a2922a3b32a19099084c3b289a1059290a61d5850c82cc44512eca26481589428975614230b1491601a2120a24424608a40c40e103e08a) b3Z)
 (b3U 0xac660c84a2ac68248a842610f2ca4860342c81c0942228310510984d10c403e029) b3Z)
 (b3U 0xa2cce6ac0e848e68a86442a62150cea486210be01978653214085a414bc32a190842b205ea2550c481b21852f0ca28640988a2a2112212302510940c216103e0a9) (b3N (b3N b3Z
 (b3U 0x8548950d84d49510c4300d0890509191290490610a80e103e00b) b3Z)
 (b3U 0x1362706532465445321452108976543120ad4a150190912211304510940c80e103e02a) b3Z))
 (b3U 0x300b811a3112ab0929a228984b3c29a10836890a25d94d0841352450f2ca86420b28a2c4341248448620a20e086403e069) (b3N (b3N (b3N b3Z
 (b3U 0x60415045374535654132322108976524301b4d514bc3290a185a0a0a61d590c482b04450d2ea42681568c28795632410ae051601a0522222430620920c216103e0aa) b3Z)
 (b3U 0x5056163224546741323254109876542310a6241601a2112212290484610940e103e02a) b3Z)
 (b3U 0x931228b03118a2b2920a198543ab21180afc4865e19508c057e18330eca864029e861c0944251448684a411418403e069) (b3N b3Z
 (b3U 0x604754671547251543233120a875643120a7911604a1120618310490610b08c203e02a) b3Z)))
 (b3U 0x1585c40c94091d910d508d944c82619d4d08415d88350cea86420aea41c0942248310510684a206203e049) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x67054065366453445321322109876512340b4300d1090910a14304510940c10e103e02a) b3Z)
 (b3U 0x2503167614625365342431208795614320a5641601a2111214304484620b08b003e02a) b3Z)
 (b3U 0xd9d19404c11895150d4850c5881e61950c481f7884f34ac6842123181c0942248310510984a20a203e049) (b3N (b3N b3Z
 (b3U 0x849094d19054c9144c300d02911091842a24a0640b08c403e00b) b3Z)
 (b3U 0x116304762256355234432510a687514230ae461601a0924224310488888c416103e02a) b3Z))
 (b3U 0x65501670634455443541233221098675321407a5814c33aa1900bcec065da14c8501e648530ace64820f0922c09442414485208a0a20e103e089) (b3N (b3N (b3N b3Z
 (b3U 0x31a0128aa1a90a1a8a190604a1120a28310542920c216203e00a) b3Z)
 (b3U 0x3561706465435441522332109876534120ab180e04a2120a14290484620a20e103e02a) b3Z)
 (b3U 0x18c05494d950d5a1c51c9150c84261d950c8426fc032ecb08642135221a0922228422610a41221c103e049) (b3N b3Z
 (b3U 0x1840dc0991559195490c508c429e15848d02ae44512eca862415c9428976543120a909150190511214304510940c80e103e06a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRRLR : E19B.Tree :=
  b3N b3TRRLRL (b3U 0x2b9a82329b3c0a2a32398a11910844ab399200a1128a25d58c9040f590512eac648027948198657342101f21154abb11a00a10b0aa5d948d040f550552eca4680279281a8675432101f1214c3b2a11880e230aa1d5890c4071145812844506208a0c216103e148) b3TRRLRR

set_option maxRecDepth 100000 in
private def b3TRRL : E19B.Tree :=
  b3N b3TRRLL (b3U 0x15409819c511d8d5d589510c844c82a1d94d0840c360550eca6840261301a8675324102812153c329a1008e068aa1d94c9040c130550eca648026018198756423102209153c32a190808430a9e1590c8402e145812884888c2a411414403e128) b3TRRLR

set_option maxRecDepth 100000 in
private def b3TRRRLL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2a8e806ac48aecca682644214ead0268415fa228976543120a8cc150191110a12304520920980e103e04a) b3Z)
 (b3U 0x20a08ace684a6cc4884a62642130cea6480317c41a8657234018bd10cc3b2992084e2606a19d50c805e828330cae68402f4121c0544244424610a41220e203e0a9) b3Z)
 (b3U 0xac4ca2e0caaca88c628686442150eca48620fde0198657432105fe10d433a91a00bf49066a19490c41f830334eac68420b7121a21212243025208a0a20e203e0a9) (b3N (b3N b3Z
 (b3U 0x1a9b11a90b20a9a8920a190051090312212302510911181e003e00a) b3Z)
 (b3U 0x228aca88acea70a846c6424130cae82461584229785613240a9c51601a0924224310508908e092803e04a) b3Z))
 (b3U 0xaa6e2ce6a0a6c8ca84862842412ceb068420c3e019768542130615214b3ac1209830488a5d960d08057f442ed0b246820b20a2a0521228428620a20e086403e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x5310362574665441325624109a75634210b2091601a1124221310510890c20e103e02a) b3Z)
 (b3U 0x18130aab22b3b1a90a2198904bc32a1900d34a861e9950480e995034f0ca6280547a2178a5621403a5050e02a0322212310490610b10d003e08a) b3Z)
 (b3U 0xc0e80e208c4ac8aca6264a8462150cea4862126e01987654321089240d42b399200c6c885e9a1490c423328334cea684209f921a2112212302510940c20e203e0a9) (b3N (b3N b3Z
 (b3U 0x19414905144914d0c84c30850890510612304510988d095003e00b) b3Z)
 (b3U 0xac4cae28e48cc626a488642112eac642814c1829867514230a88a1602a0321228428520920920e103e04a) b3Z)))
 (b3U 0x31ab2a2131b0aa09b9a10a1190804c3b2a190825d80a61d950c8052ec032f0ac486209542297856243014aa10d43b29218825490aa1d9490c052a48341244450610a11181e003e0c8) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x2ac40ea8e6c68a68a42486214eb0c864215f942a756823410ad89150191114212310504911140e103e04a) b3Z)
 (b3U 0x2b02b830a9a923391a0921a1908543b29218850260a619d508c428128530eca8642120922c0544242448610a41220e103e069) b3Z)
 (b3U 0x4062565713547247313524321098765243108b680d3c328a118398a0a9961c50c815044512eac86240d0122c2122221424610910c80e103e089) (b3N (b3N b3Z
 (b3U 0x184184cd05515148c9450c8300d089090c1882823425106406203e00b) b3Z)
 (b3U 0xb03100aa928a99209a218604a21286243415108c0c206203e00a) b3Z))
 (b3U 0x2b28939ab81322b3a1218a18904b3ac1a10839b8065da150c481ca4852ecb068402e4221a1121228422620a20e086403e069) (b3N (b3N (b3N b3Z
 (b3U 0x6145546374657354132322109875643120aed11601a1120a22430620920c216103e02a) b3Z)
 (b3U 0x60150641315645332452413209867542103a7e20e02a110c188244308588640a103e02a) b3Z)
 (b3U 0x40d994941905d909150c84c261d9508c0658c0312cea486212c50291114212304520988d094803e049) (b3N b3Z
 (b3U 0x306563574537645412342210a786532410b1540e02a0922228310490890c116103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRRRLR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x62015035655446214354322109876512340b3300d1091111211304520920c10e103e02a) b3Z)
 (b3U 0x546701660362542765213342510a786534210a0f00d3c32a091847488a1e99508c42821852f4ca42860bd0a2a0521228304520920c416103e089) b3Z)
 (b3U 0x33a883aa032139b3ab11aa18a1044b3aa1908425406619d4c9042112c4f2d0a68241069427968534201828a0c4b2b990a039448a19e54850c1781850ed2a46280b2062c0521224430610a852219003e0e9) (b3N (b3N b3Z
 (b3U 0x140411094d94c509950c8430850888908980a82450610a80e103e00b) b3Z)
 (b3U 0x9280b2338a1a929322099904bc32a1900d34589e5a150c842b528512eca68421489227986512430a7c31602a0322212310542920c20d003e08a) b3Z))
 (b3U 0x2bab10329ab00a2b19210989a1054b3a99208360906699d4d08419528312b4c4628098862c1144250c44604a40920c803e069) (b3N (b3N (b3N b3Z
 (b3U 0x2402c04ea4a2a46862886152cea86421541428695742310aa051602a43222223045828a0c807003e04a) b3Z)
 (b3U 0x20102b1aa29b122899231908602a1124222310490890c10e103e00a) b3Z)
 (b3U 0x980540515191c498d51458c88c2a5d94c90425c60352d0a6842111241c1144250c44520890c414203e049) (b3N (b3N b3Z
 (b3U 0x54d4914c51494850d0c840300d1091110a12308520911111e003e00b) b3Z)
 (b3U 0x584d19558a04dd58d108c482a195cc4902c144550eac48261500a2a857624130a4431601a0521228304520920e092803e06a) b3Z)))
 (b3U 0x280b009901222bb21b21932899042b4b91a082b71069a1d448d01445054af2c46820ad241c09422483104506846206203e069) (b3N (b3N (b3N (b3N b3Z
 (b3U 0xc208e80c6ca8aaca4682644214ead0248615b2228967541320b38a150190512212308520910980e103e04a) b3Z)
 (b3U 0x350210645426546152342310a865712430a3d11601a2111214290490608920e103e02a) b3Z)
 (b3U 0x1c195588158d15c98d108c4d0842a1d9490c4243c0330eca86240a9422a2122222302520920920e103e049) (b3N (b3N b3Z
 (b3U 0x104c1590d1d1448d0d48842844848a1089882814888a0c116103e00b) b3Z)
 (b3U 0xc4028ac486c8e8a86a26a424130ace684215de019856734210ad910d1090512212308520910e092203e04a) b3Z))
 (b3U 0x1202b2b21ac389a310a29990904c33a9a1083bd10661d950c841d84c550cea46280e6242a86753421071120cc32b918a03a488a61d94d0481dc18530cea42680a2062c0940a44430610a40d094403e0e9) (b3N (b3N (b3N b3Z
 (b3U 0x608c28a8ca6e4cac284662410f2ca2486161c22a687512430ae511601a1124222310490610b08c203e04a) b3Z)
 (b3U 0x51412735076463526345134207986513240a9c91604a0324214310542920c20c203e02a) b3Z)
 (b3U 0x2e0c6a6ce86ac48aca8642842130cea4680336d01a68753240183940d2b3c12180aa6886259d50c8061528312eac68402c0921c0522228424610910c80e203e0a9) (b3N b3Z
 (b3U 0xc480c2a0ca8ca68e8264a62412f0ca824614c422a785612430b1d11601a1124222310490608b08a403e04a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRRRL : E19B.Tree :=
  b3N b3TRRRLL (b3U 0xac4e0a8a0c26a8ec4c86286644210f2ac648207fc8297856324100ca114bc2b219009aed0aa5d94c90410160552eca6480280301a876532410299214c3b2a118813850a61d5908c40ad245812884485208a0c20e103e108) b3TRRRLR

set_option maxRecDepth 100000 in
private def b3TRRRRL : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0x18055498d91d1954d050c84829da1490c42ca4854ed0a462815a8c2a758623140aa431601a05242223045108c0d094803e06a) b3Z)
 (b3U 0x3288318328abb239a10aa1a191044d32a19084f8585ea61490c067b28334eca48620c91217a965342109f070b4d42a1180cf63061e99508c41921430ed4a86402d5061c4541244450620a112418203e0e9) b3Z)
 (b3U 0x319280b0322a23122a0a91990844bb29218835320a61d590c4816d84552eca8462102301c1144222284460620a10e103e069) (b3N (b3N b3Z
 (b3U 0x184145c90558c9d50d850c8300d08921091882823425086206803e00b) b3Z)
 (b3U 0x5015645373476364123522109876542310ac211601a1121228310490890c116103e02a) b3Z))
 (b3U 0x2bab203292a009ab39118a09a1054b3a9218833c905e9a550c8059d28330d4a26480b3862c0942250c50604a40920c803e069) (b3N (b3N (b3N b3Z
 (b3U 0x504046345635266134523210a867524130b4521601a05212283045208a0a40e103e02a) b3Z)
 (b3U 0x1562053624636445231342109876543120a6f0150192112212304510940910e103e02a) b3Z)
 (b3U 0x20808ace64aca4e8ca4862642130cae4860329421a86754230194d20d43ab2118847c606619d50c8055528350cae48602c6121c0542242450620a21120e203e0a9) (b3N (b3N b3Z
 (b3U 0x41919d5155950c848cc84300c828890a181284460620a80e103e00b) b3Z)
 (b3U 0xaac0a68a6a8e2c24c68462412cb0e462095f441a865734102ac890e04a2122211308502940e106403e04a) b3Z)))
 (b3U 0x3265605447152654641523132078965431205224143cb2a118828b20625d94c508144845152ca64820a5181c0944224308520984a10a403e089) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x6560574253246332541432109876543210b3700d1091110a12308520911110e103e02a) b3Z)
 (b3U 0x181558905d95049950c549084c259d6090c06898434ed0a4860344a41c0541244450610a11181e003e049) b3Z)
 (b3U 0x704166450576354374532132120a9765423108ed80d4c32990a0474a0aa61950c84239503530ca62481190a2c11442424614888c0c414203e089) (b3N (b3N b3Z
 (b3U 0x105501598cd0c4950d48842824888a1089882814888a0c116103e00b) b3Z)
 (b3U 0x406152562533643512423140a786532410ae521601a0920a24308460640b08c403e02a) b3Z))
 (b3U 0x202c4a4c6ae8aed08a846682412ecb086402e6c21a67854230175920d3c329a100baa8866195c8d005432432b0ce84602b18a1c0541248448620a20e106403e0a9) (b3N (b3N (b3N b3Z
 (b3U 0xc0240ac68aa64c8a24868642130cea46821662429857623410abd11601a0522228424610a40a20e103e04a) b3Z)
 (b3U 0xa06a2ca8caa4ecc26848642134cea2840752b01a865731402a9110e02a11106122884a0610980e203e04a) b3Z)
 (b3U 0x3901280b2b12320aa118a198543ab21180b704865e19490c05b818330eca86402d3061c0944251448684a211818403e069) (b3N b3Z
 (b3U 0x6056361552344614534232108a67534210aa8a1602a0311214290490610980e103e02a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRRRRR : E19B.Tree :=
 (b3N (b3N (b3N (b3N (b3N b3Z
 (b3U 0xc0ce2aa8c8ae68a8244662410f2ca2468156c42a786512430aa511601a0924214310490608b08c403e04a) b3Z)
 (b3U 0x180dc958dd58d1d49150c85884261d584c9027244512eac6248139122c2142242442608a20c80e103e049) b3Z)
 (b3U 0x20a4c80caa8c648c686a42642112eca648030d481a87654321062d20d43ab1a1083ce88625d94d08060228312eac864030c121c0940a28428610a40c20e203e0a9) (b3N (b3N b3Z
 (b3U 0x81595858914550c90cc483015108890a1842814a0608b08a403e00b) b3Z)
 (b3U 0x626047501352754145332214087a5634210a9051602a1120622310450610b08d003e02a) b3Z))
 (b3U 0xac8e26e8606ca68ca4826a42412ed0a86420dce019768542130681214b3c2a1900b3090659d60904c1b6444ed12a84620d28c2a0521228428620a20d086403e0a9) (b3N (b3N (b3N b3Z
 (b3U 0x6056361556537414232432108a67532410b38a1602a03122122844a0620980e103e02a) b3Z)
 (b3U 0x61056032264553445321324109a67514320a64a1601a0924224310488888c40e103e02a) b3Z)
 (b3U 0xc0280826ea82ac8e8aa46c4642112cea846032f501975864321095620d4bb292180cbcc069e158d0842555032ead4864030e921c0521214244460640a40e203e0a9) (b3N b3Z
 (b3U 0x5645461733574214563322108976532401b09514bc329a090580a0a61d948c502be4452f0ca86241618c28795632410a6051604a0520628428620920c216103e0aa) b3Z)))
 (b3U 0x60250352751447655214364321098756231405b68144bb29a1082d94065e1948c5016490552cea86402b5b01c1111218284444620a80e103e089) (b3N (b3N (b3N (b3N b3Z
 (b3U 0x208a8cea86cac6a68426442130eac2460968421a876542103b2520e02a21212243045108c0c08e203e04a) b3Z)
 (b3U 0x6061364754253551342432108975623410a5641601a21122122884a0610910e103e02a) b3Z)
 (b3U 0x188159d0194dd50c991054cc8842a19d48c5015648530cae4628120a22c0940a44430610a40a20e103e049) (b3N (b3N b3Z
 (b3U 0x1894121c4998c50d48d1484301510903112143044908c0c116103e00b) b3Z)
 (b3U 0x5056275614662412434331209785614320a8a11604a2120624308460610b08c203e02a) b3Z))
 (b3U 0x300a82893a8a312a1a9a132190844b3aa19083e1406a5d94d0841f060314cae64820f7922c0521214244460620a80e103e069) (b3N (b3N (b3N b3Z
 (b3U 0x3036432154651542251430a698543201b5520e08a2121231304504684a40d003e02a) b3Z)
 (b3U 0x1416520624156234513430a976521340aa051608a4324222310582890c414203e02a) b3Z)
 (b3U 0x60120453567476524645313221098765324109cb014c3b299200ce380661d9508c420d88550eac4862106a22a2122212308520910c10e103e089) (b3N b3Z
 (b3U 0x41955898d1cd154d090c4482a15d8c4902b04452cf0a284615a8c29758614230a8c31601a0524212304510940d094803e06a) b3Z))))

set_option maxRecDepth 100000 in
private def b3TRRRR : E19B.Tree :=
  b3N b3TRRRRL (b3U 0xc46c0280ec8a6ea8e46aa82462412cf0a6842091442967852341012a114c33aa1900a34a8a9e194d0841245054f0ca6840291a81a6875324102bd114c53291a0822c60a5a1d508c403714581284490620920b08c403e108) b3TRRRRR

set_option maxRecDepth 100000 in
private def b3TRRR : E19B.Tree :=
  b3N b3TRRRL (b3U 0xace8604ceca06cc290a862648a2412cf0a8642053c42967854320128a20cbc2b2190806b08a9da150c840a74854ed0a8640251241a8756432100d511543b2a190807250a5e1950c8403918581284490620a20d086403e108) b3TRRRR

set_option maxRecDepth 100000 in
private def b3TRR : E19B.Tree :=
  b3N b3TRRL (b3U 0x180481c55150d05d9d994950cc884261d948d04098c0530eca468024be01896754321025a8144bb291a0092aa8a5e1950c840945052f0ca86402492819876523410241113b4c29a10808230a1e5950c8403e14522222430610940c216103e128) b3TRRR

set_option maxRecDepth 100000 in
private def b3TR : E19B.Tree :=
  b3N b3TRL (b3U 0x60150175257235746864742334120987654321016f114c3b2a19080b588661d950c8406fc0530eca8640237601978653421019a114bc329a1008c708659e14d08406d48530eca864203622298765432011ad10c4bb29a10805848a1e5950c8403c14541248448620a20e086403e168) b3TRR

set_option maxRecDepth 100000 in
private def b3T : E19B.Tree :=
  b3N b3TL (b3U 0xaca4a20ec406e2ce8a8ae284668412cf0a684202e242987654320116ce14c3b2a19080b47065da1508c0459344f12ca684202c182789653420115cc0bcb42a190809c509e5a150c8044c28312eca68420141227698534210158613b4c29a1008aa3061e5950c8403d14588682490890c414406403e188) b3TR

set_option maxRecDepth 100000 in
private def b3pre0 : List E19Cert.Row :=
  [⟨[31],[],[(225,1,11649936536080),(226,1,11649936536065),(228,1,11649936535585),(232,1,11649936524065),(240,1,11649936278305),(353,1,11645910004240),(354,1,11645910004225),(356,1,11645910003745),(360,1,11645909992225),(368,1,11645909746465),(417,1,11645406687760),(418,1,11645406687745),(420,1,11645406687265),(424,1,11645406675745),(432,1,11645406429985),(449,1,11645359501840),(450,1,11645359501825),(452,1,11645359501345),(456,1,11645359489825),(464,1,11645359244065),(480,2,11649936536080),(609,1,11517060985360),(610,1,11517060985345),(612,1,11517060984865),(616,1,11517060973345),(624,1,11517060727585),(673,1,11516557668880),(674,1,11516557668865),(676,1,11516557668385),(680,1,11516557656865),(688,1,11516557411105),(705,1,11516510482960),(706,1,11516510482945),(708,1,11516510482465),(712,1,11516510470945),(720,1,11516510225185),(736,2,11585512026640),(801,1,11504478073360),(802,1,11504478073345),(804,1,11504478072865),(808,1,11504478061345),(816,1,11504477815585),(833,1,11504430887440),(834,1,11504430887425),(836,1,11504430886945),(840,1,11504430875425),(848,1,11504430629665),(864,2,11577458962960),(897,1,11503424254480),(898,1,11503424254465),(900,1,11503424253985),(904,1,11503424242465),(912,1,11503423996705),(928,2,11576703988240),(960,2,11576641073680),(1121,1,8424684532240),(1122,1,8424684532225),(1124,1,8424684531745),(1128,1,8424684520225),(1136,1,8424684274465),(1185,1,8424181215760),(1186,1,8424181215745),(1188,1,8424181215265),(1192,1,8424181203745),(1200,1,8424180957985),(1217,1,8424134029840),(1218,1,8424134029825),(1220,1,8424134029345),(1224,1,8424134017825),(1232,1,8424133772065),(1248,2,9523927724560),(1313,1,8412101620240),(1314,1,8412101620225),(1316,1,8412101619745),(1320,1,8412101608225),(1328,1,8412101362465),(1345,1,8412054434320),(1346,1,8412054434305),(1348,1,8412054433825),(1352,1,8412054422305),(1360,1,8412054176545),(1376,2,9515874660880),(1409,1,8411047801360),(1410,1,8411047801345),(1412,1,8411047800865),(1416,1,8411047789345),(1424,1,8411047543585),(1440,2,9515119686160),(1472,2,9515056771600),(1569,1,8154403582480),(1570,1,8154403582465),(1572,1,8154403581985),(1576,1,8154403570465),(1584,1,8154403324705),(1601,1,8154356396560),(1602,1,8154356396545),(1604,1,8154356396065),(1608,1,8154356384545),(1616,1,8154356138785),(1632,2,9322601132560),(1665,1,8153349763600),(1666,1,8153349763585),(1668,1,8153349763105),(1672,1,8153349751585),(1680,1,8153349505825),(1696,2,9321846157840),(1728,2,9321783243280),(1793,1,8133217104400),(1794,1,8133217104385),(1796,1,8133217103905),(1800,1,8133217092385),(1808,1,8133216846625),(1824,2,9305740030480),(1856,2,9305677115920),(1920,2,9304418824720)]⟩,
   ⟨[31,225],[],[(290,3,11649936536080),(292,3,11649936535840),(296,3,11649936528160),(304,3,11649936343840),(322,3,11649920807440),(324,3,11649920807200),(328,3,11649920799520),(336,3,11649920615200),(386,3,11649417490960),(388,3,11649417490720),(392,3,11649417483040),(400,3,11649417298720),(546,3,11585512026640),(548,3,11585512026400),(552,3,11585512018720),(560,3,11585511834400),(578,3,11585496298000),(580,3,11585496297760),(584,3,11585496290080),(592,3,11585496105760),(642,3,11584992981520),(644,3,11584992981280),(648,3,11584992973600),(656,3,11584992789280),(769,4,11649936536080),(770,5,11649936536080),(772,5,11649936535840),(776,5,11649936528160),(784,5,11649936343840),(1058,3,9523927724560),(1060,3,9523927724320),(1064,3,9523927716640),(1072,3,9523927532320),(1090,3,9523911995920),(1092,3,9523911995680),(1096,3,9523911988000),(1104,3,9523911803680),(1154,3,9523408679440),(1156,3,9523408679200),(1160,3,9523408671520),(1168,3,9523408487200),(1281,4,10619144385040),(1282,5,10619144385040),(1284,5,10619144384800),(1288,5,10619144377120),(1296,5,10619144192800),(1537,4,10490295366160),(1538,5,10490295366160),(1540,5,10490295365920),(1544,5,10490295358240),(1552,5,10490295173920)]⟩,
   ⟨[31,480],[],[(545,6,11649936536080),(546,6,11649936536065),(548,6,11649936535585),(552,6,11649936524065),(560,6,11649936278305),(577,6,11649920807440),(578,6,11649920807425),(580,6,11649920806945),(584,6,11649920795425),(592,6,11649920549665),(641,6,11649417490960),(642,6,11649417490945),(644,6,11649417490465),(648,6,11649417478945),(656,6,11649417233185),(769,6,11637337895440),(770,6,11637337895425),(772,6,11637337894945),(776,6,11637337883425),(784,6,11637337637665),(1057,6,10619144385040),(1058,6,10619144385025),(1060,6,10619144384545),(1064,6,10619144373025),(1072,6,10619144127265),(1089,6,10619128656400),(1090,6,10619128656385),(1092,6,10619128655905),(1096,6,10619128644385),(1104,6,10619128398625),(1153,6,10618625339920),(1154,6,10618625339905),(1156,6,10618625339425),(1160,6,10618625327905),(1168,6,10618625082145),(1281,6,10606545744400),(1282,6,10606545744385),(1284,6,10606545743905),(1288,6,10606545732385),(1296,6,10606545486625),(1537,7,11649936536080),(1538,7,11649936536065),(1540,7,11649936535585),(1544,7,11649936524065),(1552,7,11649936278305)]⟩,
   ⟨[31,225,290],[],[(578,8,11649936536080),(642,8,11649684877840),(1090,8,10619144385040),(1154,8,10618892726800),(1538,9,11649936536080)]⟩,
   ⟨[31,225,769],[],[]⟩,
   ⟨[31,225,770],[],[(1058,10,11649936536080),(1090,10,11649920807440),(1154,10,11649417490960)]⟩,
   ⟨[31,480,545],[],[(1089,11,11649936536080),(1153,11,11649684877840),(1281,11,11641631814160)]⟩,
   ⟨[31,480,1537],[],[]⟩,
   ⟨[31,225,290,578],[],[(324,12,11649936536080),(328,12,11649936532240),(336,12,11649936409360),(388,13,11649936536080),(392,13,11649936532240),(400,13,11649936409360),(548,14,11649936536080),(552,14,11649936532240),(560,14,11649936409360),(644,15,11649936536080),(648,15,11649936532240),(656,15,11649936409360),(769,16,11649936536080),(772,17,11649936536080),(776,17,11649936532240),(784,17,11649936409360),(1060,18,11649936536080),(1064,18,11649936532240),(1072,18,11649936409360),(1092,19,11649936536080),(1096,19,11649936532240),(1104,19,11649936409360),(1156,20,11649936536080),(1160,20,11649936532240),(1168,20,11649936409360),(1281,21,11649936536080),(1284,22,11649936536080),(1288,22,11649936532240),(1296,22,11649936409360),(1537,23,11649936536080),(1540,24,11649936536080),(1544,24,11649936532240),(1552,24,11649936409360)]⟩,
   ⟨[31,225,290,1538],[],[(324,25,11649936536080),(328,25,11649936532240),(336,25,11649936409360),(388,25,11649684877840),(392,25,11649684874000),(400,25,11649684751120),(548,26,11649936536080),(552,26,11649936532240),(560,26,11649936409360),(580,27,11649936536080),(584,27,11649936532240),(592,27,11649936409360),(644,27,11649684877840),(648,27,11649684874000),(656,27,11649684751120),(769,28,11649936536080),(772,29,11649936536080),(776,29,11649936532240),(784,29,11649936409360),(1060,26,10619144385040),(1064,26,10619144381200),(1072,26,10619144258320),(1092,27,10619144385040),(1096,27,10619144381200),(1104,27,10619144258320),(1156,27,10618892726800),(1160,27,10618892722960),(1168,27,10618892600080),(1281,28,10619144385040),(1284,29,10619144385040),(1288,29,10619144381200),(1296,29,10619144258320)]⟩,
   ⟨[31,225,770,1058],[],[(292,30,11649936536080),(296,30,11649936532240),(304,30,11649936409360),(324,31,11649936536080),(328,31,11649936532240),(336,31,11649936409360),(388,31,11649684877840),(392,31,11649684874000),(400,31,11649684751120),(548,30,11585512026640),(552,30,11585512022800),(560,30,11585511899920),(580,31,11585512026640),(584,31,11585512022800),(592,31,11585511899920),(644,31,11585260368400),(648,31,11585260364560),(656,31,11585260241680),(1092,32,11649936536080),(1096,32,11649936532240),(1104,32,11649936409360),(1156,32,11649684877840),(1160,32,11649684874000),(1168,32,11649684751120),(1281,33,11649936536080),(1284,34,11649936536080),(1288,34,11649936532240),(1296,34,11649936409360),(1537,33,11585512026640),(1540,34,11585512026640),(1544,34,11585512022800),(1552,34,11585511899920)]⟩,
   ⟨[31,480,545,1089],[],[(578,35,11649936536080),(580,35,11649936535840),(584,35,11649936528160),(592,35,11649936343840),(642,36,11649936536080),(644,36,11649936535840),(648,36,11649936528160),(656,36,11649936343840),(770,36,11645910004240),(772,36,11645910004000),(776,36,11645909996320),(784,36,11645909812000),(1058,37,11649936536080),(1060,37,11649936535840),(1064,37,11649936528160),(1072,37,11649936343840),(1154,38,11649936536080),(1156,38,11649936535840),(1160,38,11649936528160),(1168,38,11649936343840),(1282,38,11645910004240),(1284,38,11645910004000),(1288,38,11645909996320),(1296,38,11645909812000),(1538,39,11649936536080),(1540,39,11649936535840),(1544,39,11649936528160),(1552,39,11649936343840)]⟩,
   ⟨[31,225,290,578,324],[],[(548,40,11649936536080),(644,41,11649936536080),(1060,42,11649936536080),(1156,43,11649936536080),(1540,44,11649936536080)]⟩,
   ⟨[31,225,290,578,388],[],[(548,45,11649936536080),(1060,46,11649936536080),(1092,47,11649936536080),(1540,48,11649936536080)]⟩,
   ⟨[31,225,290,578,548],[],[(324,49,11649936536080),(388,50,11649936536080),(1092,51,11649936536080),(1156,52,11649936536080),(1284,53,11649936536080)]⟩,
   ⟨[31,225,290,578,644],[],[(324,54,11649936536080),(1060,55,11649936536080),(1092,56,11649936536080),(1284,57,11649936536080)]⟩,
   ⟨[31,225,290,578,769],[],[]⟩,
   ⟨[31,225,290,578,772],[],[(1060,58,11649936536080),(1092,59,11649936536080),(1156,60,11649936536080)]⟩,
   ⟨[31,225,290,578,1060],[],[(324,61,11649936536080),(388,62,11649936536080),(644,63,11649936536080),(772,64,11649936536080)]⟩,
   ⟨[31,225,290,578,1092],[],[(388,65,11649936536080),(548,66,11649936536080),(644,67,11649936536080),(772,68,11649936536080)]⟩,
   ⟨[31,225,290,578,1156],[],[(324,69,11649936536080),(548,70,11649936536080),(772,71,11649936536080)]⟩,
   ⟨[31,225,290,578,1281],[],[]⟩,
   ⟨[31,225,290,578,1284],[],[(548,72,11649936536080),(644,73,11649936536080)]⟩,
   ⟨[31,225,290,578,1537],[],[]⟩,
   ⟨[31,225,290,578,1540],[],[(324,74,11649936536080),(388,75,11649936536080)]⟩,
   ⟨[31,225,290,1538,324],[],[(548,76,11649936536080),(644,77,11649936536080),(1060,76,10619144385040),(1156,77,10619144385040)]⟩,
   ⟨[31,225,290,1538,548],[],[(324,78,11649936536080),(388,78,11649684877840),(1092,79,11649936536080),(1156,79,11649684877840),(1284,80,11649936536080)]⟩,
   ⟨[31,225,290,1538,580],[],[(388,81,11649936536080),(1060,82,11649936536080),(1156,83,11649936536080),(1284,84,11649936536080)]⟩,
   ⟨[31,225,290,1538,769],[],[]⟩,
   ⟨[31,225,290,1538,772],[],[(1060,85,11649936536080),(1092,86,11649936536080),(1156,86,11649684877840)]⟩,
   ⟨[31,225,770,1058,292],[],[(580,87,11649936536080),(644,87,11649684877840),(1092,88,11649936536080),(1156,88,11649684877840),(1540,89,11649936536080)]⟩,
   ⟨[31,225,770,1058,324],[],[(548,90,11649936536080),(644,91,11649936536080),(1156,92,11649936536080),(1540,93,11649936536080)]⟩,
   ⟨[31,225,770,1058,1092],[],[(292,94,11649936536080),(388,95,11649936536080),(548,94,11585512026640),(644,95,11585512026640)]⟩,
   ⟨[31,225,770,1058,1281],[],[]⟩,
   ⟨[31,225,770,1058,1284],[],[(548,96,11649936536080),(580,97,11649936536080),(644,97,11649684877840)]⟩,
   ⟨[31,480,545,1089,578],[],[(1058,98,11649936536080),(1154,99,11649936536080),(1282,99,11645910004240)]⟩,
   ⟨[31,480,545,1089,642],[],[(1058,100,11649936536080),(1282,101,11649936536080)]⟩,
   ⟨[31,480,545,1089,1058],[],[(578,102,11649936536080),(642,103,11649936536080),(770,103,11645910004240)]⟩,
   ⟨[31,480,545,1089,1154],[],[(578,104,11649936536080),(770,105,11649936536080)]⟩,
   ⟨[31,480,545,1089,1538],[],[]⟩]

set_option maxRecDepth 100000 in
private def b3pre1 : List E19Cert.Row :=
  [⟨[31,225,290,578,324,548],[],[(392,106,11649936536080),(400,106,11649936474640),(648,107,11649936536080),(656,107,11649936474640),(769,108,11649936536080),(776,109,11649936536080),(784,109,11649936474640),(1064,110,11649936536080),(1072,110,11649936474640),(1096,111,11649936536080),(1104,111,11649936474640),(1160,112,11649936536080),(1168,112,11649936474640),(1281,113,11649936536080),(1288,114,11649936536080),(1296,114,11649936474640),(1537,115,11649936536080),(1544,116,11649936536080),(1552,116,11649936474640)]⟩,
   ⟨[31,225,290,578,324,644],[],[(392,117,11649936536080),(400,117,11649936474640),(552,118,11649936536080),(560,118,11649936474640),(769,119,11649936536080),(776,120,11649936536080),(784,120,11649936474640),(1064,121,11649936536080),(1072,121,11649936474640),(1096,122,11649936536080),(1104,122,11649936474640),(1160,123,11649936536080),(1168,123,11649936474640),(1281,124,11649936536080),(1288,125,11649936536080),(1296,125,11649936474640),(1537,126,11649936536080),(1544,127,11649936536080),(1552,127,11649936474640)]⟩,
   ⟨[31,225,290,578,324,1060],[],[(392,128,11649936536080),(400,128,11649936474640),(552,129,11649936536080),(560,129,11649936474640),(648,130,11649936536080),(656,130,11649936474640),(769,131,11649936536080),(776,132,11649936536080),(784,132,11649936474640),(1096,133,11649936536080),(1104,133,11649936474640),(1160,134,11649936536080),(1168,134,11649936474640),(1281,135,11649936536080),(1288,136,11649936536080),(1296,136,11649936474640),(1537,137,11649936536080),(1544,138,11649936536080),(1552,138,11649936474640)]⟩,
   ⟨[31,225,290,578,324,1156],[],[(392,139,11649936536080),(400,139,11649936474640),(552,140,11649936536080),(560,140,11649936474640),(648,141,11649936536080),(656,141,11649936474640),(769,142,11649936536080),(776,143,11649936536080),(784,143,11649936474640),(1064,144,11649936536080),(1072,144,11649936474640),(1096,145,11649936536080),(1104,145,11649936474640),(1281,146,11649936536080),(1288,147,11649936536080),(1296,147,11649936474640),(1537,148,11649936536080),(1544,149,11649936536080),(1552,149,11649936474640)]⟩,
   ⟨[31,225,290,578,324,1540],[],[(392,150,11649936536080),(400,150,11649936474640),(552,151,11649936536080),(560,151,11649936474640),(648,152,11649936536080),(656,152,11649936474640),(769,153,11649936536080),(776,154,11649936536080),(784,154,11649936474640),(1064,155,11649936536080),(1072,155,11649936474640),(1096,156,11649936536080),(1104,156,11649936474640),(1160,157,11649936536080),(1168,157,11649936474640),(1281,158,11649936536080),(1288,159,11649936536080),(1296,159,11649936474640)]⟩,
   ⟨[31,225,290,578,388,548],[],[(328,160,11649936536080),(336,160,11649936474640),(648,161,11649936536080),(656,161,11649936474640),(769,162,11649936536080),(776,163,11649936536080),(784,163,11649936474640),(1064,164,11649936536080),(1072,164,11649936474640),(1096,165,11649936536080),(1104,165,11649936474640),(1160,166,11649936536080),(1168,166,11649936474640),(1281,167,11649936536080),(1288,168,11649936536080),(1296,168,11649936474640),(1537,169,11649936536080),(1544,170,11649936536080),(1552,170,11649936474640)]⟩,
   ⟨[31,225,290,578,388,1060],[],[(328,171,11649936536080),(336,171,11649936474640),(552,172,11649936536080),(560,172,11649936474640),(648,173,11649936536080),(656,173,11649936474640),(769,174,11649936536080),(776,175,11649936536080),(784,175,11649936474640),(1096,176,11649936536080),(1104,176,11649936474640),(1160,177,11649936536080),(1168,177,11649936474640),(1281,178,11649936536080),(1288,179,11649936536080),(1296,179,11649936474640),(1537,180,11649936536080),(1544,181,11649936536080),(1552,181,11649936474640)]⟩,
   ⟨[31,225,290,578,388,1092],[],[(328,182,11649936536080),(336,182,11649936474640),(552,183,11649936536080),(560,183,11649936474640),(648,184,11649936536080),(656,184,11649936474640),(769,185,11649936536080),(776,186,11649936536080),(784,186,11649936474640),(1064,187,11649936536080),(1072,187,11649936474640),(1160,188,11649936536080),(1168,188,11649936474640),(1281,189,11649936536080),(1288,190,11649936536080),(1296,190,11649936474640),(1537,191,11649936536080),(1544,192,11649936536080),(1552,192,11649936474640)]⟩,
   ⟨[31,225,290,578,388,1540],[],[(328,193,11649936536080),(336,193,11649936474640),(552,194,11649936536080),(560,194,11649936474640),(648,195,11649936536080),(656,195,11649936474640),(769,196,11649936536080),(776,197,11649936536080),(784,197,11649936474640),(1064,198,11649936536080),(1072,198,11649936474640),(1096,199,11649936536080),(1104,199,11649936474640),(1160,200,11649936536080),(1168,200,11649936474640),(1281,201,11649936536080),(1288,202,11649936536080),(1296,202,11649936474640)]⟩,
   ⟨[31,225,290,578,548,324],[],[(392,203,11649936536080),(400,203,11649936474640),(648,204,11649936536080),(656,204,11649936474640),(769,205,11649936536080),(776,206,11649936536080),(784,206,11649936474640),(1064,207,11649936536080),(1072,207,11649936474640),(1096,208,11649936536080),(1104,208,11649936474640),(1160,209,11649936536080),(1168,209,11649936474640),(1281,210,11649936536080),(1288,211,11649936536080),(1296,211,11649936474640),(1537,212,11649936536080),(1544,213,11649936536080),(1552,213,11649936474640)]⟩,
   ⟨[31,225,290,578,548,388],[],[(328,214,11649936536080),(336,214,11649936474640),(648,215,11649936536080),(656,215,11649936474640),(769,216,11649936536080),(776,217,11649936536080),(784,217,11649936474640),(1064,218,11649936536080),(1072,218,11649936474640),(1096,219,11649936536080),(1104,219,11649936474640),(1160,220,11649936536080),(1168,220,11649936474640),(1281,221,11649936536080),(1288,222,11649936536080),(1296,222,11649936474640),(1537,223,11649936536080),(1544,224,11649936536080),(1552,224,11649936474640)]⟩,
   ⟨[31,225,290,578,548,1092],[],[(328,225,11649936536080),(336,225,11649936474640),(392,226,11649936536080),(400,226,11649936474640),(648,227,11649936536080),(656,227,11649936474640),(769,228,11649936536080),(776,229,11649936536080),(784,229,11649936474640),(1064,230,11649936536080),(1072,230,11649936474640),(1160,231,11649936536080),(1168,231,11649936474640),(1281,232,11649936536080),(1288,233,11649936536080),(1296,233,11649936474640),(1537,234,11649936536080),(1544,235,11649936536080),(1552,235,11649936474640)]⟩,
   ⟨[31,225,290,578,548,1156],[],[(328,236,11649936536080),(336,236,11649936474640),(392,237,11649936536080),(400,237,11649936474640),(648,238,11649936536080),(656,238,11649936474640),(769,239,11649936536080),(776,240,11649936536080),(784,240,11649936474640),(1064,241,11649936536080),(1072,241,11649936474640),(1096,242,11649936536080),(1104,242,11649936474640),(1281,243,11649936536080),(1288,244,11649936536080),(1296,244,11649936474640),(1537,245,11649936536080),(1544,246,11649936536080),(1552,246,11649936474640)]⟩,
   ⟨[31,225,290,578,548,1284],[],[(328,247,11649936536080),(336,247,11649936474640),(392,248,11649936536080),(400,248,11649936474640),(648,249,11649936536080),(656,249,11649936474640),(769,250,11649936536080),(776,251,11649936536080),(784,251,11649936474640),(1064,252,11649936536080),(1072,252,11649936474640),(1096,253,11649936536080),(1104,253,11649936474640),(1160,254,11649936536080),(1168,254,11649936474640),(1537,255,11649936536080),(1544,256,11649936536080),(1552,256,11649936474640)]⟩,
   ⟨[31,225,290,578,644,324],[],[(392,257,11649936536080),(400,257,11649936474640),(552,258,11649936536080),(560,258,11649936474640),(769,259,11649936536080),(776,260,11649936536080),(784,260,11649936474640),(1064,261,11649936536080),(1072,261,11649936474640),(1096,262,11649936536080),(1104,262,11649936474640),(1160,263,11649936536080),(1168,263,11649936474640),(1281,264,11649936536080),(1288,265,11649936536080),(1296,265,11649936474640),(1537,266,11649936536080),(1544,267,11649936536080),(1552,267,11649936474640)]⟩,
   ⟨[31,225,290,578,644,1060],[],[(328,268,11649936536080),(336,268,11649936474640),(392,269,11649936536080),(400,269,11649936474640),(552,270,11649936536080),(560,270,11649936474640),(769,271,11649936536080),(776,272,11649936536080),(784,272,11649936474640),(1096,273,11649936536080),(1104,273,11649936474640),(1160,274,11649936536080),(1168,274,11649936474640),(1281,275,11649936536080),(1288,276,11649936536080),(1296,276,11649936474640),(1537,277,11649936536080),(1544,278,11649936536080),(1552,278,11649936474640)]⟩,
   ⟨[31,225,290,578,644,1092],[],[(328,279,11649936536080),(336,279,11649936474640),(392,280,11649936536080),(400,280,11649936474640),(552,281,11649936536080),(560,281,11649936474640),(769,282,11649936536080),(776,283,11649936536080),(784,283,11649936474640),(1064,284,11649936536080),(1072,284,11649936474640),(1160,285,11649936536080),(1168,285,11649936474640),(1281,286,11649936536080),(1288,287,11649936536080),(1296,287,11649936474640),(1537,288,11649936536080),(1544,289,11649936536080),(1552,289,11649936474640)]⟩,
   ⟨[31,225,290,578,644,1284],[],[(328,290,11649936536080),(336,290,11649936474640),(392,291,11649936536080),(400,291,11649936474640),(552,292,11649936536080),(560,292,11649936474640),(769,293,11649936536080),(776,294,11649936536080),(784,294,11649936474640),(1064,295,11649936536080),(1072,295,11649936474640),(1096,296,11649936536080),(1104,296,11649936474640),(1160,297,11649936536080),(1168,297,11649936474640),(1537,298,11649936536080),(1544,299,11649936536080),(1552,299,11649936474640)]⟩,
   ⟨[31,225,290,578,772,1060],[],[(328,300,11649936536080),(336,300,11649936474640),(392,301,11649936536080),(400,301,11649936474640),(552,302,11649936536080),(560,302,11649936474640),(648,303,11649936536080),(656,303,11649936474640),(1096,304,11649936536080),(1104,304,11649936474640),(1160,305,11649936536080),(1168,305,11649936474640),(1281,306,11649936536080),(1288,307,11649936536080),(1296,307,11649936474640),(1537,308,11649936536080),(1544,309,11649936536080),(1552,309,11649936474640)]⟩,
   ⟨[31,225,290,578,772,1092],[],[(328,310,11649936536080),(336,310,11649936474640),(392,311,11649936536080),(400,311,11649936474640),(552,312,11649936536080),(560,312,11649936474640),(648,313,11649936536080),(656,313,11649936474640),(1064,314,11649936536080),(1072,314,11649936474640),(1160,315,11649936536080),(1168,315,11649936474640),(1281,316,11649936536080),(1288,317,11649936536080),(1296,317,11649936474640),(1537,318,11649936536080),(1544,319,11649936536080),(1552,319,11649936474640)]⟩,
   ⟨[31,225,290,578,772,1156],[],[(328,320,11649936536080),(336,320,11649936474640),(392,321,11649936536080),(400,321,11649936474640),(552,322,11649936536080),(560,322,11649936474640),(648,323,11649936536080),(656,323,11649936474640),(1064,324,11649936536080),(1072,324,11649936474640),(1096,325,11649936536080),(1104,325,11649936474640),(1281,326,11649936536080),(1288,327,11649936536080),(1296,327,11649936474640),(1537,328,11649936536080),(1544,329,11649936536080),(1552,329,11649936474640)]⟩,
   ⟨[31,225,290,578,1060,324],[],[(392,330,11649936536080),(400,330,11649936474640),(552,331,11649936536080),(560,331,11649936474640),(648,332,11649936536080),(656,332,11649936474640),(769,333,11649936536080),(776,334,11649936536080),(784,334,11649936474640),(1096,335,11649936536080),(1104,335,11649936474640),(1160,336,11649936536080),(1168,336,11649936474640),(1281,337,11649936536080),(1288,338,11649936536080),(1296,338,11649936474640),(1537,339,11649936536080),(1544,340,11649936536080),(1552,340,11649936474640)]⟩,
   ⟨[31,225,290,578,1060,388],[],[(328,341,11649936536080),(336,341,11649936474640),(552,342,11649936536080),(560,342,11649936474640),(648,343,11649936536080),(656,343,11649936474640),(769,344,11649936536080),(776,345,11649936536080),(784,345,11649936474640),(1096,346,11649936536080),(1104,346,11649936474640),(1160,347,11649936536080),(1168,347,11649936474640),(1281,348,11649936536080),(1288,349,11649936536080),(1296,349,11649936474640),(1537,350,11649936536080),(1544,351,11649936536080),(1552,351,11649936474640)]⟩,
   ⟨[31,225,290,578,1060,644],[],[(328,352,11649936536080),(336,352,11649936474640),(392,353,11649936536080),(400,353,11649936474640),(552,354,11649936536080),(560,354,11649936474640),(769,355,11649936536080),(776,356,11649936536080),(784,356,11649936474640),(1096,357,11649936536080),(1104,357,11649936474640),(1160,358,11649936536080),(1168,358,11649936474640),(1281,359,11649936536080),(1288,360,11649936536080),(1296,360,11649936474640),(1537,361,11649936536080),(1544,362,11649936536080),(1552,362,11649936474640)]⟩,
   ⟨[31,225,290,578,1060,772],[],[(328,363,11649936536080),(336,363,11649936474640),(392,364,11649936536080),(400,364,11649936474640),(552,365,11649936536080),(560,365,11649936474640),(648,366,11649936536080),(656,366,11649936474640),(1096,367,11649936536080),(1104,367,11649936474640),(1160,368,11649936536080),(1168,368,11649936474640),(1281,369,11649936536080),(1288,370,11649936536080),(1296,370,11649936474640),(1537,371,11649936536080),(1544,372,11649936536080),(1552,372,11649936474640)]⟩,
   ⟨[31,225,290,578,1092,388],[],[(328,373,11649936536080),(336,373,11649936474640),(552,374,11649936536080),(560,374,11649936474640),(648,375,11649936536080),(656,375,11649936474640),(769,376,11649936536080),(776,377,11649936536080),(784,377,11649936474640),(1064,378,11649936536080),(1072,378,11649936474640),(1160,379,11649936536080),(1168,379,11649936474640),(1281,380,11649936536080),(1288,381,11649936536080),(1296,381,11649936474640),(1537,382,11649936536080),(1544,383,11649936536080),(1552,383,11649936474640)]⟩,
   ⟨[31,225,290,578,1092,548],[],[(328,384,11649936536080),(336,384,11649936474640),(392,385,11649936536080),(400,385,11649936474640),(648,386,11649936536080),(656,386,11649936474640),(769,387,11649936536080),(776,388,11649936536080),(784,388,11649936474640),(1064,389,11649936536080),(1072,389,11649936474640),(1160,390,11649936536080),(1168,390,11649936474640),(1281,391,11649936536080),(1288,392,11649936536080),(1296,392,11649936474640),(1537,393,11649936536080),(1544,394,11649936536080),(1552,394,11649936474640)]⟩,
   ⟨[31,225,290,578,1092,644],[],[(328,395,11649936536080),(336,395,11649936474640),(392,396,11649936536080),(400,396,11649936474640),(552,397,11649936536080),(560,397,11649936474640),(769,398,11649936536080),(776,399,11649936536080),(784,399,11649936474640),(1064,400,11649936536080),(1072,400,11649936474640),(1160,401,11649936536080),(1168,401,11649936474640),(1281,402,11649936536080),(1288,403,11649936536080),(1296,403,11649936474640),(1537,404,11649936536080),(1544,405,11649936536080),(1552,405,11649936474640)]⟩,
   ⟨[31,225,290,578,1092,772],[],[(328,406,11649936536080),(336,406,11649936474640),(392,407,11649936536080),(400,407,11649936474640),(552,408,11649936536080),(560,408,11649936474640),(648,409,11649936536080),(656,409,11649936474640),(1064,410,11649936536080),(1072,410,11649936474640),(1160,411,11649936536080),(1168,411,11649936474640),(1281,412,11649936536080),(1288,413,11649936536080),(1296,413,11649936474640),(1537,414,11649936536080),(1544,415,11649936536080),(1552,415,11649936474640)]⟩,
   ⟨[31,225,290,578,1156,324],[],[(392,416,11649936536080),(400,416,11649936474640),(552,417,11649936536080),(560,417,11649936474640),(648,418,11649936536080),(656,418,11649936474640),(769,419,11649936536080),(776,420,11649936536080),(784,420,11649936474640),(1064,421,11649936536080),(1072,421,11649936474640),(1096,422,11649936536080),(1104,422,11649936474640),(1281,423,11649936536080),(1288,424,11649936536080),(1296,424,11649936474640),(1537,425,11649936536080),(1544,426,11649936536080),(1552,426,11649936474640)]⟩,
   ⟨[31,225,290,578,1156,548],[],[(328,427,11649936536080),(336,427,11649936474640),(392,428,11649936536080),(400,428,11649936474640),(648,429,11649936536080),(656,429,11649936474640),(769,430,11649936536080),(776,431,11649936536080),(784,431,11649936474640),(1064,432,11649936536080),(1072,432,11649936474640),(1096,433,11649936536080),(1104,433,11649936474640),(1281,434,11649936536080),(1288,435,11649936536080),(1296,435,11649936474640),(1537,436,11649936536080),(1544,437,11649936536080),(1552,437,11649936474640)]⟩,
   ⟨[31,225,290,578,1156,772],[],[(328,438,11649936536080),(336,438,11649936474640),(392,439,11649936536080),(400,439,11649936474640),(552,440,11649936536080),(560,440,11649936474640),(648,441,11649936536080),(656,441,11649936474640),(1064,442,11649936536080),(1072,442,11649936474640),(1096,443,11649936536080),(1104,443,11649936474640),(1281,444,11649936536080),(1288,445,11649936536080),(1296,445,11649936474640),(1537,446,11649936536080),(1544,447,11649936536080),(1552,447,11649936474640)]⟩,
   ⟨[31,225,290,578,1284,548],[],[(328,448,11649936536080),(336,448,11649936474640),(392,449,11649936536080),(400,449,11649936474640),(648,450,11649936536080),(656,450,11649936474640),(769,451,11649936536080),(776,452,11649936536080),(784,452,11649936474640),(1064,453,11649936536080),(1072,453,11649936474640),(1096,454,11649936536080),(1104,454,11649936474640),(1160,455,11649936536080),(1168,455,11649936474640),(1537,456,11649936536080),(1544,457,11649936536080),(1552,457,11649936474640)]⟩,
   ⟨[31,225,290,578,1284,644],[],[(328,458,11649936536080),(336,458,11649936474640),(392,459,11649936536080),(400,459,11649936474640),(552,460,11649936536080),(560,460,11649936474640),(769,461,11649936536080),(776,462,11649936536080),(784,462,11649936474640),(1064,463,11649936536080),(1072,463,11649936474640),(1096,464,11649936536080),(1104,464,11649936474640),(1160,465,11649936536080),(1168,465,11649936474640),(1537,466,11649936536080),(1544,467,11649936536080),(1552,467,11649936474640)]⟩,
   ⟨[31,225,290,578,1540,324],[],[(392,468,11649936536080),(400,468,11649936474640),(552,469,11649936536080),(560,469,11649936474640),(648,470,11649936536080),(656,470,11649936474640),(769,471,11649936536080),(776,472,11649936536080),(784,472,11649936474640),(1064,473,11649936536080),(1072,473,11649936474640),(1096,474,11649936536080),(1104,474,11649936474640),(1160,475,11649936536080),(1168,475,11649936474640),(1281,476,11649936536080),(1288,477,11649936536080),(1296,477,11649936474640)]⟩,
   ⟨[31,225,290,578,1540,388],[],[(328,478,11649936536080),(336,478,11649936474640),(552,479,11649936536080),(560,479,11649936474640),(648,480,11649936536080),(656,480,11649936474640),(769,481,11649936536080),(776,482,11649936536080),(784,482,11649936474640),(1064,483,11649936536080),(1072,483,11649936474640),(1096,484,11649936536080),(1104,484,11649936474640),(1160,485,11649936536080),(1168,485,11649936474640),(1281,486,11649936536080),(1288,487,11649936536080),(1296,487,11649936474640)]⟩,
   ⟨[31,225,290,1538,324,548],[],[(392,488,11649936536080),(400,488,11649936474640),(584,489,11649936536080),(592,489,11649936474640),(648,490,11649936536080),(656,490,11649936474640),(769,491,11649936536080),(776,492,11649936536080),(784,492,11649936474640),(1064,493,11649936536080),(1072,493,11649936474640),(1096,494,11649936536080),(1104,494,11649936474640),(1160,495,11649936536080),(1168,495,11649936474640),(1281,496,11649936536080),(1288,497,11649936536080),(1296,497,11649936474640)]⟩,
   ⟨[31,225,290,1538,324,644],[],[(392,498,11649936536080),(400,498,11649936474640),(552,499,11649936536080),(560,499,11649936474640),(584,500,11649936536080),(592,500,11649936474640),(769,501,11649936536080),(776,502,11649936536080),(784,502,11649936474640),(1064,503,11649936536080),(1072,503,11649936474640),(1096,504,11649936536080),(1104,504,11649936474640),(1160,505,11649936536080),(1168,505,11649936474640),(1281,506,11649936536080),(1288,507,11649936536080),(1296,507,11649936474640)]⟩,
   ⟨[31,225,290,1538,548,324],[],[(392,508,11649936536080),(400,508,11649936474640),(584,509,11649936536080),(592,509,11649936474640),(648,510,11649936536080),(656,510,11649936474640),(769,511,11649936536080),(776,512,11649936536080),(784,512,11649936474640),(1064,513,11649936536080),(1072,513,11649936474640),(1096,514,11649936536080),(1104,514,11649936474640),(1160,515,11649936536080),(1168,515,11649936474640),(1281,516,11649936536080),(1288,517,11649936536080),(1296,517,11649936474640)]⟩,
   ⟨[31,225,290,1538,548,1092],[],[(328,518,11649936536080),(336,518,11649936474640),(392,519,11649936536080),(400,519,11649936474640),(584,520,11649936536080),(592,520,11649936474640),(648,521,11649936536080),(656,521,11649936474640),(769,522,11649936536080),(776,523,11649936536080),(784,523,11649936474640),(1064,524,11649936536080),(1072,524,11649936474640),(1160,525,11649936536080),(1168,525,11649936474640),(1281,526,11649936536080),(1288,527,11649936536080),(1296,527,11649936474640)]⟩]

set_option maxRecDepth 100000 in
private def b3pre2 : List E19Cert.Row :=
  [⟨[31,225,290,1538,548,1284],[],[(328,528,11649936536080),(336,528,11649936474640),(392,528,11649684877840),(400,528,11649684816400),(584,529,11649936536080),(592,529,11649936474640),(648,529,11649684877840),(656,529,11649684816400),(769,530,11649936536080),(776,531,11649936536080),(784,531,11649936474640),(1064,532,11649936536080),(1072,532,11649936474640),(1096,533,11649936536080),(1104,533,11649936474640),(1160,533,11649684877840),(1168,533,11649684816400)]⟩,
   ⟨[31,225,290,1538,580,388],[],[(328,534,11649936536080),(336,534,11649936474640),(552,535,11649936536080),(560,535,11649936474640),(648,536,11649936536080),(656,536,11649936474640),(769,537,11649936536080),(776,538,11649936536080),(784,538,11649936474640),(1064,539,11649936536080),(1072,539,11649936474640),(1096,540,11649936536080),(1104,540,11649936474640),(1160,541,11649936536080),(1168,541,11649936474640),(1281,542,11649936536080),(1288,543,11649936536080),(1296,543,11649936474640)]⟩,
   ⟨[31,225,290,1538,580,1060],[],[(328,544,11649936536080),(336,544,11649936474640),(392,545,11649936536080),(400,545,11649936474640),(552,546,11649936536080),(560,546,11649936474640),(648,547,11649936536080),(656,547,11649936474640),(769,548,11649936536080),(776,549,11649936536080),(784,549,11649936474640),(1096,550,11649936536080),(1104,550,11649936474640),(1160,551,11649936536080),(1168,551,11649936474640),(1281,552,11649936536080),(1288,553,11649936536080),(1296,553,11649936474640)]⟩,
   ⟨[31,225,290,1538,580,1156],[],[(328,554,11649936536080),(336,554,11649936474640),(392,555,11649936536080),(400,555,11649936474640),(552,556,11649936536080),(560,556,11649936474640),(648,557,11649936536080),(656,557,11649936474640),(769,558,11649936536080),(776,559,11649936536080),(784,559,11649936474640),(1064,560,11649936536080),(1072,560,11649936474640),(1096,561,11649936536080),(1104,561,11649936474640),(1281,562,11649936536080),(1288,563,11649936536080),(1296,563,11649936474640)]⟩,
   ⟨[31,225,290,1538,580,1284],[],[(328,564,11649936536080),(336,564,11649936474640),(392,565,11649936536080),(400,565,11649936474640),(552,566,11649936536080),(560,566,11649936474640),(648,567,11649936536080),(656,567,11649936474640),(769,568,11649936536080),(776,569,11649936536080),(784,569,11649936474640),(1064,570,11649936536080),(1072,570,11649936474640),(1096,571,11649936536080),(1104,571,11649936474640),(1160,572,11649936536080),(1168,572,11649936474640)]⟩,
   ⟨[31,225,290,1538,772,1060],[],[(328,573,11649936536080),(336,573,11649936474640),(392,573,11649684877840),(400,573,11649684816400),(552,574,11649936536080),(560,574,11649936474640),(584,575,11649936536080),(592,575,11649936474640),(648,575,11649684877840),(656,575,11649684816400),(1096,576,11649936536080),(1104,576,11649936474640),(1160,576,11649684877840),(1168,576,11649684816400),(1281,577,11649936536080),(1288,578,11649936536080),(1296,578,11649936474640)]⟩,
   ⟨[31,225,290,1538,772,1092],[],[(328,579,11649936536080),(336,579,11649936474640),(392,580,11649936536080),(400,580,11649936474640),(552,581,11649936536080),(560,581,11649936474640),(584,582,11649936536080),(592,582,11649936474640),(648,583,11649936536080),(656,583,11649936474640),(1064,584,11649936536080),(1072,584,11649936474640),(1160,585,11649936536080),(1168,585,11649936474640),(1281,586,11649936536080),(1288,587,11649936536080),(1296,587,11649936474640)]⟩,
   ⟨[31,225,770,1058,292,580],[],[(328,588,11649936536080),(336,588,11649936474640),(392,589,11649936536080),(400,589,11649936474640),(552,590,11649936536080),(560,590,11649936474640),(648,591,11649936536080),(656,591,11649936474640),(1096,592,11649936536080),(1104,592,11649936474640),(1160,593,11649936536080),(1168,593,11649936474640),(1281,594,11649936536080),(1288,595,11649936536080),(1296,595,11649936474640),(1537,596,11649936536080),(1544,597,11649936536080),(1552,597,11649936474640)]⟩,
   ⟨[31,225,770,1058,292,1092],[],[(328,598,11649936536080),(336,598,11649936474640),(392,599,11649936536080),(400,599,11649936474640),(552,600,11649936536080),(560,600,11649936474640),(584,601,11649936536080),(592,601,11649936474640),(648,602,11649936536080),(656,602,11649936474640),(1160,603,11649936536080),(1168,603,11649936474640),(1281,604,11649936536080),(1288,605,11649936536080),(1296,605,11649936474640),(1537,606,11649936536080),(1544,607,11649936536080),(1552,607,11649936474640)]⟩,
   ⟨[31,225,770,1058,292,1540],[],[(328,608,11649936536080),(336,608,11649936474640),(392,608,11649684877840),(400,608,11649684816400),(552,609,11649936536080),(560,609,11649936474640),(584,610,11649936536080),(592,610,11649936474640),(648,610,11649684877840),(656,610,11649684816400),(1096,611,11649936536080),(1104,611,11649936474640),(1160,611,11649684877840),(1168,611,11649684816400),(1281,612,11649936536080),(1288,613,11649936536080),(1296,613,11649936474640)]⟩,
   ⟨[31,225,770,1058,324,548],[],[(296,614,11649936536080),(304,614,11649936474640),(392,615,11649936536080),(400,615,11649936474640),(584,616,11649936536080),(592,616,11649936474640),(648,617,11649936536080),(656,617,11649936474640),(1096,618,11649936536080),(1104,618,11649936474640),(1160,619,11649936536080),(1168,619,11649936474640),(1281,620,11649936536080),(1288,621,11649936536080),(1296,621,11649936474640),(1537,622,11649936536080),(1544,623,11649936536080),(1552,623,11649936474640)]⟩,
   ⟨[31,225,770,1058,324,644],[],[(296,624,11649936536080),(304,624,11649936474640),(392,625,11649936536080),(400,625,11649936474640),(552,626,11649936536080),(560,626,11649936474640),(584,627,11649936536080),(592,627,11649936474640),(1096,628,11649936536080),(1104,628,11649936474640),(1160,629,11649936536080),(1168,629,11649936474640),(1281,630,11649936536080),(1288,631,11649936536080),(1296,631,11649936474640),(1537,632,11649936536080),(1544,633,11649936536080),(1552,633,11649936474640)]⟩,
   ⟨[31,225,770,1058,324,1156],[],[(296,634,11649936536080),(304,634,11649936474640),(392,635,11649936536080),(400,635,11649936474640),(552,636,11649936536080),(560,636,11649936474640),(584,637,11649936536080),(592,637,11649936474640),(648,638,11649936536080),(656,638,11649936474640),(1096,639,11649936536080),(1104,639,11649936474640),(1281,640,11649936536080),(1288,641,11649936536080),(1296,641,11649936474640),(1537,642,11649936536080),(1544,643,11649936536080),(1552,643,11649936474640)]⟩,
   ⟨[31,225,770,1058,324,1540],[],[(296,644,11649936536080),(304,644,11649936474640),(392,645,11649936536080),(400,645,11649936474640),(552,646,11649936536080),(560,646,11649936474640),(584,647,11649936536080),(592,647,11649936474640),(648,648,11649936536080),(656,648,11649936474640),(1096,649,11649936536080),(1104,649,11649936474640),(1160,650,11649936536080),(1168,650,11649936474640),(1281,651,11649936536080),(1288,652,11649936536080),(1296,652,11649936474640)]⟩,
   ⟨[31,225,770,1058,1092,292],[],[(328,653,11649936536080),(336,653,11649936474640),(392,654,11649936536080),(400,654,11649936474640),(552,655,11649936536080),(560,655,11649936474640),(584,656,11649936536080),(592,656,11649936474640),(648,657,11649936536080),(656,657,11649936474640),(1160,658,11649936536080),(1168,658,11649936474640),(1281,659,11649936536080),(1288,660,11649936536080),(1296,660,11649936474640),(1537,661,11649936536080),(1544,662,11649936536080),(1552,662,11649936474640)]⟩,
   ⟨[31,225,770,1058,1092,388],[],[(296,663,11649936536080),(304,663,11649936474640),(328,664,11649936536080),(336,664,11649936474640),(552,665,11649936536080),(560,665,11649936474640),(584,666,11649936536080),(592,666,11649936474640),(648,667,11649936536080),(656,667,11649936474640),(1160,668,11649936536080),(1168,668,11649936474640),(1281,669,11649936536080),(1288,670,11649936536080),(1296,670,11649936474640),(1537,671,11649936536080),(1544,672,11649936536080),(1552,672,11649936474640)]⟩,
   ⟨[31,225,770,1058,1284,548],[],[(296,673,11649936536080),(304,673,11649936474640),(328,674,11649936536080),(336,674,11649936474640),(392,674,11649684877840),(400,674,11649684816400),(584,675,11649936536080),(592,675,11649936474640),(648,675,11649684877840),(656,675,11649684816400),(1096,676,11649936536080),(1104,676,11649936474640),(1160,676,11649684877840),(1168,676,11649684816400),(1537,677,11649936536080),(1544,678,11649936536080),(1552,678,11649936474640)]⟩,
   ⟨[31,225,770,1058,1284,580],[],[(296,679,11649936536080),(304,679,11649936474640),(328,680,11649936536080),(336,680,11649936474640),(392,681,11649936536080),(400,681,11649936474640),(552,682,11649936536080),(560,682,11649936474640),(648,683,11649936536080),(656,683,11649936474640),(1096,684,11649936536080),(1104,684,11649936474640),(1160,685,11649936536080),(1168,685,11649936474640),(1537,686,11649936536080),(1544,687,11649936536080),(1552,687,11649936474640)]⟩,
   ⟨[31,480,545,1089,578,1058],[],[(644,688,11649936536080),(648,688,11649936532240),(656,688,11649936409360),(772,688,11645910004240),(776,688,11645910000400),(784,688,11645909877520),(1156,689,11649936536080),(1160,689,11649936532240),(1168,689,11649936409360),(1284,689,11645910004240),(1288,689,11645910000400),(1296,689,11645909877520),(1540,690,11649936536080),(1544,690,11649936532240),(1552,690,11649936409360)]⟩,
   ⟨[31,480,545,1089,578,1154],[],[(644,691,11649936536080),(648,691,11649936532240),(656,691,11649936409360),(772,692,11649936536080),(776,692,11649936532240),(784,692,11649936409360),(1060,693,11649936536080),(1064,693,11649936532240),(1072,693,11649936409360),(1284,694,11649936536080),(1288,694,11649936532240),(1296,694,11649936409360),(1540,695,11649936536080),(1544,695,11649936532240),(1552,695,11649936409360)]⟩,
   ⟨[31,480,545,1089,642,1058],[],[(580,696,11649936536080),(584,696,11649936532240),(592,696,11649936409360),(772,697,11649936536080),(776,697,11649936532240),(784,697,11649936409360),(1156,698,11649936536080),(1160,698,11649936532240),(1168,698,11649936409360),(1284,699,11649936536080),(1288,699,11649936532240),(1296,699,11649936409360),(1540,700,11649936536080),(1544,700,11649936532240),(1552,700,11649936409360)]⟩,
   ⟨[31,480,545,1089,642,1282],[],[(580,701,11649936536080),(584,701,11649936532240),(592,701,11649936409360),(772,702,11649936536080),(776,702,11649936532240),(784,702,11649936409360),(1060,703,11649936536080),(1064,703,11649936532240),(1072,703,11649936409360),(1156,704,11649936536080),(1160,704,11649936532240),(1168,704,11649936409360),(1540,705,11649936536080),(1544,705,11649936532240),(1552,705,11649936409360)]⟩,
   ⟨[31,480,545,1089,1058,578],[],[(644,706,11649936536080),(648,706,11649936532240),(656,706,11649936409360),(772,706,11645910004240),(776,706,11645910000400),(784,706,11645909877520),(1156,707,11649936536080),(1160,707,11649936532240),(1168,707,11649936409360),(1284,707,11645910004240),(1288,707,11645910000400),(1296,707,11645909877520),(1540,708,11649936536080),(1544,708,11649936532240),(1552,708,11649936409360)]⟩,
   ⟨[31,480,545,1089,1058,642],[],[(580,709,11649936536080),(584,709,11649936532240),(592,709,11649936409360),(772,710,11649936536080),(776,710,11649936532240),(784,710,11649936409360),(1156,711,11649936536080),(1160,711,11649936532240),(1168,711,11649936409360),(1284,712,11649936536080),(1288,712,11649936532240),(1296,712,11649936409360),(1540,713,11649936536080),(1544,713,11649936532240),(1552,713,11649936409360)]⟩,
   ⟨[31,480,545,1089,1154,578],[],[(644,714,11649936536080),(648,714,11649936532240),(656,714,11649936409360),(772,715,11649936536080),(776,715,11649936532240),(784,715,11649936409360),(1060,716,11649936536080),(1064,716,11649936532240),(1072,716,11649936409360),(1284,717,11649936536080),(1288,717,11649936532240),(1296,717,11649936409360),(1540,718,11649936536080),(1544,718,11649936532240),(1552,718,11649936409360)]⟩,
   ⟨[31,480,545,1089,1154,770],[],[(580,719,11649936536080),(584,719,11649936532240),(592,719,11649936409360),(644,720,11649936536080),(648,720,11649936532240),(656,720,11649936409360),(1060,721,11649936536080),(1064,721,11649936532240),(1072,721,11649936409360),(1284,722,11649936536080),(1288,722,11649936532240),(1296,722,11649936409360),(1540,723,11649936536080),(1544,723,11649936532240),(1552,723,11649936409360)]⟩,
   ⟨[31,225,290,578,324,548,392],[],[(1064,13,7191244387360),(1096,13,7191275844160),(1544,15,7324387328800)]⟩,
   ⟨[31,225,290,578,324,548,648],[],[(1064,13,7320093405760),(1096,13,7320124863520),(1288,15,7259978548000)]⟩,
   ⟨[31,225,290,578,324,548,769],[],[]⟩,
   ⟨[31,225,290,578,324,548,776],[],[(1064,32,7259962811440),(1096,32,7324403049520),(1160,14,7324403049520)]⟩,
   ⟨[31,225,290,578,324,548,1064],[],[(392,13,7191244387360),(648,13,7320093405760),(776,32,7259962811440)]⟩,
   ⟨[31,225,290,578,324,548,1096],[],[(392,13,7191275844160),(648,13,7320124863520),(776,32,7324403049520)]⟩,
   ⟨[31,225,290,578,324,548,1160],[],[(776,14,7324403049520)]⟩,
   ⟨[31,225,290,578,324,548,1281],[],[]⟩,
   ⟨[31,225,290,578,324,548,1288],[],[(648,15,7259978548000)]⟩,
   ⟨[31,225,290,578,324,548,1537],[],[]⟩,
   ⟨[31,225,290,578,324,548,1544],[],[(392,15,7324387328800)]⟩,
   ⟨[31,225,290,578,324,644,392],[],[(552,27,6225678910240),(1064,2,6161254392880),(1096,18,7191810622000),(1544,21,7324937830960)]⟩,
   ⟨[31,225,290,578,324,644,552],[],[(392,27,6225678910240),(1096,18,7320124867360),(1160,2,6225144128320),(1288,21,7259978548000)]⟩,
   ⟨[31,225,290,578,324,644,769],[],[]⟩]

set_option maxRecDepth 100000 in
private def b3pre3 : List E19Cert.Row :=
  [⟨[31,225,290,578,324,644,776],[],[(1064,3,7259962811200),(1096,26,8424181015600),(1160,3,7325189481520)]⟩,
   ⟨[31,225,290,578,324,644,1064],[],[(392,2,6161254392880),(776,3,7259962811200)]⟩,
   ⟨[31,225,290,578,324,644,1096],[],[(392,18,7191810622000),(552,18,7320124867360),(776,26,8424181015600)]⟩,
   ⟨[31,225,290,578,324,644,1160],[],[(552,2,6225144128320),(776,3,7325189481520)]⟩,
   ⟨[31,225,290,578,324,644,1281],[],[]⟩,
   ⟨[31,225,290,578,324,644,1288],[],[(552,21,7259978548000)]⟩,
   ⟨[31,225,290,578,324,644,1537],[],[]⟩,
   ⟨[31,225,290,578,324,644,1544],[],[(392,21,7324937830960)]⟩,
   ⟨[31,225,290,578,324,1060,392],[],[(552,18,7191244387360),(1096,18,9252860146240),(1544,23,10489760392240)]⟩,
   ⟨[31,225,290,578,324,1060,552],[],[(392,18,7191244387360),(1096,33,9304418628640),(1160,0,7178394084160),(1288,28,9321531388960)]⟩,
   ⟨[31,225,290,578,324,1060,648],[],[(1096,0,9239994115120),(1288,1,7259978543680)]⟩,
   ⟨[31,225,290,578,324,1060,769],[],[]⟩,
   ⟨[31,225,290,578,324,1060,776],[],[(1096,28,8290786423360),(1160,1,10352339268640)]⟩,
   ⟨[31,225,290,578,324,1060,1096],[],[(392,18,9252860146240),(552,33,9304418628640),(648,0,9239994115120),(776,28,8290786423360)]⟩,
   ⟨[31,225,290,578,324,1060,1160],[],[(552,0,7178394084160),(776,1,10352339268640)]⟩,
   ⟨[31,225,290,578,324,1060,1281],[],[]⟩,
   ⟨[31,225,290,578,324,1060,1288],[],[(552,28,9321531388960),(648,1,7259978543680)]⟩,
   ⟨[31,225,290,578,324,1060,1537],[],[]⟩,
   ⟨[31,225,290,578,324,1060,1544],[],[(392,23,10489760392240)]⟩,
   ⟨[31,225,290,578,324,1156,392],[],[(552,2,6160735351360),(1064,2,10284139889440),(1096,13,9253394924080),(1544,20,10490295170080)]⟩,
   ⟨[31,225,290,578,324,1156,552],[],[(392,2,6160735351360),(1096,0,7113985307200),(1288,8,7259978543680)]⟩,
   ⟨[31,225,290,578,324,1156,648],[],[(1064,4,10619144192800),(1096,0,8274696028960),(1288,6,8360259826240)]⟩,
   ⟨[31,225,290,578,324,1156,769],[],[]⟩,
   ⟨[31,225,290,578,324,1156,776],[],[(1064,5,10421041972000),(1096,10,9317567775280)]⟩,
   ⟨[31,225,290,578,324,1156,1064],[],[(392,2,10284139889440),(648,4,10619144192800),(776,5,10421041972000)]⟩,
   ⟨[31,225,290,578,324,1156,1096],[],[(392,13,9253394924080),(552,0,7113985307200),(648,0,8274696028960),(776,10,9317567775280)]⟩,
   ⟨[31,225,290,578,324,1156,1281],[],[]⟩,
   ⟨[31,225,290,578,324,1156,1288],[],[(552,8,7259978543680),(648,6,8360259826240)]⟩,
   ⟨[31,225,290,578,324,1156,1537],[],[]⟩,
   ⟨[31,225,290,578,324,1156,1544],[],[(392,20,10490295170080)]⟩,
   ⟨[31,225,290,578,324,1540,392],[],[(552,21,7324387324960),(1064,20,9458983969600),(1096,19,8286508237360)]⟩,
   ⟨[31,225,290,578,324,1540,552],[],[(392,21,7324387324960),(1096,28,9514852107040),(1160,8,7324387320640),(1288,31,9523408483360)]⟩,
   ⟨[31,225,290,578,324,1540,648],[],[(1064,11,8423882171440),(1096,10,8350932743200),(1288,12,9458983977520)]⟩,
   ⟨[31,225,290,578,324,1540,769],[],[]⟩,
   ⟨[31,225,290,578,324,1540,776],[],[(1064,30,8423913628720),(1096,29,8419635442720),(1160,9,9523675866160)]⟩,
   ⟨[31,225,290,578,324,1540,1064],[],[(392,20,9458983969600),(648,11,8423882171440),(776,30,8423913628720)]⟩,
   ⟨[31,225,290,578,324,1540,1096],[],[(392,19,8286508237360),(552,28,9514852107040),(648,10,8350932743200),(776,29,8419635442720)]⟩,
   ⟨[31,225,290,578,324,1540,1160],[],[(552,8,7324387320640),(776,9,9523675866160)]⟩,
   ⟨[31,225,290,578,324,1540,1281],[],[]⟩,
   ⟨[31,225,290,578,324,1540,1288],[],[(552,31,9523408483360),(648,12,9458983977520)]⟩]

set_option maxRecDepth 100000 in
private def b3pre4 : List E19Cert.Row :=
  [⟨[31,225,290,578,388,548,328],[],[(648,27,6225678906400),(1064,18,7191244391200),(1160,2,6160735347520),(1544,21,7324387328800)]⟩,
   ⟨[31,225,290,578,388,548,648],[],[(328,27,6225678906400),(1064,18,7320596726320),(1096,2,6225663173680),(1288,21,7260466135600)]⟩,
   ⟨[31,225,290,578,388,548,769],[],[]⟩,
   ⟨[31,225,290,578,388,548,776],[],[(1064,26,8359709320240),(1096,3,7324403049280),(1160,3,7260733514800)]⟩,
   ⟨[31,225,290,578,388,548,1064],[],[(328,18,7191244391200),(648,18,7320596726320),(776,26,8359709320240)]⟩,
   ⟨[31,225,290,578,388,548,1096],[],[(648,2,6225663173680),(776,3,7324403049280)]⟩,
   ⟨[31,225,290,578,388,548,1160],[],[(328,2,6160735347520),(776,3,7260733514800)]⟩,
   ⟨[31,225,290,578,388,548,1281],[],[]⟩,
   ⟨[31,225,290,578,388,548,1288],[],[(648,21,7260466135600)]⟩,
   ⟨[31,225,290,578,388,548,1537],[],[]⟩,
   ⟨[31,225,290,578,388,548,1544],[],[(328,21,7324387328800)]⟩,
   ⟨[31,225,290,578,388,1060,328],[],[(552,13,7191244391200),(648,2,6161254400560),(1160,2,10284139885600),(1544,20,9458983973440)]⟩,
   ⟨[31,225,290,578,388,1060,552],[],[(328,13,7191244391200),(1096,0,9304402903600),(1160,0,8145768363040),(1288,10,8286445323040)]⟩,
   ⟨[31,225,290,578,388,1060,648],[],[(328,2,6161254400560),(1096,4,11649417298480),(1288,5,8360244101680)]⟩,
   ⟨[31,225,290,578,388,1060,769],[],[]⟩,
   ⟨[31,225,290,578,388,1060,776],[],[(1096,6,10421073425440),(1160,8,10352842585120)]⟩,
   ⟨[31,225,290,578,388,1060,1096],[],[(552,0,9304402903600),(648,4,11649417298480),(776,6,10421073425440)]⟩,
   ⟨[31,225,290,578,388,1060,1160],[],[(328,2,10284139885600),(552,0,8145768363040),(776,8,10352842585120)]⟩,
   ⟨[31,225,290,578,388,1060,1281],[],[]⟩,
   ⟨[31,225,290,578,388,1060,1288],[],[(552,10,8286445323040),(648,5,8360244101680)]⟩,
   ⟨[31,225,290,578,388,1060,1537],[],[]⟩,
   ⟨[31,225,290,578,388,1060,1544],[],[(328,20,9458983973440)]⟩,
   ⟨[31,225,290,578,388,1092,328],[],[(552,13,7191275840320),(648,18,7191810614320),(1064,18,9252860142400),(1160,13,9253394916400),(1544,19,8286508229680)]⟩,
   ⟨[31,225,290,578,388,1092,552],[],[(328,13,7191275840320),(1160,4,10490279441440),(1288,11,8359489126960)]⟩,
   ⟨[31,225,290,578,388,1092,648],[],[(328,18,7191810614320),(1064,16,10618892534560),(1288,17,8359756509760)]⟩,
   ⟨[31,225,290,578,388,1092,769],[],[]⟩,
   ⟨[31,225,290,578,388,1092,776],[],[(1064,17,10421073425440),(1160,11,10421340816160)]⟩,
   ⟨[31,225,290,578,388,1092,1064],[],[(328,18,9252860142400),(648,16,10618892534560),(776,17,10421073425440)]⟩,
   ⟨[31,225,290,578,388,1092,1160],[],[(328,13,9253394916400),(552,4,10490279441440),(776,11,10421340816160)]⟩,
   ⟨[31,225,290,578,388,1092,1281],[],[]⟩,
   ⟨[31,225,290,578,388,1092,1288],[],[(552,11,8359489126960),(648,17,8359756509760)]⟩,
   ⟨[31,225,290,578,388,1092,1537],[],[]⟩,
   ⟨[31,225,290,578,388,1092,1544],[],[(328,19,8286508229680)]⟩,
   ⟨[31,225,290,578,388,1540,328],[],[(552,15,7324387324960),(648,21,7324937823280),(1064,23,10489760399920),(1160,20,10490295173920)]⟩,
   ⟨[31,225,290,578,388,1540,552],[],[(328,15,7324387324960),(1096,1,7324387320640),(1160,6,8424668603200),(1288,12,9523392750640)]⟩,
   ⟨[31,225,290,578,388,1540,648],[],[(328,21,7324937823280),(1064,17,8424133829440),(1096,5,8424684332080),(1288,25,9523911795520)]⟩,
   ⟨[31,225,290,578,388,1540,769],[],[]⟩,
   ⟨[31,225,290,578,388,1540,776],[],[(1064,24,9523392750640),(1096,7,9523675866160),(1160,22,9523927524400)]⟩,
   ⟨[31,225,290,578,388,1540,1064],[],[(328,23,10489760399920),(648,17,8424133829440),(776,24,9523392750640)]⟩,
   ⟨[31,225,290,578,388,1540,1096],[],[(552,1,7324387320640),(648,5,8424684332080),(776,7,9523675866160)]⟩]

set_option maxRecDepth 100000 in
private def b3pre5 : List E19Cert.Row :=
  [⟨[31,225,290,578,388,1540,1160],[],[(328,20,10490295173920),(552,6,8424668603200),(776,22,9523927524400)]⟩,
   ⟨[31,225,290,578,388,1540,1281],[],[]⟩,
   ⟨[31,225,290,578,388,1540,1288],[],[(552,12,9523392750640),(648,25,9523911795520)]⟩,
   ⟨[31,225,290,578,548,324,392],[],[(1064,13,7191244387360),(1096,13,7191275844160),(1544,15,7324387328800)]⟩,
   ⟨[31,225,290,578,548,324,648],[],[(1064,13,7320093405760),(1096,13,7320124863520),(1288,15,7259978548000)]⟩,
   ⟨[31,225,290,578,548,324,769],[],[]⟩,
   ⟨[31,225,290,578,548,324,776],[],[(1064,32,7259962811440),(1096,32,7324403049520),(1160,14,7324403049520)]⟩,
   ⟨[31,225,290,578,548,324,1064],[],[(392,13,7191244387360),(648,13,7320093405760),(776,32,7259962811440)]⟩,
   ⟨[31,225,290,578,548,324,1096],[],[(392,13,7191275844160),(648,13,7320124863520),(776,32,7324403049520)]⟩,
   ⟨[31,225,290,578,548,324,1160],[],[(776,14,7324403049520)]⟩,
   ⟨[31,225,290,578,548,324,1281],[],[]⟩,
   ⟨[31,225,290,578,548,324,1288],[],[(648,15,7259978548000)]⟩,
   ⟨[31,225,290,578,548,324,1537],[],[]⟩,
   ⟨[31,225,290,578,548,324,1544],[],[(392,15,7324387328800)]⟩,
   ⟨[31,225,290,578,548,388,328],[],[(648,27,6225678906400),(1064,18,7191244391200),(1160,2,6160735347520),(1544,21,7324387328800)]⟩,
   ⟨[31,225,290,578,548,388,648],[],[(328,27,6225678906400),(1064,18,7320596726320),(1096,2,6225663173680),(1288,21,7260466135600)]⟩,
   ⟨[31,225,290,578,548,388,769],[],[]⟩,
   ⟨[31,225,290,578,548,388,776],[],[(1064,26,8359709320240),(1096,3,7324403049280),(1160,3,7260733514800)]⟩,
   ⟨[31,225,290,578,548,388,1064],[],[(328,18,7191244391200),(648,18,7320596726320),(776,26,8359709320240)]⟩,
   ⟨[31,225,290,578,548,388,1096],[],[(648,2,6225663173680),(776,3,7324403049280)]⟩,
   ⟨[31,225,290,578,548,388,1160],[],[(328,2,6160735347520),(776,3,7260733514800)]⟩,
   ⟨[31,225,290,578,548,388,1281],[],[]⟩,
   ⟨[31,225,290,578,548,388,1288],[],[(648,21,7260466135600)]⟩,
   ⟨[31,225,290,578,548,388,1537],[],[]⟩,
   ⟨[31,225,290,578,548,388,1544],[],[(328,21,7324387328800)]⟩,
   ⟨[31,225,290,578,548,1092,328],[],[(648,18,7320124863520),(1064,33,9304418632480),(1160,0,7113985303360),(1544,28,9514852103200)]⟩,
   ⟨[31,225,290,578,548,1092,392],[],[(1064,0,9304402895920),(1544,1,7324387324480)]⟩,
   ⟨[31,225,290,578,548,1092,648],[],[(328,18,7320124863520),(1064,18,9510526726720),(1288,23,10618625139760)]⟩,
   ⟨[31,225,290,578,548,1092,769],[],[]⟩,
   ⟨[31,225,290,578,548,1092,776],[],[(1064,28,8419588256320),(1160,1,10610053035040)]⟩,
   ⟨[31,225,290,578,548,1092,1064],[],[(328,33,9304418632480),(392,0,9304402895920),(648,18,9510526726720),(776,28,8419588256320)]⟩,
   ⟨[31,225,290,578,548,1092,1160],[],[(328,0,7113985303360),(776,1,10610053035040)]⟩,
   ⟨[31,225,290,578,548,1092,1281],[],[]⟩,
   ⟨[31,225,290,578,548,1092,1288],[],[(648,23,10618625139760)]⟩,
   ⟨[31,225,290,578,548,1092,1537],[],[]⟩,
   ⟨[31,225,290,578,548,1092,1544],[],[(328,28,9514852103200),(392,1,7324387324480)]⟩,
   ⟨[31,225,290,578,548,1156,328],[],[(648,2,6225144132160),(1064,0,7178394088000),(1544,8,7324387324480)]⟩,
   ⟨[31,225,290,578,548,1156,392],[],[(1064,0,8145768366880),(1096,4,10490279445280),(1544,6,8424668607040)]⟩,
   ⟨[31,225,290,578,548,1156,648],[],[(328,2,6225144132160),(1064,13,9511030047280),(1096,2,10606293893920),(1288,20,10619128460320)]⟩,
   ⟨[31,225,290,578,548,1156,769],[],[]⟩]

set_option maxRecDepth 100000 in
private def b3pre6 : List E19Cert.Row :=
  [⟨[31,225,290,578,548,1156,776],[],[(1064,10,9446338150960),(1096,5,10614346957600)]⟩,
   ⟨[31,225,290,578,548,1156,1064],[],[(328,0,7178394088000),(392,0,8145768366880),(648,13,9511030047280),(776,10,9446338150960)]⟩,
   ⟨[31,225,290,578,548,1156,1096],[],[(392,4,10490279445280),(648,2,10606293893920),(776,5,10614346957600)]⟩,
   ⟨[31,225,290,578,548,1156,1281],[],[]⟩,
   ⟨[31,225,290,578,548,1156,1288],[],[(648,20,10619128460320)]⟩,
   ⟨[31,225,290,578,548,1156,1537],[],[]⟩,
   ⟨[31,225,290,578,548,1156,1544],[],[(328,8,7324387324480),(392,6,8424668607040)]⟩,
   ⟨[31,225,290,578,548,1284,328],[],[(648,21,7259978544160),(1064,28,9321531392800),(1160,8,7259978539840),(1544,31,9523408487200)]⟩,
   ⟨[31,225,290,578,548,1284,392],[],[(1064,10,8286445319200),(1096,11,8359489119280),(1544,12,9523392758320)]⟩,
   ⟨[31,225,290,578,548,1284,648],[],[(328,21,7259978544160),(1064,19,8350869832240),(1096,20,9523392750400)]⟩,
   ⟨[31,225,290,578,548,1284,769],[],[]⟩,
   ⟨[31,225,290,578,548,1284,776],[],[(1064,29,8290739237920),(1096,30,8359457662000),(1160,9,9459219899440)]⟩,
   ⟨[31,225,290,578,548,1284,1064],[],[(328,28,9321531392800),(392,10,8286445319200),(648,19,8350869832240),(776,29,8290739237920)]⟩,
   ⟨[31,225,290,578,548,1284,1096],[],[(392,11,8359489119280),(648,20,9523392750400),(776,30,8359457662000)]⟩,
   ⟨[31,225,290,578,548,1284,1160],[],[(328,8,7259978539840),(776,9,9459219899440)]⟩,
   ⟨[31,225,290,578,548,1284,1537],[],[]⟩,
   ⟨[31,225,290,578,548,1284,1544],[],[(328,31,9523408487200),(392,12,9523392758320)]⟩,
   ⟨[31,225,290,578,644,324,392],[],[(552,27,6225678910240),(1064,2,6161254392880),(1096,18,7191810622000),(1544,21,7324937830960)]⟩,
   ⟨[31,225,290,578,644,324,552],[],[(392,27,6225678910240),(1096,18,7320124867360),(1160,2,6225144128320),(1288,21,7259978548000)]⟩,
   ⟨[31,225,290,578,644,324,769],[],[]⟩,
   ⟨[31,225,290,578,644,324,776],[],[(1064,3,7259962811200),(1096,26,8424181015600),(1160,3,7325189481520)]⟩,
   ⟨[31,225,290,578,644,324,1064],[],[(392,2,6161254392880),(776,3,7259962811200)]⟩,
   ⟨[31,225,290,578,644,324,1096],[],[(392,18,7191810622000),(552,18,7320124867360),(776,26,8424181015600)]⟩,
   ⟨[31,225,290,578,644,324,1160],[],[(552,2,6225144128320),(776,3,7325189481520)]⟩,
   ⟨[31,225,290,578,644,324,1281],[],[]⟩,
   ⟨[31,225,290,578,644,324,1288],[],[(552,21,7259978548000)]⟩,
   ⟨[31,225,290,578,644,324,1537],[],[]⟩,
   ⟨[31,225,290,578,644,324,1544],[],[(392,21,7324937830960)]⟩,
   ⟨[31,225,290,578,644,1060,328],[],[(552,13,7320093401920),(1160,4,10619144188960),(1544,11,8423882179120)]⟩,
   ⟨[31,225,290,578,644,1060,392],[],[(552,18,7320596718640),(1096,16,10618892530720),(1544,17,8424133833280)]⟩,
   ⟨[31,225,290,578,644,1060,552],[],[(328,13,7320093401920),(392,18,7320596718640),(1096,18,9510526722880),(1160,13,9511030039600),(1288,19,8350869824560)]⟩,
   ⟨[31,225,290,578,644,1060,769],[],[]⟩,
   ⟨[31,225,290,578,644,1060,776],[],[(1096,17,10614315496480),(1160,11,10614567158560)]⟩,
   ⟨[31,225,290,578,644,1060,1096],[],[(392,16,10618892530720),(552,18,9510526722880),(776,17,10614315496480)]⟩,
   ⟨[31,225,290,578,644,1060,1160],[],[(328,4,10619144188960),(552,13,9511030039600),(776,11,10614567158560)]⟩,
   ⟨[31,225,290,578,644,1060,1281],[],[]⟩,
   ⟨[31,225,290,578,644,1060,1288],[],[(552,19,8350869824560)]⟩,
   ⟨[31,225,290,578,644,1060,1537],[],[]⟩,
   ⟨[31,225,290,578,644,1060,1544],[],[(328,11,8423882179120),(392,17,8424133833280)]⟩,
   ⟨[31,225,290,578,644,1092,328],[],[(552,13,7320124867360),(1064,0,9239994122800),(1160,0,8274696025120),(1544,10,8350932747040)]⟩]

set_option maxRecDepth 100000 in
private def b3pre7 : List E19Cert.Row :=
  [⟨[31,225,290,578,644,1092,392],[],[(552,2,6225663181360),(1064,4,11584977060400),(1544,5,8424684339760)]⟩,
   ⟨[31,225,290,578,644,1092,552],[],[(328,13,7320124867360),(392,2,6225663181360),(1160,2,10606293890080),(1288,20,9523392754240)]⟩,
   ⟨[31,225,290,578,644,1092,769],[],[]⟩,
   ⟨[31,225,290,578,644,1092,776],[],[(1064,6,10614315496480),(1160,8,10610587808800)]⟩,
   ⟨[31,225,290,578,644,1092,1064],[],[(328,0,9239994122800),(392,4,11584977060400),(776,6,10614315496480)]⟩,
   ⟨[31,225,290,578,644,1092,1160],[],[(328,0,8274696025120),(552,2,10606293890080),(776,8,10610587808800)]⟩,
   ⟨[31,225,290,578,644,1092,1281],[],[]⟩,
   ⟨[31,225,290,578,644,1092,1288],[],[(552,20,9523392754240)]⟩,
   ⟨[31,225,290,578,644,1092,1537],[],[]⟩,
   ⟨[31,225,290,578,644,1092,1544],[],[(328,10,8350932747040),(392,5,8424684339760)]⟩,
   ⟨[31,225,290,578,644,1284,328],[],[(552,15,7259978544160),(1064,1,7259978539840),(1160,6,8360259822400),(1544,12,9458983969840)]⟩,
   ⟨[31,225,290,578,644,1284,392],[],[(552,21,7260466127920),(1064,5,8360244094000),(1096,17,8359756505920),(1544,25,9523911799360)]⟩,
   ⟨[31,225,290,578,644,1284,552],[],[(328,15,7259978544160),(392,21,7260466127920),(1096,23,10618625147440),(1160,20,10619128464160)]⟩,
   ⟨[31,225,290,578,644,1284,769],[],[]⟩,
   ⟨[31,225,290,578,644,1284,776],[],[(1064,7,9459219899440),(1096,24,9458983969840),(1160,22,9459487286320)]⟩,
   ⟨[31,225,290,578,644,1284,1064],[],[(328,1,7259978539840),(392,5,8360244094000),(776,7,9459219899440)]⟩,
   ⟨[31,225,290,578,644,1284,1096],[],[(392,17,8359756505920),(552,23,10618625147440),(776,24,9458983969840)]⟩,
   ⟨[31,225,290,578,644,1284,1160],[],[(328,6,8360259822400),(552,20,10619128464160),(776,22,9459487286320)]⟩,
   ⟨[31,225,290,578,644,1284,1537],[],[]⟩,
   ⟨[31,225,290,578,644,1284,1544],[],[(328,12,9458983969840),(392,25,9523911799360)]⟩,
   ⟨[31,225,290,578,772,1060,328],[],[(552,32,7259962819120),(648,3,7259962815040),(1160,5,10421041968160),(1544,30,8423913636400)]⟩,
   ⟨[31,225,290,578,772,1060,392],[],[(552,26,8359709327920),(1096,17,10421073429280),(1544,24,9523392758320)]⟩,
   ⟨[31,225,290,578,772,1060,552],[],[(328,32,7259962819120),(392,26,8359709327920),(1096,28,8419588252480),(1160,10,9446338143280),(1288,29,8290739241760)]⟩,
   ⟨[31,225,290,578,772,1060,648],[],[(328,3,7259962815040),(1096,6,10614315500320),(1288,7,9459219907120)]⟩,
   ⟨[31,225,290,578,772,1060,1096],[],[(392,17,10421073429280),(552,28,8419588252480),(648,6,10614315500320)]⟩,
   ⟨[31,225,290,578,772,1060,1160],[],[(328,5,10421041968160),(552,10,9446338143280)]⟩,
   ⟨[31,225,290,578,772,1060,1281],[],[]⟩,
   ⟨[31,225,290,578,772,1060,1288],[],[(552,29,8290739241760),(648,7,9459219907120)]⟩,
   ⟨[31,225,290,578,772,1060,1537],[],[]⟩,
   ⟨[31,225,290,578,772,1060,1544],[],[(328,30,8423913636400),(392,24,9523392758320)]⟩,
   ⟨[31,225,290,578,772,1092,328],[],[(552,32,7324403057200),(648,26,8424181023280),(1064,28,8290786419520),(1160,10,9317567767600),(1544,29,8419635446560)]⟩,
   ⟨[31,225,290,578,772,1092,392],[],[(552,3,7324403053120),(1064,6,10421073429280),(1544,7,9523675873840)]⟩,
   ⟨[31,225,290,578,772,1092,552],[],[(328,32,7324403057200),(392,3,7324403053120),(1160,5,10614346953760),(1288,30,8359457669680)]⟩,
   ⟨[31,225,290,578,772,1092,648],[],[(328,26,8424181023280),(1064,17,10614315500320),(1288,24,9458983977520)]⟩,
   ⟨[31,225,290,578,772,1092,1064],[],[(328,28,8290786419520),(392,6,10421073429280),(648,17,10614315500320)]⟩,
   ⟨[31,225,290,578,772,1092,1160],[],[(328,10,9317567767600),(552,5,10614346953760)]⟩,
   ⟨[31,225,290,578,772,1092,1281],[],[]⟩,
   ⟨[31,225,290,578,772,1092,1288],[],[(552,30,8359457669680),(648,24,9458983977520)]⟩,
   ⟨[31,225,290,578,772,1092,1537],[],[]⟩,
   ⟨[31,225,290,578,772,1092,1544],[],[(328,29,8419635446560),(392,7,9523675873840)]⟩]

set_option maxRecDepth 100000 in
private def b3pre8 : List E19Cert.Row :=
  [⟨[31,225,290,578,772,1156,328],[],[(552,14,7324403057200),(648,3,7325189489200),(1064,1,10352339272480),(1544,9,9523675873840)]⟩,
   ⟨[31,225,290,578,772,1156,392],[],[(552,3,7260733522480),(1064,8,10352842588960),(1096,11,10421340812320),(1544,22,9523927532080)]⟩,
   ⟨[31,225,290,578,772,1156,552],[],[(328,14,7324403057200),(392,3,7260733522480),(1096,1,10610053038880),(1288,9,9459219907120)]⟩,
   ⟨[31,225,290,578,772,1156,648],[],[(328,3,7325189489200),(1064,11,10614567154720),(1096,8,10610587812640),(1288,22,9459487294000)]⟩,
   ⟨[31,225,290,578,772,1156,1064],[],[(328,1,10352339272480),(392,8,10352842588960),(648,11,10614567154720)]⟩,
   ⟨[31,225,290,578,772,1156,1096],[],[(392,11,10421340812320),(552,1,10610053038880),(648,8,10610587812640)]⟩,
   ⟨[31,225,290,578,772,1156,1281],[],[]⟩,
   ⟨[31,225,290,578,772,1156,1288],[],[(552,9,9459219907120),(648,22,9459487294000)]⟩,
   ⟨[31,225,290,578,772,1156,1537],[],[]⟩,
   ⟨[31,225,290,578,772,1156,1544],[],[(328,9,9523675873840),(392,22,9523927532080)]⟩,
   ⟨[31,225,290,578,1060,324,392],[],[(552,18,7191244387360),(1096,18,9252860146240),(1544,23,10489760392240)]⟩,
   ⟨[31,225,290,578,1060,324,552],[],[(392,18,7191244387360),(1096,33,9304418628640),(1160,0,7178394084160),(1288,28,9321531388960)]⟩,
   ⟨[31,225,290,578,1060,324,648],[],[(1096,0,9239994115120),(1288,1,7259978543680)]⟩,
   ⟨[31,225,290,578,1060,324,769],[],[]⟩,
   ⟨[31,225,290,578,1060,324,776],[],[(1096,28,8290786423360),(1160,1,10352339268640)]⟩,
   ⟨[31,225,290,578,1060,324,1096],[],[(392,18,9252860146240),(552,33,9304418628640),(648,0,9239994115120),(776,28,8290786423360)]⟩,
   ⟨[31,225,290,578,1060,324,1160],[],[(552,0,7178394084160),(776,1,10352339268640)]⟩,
   ⟨[31,225,290,578,1060,324,1281],[],[]⟩,
   ⟨[31,225,290,578,1060,324,1288],[],[(552,28,9321531388960),(648,1,7259978543680)]⟩,
   ⟨[31,225,290,578,1060,324,1537],[],[]⟩,
   ⟨[31,225,290,578,1060,324,1544],[],[(392,23,10489760392240)]⟩,
   ⟨[31,225,290,578,1060,388,328],[],[(552,13,7191244391200),(648,2,6161254400560),(1160,2,10284139885600),(1544,20,9458983973440)]⟩,
   ⟨[31,225,290,578,1060,388,552],[],[(328,13,7191244391200),(1096,0,9304402903600),(1160,0,8145768363040),(1288,10,8286445323040)]⟩,
   ⟨[31,225,290,578,1060,388,648],[],[(328,2,6161254400560),(1096,4,11649417298480),(1288,5,8360244101680)]⟩,
   ⟨[31,225,290,578,1060,388,769],[],[]⟩,
   ⟨[31,225,290,578,1060,388,776],[],[(1096,6,10421073425440),(1160,8,10352842585120)]⟩,
   ⟨[31,225,290,578,1060,388,1096],[],[(552,0,9304402903600),(648,4,11649417298480),(776,6,10421073425440)]⟩,
   ⟨[31,225,290,578,1060,388,1160],[],[(328,2,10284139885600),(552,0,8145768363040),(776,8,10352842585120)]⟩,
   ⟨[31,225,290,578,1060,388,1281],[],[]⟩,
   ⟨[31,225,290,578,1060,388,1288],[],[(552,10,8286445323040),(648,5,8360244101680)]⟩,
   ⟨[31,225,290,578,1060,388,1537],[],[]⟩,
   ⟨[31,225,290,578,1060,388,1544],[],[(328,20,9458983973440)]⟩,
   ⟨[31,225,290,578,1060,644,328],[],[(552,13,7320093401920),(1160,4,10619144188960),(1544,11,8423882179120)]⟩,
   ⟨[31,225,290,578,1060,644,392],[],[(552,18,7320596718640),(1096,16,10618892530720),(1544,17,8424133833280)]⟩,
   ⟨[31,225,290,578,1060,644,552],[],[(328,13,7320093401920),(392,18,7320596718640),(1096,18,9510526722880),(1160,13,9511030039600),(1288,19,8350869824560)]⟩,
   ⟨[31,225,290,578,1060,644,769],[],[]⟩,
   ⟨[31,225,290,578,1060,644,776],[],[(1096,17,10614315496480),(1160,11,10614567158560)]⟩,
   ⟨[31,225,290,578,1060,644,1096],[],[(392,16,10618892530720),(552,18,9510526722880),(776,17,10614315496480)]⟩,
   ⟨[31,225,290,578,1060,644,1160],[],[(328,4,10619144188960),(552,13,9511030039600),(776,11,10614567158560)]⟩,
   ⟨[31,225,290,578,1060,644,1281],[],[]⟩]

set_option maxRecDepth 100000 in
private def b3pre9 : List E19Cert.Row :=
  [⟨[31,225,290,578,1060,644,1288],[],[(552,19,8350869824560)]⟩,
   ⟨[31,225,290,578,1060,644,1537],[],[]⟩,
   ⟨[31,225,290,578,1060,644,1544],[],[(328,11,8423882179120),(392,17,8424133833280)]⟩,
   ⟨[31,225,290,578,1060,772,328],[],[(552,32,7259962819120),(648,3,7259962815040),(1160,5,10421041968160),(1544,30,8423913636400)]⟩,
   ⟨[31,225,290,578,1060,772,392],[],[(552,26,8359709327920),(1096,17,10421073429280),(1544,24,9523392758320)]⟩,
   ⟨[31,225,290,578,1060,772,552],[],[(328,32,7259962819120),(392,26,8359709327920),(1096,28,8419588252480),(1160,10,9446338143280),(1288,29,8290739241760)]⟩,
   ⟨[31,225,290,578,1060,772,648],[],[(328,3,7259962815040),(1096,6,10614315500320),(1288,7,9459219907120)]⟩,
   ⟨[31,225,290,578,1060,772,1096],[],[(392,17,10421073429280),(552,28,8419588252480),(648,6,10614315500320)]⟩,
   ⟨[31,225,290,578,1060,772,1160],[],[(328,5,10421041968160),(552,10,9446338143280)]⟩,
   ⟨[31,225,290,578,1060,772,1281],[],[]⟩,
   ⟨[31,225,290,578,1060,772,1288],[],[(552,29,8290739241760),(648,7,9459219907120)]⟩,
   ⟨[31,225,290,578,1060,772,1537],[],[]⟩,
   ⟨[31,225,290,578,1060,772,1544],[],[(328,30,8423913636400),(392,24,9523392758320)]⟩,
   ⟨[31,225,290,578,1092,388,328],[],[(552,13,7191275840320),(648,18,7191810614320),(1064,18,9252860142400),(1160,13,9253394916400),(1544,19,8286508229680)]⟩,
   ⟨[31,225,290,578,1092,388,552],[],[(328,13,7191275840320),(1160,4,10490279441440),(1288,11,8359489126960)]⟩,
   ⟨[31,225,290,578,1092,388,648],[],[(328,18,7191810614320),(1064,16,10618892534560),(1288,17,8359756509760)]⟩,
   ⟨[31,225,290,578,1092,388,769],[],[]⟩,
   ⟨[31,225,290,578,1092,388,776],[],[(1064,17,10421073425440),(1160,11,10421340816160)]⟩,
   ⟨[31,225,290,578,1092,388,1064],[],[(328,18,9252860142400),(648,16,10618892534560),(776,17,10421073425440)]⟩,
   ⟨[31,225,290,578,1092,388,1160],[],[(328,13,9253394916400),(552,4,10490279441440),(776,11,10421340816160)]⟩,
   ⟨[31,225,290,578,1092,388,1281],[],[]⟩,
   ⟨[31,225,290,578,1092,388,1288],[],[(552,11,8359489126960),(648,17,8359756509760)]⟩,
   ⟨[31,225,290,578,1092,388,1537],[],[]⟩,
   ⟨[31,225,290,578,1092,388,1544],[],[(328,19,8286508229680)]⟩,
   ⟨[31,225,290,578,1092,548,328],[],[(648,18,7320124863520),(1064,33,9304418632480),(1160,0,7113985303360),(1544,28,9514852103200)]⟩,
   ⟨[31,225,290,578,1092,548,392],[],[(1064,0,9304402895920),(1544,1,7324387324480)]⟩,
   ⟨[31,225,290,578,1092,548,648],[],[(328,18,7320124863520),(1064,18,9510526726720),(1288,23,10618625139760)]⟩,
   ⟨[31,225,290,578,1092,548,769],[],[]⟩,
   ⟨[31,225,290,578,1092,548,776],[],[(1064,28,8419588256320),(1160,1,10610053035040)]⟩,
   ⟨[31,225,290,578,1092,548,1064],[],[(328,33,9304418632480),(392,0,9304402895920),(648,18,9510526726720),(776,28,8419588256320)]⟩,
   ⟨[31,225,290,578,1092,548,1160],[],[(328,0,7113985303360),(776,1,10610053035040)]⟩,
   ⟨[31,225,290,578,1092,548,1281],[],[]⟩,
   ⟨[31,225,290,578,1092,548,1288],[],[(648,23,10618625139760)]⟩,
   ⟨[31,225,290,578,1092,548,1537],[],[]⟩,
   ⟨[31,225,290,578,1092,548,1544],[],[(328,28,9514852103200),(392,1,7324387324480)]⟩,
   ⟨[31,225,290,578,1092,644,328],[],[(552,13,7320124867360),(1064,0,9239994122800),(1160,0,8274696025120),(1544,10,8350932747040)]⟩,
   ⟨[31,225,290,578,1092,644,392],[],[(552,2,6225663181360),(1064,4,11584977060400),(1544,5,8424684339760)]⟩,
   ⟨[31,225,290,578,1092,644,552],[],[(328,13,7320124867360),(392,2,6225663181360),(1160,2,10606293890080),(1288,20,9523392754240)]⟩,
   ⟨[31,225,290,578,1092,644,769],[],[]⟩,
   ⟨[31,225,290,578,1092,644,776],[],[(1064,6,10614315496480),(1160,8,10610587808800)]⟩]

set_option maxRecDepth 100000 in
private def b3pre10 : List E19Cert.Row :=
  [⟨[31,225,290,578,1092,644,1064],[],[(328,0,9239994122800),(392,4,11584977060400),(776,6,10614315496480)]⟩,
   ⟨[31,225,290,578,1092,644,1160],[],[(328,0,8274696025120),(552,2,10606293890080),(776,8,10610587808800)]⟩,
   ⟨[31,225,290,578,1092,644,1281],[],[]⟩,
   ⟨[31,225,290,578,1092,644,1288],[],[(552,20,9523392754240)]⟩,
   ⟨[31,225,290,578,1092,644,1537],[],[]⟩,
   ⟨[31,225,290,578,1092,644,1544],[],[(328,10,8350932747040),(392,5,8424684339760)]⟩,
   ⟨[31,225,290,578,1092,772,328],[],[(552,32,7324403057200),(648,26,8424181023280),(1064,28,8290786419520),(1160,10,9317567767600),(1544,29,8419635446560)]⟩,
   ⟨[31,225,290,578,1092,772,392],[],[(552,3,7324403053120),(1064,6,10421073429280),(1544,7,9523675873840)]⟩,
   ⟨[31,225,290,578,1092,772,552],[],[(328,32,7324403057200),(392,3,7324403053120),(1160,5,10614346953760),(1288,30,8359457669680)]⟩,
   ⟨[31,225,290,578,1092,772,648],[],[(328,26,8424181023280),(1064,17,10614315500320),(1288,24,9458983977520)]⟩,
   ⟨[31,225,290,578,1092,772,1064],[],[(328,28,8290786419520),(392,6,10421073429280),(648,17,10614315500320)]⟩,
   ⟨[31,225,290,578,1092,772,1160],[],[(328,10,9317567767600),(552,5,10614346953760)]⟩,
   ⟨[31,225,290,578,1092,772,1281],[],[]⟩,
   ⟨[31,225,290,578,1092,772,1288],[],[(552,30,8359457669680),(648,24,9458983977520)]⟩,
   ⟨[31,225,290,578,1092,772,1537],[],[]⟩,
   ⟨[31,225,290,578,1092,772,1544],[],[(328,29,8419635446560),(392,7,9523675873840)]⟩,
   ⟨[31,225,290,578,1156,324,392],[],[(552,2,6160735351360),(1064,2,10284139889440),(1096,13,9253394924080),(1544,20,10490295170080)]⟩,
   ⟨[31,225,290,578,1156,324,552],[],[(392,2,6160735351360),(1096,0,7113985307200),(1288,8,7259978543680)]⟩,
   ⟨[31,225,290,578,1156,324,648],[],[(1064,4,10619144192800),(1096,0,8274696028960),(1288,6,8360259826240)]⟩,
   ⟨[31,225,290,578,1156,324,769],[],[]⟩,
   ⟨[31,225,290,578,1156,324,776],[],[(1064,5,10421041972000),(1096,10,9317567775280)]⟩,
   ⟨[31,225,290,578,1156,324,1064],[],[(392,2,10284139889440),(648,4,10619144192800),(776,5,10421041972000)]⟩,
   ⟨[31,225,290,578,1156,324,1096],[],[(392,13,9253394924080),(552,0,7113985307200),(648,0,8274696028960),(776,10,9317567775280)]⟩,
   ⟨[31,225,290,578,1156,324,1281],[],[]⟩,
   ⟨[31,225,290,578,1156,324,1288],[],[(552,8,7259978543680),(648,6,8360259826240)]⟩,
   ⟨[31,225,290,578,1156,324,1537],[],[]⟩,
   ⟨[31,225,290,578,1156,324,1544],[],[(392,20,10490295170080)]⟩,
   ⟨[31,225,290,578,1156,548,328],[],[(648,2,6225144132160),(1064,0,7178394088000),(1544,8,7324387324480)]⟩,
   ⟨[31,225,290,578,1156,548,392],[],[(1064,0,8145768366880),(1096,4,10490279445280),(1544,6,8424668607040)]⟩,
   ⟨[31,225,290,578,1156,548,648],[],[(328,2,6225144132160),(1064,13,9511030047280),(1096,2,10606293893920),(1288,20,10619128460320)]⟩,
   ⟨[31,225,290,578,1156,548,769],[],[]⟩,
   ⟨[31,225,290,578,1156,548,776],[],[(1064,10,9446338150960),(1096,5,10614346957600)]⟩,
   ⟨[31,225,290,578,1156,548,1064],[],[(328,0,7178394088000),(392,0,8145768366880),(648,13,9511030047280),(776,10,9446338150960)]⟩,
   ⟨[31,225,290,578,1156,548,1096],[],[(392,4,10490279445280),(648,2,10606293893920),(776,5,10614346957600)]⟩,
   ⟨[31,225,290,578,1156,548,1281],[],[]⟩,
   ⟨[31,225,290,578,1156,548,1288],[],[(648,20,10619128460320)]⟩,
   ⟨[31,225,290,578,1156,548,1537],[],[]⟩,
   ⟨[31,225,290,578,1156,548,1544],[],[(328,8,7324387324480),(392,6,8424668607040)]⟩,
   ⟨[31,225,290,578,1156,772,328],[],[(552,14,7324403057200),(648,3,7325189489200),(1064,1,10352339272480),(1544,9,9523675873840)]⟩,
   ⟨[31,225,290,578,1156,772,392],[],[(552,3,7260733522480),(1064,8,10352842588960),(1096,11,10421340812320),(1544,22,9523927532080)]⟩]

set_option maxRecDepth 100000 in
private def b3pre11 : List E19Cert.Row :=
  [⟨[31,225,290,578,1156,772,552],[],[(328,14,7324403057200),(392,3,7260733522480),(1096,1,10610053038880),(1288,9,9459219907120)]⟩,
   ⟨[31,225,290,578,1156,772,648],[],[(328,3,7325189489200),(1064,11,10614567154720),(1096,8,10610587812640),(1288,22,9459487294000)]⟩,
   ⟨[31,225,290,578,1156,772,1064],[],[(328,1,10352339272480),(392,8,10352842588960),(648,11,10614567154720)]⟩,
   ⟨[31,225,290,578,1156,772,1096],[],[(392,11,10421340812320),(552,1,10610053038880),(648,8,10610587812640)]⟩,
   ⟨[31,225,290,578,1156,772,1281],[],[]⟩,
   ⟨[31,225,290,578,1156,772,1288],[],[(552,9,9459219907120),(648,22,9459487294000)]⟩,
   ⟨[31,225,290,578,1156,772,1537],[],[]⟩,
   ⟨[31,225,290,578,1156,772,1544],[],[(328,9,9523675873840),(392,22,9523927532080)]⟩,
   ⟨[31,225,290,578,1284,548,328],[],[(648,21,7259978544160),(1064,28,9321531392800),(1160,8,7259978539840),(1544,31,9523408487200)]⟩,
   ⟨[31,225,290,578,1284,548,392],[],[(1064,10,8286445319200),(1096,11,8359489119280),(1544,12,9523392758320)]⟩,
   ⟨[31,225,290,578,1284,548,648],[],[(328,21,7259978544160),(1064,19,8350869832240),(1096,20,9523392750400)]⟩,
   ⟨[31,225,290,578,1284,548,769],[],[]⟩,
   ⟨[31,225,290,578,1284,548,776],[],[(1064,29,8290739237920),(1096,30,8359457662000),(1160,9,9459219899440)]⟩,
   ⟨[31,225,290,578,1284,548,1064],[],[(328,28,9321531392800),(392,10,8286445319200),(648,19,8350869832240),(776,29,8290739237920)]⟩,
   ⟨[31,225,290,578,1284,548,1096],[],[(392,11,8359489119280),(648,20,9523392750400),(776,30,8359457662000)]⟩,
   ⟨[31,225,290,578,1284,548,1160],[],[(328,8,7259978539840),(776,9,9459219899440)]⟩,
   ⟨[31,225,290,578,1284,548,1537],[],[]⟩,
   ⟨[31,225,290,578,1284,548,1544],[],[(328,31,9523408487200),(392,12,9523392758320)]⟩,
   ⟨[31,225,290,578,1284,644,328],[],[(552,15,7259978544160),(1064,1,7259978539840),(1160,6,8360259822400),(1544,12,9458983969840)]⟩,
   ⟨[31,225,290,578,1284,644,392],[],[(552,21,7260466127920),(1064,5,8360244094000),(1096,17,8359756505920),(1544,25,9523911799360)]⟩,
   ⟨[31,225,290,578,1284,644,552],[],[(328,15,7259978544160),(392,21,7260466127920),(1096,23,10618625147440),(1160,20,10619128464160)]⟩,
   ⟨[31,225,290,578,1284,644,769],[],[]⟩,
   ⟨[31,225,290,578,1284,644,776],[],[(1064,7,9459219899440),(1096,24,9458983969840),(1160,22,9459487286320)]⟩,
   ⟨[31,225,290,578,1284,644,1064],[],[(328,1,7259978539840),(392,5,8360244094000),(776,7,9459219899440)]⟩,
   ⟨[31,225,290,578,1284,644,1096],[],[(392,17,8359756505920),(552,23,10618625147440),(776,24,9458983969840)]⟩,
   ⟨[31,225,290,578,1284,644,1160],[],[(328,6,8360259822400),(552,20,10619128464160),(776,22,9459487286320)]⟩,
   ⟨[31,225,290,578,1284,644,1537],[],[]⟩,
   ⟨[31,225,290,578,1284,644,1544],[],[(328,12,9458983969840),(392,25,9523911799360)]⟩,
   ⟨[31,225,290,578,1540,324,392],[],[(552,21,7324387324960),(1064,20,9458983969600),(1096,19,8286508237360)]⟩,
   ⟨[31,225,290,578,1540,324,552],[],[(392,21,7324387324960),(1096,28,9514852107040),(1160,8,7324387320640),(1288,31,9523408483360)]⟩,
   ⟨[31,225,290,578,1540,324,648],[],[(1064,11,8423882171440),(1096,10,8350932743200),(1288,12,9458983977520)]⟩,
   ⟨[31,225,290,578,1540,324,769],[],[]⟩,
   ⟨[31,225,290,578,1540,324,776],[],[(1064,30,8423913628720),(1096,29,8419635442720),(1160,9,9523675866160)]⟩,
   ⟨[31,225,290,578,1540,324,1064],[],[(392,20,9458983969600),(648,11,8423882171440),(776,30,8423913628720)]⟩,
   ⟨[31,225,290,578,1540,324,1096],[],[(392,19,8286508237360),(552,28,9514852107040),(648,10,8350932743200),(776,29,8419635442720)]⟩,
   ⟨[31,225,290,578,1540,324,1160],[],[(552,8,7324387320640),(776,9,9523675866160)]⟩,
   ⟨[31,225,290,578,1540,324,1281],[],[]⟩,
   ⟨[31,225,290,578,1540,324,1288],[],[(552,31,9523408483360),(648,12,9458983977520)]⟩,
   ⟨[31,225,290,578,1540,388,328],[],[(552,15,7324387324960),(648,21,7324937823280),(1064,23,10489760399920),(1160,20,10490295173920)]⟩,
   ⟨[31,225,290,578,1540,388,552],[],[(328,15,7324387324960),(1096,1,7324387320640),(1160,6,8424668603200),(1288,12,9523392750640)]⟩]

set_option maxRecDepth 100000 in
private def b3pre12 : List E19Cert.Row :=
  [⟨[31,225,290,578,1540,388,648],[],[(328,21,7324937823280),(1064,17,8424133829440),(1096,5,8424684332080),(1288,25,9523911795520)]⟩,
   ⟨[31,225,290,578,1540,388,769],[],[]⟩,
   ⟨[31,225,290,578,1540,388,776],[],[(1064,24,9523392750640),(1096,7,9523675866160),(1160,22,9523927524400)]⟩,
   ⟨[31,225,290,578,1540,388,1064],[],[(328,23,10489760399920),(648,17,8424133829440),(776,24,9523392750640)]⟩,
   ⟨[31,225,290,578,1540,388,1096],[],[(552,1,7324387320640),(648,5,8424684332080),(776,7,9523675866160)]⟩,
   ⟨[31,225,290,578,1540,388,1160],[],[(328,20,10490295173920),(552,6,8424668603200),(776,22,9523927524400)]⟩,
   ⟨[31,225,290,578,1540,388,1281],[],[]⟩,
   ⟨[31,225,290,578,1540,388,1288],[],[(552,12,9523392750640),(648,25,9523911795520)]⟩,
   ⟨[31,225,290,1538,324,548,392],[],[(584,21,7324403053120),(1064,19,8286445323040),(1096,20,9458968241200)]⟩,
   ⟨[31,225,290,1538,324,548,584],[],[(392,21,7324403053120),(1064,28,9514804920880),(1160,8,7324403049520),(1288,31,9523392754240)]⟩,
   ⟨[31,225,290,1538,324,548,648],[],[(1064,10,8350869828160),(1096,11,8423913628480),(1288,12,9458968249120)]⟩,
   ⟨[31,225,290,1538,324,548,769],[],[]⟩,
   ⟨[31,225,290,1538,324,548,776],[],[(1064,29,8419588256320),(1096,30,8423882171200),(1160,9,9523644408640)]⟩,
   ⟨[31,225,290,1538,324,548,1064],[],[(392,19,8286445323040),(584,28,9514804920880),(648,10,8350869828160),(776,29,8419588256320)]⟩,
   ⟨[31,225,290,1538,324,548,1096],[],[(392,20,9458968241200),(648,11,8423913628480),(776,30,8423882171200)]⟩,
   ⟨[31,225,290,1538,324,548,1160],[],[(584,8,7324403049520),(776,9,9523644408640)]⟩,
   ⟨[31,225,290,1538,324,548,1281],[],[]⟩,
   ⟨[31,225,290,1538,324,548,1288],[],[(584,31,9523392754240),(648,12,9458968249120)]⟩,
   ⟨[31,225,290,1538,324,644,392],[],[(552,21,7325158024000),(584,15,7324937826880),(1064,20,10490012058160),(1096,23,10490043515680)]⟩,
   ⟨[31,225,290,1538,324,644,552],[],[(392,21,7325158024000),(1096,17,8423913628720),(1160,5,8424133829440),(1288,25,9523392750640)]⟩,
   ⟨[31,225,290,1538,324,644,584],[],[(392,15,7324937826880),(1064,6,8423882171440),(1160,1,7324937823280),(1288,12,9523675865920)]⟩,
   ⟨[31,225,290,1538,324,644,769],[],[]⟩,
   ⟨[31,225,290,1538,324,644,776],[],[(1064,22,9523644408640),(1096,24,9523675865920),(1160,7,9523911795520)]⟩,
   ⟨[31,225,290,1538,324,644,1064],[],[(392,20,10490012058160),(584,6,8423882171440),(776,22,9523644408640)]⟩,
   ⟨[31,225,290,1538,324,644,1096],[],[(392,23,10490043515680),(552,17,8423913628720),(776,24,9523675865920)]⟩,
   ⟨[31,225,290,1538,324,644,1160],[],[(552,5,8424133829440),(584,1,7324937823280),(776,7,9523911795520)]⟩,
   ⟨[31,225,290,1538,324,644,1281],[],[]⟩,
   ⟨[31,225,290,1538,324,644,1288],[],[(552,25,9523392750640),(584,12,9523675865920)]⟩,
   ⟨[31,225,290,1538,548,324,392],[],[(584,21,7324403053120),(1064,19,8286445323040),(1096,20,9458968241200)]⟩,
   ⟨[31,225,290,1538,548,324,584],[],[(392,21,7324403053120),(1064,28,9514804920880),(1160,8,7324403049520),(1288,31,9523392754240)]⟩,
   ⟨[31,225,290,1538,548,324,648],[],[(1064,10,8350869828160),(1096,11,8423913628480),(1288,12,9458968249120)]⟩,
   ⟨[31,225,290,1538,548,324,769],[],[]⟩,
   ⟨[31,225,290,1538,548,324,776],[],[(1064,29,8419588256320),(1096,30,8423882171200),(1160,9,9523644408640)]⟩,
   ⟨[31,225,290,1538,548,324,1064],[],[(392,19,8286445323040),(584,28,9514804920880),(648,10,8350869828160),(776,29,8419588256320)]⟩,
   ⟨[31,225,290,1538,548,324,1096],[],[(392,20,9458968241200),(648,11,8423913628480),(776,30,8423882171200)]⟩,
   ⟨[31,225,290,1538,548,324,1160],[],[(584,8,7324403049520),(776,9,9523644408640)]⟩,
   ⟨[31,225,290,1538,548,324,1281],[],[]⟩,
   ⟨[31,225,290,1538,548,324,1288],[],[(584,31,9523392754240),(648,12,9458968249120)]⟩,
   ⟨[31,225,290,1538,548,1092,328],[],[(648,17,8423913636400),(1064,28,11576389215280),(1160,6,11516258632240)]⟩,
   ⟨[31,225,290,1538,548,1092,392],[],[(584,5,8423882175040),(1064,10,10412705784640)]⟩]

set_option maxRecDepth 100000 in
private def b3pre13 : List E19Cert.Row :=
  [⟨[31,225,290,1538,548,1092,584],[],[(392,5,8423882175040),(1064,32,10610037310240),(1160,3,10610037306400),(1288,30,11645139108640)]⟩,
   ⟨[31,225,290,1538,548,1092,648],[],[(328,17,8423913636400),(1064,26,10614567158560),(1288,24,11649401570080)]⟩,
   ⟨[31,225,290,1538,548,1092,769],[],[]⟩,
   ⟨[31,225,290,1538,548,1092,776],[],[(1064,29,9514804920880),(1160,7,10618861077280)]⟩,
   ⟨[31,225,290,1538,548,1092,1064],[],[(328,28,11576389215280),(392,10,10412705784640),(584,32,10610037310240),(648,26,10614567158560),(776,29,9514804920880)]⟩,
   ⟨[31,225,290,1538,548,1092,1160],[],[(328,6,11516258632240),(584,3,10610037306400),(776,7,10618861077280)]⟩,
   ⟨[31,225,290,1538,548,1092,1281],[],[]⟩,
   ⟨[31,225,290,1538,548,1092,1288],[],[(584,30,11645139108640),(648,24,11649401570080)]⟩,
   ⟨[31,225,290,1538,548,1284,328],[],[(648,25,9523392758320),(1064,29,11511964705600),(1160,22,11585228714560)]⟩,
   ⟨[31,225,290,1538,548,1284,584],[],[(392,25,9523644416560),(1064,29,11576389215280),(1160,22,11649653224480)]⟩,
   ⟨[31,225,290,1538,548,1284,769],[],[]⟩,
   ⟨[31,225,290,1538,548,1284,776],[],[(1064,35,10490012058400),(1096,34,9523392750640),(1160,34,9523644408880)]⟩,
   ⟨[31,225,290,1538,548,1284,1064],[],[(328,29,11511964705600),(392,29,11512216363840),(584,29,11576389215280),(648,29,11576640873520),(776,35,10490012058400)]⟩,
   ⟨[31,225,290,1538,548,1284,1096],[],[(392,22,11584977056320),(648,22,11649401566240),(776,34,9523392750640)]⟩,
   ⟨[31,225,290,1538,580,388,328],[],[(552,21,7324403049280),(648,15,7325189485120),(1064,20,10489760399920),(1160,23,10490295173920)]⟩,
   ⟨[31,225,290,1538,580,388,552],[],[(328,21,7324403049280),(1096,5,8423882171200),(1160,17,8424668603440),(1288,25,9523644408880)]⟩,
   ⟨[31,225,290,1538,580,388,648],[],[(328,15,7325189485120),(1064,6,8424133829680),(1096,1,7325189481520),(1288,12,9523927524160)]⟩,
   ⟨[31,225,290,1538,580,388,769],[],[]⟩,
   ⟨[31,225,290,1538,580,388,776],[],[(1064,22,9523392750400),(1096,7,9523408479040),(1160,24,9523927524160)]⟩,
   ⟨[31,225,290,1538,580,388,1064],[],[(328,20,10489760399920),(648,6,8424133829680),(776,22,9523392750400)]⟩,
   ⟨[31,225,290,1538,580,388,1096],[],[(552,5,8423882171200),(648,1,7325189481520),(776,7,9523408479040)]⟩,
   ⟨[31,225,290,1538,580,388,1160],[],[(328,23,10490295173920),(552,17,8424668603440),(776,24,9523927524160)]⟩,
   ⟨[31,225,290,1538,580,388,1281],[],[]⟩,
   ⟨[31,225,290,1538,580,388,1288],[],[(552,25,9523644408880),(648,12,9523927524160)]⟩,
   ⟨[31,225,290,1538,580,1060,328],[],[(552,28,9514804913200),(648,6,8423882179120),(1160,17,11516290089520)]⟩,
   ⟨[31,225,290,1538,580,1060,392],[],[(552,10,8351121482560),(1096,5,11516258628160)]⟩,
   ⟨[31,225,290,1538,580,1060,552],[],[(328,28,9514804913200),(392,10,8351121482560),(1096,32,11640829461280),(1160,26,11645359309600),(1288,29,11576389222960)]⟩,
   ⟨[31,225,290,1538,580,1060,648],[],[(328,6,8423882179120),(1096,3,11640829457440),(1288,7,11649653228320)]⟩,
   ⟨[31,225,290,1538,580,1060,769],[],[]⟩,
   ⟨[31,225,290,1538,580,1060,776],[],[(1096,30,10614346957600),(1160,24,10618609419040)]⟩,
   ⟨[31,225,290,1538,580,1060,1096],[],[(392,5,11516258628160),(552,32,11640829461280),(648,3,11640829457440),(776,30,10614346957600)]⟩,
   ⟨[31,225,290,1538,580,1060,1160],[],[(328,17,11516290089520),(552,26,11645359309600),(776,24,10618609419040)]⟩,
   ⟨[31,225,290,1538,580,1060,1281],[],[]⟩,
   ⟨[31,225,290,1538,580,1060,1288],[],[(552,29,11576389222960),(648,7,11649653228320)]⟩,
   ⟨[31,225,290,1538,580,1156,328],[],[(552,8,7324403057200),(648,1,7324937830960),(1064,11,11516290085440)]⟩,
   ⟨[31,225,290,1538,580,1156,392],[],[(552,11,8424668607040),(1064,8,11448326636080),(1096,1,11448358093360)]⟩,
   ⟨[31,225,290,1538,580,1156,552],[],[(328,8,7324403057200),(392,11,8424668607040),(1096,3,10610037310240),(1288,22,11649653228320)]⟩,
   ⟨[31,225,290,1538,580,1156,648],[],[(328,1,7324937830960),(1064,3,11641332777760),(1096,14,11641631621920),(1288,9,11649920615200)]⟩,
   ⟨[31,225,290,1538,580,1156,769],[],[]⟩,
   ⟨[31,225,290,1538,580,1156,776],[],[(1064,22,10618609419040),(1096,9,10618625147680)]⟩]

set_option maxRecDepth 100000 in
private def b3pre14 : List E19Cert.Row :=
  [⟨[31,225,290,1538,580,1156,1064],[],[(328,11,11516290085440),(392,8,11448326636080),(648,3,11641332777760),(776,22,10618609419040)]⟩,
   ⟨[31,225,290,1538,580,1156,1096],[],[(392,1,11448358093360),(552,3,10610037310240),(648,14,11641631621920),(776,9,10618625147680)]⟩,
   ⟨[31,225,290,1538,580,1156,1281],[],[]⟩,
   ⟨[31,225,290,1538,580,1156,1288],[],[(552,22,11649653228320),(648,9,11649920615200)]⟩,
   ⟨[31,225,290,1538,580,1284,328],[],[(552,31,9523392750400),(648,12,9523675869760),(1064,30,11516258628160),(1160,24,11585260171840)]⟩,
   ⟨[31,225,290,1538,580,1284,392],[],[(552,12,9459219903520),(1064,9,11584977056320),(1096,7,11584992784960)]⟩,
   ⟨[31,225,290,1538,580,1284,552],[],[(328,31,9523392750400),(392,12,9459219903520),(1096,30,11645139104800),(1160,24,11649653224480)]⟩,
   ⟨[31,225,290,1538,580,1284,648],[],[(328,12,9523675869760),(1064,7,11649401566240),(1096,9,11649417294880)]⟩,
   ⟨[31,225,290,1538,580,1284,769],[],[]⟩,
   ⟨[31,225,290,1538,580,1284,776],[],[(1064,34,11584977060400),(1096,34,11649417298720),(1160,36,11649936343840)]⟩,
   ⟨[31,225,290,1538,580,1284,1064],[],[(328,30,11516258628160),(392,9,11584977056320),(648,7,11649401566240),(776,34,11584977060400)]⟩,
   ⟨[31,225,290,1538,580,1284,1096],[],[(392,7,11584992784960),(552,30,11645139104800),(648,9,11649417294880),(776,34,11649417298720)]⟩,
   ⟨[31,225,290,1538,580,1284,1160],[],[(328,24,11585260171840),(552,24,11649653224480),(776,36,11649936343840)]⟩,
   ⟨[31,225,290,1538,772,1060,328],[],[(552,29,8419588252480),(648,22,9523644412480),(1160,25,11584977060400)]⟩,
   ⟨[31,225,290,1538,772,1060,552],[],[(328,29,8419588252480),(392,29,8419839910720),(1096,29,9514804913200),(1160,29,9515056571440),(1288,35,9459219907360)]⟩,
   ⟨[31,225,290,1538,772,1060,584],[],[(392,22,9523392754240),(1160,22,10618609415200),(1288,34,11584977052720)]⟩,
   ⟨[31,225,290,1538,772,1060,1096],[],[(392,25,11585228718640),(552,29,9514804913200),(648,22,10618861073440)]⟩,
   ⟨[31,225,290,1538,772,1060,1281],[],[]⟩,
   ⟨[31,225,290,1538,772,1060,1288],[],[(552,35,9459219907360),(584,34,11584977052720),(648,34,11585228710960)]⟩,
   ⟨[31,225,290,1538,772,1092,328],[],[(552,30,8423882175040),(648,24,9523675869760),(1064,31,11584977052480),(1160,12,11585260171840)]⟩,
   ⟨[31,225,290,1538,772,1092,392],[],[(552,9,9523392754240),(584,7,9523408482880),(1064,12,10490012054560)]⟩,
   ⟨[31,225,290,1538,772,1092,552],[],[(328,30,8423882175040),(392,9,9523392754240),(1160,7,10618609415200),(1288,34,9523392758320)]⟩,
   ⟨[31,225,290,1538,772,1092,584],[],[(392,7,9523408482880),(1064,30,10614346953760),(1160,9,10618625143840),(1288,34,10618625147680)]⟩,
   ⟨[31,225,290,1538,772,1092,648],[],[(328,24,9523675869760),(1064,24,10618861073440),(1288,36,10619144192800)]⟩,
   ⟨[31,225,290,1538,772,1092,1064],[],[(328,31,11584977052480),(392,12,10490012054560),(584,30,10614346953760),(648,24,10618861073440)]⟩,
   ⟨[31,225,290,1538,772,1092,1160],[],[(328,12,11585260171840),(552,7,10618609415200),(584,9,10618625143840)]⟩,
   ⟨[31,225,290,1538,772,1092,1281],[],[]⟩,
   ⟨[31,225,290,1538,772,1092,1288],[],[(552,34,9523392758320),(584,34,10618625147680),(648,36,10619144192800)]⟩,
   ⟨[31,225,770,1058,292,580,328],[],[(552,32,7259962819360),(648,3,7259962815520),(1160,5,10421041967680),(1544,30,8423913636640)]⟩,
   ⟨[31,225,770,1058,292,580,392],[],[(552,26,8359709328160),(1096,17,10421073429040),(1544,24,9523392758560)]⟩,
   ⟨[31,225,770,1058,292,580,552],[],[(328,32,7259962819360),(392,26,8359709328160),(1096,28,8419588252720),(1160,10,9446338143040),(1288,29,8290739241520)]⟩,
   ⟨[31,225,770,1058,292,580,648],[],[(328,3,7259962815520),(1096,6,10614315500080),(1288,7,9459219907360)]⟩,
   ⟨[31,225,770,1058,292,580,1096],[],[(392,17,10421073429040),(552,28,8419588252720),(648,6,10614315500080)]⟩,
   ⟨[31,225,770,1058,292,580,1160],[],[(328,5,10421041967680),(552,10,9446338143040)]⟩,
   ⟨[31,225,770,1058,292,580,1281],[],[]⟩,
   ⟨[31,225,770,1058,292,580,1288],[],[(552,29,8290739241520),(648,7,9459219907360)]⟩,
   ⟨[31,225,770,1058,292,580,1537],[],[]⟩,
   ⟨[31,225,770,1058,292,580,1544],[],[(328,30,8423913636640),(392,24,9523392758560)]⟩,
   ⟨[31,225,770,1058,292,1092,328],[],[(552,28,8290739241520),(648,8,10352354993200),(1160,21,10352354996800),(1544,31,11584992789040)]⟩,
   ⟨[31,225,770,1058,292,1092,392],[],[(552,10,9317237469760),(584,11,10421073421120),(1544,12,11584977060640)]⟩]

set_option maxRecDepth 100000 in
private def b3pre15 : List E19Cert.Row :=
  [⟨[31,225,770,1058,292,1092,552],[],[(328,28,8290739241520),(392,10,9317237469760),(1160,19,10412454134560),(1288,29,9321531388480)]⟩,
   ⟨[31,225,770,1058,292,1092,584],[],[(392,11,10421073421120),(1160,20,11584977052720),(1288,30,10421041963840)]⟩,
   ⟨[31,225,770,1058,292,1092,648],[],[(328,8,10352354993200),(1288,9,10490012050240)]⟩,
   ⟨[31,225,770,1058,292,1092,1160],[],[(328,21,10352354996800),(552,19,10412454134560),(584,20,11584977052720)]⟩,
   ⟨[31,225,770,1058,292,1092,1281],[],[]⟩,
   ⟨[31,225,770,1058,292,1092,1288],[],[(552,29,9321531388480),(584,30,10421041963840),(648,9,10490012050240)]⟩,
   ⟨[31,225,770,1058,292,1092,1537],[],[]⟩,
   ⟨[31,225,770,1058,292,1092,1544],[],[(328,31,11584992789040),(392,12,11584977060640)]⟩,
   ⟨[31,225,770,1058,292,1540,328],[],[(552,29,8419588252720),(648,22,9523644412960),(1160,25,11584977060640)]⟩,
   ⟨[31,225,770,1058,292,1540,552],[],[(328,29,8419588252720),(392,29,8419839910960),(1096,29,9514804912960),(1160,29,9515056571200),(1288,35,11649653228320)]⟩,
   ⟨[31,225,770,1058,292,1540,584],[],[(392,22,9523392754720),(1160,22,10618609414720),(1288,34,10489760392240)]⟩,
   ⟨[31,225,770,1058,292,1540,1096],[],[(392,25,11585228718880),(552,29,9514804912960),(648,22,10618861072960)]⟩,
   ⟨[31,225,770,1058,292,1540,1281],[],[]⟩,
   ⟨[31,225,770,1058,292,1540,1288],[],[(552,35,11649653228320),(584,34,10489760392240),(648,34,10490012050480)]⟩,
   ⟨[31,225,770,1058,324,548,296],[],[(584,32,7324387328800),(648,26,8424133837600),(1096,28,8290739233840),(1160,10,9317489124160),(1544,29,8419588260400)]⟩,
   ⟨[31,225,770,1058,324,548,392],[],[(584,3,7324387324960),(1096,6,10421041971760),(1544,7,9523644416800)]⟩,
   ⟨[31,225,770,1058,324,548,584],[],[(296,32,7324387328800),(392,3,7324387324960),(1160,5,10614315496000),(1288,30,8359489127200)]⟩,
   ⟨[31,225,770,1058,324,548,648],[],[(296,26,8424133837600),(1096,17,10614346957360),(1288,24,9458968249120)]⟩,
   ⟨[31,225,770,1058,324,548,1096],[],[(296,28,8290739233840),(392,6,10421041971760),(648,17,10614346957360)]⟩,
   ⟨[31,225,770,1058,324,548,1160],[],[(296,10,9317489124160),(584,5,10614315496000)]⟩,
   ⟨[31,225,770,1058,324,548,1281],[],[]⟩,
   ⟨[31,225,770,1058,324,548,1288],[],[(584,30,8359489127200),(648,24,9458968249120)]⟩,
   ⟨[31,225,770,1058,324,548,1537],[],[]⟩,
   ⟨[31,225,770,1058,324,548,1544],[],[(296,29,8419588260400),(392,7,9523644416800)]⟩,
   ⟨[31,225,770,1058,324,644,296],[],[(584,3,7259962819360),(1096,8,10352355000880),(1160,11,10421828399680),(1544,22,9523644416800)]⟩,
   ⟨[31,225,770,1058,324,644,392],[],[(552,3,7324890645280),(584,14,7325189489440),(1096,1,10352889774640),(1544,9,9523911803680)]⟩,
   ⟨[31,225,770,1058,324,644,552],[],[(392,3,7324890645280),(1096,11,10614346953280),(1160,8,10610808013360),(1288,22,9458968249120)]⟩,
   ⟨[31,225,770,1058,324,644,584],[],[(296,3,7259962819360),(392,14,7325189489440),(1160,1,10610839470640),(1288,9,9458983977760)]⟩,
   ⟨[31,225,770,1058,324,644,1096],[],[(296,8,10352355000880),(392,1,10352889774640),(552,11,10614346953280)]⟩,
   ⟨[31,225,770,1058,324,644,1160],[],[(296,11,10421828399680),(552,8,10610808013360),(584,1,10610839470640)]⟩,
   ⟨[31,225,770,1058,324,644,1281],[],[]⟩,
   ⟨[31,225,770,1058,324,644,1288],[],[(552,22,9458968249120),(584,9,9458983977760)]⟩,
   ⟨[31,225,770,1058,324,644,1537],[],[]⟩,
   ⟨[31,225,770,1058,324,644,1544],[],[(296,22,9523644416800),(392,9,9523911803680)]⟩,
   ⟨[31,225,770,1058,324,1156,296],[],[(584,5,10421041963840),(648,17,10421828396080),(1096,21,10352354992960),(1544,25,11584977056800)]⟩,
   ⟨[31,225,770,1058,324,1156,392],[],[(552,6,10421293622320),(584,1,10353141425200),(1096,15,10353141428800),(1544,12,10490295165760)]⟩,
   ⟨[31,225,770,1058,324,1156,552],[],[(392,6,10421293622320),(1096,20,11649401569840),(1288,22,10489760392000)]⟩,
   ⟨[31,225,770,1058,324,1156,584],[],[(296,5,10421041963840),(392,1,10353141425200),(1288,7,10489776120640)]⟩,
   ⟨[31,225,770,1058,324,1156,648],[],[(296,17,10421828396080),(1096,23,11649936343840),(1288,24,10490295165760)]⟩,
   ⟨[31,225,770,1058,324,1156,1096],[],[(296,21,10352354992960),(392,15,10353141428800),(552,20,11649401569840),(648,23,11649936343840)]⟩]

set_option maxRecDepth 100000 in
private def b3pre16 : List E19Cert.Row :=
  [⟨[31,225,770,1058,324,1156,1281],[],[]⟩,
   ⟨[31,225,770,1058,324,1156,1288],[],[(552,22,10489760392000),(584,7,10489776120640),(648,24,10490295165760)]⟩,
   ⟨[31,225,770,1058,324,1156,1537],[],[]⟩,
   ⟨[31,225,770,1058,324,1156,1544],[],[(296,25,11584977056800),(392,12,10490295165760)]⟩,
   ⟨[31,225,770,1058,324,1540,296],[],[(584,30,8423913632800),(648,24,9523644412960),(1096,31,11584992781360),(1160,12,11585228715040)]⟩,
   ⟨[31,225,770,1058,324,1540,392],[],[(552,7,9523392754720),(584,9,9523408483360),(1096,12,10490043511360)]⟩,
   ⟨[31,225,770,1058,324,1540,552],[],[(392,7,9523392754720),(1096,30,10614315496000),(1160,9,10618609414720),(1288,34,10618609418800)]⟩,
   ⟨[31,225,770,1058,324,1540,584],[],[(296,30,8423913632800),(392,9,9523408483360),(1160,7,10618625143360),(1288,34,9523408487200)]⟩,
   ⟨[31,225,770,1058,324,1540,648],[],[(296,24,9523644412960),(1096,24,10618892530240),(1288,36,9523927532320)]⟩,
   ⟨[31,225,770,1058,324,1540,1096],[],[(296,31,11584992781360),(392,12,10490043511360),(552,30,10614315496000),(648,24,10618892530240)]⟩,
   ⟨[31,225,770,1058,324,1540,1160],[],[(296,12,11585228715040),(552,9,10618609414720),(584,7,10618625143360)]⟩,
   ⟨[31,225,770,1058,324,1540,1281],[],[]⟩,
   ⟨[31,225,770,1058,324,1540,1288],[],[(552,34,10618609418800),(584,34,9523408487200),(648,36,9523927532320)]⟩,
   ⟨[31,225,770,1058,1092,292,328],[],[(552,28,8290739241520),(648,8,10352354993200),(1160,21,10352354996800),(1544,31,11584992789040)]⟩,
   ⟨[31,225,770,1058,1092,292,392],[],[(552,10,9317237469760),(584,11,10421073421120),(1544,12,11584977060640)]⟩,
   ⟨[31,225,770,1058,1092,292,552],[],[(328,28,8290739241520),(392,10,9317237469760),(1160,19,10412454134560),(1288,29,9321531388480)]⟩,
   ⟨[31,225,770,1058,1092,292,584],[],[(392,11,10421073421120),(1160,20,11584977052720),(1288,30,10421041963840)]⟩,
   ⟨[31,225,770,1058,1092,292,648],[],[(328,8,10352354993200),(1288,9,10490012050240)]⟩,
   ⟨[31,225,770,1058,1092,292,1160],[],[(328,21,10352354996800),(552,19,10412454134560),(584,20,11584977052720)]⟩,
   ⟨[31,225,770,1058,1092,292,1281],[],[]⟩,
   ⟨[31,225,770,1058,1092,292,1288],[],[(552,29,9321531388480),(584,30,10421041963840),(648,9,10490012050240)]⟩,
   ⟨[31,225,770,1058,1092,292,1537],[],[]⟩,
   ⟨[31,225,770,1058,1092,292,1544],[],[(328,31,11584992789040),(392,12,11584977060640)]⟩,
   ⟨[31,225,770,1058,1092,388,296],[],[(584,17,10421073421360),(648,5,10421293622080),(1160,21,10353109967680),(1544,25,11585228715040)]⟩,
   ⟨[31,225,770,1058,1092,388,328],[],[(552,6,10421041964080),(648,1,10352889766960),(1160,15,10352889770560),(1544,12,10490043507520)]⟩,
   ⟨[31,225,770,1058,1092,388,552],[],[(328,6,10421041964080),(1160,20,11649653228080),(1288,22,10490012050240)]⟩,
   ⟨[31,225,770,1058,1092,388,584],[],[(296,17,10421073421360),(1160,23,11649684685600),(1288,24,10490043507520)]⟩,
   ⟨[31,225,770,1058,1092,388,648],[],[(296,5,10421293622080),(328,1,10352889766960),(1288,7,10490279437120)]⟩,
   ⟨[31,225,770,1058,1092,388,1160],[],[(296,21,10353109967680),(328,15,10352889770560),(552,20,11649653228080),(584,23,11649684685600)]⟩,
   ⟨[31,225,770,1058,1092,388,1281],[],[]⟩,
   ⟨[31,225,770,1058,1092,388,1288],[],[(552,22,10490012050240),(584,24,10490043507520),(648,7,10490279437120)]⟩,
   ⟨[31,225,770,1058,1092,388,1537],[],[]⟩,
   ⟨[31,225,770,1058,1092,388,1544],[],[(296,25,11585228715040),(328,12,10490043507520)]⟩,
   ⟨[31,225,770,1058,1284,548,296],[],[(584,29,8290739233840),(648,29,8290990892080),(1096,29,9321531384640),(1160,29,9321783042880),(1544,35,11585228718880)]⟩,
   ⟨[31,225,770,1058,1284,548,328],[],[(648,22,9458968245280),(1160,22,10489760395840),(1544,34,10618609411120)]⟩,
   ⟨[31,225,770,1058,1284,548,584],[],[(296,29,8290739233840),(392,22,9459219903520),(1160,25,11649401570080)]⟩,
   ⟨[31,225,770,1058,1284,548,1096],[],[(296,29,9321531384640),(392,22,10490012054080),(648,25,11649653228320)]⟩,
   ⟨[31,225,770,1058,1284,548,1537],[],[]⟩,
   ⟨[31,225,770,1058,1284,548,1544],[],[(296,35,11585228718880),(328,34,10618609411120),(392,34,10618861069360)]⟩,
   ⟨[31,225,770,1058,1284,580,296],[],[(648,7,9458968245280),(1096,30,10421041967680),(1160,9,10489760395840),(1544,34,10489760399920)]⟩]

set_option maxRecDepth 100000 in
private def b3pre17 : List E19Cert.Row :=
  [⟨[31,225,770,1058,1284,580,328],[],[(552,30,8359489123360),(648,9,9458983973920),(1160,7,10489776124480),(1544,34,9458983977760)]⟩,
   ⟨[31,225,770,1058,1284,580,392],[],[(552,24,9459219903520),(1096,24,10490043511360),(1544,36,9459503022880)]⟩,
   ⟨[31,225,770,1058,1284,580,552],[],[(328,30,8359489123360),(392,24,9459219903520),(1096,31,11649417290800),(1160,12,11649653224480)]⟩,
   ⟨[31,225,770,1058,1284,580,648],[],[(296,7,9458968245280),(328,9,9458983973920),(1096,12,10618892530240)]⟩,
   ⟨[31,225,770,1058,1284,580,1096],[],[(296,30,10421041967680),(392,24,10490043511360),(552,31,11649417290800),(648,12,10618892530240)]⟩,
   ⟨[31,225,770,1058,1284,580,1160],[],[(296,9,10489760395840),(328,7,10489776124480),(552,12,11649653224480)]⟩,
   ⟨[31,225,770,1058,1284,580,1537],[],[]⟩,
   ⟨[31,225,770,1058,1284,580,1544],[],[(296,34,10489760399920),(328,34,9458983977760),(392,36,9459503022880)]⟩,
   ⟨[31,480,545,1089,578,1058,644],[],[(1284,38,11640845173810)]⟩,
   ⟨[31,480,545,1089,578,1058,1156],[],[(772,38,11636818641970)]⟩,
   ⟨[31,480,545,1089,578,1058,1540],[],[]⟩,
   ⟨[31,480,545,1089,578,1154,644],[],[(1060,39,11637337687090),(1284,37,11637337687075)]⟩,
   ⟨[31,480,545,1089,578,1154,772],[],[(1060,37,11640845173570)]⟩,
   ⟨[31,480,545,1089,578,1154,1060],[],[(644,39,11637337687090),(772,37,11640845173570)]⟩,
   ⟨[31,480,545,1089,578,1154,1284],[],[(644,37,11637337687075)]⟩,
   ⟨[31,480,545,1089,578,1154,1540],[],[]⟩,
   ⟨[31,480,545,1089,642,1058,580],[],[(1156,39,11637337686850),(1284,37,11636818641970)]⟩,
   ⟨[31,480,545,1089,642,1058,772],[],[(1156,37,11641332761380)]⟩,
   ⟨[31,480,545,1089,642,1058,1156],[],[(580,39,11637337686850),(772,37,11641332761380)]⟩,
   ⟨[31,480,545,1089,642,1058,1284],[],[(580,37,11636818641970)]⟩,
   ⟨[31,480,545,1089,642,1058,1540],[],[]⟩,
   ⟨[31,480,545,1089,642,1282,580],[],[(1060,38,11640845173570),(1156,37,11637337686595)]⟩,
   ⟨[31,480,545,1089,642,1282,772],[],[(1060,37,11645359292980),(1156,38,11649936327460)]⟩,
   ⟨[31,480,545,1089,642,1282,1060],[],[(580,38,11640845173570),(772,37,11645359292980)]⟩,
   ⟨[31,480,545,1089,642,1282,1156],[],[(580,37,11637337686595),(772,38,11649936327460)]⟩,
   ⟨[31,480,545,1089,642,1282,1540],[],[]⟩,
   ⟨[31,480,545,1089,1058,578,644],[],[(1284,38,11640845173810)]⟩,
   ⟨[31,480,545,1089,1058,578,1156],[],[(772,38,11636818641970)]⟩,
   ⟨[31,480,545,1089,1058,578,1540],[],[]⟩,
   ⟨[31,480,545,1089,1058,642,580],[],[(1156,39,11637337686850),(1284,37,11636818641970)]⟩,
   ⟨[31,480,545,1089,1058,642,772],[],[(1156,37,11641332761380)]⟩,
   ⟨[31,480,545,1089,1058,642,1156],[],[(580,39,11637337686850),(772,37,11641332761380)]⟩,
   ⟨[31,480,545,1089,1058,642,1284],[],[(580,37,11636818641970)]⟩,
   ⟨[31,480,545,1089,1058,642,1540],[],[]⟩,
   ⟨[31,480,545,1089,1154,578,644],[],[(1060,39,11637337687090),(1284,37,11637337687075)]⟩,
   ⟨[31,480,545,1089,1154,578,772],[],[(1060,37,11640845173570)]⟩,
   ⟨[31,480,545,1089,1154,578,1060],[],[(644,39,11637337687090),(772,37,11640845173570)]⟩,
   ⟨[31,480,545,1089,1154,578,1284],[],[(644,37,11637337687075)]⟩,
   ⟨[31,480,545,1089,1154,578,1540],[],[]⟩,
   ⟨[31,480,545,1089,1154,770,580],[],[(1060,38,11636818641730),(1284,37,11649417282115)]⟩]

set_option maxRecDepth 100000 in
private def b3pre18 : List E19Cert.Row :=
  [⟨[31,480,545,1089,1154,770,644],[],[(1060,37,11641332761140),(1284,38,10619128447780)]⟩,
   ⟨[31,480,545,1089,1154,770,1060],[],[(580,38,11636818641730),(644,37,11641332761140)]⟩,
   ⟨[31,480,545,1089,1154,770,1284],[],[(580,37,11649417282115),(644,38,10619128447780)]⟩,
   ⟨[31,480,545,1089,1154,770,1540],[],[]⟩]

private def b3pre : List E19Cert.Row :=
  b3pre0 ++ b3pre1 ++ b3pre2 ++ b3pre3 ++ b3pre4 ++ b3pre5 ++ b3pre6 ++ b3pre7 ++ b3pre8 ++ b3pre9 ++ b3pre10 ++ b3pre11 ++ b3pre12 ++ b3pre13 ++ b3pre14 ++ b3pre15 ++ b3pre16 ++ b3pre17 ++ b3pre18

set_option maxRecDepth 100000 in
private def b3start : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b3T : b3T.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
  have hb3TLLLLL : b3TLLLLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLLLLR : b3TLLLLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLLLL : b3TLLLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLLLL
    exact E19B.Tree.all_node_of hb3TLLLLL (by decide +kernel) hb3TLLLLR
  have hb3TLLLRL : b3TLLLRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLLLRR : b3TLLLRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLLLR : b3TLLLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLLLR
    exact E19B.Tree.all_node_of hb3TLLLRL (by decide +kernel) hb3TLLLRR
  have hb3TLLL : b3TLLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLLL
    exact E19B.Tree.all_node_of hb3TLLLL (by decide +kernel) hb3TLLLR
  have hb3TLLRLL : b3TLLRLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLLRLR : b3TLLRLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLLRL : b3TLLRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLLRL
    exact E19B.Tree.all_node_of hb3TLLRLL (by decide +kernel) hb3TLLRLR
  have hb3TLLRRL : b3TLLRRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLLRRR : b3TLLRRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLLRR : b3TLLRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLLRR
    exact E19B.Tree.all_node_of hb3TLLRRL (by decide +kernel) hb3TLLRRR
  have hb3TLLR : b3TLLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLLR
    exact E19B.Tree.all_node_of hb3TLLRL (by decide +kernel) hb3TLLRR
  have hb3TLL : b3TLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLL
    exact E19B.Tree.all_node_of hb3TLLL (by decide +kernel) hb3TLLR
  have hb3TLRLLL : b3TLRLLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLRLLR : b3TLRLLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLRLL : b3TLRLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLRLL
    exact E19B.Tree.all_node_of hb3TLRLLL (by decide +kernel) hb3TLRLLR
  have hb3TLRLRL : b3TLRLRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLRLRR : b3TLRLRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLRLR : b3TLRLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLRLR
    exact E19B.Tree.all_node_of hb3TLRLRL (by decide +kernel) hb3TLRLRR
  have hb3TLRL : b3TLRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLRL
    exact E19B.Tree.all_node_of hb3TLRLL (by decide +kernel) hb3TLRLR
  have hb3TLRRLL : b3TLRRLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLRRLR : b3TLRRLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLRRL : b3TLRRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLRRL
    exact E19B.Tree.all_node_of hb3TLRRLL (by decide +kernel) hb3TLRRLR
  have hb3TLRRRL : b3TLRRRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLRRRR : b3TLRRRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TLRRR : b3TLRRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLRRR
    exact E19B.Tree.all_node_of hb3TLRRRL (by decide +kernel) hb3TLRRRR
  have hb3TLRR : b3TLRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLRR
    exact E19B.Tree.all_node_of hb3TLRRL (by decide +kernel) hb3TLRRR
  have hb3TLR : b3TLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TLR
    exact E19B.Tree.all_node_of hb3TLRL (by decide +kernel) hb3TLRR
  have hb3TL : b3TL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TL
    exact E19B.Tree.all_node_of hb3TLL (by decide +kernel) hb3TLR
  have hb3TRLLLL : b3TRLLLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRLLLR : b3TRLLLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRLLL : b3TRLLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRLLL
    exact E19B.Tree.all_node_of hb3TRLLLL (by decide +kernel) hb3TRLLLR
  have hb3TRLLRL : b3TRLLRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRLLRR : b3TRLLRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRLLR : b3TRLLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRLLR
    exact E19B.Tree.all_node_of hb3TRLLRL (by decide +kernel) hb3TRLLRR
  have hb3TRLL : b3TRLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRLL
    exact E19B.Tree.all_node_of hb3TRLLL (by decide +kernel) hb3TRLLR
  have hb3TRLRLL : b3TRLRLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRLRLR : b3TRLRLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRLRL : b3TRLRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRLRL
    exact E19B.Tree.all_node_of hb3TRLRLL (by decide +kernel) hb3TRLRLR
  have hb3TRLRRL : b3TRLRRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRLRRR : b3TRLRRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRLRR : b3TRLRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRLRR
    exact E19B.Tree.all_node_of hb3TRLRRL (by decide +kernel) hb3TRLRRR
  have hb3TRLR : b3TRLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRLR
    exact E19B.Tree.all_node_of hb3TRLRL (by decide +kernel) hb3TRLRR
  have hb3TRL : b3TRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRL
    exact E19B.Tree.all_node_of hb3TRLL (by decide +kernel) hb3TRLR
  have hb3TRRLLL : b3TRRLLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRRLLR : b3TRRLLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRRLL : b3TRRLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRRLL
    exact E19B.Tree.all_node_of hb3TRRLLL (by decide +kernel) hb3TRRLLR
  have hb3TRRLRL : b3TRRLRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRRLRR : b3TRRLRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRRLR : b3TRRLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRRLR
    exact E19B.Tree.all_node_of hb3TRRLRL (by decide +kernel) hb3TRRLRR
  have hb3TRRL : b3TRRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRRL
    exact E19B.Tree.all_node_of hb3TRRLL (by decide +kernel) hb3TRRLR
  have hb3TRRRLL : b3TRRRLL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRRRLR : b3TRRRLR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRRRL : b3TRRRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRRRL
    exact E19B.Tree.all_node_of hb3TRRRLL (by decide +kernel) hb3TRRRLR
  have hb3TRRRRL : b3TRRRRL.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRRRRR : b3TRRRRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by decide +kernel
  have hb3TRRRR : b3TRRRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRRRR
    exact E19B.Tree.all_node_of hb3TRRRRL (by decide +kernel) hb3TRRRRR
  have hb3TRRR : b3TRRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRRR
    exact E19B.Tree.all_node_of hb3TRRRL (by decide +kernel) hb3TRRRR
  have hb3TRR : b3TRR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TRR
    exact E19B.Tree.all_node_of hb3TRRL (by decide +kernel) hb3TRRR
  have hb3TR : b3TR.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3TR
    exact E19B.Tree.all_node_of hb3TRL (by decide +kernel) hb3TRR
  have hb3T : b3T.all (E19C.rowD 11 5 4 2 0 4096 b3T) = true := by
    unfold b3T
    exact E19B.Tree.all_node_of hb3TL (by decide +kernel) hb3TR
  exact hb3T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b3pre : b3pre.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by
  have h0 : b3pre0.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h1 : b3pre1.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h2 : b3pre2.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h3 : b3pre3.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h4 : b3pre4.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h5 : b3pre5.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h6 : b3pre6.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h7 : b3pre7.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h8 : b3pre8.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h9 : b3pre9.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h10 : b3pre10.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h11 : b3pre11.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h12 : b3pre12.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h13 : b3pre13.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h14 : b3pre14.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h15 : b3pre15.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h16 : b3pre16.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h17 : b3pre17.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have h18 : b3pre18.all (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T) = true := by decide +kernel
  have e : b3pre = b3pre0 ++ b3pre1 ++ b3pre2 ++ b3pre3 ++ b3pre4 ++ b3pre5 ++ b3pre6 ++ b3pre7 ++ b3pre8 ++ b3pre9 ++ b3pre10 ++ b3pre11 ++ b3pre12 ++ b3pre13 ++ b3pre14 ++ b3pre15 ++ b3pre16 ++ b3pre17 ++ b3pre18 := rfl
  refine (congrArg (fun l => List.all l (E19C.preQ 11 4 7 [4,0,12,3,14,3,16] b3pre b3T)) e).trans ?_
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_b3start : E19C.startP 11 5 b3pre b3start = true := by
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

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro L b hb hcard hle hbig hsize hlin _hcov hs hf ht
  classical
  obtain ⟨q, hq, qb, q4⟩ := hbig
  have cq : q.card = 4 := le_antisymm (hle q hq qb) q4
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 5 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 4 := fun A hA ne _ => hle A hA ne
  obtain ⟨x1, hx1, x2, hx2, x3, hx3, n12, n13, n23⟩ := Finset.two_lt_card.mp
    (by omega : 2 < (b.filter fun x => 2 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card).card)
  obtain ⟨bx1, s1⟩ := Finset.mem_filter.mp hx1
  obtain ⟨bx2, s2⟩ := Finset.mem_filter.mp hx2
  obtain ⟨bx3, s3⟩ := Finset.mem_filter.mp hx3
  obtain ⟨l1, h1, l2, h2, ne12⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨l3, h3, l4, h4, ne34⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x2 ∈ a ∧ a.card = 3).card)
  obtain ⟨l5, h5, l6, h6, ne56⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x3 ∈ a ∧ a.card = 3).card)
  obtain ⟨hl1, xl1, cl1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hl2, xl2, cl2⟩ := Finset.mem_filter.mp h2
  obtain ⟨hl3, xl3, cl3⟩ := Finset.mem_filter.mp h3
  obtain ⟨hl4, xl4, cl4⟩ := Finset.mem_filter.mp h4
  obtain ⟨hl5, xl5, cl5⟩ := Finset.mem_filter.mp h5
  obtain ⟨hl6, xl6, cl6⟩ := Finset.mem_filter.mp h6
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have bl3 : b ≠ l3 := fun h => by subst h; omega
  have bl4 : b ≠ l4 := fun h => by subst h; omega
  have bl5 : b ≠ l5 := fun h => by subst h; omega
  have bl6 : b ≠ l6 := fun h => by subst h; omega
  have ql1 : q ≠ l1 := fun h => by subst h; omega
  have ql2 : q ≠ l2 := fun h => by subst h; omega
  have ql3 : q ≠ l3 := fun h => by subst h; omega
  have ql4 : q ≠ l4 := fun h => by subst h; omega
  have ql5 : q ≠ l5 := fun h => by subst h; omega
  have ql6 : q ≠ l6 := fun h => by subst h; omega
  have i1 := inter_single hlin hl1 hb bl1.symm xl1 bx1
  have i2 := inter_single hlin hl2 hb bl2.symm xl2 bx1
  have i3 := inter_single hlin hl3 hb bl3.symm xl3 bx2
  have i4 := inter_single hlin hl4 hb bl4.symm xl4 bx2
  have i5 := inter_single hlin hl5 hb bl5.symm xl5 bx3
  have i6 := inter_single hlin hl6 hb bl6.symm xl6 bx3
  have e13 := ne_of_point i1 i3 n12
  have e14 := ne_of_point i1 i4 n12
  have e15 := ne_of_point i1 i5 n13
  have e16 := ne_of_point i1 i6 n13
  have e23 := ne_of_point i2 i3 n12
  have e24 := ne_of_point i2 i4 n12
  have e25 := ne_of_point i2 i5 n13
  have e26 := ne_of_point i2 i6 n13
  have e35 := ne_of_point i3 i5 n23
  have e36 := ne_of_point i3 i6 n23
  have e45 := ne_of_point i4 i5 n23
  have e46 := ne_of_point i4 i6 n23
  have hD : E19C.Dset 5 2 0 4096 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (le_of_eq hf))
      (fun T _ => E19C.card_le_n (by norm_num) T)
  have q3 : q.card ≠ 3 := by omega
  refine E19C.solveW (by norm_num) (by norm_num) chk_b3pre chk_b3start chk_b3T L hsize hlin
    b hb hcard (by norm_num) rest hD [q, l1, l2, l3, l4, l5, l6] rfl (by norm_num) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp [List.nodup_cons, qb.symm, bl1, bl2, bl3, bl4, bl5, bl6, ql1, ql2, ql3, ql4, ql5, ql6,
      ne12, ne34, ne56, e13, e14, e15, e16, e23, e24, e25, e26, e35, e36, e45, e46]
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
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
      show l3.card = 3 ∧ (l3 ∩ b).card = 1 ∧ ∀ W ∈ [q, l1, l2], W.card = 3 → Disjoint (l3 ∩ b) W
      refine ⟨cl3, by rw [i3, Finset.card_singleton], ?_⟩
      intro W hW hW3
      rw [i3, Finset.disjoint_singleton_left]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hW
      rcases hW with rfl | rfl | rfl
      · exact absurd hW3 q3
      · exact not_on i1 (Ne.symm n12) bx2
      · exact not_on i2 (Ne.symm n12) bx2
    | 4, _ =>
      show l4.card = 3 ∧ l4 ∩ b = l3 ∩ b
      rw [i3, i4]; exact ⟨cl4, rfl⟩
    | 5, _ =>
      show l5.card = 3 ∧ (l5 ∩ b).card = 1 ∧
        ∀ W ∈ [q, l1, l2, l3, l4], W.card = 3 → Disjoint (l5 ∩ b) W
      refine ⟨cl5, by rw [i5, Finset.card_singleton], ?_⟩
      intro W hW hW3
      rw [i5, Finset.disjoint_singleton_left]
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hW
      rcases hW with rfl | rfl | rfl | rfl | rfl
      · exact absurd hW3 q3
      · exact not_on i1 (Ne.symm n13) bx3
      · exact not_on i2 (Ne.symm n13) bx3
      · exact not_on i3 (Ne.symm n23) bx3
      · exact not_on i4 (Ne.symm n23) bx3
    | 6, _ =>
      show l6.card = 3 ∧ l6 ∩ b = l5 ∩ b
      rw [i5, i6]; exact ⟨cl6, rfl⟩
