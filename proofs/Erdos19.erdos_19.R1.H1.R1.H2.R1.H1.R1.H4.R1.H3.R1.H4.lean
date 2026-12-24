import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1

/-!
Step H4 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1: a complete linear space on 12 points with one 6-point line `b` and all other lines of at most 3 points, s = 2 and at least two 3-point lines missing `b`, has a proper colouring of its intersecting lines with 12
colours.

Here s is the largest number of 3-point lines through one point of `b`, t the number of points of
`b` on at least two 3-point lines, u the number on at least one.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1. New here (`E19C`, as in the accepted steps of reduction
Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1, with the point-count bound generalised to a threshold r): class-restricted catalogs. A class is cut out by a part closed under subfamilies,
checked on every candidate (`E19C.okD`), and a part closed under adding lines, reached by witness
lines added first (`E19C.pre_chain`, or `E19C.ph_chain` with witness states kept up to relabeling).
Here: bound s ≤ 2; witness lines: two 3-point lines through one point of `b`, two missing `b`. Each catalog row is checked by the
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

end E19C

private abbrev a4N := E19B.Tree.node

private abbrev a4Z := E19B.Tree.leaf

private abbrev a4U := E19B.unpack 12 10

set_option maxRecDepth 100000 in
private def a4TLLLLL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xa4cce6e0ca904cb04aeca8e40628482261570ec6a8421581844dc3b22990850860336f0ca648215814255bc32a1188508503881441209120c20a4091048438007e08a) a4Z)
 (a4U 0x28338a39b3b2a342a3c212b3a8911a10818854c3b1aa1083e7811530ec8a6240f960154c3b2298813e580334f0ca86240f8d014d3c32a18813e3402f174c8a6240e78c13c5d322988139e3032091210c0c20a4098068051007e0e9) a4Z)
 (a4U 0xa2c850aeeca86a506c8e70c4b02c646408022152d0ea64820ab2425434ba90a1825490550d2ea4280695240cd433a29908224621172cea46820961824d433a990a01e6605350cea6420879980c3d34a291882282a10f4d2a48620a50a443d34a909a02122850f4d2a42608848a0bcb542299082161a0f2d50a28460770613cb5428a1019dc183821441301088c80a4051007e1c8) (a4N (a4N a4Z
 (a4U 0xca28c628ca6ceca86ca680684a42042170f4c6a20856d8615bc532988125b6183881441221110c02a049087004a02c007e04b) a4Z)
 (a4U 0x32923b033a1c2bab242b8a42b09809a109904d5bb2992084be609174eca462813118145d3b290a184a660316f4ca6842131944453db2818924aa503530eca284610d12454c3b291a083a2489530eca26481031215cbc32891a037c483881421241108c40a1090438007e129) a4Z))
 (a4U 0x10e0ca860ce6b0ce80ea84d0c6a2a430ce4228641750eca86420714c054c3b2a118818d209530eca842606348154c3b2a108198d20334f0ca48620634424d3c329209818d10534f0ca4820663440d4c3b2a1908115089530eca862404542154c3b2a1881115083750eca864206e3025d43b2a18901b8c05750eca862046e300c4d5b2a19081503213174ca68420540c45d4c32a19081383097530ca862404e0c15d4c32a1881138303811420a4098068054007e247) (a4N (a4N (a4N a4Z
 (a4U 0x32ba1b2a2289b939c341b90899213280854c3b29a09058311152f0c8a602554c40cc53b21a908578311134ec6a42815c8c1454bb2a188156c3038054412090a0c10a4098068052007e0aa) a4Z)
 (a4U 0xca64cf0ac6c702e450a684cea284262a081530ce8a46211ec8854c3b2a1081c7920334f0c862a411f9424d3c329809247c503512ec8a26411d0c8544bb29a108458311512eca62841140c2544bb2a0109c4e3038094111050c0c20a4098068007e109) a4Z)
 (a4U 0x4aeeca86e704a8ae2cb046c9262d040862240152f0c84a620cda4454c3b2192883189094f12ca46280c5a4153c4b291882316903152cea486209c92445cb3aa1890206485172cea8620481920cc5bb2299082722a1134ec846a20ab0a244db3a891a0254285136cea24608950a0d4c3b2a11882941a1530eca684208e06454c3b299208216189530eca846208486154c3b2a1180a12183881409211140c20a4070007e208) (a4N (a4N a4Z
 (a4U 0xca24cca8e86ea84a8e6286240a642c112f4ca8642175c424bc5321a900dc71038414112050a0c80a1092060854038007e04b) a4Z)
 (a4U 0x32a1ab32a311baab21bc3a1181891208085d43b289a104f8289350ec8264a13b0a14dc3b29018a4f028330f6c8a06433e86845b4ba1180acfc183881441221108c02a4090470049007e0aa) a4Z)))
 (a4U 0x12eca70a28caf0c648050ec3064eaca86442806212f0d4a84620424224bc352a10981090852f0d4a8420642420dc3b52a118810888970ed4a84260422215c3b52a1081908883530eca864204c9a045d3b2a1908100621530eca684204a98454c3b291a080ec609530eca462803b18154c3b2918820ec60372ed0a68420319245cb3d29a1080b848972cf4a682402e1215cb3d29a0810b84834f2d0a68420318a4434bd29a1080b82890d2f4a682402e0a1434bd29a0810b8283811441300d00a401a007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x2bb30bbb2b3c29a43993b290a1099902084d3c31a290858310534f0c68a40360c40c54bb121a88564309350ec6a8241588c14d43b1aa0815623038114092210c0c20a4098068051007e0aa) a4Z)
 (a4U 0xca8c2a6ea4ca8ec6d0a8e4e7082604280421570ec864a21111424d3c322909844250534f0c8a420710940d45b3aa190842e2916f4d0864a210a0a25bd342289183922856f4d08a2406e48a0dc4b3a291883be189712cea86240e18615c4b3aa1881386183809481241110c40b008a062007e149) a4Z)
 (a4U 0xeca60ace90e8ca4cae30ca6908e64c46822041516eca24860c2a81545bb289201b0aa03730eca46820c3a425cc3b2a18902da905730eca86204b6a40dcc3b21928826e889712eca682407d2215c4bb29a0811f488336f0c86a420b91444d43b2192882f0508f530ca42680b59413d4c32909822d6503811441209180c2068034007e188) (a4N (a4N a4Z
 (a4U 0xac26e4cf06ca8ca6e64a28624ca40821512ec8a4603728c24c53b2290985be305805441221103088c20a4098068051007e04b) a4Z)
 (a4U 0xe70e0ca6eca04a8f06c42a702e482ca42681730eca86421362445d3c32298904bc90574f0c8a62052f240dd43b29a108490891750eca86241192215d43b2a1881464883750ec68a421340c45d4bb1a92084da309572eca826412d0c155cbb2a09814b4303841411281120c08a2064058007e149) a4Z))
 (a4U 0xe0ca868cacb04ea70ce30e864ea62c62424081530eca842608360154c3b2a1081a0d803530eca8642082c8854c3b2a1890209205530eca8620482480cd3c329218820251114f2ca2684078941453cb289a011e2503314ec8a64207b8c84bd4321a9081fe3114f30ca62480780c153cc32989021e0303441109090c20a4098068007e188) (a4N (a4N (a4N a4Z
 (a4U 0x138bac3223b32bb2a1bc30a11aa01098905bcc31a8a105a090974f2ca8046365a40dc53b2a0990562889734ec6824a15ca215d43b2a0118d06883821409241180c40a1068050432007e0aa) a4Z)
 (a4U 0xa090cecaca8d02e86ae4c2a70e424664802152f0ca68421284a054c33a9218843b211530cea468211cc8254c33a89a013e920334ed082a64126c244d3b4281a0947d08374ed08a4620e78a85d433a1a8903d0291570ce8246a10c8a14d3b428189239c283805421140c10a4098070048807e149) a4Z)
 (a4U 0x328141b03b29341923ac389bc1b10a1890aa054bb42a190834b08552ed0a86402d2c20d4bc321298835c91150f2ca46820cd242543cb29892031490550f2ca62408c5240c54bb2a190835c621152eca24680d0981454bb289182342603152eca84620c30c84bd43211a882fa3090f52ca64280bd0c143d4b2990822f4303821409211140c40a8058007e1a8) (a4N (a4N a4Z
 (a4U 0xe48cc6eca88ecec486a86422064a21841411221103084c20a8091064058030807e00c) a4Z)
 (a4U 0x28b32a32ba12bb10aa1ba3b198210811885d3c31a290854450914f6c68a24141141453db1a28815045034f2d06a8421508a153cb41aa100d42283811481221140c20b0088864019007e0aa) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLLLLR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x3ab438bb29c32bc3292328b921099902084d43b1a290857711134f0c8a62414f440c54bb1a1288560309152ec6842a15c8c14c53b2a1009d06303821409241084c40a1098068052007e0aa) a4Z)
 (a4U 0x3b28c313b2a322b9ca9a430a3aa119808904d43b28921841f409350eca2486105d00d4bc32909a042110552f0ca42860ec440dc53b2a091840c3216f50c82a460ff8c453dc328099237c3038112410a0c40a8090860458007e0e9) a4Z)
 (a4U 0x2a43b1c3b2b4213abcc11cb28bb28a0992108054bb4291a082d340952ed0a46280b4d0154bb42918822d340374f0c8a6420b3b085cbc32a19082c4c0972f0ca86240b13015cbc32a18812c4c03811281120b008c064058007e0e8) (a4N (a4N a4Z
 (a4U 0x2ba328b3ba1bb2a3a28b1a09100a990454bb2192885c51098414052030a0c08a8091062058034007e02b) a4Z)
 (a4U 0x23ab293b43a3c318b2a1c389b11908a029054bc32a19084df40552f0ca8640337d00d4c3b2a19083cf085530eca86402f3c20cbdc32a19084dc3110f72ca82461308c143dcb2a0901cc2303811221108c20a4098068054007e0e9) a4Z))
 (a4U 0x1bb422392b303c21ac2a3cb2c38c2a0b181089904d43b29a1081a5111350eca84620524424d43b2a1098149105350eca8420652440dcc3b2299081ac921750eca684204f2425d43b29a09013c905750eca682044f240cdd3b29a1081ca609374eca68240729814dd3b29a0811ca603174ec8a64206a14845d3b2a1188144509174eca842605114145d3b2a1081944503174ce8a64206b92845d33aa118814a489174cea842605292145d33aa108194a483881441220c10a4038007e267) (a4N (a4N (a4N a4Z
 (a4U 0xc8b0ecec8a642ed0ac8ac26e64a28240612f50ca60843552824bd43299020d80a04f314ca68025551443cc5329810a5805038114092031050c0c2098068034007e08a) a4Z)
 (a4U 0x1abc12332b90b2a1c193a2109b8a131a80843cd32a098148d103512eca6842106284544bb29920845ca09512eca84206ee280c53cb21928845450914f2ca6248105141453cb2989023aa503805411241088c4098068032007e0e9) a4Z)
 (a4U 0xcea7090eca8d24e6a50cf0ca44b0e6428620214d0f286a420d64245343ca9a1082a90894d0f2a68240aa4215343ca9a0812a908370cf28a6420d62285c33caa19082a888970cf2a86240aa2215c33caa18812a8883841421300d00a106801c007e108) (a4N (a4N a4Z
 (a4U 0xcae8aa46c8ec830e64282846c642ea12f14c8a642171c243cd432a1180dc7089841421203104c80a2091060854038007e04b) a4Z)
 (a4U 0x32c23282c393b2a321bba2930a1919008845cbb2a1188536609572eca864034d180cdbd31a290852851116f4ca846214914255bc32a190851e503809405281120c40a109804a034007e0aa) a4Z)))
 (a4U 0xea862ca8686e2d0ab06e24d0e2a8e86500c44021530eca8642065e0454c3b2a1188197809530eca8426065e0154c3b2a1081997803512ec8a642041984544bb229188106609512ec8a426041981544bb22908190660350f2ca8642064944543cb2a118819250950f2ca8426064941543cb2a10819925034d2f08a6420648a4534bc2291881922894d2f08a4260648a1534bc2290819922834cf30a8642041864533cc2a11881061894cf30a8426041861533cc2a1081906183481241120c40b008a007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xcaeacac8cae8508ae6a68ce8462624021350ec68a241634444d3c32a1809587103152eca84261598c14c53b2a1009d203038214052090c0c40a1098068052007e08a) a4Z)
 (a4U 0x3a410a394328b3b2a11c23abb2a01b1881084c53b1a2908407209314ec68a24101c814c53b1a2881407203750eca8642119b025d43b2a1890466c05750eca8620519b00c4b5d1a290840618912d7468a2410186144b5d1a2881406183881411140a209107004a02c007e129) a4Z)
 (a4U 0xca8c50e2ec9040ea6cb30486c9064e0642a82150f2c8a6420cca42543cb22989033290550f2c8a6204cca40bd44b2291882f0508f512c8a4260bc1413d44b229081af0502f152ca84620bc0c23c54b2a10982f0304f152ca84206bc0c0d43cb2a19081f618950f2ca862407d861543cb2a18811f6183881441221110c20a4068007e188) (a4N (a4N a4Z
 (a4U 0x3b223391c1bb32a1ba3191a908a9200854c3b21a9085bf103811421241084c40a8092061058030807e02b) a4Z)
 (a4U 0x1bc32a2a3b12389b33aa1c9c10b80a91908054c3b229908428489530ec8a62410a12154c3b2298814284834f30c68a4210a0a253cc31a28904282854f30c68a2050a0a0d43cb29a10842818950f2ca682410a061543cb29a081428183881421211140c40a2091070007e129) a4Z))
 (a4U 0xe0ca8eca10ca84b08e2cd0e46ca2f062424861530ec864a209ed0254c3b289218277405530eca248069dd00d44bb28921827f205512eca248069fc80dcbc321298825051172f0c846a209c14254bc329920824e50552f0ca6480293940db44ba921882823114f30ca86420a00c153cc32a1900a803038111210c0c40a0898068007e188) (a4N (a4N (a4N a4Z
 (a4U 0xaecca4caeeca8630cad0e6428624206481530eca8042753c20c54bb2a189059c311314eca624816a0c143d4b2a1081d9a303811405209120c20a8094064058007e08a) a4Z)
 (a4U 0xab3a2839c32a2993b2a1aa413899200b108454bb2a19084b4621370eca426813398145cbb2982094a660374f2c8462a12f94155bcb2990824c050352f0ca826410212854bc3298a1045248952f0ca42680e59215cc3b2a0918378483805411241180c40a8092030807e129) a4Z)
 (a4U 0xe0ca8ca868ce290ecae24cf08a44624206a1530eca68024ebe00cd3c32299083ad42134f0ca68402ead00bc54b29a0903823110f56ca46820e58c23c5d32a1009b78303241105088c10a2098068054007e0c9) (a4N a4Z
 (a4U 0x33bb0bb2a343a91a3ab8a1318929201884d43b229810d534032f14c86a421530c453c4b2a18815263038412051090a0c10a2098068054007e06a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLLLL : E19B.Tree :=
  a4N a4TLLLLL (a4U 0x3b2a103b2a1c28cb3c32493aa9239b54aa1198090854c33aa1908091091530cea846202442254c33aa1098091085530cea8420624420dc533aa19080aea11714cea846202ba825c533aa10980aea05714cea842062ba80d4c3b2a19080b0681156cea8642028988454b3aa190809e611152cea8462027982454b3aa109809e605152cea8420627980cd433aa190806e4a1370cea68420141244dc33a99208050489370cea64280141214dc33a99082050483516ec8a64201c8c85c53b2a190804a311714eca84620128c25c53b2a109804a305714eca84206128c0d45b3a299080702a1512cea86420130a4544b3aa118804c289512cea84260130a1544b3aa108184c283821501240c4098007e3a6) a4TLLLLR

set_option maxRecDepth 100000 in
private def a4TLLLRL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x309a821332a43b0bb22b22b938211890985d4bb2a1188570a09712ec86a4215ba815c4bb21a900d6ea0372f0c6a84214a2415cbc31aa100d28903821481241110c4089062050838007e0aa) a4Z)
 (a4U 0xd06aeb048ae86ceca86c62a4ec2204026481530eca86420fd60154c3b2a1900bf5803152f668a420fc9243db452a11883f0484f6d14a84602fc120b4d5b9a12883f23092d750a86420fc0c14b5d42a1900bf0303409281140d00a108c06201a007e109) a4Z)
 (a4U 0xe0ca8c8a2ee70ab0c8650e2c6a64ec64204281530eca86420b3cc04d43b2a11882c7209350eca84260b1c814d43b2a1081ac720352f0c8a6420b344254bc32298902cd10552f0c8a6204b3440cdb43a299082cac0936d0e8a6240b2b014db43a298812cac02f152ca68420998c443d4b2a11882643090f52ca84260990c143d4b2a1081a643038414110a0a8092064058007e1c8) (a4N (a4N a4Z
 (a4U 0xca4cec8aea886ec6e4c8846262a024112f4c86a4036f44443cd3219280dbf109841405221082c10a0898068052034007e04b) a4Z)
 (a4U 0x3832a3c082a3b4312b421a409339891229884c53b2a09184df205314eca8240737c80d44bb2a10983cd085512eca84206f3420cd3c32a19084d051114f2c8a62412b941453cb2298814ae503811409120c40a2098068034007e0e9) a4Z))
 (a4U 0x22993ba29b42a3991c3b298ac214a3b2880b1080544bb2a19081b1221530eca846205fc8254c3b2a109817f205530eca842065fc80dc3cb29a1081b091172f0ca486205fa425cbc329209817e90572f0ca482065fa40cdc3b2a1908128489370eca862404a1214dc3b2a1881128483516eca86420350a844d3b29a108192291370eca68420338a24dc3b29a0900ce285370eca68204338a0dcbd32a19081921a130f6ca684203506455bc32a19080ce18956f0ca862403386155bc32a18810ce183881411140c20a4070007e2a7) (a4N (a4N (a4N a4Z
 (a4U 0x8ececaca8c8ae30aec4c462e246a6480218114213010c0c40a0498068050807e00a) a4Z)
 (a4U 0xcaca68ec30ce7084ec2690a64e8642420a1530ec8a264120c8154c3b22898148320334ed068a4210f9244d3b41a128841c48934ed08a2461079214d3b4228901c1e483512ce6a84211c0a4544b39a920841a289512ce8a4261050a1544b3a29081c142838094411110a0c20a4098070007e149) a4Z)
 (a4U 0xca0c8b10aec82d28a6eb0e2cf0a48642842614cf12a82640d2c21533c4aa098134b08352ed0a486209eb0454b3c291a0828ec0952ed0a642808330154bb429908220cc03152ce8a4620aa9884d433a1a9082cc611350cea26480a91814d433a899022a46030f2d48a4620a30a843cb52129883482910f2d4a46280a20a143cb5291882288283821441209110b008c058007e1c8) (a4N (a4N a4Z
 (a4U 0x338b32a3241ba138a1bb12192892988044d3b1a28905d0310f152c6a4803750c23c54b1a90825ca3038094032051210c0c10a8094062058007e06b) a4Z)
 (a4U 0x3a2a33b832a432932b992b9b01891188a045cbb229900d1260316f2c8a6421471444dbc3229900d16503881441211120c08a2094048438007e06a) a4Z)))
 (a4U 0xcb0e812ca4a62d0846d30ef046a90ea2c642820152f0ca6842057c4454bc329a10814710952f0ca6824051c4154bc329a081147103712eca486205ea825c4bb29209817aa05712eca482065ea80c5d3b2a118813e609174eca842604f98145d3b2a108193e60374f2ca68420540c444bd329920813830912f4ca642804e0c144bd3299082138303750cea68420348a45c533a921880b8289714cea482602e0a15c533a920818b8283881441220c1094058007e247) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x868ecce84e906cca8664c28a24e640a21530eca8620561d0853c4b21928856c3098092031050c0c40a2098068051007e04a) a4Z)
 (a4U 0xc08eaec506aeeca8670ca86ae8c642802241350eca8426117d084d43b2a109845b40352f0ca624811644154bc32a091844f1034f70c862a41030c24bd4329a100ba03038092110c0c40a8092060458007e0c9) a4Z)
 (a4U 0x8ace2f084c10ce6aca86f0c8ce86246042a42136f0ca86420c9d044dbc32a118832540936f0ca84260c95014dbc32a1081b254035370ca86420c8a8254dc32a1890322a055370ca86204c8a80bdcd32a11882fc508f734ca84260bf1413dcd32a1081afc50316f2ca864209992445bcb2a190821c48916f2ca862408712145bcb2a188121c483841281120c2098064031007e1c8) (a4N (a4N a4Z
 (a4U 0x2bb2a13b42b90b9abb2898b1a11a108054c3b2a18815d031112f4ca60483708c1543cb29810a5c0303803405209121090c20a8094064058007e06b) a4Z)
 (a4U 0x3a3309c3aba11ab3a43b29b4290a9891200854c3b2a19084a508352f0ca2846137b044d43b2992084dec09530eca4026932300c3cd32a09904de320f152ca46281378c143d4b2899024c8303805421211108a4098068054007e0e9) a4Z))
 (a4U 0x3aa1b39b2a21c3ab2a19c3293c2a31108009083cd3428a11825b084f34d0a2840696c20d4dbb212988258a11516cea6284095281545b3a98a01254a0356f0c8a64208a14855bc329920823850956f0ca862408494155bc32a1881212502f30d48a4620838685bcb42129882401915370ca842607486154dc32a10819d2183821411300c8094064028807e1a8) (a4N (a4N (a4N a4Z
 (a4U 0xe90ca46e8e2e6cca870e62c4264c80a420f314c8a642169440cc53b21a90856f091350ec684a215bc22454bb229900d0b083805441220c20a4098068050831007e08a) a4Z)
 (a4U 0x23282c38bb2a2a391ab10bc3aa11900b20984db3c2291884a2c0936cf08a426128b014db3c229081ca2c038414113010a0a8092064058007e069) a4Z)
 (a4U 0xaeccae90e8ca6d026f06e84b30a6c864822401530eca86420d8a4854c3b2a1188346909530eca84260d1a4154c3b2a1081b46903350cea68420d89244d433a92188346489350cea48260d19214d433a92081b46483811421241180c40a8070007e108) (a4N (a4N a4Z
 (a4U 0xc4ee84ca686cc8aca828060a624421821441301088c80a089106105202c018407e00c) a4Z)
 (a4U 0xea2ceeca4e704cca86ce4a282466a082152f0ca8046353d00d3cc329a10851c3114f12ca84261528c143cd32a0901d14303811221109084c20a4098068054007e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLLLRR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xac2c6aca8e702ccae470a6840648482021714ec46a821570a255c3b1aa10855a285570ec6a8403568a0cdbc321928854418956f0c68a4214106155bc31a2900d04183881441221110c08a4092070049007e0ca) a4Z)
 (a4U 0x2c0ba8431232a1b38c2a33b213a98210909854c3b1a2908436c11370ec8a64210d3014dc3b229900c34c032f50c68a4210c2845c53b1a9208404a092f70c8a4620e5a814bdc3229180b96a032f16c8a46210ca414bc5b229180c329038214812411108c062050838007e129) a4Z)
 (a4U 0x32a41c0bb1230bc2bb1cb9421b429118aa0084d43b2a11882c1209350eca84260b04814d43b2a1081ac120350f2c8a4620b3442543cb2290982cd10550f2c8a4206b3440d4bc31aa10823291150f2ca8642080a42543cb2a189020290550f2ca8620480a40cdc3b229188268609370ec8a42609a1814dc3b229081a686038414110a0c20a8058034007e1a8) (a4N (a4N a4Z
 (a4U 0xa4caecca8ca86ec8acea426080644221370eca862416d8644dd3b2a09815ae189730ec8a40636b8615cd3b228109db61838094033010a0c80a109406045202c007e08b) a4Z)
 (a4U 0xbb03293bb23a329c321aac39a12281189085cc3b29a1084d4909730eca68241352415cc3b29a0814d4903750eca68421072225d43b29a09041c885750eca6820507220dd4bb29a1084e2309752eca68241388c15d4bb29a0814e2303841411281120c20a1064058007e129) a4Z))
 (a4U 0xecb00e6ca8cea46aec4832486f10ca8644862201530cea8642073ac0544b3aa19081cca21712eca6482072a825c4bb2990a01caa05712eca6420872a80dcc3b2299081aa921730eca6842060a425cc3b29a090182905730eca6820460a40dcc33a299081b48a1730cea68420602225cc33a9a090180885730cea6820460220cd43b29a1081b6511350eca48620591424d43b292098164505350eca4820659140d4c3b2a190816e321530eca68420610c454c3b2a1908172309530eca862405c8c154c3b2a1881172303811421241180c4068007e2c7) (a4N (a4N (a4N a4Z
 (a4U 0xe0ca8ec24aef0b068d0e826446286ac241512ec6a28416744254bc322818959b103134ec8a4621534224d43b229188513083805441210c08a2098068052034007e08a) a4Z)
 (a4U 0x3832a2b41c2ac3121c21bb3229b990a0900854c3b2a1908495301530ec6a48210748254c3b2289903bd205530ec8a2604ef480cd3c329920841d10934f0ca82640ef4414d3c32a09813bd103530ec8a6421218c45d43b229188424309750ec8a4620fe0c15d43b229180bf8303841421090c08a2098068054007e169) a4Z)
 (a4U 0x28134432393a42a3a9b3b0a934ac3898a09180544bb2a1908361809512eca86240d8601544bb2a1881361803530cea864209e42254c33aa1890279085530cea862049e420c5cbb21a908352491370ce8a4620941224dc33a29098250485370ce8a420694120cc533a29908236289314ce8a62408d8a14c533a29881236283421211140c40a2098070007e1a8) (a4N (a4N a4Z
 (a4U 0x8c6ca88caca8ec6a8c402a20664421803481209120c04b008c06105402a019007e00c) a4Z)
 (a4U 0x2ac8eeca8f0ac46c8aa842e684c42062152f0ca682414ed0453cc32299085143214f30c864a03418c253cc321900ad20303809241105082c20a1098068054007e08a) a4Z)))
 (a4U 0x4912c6a2f090eca112eca50ca6eca7248062482152f0ca8642069c4454bc32a11881a710952f0ca8426069c4154bc32a10819a7103712ec8a64206b2845c4bb2291881aca09712ec8a42606b2815c4bb2290819aca03174eca864205b98445d3b2a118816e609174eca842605b98145d3b2a108196e60356f0c8a6420540c455bc322918815030956f0c8a4260540c155bc3229081950303750ec8a6420318a45d43b2291880c6289750ec8a4260318a15d43b2290818c6283881421240c4092058007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xbc31bb2a2413b3392b3aa0a2991081884d3c31a289059140534f0c68a20564500cbc53129a085643094f12c86a2414b0c153c4b21a88152c3038092111210c0c20a4098068051007e0aa) a4Z)
 (a4U 0x303aa3b2ab238c2a1c1b9342b09091992008544bb229890477205512ec8a62051dc80d44bb228990475105512ec8a26051d440dcbc32a118842a509750ec8a6420f41415d43b229900bd05038094110c0c20a4098068032007e0e9) a4Z)
 (a4U 0x3b2a8341b91328b9a4343b29cba91889922008545bb229188340a09516ec8a4260d0281545bb229081b40a03712ec8a6420c7a425c4bb22989031e905712ec8a6204c7a40dcc3b2a190823a889730eca862408ea215cc3b2a188123a883350eca68420ca9444d43b2a19082e4509350eca86240b91414d43b2a18812e4503811421241180c4068032007e1a8) (a4N (a4N a4Z
 (a4U 0x3b2bb0a991ba32a1b891b189222930084d43b1a2900dcb1038114052210c0c20a8094061058030807e02b) a4Z)
 (a4U 0xbb38a2bb193b2a1b123932a2a0181188855bc32a09904fe52136f0c8426a13f14154bc320109acf05032d0f4a680253e8a453db4209902cf82838034413010a0c80a049106081c007e0aa) a4Z))
 (a4U 0x10ce486e8ac84ceaeca8704aceca86426004221314cea864208a4284c533a9a0901d9085314cea6820476420dd43b2a1908228921750eca68240762415d43b29a0811d8903572eca684208a14455cbb2a18901d8505572eca8620476140c4db3a9a108228291136cea86240760a144db3aa18811d8283811441300c80a4062018807e188) (a4N (a4N (a4N a4Z
 (a4U 0xb10b2a31b2a22b9b33a9228181910883d5b41aa0095ae1912f6d0864a036c062545b4a990a05b21858214053010c0c80a1094060852028207e06b) a4Z)
 (a4U 0x3b2b2a3242902bb1a8a3c409b9309a10118844bdb2099284b250530f6ca286052a140d3cdb2189284b23054f16ca826052a0c0d43cb29920846818950f2ca64280f1061543cb2909a0388183805441281110c80a4092060807e0e9) a4Z)
 (a4U 0x3832a3291bc30a2b8b343abab21190a0091854bc32a18903cd80552f0ca86204f3600cd43b2a09183cf405350eca82406f3d00c3dcb21a9083ca3110f74ca82640e28c143dd32a098138a303221109090c20a8094064058007e0e9) (a4N a4Z
 (a4U 0xd0866ed0290ec4ce2690c4eaa8642420a152ed08a64215012454bb4229098556485530cea820474f920d3cb42a19085402914f2d0a84261558a1544b3a28811d3e283811441221105088c20a4098070007e0ca) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLLLR : E19B.Tree :=
  a4N a4TLLLRL (a4U 0x43832a1bb1a042132a32c38a0cc3c3993108929854c33aa11880df809530cea8426037e0154c33aa10818df803530ce86a4203650454c33a921880d7409530cea4826035d0154c33a920818d7403512cea4862036c82544b3a920980db205512cea4820636c80dd33ca1a9080d249170ed4a46820329225c3b52918a00ca48570ed4a4620832920db43ca921880dc2896d0f2a48260370a15b43ca920818dc2831410a0c40a1098070007e227) a4TLLLRR

set_option maxRecDepth 100000 in
private def a4TLLL : E19B.Tree :=
  a4N a4TLLLL (a4U 0xc6b300aec47268330eca850ec4a70e70eca484220130f4ca68420244444c3d329920809110930f4ca64280244414c3d3299082091102f350ca8642025b8054c3b22990806cc21350eca8642010b044d43b2a1188042c09350eca8426010b014d43b2a1081842c03512eca8642023284544bb2a118808ca09512eca8426023281544bb2a108188ca02f570ca68420161843d5c3299208058608f570ca64280161813d5c3299082058602f314c8a64201d94845bd329a10804451116f4ca648201114245bd32990a004450516f4ca6420811140b5c4baa19080664a0f712ca68420181243dc4b299208060488f712ca64280181213dc4b29908206048388144122094038007e386) a4TLLLR

set_option maxRecDepth 100000 in
private def a4TLLRLL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x8ecca88ca4ee6cace864ae86204a604221174ec68a4215718245d3b229908500605174ec8a640340180d3b4c22918856a1894ed3068a2415a06153b4c1a2881568183809481241110c20b008905402a007e0ca) a4Z)
 (a4U 0x32a328a9c1321bb2b42139c09ab9810a01084dc3b2a10983d4521370eca62480e99414d3c32a18903a45036f4d084a260f68a453db4210a983d4289516cea46280e48a15bd3429180a39028352f0c8a4620e68685344ba129883c0191530eca42680dc0615b3c4a9a08136e183805481221108c10b008c064007e169) a4Z)
 (a4U 0x10a82e8ec6eca846eca88b02ed0c46a60404221530ec8a6420ae60454c3b2291882b7809530ec8a4260ade0154c3b229081ab7803570d28a4620a512255c34a29098294485570d28a4206a5120bc5cb229188294308f172c8a4260a50c13c5cb229081a943032f70c86a4209786434dd42a11881ea188d3750a842607a86134dd42a10819ea183421281140d00a208c061007e1c8) (a4N (a4N a4Z
 (a4U 0x3b233a40b9bb32a18ba1b1a89128a0103d4c31a92085bd109841421203084c08a8091064058032007e02b) a4Z)
 (a4U 0x29b03b413b2b29a3c39a8b42909a081189205d3c31aa1084d4911750ec8a62412c2415d43b2298814b0903750eca68421182245d43b2a19083bc885750eca86402ef220d5c3b1a29084dc311752eca86421310c15d4bb2a1900cc4303841411281120c20a0864058007e129) a4Z))
 (a4U 0xe0ca8906cece83010e846d0ca86ce632a462a24130f4ca86420704424c3d32a18901c110530f4ca8620470440d3c34a9a1081870894f0d2a6824061c2153c34a9a081187083730ce86a42065224533cc29a1080de8894cf30a6824037a21533cc29a0810de8832f14ca864206b8c843cd32992081763090f34ca642805d8c143cd32990821763034d30e8a6420468a84b53c291a081182892d4f0a46280460a14b53c291882118283821441210e0094058007e247) (a4N (a4N (a4N a4Z
 (a4U 0xc0e268ec6cb086f0ca8eca82a842460421350eca648215c48244d3b1aa108537205134ec6a84034dc80d4bc31a920857110930f4ca684214dc414c3d329a100d37103821441090c08a4098068052031007e0ca) a4Z)
 (a4U 0xc2aca8ea68cae8c6d0e6428b064640804221750ce6a84210b92455c33aa1890410485570cea8620504120cc53b1a920842e309316eca82641040c14c5bb2a09814103036cf3086a420ef86453b44a192883be189530eca86420dd86154c3b2a1900b76183821409281140d00a108c062007e149) a4Z)
 (a4U 0xcaeac68c930a6b0642eeca82690ec428602414ed12a48260d342153b44a92081b4d08352cf0a84620cf30854bb42891a027ec0552ed0a246089fb00cd433a1a9082c6611350cea46280ae9814d433a918822ba6032f0d4a684209e0a44bc35291a083482890f2d4a462809d0a143cb5291882274283811409221140b008c058007e188) (a4N (a4N a4Z
 (a4U 0x2b18b9339c32b229a9309a1893a902084bd431a1028dd43058054212091030c0c40a2098068051007e02b) a4Z)
 (a4U 0x29b322b212bbb29a29b932a188121810885cbc31a289050451136f0c8a24613d9415435ba29180cea5034f2d0a84261468a14bd34229009cee283805481241120c40b0089062018807e0aa) a4Z)))
 (a4U 0x382c21332a1bb1c24210ba41b39491c3089900a854bc32a118816780952f0ca8426059e0154bc32a1081967803530eca864205e460543cb29a10817710950f2ca682405dc41543cb29a08117710352d0ea684205ac2454b43a9a1080d708952d0ea6824035c2154b43a9a0810d708336f0ca68420431244dbc32a11880f448936f0ca842603d1214dbc32a10818f448316f2c8a64203406844b5ba921880ba18912d6ea482602e86144b5ba920818ba183421240c40a8091070007e267) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x2bb2b0bb2b429bc2139c2b09210999020854bc32a098154f103134eca86241460c44d43b2a1188578309314eca84261470c144d3b2a1009d16303805411221088c20a4098068054007e0aa) a4Z)
 (a4U 0x3b2a3b18b2a19c213b43aba90b09192a00854c3b29a108457811530eca862411560154c3b2a188145580334f0ca86241165014d3c32a1881459402f174c8a6241148c13c5d32298814523032091210c0c40a2098068051007e0e9) a4Z)
 (a4U 0x32a31a38a43b283b21bcac1924299301909288543cb211a88312909530eca82640c024154c3b2a0981300902f512c846a20b9142454bb2a09902d6505152eca82604b5940c3d4b2a1908310321134eca46280bb8c144d3b2918822ee3034f12c8a4620980684bc53211a881f01894f12ca628407586153c4b298a011d6183881441209110c20a4068007e1a8) (a4N (a4N a4Z
 (a4U 0xc2eecac6e4eaa8e6ea42c4a8686224018054092030a0c80a4091062054038007e00b) a4Z)
 (a4U 0xe4cca88d0eb04ac30ec84d30426628a4026152d0e86a421289245cc33a11a8849448952d0ea826412392154b43aa098148e483809421241180c40a8091070007e089) a4Z))
 (a4U 0x42b0a3c132ab21b832a1c18bb3b1a91810a1084c5bb22918823d209316ec8a42608f4814c5bb229081a3d203536ec8a46208ea8254dbb22909823aa05536ec8a42068ea80bdcc329a10822a511172ec8a46208994245cbb229098226505172ec8a420689940cc5bb2a19081ee309316eca862407b8c14c5bb2a18811ee303821481140c4098062029007e1a8) (a4N (a4N (a4N a4Z
 (a4U 0xac6eecaca8b04eac2306e4c428628046112f4c682a416844243cd31a09285a7105530ec8a264165c40c54bb1a8a1052d089134ec6824a159c2154c3b22899050f083821411240c08a0498068054032007e0ca) a4Z)
 (a4U 0xcaa90ec4c8ecea270ae48ec8a2268446020f530ca82461274413d4c32a0901c9d103530eca684212630454c3b2a109847ec05530eca842071fb00c3d4b2a11884703090f52c8a42611b0c143d4b229081c6c3038094412110a0a4098068052007e109) a4Z)
 (a4U 0x32b43a9abb2129b3a3c2a18cb218c2189090054c33aa109834b085530cea84206d2c20d43cb29218833891152f0c846a20d8242543cb2990a031a90550f2ca64208c6a40cd3b422918828e4a134ed0864a20cf1224d3b42990a028a48534ed0a64208a2920d4b43aa19082aa1a150d2e84a620a70645434ba91a082c618952d0ea26480a786154b43a8990229e183821411209140c40a8070007e1e8) (a4N (a4N a4Z
 (a4U 0xce4286eca8ec4ce628a2684c064a21805421203141090c10a8092064058030807e00c) a4Z)
 (a4U 0xce4ca2e0ca868ca2e8cec846862a406241370eca8420752180d5bc32a0901d48503821409241180c10a8094048432007e04a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLLRLR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xa2c8cae0ca90c86ce42ec86406484262a1370ec86a241461814dc3b21a88151860356f0c68a2414614155bc31a2881518503881441211120c20a4091048838007e08a) a4Z)
 (a4U 0x8af0ca68e0ca8650caa70cca6e4046224281530eca6842109b0454bc32a189038ec0552f0ca86204e3b00bcd4321a908424611172eca86240e098145cbb2a188138260312f4c8a4260e294144bd3229081b8a503881441221110a4092048838007e109) a4Z)
 (a4U 0x32a2a3b1b3aa124298bbb1a144309a8981010854bc322990827290952f0c8a62409ca4154bc3229881272903350ce68a420ae1844d433a29188286609350ce8a4260a19814d433a29081a866030f4d286a4208b0a443d34aa11882162890f4d2a84260858a143d34aa1081a16282f2d506a84208b0643c354a291881f2188f0d528a42607c8613c354a290819f21838114413010a0c80a4052007e1e8) (a4N (a4N a4Z
 (a4U 0x3abb129bba93b2a4320a9a3102089183d4c3299200dc91098414052030a0c80a2091060854038007e02b) a4Z)
 (a4U 0x3b240abac3b132ba3a1b43210a98921018853cc321a9084d92094f30c86a2413648153cc321a8814d9203512eca6842106c22544bb29a09041b085512eca6820506c20cd3c31a29084da50934f0c68a241369414d3c31a28814da503811421140c40a2098068031007e129) a4Z))
 (a4U 0x42923239b2b22939bb2a2cc1b893b1248898010844d33a299081b10a1134cea846205342244d33aa109814d085134cea8420653420dd4bb2299081b0921752eca84620532425d4bb2a109814c905752eca8420653240d5c3b21a9081b0511570eca486205314255c3b29209814c505570eca4820653140cc5b3a1a9081b0291316cea48620530a24c5b3a9209814c285316cea48206530a0c55bb2a19081021a1512eca684204086454c3b2a19080ee189530eca862403b86154c3b2a18810ee183811441300c80a4062007e2a7) (a4N (a4N (a4N a4Z
 (a4U 0xe90ca2a66ec84eca8706ec424268c0a420f314c8642a165c414c53b2a1810d330a1134eca482615b42444d3b291820d23085803409240c40a0498068052031007e08a) a4Z)
 (a4U 0xe0870ce50ca8eca869062c86ec224a60a241350ec8a4621225014d43b229180c8940352f0ca8462125c4254bc322918845510552f0c8a460315440dbcc329a10840e3116f50ca84260e88c15bd432a1081ba23038112410a0c20a8094060858007e109) a4Z)
 (a4U 0x2a39cbc0a343a839ab3cab14429a3101909208543cb29a10835a9116f12ca84620c4a425bc4b2a10983129056f12ca84206c4a40bd44b21a90832a51116f2ca84620b914245bcb2a10982e450516f2ca84206b9140bc5cb229188310308f172c8a4260c40c13c5cb229081b103034f12c6a84208a864543cb2a190822618950f2ca8624089861543cb2a1881226183881421211140c40a2068007e1e8) (a4N (a4N a4Z
 (a4U 0x2ecce4a6eecaca90ec4a6a8642864021350ec8a46217342254c3b2a1900dbf083841411221104c20a8091064058030807e04b) a4Z)
 (a4U 0xca868ea84c8ea68a6ed0e64a0642c24021350eca84621400a244d33a190a8502285714ec8a04273a0a0d5bc31aa10853019112d4e8624a1468615c3d3229009cf8183881405241120c20a109087004c007e0ca) a4Z)))
 (a4U 0x3a8341a2b8c334a1191c3b0a12bc42b2390a180854bb42a190810f41152ed0a8462043d0254bb42a109810f40552ed0a8420643d00db4c3a299081a32814f2d0a864204bc8453cb42a118812f2094f2d0a842604bc8153cb42a108192f2034f0d2a8642046c2453c34aa118811b0894f0d2a8426046c2153c34aa108191b08372ed08a6420493045cbb4229188124c0972ed08a4260493015cbb4229081924c036d0f2a86420340a45b43caa11880d02896d0f2a84260340a15b43caa10818d0283841120a209807004c007e2a7) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x84c6c2ace26ec84f086ac6a8a062804421530eca864215718254c3b1aa090500605530ec6a820540180dbb4c2a190855c1896ed306a8241400615bb4c1aa081500183809481221110c10b008a05402c007e0ca) a4Z)
 (a4U 0x3a0b3b40b2a1b2093c1ba20bb129191a80854c3b29a108471809530eca682411c60154c3b29a08147180334f0c68a4211bd024d3c31a289046f40534f0c68a2051bd00c3d4b22990840a3090f52c8a6241028c143d4b22988140a303221141090c20a4098068051007e129) a4Z)
 (a4U 0xae6cca8d08e4e48d0646c2f072482428620a152f0ca84620d1ca0544bb289a10345205512eca26804d1480d4c33a1928833b089530cea648209dc2154c33a99200a7708372cf084a620a812454c33a192882c8489530cea86240a612154c33aa1881298483730cea846209a0a8544b3a1a908202291530cea86420800a154c33aa1900a00283811421140c40a0898070007e1c8) (a4N (a4N a4Z
 (a4U 0xcaa24ca8aecae46ec6a2862406c42814f12c8a462175c424c3d31a29085d51038114052210c0c80a4092060851038007e04b) a4Z)
 (a4U 0xc2aa2ce4ca8ae8c4e8c6ca86860406422130cf4a820653a9285cbb5290821ce84856d14ea286053a8c443cd3289201ce8309841411281104d00a2088864018207e08a) a4Z))
 (a4U 0x42933b2a32a38b9b2a14a90c3a1329a09098054c33aa1890291805530cea86204a4600d4c3b22990828d221530eca82640a248154c3b2a098128920316f2c864a209a1424dbc329a09025c50536f0ca6820497140d3cc32291881ee3212f50c86a420870c44bd43219288234309314eca84260780c14c53b2a10819e0303411141088c20a4098068007e1a8) (a4N (a4N (a4N a4Z
 (a4U 0x4eca6eca84e90686e4ace68486a24c2201811441281120c20b008c061058007e00a) a4Z)
 (a4U 0xe0ca6e4c10aced08ac8e30c6e2882462a461314eca846212f4814c53b2a1180cbd203512ec684a2115c22544bb2289903ad085512ec8a2604eb420c53cb1a12884d050936f0ca864212d1414dbc32a1900cb4503821411140c40a0898068032007e109) a4Z)
 (a4U 0x322b2a18abb3ab18b42a11ac3a11900810a055bb42291883924a156ed08426a0e99215d433aa0118b7e4832f70c84a260e48c44bdc32092983a6309314eca08642df8c0d3b44a298903701a16cf3086a420dc06454c3b2a1908366183841411281104d00a2088864007e129) (a4N a4Z
 (a4U 0xc306ac8aeb0e8cec488ce24846a420621350eca8624155d014d43b2a18815574034f12c6a82414a0c153c4b1aa081528303821209141090c40a1098068052007e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLLRL : E19B.Tree :=
  a4N a4TLLRLL (a4U 0x730ec4b0e82acae4d0860d06e2a64ceca864280421530eca864202d62054c3b2a1908069821530eca864200fe0454c3b2a118803f809530eca842600fe0154c3b2a108183f80330ed6a684200d4244c3b5a9920803508930ed6a642800d4214c3b5a990820350834f0d6a684200d22453c35a992080348894f0d6a642800d22153c35a99082034883174eca864202d1a045d3b2a1908068621174eca864200f98445d3b2a118803e609174eca842600f98145d3b2a108183e602f52d6a684200d1243d4b5a99208034488f52d6a642800d1213d4b5a99082034483134d6a684200d0a444d35a99208034289134d6a642800d0a144d35a99082034283441300d00a401a007e386) a4TLLRLR

set_option maxRecDepth 100000 in
private def a4TLLRRL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xcaec8ca8c6e2b0e846c482e248664a021530ec86a0435d44444d3b219288508309134eca462815b0c1544bb21900ad10303803409241084c40a1098068052007e08a) a4Z)
 (a4U 0x32a33a992ba131b13aaba1c213381890a0084bc532192884129096f12c8a4621042415bc4b229180c10902d4f126a4820fc92245cb3aa1098370485172cea84206dc120bcdb41a2908406290cf7128a4260fc0a133dc4a29081bf0283881421209140c10a407001a007e129) a4Z)
 (a4U 0xe08acad0e270e8a84c710eac46ac2e62448021512eca62480b4481544bb2989022d120314f2ca26480b4441453cb2899022d1103530ec8a64208ea8854c3b21928826ea09512eca684207d281544bb29a1009f4a0334f0c86a4208e9444d3c3211a8826e50914f2ca864207d141453cb2a19009f4503811421088c4098068034007e188) (a4N (a4N a4Z
 (a4U 0xae8ea4ecaca86c8ecea46c6428622401821409205082c80a4091062054038007e00b) a4Z)
 (a4U 0x31ab2a29b0b92ba333a29c4ba188209118805cbc320a91844249172f0c824a60e99225cc3b209928410485530eca08246df920d3cc32289904422a1512ec862a41040a253cc32109a83a6285712eca80426df8a0dc3cb2289183d41a14f12c82a640f5064543cb2a1908390183881441211104c20a4090870007e169) a4Z))
 (a4U 0xf2a708d24e8330ecaca506a50ec70eca42486021134eca684207248444d3b2992081c9209134eca642807248144d3b2990821c9203134ec8a64206c9883cdc329a108178610f370ca648205e1823cdc32990a0178604f370ca642085e180cd33c2299081a24a116cf2a684206792445b3ca9920819e48916cf2a642806792145b3ca9908219e483821441180d00a8034007e1c7) (a4N (a4N (a4N a4Z
 (a4U 0x3ab33ab2a1abb10c3b24290b899212180854c3b29a108595405530eca6840365500c3cd3291a085703094f12c68a2414d8c153c4b1a28815363038092111410a0c20a4098068051007e0aa) a4Z)
 (a4U 0xca70eacaec8ca8e4e90a6a8c6e8462240210f52ca8624122c4853cc32a099048d103530ec864a212230254c3b2a1081c62c030f52c86a420ec8c443d4b2192884503090f52ca62480ed8c143d4b2a0901ba8303805411241088a2098068054007e109) a4Z)
 (a4U 0xa82ca86ea830c9024ead0a826b064e60c44021512eca86420ae184544bb2a19082b6609512eca86240ad981544bb2a18812b660350f2c8a6420d5144543cb2299082ac50950f2c8a6240ab141543cb2298812ac5034d2f0a86420d50a4534bc2a19082ac2894d2f0a86240ab0a1534bc2a18812ac2834cf308a6420ae064533cc2299082b61894cf308a6240ad861533cc2298812b6183811481241120c40b008a007e208) (a4N (a4N a4Z
 (a4U 0xaceca88aee4628d0e64826284420c6a0f314ca86421724243c4d32291885d5089841405221102c10a0898068052034007e04b) a4Z)
 (a4U 0x28c1c3b832a32a19a3b3a1b0a1810929084dd3b22990852060356f0c684a214914255bcb2a1188522503821405281140c40a089804a031007e06a) a4Z)))
 (a4U 0x4029b2cb8a2ba4b1411b438b2129bc23290a18083cc532a1188187108f314ca8426061c413cc532a1081987102f12d4a4862061c223c4b5292098187084f12d4a4820661c20b54c3a99208110608d530ea6428044181354c3a99082110602d2f50a864205b14834bd4291a080da508d2f50a462803694134bd42918820da502cf314a684205b0a433cc52992080da288cf314a64280368a133cc52990820da283841411220c80b001c007e227) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x10e8caeca8b0e8cc6508cae46482420621350ec68a241635014d43b1a288158d4034f12c8a62415f8c153c4b22988157e3038212091110c0c40a1098068052007e08a) a4Z)
 (a4U 0x3832a232a2c1bc321b1a393c1931908108a84c533aa1188465205314cea8460319480d3cb422918841b0894f2d0a84620eb42153cb42a1180bad08336ed0a864210d9245d433aa1188426489750cea82460ff9215d433aa0901bfe483841421110d00a088a064038007e129) a4Z)
 (a4U 0x382a30123aabb08291bac31243a0a9190b0a1843cd322918830d1090f34c8a4260c344143cd3229081b0d103152eca86420aac22454bb2a18902ab085152eca86204aac20dcc3b2a190832ec11730eca84620c1b025cc3b2a1098306c05730eca84206c1b00bc54b229908320308f152c8a6240c80c13c54b229881320303841421210a8092064058007e1a8) (a4N (a4N a4Z
 (a4U 0xc8246eacae870ea8eac82a8426c0624150f2c8a6421730c254bc32298095ca303809421205141090c40a8092061058007e04b) a4Z)
 (a4U 0x4cea6ce0ca886f044d068b0c8e686a240221530eca86421399604db439aa10846050936d0e6a8241181414db439aa08146050356cf0a684211812255b3c29a09046048556cf0a6820518120d4b43a2990843018952d0e8a62410c06154b43a29881430183811441281120c20b008c061007e149) a4Z))
 (a4U 0xe0ca8ca86c70eab0e64cf0862ea2c424642081530eca862409de0154c3b2a1881277803512eca862409d481544bb2a188127520314f2ca846209b94845bcb28992024850516f2ca2640892140cc53b21a9082643112f50ca624807f0c14bd432989021fc3034111090c0c40a2098068007e148) (a4N (a4N (a4N a4Z
 (a4U 0x3b2a8c2b3bc2933229c29318a18911820854c3b2a1890591091530eca860255d420cc53b1a92085a03094f30c8642a1698c13cc532a1881596303805409221140c20a4098068051007e0aa) a4Z)
 (a4U 0xc3b2c41bb2bc31902329c389a31a291208844bdb2291884ae52112f6ca604832a140d3cdb2128984ae3114f36ca068432a0c0dbc4b2a09183d01a150f2ca28640f4064543cb2a1908380183841411281104c80a2090864007e0e9) a4Z)
 (a4U 0xec30c8a4e0ca86b0c8ea2ce8c6a04682624172f0c8a6240e3b0854bc329a00938cc02f370ca48260e29843cd432a1809388602f714c8a6240e09483cc5329a009380503881405221140a4091048838007e0c9) (a4N (a4N a4Z
 (a4U 0xc42ece2ec6ca8ec684a8462680a4218094112411050a0c40a2098068050831007e00c) a4Z)
 (a4U 0x3a28a3bb2b43a8a4129ab193b1189902084d43b2a0190d4f121530eca84063520c84d43b29a010d12311350eca64821540c24d43b29900a514303803411205088c20a4098068054007e0aa) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLLRRR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x29182b8b32a233abc213aa30a00b1910985d43b2a1188564a09712eca68421492815c4bb29a100d24a0372f0c6a84215fa415cbc31aa100d7e903821481211140c4089062050838007e0aa) a4Z)
 (a4U 0xe0a2cca890cacae650ae86ac8e2486602241350ec8a46210fd024d43b22918843b405350ec8a46030ed00d4bc322918844110552f0c8a460310440cc5bb21a908436311714eca824610d0c15c53b2a0901c343038112410a0c40a8090862058007e109) a4Z)
 (a4U 0x870ecaa8d050e8d2ae8eca28cb04e246026412f50ca84620b9c884bd43290a182e92052f50ca42806ba480bcc532a10982d9104f314ca84206b6440bc54b2a19082650a10f52c86a42091c243c4d32a18901df084f134ca8620477c20dd43b2921882e4c11750eca84620b7b015d43b2a1180adec03809440a4098068052031007e188) (a4N (a4N a4Z
 (a4U 0xca8aeca6ec8ce84e486c486202642a0f530c864a21734424c3d329a100dc51038054112410a0c80a1092060854038007e04b) a4Z)
 (a4U 0x6ecca8eca864eac2ca86e82730a048226401530eca86420f692154c3b2a1900bda4832f50ca86421048a45bd43229188412289512ec8a4621000a1544bb229180c002832f14c8a6421048645bc532a118841218950f2ca8462100061543cb2a1180c00183881411221140c08a4092070007e149) a4Z))
 (a4U 0x398cc2943b321418b22b8a4c3b11c3b12a29098054c3b2a19081d01a1530eca684207406454c3b2992081d0189530eca642807406154c3b2990821d0183881501240c40b0068007e0a7) (a4N (a4N (a4N a4Z
 (a4U 0xeb084ca82aeecaac863064ec2c66408420f152ca8642169c443d44b2291885a7109530eca8640369440c4d3b29a108529091152ec6a48214a42254c3b2a1900d0d083805421240c08a1098068054032007e0ca) a4Z)
 (a4U 0x84cca90e8c48ce6ad0462eea482260a0462172ed0a68421111245d3b42289183a648574ed08a2406e9920d3cc329a1084443112f50c8a2460e98c14bd43228901ba63034ed308a6420f086453cc31a12884661894f30c8a2460e106153cc3228901b84183811441281120d00a408a060807e149) a4Z)
 (a4U 0x4392b3c380b2a03b212a411b32138c218a918854c3b2a1908362701750eca86420cb9845d43b2a1908306609750eca86240c19815d43b2a188130660334f0c8a6420cb9444d3c322990830650934f0c8a6240c19414d3c322988130650352ed08a6420d59244dc3b2291882ae489370ec8a4260ab9214dc3b229081aae483530eca86420ca8c454c3b2a1188328309530eca84260ca0c154c3b2a1081b28303811421241180c40a8092007e228) (a4N (a4N a4Z
 (a4U 0x8c6ca84caca64c8a8c402a20686421803481209120c04b008a06105402c019007e00c) a4Z)
 (a4U 0xcaae8e8acb04cec8e6cea84684242062152f0c6a8241505044d3c32a1900d3d4032f14c6a48214b0c243d4b229009d0e303841221105088c20a1098068054007e08a) a4Z)))
 (a4U 0x32143a9ba200c3b2bc329941321cb9a1318a900854c3b2a19081b7811530eca846206de0254c3b2a10981b7805530eca842066de00d4c3b2a19081b2701570eca864205598455c3b2a1188156609570eca842605598155c3b2a108195660336f0c8a6420559444dbc322918815650936f0c8a4260559414dbc3229081956503370eca86420669244dc3b2a118819a489370eca84260669214dc3b2a108199a483530eca86420548c454c3b2a1188152309530eca84260548c154c3b2a1081952303421241180c40a8092007e2a7) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x6f0ac2ecaad0e6f084cc462e842a640821530eca8046364c40c4d3b29920854c309134eca64281528c144d3b2a0901d463038054092110a0c20a4098068054007e08a) a4Z)
 (a4U 0x32b2a324399b4123c3aa0c1b09189210828544bb2a188147920334f0c8a24611d9484d3c3218a9045c50934f0ca8024716940d44bb29a10846a311512ec862a40f78c2544bb2a0109bdc3038094111050c0c40a2098068007e0e9) a4Z)
 (a4U 0xa06ec90ceeca868af04ec6a2330c6a42826401530eca82460d160154c3b2a0901b45803512cea86420d242854c33aa1908275085530cea864029d420c54bb29218826a491172eca864208112145cbb2a1900a04483316ce8a64209c0a84c533a11a882a6289314cea24680938a14c533a8918224e283409211140c20a4098070007e188) (a4N (a4N a4Z
 (a4U 0x31b3b29b413aab9a3ab192a1909208804d43b2129885d2308f350ca64281758c14d3c32298095bc303809421211141084c10a8092064058007e06b) a4Z)
 (a4U 0xa8cac86eca2ac24ece84e8ca240606482134ed0a68421411245cbb52298904fc4836f50ca64821410c243cd32289904fc303821409281140d00a108c062018407e08a) a4Z))
 (a4U 0x2b43bb2a1c21333941a24138b3a091098829854c3b2a19082a9301530eca86240a948154c3b2a18812a520334f0c8a6420a7448453cb2a109829f10514f2ca84206a7c40dcb43a9a1082a0c11370cea48620a6b014dc33a92180a9ac02f134c86a420918c43c4d329920821c3090f52ca84260778c143d4b2a10819de303841409090a2098068054007e1a8) (a4N (a4N (a4N a4Z
 (a4U 0x1a092b0a29b13b29a32a183291a08108354c5a1a810db2183881421211140c10a4092070048428807e02b) a4Z)
 (a4U 0x3b2c3aa3293b43aa2a1b8ab42090a19190805d3c32992084d890972f0ca8264134a415cbc32a09814d2903750ec684a210fa225d43b22918841e885750ec8a460307a20dd43b21a9084da311572ec8a64212f8c155cbb229900cbe303811421281140c40a2060858007e129) a4Z)
 (a4U 0x8a30ca68e0ca86b0c426eaae64c046c24281530ec8a6240f630154c3b2298813d8c02f350c8a4260f19813cd43229081bc6602f314ca84260f19413cc532a1081bc6503881411241120a2094048838007e0c9) (a4N a4Z
 (a4U 0xa4ee8aae84ce4ca8ce64ca86206860422152f0ca842615614145bd32299084f85036f2d08a4261560a14bdb52a19084f8283805481241120c20b008c060819007e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLLRR : E19B.Tree :=
  a4N a4TLLRRL (a4U 0x4283b21aa43b3b21921c3b0b4293ca0ac09118084d43b21a90810f411530eca6842042d0254c3b29a09010b405530eca6820442d00dcbc329a10811f301512eca4862044482544bb292098111205512eca4820644480cc3d321a90811b1114f12ca684204644253c4b29a0901191054f12ca6820446440dcbc329a108112c0972f0ca6824044b015cbc329a081112c032d16e8a6420410c84b45ba91a080dc3092d16ea46280370c14b45ba918820dc3038210c0a1098068054007e267) a4TLLRRR

set_option maxRecDepth 100000 in
private def a4TLLR : E19B.Tree :=
  a4N a4TLLRL (a4U 0x3a1c2c2994a3923b298b9a342432991acc3b0090804c3d32a190809b11130f4ca8462026c424c3d32a109809b10530f4ca8420626c40d4bc329a10808ec1152f0ca6482023b0254bc32990a008ec0552f0ca6420823b00d44bb229908074a216f30ca6842014a845bcc3299208052a096f30ca6428014a815bcc3299082052a0316d2ea684200e92445b4ba9920803a48916d2ea642800e92145b4ba9908203a482f14d28a64201a8a8345bca9a108064290d16f2a64820190a2345bca990a0064284d16f2a64208190a0b43d4a2990805e1a0d2f50a684200c86434bd4299208032188d2f50a642800c86134bd429908203218388142124094070007e366) a4TLLRR

set_option maxRecDepth 100000 in
private def a4TLL : E19B.Tree :=
  a4N a4TLLL (a4U 0x2a0d1cc121c3b21b28c3cbb2918a4c3b29c3b2910008544bb2a1908023821512eca6842008e04544bb299208023809512eca6428008e01544bb299082023802f14d2a8642005c283c534a9a108017090f14d2a6482005c223c534a990a0017084f14d2a6420805c20dd44b2a19080169217512ca6842005a445d44b2992080169097512ca6428005a415d44b299082016903156eca8642008988455bb29a108022611156eca6482008982455bb2990a0022605156eca6420808980d5bcb2a190801652156f2ca684200594455bcb29920801650956f2ca642800594155bcb2990820165030f6d2a86420058a843db4a9a1080162910f6d2a64820058a243db4a990a00162850f6d2a64208058a0d4c3b2a19080281a1530eca684200a06454c3b299208028189530eca642800a06154c3b299082028183441300c80a4007e465) a4TLLR

set_option maxRecDepth 100000 in
private def a4TLRLLL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xae46caca84c6aeae46ccf0860628482021316ec6a8421568a45cd33aa0109cf028350f6ca648215686244b53a29009cf0183881441209120c20a4091070048407e08a) a4Z)
 (a4U 0x902e8caeca8b0e8d06ce4ce84264a420621530ec8a4620fad0154c3b229180beb403530ec864a20f9c4254c3b2a09903df105530eca82604f7c40dbcc31a92083ca309516eca82640e60c1545bb2a09813983038412110a0c08a2098068054007e109) a4Z)
 (a4U 0x6a2ecae830e8ca446ecad068f0ca4840860221350cea684208b424454b3aa19081f3089152cea862407cc21454b3aa18811f3083714eca684208b2445cd3b2a19081f2909734eca862407ca415cd3b2a18811f2903172cea864209892245cb3aa1890262485172cea8620498920d4dbb2a1908262309536eca86240988c154dbb2a1881262303821501240c40a806101a007e1c8) (a4N (a4N a4Z
 (a4U 0x26eca2a8cca84e8ca8ec6840a046622152f0c468a216e8624b5459aa0815b6183821441301090c80a0894061052028407e04b) a4Z)
 (a4U 0xae2ca8b0ec60ec8af0865086a4c084c4622114f6c6a48213694245bd32a09184b450516f4ca824072d140cbd5b29a1084da3112f74c8a42612d0c14bdd3229081cb430370f4c8a64210d8644bc532a11884361894f12c8a6420ff86153c4b229900bfe183881441209120c10a2094068007e149) a4Z))
 (a4U 0x32b9c43832a1bb2a0418b2ac213c0a93b10a0918543cb29920818b10950f2ca6428062c41543cb29908218b103750eca684206f3025d43b29a0901bcc05750eca682046f300dd4bb29a1081a8a11750eca486205d2825d43b292098174a05750eca482065d280dd43b21a90816a891750eca6842039a225d43b29a0900e6885750eca6820439a20cbdd322990814e320f572c86a420540c454dc32921881343095370ca482604d0c154dc329208193430382141128094064058007e267) (a4N (a4N (a4N a4Z
 (a4U 0x3329b40ba9c3b1329b8c2923a1a90908204d433a9a10854049152ed0684a215d92254c33a29098582485530ce8a20474f120cc533a9a108576291512cea84261640a1544b3aa0811d742838114212091050c0c40a2098070007e0ea) a4Z)
 (a4U 0xe4ae0ca86a8ed0c86c682f0e4c26028244a1714ce8a64211fa815c533a29900c7ea036f2d0a864210f2245bcb42299083de8856f2d08a6402f7a20cd3b421a90842c491370ce8a6241031214dc33a2988140c4838215012110c0c0894062038007e109) a4Z)
 (a4U 0x3832a39330ac3841322ba419413a30990a0a9854c3b292188335211530eca68240c548154c3b29a081315203530eca486209ec2454c3b29a09020d085530eca6820483420dcbc322990830652172f0ca86240be1415cbc32a18812f8503512eca84620b88c8544bb21a90831e311512eca62840b80c1544bb298a012e0303821441108c10a4098068007e1a8) (a4N (a4N a4Z
 (a4U 0xcec2ca6cea8504eaac26ea826446802134f0c4a8621758c254c3b2a18095d4303809441205121090c20a4098068051007e04b) a4Z)
 (a4U 0x3832a293c3b2329b3a2bab21190a008990544bb229908519211512ec8a620545c80cc3d3229881515103841409084c20a8091064058032007e06a) a4Z)))
 (a4U 0xe8a51004eca8ace86924ec8b0c2f0c82a602246152f0ca684205644454bc329920814910952f0ca642805244154bc3299082149103712eca86420502825c4bb2a1890140a05712eca8620450280dc3cb2a190815692172f0ca86420552425cbc32a189015490572f0ca8620455240dcc3b2a190811a8a1730eca846203ea225cc3b2a10980fa885730eca842063ea20d5c3b29218815a609570eca482605698155c3b29208195a603841481220c1054038007e247) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x8ecca8c8aea8c4c8a6f0a4860462624021370ec6a2481508a155c3b2a19084ee28374d2ea68241468644534ba98a1055a18916d4ea642813d8614c3db2289904f0183881405209120c20a109407004c007e0ca) a4Z)
 (a4U 0xeca8864eca868e2c470eaea8626242ac041530eca8642112e0154c3b2a1900c4b80334f0c8a642112d014d3c3229900c4b4030f74ca86421090c443dd32a11884303090f74ca82460fe0c143dd32a0901bf8303221141088c10a4098068052007e109) a4Z)
 (a4U 0xaed0e08ca40c86ece870c62b064ec264282a41516ec8a4620c1a88545bb2909a02f8a05516eca42608be280dcc3b2299082e6921712ec846a20bb2425cc3b29a0902d4905730eca68204b5240dc4bb2a19082028a1730eca4682092a225cc3b2920981e2885730eca4820678a20cdc3b211a8831050934f0ca24860b71414d3c3289201adc503841421209180c1068034007e1c8) (a4N (a4N a4Z
 (a4U 0x20ba30a3ab2a23a9b3b29a98101910885bb542299085ce188f4d706a42816e06144dd3a298905b0183821441301090c80a089406045102a007e06b) a4Z)
 (a4U 0x2bb2b3bb2299abb0cb412c9c0b9192089200544b3aa09904e50a1530cea8246120420cd43b29a0904bc511530eca64281381414d3c32990824ba503314ec8a2461378c84bd4321a9084ca3112f50c864a21358c24c53b2a0091ccc303811409205140c20a4098068007e129) a4Z))
 (a4U 0xec84aca86904aeea6c8b0846cd06e460204221530eca648208960254c3b2a1890223805530eca8620488e00d5c34a9a108216491570d2a824608492155c34aa0901a12482f172ca86420858c83c5cb28a118212304f172ca28406848c0d3b4c29920820e189530eca864207506154c3b2a19009d4183441281110d00a408a060807e188) (a4N (a4N (a4N a4Z
 (a4U 0xb04e0ca88e2e6c90ca506c8e6c8242a641734eca862416a2445d43b2a189059a903734eca8624152a245d43b2a1908514883821411241180c08a0468054032007e08a) a4Z)
 (a4U 0x10ec8a2cef0caf0ca8c6a84ca4e264284062114f2ca8620527c40d4c3b29920843ac09530eca82406fa300c3d4b21a9083e43110f52ca624810e0c143d4b2989023dc3038054112090c0a4098068052007e0c9) a4Z)
 (a4U 0x32a03c1b343aa1b420ba31bac9a3909098289054c3b291a08364c09530eca46280d930154c3b291882364c0352cf08a6420b39284d33c291a082c448934cf0a46280b11214d33c2918822c4483821411241180a8094070007e0e8) (a4N (a4N a4Z
 (a4U 0xce246aee2cec8e46c8a864208642a1811421205109082c80a4092061054038007e00c) a4Z)
 (a4U 0xac4ca8ac6e290e2aae4cec86280606442134ed086a241409214d3b421a8815024836f50c86a241408c15bd4321a881502303811441281120d00a408a061018807e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLRLLR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xe2aae2e8ca4ae4c88e6cca86860406422134ed068a241469214d3b41a288151a4836f50c86a241468c15bd4321a88151a303811441281120d00a208c061018807e08a) a4Z)
 (a4U 0x2bb2b22b2139a3b2b3c228c0ba10981011885d433a1289841049174ed0842a610092255c33a8982137e483314ec8a4261040c84bd43209298402309316eca62084df8c0d3b4c2992083761894ed30a64280fd06154c3b2a1809372183809441281110d00a408a060407e129) a4Z)
 (a4U 0x32a2b239a3a9b141bb2b4218babc20908180905cbc321928823e90972f0ca4268081a415cbc3290982206903350ce84a620ad9844d433a89920284605350cea26408a1180cbd3421a9081f22912f4d0864a208e0a243d34a990a01dc2850f4d2a64208770a0bcb542a11882621a0f2d50a486208a0643c354a91a081fa188f2d50a24860760613cb542892019d81838114093010c0c80a2054007e1e8) (a4N (a4N a4Z
 (a4U 0xeaca2ee8ce42ca864cea884626c4a2018414032050a0c80a2091064050838007e00b) a4Z)
 (a4U 0x3a333aa034398bab13b2a42a18b8a99101884dc3b2291884da609172ec8a42613198145cbb229081cc660356f2c68a4213694455bc32192884e250974f0ca824612f9415d3c32a0901cbe50356f0c8a64210292455bc32a118840448934f0ca86420fe9214d3c32a1900bfa483809441211180c20a8094032007e169) a4Z))
 (a4U 0x90eca662f0a4a8d0ca4f4b30ecac87244208621316cea86420734844c5b3aa11881cd209316cea84260734814c5b3aa10819cd203134eca864205744444d3b2a118815d109134eca842605744144d3b2a108195d103134cea864205842444d33aa1188161089134cea842605842144d33aa1081961083730ec8a6420562445cc3b229188158909730ec8a4260562415cc3b229081958903370eca86420561444dc3b2a1188158509370eca84260561414dc3b2a1081958503821440c80a4062038007e287) (a4N (a4N (a4N a4Z
 (a4U 0xaececb04ed0a290cea4eac6228646480218094113010a0c20a4098068054007e00a) a4Z)
 (a4U 0x203b1a3b321ac3413c2b9a1c322a90899008544bb21a908491211512eca8624122481544bb2a1881489203512ec86a42125c44544bb2a1908459105512eca8640316440cd3c31a920840a50974f0c8a4260e79415d3c3229081b9e5038094210c0c10a4098068032007e129) a4Z)
 (a4U 0x70ec2d28ea8e304650ad0ca4eea4904a8620214cf128a6420b3c24533c4a291882cf0894cf128a4260b3c21533c4a29081acf0836ed128a6420b3a245bb44a291882ce8896ed128a4260b3a215bb44a29081ace883821441300d00a406801a007e108) (a4N (a4N a4Z
 (a4U 0xcaec62ae8eace50e6482864242ac861803409211104c20a4098068054032007e00b) a4Z)
 (a4U 0x6e24aee0ca90c4a4e2cea8c4048a628261370ec6842a14d98155cbb2a1018d3260336f0c68a2414b14455bcb2a1810d1e503881409241120c40a109044a038007e08a) a4Z)))
 (a4U 0x6b0ed0c86e4e90ca6070ecaae6512ca8442802212d0f4a68420664244b43d2992080f50892d0f4a642803d4214b43d2990820f508370cf4a86420662285c33d291a080f488970cf4a462803d2215c33d2918820f4883530eca86420679a045d3b2a19080f0609174eca862403c18145d3b2a18810f060372cf486a420641245d3b4aa19080ca48974ed2a86240329215d3b4aa18810ca4830d2f48a6420640a843d34a9a1080ca2890f4d2a68240328a143d34a9a0810ca283841421300d00a101c007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xacec8ca850e2b0e8c66e82c268446a021530ec8a6205614484d3c329a090575111314ec86a403448c454c3b29920850c309530ec8462a15f0c154c3b211882d0e303803409241084c10a2098068054007e0ca) a4Z)
 (a4U 0x8c2e8c6aa6e8cc62e88ca50e84604a62402170f2c86a4210ba445bc4b2289903d49056f12c8a2604f5240cd3c31a9208466488d4f30a82460fd121353cc2a0901bf4483136cea68420fc8a43b5cc1a92083be288cf5128a6420dc0a133d44a29900b70283881411241108c40a207001a007e149) a4Z)
 (a4U 0xca8d064a4a2cecea86a870e5308e620642820150f2c8a6420cda42543cb22989033690550f2c8a6204cda40c54bb1aa1082b8491152ec8a462089122454bb229098224485152ec8a420689120c4d3b29a1082b8291134eca84620890a244d3b2a1098224285134eca84206890a0d4c3b2a19081fa189530eca862407e86154c3b2a18811fa183881441221110c20a4070007e1c8) (a4N (a4N a4Z
 (a4U 0x3a29c2193ba932a1a2b988b192b1200854bc3229900dd5103805421241090c40a8092061058030807e02b) a4Z)
 (a4U 0xa4eecae2ca8850ecae86530a482862c4620152ed08a6421399244dc3b229188494489370ec8a4261251214dc3b229081c94483811421241180c40a8092070007e089) a4Z))
 (a4U 0xe0ca8ca86870eab0e86504ec2a862e264420c1530cea86240a2e0154c33aa188128b803512eca84620a2481544bb2a1180a8920314f2ca864208e9484dbc329920823050934f0ca48620861414d3c3292180a18503512eca68420908c453cc32992082643092f50ca62480778c14bd432989021de303411141088c40a2098068007e188) (a4N (a4N (a4N a4Z
 (a4U 0x3ac32140a3b32bb2a1bc3209190aa018904c53b2a19085a7105314eca8640369c40cc53b2a1908571089314ec6a842157c214c53b1aa100d5f083811421240c40a2098068050831007e0aa) a4Z)
 (a4U 0x8ecaf048c2eeb08cca690ec4a2642a20641350ec864a21355024d3c32291884d340534f0c8a460334d00d4c3b1a128843d089530ec8a2640edc2154c3b2289813b70830f52c8a6241318c143d4b2298814c6303821241110c40a0898068052007e109) a4Z)
 (a4U 0xce82c8a90eaceca8b04e6e8c2464a240621512ec842a60ef482544bb2882193bb203512eca24860eb442544bb2091a83b3105512eca04862ea440d5c3b28a11839e51174f0c8624a0e29415d3c32881a137a503841421090c08a0498068034007e109) (a4N a4Z
 (a4U 0xaec24ec86a90ecec6908ac28246a6042152f0c6a842155d044d3c32a1810d554032f14c8a46214d8c24bd432298815343038092211050c0c20a1098068054007e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLRLL : E19B.Tree :=
  a4N a4TLRLLL (a4U 0x82f0d2a8c46e8ca5030eca8ca490e723046a60420152ed0a6842026c2454bb429920809b08952ed0a6428026c2154bb429908209b0836f30ca6842026a445bcc329920809a9096f30ca6428026a415bcc329908209a903730cea864202a9885cc33a9a1080a6611730cea64820299825cc33a990a00a6605730cea6420829980cdbb42299080744a1350cea86420149244d433aa1188052489350cea84260149214d433aa10818524834f70c8a64201d0c85c53b2a1908052311714eca84620148c25c53b2a1098052305714eca84206148c0d4c3b2a190806a1a1530eca684201006454c3b299208040189530eca642801006154c3b299082040183821501240c40a8007e386) a4TLRLLR

set_option maxRecDepth 100000 in
private def a4TLRLRL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x18bb12b2a3aa18abb21a1c3120311809085d43b19228856a289530ec86a241560a154c3b21a88155828374f0c8a6421408615d3c3229900d02183821481241110c40b0089062050807e0aa) a4Z)
 (a4U 0x8ece84cac8ea4a4c8eca86f04680624260214f12ca6842100a44543cb2992084009094f12ca24860dfa40cdc3b298a103f0488f4d30a60842db920c4d33a298903f02a1314ec84a260fd8a44bd4328981236a283881411209140c20a4070018407e109) a4Z)
 (a4U 0x23b302bc21a399242b139c3b0b20ac0a99108054c33aa19082cac21750cea48620afb015d433a92180abec0352ed0a46820b4ac05c4b3aa190826aa21730ec846a208da82544b3a89218204a05512cea2480681280dc3cb2192882b090952f0ca468209f24154bc3291a00a7c903314eca48620a48c44bd43299208260309512eca46820930c1544bb291a00a4c3038114092811208c064058007e1e8) (a4N (a4N a4Z
 (a4U 0x32ba9bb11b2b9a339b2121908812288543cb2a19085c1111821405209082c10a8094064058032007e02b) a4Z)
 (a4U 0xea48ea0af0c68eac2d08f0a682c028646241374eca864212b9814dd3b2a1900cae60334f6c6a4821371424dbd32a09184b250536f4ca824072c940dcc3b1a920842c489730eca84620e39215cc3b2a1180b8e483881411221140c40a0892038007e109) a4Z))
 (a4U 0x3832a3a1429a428b22b91ac3219489423990b08054c3b2a19081c91814f12ca8462071c4253c4b2a10981c71054f12ca8420671c40d4bb42a190818f08952ed0a8624063c2154bb42a188118f08352f0c86a4206d30454bc32a1188180c0952f0ca842606030154bc32a1081980c0352d0ea86420669284d343a9a10810e49134cf0a468203d9224d33c2918a00f648534cf0a462083d920cbb542299080e41a12ed5086a4205b0644bb542992080e21892ed50a64280388614bb542990820e2183821441210a8094070007e2a7) (a4N (a4N (a4N a4Z
 (a4U 0xcd06ea8d0aeec64ae86ec6a886a42422012f14ca864215da444bc532a091858c9052f14ca842074ea40bcd43229188576608f350c8a4261631813cd43228901d3a603821441211109084c80a4052038007e0ca) a4Z)
 (a4U 0x8ec108aee8d046ca686ecaeac846a2442201750ec6a84210db045d3c31a920840ec0972f0c8a2640e8b015cbc32289813a2c02f730c6a4821029823cdc322918839e604f370c8a4602e7980bdc4b1a2908486510f316c8a6421149413cc5b229900c52503881421211108a409204c038007e149) a4Z)
 (a4U 0xa84ece6c88d0aeeca86cb086506e4a60204221530ec8a6420d560454c3b2291882ad809530ec8a4260ab60154c3b229081aad803572d08a6420a512255cb4229890294485572d08a6204a5120bcdc32a1908294308f370ca86240a50c13cdc32a18812943032f70c6a8420d4064355cc229188240188d57308a426090061355cc229081a40183421281140d00a408a061007e1c8) (a4N (a4N a4Z
 (a4U 0x6ecaae4e862ad0a6ec46228c4a648020f152ca68205740c443cd3298a105d03098114092031050a0c20a4098068054007e04b) a4Z)
 (a4U 0x43b322b2a3a2b1321abac1218118989008545bb1a1288504289156cea820473a8a0cc3db29a10851a19130f4c862a413d0625d34ba28118cf0183881409241120c20a1094070048407e0aa) a4Z)))
 (a4U 0xc84aeeca868ae2ca506c8e7084b226d04062420150f2ca684205fc42543cb29a09017f10550f2ca682045fc40dcc3b2a1908162a21730eca86420532825cc3b2a189014ca05730eca8620453280cdc3b29a108126491370eca864203f9224dc3b2a18900fe485370eca862043f920c54b3aa19080c82a1734ec86a420418a45cd3b291a080c2289734eca46280308a15cd3b2918820c228314d2e8a6420350684dbc329a1080bc18936f0ca682402f0614dbc329a0810bc183881421240c4091070007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x2339b082b9b323ac3a1b8b2a289921010845cbb229188572609570eca846214d180cdbd31a290857e51116f4c8a46215b94255bc32a1908532503809405281140c40a109804a032007e0aa) a4Z)
 (a4U 0xe90ca90eca86708eccf0a4ec4686424a2201350eca2648118d00d4bc329209841511152f0ca4628112c4154bc32920983ab1036f50ca842610d0c8545bb28a11838e311714ec824a60ff0c2545bb2818a137c3038092410a0c10a8094060458007e109) a4Z)
 (a4U 0xed0a2ad080eb084c8ecaca870c842e64026421530eca86420cae0454c3b2a1908329809530eca86240ca60154c3b2a1881329802f752c8a4620c81823dd4b229098320604f752c8a4206c8180c5cd32a11883205091734ca84260c814145cd32a1081b20502f752ca86420c71243dd4b2a1908242488f752ca86240909213dd4b2a1881242483421241180c40a8092031007e1c8) (a4N (a4N a4Z
 (a4U 0xae2cca88f0ca4c6f08a248642c46a2014f12c68a241740c443cd31a90a05c83058054212091030c0c10a8092064058007e04b) a4Z)
 (a4U 0x233b832a22c1b42a1aa1b91c3929810908b05c5339a2908490a09714ce68a241242815c5339a2881490a036f2d06a842115a225bcb41aa0904568856f2d06a820515a20d4c33a9a108436489530cea682410d92154c33a9a0814364838115012210c0c4092061038007e129) a4Z))
 (a4U 0x10ac48f02caac86e0ca86ec6a3064ec60248241314cea846209c4824c533aa1098271205314cea842069c480d4db3a2990826ea09536ce8a62409ba8154db3a2988126ea02f72d08a4620981223dcb4229098260484f72d08a420698120d45b3aa118826c289516cea842609b0a1545b3aa1081a6c2838215010c0c4098061032007e188) (a4N (a4N (a4N a4Z
 (a4U 0xcaad0ec40ce82ca6f0e624c2864648a21530eca8624160c2454c3b2a180953d0834f30c6842a1680c13c4d3229081d96303805441209120c20a4098068051007e08a) a4Z)
 (a4U 0x23b3c3099c2a30aa3ac3b11bb12a9189200854c3b2992084a2c09750eca86421283015d43b2a1900ca0c03811421301088a4098068054007e069) a4Z)
 (a4U 0x31a389a8b9b3a13932b9b2a32a1a810210885343ca9209836d81170d2ea62840db6025cc3b2990a036b8031752ea84620db188355bca8992036c605374eca28640da980c3b5d2a1908368183441301084c80a4092050829007e0e9) (a4N (a4N a4Z
 (a4U 0xcc6eec2ce4ca8ec486a8642480a621809411241121084c40a2098068050831007e00c) a4Z)
 (a4U 0x320b22b832a4311ba8b29bb101a91098a055c3b2990a054a605570eca8246151980d5bcb2a1098550503881409221140c10a409044a038007e06a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLRLRR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x1ab8b103b1a213ab2a1a2b98a0b129810845d3b229908566611374ec8a46215e9824dc3b229900d2060356f2ca846215f94245bcb229900d7c503809405281110c40a209804a034007e0aa) a4Z)
 (a4U 0x23c0a32bc2a13b2a32c11c20bb1b1090188544bb2a190843f209512eca862410fc81544bb2a188143f203512eca684210f442544bb29a09043d105512eca682050f440d4c3b1aa108404509530ec6a82410114154c3b1aa0814045038114210c0c40a2098068031007e129) a4Z)
 (a4U 0x10e48cf06ca4cae2c6e28f0c46ca86426a840212cf14a84620b14224b3c52a10982c50852cf14a84206b1420dbb452a11882c48896ed14a84260b12215bb452a1081ac4883811441300d00a406801a007e0c8) (a4N (a4N a4Z
 (a4U 0x3ab2b90a33a1b2a1b90aa21099b0a810454bb219280dc91098414052030a0c08a8091064058032007e02b) a4Z)
 (a4U 0x62e8ed0e0ca86e8a50c6af064c8a4c826421156eca846212e181455bb2a1180cb860314f6c8a46212e141453db229180cb8503530eca86420f612154c3b2a1900bd8483881411221140c08a4092038007e0c9) a4Z))
 (a4U 0x14ab1aa44b2413abb1c141b2b8a4c3b289a0108543b4aa19081c309150ed2a8462070c22543b4aa10981c308550ed2a8420670c20dbc34aa19081c28916f0d2a8462070a225bc34aa10981c28856f0d2a8420670a20d4c3b2a19081a21a1530eca684204c86454c3b299208132189530eca642804c86154c3b299082132183821441300d00a4068007e1a7) (a4N (a4N (a4N a4Z
 (a4U 0x33c29b393b29bb3a9a42b190a109a8209044bd3229180d9b103314ec8a26415e422454bb228990517083811441204c20a4098068050832007e06a) a4Z)
 (a4U 0xac2ee4aeca890ac7270eccea82846602241350ec8a462126d014d43b229180c9b40352f0ca846211bc4254bc32291883e510552f0c8a4602f9440dbcc31aa108436311714ec8a4620e88c15c53b229180ba23038112210c0c20a8094060858007e109) a4Z)
 (a4U 0x50eaeca8eca82904cea8e4730a82462c46201530eca86420d8e0454c3b2a1188363809530eca84260d8e0154c3b2a1081b63803370eca86420d61244dc3b2a1188358489370eca84260d61214dc3b2a1081b58483421241180c40a8092070007e108) (a4N (a4N a4Z
 (a4U 0xca82486ea8ac48ac6264200ca28641809403205180e009108c05404a032029007e00c) a4Z)
 (a4U 0x10ad06c8ae90aeceac4ac4e88462420621350eca86241505044d3c3229900d3f4032f14ca648214a0c24bd432a1081d0c303821205141088c40a1098068052007e08a) a4Z)))
 (a4U 0x3c21b2bb2a3b2a0b24c1921bc354aa09909890054c3b2a19081b5811530eca846206d60254c3b2a10981b5805530eca842066d600d4bc32a19081b3281530eca864206bc8454c3b2a11881af209530eca842606bc8154c3b2a10819af203530ce8a64203642454c33a291880d9089530ce8a42603642154c33a290818d9083370eca86420661244dc3b2a1188198489370eca84260661214dc3b2a1081998483350ec8a6420310a44d43b2291880c4289350ec8a4260310a14d43b2290818c4283421140c40a2098070007e2a7) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xceecaca8cae42b04e702a6c268446802134f0c6a84216444454bc32a1810d8f103152ec68a421530c444d3b229188528309134eca64281598c144d3b229081d263038054092210c0c10a4098068052007e0ca) a4Z)
 (a4U 0x2b0b2a2b1b93b2a1a4139b1c30a9a01010884dbc31a290841251156f0c6a48210b9425d3c32a091841050574f0ca8240704140cbd3421a90842e291314ce8a4620f50a14c533a29180bd42834ed3068a420fc86453cb4299208406189712cea82640fc0615c4b3aa09813f01838114213010c0c80a0892064007e169) a4Z)
 (a4U 0x1bab82142b2b930b2a1a1c13bc1a890a131808545bb22918832ca21516eca62840bca81545bb298a012f2a03730ec8a6420c92485c4bb2899202e0905712eca26408b8240d44bb2a11882308a1730eca64820ac2225c4bb28a118218885712eca2840686220cd43b292188328511350eca26480b79414d43b2899022de503811421241180c4068030807e1a8) (a4N (a4N a4Z
 (a4U 0xcaea2ca8ce6ce84e426c462808642a0f530c864a2175c4253c4b1a2900dc91038054112210c0c80a1092060854038007e04b) a4Z)
 (a4U 0xae6ecaec6a84ec8aa6ecca86240806422136ed4a084633f12445b3d210982cf04830f74ca804633f0c84b5d3a09182cf0303803441281110d00a408a060418807e08a) a4Z))
 (a4U 0xc8ea686eca6ca8eac6e8b304d08e6442002421134ce86a420a542444d33aa118825b085134cea8460296c20dd4bb229908294921752eca4862096a415d4bb292180a5a903570ec84a6208e14455cbb211a88216509572eca486207714155cbb2921809dc503316ce8a46208e0a844db3a19288216289136cea84620770a144db3aa11809dc283809421300c80a106401c007e1c8) (a4N (a4N (a4N a4Z
 (a4U 0x6cea8e86cca8e86caca862a040644221821441301082c80a4090862051028407e00b) a4Z)
 (a4U 0xca80ad06ecacae630a6e4c6e250460228481750ec86a42135a445d3c32a1810ccc903750eca8642126a285d43b21a90843a891750eca8640305a20d5c3b290a184b4309750eca26481310c15d43b2a0901ca6303809441281120c04a4061058007e109) a4Z)
 (a4U 0x32a3438aba2932ba30baa1c231900991900853c4b2289183d49054f12c8a2406f5240b53c49a92083be488f6d308a6240dc1213db4c229881370483136ce86a420ef8a433d4c2192883c2288cf530a82460dd8a133d4c2a0901b76283881441221108c10a407001a007e129) (a4N a4Z
 (a4U 0xabab8a3b12ba2b12b9b32a1a01918108855bc3192a0855c50914f6ca6824156941453db29a08155a5032f4d0a68241508a14bd3429a081542283841481211120c20b0088864019007e0aa) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLRLR : E19B.Tree :=
  a4N a4TLRLRL (a4U 0x1b123a2bb3a41329c32a190bb1921c3b2882809053b4c2a19080eb8094ed30a862403ae0153b4c2a18810eb803530eca864203818254c3b2a18900e0605530eca8620438180dc33d2a19080d44a116cf2a486203392245b3ca920980ce48516cf2a4820633920cb453a9a1080d43114d72ea84620338c2535cbaa10980ce3054d72ea84206338c0cb3d5aa19080c81a10ed74a684203206453b4c2a19080c21894ed30a862403086153b4c2a18810c2183411281140d00a208c007e267) a4TLRLRR

set_option maxRecDepth 100000 in
private def a4TLRL : E19B.Tree :=
  a4N a4TLRLL (a4U 0x1b4b9b94b2a43c314a9a29431ca0a9ac3b0a0908054c3b2a1908099811530eca846202660254c3b2a1098099805530eca8420626600d3dc329a108082a114f70ca6482020a8253dc32990a0082a054f70ca6420820a80dbc4b2a190807092170f4ca68420122445c3d329920804890970f4ca64280122415c3d32990820489036f12ca86420172285bc4b29a1080308916f12ca648200c2225bc4b2990a00308856f12ca642080c220c5cbb29a10808c611172eca648202318245cbb2990a008c605172eca6420823180c5bcb2a190806e52114f2ca8642014144453cb2a118805050914f2ca8426014141453cb2a1081850503481221140c4038007e366) a4TLRLR

set_option maxRecDepth 100000 in
private def a4TLRRLL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xe84cc28caeec6aca86ea4c2a266408421314ec684a215c48244d3b21a908573205134ec86a4035cc80d43cb29920856510930f4c6a84214b4414c3d31aa100d2d103841421090c08a2098068051034007e0ca) a4Z)
 (a4U 0xca90af0e64c0c8e2eca850ec288624246a1530cea82460fbe0154c33aa0901bef80334f0c8a6420f99444d3c32290983b250534f0c8a4206ec940cbd432a19083e63112f50ca84260ec8c14bd432a1081bb2303441221109090c20a4098068007e109) a4Z)
 (a4U 0x6ce2cea68f0a6906ecb0ac4e6e28c48a20421530eca86420b14c054c3b2a09902bb205530eca82604aec80c53cb2299082c112134f0ca86240b0c414d3c32a18812c310334d0ea48260afb014d343a92081abec02f134ca684207f8c43c4d32992082343090f52ca842607f0c143d4b2a10819fc3038114090c0a2098068054007e188) (a4N (a4N a4Z
 (a4U 0xecaec2e6a624ca86e4a6c64828a4c201821441203084c80a4090862051038007e00b) a4Z)
 (a4U 0xea4e0ca82ce1048650c8b0e8a4268c242a61730eca8624137a485d43b2a1180cc8903750eca842611da285d43b2a18093d6883570eca842612e0c85d43b2128984ae311570eca64821308c25d43b280a11ca8303811421281140c08a0464058007e109) a4Z))
 (a4U 0xeca860d086a4a6d090a84cc502aa9046e240e261314eca6842070c844c53b2992081c3209314eca6428070c814c53b2990821c3203314eca68420712844c53b2992081c4a09314eca64280712814c53b2990821c4a036d30ea6842047a245b4c3a9920811e8896d30ea6428047a215b4c3a9908211e883821441180d0068034007e187) (a4N (a4N (a4N a4Z
 (a4U 0xc506ea90ce90c650ea6ea64886a422c021350ec86a4215030454bc31a1288540c09530eca842616230154c3b2a1081d38c030f52c8a2461650c143d4b228901d84303841421209111084a2098068054007e0ca) a4Z)
 (a4U 0x32b2a2a4399c3aa13a9a0b90c3189210830544bb2a188148120334ed08a2641119284d3b4218a9041848934ed08624a10e9214d3b42a0109c16483512cea68241128a4544b3a18a903ac289512ce8624a11b0a1544b3aa0091baa2838094111050c0c40a2098070007e129) a4Z)
 (a4U 0x23b28243b1ba418bb211ab421b428b8a991008545bb22918833ea21516eca62840c2281545bb298a01308a03712eca86420c82485cc3b291a082fc909730eca86420b62415cc3b2a1900ad8903530ec8a46209a2285cc3b2192882a2889512eca4862097221544bb292180a5c883350ec84a620c89444d3c3211a88310509370eca24680b71414dc3b2891822dc503811421209180c4068034007e1e8) (a4N (a4N a4Z
 (a4U 0x8ec2ca8a90c506ece642aa624c4680212f50c6840a3728c14bd431a100adc83038054032091210c0c40a2098068051007e04b) a4Z)
 (a4U 0x2cb0ece0ca8c4a6ec62ec864860442a281174eca64821461824dc3b2a098151260316f4ca648214714255bc32a1180d14503809421281140c10a4098048432007e08a) a4Z)))
 (a4U 0x43b12b832a1b23a8a941b21ac394b909c18a10805cc3b299208181809730eca64280606015cc3b299082181803530eca864205e2a05cc3b2a1908160a21730eca8642052a825cc3b2a189014aa05730eca8620452a80dcc33aa19080e48a1730cea864202fa225cc33aa18900be885730cea862042fa20d5c33a1a908124491570cea468203f12255c33a918a00fc485570cea462083f120c4db3a299080c62a1536eca68420410a44d5b3a992080c0289356cea64280300a14d5b3a990820c0283421241180c4091070007e2a7) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x3b2ba332a19c12bbc32231b91a1090a80854c3b2a1810d854030f34c86a241470c443cd31a128857a3090f34c6842a1578c143d4b229881510303805221141088c10a4098068052007e0aa) a4Z)
 (a4U 0xca2e8cab0e8ceca9068e4ace42648240621512ec684a2118482544bb22918845f205512ec8a460317c80d44bb229188457109512ec8a264114441544bb228981451103570eca824610c94155c3b2a0901c325038414110a0c08a2098068034007e109) a4Z)
 (a4U 0x23b2bb2a3aa132c321b228bd349409890918054c3b2a091831b805530eca82406c6e00d44b3aa118828d0a1530cea864208242154c33aa1900a09083172ec86a420a0924454bb291a08256489172eca826407912145cbb2a09811e4483314cea846208f0a84c533a129882b2291314cea28640878a14c533a8a18121e283441209110c20a4098070007e1a8) (a4N (a4N a4Z
 (a4U 0x3393b2b1bb8b22b9abb108aa1a191080543cb2a19085d1103809405221090c80a4092061054038007e02b) a4Z)
 (a4U 0x32c3b1b2a393b18a3c9c22c3218a1a890900543b4a1a90848289150ed2a64820fba2254bb429892047a88550cf2a26048fb220cd3c32a118848252134f0ca4628139141453cb29908248050350cf28a6421228683cb45211a88492188f2d14a462812706143b54a8109a48c1838214092051110c0c40b0068007e169) a4Z))
 (a4U 0x4231a9a32c3832a19c323420b8a1bb00909128454bb229908251421172eca2864093d0145cbb28a18124f403750eca82640932415d43b2a098124c903374ec84a620929844d5bb2a0918248605356eca8240692180c5d3b2a1908246521174eca682409114145d3b29a081244503881241110c08a204c038007e168) (a4N (a4N (a4N a4Z
 (a4U 0xeacc2eec4f0c6a8ca6d06a428624a4082152f0c8a624155c2454c3b2a180953f083314ec8a4261698c13cc53229009da4303805441221108c20a4098068051007e08a) a4Z)
 (a4U 0x23b033aa321243b12ac230c298b8a991908054bc32a11884a2a81750cea648210fa825d433aa09903eaa05750cea82604faa80dcbb41a920849888972ed08a26411fa215cbb422898147e88372ed068a421028a455bb429920842a289350ce8a2461020a14d433a28901c082838114093010a0c2094064058007e169) a4Z)
 (a4U 0xeca8ecb0ae46eac90a7282d0c8a6262482401530ec86a420d7444544bb292188315105512eca48602c5440d4c33a1a908361091512cea48620c6c21544b3a92180b1b083370ec86a420d01444dc3b2192882f6509370eca46280bc9414dc3b2918822f2503316eca86420cf8c84c5bb291a08306309316eca28460c10c14c5bb28a101b04303809421240c40a1098068007e1c8) (a4N (a4N a4Z
 (a4U 0x88a4ce6ecaca8ec6a4ca4622608421803441221105090c20a4098068051030807e00c) a4Z)
 (a4U 0xeca0ae2ca6eeca6d084cea424286864021714ec6a8241532815c53b1aa08154ca0372f4c6a824152a415cbd31aa08154a903811441281120c088c062058031007e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLRRLR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xeca0ace4a2eeca6e68ceca422684864021734ec6a82415e2815cd3b1aa081578a0374f2c6a842152a415d3cb1aa100d4a903811421281140c088c061058032007e08a) a4Z)
 (a4U 0x32a3ac093042a1a8c3a3b2aba1b0118a189054c3b2a190842cc09530eca862410b30154c3b2a188142cc03152ec8a6420f2982454bb2298903ca605152ec8a6204f2980c53cb22990842a50914f2c8a62410a941453cb22988142a503881411221140a409104a038007e129) a4Z)
 (a4U 0x12ec8706ac2ec4a8042ed0864eca86442a08620f14d2a846207dc223c534aa10981f7084f14d2a842067dc20dd434aa11881f6889750d2a842607da215d434aa10819f688356ed2a846207d92255bb4aa10981f648556ed2a842067d920c3db4aa11881f62890f6d2a842607d8a143db4aa10819f6283821441300d00a4062019007e188) (a4N (a4N a4Z
 (a4U 0x39338b1b3bab32a1b093aa28991820904bd4329a1085cb1118414052030a0c20a1098068050834007e02b) a4Z)
 (a4U 0x3b2a8ba83c94341ba3b29c328991892201084d43b1a29084dc609350ec68a241371814d43b1a28814dc60374f0c86a421371425d3c321a8904dc50574f0c86a20537140d4c3b2a1908424489530eca862410912154c3b2a1881424483811421241180c40a8092031007e129) a4Z))
 (a4U 0x2ca4f122e6e93046eca8832a46d250eca8600421134cea8642058c2444d33aa1188163089134cea8426058c2144d33aa1081963083752eca8642058a445d4bb2a1188162909752eca8426058a415d4bb2a1081962903570eca864205894455c3b2a1188162509570eca842605894155c3b2a1081962503316cea86420588a44c5b3aa1188162289316cea84260588a14c5b3aa1081962283530eca864204b06454c3b2a118812c189530eca842604b06154c3b2a108192c183821441300c80a4062007e287) (a4N (a4N (a4N a4Z
 (a4U 0xb382ba3429a133b2a43238912298981085bd4b281218d989096f50ca2468165a415cc3b202918d7c891734eca0684349a225c53b28992051e885821405209180c02a4068054031007e0aa) a4Z)
 (a4U 0x328322bb39c13b21c2b9a241bb1a1089288544bb22909848b105512ec8a420722c40d44bb29a10841ca11512eca6482118282544bb2a10983bca05512eca84206ef280c53cb29920849650914f2ca8246112941453cb2a0901c4a503821411241088c4098068032007e129) a4Z)
 (a4U 0xe0ca850ab02ce10ca8508e472a48e264282c61512eca84620d7482544bb2a109835d205512eca84206d7480d4c33a2918828f089530ce8a4260a3c2154c33a29081a8f08372f0c68a420cb9445cbc32299082f650972f0c8a6240bd9415cbc32298812f6503530eca86420c98c454c3b2a1908324309530eca86240c90c154c3b2a1881324303811421140c40a2098068007e1c8) (a4N (a4N a4Z
 (a4U 0xaeca46ea2ecaa8ef0c8242846c806421530eca8642174c2154c3b2a1900dd3083809411241120c40a2098068050831007e04b) a4Z)
 (a4U 0x2b22bbb2a2c3a31b934312299209081884bc53229810d163212f14ca46803488c253c4b2918a050a305805203141088c20a4098068051007e06a) a4Z)))
 (a4U 0x630ad0ea68ae8c650470ec2ca8e704c8a40820212ed148a642049c244bb452291881270892ed148a426049c214bb452290819270836cf508a642049a445b3d42291881269096cf508a426049a415b3d4229081926903530eca864204098454c3b2a1188102609530eca842604098154c3b2a108190260350cf28a6420351245433ca291880d448950cf28a4260351215433ca290818d44836d12e8a6420350c45b44ba291880d43096d12e8a4260350c15b44ba290818d4303821501240c40a801a007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xec8ce2ca86624cef08ce8c646a4248a02152f0ca8642163d00cbc531a289054a3110f34c684a21588c24bd43229081d2a3038092211050c0c10a4098068052007e08a) a4Z)
 (a4U 0x3a42b3b43c31ab2a1c128bab0c1091a118804c533aa1188473205314cea846031cc80d3cb42291884710894f2d0a846211b42153cb42a1180c6d08336ed068a4210392455c33a1928842c48974ed08a2461031215d3b4228901c0c483811421140d00a088a064038007e129) a4Z)
 (a4U 0x32c22b1c2a3b09bc212c8c3b1b12b99090a0054c3b22990833b809530ec8a6240cee0154c3b22988133b803530eca86420d248254c3b2a1890349205530eca86204d2480c53cb2a11882a250914f2ca84260a8941453cb2a1081aa25032f50c68a420998c4544bb2a11881fe309512eca842607f8c1544bb2a10819fe3034111210c0c40a2098068007e1a8) (a4N (a4N a4Z
 (a4U 0xa2ea826eaca88eac6ae6cc8040644221530eca864216e86154c3b2a1900dba1838114093010a0c80a089406105202c007e04b) a4Z)
 (a4U 0x8e66ca6ae4ce8c4e6ca8ca8620a4804221136eca860253c18855cb3a9a0814f0611730eca042693c980cbb5d2809924ec183803481241110c40b008a050428807e08a) a4Z))
 (a4U 0xc4aca8ae6502cc90e62af0487068c468020421512eca864208f9885cc33a9a10823e611530eca648208918254c3b2a1908222605530eca8640288980d4bb421298827249152ed0846a20961225433ca9a10825448550cf2a6840295120dbcc32291882723216f30c864a20960c25b44baa19082543056d12ea86402950c0d3b4c2992082861894ed30a86420a106153b4c2a1900a84183809441281110d00a408a007e208) (a4N (a4N (a4N a4Z
 (a4U 0x8e2e84ec2684eca86ca6806a4ac2042170f4c6820a56b8614bc53218092dae183881441205110c02a209087004a02c007e04b) a4Z)
 (a4U 0x3ab0a93bb2a242bb31baac0b21a1918810854c3b2109a84d3405350eca2068533500d4c3b209298441089530eca24680f942154c3b2809a13b10830f72c86a4212d0c44bdc32a01894aa303811221140c40a0498068050807e0e9) a4Z)
 (a4U 0xa86c5084e8ea6cc6ea2eca8ca8620e026441730eca86420e6e015cc3b2a1900b9b803374ec8a4620e69814dd3b229180b9a6032f174a86420f08643cb5d2291883c21890ed74a86420e106143b5d2a1900b841834093010a0c80a109405202c007e109) (a4N a4Z
 (a4U 0xbb3ab2a3aa319422b3b0a121929098084d43b1a2890557111350eca8642154c40c54bb1a289054a311134ec8a42614b0c1544bb22988152a3038214052090c0c10a4098068052007e0aa) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLRRL : E19B.Tree :=
  a4N a4TLRRLL (a4U 0xa30ecf0575286530ecaca29090eca26eca24684201714eca864202c2885c53b29a1080b0a11714eca648202c2825c53b2990a00b0a05714eca642082c280dcc352a19080968a1730d4a6842025a245cc35299208096889730d4a6428025a215cc35299082096883174cea864202c18845d33a9a1080b0611174cea648202c18245d33a990a00b0605174cea642082c180cdc532a19080965213714ca68420259444dc532992080965093714ca64280259414dc53299082096503901481240c4038007e286) a4TLRRLR

set_option maxRecDepth 100000 in
private def a4TLRRRL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x43a32bb2a3c2a12c11a923b1b209081884d43b2a1890577405350eca862055dd00d3c4b2299085643094f12c6a8241580c153c4b1aa081560303821211141088c10a4098068052007e0aa) a4Z)
 (a4U 0x2143a32bc2a13b2a2b411a12bb1b0890188544bb21a90841d211512eca8624107c81544bb2a188141f203512ec68a42106c44544bb2299083b7105512ec8a6402edc40d4c3b22918840a509370eca84260fe9414dc3b2a1081bfa503821441088c10a4098068032007e129) a4Z)
 (a4U 0x3832a3a28c2b3a1a48c343212bac31190810984c53b2a19082c1209314eca86240b04814c53b2a18812c120330f4ca86420b1c424c3d32a18902c710530f4ca86204b1c40d43cb1a29082b491172d0e8a4620a0a425cb43a2909828290572d0e8a4206a0a40cd433a2990826a609350ce8a62409a9814d433a2988126a6038414110a0c80a2054038007e1a8) (a4N (a4N a4Z
 (a4U 0xa6e8acc4aca8cae84ae862804046622136f0c486a216e0624b5459a28815ae1838114413010a0c80a0894061052028407e04b) a4Z)
 (a4U 0xcaec6cea846eca8e826d2508e2862424a01530ec8a642120c2854c33aa0811bed083530cea68420ef12454c33a98a10464489530cea624811f92154c33a9810a3b8483512ce8a2641118a8544b3a9a10841e291512cea62481268a1544b3a9810a416283811441209104c20a4098070007e149) a4Z))
 (a4U 0xca8cea8508a4ec6e8c46aa6e30d29064260242014d0f28a642065a28543cb2992080ea88950f2ca642803aa21543cb2990820ea883350eca684206c184454bb291a0817e609152eca462805f981454bb29188217e60314f2c8a64206c148453cb29a10816251114f2ca6482053142453cb2990a014c50514f2ca6420853140cbd3421a9081262912f4d0a64820488a24bd342990a01222852f4d0a64208488a0d434baa19081261a12ed5086a420680645434ba921880fe18950d2ea482603f8615434ba920818fe183811481221140c40b0007e2c7) (a4N (a4N (a4N a4Z
 (a4U 0x32a3b231338a9ba94233aa089a129180854c3b21a89059111134f0c8a620555440c54bb1a128857e309152ec6842a14d8c14c53b2a1009d323038054092410a0c40a1098068052007e0aa) a4Z)
 (a4U 0xe4c08ecaca8cf06a4c4ae25062e268a4620152f0ca2648123aa05d433a091a841ea05750cea04862eea80dcbb4290a1846488972ed0a42681062215cbb42882193b8883350cea82641148a855bb428a1903fa29174ed0a24680e08a14dbb4280a193782838114053010c0c4092060858007e149) a4Z)
 (a4U 0x3832a2cc139ba32c321942139a11c29908b00854c3b2a1908359301512eca84620aac82544bb2a10982ab205512eca84206aac80c53cb2291882ab10914f2c8a4260aac41453cb229081aab10374ed08a6420d5b0454c3b2299082aec09530ec8a6240abb0154c3b2298812aec030f52ca86420c70c443d4b2a11882423090f52ca84260908c143d4b2a1081a42303821441090a4098068052007e1e8) (a4N (a4N a4Z
 (a4U 0x33ab2a139a0ab3a23c0991218881b29043d4b2a19085d1091805421209102c10a8094064058032007e02b) a4Z)
 (a4U 0xca88cece86aa8e68eca4ae4c2046406221730ec8642a14c1815cc3b2a1810d2e6030cf7286a2414086453b4d9a0a905021892ed74a842613d0615bb4c229900ce8183805481211140c08b008a05202c007e0ca) a4Z)))
 (a4U 0x103a32c2b4389bca29b3c23c2931c28b11892008544bb29920818d209512eca6428063481544bb29908218d20314f2ca4682063442453cb2918a018d10514f2ca4620863440d4c3b2a1908117089530eca8624045c2154c3b2a1881117083730ec8a64205ba885cc3b2a190813ea09730eca862404fa815cc3b2a188113ea0336f0c86a4205b9444dbc329a10813e50936f0ca682404f9414dbc329a08113e503811420c4098068034007e227) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x32ba332a3420abc121918bb091a19280854c3b29a100d8b111152ec8642a1498c154c3b21180ad2a3038034052090c0c40a1098068052007e06a) a4Z)
 (a4U 0x8ac8c6aeca8e6a6ec90c4a70e840246420214f12ca8462110a4853c4b2921884109114f12ca82046e9240bd34c28a1183f0490f530c826a40f01223db4c209928386485370eca02468db920cbd432289184482a1134ec8426a0fd0a14bd432900a1b68283881421211104c40a087001c007e149) a4Z)
 (a4U 0xe4cc0708e2eca8708ae630caf0ca28a0684241512eca48620c2281544bb292180b08a036f12ca68420c92445bcc32192883209096f12ca62480ba2415bc4b2989022e8903712eca68420a9a245cc33a1928826a889712eca4628094a215c4bb291882252883152eca84620cc1484d43b29a10831251134f0ca84260bf9414d3c32a1081afe503821481211140c4060838007e1c8) (a4N (a4N a4Z
 (a4U 0x86a6cea84a4ce6ca8ca862c04084622134f0c648a2173862534c5a29810db01838094113010a0c80a1094064052028407e04b) a4Z)
 (a4U 0x18bb2a4033aa1b932a43b422b9901228990845d3b1a29084d0609174ec68a2413418145d3b1a28814d060336f4c86a421341424dbd321a8904d050536f4c86a20534140d4c3b2a1908426489530eca862410992154c3b2a1881426483881441211120c20a4091038007e129) a4Z))
 (a4U 0x3832a31a2b2c1ba9c338c3a11c290b1098902054c3b2a189027f805530eca862049fe00d44bb2a1908279221530eca842609d48154c3b2a1081a7520336f0ca862409f1414dbc32a188127c503512ec8a46209b0c84bd4329a108246311512eca62480910c1544bb2989022443034111090c0c20a4098068007e168) (a4N (a4N (a4N a4Z
 (a4U 0xc24e8ece8aec6eca8f0a824a682460421530ec64a8216ac423d44b29a1085a1104f512ca6840368440c54bb29a108565089152eca8642158421454bb2a1900d61083821441210c10a0898068052034007e0ca) a4Z)
 (a4U 0xe0ca8c500eac30c8aa86d02ac8464282e641512eca0628532480d44bb289920475085512eca06482f2420cd3c321a8904b251136f0c8246a12e141453cb2a10984a8503811421108c40a0498068034007e0c9) a4Z)
 (a4U 0x423b8242b132a1a2bb33c2bb12a1809090984d43b2299083a2c21750eca62408e8300cc53b2118a839ea05714eca62480e7280cc3d322989039692130f4c84a260e62445bc4b2881923949038094812211408c061050438007e0e9) (a4N a4Z
 (a4U 0xac2c8aca8a2e4cce8a6f08640684462021516ec8a6421408a44c5bb2a1188502289156ce8a02473f8a0d43db2a190850219130f6c8a4621408624535baa0091cfe183881411221140c08a4092070048407e0ca) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLRRRR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xceecaca8ca270b06e4a4ec22486648021530eca8642160440cc53b219288524309314eca642815e8c144d3b229009d223038054092210c0c20a4098068051007e08a) a4Z)
 (a4U 0xa0e6cecac4ae26c8f0e6a4eca26284648021512ec8a246111c81544bb228901c47203512ec8a6240f3c41544bb2298813cf103750eca68421091444dc3b1a128842a509350eca84260e09414d43b2a1081b82503811441088c20a4098068032007e109) a4Z)
 (a4U 0xe0ca80a7040a2ecac7070c8b028ac62648e421512ec8a6420bec4854c3b2a11882f5105530eca84602bd440c54bb2291882cd0a1152eca84260a9421454bb2a1081aa508352f0ca46820bf24254bc32a18902d890552f0ca86204b6240c4dbb2921882f6611136eca42860be18144dbb290a01af8603811441208c20a8058034007e188) (a4N (a4N a4Z
 (a4U 0x3339b2a3241ba1b93b1a121928928880453cb21a9085c2310f134ca840636f0c143d4b229081dc6303805421209141082c10a8092064058007e06b) a4Z)
 (a4U 0x32b2a343a1a1c313c3a98990bb189210828544b3aa18904e5205512cea8620539480cd3c31a128849050934f0c8a2461221414d3c3228901c88503512ec8a64211b8c4544bb2992083e6309512eca82460f90c1544bb2a0901be43038094111410a0c20a4098068007e129) a4Z))
 (a4U 0x32a40a83c21933aa243b243b2a2b1b8118918854c33aa0990205805530cea8260481600dc53b212988202a11734eca42860802815cd3b290a01a00a03714eca864207fa485bcc329a0901fc9056f30ca682047f240d5c3b2a11881f052156f0ca264807694155bc32899021da503481221110c088c064038007e168) (a4N (a4N (a4N a4Z
 (a4U 0x32bb2a38b24339c293418ba11a1090829854bc3229810d8f0a134f0c86a20562c2453cc321a80959a311530eca64803690c254c3b2118a8596305805409241102c10a2098068054007e0aa) a4Z)
 (a4U 0x32aa43b21b3b38a941aba2bb208921990084c3d322990849d121512eca8046327c40d4c3b21928849ac09530eca824071f300c3d4b29a1084403110f52ca62480f88c143d4b2a0901be03038054112090c0a2098068054007e0e9) a4Z)
 (a4U 0x302a3bb2bb229a993c0ba29b1cc3121891208054bc32a1908365281530eca86420d848854c3b2a1188345205530eca84602d1480d4c3b2a190833d0a1530cea864209fc2154c33aa1900a7f083370eca46820b292254c3b29a0902be485530eca68204af920d4c33aa190826e2a1530cea68420a88a454c33a11a8824a289730cea84620920a15cc33aa1180a48283809411140c20a4098070007e1e8) (a4N (a4N a4Z
 (a4U 0x26e8acac2c8aca88c6480a026644218114093010a0c80a089406105202c018407e00c) a4Z)
 (a4U 0x28bb2b2a329a3bc2a13a290a1931098084d43b22989053b12134f0ca682054fc444c53b21a890514311512eca64821438c254c3b291882534303841409205082c10a2098068054007e0aa) a4Z)))
 (a4U 0x3832a03a9b431ba28acc3acc231cb11b8909a09054c3b2a19081c31814f12ca468207044253c4b2918a01c11054f12ca4620870440d4bb429920818708952ed0a6428061c2154bb429908218708352f0ca468206eb0254bc32918a01bac0552f0ca462086eb00d4b3c22990810e4a134cf0a46820429224d33c2918a010a48534cf0a4620842920cbb542299080d81a12ed50a684205a8644bb542992080d61892ed50a64280358614bb542990820d6183821411240a8094070007e267) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x33213243893c318b213c39aa29218988284d3b421a908582491530ce8a240760120d44b3a1a8905882914f2d0864a21630a2544b3a28901d86283811409241121084c40a2098070007e0aa) a4Z)
 (a4U 0xca46c0eca4d0a6430e486c702e86242ea81512cea826411ec81544b3aa098147b20334f0c684a21181424d3c322909845e50534f0c8a420717940d44bb1a920843c309512ec8a24610e0c1544bb228901c383038094411110a0c20a4098068007e109) a4Z)
 (a4U 0xf02106ed0e0ca86e6ca50ca8ec9064a486242152f0c8a6420cca485cc3b2129883129114f12ca62480c024153c4b298902300903152eca86240c2981454bb2a188130a602f730ca86420c79483dc4b2899202da504f712ca26408b6940c54bb2a19082704a1350cea846207e1214d433aa11809f8483881411221140c08a4038007e188) (a4N (a4N a4Z
 (a4U 0x3aa3c090bb9ab2a1aba191b10ab120084d43b1aa100dd91038114212050c0c40a8092061058030807e02b) a4Z)
 (a4U 0x4eccaee0ca864caeca4e4ca88602426281570ec8a46034318845d3b29a100d0861116f2ca48603441444dbc3291a0850e509811441281120c04a0898048234007e08a) a4Z))
 (a4U 0xc08aeeca86a6e48e87310a8628ec2a42602c41134eca84620a5c8144d3b2a1180a9720312f4ca84620aac4844bd32a118829f10512f4ca84602a7c40dc3cb29a10825091150f2c846a20882425cb43a909a01e490572d0ea4260879240c54bb2921882a6611152eca2846094981454bb28a101a52603841409090c80a2054038007e188) (a4N (a4N (a4N a4Z
 (a4U 0x32132ba39b2a2b1ba3a130a8181910883d5b41a28815b6190f16d26a08256c06244d33aa09185b01858114093010c0c80a2094060452028207e06b) a4Z)
 (a4U 0xca068e410a866e2ceca8f08a622486ca2410f52ca8642124c2143d4b2a1900c930832f14ca8462136242543cb2289184bc90550f2c8a24072f240bcd432299084d8611152eca842612f181454bb2a1081cbc603811409221140c80a4052038007e109) a4Z)
 (a4U 0xca8b062e8ae6c4cae2ec870e6ca02644802150f2c8a6240f6a41543cb2298813da903152ec6a8420f0924454bb229098374485152ec8a4206dd120c4d3b29a1083c2291134eca84260dd0a144d3b2a1081b74283881441221110c20a4070018807e109) (a4N a4Z
 (a4U 0x328b832a3c2a131b8a323ab11a011089a85c53b1a2908560a11734eca8462157a825cc3b2a1908506a0374f2c8a4621582425c3cb2a1900d0e903841409281110c2088464058032007e0aa) a4Z))))

set_option maxRecDepth 100000 in
private def a4TLRRR : E19B.Tree :=
  a4N a4TLRRRL (a4U 0x48ceab028eec49066e90ac86ca50b0ec26020421512cea468204a482544b3a918a0129205512cea462084a480dcbc3229908126c2172f0ca8642048b025cbc32a1890122c0572f0ca8620448b00dd343a9a10810651174d0ea46820381425d343a918a00e050574d0ea4620838140c35bd2299080d42a14f2d686a420320a44bd35a921880bc2892f4d6a482602f0a14bd35a920818bc2834ed1686a42040864433dca91a080f21890cf72a462803c861433dca918820f2183811481120b008c064007e287) a4TLRRRR

set_option maxRecDepth 100000 in
private def a4TLRR : E19B.Tree :=
  a4N a4TLRRL (a4U 0x40aba01a43b2aba0c33b2a1ca43b28c9b409118090544b3a9a1080af211512cea648202bc82544b3a990a00af205512cea642082bc80dcc33aa19080b0c81750eca68420283045d43b2992080a0c09750eca64280283015d43b2990820a0c036f30ca8642024a445bcc32a11880929096f30ca8426024a415bcc32a10818929036f2d0a86420212245bcb42a11880848896f2d0a84260212215bcb42a108188488374ed0a864201c1285cc33aa1908048491730cea84620121225cc33aa1098048485730cea8420612120cc533aa19080762a1712cea86420110a45c4b3aa1188044289712cea84260110a15c4b3aa1081844283821441180a4070007e366) a4TLRRR

set_option maxRecDepth 100000 in
private def a4TLR : E19B.Tree :=
  a4N a4TLRL (a4U 0x10e0ca86af0c20ce46b0ea84cb26d05250e28428621134eca684201ec8444d3b29920807b209134eca642801ec8144d3b29908207b203350eca8642022c604c3d329a10808711130f4ca6482021c424c3d32990a008710530f4ca6420821c40d4bb429a10805709152ed0a6482015c2254bb42990a005708552ed0a6420815c20bcd432a1908080610f350ca84620201823cd432a1098080604f350ca8420620180b54bc2a1908036490d52f0a846200d922354bc2a1098036484d52f0a842060d920b3c54a2990805c1a0ed350a864200b8643b4d42a118802e188ed350a842600b8613b4d42a108182e183841420d00a8034007e346) a4TLRR

set_option maxRecDepth 100000 in
private def a4TL : E19B.Tree :=
  a4N a4TLL (a4U 0xa308cb0552e864ca90e090ec322930eca6ecb2460421730cea864200b2a05c53b2a190801ca21714eca68420072845c53b29920801ca09714eca64280072815c53b29908201ca03714d2a86420052285c534a9a108014891714d2a64820052225c534a990a0014885714d2a6420805220cdc3b2a190802c701174cea864200718845d33a9a10801c611174cea648200718245d33a990a001c605174cea6420807180c5d4b2a19080145211752ca684200514445d4b2992080145091752ca642800514145d4b299082014503530eca864200a8e03c5cb2a190800a320f172ca68420028c43c5cb29920800a308f172ca64280028c13c5cb29908200a3030f6d2a86420028a843db4a9a10800a2910f6d2a64820028a243db4a990a000a2850f6d2a64208028a0d4c3b2a19080241a1530eca684200906454c3b299208024189530eca642800906154c3b299082024183901481240c4007e4c5) a4TLR

set_option maxRecDepth 100000 in
private def a4TRLLLL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x8acc6aca890ae6a46ced06e40642428021174cea820653f8a0dc3d31a289055819130f4c862a41560624dbc3229900cf2183881441209120c20a1094070048407e08a) a4Z)
 (a4U 0xaec2a8cc90eaeca84906eec2a4648240621512eca40682fa480d44bb2092983e5109512eca04862f7440d5c3b20a918396511750ec864a20f114254c3b2a18813945038114210c0c40a0898068030407e0c9) a4Z)
 (a4U 0xd0ae28c6b0a8c2e06ecb0a46ce7304468024210f4d2a864208ac2443cb52291881f10890f2d48a42607c42143cb52290819f108374ed2a864208aa245cbb52291881f088972ed48a42607c2215cbb52290819f0883570d28a64209812255c34a29890260485570d28a620498120bc5b4a29908260288f16d28a6240980a13c5b4a29881260283821441300d00a406101a007e1c8) (a4N (a4N a4Z
 (a4U 0x38b2b132a322b1ab8ab919812082190835d4c2a11885ba1896ed3086a2416e061454bb29a0905b4183805481241120c20b008c060851029007e06b) a4Z)
 (a4U 0x398bc241bb2bb421032a1c1922bb229118884dbd329a1084c251134f6ca062492a140c3dd32a18904c23210f56ca604292a0c0dc3cb2a09183d21a14f12ca28640f4864543cb2a190838c183881441211104c20a4090868007e0e9) a4Z))
 (a4U 0xec070a4a90ceca8690ae42724ce530c6a2846201530eca684206ee0254c3b29a0901bb805530eca682046ee00d4bc329a1081c5281512eca684206bc8454c3b292188177209530eca482605dc8154c3b292081977203530cea684205b42454c33a9a1080db089530cea6824036c2154c33a9a0810db083370cea64820449224dc33a990a0112485370cea6420844920c4dbb2299081902a1536ec86a420348a4455b3a921880ca289156cea48260328a1455b3a920818ca283421140c10a4098070007e287) (a4N (a4N (a4N a4Z
 (a4U 0x332a1bc2b2c339b391893c30990aa0902054c33a9a090584491350cea642814e9214d433a18902d8e483314ce8a0427538a84bd34218a815742892f4d08620a54f8a14bd34218812d802838054092111030c0c20a4098070007e0ea) a4Z)
 (a4U 0x283b0ab94233bb2a1c1b2a338a2a119808904d43b2909a047d40352f0ca248610e44254bc32891a046b10552f0ca24860f7440d3dc320a9904343116f50c864a20f48c24c53b2a11883a03038112210c0c08a8094060458007e0e9) a4Z)
 (a4U 0xe0ca8eca6cae2b04c868ea7128f02c64282401730eca48620d1ca054c3b292188339211530eca68240c6c8154c3b29a08131b203530eca48620a3c2454c33a9a10820d085530cea6840283420d4c33a291882ae4a172cf0864a20b29225cb3c298a1029a48572cf0a62804a6920d4c33aa190821a2a1530cea684208e8a454c33a91a082b0289512cea82640860a1544b3aa0981218283821441108c10a4098070007e208) (a4N (a4N a4Z
 (a4U 0xc4e2aecf0ac8ca86e6c2aa62488604214f30c684a21718c2544bb1a1028dd83058054092211030c0c20a4098068051007e04b) a4Z)
 (a4U 0x4cea30e0ca886cae28c6ec84862a406241174eca86421449884dbd329a090512511841405211180c08a8092048234007e04a) a4Z)))
 (a4U 0x430aa294339bc1322b242b8c2391b2a1918108084bb452a11881230892ed14a8426048c214bb452a10819230836cf50a8462048a425b3d42a10981229056cf50a8420648a40c5d3b2a1908102621730cea684204b1845cc33a91a080ee609730cea462803b9815cc33a918820ee60374ed086a420321245cbb4291a080bc48972ed0a462802f1215cbb42918820bc4832f50c86a420320c453cc3291a080bc3094f30ca462802f0c153cc32918820bc303811501240c40a801a007e267) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xd0ce6eca890eaca4cec4e82846a420621530ec68a42160d044d3c32a1900d814032f14c8a46215f8c24bd432a188157c3038092051210c0c20a1098068054007e08a) a4Z)
 (a4U 0xa8ec4e8c4aec68ca8628eb0a8ec206062441370ec8a6421125014dc3b229900c49403734eca84621122815cd3b2a1180c48a02f31748a6421088644bb5d2a11884221890ed74a86420fd86143b5d2a1900bf61838093010a0c809406105202c007e109) a4Z)
 (a4U 0x8ecaa90e30ea8cca690c84f02eca462440621152ec8a4620c34484d3c32a09182f510534f0ca82406bd440cd43b2a19082c10a1152eca86240a5c21454bb2a188129708350f2c84a620bb244543cb211a882e290952f0ca64820b524154bc3299200ad4903136eca64280c218144dbb299082308603841409210c20a8058034007e188) (a4N (a4N a4Z
 (a4U 0xc6aeec8708eaec848e4a6864a24c220152f0ca84261730c14d3c32298095be303811421209141084c40a8092061058007e04b) a4Z)
 (a4U 0x2ece0ca8ace0ce84d086b0e8c4668a44262174f0ca8264137a415d3c32a09814de903750eca8624111a215d43b2a1881446883752eca68421340c455cbb2992084dc309752ec8a26412c8c15d4bb2289814b2303811421281140c08a2064058007e109) a4Z))
 (a4U 0x108ca4708eae0ca86904d0e4c884c6e062422a1172eca486208850445cbb290a1821f405172eca4280687d00dd43b211a8821490972f0ca64280842415cbc3299082210903374eca864208698845d3b2909a0218605174eca4260886180c5d3b21a90821c510f750ca86240781413dd432a18811e0503881241120c40a1048838007e188) (a4N (a4N (a4N a4Z
 (a4U 0x23b2b3a32a0b29933bc091b09199280a0543cb282091d9f11134f0c80426b69440d4c3b28a011d2b091512eca042874d4214d43b20109ad21083841421208c10a0298068050434007e0aa) a4Z)
 (a4U 0xcad0ea890ce2ea870ae4cac42e264846021152eca8264127441454bb2a098149d103512ec8a42611ca81544bb229081c72a0314f2c86a420f9944453cb22918843c50914f2ca84260f7941453cb2a1081bde5038094412110a0c2098068034007e109) a4Z)
 (a4U 0x3283b2a29b241c28b32c211c8a41b9920893854c3b298a1034d085530eca62804d3420d43cb2a190836092150f2ca24680d1241543cb28918234490334cf084a620ce9244d33c211a8827a48934cf0a426809d9214d33c29098227648352d0e8a6420b00685434ba91a082cc18950d2ea46280b08615434ba918822c2183809421241110c40a8070007e1a8) (a4N (a4N a4Z
 (a4U 0xce262cae84aecec6a4a86424c80621821411205109082c40a1098068052034007e00c) a4Z)
 (a4U 0x8aed0aae8c4eca864ca88e6c264006422134cf6a64821509224d33daa109851a48552cf68a40633b920cb55b9aa1085423112d56e8a2461468c1534dbaa0118cee303805411209180e009208c05402a007e0ca) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRLLLR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x30b1bbb2a23c312b9333a0aa29910818854bc31aa09057741134f0c8a64035d500cbc531a12885663092f14ca84261580c14bd4322980950e303805221141088c40a1098068052007e0aa) a4Z)
 (a4U 0xa050cca908cec4ae70ea84c8e4a682402261350ec8a4621075024d43b229188419405350ec8a460306500d4bc32a11883b310552f0ca84602ecc40cc5bb22990840e3116f50c8a2460ff0c15bd43228901bfc303821241090c40a8090862058007e109) a4Z)
 (a4U 0x8d00a92ce2eca8c8470f30e4ae8a2c6402426172d0ea26480afb015cb43a899022bec03350cea46820b12c05cc3b29a1082b2a11730eca64280a02815cc3b299082280a0352f0c84a6208c244543cb291a0826890970f2ca64280802415c3cb2990822009034f30ca864208b8c853cc329a1081f0311512eca48620768c1544bb2921809da3038214112811408c060858007e1c8) (a4N (a4N a4Z
 (a4U 0x3b1b9aa30aa3b2a1a389aa289130981044d3b1a12885c71098034212050c0c08a8091064058032007e02b) a4Z)
 (a4U 0x3a42b33ab2a1bb0c142b242930b89912180854c3b2291884e1405530ec8a460338500d4c3b1a9208497089530ec8a264112c2154c3b22898144b0832f50c6a8421388c443dcb2192884dc3092f50c8a4261310c14bd43229081cc4303811241120c08a2098068054007e129) a4Z))
 (a4U 0x3832a2b3c083a9b3241bacc2a31994c23990a1084d3c329a1081c710934f0ca6824071c414d3c329a0811c710334ed0a486206fc224d3b42920981bf08534ed0a482066fc20d4bb429a1081aa89152ed0a684205a22254bb429a09016888552ed0a682045a220cdc3b2a19081cc621350cea84620729824d433aa10981ca605350cea8420672980d44b3aa19081702a1134cea68420558a44c533a99208154289314cea64280550a14c533a99082154283821411240c40b0058007e267) (a4N (a4N (a4N a4Z
 (a4U 0x8ececaca8e2ac6c84e2f0c64264a486021805411241180c20a8094070048807e00a) a4Z)
 (a4U 0x32a382b1b931c310ab11b8bb42111808a22854bc32a1908494a81750cea86421242845d433aa189045ca05750cea8620517280dcbb422989045e88572ed08a620517a20dd433a9920840428936ed0a84260e58a14dbb42a1081b96283841421301090c0892064058007e129) a4Z)
 (a4U 0xca8850eccea86f0a864ca650f0864a6402022152d0ea68420d524454bc322990825890952f0c8a62409624154bc3229881258903350ce6a8420d51844d43b2a1908258609350eca86240961814d43b2a18812586030f4d2a846208e0a243d34aa10982382850f4d2a842068e0a0bc354a29188238188f0d528a42608e0613c354a29081a38183821441301090c80a4052007e1c8) (a4N (a4N a4Z
 (a4U 0xc4eec2ecaca8e6d02ea46826a60448212f14c6a482175c2254c3b2a1900dbd083841405221110c10a8092064058030807e04b) a4Z)
 (a4U 0x3a432a33b23b2a1b932921bb190a9089804c53b20901ad3520350f2ca082654844444bd32010a9d2b1058214090c0c80a0490261054038007e06a) a4Z)))
 (a4U 0x1080ca6ead2912e846470ecaf0ca88a4ec4226021530ec86a42066d0454c3b29a1080f7409530eca682403dd0154c3b29a0810f74034d0f2a8642067cc04c53b2921880f9209314eca482603e4814c53b2920818f92034f12c86a4206744453c4b29a1080fb1094f12ca682403ec4153c4b29a0810fb10372d0e8a6420663085cbc329a1080fcc0972f0ca682403f3015cbc329a0810fcc032d16ea86420640c84b45ba992080cc3092d16ea64280330c14b45ba990820cc3038410a0a1098068054007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xcae6cca8ca68f0e8468c6e4864242a021530ec86a2416244154c3b21a881589103350ec6a82415e8c14d43b1aa08157a3038114412090a0c20a4098068051007e08a) a4Z)
 (a4U 0xa2f0c84ae0ca870ca8eac2a8e6c04682624172f0c8a64210b3045cbc32289903d2c0572f0c8a2604f4b00bcd43228918468604f350c8a24071a180bd45b2a190842a51112f6c8a2640f414144bdb2289813d0503881409211120a209404c038007e109) a4Z)
 (a4U 0xe0ca9064cc4e2a8eac6ec8653064e264282a01530eca86420ce60254c3b2a1890339805530eca86204ce600d4c33aa190820b089530cea8624082c2154c33aa188120b083350ce6a8420ad1244d433a29908220489350ce8a6240881214d433a29881220483314cea68420ad0a44c533aa1908220289314cea86240880a14c533aa1881220283441221110c20a4098070007e1c8) (a4N (a4N a4Z
 (a4U 0xca46cac8ce6c6ae6cea486420a22481314ec64a82174c42543cb29a1085bd103841411221084c80a1092060854038007e04b) a4Z)
 (a4U 0x32ba9ac31a242932a1b8bc9c09209910b0054c3b22918847b085530ec8a46031ec20d4c33aa118843e489530cea842610e92154c33aa1081c3a483512ce8a6421240a4544b3a29188460289512ce8a4261170a1544b3a29081c5c283809411221140c20a4098070007e129) a4Z))
 (a4U 0x8b02cce6aae8c4eca86702ca8d084e60404221530eca64820a1e0254c3b2a1890285805530eca86204a1600d5cb42291882624a1570d2a426809692155c34a9098225a482f370c84a620988c43c5cb2891a025a304f172ca24608968c0bdcc32a19081e81a1356ce84a6207a06454c3b29920820e1894ed30a862407506153b4c2a18811d4183411281140d00a208c060807e1c8) (a4N (a4N (a4N a4Z
 (a4U 0xead0eaca8ac42f0ec6ac27042684468021530eca864216542454c3b2a1908585083530ec86a421670c443cd32992085a6308f152c6a4281698c143d4b229809598303809405221140c10a4098068052007e0ca) a4Z)
 (a4U 0x31ab8ab23b13c1b232a1c19238a0919028854c3b2109a84cb40552f0ca2486133500d4c3b2092983e3089530ec8246a10e42154c3b2892183b50830f52c84a261310c443d4b2a1081cc0303811241120c40a0498068050807e0e9) a4Z)
 (a4U 0x806eac6e28e4ceca870ca8e82a442ca0426152f0c8a6240ede0854bc32a18813b5803350eca68240ecd044d43b2a1810bb14030f74ca46280e60c13c55b292081b7a303209141084c40a8091062058007e0c9) (a4N a4Z
 (a4U 0x20aa3bb2a2439329bb12a389a9310818854bc32a18905534214f30c86a421540c453cc3211a80d323098092031050c0c10a2098068054007e06a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRLLL : E19B.Tree :=
  a4N a4TRLLLL (a4U 0x3b28c2a13b1b4a8a3843b291b293c0d0cc1219200853c34a9a1080790914f0d2a648201e42253c34a990a00790854f0d2a642081e420dc3b4a9a10807889170ed2a648201e2225c3b4a990a007888570ed2a642081e220d4c3b2a19080b2681530eca864202a18854c3b29a1080a4611530eca648202918254c3b2990a00a4605530eca6420829180d5bb422990806e4a156ed0a684201392455bb429920804e48956ed0a642801392155bb429908204e4832f6d08a64201b8a84bdb429a10804e2912f6d0a64820138a24bdb42990a004e2852f6d0a64208138a0d4c3b2a19080681a1530eca684200f86454c3b29920803e189530eca642800f86154c3b29908203e183821441300d00a4007e3a6) a4TRLLLR

set_option maxRecDepth 100000 in
private def a4TRLLRL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xa6cca8c8aac46ecae87086e40482624021370ec6a48215a0a25cd33a190a855a285314eca804273b0a0dd34baa189054219112d4e8a2461410615c3d32298094fc183881405221108c20a109407004c007e0ca) a4Z)
 (a4U 0x90f08a4ce0ca8704ca4ea2aec64046c2628152f0ca86420ffb0854c3b291a083fcc09530eca86402df300bd5c3211a883fa609134eca64802de980bcc532289903f852114f2ca68420fe94444bd32a1180b78503881441221108a1094048438007e109) a4Z)
 (a4U 0x100ca6a90eca6c2eec86504ec82ea9028446021512ec8a6420b1c88544bb2a10982bb205512eca84206aec80c53cb2291882c712114f2ca82460aec41453cb2a0901abb103530ec86a420ac2845c4bb2909a027ca05712eca426089f280cd3c32192882b050916f2ca462809f14145bcb29188227c5038094110c0c2098068034007e188) (a4N (a4N a4Z
 (a4U 0x3b21933b23b1b2a1b121ba9908a0290854bc32992085bf109841421203084c08a2098068054031007e02b) a4Z)
 (a4U 0x323abb4383229b932430ac3b09918a910a185d4bb2a11884dc609750eca84621309815d43b2a1180cc260316f2ca84621341424dbc32289184ae50536f0c8a24072b940dd3c32192883ca48972f0ca86420e29215cbc32a1900b8a483809411281140c20a4098032007e129) a4Z))
 (a4U 0x23283b2a43aa19332a4b98cc2a1a31c0b981089053cc321a9081b6a11712eca46820592825c4bb2918a0164a05712eca4620859280d3cc32a19081c8701134eca864205618844d3b29a1081a4611134eca864205218244d3b2a1890148605134eca8620452180cd3c32a19081a652114f2ca648205f142453cb2990a017c50514f2ca642085f140c3d4b2299081843210f52ca48620508c243d4b2920981423050f52ca48206508c0cc533a299081982a1314ec86a420490a44c53b2921880fc289314eca482603f0a14c53b2920818fc283821481241110c4098007e2e7) (a4N (a4N (a4N a4Z
 (a4U 0x32b9b32a31aa3c2391a31b9219090a80854bc321a90858d10552f0c86a40363440c4d3b212988564309350ec68a241490c14d43b1a28815243038094412110a0c20a4098068051007e0aa) a4Z)
 (a4U 0xcaca8ad0e6cf0a6462aed0642e624842081512eca8462120c8854c3b2a1081c8120334ed0862a41191224d3b421892847248534ed0a6042918920d44b3a289183cc2a1512cea68241080a4544b3a98a103b2289512ce8624a1100a1544b3aa0091bb02838094111050c0c20a4098070007e149) a4Z)
 (a4U 0x10e8c4c0826eeca870ea886ce29062c06a4a241530eca86420d4e045c4b3aa11882a7809712cea84260a9e015c4b3aa1081aa7803734ce8a6420a8a825cd33a298902a2a05734ce8a6204a8a80dc533a1a90831c8916f2d08a642091a225bcb42298902468856f2d08a620491a20cdc33a29908292489370ce8a6240a49214dc33a298812924835012210c0c4092061038007e1c8) (a4N (a4N a4Z
 (a4U 0x33a2b2a2130bc3a9a993889a9211b0084bd43291a085cc308f134c4682a1758c154c3b2a18095c8303809405221141090c20a4098068051007e06b) a4Z)
 (a4U 0x8acac8ca8c68eaa4c8e90e640642426021316ec82a4613b8a44d43b289201ce8289350eca260853f0a1543db2289904ee1a174f0ca628053f0625d3c3290821ce8185881405241110c08a2094070048207e0ca) a4Z)))
 (a4U 0x8b02d086ca0eca8ac7250f2ce870ae8640644221314ec86a420564844c53b291a0813d209314eca462804f4814c53b29188213d20370f2ca864205f2425c3cb2a189017c90570f2ca862045f240cdd3b2a1908184621374eca486205c9824dd3b292098172605374eca482065c980d5cc321a90814e311174eca864204d0c245d3b2a1890134305174eca862044d0c0cc533aa19081042a1536cea68420310a4544bb2a19080c0289512eca86240300a1544bb2a18810c0283881441120c10a4058007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x32a30a3392b43a43a1ba893189229018854c3b1aa10858941134f0ca8640361d00c3d4b2a1081d7c3038212051090c0c40a1098068052007e06a) a4Z)
 (a4U 0x233b832a2c21a2b9b3c18aa1ab89881091305d43b2a1908460c11750eca86421173015d43b2a1900c5cc0372f0c8a6421142415cbc3229900c50903316eca862410d0c14c5bb2a1881434303841421281110a088a064058007e0e9) a4Z)
 (a4U 0x10e4acf0c6206ec908ea0ca870c824e826a442130f6ca84620c7c424c3db2a109831f10530f6ca84206c7c40d3cdb2a118830e9094f36ca84260c3a4153cdb2a1081b0e902f572ca86420c41823d5cb2a1890310604f572ca86204c4180d43db2a11881ee18950f6ca842607b861543db2a10819ee183821441280c80a4052031007e188) (a4N (a4N a4Z
 (a4U 0x38b3ab313bb2c2a1b13989a128a1180854c3b29a1085d11118094032050a0c10a8094064058032007e02b) a4Z)
 (a4U 0x22938a39b2ab8b1b2bbaa1932a181b1081084bd432a19084852092f50ca86241214814bd432a188148520374f0c8a6421213025d3c3229890484c0574f0c8a620521300bcb5d1a2908484188f2d7468a241210613cb5d1a2881484183881411120a109407004c02a007e129) a4Z))
 (a4U 0xd0e4a10ac2e6eca8a86ccea828650e86244201350ce68a4208ac2454bb422918821508952ed08a42608542154bb4229081a15083750ec8a46209ab025d43b22909826ac05750ec8a42069ab00d45b3a29908268a09516ce8a62409a281545b3a29881268a03752d0a6842099a245d4b3aa1908264889752cea86240992215d4b3aa18812648838415012209206104c038007e1c8) (a4N (a4N (a4N a4Z
 (a4U 0xe0ca8acee2cce6d04b0ce482264486a82150f2ca684216a441543cb29a100da9103152eca6842146421454bb29a100d19083809411220c40a1098068052034007e08a) a4Z)
 (a4U 0xc8ece826ea5070ecab08e46cb02a62440821530eca8602529440d4c3b29a108446c11530eca468211db0254c3b2989023d6c030f52ca84620f30c843d4b291a084743090f52ca46280f38c143d4b2918823c8303805421211088a4098068054007e109) a4Z)
 (a4U 0xa250d086cae4a90c62aeb0ce8ca864e6824021881501240c40b006801a007e008) (a4N (a4N a4Z
 (a4U 0x2aece6aeca8c4e4a26486ac2864021809403205121090c20a8094064058031007e00c) a4Z)
 (a4U 0x3b28aba84191a3b3ab1b91a8989220130855cbb2990a054c605572eca8206551980cdbd32a0099550503841409221180c10a809044a034007e06a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRLLRR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xa306ce0eca886ecca86ec86286402a4421570ec68a4215e98155c3b1a2900d7a60336f0c86a4215e9414dbc321a900d7a503811421241180c40a8092049030807e08a) a4Z)
 (a4U 0x39b3832a32a1b290bc1a3921bb08922990085cc3b22989043ac05730ec8a62050eb00dcc3b229908438905730ec8a64030e240cc53b2992084303092f50ca86240e58c14bd432a1881396303809441221180a408a068051007e0e9) a4Z)
 (a4U 0x10ca6d082ee8b0cf068aca864a6ec242860421512eca84260b0c81544bb2a1081ac320314f2ca82460b0c41453cb2a0901ac3103712ec86a4208c28454c3b28a190200a05530eca2860480280c5bcb21928823050934f0ca26840801414d3c3289a012005038094110c0c4098068032007e148) (a4N (a4N a4Z
 (a4U 0x2a1aa0a33b2a20bb2ba9b308101911885bcd421a9085ba188f6d508a62416e86155c3b1a29085ac183841405301090c80a089206405102a007e06b) a4Z)
 (a4U 0x8e2ca80ce8a8e6b0d0ec50ca846064a42621156eca864212d981455bb2a1900cb66030f74ca86421388c44bdd32291884e23090f74c8a6421338c143dd3229900cce3036f50c8a6421038a44bd432a118840e289512ec8a6420ff0a1544bb229900bfc283881409221140c10a4092058007e149) a4Z))
 (a4U 0x1a2bb03b2a248c3bb2c21c2b21924c3b2900989053cb42a19081c90914f2d0a846207242253cb42a10981c90854f2d0a8420672420dc4b3a9a1081cea11712cea6482073a825c4b3a990a01cea05712cea6420873a80dc53b2a19081b2321714eca864205e0c45c53b2a1188178309714eca842605e0c15c53b2a1081978303821501240c4098068007e1a7) (a4N (a4N (a4N a4Z
 (a4U 0xca46eeac0e6c28f070ea62486422ac841530eca864216242454c3b2a19085390830f52c68a241670c454c3b2a1081d98303841421205108c10a2098068054007e08a) a4Z)
 (a4U 0x30429a3b29bb0a11bc3b123b20a8a1129808544bb21a908499211512eca8624126c81544bb2a188149b203512ec68a4211c444544bb2299083e3105512ec8a6402f8c40d4c3b29920848650974f0ca84261149415d3c32a1081c525038094410a0c10a4098068032007e129) a4Z)
 (a4U 0x32a4321bba430b3aa1a3a9931cc10a81909080543cb21a90835e9114f12ca84620c624253c4b2a10983189054f12ca84206c6240c54bb21a908354491370ec8a4620961224dc3b229098258485370ec8a420696120c4db3a2918823e289136ce8a42608f8a144db3a29081a3e283512ec8a64208b064544bb229908228189512ec8a62408a061544bb229881228183881421211140c40a2070007e1e8) (a4N (a4N a4Z
 (a4U 0xac6ae4ca8a84ea6c8a04286c202641881409205140c10a209027004a02c019007e00c) a4Z)
 (a4U 0x33b29bb2a239432b933228ba29910818854c3b22990853d4212f14ca46821498c253c4b2918a0508305805203141088c40a2098068051007e06a) a4Z)))
 (a4U 0xeb3068ca8e8eca270a84d30ecb2c82e64262401530eca864206ae0454c3b2a11881ab809530eca842606ae0154c3b2a10819ab803530eca864206a48454c3b2a11881a9209530eca842606a48154c3b2a10819a9203530ec8a64203942454c3b2291880e5089530ec8a42603942154c3b2290818e508316f2ca864206114445bcb2a118818450916f2ca842606114145bcb2a108198450374f0ca86420538c45d3c32a118814e30974f0ca84260538c15d3c32a108194e303421140c40a2098068007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x3ab2b3b2a1b4138c39abab090a1191a00854c3b29a108591405530eca6840364500d3cc3211a885703094f12c6a82415c8c153c4b1aa0815723038092111410a0c10a4098068052007e0aa) a4Z)
 (a4U 0x2b8a821b1c33bb2a19432a3219292018b9085d43b2a1188476c05750eca846031db00dcbc32a190847490572f0ca864031d240cc53b2a190842c311314eca84620f48c14c53b2a1180bd2303811421281140a088a064058007e0e9) a4Z)
 (a4U 0x32a392bb0ab21c493b43b2a3c20929908209843d4b2a19082fb1090f52ca86240bec4143d4b2a18812fb103134ec8a4620a742244d3b22909829d085134ec8a4206a7420d3cc329a1083269114f30ca86420b9a4253cc32a18902e69054f30ca86204b9a40c5cbb2a118833e609172eca84260cf98145cbb2a1081b3e603821441210c80a4052038007e1a8) (a4N (a4N a4Z
 (a4U 0xeace6aa24aceca86aec422846c846021350ec8a4621734414d43b229180dcd103841411221088c20a8091064058030807e04b) a4Z)
 (a4U 0x32a22b2a313b3aa123b1ba1a980908118844bd31a8a1050050956d2ea820653e940c35bcaa19085042912f4d6a62481408a15bcb42a1018cfc283821481209110c04b008c06401a007e0aa) a4Z))
 (a4U 0x8ecae6a8c8d06ed0ea88ace452b0642602420f14d2a68420a4c243c4b52a091824d084f12d4a8240693420dd434aa19082928a1730d4a28460932215cc3528a101a4c883370d4a684208b9244dbb529920821448936ed4a82640769214dbb52a09811da482f16d4a864208b8a843db5291a082142890f6d4a28640768a143db528a1811da283809421300d00a106401c007e1c8) (a4N (a4N (a4N a4Z
 (a4U 0x1b131a293232bb2a1a31aaa00809189044b5ba18a905b0189841421301082c80a089106405042a007e02b) a4Z)
 (a4U 0xce2a8f0e0c8a6e64b0c690e6824648a2c421350eca842612e1814d43b2a1081cb860374f0ca824612e1415d3c32a0901cb8503530eca86420f192154c3b2a1900bc6483821409241180c10a8094032007e0c9) a4Z)
 (a4U 0x3b282b420bbb29bb1a42a138a931209990804d43b2290983d2c05350ec8a4206f4b00d3dc32a11883caa092f50c8a4260f12814bd43229081bc4a032f14c8a4260f42414bc53229081bd09038114812411208c062050838007e0e9) (a4N a4Z
 (a4U 0x3208bab9b2a1ba9332a1ba3119028210884d3c32a109855a50552f0c8a40633e940dbcb421a89055a2914f6d0a62481560a143cb52a11884ec2838054113010a0c80a2094064018807e0aa) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRLLR : E19B.Tree :=
  a4N a4TRLLRL (a4U 0x4293b1bb2a3b1aa0b3c2192c8943213aa09098054c33aa11880e9809530cea842603a60154c33aa10818e9803530ec86a4203950454c3b2921880e3409530eca4826038d0154c3b2920818e3403512eca4862039c82544bb2920980e7205512eca4820639c80c4b53aa19080c452174f2c86a420319445c3d32921880c050970f4ca48260301415c3d32920818c05032d16ea86420340c85b44ba9a1080cc3096d12ea68240330c15b44ba9a0810cc3031410a0c40a1098068007e267) a4TRLLRR

set_option maxRecDepth 100000 in
private def a4TRLL : E19B.Tree :=
  a4N a4TRLLL (a4U 0xc08ae7084acee32c90a7128450eca86b30ec246021134eca6842024c8444d3b299208093209134eca6428024c8144d3b299082093203530eca8642025c6044bd329a10809511112f4ca648202544244bd32990a009510512f4ca6420825440d43b4a9a10805509150ed2a6482015422543b4a990a005508550ed2a6420815420bcd43229908072620f370ca68420129843cdc329920804a608f370ca64280129813cdc329908204a602f52d0a8642019928354bc2a1908060490d52f0a8462018122354bc2a1098060484d52f0a8420618120b3cd42a190805c1a0cf350a864200c06433cd42a1188030188cf350a842600c06133cd42a1081830183821440d00a8034007e386) a4TRLLR

set_option maxRecDepth 100000 in
private def a4TRLRLL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x2ae8ece0c8aca86ec64e50c2640824a621370ec864a215898255cbb2a1180d2a60356f0c6a48215b94255bcb2a1180d6c503809405281140c40a209804a031007e08a) a4Z)
 (a4U 0x2b3b2a32ba12a339cc0a3bb10a98920918054c3b2a1018bed80334f0ca68420f79444d3c32992083ac50934f0ca64208ea140cbd432299083cc3212f50ca68420f90c44bd432990823b0303441209105090c20a4098068007e0e9) a4Z)
 (a4U 0xae30e0ca86eca8b08c6470e2ce68ca4608224134f0ca46280af3014d3c32918822bcc0352ed0a86420b12c05cc3b211a8823ca09512cea248607e281544b3a892019f8a0370f2c846a208ea425cbc32920981f490572f0ca482067d240cc53b2291882603212f50c84a620898c44bd43291a081f6309314eca42860758c14c53b290a019d63038114092811408a064058007e1c8) (a4N (a4N a4Z
 (a4U 0x312b9aa33a33b2a32ba121a88091098544bb2291885bd109821441203084c80a0894062051038007e02b) a4Z)
 (a4U 0x6e40ae8cecaeca86306c826c90e280a6424172f0ca8624135a485d43b21a8904e0911750eca684212ea40dd43b2299084888a1750ec86a4211ca245d43b29a100c62883752eca846212b8c85d43b291a084b6309750eca42681318c155c3b289021caa303809421281140c04a4061058007e149) a4Z))
 (a4U 0x43832a182c0b81bc33a9b243212c1bb2910a19084c53b29a10818d209314eca68240634814c53b29a08118d20312f4ca864206344244bd32a189018d10512f4ca8620463440d4c3b2a190811d089530eca862404742154c3b2a188111d083750eca864206b2885d43b291a0817aa09750eca462805ea815d43b29188217aa0356f0ca684206b14455bc329920817a50956f0ca642805e94155bc329908217a503811420c8094064038007e227) (a4N (a4N (a4N a4Z
 (a4U 0x32bc32b2323a9c22b92c213a19090980854c3b1a289059511134f0ca8620562c40c54bb219288528309152ec8642a14b0c14c53b229009d1e3038054092210c0c40a1098068052007e0aa) a4Z)
 (a4U 0xecaca86d08e470ec8430aec68e26284240a1530cea8064320600cd3c321a89046a51134f0c864a21129424d3c32a0091bae5032f50c8a2640f38c84bd4321a9084383112f50c8642a1050c14bd432a0109bb4303405209141090c20a4098068007e109) a4Z)
 (a4U 0xcaaec8492704e6a502a2f06d048e6628402c12f0d4a24680d2c214bc3528918234b08352cf0a84620ceb0854bb42891a0290c0552ed0a24608a4300c534baa19082c052134d0ea68420a71444d343a918a029650534d0ea46208a5940c3b4d2299082781a10ed34a68420828644bb45291a0828c1890ed34a642808206143b4d299082208183811409221140b008c068007e1c8) (a4N (a4N a4Z
 (a4U 0x3438baa39231a432b38a12189292980854c3b2a18815d8303841421205109090c10a2098068054007e02b) a4Z)
 (a4U 0xecace8c10a848aeeac6eca462468604221374eca864214598845bd32a1890516521821405241180c08a8094048231007e04a) a4Z)))
 (a4U 0xe0b084cead08ca8648d0a292ecad0842e264602134f0ca846205a5024d3c32a109816940534f0ca842065a500c53cb29a10817510914f2ca682405d441453cb29a08117510334f0c86a4205b4244d3c329a1080e308934f0ca6824038c214d3c329a0810e3083712eca684205ba845c4bb299208172a09712eca642805ca815c4bb299082172a03714eca86420548c8544bb291a08136309512eca462804d8c1544bb291882136303821240c4098068051007e247) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x8ac6c886acec4eace8a68e64406220a421750ec6842a15a1815d43b228901d2e6030cf7268a2414686453b4d9a0a9051a1892ed748a4261560615bb4c2a1900cf8183805481211140c08b008c05202a007e0ca) a4Z)
 (a4U 0xeace06c8aec62ca870e8c50428e28464a021712ec8a2461172885c4bb298120c5aa03712eca84261152485c4bb2a1018c4e903370ec84a261021445d3c3299020b9c503811421241180c088c068030407e0c9) a4Z)
 (a4U 0x232a83c31224ba9c323c32b8aa094318090918544bb29a108306a11512eca86240c1281544bb2a1881304a036f30c8a4620b8a485bc4b2899202d49056f12ca26408b5240d44bb2a19082508a1530ce86a420a0a2454c33aa11881e4885530cea8460279220cdbc32a1188312521370eca62840bf9414dc3b298a012fe503841481221110c0864038007e1a8) (a4N (a4N a4Z
 (a4U 0xcaec6c2aea824ecec684864242a0861805409211082c20a4098068054032007e00b) a4Z)
 (a4U 0xeacca8690ceab0ec8c502ecae42246842061512ce8a642139601544b3a29900ce580334f0c864a21259424d3c32a109845850534f0ca8420716140cbd4321a9084703112f50ca82460f88c14bd432a0901be23034112091210c0c40a2098068007e109) a4Z))
 (a4U 0x3940b329b8bb212b2a1a2c11bc1b292180108843d34aa19082390890f4d2a862408e42143d34aa188123908374f2c8a64208b2445d3cb22918822890974f2c8a42608a2415d3cb229081a28903156cea864208f982455b3aa189023e605156cea862048f980c3d4daa19081e81890f536a862407a06143d4daa18811e8183821441300c80a4052029007e1a8) (a4N (a4N (a4N a4Z
 (a4U 0xcae4ca8e082aeec8704e268864226ac41530eca8642164c2854c3b2a0109da2321350eca68205668c454bc3298a1059a309811409203104c20a4098068054007e08a) a4Z)
 (a4U 0x303a9bb2a942c1ba0b411bc298b0a119200854c3b2a19084a3301530eca842611dc8154c3b2a1081c7720334f0ca824611dc414d3c32a0901c77103370ec8a6420f28c45cbc32291883ca309750eca86420f10c15d43b2a1900bc43038094110a0c20a4098068054007e129) a4Z)
 (a4U 0x43b03b2a43b2a0a43b2aa143bb2a099908109854c3b21a908362c1172f0ca46820d1b025cbc32918a0346c0572f0ca46208d1b00d4b43aa19083584a134d0ea68420b39244d33c291a082a848934cf0a46280aa1214d33c2918822a8483821441211180a8094070007e128) (a4N (a4N a4Z
 (a4U 0x42a8ecb0c6ca8c2e64c2e6a6408421803405221141090c20a4098068051030807e00c) a4Z)
 (a4U 0x33abb2aa3993b28b42ba89c30a1911a0084bd43229180d483214f12ca68403458c453c4b298920546305811203109084c20a4098068054007e06a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRLRLR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xec2c6aca8cea26ae64d06e840648482021730ec68a2413d8a15cc3b1a28814f628352f0c86a2413d86154bc321a8814f6183881441211120c20a4091070048807e08a) a4Z)
 (a4U 0xe6ce6ca88c6ea6ca4eca870aec40284420214f12c6a84210a2445c3cb2a189039290570f2ca86204e4a40cd43b2a0918386485350eca82406e1920c4d3b1a2908422291134ce8a6240db0a144d33a2988136c283881411241120c40a2070018807e109) a4Z)
 (a4U 0x8ca8ca2eac690ca50e6830e6c70ea464020421512ce8a46208fa885c4b3a91a08272a09512cea8246081a81544b3aa0901a06a0314d2e84a6208f94445b4ba9920827250914d2ea28460819414534ba8a101a06502f14d28a4620988a83cd3421a908294290f34d0a82640968a13cd342a098125a2832ed508a6420a506843b54a129882621912ed50a28640968614bb5428a18125a183811421301088c8094064007e208) (a4N (a4N a4Z
 (a4U 0xcaae2ca8aecaec6ca26e8624064428112f4ca68421734424c3d329a1085cb1038414112050a0c80a2091060854038007e04b) a4Z)
 (a4U 0xc246ea0e904ace648ca870a4e6286a02c421172eca648213898245cbb2a09904c4605172eca8260531180d5bcb1a92084e250956f2c8a26413114155bcb2289814c4503370eca864212192454c3b2a1188430489530eca82640fe12154c3b2a09813f8483809421241180c40a8092031007e149) a4Z))
 (a4U 0xc430ee6a2c8ce4a0ec8642f06c914b26286a0421134cea8642057c2444d33aa118815f089134cea8426057c2144d33aa108195f083752cea8642057a245d4b3aa118815e889752cea8426057a215d4b3aa108195e883570cea864205792455c33aa118815e489570cea842605792155c33aa108195e483316cea86420578a44c5b3aa118815e289316cea84260578a14c5b3aa108195e283530eca864204a86454c3b2a118812a189530eca842604a86154c3b2a108192a183821441300d00a4062007e287) (a4N (a4N (a4N a4Z
 (a4U 0x23b2ba33a8b2a1b13891c3b09911a82083c54b28189259b103350eca082475442444d3b281892547083821405208c02a4098068054031007e06a) a4Z)
 (a4U 0x22bbb2a1c2133941a3c10ab123890b1882985cb3c29a108494c1136ed0a4268123b014dbb429098248ec03841409301090a2098068054007e069) a4Z)
 (a4U 0x3832a42328328babc1b323c1342938990909a0544bb2a190835d809512eca86240d7601544bb2a188135d803512ec8a6420a3422544bb22989028d085512ec8a6204a3420c53cb21a90832651134f0ca86420b89424d3c32a18902e250534f0ca86204b8940c3d4b2a19082fc3090f52ca86240bf0c143d4b2a18812fc303421211140c40a2098068007e1a8) (a4N (a4N a4Z
 (a4U 0x32b40b39b39233ac399310a1a1aa90843d4b29a0905c3083809405221110c80a4092061054038007e02b) a4Z)
 (a4U 0x2a232bb2a24293b3a9a93239b1090818854c3b2a1810d394214f30c86a043448c453cc3291a00d1e309841203105088c10a2098068054007e06a) a4Z)))
 (a4U 0x2b438b1caa2923b0c01c3b13a91b4a1c391a00884b43d22990810d0912d0f48a4620434224b43d22909810d0852d0f48a420643420dc33d22990810c89170cf48a4620432225c33d22909810c88570cf48a420643220d4c3b2a19081a2681530eca864204018454c3b2a1188100609530eca842604018154c3b2a108190060372cf0a86420349245cb3c2a11880d248972cf0a84260349215cb3c2a10818d24834d2f0a86420348a4534bc2a11880d22894d2f0a84260348a1534bc2a10818d2283821441300d00a401a007e2a7) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x8e46a2c106a48e6ae8ce2ca8c2a6804421570eca642815e18155c3b2a1018d5060336f0ca624815e1414dbc32a0118d50503805409241180c10a809404a032007e08a) a4Z)
 (a4U 0x23b283b1bc1a0b213c2b1a1b38a8a99120085c4bb2a1890472a05712eca862051ca80dc4bb29a10846e911712eca864211aa415c4bb2a1900c6a903570eca68420f29445d3c31a128840450934f0c8a4260e61414d3c3229081b98503809441211180c208c068032007e129) a4Z)
 (a4U 0x2b9b32a3c2b13141ba92c09c3b19090a18820544bb289a10343205512eca26804d0c80d4c33a1928833d089530cea64820a2c2154c33a99200a8b08372f0c84a620cb1445cbc3211a8834050972f0ca24860bc9415cbc3289201af2503512ec8a6420c80c854c3b29a1082e6311530eca86240ba0c154c3b2a18812e8303811421140c40a0898068007e1a8) (a4N (a4N a4Z
 (a4U 0x2b3a3b31ab2a32a39baa10a01819108834c55aa19085b81890ed74a862416e0614bb5c2298095b4183805441301090c80a409206085102a007e06b) a4Z)
 (a4U 0x8ac6ca6ae308caeaec2868ec2046804421374cea680253b984455bb2882194ee609530eca264093b180c33dd2a18814ee1a12ed56a026853b8615bb4c2988124ec183803481221108c04b008905402c007e0ca) a4Z))
 (a4U 0x80ad0ca8b2d02ed0ae84b08e308e4664242061530ec864a20a3d0254c3b28921828b405530eca24806a2d00d44bb289218291205512eca24806a4480d4bb42a19082364a152ed0a684208812454bb4291a0823c48952ed0a864208792154bb42a1900a1e4834d0f28a64209a8a85343ca1a9082562914f2d0a84620948a153cb42a1180a522838111210c0c40a0898070007e1c8) (a4N (a4N (a4N a4Z
 (a4U 0xc6ec8aca8ac68ae6ce6ca408260224416ed30a842616b8613dcc31a810a5ac183803481241108c20b008906045402a007e04b) a4Z)
 (a4U 0x3a432b389bb2932a1c33a43891b1892128084bd43281218cbb203512ec824a611b422544bb2091a8455085512eca02684eac20cd3c320a9904ce51114f2ca624812c9414d3c32811a0ca6503811421140c40a0498068030807e0e9) a4Z)
 (a4U 0xeca86ac90284aecec2a8ec4ca6842006642130ed4a86420f04214c3b52a1900bc10834f3708a4620efa4253cdc2a19083869054f370a86402e1a40bd5cc2a19083be610f57308a4620e19813d5cc229180b86603811409300c80a405202a01c007e109) (a4N a4Z
 (a4U 0xcaec8ca88ac2e50ec70624c264846a021530eca6840355444454bb21a908546311350ec8640a3478c14d43b2990825203038034052090c0c10a4098068052007e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRLRL : E19B.Tree :=
  a4N a4TRLRLL (a4U 0x90ec62aca704e6a902ecf04ca8e8506ca864400221512eca864201ae08544bb2a1908041811512eca8462010602544bb2a1098041805512eca8420610600cb43daa190803b0912d0f6a846200ec224b43daa109803b0852d0f6a842060ec20d435baa190803a91150d6ea846200ea425435baa109803a90550d6ea842060ea40c55bb2a190806a621156eca8642010184455bb2a1188040609156eca8426010181455bb2a10818406031536ea864200e944454dbaa118803a5091536ea842600e941454dbaa108183a502d34f6a864200e8a434d3daa118803a288d34f6a842600e8a134d3daa108183a283441300c80a401a007e346) a4TRLRLR

set_option maxRecDepth 100000 in
private def a4TRLRRL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xca8e6ca8642ecf0a848ae6226844ac021530eca864214fc40cc53b21928856e309314eca64281578c1454bb229081d0a303805441221088c20a4098068051007e08a) a4Z)
 (a4U 0x3832a3a2b2a1a90c3c3a13322b889913180854c3b2091a8419405530eca0286505d00d4c3b2091a8415105530eca40862ed440dc53b2a10983f83216f50ca28641020c4545bb28811a378303821241090c40a0498068050807e0e9) a4Z)
 (a4U 0x2b0c01aa3a2c3941bb2c3a1b38c2991a3089044d3b2a11882bb205134eca84602aec80cc3d32a19082cd12130f4ca86420b0c414c3d32a1900ac310350f2c846a208da425cb43a891a020490572d0ea2460881240c54bb2921882b2611152eca28640a0181454bb28a1812806038114090c0c80a2054038007e168) (a4N (a4N a4Z
 (a4U 0x32a93a2b3b23b21bb2192190818892854c3b29a0815c3103821411209084c80a4091062054038007e02b) a4Z)
 (a4U 0x4ceca8cae848ec4aae62d3064e206282640152f0ca846210b9225cc3b229188392485730ec8a4602e4920dbcc322990842e291512eca86420e48a1544bb2a1900b9228370f4c8a6421110644bc532a11884441894f12c8a64210086153c4b229900c02183881441209120c10a2094070007e149) a4Z))
 (a4U 0xca900cea86692d04e92ecb0a2ed0ae86240262416f30ca846206f2825bcc32a10981bca056f30ca842066f280dbc4b2a19081aa9216f12ca468205a2425bc4b2918a01689056f12ca462085a240d433caa19081948a16d12ea468203a2225b44ba918a00e88856d12ea462083a220d4c3b21a9081a4611530eca684205698254c3b29a09015a605530eca6820456980cd3c32299081ac52152f0c86a4205614454bc329218813c50952f0ca482604f14154bc329208193c503811481221140c4038007e287) (a4N (a4N (a4N a4Z
 (a4U 0x32a3b213abb18c33a133a8a09a129180854bc322990855710552f0c8a640355c40cc53b229188570309350ec68a2415b8c14d43b1a288156e303809441221090c20a4098068051007e0aa) a4Z)
 (a4U 0x810c6ecaca8c26af10ae64246ec24a648021530eca8642123cc054c3b290a18489209530eca2086516c80cd3c32891a048910534f0ca0268516c40dd3c3228990398321570ec82a460e60c454c3b2a19083943038114210c0c40a0498068050807e109) a4Z)
 (a4U 0x232843a98b3b2a32a39929c38cc2a19180a0904d3439aa108356c11530ec8a6420a830254c3b2298902a0c05530ec8a6204a8300d4bc32a1908358a81512ec86a420d4a8454c33a29908250a09530ce8a62409428154c33a29881250a0370ed28a462092a225c3b4a2909824a88570ed28a420692a20d44b3aa190822e289512cea862408b8a1544b3aa188122e28382144130109094062058007e1e8) (a4N (a4N a4Z
 (a4U 0x2ec68ece4e8cca90e846ca864240a6210f52c8a64037142454c3b2a11885d9089841421203104c08a2098068054031007e04b) a4Z)
 (a4U 0x10ae2d008ceaeca8ae6cd0a828264640421172eca846214b18255c3b2a190852a60356f2ca864214a14455bcb2a1900d26503821405281108c40a109804a034007e08a) a4Z)))
 (a4U 0x1a43b02a43b1ba09c321c2cbb211c328b8a9100854bc329a10818b10952f0ca6824062c4154bc329a08118b103734ec86a42055a845cc3b29a10813aa09730eca682404ea815cc3b29a08113aa0374f2c86a4205c2445d3c329218814090974f0ca48260502415d3c329208194090374f0ca684204ba245cc3b29a1080f8889730eca682403e2215cc3b29a0810f8883570ec8a64206118855c3b29a108142609570eca682405098155c3b29a081142603821411280c4058034007e267) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xcaead068eea508c8a68ae648642420c2152f0c6a8421635044d3c32a1810d8b4032f14ca846215c8c243d4b229009d343038092211050c0c40a1098068052007e08a) a4Z)
 (a4U 0x32a2b0aba1b2b239b41893bc1a11900812084dbc32a1908444511750eca846210a1425d43b2a0918402505750eca8240700940cbdb42298904422852f6d08a6205108a0dcc3b2a11883f2189712ce8a4620db0615c4b3a29180b6c183841421301090c80a0892064007e129) a4Z)
 (a4U 0xe30084b0ece6b08e6cb30ca70ac86e60842421512eca68420cba84544bb2a190832ca09512eca86240cb281544bb2a188132ca036f30c8a4620bb2425bcc32290982ec9056f30c8a4206bb240dc4bb1aa1082b4891712ec8a4620882225c4bb229098220885712ec8a420688220c53cb22918833050914f2c8a4260cc141453cb229081b30503841481221110c2064038007e1c8) (a4N (a4N a4Z
 (a4U 0x3b222bb2929b3a132b2a188119812088344dd2298905b6183811481221140c20b008c061050428807e02b) a4Z)
 (a4U 0x8ca0850eeca8850ec8ae470ea8464022c62152d0ea6842139b0454c3b229908494c09530ec8a62412530154c3b229881494c03821441301090a4098068052007e089) a4Z))
 (a4U 0xe0ca908c60ea4cc6b0e30e684c630e62424a81530eca864209ee0254c3b2a189027b805530eca862049ee00d4c3b229188279209530ec8a42609e48154c3b229081a7920314f2ca8642092942453cb2a189024a50514f2ca8620492940d44bb229188234309512ec8a42608d0c1544bb229081a343034411110a0c20a4098068007e188) (a4N (a4N (a4N a4Z
 (a4U 0x32b8b32b82c3a3b19343a90a19091a8a04d3c322990857708534f0c8a64035dc20c54bb29a1085aa309530eca86241680c154c3b2a18815a0303841409221110c10a8092064058007e0aa) a4Z)
 (a4U 0xe0ca8d020c8e490ca6aed046cae462a682414f30ca826412f488544bb2a09814bb203512ec8a46211ac28544bb219288459089512eca64820ebc20cdbc32128984be51136f0c864a21309424d3c329a0904c0503811441104c20a0898068034007e109) a4Z)
 (a4U 0x10a8a62ce86aec4ae628ce70ec6a02c4480214f12ca86420e4a4853c4b29a081390903172cea28640e19244d3c3209298384489152eca02648dc920cc5bb22990836c2a1134ec846a20dd8a244d3b29a081366283881421241108c40a1070018407e109) (a4N (a4N a4Z
 (a4U 0xe48cce6e8cca88e642a846c260a421841421203105090c10a2098068054030807e00c) a4Z)
 (a4U 0xec28a6e0ca90c8aa2e4e84ac064842c261174eca8460352180c5bd3229180d48503881411221140c08a4092048438007e04a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRLRRR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x32ab8abb13c32a32a1b928b189221018854c3b2a18815814034f30ca846215e8c243cd32a18815203038092211050c0c20a4098068051007e06a) a4Z)
 (a4U 0x32a3229b9a33aaa4132ba1c3a310099108084bc5321928844490970f2c8a462110a415c3cb229180c4290336ed0a86240f01214dbb42a18813c0482ed7308a6420fc8a433d4c299208422288cf712a82460db0a133dc4aa0901b6c283881409221140c10a407001a007e129) a4Z)
 (a4U 0xb02e68ed0e8c4f0c6a0ca8706ec42684a422150f2ca64820bc60254c3b2a19082ef805530eca86402bbe00bd45b2920982da504f516ca48206b6940cc55b2a10982da3053156ca84206b68c0bd4db29920826c188f536ca648207b0613d4db2992009ec183441281110c80a4092060807e148) (a4N (a4N a4Z
 (a4U 0xcecace8ce6850a8f0c8a486a42426021530ec86a421700c443d4b229009dc4303841421205109082c10a2098068054007e04b) a4Z)
 (a4U 0xcae4cc4e28ad086e8ca52e85028642a2601530eca82640fbc2154c3b2a09813ef083530cea864212612454c33aa118841c489530cea842610612154c33aa1081c18483512ce8a6421260a4544b3a2918841c289512ce8a4261060a1544b3a29081c18283809441221110c20a4098070007e149) a4Z))
 (a4U 0x4321ab832a1aba0b42b129b13b1bc0809109a054c3b2a09901f9805530eca826047e600dc533a891a01f4a05714cea246087d280dbd342a19081ee8a1714cea824607b2215c533aa09019ec883370cea846207d92855bb42129881f049136ed0a64280759214dbb42990821d64835012210c0c0891064038007e168) (a4N (a4N (a4N a4Z
 (a4U 0xae4e0ca89026ed0c8a5068ce6c8242a641730eca8640368a40dcc3b2a1908548883805421241180c08a1068054032007e04a) a4Z)
 (a4U 0xc3329b2c21231ba9c2bb0a4293a181010885cc33a9a108412489730cea68241049215cc33a9a081412483512eca68421048c2544bb29a090412305512eca68205048c0d4c3b2a19083c2189530eca86240f086154c3b2a18813c2183811441281120d00a408a061007e129) a4Z)
 (a4U 0x23c2b3c383229839b12c309a398943190a8a1054c3b2a1908364701750eca64820d01825d43b29920830a605750eca64802c2980cd3c3291a0834050934f0ca46820c29414d3c3291a00b0a503370eca64820b212254c3b2a18902bc485530eca86204af120d4bc32a1908310321730eca68420c40c454c3b2992082f03094f30ca86240bb8c153cc32a18812ee303809411241180c20a8094007e1e8) (a4N (a4N a4Z
 (a4U 0x2c6c42ca4c6aa8cac8a08480626421809481221110c10b008a06085402c018407e00c) a4Z)
 (a4U 0xace6cca8c462f0ae64c6e2a26844a8021530eca680434f444454bb21a900d16311350eca640834c8c14d43b29900a506303803441209084c10a4098068052007e08a) a4Z)))
 (a4U 0x32a03a932bc4b1a14194b8aca31b4a11a988120854bc32992081b8c0952f0ca642806e30154bc32990821b8c0352f0ca68420709c044d3b29a1081ac611134eca684205e98244d3b29a09017a605134eca682045e980c53cb21a90816e51114f2ca648204f942453cb2990a013e50514f2ca642084f940cd433a1a90810c491350eca64820421224d43b2990a0108485350eca6420842120c3d4b2299081a63210f52ca68420578c443d4b2992081463090f52ca64280518c143d4b299082146303811421281140a4098007e2a7) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x332a33a942433ac1b8ab94209a0928901854bc329a010d8e511350eca6428154941544bb229018d923212f50ca62805628c24bd432988215863058054092111030c0c20a4098068007e0aa) a4Z)
 (a4U 0x32bb2a3c2992b238cc321aa38b210989900544b3a2909847b805512ce8a42071ee00cd3c32a190845651134f0ca84261141414d3c32a1081c505032f50ca84261100c14bd432a1081c403034212111090c0c40a2098068007e0e9) a4Z)
 (a4U 0x3c21332a1bb41ac3928c9b394118b209a900a054c3b2a1908347809530eca86240d1e0154c3b2a1881347803570eca68420b392455bc32921882a848956f0ca48260aa12155bc3292081aa8483421241180c40a8091070007e0e8) (a4N (a4N a4Z
 (a4U 0x338bb2ab13931aba338a99a290a118084d3c32a1810dd1103809405221090c20a8094064058031007e02b) a4Z)
 (a4U 0x3aa09383b22bc12b2a1ba8a330991a010845cbb229180d08621172ec84a6034298445bd3212980d06511811441281120c04a4098048230807e06a) a4Z))
 (a4U 0x23b19a43b3b1a43429a43b129aa43a90890084d43b2299082ab221152eca84620a9481454bb2a1180aa520350f2ca84620a7448543cb2a091829710550f2ca82406a5c40d4bc32192882a290970f2ca48260972415c3cb292081a5c903350ec86a420869844d43b291a0824a609350eca48620789814d43b2921809e2603811441088c20a8058034007e1a8) (a4N (a4N (a4N a4Z
 (a4U 0xc4ea6ce8c8c2e8c4aca868062402a6416ed308a42616d8613dc4b1a80925b4183803481241108c40b008906045202a007e04b) a4Z)
 (a4U 0x398b8322a3b03a9a41329c1baa112b2189085cbc328a1904ca911730ec826a412f2425d43b291a084ac903750ec82a64117a245d43b209a903ea889750eca46820eea20dd4bb2289184c6321572ec82a641308c45d4bb2901a0cc0303821411281140c40a0460858007e129) a4Z)
 (a4U 0x328b832a2a3b1c322bb2a14093b1812108985c533aa09903d6a036f2d0a84620f3a285bcb42a11883c888334ed08a4620f61284d433a1928838e48936ed0a24680f49214d3b429908238c4838095012210c0c1090464038007e0e9) (a4N a4Z
 (a4U 0x6e2cae0e6c88ceaca86ae28c8a40264421570ec68a241579844dc3b22909851060336f0c86a2415794455bc32a1098510503811421241180c40a8092048830407e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRLRR : E19B.Tree :=
  a4N a4TRLRRL (a4U 0x23b2cb9aa2a43b1932a1409b423cc2bb09901084d33c2a118811340934cf0a8426044d014d33c2a108191340374d0ea86420493085d343a91a08120c0974d0ea46280483015d343a91882120c03530eca86420479605d3cb21a90810451174f2ca68420371425d3cb29a0900dc50574f2ca6820437140c53b5a299080d04a136ed486a420311244533ca9a1080ba48914cf2a682402e9214533ca9a0810ba4836cf1486a42040064433dca91a080f01890cf72a462803c061433dca918820f0183811281120b008c064007e2a7) a4TRLRRR

set_option maxRecDepth 100000 in
private def a4TRLR : E19B.Tree :=
  a4N a4TRLRL (a4U 0x8e30af00ac6846e90ad2ca90ac48e72b0ec440622152ed0a684202642454bb429920809908952ed0a642802642154bb4299082099083712eca86420282845c4bb2a11880a0a09712eca84260282815c4bb2a10818a0a0372f0ca86420252445cbc32a118809490972f0ca84260252415cbc32a108189490370ed2a864201f2245c3b4aa118807c88970ed2a842601f2215c3b4aa108187c883730cea86420289884dc33a9a10809e611370cea64820279824dc33a990a009e605370cea6420827980cdbb422990806c4a156ed0a684201092455bb429920804248956ed0a642801092155bb4299082042483821501240c4038007e346) a4TRLRR

set_option maxRecDepth 100000 in
private def a4TRL : E19B.Tree :=
  a4N a4TRLL (a4U 0xc708e4e0d2a87090eca328b0470ecb0a46e8204621314eca864201e4844c53b2a1188079209314eca842601e4814c53b2a10818792034f12ca8642022b405cc3b29a108088c11730eca64820223025cc3b2990a0088c05730eca6420822300dbcc329a10807ea116f30ca648201fa825bcc32990a007ea056f30ca642081fa80dbc4b29a10805a9116f12ca6482016a425bc4b2990a005a9056f12ca6420816a40dbcc32a19080348916f30ca846200d2225bcc32a10980348856f30ca842060d220c53cb22990806e52114f2ca8642013944453cb2a118804e50914f2ca8426013941453cb2a108184e50382148114064038007e346) a4TRLR

set_option maxRecDepth 100000 in
private def a4TRRLLL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x3b2a3c0abb3a32b2a1a328b989210190844d3b219288565209314eca8642158c814c53b2a1900d6320350f2c86a42159c41543cb21a900d67103821441090c10a4098068050832007e0aa) a4Z)
 (a4U 0x318b03a91b2a421c3a293b243b2a029099085c533a990a03eaa05714cea64280fa280dbcb42a09183e28a16f2d0a62480f8220cdc33a291883d24a136ed0824a60e89225cbb4281209ba0483809501221084c1094064038007e0e9) a4Z)
 (a4U 0xeb04c0ac902c8a6eeca8e82cb30e8606246241712cea86420ad6045c4b3a291882b3809712ce8a4260ace015c4b3a29081ab3803734cea86420ac2825cd33aa18902b0a05734cea86204ac280dc533a1a9082668916f2d08a64207fa225bcb42298901fe8856f2d08a62047fa20cdbb422918829248936ed08a4260a49214dbb4229081a924835012410a0c4092061038007e1c8) (a4N (a4N a4Z
 (a4U 0xc6aac24acca8ac2e4e8c68204046682172f4ca648216e0625344daa18095b01838094113010c0c80a2091064052028407e04b) a4Z)
 (a4U 0x70ee0ca6cea048b106ca2b0e26482c442681750eca8624134a485cbc329a100cac903750eca86241172285d43b29a09047e891750eca68042ee220dd43b2a11884b2321570eca428612f8c25d4bb2898124a6303841421281110c08a0464058007e109) a4Z))
 (a4U 0xe0ca80f04ceca8301084c70ca84c48f02642a2614f12ca864206fc4253c4b2a18901bf1054f12ca862046fc40d4c33aa118818f089530cea8426063c2154c33aa108198f08352f0c86a4206ab0454bc32a1188182c0952f0ca8426060b0154bc32a1081982c03530ec8a64205598844d3b291a0813a609134eca462804e98144d3b29188213a6032f14ca864206a0c843cd32992081743090f34ca642805d0c143cd3299082174303821441210a8094058007e247) (a4N (a4N (a4N a4Z
 (a4U 0x8a46ca6ca2eb0c82ae48e86c206c80442174f0ca864215a9425d3c321a89053050574f0c86a2054c140cbd3429a10856a2892f4d08a62414c0a14bd34229881530283809481221110c10b008a06401c007e0ca) a4Z)
 (a4U 0x320b1bbaa133b2a19c20b2a93422981010885d3b42a19083d44a1570cea628411092255c33a8118a3a44832f50ca68420f50c44c5bb289a10442309316eca40628e90c0db3cc2a18903861a14ed12a68240e186453b4c299208374189530eca64280fd06153b4c2a1810b72183809411281140d00a208c060407e169) a4Z)
 (a4U 0x23282298bc3c2a1bb2a2b41943a18b10983108545bb1a290832ea11516ec8a4620bda82545bb2290982f6a05516ec8a4206bda80dcc3b21a908326911712eca84620b8a425c4bb2a10982e2905712eca84206b8a40dcc3b21a908232891730eca8642086a225cc3b2a189021a885730eca8620486a20cdbc32a118832250936f0ca84260c89414dbc32a1081b22503821411241180c4068032007e1e8) (a4N (a4N a4Z
 (a4U 0xcec6ca886d0506ec6c8e486a4242a0210f52c68a241700c443cd3299200dbe308f152c6a40836f8c143d4b229009dd8303809405221141082c10a4098068052007e08b) a4Z)
 (a4U 0xaceca8ec8a4c48aa8e6ce8c62064604221530eca842613d18145d3b2299084e86036ed30a842613d0614bb5d2299084e8183805481241120c20b008c050829007e08a) a4Z)))
 (a4U 0x303a1ac3c21332a1a13c0ac1bb1241318891a8085d43b2a1908179301134eca684205c484454bb292188155209152eca4826055481454bb29208195520312f4ca486204ec4244bd329209813b10512f4ca482064ec40cd43b29a10810f09134f0ca486203dc224d3c32920980f708534f0ca482063dc20dd43b2a1908164c09750eca86240593015d43b2a1881164c03516eca86420538c854c3b292188136309530eca482604d8c154c3b292081936303821440a4098068051007e267) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x38b312b2a33aa0baa31ac219201918090854c3b19228855c289530ec86a2413d0a154c3b21a8814f428374f0c6a8421468615d3c31aa100d1a183821481211140c40b0089062050807e0aa) a4Z)
 (a4U 0x18232a8bb1bb139c3232a194218893a1028854c3b2a1908451821530eca6820513e00cd3c329a09045141134f0ca8602513d00c3dd32a190844c3032051090c0c40a1098068052007e0a9) a4Z)
 (a4U 0x3832a2c31b421381b38bc1a2c21b8b1908a12854c3b2a0918315805530eca82406c5600d4c3b2291882790a1530eca824608242154c3b2a0901a0908314f2c846a20b9942453cb28a1182d450514f2ca28406b5140c3d4b22918830e3212f50ca48620ba8c14bd43292180aea303441209110c20a4098068007e168) (a4N (a4N a4Z
 (a4U 0xc6ec4ae82ca8aec248ec62a040684621530eca864217386154c3b2a1900dce183821441301088c80a089106105202c007e04b) a4Z)
 (a4U 0x232b3bb229a9c31339a08cb41a190a8a10054c3b2289184e50a1530cea824611e420d4c33a9a0903ea491530cea624811c92154c33a980923e8483512ce8a26411d8a8544b3a9a10845e291512cea62841220a2544b3a9810a45a283811409205140c20a4098070007e129) a4Z))
 (a4U 0x3ac21312c0bb0bab2a1ba3294c3b218a011884d433a29908233411172cea864208c50245cb3aa1890231405172cea862048c500c4d33aa1188237209134cea842608dc8144d33aa1081a37203152ce8a64208d422454b3a29890235085152ce8a62048d420dc4b3a2918822e889712ce8a42608ba215c4b3a29081a2e883841120c20b0064058029007e1a8) (a4N (a4N (a4N a4Z
 (a4U 0x29c3bb2b2a328bb29438993092192009853cc31aa0905a7111512ec8a406366440cc53b1a289057b091152ec6a42814dc21544bb229018d11083821409240c40a1098068050432007e0aa) a4Z)
 (a4U 0xa6eeca870ca8b08e4e862acae4242c82064134cf0a46281283014d33c2918824a0c038114093010c0a2098068054007e049) a4Z)
 (a4U 0x8c6ecea8eca86e68cac84e293062c42a24601530eca86420d960254c3b2a1890365805530eca86204d9600cdc3b2a19082d2489370eca86240b49214dc3b2a18812d2483411241180c20a8094070007e0c8) (a4N (a4N a4Z
 (a4U 0xc2e8e8ce6cc8a8c62ea2864640a421805403221141090c10a4098068052030807e00c) a4Z)
 (a4U 0xeca6aea0ce2c4e8eac6e2a4c2468804621374eca8406351980c5bd32a0118d46503821409241180c10a809404a030407e04a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRRLLR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xe4ca6ee0ca8c68ac8e6e86c4862a402241570ec86a2414718155c3b21a88151c60336f0c68a241471414dbc31a288151c503811421241180c40a8092048831007e08a) a4Z)
 (a4U 0xc4aca8b046ea8ec670e48cd08e4680204221370ce8a4621049225d3b422909840048574ed08a420700120d45bb2299084123112f50c8a2461000c14bd43228901c00303530eca86420dd06154c3b2a1900b74183821441281108d00a4089062007e109) a4Z)
 (a4U 0x8ca10ea42ceca8ca8e4730a844d0e26402826156d0ea84620b2b0255b43aa10982cac0556d0ea84206b2b00d4c33a299082ceb01730ec86a420ad284544b3aa1908282a09512cea86240a0a81544b3aa1881282a0370f2ca684208ca445cbc322918820290972f0c8a426080a415cbc3229081a029032f50c86a4208a8c4544bb2a1908214309512eca86240850c1544bb2a18812143038214112811408c062058007e208) (a4N (a4N a4Z
 (a4U 0x2bb39ba3232bb2a32ba0a09928111884d3c329a1085c71038114052410a0c20a8094061058030807e02b) a4Z)
 (a4U 0xc8ae4e2e50cace48ca86f08a246248a0621512eca8264135c81544bb2a09814d7203512eca648211c422544bb2a0990415085512eca8260505420c53cb21a9084e251116f2ca862412f94145bcb2a18814be503811421140c40a2098068030807e109) a4Z))
 (a4U 0x34293c321aac12303b299b928b45214b889a010844d33a299081a70a1134cea8462051c2244d33aa1098147085134cea8420651c20dd4b3a299081a68a1752cea8462051a225d4b3aa1098146885752cea8420651a20d5c33a1a9081a6491570cea486205192255c33a92098146485570cea4820651920cc5b3a1a9081a6291316cea48620518a24c5b3a92098146285316cea48206518a0c5d3b2a19081001a1530eca684204006454c3b2a19080ec189530eca862403b06154c3b2a18810ec183811441300d00a4062007e2a7) (a4N (a4N (a4N a4Z
 (a4U 0x8a270d0c846c82f0eca6ace4e6a424802152f0ca2840753b044d43b281209d4ec09530eca4026964b00c3cd32a0811d4e320f152ca40287538c143d4b289902592303805421211109082a4098068054007e0ca) a4Z)
 (a4U 0xcaaf0c88c6ead06508ce6e6a8c6482240214f12c8a264124c484c53b2a1900c8d103530ec86a42117b0454c3b218a9041ec09530eca80246eeb00c3d4b21a9084583110f52c8642a1080c143d4b29810a3ae303841405209090a2098068054007e109) a4Z)
 (a4U 0x32a4033aa1241b2ba1b43389a4189398090928544bb2a190833ea09512eca86240cfa81544bb2a188133ea036f12c6a8420c9a445bc4b2291882e69096f12c8a4260b9a415bc4b229081ae6903530ce6a8420d4a245cc33aa1188256889730cea8426095a215cc33aa1081a56883350eca86420d69443d44b229188302508f512c8a4260c09413d44b229081b02503841481211120c2064038007e1e8) (a4N (a4N a4Z
 (a4U 0xaecca86e2ea848d0e82646842420ca60f134ca8640372c243cc53229180dcb089803421241104c08a1098068054032007e04b) a4Z)
 (a4U 0x2b232a22b33a92229b39c39281189890084dc3b228118d2e2a1752cea086433b8a45d4b3a81a094fa28972f0c82a0473f86454bc32082994ea18912d4e8624a13e8615cb53a18902cee183881409205120c10a029407004c007e0ea) a4Z)))
 (a4U 0x429a3a9c3a13a4329a1c3b2c9a133b29910800885343ca1a9081a10912cf14a468203fc224b3c52918a00ff0852cf14a462083fc20dc34ba299081a09216ed50a648203fa425bb542990a00fe9056ed50a642083fa40c5d33aa19080f2609174cea862403c98145d33aa18810f260370f4c86a4206494445b53a992080ce50916d4ea642803394145b53a990820ce5032f0d48a6420648a84b5bd291a080ce2892d6f4a46280338a14b5bd2918820ce283841421300c80a101c007e267) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xcac6eca8462ecf0ac6cea6226844a802152f0c8a62415dc4454bc322980953b103152ec86a241460c444d3b1a920857e309134ec6a4281580c1454bb229081d08303805441221088c10a4098068052007e0ca) a4Z)
 (a4U 0x3b2a399332a1b1c3aa398bab090918a290054bc322989046d80552f0c8a62051b600cd43b22989046b405350ec8a62051ad00c3dcb1aa10842a310f156ca86241020c13c55b2a18814083032411090a0c10a8094062058007e0e9) a4Z)
 (a4U 0xe4cca8c0e8b066f042b08ec4d04862628a4021530eca86420d19c05d43b29218833e611750eca46820cb1825d43b291a08304605750eca46802c1180cd3c32992082f650934f0ca84620be1414d3c32a1180af850334d0e86a420b29245d433a91a082a048934d0ea64280a69214d343a9908229a48372f0ca86420c88c854c3b2992082e4309530eca68240b78c154c3b29a0812de303809421241180c40a8091007e208) (a4N (a4N a4Z
 (a4U 0x4e90ace6e8ceca88aec468a20244261314ec6a482175c414c53b1a9200dd7103841421211088c80a2091060854038007e04b) a4Z)
 (a4U 0x33a3b2bb2299a40bbab191cc2a31928892004dc3b2992084a2489530eca862412812154c3b2a18814a0483809411241180c20a8094070007e069) a4Z))
 (a4U 0x904eeca8eca830e64cb2a82448f0c6c242601530cea86420a3e0254c33aa189028f805530cea86204a3e00d44bb2a118828d209512eca84260a3481544bb2a1081a8d20314f2c68a4208c944453cb22918821a50914f2c8a426086941453cb229081a1a503512ec8a6420998c4544bb22918821c309512ec8a4260870c1544bb229081a1c303441121090c20a4098068007e1c8) (a4N (a4N (a4N a4Z
 (a4U 0xaca870eacb0ce6ea642430ce624c84208134ed086a421641244d433a98920556485530ce8a402755120d44b3a98a10594289314cea64281630a1544b3a28109d8a2838054092111210c0c40a2098070007e0ca) a4Z)
 (a4U 0x104eaed0e06ca8e8cb0c82d08e64826a42641370ec6a4821341824dc3b2a19084b2605370eca864032c980dd3cb2289904c250574f2c8a260530940dd43b1a128842a489570eca84620e092155c3b2a1180b82483821411241180c40a8090832007e109) a4Z)
 (a4U 0x2a3b832a341bac231921bb43a191810908a85c533a992083bca09714cea64820ee280dbcb42a09903b68a16f2d0a62840ea220cd3b42a118838e4a1370cea64280e89214d3b4290a01b7c483841501221088c1090464038007e0e9) (a4N a4Z
 (a4U 0x33ac1bb2a243ab313aa13b0a11a90818854c3b2298905554034f30ca84621490c243cd32a180951e3038092051410a0c40a2098068051007e06a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRRLL : E19B.Tree :=
  a4N a4TRRLLL (a4U 0xae28c10c8ae706ec4a88f22c4ab30ceca864406221730cea864202d2a0545b4a29908066a21516d2a684200f284545b4a9920803ca09516d2a642800f281545b4a9908203ca034d2f6a864200e224534bdaa11880388894d2f6a842600e221534bdaa1081838883370eca864202d1c0455cb2299080666211572ca684200f184455cb29920803c6091572ca642800f181455cb29908203c602d536ea864200e144354dbaa1188038508d536ea842600e141354dbaa1081838502f3750a684200d8c43cdd4299208036308f3750a642800d8c13cdd42990820363032f714a684200d8a44bdc52992080362892f714a642800d8a14bdc5299082036283901481240c401a007e386) a4TRRLLR

set_option maxRecDepth 100000 in
private def a4TRRLRL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xecae8cca86704af0ce8e68c4684242a021530eca864215d500d3cc32a11885623094f30ca84261578c143cd32a1881506303805221141088c20a4098068051007e08a) a4Z)
 (a4U 0x3c2382142b32a1a2b3c33aaa31418090909854c3b1a290840ec11370ec8a6421033014dc3b229900c0cc03714ec684a2102a824bdc3229188408a052f70c8a460302280dbc4b1a29084049112f16c8a6420e62414bc5b229900b989038214812111408c062050838007e129) a4Z)
 (a4U 0x823b3b418c3121ab3a443ab11b8c2a991200854c3b2a19082d3301530eca82460b448154c3b2a0901ad120334f0ca28460b44414d3c328a101ad1103530eca64820b23025d43b2a19082bcc05750eca86402af300bc54b2a11881ee3210f34ca486207b8c443d4b29920826c3090f52ca642807b0c143d4b2990821ec303811421088a4098068054007e1a8) (a4N (a4N a4Z
 (a4U 0x329322b9232b921ba9219a108829b0844bd32a18905c3111809421205082c10a8094064058032007e02b) a4Z)
 (a4U 0xcacf0d0a4e06ec2f0a85042eac86422a681512cea864211ec2854c3b2a08193ed083530ec86a2412c14454bc3218a904bc50934f0ca640292b140d3cc32298904de3212f50c86a241348c453cc329900a4cc303811441209104c20a4098068007e109) a4Z))
 (a4U 0xe0ca88a50c6aec830e864b30a852470e264202c12f14ca6482071c424bc532990a01c71052f14ca6420871c40d3c34a9a1081890894f0d2a682406242153c34a9a081189083712eca6842065224533cc29a1080e88894cf30a682403a221533cc29a0810e888312f4ca864205814844bd321a9081ae51112f4ca468205294244bd32918a014a50512f4ca4620852940cd33c22990819c4a134cf0a68420469244d33c291a080fa48934cf0a462803e9214d33c2918820fa483821441210e0094038007e287) (a4N (a4N (a4N a4Z
 (a4U 0xca8ceae6cc6e42ca62f0e8c66402284a81841421301090c08a2098068054007e00a) a4Z)
 (a4U 0x8ca8ac6eac8e6c6ea90a4d06e8402464202170f4ca68421112445bc5329920841290970f2c8a6420e9a415c3cb229900ba690334f0ca84621019223dcb422891839a484f72d08a2406e6920cc53b1aa108484290f36d0a84261120a13cdb42a1081c48283881411209140c20a407001a007e149) a4Z)
 (a4U 0xaece0ca862ed00cf064b0c8630e486684242a16ed308a4620cf2425bb4c22909833c9056ed308a4206cf240db3c4aa118833a8896cf12a84260cea215b3c4aa1081b3a8836d12ea86420ad0c45b44ba299082b23096d12e8a6240ac8c15b44ba298812b23034f2d0a86420d48a45b43caa19082a62896d0f2a86240a98a15b43caa18812a62838116011410a0c20a4058007e1c8) (a4N (a4N a4Z
 (a4U 0x333ab2a3390c43a9b9b1089a1291a00843d4b211a885cc308f134c4862a1730c154c3b2a18815c4303809405221141090c10a4098068052007e06b) a4Z)
 (a4U 0xeca8e2caceace8ca868ce2a6248406421314ec802a4747c8244bd3208129d1f1058114210c0c40a0498068050830207e04a) a4Z)))
 (a4U 0x2b24230abaa1cc3b34b98a3c21ac13b198910083c4d3291a0818f108f134ca4628063c413c4d329188218f10312ed4a486206242244bb529209818908512ed4a4820662420b4d3c29a10812e610d530ea648203e182354c3a990a00f8604d530ea642083e180b4bc521a90816a490d2f14a648203992234bc52990a00e6484d2f14a6420839920b3cd42a19080e4320cf350a68420360c433cd4291a080be308cf350a462802f8c133cd42918820be303811421240d00a801c007e267) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x3b2bb0b2a19b2b9433a3909b189212280854c3b2a189058b4034f30ca846215b8c243cd32298095323038092051210c0c40a2098068051007e06a) a4Z)
 (a4U 0x8acc8aeca8686caea704c906ce460424022136f0ca62841041424dbc32811a0ba4503714ce8a4261108a85c533a0a918392291714ce824a61000a253db429881237e2834ed3086a240fc06453b4c29920836c18952f0ca64281120615bcb42a180936a183809481241120c10b008c060407e149) a4Z)
 (a4U 0x422bbb2a1a9338c132c3a133b290a11880a184bc532a09902f51052f14ca82604bd440cc53b2a19082c70a1134eca86240a7c2144d3b2a188129f083712eca68420cb2845c4bb298920304a05712eca62408c1280bd4c3291a08324508f530ca46820ba1413d4c3291a00ae8503841411208c8092064038007e168) (a4N (a4N a4Z
 (a4U 0xca6e6eaa8e630ce4e624c2846a4c8021314ec6a4281718c1544bb1a900a5c43038054032091210c0c20a4098068051007e04b) a4Z)
 (a4U 0x43b32a31943b3aa1bac219421929a00810885cc33a9a108444489730cea68241111215cc33a9a081444483512ec6a8421110c2544bb1aa090444305512ec6a8205110c0d4c3b2a1908422189530eca862410886154c3b2a1881422183811441281120d00a208c061007e129) a4Z))
 (a4U 0xe82a48a64eac68ca8e6506ecaf0a82c0602421350ec8a46209cd024d43b229098273405350ec8a42069cd00dd4c321a90822c9117530ca8642085a425d4c32a18902169057530ca8620485a40c3db4a291882622890f6d28a4260988a143db4a29081a62282f14d2a68420978643cdc522918820e188f37148a4260838613cdc5229081a0e1838413010a0c80a2061054007e1c8) (a4N (a4N (a4N a4Z
 (a4U 0xca62ee4c0ea68eca706a4e28642ac428134f0c8a6421504214d3c3229900d41083530eca86241698c154c3b2a18815a6303841411221108c20a8091064058007e08a) a4Z)
 (a4U 0x3832a29383398c1a322b9c0b9a1190a0b290544bb28a1184b1211512eca280652b480d44bb28a1183df091512ec8264a114421544bb2820993a908334f0ca246812b94145bcb2a1018caa503841421108c10a0498068034007e0e9) a4Z)
 (a4U 0x289b3bb20bb1aa1233aa9bb32a190201908854c3b2992083758094ed30a64280dde0154c3b2a1890373803152f6a48260dc1243db4529920836e482d356ea84260dc0c84b5d4291a0836e303441281110d00a408a060818407e0e9) (a4N (a4N a4Z
 (a4U 0x8a48c6eecaca84aec6ca4622608421803441205121090c20a4098068051030807e00c) a4Z)
 (a4U 0x2b0b22b2a28b9323b29bc31901a1118808454b39aa108504291152cea64821408a24c5bb228918542285536cea802473f0a0dc3d31a290850019112d4e682a41508624dbc32a11884fa183881409241120c10a209047004c007e0ea) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRRLRR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x8e6e2ce0ca8a902aec4e4c8a04c2648261572ec6a84215e98445cbb299208562609570eca8640348980c5bd322918857c503881405241108c40a209104a038007e08a) a4Z)
 (a4U 0x2831c1b8b3ab13c32a32a1b289389221018854c3b29a10843d811530eca862410e60154c3b2a188143980334f0ca86241105014d3c32a18814414030f56c8a62410c8c143d5b2298814323032211090c0c20a4098068051007e0e9) a4Z)
 (a4U 0xa6ec40ec870cae2f0ca8ca870a482c82042641730eca84620b8e085cc3b290a182e1805730eca42806b8600dd3c32921882ecc1174f0ca24860bab015d3c3289201aeac0374f0c8a64207fa285cc3b21a90823489172f0ca86420782215cbc32a19009e08833174ca68420b70c14c5d329a100adc303441211180a4090868052007e188) (a4N (a4N a4Z
 (a4U 0xe70e4868ee8aca86ae462c248a60c42114f2c86a40372c443c54b299200dc71098414052030a0c10a0898068054032007e04b) a4Z)
 (a4U 0xcac50c50e20eca70ea84ad042e8642a2681530cea84620fbc2154c33aa1180bef083350eca846213514254c3b2a10984ca505530eca8420732940cc53b2291884d4309512ec8a4261328c1544bb229081cca303809441221110c20a4098068007e109) a4Z))
 (a4U 0xb024eeca8610c6e2af084acaed08ca8640864221730eca86420741a045d3b2a19081a2621174eca864204c98445d3b2a1188132609174eca842604c98145d3b2a1081932603152f6a8642047924454bdaa118811e489152f6a8426047921454bdaa108191e482d34f6a86420478a434d3daa118811e288d34f6a84260478a134d3daa108191e283881441300d00a401a007e1c7) (a4N (a4N (a4N a4Z
 (a4U 0xb3823b2a133a9bb2a34293892a19880905c53b2a09185a0905752ec8a064367a40dd4bb1a8a1057e889714ec6a2481492215cd3b228190d08883811441205180c20a4068050832007e0aa) a4Z)
 (a4U 0x2bb0b4142a3339aa4c21ba30baa119808904d43b21a908499409350ec86a241265014d43b21a88149940352f0ca68420f9c4254bc329a0903e710552f0ca68204f9c40dc4bb29a10840e309712eca68241038c15c4bb29a08140e3038112410a0c40a8092061058007e129) a4Z)
 (a4U 0x3832a293a8bb1a2c11b1923acc3989190a0b0054bc32a1908363281512eca84620d8482544bb2a1098361205512eca84206d8480d4c33a2918827b089530ce8a42609ec2154c33a29081a7b08374f0c68a420d59244dc3b2291882a0489370ec8a4260a81214dc3b229081aa0483530cea864208c8a45c4b3a29188230289712ce8a42608c0a15c4b3a29081a30283811421140c40a2098070007e1e8) (a4N (a4N a4Z
 (a4U 0xa46e8ce4aca8ac6ca80c2826406421881441209110c04a109207004a02c018207e00c) a4Z)
 (a4U 0x23320a13b3c32a32a1a138b1892a9018854c3b21a88153f4112f50ca64803440c243d4b29180a52a303809241105082c40a1098068052007e06a) a4Z)))
 (a4U 0xa4ed0eca862eca8d0a864e6850d28704a062420152f0ca864206c44454bc32a11881b110952f0ca842606c44154bc32a10819b1103730ec8a64206c2845cc3b2291881b0a09730ec8a42606c2815cc3b2290819b0a03370eca86420681244dc3b2a11881a0489370eca84260681214dc3b2a10819a0483370eca86420320a44dc3b2a11880c8289370eca84260320a14dc3b2a10818c828356f0c8a64203206455bc32291880c818956f0c8a42603206155bc32290818c8183881421240c4092070007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x32ab89bb23a43132a1a3093a09191828854c3b2a18815934030f34ca684215e0c443cd32a0901d503038112051090a0c20a4098068054007e06a) a4Z)
 (a4U 0xecaca868f0c4d086f0a6e2642ec6248240a1530eca864031e600cd3c329a10846c51134f0ca62408f8140cbd432299084743212f50ca64821150c24bd4329908244e3034092111050c0c20a4098068007e0c9) a4Z)
 (a4U 0xc8aeec48eca86842ed250cb0e8a244622a601530eca82460d0e0154c3b2a0901b43803530ec8a4620d242854c3b2a1098289085530eca84206a2420cd3c329218832051114f2ca42680b6141453cb2909822d85032f50c8a6420c78c843d4b211a883243092f50ca46820b80c14bd43291a00ae0303409211140c20a4098068007e188) (a4N (a4N a4Z
 (a4U 0x343b32a2b9b1431bbb192a9a1090a008544bb229180dd43094f30c8642a16f8c14c53b1a90825bc303805403221141088c20a4098068051007e06b) a4Z)
 (a4U 0x2caea2eca684ac8eae8cca86840606422152ed0a84621409224c33d228190cfe4836f30ca86421408c45b453a29810cfe303821441281108d00a4089062018407e08a) a4Z))
 (a4U 0x3b4382a41332a1b2411b90b3a43a090929988055b3c2129882a0c1172ed0a62480a63015cbb4298902298c03350eca46820aa2a05cc33a1a9082a6a11730cea4826093a815cc33a92081a4ea0370ed2a46820a8a22543b4a9a09024888550ed2a6820492220d3cb42a19082142a14f2d0a48260768a153cb42920819da28382144130109094060858007e1a8) (a4N (a4N (a4N a4Z
 (a4U 0x2b3b38a3b32a339a2aba1a0191811088344dd2a18905ae183811481241120c20b008c061050428807e02b) a4Z)
 (a4U 0x3b29abb43b229429b2c0bc1ab10918a0a010453cb2a118849d0a1530eca8042723420cbc5329a1084d691150f2ca802472ea40bcd43298a104d2608f350ca6248132981454bb2a1081cac603809441211104c20a8058034007e0e9) a4Z)
 (a4U 0x38431bb2a9a3313a8c29b929b0b8a111a00854c3b280921bd7403530eca42680f344154c3b2980a13c91034f30c8a4260e08c853dc32992083d0309714ec8462a0f18c15c53b28901a380303821211088c04a4098068054007e0e9) (a4N a4Z
 (a4U 0x8c66caac86e6e8ace4c870e4420a02842152ed686a2415092445b3caa091855a48516cf48a04273e920c3cdb218a905423094d72ea84261568c14b5d3a29009cfa303805409281140d00a108c06201a007e0ca) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRRLR : E19B.Tree :=
  a4N a4TRRLRL (a4U 0x3881b2c2b0c3ca411a341bac2bb123a8b211180854c3b299208115409530eca642804550154c3b29908211540352d0ea6842047cc0544bb299208117209512eca6428045c81544bb29908211720350f2ca6482047442543cb2990a011d10550f2ca6420847440dcb43a1a90810cc1172f0ca68420423025cbc329a090108c0572f0ca6820442300cbd5b2a19080c63212d56ea68420348c44b45ba91a080b83092d16ea462802e0c14b45ba918820b8303821090a4098068054007e267) a4TRRLRR

set_option maxRecDepth 100000 in
private def a4TRRL : E19B.Tree :=
  a4N a4TRRLL (a4U 0x29c3b4483b219123b298b29a39ca941cc3b289208053c4b29a10809d8114f12ca648202760253c4b2990a009d8054f12ca6420827600c54bb2a1908096c81730eca68420203045cc3b299208080c09730eca64280203015cc3b299082080c03152eca8642022aa05c4bb2a1908072a216f30ca6842011a845bcc3299208046a096f30ca6428011a815bcc3299082046a03730ce8a6420172285c4bb29a10802e891712eca648200ba225c4bb2990a002e885712eca642080ba20cdb43a9a10803849136d0ea648200e1224db43a990a003848536d0ea642080e120b4d3c2299080682a0d16f2a68420188a4345bca99208062288d16f2a64280188a1345bca9908206228342124118094070007e3a6) a4TRRLR

set_option maxRecDepth 100000 in
private def a4TRRRLL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x6ae8cae0ca9046ce702ce684048c6242a1370ec6a48215c98255c3b2a190856c60356f0c6a84215994455bc32a1908526503881405241108c40a109204a038007e08a) a4Z)
 (a4U 0x32a9b2bc3132c0b9bc11a41b28a1890902054c33aa18903ef221530eca82460fb480cd3c321a8903bc51134f0c862a40fa9424d3c329900a3ba503512ec8a6240f38c8544bb21a9083b6311512ec864a20f88c2544bb29900a3b4303811441105088c20a4098068007e129) a4Z)
 (a4U 0xeca80f0a6ca4f06b0c4eaf0270c8a22684420172ed08a4620b23025cbb42290982c8c0572ed08a4206b2300cd3c32a19082cea81530ce8a64209c28254c33a29890270a05530ce8a62049c280dc3b4aa118826e88970ed2a842609ba215c3b4aa1081a6e883314ce8a64208a8a4544b3aa19081f0289512cea862407c0a1544b3aa18811f02838114413010a094062058007e1c8) (a4N (a4N a4Z
 (a4U 0xcaaec4ac4e86e4ae4ac6486262802c0f152ca864216fc443d44b2291885bf109803421241084c08a1098068054032007e04b) a4Z)
 (a4U 0xca0c8e6eca810a2cec84d08e4224864a6210f52c8a462122c2143d4b229180c8b083530eca842613830154c3b2a1081ce0c030f34ca68421350c43c54b1a92084d43090f52c8a24612c0c143d4b228901cb0303811409221140a4098068052007e109) a4Z))
 (a4U 0x29c3c831c29a32bc13caa34b09a1c2bb0a108900543cb29a1081a711152f0ca486205f44254bc329209817d10552f0ca482065f440dc53b2299081a4a21714eca4682056a825c53b2918a015aa05714eca4620856a80c5d3b2a118818a609174eca842606298145d3b2a108198a602f134c8a6420548c85bcd329a10814e3110f74ca864204d8c243dd32a18901363050f74ca862044d8c0cc533aa19080d02a1714cea68420640a45c533a921880cc289714cea48260330a15c533a920818cc283881421240c1094058007e2a7) (a4N (a4N (a4N a4Z
 (a4U 0x2a2c33bb229428911a8933a291a38898304bc5321a80958a9112f14ca640295d240bcd4321a810d86610f350ca648034f1823cd43299020d3e605809441203105090c20a8058034007e0aa) a4Z)
 (a4U 0x433b2a3a2b1b2a3949420b3a0a89a910980544b3a29098483805512ce8a420720e00cd3c321928846e50934f0ca82461081414d3c32a0901c205032f50c86a421068c44bd4321928843c3092f50ca82460ed8c14bd432a0901bb6303411241121088c40a2098068007e129) a4Z)
 (a4U 0x32b9bc328a29b22b139c3b2c3a98a2109900854c3b2a189034f105530eca86204d3c40d4c3b2a18902d1085530eca86204b4420cdc3b29a108340c11370eca62480c2b014dc3b29890230ac032f50ca86420c38c843d4b291a0831e3092f50ca46820b68c14bd43291a00ada303809421210a4098068054007e168) (a4N (a4N a4Z
 (a4U 0xce68ce690e6ac4aea6e84a84624c220150f2c6a8421758c254c3b2a18815c6303809421205141090c10a8092064058007e04b) a4Z)
 (a4U 0x8ecca6e0ca90c8aca4eae48c0642428261572eca684214518445bcb2a1890514521881405241110c08a2094048238007e04a) a4Z)))
 (a4U 0xcb02f0e4c8e0ca86050c6b086e4f0624c6482a2114f2ca4682050c42453cb2918a014310514f2ca4620850c40d5c3b299208182c09570eca6428060b0155c3b299082182c03570eca864205718855c3b2a1908144609570eca862405118155c3b2a1881144603570eca864203612855c3b2a11880be489570eca842602f92155c3b2a10818be4836f50c8a6420540c85d4bb299208134309752eca642804d0c15d4bb299082134303821441280a4098051007e247) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x8ec62ca06d0c6e90a8e8e2aca246804421370eca842075f1884dd3b211882d6c60356f0ca480275f14445bd321900ad6c503803405211180c08a809204c034007e08a) a4Z)
 (a4U 0x86eea0870cca870ec8ce844ec8a402a24261350ec8a24610d3084d3c3210a9840cc0972f0ca08264e8300cc53b210a98408a09314ec8426a10ca815bcc32980a139ca0330f4c8a246114a484bc5329882144c9038114812211088c064050438007e109) a4Z)
 (a4U 0x32a2c1bb123b2b2ba1a41b0bcbac188189090054bc3299208318909530eca82640c5a4154c3b2a0981316903152ec86a420a1924454b3a91a08258489152eca8264079921454bb2a09811e6483314eca864208f8a844d3b2921882b6291134eca26480888a144d3b289902222283512eca846209886854c3b2992081f2189512eca6482076061544bb2992009d8183881441209110c20a4070007e1e8) (a4N (a4N a4Z
 (a4U 0x3393b29bb0b3a3a9b3a908aa1a1910804bc532a18095d1103809421205090c80a4092061054038007e02b) a4Z)
 (a4U 0x3243b2b22c1ab4189b38944c2ba192288900543cb21a89047a91150f2c826a41392425434ba8981247890314ed28a64211e928453b4a189284e448514cf2a624091e120d433ca2989049c1a114d2e86a4212706443b54a8091a49e183821411241105088c40a8070007e129) a4Z))
 (a4U 0x42318b832a1a1bb2c32a32a13b940b012908985cc3b211a88257809712cea6824094e015c4b3a9a081253803516cea6248097281545b3a9890225ca036f2d0a84620872285c533a19288242889714cea6482077a215c533a992009de88336ed0a846208992855bb421298822e491370cea62840841214dc33a98a012104835012210c0c4091060838007e1a8) (a4N (a4N (a4N a4Z
 (a4U 0xed042c4ececa690ca44ac2708642a06281350ec8a60435542854bc321a88158109150f2c864a21660c2453cb21900ad9e303809403205140c40a8091062058007e08a) a4Z)
 (a4U 0xcac902f08a670c48f0a8ceac626428a40214f12c8a46212744153c4b229180c9d103530eca648210fb0254c3b2a09183eac05530eca82406fab00c3d4b29a10846e3110f52ca824611a8c143d4b2a0901c6a3038214112090c0a4098068052007e109) a4Z)
 (a4U 0xec4c0a8f0e82c50c6b0e84a6d2a6e86a824201712eca84620ce2425c4bb2a1098338905712eca84206ce240dc4b3aa1188334889712cea84260cd2215c4b3aa1081b34883570ce6a8420cb92455c33a2918832c489570ce8a4260cb12155c33a29081b2c483516cea68420cb8a4545b3aa118832c289516cea84260cb0a1545b3aa1081b2c283811441221180c20a4070007e1c8) (a4N (a4N a4Z
 (a4U 0x2ce4ea6ecaca86e24c8c46a2608421809421241105090c40a2098068050831007e00c) a4Z)
 (a4U 0xd08eca8ae4ce286b06eeac422a46648021350eca8624153d00d3c4b2a190854c3114f12ca62841460c243cd32a0109d12303809205121090c20a4098068054007e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRRRLR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0xae2c6ee0ca90c4aae2cea8c40684428261570eca684215318155c3b29a100d4c60356f2ca684215e14155bcb29a100d78503881411221140c08a409104a038007e08a) a4Z)
 (a4U 0x32a3389aaba0b1ac13baa1a43b101891200853c4b22990842e9094f12c8a62410ba4153c4b22988142e903350ec8a6420ef9224d43b2298903be485350ec8a6204ef920cc53b2a19083f2289314eca86240fc8a14c53b2a18813f2283881411241120c40a2070019007e129) a4Z)
 (a4U 0x1042ca70ea2a84ececa86f0c48ca86486004221134cea846207ec2244d33aa10981fb085134cea842067ec20dd4bb2a11881fa909752eca842607ea415d4bb2a10819fa903570eca846207e94255c3b2a10981fa505570eca842067e940cc5b3aa11881fa289316cea842607e8a14c5b3aa10819fa283821441300c80a4062019007e188) (a4N (a4N a4Z
 (a4U 0x2ece8ca6ecaec64e462c486a02a4280f512ca64821734424c3d329a1085c91038054112410a0c80a2091060854038007e04b) a4Z)
 (a4U 0xca80ae6c8e4650c290e4b04682e460228ac1750eca8624132a415d43b2a18814ca903750eca86421262245d43b2a1890418885750eca8620506220dd43b2291884e2309750eca84261338c15d43b2a1081cce303841421281110c08a2064058007e109) a4Z))
 (a4U 0xe0ca690ecaed084ca46ed2b0642526b084286201530eca8642073c6054c3b2a11881c1109530eca842607044154c3b2a10819c1103350cea48620704224d433a920981c1085350cea4820670420d4bc32a19081b492152f0ca8642059a4254bc32a189016690552f0ca8620459a40cd3b429a1081b449134ed0a68420599224d3b429a09016648534ed0a6820459920cd343a2990812e1a152cf086a4204b86454b43a9920813018952d0ea642804c06154b43a99082130183811421240c40a8070007e287) (a4N (a4N (a4N a4Z
 (a4U 0x2aeeac46ee8ca70a6d0c68ea6c48824021350ec8a624154c284d3c321a881587091314ec86a421668c4544bb299208596309841409205102c10a2098068054007e08a) a4Z)
 (a4U 0x4f0ca8864ceeca86b0c8650e64c6a020422172ed0a68421049245d433a289903a6485750ce8a2604e9920d3cc31aa108412311314eca82640e98c14c53b2a09813a63034ed308a642108864544bb219288484189512eca82460fd861544bb2a0901bf6183811441281120d00a208c060807e149) a4Z)
 (a4U 0x40a9ba2b302c1ba42a3c2bb14ba311811a090854bc31a290835a91152f0c8a6420c4a4254bc322989031290552f0c8a6204c4a40c54bb2a1908340609152eca86240d0181454bb2a1881340602f712ca86420c39423dc4b2a189030e504f712ca86204c3940c5cbb22990823c489172ec8a62408f12145cbb22988123c483881411221140c20a4038007e1a8) (a4N (a4N a4Z
 (a4U 0x864ac8c8a86c84aca802ac42606421881405211140c10a089207004c02a018207e00c) a4Z)
 (a4U 0x8e8caeca890eacc4e6eca8464a2420621350ec8a60434ed00cbc531a28905183110f34ca64821490c24bc532a1881508303841205121088c10a2098068054007e08a) a4Z)))
 (a4U 0x8a4f0708cf002eca92ca84a506d0c864a06242e134f0c8a6420694444d3c32291881a510934f0c8a4260694414d3c32290819a5103750eca86420692845d43b2a11881a4a09750eca84260692815d43b2a10819a4a03370eca864205c1844dc3b2a1188170609370eca842605c1814dc3b2a108197060356f0c8a64205c14455bc322918817050956f0c8a42605c14155bc3229081970503370eca86420671244dc3b2a118819c489370eca84260671214dc3b2a108199c483881421240c4092038007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0xecaec2ca86ca64f0e6862ce4624848a021350eca8602563d00d3cc31a29085783110f34ca648215b8c24bc53229081d6c3038092051210c0c10a2098068054007e08a) a4Z)
 (a4U 0xe0ca868caae2cad0e6ec84eca42426420861530eca842611d60154c3b2a1081c7580334f0ca824611d5014d3c32a0901c754030f74ca864211a0c143dd32a1900c683032091110a0c20a4098068054007e0c9) a4Z)
 (a4U 0x3821332a1abb4232412bc23893943089a9081854c33aa190833d809530cea86240cf60154c33aa188133d803512eca84620d2482544bb2a1098349205512eca84206d2480c53cb2291882b050914f2c8a4260ac141453cb229081ab0503512ec6a8420c70c4544bb2a1188246309512eca84260918c1544bb2a1081a463034111210c0c20a4098068007e1a8) (a4N (a4N a4Z
 (a4U 0x3a338ab9b211b2a1b89b1190aa3128804c53b29a1085d51118414052030a0c80a1092064050838007e02b) a4Z)
 (a4U 0x28cac2e6ca8ce64aca86e684640a08422152f0ca826053b940cbd341a28904f62914f6d0682a413d0a24b43d2a00994f02838214113010c0c80a4090862018407e08a) a4Z))
 (a4U 0x126caf0ca48ea68c0c4eaae4c6ca86424806220f14d28a642089c2843d34a9a1081d70850f4d2a6840275c20dd434a299082268a174ed2a6842075a215d3b4a9a1009d688356ed286a4208992455c34aa19081d6485570d2a8640275920c3db4a1a908226290f16d2a86420758a13c5b4aa19009d6283811441300d00a4062018807e188) (a4N (a4N (a4N a4Z
 (a4U 0xe4c86ce8aac8e8c4aca86a062402264170d528a40636c0613b44d228109db0183821481205108c02b008906205402c007e04b) a4Z)
 (a4U 0xe08cac2f0c840eca8ae6cd04ae2624a4862152f0c8a4621355024d3c32291884cb40534f0c8a460332d00d4c3b2a11883e7089530eca82640ecc2154c3b2a09813b30832f50ca824612d8c14bd432a0901cb6303821211140c40a0898068052007e109) a4Z)
 (a4U 0x32a3bb2942a18ab3a43b2b929b11889a01054c3b2a1009bc980334f0ca80426f2500c3dd32a19083c63210f74ca26480f10c143dd3299082388303209111084c20a4098068054007e0a9) (a4N a4Z
 (a4U 0xcc6ab04ec70ecb082cece2648624a2408152f0c864a215494254c3b219028d3850552f0c86402b4e940d3cc3229180d4e3212f50c864a03550c24bd43218128d3c305805441203111088c20a4098068007e0ca) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRRRL : E19B.Tree :=
  a4N a4TRRRLL (a4U 0x28c3b5491bb89b2c2032a141243b289cc3b2a118085cc3b2a19080b6681174eca864202c98845d3b29a1080b2611174eca648202c98245d3b2990a00b2605174eca642082c980bdc352a190808a4a0f70d4a68420229243dc3529920808a488f70d4a64280229213dc3529908208a483316d4a86420228a84c5b529a10808a291316d4a64820228a24c5b52990a008a285316d4a64208228a0d4c3b2a19080b41a1530eca684202d06454c3b2992080b4189530eca642802d06154c3b2990820b4183881441300d00a4007e2a6) a4TRRRLR

set_option maxRecDepth 100000 in
private def a4TRRRRL : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x142bb22b93b1a423b2b3aa121a890980854bc322989054110552f0c8a620550440cd43b2a1908570309350ec6a8241578c14d43b1aa08155e303811441221088c20a4098068051007e0aa) a4Z)
 (a4U 0xeca8e8c2ca8684c2ed0eaea84c6424a6021530eca6842106e0454c3b2a1908415805530eca8640305600cd3c322990842140534f0c8a640308500c3d4b2a11884043090f36ca86240fe8c143cdb2a18813fa303221141088c20a4098068051007e109) a4Z)
 (a4U 0xea90cad02e70ecb286510ec826eca464284201314eca68420b44814c53b29a100ad120312f4ca86420b444144bd32a1900ad1103512ec8a64208f2885c4bb291a08270a09730cea642807e2815cc33a990821f8a0314f2c86a4208f14445bcb29920827050936d0ea462807e1414db43a918821f8503811421088c8094064038007e188) (a4N (a4N a4Z
 (a4U 0x328a9bb22a33a10a339921909030a984d43b29a0815c1103821411209084c40a8091062058034007e02b) a4Z)
 (a4U 0x3a0b342bb2a1ac0b13b424239099292180854c3b29a108497809530eca6824125e0154c3b29a08149780334f0c6a842125d024d3c31aa09049740534f0c6a820525d00c3d4b2a19084863090f52ca86241218c143d4b2a1881486303221141090c10a4098068052007e129) a4Z))
 (a4U 0xca900ac86ea86f0ed2a82690ecb08522c40622414f12ca8642070aa05bcc329a1081b4a116f30ca6482059a825bcc32990a0166a056f30ca6420859a80d3cc32a19081c89816f12ca486206ea425bc4b2920981ba9056f12ca482066ea40d4b3c21a9081948916d30ea6482037a225b4c3a990a00de8856d30ea6420837a20d3cb42a19081982a14f2d0a68420430a453cb42a19080f42894f2d0a862403d0a153cb42a18810f42834cf30a8642049068533cc2a19081201894cf30a8624048061533cc2a1881120183821481241110c4070007e2c7) (a4N (a4N (a4N a4Z
 (a4U 0x32b389b3a29423ac3b239320a1892810984c3d329a1085829112f14c8624a155a414bc53229081d52902f530ca62841641823cd43229081d8e6038414052111090a0c80a2054038007e0aa) a4Z)
 (a4U 0x329439b33aa39aa442311b21b921908a80844d3b228990493105134ec8a260524c40d4c3b1aa108490c11530ec8a42611930154c3b229081c64c030f52c86a421158c443d4b22918841a3090f52ca84260eb0c143d4b2a1081bac303809421241090a2098068054007e129) a4Z)
 (a4U 0xe0ca8a50ec68ecb30a850e846a846e642022c1134ec8a6420a748244d3b22989029d205134ec8a6204a7480cc3d32a190829d10930f4ca86240a74414c3d32a188129d10372d0ea68420d4a4454b43a2990825690952d0e8a624095a4154b43a29881256903370ce6a8420d49844d433aa1908256609350cea86240959814d433aa1881256603821441090c80a4052038007e1c8) (a4N (a4N a4Z
 (a4U 0x23b3b2322b99338c3b09190a998a812043d4b29a0905c1083809405211120c40a2098068051034007e02b) a4Z)
 (a4U 0x32938a3323bb2a239ab892b18a29019084c53b21a810d3321130f4c86a24148c444c3d3219028d271058034090c0c10a0498068054032007e06a) a4Z)))
 (a4U 0xb06e92830a9026ce46ca28b30ec8eca2244e6016ed12a86420656045bb44aa11881958096ed12a84260656015bb44aa1081995803530ec8a64205b50454c3b22918816d409530ec8a42605b50154c3b22908196d403512ec8a64205ac84544bb22918816b209512ec8a42605ac81544bb22908196b20370d2ea86420411445c34baa118810450970d2ea84260411415c34baa10819045036d12ea86420640c45b44baa11881903096d12ea84260640c15b44baa10819903031410a0c40a2098068007e287) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x32ba1b2a21ab8941b3b909b099213280854c3b229908587103314eca64281588c1454bb2a18095223038054412090a0c20a4098068051007e06a) a4Z)
 (a4U 0x23b203b1b2c11a42bc2bb21bb22a989108085cc3b209a90464c09730eca0682518b00dcc3b20a990420911730ec826a4112a425cc3b292180bae9034f30c8a6420fe8c84c5bb21a90838a3112f50ca264810c8c14c5bb28918237a303821411209180a4088468054007e129) a4Z)
 (a4U 0xe0ca90a6cc502e0c8e706e8af086c2642824a1530eca86420cd60254c3b2a1890335805530eca86204cd600d4c3b2a118820b089530eca8426082c2154c3b2a1081a0b08334f0c8a6420bb1424d3c32298902ec50534f0c8a6204bb140cbd432a19082ec3092f50ca86240bb0c14bd432a18812ec303441221110c20a4098068007e188) (a4N (a4N a4Z
 (a4U 0xc2ea4cca8c8a8ace2eac480462066421530eca864216e06154c3b2a1900db8183809481221110c10b008a06085402c007e04b) a4Z)
 (a4U 0x32ba8a40b980ba342b13b3a4092118b11a8544b3aa1188483085512cea8460320c20d4bc32192884d8509530eca842613594154c3b2a1081cd6503314ec6a8421360c453cc32192884d4309512ec8a4261348c1544bb229081cd2303809411221140c20a4098068007e129) a4Z))
 (a4U 0xad02ec0e864eca86e70a468ec70ca808430421530eca68420a0e045c4b3a90a18281805712cea42806a0600d45b3aa109827ca05516cea842069f280dbcb42a19082348a16f4d086a420992245c533a9a1081fc885714cea684027f220cdc33aa19082604a156ed0a246809312155bb428918224c4835012210c0c0894061038007e188) (a4N (a4N (a4N a4Z
 (a4U 0xcea0ae6c650ca8ca26630ec44268820e416f52ca68421672415bd4b29a100d9c903750eca68421472215d43b29a100d1c883821441211180c10a0868052034007e08a) a4Z)
 (a4U 0xecaca810e8ca6cae28e4d30a624648224061570ec8a62412d9885d43b2109a84b4605752eca628412a980cdbc320a9904c651136f0c8624a1311414dbc3280a194c050372f0ca862410c9285cbc329a09039e49172f0ca64280e612154c3b2a109837a483805441281120c08a1098034007e149) a4Z)
 (a4U 0x32a321baa312bab9a32a39b9c31018909008543cb2992083a69096f12ca82064e9240cd43b20a918370490f4d30842a60db122353cc218928374484d4f30a40268d9920cbd432a109839a2a0cf5128462a0e18a144d33a90821b6e283881441209104c20a107001c007e129) (a4N a4Z
 (a4U 0xc8a2eeca8eb04cc68ae428c624a4806212f14c8a6421518c853c4b219280d223098092031050c0c20a4098068051007e04a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRRRRR : E19B.Tree :=
 (a4N (a4N (a4N (a4N (a4N a4Z
 (a4U 0x2cea8e8ca90ce4ac6ecea426a4842062134f0c6a824160d014d3c31aa0815834034f12ca68241598c153c4b29a0815663038212111090c0c10a4098068052007e08a) a4Z)
 (a4U 0xe0ca8a2f0c4aa86ed0e8c2cea84642804261350ec8a642111d014d43b229900c4740352f0c8a4620f344154bc3229180bcd1036f50c86a421098c453dc31a920842c3094f70ca84260e38c153dc32a1081b8e303811241088c40a8092062058007e109) a4Z)
 (a4U 0x2c102c318ba2bb1bb2a49c3b30ba1aa0189090544bb2192882f6a09512eca46820bca81544bb291a00af2a036f12c86a420bf2445bcc32990a02ea9056f30ca64208baa40dc4bb29a108236891712ec864a20aca225c4bb29892021e885712eca6240887a20bd4c32a1908302521350eca86420bf9414d43b2a1900afe503821481241108c4061038007e1a8) (a4N (a4N a4Z
 (a4U 0xaecaa6ea842f0ec4ce6a228c64468021512ec8a4603720c253cc31a10a85bc305805441203121088c20a4098068051007e04b) a4Z)
 (a4U 0x1332a2bc31bb411a990bc41b0918aa1082054c3b2290984e5205530ec8a420739480cd3b41a128849848934ed08a2461269214d3b4228901c9a483512ce8a6421258a4544b3a99208456289512cea82461150a1544b3aa0901c542838094111410a0c20a4098070007e129) a4Z))
 (a4U 0x22b9b2b20bb1c2a323993c2a0c1bb2908019083c534a291881f30a0f34d0a82640774213cd342a09811dd083516cea8642081a81545b3aa1900a06a0356f0ca684207e94455bc3291a081f250956f2ca462807614155bcb2918821d85036f4d08a46207a86834dc52129881e819116f4ca642807506145bd32990821d4183811441300c8094062028807e1a8) (a4N (a4N (a4N a4Z
 (a4U 0x32ba0bab01c3a2133c3a9a112099b290854c3b2a189058d091530eca864214ec20d44bb1a28905a8310f134ca84261680c144bd32a1081d9e303805421209140c10a8092064058007e0aa) a4Z)
 (a4U 0xae4ca2e0ca890ac46304eaa846e862c40621530eca86421281c04dc3b298920446605370eca60482f5980d5bc328992044650556f0ca06482f5940dcc3b2a189038a32152f0ca68240e28c454c3b299208468309530eca64280f18c154c3b290821b88303805411241180c20a8094048807e149) a4Z)
 (a4U 0xe0ca8ecab08ec0b0c832704f2eca2464224861530eca86420d748854c3b2a1188343205530eca84602d0c80d4c3b2a190833b0a1530cea86420a442154c33aa1900a9108372f0c864a20cf9425cbc32a091830850572f0ca82406c2140d4c3b22918830e321530ec84a620bf0c4544bb291a082ec309512eca28640ba8c1544bb28a1812ea303809411140c20a4098068007e1c8) (a4N (a4N a4Z
 (a4U 0xf02cc8eca8c6e8e2c6a26846044a21841403221111084c10a8092064058030807e00c) a4Z)
 (a4U 0x32ac343a233a9c2bb112a33a1909098084d43b1a2908541111530ec8a62054e440cd43b21a90851c311134ec6a42814d8c154c3b229009d10303821441209084c10a4098068052007e0aa) a4Z)))
 (a4U 0xe0ca80ea4cec48700ca3070c6850264ce62482a130f4ca468206fc424c3d32918a01bf10530f4ca462086fc40d4bb429920818908952ed0a642806242154bb429908218908352f0ca468206f30254bc32918a01bcc0552f0ca462086f300cc53b229908170621134eca648205018244d3b2990a0140605134eca6420850180c3cd32a190815c3210f34c86a4206a0c443cd3291a081443090f34ca46280510c143cd3291882144303821411240a8094058007e247) (a4N (a4N (a4N (a4N a4Z
 (a4U 0x42ba332a228bb3c3119318b899211a8084d43b2a189058f12134f0ca68025604444c53b21a908550311512eca642815f0c1544bb219082d343038034052090c0c10a2098068054007e0aa) a4Z)
 (a4U 0x8ec60f030ca8c6ae508e4ac290ea42684021730ec862a411fb025cc3b298210c7cc03730eca84621102485cc3b29920846c909730eca64802f8240cc53b229098468321316ec86a421148c44c53b29881244c303811421209180a048c068054007e109) a4Z)
 (a4U 0x8eaeca8690ace0eca8b3024cec90240426246152f0c86a420cc24454c3b2192883029096f12ca46280bfa415bc4b2918822fe90316f2c86a420c8944453cb29a0902dc50514f2ca68204b7140bc54b2a1188322320f152c864a20ca0c243dcb290a182de3050f72ca42806b78c0d43cb2291882921a12f14c84a6208b8644bc53211a8821418950f2ca6482084061543cb299200a10183881409211140c20a4068007e208) (a4N (a4N a4Z
 (a4U 0x428aeca68caeca8ec824c86a246042114f2c68a4037544443d4b1a92085d91098034052210c0c10a0898068052034007e04b) a4Z)
 (a4U 0x3aa231b832a41b2993b13b29819090a8a04dd3b211a8850e60916f4c8a64034414845bcb29a100d06511881441221108c04a1094048238007e06a) a4Z))
 (a4U 0x22bc3832a1ab9329c13241b393139a918088a05cbc32a19082aec2156d0ea48260a6b0155b43a92081a9ac0352ed0a68420aa2c05c4b3aa1908256a21730ec846a2088282544b3a90a181e4a05512cea4280679280dc3cb21928821a90970f2ca4628078a415c3cb2918821e29032f50c86a420a48c44c53b2992082263092f50ca82460840c14bd432a0901a1030384140928112089064058007e1e8) (a4N (a4N (a4N a4Z
 (a4U 0x8aeca8a2eec86ea2ce8ca6024402684172d506a02856c0615cd3421810adb4183821481241110c02b008886045402a007e04b) a4Z)
 (a4U 0x3832a3c103b0ac1a322b9c2289b89922b1084c53b2192884d92092f50ca8462135c814bd432a1180cd7203512ec684a211bc22544bb228990421085512ec8a260508420c53cb2299084da51134f0c8a6421319414d3c3229900cc6503811441120c08a2098068034007e129) a4Z)
 (a4U 0x38322b2a1ab989ac3a12b3b8a2910990832054c3b2a18093e180334f0c8a6420f7d084d3c329a0813dd402f156c82a640f40c443d4b28a011b9c3032091050c0c10a2098068054007e0a9) (a4N a4Z
 (a4U 0xa8e86ce0ca90ca66ec4ce46a064242a281174ec8a642143180d5bcb29a10855e51116f2c6a4821579424dbc322990850a503881441209120c20a1094048438007e08a) a4Z))))

set_option maxRecDepth 100000 in
private def a4TRRRR : E19B.Tree :=
  a4N a4TRRRRL (a4U 0x810aec268cf0f30aced068aeca28ca864462042134ed0a4862042d024d3b429209810b40534ed0a4820642d00db4c3a9a108133281314ce86a4204bc84544b3a92188131209512cea482604c481544b3a9208193120330ed4a48620464224c3b529209811908530ed4a4820646420dcbb42a1188120c0972ed0a84260483015cbb42a1081920c034d2f08a6420310a84bc35a91a080ba2892f0d6a462802e8a14bc35a918820ba283821140a4098070049007e247) a4TRRRRR

set_option maxRecDepth 100000 in
private def a4TRRR : E19B.Tree :=
  a4N a4TRRRL (a4U 0x4eca92c0a86e9270d0eca8472a84e2930eca206421530cea864202742454c33aa118809d089530cea842602742154c33aa108189d083730eca864202cac05c4b3a9a1080aca11712cea648202b2825c4b3a990a00aca05712cea642082b280d4c3b2a19080b098172f0ca8642021a445cbc32a118808690972f0ca8426021a415cbc32a108188690370ed2a864201ea245c3b4aa118807a88970ed2a842601ea215c3b4aa108187a8836f50ca864201c8c85c53b2a1908046311714eca84620118c25c53b2a1098046305714eca84206118c0dbc34a299080661a16f0d2a864200f0645bc34aa118803c1896f0d2a842600f0615bc34aa108183c183821501240c4068007e386) a4TRRRR

set_option maxRecDepth 100000 in
private def a4TRR : E19B.Tree :=
  a4N a4TRRL (a4U 0x43832a1a03141b848b3aba1b142a1343390a09298844d3b29a108085211134eca648202148244d3b2990a0085205134eca6420821480cc3d329a10807d11130f4ca648201f4424c3d32990a007d10530f4ca642081f440cc3b52a190805509130ed4a84620154224c3b52a109805508530ed4a8420615420dcc3b2a1908058c11730eca84620163025cc3b2a1098058c05730eca8420616300dbc4b2a19080829116f12ca8462020a425bc4b2a10980829056f12ca8420620a40bcd43229908070620f750ca68420131843dd4329920804c608f750ca64280131813dd4329908204c603821440a8058034007e326) a4TRRR

set_option maxRecDepth 100000 in
private def a4TR : E19B.Tree :=
  a4N a4TRL (a4U 0x32c3a0ca39d29209c34a8294b39232bc09d4c3b1180854c3b2a190802d881530eca864200860854c3b29a108021811530eca648200860254c3b2990a0021805530eca6420808600c3cb52a19080090a10f2d4a684200242443cb52992080090890f2d4a642800242143cb529908200908372ed4a86420022285cbb529a10800889172ed4a64820022225cbb52990a000888572ed4a6420802220c5d3b2a190802c681174eca864200818845d3b29a108020611174eca648200818245d3b2990a0020605174eca6420808180cdc352a19080084a1370d4a68420021244dc35299208008489370d4a64280021214dc35299082008482f16d4a86420020a83c5b529a108008290f16d4a64820020a23c5b52990a0008284f16d4a64208020a0d4c3b2a19080261a1530eca684200986454c3b299208026189530eca642800986154c3b299082026183441300d00a4007e4a5) a4TRR

set_option maxRecDepth 100000 in
private def a4T : E19B.Tree :=
  a4N a4TL (a4U 0x134830e68530ecb04eca92cb22870eca28a30ec64201530eca864200ae4054c33aa1908019821530cea684200660454c33a99208019809530cea642800660154c33a9908201980352f0ca8642004c4854bc329a10801311152f0ca6482004c4254bc32990a001310552f0ca6420804c40d45b3aa190801aa21516cea6842006a84545b3a9920801aa09516cea6428006a81545b3a9908201aa037314ca86420032485cc5329a10800c9117314ca64820032425cc532990a000c9057314ca6420803240dcc352a19080108a1730d4a68420042245cc35299208010889730d4a64280042215cc35299082010883174cea864200798845d33a9a10801e611174cea648200798245d33a990a001e605174cea6420807980cdbc32a190800e52136f0ca68420039444dbc329920800e50936f0ca64280039414dbc329908200e503481240c4038007e485) a4TR

set_option maxRecDepth 100000 in
private def a4pre : List E19Cert.Row :=
  [⟨[63],[],[(193,1,205163983024656),(194,1,205163983024641),(196,1,205163983024161),(200,1,205163983012641),(208,1,205163982766881),(224,1,205163977851681),(321,1,205159956492816),(322,1,205159956492801),(324,1,205159956492321),(328,1,205159956480801),(336,1,205159956235041),(352,1,205159951319841),(385,1,205159453176336),(386,1,205159453176321),(388,1,205159453175841),(392,1,205159453164321),(400,1,205159452918561),(416,1,205159448003361),(577,1,205031107473936),(578,1,205031107473921),(580,1,205031107473441),(584,1,205031107461921),(592,1,205031107216161),(608,1,205031102300961),(641,1,205030604157456),(642,1,205030604157441),(644,1,205030604156961),(648,1,205030604145441),(656,1,205030603899681),(672,1,205030598984481),(769,1,205018524561936),(770,1,205018524561921),(772,1,205018524561441),(776,1,205018524549921),(784,1,205018524304161),(800,1,205018519388961),(1089,1,201938731020816),(1090,1,201938731020801),(1092,1,201938731020321),(1096,1,201938731008801),(1104,1,201938730763041),(1120,1,201938725847841),(1153,1,201938227704336),(1154,1,201938227704321),(1156,1,201938227703841),(1160,1,201938227692321),(1168,1,201938227446561),(1184,1,201938222531361),(1281,1,201926148108816),(1282,1,201926148108801),(1284,1,201926148108321),(1288,1,201926148096801),(1296,1,201926147851041),(1312,1,201926142935841),(1537,1,201668450071056),(1538,1,201668450071041),(1540,1,201668450070561),(1544,1,201668450059041),(1552,1,201668449813281),(1568,1,201668444898081),(2113,1,135968033354256),(2114,1,135968033354241),(2116,1,135968033353761),(2120,1,135968033342241),(2128,1,135968033096481),(2144,1,135968028181281),(2177,1,135967530037776),(2178,1,135967530037761),(2180,1,135967530037281),(2184,1,135967530025761),(2192,1,135967529780001),(2208,1,135967524864801),(2305,1,135955450442256),(2306,1,135955450442241),(2308,1,135955450441761),(2312,1,135955450430241),(2320,1,135955450184481),(2336,1,135955445269281),(2561,1,135697752404496),(2562,1,135697752404481),(2564,1,135697752404001),(2568,1,135697752392481),(2576,1,135697752146721),(2592,1,135697747231521),(3073,1,130543791649296),(3074,1,130543791649281),(3076,1,130543791648801),(3080,1,130543791637281),(3088,1,130543791391521),(3104,1,130543786476321)]⟩,
   ⟨[63,193],[],[(769,2,205163983024656),(1281,2,204133190873616),(1537,2,204004341854736),(2305,2,171147842040336),(2561,2,171018993021456),(3073,2,167926616568336)]⟩,
   ⟨[63,193,769],[],[(1344,3,205163983024656),(1408,3,205163731366416),(1600,3,205099558515216),(1664,3,205099306856976),(2368,3,188671308608016),(2432,3,188671056949776),(2624,3,188606884098576),(2688,3,188606632440336),(3136,4,205163983024656),(3200,4,205163731366416),(3328,5,205163983024656),(3584,5,205099558515216)]⟩,
   ⟨[63,193,769,1344],[],[(1664,2,113918240563461),(2432,1,130342212280581),(2624,1,130470557982981),(2688,3,113918240563461),(3200,0,130470557982981),(3584,0,130342212280581)]⟩,
   ⟨[63,193,769,3136],[],[(1408,0,130471312957701),(1664,0,130406888448261),(2432,0,113978638541061),(2688,0,113914214031621)]⟩,
   ⟨[63,193,769,3328],[],[(1600,0,130535485808901),(1664,0,130535234150661),(2624,0,114042811392261),(2688,0,114042559734021)]⟩]

set_option maxRecDepth 100000 in
private def a4start : List (ℕ × ℕ × ℕ) := [(63,0,205163983024656),(95,0,205163967296016),(111,0,205163965329936),(119,0,205163965145616),(123,0,205163965130256),(125,0,205163965129056),(126,0,205163965128966),(159,0,205163463979536),(175,0,205163462013456),(183,0,205163461829136),(187,0,205163461813776),(189,0,205163461812576),(190,0,205163461812486),(207,0,205163414827536),(215,0,205163414643216),(219,0,205163414627856),(221,0,205163414626656),(222,0,205163414626566),(231,0,205163410711056),(235,0,205163410695696),(237,0,205163410694496),(238,0,205163410694406),(243,0,205163410388496),(245,0,205163410387296),(246,0,205163410387206),(249,0,205163410364256),(250,0,205163410364166),(252,0,205163410362486),(287,0,205151384384016),(303,0,205151382417936),(311,0,205151382233616),(315,0,205151382218256),(317,0,205151382217056),(318,0,205151382216966),(335,0,205151335232016),(343,0,205151335047696),(347,0,205151335032336),(349,0,205151335031136),(350,0,205151335031046),(359,0,205151331115536),(363,0,205151331100176),(365,0,205151331098976),(366,0,205151331098886),(371,0,205151330792976),(373,0,205151330791776),(374,0,205151330791686),(377,0,205151330768736),(378,0,205151330768646),(380,0,205151330766966),(399,0,205150328599056),(407,0,205150328414736),(411,0,205150328399376),(413,0,205150328398176),(414,0,205150328398086),(423,0,205150324482576),(427,0,205150324467216),(429,0,205150324466016),(430,0,205150324465926),(435,0,205150324160016),(437,0,205150324158816),(438,0,205150324158726),(441,0,205150324135776),(442,0,205150324135686),(444,0,205150324134006),(455,0,205150245839376),(459,0,205150245824016),(461,0,205150245822816),(462,0,205150245822726),(467,0,205150245516816),(469,0,205150245515616),(470,0,205150245515526),(473,0,205150245492576),(474,0,205150245492486),(476,0,205150245490806),(483,0,205150239618576),(485,0,205150239617376),(486,0,205150239617286),(489,0,205150239594336),(490,0,205150239594246),(492,0,205150239592566),(497,0,205150239164256),(498,0,205150239164166),(500,0,205150239162486),(504,0,205150239131766),(543,0,204893686346256),(559,0,204893684380176),(567,0,204893684195856),(571,0,204893684180496),(573,0,204893684179296),(574,0,204893684179206),(591,0,204893637194256),(599,0,204893637009936),(603,0,204893636994576),(605,0,204893636993376),(606,0,204893636993286),(615,0,204893633077776),(619,0,204893633062416),(621,0,204893633061216),(622,0,204893633061126),(627,0,204893632755216),(629,0,204893632754016),(630,0,204893632753926),(633,0,204893632730976),(634,0,204893632730886),(636,0,204893632729206),(655,0,204892630561296),(663,0,204892630376976),(667,0,204892630361616),(669,0,204892630360416),(670,0,204892630360326),(679,0,204892626444816),(683,0,204892626429456),(685,0,204892626428256),(686,0,204892626428166),(691,0,204892626122256),(693,0,204892626121056),(694,0,204892626120966),(697,0,204892626098016),(698,0,204892626097926),(700,0,204892626096246),(711,0,204892547801616),(715,0,204892547786256),(717,0,204892547785056),(718,0,204892547784966),(723,0,204892547479056),(725,0,204892547477856),(726,0,204892547477766),(729,0,204892547454816),(730,0,204892547454726),(732,0,204892547453046),(739,0,204892541580816),(741,0,204892541579616),(742,0,204892541579526),(745,0,204892541556576),(746,0,204892541556486),(748,0,204892541554806),(753,0,204892541126496),(754,0,204892541126406),(756,0,204892541124726),(760,0,204892541094006),(783,0,204872497902096),(791,0,204872497717776),(795,0,204872497702416),(797,0,204872497701216),(798,0,204872497701126),(807,0,204872493785616),(811,0,204872493770256),(813,0,204872493769056),(814,0,204872493768966),(819,0,204872493463056),(821,0,204872493461856),(822,0,204872493461766),(825,0,204872493438816),(826,0,204872493438726),(828,0,204872493437046),(839,0,204872415142416),(843,0,204872415127056),(845,0,204872415125856),(846,0,204872415125766),(851,0,204872414819856),(853,0,204872414818656),(854,0,204872414818566),(857,0,204872414795616),(858,0,204872414795526),(860,0,204872414793846),(867,0,204872408921616),(869,0,204872408920416),(870,0,204872408920326),(873,0,204872408897376),(874,0,204872408897286),(876,0,204872408895606),(881,0,204872408467296),(882,0,204872408467206),(884,0,204872408465526),(888,0,204872408434806),(903,0,204870905192976),(907,0,204870905177616),(909,0,204870905176416),(910,0,204870905176326),(915,0,204870904870416),(917,0,204870904869216),(918,0,204870904869126),(921,0,204870904846176),(922,0,204870904846086),(924,0,204870904844406),(931,0,204870898972176),(933,0,204870898970976),(934,0,204870898970886),(937,0,204870898947936),(938,0,204870898947846),(940,0,204870898946166),(945,0,204870898517856),(946,0,204870898517766),(948,0,204870898516086),(952,0,204870898485366),(963,0,204870788871696),(965,0,204870788870496),(966,0,204870788870406),(969,0,204870788847456),(970,0,204870788847366),(972,0,204870788845686),(977,0,204870788417376),(978,0,204870788417286),(980,0,204870788415606),(984,0,204870788384886),(993,0,204870780553056),(994,0,204870780552966),(996,0,204870780551286),(1000,0,204870780520566),(1008,0,204870779967606),(1055,0,199739725591056),(1071,0,199739723624976),(1079,0,199739723440656),(1083,0,199739723425296),(1085,0,199739723424096),(1086,0,199739723424006),(1103,0,199739676439056),(1111,0,199739676254736),(1115,0,199739676239376),(1117,0,199739676238176),(1118,0,199739676238086),(1127,0,199739672322576),(1131,0,199739672307216),(1133,0,199739672306016),(1134,0,199739672305926),(1139,0,199739672000016),(1141,0,199739671998816),(1142,0,199739671998726),(1145,0,199739671975776),(1146,0,199739671975686),(1148,0,199739671974006),(1167,0,199738669806096),(1175,0,199738669621776),(1179,0,199738669606416),(1181,0,199738669605216),(1182,0,199738669605126),(1191,0,199738665689616),(1195,0,199738665674256),(1197,0,199738665673056),(1198,0,199738665672966),(1203,0,199738665367056),(1205,0,199738665365856),(1206,0,199738665365766),(1209,0,199738665342816),(1210,0,199738665342726),(1212,0,199738665341046),(1223,0,199738587046416),(1227,0,199738587031056),(1229,0,199738587029856),(1230,0,199738587029766),(1235,0,199738586723856),(1237,0,199738586722656),(1238,0,199738586722566),(1241,0,199738586699616),(1242,0,199738586699526),(1244,0,199738586697846),(1251,0,199738580825616),(1253,0,199738580824416),(1254,0,199738580824326),(1257,0,199738580801376),(1258,0,199738580801286),(1260,0,199738580799606),(1265,0,199738580371296),(1266,0,199738580371206),(1268,0,199738580369526),(1272,0,199738580338806),(1295,0,199718537146896),(1303,0,199718536962576),(1307,0,199718536947216),(1309,0,199718536946016),(1310,0,199718536945926),(1319,0,199718533030416),(1323,0,199718533015056),(1325,0,199718533013856),(1326,0,199718533013766),(1331,0,199718532707856),(1333,0,199718532706656),(1334,0,199718532706566),(1337,0,199718532683616),(1338,0,199718532683526),(1340,0,199718532681846),(1351,0,199718454387216),(1355,0,199718454371856),(1357,0,199718454370656),(1358,0,199718454370566),(1363,0,199718454064656),(1365,0,199718454063456),(1366,0,199718454063366),(1369,0,199718454040416),(1370,0,199718454040326),(1372,0,199718454038646),(1379,0,199718448166416),(1381,0,199718448165216),(1382,0,199718448165126),(1385,0,199718448142176),(1386,0,199718448142086),(1388,0,199718448140406),(1393,0,199718447712096),(1394,0,199718447712006),(1396,0,199718447710326),(1400,0,199718447679606),(1415,0,199716944437776),(1419,0,199716944422416),(1421,0,199716944421216),(1422,0,199716944421126),(1427,0,199716944115216),(1429,0,199716944114016),(1430,0,199716944113926),(1433,0,199716944090976),(1434,0,199716944090886),(1436,0,199716944089206),(1443,0,199716938216976),(1445,0,199716938215776),(1446,0,199716938215686),(1449,0,199716938192736),(1450,0,199716938192646),(1452,0,199716938190966),(1457,0,199716937762656),(1458,0,199716937762566),(1460,0,199716937760886),(1464,0,199716937730166),(1475,0,199716828116496),(1477,0,199716828115296),(1478,0,199716828115206),(1481,0,199716828092256),(1482,0,199716828092166),(1484,0,199716828090486),(1489,0,199716827662176),(1490,0,199716827662086),(1492,0,199716827660406),(1496,0,199716827629686),(1505,0,199716819797856),(1506,0,199716819797766),(1508,0,199716819796086),(1512,0,199716819765366),(1520,0,199716819212406),(1551,0,199331990090256),(1559,0,199331989905936),(1563,0,199331989890576),(1565,0,199331989889376),(1566,0,199331989889286),(1575,0,199331985973776),(1579,0,199331985958416),(1581,0,199331985957216),(1582,0,199331985957126),(1587,0,199331985651216),(1589,0,199331985650016),(1590,0,199331985649926),(1593,0,199331985626976),(1594,0,199331985626886),(1596,0,199331985625206),(1607,0,199331907330576),(1611,0,199331907315216),(1613,0,199331907314016),(1614,0,199331907313926),(1619,0,199331907008016),(1621,0,199331907006816),(1622,0,199331907006726),(1625,0,199331906983776),(1626,0,199331906983686),(1628,0,199331906982006),(1635,0,199331901109776),(1637,0,199331901108576),(1638,0,199331901108486),(1641,0,199331901085536),(1642,0,199331901085446),(1644,0,199331901083766),(1649,0,199331900655456),(1650,0,199331900655366),(1652,0,199331900653686),(1656,0,199331900622966),(1671,0,199330397381136),(1675,0,199330397365776),(1677,0,199330397364576),(1678,0,199330397364486),(1683,0,199330397058576),(1685,0,199330397057376),(1686,0,199330397057286),(1689,0,199330397034336),(1690,0,199330397034246),(1692,0,199330397032566),(1699,0,199330391160336),(1701,0,199330391159136),(1702,0,199330391159046),(1705,0,199330391136096),(1706,0,199330391136006),(1708,0,199330391134326),(1713,0,199330390706016),(1714,0,199330390705926),(1716,0,199330390704246),(1720,0,199330390673526),(1731,0,199330281059856),(1733,0,199330281058656),(1734,0,199330281058566),(1737,0,199330281035616),(1738,0,199330281035526),(1740,0,199330281033846),(1745,0,199330280605536),(1746,0,199330280605446),(1748,0,199330280603766),(1752,0,199330280573046),(1761,0,199330272741216),(1762,0,199330272741126),(1764,0,199330272739446),(1768,0,199330272708726),(1776,0,199330272155766),(1799,0,199302211658256),(1803,0,199302211642896),(1805,0,199302211641696),(1806,0,199302211641606),(1811,0,199302211335696),(1813,0,199302211334496),(1814,0,199302211334406),(1817,0,199302211311456),(1818,0,199302211311366),(1820,0,199302211309686),(1827,0,199302205437456),(1829,0,199302205436256),(1830,0,199302205436166),(1833,0,199302205413216),(1834,0,199302205413126),(1836,0,199302205411446),(1841,0,199302204983136),(1842,0,199302204983046),(1844,0,199302204981366),(1848,0,199302204950646),(1859,0,199302095336976),(1861,0,199302095335776),(1862,0,199302095335686),(1865,0,199302095312736),(1866,0,199302095312646),(1868,0,199302095310966),(1873,0,199302094882656),(1874,0,199302094882566),(1876,0,199302094880886),(1880,0,199302094850166),(1889,0,199302087018336),(1890,0,199302087018246),(1892,0,199302087016566),(1896,0,199302086985846),(1904,0,199302086432886),(1923,0,199300082071056),(1925,0,199300082069856),(1926,0,199300082069766),(1929,0,199300082046816),(1930,0,199300082046726),(1932,0,199300082045046),(1937,0,199300081616736),(1938,0,199300081616646),(1940,0,199300081614966),(1944,0,199300081584246),(1953,0,199300073752416),(1954,0,199300073752326),(1956,0,199300073750646),(1960,0,199300073719926),(1968,0,199300073166966),(1985,0,199299932194656),(1986,0,199299932194566),(1988,0,199299932192886),(1992,0,199299932162166),(2000,0,199299931609206),(2016,0,199299921778806),(2079,0,100783679091216),(2095,0,100783677125136),(2103,0,100783676940816),(2107,0,100783676925456),(2109,0,100783676924256),(2110,0,100783676924166),(2127,0,100783629939216),(2135,0,100783629754896),(2139,0,100783629739536),(2141,0,100783629738336),(2142,0,100783629738246),(2151,0,100783625822736),(2155,0,100783625807376),(2157,0,100783625806176),(2158,0,100783625806086),(2163,0,100783625500176),(2165,0,100783625498976),(2166,0,100783625498886),(2169,0,100783625475936),(2170,0,100783625475846),(2172,0,100783625474166),(2191,0,100782623306256),(2199,0,100782623121936),(2203,0,100782623106576),(2205,0,100782623105376),(2206,0,100782623105286),(2215,0,100782619189776),(2219,0,100782619174416),(2221,0,100782619173216),(2222,0,100782619173126),(2227,0,100782618867216),(2229,0,100782618866016),(2230,0,100782618865926),(2233,0,100782618842976),(2234,0,100782618842886),(2236,0,100782618841206),(2247,0,100782540546576),(2251,0,100782540531216),(2253,0,100782540530016),(2254,0,100782540529926),(2259,0,100782540224016),(2261,0,100782540222816),(2262,0,100782540222726),(2265,0,100782540199776),(2266,0,100782540199686),(2268,0,100782540198006),(2275,0,100782534325776),(2277,0,100782534324576),(2278,0,100782534324486),(2281,0,100782534301536),(2282,0,100782534301446),(2284,0,100782534299766),(2289,0,100782533871456),(2290,0,100782533871366),(2292,0,100782533869686),(2296,0,100782533838966),(2319,0,100762490647056),(2327,0,100762490462736),(2331,0,100762490447376),(2333,0,100762490446176),(2334,0,100762490446086),(2343,0,100762486530576),(2347,0,100762486515216),(2349,0,100762486514016),(2350,0,100762486513926),(2355,0,100762486208016),(2357,0,100762486206816),(2358,0,100762486206726),(2361,0,100762486183776),(2362,0,100762486183686),(2364,0,100762486182006),(2375,0,100762407887376),(2379,0,100762407872016),(2381,0,100762407870816),(2382,0,100762407870726),(2387,0,100762407564816),(2389,0,100762407563616),(2390,0,100762407563526),(2393,0,100762407540576),(2394,0,100762407540486),(2396,0,100762407538806),(2403,0,100762401666576),(2405,0,100762401665376),(2406,0,100762401665286),(2409,0,100762401642336),(2410,0,100762401642246),(2412,0,100762401640566),(2417,0,100762401212256),(2418,0,100762401212166),(2420,0,100762401210486),(2424,0,100762401179766),(2439,0,100760897937936),(2443,0,100760897922576),(2445,0,100760897921376),(2446,0,100760897921286),(2451,0,100760897615376),(2453,0,100760897614176),(2454,0,100760897614086),(2457,0,100760897591136),(2458,0,100760897591046),(2460,0,100760897589366),(2467,0,100760891717136),(2469,0,100760891715936),(2470,0,100760891715846),(2473,0,100760891692896),(2474,0,100760891692806),(2476,0,100760891691126),(2481,0,100760891262816),(2482,0,100760891262726),(2484,0,100760891261046),(2488,0,100760891230326),(2499,0,100760781616656),(2501,0,100760781615456),(2502,0,100760781615366),(2505,0,100760781592416),(2506,0,100760781592326),(2508,0,100760781590646),(2513,0,100760781162336),(2514,0,100760781162246),(2516,0,100760781160566),(2520,0,100760781129846),(2529,0,100760773298016),(2530,0,100760773297926),(2532,0,100760773296246),(2536,0,100760773265526),(2544,0,100760772712566),(2575,0,100375943590416),(2583,0,100375943406096),(2587,0,100375943390736),(2589,0,100375943389536),(2590,0,100375943389446),(2599,0,100375939473936),(2603,0,100375939458576),(2605,0,100375939457376),(2606,0,100375939457286),(2611,0,100375939151376),(2613,0,100375939150176),(2614,0,100375939150086),(2617,0,100375939127136),(2618,0,100375939127046),(2620,0,100375939125366),(2631,0,100375860830736),(2635,0,100375860815376),(2637,0,100375860814176),(2638,0,100375860814086),(2643,0,100375860508176),(2645,0,100375860506976),(2646,0,100375860506886),(2649,0,100375860483936),(2650,0,100375860483846),(2652,0,100375860482166),(2659,0,100375854609936),(2661,0,100375854608736),(2662,0,100375854608646),(2665,0,100375854585696),(2666,0,100375854585606),(2668,0,100375854583926),(2673,0,100375854155616),(2674,0,100375854155526),(2676,0,100375854153846),(2680,0,100375854123126),(2695,0,100374350881296),(2699,0,100374350865936),(2701,0,100374350864736),(2702,0,100374350864646),(2707,0,100374350558736),(2709,0,100374350557536),(2710,0,100374350557446),(2713,0,100374350534496),(2714,0,100374350534406),(2716,0,100374350532726),(2723,0,100374344660496),(2725,0,100374344659296),(2726,0,100374344659206),(2729,0,100374344636256),(2730,0,100374344636166),(2732,0,100374344634486),(2737,0,100374344206176),(2738,0,100374344206086),(2740,0,100374344204406),(2744,0,100374344173686),(2755,0,100374234560016),(2757,0,100374234558816),(2758,0,100374234558726),(2761,0,100374234535776),(2762,0,100374234535686),(2764,0,100374234534006),(2769,0,100374234105696),(2770,0,100374234105606),(2772,0,100374234103926),(2776,0,100374234073206),(2785,0,100374226241376),(2786,0,100374226241286),(2788,0,100374226239606),(2792,0,100374226208886),(2800,0,100374225655926),(2823,0,100346165158416),(2827,0,100346165143056),(2829,0,100346165141856),(2830,0,100346165141766),(2835,0,100346164835856),(2837,0,100346164834656),(2838,0,100346164834566),(2841,0,100346164811616),(2842,0,100346164811526),(2844,0,100346164809846),(2851,0,100346158937616),(2853,0,100346158936416),(2854,0,100346158936326),(2857,0,100346158913376),(2858,0,100346158913286),(2860,0,100346158911606),(2865,0,100346158483296),(2866,0,100346158483206),(2868,0,100346158481526),(2872,0,100346158450806),(2883,0,100346048837136),(2885,0,100346048835936),(2886,0,100346048835846),(2889,0,100346048812896),(2890,0,100346048812806),(2892,0,100346048811126),(2897,0,100346048382816),(2898,0,100346048382726),(2900,0,100346048381046),(2904,0,100346048350326),(2913,0,100346040518496),(2914,0,100346040518406),(2916,0,100346040516726),(2920,0,100346040486006),(2928,0,100346039933046),(2947,0,100344035571216),(2949,0,100344035570016),(2950,0,100344035569926),(2953,0,100344035546976),(2954,0,100344035546886),(2956,0,100344035545206),(2961,0,100344035116896),(2962,0,100344035116806),(2964,0,100344035115126),(2968,0,100344035084406),(2977,0,100344027252576),(2978,0,100344027252486),(2980,0,100344027250806),(2984,0,100344027220086),(2992,0,100344026667126),(3009,0,100343885694816),(3010,0,100343885694726),(3012,0,100343885693046),(3016,0,100343885662326),(3024,0,100343885109366),(3040,0,100343875278966),(3087,0,93160398533136),(3095,0,93160398348816),(3099,0,93160398333456),(3101,0,93160398332256),(3102,0,93160398332166),(3111,0,93160394416656),(3115,0,93160394401296),(3117,0,93160394400096),(3118,0,93160394400006),(3123,0,93160394094096),(3125,0,93160394092896),(3126,0,93160394092806),(3129,0,93160394069856),(3130,0,93160394069766),(3132,0,93160394068086),(3143,0,93160315773456),(3147,0,93160315758096),(3149,0,93160315756896),(3150,0,93160315756806),(3155,0,93160315450896),(3157,0,93160315449696),(3158,0,93160315449606),(3161,0,93160315426656),(3162,0,93160315426566),(3164,0,93160315424886),(3171,0,93160309552656),(3173,0,93160309551456),(3174,0,93160309551366),(3177,0,93160309528416),(3178,0,93160309528326),(3180,0,93160309526646),(3185,0,93160309098336),(3186,0,93160309098246),(3188,0,93160309096566),(3192,0,93160309065846),(3207,0,93158805824016),(3211,0,93158805808656),(3213,0,93158805807456),(3214,0,93158805807366),(3219,0,93158805501456),(3221,0,93158805500256),(3222,0,93158805500166),(3225,0,93158805477216),(3226,0,93158805477126),(3228,0,93158805475446),(3235,0,93158799603216),(3237,0,93158799602016),(3238,0,93158799601926),(3241,0,93158799578976),(3242,0,93158799578886),(3244,0,93158799577206),(3249,0,93158799148896),(3250,0,93158799148806),(3252,0,93158799147126),(3256,0,93158799116406),(3267,0,93158689502736),(3269,0,93158689501536),(3270,0,93158689501446),(3273,0,93158689478496),(3274,0,93158689478406),(3276,0,93158689476726),(3281,0,93158689048416),(3282,0,93158689048326),(3284,0,93158689046646),(3288,0,93158689015926),(3297,0,93158681184096),(3298,0,93158681184006),(3300,0,93158681182326),(3304,0,93158681151606),(3312,0,93158680598646),(3335,0,93130620101136),(3339,0,93130620085776),(3341,0,93130620084576),(3342,0,93130620084486),(3347,0,93130619778576),(3349,0,93130619777376),(3350,0,93130619777286),(3353,0,93130619754336),(3354,0,93130619754246),(3356,0,93130619752566),(3363,0,93130613880336),(3365,0,93130613879136),(3366,0,93130613879046),(3369,0,93130613856096),(3370,0,93130613856006),(3372,0,93130613854326),(3377,0,93130613426016),(3378,0,93130613425926),(3380,0,93130613424246),(3384,0,93130613393526),(3395,0,93130503779856),(3397,0,93130503778656),(3398,0,93130503778566),(3401,0,93130503755616),(3402,0,93130503755526),(3404,0,93130503753846),(3409,0,93130503325536),(3410,0,93130503325446),(3412,0,93130503323766),(3416,0,93130503293046),(3425,0,93130495461216),(3426,0,93130495461126),(3428,0,93130495459446),(3432,0,93130495428726),(3440,0,93130494875766),(3459,0,93128490513936),(3461,0,93128490512736),(3462,0,93128490512646),(3465,0,93128490489696),(3466,0,93128490489606),(3468,0,93128490487926),(3473,0,93128490059616),(3474,0,93128490059526),(3476,0,93128490057846),(3480,0,93128490027126),(3489,0,93128482195296),(3490,0,93128482195206),(3492,0,93128482193526),(3496,0,93128482162806),(3504,0,93128481609846),(3521,0,93128340637536),(3522,0,93128340637446),(3524,0,93128340635766),(3528,0,93128340605046),(3536,0,93128340052086),(3552,0,93128330221686),(3591,0,92615224025616),(3595,0,92615224010256),(3597,0,92615224009056),(3598,0,92615224008966),(3603,0,92615223703056),(3605,0,92615223701856),(3606,0,92615223701766),(3609,0,92615223678816),(3610,0,92615223678726),(3612,0,92615223677046),(3619,0,92615217804816),(3621,0,92615217803616),(3622,0,92615217803526),(3625,0,92615217780576),(3626,0,92615217780486),(3628,0,92615217778806),(3633,0,92615217350496),(3634,0,92615217350406),(3636,0,92615217348726),(3640,0,92615217318006),(3651,0,92615107704336),(3653,0,92615107703136),(3654,0,92615107703046),(3657,0,92615107680096),(3658,0,92615107680006),(3660,0,92615107678326),(3665,0,92615107250016),(3666,0,92615107249926),(3668,0,92615107248246),(3672,0,92615107217526),(3681,0,92615099385696),(3682,0,92615099385606),(3684,0,92615099383926),(3688,0,92615099353206),(3696,0,92615098800246),(3715,0,92613094438416),(3717,0,92613094437216),(3718,0,92613094437126),(3721,0,92613094414176),(3722,0,92613094414086),(3724,0,92613094412406),(3729,0,92613093984096),(3730,0,92613093984006),(3732,0,92613093982326),(3736,0,92613093951606),(3745,0,92613086119776),(3746,0,92613086119686),(3748,0,92613086118006),(3752,0,92613086087286),(3760,0,92613085534326),(3777,0,92612944562016),(3778,0,92612944561926),(3780,0,92612944560246),(3784,0,92612944529526),(3792,0,92612943976566),(3808,0,92612934146166),(3843,0,92576855651856),(3845,0,92576855650656),(3846,0,92576855650566),(3849,0,92576855627616),(3850,0,92576855627526),(3852,0,92576855625846),(3857,0,92576855197536),(3858,0,92576855197446),(3860,0,92576855195766),(3864,0,92576855165046),(3873,0,92576847333216),(3874,0,92576847333126),(3876,0,92576847331446),(3880,0,92576847300726),(3888,0,92576846747766),(3905,0,92576705775456),(3906,0,92576705775366),(3908,0,92576705773686),(3912,0,92576705742966),(3920,0,92576705190006),(3936,0,92576695359606),(3969,0,92574189193056),(3970,0,92574189192966),(3972,0,92574189191286),(3976,0,92574189160566),(3984,0,92574188607606),(4000,0,92574178777206),(4032,0,92574005762166)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a4T : a4T.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
  have ha4TLLLLL : a4TLLLLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLLLLR : a4TLLLLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLLLL : a4TLLLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLLLL
    exact E19B.Tree.all_node_of ha4TLLLLL (by decide +kernel) ha4TLLLLR
  have ha4TLLLRL : a4TLLLRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLLLRR : a4TLLLRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLLLR : a4TLLLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLLLR
    exact E19B.Tree.all_node_of ha4TLLLRL (by decide +kernel) ha4TLLLRR
  have ha4TLLL : a4TLLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLLL
    exact E19B.Tree.all_node_of ha4TLLLL (by decide +kernel) ha4TLLLR
  have ha4TLLRLL : a4TLLRLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLLRLR : a4TLLRLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLLRL : a4TLLRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLLRL
    exact E19B.Tree.all_node_of ha4TLLRLL (by decide +kernel) ha4TLLRLR
  have ha4TLLRRL : a4TLLRRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLLRRR : a4TLLRRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLLRR : a4TLLRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLLRR
    exact E19B.Tree.all_node_of ha4TLLRRL (by decide +kernel) ha4TLLRRR
  have ha4TLLR : a4TLLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLLR
    exact E19B.Tree.all_node_of ha4TLLRL (by decide +kernel) ha4TLLRR
  have ha4TLL : a4TLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLL
    exact E19B.Tree.all_node_of ha4TLLL (by decide +kernel) ha4TLLR
  have ha4TLRLLL : a4TLRLLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLRLLR : a4TLRLLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLRLL : a4TLRLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLRLL
    exact E19B.Tree.all_node_of ha4TLRLLL (by decide +kernel) ha4TLRLLR
  have ha4TLRLRL : a4TLRLRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLRLRR : a4TLRLRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLRLR : a4TLRLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLRLR
    exact E19B.Tree.all_node_of ha4TLRLRL (by decide +kernel) ha4TLRLRR
  have ha4TLRL : a4TLRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLRL
    exact E19B.Tree.all_node_of ha4TLRLL (by decide +kernel) ha4TLRLR
  have ha4TLRRLL : a4TLRRLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLRRLR : a4TLRRLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLRRL : a4TLRRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLRRL
    exact E19B.Tree.all_node_of ha4TLRRLL (by decide +kernel) ha4TLRRLR
  have ha4TLRRRL : a4TLRRRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLRRRR : a4TLRRRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TLRRR : a4TLRRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLRRR
    exact E19B.Tree.all_node_of ha4TLRRRL (by decide +kernel) ha4TLRRRR
  have ha4TLRR : a4TLRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLRR
    exact E19B.Tree.all_node_of ha4TLRRL (by decide +kernel) ha4TLRRR
  have ha4TLR : a4TLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TLR
    exact E19B.Tree.all_node_of ha4TLRL (by decide +kernel) ha4TLRR
  have ha4TL : a4TL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TL
    exact E19B.Tree.all_node_of ha4TLL (by decide +kernel) ha4TLR
  have ha4TRLLLL : a4TRLLLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRLLLR : a4TRLLLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRLLL : a4TRLLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRLLL
    exact E19B.Tree.all_node_of ha4TRLLLL (by decide +kernel) ha4TRLLLR
  have ha4TRLLRL : a4TRLLRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRLLRR : a4TRLLRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRLLR : a4TRLLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRLLR
    exact E19B.Tree.all_node_of ha4TRLLRL (by decide +kernel) ha4TRLLRR
  have ha4TRLL : a4TRLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRLL
    exact E19B.Tree.all_node_of ha4TRLLL (by decide +kernel) ha4TRLLR
  have ha4TRLRLL : a4TRLRLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRLRLR : a4TRLRLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRLRL : a4TRLRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRLRL
    exact E19B.Tree.all_node_of ha4TRLRLL (by decide +kernel) ha4TRLRLR
  have ha4TRLRRL : a4TRLRRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRLRRR : a4TRLRRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRLRR : a4TRLRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRLRR
    exact E19B.Tree.all_node_of ha4TRLRRL (by decide +kernel) ha4TRLRRR
  have ha4TRLR : a4TRLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRLR
    exact E19B.Tree.all_node_of ha4TRLRL (by decide +kernel) ha4TRLRR
  have ha4TRL : a4TRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRL
    exact E19B.Tree.all_node_of ha4TRLL (by decide +kernel) ha4TRLR
  have ha4TRRLLL : a4TRRLLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRRLLR : a4TRRLLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRRLL : a4TRRLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRRLL
    exact E19B.Tree.all_node_of ha4TRRLLL (by decide +kernel) ha4TRRLLR
  have ha4TRRLRL : a4TRRLRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRRLRR : a4TRRLRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRRLR : a4TRRLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRRLR
    exact E19B.Tree.all_node_of ha4TRRLRL (by decide +kernel) ha4TRRLRR
  have ha4TRRL : a4TRRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRRL
    exact E19B.Tree.all_node_of ha4TRRLL (by decide +kernel) ha4TRRLR
  have ha4TRRRLL : a4TRRRLL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRRRLR : a4TRRRLR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRRRL : a4TRRRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRRRL
    exact E19B.Tree.all_node_of ha4TRRRLL (by decide +kernel) ha4TRRRLR
  have ha4TRRRRL : a4TRRRRL.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRRRRR : a4TRRRRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by decide +kernel
  have ha4TRRRR : a4TRRRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRRRR
    exact E19B.Tree.all_node_of ha4TRRRRL (by decide +kernel) ha4TRRRRR
  have ha4TRRR : a4TRRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRRR
    exact E19B.Tree.all_node_of ha4TRRRL (by decide +kernel) ha4TRRRR
  have ha4TRR : a4TRR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TRR
    exact E19B.Tree.all_node_of ha4TRRL (by decide +kernel) ha4TRRR
  have ha4TR : a4TR.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4TR
    exact E19B.Tree.all_node_of ha4TRL (by decide +kernel) ha4TRR
  have ha4T : a4T.all (E19C.rowD 12 6 3 2 4096 4096 2 a4T) = true := by
    unfold a4T
    exact E19B.Tree.all_node_of ha4TL (by decide +kernel) ha4TR
  exact ha4T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a4pre : a4pre.all (E19C.preQ 12 3 4 [0,11,2,2] a4pre a4T) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_a4start : E19C.startP 12 6 a4pre a4start = true := by
  decide +kernel


private theorem inter_single {n : ℕ} {L : Finset (Finset (Fin n))} {b l : Finset (Fin n)}
    {x : Fin n} (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1) (hl : l ∈ L) (hb : b ∈ L)
    (ne : l ≠ b) (xl : x ∈ l) (xb : x ∈ b) : l ∩ b = {x} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl, xb⟩))
    (by rw [Finset.card_singleton]; exact hlin l hl b hb ne)).symm

private theorem free_ne {n : ℕ} {b g l : Finset (Fin n)} {y : Fin n}
    (dg : Disjoint g b) (h : l ∩ b = {y}) : g ≠ l := by
  rintro rfl
  have : y ∈ g ∩ b := by rw [h]; exact Finset.mem_singleton_self y
  exact Finset.disjoint_left.mp dg (Finset.mem_inter.mp this).1 (Finset.mem_inter.mp this).2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro L b hb hcard hle hsize hlin _hcov hs hB hf
  classical
  have only : ∀ A ∈ L, 3 ≤ A.card → A.card = 6 → A = b := fun A hA _ hc => by
    by_contra h
    have := hle A hA h
    omega
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 6 2 4096 4096 2 (L.filter fun A => 3 ≤ A.card) :=
    E19C.Dset_of L b only
      (fun x hx S hS => le_trans (Finset.card_le_card fun a ha => Finset.mem_filter.mpr (hS a ha))
        (hs x hx))
      (fun S _ => E19C.card_le_big (by norm_num) S)
      (fun T _ => E19C.card_le_n (by norm_num) T)
  obtain ⟨x1, bx1, hx1⟩ := hB
  obtain ⟨l1, hl1, l2, hl2, ne_l1_l2⟩ := Finset.one_lt_card.mp (by omega :
    1 < (L.filter fun a => x1 ∈ a ∧ a.card = 3).card)
  obtain ⟨hLl1, xl1, cl1⟩ := Finset.mem_filter.mp hl1
  obtain ⟨hLl2, xl2, cl2⟩ := Finset.mem_filter.mp hl2
  obtain ⟨g1, hg1, g2, hg2, ne_g1_g2⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hLg1, dg1, cg1⟩ := Finset.mem_filter.mp hg1
  obtain ⟨hLg2, dg2, cg2⟩ := Finset.mem_filter.mp hg2
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have il1 := inter_single hlin hLl1 hb (Ne.symm bl1) xl1 bx1
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have il2 := inter_single hlin hLl2 hb (Ne.symm bl2) xl2 bx1
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have bg2 : b ≠ g2 := fun h => by subst h; omega
  have e_g1_l1 := free_ne dg1 il1
  have e_g1_l2 := free_ne dg1 il2
  have e_g2_l1 := free_ne dg2 il1
  have e_g2_l2 := free_ne dg2 il2
  have wsnd : [b, l1, l2, g1, g2].Nodup := by
    simp [List.nodup_cons, e_g1_l1, e_g1_l2, e_g2_l1, e_g2_l2, ne_l1_l2, ne_g1_g2, bl1, bl2, bg1, bg2, Ne.symm e_g1_l1, Ne.symm e_g1_l2, Ne.symm e_g2_l1, Ne.symm e_g2_l2, Ne.symm ne_l1_l2, Ne.symm ne_g1_g2, Ne.symm bl1, Ne.symm bl2, Ne.symm bg1, Ne.symm bg2]
  refine E19C.solveW (by norm_num) (by norm_num) chk_a4pre chk_a4start chk_a4T L hsize hlin
    b hb hcard (by norm_num) rest hD [l1, l2, g1, g2] rfl (by norm_num) ?_ wsnd ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show l1.card = 3 ∧ (l1 ∩ b).card = 1
      rw [il1, Finset.card_singleton]; exact ⟨cl1, rfl⟩
    | 1, _ =>
      show l2.card = 3 ∧ l2 ∩ b = l1 ∩ b
      rw [il1, il2]; exact ⟨cl2, rfl⟩
    | 2, _ =>
      show g1.card = 3 ∧ Disjoint g1 b
      exact ⟨cg1, dg1⟩
    | 3, _ =>
      show g2.card = 3 ∧ Disjoint g2 b
      exact ⟨cg2, dg2⟩
