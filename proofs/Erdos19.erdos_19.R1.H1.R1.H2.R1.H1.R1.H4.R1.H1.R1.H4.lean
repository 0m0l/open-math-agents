import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1

/-!
Step H4 of reduction Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1: a complete linear space on
11 points with one 5-point line `b`, all other lines of at most 3 points, every point of `b` on at
most two 3-point lines and one on exactly two, and at least two 3-point lines missing `b`, has a
proper colouring of its intersecting lines with 11 colours.

Proof by an exhaustive certificate, as in Hindman's theorem (N. Hindman, Canadian Journal of
Mathematics 33 (1981), 563–570, doi:10.4153/CJM-1981-046-9). The catalog/colouring machinery
(`E19Catalog`, `E19Mask`, `E19Cert`) is reused from the merged proof
proofs/Erdos19.erdos_19.variants.lt_ten.lean (credit @zarnab222-dev, lefttosolve2/open-math-agents
PR #1617); `E19B` (packed rows in a Braun tree, pruned candidate search) is as in the H2 and H3
steps of the parent reduction. New here (`E19C`): a class-restricted catalog. The class is cut out
by a part closed under subfamilies (at most two 3-point lines through a point of `b`), checked on
every candidate (`E19C.okD`), and a part closed under adding lines (two 3-point lines through one
point of `b`, two 3-point lines missing `b`), reached by four witness lines added first in a fixed
role order (`E19C.pre_chain`). Each catalog row is checked by the kernel (`decide +kernel`); the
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

theorem card_le_big {n : ℕ} (hn : n ≤ 12) (S : Finset (Finset (Fin n))) : S.card ≤ 4096 := by
  have h1 := Finset.card_le_univ S
  rw [Fintype.card_finset, Fintype.card_fin] at h1
  have h2 : 2 ^ n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
  omega

end E19C

private abbrev h4N := E19B.Tree.node

private abbrev h4Z := E19B.Tree.leaf

private abbrev h4U := E19B.unpack 11 10

set_option maxRecDepth 100000 in
private def h4TLLLLL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0xc4a2a68c028a4a8cea06842c264112eca6842131250987653421099c98680a81085812283083045106403e04a) h4Z)
 (h4U 0x30a922bb1902a33b2a38b01a09091844b3aa190837aa2225d94d0841ca50912eca86420eba24c8160210b022883045806803e069) h4Z)
 (h4U 0x23a43132a1993aa11b3aba2b190080884bac3190a02ac90a5d619040c92a482f30ac684208918889765321404b0c13cc2b210819e6605da560d048114150ed2b082640a50a4769584102342450b42cb9a1082161a1a165d00c48ee0c3822884c0844c814814403e148) (h4N h4Z
 (h4U 0x11588dc55515a101d18e1c048d8c841a5e1480c51fc850d30ea24086f4c2496875314027061144bb298a014662925e194c810631144f0d2a684211a068e0130144244460640a112103e0c9) h4Z))
 (h4U 0x3a32893a2b31a23399282bb0aa198091084c33a9218091508a619d490c408a84330eca864206e302987654320137180b2c4b921881c4381a5e14d0840a81912d0ea64820540c49876543210270614c3b2a190093830625d9504c80c614512eca82604630a19867543120318314c33aa188118c18720580520890a812803e1a7) (h4N (h4N (h4N h4Z
 (h4U 0x3b18a392b00b1aa32a909a219083b4c2891a04d7086259d508c066e18930eca48063370c298765431029b060e80a80c05282243104885806803e08a) h4Z)
 (h4U 0x2ca4c0e248a846ee8ccea608a22460f30ca6284105b10798653142081d843cc3298a1042ec0a61d950c84219444f12ca624810d188d0150210a412483085806803e0a9) h4Z)
 (h4U 0xaeca8686caa8c26e4a904e2c0462240130cea62840cda449786542130631214b3c2a0901b16905ea158c90413924914eac864028192187965431204e45443cb2a09182ac289e29590048d2a14330eca86240a50689876542310470324c3b2a109821618a61d950c481090c3882814848a0c21481c003e188) (h4N h4Z
 (h4U 0x32aa2a39a1b1322ab20901811888543ab1900a49c605d9624c9006460c94ad304608323062865a93401290c30e01a0930218320504920a80a803e08a) h4Z)))
 (h4U 0x4aed02a8ea6cac648e0ec24a8640824620cf12a46280422246789523410211113b4c2918a0108491da6148d04084244cb30e806424c8e08976543210254643c4b2a11880ec311e2595084c07618530eca82640400c1976852143018c544bb42918a00b82925da148d0405c144f30ca42860318687986523140170323cc3291a080b818b40540842c212819003e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x31a0b118baa239b3b1812aa0990844b3a91a084a0c1261d94c850250604ed30a682413430198765214309ac60e80a81085282283104c05106403e08a) h4Z)
 (h4U 0x28aa312bb1a2aba099a391a0101088453ab190a040648aa595d0c40a022430f4ca86420fc0c486975321407d461434ba9a0093783065e194d0481c70c530eca68402dc861c0544250448680a411218803e0e9) h4Z)
 (h4U 0xcea264caa84ce6a80e6c28a680624240d0f2a426089bc2289675143203ea10cc3b298a102e4512619d4c85017828530cea82046b5941879654201361450cb3c2a091830e18a59e15008c56d0c3902c0310504890940d003e108) (h4N h4Z
 (h4U 0x32b918b3ab32290398aa98209219083b44a9081a4430925e194904c20f8432f0ca846211b8c487965431208f06144bb29a100c5a30661d94d08423b0c912cea6804318061d0150182248460640910a803e0e9) h4Z))
 (h4U 0x62eccae648e4ac8a60c26e8a0842264130cea8642078b0467895214303f980cc33aa19081e0912619d50c840f7484d30ea4682080a419876542310418524c33aa1188208192619d4904c1050c5a02a0421460608940c803e108) (h4N (h4N (h4N h4Z
 (h4U 0xa933b13b1aa33aa01a909a09044b3a91a084e62c320580842c09442242884a06086203e02b) h4Z)
 (h4U 0x2b9309322b3a118210baa018ab18903b54aa1890450382619d4d0481ba1a112eca86240dd0c8987654321072c614c3b2a1908422305e25950c482041450ed2a6824102062d0150210b024888a0c213003e0e9) h4Z)
 (h4U 0x20551821c81d9119d45d58d4c850c841da61450c81a584330cea62840d7244976854023168520c4bb2a1890334621e6195084c1ae30512eca86240c518168795341205f46443b4a98a1030c312259d504c817a183a02a03104504905806203e128) (h4N h4Z
 (h4U 0x118d55cd9909405915080504d48c21e5950c8425a148f2d0a486212c864986753214096831640b0108582282450520980d003e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLLLLR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x29232a2b9b32833a1281890989204bc32a19084b45225e194d0842482852d0ea4862133141968754123098c3170098108541250448610980a803e08a) h4Z)
 (h4U 0x28cea46c8ac2ae0ec68a804682624130cea68240f0a4469875214307a120c3cb2a19083da2921e5950c481ef1450ed2a86420e2064e0130210a90450620a113003e0a9) h4Z)
 (h4U 0x1c519498d95d018d1d49950d40c850842a19d50840d621a150cea48206b10c8a86752130459c624d32b988122d22c26995c4c09169151882a04827009089206103e0a8) (h4N h4Z
 (h4U 0x50dd98811859d1594d514850cc841a5e148c05224848f2d0a482610342179685423108f4a23cb42a109848050a619d4d0086332832f0ca860431f8a1e01301422504446209806803e0c9) h4Z))
 (h4U 0x5674134625345665470865717340231120687951204335e1244b3a9a08114b08a259d4d0480a584330eca846206b2449876542310279214c3b2a118093c90625d94d0840d229112eca86240521428976543102290a0c3cb2a18901ca28a1e5950c408e5142f30ca648206a0649876543120288314c3b2a1881144187804c05208a0c213003e1c7) (h4N (h4N (h4N h4Z
 (h4U 0x33a110b2031a1b28099aa291084c3b2a19084e628b20580842c09482282904c06086403e02b) h4Z)
 (h4U 0x25476745265754256734630112143078965324107b5483c34a89920418a065e1950c841ec2912d0ea2648104941e0130210a42448610980a803e089) h4Z)
 (h4U 0x9932b20b2b9832398b0aaa18229189054b3a82109b58322a55d80508d5418952aec02486aa0c29a657402136b0584d2b388211aa82926959c4090d54145882a04817009409406103e0c8) (h4N h4Z
 (h4U 0x6125653456016342540431232510987654321095051640b01085812882904c06086403e02a) h4Z)))
 (h4U 0xc862a86e870c46b02e88c2ac64ea40042130eca8642065e04987654312032f014c3b2a1881197806615d8d08408328930aec6824041942985763410220ca0cc2b3a19081924926159d0c480c924530ace86204649219587634210324624ac3b1a09019230a561d8d0408c91832b0ce86420418a4958674312020c514ac33a1881106286884888c0e012822803e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x39b2112a09b32ba2a0ab2199108640b00c21482212a0488640a403e00a) h4Z)
 (h4U 0x11d4950591858d5589190c0c48c0841a25d490c4210904d12ea48603084819a76542310791814d3b2a1180bc8c059626908c41e40c4cb13484602f2061c4144222284490700940b003e0c9) h4Z)
 (h4U 0xa4e68ca8e4c2c8e40c6b084602642a80d30ea862047dc2269875431203ee10cc3b29a10833248a61d94d0805992432f0ca68240bc0a297865341025e050cbb42a18902f018a5da150c409780c3c0260290490890c415003e108) (h4N h4Z
 (h4U 0x1d95190951585590e0dc4804c8c840261d94d0841f524530eca68402fa92196875234107d4514b43a91a00bea2865da1508c41f50c52ed0a84602fa861c4142242450620a21221c003e0c9) h4Z))
 (h4U 0x2ace0c6ea8a46d00c28eae8a48622640d12ea4628093b1068975421304a184344baa1890270c0a25d948d0413b46130eca864209ea227896512340500c83c4b2a091828262261d950c8413f161a02a04214824906106803e108) (h4N (h4N (h4N h4Z
 (h4U 0x9d14c51cd8919584d494850c3804c0508941111882884845806803e00b) h4Z)
 (h4U 0x11d8495d0d80959950cdd4c14850841da254c0851bd850d12ea24086f2c249867531204822114bc32a189046c2a225d94c90422d1490ed2a8640318868d0150184244460640908c203e0c9) h4Z)
 (h4U 0x20aba1b0bab02b2231ab18191290884c3b2a190836ec09da6150c841bd60330cea84620e1864c8160210a84450520980c203e069) (h4N h4Z
 (h4U 0x19485c59d095951c8d80d150c44825e194d0842592850d2ea426812f941879652431094031640b01085882884484a0620b003e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLLLL : E19B.Tree :=
  h4N h4TLLLLL (h4U 0x2108d9d95081951cd861566108d09d804c48219e54410c839850cf12a2408612c2467895124030961133c4a8921804b086619d50c8404848930cea8624024242986754310212120c4bb2a11880ae49225d95084c05724512eca842062b9217589604321160703c4b29a10806e32261d950c8402818930eca86240140c298765431020a060c4bb2a19080a22a21e59508c404f1490f2ca84260278a2879654210313c50c4bb2a19080701a2619d508c40260c930cea8426013062986754210309830e80a80c211819003e2e6) h4TLLLLR

set_option maxRecDepth 100000 in
private def h4TLLLRL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x461265315740125744035422163089765124309a052640b01085412302884a06086203e02a) h4Z)
 (h4U 0x86aca4eac68ca86ec486a20402642130eca86420ee601798a62341076ca22d34ba18903b4505625a88c501db1450d4f286420ed0a1a0530218320508940c406803e0a9) h4Z)
 (h4U 0xb9aab921b12ba020abb1a2a3010990833c4a9a1082ca9419e2550c84165490d30ae42860b39a067895342104c8c833c4aa19082646219e2550c8413330930eca48620b313098765423105989444b3a921882c62c2259d508c4163151a02a04216028886106403e148) (h4N h4Z
 (h4U 0x47631270746657334554524631210786951234073a10cc33a9920846e511e1a54d040a2a2830d2ea682051f0a1e01301442504486409406203e089) h4Z))
 (h4U 0x1909550d9950c8dd511d84a14dc404c84025e1950c840d891130eca862405fc8298765431022fe40d3b42a11881b0912a19d504c80bf48550cea826045fa418a7654321025091453b2a19009284865e958d08406a150f12ac64820648a48a7654231019c51453b2a11808ce286a1658d0840c90d10eb4c64820350649a6754321019c314d33aa19008ce187105048a0c21481c003e207) (h4N (h4N (h4N h4Z
 (h4U 0x931a329230aab1a82188119083c352920984e218b01520921111822c0450620a80a103e02b) h4Z)
 (h4U 0x1ba8a9a313bb09a82ba328120a189044bb2a11883dec425e1950c841f0604cf12a624810030198765432107b9284c3b2a19083d8909a61d48c50215482d12ea268410d862d0150210a243084a0640b003e0e9) h4Z)
 (h4U 0xb1aab24389923b033a29aba9021889044b3a89a102a4c41e1a54490c15561130eca86420b330189675134204192844b3a8a11828e91261d950c8413d48312cea26840a21909768513420518c44c3b2a190834860661d950c841a5161a02a04214444906106803e148) (h4N h4Z
 (h4U 0x595191494984d1518cc108408c42259d4d048252284f4d2a4860323941968572431094450e04a4122228308580888c806403e06a) h4Z)))
 (h4U 0x122b8b32ba2c188329239929b439810a08433ca908218d30919e61484c105c844cf30a426802e42197865423102bd224bc32a118814690a5e19508c04a348312eca862404f922897654310227c90c3cb2a189017a28a1e5950c408bd142cf12a64820540649768542130270314bb42a1081938187405406208a0c20d003e1a7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x105c944d95d1989191c0d49044c81da6150c842554a0ed30a8642133a4476985432109a8c4680a8108580a222483085806803e06a) h4Z)
 (h4U 0x1339a01a939ab0a323aa988231099044b3a90a183d2c22259d484d020b44930eca6842107070c8160210a90288488608a803e069) h4Z)
 (h4U 0x3b290ba310309b39aaa31aa1a28910844bb290821a67091a1e550c4090e844d0f2a8624087421967852341064d124b3c29a10832488a59e14d080592442d0f2a86420c89426879543201644a0bc4b2a18902fc289e25950c4097e143902c03085204c06206803e148) (h4N h4Z
 (h4U 0x4176202576140436645535142321098675314208f98244bb29900a47cc05da254d040a3e190cf30a604831f0c2c81601482222a04a05206103e089) h4Z))
 (h4U 0x10d5994d0d91550d5099dcd8884004841a255d00c492d8434f2ac846209628497a56420314a940cd33a9a108228522699d5084c11c28534cea8640284941587693412041c344352ba0990240192a61d50c840e90c3822824c0640940c80a203e128) (h4N (h4N (h4N h4Z
 (h4U 0xa31a30b9232a9b102a9988a1044bb2a19084ec92340540842c09181842503045106403e02b) h4Z)
 (h4U 0x1d19514858dd1d8150951cc48188c42a1d94c9006290c950eca6408314862c4150240b804824a0640b003e049) h4Z)
 (h4U 0x2a18bb2b21939b3aba33b229810a1908453ab19082363242a55d8d0049a390952aec68204d1c829a576231046c52444bab2180934691225d590c409a3485882a03802423045407003e0c8) (h4N h4Z
 (h4U 0x991415198d51c99114c048454c8261d950c8425d46130eca8642130a28987654321098898640b01085812842903045106403e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLLLRR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x1267031646505626455344221130987654321099181640b01085422302884a06086203e02a) h4Z)
 (h4U 0x14518095d8d50c509911d4c0858944261d950c841fc46130eca86420fda2898765432107e89844b3aa118837a2c225d9490c41f915130eca86420f38a2c8160210b025085206086403e0c9) h4Z)
 (h4U 0x15c911c58858c1915d88de0d4c0549041da614d0840fe4a0ed30a864207f2487698543210465223b4c29a108268641da6150c8413431130eca68420b00b09876543210580544c3b29a1082cc1c261d950c841660d1a02a0421602888920c203e128) (h4N h4Z
 (h4U 0x1589d0c859119d41d948d8054d0c841e61950c805ef844f30ca86420f7c219876543210900614c3b2a1900c8030661d950c842390c530eca864031c861d0150184244460640920a803e0c9) h4Z))
 (h4U 0x3a3299329abc2b23908439231aa082190834bc2890219b3092259d4d0408c084512cea6824060421986753421036ca444bb2a099016450a25d9504c08b2282af14c08642738e09786534210308644c3b2a118816e3125e195084c0b91852f0ca842065c8c19786542310398524bc32a10981ca28a5e1950840ce514330cea648206a8649867543210304314c33aa190098218720580608a411413003e227) (h4N (h4N (h4N h4Z
 (h4U 0x22b2291932a1aa18831181208844b3a91a084e818b01520909121822c0460620a80a103e02b) h4Z)
 (h4U 0x43265673467325076324505141312076a954312088c704c3b2a19083bc31261d950c841f318530eca864210e8c19786523410718523cc32a10983de289e5a14c9041c60c92ed0a48260f7862d0150210b024908c0c812803e109) h4Z)
 (h4U 0x6190901c56199d1915cd9550c084c8425da14d0481286212ed0a862409430897685431206a5824b3c28a19023694259e1504c811b49112cea486209e23089675423104f1144c33a992083602c2619d48d041b0151a02a04213024886106403e128) (h4N h4Z
 (h4U 0x1364054654637166272051324310986754321092cc4680a81085812442483045806803e02a) h4Z)))
 (h4U 0xeca46853028eca68ec0ca4f0ca602684212ed0a4208631c24976852140318e114bb4290a180c70865e194d0840d64492f0ca682406b222978653410235910bcc329a10816e491e6194d0480b7244f30ca682045b921879653421034c6243cb29a0901a630a1e594d0408d3182f12ca684205406478965341202a0313c4b29a08115018740540610940c80a803e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x2ce84c26caece4aa8a6486824212f0ca426812442176985423109bc30f00980a2122230320520920a203e04a) h4Z)
 (h4U 0x751250173624765346545403231120987651234073d884c3b2a09183ecc2261d95048c21746130eca864210c0b0c8160210a842884886086803e089) h4Z)
 (h4U 0x14c9c599549c58d501d88dcc900c85042259d4c50091d84512cea628408ec219867532410654a244b3aa18902e450a259d50c409722830f2ca86240d00a2879654310268050cb3c29a10832018a59e14d0805900c3902c0308520890980c803e128) (h4N h4Z
 (h4U 0x3726626565430436455014131220986754231092032640b0108581284450520980c203e02a) h4Z))
 (h4U 0xc86ee6caac82c24884e6a86420a40620f30ca846208a44479865432013b220d44ab219082288a2a255908c04ec44314eca864208a1488a765423013b0a0cbd2b211882282925e9590c804ec14384290488608b00c806203e108) (h4N (h4N h4Z
 (h4U 0x1657326537526403567634013224109867524301846113b44a9218839508625d950804e2c14330cea8042716061c8160180a90448540940c203e089) h4Z)
 (h4U 0x74616754217643505264530221431098765432106e98233c4a90a18398c0661d9508c41ce14912cea64820e6864c8160210a82460508940c803e089) (h4N h4Z
 (h4U 0xa8c26ac4ae02cac48a064842286130eca6842132130896752431095058640b01085812844505106086203e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLLLR : E19B.Tree :=
  h4N h4TLLLRL (h4U 0x5d581499cd949d01851dcd590d50c844821a5d4904c0656210d2ea8426032b0886975431201a58143cb28a1180dca421e595048c06e51130eca486203593098765423101ac9444bb2a19080d848a25d94d08406d16112eca86420368a889765342101bc3844bb2a19080de1a320580842890a08c203e187) h4TLLLRR

set_option maxRecDepth 100000 in
private def h4TLLL : E19B.Tree :=
  h4N h4TLLLL (h4U 0x2850eca90ee86ca40ca486e4910eca60242112cea2086419c2869875120430c21234c3a89201861089a61d4490c0308432ed0a84620242449768542130121214bb42a1081890905625d8050c84b34130eca84620231849876542130118c14c3b2a108188c60661d9508c402c24930eca842601612298765421030b090cbc329a10806c2a21a5d508c40211490d2ea84260108a2869754210308450cb3c2a19080761a219e5508c40220c90cf2a8426011062867954210308830e80a80c21180d003e2c6) h4TLLLR

set_option maxRecDepth 100000 in
private def h4TLLRLL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x15c95515904d51919c900c8c04842a1d9484d02581452f0ca64803218a19a6752431092430e08a4121228310580890c414203e06a) h4Z)
 (h4U 0x541443566432375247165320105210a96573140274c924d32ba08193a248a69d590480dbc2430f4ca68204e88c886a753102470860d343aa190837e1a25d618c5081c80c930eca84026da061c0342250442680a111819003e109) h4Z)
 (h4U 0x2a389b3b2a11b2a22b91ba8b181010884bc2b1a1082b98125e158d04815bc052f0ac68204ade019a78534120528a14d3c29a0812945059e960d04814a144cf4b068204a50a1a9685423104bc32344d39a0901ea189a269cd0408f50c342260430640a212818403e148) (h4N h4Z
 (h4U 0x145c8d9c99595d01d4858c104d0c841da2548c4120d8452f0ca46820e342198765421308f46143cb29a108466306259d4904c2390c530eca6820515861d0150181248460640940a403e0c9) h4Z))
 (h4U 0x38ab2980b23c01933b21bab2c2a12188903b4c28a118118c41da615048c08c610ed30a8624046b0478965143201bd283c4b2a09900de921e25950c840ca48530eca6824061a30987654312030d144b3c28a11817664259e15048c0bb3112cf0a862406b9849876534210380584c3b2a19081c02a3405408424886086403e1a7) (h4N (h4N (h4N h4Z
 (h4U 0x19d591551518d8d04c080c8844302510941121a0288460610910c103e00b) h4Z)
 (h4U 0x30aa229b9b2292bb1ba8b19020108854bb2921883f051269d94d0805ea2830f2ac48260fc0a287a56340217a850d2b3c1920838e1925961cc8501c70c530eca86420db061c1140a60430640a112818803e0e9) h4Z)
 (h4U 0x28caac70e864c2e0cea88a6a40628240ed30a28640aeb10769854321058d813c4b28a11827e941e6194904c19e4892ed0a286409d1909678541320690c443b4aa118827860a25d94c4901a6161a02a04214504906086203e108) (h4N h4Z
 (h4U 0x2c8aa68cec2ca0ac8e064424826130eca8642124302768954231092d80e80a81085242243084c0610a803e04a) h4Z)))
 (h4U 0x614262417358743036746435257053211086975241301e988434baa10980f4c221a5d50c480866054f0ac206485e2a09687514230175484b43aa09180baa225a1d50c4806850930eca6842035a3098765432101ad144c33aa190816a88a619d4d0840bb16130cea864205d8a898675342102cc384c33aa19081661a320580842504920c203e1c7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xb19310abb2133ab2a02a1a08990620b01141a02882423105806803e00a) h4Z)
 (h4U 0x31676257345654207164540213213098765431208218244b3aa189041629261d94c8502090c930eca6482105062c8160210a82450520980c103e089) h4Z)
 (h4U 0x108dd5950d5c411955d8dda0804c849021da54c085130850d30ea624087c42269785421303ae10c4bb2990a031248a61d950c085802430f2ca64280b90a297865430215ac50cbb429a1083101a259e150480d770c3c0260290484890c415003e128) (h4N h4Z
 (h4U 0x30a391c18b1ab23aa1abb281208990543b29920844724229d590c8062090514eac8640314c81c41501c02442423205207003e069) h4Z))
 (h4U 0x98d5c55140c5d9949d90d0d41048c4821da55084c11e4610ed2a482608f228987653241044ca84c3b291a082265225e1950c84115282f2d0a842607b93079685241303dc9433c4aa109823a2c19e254904c11d151902c0421608a086206203e128) (h4N (h4N (h4N h4Z
 (h4U 0x5724566446236753012141352087965123409d4614c3b2909a04ec30720580842c21482242884885407003e04b) h4Z)
 (h4U 0x2ec860c8aec8a66e84cea40624a280ed30a8642109a5076985432108552444b3a91a0844e8c1da6150c8421a320ed30a8642112984d0150210b012443085406403e0a9) h4Z)
 (h4U 0x64527403568251328476265510343210697851342053d8834bc289a102aac21a61d450c814e60930eca86420b1b0169875143205152834c3a89a1028e92225d9490c419e48312cea46820d2a306978513420634c833cc289218338612619d48d041b0303a02a04212443085406403e168) (h4N h4Z
 (h4U 0x4aa6a8ac644a6ce68c06284820210f2ca468212b8a4a76953214095c31620a2120a24308520910e012103e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLLRLR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x24ce8c4e8c0a8c6caa608a24624112eca4682132250897654321097922680a81085812283204906086203e04a) h4Z)
 (h4U 0xce48e6a8c8ea0ac4e6a860624228412ed0a48260fa22887695124306ed123cb42892183744919e614508c1f3150cf12a24860db8a4c8160210b105045206806203e0a9) h4Z)
 (h4U 0x54743656424736138425651713020210a8675431204e5215433aa1881272905e61588d0415c30912eca68240a1982897653410250cc0bb4ac1920822c291da5610c4810b144ed2b086204858a168597243104583233acc1a0901f21899d660d0408f90c3812884c0850c814814803e168) (h4N h4Z
 (h4U 0x1d5189d818dd9d05895504c90d4841e5a1508c05ee844f2d0a84620f742198675342108f0a14c33a9a100c785065e194d08423b1452f0ca684031d8a1e01301422484606409406403e0c9) h4Z))
 (h4U 0x15099c91591ccd9511e0c4a14984c04408225d94c9040d888912eca8264053442897654130229a20d3cab1a1081b08a29e5590c480a64454f2ac86204532217a86534210360a43d432a189014c509ea1950c408a6283314ac648206c0a498a5641320298514c52b2098114c285e25590c840810d134eac846204086498765432101dc314c3b2a19008ee18708520910c116019003e207) (h4N (h4N (h4N h4Z
 (h4U 0x1848d0814d85915011454c8c84320580842c09442302903045106403e00b) h4Z)
 (h4U 0x2ca6c0a6e268a4ce8acc640882462112cea24860e0b1089675413207a18444b3a98a104128c2259d504c822444930eca684210f070c8160210a82288488608a803e0a9) h4Z)
 (h4U 0x6754324637614675065385270132124069875120434561234bc28a181227089a5e1450c811384330eca84620d69249867543210624914c33aa1900b124865e19508c41951492d0ea86420b90a296875432015c850c33caa189031018a19e550c409880c3c02602884888c0c814803e168) (h4N h4Z
 (h4U 0x3c3a2a120b1b22a3ab01a911880853cb29a10848c2921e5950c482461454ed2a8642123064876953412091831620a0922228302520920e012103e08a) h4Z)))
 (h4U 0x95d095d84d45d9d08e0211598d00c5084219e94c8410d14c0ed30a486203425076985423101a1243b4c2a19080d0912259d490c409746112cea846204ba28896754321025d123b4c292188124641da61508c4092310ed30a8642049184896752431021c5844b3aa118810e2a2259d50c8408714930eca48620468709876542310234344c3b2a190811a19340540842c04910c203e207) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x19c944d50998414d8d410c85450821da550c80665844d30ea8642127c2197685420319b831700980a2120a24304540940b003e06a) h4Z)
 (h4U 0x1c991d95188540d950d55040cc9084225d9490c41e64a112eca84620f32489876524310854984c3b2a118842a4a2259d490c421416112cea846210a0a8d0150210b024486106086203e0c9) h4Z)
 (h4U 0xac1a2990b3c2bb2281a3b328121889043b4a8a190298c4219e548d041506110ed2a28640b2302a75861430268d304bb4289a101fe94259e15048c0fe4910ed2a842609a24498675432104ed184c3b2a190833a88a61d94d0841a20e1a02a0421302490610a803e148) (h4N h4Z
 (h4U 0x2628aec484acc86ca6a8040642210d2ae46803220a496a582304190c51608a0930218320520908c406103e04a) h4Z))
 (h4U 0x191454d9d9c4d010dd54c991880d0484261d950c8412e608cf12a428609a3019867534210438c84c33aa18901e0612619d50c840f73052cf0a648208d1819876542310510523cc32a109828c28a619d508c41480c9a02a04214848c0940c803e128) (h4N (h4N (h4N h4Z
 (h4U 0x624c6cc2caa808aa28644621902c0421604a41141482603045106403e00c) h4Z)
 (h4U 0xe68c2e40e6ccea6c6aa8a42868420d2f0a2406905424796853214070e10c4b3a9218846e511e1a550c40a2d2830d2ea68025180a1e01301422484606409406203e0a9) h4Z)
 (h4U 0x1515185d5458c95d0dd0d8c08480502299d4c5009bc28914eca80462e114296a57341206f0544bd2b21009b8428655a1cd0409b40d14caf062840da064c2148242441610b011119003e0c9) (h4N h4Z
 (h4U 0xa84ce4caca6808ac8a062826244130eca48621250a4896754231092832680a8108581248460640940c203e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLLRL : E19B.Tree :=
  h4N h4TLLRLL (h4U 0xc48e906c2eec4b08cea6402ecaa86406242152eca842062d320987654321007d844c3b2a118803ec1261d95084c01f604ed30a864201a30167895214300691433c4a920980348919e25490c401a444ed30a428600d1287698524130068923b4c292188034489daa550840c5a1c0ed30a864200f8c8769854231007c623b4c2a109803e30a61d950c8403418312cea428600d0a889675241300685244b3a9218803428a61d94850c01a0d130eca482600d064987652431006831680a810852819003e2c6) h4TLLRLR

set_option maxRecDepth 100000 in
private def h4TLLRRL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0xc246a68c4ce0ac28a808a422664130eca864213030298765213409a452640b01085442302884a06086203e04a) h4Z)
 (h4U 0x15151c8951d149918dd8d40c484c04219e54c8501eb4854cf0a86240f5241596782413076c91453ab21900b68485a255c90c41e4148cb4f068204ed0a1c4142241450608a40e006803e0c9) h4Z)
 (h4U 0xa2e8ac2e8a6cce64804ecaa66044822112cea684208ea9089675432103e942343ca89a1026ea0661d950c8411d29130eca684207d14486975314204dca0c3cb29a1082d0291e1a550c841680c9902c04216048a0980c203e108) (h4N h4Z
 (h4U 0x655456312465653481347041223100a86754031280892543b2a0118b8448aa1d950084dea2432d0ea86043010a897865420317a8514bc32a1009b842869da150c049d10d12cf0a80642e8864c4144242441610a41211c003e109) h4Z))
 (h4U 0xe4c8a6e2c6caf00c864e64aca86028a42150eca8426067c50a87652413033e24543b290a1819f112a5d94c8500d188530cea620485e0d098675130242f0644c33a88192178312259d48410cda18512ace84206720b089567241033905444ab390a019c829310580680a049106103e167) (h4N (h4N (h4N h4Z
 (h4U 0x51941195d98c590c08488d054320580842c09421482483045407003e00b) h4Z)
 (h4U 0x4ae28ecaa82cac60ec84a608426240d0f2a682410f2819876524310714a84bc3291a083885221a5d4d048207282f0d2a248610f862c8160210b02460490620a803e0a9) h4Z)
 (h4U 0x82a8c6e824a82e6c82e6ec4a6a4004212ed0a86420ae144976854321056ca14bb42a1900ab65065d960d0841aa2492ecb068420ab122976583420155890cb3c2a190835431259e150c841561852cf0a86402ab0c19675834210570524b3ac1a1082b628a59d60d08055b143812884888c0e012822803e188) (h4N h4Z
 (h4U 0x2293093232a1830aaa018aa18910680a8108581244450610980c203e00a) h4Z)))
 (h4U 0x190555a09d099c4d5cd0815d90d8c085041da6150c48088608ed30a864204430269785124302d9483c34a918a00daa11e1a548d0406d5052d0ea428605b14887965321401b4a243cb2992080da50a619d48c500c314930cea46820618a2897653214030c3244bb29920818618b205808428a0980c103e187) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xce4a2c2ae0e8c4c6a684a826420ed30a682413442176985340129b060e80a80c05282283104c05106403e04a) h4Z)
 (h4U 0x195c858d6181499d9d49140c50904c261d94d0481e050930eca68240fa28269785324107ed40cbc32992083862925e195084c1ee14512cea4862107864e0130210a50450620a113003e0c9) h4Z)
 (h4U 0x19d4c919c4951c91941d0d94c0550c8425e194c9005558452f0ca64820aac21987652431065d824c3b29a108306c0a61d94d0805836030d2ea68240c78c2869753410263c60bb4c29a10830c189da614d0805860c3a02a0250450620980a403e128) (h4N h4Z
 (h4U 0x12399b3a2902313939b2a02888a19054bb2a1881484c8261d950c481f960930eca86420fcb0289765231408351244bb291a0841a88a619d4c85020d24930cea6482106922d0150210a503103045806803e0e9) h4Z))
 (h4U 0x30a91a8b3a2bb0131bb1aa2282191088434ba909a0248c421a5d504c81376052d0ea264808129096875421304c9424c3b29a1082742c261d94d08413b0e1902c0421450504920c203e0c8) (h4N (h4N (h4N h4Z
 (h4U 0x3162563126745560452413321098675124309cd8844bb2909a04e6c2340540842911111822483045407003e04b) h4Z)
 (h4U 0x73261154676356423453453722110867953012473e14344ba9882139f091e6194c90062a1492ed0a6842115068d0150188244442620910d003e089) h4Z)
 (h4U 0x312a3a9a323a832931aa1818908a104b3c2899203768a1a1e5448d01ba248ed30a26480db8a8c8160210b105085206806203e069) (h4N h4Z
 (h4U 0xd89d50d915194d5d890048c0484225d94490c25c1452f0ca648032b0a19a6753421091830e08a4124222310580890c414203e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLLRRR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x4651465172364587642033154210896753241098ca24c33aa18904a050a1e594850c2672832f0ca86241318c298675132409a860e40b01085882884444a05207003e0aa) h4Z)
 (h4U 0xce2aca68f08a0ac84a62c40626428112eca68420fe25089765432107ed244c3b2a19084028c261d9508c41fe16130eca86421000a2d0150210b023084a06086403e0a9) h4Z)
 (h4U 0xe62caea8ccae40ca28cea8648266420ed30a6028491c2878695130244ca123b4c2989201df0865da150840d6c442f30ca64820b992479865423015d090bb4c2a19082e43219e6150480d6f183902c03085085405806203e108) (h4N h4Z
 (h4U 0x1baa32a193209a2b20c3a8128899004c3b2a19083a64861a5d50c841eb1494d2ea68240f58a2978653412078850c33ca9a1083d619299e550c481eb0c52ed0a86240f1061c4141244450604a41241c003e0e9) h4Z))
 (h4U 0x18c6095d8ca11055c521d88dd8951484c0261d950c840e80d130eca846207406498765421303a0314c3b2a10819d018710540920c41601a003e087) (h4N (h4N (h4N h4Z
 (h4U 0x635354453657564402110232106579a432109c43143ad4a1900ce21870854090509180aa0488640940c803e04b) h4Z)
 (h4U 0x22aa2a31b2a120b9b3a908819101884c33aa118840651225d950c085c22834d0ae84621018a4a79564302170850cab3c1a10839219259e14c8502100c52cf0a86024dc061c0948248448620b011418203e0e9) h4Z)
 (h4U 0x1d144986195591cc40591c9500d08c841da6150c085ab84930eca86204abc22987654312055e10bb54aa190836238261d950c8419518930eca86240ca0c2987654310265060cc3b2a118832e29261d950c4818314530eca86204c18a1896752431065c3244b3a9a09030618a259d4d0409830c3a02a03044908c0c812803e1a8) (h4N h4Z
 (h4U 0x5945099589518c950d00d4c08442a59d4850c258284f4d2a648032b941869574230194450e10a4121224308580888c806403e06a) h4Z)))
 (h4U 0x990c5e11599d191d4c41c50dd94148c84261d950c084cd84930eca8640266c22987654321033610cc3b2a19081b6c1261d950c480db60530eca862046db016598743210368704c3b2a190815231261d950c480a918530eca86204548c198765342102ac524c3b29a09015628a61d94d0408ab14312cea864205586489675431202ac3144b3aa1881156187405404908c0c812803e207) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x5d94985d815d188d4d09504c842619d508c426384330eca84261380c269875243109b460e80a80c11282283104885806403e06a) h4Z)
 (h4U 0x713656472167404357545024331120869751234083184434ba8a190430c0a5a1d4c4901d65110f2ca6428109284c8160210a302824906106803e089) h4Z)
 (h4U 0x46caac090e642c8ec8a68aac208644212ed0a8264093b10976854132054d844bb42a0990270c0a59e144c901004a12cf0a842609aa4498675432104e9184c3b2a190834888a61d950c841a2161a02a04213024906106803e108) (h4N h4Z
 (h4U 0x543672646475065345021143312097685324109283270098108542242450608a413003e02a) h4Z))
 (h4U 0xc58994d15c941d88d8851d0c11448c4261d950c4814d608ed30a86420a83016598743210550704c3b2a190821c34261d950c480ef18930eca86420918c18796532410548524bb429920829e192619d5084c14e0c5902c04215048a0a413003e128) (h4N (h4N h4Z
 (h4U 0x1d89145945d51d99cd0950c10488c421da54840d2008490f2ca46280f842197865421308f0613c4b29a108462306259d48d0423b0c930cea680431c061d0150188248444610940b003e0c9) h4Z)
 (h4U 0x312bba1ab12b83098a2a1820891a904bb4290a183a4891a5e1448d01cb248cf30a42680e58a4c8160210b085205406406203e069) (h4N h4Z
 (h4U 0x1c51558119545d8dd900c848c904261d950c8426626112cea84621258b0987654321098451640b01085812844505206086403e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLLRR : E19B.Tree :=
  h4N h4TLLRRL (h4U 0x16576742855623740714635454330212107698534210225283b4c2a1908112922259d490c408546112cea8462042a28987654321021d113d42b2181091e681da614d08406e320ed30a86420371887698543210208c24c3b2921881184c261d9508c408c25130eca864204692289765324102205844bb291a081102a340540842c046106403e1c7) h4TLLRRR

set_option maxRecDepth 100000 in
private def h4TLLR : E19B.Tree :=
  h4N h4TLLRL (h4U 0x64857246535163473264475323587612001087695432101362243b4aa189009b10a1da550c4084d8830d2ea8462023a84869754213011d41434baa108188ea0695e1908c401d4494af0c842600ea22a57864210307510bc4b29a108074621a29d508c4029308d14ea842601498268a75421030a4c0bcb2c1a10806a4a1e59610c84032248f2cb0862401912279658431020c890c3acb1a10805e1a1d966108c40190c8ecb30842600c862765984210306430e08a21281a00d003e2a6) h4TLLRR

set_option maxRecDepth 100000 in
private def h4TLL : E19B.Tree :=
  h4N h4TLLL (h4U 0x539481238463852744651714765238765021009875643210047044c3ab2118802381261d59084c011c0530eac8420608e01678954321002e2433c4aa11880171119e255084c00b884cf12a8420605c41a87594321002d14543aca1188016892a1d65084c00b44550eb28420605a217a95643210044c43d4ab21188022611ea559084c011304f52ac84206089818a6954321002ca44534aa118801651229a55084c00b28514d2a842060594176a594321002c543b52ca1188016291da965084c00b144ed4b284206058a19876543210050344c3b2a118802819261d95084c0140c530eca842060a061a41241882c003e385) h4TLLR

set_option maxRecDepth 100000 in
private def h4TLRLLL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x82c68cae4c0ca8a6ce40a266824112eca8642133248987654321099c51680a81085812303084a06086403e04a) h4Z)
 (h4U 0x2647657451260635354461033242108976534210701284c3b29a1083b04c2259d4c9041d716130eca86420ea8a2d0150210b024506206086403e089) h4Z)
 (h4U 0x29b8b20bb22911b2ba9a13a19021808844bab2118822d091e61590c840f9844f30ac864027cc21a79654231045922544b2a19081f290aa25950c804f9482f50ac86420989227a856432014c490cc532a190826230a629950c80531183822a0490620a80c206803e148) (h4N h4Z
 (h4U 0x213a9b20aa3a3283a19b10093299084b43a9900a3f7091a5e148c411fb84530eca86420f042189765432108f05243cb29a09045a286619d4d04823c0c4f0d2a8642116861e0130141248460640a212803e0e9) h4Z))
 (h4U 0x675214465776355376207621543301241087965120432d6124b43a9a0810e708a5a1d4d0480738432f0ca8426062a82978654210331540c4bb2a09181bc48a25d950480cde242cf12a86420538c867985423102a06234bc2a0990134309a5e1504c089a182f0d2a846206a06478695421302e8313c34aa1081974187205806088a0a80b003e1c7) (h4N (h4N (h4N h4Z
 (h4U 0x9232a138b323a9ab381a9891208433ca992084d2c421da5504c826b6112cf0a264812aa5087695241309a922680a81085111812483085806803e08a) h4Z)
 (h4U 0xce42c8ea8a6c02caee84a60842246130eca684210d23089765423107a4c844bb2a11883ee622259d490c41d616112cea84620ff8a8d0150210b024904906086203e0a9) h4Z)
 (h4U 0x19e1146181915591cc059c9508c50c841a61d44c0913d848f12ca4628083421987653412060cc44c3b2a18092f86065a1d4d0841711912d0ea64820c80c496875431025c060cbb42a09903341925da150408d8a0c3a02a03044a08a0980a203e128) (h4N h4Z
 (h4U 0xac68c20ca8ca8e8c6a024648462130eca8642127930987654321093451640b01085812904505206086403e04a) h4Z)))
 (h4U 0x3c3298bb4102b1b3a0a829a31aa2118890343ca8902191b092259d4d04087d84512cea682403ec2198675423102b5214c33aa118095a90625d94d0840ac31112eca86420521828976543201290c0bcc32992081562925e1950c480aa1452f0ca86204550a19867543120280314c33aa1881140187804c05208a0a213003e1a7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x984cc11c9855d90d954105088c4261d9450c824b62112cea8246130b0898765243109a518640b01085411442443045206803e06a) h4Z)
 (h4U 0x30cec24aa8eca680a4c8a06486422130eca86240ef30498765432107cd813b4c2a19083f2c0661d9490c420614912cea8462103064d0150210a48460640940c203e0a9) h4Z)
 (h4U 0x33918aab2b3a3a2903138aa1a0189098343ca9881224b091da25448c10fe84512cea6824078c218976542310620a24c3b2a0190adc5061e594c8501831450f2ca82046be0a196785413205d8324b3c2a09182e618a59e1500c856a0c3902c03025088c0940d003e148) (h4N h4Z
 (h4U 0x19c49499895c18c55d094d0550c841e1a5448c124184512eca648031f94489765421038c0a0cbc329a0814743221e595008c63e1852f0ca820471a8c1c81601812904424a05207003e0c9) h4Z))
 (h4U 0xca48a864c8ec8ea8e6aca6e4602042212f0ac8426089602987654320144700cd3c2a118821651269e150c04909282cf4b086420858a867a584031242450cab3c2109820e18a61d950c840ea0c344260424640a412418203e108) (h4N (h4N (h4N h4Z
 (h4U 0x29233b0232931bb0189098a2904c3b2a19084ec4c320580842c09422282903045106403e02b) h4Z)
 (h4U 0xba9230ab2ba3a11ab2bb01a1188903b4c2a19083fc921da6150c841fd320ed30a86420eb984d0150210b014604a06106403e069) h4Z)
 (h4U 0x158c861d45950dd50190dcd95008c4482a5d590c8416789152eac68240b1444a97563421058a214d3ab19200b6419269d58c8105b20c5882c0340502484680a803e0a8) (h4N h4Z
 (h4U 0xc84ac86cc8ea08c4a80624262a40f0d2a864212c86487695341209643170098108541248460610a812803e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLRLLR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0xae8248a60ec86c84ca604ca2482130cea68421320a2897654321099031680a8108581244450610980c103e04a) h4Z)
 (h4U 0x151159d48d195505c9c5184c0808c42a5d9504c09ea28952cea62084f194287956431027a854434ab980a13c628a559e1084c1b60c52acf084206ee061c0544260424640a412418103e0c9) h4Z)
 (h4U 0x56347556432736464157754121030120985763214047d2153b42a0811a06905e6158c50815b308f30ac80426a118186957324103e452434ab990a0238289da5610840cee142d0b2e862409886868597413204503233acc209181fa189a165d004c8ec0c3812814c0860c814415003e168) (h4N h4Z
 (h4U 0x675143564578620654531201343210687953102479a1233c4a891823cf08a61d950c481df842f30ca642811e0a297865341208d050c3b4a92188478191e1a548c502400c530cea8604318861c8160181284450520980d003e109) h4Z))
 (h4U 0xcea8460d0a62ed04a88b2ec4a6e2086420f30ca860425842479865432012c2113cc32a19081610865e1950c840e64492f0ca8624073222978654310239910bcc329a108158511e6194d0480ac284f30ca682045614178965432102b0623c4b2a1890158309e25950c408ac18330eca864205706498765431202b8314c3b2a188115c18720580610a40980a803e1e7) (h4N (h4N (h4N h4Z
 (h4U 0x1551645435644564302032211086597413209d031352cb92081ce218704510981091902824a0604a20a803e04b) h4Z)
 (h4U 0x1584d811cd44dd491d90d8810548c4261d9448d01c062130eca82460f3308987654123082d184c3b2a091844889261d950c8421e16130eca86421108a4c8160210a822884886086803e0c9) h4Z)
 (h4U 0x34128c323391b1b92a2a3bb09a0828904d2bb02109ace322695d80904d6718934aec04286b38c2a95670421359c5454ab381209ace292a559c0850d67145902904817008c0a806103e0c8) (h4N h4Z
 (h4U 0x65545451623645472603422310107a8563241091c523d42b1209848c28a1e9950c04a511432ed4a6482122864785963204194431620a0522228304520904e012803e0aa) h4Z)))
 (h4U 0x4d0aa64c8e8c4f008acca870ae4062224130cae8642067b2098765431201e1824c3b2a19080f0c0a259d4850c0c845112cea4628032a248967523410195114c3b2892181904c261d94c85006524930eca648203292289675214303305444b3a918a00f4292259d48d0407a14530eca248606607098765321401e8324c3b2992080f418b20580842a40a40c103e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x11d89455c9d9544d9d8c05090c8419e6144810e5d848d12ea624813042176985432109b432680a80c1120a283104c0680a203e06a) h4Z)
 (h4U 0x20ab21a1ba98b212333a901298900853b42992083f091299e150c085d1482d2f0a6824108122695874301277090bc52b211883b629196a1c904c1c7144ad30e68240da0a1c4141248442620a20e006803e0e9) h4Z)
 (h4U 0x2a1abb0932ab21b2293c3a190190a0804bb429a10833690a5da14d08059b48312eca48620ae12489765341204489144bb29a0812244861e59508c415c1490f2ca86240890a2879654310244850cc3b2a19081fa18a61d950c804fd0c388288488888c21481c003e148) (h4N h4Z
 (h4U 0x1b931ab8b4389a0bb2a2982a1219084c3b2a190848449261d950c8062324530eca8642111921c41602283405103105806803e069) h4Z))
 (h4U 0xe2c88d024eaec08e4aca688a0646422130eca86420863049876543210475813b4c2a1908230c06619d4d08412152130eca8642077a8469785214304c940c3cb299208288292619d508c41450c9902c0421450520980c203e108) (h4N (h4N (h4N h4Z
 (h4U 0x2cc6c46aaca8a8060842642180a824c0850c81442443045405806103e00c) h4Z)
 (h4U 0xe24ace40c6ace828cea886a264240f30ca24068ffc24876953214071610bc34a9a100c685061a5d48d042391490f2ca860251c0a1e01301442444606409106803e0a9) h4Z)
 (h4U 0xa84c8eac8aa6ce40ca8e860224462130eca86420dd282687952431070140c3cb2a19083862925e194904c1c41450ed2a86420e3064c8160210b04460508940c803e0a9) (h4N h4Z
 (h4U 0x518915d899d4c1951cc14484c9021e59490c425a620cf12a8246131301678951342098c31640b01085412242884a0640b003e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLRLL : E19B.Tree :=
  h4N h4TLRLLL (h4U 0xf02d04ca6c8a4e2eca8ac48e7026846042012ceb08462026c249675842130136114b3ac2108189b0869da1508c404d4894ed0a8426026a42a76854210313520d43ab219080aa62269d5908c405330934eac84260299829a7564210314cc0c532b9a1080744a225d590c8402924912eac862401492289756431020a490cb53a9a1080743229e5950c840291894f2ca86240148c2a7965431020a460cc3b2a190806a1a261d9508c40200c930eca8426010062987654210308030e08a81241882a003e2c6) h4TLRLLR

set_option maxRecDepth 100000 in
private def h4TLRLRL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x2176672835164536355041342210987654321097981640b01085482242884a06086203e02a) h4Z)
 (h4U 0xaeca4848caa48c86a6ec80264620212cf0a84620f1a44976854213078921453ab21018bb4489e2594d0805da150cf30a82604ee8a4c4141241450610a40e006103e0a9) h4Z)
 (h4U 0x71455417636464230267453703225110a7685134025a5304c33aa190824c942619d50c8413049130cea86420a4a4498675423104f9184c33a91a082b08a2259d490c415e16112cea86420b28a29876524310400384c3b2a11882361a261d950c841350c5a02a0421604620920c103e168) (h4N h4Z
 (h4U 0xa86ec4e2a8ec8a04acc86026844620d2f0a24068fbc2498765312406ee10c3cb2a19084542865da150c8423d0c8f2d0a6824116061e0130142248460620a812203e0a9) h4Z))
 (h4U 0x19d05944a1101d4a058c5d519d500c8c8425da14490c07b6212ed0a428603db089678521340335824c3b2a190810ec065da14490c0c04a12ed0a4286060248987654321036520b542b90a181c86825da14490c0713212ed0a428603898897685214301c8c24c3b2a190816c60661d9490c40c726130eca8462063928896752431038c5844b3aa11881c62a3405408428886106403e207) (h4N (h4N (h4N h4Z
 (h4U 0x1a32933232a1aa18829201188854b3a899204e218b02520905141882c0450610a40a103e02b) h4Z)
 (h4U 0x3aa12131b202a3aa319bb018a8891044b3aa11884108c2619d490c421d45112cea48620e08b089675423107ec5444b3aa19083d028a61d948d041c00e130eca84620f3062c8160210b02508520920c103e0e9) h4Z)
 (h4U 0x3a8b1aa323ab2a1aba192390901810884bc2b1a1083558125e158d048156c052f0ac68204ab6019a87543210528a14d43aa1900a94505a295cd08414a144d14ae68402a50a19a675243106a032344d3a1890240189a269d0c409200c344260428640a212818403e148) (h4N h4Z
 (h4U 0x8aa8824cc862ec4a862046604a2134cea648032314186a573240191850e04a41242243105808a0c206203e04a) h4Z)))
 (h4U 0xe4d0ca86ec2a64ea8ac8650284c06242012ed0a846205fc4297685423012fe20d43b2a1908162a22a1d950c840a650550eca86402532818a7654231024c92453b2a19080fe48a29d950c8047f242f14ac68420320a8a89563241020c52544ab209180c228aa25590480c61142f2d0a8642035068a9675423101783154b3aa11808bc18710508920c41221c003e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x20b93ab1b2389b32aa029909a108620b01109a02822483105407003e00a) h4Z)
 (h4U 0x6c824ec8cec8a6ac6e2e8a0426482130eca68240f0a5098765432106ed2134c3aa11883f89065da14c9042060c92ed0a84260f6062e0130210a84450608a413003e0a9) h4Z)
 (h4U 0x239298a90b1ba32a18429392832190884c3b2a1810b1d09261d950c4092184530eca8624090c219876543210655824c3b2a1908328c0a61d950c805946030d2ea86420c78a2869754320163c50b43ca9a10831e189a1e54d08058f0c3a02a0248460640940c403e148) (h4N h4Z
 (h4U 0x1c50d0059ccd599d90dd514088844c2259d4508c1fb62112cea82460fdb0889675341208291844b3aa18904148a261d94d0842210e130eca8642110868c8160210a82288488608a403e0c9) h4Z))
 (h4U 0xc2eaa028ce4c6e6a8ca4e86a6044822130eca286409831098765413204c1844c33a9892026c8c2619d44c9013645130eca684209c0b098765432104e0544c3b29a10826e1c261d950c841370d1902c0421508510910c103e108) (h4N (h4N (h4N h4Z
 (h4U 0x3118a9bb2138b2b20290899a1044b3a892184ecc4320580842a09121482443045407003e02b) h4Z)
 (h4U 0x19e05d4850d955014d995108c0c4842a55d90c482280c552aec8620514861c8148240b80448510640b003e049) h4Z)
 (h4U 0x17432365756543635454306241021079586423106ce822d3b420811b67406966190c805b35112f4d080264d9a82c4124224310488700910a103e089) (h4N h4Z
 (h4U 0xc26a4aa6ce0a8ca8ec048826264130eca6842130130896753421098852640b01085812904505106086203e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLRLRR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x50995c590c9d995d50c1490448c1e6194508c269620f12ca4628134308698753142099cc4680a8108520a222483085806803e06a) h4Z)
 (h4U 0x591590c9d41519950ddc408c4c494225d94d0841e74a112eca86420f3a4898765342107fd184c3b2a19083fe8a261d94d08420026130eca8642100128d0150210b023083045106403e0c9) h4Z)
 (h4U 0x10ec4284ea26ceca64886c4aea820642134aec06428b10c89a576023145886254ab38190a2c42a2a559c08c5162149902904827008c0a806103e088) (h4N h4Z
 (h4U 0x139aa38abba31339aaa1b0aa119084c3b290a183a50861e5950c4822f1430ed2a6824117861e0130144250448640a412203e069) h4Z))
 (h4U 0x75361252678743068432565324540132109876541320266444c3b2a189013321261d950c8409990530eca8642068c8189675042133846444b3a812099c2312259d40850ce118530cae08426708a89865702413384524c32b810a19c228b205207008c0a806103e147) (h4N (h4N (h4N h4Z
 (h4U 0xd948c994d9950d41045508c48320580842c41442242884a0610b003e00b) h4Z)
 (h4U 0x1c550195188d550a1d5058c084904c261d94d08422546130eca8642112a2889765342107a0c844bb2a19083d0622259d490c41d516112cea84620ea8a8d0150210b024884906086203e0c9) h4Z)
 (h4U 0x736162153042781615473654052432107986512430541883cc3290a182a0c21e259484d01ab608b12ec20468d89a07986512430460c83cc3290a18230621a61d50c4811930930eca486209e93098765423104f49444bb2a11883602c225d9490c41b0151a02a04214828886106403e168) (h4N h4Z
 (h4U 0x2a38a3ab1892a3433a18110aa18844bb2920984a050a1e594508c2552830f2ca84261280c2897654123095460e40b01085842904444c05406403e08a) h4Z)))
 (h4U 0xe1d19d504e61504c995019521d8804c8421a5d490c40cc6210d2ea846206630886975432103318253c329081a1b4a825a1d450c80625212d0ea826403128896875431201894244bb2921880d88c225d9508c406c45112eca8642036224986752431035c584c33aa11881ae2a2619d50c840d714912eca486206c87089765423103643444bb2a19081b219320580842504910c203e207) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xce2a4c24e0a8cac6a68a482642130eca486212842167895432019b860e80a80c21222303204905406203e04a) h4Z)
 (h4U 0x4754546246253764171561032302108a675423107e0a24d33a990a03d650a259d50c409ea2834d2ae46280fc0a2a79563421074450cb42b91a083c81929961cc8501db0c52f0ca68402ed061c0548242450620b011418803e109) h4Z)
 (h4U 0x11d48591d950d098415d89c94c09444c21a5d4c104958850d0f2a628048c422869753142043210c4bb2990a032c48a25d950408d792432d0ea64820ca0c487965410325bc60cbb42990a032418a5da1508c41700c3902c0310504890a40b003e128) (h4N h4Z
 (h4U 0x1959194d150998c950c48100c8442a195cd040a492432d0ea84603238c486a754301291060e01a1128228340510890c806203e06a) h4Z))
 (h4U 0x3229a1b2a9a39a2b2bb1391a100881083cc2b19208295091e61590c4812d843512ca68420a5248a8965413204b520c53ab1a0902384a1ea158c85010b244f50ac862407712197a6531420470624c5329892021630a6299504c80ee18380aa0488608a80c807003e148) (h4N (h4N h4Z
 (h4U 0xace246a8caa26c0e6c46c0862442810ed2a64028ff424698753210489a113cc329a10845a3225e194c84123318330cea648031d064d0150188242450610908b003e0a9) h4Z)
 (h4U 0x15150599509194590dc8d404c8c804259e150c049d1482b2cf048260e39226a578341026d090bc52b1920838e2915a5e0c8501c9144cb30e86024db0a1c4144244442608a40e006803e0c9) (h4N h4Z
 (h4U 0xe2ac0a4cca68c8248a604284a26112eca6842132a24986754321099492680a81085812503103045806803e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLRLR : E19B.Tree :=
  h4N h4TLRLRL (h4U 0x564743665437247253176243765013102096587432101d7014b2c3a19008eb80661d950c8407030530eca864023818187695324101a8a24d2c3218900ce50a696190c408672834ceb268420350a875a684132019c513ad34209810ce28699624d0840640d0ead3064820320649658743210184314b2c3a19008c2186904848a0c216023003e1c7) h4TLRLRR

set_option maxRecDepth 100000 in
private def h4TLRL : E19B.Tree :=
  h4N h4TLRLL (h4U 0x24576104856435277546138254387630121068795104320ba144c3b28a01903109261d9450c081884530eca286400c4219876543210131124c3b2a189009888a61d950c4084c442f0d2a86420231447869543120118a13c34aa188108c506259d508c404124912cea8426020922896754210310490cb43a9a10806e321da25508c4028188ed12a84260140c276895421030a060cbc329a1080702a21a5d508c40241490d2ea84260120a2869754210309050e40b00c214807003e2a6) h4TLRLR

set_option maxRecDepth 100000 in
private def h4TLRRLL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x229aa28b9b2a8b1a1b0981012108543ab1180a4b6605d96248d006490c94ad304608324862865a93401295830e01a0930218320504940a40a803e08a) h4Z)
 (h4U 0x2a8e08ae4c46ee2a0ac8a6c42284612f0ca86420e2302679851324075580cc3b29a108388a09a5e14c4901d5502d0f2a86420ec862c8160210a242904c0680a803e0a9) h4Z)
 (h4U 0xe8c4c02ae88a2ccaee468a8a602462412cb0e46820b12607698543210409283b4c2a1908202921da6150c8411a48912cea64820b0a309876543210581113b4c2a19082bc64261d94d08415d0e1a02a0421602490610a803e108) (h4N h4Z
 (h4U 0xc8ae4642c848ca0ea68a802ac66420ed12a482070c42289765341208a86444bb2a091845e30a61d94c84123218330eca640831f062d0150181250450640908a403e0a9) h4Z))
 (h4U 0x21a94333893b2183212b91b3aa180a990854bab1218811f142a5d5908c408f89152eac8642047c4489675310243886844b3a898121c4322259d440c90e218912ace64208708b089567231043845444ab3909821c229310580680a089106103e127) (h4N (h4N (h4N h4Z
 (h4U 0x42514554365164231050243210689a7342109c831532c399200ce218700d089810c190290490608a20a403e04b) h4Z)
 (h4U 0x1c548959cc59d55008dd9410d0c448225d9490c41ed61130eca864210230267895423107f980cc3b2a190840c94261d950c841c3490d30ea6428109a41d0150210a243084c0610a803e0c9) h4Z)
 (h4U 0x4317654664175462073546732053121067985102344d214343ca891822a308a619d4c90412e84330eca82640c89449867541230620a144b3aa1009adc5061e594d04819f1510f2ca84026c20a1967853412063c344b3c2989202fc18a59e1504c816c0c3902c0308504890980d003e168) (h4N h4Z
 (h4U 0xa82ea4ecc8c8608c2a60428a6420f2d0a4628126a81786951342094031640b01085812242884a0640b003e04a) h4Z)))
 (h4U 0x188d49c145a0d851d5c958d910d5004c482a59d440d08bc64112eca684203031089765432101818444bb2a19080c6c11da6150c4808260330eca684203f25098765432101f9243c4b2a190812490659e15084c05f4612cf0a482602fa2897685213401c9123c34aa109814a4c1e1a54904c0a5250d2f0a42860581247689542130300583b44a920981802a3405408426086206203e207) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x5158908d9c195d1094c0958504c225d950c8425e32112eca864212f988896752341095458680a81085812444504906086203e06a) h4Z)
 (h4U 0xec26602ce8c8ac6a88ca8a0444226130eca24680fd310987654123081d184c3b2a091841489261d950c8420e16130eca86421068a4c8160210a882884886086803e0a9) h4Z)
 (h4U 0x14590915d4c981a05d19c95140c84d04225d94d08412b52130eca8642079284687952143050540cc3b2a189022061261d950c8411e3050cf2a46820ad18187965324104105243cb2a189028c28a619d508c418d0c9c02604214848a0a413003e128) (h4N h4Z
 (h4U 0x41262516736578445274603541132097865412308898843b4a918a043ec2261d950c84227602ed12a82460eca50867952143086d224c3b2a19084329059e6144c9021b31130eca8642120981d0150210a222483085806803e109) h4Z))
 (h4U 0x761440163763575466347453502221109876514320499884c33a989202448c261d9484d012344930eca68420938b098765432104a0524c3b29a1082481c261d950c841250d1902c0421510510910c103e0e8) (h4N (h4N (h4N h4Z
 (h4U 0x1c85814d951cd89500c48c9504320580842c09481482483045407003e00b) h4Z)
 (h4U 0x14576445317605726244630225113058976034218a4d044bb2a11883ca64225d9508c41f631112eca84620f31849876524310868984c3b2a118844a4a2259d490c41d416112cea84621000a8d0150210b024908906086203e109) h4Z)
 (h4U 0x32ba18ab3ab132398418a2aa1020989033c4a8a181361089e259490c418d84312eca82640bd9448976542130680a144bb2a1810af25061e5950c4819f1910f2ca84620c18c4879654201360860cbc32a109835c18a61d950c4098a0c3902c0310504890940b003e148) (h4N h4Z
 (h4U 0x4c2e0a4c82c86ac6a880662a442130eca864212f224896753421097452640b01085812902884a06086203e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLRRLR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x519d8dd098195114d480d44d048225d948d042604a112eca864212fa4489675234109a858680a81085812283104906086203e06a) h4Z)
 (h4U 0x18d5144999d50145918d1c084d04c8261d94d0841f746130eca86420fba2898765342107d8984c3b2a19083ec4a2259d490c41cc16112cea84620e60a8c8160210b025085106086203e0c9) h4Z)
 (h4U 0x4ce9086cea26c4a802c4a864a0242860cf12a862407da2467895432103ed113b4c2a18901f6491da6150c840fb24512cea862407d8a489675432103ec514c3b2a18901f619261d950c840fb0c5902c0421610a40a80c803e108) (h4N h4Z
 (h4U 0x19cd4859458194d4dd1cc900c84904261d950c409f384530eca86240f9c2198765423108f4514c3b2a1180c7a286259d490c423d0c512cea486031e861d0150182248460640940c403e0c9) h4Z))
 (h4U 0x2a4ee630a8e46ca883046d04eca8600420f12ac8642058c2478956431202c6113c4ab21881163086a61950c840b1489530ca8624058a42a9865431022c520cd3b2a190816251269d950c480b128534eca862045894187a56432102c45243d2b2189016228a1e9590c408b114330eca864204b0649876543120258314c3b2a188112c18704510980c814818803e1e7) (h4N (h4N (h4N h4Z
 (h4U 0xb291a13328bb2b8218a99120844bb2a19084e692340540842c09181902503045106403e02b) h4Z)
 (h4U 0x15849518894ddc5819d1540d04d0481e2594c9041ef52130eca86420e3282786951324083540cbc329a10840c50a5a1d44c902242832f0ca286410f862e0130210a48448610980a803e0c9) h4Z)
 (h4U 0x32ba10b3ab8b3a31903122aa01a099083c4b291a00a8f089e25948d0414784330eca64820cb98498765431205ecc14c3b2a18812f66065a1d4c9041931892d0ea86240c90c2968754310264860cc33a9a09035c18a619d4d0409ae0c3a02a0310490890940b003e148) (h4N h4Z
 (h4U 0xc24aa86c04ca2a6eca086246482112eca6842126250987653421095498680a81085812283103045106403e04a) h4Z)))
 (h4U 0xa30cc8eaac864e46ec30a68e48640820210caf26842049c24865793412024e11432bc9a08112708695a5cd0840934894ad2e6824049a42a56973410224d20cc3b2a190810261261d950c4808130530eca862044098197658432101a8924bb2c218900d448a5d9610c4086a2434cf0a86420350c4a6785431201a861533c2a18810d430704540920c415006803e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xec284ecc40ca86c28a62468a240f0d2a820472ac2487965431029b860e40b00c41422282904845107003e04a) h4Z)
 (h4U 0x11894c15d90598dd1914a040c95084225d9490c41e94a112eca84620fba4889765432107a1224c3b29a1084268c261d950c8421545112cea486210b0b0d0150210b023104906086203e0c9) h4Z)
 (h4U 0x149d191d4605cc191548d9cd8c048904219e5490c41516210cf2a84620a8b089678514230405284b3c2a091820292259e150c4813348930eca68420ce8b09876543210674544c3b29a1083481c261d950c841a40d1a02a0421444604920c203e128) (h4N h4Z
 (h4U 0x262c48cac6a8c6aa86a04860422130cea8642123144a68574312091851608a4124221310580890c406103e04a) h4Z))
 (h4U 0xc4a82ce4a68a6ec6e84aa4ce680204214f0ca864208f988987564231047cc24bc2b2109822460a61d950c8411130350cea846209c944a7586421304b0a14bac3211882545065a15d0c841391512aed082460960a2a5768432104a850cab3c2109828618a5961d0c841420c380a884c0848c814824803e188) (h4N (h4N (h4N h4Z
 (h4U 0x4c8664c6a86c0a228a482641a02a0421604941121842503205806203e00c) h4Z)
 (h4U 0x36714270736657354354524631210867952301480612344ba918823af08a1da550c4822d2912d0ea640831c0a2e01301482424506109806103e089) h4Z)
 (h4U 0xa26cc4eac86a822ac4ca804826046114eca86240dfd0197a65342106fd40b2c549a108392191e16a50c481c90c4ecb5286420dc061c41212243024a0700980a803e0a9) (h4N h4Z
 (h4U 0xaec6a8ae626a4cec84064848202150eca46803220a1986753240191030e20a2121224308520910e012203e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLRRL : E19B.Tree :=
  h4N h4TLRRLL (h4U 0x3cc092128bb18cc3a43b29b2943b2881a10854b2b8a190097142a595d04c804b89152cae8624025c44a96574321012e2144ab38a190096a422559d04c804b51112ace8624025a84895674321012d414c3b2a19080b02c261d94d08405815130eca648202c0a49876532140160515433aa19080b01c2a19d4d0840580d150cea648202c064a86753214016031620b00d00908c103e206) h4TLRRLR

set_option maxRecDepth 100000 in
private def h4TLRRRL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0xe826c02e866a8ca8caa04442286130eca2864132b1089765134209a118640b01085441442443045206803e04a) h4Z)
 (h4U 0x145915cd95d9c8d011945480c50c84261d950c481df508d0f2a62840f328198765324107145243cb2a18903dc28a5da14c9041f00c912cea46280f7862c8160210b02450520980d003e0c9) h4Z)
 (h4U 0x1c559d8961159c80591d0d550c084c841da614d0841354a0ed30a864209aa4889675243105811844b3aa11882c08a1da614d084141320ed30a86420a09887698543210564c24c3b29a1082c62c261d950c84163151a02a04216024886106403e128) (h4N h4Z
 (h4U 0x28b1b392ab21b381bc10a8210a10984c3b2a190841e94261d950c841c6490d12ea462810d24198765432107c0a44bc329a10840850a1a5d490c42262830f2ca426810d862e0130210a82448610980a803e0e9) h4Z))
 (h4U 0x2a2b213b211aa1ab0b92b1c239098900084c3ab1a1081968a2561d9084c0754452b0ec842063aa218769542310360a23c34aa091817e509e1a550480cbf28312ace648204992489567421302449144ab3a1081922485da254d0840d8190ed12a84620588c47689542130298613b44aa108194c306561d90c840931510b2ce64820680a495876413201fc514ac3b209810fe28702508921181c025003e227) (h4N (h4N (h4N h4Z
 (h4U 0x1318930328ab22982298a119084c3b2a19084e64c320580842c09482282903045106403e02b) h4Z)
 (h4U 0x32a0aa2b3021aba9938b20119892083acc321018c4038261d950c481df1a130eca86420db8c2987654321082060bc4b2a18903e028a5da14c90420f0c8f2d0a48260f6862c8160210b025088a0a413003e0e9) h4Z)
 (h4U 0x23474752637467325072635405113120987654312055d824c3b2a19082aec09da6150c841ab602cb30e86420d60e09876543120484624c3b2a190824230a61d950c8418e1832f0ca46820aa8a49786523140554513cb42992082aa191e5a14c8501550c5a02a04214908c0c812803e168) (h4N h4Z
 (h4U 0x2ac6ae42ce6eaca68a084c8422610f2ca4682125310769854213094d80e40b01085412242844a0620b003e04a) h4Z)))
 (h4U 0x1915c4959c5158c90e181d894d5cc09044261d9450c088b84530eca2864045c2198765342102dd444c3b2a190813ea0a61d950c8049f50312cea648205b944896754231027ca144b3aa118093e5061e59508c40c61450f2ca84602630a17869543210318313c34aa190098c18720580620890940d003e187) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x15d058c55c9941950d0810d8c44819e2548c0524b84912cea462093342296875243019b432640b00c11442212a04a0610b003e06a) h4Z)
 (h4U 0x22a9a331ba21b2a312b990091908084b3c29a09040492259e14c5081ea488b2d0e80624ed124698753024172091352bc20109b724861a9d4d008605150f12ac62048ee0a1c4142242441620a08e007003e0e9) h4Z)
 (h4U 0x33a9a138ab43bb22833919aa009a1108433ca8811a26b0a1e1a5448c115384512eca6482094c219876532410660a244bb2a109831250a259d50804d7f2832f0ca84620c20a1987654312063c344c3b2a109832418a61d950c481740c3c02602824a0890c413003e148) (h4N h4Z
 (h4U 0x15d0d89c551d89410d990c05148c84261d950c805f484530eca86420fa42198765423108dc514c3b2a1180c6e286259d490c42370c512cea486031b861e0130142248460640a212803e0c9) h4Z))
 (h4U 0x21575017363642757663544540321120698751432048988344ba91a08246c21a61d450c813660512eca468209d23098765432104f1113cc3289a1027c64261d94d08413f0e1a02a0421482490610a803e0e8) (h4N (h4N (h4N h4Z
 (h4U 0x3ab09891b33aa2a12b18a1908433ca989204ed08740540620921111812483105407003e02b) h4Z)
 (h4U 0x338a10b0321b3aa2932a29921890834bc2900a1c2f0a21da54d04822f290f2d0a8264116144e01301442504486409106103e069) h4Z)
 (h4U 0x5834416506545647453760123223109876543210705144c3b2a19083804c261d948d041bd15130eca86420df0a2c8160210b025205206086403e089) (h4N h4Z
 (h4U 0x2ac4c4c462a80e46aa806a62824130eca864212c9448697521340978a0e40b01085882884484a0610b003e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLRRRR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x22b8b209832a2b219b18129092084c33a9a10849e292619d48d0425f14512eca8642127864897653241097c31680a8108581248460640940c103e08a) h4Z)
 (h4U 0x4c2a4eace2a6ec80c6a4c80662482130cea68420f9a9098765432106dd42343ca98a103eca065e19508c41cd14930cea8462102064c8160210b02450520980c203e0a9) h4Z)
 (h4U 0xcea864a6e2ce88a6c0e4a68a02c44620d30ea26408b3422789652341054a10cc3b298a102f6c1261d950c4817c6030d2ea68420bf0c886975403125b060cb43aa10982fa18a59e150c8057a0c3a02a0250450608980a403e108) (h4N h4Z
 (h4U 0x1848d0c55d8d9d140919d41508844c219e5490c421e6210cf2a8462110b08876951342075d284b3c2a09183aa9221da55084c21448930eca6842120870d0150210a22302490610a803e0c9) h4Z))
 (h4U 0x7635205764614556744563471023231089765342103b52844bb2a19081f092261d94d08410246130eca8642080a289876534210400984c33a992081fe2c261d950c840fe145a02a04216046206086403e0e8) (h4N (h4N (h4N h4Z
 (h4U 0x159c5cd8d508d9d5008984550c320580842c09422302903045106403e00b) h4Z)
 (h4U 0x5163601754624554743562043113207698543210761283b4c2a190840291261d950c84227444ed30a8642113188d0150210b012483085806803e089) h4Z)
 (h4U 0x2471420371686753264546545031312089576420316c9904bc3289a102a2c425e1944d081256112f0ca268409230497865134204dd8143cb290a182caa221e594c85015e50912eca864209fa249876543210679114c33a9a10834449261d950c841b0245902c04212823085806803e168) (h4N h4Z
 (h4U 0xc4acc4a84a6ca86c8a268004622130cea682052b141968574301295850e01a21222303804a08a0920c203e04a) h4Z)))
 (h4U 0x125623061857573463676257454403112067895142302158833c4aa091810ac21da6150c480876094cb0e4268070a6079865142301ad283cc32a09180d6921e25950c4806c488d30ea864205aa42896752413030d1844b3aa10981868a25da1448d00dd3212ed0a426806e9889876524310380384c3b2a11881c01a340540842488608a403e1c7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x6e2ca446c2a80a6cca08a286442130eca428612542176985423109b030e80a80c2122230320490640a203e04a) h4Z)
 (h4U 0xcae2a8ec846ec02c6e68a408262a40d12ea48261073106897542130835843c4b2899203fa641a61d504c81ff31130eca864210c8b0d0150210a414444906106803e0a9) h4Z)
 (h4U 0xc648eaa2e70ceca806ca4a8602684420f0d2a426089c42298765234103f210cc3b298a10312512619d4c49019928530cea82046c0141978654231061450cc3b2a091832018a61d95048c16d0c3c02602824a0890c812803e108) (h4N h4Z
 (h4U 0x6714046545363756633021224510987654321092c92640b01085812842903045407003e02a) h4Z))
 (h4U 0xe8c6ca69048cec68a082e6ac04224a6112cea6842087a5098765431203c9223c4b28921825090661d950c481293090ed2a62840a9981879653241052c524c33aa118829e192619d5084c1550c5c02604215048a0a413003e108) (h4N (h4N h4Z
 (h4U 0xea64c06c20ca6e64ca8a82a442860ed30a864211142186795341208ed214bb429a108460905a25d50c8423b308f30ca8624118181e01301482242904885407003e0a9) h4Z)
 (h4U 0x8cc26aac428ac6a68ec640624840212ed0a68402e9a4189765243107249244bb29a08136a4861e59508c41c91490f2ca86204da8a1c4144244444610a40e006203e0a9) (h4N h4Z
 (h4U 0x61320657653427516340512231409867543210994c4680a81085812502483045806803e02a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TLRRR : E19B.Tree :=
  h4N h4TLRRRL (h4U 0xc8eaa82cd04866e8a486a4eaec260204212f0ac824604a482978564120325240d433a9a108126c22a19d50c8409160550cea8640248b01a96754231020ca254ac3209180e050aa56190480c70282ed4b286420350a886a5942310190525342ca09900bc28a9a16504c085e1432caf4648204086476598413201e4313b2cc209810f218702520890b011819003e1e7) h4TLRRRR

set_option maxRecDepth 100000 in
private def h4TLRR : E19B.Tree :=
  h4N h4TLRRL (h4U 0x34765185145018477543648612376502321067985120431261233cc2892018930899e614490c0498432f0ca864202ba84978654312015d414bc32a18810aea0561a9c10c84582c112cea684201c1489876543210090a24c3b2a189004850a61d950c4082428312eca846202812489765421301409144bb2a10818a04865a1d4d08403b1912f0ca86420110c49786543120088614bc32a18810443065da1508c40420c92ed0a8426021062976854210310830e40b00c41140b003e2a6) h4TLRRR

set_option maxRecDepth 100000 in
private def h4TLR : E19B.Tree :=
  h4N h4TLRL (h4U 0x40baabb194103b0a403212b9bb2aa1a190884d3b2a190088ac819e25450c8017620cf12a826400bb08678954312005d8233c4aa190805cc09a5e1490c4043460d2f0a8462021a28697854321010d1243cb28a1900365421e59504c801b2910f2ca862400d94479685321400ac983cb42918a00564a1e5a1484d002b24912cea28640200d089675413201006444b3aa1890080311a5e1490c403d160d2f0a846201e8a869785432100f452640b010854086203e286) h4TLRR

set_option maxRecDepth 100000 in
private def h4TL : E19B.Tree :=
  h4N h4TLL (h4U 0x20ab89043b2a3a32c11acc121aa3b3b0c1810854bb2a190802ac81da61450c8012620ed30a82640093087698543120049823b4c2a1908024c0a15e58c8410164c0f30ca28640052507986541320029243cc32a1890014911e61950c8400a484d12ea2864002a30689754132001514344baa189000a891a25d50c84005444b12ec642080b1a09768514320028c84bb42a09900146225da150c4800a3092ed0a8642005182867951432001498433caa099000a4a219e550c480052490cf2a86420029229867514320038584c33aa099001c2a2619d50c4800e14930cea86420070a289765143200383844bb2a099001c1a225d950c4800e0c912eca8642007062d01502108c103e3e5) h4TLR

set_option maxRecDepth 100000 in
private def h4TRLLLL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x859594d09d585915d80d05088c4225d94d08425d4a112eca8642130a48987654321099d18680a81085811842503045106403e06a) h4Z)
 (h4U 0x52473076546167844562510323421089765342107412844bb2a190838292261d950c841d846130eca86420ea0a2d0150210b023204a06086403e089) h4Z)
 (h4U 0x2923032a3289a8b3a1bac39198090a1044bb2992082608a225d94d08413044930cea648209812898675342104c0924c33a992081f02a2619d4d0840f814930cea486208a8a289765324103e03444bb29a1081f019225d9490c41150c5a02a0421604940c80c103e148) (h4N h4Z
 (h4U 0x7324513477653672454361452231096785301247421434c3a988213a1091e6194c1086321492ed0a6802519068e0130148244442620a812203e089) h4Z))
 (h4U 0xe2688602c4f0c64eaca8e86ca86a04242150eca20864713209786534120195884bc32a18900cac225e1950c480c86092f0ca8624034b029687514230225484b43aa0918112a2225d9490c406d46112eca8462036a2898675432102d9114c33a921881764c2619d508c40bb25130cea864206b9229876532410374384c3b291a081ba1a320580842504610a403e1e7) (h4N (h4N (h4N h4Z
 (h4U 0x19c494c85895009d8d4114d0c4482619d484c125f84512eca684212cc2167895432109b830e80a80c2122230320490610a803e06a) h4Z)
 (h4U 0x2376674546530723541531042316208976534210740c844bb29a1083f861261d9508c41fd16130eca86421090a2d0150210b024a04a06086403e089) h4Z)
 (h4U 0x8a4c42ecb080b0c2ece64a8a0628624130cea68420aba9098765432105354234bc290a182caa05daa55084c1a31c130eca86420868d09876543120430624c3b2a190823a30a61d950c841581830f2ca64820830a4879654312051c514bb429920831a192259d4904c19c0c5902c04216048a0a413003e188) (h4N h4Z
 (h4U 0x1194d44dd9009149118048994cc4261d950c8424f45130eca46821258a8987654321093051640b01085812902904c06086403e06a) h4Z)))
 (h4U 0x7451726436724545716652354323021010865794312024611432bca188112308695a5d0c480914854ad2e8620448a417a96543210204c4543ab2118812c61269d59048c07730534eac824063b9819865742310190924d32ba09180bc48a6995d0480c5e2434d0ea84620320c486a7541230178614353aa09018bc30702540920c415006803e1c7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x20b2933ab1892a2b3218120a9908620b01109a02812483105407003e00a) h4Z)
 (h4U 0xce64e6c8a86c4ac6aea8202824046114eca8624102d0197a653421081540b2c549a1083e4191e16a50c481f20c4ecb5286420ee861c4121228302490700980a803e0a9) h4Z)
 (h4U 0xce84a2c8e682acae80aec48a06244620f30ca26408b0422789652341052e10cbc32a1810b08a06259d50c4817629112cea82640b894489675410235a8a0cbc32a109830c18a19e550480d7a0c3c0260250450608980a403e108) (h4N h4Z
 (h4U 0xce8a64a2caa48c0c8e6a8028466420f12ca426810242187965432108dc623c4b2a189047a30a61d94d08062c18312cea862411f061d0150188248448620910b003e0a9) h4Z))
 (h4U 0xec48c6a8e8ad040c8a84c4ae062242610ed2a8246088230867952143043d124bc32992082105425e1950c8410a282f2d0a842607813079685213404389233c4aa09182182c19e254904c10d151902c0421610a086206203e108) (h4N (h4N (h4N h4Z
 (h4U 0x91b0a1b02b122a022a991089844b3aa19084ec29320580842c09442302884a06086203e02b) h4Z)
 (h4U 0xc24ac2eaa8ce68c048eaa068462240ed30a86420eb2507698543210755243b4c2a19083fe911da6150c8421632130eca6842113870d0150210b01444490610a803e0a9) h4Z)
 (h4U 0x1945d1c0594e149cd91d8d15481044c81da61450c8161620ed30a82460b33086789542130581823cc32891a0276941e259504c813d490d30ea84620cea428976513420699184b3c28a1183446425da148c501b0309a02a04212443045406403e128) (h4N h4Z
 (h4U 0x4a8cc4a6ce4a0a4ca806228682412f0ca486212d0a479685421309683170098108541248460640a212803e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRLLLR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x20992b0a1aa3311bb2a99002090853b42a11884b050a9da148d006452834ceb0864212c0a2a67582430191450e02a0922230380490890980d003e08a) h4Z)
 (h4U 0x45635362540674367453502114132098675341207814834bc2989203d2a061e5950c841f114930cea84260f8062e0130210a44450608a413003e089) h4Z)
 (h4U 0x3a8a022b2a3193b1243ab0ba981090984c3b29a1082bc8c1629d88d0416234112eca864207699089765432103e0c444bb2a190822e61261d94d08414026130eca86420ad12889765423103fc5844bb291a082302a261d950c84134145a02a04216049206086403e148) (h4N h4Z
 (h4U 0x67152260653674146554435132120786951243073610cbb429920847a511e5a14d0482322832f0ca684031f0a1e01301442504486409106803e089) h4Z))
 (h4U 0x6745236175573632467085742540143210678951230438e1133c4a891a01c708661d9508c40d548930eca862405a24298765431022d120c4bb2a19081cc62225d950c840e530512eca864027298187965342102e0643c4b29920815631261d950c840aa18530eca86402550c1987654321037c314c3b2a19009be187405406208a0920b003e1c7) (h4N (h4N (h4N h4Z
 (h4U 0x38a9b1ab1b20b3a82109211a8844bb289a104e630740540842c41242243084a05806203e02b) h4Z)
 (h4U 0x1d44d411cd8d89c551599481050c842255d88c4122364112cea24860f3b1098765431206f58244b3aa189041c89261d94c85020c24930eca6482110922c8160210a822903045407003e0c9) h4Z)
 (h4U 0x2a2293ab219b23912b9b3a32990080884bac3192083549129d6190c4812c4854eb0c862049624179856234106a8c23d42b1a090258609ea158d04092c302ed2b0862408e0a2769584310247050b3acc1a0902381899d660d04091c0c3822884c0848c814814803e148) (h4N h4Z
 (h4U 0x5146366754016342540231423510987654321094c51640b01085812884605206086403e02a) h4Z)))
 (h4U 0x50c8c8a46e108a4a6ec488eccae062224114eac4260867b207986534210199883cc32a19080ccc219e6150c840c86032cf0a842603e23096785241301f1143c34aa10980fa4c1e1a54904c07d250f0d2a428606712498765243101f8684c3b2a11880fc32225d950c840cc182ed12a842603d8b076895241301ec543b4c290a1819a29340540842910c106203e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x1d894c5dd809598d150494cd04819e6144d08269842f12ca84621368c497865341029bc60e80a80c05242243204a05107003e06a) h4Z)
 (h4U 0xce82e8caa6c4a6024a6a860442c28130cea6482108a3089675234107405844b3aa11883ee28a61d948d041cf0e130eca84620fb062c8160210b02510520920c103e0a9) h4Z)
 (h4U 0x22b1138aaa1b312b8438b22a018a189044bb2a189021e91225d950c8410f484d12ea24860aca41987653412043ca24c3b29a10821e50a1a5d4850c1592830f2ca86420ce0a487965431206705143b4aa190820a1921da550c481050c5c02604215108c0c812803e148) (h4N h4Z
 (h4U 0x105c8d009c619d5989591540c50c4825e1944d082216212f0ca2684106b089786513420831824b43a98a10400a225a1d4904c1fe50912eca864210ca24c81602109412443085806803e0c9) h4Z))
 (h4U 0x28a431bb2a1922b1b8aa23b2819100884bc2b2109828780a61d950c80542c02d50ea62840989446a785401234b4a0cc52b9a0902622a25e9610408d2d142d14ea864207a0688a956314203d0324bc2b2109820e18a5961d0c804ea0c348242450610b011818203e148) (h4N (h4N (h4N h4Z
 (h4U 0x392188b29b2292ab1218a19084c3b2a19084eb08740540604941121842503205806203e02b) h4Z)
 (h4U 0x76125620654617335635345142120867954301276212344baa18813fb08a259d50c04a332910f2ca804631a8a2e01301482424506109087003e089) h4Z)
 (h4U 0x2bb1322ba392ba1832a2318089099033c4a909a037cc0661d948c501c4144f2d0a84620e2864c8160210a84460508940c803e069) (h4N h4Z
 (h4U 0x19c851d59960595cc94c1085048c25e1950c8425a4a0d30ea8624130241789651234098c3170098108541224308520980a803e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRLLL : E19B.Tree :=
  h4N h4TRLLLL (h4U 0x9d4d85945e1c90c1d9496051a451cd00c841da61500c843485130eca860420fc24987654320107e114c3b2a190803f086619d508c403c44930cea842601e22298675421030f110c4bb2a118807849225d95084c03c24512eca842061e12165987403211647044bb2a19080a8321e259508c4052188f12ca84260290c2789654210314860cc3b2a190806e2a1e259508c4027148f12ca84260138a2789654210309c50c4b3aa190806e1a21da5508c40270c90ed2a8426013862876954210309c30e80a80c212819003e2e6) h4TRLLLR

set_option maxRecDepth 100000 in
private def h4TRLLRL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x5158d19415919cd44c0c84949042259d50c8426014530eca8642133064987653241097831640b0108581284450520980c103e06a) h4Z)
 (h4U 0x6c4ee8a4c4ea04aca8a860826226412cf0a84260f0a3096785241307811434bc28a1183bc4a1a1e54850c1df248ed30a64280ef8b0c8160210b025085406406203e0a9) h4Z)
 (h4U 0x6ce2e0ca46a8e46ca28ec6ae80424620cf12a68420ac29067895432104f94244bb29a1082ba89225d948d04163444ed30a86420ac14876985342104f8a24c33aa19082ba492619d4c904163245902c04216023085407003e108) (h4N h4Z
 (h4U 0x1cc8591dd5d89195c550d50c8448c19e6144c811cc84530cea62840dd42178965231408f4514c3b2a1900c64285e1a548c502370c530cea8604315061d0150181248448620980d003e0c9) h4Z))
 (h4U 0x738416650654568743463725831023121067895102433321434bc2890219250919e61448c107e844cf30a246803f421986754231036c924c33aa190816448a619d50c804b2242eb30c68042720e0976854321034c644b3c2a109817c30a59e150840cbe18330eca86420610a89786542130284514bc32a10819422865da14d0840ac0d12ed0a64820690649768541230290314bb42a090194818720580610a111815003e247) (h4N (h4N (h4N h4Z
 (h4U 0xd499899518158d4104c50488c340540842c09242243084c0610a803e00b) h4Z)
 (h4U 0x109ba3399ab8b2283a312a821090983c4b29920841ec219e6148c5021660330eca48620f89509876524310710a44c3b2a190839c50a5a1d50c84201282ed30a428610d862c8160210a82460490620a803e0e9) h4Z)
 (h4U 0xb219810b3b2a3992b21baa1a81210884c3b28a190292c4261d9504c814961112cea8426091a30896752413048d144c33a90a1831c89261d94d08415316130eca86420a98a898765432106a4524c3b29a1082a21c261d950c841510d1902c0421504510910c103e148) (h4N h4Z
 (h4U 0x22a8a3292b1a130b1a989002118844ab5210984a248a295a50c40a492430b34c48621288c485a963401292460e01a0920a303804908c0a80a803e08a) h4Z)))
 (h4U 0x4a8ce2e8c40ea8ca8690c4b0a2e0626420cf12a4028631428896752104320a1233cc2891820c10899e61448d00608432d0ea846205f24296875423012f920bcc3299208184491e619504c80b9244f30ca826045c92187965432102b05443cb2a189013c28a1e5950c4089e14312eca86420538687896542310268313c4b2a1180934187405406108c0c80c403e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xb2918b2391b2ba322821a908990620b01109a02822423105407003e00a) h4Z)
 (h4U 0x61433016475647563474550222113089675132407f18844b3a990a040e8c261d94d08420c0e130eca8642106868c8160210a88288488608a403e089) h4Z)
 (h4U 0xec842062ceca4ce688caa86a68424210cf2a628047bc2286795314203de10c3b4aa190831090a1da550c80588482d2f0a68240c8122697853410264090c3cb29a09030e28a1e594d040987143a02a03084606406406403e108) (h4N h4Z
 (h4U 0x190850d95c58d5190c950c0d4840841a25d508c421c904d12ea846030e481a9875243108718154c3a92180c38c06196a4c90421c0c50cb52648030e061c41412242844a0700980a803e0c9) h4Z))
 (h4U 0x38aa2b89a3022ba931b139a301910a0844bb29218821494225d9508c410a49112eca864208aa4498765243104c9184c3b2a11882648a261d950c8413344930eca486209a93098765423104d49444b3a921882682c2259d508c4134151a02a04216046106086203e148) (h4N (h4N (h4N h4Z
 (h4U 0x9851059d94d9508c15488450c340540842941121882443045806803e00b) h4Z)
 (h4U 0x4a26ca6e8a26ecaace84880c244620f12ca8462102308768953142086180c4bb29218839a34225d950c841ce18930cea628410b8c1d0150210a42448608980a803e0a9) h4Z)
 (h4U 0xa42ee68a8e4cc2a6cae8a864c6824021882a0490620b00d006803e008) (h4N h4Z
 (h4U 0x9059d144998d518d1d40cc49084261d94d08425e26130eca864212f928896752341093058640b01085812884485106086203e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRLLRR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x46ca80ea6cac42cc8a208462a64130eca246812a310896752134094d84640b01085421442443045806803e04a) h4Z)
 (h4U 0x51645074266435216574530212431089765342107e5484c3b2a190837aa1225d94d0841fd44930cea86420ff124c8160210b022903045407003e089) h4Z)
 (h4U 0xbb2a42929a32b91b03213899820b10833c4a9a108230a419e2550c840ff508ed30a864208c14876985342103fca24c33a9a1082c229225d950c841610c9902c04216028a0980c203e0c8) (h4N h4Z
 (h4U 0x23a99320aa0322ab213b1809b911884b3c29081a3d1091a5e1448c11e884530eca86420f0c2187965432108b850bcb429a1084801925da150c482400c530cea864211b061e0130141248460610a812803e0e9) h4Z))
 (h4U 0x7398157865344728364064355462013210a97653210436a2854bab19082179122a5d58c4810bc88952eac620485e4429876540213391444c3b2a10099c8a1261d950840ce450550eca6842073868a87653241039c32543b2990a01ce18b10580680484608b003e147) (h4N (h4N (h4N h4Z
 (h4U 0x31ab22aa2328bb1208281199084c3b2a19084e2187015049810a190288488608a80b003e02b) h4Z)
 (h4U 0x18d455d8c5191c8c08d915008854c42619d4d08421d52130eca86421042849867534210760524c33a91a0842a28a25d950c842260c912eca6482112862c8160210b02450520980c103e0c9) h4Z)
 (h4U 0x5475366415564345362378210321210097685324106bd224b43a9a09031890a5a1d4d04098c48312eca84620d512479856432104b0913cc2b21900a58485e2594d04811f144f12ca682048f8a19786534210458324bc329a10822818a5e194d0805140c3882844848a0c41441c003e168) (h4N h4Z
 (h4U 0xe48aaec8420a6886ce20664c842112eca8642127a48987654321095451680a81085812303204a06086403e04a) h4Z)))
 (h4U 0xcae6280a908ca26a84ed0eca86e4062420d0f2a860423942468795432011ca11343caa19080e5086619d4d0840d544930cea682406aa22986753410235510c4b3aa1908184512259d50c480c228512cea8620461141987654321029c624c3b2a189014e30a61d950c408a718312eca684206a0a489765341203505144bb29a0811a828720580610a409806803e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xce2a4ece40ca8ac6a86a46282410f2ca2468133c2167985324109b462640b00c21482242824c05106803e04a) h4Z)
 (h4U 0x26744065275361663754510332142089675123407418844b3aa09183eec22259d4c49021746130eca684210c070c8160210a84288488608a803e089) h4Z)
 (h4U 0x19d4c51d8951d85518194dd4c0850c8425e194c90054e8452f0ca64820a7421978653412067d414bc329a08133ea06259d50c8419328912cea86240b994289675431025cca0bb44aa18902fa189da2550c4097d0c3c0260250450620980a403e128) (h4N h4Z
 (h4U 0xea8cc86e4ac88a6c8a246004622130cea6820521941968574301290c50e01a11242303804a08a0920c203e04a) h4Z))
 (h4U 0x123a832a22b1b29a2b23c3919809089044b3a992082928a2259d4d08412644930eca46820a493098765432104989244b3a9920822e2a2259d4d0840ed14912cea46820850a2987652341045c384c3b2a19081da19261d94c90410a0c5902c0421604a40a40c103e148) (h4N (h4N h4Z
 (h4U 0x1ba0b30aa39a1339aaa1a91a130884c3b290a1839708625d950c04a2f14330cea8620517861d0150184250444640920c803e069) h4Z)
 (h4U 0x6354412605646247463750123523109876543210741184c3b2a190839e4c225d94c9041ca16130eca86420e60a2c8160210b025105206086403e089) (h4N h4Z
 (h4U 0xb31aa1ab0b11aba2901921208084bd32892184b028aa5d948d0425714350cea8642129062a96752431091c30e20a2122222302520920e012403e08a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRLLR : E19B.Tree :=
  h4N h4TRLLRL (h4U 0x617575630624755046177326543432121087695142301d11443b4a892180e88925e194c9040662912f0ca684203314487965243101a0a0b4bc28a1180e64a1a5e14490c07324930eca48620318d09876532410180644c3b29a1080c031225d9450c8062182cf12a84260390b067895142301c45433c4a892180e229320580842c414106203e1c7) h4TRLLRR

set_option maxRecDepth 100000 in
private def h4TRLL : E19B.Tree :=
  h4N h4TRLLL (h4U 0xe4a82490ec6aa8d0ee70480a8ecca60624212cf0a486201831096785423100c1844b3c2a1908060c1261d950c840336034cf2a8640225a60867954321006128433ca9a10803092219e54c90401848912eca864201724189675243100a91844b3aa11880548a2259d50c8402a4492cf0a48620129909678542310094c44b3c2a190804a612619d50c8403930312cea48620248b089675423101245444b3aa190809229261d9490c404a0e130eca8462025068987654321012832680a81084910c203e2c6) h4TRLLR

set_option maxRecDepth 100000 in
private def h4TRLRLL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x94594c59955018dc9410c90c448261d950c8424a4a130eca8642124248689753412099120e80a81085812243084c0610a803e06a) h4Z)
 (h4U 0x164265487147234606546305213210879654231070d8433cc2918a03acc0661d950c841ce504f0d2a86420eba81c8160210a30284490620a803e089) h4Z)
 (h4U 0x1321a3093a8398b3a29b21a28289909054b3a92018ac4c81e61948d040eb620f30ca486207db08798652341044d8133cc2a0990260c065da15084c0fa4612ed0a462808ea2868795312403f0983cb42918a023c4a1da614c49015f161a02a04214886106406203e148) (h4N h4Z
 (h4U 0x33a291b8ab213282b1ba280a1199084b3c28982142d091da2545080e1e84512eca68421170c879865412308a86144bb29810a46830661d9508c063f0c912eca820651d062d0150181250450610908b003e0e9) h4Z))
 (h4U 0x1e1194819c5d1959d4d014c9950cc50884261d9490c048e84530eca48620474219876534210359444c3b2a190817aa0a61d950c804bd50312cea648206b14489675423102f4a144b3aa118097a5065e195084c0c61452f0ca84206630a17968541230318313cb42a090198c187804c04a0890c812803e187) (h4N (h4N (h4N h4Z
 (h4U 0x104985891914d50c0d894c408431050890914182290490700908a203e00b) h4Z)
 (h4U 0x24ac8aecd0e428eaca86a608246420f12ca6482103308678952314084980cc3b2921883d864225d94d0841cd3050ed2a46820fe981d0150210a42460490620a803e0a9) h4Z)
 (h4U 0xb292b3a10a14339b2822b9281a1889044bb289a10296c41e2594490c14e61130eca86420b03018976513420411283cc328a11820a92225d94508c14648930eca864209e2418976513420520c84c3b2a190833a60661d94d0841a50e1a02a0421444490610a803e148) (h4N h4Z
 (h4U 0x4a8cca8ea48e60c8aa6022426480cf12a8246126301679852413094031640b01085412242a04a0640b003e04a) h4Z)))
 (h4U 0x329a39232bba8a1c39303a32aa1881910833cc28902196d0921a5d4d0408718450d2ea6824038c2197865423102dd424c3b2a1188172a0a61d9508c04b950312eca824605a12289765412032d090cb43a9a108152321a1e5504c809b184d0f2a826044d8c198675431202e8314c33aa1881174187205806208a0a20b003e1a7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x491990dc9458d519d540c48d084261d9450c824f62130eca864212fb0289765312409ac58640b01085442242884a06086203e06a) h4Z)
 (h4U 0x3930a0392b318b2a1a3299820a91084c3b2a09183cac2261d95048c20944930eca86421060a4c8160210a902884886086803e069) h4Z)
 (h4U 0x1a0851551158d51d81d9451c80c48c841a25d4480d141848f0d2a426089442298675342103ca10cc33aa091831250a61d95008c57f2832f0ca84620c18a4978654231060850cc3b2a09182e218a61d95048c16a0c3c02602824888c0c812803e128) (h4N h4Z
 (h4U 0x4c6aca84f02a80c8a68ca2086644210cf2a4826105b108679542130891844b3c2899203b094259e15084c21548930eca86421208b0d0150210a223024906106803e0a9) h4Z))
 (h4U 0x194c9d945505950cdc9911895004c08421e594d08411f9050f2ca684028fc81a7958342104711153cac1a100a38885e9a150c84116288f4d0a862408a1427a68543102450a0ab44d218901e81895a2690c408f40c382290450620b00c40a403e128) (h4N (h4N (h4N h4Z
 (h4U 0x498d9c9194d195101548cc448320580842c09422302884a06086203e00b) h4Z)
 (h4U 0x9c58d9d0541049cd58d5014c990842a5d950c40a2964130cea24680e63108976521340731844c3b2a1908394c0a25d94d08421844530cea864210c122d0150210a443083045407003e0c9) h4Z)
 (h4U 0x75631474654278760643554620133210a9765342106b228543b2a18902a9112a1d950c8415488550eca86420b3c41895764231068c3244abb2109834618a69d589040db10c3882c03405024a0640b003e0e8) (h4N h4Z
 (h4U 0x33ab312a2a1b212a99098201188844d32992084b060a269950c842453030cb4e684212e062956a73240196c30e02a2130212320510910a40b003e08a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRLRLR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x1855c09d8119c590d94c9050d484261d950c8426a46112eca86421269908976543210984c2680a81085812482503045106403e06a) h4Z)
 (h4U 0x8cca6868ca84aea86cae40264420212cf0a48620faa44a7685432016f120bcc329a0093724861e59490c41f2148f12ac68402d98a1c4141248448620a20e006203e0a9) h4Z)
 (h4U 0x8a8ac2ca68a64ec82ea66ec4640204214f0ca682408fa8897856321404e5414c3ab21809206a05e9a14c50811f288f2b0c624809c942895764031240ca0b3cac1a0902622a1a255cc90414a148d12ae86042968a18659734210528343b2cc18a102621921965d00c852d0c3812844c0844c812819003e188) (h4N h4Z
 (h4U 0x23b28930a332a182b239281a9190884c3b2a180943b091da6150c409f984530eca86420ef42198765421309005143cb29a009466286259d4904c2400c4f0d2a8602519861d0150181248460640940c403e0e9) h4Z))
 (h4U 0x8c642e42ecc6a30a480c8632e6aa08642130eca860424ac249876543201256114c3b2a190812b08659e150c840af4492cf0a8624057a2296785431022bd10b4c3aa190815e491a61d50c480af244d30ea862045792178965432102bc523c4b2a189015e289e25950c408af1430ed2a864205786487695431202bc3143b4aa188115e18720580610a40a80c803e1e7) (h4N (h4N (h4N h4Z
 (h4U 0x59480c99058d59500d44c8904320580842c09441482603045106403e00b) h4Z)
 (h4U 0x9c55d88d18850d94d15c901944c842a1d94c9042200c914eac4820711861c4150240b804844a0640b003e049) h4Z)
 (h4U 0x219484185d9d155cd9d189510c8c484219e548d005468450cf2a46820a3421978652431064d224bc329a0902e290a5e194d04097148312eca68420d712289765342016b890c3cb29a1082fc30a1e594d08057e183a02a03104506205207003e128) (h4N h4Z
 (h4U 0x19d08c0919dc595159440d4c8904225d94d0842534a112eca8642126a48987654321095518680a81085811902503045106403e06a) h4Z)))
 (h4U 0x189514189d09d84d45d990d5e10cc0450826195d0c840d164130eca82640403089876543120201824c3b2a1908100c0a25d94850c06945112eca4826034a2489765243101a5114c33a90a180d24a2619d4904c06924930cea48620349229867521430218544c33a9209810c292619d490c408614512eca428604306889765241302183244bb29218810c18b40540842940c80c103e207) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x33a2898b3132832a219021a98890343ca9081a4c5091da6144d00a4d84512eca648213706489765230419b431640b00c0942230290484680a803e08a) h4Z)
 (h4U 0x1d88c0d58d8951c5d991510044948c261d94d08421646112eca86420df1908976543210730c444bb2a19083ce61261d94d08421226130eca864210a128d0150210b024903045106403e0c9) h4Z)
 (h4U 0x19d0d4984d59d891d415d0d500508c8419e6144c1099e848f12ca46280a2c219876534210658c44c3b2a118834061261d950c409793032d0ea68420b98c8968754123063c614b43aa0901ae83065da150048da10c3a02a03104888a0910b003e128) (h4N h4Z
 (h4U 0x1511d0959589118cd94c408048c41e55a0d04824724514cb28420723121768a52430191462608a09282213405028c0c806803e06a) h4Z))
 (h4U 0x1ab232891ba2ba429838b21a810a09904c33aa1908256a4261d950c84129508d0f2a428609aa81986754321043d284c3b2a190822091261d950c8411e484d12ea648208da418796532410520524bb429920828a1925da15084c1470c5c0260421450608a413003e148) (h4N (h4N (h4N h4Z
 (h4U 0x4a68a4868aa808262a406421882814888a0c41422483804905106103e00c) h4Z)
 (h4U 0x74613720764654763554521433210867951042384e1434bc292009c130925da14c50822c28930cea642811b142e01301422504446209806103e089) h4Z)
 (h4U 0xca86cea2a8c428c84aa684200664210ecb286420e4421968a73412071d214b3d41a108372905a6a1d0c841c7308d34f086240dc981c0940a603205205205407003e0a9) (h4N h4Z
 (h4U 0xa6c4ecc8ce6a0ca4a808242626412f0ca46281240a279685321409203170098108542248460640a212803e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRLRL : E19B.Tree :=
  h4N h4TRLRLL (h4U 0x21b438bab119923b2b38aa3aa32a190108084c3ab2190806b82261d590c84020c0930eac8624010602987564310208300c3ad32190803b1121d6990c4801d8850eb4c862040ec419576a43210075124abb52189003a88a55da90c4081d442f52ac864201a9887a95643210080c23d4ab21890040609ea5590c40820302b314c864200e944598a643120074a12cc532188103a505e25a90c8401d148f12d4862400e8a27896a4310207450d20920c416006803e286) h4TRLRLR

set_option maxRecDepth 100000 in
private def h4TRLRRL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x3451503764621547542061433210896753124097584640b01085481442443045206803e02a) h4Z)
 (h4U 0x751332617606725654335042542110986753412077948343ca989203caa061e5950c841ec14912cea46820f6864c8160210b04450520980c203e089) h4Z)
 (h4U 0x641560453732644586734516203151207698543210401283b4c2a190823691261d9508c416146130eca86420b32227698543210500c83b4c2a19082b462261d950c8415d161a02a04216024906106803e0e8) (h4N h4Z
 (h4U 0x13aa2a3113228a9b43239809a189005433aa19083f049261d94d0841bc2432d0ea68240fc0a2a7865431206f050d33caa19084061921da54d0482030c52ed0a86420f1861c4140a44450620a11241c003e0e9) h4Z))
 (h4U 0xa862eca88f0c6aa1082ee6c4c860426420d2f0a204866542887695314021d21143b4a98a100e90865da1508c40d22892ed0a824605694297685412032b4a0cc33aa11881bc48a619d508c04de2432cf0a864206b0c896785423102b0624b3c2a091813c30a59e150480c9e1832d0ea864206a8a896875423102d0514b43aa118096828720580610a411207003e1e7) (h4N (h4N (h4N h4Z
 (h4U 0x109b319230b2aa2022a89199084c3b2a19084e68a320580842c09481482603045106403e02b) h4Z)
 (h4U 0x62e4a8ce62046cea8ca6c08a42642152eca862051032098675124306f98844bb2909a037cc2225d94d08421e44530cea862410f124d0150210a443043045407003e0a9) h4Z)
 (h4U 0x376453824704376465754765021113208a675210346b1904c3b28a19022ec4261d9504c811761112cea286409423089675413204a11444b3aa189035289261d94508c12526130eca824609292889675421305405844b3a920982a02a225d94850c1ab149902c04215045106086203e168) (h4N h4Z
 (h4U 0xc862c6ae028c4cac8a0a4426862130eca8642129a30987654321095098640b01085812882903045106403e04a) h4Z)))
 (h4U 0x1325683576548206237674257544012310987651204325e1244b3a9a0810f908a259d4d04807c8432ed0a86420612489867543120285214c33aa188114290625d9508c40c530512eca846026298187965423102e05243cb2a109814028a1e5950840ca01430ed2a846205586487695421302743143b4aa108193a187405406088c0940d003e1c7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x6714325626540763540542331120986752140399211680a80c2128224320484610a803e02a) h4Z)
 (h4U 0x185510d5d90d495cd945ccc81008442699d4d0086022830f2ac68420fa8a496a573412080c5143cab1a0813c62865e158d0841db0c930eca86420d9861c1141260430640a412118803e0c9) h4Z)
 (h4U 0x12b39a30b1a38342a43a9abb00a11908344ba90821ab309225d94d04090f84512eca6824087c219867534120660a14c33a9a0813305065e194d0841971492f0ca68420cb0a2978653420165850cc3b29a1082ec18a61d94d0805760c3c02602904888a0c413003e148) (h4N h4Z
 (h4U 0x3a32b09a213abb02a320b91882899054abb21908446192a55d90c482230c514eca4820721061c8148240b80460520680a803e069) h4Z))
 (h4U 0xe2caace6c46e802a4ec84aa880624260d12ea4826092b1068975421304958434c3a8a190234641a61d504c811a31130eca684209e0b098765432104f0544c3b29a10827a1c261d950c8413d0d1a02a0421482888920c203e108) (h4N (h4N (h4N h4Z
 (h4U 0x5d914598dc9914c91494450c340540608941111882423105806803e00b) h4Z)
 (h4U 0xac6e82c0aecce4a8c6a8428a66240d2f0a6204905c24689751240384a114bb42a1810c625225da1508c06322892f0ca84063180a2e01301422424506409087003e0a9) h4Z)
 (h4U 0x8cc68a8ca64ac8a86eca60264420212cf0a86420de2488a756304216e49234bc2a009937048a1e994d0841b3150f12ac62480db0a2c4142248442620a10e006103e0a9) (h4N h4Z
 (h4U 0xa62ca4ec6426ac8a6a80426c8420f30ca648212cb10679854123097580e80a81085212243084a0640b003e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRLRRR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x209a9a0b2932329321929802090854abb18a104b850a299d490c064e2834b2ce682412e0a286a572340193850e02a1121230380490890980d003e08a) h4Z)
 (h4U 0x1515908951d095918dd8d404c8c404219e54c8502034854ed0a86241012418a6574320172090b2d439a1083b62915a5e0c8501f2144ad4f086024d98a1c4140a44450608a40e006803e0c9) h4Z)
 (h4U 0x3909b02b0b3a3b21339aaa1a29910884c33a92180a6d08a619d490c40f684330cea84260bc30298765432105dd80b44baa08192da28619e55004c96d0c3902c0290448540940c203e0c8) (h4N h4Z
 (h4U 0x239b1b30921aa384238aa900a8a1904bc32a19083de5125e1950c841ed2852d0ea246811294198765342107bc624c3b29a1083da30a619d484d022518330eca86240ec862c8160210b08520890980a803e0e9) h4Z))
 (h4U 0x5816745350174662756273450322141096785412303f1184c3b2992081d654261d9490c40fb2912f0ca826407c14169785312403d898343ca918a01ee4a19e254c8500fa161902c0421608a206206203e0e8) (h4N (h4N (h4N h4Z
 (h4U 0x28ab9b22b0aa2a1821189901084c3b2a19084e41871050490514181284490700980a803e02b) h4Z)
 (h4U 0x58dd194dd508dd585189500c88044261d9508c41eb28530eca84602f5941a7856423107ac5153c2b21180bd628661d950c841c90c530eca86402e4861c0948248448620b011418403e0c9) h4Z)
 (h4U 0x732651674536457205716543403122107689524301592114c33a921882bf085da69450c81b21c130cea68420c40c88976532410620624c33aa10982f030a61d950c8057718312eca64280d00a2897654301261450cc33a9892034018a619d500c49850c3902c0302520890a812803e168) (h4N h4Z
 (h4U 0x231a9b3a22b9a93132908180a1084c35299200ca2511e5618d004a57282ed0b464083288a2a59683410295c50e01a0530218320508940c406803e08a) h4Z)))
 (h4U 0x1d490d95018955921ccdc986150804c85019e2548410c86848cf30a4260842422679852134021210cc3b2a10981b848a61d950840cdc242eb30c08642708e0967853421034c644b3c2a118815e31259e15084c0a31852cf0a84206518c197865324102dc524bc32a109813e28a5e1950840c9f1432ed0a648206b06497685421302f4314bb42a108197a18720580608a411415003e207) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x33a9a132ab933a89aa082119a1084b3c2918824c3089e619490c425a842f30ca486213806268795243019b430f00980a4122228304520980a403e08a) h4Z)
 (h4U 0x613552643476815603565024131420689752431081d88344baa1188414c21a61d44d0820132130eca684210c870d0150210a41444490610a803e089) h4Z)
 (h4U 0x1a1d0c4859c59d550c1951059480cc48225d58d00856790912eac68204aa482897563412055240cc3b291820b4618a61d948c051a30c3882a03804a0490640b003e0a8) (h4N h4Z
 (h4U 0x1595d5099154d911d8c08c4c480429e594904c2471450ed2a8462124864786953204190c31620a0524224308508940e012103e06a) h4Z))
 (h4U 0x151c50d9dcc58194d15cd891c80d4484261d950c4812e488d12ea62840a8a419867534210434c84c33aa18901e261219e544d0812530330eca84620a90a48796543120554514c33aa11882961921da550c4814e0c5a02a04216048c0940c803e128) (h4N (h4N h4Z
 (h4U 0x19d148c4dd518dc18dc914051488c421da544c091d4848ed12a684210742179865431028d0643c4b2a0811c6430661d94c9042300c912eca604291a861d0150180a50450610980a203e0c9) h4Z)
 (h4U 0x14652656346475076215403214321098765341206eca84c33aa18903a450a5a1d508c41d0282f0d2a86240e6862e0130210a824888c0c212803e089) (h4N h4Z
 (h4U 0xa62ca6c6a88e424eea8044c22a6112cea48621328a8987654321097451640b01085812844605206086403e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRLRR : E19B.Tree :=
  h4N h4TRLRRL (h4U 0x1491950a1d990d4858e01854d61cc0449021659d0c0848f54130eca846203c29098765243101e14444bb299208100a1225d9490c406e46112eca84620372288976543210209124c33a921881124c2619d508c408925130cea486202e8b09867542310174544c33aa19080c4292619d50c8406814512eca486204807089765423102403444bb2a190812418b20580842c08a20c103e207) h4TRLRRR

set_option maxRecDepth 100000 in
private def h4TRLR : E19B.Tree :=
  h4N h4TRLRL (h4U 0x230993b2a0b8240b231299cc0b93b282990833c4a890218950919e2544900c4a844cf12a24860254219768542310131224bb42a109809890a5da150840c4c482f30ca8642028988978654321013cc24bc32a189009e60a5e1950c4084f30330eca86420281249876543120140914c3b2a18810a04861a5d4d0840361912f0ca86420108c49786543120084614bc32a18810423065e1950c8403e0c92f0ca862401f06297865431020f830e80a80c41140b003e286) h4TRLRR

set_option maxRecDepth 100000 in
private def h4TRL : E19B.Tree :=
  h4N h4TRLL (h4U 0x3a310aba432a1bb083b21311aa1a9418108834c3a90821835091a61d48500c1a844d30ea428600d42197685432100f1224bb42a189007890a5da150c4083c482b12ec20864229a078965432100dcc44c3b2a190804e61261d950c4802730530eca862041398198675423100b4924c33aa109805a48a619d50840c2d2432d0ea84620220a49687542130110514b43aa10818882865da1508c403f0c92ed0a842601f86297685421030fc30e80a80c41140d003e286) h4TRLR

set_option maxRecDepth 100000 in
private def h4TRRLLL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x2baa2a2132a98b3b11811a189008453b2a1009ca22866961890c06490c8f4b0c460832b8627a5962410391030e20a0320a28310508920e012803e08a) h4Z)
 (h4U 0x5c94dd5994d0058d1895100c48944225d94d0841cf4a130eca86420eb0a2d0150210b024506406086403e049) h4Z)
 (h4U 0xab1ab0a2bb1b11ba02931a38211188844bb2a11882b08c225d9490c415845130cea68420a49909867543210524c444b3a921882022c2259d508c410115112cea86420998a29876524310568384c3b2a11882b41a261d950c841590c5a02a0421604910920c103e148) (h4N h4Z
 (h4U 0xc2e4a6cacaa84c0e6c2a6082486420d30ea204870d4287689524103832113c4b29892045830a61d94c04923118312eca802651c062d0150181248460640908a403e0a9) h4Z))
 (h4U 0x31baa1310babb2118193b241aaa00a1890343ca8918218f089a1e5448d00c78432ed0a684206aa489768541320305214bb42a09811829065e19508c40d43092f0ca846205d18297865423012e8c0cbb42a11881565125da1508c409d2852ed0a846024e941869754123037c51434baa09019be287804c05208909407003e1a7) (h4N (h4N (h4N h4Z
 (h4U 0x1b42a1b93b21b39b2a010a88a190620b01141a02882483105806803e00a) h4Z)
 (h4U 0x1574356446352651753763024201108967532410744a2453b298120c0450a9a55cd0841d11512f4ac64083010a2a6578342016e4344ab4399200b72192559e1084c1b50c52f0ac84206ee061c0548242450610b011818103e109) h4Z)
 (h4U 0x67253465761254270724645310432310786951204346612434baa188121b08a1a5d50c4810d84312eca46820cb92489765342105ec9144bb29a100af64861a5d50c481911850d2ea86204c88c1976854231064c324bb42a19082e218a5da150c805710c3902c03085088c0a80a803e168) (h4N h4Z
 (h4U 0x2a1b212b1a231a9b39018929080854bab2189049c289e29588c4124914314cea6842122864785a62301491830e20a0324224310508908e012803e08a) h4Z)))
 (h4U 0x7536415476463467512076353542031120697851204321e1244b3a9a0810f708a259d4d04807b84312eca824605930289765412032c980b2cc3a19081783821a5d4d0840a7190cf12a824604d8c2678954120326c60bcc32992081702921e595084c0aa1450f2ca84206550a19867543120274314c33aa188113a187205805208a0a213003e1c7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x2310a9b0a3a92bb3b201a92098904b3c2a11884c6911e25944c90269482d30ea482613198287695314209a4c0f00981085482282904c05206203e08a) h4Z)
 (h4U 0x14589584d19d914c0994d40d1088442619d4d08420714512eca8624103864d0150210a42450610980c103e049) h4Z)
 (h4U 0x714367361046267536345545242131079685132044f2113c34a91a0820908661d94c85018748530eca86042baa4189765431205cca444bb2a08192d45061e5950c8058a143c02602904506089806403e0e8) (h4N h4Z
 (h4U 0x1518c9821d14c4d95d0d50409148c425da14c50820e6212ed0a628410f3089768531420861814b3c2899203a89421da548c5021648930eca8642120a22d01502109812483085806803e0c9) h4Z))
 (h4U 0x1d59141891d90d5d458588914c04490c225d94d0841174a112eca864208ba489876534210469184c3b2a19082348a261d94d08411b26130eca864208d9289867542310460584c33a921882302a261d950c84119145a02a04216046106086403e128) (h4N (h4N (h4N h4Z
 (h4U 0x18b2813b2a39b0aa011890aa184c3b2a19084ec8a320580842c09421482603045106403e02b) h4Z)
 (h4U 0x42acc628e84cc6ce8a86a068a4224150eca4680314064c4150240b80482488680a803e029) h4Z)
 (h4U 0xd0682ee8c462eaa860862ca8a406c42130eca86402b4c8298765432105a640d4abb2189036418aa55d90c409b20c390290380448510640b003e088) (h4N h4Z
 (h4U 0x8aa6a88a6cac644e6c064242802150d2a468032b064786953204195831620a2120a24308508940e012103e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRRLLR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0xe4ca086e08ac4c8e2a2684c2a64112eca68421299908976534210974c2680a81085812502503045106403e04a) h4Z)
 (h4U 0x4ea8ac864a6c6ce84e8ca60824022134eca68420f59448967534012788a0c3d2b1a0903d628a9a55cd0409e214330eca86420da861c1148248442620b011218803e0a9) h4Z)
 (h4U 0x2c860a8ca8e4c6c86f0ca62a40e2624130eca48620b2a309876542310595142c53b10a182ce68225d94d08410a32112eca86420851888976543210454c24c3b2921882824c261d9508c414125130eca86420ac92489675243103f85844b3aa11881fc2a2259d50c84119149a02a04216049106086203e188) (h4N h4Z
 (h4U 0xec842aa2ca860ac8ea48c0648624210cf2a260490ac2479685231407b210cbb42990a0480509e5a14d004a312830f2ca860251d0a1e01301442504446109806803e0a9) h4Z))
 (h4U 0x1d94c495c9891d4194cd5926190500c4481e2595004c8808510ed2a820644042498765432011da114c3b2a19080ed0865e194c9040d34492f0ca8264051a22978654130228d10bcb429a1081a64a1e5a150c480a3244f2d0a8620451921869753421034c54434baa189014628a1a5d50c408a3142d0f2a6482069864687954132028c31343caa098114618740540620920c20d003e207) (h4N (h4N (h4N h4Z
 (h4U 0x9321b12ab20a3182a189901084c3b2a19084e81871050291114188284490700920a203e02b) h4Z)
 (h4U 0xcae2aec40ac28ca0e86ca648826240f30ca86420f8a48689751432082d20cbc32921883e064219e5450c820e302f2d0a4268111062d0150210b02460490620a803e0a9) h4Z)
 (h4U 0x5367215454637635073166420412321078695120436a61244b3a9a08125708a259d4d04812b84330eca68420d69449876534120604a14c3b29a0813025065e194d08419f1452f0ca68402cf8a1987653421064c324c3b29a1082e618a61d94d0805730c3c02602844a08a0c413003e168) (h4N h4Z
 (h4U 0x3a132b21b2ba03092a0189218a9070098108541244460610a112803e00a) h4Z)))
 (h4U 0x5467634526475343576573283242011010975683241034212432bca09180ff08a195e50480c7f8434af0c6842068248a5697421301fd2152b4ba10818fe905ea59508c4079304f52ca846023c981875694321032494452b4a09180ce48a295a50480c672434af2c84620648c475a964213019c613ad4b210818ce30708540910c115007003e1c7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xec8642ea4c6ce8aa8a2c6486420cf30a2648129c2187965420139bc30e80a80c05242243104c0680a203e04a) h4Z)
 (h4U 0x62176145025663455734504332121089765243107952844bb2a11883ec92261d9490c421326112cea48621090b0d0150210b024486206086203e089) h4Z)
 (h4U 0xe8a4c24ccaac28e60ec844a806826420ed12a60284a84286987513024596124c33a9892029b0855a61c900c5a31c130cea86420b90c89867531240644614c3b2a1900ade30661d950c8419615130eca84620cf8a4987654130260850c4b3a9a1082f61a2259d5008c57c0c3a02a03084888c0c812203e188) (h4N h4Z
 (h4U 0x15d88d1c59cd611155914c05098c84261d950c8422924930eca8642114121c41602213405043105407003e049) h4Z))
 (h4U 0x1a3ab3c09a20aa431182a31b100a99084c3b2a189021ac1261d950c8410d604cf30a248608cb019876543120439424c3b2a190821ca09a5e14850c13350330eca64820a30a49876532140518514c33a9920828e192619d4c8501470c5902c0421450520980d003e148) (h4N (h4N (h4N h4Z
 (h4U 0x2ca8ca86eca808a442606421882824828a0c09422483804c05406103e00c) h4Z)
 (h4U 0xec862eccee8cace846a8a48646220d0f2a24068fb42498765312406de10c3cb2a18094642865da150c842370c8f0d2a6820516061c8160184284460540910c803e0a9) h4Z)
 (h4U 0x56174656340376167355404221321098765432106ecc14b3c291a083826061e5950c481c514530cea84620e3064e0130210a844848a0a413003e089) (h4N h4Z
 (h4U 0xc482e84cc4a8c4aa86a06860422134cea468032494186a573240192450e04a41222283105808a0c206203e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRRLL : E19B.Tree :=
  h4N h4TRRLLL (h4U 0x82caeca708cae486068ae84a6d0e244062212eb0c420682d26067985243100712833cc2a11880389219e6150c8401c48912cea486200f23089675423100791444b3aa190803c892259d50c84033444f30ac420682d1a07689524310070c83b44aa1188038621da2550c8401c30930eca486200f1309876542310078944c3b2a190803c49261d950c8403324512cea486200d8b0896754231006c5444b3aa190803629261d9490c401b0e130eca846200d868987654321006c32680a81085808c203e2c6) h4TRRLLR

set_option maxRecDepth 100000 in
private def h4TRRLRL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x862e048a6c80c482aaca4264268130eca286413331089675421309a458640b01085412242884a06086203e04a) h4Z)
 (h4U 0x118958d141951159dd09d40c48448c261d94d0841e946130eca86420f42249876534210794984c3b2a19083cc4a2259d48d041be16112cea86420f38a4c8160210b025105106086203e0c9) h4Z)
 (h4U 0x1451d099dd599cd4501d095500c84c84261d950c8415f604ed30a86420b230165987432105a4704c33a9a0901ee34225d950c480f719130eca864207b0c298765432104d860cc3b2a10982d028a259d4904c1680c5a02a04214888a0c213003e128) (h4N h4Z
 (h4U 0x42aecc4c62e0ac4e8a4a68a284620cf30a284610cc2189675321408e0a14c33aa0811c7c5065a1d4d0482301910f2ca62481158c2c81601882814444a05806403e0a9) h4Z))
 (h4U 0x2c688e0c250624ecac870e6a8a8a046420f2d0a248603eb1079685214301f5843cb4290a1819cc1261d950c8408d602f2d0a248603a25079685214301d1244c3b2a1908194906259d490c40c446112cea84620622287968512430294c83cb4290a1814a621a1e54850c0b030930eca864206b981987653421038c584c3b2a19081c62a3405408424886106403e1e7) (h4N (h4N (h4N h4Z
 (h4U 0x14c994d9518054941049904cc8340540842c09282243084c0610a803e00b) h4Z)
 (h4U 0x22a9a3a29b29b2239393180919080853b4aa118840691299e55084c1eb4854cf0a86240e12418a675341207909134c2ba1810b7e4859e614d08421c148d12ae86403028a1c4141241450610a40e006803e0e9) h4Z)
 (h4U 0x3b0a231abc2939b030a3aa2190288990344ba921882a6c41a25d508c4153610d12ea86420d4b0489675243106751844b3aa118833a8a1e2594508c15a320f12ca82460ad1887896543120564c244bb2a118833c2c225d9490c419e151a02a04214824886106403e148) (h4N h4Z
 (h4U 0x28b18132a9a332a90b20109909a0680a81085812443083045407003e00a) h4Z)))
 (h4U 0x562465718421735064578237635301241089675124301f18844b3a90a180f8c2261d950c8409760312cea248602fa50896752143017d2444bb2909a00e491261d950c8406c48312cea248603999089675214301ccc44c3b2a190816a60661d94d0840c416130eca86420620a8987653421031c384c3b2a190818e1a340540842888920c203e1c7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xae2462c8ee8c6eaa88ca6426420cf12a260852a42487965423109b032640b00c11442212904c0680a203e04a) h4Z)
 (h4U 0x29baaa1b231ab3a192893a010901884533a99020bd450a9e5590c40a021514f2ac60824de0a4a795630142788514ab4399200bb41925961d084c1b30c550cea8240702861c0548248448608b011818103e0e9) h4Z)
 (h4U 0x68752157626275543074265403431120678951230458e1143cb29218829f0865a1d504c81924892d0ea82064ba2417896543120658c43c4b2a1018b04606259d504c097a0c3a02a0310450490610b003e0e8) (h4N h4Z
 (h4U 0x9d51590c94d90d9c8dd94c1048044261d9508c420328530eca8460301941a78562431080c5153c2b12180c0628661d950c841f20c530eca86402f9061c0948244450620b011418403e0c9) h4Z))
 (h4U 0x2b8932129a32a3193b18b9aa18200908453ab1a10827340a29d58d080539a03530ae468208b224a98573421042d1154c2b9a100a16885daa150c48131184ed50a86204988c168a75234104bc322c54ba189020e18962a5d0c409070c382250450680a40c212803e148) (h4N (h4N (h4N h4Z
 (h4U 0x1256135467264650342451132089765432109ccc844bb2a19084ec61340540842c09242302503045106403e04b) h4Z)
 (h4U 0x73152140473637526354642531210697851024381e143cc328a0193ad0921da550c8422a2912f0ca60825158a4e01301442444606409106103e089) h4Z)
 (h4U 0x47155635614453646363530201221097856421306d7014ab3c21081b6d80625e9908c05b4288af2d486402da0a8a2130212320520920c106103e089) (h4N h4Z
 (h4U 0x29aa2a299322b9931b812098900854bab210984b628a629589040e5714352b0c6840328864785a63401291c30e20a0324221310508920e012803e08a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRRLRR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x158495d44d81099d518c1108484c225d948d0426432112eca4682130188896752341099c58680a81085812504504906086203e06a) h4Z)
 (h4U 0x24616354015635264756403521412089765342107e9284c3b29a1084024c2259d4c9041fd16130eca86420ff8a2d0150210b024506106086403e089) h4Z)
 (h4U 0xe264ceca2c8e40c6ace8a868a642420f12ca6024880c28876952103446a123b44a990a01e10865e194c9041764492f0ca82406baa2179685342105c4943cb42a1081ae04859e61504c096e183a02a03104906105806203e108) (h4N h4Z
 (h4U 0xcea24ecc4e20ca6ea48a68a2864212f0ca86420ecc2189765341208e4a144b3aa188146a5061e5950c482391850d2ea682051a8c1c81601882884444a05806403e0a9) h4Z))
 (h4U 0xce428ca6cae80ea48cce62aa86406842212d0ea86420740e08a65740321344644532ba08191323122995d04c089918514cae826404c8c1986751204323c524c33a8920191e28a619d4490c08f14350eca2408647864a87651240323c31543b28921811e187105808a0d014812803e167) (h4N (h4N (h4N h4Z
 (h4U 0x329a312331831a28108aa298904c3b2a19084ea18b40540842c09282243084a0640b003e02b) h4Z)
 (h4U 0xa2ce08acc68aa2f064ac840626482130eca86421132308976543210704c844bb2a19083f661261d9508c41d716130eca864210a0a2d0150210b024904a06086403e0a9) h4Z)
 (h4U 0x3c2329a943aa389b202a339a890219084c3b2a1810b5921261d950c805ac90530eca86420d6481a9576432106c43254abb2189036218aa55d90c409b10c390290380460520680a803e0c8) (h4N h4Z
 (h4U 0x14cd98d50d89514950c48181084422995cd040a572432d0ea846032b8c496a854201395860e01a09282243405108c0c806203e06a) h4Z)))
 (h4U 0x90eaca862ca8ae8646a4cf08e4c062420130cea864206c4449867543120362214c33aa18811b1106a1d94d0840d850950eca682406c282a87653410236140c53b2a19081a049229d950c480d024514eca8620468121a9765342101905254bb29a0900c828aa5d94d04086414312cea864203206489675431201903144b3aa18810c818710508920c41241c003e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x19cd4495859950c95d50084cd0841a5e144c9026a84312eca68421368c496875320419b861640b00c2140a242a04885806803e06a) h4Z)
 (h4U 0x1309b23a9420bbb1b29a282a091890434ba990a0412c221a5d4d0482176052d0ea6428109a84c8160210a30282490610a803e069) h4Z)
 (h4U 0xa2e4ceac2ce8a0ec6ac84a886462420cf12a26408d2422769852341051210cbc3298a103249125e194c8501904852f0ca86042b8241798654231068490c3cb29a09031e3221e59500c856c183a02a03104506085207003e108) (h4N h4Z
 (h4U 0x84cec82cca460c2a8a602a2446810f2ca86421240a4786953421092832640b0108582282460508940c803e04a) h4Z))
 (h4U 0x11449409cd10499d8d51d15c980c4c842699d48410d5464130eca2864076b1098765432104298144b3a8921824e8c2259d5084c15344930eca284609213098765412305449444bb2989202982c261d9484d0150149902c04215105106086203e128) (h4N (h4N h4Z
 (h4U 0x673512635737165675425402141230678951324089e10cbb42a118847091219e54c050a35484d12ea864211d188d01501882282443045207003e089) h4Z)
 (h4U 0x31572765515734606533640231241089675432106dd444c33a9a108396a11a1e54904c1cf5032f0ca86420e70a4c8160210b02460510940c203e089) (h4N h4Z
 (h4U 0x99c41855519095595100c8cc448261d950c8426645130eca46821328a8987654321098851640b01085812842904c06086403e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRRLR : E19B.Tree :=
  h4N h4TRRLRL (h4U 0x71650715466327570246856343534221109a7654310223d903cc329a1080b8c41e61950c8405c610f30ca8642031b0267985432101a580cbb42990a01168c25da148c5008b450f2d0a62480471307968513240238944c3b29a10810834261d950c8408419112eca86420430c17698531240228583b4c2899201142a340540842910c206203e1c7) h4TRRLRR

set_option maxRecDepth 100000 in
private def h4TRRL : E19B.Tree :=
  h4N h4TRRLL (h4U 0x9951916085cc105d49d5a1950cdd200c4842a195d0c804456412f0ca8426018b1097865241300c5844bc3290a18062c121e594c8500346054d0ae8642025aa09786514320071484bc32a0990038a225e1950c4801c50930eca486200ba30987654231005d144c3b2a190802e89261d950c8402e44530eca4862011930987654231008c944c3b2a190804649261d950c8403924530eca48620200b09876542310100544c3b2a190808029261d9490c404e0e130eca8462027068987654321013832640b01084a08c203e2e6) h4TRRLR

set_option maxRecDepth 100000 in
private def h4TRRRLL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x14dc85d954c8dd914d50048d9048225d9490c425961130eca8642125302768954231099580e80a81085282243084c0610a803e06a) h4Z)
 (h4U 0x145d0150c9d895d011d8558c84508c21e59508c41c6610cf12a46280ea30179865432107152444bb29a10839a909a61d48d041d8482d12ea42860ec862d0150210a30304490620a803e0c9) h4Z)
 (h4U 0x29ba298b9301b3a2b1422ba3009211884d33a90821acec8261d9450c80f862130eca826407c30898765432104558144b3a8a1182708c2259d5048c13845130eca284609b93098765412304dc9444bb2989202c82c225d944c90164151902c04215085106086203e148) (h4N h4Z
 (h4U 0xce2640ce8ac606c2a4caa82442860ed30a682410fc2198765432108fd80bb4c2a11884723119e254904c239184ed30a68241158c1d01501282243104885806803e0a9) h4Z))
 (h4U 0x8d5d859e0cd15c18d560c5121d9008448219e544090cc8850cf12a2408634424679851320419a1133cc2899200cd0865a1d50c840d34912f0ca862405f24297865431022f920c4bb2a099018a48a25d9504c08c52430f2ca84620690a487965413202b45143cb2a098115a2859e614d0840a70d12cf0a8462054864798654321026c313cc32a1900936187405406088c0c40d003e207) (h4N (h4N (h4N h4Z
 (h4U 0xb39a2aa2b0a21b281188119084533a90a184e418b04520905141882c0448610a40a103e02b) h4Z)
 (h4U 0x1458951a05dd094d811954c1084c8421e59490c41ee62130eca86420e2b0267985312407fd80cc3b2a19083e2a09e1a548c50214502d0f2a468210d862c8160210a242884a0640b003e0c9) h4Z)
 (h4U 0x6473524651765742605643540123321098765143205a210cc3b298a10340c1261d95008c5856030d2ea86420c80c8869754123061c61434baa0109ada30625d95048c1a70c3a02a0250444640940a403e0e8) (h4N h4Z
 (h4U 0x1584c8cd1d9d419c85410855084c25e194d08424a2852d0ea486212794186975123409403170098108541248448610980a803e06a) h4Z)))
 (h4U 0x33920ab22bb9932c39903138aa198092084b43a890218d90921e594d04085f8450f2ca682402fc219786543210285414bc32a1900942a0625d95048c0c124512eca824066092198675423102a0623c34aa0918134309e1a550480c9a18312cea846205706487695421302883143b4aa1081944187205806088c0a80a803e1a7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x1590591485819cd0d9480cd45048225d950c8424f32112eca864213318498765432109a851680a81085812484604a06086403e06a) h4Z)
 (h4U 0xe28ae4ca46c6a40c42a8660482a28130eca468210422889675324107f05444b3a921883d228a61d948d041fa0e130eca84620f2862c8160210b02520520920c103e0a9) h4Z)
 (h4U 0x843576246545735164787631031212009768532140631214c3b2a1810b16905e6158c90414324914eca642809612289765430213cc90c3d2b2190823e2a21e59504c815b148f12ac80426888a197865431204c4344c3b2a10981f218a5e195084c0ec0c388288482888c21481c003e168) (h4N h4Z
 (h4U 0xd458d049d995d21d951cc091444c81da254490c227620cf30a4268113b0878695134208654834bc292188482a0a1e594c4902192912d0ea8426120944c8160210a242443045407003e0c9) h4Z))
 (h4U 0x19c95c4d980855d91d550cd500c50848219e55048c1294610ed2a4286095a249876542310420a84bc32921882265225e19504c8117282d0f2a824607793068795241304389434bc290a182424919e615048c12e161902c0421604a206206203e128) (h4N (h4N (h4N h4Z
 (h4U 0x30a11b3202b223b01a892290984c3b2a19084ec28b20580842c09422282904c06086403e02b) h4Z)
 (h4U 0xe26a82ece4680ca866aca408a62240ed30a86420ea2507698543210801223b4c2a1908424641da6150c8421431130eca86421138b0d0150210b014444906106803e0a9) h4Z)
 (h4U 0x2b3a11b11c38931a8433aa23082a19084bc32a1900b3908a5e1950c8419c84312eca68420cb9448976534120658a144bb29a08132c5061e5950c841971890f2ca86240cb0c2879654310265860cc3b2a189033418a61d950c4099a0c3902c0310510890940b003e148) (h4N h4Z
 (h4U 0x130a03b20ab1a2a3a9281909a1084c3b2a19084c08c261d950c8425f44912cea46821268b0896754321098452640b01085812882884a06086203e08a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRRRLR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x309a93201bb28b2ab28120a1990844bb29a1084a864225d94d08424c31112eca684213118498765342109a898680a81085812504503045106403e08a) h4Z)
 (h4U 0x15151859055149990dd4c80c488c04259e14d0841f84852cf0a68402fc241897653421071c9144bb29a100b8e4861e5950c841db1450f2ca86402ed8a1c4141248448620a20e006403e0c9) h4Z)
 (h4U 0xe8426c2884caca86e4aca864a6004220f12ac862407ec2278956431023f610d4c32a18901fa90aa61950c408fd48334eca862407e9429a765431023f4a0c3d2b218901fa28a1e9590c408fd143822884c0640a40c406403e108) (h4N h4Z
 (h4U 0xc64ae2a8c4c46e0ea466a08624a280d30ea2406912c2479865431207b610bc4b29a09048030a5e1950c40a3618330cea684031a861d0150184244460640910a803e0a9) h4Z))
 (h4U 0xec7060d0e28ae08a4d0a8e8caa6428642152eca8642073b20768951243025d8833cc290a1812ec21da6150c48098608ed30a864204c30278695124303654834bc2918a0166a11a5e148d040b350512eca462807022489765234103811143cb290a181b25225a1d4c8500b32892d0ea64820599429867532140380924c33a992081c048b205808423045407003e1e7) (h4N (h4N (h4N h4Z
 (h4U 0x159910991950d0944c0808d444302508941141a0288460610910c103e00b) h4Z)
 (h4U 0x2ba2b2a1a1ab2993a3b191810900884c33aa11883d6512259d50c049c22834d0ae48620f58a4a69573401270850cab3c1a1083e419259e14c85021c0c52cf0a86024ee861c0948244450620b011418203e0e9) h4Z)
 (h4U 0x1915c8dc4d159591c1d589cd004d08842259d4c50091e84512cea628408f42198675324106b4a244b3aa189031250a259d50c409892832f0ca86420d00a2978654320168050cc3b29a10830e18a61d94d0805870c3c0260290490890c413003e128) (h4N h4Z
 (h4U 0x7128064106573635655433212410897653421095128680a81085812283203045106403e02a) h4Z)))
 (h4U 0x4a862ee90cec8690a62062a8eca0c4642130eca8604267424987654320133a114c3b2a190819d086619d50c840d248930cea8624069242986754310234920c4bb29a1081a461225d94d0480d230512eca682046918189765342102e05244bb29a09017028a25d94d0408b814330cea864205c06498675431202e0314c33aa1881170187804c05208a0a413003e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0xace286e4aec60a8c8c04a26864212d0ea420872f424698751240397a11700980a2121230320510940a103e04a) h4Z)
 (h4U 0x10bb328a1abb22983b12a0219910884c3b2a1908422c0a619d4d08421714512eca864210b862d0150210a44450610980c103e069) h4Z)
 (h4U 0x1d891c18d140c5a1895d0995054c90c425da14490c1236212ed0a4286091b089678521340639824bb42892182b09425da14850c15849130eca48620d21309876542310690944c33a9920833c2c2619d48d0419e151a02a04214446046106403e128) (h4N h4Z
 (h4U 0xc88e6a2c4c2ac8aeac240606482114cea648212394496a573214091c51608a0530218320508940c406103e04a) h4Z))
 (h4U 0xc4af08c6ec6aca8404aca86408242260cf30a8624089a2467985432103ad113b44aa09902264a1da25508c40eb24530cea82640898a898675423103ac5144bb2a189022619225d950c840eb0c5a02a0421620920c20d003e108) (h4N (h4N (h4N h4Z
 (h4U 0xa642c4ca6c8a08c6a8422461902c0421604a11141482603045106403e00c) h4Z)
 (h4U 0xec8624e0e8cc6ea8a6a8a48c62420f30ca26048eac24786954312071210c3b4aa188145c5065e1950c842391492d0ea684211a8a1e01301442444606409406203e0a9) h4Z)
 (h4U 0x9d8c5d95158158d914951004c88c4261d950c841cb604ed30a86420e5301d0150210a44450610980c203e049) (h4N h4Z
 (h4U 0x28cac6a8ac04c8c48a0644282a6130eca8642132230896752431094c58640b01085812842884a06086203e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRRRL : E19B.Tree :=
  h4N h4TRRRLL (h4U 0x1576682324765160429815437387654320109876543210168944c3b2a11880b449261d95084c05a24530eca842062d121968754321016c704532ba01908b23222995d0c0845918914cae864022c8c28a6574321016460c52bb0821908a2a2295d8500c84514914aec28604228a28a5761432011450cd3ab0821908a1a269d58500c8450c934eac28604228629a7561432011430e20b01141a029003e226) h4TRRRLR

set_option maxRecDepth 100000 in
private def h4TRRRRL : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x84c680c64e6ec2eac820aa42846130eca246813131089675431209a512640b01085441442443045806803e04a) h4Z)
 (h4U 0xaec4c8ae50aca6802ec8a60224864130eca86420efb04678951243079d80cc3b2992083e2292619d4c9041ec0c930cea64280f7062c8160210a82450520980d003e0a9) h4Z)
 (h4U 0xe2c4ea6c6ecac6a28ec8a4a88062442112cea682408f29098765342103f1413c34a89920270a0661d950c4811e29112cea864207e14287965312404e0a0cbc32990a02d0289e5a148c501680c5c02604214888a0c213003e108) (h4N h4Z
 (h4U 0x148595c4991d950c1948940d10c844261d950c4821d60930eca864210eb029867523140890524c33a91a0844828a25d94c8502240c912eca6482112062d0150210a48460640940c103e0c9) h4Z))
 (h4U 0x1abb229b093c313ac021b3aa39280a190854b3a909a01c2c825e194d04807a6212f0ca862403d3089786543120331824bc32a189010cc0a9a5d48500ce45410f2ca284604829087965412302414443cb2a1890124a1225d9490c406f46112eca8462037a288976543210329114c33a921881664c2619d508c40b325112eca864206c9229876542310374584c3b2921881ba2a3205808425046106403e227) (h4N (h4N (h4N h4Z
 (h4U 0x3636254565434321025402311065897431209c8314534ba09814e41870854090509180aa0490640940c403e04b) h4Z)
 (h4U 0x9c4dd51988cd85411d8941504d04825e194d08420f604ed12a6248110b0198765342107b8684c3b2a190838630a619d4c49020a1832d0ea2864111062d0150210a48448610980a803e0c9) h4Z)
 (h4U 0x1932abb12a39b41938391b2a0208989044bb29a09025691225d94d08412b484f12ca24860d4a4198675431204acc24c33aa190825660a1da54850c1a9302f30ca46820a70a47986523140538514bb429920829c1925da14c85014e0c5c02604215208a0a413003e148) (h4N h4Z
 (h4U 0x2ac4ace284ca60c8aa60884264210f2ca8462124308678952413095180e40b0108541230284490620a803e04a) h4Z)))
 (h4U 0x10e28eca4908ca46628ea090ceca60422410d2ea4862064310869754231032184434baa1908190c121e59450c80825210f2ca82640412888796543120209424c33a9218816a4c2619d508c40b525130cea864205a92498675243102d8584c33aa118816c2a2619d50c840b614912eca486206507089765423103283444bb2a190819419320580842888a08c203e1e7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x39b0a2b891b31baaa12b20a1890343caa08194990919e25450c0a4c84530cea684213706496875431209b831640b00c09422212904c0680a803e08a) h4Z)
 (h4U 0x14dc5198d041d14d5188d88114c4842619d4d0841df32130cea86420dd18286795423107e8c0bc4b29a10840c291e6195084c1f1144f0d2a6842107864d0150210b044848c0940c803e0c9) h4Z)
 (h4U 0xe6c82ce6a042e86ecaec6a84a826420d0f2a8640282c22687954321041610cbc32a190833488a5e1950c8059a442f30ca86240bb14279865431025d8a0bc4b29a0902ec309e2594d040976183902c03085204c05406403e108) (h4N h4Z
 (h4U 0x1945c9595d84194dd8914d0850c84261d94d08421b84312eca648211d94498675231408e4a14c3b2a18904705065a1d4904c23b1850d2ea684211d0c1c81601842904444c05206803e0c9) h4Z))
 (h4U 0xac62e6acac68024ecc48a8a68044226112eca648209f2309867534210498c84c33aa1908260622259d490c410216112cea846208d0a889675432104c8514c3b2921882801c261d950c841410c5a02a0421604920920c103e108) (h4N (h4N (h4N h4Z
 (h4U 0x3390a3a8bb11b21a920a18a9033cc2a09814e708b40540604911109902503205207003e02b) h4Z)
 (h4U 0x2b9309ab2a32a1030a9a3a01891098343ca9018a3f50a1da614500c9be8490d2ea82604e042279865413028cc524c3b2a109846828a259d50c4822e0d0f2d0a8264116864c8160182288460508908d003e0e9) h4Z)
 (h4U 0x1515d0c995118d50d994dc0c484804259e14c4901c2484f30ca60842da12469587310426cc912cb3c1900a36a4861a9d4d0805bf150ad30e82406dc8a1c4144241441610a10e007003e0c9) (h4N h4Z
 (h4U 0x195059cd149d58191580c854508c261d950c8425a604cf30a6248130b01679852341098c31680a81085282243084a0640b003e06a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRRRRR : E19B.Tree :=
 (h4N (h4N (h4N (h4N (h4N h4Z
 (h4U 0x1194981d508914c9958c0444d148261d9448d024c62112cea4286126b0889765342109ad12640b01085411442443045806803e06a) h4Z)
 (h4U 0x6ca8a8e42c02ec8ce6a8a04226684130cea68240fa29098765432106ed4234bc298a103eea061e594c9041ce1492ed0a6482102064e0130210a42450608a413003e0a9) h4Z)
 (h4U 0x11a148c5cd1941951619c9cd804d0884219e5480c511b850d12ea62408ad422896753241044210cc33a9920830251225d950c0497f2832f0ca84260bd8a297865423105e450cc3b2a19082fc1a261d9508c41750c3c0260290484890c413003e128) (h4N h4Z
 (h4U 0x84ddc215040d18588d4559508904c25e194c5082246212f0ca628410530897865314208258243cb298a1044aa221e595084c22650930cea6842120924c8160210a222823085806803e0c9) h4Z))
 (h4U 0x114d9518d055d8d4961c5cd9040880c42259d508c40fd88912cea824607cc4279685412033b220d34ac1a0901f28a29a55d0c084ee442f34ac864208198198a57431203d43432d3c98a101e81921d6590840cea0c384290488608b00a80a203e128) (h4N (h4N (h4N h4Z
 (h4U 0x858d1dc58d50d9541184d0884320580842c09482242884a06086203e00b) h4Z)
 (h4U 0x28b122983a9328a3b32b20218991082c4bb1a100c5068225d94d0841cf32112eca68420e018889765342107e8c24c3b29a10844c4c2259d4c9041fe16130eca864210b0a2d0150210b024a08a06086403e0e9) h4Z)
 (h4U 0x312a38ab33a2a93a183b092a018a19083c4b28981233b091e61948c5014884330eca68420cf9889876543102610c0cb43a9a1082ec3225a1d4c9041871892d0ea84260bf0c296875431025d460cbb4298a1035c192619d5004c9a10c3a02a03044a08a0910b003e148) (h4N h4Z
 (h4U 0x6ec2426cca860c4aa6084a68422112eca642812c8a2986752314096431680a8108581248460640940c403e04a) h4Z)))
 (h4U 0x323a98ab391baa0b023b2c321aa01099083cb4289902189089e5a144c900c48432ed0a862406f242976854310237920bc4b2a190815c621e6194c9040d430930eca86420511829876543201288c0cc33aa1908170522619d50c840a028530cea8640250141978654312037c514bc32a18811be287804c05208a09806403e1a7) (h4N (h4N (h4N (h4N h4Z
 (h4U 0x2ce4ae42c0ec8ac6a68a2846240f12ca64803360c487965320419bc61680a80c41242243104885087003e04a) h4Z)
 (h4U 0xe2cac8aeaca8e640ca82c60824462112cea86421042889867534210845424c33aa1908402292619d4c90421314512eca468210d062c8160210b02460510940c103e0a9) h4Z)
 (h4U 0xa284ceacca868eca0ca90e24064262410ed2a40268a4c28698752103445e1234bc289902215089a5e14490c10884330eca84620cc1249867542130604914c33aa09902fe4861e59508c41911492d0ea82640b70a19678534120644344bb42a109832818a5da1504c816f0c3c02602824888c0c415003e188) (h4N h4Z
 (h4U 0x426c8a4c0ac2ca8ac608a624642130eca8642126a28987654321093098640b01085812902903045106403e04a) h4Z))
 (h4U 0x23653642750765276245635404111320a857620431551903cc3291a08210c4225d948d04113608cf30a86240a4b0197685421303c5184bb42909a021a891e1a55084c0f2260f2d0a4628095928697852134043c923b44aa109829a2c1da614904c157151a02a04214906086206203e168) (h4N (h4N h4Z
 (h4U 0x1159cd881d95905cd59504950cc841a25d4c481214844f0d2a64820f8c2189675324108f0a243b4a9a0094685061a5d4904c23b1452d0ea684031d0a1e01301482424486209806803e0c9) h4Z)
 (h4U 0xc862602e8cc6ae4ca4c8aa0442862112eca68420df2508976543210731244c3b29a1083ac8c261d950c841d545130eca68420ea130d0150210b023103045106403e0a9) (h4N h4Z
 (h4U 0xc284604ec88ae8a2caa06264428130cea8642132a50986754321092d22680a81085811882483045806803e04a) h4Z))))

set_option maxRecDepth 100000 in
private def h4TRRRR : E19B.Tree :=
  h4N h4TRRRRL (h4U 0xa33b821ab1b2a22b3c31922b8a9018908433d29900a132981da614d08405d4a0ed30a864202ea487698543210189224c33a992081308c2619d48d0409845130eca864204ba227698534210240c83b4c2a190812062261d94d08408516130eca86420428a89876534210230384c3b2a19081181a340540842c04920c203e1a7) h4TRRRRR

set_option maxRecDepth 100000 in
private def h4TRRR : E19B.Tree :=
  h4N h4TRRRL (h4U 0x4f0c50c62e8a60ecb08e86caca8a8402642152cea642802c32067985143200798833cc2a099003cc219e6150c4801e608cf30a8642019b02a786532104165503cb428a190046a41e5a1504c8023510f2d0a8624011a8479685432100e54144bb28a1900868c225d9504c804345112eca8624021a249786514320138a84bc32a099009c5225e1950c4804e28930cea286401e93098675413200f4944c33aa189007a49261d94c85005616130eca462802b0a8987652134015852640b010846086203e2c6) h4TRRRR

set_option maxRecDepth 100000 in
private def h4TRR : E19B.Tree :=
  h4N h4TRRL (h4U 0x1d158c919c9454091d9ce1958c9150c04c8419e6144810c2a848cf30a248061542267985124300aa10cbc32a1908070a221a5d50c840265090d2ea8624013282869754310209940cbb42a19080848925da150c480424452ed0a86204212216879543210104a2343caa1890082509a1e550c40841282f30ca846201f12479865421300f8913cc32a108187c4859e6150c8402c188cf30a86240160c267985431020b060e40b00c405806803e266) h4TRRR

set_option maxRecDepth 100000 in
private def h4TR : E19B.Tree :=
  h4N h4TRL (h4U 0x91a54595d0610d49d009a1455d8ce61d8c084261d9500c841385130eca8604209c24987654320104e114c3b2a1908027086a5d950c8401664130eca86420083089876542310041824c3b2a1098020c0a61d950840c106032cf0a86420022289678542310011124b3c2a109800888a59e150840c04442d30ea864200212869875423100109234c3aa1098008489a61d50840c04242ed52a864200b0e07698543210040643b4c2a1188020311da615084c010184ed30a84206080c17896543210010543c4b2a1188008291e2595084c004144f12ca84206020a187695432100103443b4aa11880081921da55084c0040c50ed2a8420602061d015012819003e3c5) h4TRR

set_option maxRecDepth 100000 in
private def h4T : E19B.Tree :=
  h4N h4TL (h4U 0x48eca2d0a84ee0308c682f086ca250eca602410cf2a2086404428867951403202212433ca8a18101108a19e5450c80088432f0ca8642007a88978654231003d424bc32a109801ea0a5e1950840c0f5032ed0a8642003a48976854231001d224bb42a109800e90a5da150840c07482d0b4e086420a9606978543210024a434bc2a1188012511a5e15084c009284d2f0a84206049417986543210030943cc32a1188018491e6195084c00c244f30ca84206061217896543210034543c4b2a118801a291e2595084c00d144f12ca84206068a17896543210018343c4b2a118800c191e2595084c0060c4f12ca8420603061e013011819003e3a5) h4TR

set_option maxRecDepth 100000 in
private def h4pre : List E19Cert.Row :=
  [⟨[31],[],[(97,1,11649936536080),(98,1,11649936536065),(100,1,11649936535585),(104,1,11649936524065),(112,1,11649936278305),(161,1,11649684877840),(162,1,11649684877825),(164,1,11649684877345),(168,1,11649684865825),(176,1,11649684620065),(193,1,11649653420560),(194,1,11649653420545),(196,1,11649653420065),(200,1,11649653408545),(208,1,11649653162785),(289,1,11641631814160),(290,1,11641631814145),(292,1,11641631813665),(296,1,11641631802145),(304,1,11641631556385),(321,1,11641600356880),(322,1,11641600356865),(324,1,11641600356385),(328,1,11641600344865),(336,1,11641600099105),(385,1,11640845382160),(386,1,11640845382145),(388,1,11640845381665),(392,1,11640845370145),(400,1,11640845124385),(545,1,11448358285840),(546,1,11448358285825),(548,1,11448358285345),(552,1,11448358273825),(560,1,11448358028065),(577,1,11448326828560),(578,1,11448326828545),(580,1,11448326828065),(584,1,11448326816545),(592,1,11448326570785),(641,1,11447571853840),(642,1,11447571853825),(644,1,11447571853345),(648,1,11447571841825),(656,1,11447571596065),(769,1,11431465726480),(770,1,11431465726465),(772,1,11431465725985),(776,1,11431465714465),(784,1,11431465468705),(1057,1,7325189681680),(1058,1,7325189681665),(1060,1,7325189681185),(1064,1,7325189669665),(1072,1,7325189423905),(1089,1,7325158224400),(1090,1,7325158224385),(1092,1,7325158223905),(1096,1,7325158212385),(1104,1,7325157966625),(1153,1,7324403249680),(1154,1,7324403249665),(1156,1,7324403249185),(1160,1,7324403237665),(1168,1,7324402991905),(1281,1,7308297122320),(1282,1,7308297122305),(1284,1,7308297121825),(1288,1,7308297110305),(1296,1,7308296864545),(1537,1,6986174575120),(1538,1,6986174575105),(1540,1,6986174574625),(1544,1,6986174563105),(1552,1,6986174317345)]⟩,
   ⟨[31,97],[],[(385,2,11649936536080),(641,2,11585512026640),(769,2,11577458962960),(1153,2,9523927724560),(1281,2,9515874660880),(1537,2,9322601132560)]⟩,
   ⟨[31,97,385],[],[(672,3,11649936536080),(704,3,11649920807440),(800,3,11645910004240),(832,3,11645894275600),(1184,3,10619144385040),(1216,3,10619128656400),(1312,3,10615117853200),(1344,3,10615102124560),(1568,4,11649936536080),(1600,4,11649920807440),(1664,5,11649936536080),(1792,5,11645910004240)]⟩,
   ⟨[31,97,385,672],[],[(832,2,6217122652420),(1216,1,10469643661840),(1312,1,10477130494480),(1344,3,5946825974020),(1600,0,7308281323780),(1792,0,7316570317060)]⟩,
   ⟨[31,97,385,1568],[],[(704,0,7308297052420),(832,0,7324403179780),(1216,0,11431465656580),(1344,0,11447571783940)]⟩,
   ⟨[31,97,385,1664],[],[(800,0,7320596848900),(832,0,7320659763460),(1312,0,11443765453060),(1344,0,11443828367620)]⟩]

set_option maxRecDepth 100000 in
private def h4start : List (ℕ × ℕ × ℕ) := [(31,0,11649936536080),(47,0,11649935553040),(55,0,11649935430160),(59,0,11649935418640),(61,0,11649935417680),(62,0,11649935417605),(79,0,11649904095760),(87,0,11649903972880),(91,0,11649903961360),(93,0,11649903960400),(94,0,11649903960325),(103,0,11649901023760),(107,0,11649901012240),(109,0,11649901011280),(110,0,11649901011205),(115,0,11649900766480),(117,0,11649900765520),(118,0,11649900765445),(121,0,11649900746320),(122,0,11649900746245),(124,0,11649900744805),(143,0,11649149121040),(151,0,11649148998160),(155,0,11649148986640),(157,0,11649148985680),(158,0,11649148985605),(167,0,11649146049040),(171,0,11649146037520),(173,0,11649146036560),(174,0,11649146036485),(179,0,11649145791760),(181,0,11649145790800),(182,0,11649145790725),(185,0,11649145771600),(186,0,11649145771525),(188,0,11649145770085),(199,0,11649083134480),(203,0,11649083122960),(205,0,11649083122000),(206,0,11649083121925),(211,0,11649082877200),(213,0,11649082876240),(214,0,11649082876165),(217,0,11649082857040),(218,0,11649082856965),(220,0,11649082855525),(227,0,11649077962000),(229,0,11649077961040),(230,0,11649077960965),(233,0,11649077941840),(234,0,11649077941765),(236,0,11649077940325),(241,0,11649077573200),(242,0,11649077573125),(244,0,11649077571685),(248,0,11649077544805),(271,0,11633042993680),(279,0,11633042870800),(283,0,11633042859280),(285,0,11633042858320),(286,0,11633042858245),(295,0,11633039921680),(299,0,11633039910160),(301,0,11633039909200),(302,0,11633039909125),(307,0,11633039664400),(309,0,11633039663440),(310,0,11633039663365),(313,0,11633039644240),(314,0,11633039644165),(316,0,11633039642725),(327,0,11632977007120),(331,0,11632976995600),(333,0,11632976994640),(334,0,11632976994565),(339,0,11632976749840),(341,0,11632976748880),(342,0,11632976748805),(345,0,11632976729680),(346,0,11632976729605),(348,0,11632976728165),(355,0,11632971834640),(357,0,11632971833680),(358,0,11632971833605),(361,0,11632971814480),(362,0,11632971814405),(364,0,11632971812965),(369,0,11632971445840),(370,0,11632971445765),(372,0,11632971444325),(376,0,11632971417445),(391,0,11631718715920),(395,0,11631718704400),(397,0,11631718703440),(398,0,11631718703365),(403,0,11631718458640),(405,0,11631718457680),(406,0,11631718457605),(409,0,11631718438480),(410,0,11631718438405),(412,0,11631718436965),(419,0,11631713543440),(421,0,11631713542480),(422,0,11631713542405),(425,0,11631713523280),(426,0,11631713523205),(428,0,11631713521765),(433,0,11631713154640),(434,0,11631713154565),(436,0,11631713153125),(440,0,11631713126245),(451,0,11631619171600),(453,0,11631619170640),(454,0,11631619170565),(457,0,11631619151440),(458,0,11631619151365),(460,0,11631619149925),(465,0,11631618782800),(466,0,11631618782725),(468,0,11631618781285),(472,0,11631618754405),(481,0,11631611901520),(482,0,11631611901445),(484,0,11631611900005),(488,0,11631611873125),(496,0,11631611381605),(527,0,11310920446480),(535,0,11310920323600),(539,0,11310920312080),(541,0,11310920311120),(542,0,11310920311045),(551,0,11310917374480),(555,0,11310917362960),(557,0,11310917362000),(558,0,11310917361925),(563,0,11310917117200),(565,0,11310917116240),(566,0,11310917116165),(569,0,11310917097040),(570,0,11310917096965),(572,0,11310917095525),(583,0,11310854459920),(587,0,11310854448400),(589,0,11310854447440),(590,0,11310854447365),(595,0,11310854202640),(597,0,11310854201680),(598,0,11310854201605),(601,0,11310854182480),(602,0,11310854182405),(604,0,11310854180965),(611,0,11310849287440),(613,0,11310849286480),(614,0,11310849286405),(617,0,11310849267280),(618,0,11310849267205),(620,0,11310849265765),(625,0,11310848898640),(626,0,11310848898565),(628,0,11310848897125),(632,0,11310848870245),(647,0,11309596168720),(651,0,11309596157200),(653,0,11309596156240),(654,0,11309596156165),(659,0,11309595911440),(661,0,11309595910480),(662,0,11309595910405),(665,0,11309595891280),(666,0,11309595891205),(668,0,11309595889765),(675,0,11309590996240),(677,0,11309590995280),(678,0,11309590995205),(681,0,11309590976080),(682,0,11309590976005),(684,0,11309590974565),(689,0,11309590607440),(690,0,11309590607365),(692,0,11309590605925),(696,0,11309590579045),(707,0,11309496624400),(709,0,11309496623440),(710,0,11309496623365),(713,0,11309496604240),(714,0,11309496604165),(716,0,11309496602725),(721,0,11309496235600),(722,0,11309496235525),(724,0,11309496234085),(728,0,11309496207205),(737,0,11309489354320),(738,0,11309489354245),(740,0,11309489352805),(744,0,11309489325925),(752,0,11309488834405),(775,0,11285436977680),(779,0,11285436966160),(781,0,11285436965200),(782,0,11285436965125),(787,0,11285436720400),(789,0,11285436719440),(790,0,11285436719365),(793,0,11285436700240),(794,0,11285436700165),(796,0,11285436698725),(803,0,11285431805200),(805,0,11285431804240),(806,0,11285431804165),(809,0,11285431785040),(810,0,11285431784965),(812,0,11285431783525),(817,0,11285431416400),(818,0,11285431416325),(820,0,11285431414885),(824,0,11285431388005),(835,0,11285337433360),(837,0,11285337432400),(838,0,11285337432325),(841,0,11285337413200),(842,0,11285337413125),(844,0,11285337411685),(849,0,11285337044560),(850,0,11285337044485),(852,0,11285337043045),(856,0,11285337016165),(865,0,11285330163280),(866,0,11285330163205),(868,0,11285330161765),(872,0,11285330134885),(880,0,11285329643365),(899,0,11283575825680),(901,0,11283575824720),(902,0,11283575824645),(905,0,11283575805520),(906,0,11283575805445),(908,0,11283575804005),(913,0,11283575436880),(914,0,11283575436805),(916,0,11283575435365),(920,0,11283575408485),(929,0,11283568555600),(930,0,11283568555525),(932,0,11283568554085),(936,0,11283568527205),(944,0,11283568035685),(961,0,11283442726480),(962,0,11283442726405),(964,0,11283442724965),(968,0,11283442698085),(976,0,11283442206565),(992,0,11283433359205),(1039,0,5126167540240),(1047,0,5126167417360),(1051,0,5126167405840),(1053,0,5126167404880),(1054,0,5126167404805),(1063,0,5126164468240),(1067,0,5126164456720),(1069,0,5126164455760),(1070,0,5126164455685),(1075,0,5126164210960),(1077,0,5126164210000),(1078,0,5126164209925),(1081,0,5126164190800),(1082,0,5126164190725),(1084,0,5126164189285),(1095,0,5126101553680),(1099,0,5126101542160),(1101,0,5126101541200),(1102,0,5126101541125),(1107,0,5126101296400),(1109,0,5126101295440),(1110,0,5126101295365),(1113,0,5126101276240),(1114,0,5126101276165),(1116,0,5126101274725),(1123,0,5126096381200),(1125,0,5126096380240),(1126,0,5126096380165),(1129,0,5126096361040),(1130,0,5126096360965),(1132,0,5126096359525),(1137,0,5126095992400),(1138,0,5126095992325),(1140,0,5126095990885),(1144,0,5126095964005),(1159,0,5124843262480),(1163,0,5124843250960),(1165,0,5124843250000),(1166,0,5124843249925),(1171,0,5124843005200),(1173,0,5124843004240),(1174,0,5124843004165),(1177,0,5124842985040),(1178,0,5124842984965),(1180,0,5124842983525),(1187,0,5124838090000),(1189,0,5124838089040),(1190,0,5124838088965),(1193,0,5124838069840),(1194,0,5124838069765),(1196,0,5124838068325),(1201,0,5124837701200),(1202,0,5124837701125),(1204,0,5124837699685),(1208,0,5124837672805),(1219,0,5124743718160),(1221,0,5124743717200),(1222,0,5124743717125),(1225,0,5124743698000),(1226,0,5124743697925),(1228,0,5124743696485),(1233,0,5124743329360),(1234,0,5124743329285),(1236,0,5124743327845),(1240,0,5124743300965),(1249,0,5124736448080),(1250,0,5124736448005),(1252,0,5124736446565),(1256,0,5124736419685),(1264,0,5124735928165),(1287,0,5100684071440),(1291,0,5100684059920),(1293,0,5100684058960),(1294,0,5100684058885),(1299,0,5100683814160),(1301,0,5100683813200),(1302,0,5100683813125),(1305,0,5100683794000),(1306,0,5100683793925),(1308,0,5100683792485),(1315,0,5100678898960),(1317,0,5100678898000),(1318,0,5100678897925),(1321,0,5100678878800),(1322,0,5100678878725),(1324,0,5100678877285),(1329,0,5100678510160),(1330,0,5100678510085),(1332,0,5100678508645),(1336,0,5100678481765),(1347,0,5100584527120),(1349,0,5100584526160),(1350,0,5100584526085),(1353,0,5100584506960),(1354,0,5100584506885),(1356,0,5100584505445),(1361,0,5100584138320),(1362,0,5100584138245),(1364,0,5100584136805),(1368,0,5100584109925),(1377,0,5100577257040),(1378,0,5100577256965),(1380,0,5100577255525),(1384,0,5100577228645),(1392,0,5100576737125),(1411,0,5098822919440),(1413,0,5098822918480),(1414,0,5098822918405),(1417,0,5098822899280),(1418,0,5098822899205),(1420,0,5098822897765),(1425,0,5098822530640),(1426,0,5098822530565),(1428,0,5098822529125),(1432,0,5098822502245),(1441,0,5098815649360),(1442,0,5098815649285),(1444,0,5098815647845),(1448,0,5098815620965),(1456,0,5098815129445),(1473,0,5098689820240),(1474,0,5098689820165),(1476,0,5098689818725),(1480,0,5098689791845),(1488,0,5098689300325),(1504,0,5098680452965),(1543,0,4649712505360),(1547,0,4649712493840),(1549,0,4649712492880),(1550,0,4649712492805),(1555,0,4649712248080),(1557,0,4649712247120),(1558,0,4649712247045),(1561,0,4649712227920),(1562,0,4649712227845),(1564,0,4649712226405),(1571,0,4649707332880),(1573,0,4649707331920),(1574,0,4649707331845),(1577,0,4649707312720),(1578,0,4649707312645),(1580,0,4649707311205),(1585,0,4649706944080),(1586,0,4649706944005),(1588,0,4649706942565),(1592,0,4649706915685),(1603,0,4649612961040),(1605,0,4649612960080),(1606,0,4649612960005),(1609,0,4649612940880),(1610,0,4649612940805),(1612,0,4649612939365),(1617,0,4649612572240),(1618,0,4649612572165),(1620,0,4649612570725),(1624,0,4649612543845),(1633,0,4649605690960),(1634,0,4649605690885),(1636,0,4649605689445),(1640,0,4649605662565),(1648,0,4649605171045),(1667,0,4647851353360),(1669,0,4647851352400),(1670,0,4647851352325),(1673,0,4647851333200),(1674,0,4647851333125),(1676,0,4647851331685),(1681,0,4647850964560),(1682,0,4647850964485),(1684,0,4647850963045),(1688,0,4647850936165),(1697,0,4647844083280),(1698,0,4647844083205),(1700,0,4647844081765),(1704,0,4647844054885),(1712,0,4647843563365),(1729,0,4647718254160),(1730,0,4647718254085),(1732,0,4647718252645),(1736,0,4647718225765),(1744,0,4647717734245),(1760,0,4647708886885),(1795,0,4615639098640),(1797,0,4615639097680),(1798,0,4615639097605),(1801,0,4615639078480),(1802,0,4615639078405),(1804,0,4615639076965),(1809,0,4615638709840),(1810,0,4615638709765),(1812,0,4615638708325),(1816,0,4615638681445),(1825,0,4615631828560),(1826,0,4615631828485),(1828,0,4615631827045),(1832,0,4615631800165),(1840,0,4615631308645),(1857,0,4615505999440),(1858,0,4615505999365),(1860,0,4615505997925),(1864,0,4615505971045),(1872,0,4615505479525),(1888,0,4615496632165),(1921,0,4613241075280),(1922,0,4613241075205),(1924,0,4613241073765),(1928,0,4613241046885),(1936,0,4613240555365),(1952,0,4613231708005),(1984,0,4613074421605)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h4T : h4T.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
  have hh4TLLLLL : h4TLLLLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLLLLR : h4TLLLLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLLLL : h4TLLLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLLLL
    exact E19B.Tree.all_node_of hh4TLLLLL (by decide +kernel) hh4TLLLLR
  have hh4TLLLRL : h4TLLLRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLLLRR : h4TLLLRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLLLR : h4TLLLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLLLR
    exact E19B.Tree.all_node_of hh4TLLLRL (by decide +kernel) hh4TLLLRR
  have hh4TLLL : h4TLLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLLL
    exact E19B.Tree.all_node_of hh4TLLLL (by decide +kernel) hh4TLLLR
  have hh4TLLRLL : h4TLLRLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLLRLR : h4TLLRLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLLRL : h4TLLRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLLRL
    exact E19B.Tree.all_node_of hh4TLLRLL (by decide +kernel) hh4TLLRLR
  have hh4TLLRRL : h4TLLRRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLLRRR : h4TLLRRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLLRR : h4TLLRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLLRR
    exact E19B.Tree.all_node_of hh4TLLRRL (by decide +kernel) hh4TLLRRR
  have hh4TLLR : h4TLLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLLR
    exact E19B.Tree.all_node_of hh4TLLRL (by decide +kernel) hh4TLLRR
  have hh4TLL : h4TLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLL
    exact E19B.Tree.all_node_of hh4TLLL (by decide +kernel) hh4TLLR
  have hh4TLRLLL : h4TLRLLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLRLLR : h4TLRLLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLRLL : h4TLRLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLRLL
    exact E19B.Tree.all_node_of hh4TLRLLL (by decide +kernel) hh4TLRLLR
  have hh4TLRLRL : h4TLRLRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLRLRR : h4TLRLRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLRLR : h4TLRLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLRLR
    exact E19B.Tree.all_node_of hh4TLRLRL (by decide +kernel) hh4TLRLRR
  have hh4TLRL : h4TLRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLRL
    exact E19B.Tree.all_node_of hh4TLRLL (by decide +kernel) hh4TLRLR
  have hh4TLRRLL : h4TLRRLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLRRLR : h4TLRRLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLRRL : h4TLRRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLRRL
    exact E19B.Tree.all_node_of hh4TLRRLL (by decide +kernel) hh4TLRRLR
  have hh4TLRRRL : h4TLRRRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLRRRR : h4TLRRRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TLRRR : h4TLRRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLRRR
    exact E19B.Tree.all_node_of hh4TLRRRL (by decide +kernel) hh4TLRRRR
  have hh4TLRR : h4TLRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLRR
    exact E19B.Tree.all_node_of hh4TLRRL (by decide +kernel) hh4TLRRR
  have hh4TLR : h4TLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TLR
    exact E19B.Tree.all_node_of hh4TLRL (by decide +kernel) hh4TLRR
  have hh4TL : h4TL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TL
    exact E19B.Tree.all_node_of hh4TLL (by decide +kernel) hh4TLR
  have hh4TRLLLL : h4TRLLLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRLLLR : h4TRLLLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRLLL : h4TRLLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRLLL
    exact E19B.Tree.all_node_of hh4TRLLLL (by decide +kernel) hh4TRLLLR
  have hh4TRLLRL : h4TRLLRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRLLRR : h4TRLLRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRLLR : h4TRLLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRLLR
    exact E19B.Tree.all_node_of hh4TRLLRL (by decide +kernel) hh4TRLLRR
  have hh4TRLL : h4TRLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRLL
    exact E19B.Tree.all_node_of hh4TRLLL (by decide +kernel) hh4TRLLR
  have hh4TRLRLL : h4TRLRLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRLRLR : h4TRLRLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRLRL : h4TRLRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRLRL
    exact E19B.Tree.all_node_of hh4TRLRLL (by decide +kernel) hh4TRLRLR
  have hh4TRLRRL : h4TRLRRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRLRRR : h4TRLRRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRLRR : h4TRLRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRLRR
    exact E19B.Tree.all_node_of hh4TRLRRL (by decide +kernel) hh4TRLRRR
  have hh4TRLR : h4TRLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRLR
    exact E19B.Tree.all_node_of hh4TRLRL (by decide +kernel) hh4TRLRR
  have hh4TRL : h4TRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRL
    exact E19B.Tree.all_node_of hh4TRLL (by decide +kernel) hh4TRLR
  have hh4TRRLLL : h4TRRLLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRRLLR : h4TRRLLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRRLL : h4TRRLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRRLL
    exact E19B.Tree.all_node_of hh4TRRLLL (by decide +kernel) hh4TRRLLR
  have hh4TRRLRL : h4TRRLRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRRLRR : h4TRRLRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRRLR : h4TRRLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRRLR
    exact E19B.Tree.all_node_of hh4TRRLRL (by decide +kernel) hh4TRRLRR
  have hh4TRRL : h4TRRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRRL
    exact E19B.Tree.all_node_of hh4TRRLL (by decide +kernel) hh4TRRLR
  have hh4TRRRLL : h4TRRRLL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRRRLR : h4TRRRLR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRRRL : h4TRRRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRRRL
    exact E19B.Tree.all_node_of hh4TRRRLL (by decide +kernel) hh4TRRRLR
  have hh4TRRRRL : h4TRRRRL.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRRRRR : h4TRRRRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by decide +kernel
  have hh4TRRRR : h4TRRRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRRRR
    exact E19B.Tree.all_node_of hh4TRRRRL (by decide +kernel) hh4TRRRRR
  have hh4TRRR : h4TRRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRRR
    exact E19B.Tree.all_node_of hh4TRRRL (by decide +kernel) hh4TRRRR
  have hh4TRR : h4TRR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TRR
    exact E19B.Tree.all_node_of hh4TRRL (by decide +kernel) hh4TRRR
  have hh4TR : h4TR.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4TR
    exact E19B.Tree.all_node_of hh4TRL (by decide +kernel) hh4TRR
  have hh4T : h4T.all (E19C.rowD 11 5 3 2 4096 h4T) = true := by
    unfold h4T
    exact E19B.Tree.all_node_of hh4TL (by decide +kernel) hh4TR
  exact hh4T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h4pre : h4pre.all (E19C.preQ 11 3 4 [0,1,2,2] h4pre h4T) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chk_h4start : E19C.startP 11 5 h4pre h4start = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro L b hb hcard hle hsize hlin _hcov hs hex hf
  classical
  obtain ⟨x, hx, hx2⟩ := hex
  obtain ⟨l1, h1, l2, h2, ne12⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (L.filter fun a => x ∈ a ∧ a.card = 3).card)
  obtain ⟨g1, h3, g2, h4, ne34⟩ := Finset.one_lt_card.mp
    (by omega : 1 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨hl1, xl1, cl1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hl2, xl2, cl2⟩ := Finset.mem_filter.mp h2
  obtain ⟨hg1, dg1, cg1⟩ := Finset.mem_filter.mp h3
  obtain ⟨hg2, dg2, cg2⟩ := Finset.mem_filter.mp h4
  have bl1 : b ≠ l1 := fun h => by subst h; omega
  have bl2 : b ≠ l2 := fun h => by subst h; omega
  have bg1 : b ≠ g1 := fun h => by subst h; omega
  have bg2 : b ≠ g2 := fun h => by subst h; omega
  have l1g1 : l1 ≠ g1 := fun h => by subst h; exact Finset.disjoint_left.mp dg1 xl1 hx
  have l1g2 : l1 ≠ g2 := fun h => by subst h; exact Finset.disjoint_left.mp dg2 xl1 hx
  have l2g1 : l2 ≠ g1 := fun h => by subst h; exact Finset.disjoint_left.mp dg1 xl2 hx
  have l2g2 : l2 ≠ g2 := fun h => by subst h; exact Finset.disjoint_left.mp dg2 xl2 hx
  have i1 : l1 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl1, hx⟩))
    (by rw [Finset.card_singleton]; exact hlin l1 hl1 b hb bl1.symm)).symm
  have i2 : l2 ∩ b = {x} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨xl2, hx⟩))
    (by rw [Finset.card_singleton]; exact hlin l2 hl2 b hb bl2.symm)).symm
  have rest : ∀ A ∈ L, A ≠ b → 3 ≤ A.card → A.card ≤ 3 := fun A hA ne _ => hle A hA ne
  have hD : E19C.Dset 5 2 4096 (L.filter fun A => 3 ≤ A.card) := by
    refine ⟨fun y ⟨A, hA, hc, hy⟩ => ?_, fun A _ _ => E19C.card_le_big (by norm_num) _⟩
    obtain ⟨hAL, _⟩ := Finset.mem_filter.mp hA
    have hAb : A = b := by
      by_contra h
      have := hle A hAL h
      omega
    subst hAb
    refine le_trans (Finset.card_le_card ?_) (hs y hy)
    intro a ha
    obtain ⟨haF, hc3, hya⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haF).1, hya, hc3⟩
  refine E19C.solveW (by norm_num) (by norm_num) chk_h4pre chk_h4start chk_h4T L hsize hlin b hb
    hcard (by norm_num) rest hD [l1, l2, g1, g2] rfl (by norm_num) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> assumption
  · simp [List.nodup_cons, bl1, bl2, bg1, bg2, ne12, ne34, l1g1, l1g2, l2g1, l2g2]
  · intro B hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl <;> omega
  · intro k hk
    match k, hk with
    | 0, _ =>
      show (l1 ∩ b).card = 1
      rw [i1, Finset.card_singleton]
    | 1, _ =>
      show l2 ∩ b = l1 ∩ b
      rw [i1, i2]
    | 2, _ =>
      show Disjoint g1 b
      exact dg1
    | 3, _ =>
      show Disjoint g2 b
      exact dg2
