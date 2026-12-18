import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

/-! A verified prefix tree of support-normalized linear spaces.
The bit-mask operations and relabeling lemmas are adapted from the merged proof
Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3 under Apache-2.0. -/

open Finset
open scoped Classical

namespace Prefix13

def encode13 (A : Finset (Fin 13)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode13 (mask : Nat) : Finset (Fin 13) :=
  univ.filter (fun i => mask.testBit i.val)

def count13 (mask : Nat) : Nat := mask.bitIndices.length

theorem testBit_encode13_nat (A : Finset (Fin 13)) (j : Nat) :
    (encode13 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode13 (A : Finset (Fin 13)) (i : Fin 13) :
    (encode13 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode13_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem encode13_lt_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 11) :
    encode13 A < 2048 := by
  change encode13 A < 2 ^ 11
  induction A using Finset.induction_on with
  | empty => simp [encode13]
  | @insert a A ha ih =>
    rw [show encode13 (insert a A) = 2 ^ a.val ||| encode13 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

theorem decode13_dom {mask : Nat} (hlt : mask < 2048) :
    ∀ x ∈ decode13 mask, x.val < 11 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ x.val)))
  rw [this] at ht; contradiction

theorem decode13_encode13 (A : Finset (Fin 13)) : decode13 (encode13 A) = A := by
  ext i; simp [decode13, testBit_encode13]

theorem encode13_injective : Function.Injective encode13 := by
  intro A B eq; simpa only [decode13_encode13] using congrArg decode13 eq

theorem encode13_decode13 {mask : Nat} (lt : mask < 8192) : encode13 (decode13 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode13_nat]
  by_cases hj : j < 13
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

theorem encode13_inter (A B : Finset (Fin 13)) : encode13 (A ∩ B) = encode13 A &&& encode13 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode13_nat, testBit_encode13_nat, testBit_encode13_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

theorem count13_encode13 (A : Finset (Fin 13)) : count13 (encode13 A) = A.card := by
  have eq : (encode13 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode13_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count13, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode13_eq_zero (A : Finset (Fin 13)) : encode13 A = 0 ↔ A = ∅ := by
  have zero : encode13 (∅ : Finset (Fin 13)) = 0 := rfl
  rw [← zero, encode13_injective.eq_iff]

theorem inter13_nonzero_iff (A B : Finset (Fin 13)) :
    (encode13 A &&& encode13 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode13_inter, ne_eq, encode13_eq_zero, nonempty_iff_ne_empty]

theorem encode13_pair (i j : Fin 13) (hne : i ≠ j) : encode13 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode13, fold_insert, hne]

theorem pair13_mask_iff (A : Finset (Fin 13)) :
    A.card = 2 ↔ ∃ i j : Fin 13, i < j ∧ encode13 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode13_pair i j hn⟩
    · exact ⟨j, i, hi, (encode13_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode13_injective (e.trans (encode13_pair i j lo.ne).symm)
    rw [eq, card_pair lo.ne]

def clearBit (x : Nat) : Nat := x &&& (x - 1)

theorem count13_clear (x : Nat) : count13 (clearBit x) = count13 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count13, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count13, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count13, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count13, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count13_zero_iff (x : Nat) : count13 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count13]

theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count13 x ≤ 1 := by
  rw [beq_iff_eq, ← count13_zero_iff, count13_clear]; omega

def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (b &&& u) == 0)

def allPairs13 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,4097,6,10,18,34,66,130,258,514,1026,2050,4098,12,20,36,68,132,260,516,1028,2052,4100,24,40,72,136,264,520,1032,2056,4104,48,80,144,272,528,1040,2064,4112,96,160,288,544,1056,2080,4128,192,320,576,1088,2112,4160,384,640,1152,2176,4224,768,1280,2304,4352,1536,2560,4608,3072,5120,6144]

theorem mem_allPairs13 (i j : Fin 13) (hij : i < j) :
    (2 ^ i.val ||| 2 ^ j.val) ∈ allPairs13 := by
  revert i j hij; decide

theorem card_prefix_eq (k : Nat) (hk : k ≤ 13) :
    (Finset.univ.filter (fun i : Fin 13 => i.val < k)).card = k := by
  interval_cases k <;> decide

theorem card_le_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 11) :
    A.card ≤ 11 := by
  have hsub : A ⊆ Finset.univ.filter (fun i : Fin 13 => i.val < 11) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdom x hx⟩
  calc A.card ≤ (Finset.univ.filter (fun i : Fin 13 => i.val < 11)).card := Finset.card_le_card hsub
    _ = 11 := card_prefix_eq 11 (by decide)

theorem card_sdiff_sub {s t : Finset (Fin 13)} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

theorem relabel_support_lt (W : Finset (Fin 13)) (hW : W.card ≤ 11) :
    ∃ e : Fin 13 ≃ Fin 13, ∀ x ∈ W, (e x).val < 11 := by
  let S : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < 11)
  have hS : S.card = 11 := card_prefix_eq 11 (by decide)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hW.trans_eq hS.symm)
  have hcomp_card : (Finset.univ \ W).card = (Finset.univ \ T).card := by
    rw [card_sdiff_sub (Finset.subset_univ W), card_sdiff_sub (Finset.subset_univ T), hTcard]
  have e1 : {x : Fin 13 // x ∈ W} ≃ {x : Fin 13 // x ∈ T} :=
    Fintype.equivOfCardEq (by simp [hTcard])
  have e2 : {x : Fin 13 // x ∉ W} ≃ {x : Fin 13 // x ∉ T} := by
    refine Fintype.equivOfCardEq ?_
    have hcW : Fintype.card {x : Fin 13 // x ∉ W} = (Finset.univ \ W).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have hcT : Fintype.card {x : Fin 13 // x ∉ T} = (Finset.univ \ T).card := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [hcW, hcT, hcomp_card]
  let e : Fin 13 ≃ Fin 13 :=
    (Equiv.sumCompl (· ∈ W)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨e, ?_⟩
  intro x hx
  have hmem : e x ∈ T := by
    simp only [e, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hx, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e1 ⟨x, hx⟩).property
  exact (Finset.mem_filter.mp (hTS hmem)).2

theorem relabel_support_and_block (W b : Finset (Fin 13)) (hbW : b ⊆ W) (hW : W.card ≤ 11) :
    ∃ e : Fin 13 ≃ Fin 13, (∀ x ∈ W, (e x).val < 11) ∧ (∀ x ∈ b, (e x).val < b.card) := by
  have hb_le : b.card ≤ 13 := le_trans (Finset.card_le_card (Finset.subset_univ b)) (by decide)
  have hb_le_W : b.card ≤ W.card := Finset.card_le_card hbW
  let P1 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => i.val < b.card)
  let P2 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => b.card ≤ i.val ∧ i.val < W.card)
  let P3 : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => W.card ≤ i.val)
  have hP1 : P1.card = b.card := card_prefix_eq b.card hb_le
  have hP12_union : P1 ∪ P2 = Finset.univ.filter (fun i : Fin 13 => i.val < W.card) := by
    ext i; simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega
  have hP2 : P2.card = (W \ b).card := by
    have hu := Finset.card_union_of_disjoint hP12_disj
    rw [hP12_union, card_prefix_eq W.card (by omega), hP1] at hu
    rw [card_sdiff_sub hbW]; omega
  have hP3 : P3.card = (Finset.univ \ W).card := by
    have hP3eq : P3 = Finset.univ \ (P1 ∪ P2) := by
      ext i; rw [hP12_union]; simp only [P3, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hP3eq, card_sdiff_sub (Finset.subset_univ _), hP12_union,
      card_prefix_eq W.card (by omega), card_sdiff_sub (Finset.subset_univ W)]
  have e1 : ↥b ≃ ↥P1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP1])
  have e2 : ↥(W \ b) ≃ ↥P2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP2])
  have e3 : ↥(Finset.univ \ W) ≃ ↥P3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hP3])
  let f : Fin 13 → Fin 13 := fun x =>
    if h1 : x ∈ b then (e1 ⟨x, h1⟩).val
    else if h2 : x ∈ W then (e2 ⟨x, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).val
    else (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).val
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx1 : x ∈ b <;> by_cases hy1 : y ∈ b
    · simp only [f, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ W
      · simp only [f, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        have h1 := (Finset.mem_filter.mp (e1 ⟨x, hx1⟩).property).2
        have h2 := (Finset.mem_filter.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩).property).2
        rw [hxy] at h1; omega
      · simp only [f, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        have h1 := (Finset.mem_filter.mp (e1 ⟨x, hx1⟩).property).2
        have h3 := (Finset.mem_filter.mp (e3 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩⟩).property).2
        rw [hxy] at h1; omega
    · by_cases hx2 : x ∈ W
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        have h2 := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).property).2
        have h1 := (Finset.mem_filter.mp (e1 ⟨y, hy1⟩).property).2
        rw [hxy] at h2; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        have h3 := (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩⟩).property).2
        have h1 := (Finset.mem_filter.mp (e1 ⟨y, hy1⟩).property).2
        rw [hxy] at h3; omega
    · by_cases hx2 : x ∈ W <;> by_cases hy2 : y ∈ W
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [f, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        have h2 := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx2, hx1⟩⟩).property).2
        have h3 := (Finset.mem_filter.mp (e3 ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy2⟩⟩).property).2
        rw [hxy] at h2; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        have h3 := (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx2⟩⟩).property).2
        have h2 := (Finset.mem_filter.mp (e2 ⟨y, Finset.mem_sdiff.mpr ⟨hy2, hy1⟩⟩).property).2
        rw [hxy] at h3; omega
      · simp only [f, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  let e : Fin 13 ≃ Fin 13 := Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  have he_eq : ∀ x, e x = f x := fun _ => rfl
  refine ⟨e, ?_, ?_⟩
  · intro x hx
    rw [he_eq]
    by_cases h1 : x ∈ b
    · simp only [f, dif_pos h1]
      have := (Finset.mem_filter.mp (e1 ⟨x, h1⟩).property).2; omega
    · simp only [f, dif_neg h1, dif_pos hx]
      have := (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, h1⟩⟩).property).2; omega
  · intro x hx
    rw [he_eq]; simp only [f, dif_pos hx]
    exact (Finset.mem_filter.mp (e1 ⟨x, hx⟩).property).2

inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)

/- Permutations on Fin 11 extended to Fin 13 -/

def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode13 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0) |||
  (if (x &&& 1024) != 0 then b10 else 0)

private theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

private theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 2048) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 11, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 13)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 13 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 11 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

theorem permuteMBits_eq (w x : Nat) (hx : x < 2048) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10) x = permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl,
    ite_mask_testBit x 9 512 _ j rfl,
    ite_mask_testBit x 10 1024 _ j rfl]
  constructor
  · intro h; rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
    · exact ⟨10, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

theorem witness_equiv13 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) = 2047) :
    ∃ e : Fin 13 ≃ Fin 13,
      (∀ i : Fin 13, i.val < 11 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 13, i.val < 11 → (e i).val < 11) := by
  have hlt_m : ∀ k < 11, posM w k < 11 := by
    intro k hk
    by_contra hge
    have hbit : (2047 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 11 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 11 → Fin 11 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (2047 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with ((((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨10, by decide⟩, Fin.ext hk⟩
  let em : Fin 11 ≃ Fin 11 := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hem_eq : ∀ i : Fin 11, em i = f i := fun _ => rfl
  let g13 : Fin 13 → Fin 13 := fun i =>
    if hi : i.val < 11 then ⟨(em ⟨i.val, hi⟩).val, by have := (em ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hg_inj : Function.Injective g13 := by
    intro a b hab
    by_cases ha : a.val < 11 <;> by_cases hb : b.val < 11
    · simp only [g13, dif_pos ha, dif_pos hb] at hab
      have hval : (em ⟨a.val, ha⟩).val = (em ⟨b.val, hb⟩).val := congrArg (fun x : Fin 13 => x.val) hab
      have hfin : (⟨a.val, ha⟩ : Fin 11) = ⟨b.val, hb⟩ := em.injective (Fin.ext hval)
      exact Fin.ext (congrArg (fun x : Fin 11 => x.val) hfin)
    · simp only [g13, dif_pos ha, dif_neg hb] at hab
      have hlt := (em ⟨a.val, ha⟩).isLt; have hv := congrArg (fun x : Fin 13 => x.val) hab; simp at hv; omega
    · simp only [g13, dif_neg ha, dif_pos hb] at hab
      have hlt := (em ⟨b.val, hb⟩).isLt; have hv := congrArg (fun x : Fin 13 => x.val) hab; simp at hv; omega
    · simp only [g13, dif_neg ha, dif_neg hb] at hab; exact hab
  let e13 : Fin 13 ≃ Fin 13 := Equiv.ofBijective g13 ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  have he13_eq : ∀ i, e13 i = g13 i := fun _ => rfl
  refine ⟨e13, ?_, ?_⟩
  · intro i hi; rw [he13_eq]; simp only [g13, dif_pos hi, hem_eq, f]
  · intro i hi; rw [he13_eq]; simp only [g13, dif_pos hi]; exact (em ⟨i.val, hi⟩).isLt

theorem encode13_map_dom (A : Finset (Fin 13)) (e : Fin 13 ≃ Fin 13) (pos : Nat → Nat)
    (hdom : ∀ i ∈ A, i.val < 11)
    (hp : ∀ i : Fin 13, i.val < 11 → (e i).val = pos i.val) :
    encode13 (A.map e.toEmbedding) = permuteM pos (encode13 A) := by
  rw [encode13, fold_map, permuteM, decode13_encode13]
  apply fold_congr; intro i hi; simp [hp i (hdom i hi)]


def triples : List Nat := [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112, 131, 133, 134, 137, 138, 140, 145, 146, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 224, 259, 261, 262, 265, 266, 268, 273, 274, 276, 280, 289, 290, 292, 296, 304, 321, 322, 324, 328, 336, 352, 385, 386, 388, 392, 400, 416, 448, 515, 517, 518, 521, 522, 524, 529, 530, 532, 536, 545, 546, 548, 552, 560, 577, 578, 580, 584, 592, 608, 641, 642, 644, 648, 656, 672, 704, 769, 770, 772, 776, 784, 800, 832, 896, 1027, 1029, 1030, 1033, 1034, 1036, 1041, 1042, 1044, 1048, 1057, 1058, 1060, 1064, 1072, 1089, 1090, 1092, 1096, 1104, 1120, 1153, 1154, 1156, 1160, 1168, 1184, 1216, 1281, 1282, 1284, 1288, 1296, 1312, 1344, 1408, 1537, 1538, 1540, 1544, 1552, 1568, 1600, 1664, 1792]

def isTriple (x : Nat) := clearBit (clearBit x) != 0 && clearBit (clearBit (clearBit x)) == 0

private theorem isTriple_of_count {x : Nat} (hx : count13 x = 3) : isTriple x = true := by
  have ha := count13_clear x
  have hb := count13_clear (clearBit x)
  have hc := count13_clear (clearBit (clearBit x))
  have h1 : clearBit (clearBit x) ≠ 0 := fun h => by
    have := (count13_zero_iff _).mpr h
    omega
  have h0 : clearBit (clearBit (clearBit x)) = 0 := (count13_zero_iff _).mp (by omega)
  simp [isTriple,h1,h0]

private theorem triple_mem (x : Nat) (hx : x < 2048) (hc : count13 x = 3) : x ∈ triples := by
  have he : (List.range 2048).filter isTriple = triples := by decide +kernel
  rw [← he]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hx,isTriple_of_count hc⟩

def score (s : Finset Nat) := ∑ x ∈ s, 2 ^ (2047 - x)

def pm (w : Nat) := permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10)

def permOK (w : Nat) := ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) == 2047

theorem score_mono {s t : Finset Nat} (hs : s ⊆ t) : score s ≤ score t :=
  Finset.sum_le_sum_of_subset hs

private theorem tail_lt (s : Finset Nat) (m : Nat) (h : ∀ x ∈ s, x < m) :
    ∑ x ∈ s, 2^x < 2^m := by
  induction m generalizing s with
  | zero =>
    have h0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by have := h x hx; omega)
    simp [h0]
  | succ k ih =>
    have hk := ih (s.erase k) (by
      intro x hx
      have := Finset.mem_erase.mp hx
      have := h x this.2
      omega)
    rw [pow_succ]
    by_cases hm : k ∈ s
    · have he := Finset.add_sum_erase s (fun x => 2^x) hm
      omega
    · rw [Finset.erase_eq_of_notMem hm] at hk
      omega

private theorem score_upper (s : Finset Nat) (r : List Nat) (cut : Nat) (hc : cut ≤ 2048)
    (hd : ∀ x ∈ s, x < 2048) (hp : ∀ x ∈ s, x < cut → x ∈ r) :
    score s < score r.toFinset + 2^(2048-cut) := by
  let t := s \ r.toFinset
  have hsmall : ∀ x ∈ t, cut ≤ x ∧ x < 2048 := by
    intro x hx
    have hh := Finset.mem_sdiff.mp hx
    exact ⟨by by_contra! hlt; exact hh.2 (List.mem_toFinset.mpr (hp x hh.1 hlt)), hd x hh.1⟩
  have hsum : score t = ∑ y ∈ t.image (fun x => 2047-x), 2^y := by
    rw [Finset.sum_image]
    · rfl
    · intro a ha b hb hab
      change 2047-a = 2047-b at hab; have := hsmall a ha; have := hsmall b hb; omega
  have htail := tail_lt (t.image (fun x => 2047-x)) (2048-cut) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have := hsmall x hx
    omega)
  have hdj : Disjoint t r.toFinset := disjoint_sdiff_self_left
  have hs : s ⊆ t ∪ r.toFinset := by
    intro x hx
    by_cases hm : x ∈ r.toFinset
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hm⟩)
  have hle := score_mono hs
  simp only [score, Finset.sum_union hdj] at hle
  change score s ≤ score t + score r.toFinset at hle
  omega

structure Instance (seed : Nat) where
  big : Finset Nat
  lines : Finset Nat
  sub : big ⊆ lines
  seedMem : seed ∈ big
  small : ∀ x ∈ big, x < 2048
  bigType : ∀ x ∈ big, x = seed ∨ x ∈ triples
  lineType : ∀ x ∈ lines, x ∈ big ∨ x ∈ allPairs13
  linear : ∀ x ∈ lines, ∀ y ∈ lines, x ≠ y → clearBit (x &&& y) = 0
  maximal : ∀ w, permOK w = true → seed ∈ big.image (pm w) → score (big.image (pm w)) ≤ score big

/- A permutation excludes t when it supplies a new block y before the known
prefix ends and retains every required block earlier than y. -/
def reject (seed : Nat) (r : List Nat) (cut t w : Nat) :=
  let img := (t::r).map (pm w)
  permOK w && img.contains seed && img.any (fun y => decide (y < cut) &&
    !(r.contains y) && r.all (fun x => decide (y ≤ x) || img.contains x))

theorem reject_sound {seed : Nat} (I : Instance seed) {r : List Nat} {cut t w : Nat}
    (hr : ∀ x ∈ r, x ∈ I.big) (hc : cut ≤ 2048) (hp : ∀ x ∈ I.big, x < cut → x ∈ r)
    (h : reject seed r cut t w = true) : t ∉ I.big := by
  intro ht
  let img := (t::r).map (pm w)
  change (permOK w && img.contains seed && _) = true at h
  simp only [Bool.and_eq_true,List.contains_iff_mem,List.any_eq_true] at h
  obtain ⟨⟨hperm,hseed⟩,y,hy,⟨hyc,hyn⟩,hretain⟩ := h
  have hs : img.toFinset ⊆ I.big.image (pm w) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact Finset.mem_image.mpr ⟨x, (List.mem_cons.mp hx).elim (fun e => e ▸ ht) (hr x), rfl⟩
  have hycut : y < cut := of_decide_eq_true hyc
  have hny : y ∉ r := by simpa using hyn
  let low := img.filter (fun x => decide (x < y))
  have hlow (x : Nat) (hx : x ∈ I.big) (hlt : x < y+1) : x ∈ low := by
    have hxr := hp x hx (by omega)
    have hne : x ≠ y := fun hh => hny (hh ▸ hxr)
    have hxy : x < y := by omega
    have hh := List.all_eq_true.mp hretain x hxr
    have hmem : x ∈ img := by simpa only [img, show ¬ y ≤ x from not_le.mpr hxy, decide_false, Bool.false_or, List.contains_iff_mem] using hh
    exact List.mem_filter.mpr ⟨hmem,decide_eq_true hxy⟩
  have hupper := score_upper I.big low (y+1) (by omega) I.small hlow
  have hn : y ∉ low.toFinset := by simp [low]
  have hsub : insert y low.toFinset ⊆ img.toFinset := by
    apply Finset.insert_subset (List.mem_toFinset.mpr hy)
    intro z hz
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
  have hl := score_mono (hsub.trans hs)
  have he : score (insert y low.toFinset) = 2 ^ (2047-y) + score low.toFinset :=
    Finset.sum_insert hn
  have heq : 2048 - (y+1) = 2047-y := by omega
  rw [heq] at hupper
  have hm := I.maximal w hperm (hs (List.mem_toFinset.mpr hseed))
  omega

def clean (s : List Nat) := s.all (fun x => s.all (fun y =>
  x == y || (x &&& y) == 0 || clearBit (x &&& y) != 0))

def Colored (L : Finset Nat) := ∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
  (A.val &&& B.val) ≠ 0 → c A ≠ c B

theorem bins_sound {seed : Nat} (I : Instance seed) (bins : List (List Nat))
    (hlen : bins.length ≤ 13) (hok : ∀ s ∈ bins, clean s = true)
    (hall : ∀ x ∈ I.lines, x ∈ bins.flatten) : Colored I.lines := by
  have hcover (x : I.lines) : ∃ i : Fin bins.length, x.val ∈ bins[i.val] := by
    obtain ⟨s,hs,hx⟩ := List.mem_flatten.mp (hall x x.property)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hs
    exact ⟨⟨i,hi⟩,hx⟩
  choose f hf using hcover
  refine ⟨fun x => (f x).castLE hlen, ?_⟩
  intro A B hne hint heq
  have he : f A = f B := Fin.ext (congrArg (fun i : Fin 13 => i.val) heq)
  have hb := hf B
  rw [← he] at hb
  have hs := hok bins[(f A).val] (List.getElem_mem _)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hs A.val (hf A)) B.val hb
  have hlin := I.linear A A.property B B.property (fun h => hne (Subtype.ext h))
  simp [show A.val ≠ B.val from fun h => hne (Subtype.ext h), hint,hlin] at hh

structure Row where
  pre : List Nat
  start : Nat
  cut : Nat
  bins : List (List Nat)
  codes : Nat

def needs (r : Row) (t : Nat) := decide (r.start ≤ t) && quickFits r.pre t &&
  (decide (t < r.cut) || !(r.bins.flatten.contains t))

def step (seed : Nat) (tree : BTree Row) (r : Row) (t code : Nat) :=
  if code < 65536 then
    match tree.get? code with
    | none => false
    | some v => decide (t < r.cut) && (v.pre == t::r.pre) && (v.start == t+1)
  else reject seed r.pre (min t r.cut) t code

def checkCodes (f : Nat → Nat → Bool) : List Nat → Nat → Bool
  | [], _ => true
  | t::ts, c => f t (c &&& 0xfffffffffff) && checkCodes f ts (c >>> 44)

theorem checkCodes_mem {f : Nat → Nat → Bool} {ts : List Nat} {c t : Nat}
    (hc : checkCodes f ts c = true) (ht : t ∈ ts) : ∃ code, f t code = true := by
  induction ts generalizing c with
  | nil => simp at ht
  | cons a as ih =>
    simp only [checkCodes, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp ht with rfl | h
    · exact ⟨_,hc.1⟩
    · exact ih hc.2 h

def checkRow (seed : Nat) (tree : BTree Row) (r : Row) :=
  decide (r.start ≤ r.cut ∧ r.cut ≤ 2048 ∧ r.bins.length ≤ 13) &&
  r.bins.all clean &&
  (r.pre ++ allPairs13.filter (quickFits r.pre)).all r.bins.flatten.contains &&
  checkCodes (step seed tree r) (triples.filter (needs r)) r.codes

def checkIdx (seed : Nat) (tree : BTree Row) (idx : Nat) :=
  match tree.get? idx with
  | none => false
  | some r => checkRow seed tree r

theorem tree_sound {seed : Nat} (I : Instance seed) (tree : BTree Row)
    (hall : ∀ i r, tree.get? i = some r → checkRow seed tree r = true)
    (r : Row) (idx : Nat) (hget : tree.get? idx = some r)
    (hseed : seed ∈ r.pre) (hr : ∀ x ∈ r.pre, x ∈ I.big)
    (hp : ∀ x ∈ I.big, x < r.start → x ∈ r.pre) : Colored I.lines := by
  have h := hall idx r hget
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hsc,hc,hlen⟩,hclean⟩,hcover⟩,hcodes⟩ := h
  have hfit {x : Nat} (hx : x ∈ I.lines) (hn : x ∉ r.pre) : quickFits r.pre x = true :=
    List.all_eq_true.mpr (fun y hy => beq_iff_eq.mpr
      (I.linear x hx y (I.sub (hr y hy)) (fun he => hn (he ▸ hy))))
  have hnext {x : Nat} (hx : x ∈ I.big) (hn : x ∉ r.pre)
      (hneed : x < r.cut ∨ x ∉ r.bins.flatten) :
      ∃ code, step seed tree r x code = true := by
    have ht := (I.bigType x hx).resolve_left (fun e => hn (e ▸ hseed))
    apply checkCodes_mem hcodes
    refine List.mem_filter.mpr ⟨ht, ?_⟩
    have hge : r.start ≤ x := by by_contra! hlt; exact hn (hp x hx hlt)
    simp only [needs,hge,decide_true,hfit (I.sub hx) hn,Bool.true_and]
    rcases hneed with hh | hh <;> simp [hh]
  let rest := I.big \ r.pre.toFinset
  by_cases hearly : ∃ x ∈ rest, x < r.cut
  · obtain ⟨x,hx,hxc⟩ := hearly
    have hne : rest.Nonempty := ⟨x,hx⟩
    let t := rest.min' hne
    have ht := Finset.mem_sdiff.mp (rest.min'_mem hne)
    have htn : t ∉ r.pre := fun h => ht.2 (List.mem_toFinset.mpr h)
    have htc : t < r.cut := (rest.min'_le x hx).trans_lt hxc
    have hprior (y : Nat) (hy : y ∈ I.big) (hyt : y < t) : y ∈ r.pre := by
      by_contra hn
      have hrest : y ∈ rest := Finset.mem_sdiff.mpr ⟨hy, fun h => hn (List.mem_toFinset.mp h)⟩
      exact (not_lt_of_ge (rest.min'_le y hrest)) hyt
    obtain ⟨code,hh⟩ := hnext ht.1 htn (Or.inl htc)
    unfold step at hh
    split at hh
    · cases he : tree.get? code with
      | none => simp [he] at hh
      | some v =>
        simp only [he, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
        have hdec : 2049-v.start < 2049-r.start := by
          have hge : r.start ≤ t := by by_contra! hlt; exact htn (hp t ht.1 hlt)
          have hsv : v.start = t+1 := hh.2
          omega
        exact tree_sound I tree hall v code he (hh.1.2 ▸ List.mem_cons_of_mem _ hseed)
          (by rw [hh.1.2]; intro z hz; exact (List.mem_cons.mp hz).elim (fun e => e ▸ ht.1) (hr z))
          (by rw [hh.1.2,hh.2]; intro z hz hzt; by_cases e : z = t
              · exact List.mem_cons.mpr (Or.inl e)
              · exact List.mem_cons_of_mem _ (hprior z hz (by omega)))
    · rw [min_eq_left htc.le] at hh
      exact False.elim (reject_sound I hr (by omega) hprior hh ht.1)
  · have hprior (x : Nat) (hx : x ∈ I.big) (hlt : x < r.cut) : x ∈ r.pre := by
      by_contra hn
      exact hearly ⟨x,Finset.mem_sdiff.mpr ⟨hx,fun h => hn (List.mem_toFinset.mp h)⟩,hlt⟩
    apply bins_sound I r.bins hlen (List.all_eq_true.mp hclean)
    intro x hx
    by_contra hn
    have hnbase : x ∉ r.pre ++ allPairs13.filter (quickFits r.pre) := fun hm =>
      hn (List.contains_iff_mem.mp (List.all_eq_true.mp hcover x hm))
    have hnpre : x ∉ r.pre := fun hm => hnbase (List.mem_append_left _ hm)
    rcases I.lineType x hx with hb | hp2
    · have hge : r.cut ≤ x := by by_contra! hlt; exact hnpre (hprior x hb hlt)
      obtain ⟨code,hh⟩ := hnext hb hnpre (Or.inr hn)
      unfold step at hh
      split at hh
      · cases he : tree.get? code <;> simp [he,not_lt.mpr hge] at hh
      · rw [min_eq_right hge] at hh
        exact reject_sound I hr hc hprior hh hb
    · exact hnbase (List.mem_append_right _ (List.mem_filter.mpr ⟨hp2,hfit hx hnpre⟩))
termination_by 2049 - r.start
decreasing_by assumption

def visit (f : Row → Bool) : BTree Row → Bool
  | .nil => true
  | .leaf r => f r
  | .node a b => visit f a && visit f b

theorem visit_mem {f : Row → Bool} (tree : BTree Row) (hv : visit f tree = true)
    (i : Nat) (r : Row) (h : tree.get? i = some r) : f r = true := by
  induction tree generalizing i with
  | nil => simp [BTree.get?] at h
  | leaf x =>
    cases i with
    | zero => simp [BTree.get?] at h; subst r; exact hv
    | succ i => simp [BTree.get?] at h
  | node a b ia ib =>
    have hp : visit f a = true ∧ visit f b = true := by simpa only [visit, Bool.and_eq_true] using hv
    simp only [BTree.get?] at h
    split at h
    · exact ia hp.1 _ h
    · exact ib hp.2 _ h

theorem visit_node {f : Row → Bool} {a b : BTree Row}
    (ha : visit f a = true) (hb : visit f b = true) : visit f (.node a b) = true := by
  simp [visit,ha,hb]

private theorem transfer (L : Finset (Finset (Fin 13)))
    (hs : ∀ b ∈ L, 2 ≤ b.card)
    (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b0 : Finset (Fin 13)) (hb0 : b0 ∈ L) (d seed : Nat)
    (hbcard : b0.card = d) (hd : 3 ≤ d)
    (hother : ∀ b ∈ L, 3 ≤ b.card → b ≠ b0 → b.card = 3)
    (hw : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card ≤ 11)
    (hseed : encode13 (univ.filter (fun i : Fin 13 => i.val < d)) = seed)
    (hd13 : d ≤ 13) (solve : ∀ I : Instance seed, Colored I.lines) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  let J := L.filter (fun b => 3 ≤ b.card)
  let W := J.biUnion id
  have hbJ : b0 ∈ J := mem_filter.mpr ⟨hb0, by omega⟩
  let mask (e : Fin 13 ≃ Fin 13) (b : Finset (Fin 13)) := encode13 (b.map e.toEmbedding)
  let F (e : Fin 13 ≃ Fin 13) := J.image (mask e)
  let Good (e : Fin 13 ≃ Fin 13) := (∀ v ∈ W, (e v).val < 11) ∧ seed ∈ F e
  let G := univ.filter Good
  have count (e : Fin 13 ≃ Fin 13) (a : Finset (Fin 13)) : count13 (mask e a) = a.card := by
    simp only [mask, count13_encode13, card_map]
  have hcount : count13 seed = d := by rw [← hseed, count13_encode13, card_prefix_eq d hd13]
  have hG : G.Nonempty := by
    obtain ⟨e,he,hb⟩ := relabel_support_and_block W b0 (subset_biUnion_of_mem id hbJ) hw
    have hmap : b0.map e.toEmbedding = univ.filter (fun i : Fin 13 => i.val < d) := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
        exact mem_filter.mpr ⟨mem_univ _, hbcard ▸ hb v hv⟩
      · rw [card_map, card_prefix_eq d hd13, hbcard]
    have hmask : mask e b0 = seed := by change encode13 (b0.map e.toEmbedding) = seed; rw [hmap,hseed]
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,he,mem_image.mpr ⟨b0,hbJ,hmask⟩⟩⟩
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image G (fun g => score (F g)) hG
  have hgood : Good e := (mem_filter.mp he).2
  have hdom {b : Finset (Fin 13)} (hb : b ∈ J) : ∀ v ∈ b.map e.toEmbedding, v.val < 11 := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    exact hgood.1 i (mem_biUnion.mpr ⟨b,hb,hi⟩)
  have hsmall : ∀ x ∈ F e, x < 2048 := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact encode13_lt_of_dom (hdom hb)
  have htype : ∀ x ∈ F e, x = seed ∨ x ∈ triples := by
    intro x hx
    by_cases hxs : x = seed
    · exact Or.inl hxs
    apply Or.inr
    apply triple_mem x (hsmall x hx)
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    rw [count]
    obtain ⟨c,hc,hce⟩ := mem_image.mp hgood.2
    have hcd : c.card = d := by rw [← count e c, hce,hcount]
    by_cases hbb : b = b0
    · subst b
      have hcb : c ≠ b0 := by rintro rfl; exact hxs hce
      have hc3 := hother c (mem_filter.mp hc).1 (mem_filter.mp hc).2 hcb
      omega
    · exact hother b (mem_filter.mp hb).1 (mem_filter.mp hb).2 hbb
  let E := L.image (mask e)
  have hmaximal (w : Nat) (hv : permOK w = true) (hseed' : seed ∈ (F e).image (pm w)) :
      score ((F e).image (pm w)) ≤ score (F e) := by
    obtain ⟨g,hg,hgdom⟩ := witness_equiv13 w (beq_iff_eq.mp hv)
    have hFe : F (e.trans g) = (F e).image (pm w) := by
      unfold F
      rw [image_image]
      apply image_congr
      intro b hb
      change encode13 (b.map (e.trans g).toEmbedding) = pm w (mask e b)
      rw [show b.map (e.trans g).toEmbedding = (b.map e.toEmbedding).map g.toEmbedding from
        (Finset.map_map e.toEmbedding g.toEmbedding b).symm]
      rw [encode13_map_dom _ g (posM w) (hdom hb) hg]
      exact (permuteMBits_eq w _ (encode13_lt_of_dom (hdom hb))).symm
    rw [← hFe] at hseed' ⊢
    exact hmax (e.trans g) (mem_filter.mpr ⟨mem_univ _,fun i hi => hgdom _ (hgood.1 i hi), hseed'⟩)
  let I : Instance seed := {
    big := F e
    lines := E
    sub := Finset.image_subset_image (Finset.filter_subset _ _)
    seedMem := hgood.2
    small := hsmall
    bigType := htype
    lineType := by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      by_cases h3 : 3 ≤ b.card
      · exact Or.inl (mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h3⟩,rfl⟩)
      · have hb2 : (b.map e.toEmbedding).card = 2 := by rw [card_map]; have := hs b hb; omega
        obtain ⟨i,j,hij,hpair⟩ := (pair13_mask_iff _).mp hb2
        apply Or.inr; change encode13 (b.map e.toEmbedding) ∈ allPairs13; rw [hpair]; exact mem_allPairs13 i j hij
    linear := by
      intro x hx y hy hne
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      apply beq_iff_eq.mp
      rw [clearBit_zero_iff]
      change count13 (encode13 (a.map e.toEmbedding) &&& encode13 (b.map e.toEmbedding)) ≤ 1
      rw [← encode13_inter, count13_encode13, ← Finset.map_inter, card_map]
      exact hl a ha b hb (fun h => hne (congrArg (mask e) h))
    maximal := hmaximal }
  obtain ⟨c,hc⟩ := solve I
  let into (a : L) : I.lines := ⟨mask e a.val, mem_image.mpr ⟨a.val,a.property,rfl⟩⟩
  refine ⟨fun a => c (into a), ?_⟩
  intro a b hab hint
  apply hc (into a) (into b)
  · intro heq
    have hm : mask e a.val = mask e b.val := congrArg Subtype.val heq
    exact hab (Subtype.ext (Finset.map_injective _ (encode13_injective hm)))
  · change (encode13 (a.val.map e.toEmbedding) &&& encode13 (b.val.map e.toEmbedding)) ≠ 0
    apply (inter13_nonzero_iff _ _).mpr
    rw [← Finset.map_inter]
    exact hint.map

private def part0 : BTree Row := (.node (.leaf ⟨[15],0,1793,[[15,528,1088,4224,2304],[129,34,1028,520,320,6144],[66,20,544,2176,4352],[257,18,68,4128,1152,2560],[65,260,24,160,3072],[513,2056,4112,1056,384],[2049,4098,132,80,288,1536],[72,144,2080,1280,4608],[130,2052,264,48,576,5120],[1025,258,4104,2064,96,640],[17,1026,4100,40,192,768],[33,2050,516,136,1040,4160],[4097,514,36,1032,272,2112]],0x654a987321065a4987321065a9487321065a9847321065a9874321054a9876032154a9876302154a9876320154a987632106a5498732106a5948732106a5984732106a5987432105a4987603215a4987630215a4987632015a4987632106a9548732106a9584732106a9587432105a9487603215a9487630215a9487632015a9487632106a9854732106a9857432105a9847603215a9847630215a9847632015a9847632106a9875432105a9874603215a9874630215a9874632015a9874632105a9876403215a9876430215a9876432015a987643210a6549873210a6594873210a6598473210a6598743210a5498760321a5498763021a5498763201a5498763210a6954873210a6958473210a6958743210a5948760321a5948763021a5948763201a5948763210a6985473210a6985743210a5984760321a5984763021a5984763201a5984763210a6987543210a5987460321a5987463021a5987463201a5987463210a5987640321a5987643021a5987643201a5987643210a9654873210a9658473210a9658743210a9548760321a9548763021a9548763201a9548763210a9685473210a9685743210a9584760321a9584763021a9584763201a9584763210a9687543210a9587460321a9587463021a9587463201a9587463210a9587640321a9587643021a9587643201a9587643210a9865473210a9865743210a9854760321a9854763021a9854763201a9854763210a9867543210a9857460321a9857463021a9857463201a9857463210a9857640321a9857643021a9857643201a985764321000000000002a9875460321a9875463021a9875463201a9875463210a9875640321a9875643021a9875643201a9875643210a9876540321a9876543021a987654320100000000001⟩) (.leaf ⟨[648,546,280,148,82,49,15],649,649,[[15,2064,4128,320,832,1344],[280,546,65,4224,3072],[257,160,1536,6144,1540,1552,1600],[36,1152,4608,1154,1216,1408],[2050,528,1088,384,1089,1092,1096,1120],[648,4097,258,2052,1040,96],[129,4098,1028,72,2560,1060,1284],[2049,1056,576,4352,1064,1184],[82,1025,4100,2056,288,1153,1537],[68,4112,2176,1280,1281,1282,1312,1792],[513,130,260,1032,2080,4160],[148,40,2112,768,5120],[49,1026,516,4104,192,2304]],0xa9658741032a9658741032⟩))
private def part1 : BTree Row := (.node (.leaf ⟨[49,15],50,1282,[[15,1040,544,320,2176],[4097,66,260,528,160,3072],[513,4224,1280,1282,1284,1288,1296,1312,1344],[4160,2304,1536,1537,1538,1540,1544,1552,1568,1664],[257,130,36,4104,2064,1088,1600],[34,516,2056,272,192,5120],[1025,2052,40,144,576,4352],[1026,132,264,80,4128,2560],[65,514,24,1056,384,6144],[129,4098,20,72,2080,768,1792],[2050,68,1032,4112,288,640],[49,258,1028,136,2112,4608],[2049,18,4100,520,96,1152,1408]],0x7a6985432108a9765432107a9684532107a9685432107a9685413207a9685431207a9685432107a9685432107a9864532107a9865432107a9865413207a9865431207a9865432107a9865432106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210a8769543210a8796543210a7698453210a7698543210a7698541320a7698543120a7698543210a7698543210a8976543210a7968453210a7968543210a7968541320a7968543120a7968543210a7968543210a7986453210a7986543210a7986541320a7986543120a7986543210a7986543210a6987451320a6987453120a6987453210a6987541320a6987543120a698754321000000000007a9768453210a9768543210a9768541320a9768543120a9768543210a9768543210a9786453210a9786543210a9786541320a9786543120a9786543210a9786543210a9687451320a9687453120a9687453210a9687541320a9687543120a9687543210a987645321000000000006a9876541320a98765431200000000000500000000004a9867451320a9867453120a9867453210a9867541320a9867543120a9867543210a9876451320a9876453120a9876453210a9876541320a987654312000000000003⟩) (.leaf ⟨[704,546,280,148,82,49,15],705,705,[[15,704,4352,3072],[280,546,129,68,5120],[96,4224,2304,1536,1537,1540,1544,1552],[36,2056,4160,1154,1282,1408],[4097,1056,2560,1060,1064,1120,1184,1312],[513,2052,4104,1040,160,320],[257,528,4128,1088,2176,1092,1096],[82,4100,2080,1152,768,1153,1160],[148,2049,1026,72,288,4608],[2050,136,4112,1280,1281,1284,1344,1792],[65,258,1028,40,2064],[1025,130,260,520,6144,1089],[49,4098,516,1032,2112,384]],0xa9786542310a9587640321⟩))
private def part2 : BTree Row := (.node (.leaf ⟨[112,15],113,1185,[[112,514,260,1032,2176],[15,272,160,1088,4608],[17,4098,1028,544,2112,384],[513,4100,2056,1280,1296,1312,1344,1408],[66,132,264,528,1056,6144],[129,20,520,2080,320,5120],[34,516,24,192,4352,3072],[33,4104,144,576,2304,1600],[2049,258,40,4112,1152,1216,1664],[65,1026,136,2064,4128,768],[4097,130,2052,72,1536,1552,1568,1792],[257,2050,36,1040,4160,640],[1025,18,68,288,4224,2560]],0x54a9876032154a9876302154a9876320154a987632105a4987603215a4987630215a4987632015a4987632108a9764532108a9765432105a9487603215a9487630215a9487632015a9487632105a9847603215a9847630215a9847632015a9847632105a9874603215a9874630215a9874632015a9874632105a9876403215a9876430215a9876432015a98764321000000000009a8794653210a8796453210a8796543210a5498760321a5498763021a5498763201a5498763210a8974653210a8976453210a8976543210a5948760321a5948763021a5948763201a5948763210a5984760321a5984763021a5984763201a5984763210a5987460321a5987463021a5987463201a5987463210a5987640321a5987643021a5987643201a5987643210a9874653210a987645321000000000008a9548760321a9548763021a9548763201a9548763210a9584760321a9584763021a9584763201a9584763210a9587460321a9587463021a9587463201a9587463210a9587640321a9587643021a9587643201a9587643210a9854760321a9854763021a9854763201a9854763210a9857460321a9857463021a9857463201a9857463210a9857640321a9857643021a9857643201a9857643210⟩) (.leaf ⟨[392,321,290,148,82,49,15],393,549,[[4128,1536,1537,1538,1540,1544,1552,1600,1664,1792],[392,1025,4098,2064,576,580,608],[4097,130,2052,1032,528,96,784],[129,514,272,1088,6144,1092,1096,1120],[148,290,513,72,3072],[1028,40,4112,640,2304,641,642,704],[49,1026,68,2056,4224,768],[36,24,4160,1152,2560,1153,1154],[15,2080,192,4608,1216],[321,2050,516,4104,1040,160],[260,544,2112,5120,672],[82,2049,1056,4352,1060,1064,1184,1568],[4100,520,2176,1280,552,584,1296]],0x8a4756923108a976543210a847569231000000000150a8976543210⟩))
private def part3 : BTree Row := (.node (.leaf ⟨[82,49,15],83,1185,[[257,1026,20,520,2080,192],[129,4098,1028,72,544,2304],[258,2052,136,1040,4128,576],[513,68,4104,272,160,3072],[82,4100,264,1056,640],[65,130,36,2056,4112,768,1792],[49,514,132,1032,2112,4352],[2049,516,40,144,320,5120],[4097,2050,24,96,1152,1408,1664],[4224,1280,2560,1281,1282,1284,1288,1296,1312,1344],[384,1536,6144,1537,1538,1540,1544,1552,1568,1600],[1025,34,260,528,4160,2176],[15,2064,288,1088,4608,1216]],0x8a9765432108a9765432108a9765423108a9765432108a9756432018a9765432107a9865432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a98654321000000000013a8795643201a8796543210a8796543210a8796542310a8796543210a8795643201a8796543210a8975643201a8976543210a8976543210a8976542310a8976543210a8975643201a8976543210a7986543210a7985642301a7985643201a7985643201a7986542310a7986543210a7986543210a7986542310a7986543210a98756432010000000001200000000011a987654231000000000010a98756432010000000000fa9786543210a9785642301a9785643201a9785643201a9786542310a9786543210a9786543210a9786542310a97865432100000000000ea9875642301a9875643201a9875643201a98765423100000000000d0000000000ca98765423100000000000ba98765423100000000000a⟩) (.leaf ⟨[548,321,290,148,82,49,15],549,549,[[4097,514,68,2056,1040,160,1296],[321,4098,2052,136,528,1056],[1025,24,576,2176,4352],[82,260,520,2080,5120,648],[1536,6144,1537,1538,1544,1552,1600,1664,1792],[4100,1152,2560,1153,1154,1160,1184,1216,1408],[4112,1088,640,2304,641,642,1092,1096,1120],[49,2050,4104,192,1280,704,1284],[2049,130,1028,40,272,4608],[15,96,384,3072,896],[548,264,2112,4224,1288],[129,1026,72,2064,4128,768],[148,290,513,1032,4160]],0x876a94532108a976543210a7698453210a6598472103a7698453210⟩))
private def part4 : BTree Row := (.node (.leaf ⟨[193,49,15],194,1121,[[15,528,4128,2112,384,1408],[1025,514,4104,144,96,2304],[257,2050,4100,72,1040,544,1168],[66,1028,40,272,4224,2560],[4098,260,136,80,1056,1568],[193,34,20,520,4352,3072],[2049,18,516,264,4160,1152,1184],[130,36,24,1088,768,6144],[513,2052,1032,4112,160,320],[4097,1026,68,2064,288,640],[2080,1536,1537,1538,1540,1544,1552,1600,1664,1792],[49,258,132,2056,576,5120],[2176,1280,4608,1281,1282,1284,1288,1296,1312,1344]],0x6a9458713206a9458731206a9458732108a9764532108a9765432106a9548713206a9548731206a9548732106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210a9845763210a9854763210a987645321000000000017a9876541320a98765431200000000001600000000015a8967453210a8967543210a6945871320a6945873120a6945873210a8976453210a8976543210a6954871320a6954873120a6954873210a6987451320a6987453120a6987453210a6987541320a6987543120a6987543210a9867453210a9867543210a9645871320a9645873120a9645873210a987645321000000000014a9654871320a9654873120a9654873210a9687451320a9687453120a9687453210a9687541320a9687543120a9687543210⟩) (.leaf ⟨[552,321,290,148,82,49,15],553,553,[[148,321,552,2050,5120],[15,1040,4128,192,2304,704],[136,2080,1536,1537,1538,1540,1552,1600,1792],[2052,1152,4608,1153,1154,1160,1184,1216,1408],[36,2056,4160,640,1280,641,642,1296],[129,260,4112,1088,2560,1096,1120],[82,1025,4100,768,896],[49,1032,576,384,6144],[514,1028,4104,160,2112,1284],[290,516,24,4224,3072],[4097,1026,68,264,528,2176],[513,130,72,2064,1056,4352],[2049,4098,272,96,1664]],0x975a84623019a875643201786a94532107a986542310a7698452310a6598471203a7694853201⟩))
private def part5 : BTree Row := (.node (.leaf ⟨[194,49,15],195,1121,[[129,258,1028,40,528,2112],[4097,516,2056,272,160,1088],[49,2050,68,1032,384,4608],[194,513,36,264,2064,5120],[4098,2176,1536,1540,1544,1552,1568,1600,1792],[4128,1280,2560,1284,1288,1296,1344,1408],[65,34,4100,144,768,3072],[2049,520,1040,96,4352,1168],[1026,260,24,2080,576,4224],[514,20,136,1056,4160,2304],[15,80,288,640,6144,1312],[257,2052,72,4112,1152,1184,1664],[1025,18,132,4104,544,320]],0x76a5498320176a985432107a6549832017a6985432106a9458713026a9458731025a9468732108a9764532108a9765432106a9548713026a9548731025a9648732106a9874513206a9874531205a9874632016a9875413206a9875431205a987643201a9845763201a9854763201a98764532100000000001aa987654231000000000019a7654983201a7698543210a8967453210a8967543210a6945871302a6945873102a5946873210a8976453210a8976543210a6954871302a6954873102a5964873210a6987451320a6987453120a5987463201a6987541320a6987543120a5987643201a9867453210a9867543210a9645871302a9645873102a9546873210a987645321000000000018a9654871302a9654873102a9564873210a9687451320a9687453120a9587463201a9687541320a9687543120a9587643201⟩) (.leaf ⟨[608,321,290,148,82,49,15],609,609,[[15,1280,6144,1296,1408,1792],[49,2050,1032,4160,1288,1544],[36,4112,2112,640,641,642,648,896,1664],[264,2080,4224,1536,1537,1538,1540,1552],[4100,272,1152,2560,1153,1154,1160,1184,1216],[608,4097,130,260,3072],[148,321,4098,520,1056],[290,129,516,4104,2064,1088],[2049,68,136,768,5120,784],[1025,24,160,2304,4608],[514,2056,1040,192,4352],[82,513,1028,40,2176,1284],[1026,2052,72,528,4128,384]],0x9a8756432019a8756432019a8765432109a8765432108a976543210a7495682310a7495683210⟩))
private def part6 : BTree Row := (.node (.leaf ⟨[208,49,15],209,897,[[15,208,4128,768,3072],[49,516,2056,4160,384,1408],[258,4100,40,1088,2176,1600],[1026,260,528,160,2112],[130,68,520,2064,288,5120],[257,514,20,1056,6144,1120,1184],[2049,66,4104,272,544,1152],[1025,36,24,576,4224,2304],[513,18,132,1032,96,4352],[34,1028,136,4112,320,2560],[65,4098,264,1040,2080,640],[4097,2052,72,1536,1552,1568,1664,1792],[129,2050,1280,4608,1296,1312,1344]],0x76a9854132076a9854312076a9854321076a985432107a6985413207a6985431207a6985432107a6985432107a9685413207a9685431207a9685432107a9685432107a9865413207a9865431207a9865432107a9865432106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210a98675432100000000001e0000000001d0000000001ca7698541320a7698543120a7698543210a7698543210a8967543210a7968541320a7968543120a7968543210a7968543210a8976543210a7986541320a7986543120a7986543210a7986543210a6987451320a6987453120a6987453210a6987541320a6987543120a6987543210a9867543210a9768541320a9768543120a9768543210a97685432100000000001ba9786541320a9786543120a9786543210a9786543210a9687451320a9687453120a9687453210a9687541320a9687543120a9687543210⟩) (.leaf ⟨[641,321,290,148,82,49,15],642,642,[[290,641,68,2056,5120],[15,4112,2176,1536,1568,1600,1792],[148,520,4128,3072,776],[4160,1280,2560,1284,1288,1296,1408],[1152,768,6144,772,784,1154,1160,1184,1216],[321,2080,4224,1538,1540,1544,1552],[2050,36,72,1040,384,4608],[82,4100,1032,544,2304],[49,514,136,1088,4352],[4098,1028,264,2064,160,576],[2049,260,4104,528,1056,192],[1025,130,516,40,272,2112],[4097,1026,2052,24,96]],0x9a8765432109a8756432019a8756432019a8765432109a8765432108a976543210⟩))
private def part7 : BTree Row := (.node (.leaf ⟨[448,49,15],449,449,[[448,18,40,2560,5120],[49,1536,6144,1600,1664,1792],[15,272,160,4608,3072],[129,1026,260,528,4160],[4097,258,20,544,2112],[2050,132,1032,4112,96,768],[520,144,4128,1088,2304],[1025,36,136,2064,576,4352],[4098,516,2056,80,288,1152],[257,514,1028,72,2080,4224],[2049,66,4100,24,640,1280],[65,130,2052,4104,1056],[513,34,68,264,1040,2176]],0x76a9845321076a9854321076a9854132076a9854312076a9854321076a985432107a6984532107a6985432105a4987603215a4987630215a4987632015a4987632107a9684532107a9685432105a9487603215a9487630215a9487632015a9487632107a9864532107a9865432105a9847603215a9847630215a9847632015a9847632106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210a7698453210a7698543210a5498760321a5498763021a5498763201a5498763210a7968453210a7968543210a5948760321a5948763021a5948763201a5948763210a7986453210a7986543210a5984760321a5984763021a5984763201a5984763210a6987451320a6987453120a6987453210a6987541320a6987543120a6987543210⟩) (.leaf ⟨[648,321,290,148,82,49,15],649,649,[[321,648,2052,5120],[15,2064,1152,4608,1184,1216,1408],[148,290,4104,576,3072],[96,4224,1280,2560,1284,1288,1296],[2176,1536,1537,1538,1540,1552,1568,1600,1792],[129,1032,4128,2112,768,772,784],[4097,130,68,1040,544,2304],[82,516,2056,1056,4352],[49,514,1028,4160,384],[36,264,528,1088,6144],[1025,2050,260,72,4112,160],[513,1026,4100,24,2080,192],[2049,4098,40,272]],0x9a8756432019a8765432109a8765432109a8756432019a8756432019a8765432109a8765432108a976543210⟩))
private def part8 : BTree Row := (.node (.leaf ⟨[400,112,15],401,705,[[15,192,1536,6144,1552,1568,1792],[2049,514,1028,136,288,4160],[129,66,4100,1040,544,2304],[2050,20,40,1088,4352,1216,1600],[65,4104,528,1056,1184,1312],[17,1026,2052,4224,768,800,832],[4097,258,36,24,2112,640,1664],[257,34,132,72,4608,3072],[33,18,264,576,2176,5120],[1025,130,520,2064,4128,320],[400,513,4098,68,1032,2080],[516,2056,4112,160,1280,1344],[112,260,1152,2560]],0x54a9876032154a9876302154a9876320154a987632105a4798603215a4798630215a4798632015a4798632105a7498603215a7498630215a7498632015a7498632105a9847603215a9847630215a9847632015a9847632105a9874603215a9874630215a9874632015a9874632105a9876403215a9876430215a9876432015a987643210a5479860321a5479863021a5479863201a5479863210a98756432100000000001fa5749860321a5749863021a5749863201a5749863210a5984760321a5984763021a5984763201a5984763210a5987460321a5987463021a5987463201a5987463210a5987640321a5987643021a5987643201a5987643210⟩) (.leaf ⟨[672,321,290,148,82,49,15],673,673,[[15,672,2304,5120],[148,321,40,4608,3072],[49,4104,1152,2560,1216,1408],[290,1536,6144,1537,1540,1544,1552,1600],[129,4128,576,1280,1284,1288,1296],[4097,130,1056,2112,768,772,776,784],[1026,68,136,2064,4352,1538],[82,516,1032,2080,384],[260,520,1040,4160,2176],[2049,4098,1028,264,528,192],[513,4100,2056,272,1088],[1025,514,2052,24,96,4224],[2050,36,72,4112,1792]],0x9a8765432109a8756432019a8765432109a8765432109a8756432019a8756432019a8765432109a8765432108a976543210⟩))
private def part9 : BTree Row := (.node (.leaf ⟨[896,112,15],897,897,[[15,112,896,6144],[18,260,520,160,2112,5120],[129,34,68,1032,2064,4352],[516,136,1040,2080,320],[33,514,20,72,4224,3072],[513,272,1056,4160,2176],[257,66,4112,544,1152],[2050,264,4128,192,1536],[2049,130,4100,24,288,1088],[4097,1026,2052,40,144,576],[17,4098,36,1280,2560],[65,1028,4104,528,2304],[1025,258,132,2056,4608]],0x65a9487321065a9847321065a987432105476a9803215476a9830215476a9832015476a9832106a5948732106a5984732106a5987432105746a9803215746a9830215746a9832015746a9832106a9548732106a9584732106a9587432105764a9803215764a9830215764a9832015764a9832105a9847603215a9847630215a9847632015a9847632105a9874603215a9874630215a9874632015a9874632105a9876403215a9876430215a9876432015a987643210⟩) (.leaf ⟨[772,321,290,148,82,49,15],773,773,[[15,96,1152,6144,1408,1664],[148,290,72,2560,5120],[82,772,40,4224,3072],[321,4128,2176,1536,1552],[49,1032,192,2304,4608],[68,4104,1040,2080,640,1296],[130,520,2064,1056,4352],[2049,136,4112,544,1088],[1026,4100,2056,272,160,576],[1025,4098,36,528,2112,384],[513,2050,1028,24,4160],[129,514,2052,1280],[4097,264]],0x974a5683210974a6583201974a5683210974a6583201974a5683210874a56932109a8756432019a8765432109a8765432109a8756432019a8765432109a8765432107a6948523017a6948532017a6984523107a6984532108a976543210⟩))
private def part10 : BTree Row := (.node (.leaf ⟨[100,82,49,15],101,1097,[[15,2064,4128,1088,640,1344],[513,2050,1028,24,288,192],[82,1025,260,136,2080,4608],[1152,4352,1153,1154,1156,1160,1168,1184,1216,1664],[49,4098,516,1032,320,2176],[257,514,72,144,1056,6144],[100,2049,130,520,272,5120],[129,258,2052,4104,1040,544],[65,34,132,2056,4112,768,1792],[1026,4100,40,528,2112,384],[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[4160,1280,2560,1281,1282,1284,1288,1296,1312,1408],[4097,20,264,160,576,3072]],0x7a9846531027a9846531027a9864531207a9864531207a9865432107a98654321000000000025a8794653102a8796453120a8796543210a8796543210a8795463021a8795643201a8796543210a8974653102a8976453120a8976543210a8976543210a8975463021a8975643201a8976543210a7984653102a7984653102a7986453120a7986453120a7986543210a7986543210a9874653102a98764531200000000002400000000023a9875463021a987564320100000000022a9784653102a9784653102a9786453120a9786453120a9786543210a9786543210a9874653102a9874653102a9876453120a98764531200000000002100000000020⟩) (.leaf ⟨[385,324,290,148,82,49,15],386,585,[[15,4112,544,192,3072],[4128,1536,1537,1538,1540,1544,1552,1600,1664,1792],[49,324,2050,520,5120,648],[4097,2112,1152,768,784,1154,1160,1184],[385,4098,2064,1056,1060,1064,1120,1568],[130,2056,96,1280,4608,1296],[516,4104,2080,1088,1089,1216],[290,65,1028,136,528,6144],[4100,72,272,160,2560,1096],[148,1025,514,40,4160,2304],[2049,1026,24,576,4224,608],[2052,264,1040,640,642,672,704],[82,513,36,1032,2176,4352]],0x8a4567931208a976543210a8456793120a9865743102a98657431020000000015200000000151a8976543210⟩))
private def part11 : BTree Row := (.node (.leaf ⟨[148,82,49,15],149,1154,[[260,2056,1040,160,576],[129,34,4104,272,1088,1600],[516,2064,4128,1152,1154,1160,1216,1408],[4097,1026,72,528,2080,384],[148,1025,4098,520,288,2112],[4160,2304,1536,1537,1538,1540,1544,1552,1568,1664],[640,1280,6144,1281,1282,1284,1288,1296,1312,1344],[82,257,2052,1032,544,4224],[49,514,4100,136,320,3072],[513,2050,68,24,1056,4352,1184],[15,4112,96,2176,768,1792],[2049,258,1028,40,192,4608],[65,130,36,264,2560,5120]],0x8a9576430218a9765432108a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210a9857643021a98756432010000000002e0000000002d0000000002ca9857643021a98756432010000000002ba8965743102a8967543120a8957643021a8956743012a8957643021a8976543210a8975643201a8965743102a8975643201a8976543210a8967543120a8976543210a8976543210a9865743102a9867543120a9857643021a9856743012a98576430210000000002aa9875643201a9865743102a987564320100000000029a9867543120000000000280000000002700000000026a9865742103a9865743102a9867542130a9867543120⟩) (.leaf ⟨[392,324,290,148,82,49,15],393,393,[[15,160,4160,768,3072,784],[2049,1536,1538,1540,1544,1552,1568,1600,1664,1792],[520,272,1088,6144,1089,1120,1216],[1028,24,2112,640,4352,641,642,672],[49,1026,2052,4104,192,704],[65,4098,1056,2560,1060,1064,1184],[4112,544,1152,2304,548,552,608,1153,1154],[257,1032,528,4128,2176,1096],[324,1025,514,40,2064,4224],[4097,130,516,2056,96,1280],[129,2050,36,72,1040,4608,1296],[82,392,513,4100,2080,1537],[148,290,576,5120,577,584]],0x8a4567901238a976543210a8456790123a8976543210⟩))
private def part12 : BTree Row := (.node (.leaf ⟨[162,82,49,15],163,1097,[[1028,520,144,288,2112],[162,513,260,72,4112,3072],[2049,4100,24,1088,640,1120,1344],[258,2056,4128,1152,1153,1156,1168,1216,1664],[129,2050,20,40,4160,768,1792],[82,257,2052,136,544,5120],[49,1026,132,4104,320,2560],[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[65,4098,516,1032,272,2080,1160],[4097,68,264,528,1056,2176],[1025,514,36,2064,192,4352],[576,1280,6144,1281,1282,1284,1288,1296,1312,1408],[15,1040,96,384,4608]],0x8a9765423108a9765432108a9765432107a9684523107a9684532107a9865423107a986543210a986745321000000000039a986745321000000000038a9876542310000000000370000000003600000000035a8976543210a8967453210a8967452310a8967453210a8967453210a8976543210a8976542310a8976543210a8976543210a7968452310a7968453210a7986542310a798654321000000000034a9867453210a9867452310a9867453210a986745321000000000033a98765423100000000003200000000031a9768452310a9768453210a9786542310a9786543210a9876542310000000000300000000002f⟩) (.leaf ⟨[548,324,290,148,82,49,15],549,549,[[15,2080,4160,896,1408,1664],[49,324,640,3072,642,648],[160,1536,6144,1537,1538,1544,1552,1600,1792],[148,257,2050,1088,4608,1096,1120],[548,130,4104,2112,1280,1281,1296],[65,4098,24,1056,2176,768],[264,4112,1152,2560,1153,1154,1184,1216],[514,4100,1032,2064,96,1160,1288],[290,2049,136,576,5120],[4097,40,1040,192,2304,704],[129,1026,2052,72,528,4352],[82,513,1028,2056,4128,384],[1025,520,272,4224,1089]],0x876a94532108a976543210a7698453210a6497581203a6598473102a8967543120a7698453210a7698453210⟩))
private def part13 : BTree Row := (.node (.leaf ⟨[164,82,49,15],165,1093,[[4098,1028,40,2064,320,640],[1025,258,4100,72,144,544],[513,2050,260,4112,1088,1096,1120,1216],[65,2052,4104,288,1152,1154,1168,1664],[257,130,2056,1040,96,4608],[164,24,2112,768,5120],[15,528,2080,4160,384,1408],[2176,1536,1537,1538,1540,1544,1552,1568,1600,1792],[4097,34,20,1032,576,2304,1160],[2049,1026,520,272,4128,192],[82,129,516,264,1056,6144],[4224,1280,2560,1281,1282,1284,1288,1296,1312,1344],[49,514,68,136,4352,3072]],0x7a9584630218a9765432107a9856432017a9684521306a9784532107a9865423106a987543120a986745312000000000043a98674531200000000004200000000041a9867453120000000000400000000003fa8976543210a8967453120a8967453120a8967453120a7958463021a8976543210a8976543210a8976543210a7985643201a7968452130a6978453210a7986542310a69875431200000000003ea9867453120a9867453120a9867453120a97584630210000000003d0000000003c0000000003ba9785643201a9768452130a9678453210a9786542310a96875431200000000003aa9875643201⟩) (.leaf ⟨[552,324,290,148,82,49,15],553,553,[[148,552,257,2050,5120],[15,4128,640,704,896,1664],[4104,2176,1536,1537,1538,1540,1552,1600,1792],[324,2064,1152,4608,1153,1154,1160,1184],[36,576,1280,6144,1281,1296,1408],[4098,528,1088,2304,1089,1096,1120,1216],[290,129,2056,1040,4160,641],[82,4097,1032,160,2560,1288],[49,1026,516,264,2112,4224],[513,192,4352,3072],[1025,130,4100,72,272,2080,642],[2049,514,1028,24,96,384],[65,2052,136,4112,1056,768]],0x786a94532108a976543210a7698452310a6598471302a7594863012⟩))
private def part14 : BTree Row := (.node (.leaf ⟨[224,82,49,15],225,801,[[15,4112,2080,768,832,896,1792],[4097,34,1028,264,144,576],[257,132,4104,528,1056,2112],[513,2050,20,136,4128,1088,1344],[288,1152,6144,1153,1154,1156,1160,1168,1664],[82,129,4100,1032,544,2304],[2176,4352,1536,1537,1538,1540,1544,1552,1568,1600],[4160,1280,2560,1281,1282,1284,1288,1296,1312,1408],[130,36,24,320,4608,3072],[65,1026,516,2056,272,4224],[224,2049,4098,260,520,1040],[1025,514,68,40,2064,384],[49,258,2052,72,640,5120]],0x7a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a9865432100000000004a00000000049a987654231000000000048a987564320100000000047a8976543210a8976542310a8976543210a8975643201a8976543210a7985642301a7985643201a7985643201a7986542310a7986543210a7986543210a7986542310a798654321000000000046a987654231000000000045a987564320100000000044a9785642301a9785643201a9785643201a9786542310a9786543210a9786543210a9786542310a9786543210⟩) (.leaf ⟨[577,324,290,148,82,49,15],578,578,[[148,290,577,2056,5120],[15,96,4224,1280,1296,1792],[2052,272,4160,640,642,648,672,1664],[4097,2176,1536,1538,1540,1544,1552,1568],[514,4100,264,2064,1088,1120,1216],[4128,1152,2560,1153,1154,1160,1408],[49,1032,384,6144,896],[82,2049,4104,1056,768,1184],[1028,520,4112,160,2112],[324,1025,2050,136,544],[4098,516,40,1040,192,2304],[129,1026,72,528,2080,4352],[257,130,36,24,4608,3072]],0x975a4863012975a4863012875a49630129a8765432109a8765432108a976543210a7594863012a6594872031⟩))
private def part15 : BTree Row := (.node (.leaf ⟨[385,82,49,15],386,785,[[2049,1026,36,136,272,576],[82,132,4104,768,3072,800],[513,160,1280,6144,1282,1284,1288,1296,1344],[544,2112,1152,4352,1154,1156,1160,1168],[4224,1536,1537,1538,1540,1544,1552,1568,1600,1792],[15,2064,288,1088,4608,1216],[65,260,520,144,2080,5120],[385,2050,516,40,1040,4160],[49,4098,1028,264,192,2560],[130,68,1032,528,4128,2304],[1025,34,4100,24,320,2176,832],[4097,258,20,2056,96,640,1664],[514,2052,72,4112,1056,1184,1312]],0x7a9865432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210a9786543210a9786542310a9786543210a97865432100000000004f0000000004e0000000004da98765423100000000004c0000000004ba7986543210a7985642301a7985643201a7985643201a7986542310a7986543210a7986543210a7986542310a7986543210⟩) (.leaf ⟨[584,324,290,148,82,49,15],585,585,[[148,290,584,1025],[15,4112,2176,1536,1568,1792],[40,2112,4352,1537,1538,1540,1552,1664],[257,136,528,1056,6144,1120],[49,1028,192,2304,4608],[24,4160,640,3072,641,642,896],[2049,1026,264,544,4224],[4100,2064,1152,768,1153,1154,1160,1184,1216],[82,2056,160,5120,672],[324,513,130,4104,1040,2080],[4097,514,2052,96,1280,1288,1296,1408],[65,4098,36,1032,384,2560],[129,2050,516,272,4128,1088]],0x794a5683012785a49630129a8765432109a8765432108a976543210a7594862013a6495782031⟩))
private def part16 : BTree Row := (.node (.leaf ⟨[388,82,49,15],389,785,[[82,1025,4100,136,288,800],[15,4112,1056,2112,640,1312],[2049,4352,1536,1540,1544,1552,1568,1600,1664],[129,34,20,2056,4160,768,1792],[49,516,4104,1088,2304,1216],[258,68,40,1040,4224,2560],[2050,576,1152,832,1160,1168,1184],[388,513,1026,72,2064,4128],[4098,544,2176,1280,1288,1296,1344],[514,1028,24,160,320,6144],[4097,36,264,528,192,3072],[257,2052,520,144,96,5120],[65,130,1032,272,2080,4608]],0x87a9564320187a965432108a7956432018a7965432108a9756432018a9765432107a9865432107a9856423016a9847531027a9856432017a9865423106a9874531207a9865432107a9865423105a987643021a9786543210a9786543210a8795643201a8796543210a9875643201000000000520000000005100000000050a8975643201a8976543210a7986543210a7985642301a6984753102a7985643201a7986542310a6987453120a7986543210a7986542310a5987643021⟩) (.leaf ⟨[608,324,290,148,82,49,15],609,609,[[15,608,384,3072],[148,4097,2050,1288,1544,1792],[36,272,2112,640,5120,641,642,648],[264,2080,4224,1536,1537,1538,1540,1552],[4104,2064,1152,1153,1154,1184,1216,1408,1664],[514,2052,136,4160,1280,1281,1296],[290,513,4112,1088,2176],[65,1026,4100,40,768,784,896],[324,129,2056,1040,4608],[49,516,1032,6144,1160],[82,2049,1028,520,160,4352],[1025,130,72,528,4128,2304],[257,4098,24,1056,192,2560]],0x9a8765432109a8765432109a8765432109a8765432108a976543210a7495682013a7495683012⟩))
private def part17 : BTree Row := (.node (.leaf ⟨[400,82,49,15],401,705,[[15,2304,1536,1552,1568,1600,1664],[65,4098,160,768,1792],[34,4100,520,2176,1280,1344],[82,516,2056,1056,4224,1312],[2049,4104,528,320,1152,1184],[2050,68,40,1040,640,4352],[257,20,1032,4128,192,2560],[129,1026,2052,24,288,4160,800],[132,2080,576,5120,832],[49,258,1028,136,2112,4608],[400,1025,72,544,6144],[4097,514,36,264,2064,1088,1216],[513,130,260,4112,96,3072]],0x87a9654231087a9654321087a9564320187a965432108a7965423108a7965432108a7956432018a7965432108a9765423108a9765432108a9756432018a9765432107a9865432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210a8796542310a8796543210a8795643201a8796543210a987564320100000000053a8976542310a8976543210a8975643201a8976543210a7986543210a7985642301a7985643201a7985643201a7986542310a7986543210a7986543210a7986542310a7986543210⟩) (.leaf ⟨[641,324,290,148,82,49,15],642,642,[[290,641,72,2064,5120],[15,96,4224,768,3072,784],[65,4098,2176,1536,1540,1544,1552,1568,1792],[2080,1280,4608,1281,1288,1296,1408],[324,4112,1152,2560,1154,1160,1184],[49,520,1088,6144,776,1216],[148,1032,4128,576,2304],[4104,1040,544,2112,384],[82,2049,516,136,1056,4352],[2050,1028,264,528,160,4160],[1025,514,4100,40,272,192],[257,1026,2052,24,1538],[4097,130,36,2056,1600]],0x9a8765432109a8765432109a8765432109a8765432109a8765432108a976543210⟩))
private def part18 : BTree Row := (.node (.leaf ⟨[416,82,49,15],417,417,[[15,416,576,6144,1600],[82,4097,2052,1536,1568,1664,1792],[49,1026,4100,2176,768,832],[1032,4112,192,2304,704],[1028,264,144,96,2560],[129,34,260,72,4608,3072],[2049,130,520,272,1056,4160],[36,1040,2112,640,4352],[513,40,2064,1088,4224,1344],[2050,68,136,528,4128,1280],[65,258,516,2056,5120],[257,514,20,4104,2080,1152,1216],[1025,4098,132,24,544,320]],0x87a9654321087a9654231087a9654321087a9564320187a965432108a7965432108a7965423108a7965432108a7956432018a7965432108a9765432108a9765423108a9765432108a9756432018a9765432107a9865432107a9856423017a9856432017a9856432016a9874513206a9874531206a9874532107a9865423107a986543210a8796543210a8796542310a8796543210a8795643201a8796543210a8976543210a8976542310a8976543210a8975643201a8976543210a7986543210a7985642301a7985643201a7985643201a6987451320a6987453120a6987453210a7986542310a7986543210⟩) (.leaf ⟨[642,324,290,148,82,49,15],643,643,[[49,324,642,2056,5120],[4224,1536,1537,1544,1552,1568,1600,1792],[148,290,4097,520,3072],[65,4098,1152,2560,1160,1184,1408],[15,1040,160,4160,2304],[4128,576,2176,1280,1281,1288,1296],[1032,2080,192,768,769],[129,2050,4100,72,528,1056,784],[513,1028,136,2064,4352],[82,1025,2052,4104,544,384],[2049,36,264,4112,1088,776,1216],[257,516,24,96,6144,1540],[1026,40,272,2112,4608]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a976543210⟩))
private def part19 : BTree Row := (.node (.leaf ⟨[896,82,49,15],897,897,[[15,896,2112,5120],[82,136,544,4352,3072],[49,130,264,576,6144],[260,144,4128,1088,2560],[129,68,520,1056,2304],[516,40,4160,2176,1280],[258,4112,2080,192,1536],[257,34,132,1032,2064,4608],[65,514,2052,4104,1040,288],[4097,1028,2056,528,160,320],[1025,2050,4100,72,272],[2049,1026,36,24,4224],[513,4098,20,96,1152]],0x87a9564320187a9654321087a9654321087a9654231087a9654321087a9564320187a965432108a7956432018a7965432108a7965432108a7965423108a7965432108a7956432018a7965432108a9756432018a9765432108a9765432108a9765423108a9765432108a9756432018a9765432107a9865432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210⟩) (.leaf ⟨[648,324,290,148,82,49,15],649,649,[[49,324,648,2050,5120],[15,2064,1152,4608,1184,1216,1408],[148,290,4097,576,3072],[2052,96,4224,1280,1281,1288,1296],[4104,2176,1536,1537,1538,1540,1552,1568,1600,1792],[130,1032,2080,4160,768,769,784],[129,4098,72,1040,544,2304],[82,513,2056,1056,4352],[1025,528,4128,2112,384],[2049,516,264,4112,160,1088],[257,514,1028,24,192,6144],[65,1026,4100,40,272],[36,2560]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a976543210⟩))
private def part20 : BTree Row := (.node (.leaf ⟨[336,193,49,15],337,673,[[15,1040,96,384,4608],[2064,4128,1088,768,769,770,772,776,896],[4160,2176,1280,1281,1282,1284,1288,1312,1792],[288,1536,6144,1537,1538,1540,1544,1552,1600,1664],[4097,2050,516,72,1152,1168,1184,1408],[257,34,1028,520,144,2112],[193,18,2052,4104,544,800,1568],[49,4098,132,1032,576,2304],[1026,68,264,528,2080,4224],[513,258,20,2056,160,5120],[66,36,24,640,4352,3072],[2049,514,260,136,4112,1056,1120],[336,1025,130,4100,40,2560]],0x6a9458713206a9458731206a9458732106a9548713206a9548731206a9548732106a9874513206a9874531206a9874532106a9875413206a9875431206a98754321000000000056a9854763210a6945871320a6945873120a694587321000000000055a6954871320a6954873120a6954873210a6987451320a6987453120a6987453210a6987541320a6987543120a698754321000000000054a9645871320a9645873120a9645873210⟩) (.leaf ⟨[672,324,290,148,82,49,15],673,673,[[15,672,1040,4160,2304],[49,324,136,4608,3072],[4097,2052,520,1152,1216,1408],[290,4224,1536,1537,1540,1544,1552,1600],[130,36,576,1280,6144,1281,1288,1296],[4098,1056,2112,768,769,776,784],[148,1026,2056,96,4352,1538],[82,513,4100,1032,2080,384],[257,516,24,2176,5120],[1025,2050,264,528,4128,192],[129,4104,272,1088,2560],[2049,514,1028,72,4112],[65,40,2064,1792]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a976543210⟩))
private def part21 : BTree Row := (.node (.leaf ⟨[769,193,49,15],770,770,[[15,272,96,2560,5120],[193,514,36,264,4112,3072],[49,520,320,1152,6144],[769,130,2064,1056,4160],[4097,34,132,80,2304,1536],[136,1040,2080,576,4352],[68,528,4128,2176,1280],[1026,260,24,160,2112,4608],[18,4100,2056,1088,384],[2050,1028,4104,288,640],[4098,2052,1032,144,544],[1025,258,20,72],[2049,66,516,40,4224]],0x86745a9321086754a93210867a9453210867a9543210645a9871320645a9873120645a987321087645a9321087654a93210876a9453210876a9543210654a9871320654a9873120654a98732108a9674532108a9675432106a9458713206a9458731206a9458732108a9764532108a9765432106a9548713206a9548731206a9548732106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210⟩) (.leaf ⟨[704,324,290,148,82,49,15],705,705,[[15,272,96,1152,2560],[148,290,72,4608,3072],[514,4128,1280,1281,1288,1296,1408],[136,1536,6144,1537,1538,1552,1568,1792],[2049,4098,36,1088,768,776,784],[49,130,1028,2056,4352,1540],[82,257,2052,1032,544,4224],[324,129,520,4112,2080,1544],[513,4100,2064,1056,384],[65,516,4104,1040,2176],[40,528,2112,5120],[704,4097,1026,24,2304],[1025,2050,264,160,4160]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a976543210a7495683012⟩))
private def part22 : BTree Row := (.node (.leaf ⟨[770,193,49,15],771,771,[[193,770,36,24,3072],[4100,2304,1536,1552,1568,1600,1664],[49,4104,1280,2560,1344,1408],[4097,66,516,2176,1296,1312],[520,144,2080,1088,4352],[513,68,1032,272,160,6144],[4098,1028,2056,80,544,384],[1026,2052,40,528,320,4224],[2050,4112,288,576,1152],[15,2064,1056,4160,640],[2049,130,260,72,1040,4128],[257,34,20,136,2112,5120],[1025,18,132,264,96,4608]],0x645a9871302645a9873102546a9873210654a9871302654a9873102564a98732108a9674532108a9675432106a9458713206a9458731206a9458732108a9764532108a9765432106a9548713206a9548731206a9548732106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210⟩) (.leaf ⟨[769,324,290,148,82,49,15],770,770,[[15,272,96,1152,6144,1664],[148,769,72,2080,5120],[290,65,2056,4224,1536,1552],[82,36,136,4608,3072],[49,324,130,1032,2560],[520,1040,4128,2176,1296],[2064,1056,640,4352],[129,4112,544,1088,2304],[2049,1026,4104,528,192],[1025,4098,2052,24,160,576],[4097,514,1028,40,2112,384],[2050,516,4160,1280,1408],[4100,264]],0x974a5683012974a5683012974a5683012974a5683012974a5683012874a56930129a8765432109a8765432109a8765432109a8765432109a8765432109a876543210974a5683012795a48630129a8765432107a6984532108a976543210⟩))
private def part23 : BTree Row := (.node (.leaf ⟨[784,193,49,15],785,785,[[15,784,96,2176,5120],[193,18,520,288,6144,1312],[49,2052,4160,1152,1408,1664],[258,2056,4112,160,1088,1600],[34,20,136,576,4352,3072],[516,1032,80,4128,384],[130,1028,72,2304,4608],[513,1026,68,2080,4224],[257,132,4104,1040,544,2112],[4097,2050,40,640,1280,1344],[2049,66,4100,264,144,1536,1568],[1025,514,36,2064,320],[4098,260,24,1056,2560]],0x98a7654132098a7654312098a76543210768a95432109a8765413209a8765431209a876543210786a95432108a9674532108a9675432106a9458713206a9458731206a9458732108a9764532108a9765432106a9548713206a9548731206a9548732106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210⟩) (.leaf ⟨[548,328,290,148,82,49,15],549,549,[[148,328,2049,514,5120],[15,4128,640,3072,704,896],[548,4104,2112,1280,1296,1408],[96,1536,6144,1537,1538,1544,1552,1664,1792],[257,130,24,1088,2560,1120],[260,2064,1152,4608,1153,1154,1160,1184,1216],[49,4098,1028,136,648,1092,1284],[82,4097,1056,2176,768],[290,65,2052,520,1040,4224],[1025,2056,528,192,4352],[1026,68,4112,2080,384],[129,2050,4100,40,272,576,1600],[513,1032,160,4160,2304]],0x794a56803127a594860312786a94523107a986542310a7698453210a6598473102a8967543120a8967543120a5798463021⟩))
private def part24 : BTree Row := (.node (.leaf ⟨[336,194,49,15],337,673,[[15,96,640,6144,896,1664],[2049,4112,1280,1284,1288,1312,1408,1792],[4097,144,2080,1088,768,772,776],[129,4098,2304,1536,1540,1544,1552,1568,1600],[18,2052,264,1056,4608,1120,1184],[513,2050,4100,72,288,1152,1168],[258,36,1032,528,4160,2176],[1025,68,24,160,4352,2560],[194,20,4104,544,3072,800],[49,1026,260,520,2112,4224],[336,514,1028,136,4128],[257,34,132,2056,1040,576],[65,516,40,2064,384,5120]],0x76a5498320176a985432107a6549832017a6985432106a9458713026a9458731025a9468732106a9548713026a9548731025a9648732106a9874513206a9874531205a9874632016a9875413206a9875431205a987643201a7654983201a769854321000000000059a9854763201a6945871302a6945873102a594687321000000000058a6954871302a6954873102a5964873210a6987451320a6987453120a5987463201a6987541320a6987543120a598764320100000000057a9645871302a9645873102a9546873210⟩) (.leaf ⟨[580,328,290,148,82,49,15],581,581,[[15,2064,640,5120,672,896],[148,290,65,4608,3072],[4097,24,2560,1120,1184,1216],[580,4104,2080,1280,1296,1408],[4128,1152,2304,1153,1154,1160,1664],[2112,4224,1536,1537,1538,1544,1552,1568,1792],[328,513,130,4112,1056],[49,1028,192,768,6144],[257,4098,2052,520,160,1088],[82,2049,4100,1032,544,384],[514,260,40,1040,4160,2176],[1025,2050,136,528,96,4352],[129,1026,36,2056,272]],0x975a4860213794a5680312785a49603127a6984523109a8765432107a986542310a7594860213a6495780231a6784952103a8965743102a8965743102⟩))
private def part25 : BTree Row := (.node (.leaf ⟨[772,194,49,15],773,773,[[15,272,96,2560,5120],[49,194,772,4104,3072],[65,514,36,264,1152,6144],[513,68,136,4112,1056,2304],[4098,72,2064,160,1536],[24,2080,4160,640,1280],[520,1040,4128,320,2176],[257,1032,528,2112,4224],[34,20,2056,1088,384,4608],[1025,2050,4100,40,144,576],[4097,258,1028,544],[2049,1026,132,80,288],[129,18,2052,4352]],0x86745a9310286754a93102867a9453120867a9543120645a987103254687a93102546a987312087645a9310287654a93102876a9453120876a9543120654a987103256487a93102564a98731208a9674532108a9675432106a94587130258746a930125a9468732108a9764532108a9765432106a95487130258764a930125a9648732106a987451320587a94630215a9874632016a987541320587a96430215a987643201⟩) (.leaf ⟨[548,392,290,148,82,49,15],549,549,[[82,392,548,2049,5120],[15,4128,576,3072,704,832],[1536,6144,1537,1538,1544,1552,1600,1664,1792],[4112,1088,2560,1089,1092,1096,1120,1216,1344],[4100,520,272,1152,584,1153,1154,1184],[2056,192,1280,4608,1281,1284,1296],[148,290,513,1032,2112],[4097,1026,2052,40,320,640],[65,4098,24,1056,2176,768],[49,514,72,4224,2304],[257,2050,1028,528,160,4160],[1025,130,260,4104,2064,96],[129,68,1040,2080,4352]],0x8679a4531208a976543210a6789453120a6589473102a6789453120a6789453120a8975643201⟩))
private def part26 : BTree Row := (.node (.leaf ⟨[784,194,49,15],785,785,[[15,784,96,2176,5120],[194,257,20,1056,6144,1568],[49,514,2052,4160,1152,1408],[4097,18,2056,160,1088,1344,1600],[2049,1026,132,40,576,4352],[1032,80,4128,384,2560],[34,1028,72,144,2304,4608],[520,1040,2080,320,4224],[1025,4100,264,544,2112],[68,4104,2064,288,640,1664],[65,2050,516,136,4112,1280,1312],[129,4098,260,24,1536],[513,258,36,3072]],0x768a9541320768a954312054a76983201768a9543210786a9541320786a95431205a476983201786a95432108a9674532108a9675432106a9458713026a9458731025a9468732108a9764532108a9765432106a9548713026a9548731025a9648732106a9874513206a9874531205a9874632016a9875413206a9875431205a987643201⟩) (.leaf ⟨[552,392,290,148,82,49,15],553,553,[[15,2064,576,5120,704,832],[82,552,257,1028,4224],[129,2050,72,4128,1280,1284,1296,1792],[2304,1536,1537,1538,1540,1552,1600,1664],[148,514,1088,6144,1089,1096,1120,1344],[68,2056,1152,4352,580,1153,1154,1184],[290,4112,2560,1092,1216],[49,1026,260,4104,2112,640],[392,513,2052,1056,4160],[1025,4100,24,2080,192,768],[2049,4098,1032,528,160,320],[65,130,36,272,4608,3072],[4097,516,1040,96,2176]],0x9658a4713026879a4531208a976543210a6589471302a6479582103a6589471302a6589471302a6749852031a5798460321⟩))
private def part27 : BTree Row := (.node (.leaf ⟨[352,208,49,15],353,353,[[15,1536,6144,1552,1568,1600,1664,1792],[129,34,2052,4104,1040,576,1296],[49,4098,132,520,1088,2304],[2050,36,136,528,4160,1280],[1025,4100,72,272,544,2176],[513,1026,68,2064,160,4352],[65,18,264,640,3072,672],[130,260,40,2560,5120],[4097,66,1032,2080,768,784],[20,4128,2112,384,896,1408],[258,516,2056,4112,1152,1184],[208,257,1056,4608],[352,2049,514,1028,24,4224]],0x76a9854132076a9854312076a9854321076a985432107a6984513207a6984531207a6984532107a6984532107a9685413207a9685431207a9685432107a9685432107a9865413207a9865431207a9865432107a9865432106a8974513206a8974531206a8974532106a9875413206a9875431206a987543210a7698451320a7698453120a7698453210a7698453210a7968541320a7968543120a7968543210a7968543210a7986541320a7986543120a7986543210a7986543210a6897451320a6897453120a6897453210a6987541320a6987543120a6987543210a9768541320a9768543120a9768543210a9768543210⟩) (.leaf ⟨[577,392,290,148,82,49,15],578,578,[[392,577,36,2064,5120],[15,4112,320,640,3072,672],[4097,2112,1536,1540,1544,1552,1568,1664,1792],[2056,528,4128,1280,1281,1284,1344],[1152,768,6144,772,784,1154,1184,1216],[1026,2052,40,192,4352,1538],[290,129,1028,24,4160,2560],[49,130,1088,2304,4608,1092,1096],[68,4104,1040,544,2176,1296],[82,2049,260,520,1056,4224],[257,4098,516,1032,160],[2050,4100,272,96,1120],[148,1025,514,72,2080]],0x6a7498520319a8765432109a8765432108a976543210a8956743012⟩))
private def part28 : BTree Row := (.node (.leaf ⟨[784,208,49,15],785,785,[[15,208,288,2560,5120],[257,18,516,40,4160,3072],[49,4100,2112,1152,1408,1664],[2049,130,36,24,1088,1344,1600],[20,1056,576,4224,2304],[2050,1028,96,640,4352],[66,1032,2080,384,4608],[513,1026,136,320,6144],[1025,264,4112,544,2176],[4097,514,132,72,2064,1280],[129,258,68,2056,4128,1536],[65,4098,260,520,1040,160],[784,34,2052,4104]],0x867a9543210768a9541320768a9543120768a9543210768a9543210876a9543210786a9541320786a9543120786a9543210786a95432108a9675432107a9685413207a9685431207a9685432107a9685432108a9765432107a9865413207a9865431207a9865432107a9865432106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210⟩) (.leaf ⟨[580,392,290,148,82,49,15],581,581,[[49,392,580,2050,5120],[148,290,65,4608,3072],[15,4112,1088,2560,1120,1216,1344],[2112,1536,1537,1538,1544,1552,1568,1664,1792],[2056,160,4160,1280,672,1281,1284,1296],[72,1152,768,6144,769,784,1154,1184],[129,4098,1032,544,2304,1096],[36,520,1040,320,4224],[513,24,96,2176,4352],[1025,514,2052,272,4128,192],[257,130,1028,4104,528,2080],[4097,1026,260,40,2064],[82,2049,4100,1056,640]],0x6a7498520319a8765432109a8765432109a8765432108a976543210a8956743012a8965743102⟩))
private def part29 : BTree Row := (.node (.leaf ⟨[800,208,49,15],801,801,[[15,208,800,5120],[49,2050,4104,1152,1408,1664],[257,34,4100,24,1088,2176,1600],[2049,18,36,136,576,4352],[1025,40,320,4224,2560],[66,132,1040,2304,4608],[1028,520,4112,2112,384],[258,68,1032,640,6144],[65,1026,516,264,2064,160],[4097,130,260,528,96,3072],[129,514,20,2056,1056,4160],[2052,72,272,4128,1536],[513,4098,2080,1280,1344]],0x768a9543210768a9451320768a9453120768a9453210768a9453210786a9543210786a9451320786a9453120786a9453210786a94532107a9684532107a9685413207a9685431207a9685432107a9685432107a9864532107a9865413207a9865431207a9865432107a986543210687a9451320687a9453120687a94532106a9875413206a9875431206a987543210⟩) (.leaf ⟨[584,392,290,148,82,49,15],585,585,[[65,1026,544,2304,672],[392,4097,68,1040,2560],[15,768,6144,784,1120,1184,1216],[40,528,2112,1152,4352,1154],[82,1028,2080,4224,1284,1540],[1025,36,24,4160,2176,1281,1537],[513,2052,4104,160,1280,1296,1344],[4100,1536,1538,1552,1568,1664,1792],[148,290,584,2049,5120],[49,130,320,4608,3072],[2050,260,1032,4112,96,640],[257,4098,516,2064,1056,192],[129,514,2056,272,4128,1088]],0x6a7498520319a8765432109a8765432109a8765432109a8765432108a976543210a6459780123a6479582301a6748952013a6749852031⟩))
private def part30 : BTree Row := (.node (.leaf ⟨[832,208,49,15],833,833,[[49,832,2056,5120],[2049,544,1088,4352],[513,66,20,1152,6144,1408],[18,68,264,1056,4224,2560],[15,1040,160,2304,4608],[514,1028,136,2064,288,4160],[65,130,516,4112,2080,1280],[2050,24,4128,384,1536],[4097,258,132,1032,528,2112],[34,4100,72,272,640,1664],[129,1026,2052,520,96],[1025,4098,260,40,2176],[208,257,36,4104,3072]],0x98a7654321098a7654321076a9854132076a9854312076a9854321076a985432109a8765432109a8765432107a6985413207a6985431207a6985432107a6985432108a9675432107a9685413207a9685431207a9685432107a9685432108a9765432105a9847603215a9847630215a9847632015a9847632106a9874513206a9874531206a9874532106a9875413206a9875431206a987543210⟩) (.leaf ⟨[608,392,290,148,82,49,15],609,609,[[15,608,2304,5120],[392,1025,2050,68,4128,1537],[65,1536,6144,1538,1540,1544,1664],[49,130,4100,1088,2560,1344],[513,2052,24,1152,4352,1154,1184,1216],[129,4098,36,2112,784,1296,1552,1792],[514,40,2064,4160,1280,642,1281,1284],[4097,1028,2056,528,160,320],[82,1032,4224,768,769,772],[520,272,1056,2176],[257,516,4104,1040,2080,192],[148,290,72,4608,3072],[2049,1026,260,4112,640]],0x6a7498520319a8765432109a8765432109a8765432109a8765432109a8765432108a976543210a6749852031⟩))
private def part31 : BTree Row := (.node (.leaf ⟨[672,400,112,15],673,673,[[15,112,1280,6144,1792],[400,2049,4100,72,1536],[672,18,2052,4104,1088,1344],[20,136,1056,4160,2560,1312],[33,258,24,1152,4608,1216],[129,36,1040,2112,4352,1552],[17,130,4128,768,3072,832],[4097,34,264,576,2176,1600],[514,1028,40,2064,320,4224],[257,66,516,1032,4112,2080],[513,2050,260,192,5120],[1025,4098,68,520,2304],[65,1026,132,2056,528,288]],0x54a7968032154a7968302154a7968320154a796832105a4798603215a4798630215a4798632015a4798632105974a8603215974a8630215974a8632015974a8632105a9847603215a9847630215a9847632015a98476321059a8746032159a8746302159a8746320159a874632105a9876403215a9876430215a9876432015a987643210a5469870321a5469873021a5469873201a5469873210⟩) (.leaf ⟨[548,448,290,148,82,49,15],549,549,[[15,448,2560,5120],[82,548,257,136,6144,1160],[513,40,1040,2112,4224,1296],[4097,514,2056,272,1056,1120,1184],[49,4100,72,1152,2304,1154,1664],[290,4112,1088,2176,1089,1092,1096,1600],[520,160,4160,1280,1281,1284],[2052,96,1536,1537,1538,1544,1552,1792],[2049,130,1028,528,4352],[65,2050,1032,4128,640,1288],[129,1026,260,4104,2064,576],[1025,4098,68,24,2080,768,1153],[148,264,4608,3072]],0x876a94532108a976543210a7698453210a6598472103a6598473102a8967543120a8967543120a8967543120a8967543120a8975643201⟩))
private def part32 : BTree Row := (.node (.leaf ⟨[148,100,82,49,15],149,1049,[[2049,4104,1056,576,384,1058],[100,513,130,264,2064,5120],[4097,514,2052,1032,192,1064,1288],[49,1026,260,72,2176,4608],[4098,272,2080,1088,640,1089,1096],[82,257,1028,40,4224,2560],[516,4112,1152,2304,1153,1154,1160,1184,1216],[129,2050,4100,24,544,320,1568],[148,1025,34,520,2112,4352],[15,1040,160,4160,768],[288,1536,6144,1537,1538,1540,1544,1552,1600,1664],[2056,1280,1281,1282,1284,1296,1312,1344,1408,1792],[65,258,136,528,4128,3072]],0x8a97654321000000000067a987564320100000000066000000000650000000006400000000063a987564320100000000062a8975643201a8976543210a8976543210a8975643201a8976543210a8975643201a8975643201a8976543210a8976543210a8976543210a98756432010000000006100000000060a98756432010000000005fa9875643201a98756432010000000005e0000000005d0000000005ca9875643201a98756432010000000005b0000000005a⟩) (.leaf ⟨[552,448,290,148,82,49,15],553,553,[[15,448,2560,5120],[148,552,65,4352,3072],[257,2050,36,72,1040,640],[2049,4100,24,1056,768,1120,1184],[2064,1152,4608,1153,1154,1160],[290,4112,1088,2176,1089,1092,1096,1600],[514,160,1280,6144,1281,1284,1288,1296],[272,2112,4224,1536,1537,1538,1540],[49,4098,1028,136,576,2304],[4097,68,2056,1552,1664,1792],[129,1026,260,4104,528,96],[1025,130,516,264,2080,4160],[82,513,2052,1032,4128]],0x786a94532108a976543210a7698452310a6598471203a6598471302a8956743012a8957643021a7698452310a5798460321⟩))
private def part33 : BTree Row := (.node (.leaf ⟨[152,100,82,49,15],153,801,[[15,2064,4128,768,832,896,1792],[100,152,513,1026,2304],[49,2050,4100,1032,320,640],[4097,514,260,72,1040,160],[82,129,516,40,4352,3072],[1025,132,264,4112,2080,576],[130,1028,2056,528,288,4160],[65,34,520,272,2176,5120],[2049,258,20,1056,192,4608,1064],[384,1536,6144,1537,1538,1540,1544,1552,1568,1600],[4224,1280,2560,1281,1282,1284,1288,1296,1312,1344],[4104,2112,1152,1153,1154,1156,1184,1408,1664],[257,4098,2052,544,1088,1096,1216]],0x7a9846531027a9864531207a986543210000000000700000000006f0000000006e0000000006da98756432010000000006ca8975643201a8976543210a8976543210a8975643201a8976543210a8975643201a7984653102a8976543210a7986453120a7986543210a98756432010000000006b0000000006aa987564320100000000069a9875643201a978465310200000000068a9786453120a9786543210a9874653102a9876453120⟩) (.leaf ⟨[577,448,290,148,82,49,15],578,578,[[448,36,24,2560,5120],[148,290,577,4104,3072],[1536,6144,1538,1540,1544,1552,1568,1664,1792],[4098,160,2112,1280,672,1281,1284,1288,1296],[4097,1088,2176,768,784,1092,1096,1120],[516,40,2064,4160,1152,772,1153,1154],[82,2052,520,1056,776,1184],[15,528,96,4224,2304],[49,514,68,1032,4352,1160],[129,2050,1028,264,4112,544],[2049,1026,260,136,4608],[1025,130,2056,272,4128],[257,4100,72,1040,2080,640]],0x9a8765432109a8765432108a976543210a8975643201a8956743012⟩))
private def part34 : BTree Row := (.node (.leaf ⟨[385,100,82,49,15],386,773,[[100,385,1026,520,4112],[15,2176,768,5120,784,800,832],[4097,192,1280,2560,1282,1284,1288,1296,1312],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[2064,544,1152,4352,1154,1156,1160,1216],[82,513,1028,136,4128,2304],[49,4100,2056,1088,640,1344],[65,34,20,264,4224,3072,776],[258,4104,144,2080,576,1168],[4098,132,1032,528,288,2112],[1025,2050,516,72,272,160],[130,2052,40,1040,320,4608],[2049,514,260,24,1056,4160,1184]],0x7a9846531027a9846531027a9864531207a9864531207a9865432107a986543210a9786453120a978654321000000000074a98764531200000000007300000000072a987645312000000000071a7984653102a7984653102a7986453120a7986453120a7986543210a7986543210⟩) (.leaf ⟨[580,448,290,148,82,49,15],581,581,[[15,448,2560,5120],[82,640,1280,6144,672,1281,1284,1288],[290,580,4097,136,3072],[130,4100,24,1056,2304,1120,1568],[4128,2112,1536,1537,1538,1544,1552,1664,1792],[49,2050,260,1032,4608,1096,1160],[2080,4160,1152,768,776,784,1153,1154],[513,2052,40,1040,4224,1296],[65,1028,520,4112,2176],[148,1025,4098,264,544],[129,36,2056,528,1088,4352],[257,1026,4104,2064,96,769],[2049,514,72,272,160,1184]],0x9a8765432109a8765432109a8765432108a976543210a8965743102a8965743102a8965743102⟩))
private def part35 : BTree Row := (.node (.leaf ⟨[392,100,82,49,15],393,673,[[2049,4098,1536,1544,1552,1568,1600,1664,1792],[513,258,20,40,1088,4224],[15,576,1280,6144,704,1296,1312],[34,132,2064,320,4608,1344],[257,516,2056,1152,1168,1184,1216],[100,129,4104,528,3072,784],[82,4097,1028,288,2176,800],[65,272,2080,640,5120],[1025,4100,72,144,544,2304],[130,260,520,1040,4128,2112],[49,392,1026,4160,2560],[2050,1032,4112,160,768,832],[514,2052,24,1056,192,4352]],0x87a9546302187a9564320187a965432108a7954630218a7956432018a7965432108a9754630218a9756432018a9765432107a9846531027a9846531027a9864531207a9864531207a9865432107a986543210a8795463021a8795643201a8796543210a987645312000000000075a8975463021a8975643201a8976543210a7984653102a7984653102a7986453120a7986453120a7986543210a7986543210⟩) (.leaf ⟨[584,448,290,148,82,49,15],585,585,[[15,448,2560,5120],[148,290,584,4097,3072],[130,2052,24,1056,4352,1120,1568],[640,1280,6144,672,1281,1284,1288,1296],[4104,2080,1536,1537,1538,1540,1552,1664,1792],[49,2112,1152,768,772,1154,1160],[1025,4098,36,2056,528,784,1153],[513,272,4128,1088,2176],[129,68,40,1040,2304,4608],[82,2049,1028,264,544,4224],[65,2050,516,1032,4112,160],[257,1026,4100,136,96,769],[514,260,2064,4160,1184]],0x9a8765432109a8765432109a8765432109a8765432108a976543210a8956743012a8957643021⟩))
private def part36 : BTree Row := (.node (.leaf ⟨[400,100,82,49,15],401,401,[[100,400,1026,4608],[15,1536,6144,1552,1568,1600,1664,1792],[258,2052,40,4112,1088,640],[136,4128,576,3072,832],[82,129,4104,288,2560,1312],[513,2050,24,1152,4352,1184,1216],[65,34,1028,520,4224,2304],[257,4098,20,1032,2080,192,704],[514,4100,2056,1040,160,320],[1025,132,2064,4160,768,800],[49,516,2176,1280,1344],[4097,130,264,528,1056,2112],[2049,260,72,544,5120,672]],0x87a9654321087a9546302187a9564320187a965432108a7965432108a7954630218a7956432018a7965432108a9765432108a9754630218a9756432018a9765432107a9846531027a9846531027a9864531207a9864531207a9865432107a986543210a8796543210a8795463021a8795643201a8796543210a8976543210a8975463021a8975643201a8976543210a7984653102a7984653102a7986453120a7986453120a7986543210a7986543210⟩) (.leaf ⟨[608,448,290,148,82,49,15],609,609,[[15,448,1536,6144,1552],[148,1025,4104,2560,1281],[24,4128,2112,1537,1538,1540,1664,1792],[290,2049,4112,1088,640,648],[49,514,260,2056,5120,642],[160,4160,768,3072,769,772,776,784],[68,1152,2304,4608,1153,1154,1160,1184],[608,2052,136,1040,4352],[82,4097,36,1032,2176,1288,1544],[513,4098,40,1280,1284,1296],[65,2050,1028,264,528,4224],[257,130,516,72,2064,1056],[129,1026,4100,520,272,2080]],0x9a8765432109a8765432109a8765432109a8765432109a8765432108a976543210a8957643021⟩))
private def part37 : BTree Row := (.node (.leaf ⟨[896,100,82,49,15],897,897,[[15,896,4112,3072],[82,132,264,1536,6144],[49,136,320,2560,5120],[100,2056,528,4224,1280],[65,20,40,1152,2304,4608],[34,1032,576,2176,4352],[513,258,4104,1040,2080,192],[130,260,520,2064,1056,4160],[129,1026,516,272,4128,2112],[2049,4098,144,288,1088],[1025,2050,4100,72,544],[4097,514,2052,24],[257,1028,160]],0x87a9465310287a9645312087a9654321087a9654321087a9546302187a9564320187a965432108a7946531028a7964531208a7965432108a7965432108a7954630218a7956432018a7965432108a9746531028a9764531208a9765432108a9765432108a9754630218a9756432018a9765432107a9846531027a9846531027a9864531207a9864531207a9865432107a986543210⟩) (.leaf ⟨[641,448,290,148,82,49,15],642,642,[[15,448,2080,5120],[290,641,4100,24,3072],[2049,4224,1536,1538,1540,1544,1552,1568,1600,1792],[130,2112,1280,4608,1281,1284,1288,1296],[4097,96,1152,768,772,784,1154,1160],[148,2050,520,4128,1088,776],[68,4104,1040,544,2304],[49,1028,2056,576,4352],[82,257,516,1032,2176],[2052,264,528,1056,4160,1184],[1025,514,40,272,6144],[1026,260,72,4112,160,2560],[65,4098,36,136,2064]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a976543210⟩))
private def part38 : BTree Row := (.node (.leaf ⟨[224,148,82,49,15],225,801,[[2056,528,288,4160,1152,1153,1154],[224,257,4098,2052,520,1544],[82,4097,516,40,384,3072],[49,258,68,136,2560,5120],[148,1025,34,264,2112,4608],[4104,2304,1536,1537,1538,1540,1552,1568,1600,1664],[1280,6144,1281,1282,1284,1288,1296,1312,1344,1408,1792],[129,260,4112,1056,576,1058,1064],[65,1026,4100,24,2080,640,896],[15,1040,4128,2176,768,832],[130,2064,544,1088,4352,1089,1092,1096],[2049,514,1028,72,272,4224,1060],[513,2050,36,1032,320,1048,1160]],0x7c0000000007b0000000007aa9857643021a987564320100000000079a8957643021a8956743012a8957643021a8975643201a8965743102a8975643201a8976543210a8967543120a8976543210a8976543210a9857643021a9856743012a9857643021a9875643201a9865743102a987564320100000000078a98675431200000000007700000000076⟩) (.leaf ⟨[400,352,193,162,82,49,15],401,401,[[15,352,528,1152],[49,4098,68,2176,776,1288,1544,1792],[82,4097,516,1032,2080,772],[400,36,72,4608,3072],[4104,2304,1536,1537,1538,1540,1552,1568,1600,1664],[258,4100,40,1040,2112,640],[193,514,20,264,1056,6144],[2049,1028,24,4160,768,770],[4224,1280,2560,1281,1282,1284],[520,2064,1088,4352],[1025,2050,260,136,4112,544],[162,513,2052,5120,769],[257,1026,132,2056,4128,576]],0x7a9456823107a9456832107a9548623107a9548632107a9684523107a9684532107a9865423107a986543210a7945682310a7945683210a7954862310a7954863210a7968452310a7968453210a7986542310a7986543210⟩))
private def part39 : BTree Row := (.node (.leaf ⟨[280,148,82,49,15],281,1061,[[15,288,192,2560,5120],[280,4097,130,516,96,3072],[2049,514,4104,1040,160,320],[148,65,2050,1056,4608,1064,1312],[2056,528,4128,1280,1281,1282,1284,1344,1408],[4100,2064,1152,768,1153,1154,1160,1184,1216],[1088,384,6144,1089,1092,1096,1120,1600],[49,4098,1028,72,640,2304],[513,34,68,1032,2176,4352],[1025,258,36,520,2112,4224],[129,1026,260,40,4112,576],[2080,4160,1536,1537,1538,1540,1544,1552,1664,1792],[82,257,2052,136,544,1568]],0x9a8675431209a876543210a9658741032a9685741302a9687541320a9568740132a9586740312a9587640321a9865743102a9867543120a9658741032a9856743012a98576430210000000007ea9685741302a9865743102a9875643201a9687541320a98675431200000000007da9765842103a9768542130a9657841023a9658741032a9786542310a9675841203a9685741302a9678541230a9687541320⟩) (.leaf ⟨[644,608,321,162,82,49,15],645,645,[[15,608,144,2304,5120],[321,644,4098,24,3072],[36,1152,768,6144,776,1168,1216],[68,2176,4352,1536,1537,1538,1544,1552],[4097,2112,1280,1282,1284,1288,1296,1312,1408,1792],[162,2049,4100,1032,272,784],[82,2056,1056,384,4608],[49,1028,264,4224,2560],[2050,136,528,288,1088],[129,260,520,1040,2080,4160],[1025,258,4104,2064,192],[513,1026,2052,40,4112],[514,20,72,4128]],0x76a4958210367a495832017a6948523017a69485320179a6845231079a684532107a9865423107a986543210a8694753201⟩))
private def part40 : BTree Row := (.node (.leaf ⟨[290,148,82,49,15],291,897,[[148,257,1026,40,2112,4608],[290,129,516,2056,1040,4160],[1025,2052,24,4128,192,768],[82,2049,260,1032,4224,1064,1544],[4100,272,544,1152,1153,1154,1160,1216],[15,4112,96,640,2304,1664],[130,1088,2560,1089,1092,1096,1120,1344],[4098,2080,576,1280,1281,1284,1288,1296,1408],[4097,520,2064,1056,320,1060,1184],[136,1536,6144,1537,1538,1540,1552,1568,1600,1792],[49,514,68,264,2176,5120],[513,2050,1028,72,160,4352],[65,36,4104,528,384,3072]],0x8a976543210000000000930000000009200000000091000000000900000000008f0000000008e0000000008d0000000008c0000000008b0000000008aa8957643021000000000890000000008800000000087000000000860000000008500000000084a89765432100000000008300000000082a985764302100000000081000000000800000000007f⟩) (.leaf ⟨[656,608,321,162,82,49,15],657,657,[[15,656,2304,5120],[162,321,20,4608,3072],[4098,40,1152,2560,1153,1156,1216,1408],[24,2112,4224,1536,1537,1538,1540,1792],[513,4160,2176,1280,1282,1284,1288,1296,1312],[82,4097,2052,136,1056,768],[49,2050,4100,520,1088,384],[608,132,2056,1040,4352],[514,1028,264,192,6144],[129,260,1032,2064,4128],[1025,516,4104,288],[2049,1026,36,72,272],[258,68,4112,2080,1160,1544]],0x7a6948523017a69485320179a6845231079a684532107a9865423107a986543210a9785642301a9785643201a8694753201⟩))
private def part41 : BTree Row := (.node (.leaf ⟨[296,148,82,49,15],297,705,[[2112,4352,1536,1537,1538,1540,1544,1552,1568,1664],[15,4112,160,576,3072,832],[2080,1280,4608,1281,1282,1284,1296,1344,1408],[296,65,4098,1028,528,2176],[513,2050,4100,272,1152,1160,1184,1216],[136,96,768,6144,769,770,772,784,1792],[257,514,2052,4104,1056,192],[129,258,516,72,1040,4128],[82,1025,260,2056,544,4224],[2049,1026,36,24,4160,640,896],[148,34,1032,320,2560],[49,130,68,520,2304,5120],[4097,2064,1088,384,1096,1120,1600]],0x8a9567430128a9576430218a9657431028a9756432018a9675431208a9765432106a98754132000000000097a9867543120a9867543120a8956743012a89576430210000000009600000000095a8965743102a8975643201a8967543120a8976543210a698754132000000000094a9856743012a9857643021a9865743102a9875643201⟩) (.leaf ⟨[648,608,324,164,82,49,15],649,649,[[15,4128,1152,2560,1168,1216,1408],[49,324,648,2050,5120],[164,65,1536,6144,1538,1552,1792],[608,144,4352,3072],[82,2176,1280,4608,1281,1288,1312],[2049,72,272,4224,784,1296],[129,34,516,4112,1088,2304],[4097,1026,40,2064,192,768],[513,4104,1040,2080,384],[258,4100,1032,528,2112],[257,130,2052,24,1056],[514,1028,264,4160],[1025,4098,20,2056,288,1537]],0x75a496801327a59486301276a4958102367a495820317a6948521036a79485320168a5947103269a784532107a9865423106a987543120a7594863012a8694753102⟩))
private def part42 : BTree Row := (.node (.leaf ⟨[352,148,82,49,15],353,353,[[15,4112,2112,896,1408,1664,1792],[49,1026,2052,520,4160,384],[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[160,1088,768,6144,769,770,772,776,784],[4097,640,1280,672,704,1282,1284,1288,1296],[148,65,34,264,4608,3072],[82,516,2056,1056,4352,1184],[258,68,136,1040,4128,2560],[129,2050,36,1032,272,576],[513,4098,260,40,2064,1152,1216],[257,514,24,2080,192,5120],[352,2049,130,1028,4104,528],[1025,4100,72,544,2176,1281]],0x8a9576430218a9567430128a9576430218a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210a8957643021a8956743012a8957643021a8975643201a8965743102a8975643201a8976543210a8967543120a8976543210a8976543210a9857643021a9856743012a9857643021⟩) (.leaf ⟨[280,193,162,148,100,82,49,15],281,281,[[49,2056,4224,1536,1540,1600,1792],[260,4160,1537,1538,1544,1552,1568,1664],[4104,1280,2560,1281,1282,1284,1312,1344,1408],[1032,768,6144,769,770,772,800,832,1160],[513,1026,72,4112,2080,384],[148,2049,514,288,1088,1096],[100,280,2050,1152,4608],[15,1040,4128,2112,640,896],[4097,258,1028,40,528,2176],[193,516,2064,1056,4352,1064],[1025,4098,2052,520,320,552,648],[162,576,2304,5120,584],[82,257,4100,136,544,3072]],0x0⟩))
private def part43 : BTree Row := (.node (.leaf ⟨[769,148,82,49,15],770,770,[[82,769,4104,160,3072],[15,288,192,2560,5120],[4097,2304,1536,1538,1540,1544,1552,1568,1600,1664],[2049,1280,4608,1282,1284,1288,1296,1312,1344,1408],[148,2056,1056,576,4352],[49,520,320,1152,6144],[4098,2052,24,544,1088,384],[2050,4100,1032,272,96,640],[1025,514,36,264,2112,4224],[65,1026,260,136,528,4128],[258,516,40,1040,4160,2176],[130,1028,72,4112,2080],[129,34,68,2064]],0x8a9657431028a9675431208a9576430218a9567430128a9576430218a9765432108a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210⟩) (.leaf ⟨[280,200,162,148,100,82,49,15],281,281,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[260,40,576,2176,5120,577],[129,258,520,4128,2112,1153],[82,2049,1028,4104,288,640],[100,513,4098,2056,1040,641,769],[2052,528,1056,4160,384,385,1064],[257,2050,4100,544,1152,321,552],[148,1025,514,2080,4352,1089],[15,320,4224,3072,832],[4112,1280,2560,1281,1282,1284,1312,1344,1408],[65,1032,2064,768,770,772,800,896],[162,280,4097,516,1088],[49,200,1026,2304,4608]],0x0⟩))
private def part44 : BTree Row := (.node (.leaf ⟨[776,148,82,49,15],777,777,[[82,776,4100,160,3072],[15,2304,1536,1552,1568,1600,1664],[34,4104,1280,2560,1296,1344,1408],[49,2056,320,640,5120],[148,4098,1032,544,2112],[1026,2064,288,192,4608],[129,24,1056,576,6144,1312],[1025,2050,516,272,96,4224],[513,258,2052,72,4128,1152],[4097,260,136,528,2080,1088],[257,514,1028,40,4160,2176],[2049,130,68,1040,4352],[65,36,4112,384]],0x98a5764302198a7564320198a765432109a8576430219a8756432019a8765432108a9657431028a9675431208a9576430218a9567430128a9576430218a9765432108a9756432018a9657431028a9756432018a9765432108a9675431208a9765432105a987640321⟩) (.leaf ⟨[321,280,162,148,100,82,49,15],322,322,[[15,4112,2112,1536,1568,1664,1792],[2080,384,1537,1538,1540,1544,1552,1600],[162,280,1028,4160,2560],[100,129,1040,2304,4608],[148,513,4098,2056,288,1088],[4104,2064,544,1152,1153,1216,1408],[2050,40,640,5120,641,704,896],[72,4224,768,3072,770,772,800],[4097,576,2176,1280,584,1282,1284,1312],[82,1025,260,520,6144,552,648],[2049,258,4100,528,1056,192,1064],[49,514,2052,1032,4352,1096,1160],[321,1026,516,136,4128]],0x0⟩))
private def part45 : BTree Row := (.node (.leaf ⟨[784,148,82,49,15],785,785,[[15,784,4128,192,3072],[82,516,2056,1056,4224,1312],[49,4098,260,2112,1152,1664],[148,4097,514,2080,1088,1344],[257,24,160,2560,5120],[130,1032,96,2304,4608],[1026,72,544,2176,4352],[1025,2052,288,4160,640],[1028,40,576,384,6144],[129,34,68,264,2064,1536],[65,2050,36,520,4112,1280,1408],[513,4100,136,1040,320],[2049,258,4104,1568,1600]],0x98a7654321098a5764302198a7564320198a765432109a8765432109a8576430219a8756432019a8765432108a9657431028a9675431208a9576430218a9567430128a9576430218a9765432108a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210⟩) (.leaf ⟨[448,280,162,148,100,82,49,15],449,449,[[15,448,2064,1056,1568],[4128,1536,1537,1538,1540,1544,1552,1600,1664,1792],[162,257,2560,5120],[2056,1280,4608,1281,1282,1284,1312],[65,136,4112,768,3072,770,772,800],[148,4097,1026,520,2304,552,584],[2050,4100,1032,576,577,1064,1160],[100,280,129,514,6144,1153],[4098,528,288,1088,2176,1089,1096],[49,1028,2112,640,4352,648],[82,2049,260,4104,544,1152],[1025,258,516,72,2080,4224],[513,2052,40,1040,4160,641,769]],0x0⟩))
private def part46 : BTree Row := (.node (.leaf ⟨[800,148,82,49,15],801,801,[[800,4100,192,3072],[148,4097,2056,1088,1344,1600],[82,2052,4128,1152,1408,1664],[49,136,320,2560,5120],[513,258,36,1032,2112,4224],[130,72,1056,2304,4608],[1026,24,576,2176,4352],[15,2080,4160,384,1536],[1025,4098,264,2064,96,640],[257,2050,1028,520,4112,160],[129,34,68,4104,528,1280],[65,514,260,1040,6144],[2049,516,40,272]],0x98a7654321098a7654321098a5764302198a7564320198a765432109a8765432109a8765432109a8576430219a8756432019a8765432108a9657431028a9675431208a9576430218a9567430128a9576430218a9765432108a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210⟩) (.leaf ⟨[552,280,162,148,100,82,49,15],553,553,[[15,2064,4160,1280,1312,1408,1792],[72,4128,2304,1536,1537,1538,1540,1552,1664],[552,4097,1040,320,2176],[4104,768,3072,769,770,772,832,896],[516,4112,288,1152,1153,1160,1216],[1025,2050,576,4224,1281],[162,2052,1088,4352,1089,1096,1600],[148,65,258,2056,1056,4608],[100,2049,514,384,5120],[129,528,6144,1282,1284,1344],[82,257,1028,136,2560],[49,4098,260,1032,2112,640],[280,513,1026,4100,2080,192]],0xa8967453210a8967453210a8976453120⟩))
private def part47 : BTree Row := (.node (.leaf ⟨[193,162,82,49,15],194,657,[[2049,514,36,72,1040,384],[193,1026,516,2056,272,4128],[257,4098,132,520,2064,1056,1120],[258,2052,4104,528,96,1152],[2112,768,5120,769,770,772,776,784,800,896],[15,144,2080,320,4608,1168],[82,4097,1028,136,544,2304],[49,4100,1032,576,2176,832],[1280,6144,1281,1282,1284,1288,1296,1312,1344,1408,1792],[162,1025,20,264,4160,2560],[2050,260,40,4112,1088,640],[4352,1536,1537,1538,1540,1544,1552,1568,1600,1664],[513,68,24,288,4224,3072]],0x7a9456823107a9456832107a9548623107a9548632107a9684523107a9684532107a9865423107a986543210a8967453210a7945682310a7945683210a8976543210a7954862310a7954863210a7968452310a7968453210a7986542310a7986543210a9867453210a9745682310a974568321000000000098a9754862310a9754863210a9768452310a9768453210a9786542310a9786543210⟩) (.leaf ⟨[577,280,162,148,100,82,49,15],578,578,[[162,280,577,4100,3072],[15,1536,6144,1552,1568,1664,1792],[2056,768,5120,770,772,800,896],[49,2052,1032,4160,384,1544],[2064,1280,4608,1281,1282,1284,1312,1344,1408],[1152,4352,2560,1153,1160,1216],[148,4098,544,1088,2304,1096],[4097,1026,2080,320,640,648],[100,257,2050,520,1040,4224],[1025,4104,528,288,192],[82,2049,1028,136,4128,1540],[129,514,260,40,4112,2112,1538],[258,516,72,1056,2176]],0x9a876543210⟩))
private def part48 : BTree Row := (.node (.leaf ⟨[196,162,82,49,15],197,770,[[82,1025,36,136,2304,4608],[15,4112,544,2112,1152,800],[1056,768,770,772,776,784,832,896],[162,257,1028,520,2064,4160],[513,258,4100,2056,144,1088,1120],[65,2050,516,4104,1040,288,1168],[514,20,72,2080,384,5120],[1280,6144,1281,1282,1284,1288,1296,1312,1344,1408,1792],[129,2052,1032,528,4128,320],[2176,4352,1536,1537,1538,1540,1544,1552,1568,1600],[2049,4098,260,24,96,640,1664],[196,4097,1026,40,272,2560],[49,264,576,4224,3072]],0x7a9456820137a9456830127a9548620137a9548630127a9684523107a9684532107a9865423107a9865432100000000009aa8967453210a7945682013a7945683012a8976543210a7954862013a7954863012a7968452310a7968453210a7986542310a7986543210a9867453210a9745682013a974568301200000000099a9754862013a9754863012a9768452310a9768453210a9786542310a9786543210⟩) (.leaf ⟨[584,280,162,148,100,82,49,15],585,585,[[162,65,516,1040,4352],[15,2064,4160,1536,1568,1664,1792],[2056,1280,4608,1281,1282,1284,1312,1344,1408],[2112,768,5120,769,770,772,800,896],[2080,4224,1537,1538,1540,1552],[49,258,4100,1152,2560,1160,1216],[100,280,1025,640,6144],[148,513,2050,4104,1056,320],[2049,4098,544,1088,384],[129,2052,1032,528,288],[584,257,1026,4128,2176],[82,4097,1028,136,2304],[514,260,40,4112,192,3072]],0x9a8675431209a8765432109a876543210a9867543120⟩))
private def part49 : BTree Row := (.node (.leaf ⟨[321,162,82,49,15],322,773,[[15,272,1056,4224,2560,1120],[129,2112,1280,4608,1282,1284,1288,1296,1312],[82,4097,132,264,544,3072],[2052,40,1040,576,4352,1168],[2056,1536,1537,1538,1540,1552,1568,1600,1664,1792],[49,4098,68,1032,640,2304],[2049,258,36,520,144,4160,1544],[528,4128,1152,1153,1156,1160,1216,1408],[162,513,260,72,2064,5120],[321,1026,516,136,4112,2080],[1028,192,768,6144,776,784,800],[1025,2050,20,4104,96,384,896],[514,4100,24,288,1088,2176]],0x7a6948523017a6948532017a9684523107a9684532107a9865423107a986543210a9785643201a9785643201000000000a1000000000a0a98765423100000000009f0000000009e0000000009da7694852301a7694853201a7968452310a7968453210a7986542310a79865432100000000009ca98765423100000000009b⟩) (.leaf ⟨[704,280,162,148,100,82,49,15],705,705,[[15,704,2304,5120],[162,280,65,4608,3072],[2112,4352,1536,1537,1538,1540,1544,1552,1568],[4104,1280,2560,1281,1282,1284,1312,1344,1408],[1032,768,6144,769,770,772,800],[49,2050,4100,520,320,1152],[100,1025,514,2056,4112,384],[82,257,516,1056,4224],[4097,260,544,1088,2176],[513,4098,2052,136,1040,288],[148,2049,1026,72,4128],[129,258,1028,528,2080,4160],[40,2064,1792]],0x9a8675431209a8675431209a8765432109a8765432109a876543210⟩))
private def part50 : BTree Row := (.node (.leaf ⟨[324,162,82,49,15],325,705,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[15,528,1056,4224,2304,1120],[4100,576,1280,1281,1282,1288,1296,1312,1408],[162,1025,20,72,4352,2560],[132,1032,2112,768,769,770,784,800],[324,2049,514,136,1040,4128],[513,258,4112,2080,1152,1156,1160,1216],[49,1028,2056,4160,640,896],[257,1026,4104,2064,544,192],[129,2050,40,272,1088,4608],[65,516,24,288,2176,5120],[4098,2052,264,144,96,776,1168],[82,4097,36,520,384,3072]],0x8a9674532107a6948521036a7948532017a9684523107a9684532107a9865423107a986543210000000000a8000000000a7000000000a6000000000a5a8967453210000000000a4a7694852103a6794853201a7968452310a7968453210a7986542310a7986543210000000000a3000000000a2a9867453210⟩) (.leaf ⟨[769,280,162,148,100,82,49,15],770,770,[[162,769,4160,3072],[15,320,2560,5120],[2056,1280,4608,1282,1284,1312,1344,1408],[2049,4352,1536,1538,1540,1544,1552,1568,1600,1664],[100,280,1025,640,6144],[82,1032,544,4224,2304],[148,514,4104,288,1088],[49,2050,260,576,1152],[4100,520,1040,2112,384],[258,516,2064,4128,192],[4097,72,528,1056,2176],[65,4098,1028,136,2080],[129,1026,2052,40,4112]],0x9a8765432109a8675431209a8675431209a8765432109a8765432109a876543210⟩))
private def part51 : BTree Row := (.node (.leaf ⟨[352,162,82,49,15],353,401,[[15,528,2080,1088,4224,784],[384,1536,6144,1537,1538,1540,1544,1552,1568,1600],[65,4098,20,2056,896,1408,1664,1792],[4128,192,1280,2560,1281,1282,1284,1288,1296],[1040,2112,768,769,770,772,776,1168],[352,513,1026,4100,24,2176],[49,514,68,136,2304,5120],[2050,260,4104,1056,640,656,704],[82,2049,132,1032,544,4352],[4097,516,40,272,1152,1216],[257,36,72,144,4608,3072],[129,258,1028,520,2064,4160],[162,1025,2052,264,4112,576]],0x8a9674523108a9674532108a9674532108a9765423108a9765432108a9765432107a9684523107a9684532107a9865423107a986543210a8967452310a8967453210a8967453210a8976542310a8976543210a8976543210a7968452310a7968453210a7986542310a7986543210000000000a9a9867452310a9867453210a9867453210⟩) (.leaf ⟨[392,321,162,148,100,82,49,15],393,393,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[392,2049,1026,516],[15,1040,4128,192,2560,1296],[82,2056,288,4224,800,1312],[513,40,4112,2112,1280,641,1282,1284],[129,24,1056,4160,768,770,772],[4098,1028,576,2304,584,704],[49,514,2052,1088,4352,1096,1216],[100,4097,1032,528,2176,784],[162,321,520,2064,5120],[1025,4100,272,2080,640],[148,258,4104,544,3072],[2050,260,72,1152,4608,1153]],0x8a9764531208a976543210a8976453120a8976543210⟩))
private def part52 : BTree Row := (.node (.leaf ⟨[448,162,82,49,15],449,449,[[15,2064,544,1152,4352],[2304,1536,1537,1538,1540,1544,1552,1568,1600,1664],[2050,4112,640,1280,1281,1284,1288,1312],[4160,2176,768,769,770,772,776,784,800,1792],[4097,260,1032,96,2560],[257,4098,516,72,144,1056],[65,132,2056,528,288,5120],[82,1025,4100,264,2080],[162,2052,4104,1040,576,1296],[129,36,520,272,1088,6144],[49,258,68,136,4608,3072],[513,1026,20,40,2112,4224,1282],[448,2049,514,1028,24,4128]],0x8a9674532108a9674523108a9674532108a9674532108a9765432108a9765423108a9765432108a9765432107a9684523107a9684532107a9865423107a986543210a8967453210a8967452310a8967453210a8967453210a8976543210a8976542310a8976543210a8976543210a7968452310a7968453210a7986542310a7986543210⟩) (.leaf ⟨[290,280,168,148,100,82,49,15],291,585,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[4098,2056,1056,768,769,772,832,896],[100,280,513,1026,2176],[4128,1152,2560,1153,1154,1216,1408],[257,130,4100,1040,544,2112],[148,2049,1088,4608,1096,1344],[72,4112,2080,640,1280,642,1281,1284],[82,4097,516,384,3072],[290,1025,2052,4104,576,704],[129,260,1032,4160,641],[168,65,514,2064,4352,1089],[15,528,192,2304,5120],[49,2050,1028,520,320,4224]],0x1550000000015400000000153a9758642031a9587640321⟩))
private def part53 : BTree Row := (.node (.leaf ⟨[769,162,82,49,15],770,770,[[82,769,132,4104,1056],[15,144,2080,320,5120],[162,20,2056,1088,1344,1600],[49,258,4100,2112,640,1664],[4097,192,2304,1536,1538,1540,1544,1552,1568],[65,2176,1280,4608,1282,1284,1288,1296,1312],[514,68,1032,2064,4352],[1025,2052,40,4112,576,384],[36,520,272,4224,3072],[129,2050,1028,264,544,4160],[4098,136,1040,288,2560],[2049,1026,260,72,528,4128],[516,24,96,1152,6144,1408]],0x8a9765432108a9674532108a9674523108a9674532108a9674532108a9765432108a9765423108a9765432108a9765432107a9684523107a9684532107a9865423107a986543210⟩) (.leaf ⟨[321,280,168,148,100,82,49,15],322,322,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[168,321,2050,516,1040],[82,1025,2052,520,4128,384],[513,4112,2112,1280,1282,1284,1312,1408],[4104,2064,1152,768,770,772,800,1153,1216],[2080,640,5120,641,642,704,896],[280,1026,4160,2560,1058,1154],[148,2049,34,1088,4352,546,1096],[49,130,4100,576,3072,386,584],[15,528,1056,4224,2304],[4097,514,1028,72,288,2176],[100,129,258,1032,4608],[4098,260,2056,544,192]],0x0⟩))
private def part54 : BTree Row := (.node (.leaf ⟨[770,162,82,49,15],771,771,[[49,770,4104,192,3072],[15,144,320,2560,5120],[4098,2304,1536,1540,1544,1552,1568,1600,1664],[2049,1280,4608,1284,1288,1296,1312,1344,1408],[82,1025,2052,40,640,4352],[4097,20,2056,288,576,1152],[162,4100,520,272,1088],[36,1032,4112,2112,384],[65,516,264,2064,1056,4224],[257,1028,136,528,2080,4160],[513,260,72,1040,4128,2176],[1026,132,24,96,6144],[129,2050,68,544]],0x98a765432109a8765432108a9765432108a9674532108a9674523108a9674532107a9584632018a9765432108a9765423108a9765432107a9856432017a9684523107a9684532107a9865423107a986543210⟩) (.leaf ⟨[448,280,168,148,100,82,49,15],449,449,[[15,448,528,1056,6144],[1536,1537,1538,1540,1544,1552,1568,1600,1664,1792],[82,168,2049,516,5120],[4104,2112,640,1280,641,1282,1284,1312],[65,2056,1040,4224,768,770,772,800],[514,4112,1088,2304,546,642,1089,1096],[34,2052,576,4352,577,584,1058],[100,1025,2050,4608,1153,1281],[49,258,1028,520,4160,2176],[4097,130,260,72,544,3072],[148,257,4098,1032,2080,769],[513,4100,2064,288,1152,1154],[280,129,1026,4128,2560]],0x0⟩))
private def part55 : BTree Row := (.node (.leaf ⟨[772,162,82,49,15],773,773,[[772,1026,2056,96,4224],[15,272,4128,576,2176,1600],[49,4104,2112,1152,1408,1664],[162,1025,24,320,4608],[258,36,1032,528,192,6144],[2049,4100,72,144,1056,1312,1568],[257,2080,4160,1536,1544,1552],[82,132,264,2560,5120],[65,514,1028,40,2064,384],[513,136,4112,288,3072],[129,4098,20,520,1088,2304],[4097,2052,544,1280,1288,1296,1344],[2050,68,1040,640,4352]],0x98a7654321098a765432109a8765432109a8765432108a9765432108a9674532108a9674523108a9674532108a9674532108a9765432108a9765423108a9765432108a9765432107a9684523107a9684532107a9865423107a986543210⟩) (.leaf ⟨[546,280,168,148,100,82,49,15],547,547,[[15,2080,4160,1536,1552,1664,1792],[168,1026,768,6144,769,772,832],[129,72,1040,4352,2560],[2056,1280,4608,1281,1282,1284,1312,1344,1408],[257,2050,4224,1540,1544,1600],[4097,2052,1056,576,384],[4098,528,288,1088,1089,1096,1216],[100,520,4112,1152,2304,1153,1154],[148,546,2049,1032,320],[49,1028,4104,2112,640,896],[280,65,130,516,4128,3072],[82,513,260,2176,5120],[1025,258,4100,2064,192,1537]],0xa8967451230a8967451230a7985463021a7985463021⟩))
private def part56 : BTree Row := (.node (.leaf ⟨[784,162,82,49,15],785,785,[[15,784,4128,192,3072],[82,257,36,1152,6144,1664],[162,4100,2056,1088,1344,1600],[129,514,24,1056,2112,1312],[49,4098,136,320,2560],[132,1032,96,2304,4608],[1028,72,2080,640,4352],[4097,2052,40,1040,576,384],[1025,20,264,544,4160,2176],[2049,1026,68,520,288,4224],[65,260,4104,2064,1536,1568],[2050,516,4112,1280,1408],[513,258,144,5120]],0x98a7654231098a7654321098a7654321098a765432109a8765423109a8765432109a8765432109a8765432108a9765432108a9674532108a9674523108a9674532108a9674532108a9765432108a9765423108a9765432108a9765432107a9684523107a9684532107a9865423107a986543210⟩) (.leaf ⟨[577,280,168,148,100,82,49,15],578,578,[[577,34,260,4224,3072],[15,1536,6144,1552,1568,1664,1792],[49,2050,516,4160,384,1540],[1025,4098,72,768,772,800,896],[2064,1280,4608,1281,1282,1284,1312,1344,1408],[2052,528,288,1152,1153,1154,1216],[280,2049,1026,4100,192,1538],[4128,1088,640,2304,642,1096],[148,514,4104,1056,2112,770],[100,4097,258,520,1040,2176],[129,1028,2056,544,4352],[82,168,257,2560,5120],[130,1032,4112,2080,320,1544]],0x9a876543210⟩))
private def part57 : BTree Row := (.node (.leaf ⟨[832,162,82,49,15],833,833,[[15,832,4224,3072],[49,2050,72,1152,1408,1664],[162,4097,68,272,2560],[65,516,1032,2176,4352],[136,4112,96,2304,1536],[132,2056,288,1088,4608],[82,257,1028,4104,2080,640],[4100,520,2064,192,1280],[2052,528,1056,4160,384],[129,514,264,1040,4128,2112],[1025,4098,260,144,544],[513,1026,36,24,6144],[2049,258,20,40,5120]],0x98a6745321098a7654321098a7654231098a7654321098a7654321098a765432109a8674532109a8765432109a8765423109a8765432109a8765432109a8765432108a9765432108a9674532108a9674523108a9674532108a9674532108a9765432108a9765423108a9765432107a9856432017a9684523107a9684532107a9865423107a986543210⟩) (.leaf ⟨[584,280,168,148,100,82,49,15],585,585,[[4098,2112,1536,1537,1540,1552,1568,1664,1792],[15,1040,544,4160,2304],[100,2049,384,5120,896],[4104,528,1280,1281,1282,1284,1312,1344,1408],[280,65,514,4128,2176,1538],[1152,768,6144,772,800,1153,1154,1216],[49,258,4100,192,3072,770],[257,130,516,2064,1056],[148,584,1025,2050,4352],[2052,4112,288,1088,640,641,642],[82,129,260,1032,2080,4608],[168,4097,1026,320,2560],[513,34,1028,2056,4224,769]],0x9a8765432109a876543210⟩))
private def part58 : BTree Row := (.node (.leaf ⟨[200,164,82,49,15],201,777,[[15,768,6144,784,800,832,896,1792],[129,34,68,528,4352,3072],[4097,20,1032,96,640,2304],[82,257,516,40,2176,5120],[384,1536,1537,1538,1540,1544,1552,1568,1600],[4160,1280,2560,1281,1282,1284,1288,1296,1312,1408],[164,2049,1026,264,4112,576],[514,4104,1040,2080,320,1168],[513,2056,272,1056,4224,1120],[200,1025,4098,260,2064,544],[49,130,2052,1088,4608,1344],[258,1028,520,144,4128,2112],[65,2050,4100,24,288,1152,1664]],0x6a9457802136a9475820316a9548701236a9748523016a9584710326a9784532106a9857413026a987543120a9854760213a9857462031a9875642301000000000aba8967453120a6945780213a6947582031a8976543210a6954870123a6974852301a6958471032a6978453210a6985741302a6987543120a9867453120a9645780213a9647582031000000000aaa9654870123a9674852301a9658471032a9678453210a9685741302a9687543120⟩) (.leaf ⟨[641,280,168,148,100,82,49,15],642,642,[[100,280,641,2050,5120],[15,4128,2176,1536,1552,1600,1792],[2056,4112,1280,1281,1282,1284,1312,1344,1408],[4160,2304,1538,1540,1544,1568],[2049,1032,4224,768,770,772,800,832],[2052,72,288,1152,4608,1154],[82,516,1056,384,6144],[49,514,260,4104,1088,1216],[148,4098,544,320,3072],[1025,130,4100,2064,576],[168,257,1026,528,2112],[4097,258,520,1040,2080,192],[65,34,1028,4352,2560]],0x9a8765432109a8765432108a967451230⟩))
private def part59 : BTree Row := (.node (.leaf ⟨[324,164,82,49,15],325,705,[[324,1025,34,520,144,6144],[4098,2052,72,640,1280,1281,1296,1312],[49,1026,4100,2056,576,384],[2304,1536,1537,1538,1540,1544,1552,1568,1600,1664],[15,272,2080,192,5120,784],[4097,544,1152,1154,1160,1168,1216,1408],[82,513,1028,4104,288,2176],[164,2050,1032,528,4160,1288],[2049,130,516,24,1056,4352,1120],[257,514,136,2064,4128,1088],[129,20,264,96,4608,3072],[4112,2112,768,769,776,800,896,1792],[65,258,40,1040,4224,2560]],0x7a5948630127a9584630217a6948521036a7948532017a9684521306a9784532107a9865423106a987543120a7594863012000000000b1000000000b0000000000af000000000aea7958463021000000000ada7694852103a6794853201a7968452130a6978453210a7986542310a6987543120000000000aca9547680132a9465873012a9648573021⟩) (.leaf ⟨[642,280,168,148,100,82,49,15],643,643,[[100,280,642,4097,3072],[15,2176,768,5120,800,832],[2064,1280,4608,1281,1282,1284,1312,1344,1408],[2050,4352,1536,1537,1540,1544,1552,1568,1600],[34,1088,6144,769,772,1216],[168,1025,4100,576,2304],[148,4104,1056,320,2560],[49,516,1032,4160,384],[257,1040,544,2112,4224],[82,513,1028,2056,288],[65,258,2052,528,4128,1152],[2049,1026,260,520,4112,192],[129,4098,72,2080,1792]],0x9a8765432109a8765432109a8765432108a967451230⟩))
private def part60 : BTree Row := (.node (.leaf ⟨[328,164,82,49,15],329,657,[[288,1536,6144,1537,1538,1540,1544,1552,1600,1664],[15,1040,2080,576,4224,1296],[4097,258,2052,520,144,1088,1120],[2049,514,260,4128,1152,1160,1168,1216],[82,2056,1280,4608,1284,1312,1408],[4098,136,2112,768,772,784,800,1792],[49,1028,192,4352,2560],[129,516,1032,4112,96,2304],[257,130,2064,1056,4160,1568],[164,328,2050,528,5120],[1025,34,20,4104,640,704,896],[513,1026,68,40,272,2176],[65,4100,24,544,384,3072]],0x7a5948603128a6947513028a9674531207a9584630216a7948521036a7948523016a9784512306a9784532106a8957413026a987543120a7594860312a8694751302000000000b5000000000b4a8967453120a7958463021000000000b3a6794852103a6794852301a6978451230a6978453210a6895741302a6987543120000000000b2a9574860312a9758463021⟩) (.leaf ⟨[704,280,168,148,100,82,49,15],705,705,[[15,704,2304,5120],[100,280,130,4608,3072],[4112,1280,2560,1281,1282,1284,1312,1344,1408],[72,1152,768,6144,769,770,772,800],[2112,4352,1536,1537,1538,1540,1544,1552,1568],[49,1026,2052,520,4160,384],[168,1025,514,4100,2064,320],[82,257,516,2056,1056,4224],[148,4097,258,544,1088],[513,4098,1040,288,2176],[65,2050,260,1032,528,4128],[129,1028,4104,2080],[2049,34,1792]],0x9a8765432109a8765432109a8765432109a8765432109a876543210⟩))
private def part61 : BTree Row := (.node (.leaf ⟨[352,164,82,49,15],353,401,[[15,528,2112,5120,656,784],[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[82,4097,2052,40,896,1408,1664,1792],[2080,640,1280,704,1281,1282,1284,1288,1296],[1152,768,6144,769,770,772,776,1168,1216],[164,1025,258,72,2064,4608],[130,516,2056,272,1056,4160],[129,514,20,264,4128,1088],[352,513,2050,4100,136,1040],[65,1026,260,520,4112,2176],[2049,1028,24,544,192,4352],[257,34,4104,144,576,3072],[49,4098,68,1032,384,2560]],0x8a9674531208a9674531207a9584630218a9765432108a9765432107a9856432017a9684521306a9784532107a9865423106a987543120a8967453120a8967453120a7958463021a8976543210a8976543210a7985643201a7968452130a6978453210a7986542310a6987543120000000000b6a9867453120a9867453120a9758463021⟩) (.leaf ⟨[546,385,280,148,100,82,49,15],547,547,[[100,385,4098,520,3072],[15,4128,1536,1552,1600,1664,1792],[49,130,2056,576,5120,832],[82,2176,4352,1537,1540,1544],[516,2080,1088,1089,1096,1216,1344],[2064,4160,640,1280,648,1282,1284,1312],[280,65,4100,1152,2560,1154,1184],[513,260,1032,6144,1160],[148,2050,1056,320,4608,1064],[2049,4104,1040,160,768,772],[546,1028,72,4224,2304],[4097,1026,136,528,288,2112],[1025,258,2052,40,4112,192,704]],0xa7985463021a7985463021⟩))
private def part62 : BTree Row := (.node (.leaf ⟨[448,164,82,49,15],449,449,[[15,2080,4160,1536,1552,1792],[4112,2304,1537,1538,1540,1544,1568,1600,1664],[144,1280,2560,1281,1282,1284,1288,1312],[2176,768,5120,769,770,772,776,784,800],[49,72,640,4352,3072],[129,34,20,264,1088,4608],[65,130,4100,2056,1040,544,1296],[2049,258,68,4104,528,1056],[164,4097,2050,1032,272,576],[82,1025,2052,520,288,4224],[448,513,4098,1028,40,2064],[514,260,24,4128,2112,1152],[257,1026,516,136,96,6144]],0x8a9674531208a9674531208a9674531207a9584630218a9765432108a9765432108a9765432107a9856432017a9684521306a9784532107a9865423106a987543120a8967453120a8967453120a8967453120a7958463021a8976543210a8976543210a8976543210a7985643201a7968452130a6978453210a7986542310a6987543120⟩) (.leaf ⟨[552,385,280,148,100,82,49,15],553,553,[[552,65,130,2064,5120],[15,1536,6144,1552,1600,1664,1792],[280,2112,4224,1537,1538,1540],[82,385,4100,1056,2560],[49,4098,260,576,3072,704],[148,2050,288,1088,4608,1089,1096],[100,513,1026,2056,4112,1154,1282],[4104,640,1280,642,1284,1312,1344],[2049,1152,768,770,772,1184,1216],[4097,1028,136,2080,320,832],[34,516,72,1040,2176,4352],[1025,514,4128,192,2304],[258,2052,1032,528,160,4160]],0x9a6587410329a876543210a7984563012⟩))
private def part63 : BTree Row := (.node (.leaf ⟨[769,164,82,49,15],770,770,[[82,164,769,4104,3072],[15,144,320,2560,5120],[49,4098,260,136,1088,1600],[40,4112,2112,1152,1408,1664],[4097,192,2304,1536,1538,1540,1544,1552,1568],[2176,1280,4608,1282,1284,1288,1296,1312,1344],[1032,2064,96,640,4352],[1025,2050,20,4128,576,384],[2049,34,68,520,272,4224],[130,2052,264,1040,544,4160],[129,1026,4100,2056,528,288],[65,514,1028,24,2080],[258,516,72,1056,6144]],0x8a9765432108a9674531208a9674531208a9674531207a9584630218a9765432108a9765432108a9765432107a9856432017a9684521306a9784532107a9865423106a987543120⟩) (.leaf ⟨[577,385,280,148,100,82,49,15],578,578,[[280,577,34,4224,3072],[15,4160,1536,1552,1568,1664,1792],[100,385,2560,5120],[82,260,2056,1056,4608,1184],[49,2176,4352,1538,1540,1544],[2050,4100,544,1088,1096,1216,1344],[72,640,1280,6144,1282,1284,1312],[4104,2112,1152,768,770,772,800],[148,1026,520,4128,2304],[1025,514,2052,136,4112,288],[4097,130,1032,528,2080,320],[2049,258,516,40,1040,192],[4098,1028,2064,160,672]],0x9a6587410329a6587410329a8765432109a876543210a9658741032a9658741032⟩))
private def part64 : BTree Row := (.node (.leaf ⟨[770,164,82,49,15],771,771,[[164,770,72,4112,3072],[15,144,320,2560,5120],[4100,2304,1536,1544,1552,1568,1600,1664],[2049,1280,4608,1284,1288,1296,1312,1344,1408],[68,40,1040,640,4352],[49,264,576,1152,6144],[4104,2064,544,1088,384],[4097,1026,2052,520,288,192],[513,34,20,1032,2112,4224],[257,2050,136,528,1056,4160],[1025,4098,516,24,96,2176],[65,130,1028,2056,272,4128,1540],[82,129,260,2080]],0x98a765432109a8765432108a9765432108a9674531208a9674531208a9674531207a9584630218a9765432107a9856423017a9856432017a9856432017a9684521306a9784532107a9865423106a987543120⟩) (.leaf ⟨[584,385,280,148,100,82,49,15],585,585,[[385,584,2080,5120],[15,4224,1280,2560,1312,1344],[280,2050,4100,1152,1184,1216,1664],[82,4097,544,3072,672,800],[100,4112,2176,770,1282,1538,1792],[130,2112,4352,1536,1537,1540,1552,1568],[148,65,1056,2304,4608],[49,4098,260,1032,640],[1026,2052,4128,192,768],[1025,514,136,288,6144],[2049,34,516,4104,1040,320],[258,1028,2056,528,160,4160],[513,40,2064,1088]],0x9a6587410329a6587410329a6587410329a8765432109a8765432109a876543210a9658741032a9658741032⟩))
private def part65 : BTree Row := (.node (.leaf ⟨[776,164,82,49,15],777,777,[[82,164,776,4097,3072],[15,4128,2112,1152,1408,1664],[49,258,2056,1088,4224,1600],[513,260,40,1040,192,6144],[2049,516,144,1056,4160,1312],[257,34,20,136,2560,5120],[130,1032,96,2304,4608],[1026,72,2064,640,4352],[1025,4112,2080,576,384],[65,514,1028,4104,272,2176],[129,4098,68,528,288,1552],[2050,4100,544,1280,1296,1344],[2052,24,320,1536,1568]],0x98a6745312098a7654321098a765432109a8674531209a8765432109a8765432108a9765432108a9674531207a9584620318a9674531207a9584630218a9765432107a9856423018a9765432107a9856432016a9784512306a9784532106a9875413206a987543120⟩) (.leaf ⟨[672,385,280,148,100,82,49,15],673,673,[[15,672,2112,5120],[148,2049,4098,520,1280,1312,1344],[280,2050,1088,4608,1216],[49,4224,768,3072,832],[100,385,1536,6144,1538,1544,1552],[2056,4128,1537,1540,1600,1792],[65,34,1032,2176,4352],[513,258,1028,2064,4160],[82,516,4104,288,1152],[1025,514,260,72,4112,2080],[4097,1026,2052,136,576],[130,4100,40,1040,320,2560],[528,1056,192,2304]],0x9a6587410329a6587410329a6587410329a6587410329a8765432109a8765432109a8765432109a876543210a9658741032a9658741032⟩))
private def part66 : BTree Row := (.node (.leaf ⟨[784,164,82,49,15],785,785,[[15,784,4128,192,3072],[164,257,24,1088,6144,1600],[82,4104,2080,1152,1408,1664],[513,20,1056,2112,4224,1312],[49,2050,516,136,320,5120],[130,1032,96,2304,4608],[2049,34,72,1040,640,4352],[1026,4100,2056,576,384],[1025,264,2064,544,4160],[65,4098,1028,144,288,2560],[129,258,68,4112,1536,1568],[2052,520,1280,1344],[4097,514,260,40,2176]],0x98a7654321098a6745312098a7654321098a765432109a8765432109a8674531209a8765432109a8765432108a9765432108a9674531208a9674531208a9674531207a9584630218a9765432108a9765432108a9765432107a9856432017a9684521306a9784532107a9865423106a987543120⟩) (.leaf ⟨[546,416,280,148,100,82,49,15],547,547,[[136,1536,6144,1537,1540,1552,1600,1792],[82,416,1025,4104,2560],[15,528,320,4224,3072],[49,2052,576,5120,704,832],[100,280,2049,1026,4608,1154],[546,4100,1088,2304,1089,1096,1216],[129,2050,260,1032,4160,1064,1544],[148,257,4098,520,2112,1281],[2064,4128,640,1280,641,648,1282,1284,1344],[258,2080,1152,1153,1160,1664],[65,516,40,1040,2176,4352],[513,130,1028,72,4112,769],[4097,2056,1056,192,768,772]],0xa7985463021a7985463021⟩))
private def part67 : BTree Row := (.node (.leaf ⟨[832,164,82,49,15],833,833,[[15,832,4224,3072],[82,164,4097,264,2560],[49,72,1152,6144,1408,1664],[68,1032,544,2176,4352],[136,4112,96,2304,1536],[34,20,2056,1088,384,4608],[65,4104,2080,640,1280],[2049,4098,520,272,1056,192],[513,130,4100,1040,288,2112],[1026,260,144,4128],[1025,258,516,40,2064,4160],[129,2050,1028,528],[257,514,2052,24,5120]],0x98a6745312098a7654321098a7654321098a6745312098a7654321098a765432109a8674531209a8765432109a8765432109a8674531209a8765432109a8765432108a9765432108a9674531208a9674531208a9674531207a9584630218a9765432107a9856423017a9856432017a9856432017a9684521306a9784532107a9865423106a987543120⟩) (.leaf ⟨[552,416,280,148,100,82,49,15],553,553,[[416,513,1026,4100,72,2064],[82,1025,2052,4352,1153,1537],[4097,2112,1536,1538,1540,1552,1664,1792],[100,257,514,2056,5120,642],[1028,4104,2080,192,768,769,770],[2049,260,1152,4608,1154,1160,1216],[148,34,1088,2304,1089,1096,1600],[129,4112,1056,320,2560],[15,1040,4128,576,2176,832],[49,130,516,1032,4160,772],[552,2050,4224,1280,1281,1284,1344],[65,258,136,528,6144,1282],[280,4098,640,3072,641,704]],0x9a876543210a7984563012⟩))
private def part68 : BTree Row := (.node (.leaf ⟨[385,224,82,49,15],386,645,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[2049,132,1280,4608,1282,1288,1296,1312,1344],[49,130,2052,264,1088,776],[4098,36,1032,144,576,2304],[82,1025,516,40,2176,4352],[4104,1040,768,770,772,800,832,1168],[15,288,4160,640,3072,656],[528,4128,2112,1152,784,1154,1156,1160],[4097,1026,68,520,272,2080,648],[385,34,1028,72,4112,2560],[224,513,258,20,2056,5120],[514,4100,136,2064,1056,320],[65,2050,260,24,544,4224,1284]],0x7a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210000000000b8000000000b7a7985642301a7985643201a7985643201a7986542310a7986543210a7986543210a7986542310a7986543210⟩) (.leaf ⟨[577,416,280,148,100,82,49,15],578,578,[[15,416,2064,4160,1536],[280,577,34,4100,3072],[6144,1538,1540,1544,1552,1568,1664,1792],[100,640,2304,5120,642,648],[4112,2080,1152,768,772,1153,1154,1160,1216],[40,2176,1280,4608,1281,1282,1284,1344],[148,2049,514,1032,4128,770,1096],[49,1026,72,4352,2560],[82,129,260,520,1056],[130,2052,4104,1040,544,320],[4097,258,1028,136,528,2112],[257,2050,516,1088,4224],[1025,4098,2056,192]],0x9a8765432109a876543210⟩))
private def part69 : BTree Row := (.node (.leaf ⟨[388,224,82,49,15],389,389,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[15,272,576,4224,3072],[65,1026,36,136,4112,2304,648],[516,2176,1280,1281,1282,1288,1296,1312,1344],[4100,2080,1152,768,769,770,776,784,832],[513,4098,68,2056,144,288,1168],[1025,130,20,4104,544,2112,800],[257,34,72,528,5120,656],[82,4097,2052,264,1056,640],[49,258,1032,4160,2560,1160],[129,2050,520,1040,4128,320],[388,40,2064,1088,4608],[224,2049,514,1028,24,4352]],0x8a9756432018a9765432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210a8975643201a8976543210a7985642301a7985643201a7985643201a7986542310a7986543210a7986543210a7986542310a7986543210⟩) (.leaf ⟨[641,546,280,148,100,82,49,15],642,642,[[15,320,4224,3072,832],[100,280,641,2050,5120],[4128,2176,1536,1540,1544,1552,1600,1792],[148,546,4104,1089,1281,1344],[2056,4112,576,1280,1282,1284,1312,1408],[130,1032,2064,768,772,1064,1096],[65,1152,4352,2560,1154,1160,1184],[40,1040,2112,384,4608],[82,4097,1028,520,160,2304],[49,258,516,1088,6144,1216],[2049,1026,4100,528,288,192],[257,2052,136,1056,4160],[1025,4098,260,72,2080]],0x0⟩))
private def part70 : BTree Row := (.node (.leaf ⟨[400,224,82,49,15],401,401,[[15,400,544,2112,1568],[4128,1536,1537,1538,1540,1544,1552,1600,1664,1792],[2176,1280,4608,1281,1282,1284,1288,1312,1344],[2064,768,5120,769,770,772,776,800,832],[224,4097,258,20,520,3072],[82,129,260,4104,1056,2560],[49,2050,4100,1032,320,640],[2049,34,516,264,1088,4224],[4098,1028,2056,288,576],[257,1026,132,72,4112,2080],[1025,36,136,528,4160,2304],[513,130,68,40,1040,6144],[65,514,2052,24,1152,4352]],0x8a9765423108a9765432108a9756432018a9765432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210a8976542310a8976543210a8975643201a8976543210a7985642301a7985643201a7985643201a7986542310a7986543210a7986543210a7986542310a7986543210⟩) (.leaf ⟨[641,552,280,148,100,82,49,15],642,642,[[100,280,641,2050,5120],[160,1536,6144,1538,1552,1600],[82,552,384,3072],[2056,4112,1280,1281,1282,1284,1312,1344,1408,1792],[49,514,4100,1088,2304,1216],[4097,1032,2080,768,770,772,1096,1160],[2052,4104,320,1152,832,1154,1184],[148,1026,288,4160,2560],[1025,34,260,136,2112,4608],[2049,258,516,1040,4128,192],[257,4098,72,528,1056,2176],[65,130,1028,4352,1540],[15,2064,576,4224]],0x9a87564320178a96453120⟩))
private def part71 : BTree Row := (.node (.leaf ⟨[769,224,82,49,15],770,770,[[224,769,4112,3072],[15,2080,4160,384],[82,4097,36,2056,1152,1408,1664],[4224,2304,1536,1538,1540,1544,1552,1568,1600],[2176,1280,4608,1282,1284,1288,1296,1312,1344],[49,514,2052,1032,4352],[1025,4098,132,520,272,2112],[2050,4100,264,144,544,1088],[2049,516,136,1040,4128,320],[130,260,4104,2064,1056,576],[65,258,1028,40,528,6144],[1026,20,72,288,640],[129,34,68,24,2560,5120]],0x8a9765432108a9765423108a9765432108a9756432018a9765432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210⟩) (.leaf ⟨[642,552,280,148,100,82,49,15],643,643,[[100,280,642,2049,5120],[15,384,1536,6144,1552,1600],[148,552,65,4352,3072],[2056,4112,1280,1281,1282,1284,1312,1344,1408,1792],[82,4224,2304,1537,1540],[4098,1032,2080,768,769,772,1096,1160],[2052,4104,320,1152,832,1153,1184],[49,1026,260,192,2560],[1025,136,288,2112,4608],[257,4100,1056,576,2176],[513,258,1040,160,4160],[129,2050,1028,72,528,4128],[4097,34,516,2064,1088,1216]],0x9a87564320178a96453120⟩))
private def part72 : BTree Row := (.node (.leaf ⟨[772,224,82,49,15],773,773,[[224,772,4112,3072],[20,4128,2112,1152,1408,1664],[82,40,384,2560,5120],[49,2052,1032,4224,1288,1544],[4098,136,2304,1536,1552,1568,1600],[15,2176,1280,4608,1296,1312,1344],[65,1026,36,2056,640,4352],[1025,68,520,144,288,6144],[2049,130,1028,72,272,544],[4097,34,132,264,528,1088],[513,2050,4104,1040,320],[129,258,4100,24,2080,576],[257,514,2064,1056,4160]],0x98a7564320198a765432109a8756432019a8765432108a9765432108a9765423108a9765432108a9756432018a9765432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210⟩) (.leaf ⟨[577,385,290,148,100,82,49,15],578,578,[[4160,2176,1536,1538,1540,1544,1552,1568,1792],[15,1040,160,2304,672],[148,577,1026,2056,4352],[49,514,2052,4104,1088,1216,1344],[82,516,1032,6144,1160,1288],[4097,2112,1152,768,772,776,784,1154,1184],[2049,520,4128,1280,648,1284,1296],[100,385,4112,3072],[4100,40,2064,320,640,642,1664],[130,260,72,544,5120],[2050,136,272,1056,4608],[4098,1028,264,528,2080,192],[290,1025,24,4224,2560]],0x87a946531028a7964531208a976543210⟩))
private def part73 : BTree Row := (.node (.leaf ⟨[784,224,82,49,15],785,785,[[15,224,784,6144],[82,257,2052,4128,1152,1664],[514,24,1056,2112,4224,1312],[49,4104,1088,2176,1344,1600],[68,40,384,2560,5120],[65,34,1028,136,2304,4608],[20,1032,2080,640,4352],[4097,1026,132,520,288],[1025,130,264,2064,544,4160],[129,4098,516,2056,1040,320],[2049,260,72,144,1536,1568],[2050,4100,576,1280,1408],[513,258,36,4112,3072]],0x98a7654231098a7654321098a7564320198a765432109a8765423109a8765432109a8756432019a8765432108a9765432108a9765423108a9765432108a9756432018a9765432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210⟩) (.leaf ⟨[577,546,280,224,148,82,49,15],578,578,[[15,224,528,2304,5120],[577,258,36,4224,3072],[2080,4160,1536,1540,1544,1552,1664,1792],[4100,72,288,1152,2560,1153,1154],[148,2056,1280,4608,1281,1282,1312,1344],[1032,768,6144,772,1064,1096,1160],[280,546,4097,1028,2176,1092],[82,2049,1056,640,4352,648,1060],[257,130,2052,520,4128,1088],[1025,4098,516,136,2064,320],[49,2112,1284,1408],[2050,68,4104,1040,384,896],[129,1026,260,40,4112]],0x0⟩))
private def part74 : BTree Row := (.node (.leaf ⟨[800,224,82,49,15],801,801,[[15,800,4224,3072],[224,4097,20,264,2560],[82,40,1152,6144,1408,1664],[49,4104,1088,2176,1344,1600],[34,68,136,1040,2304,4608],[65,2050,1028,24,640,4352],[2052,1032,528,4160,384],[1026,132,520,2064,4128,320],[2049,4098,260,72,144,1536],[1025,130,516,2056,272],[129,4100,2080,576,1280],[513,258,4112,1056,2112],[257,514,36,5120]],0x98a7654321098a7654231098a7654321098a7564320198a765432109a8765432109a8765423109a8765432109a8756432019a8765432108a9765432108a9765423108a9765432108a9756432018a9765432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210⟩) (.leaf ⟨[392,321,290,224,148,82,49,15],393,393,[[15,224,6144,784,1296,1552,1792],[148,290,72,2560,5120],[2064,4352,1536,1537,1538,1540,1544,1568,1600,1664],[49,392,68,4608,3072],[516,2056,4112,1152,548,580,1153,1154],[4097,514,272,1056,2112,642,1060,1064],[2049,260,520,1040,4224,552,584],[528,4128,1088,2176,1092,1096],[82,129,2052,4104,544,1280],[321,4098,1028,24,2080,640],[130,4100,1032,576,2304],[1025,2050,36,4160,768],[513,1026,40,641]],0x8a4756923108a976543210a8475692310a8976543210⟩))
private def part75 : BTree Row := (.node (.leaf ⟨[642,385,82,49,15],643,643,[[82,385,1536,6144,1568],[49,642,4100,2056,1088,1344],[15,144,4128,2304,1600],[258,24,1056,2112,4608,1184],[4097,2052,136,1040,96,1296,1552],[20,2080,192,768,5120],[4104,272,160,576,3072],[1026,132,264,2064,544,4160],[36,1032,320,4224,2560],[1025,4098,68,528,288,2176],[65,34,1028,520,4352],[2049,516,72,4112,1280,1312],[513,2050,260,40,1152,1168,1216]],0x7654a98321075649a8230175649a8320175649a832017654a9823107654a9832107654a9832107654a9823107654a9832107a98654321079a8564230179a8564320179a856432017a9865423107a9865432107a9865432107a9865423107a986543210a5647983201a6549783210a6549873210a6549872310a6549873210⟩) (.leaf ⟨[385,324,290,224,148,82,49,15],386,386,[[15,224,6144,784,1296,1552,1792],[148,290,1025,72,4608],[2064,4352,1536,1537,1538,1540,1544,1568,1600,1664],[514,36,1032,2304,1096,1160],[520,4112,3072,552,584,648],[82,385,516,2056,5120,548],[2052,264,4128,576,1152,577,1154],[4100,272,2080,1088,640,642,1089],[49,130,4104,1280,2560],[324,2049,4098,136,1040,544],[65,2050,1028,24,4224,768],[513,1056,4160,2176,1060,1064],[4097,1026,40,528,2112]],0x8a4567931208a976543210a8456793120a8976543210⟩))
private def part76 : BTree Row := (.node (.leaf ⟨[644,385,82,49,15],645,645,[[82,644,1056,6144,1312],[385,20,2056,1536,1568,1600],[49,2050,1088,4608,1216,1344],[15,4160,1152,768,1168,1184],[96,4224,1280,2560,1296],[24,160,576,2304,5120],[2049,1026,136,528,4128,320],[2052,1032,144,544,4352],[4098,1028,520,272,2080,192],[513,130,4100,72,2064,288],[1025,514,36,264,4112,2112],[4097,258,68,40,1040,2176,1552],[65,34,260,4104,3072]],0x7654a9831207564a9820317564a9830217564a9830217654a9821307654a9831206745a9832107654a9821306754a9832107a9865432107a9856423017a9856432017a9856432017a9865423106a9874531207a9865432107a9865423106a987543120a6547983120a6549783120a6549873120a6549872130a6459873210⟩) (.leaf ⟨[392,324,290,224,148,82,49,15],393,393,[[15,224,6144,784,1296,1552,1792],[82,129,2560,5120],[2064,4352,1536,1537,1538,1540,1544,1568,1600,1664],[49,392,4608,3072],[513,4112,1056,2304,577,641,1060,1064],[2052,520,272,1152,552,584,1153,1154],[2050,544,1088,4224,548,1089,1096],[324,4097,2056,1040,640,642],[130,4100,40,528,2112,1280],[148,2049,1026,72,4128,768],[257,4098,36,1032,576,2176],[290,1025,516,24,4160],[65,514,1028,4104,2080]],0x8a4567901238a976543210a8456790123a8976543210⟩))
private def part77 : BTree Row := (.node (.leaf ⟨[656,385,82,49,15],657,657,[[15,1280,6144,1312,1344,1792],[514,20,40,1088,2304,1216],[4097,130,1040,96,2560,1296],[82,4100,2056,544,1152,800],[385,4112,2112,1536,1538,1540,1544,1568],[2049,36,136,768,5120,832],[1025,132,72,2080,4352,1537],[49,4098,260,576,2176,1600],[1026,2052,520,272,4128,192],[2050,516,264,1056,4160,1184],[656,65,4104,288,3072],[513,34,1028,24,320,4224],[258,68,1032,2064,160,4608]],0x6a4598713206a4598731206a4598732109a8765423109a8765432109a8765432107a9865432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210a6459871320a6459873120a6459873210⟩) (.leaf ⟨[548,324,290,224,148,82,49,15],549,549,[[15,2080,1536,1552,1600,1664,1792],[514,4100,2056,1088,384,1089],[324,513,136,2064,4128,1537],[49,4160,640,3072,642,648,896],[148,4097,2050,1032,1064,1096,1288,1544],[4098,40,1280,2560,1281,1296,1408],[130,1040,576,4352,577,584],[65,1152,768,6144,784,1154,1160],[290,1028,520,4112,2176],[82,548,1025,4104,2304,1153],[257,1026,24,2112,4224,1538],[129,2052,72,272,1056,4608],[224,2049,264,528,5120]],0x8a976543210a6497581203a6598473102a8967543120⟩))
private def part78 : BTree Row := (.node (.leaf ⟨[672,385,82,49,15],673,673,[[15,672,1088,6144,1344],[258,24,1152,4608,1216],[82,2049,516,288,4224,1312],[36,2056,144,320,5120,832],[385,20,40,4160,3072],[4128,2176,1536,1537,1538,1540,1544,1552,1600,1792],[34,1028,136,4112,2112,768],[130,68,520,1040,2080,4352],[49,4098,1032,576,2304],[4097,514,2052,72,1280],[513,1026,260,4104,2064,96],[1025,2050,4100,264,528,192],[65,132,272,1056,2560]],0x9a7865432109a7865423109a7865432109a7865432109a8765432109a8765423109a8765432109a8765432107a9865432107a9856423017a9856432017a9856432016a9874513206a9874531206a9874532107a9865423107a986543210a9786543210a6459781320a6459783120a6459783210⟩) (.leaf ⟨[552,324,290,224,148,82,49,15],553,553,[[2049,36,72,768,5120,784,896],[148,552,257,1026,4160],[2176,1536,1537,1538,1540,1552,1600,1792],[4100,272,2112,1152,1153,1154,1160,1664],[224,2050,1280,4608,1281,1288,1296],[290,24,1088,640,6144,1089],[324,4097,514,2056,1056,642],[65,130,264,4112,3072,577],[15,1040,576,4224,2304],[82,1025,516,136,2080,4352],[49,4104,384,2560,1408],[513,1028,2064,4128,641],[129,4098,2052,1032,528,1096]],0x9a8765432108a976543210a6598471302⟩))
private def part79 : BTree Row := (.node (.leaf ⟨[704,385,82,49,15],705,705,[[15,704,2304,5120],[49,2050,132,1280,1344,1792],[82,385,1536,6144,1540,1544,1568],[130,20,72,288,4608,3072],[68,2080,4352,1537,1552],[65,260,136,4112,1056,2560],[2056,4128,1152,768],[513,1028,264,2064,160,4160],[1026,36,4104,528,2112],[258,2052,520,1040,96,4224],[4097,34,516,1032,272,2176],[2049,514,4100,40,144,1088],[1025,4098,24,544,320]],0x87a956432019a7865432109a7865432109a7865423109a7865432109a7865432109a8765432109a8765432109a8765423109a8765432108a9756432017a9865432107a9856423017a9856432016a9847532017a9865423107a9865432107a9865432107a9865423107a986543210a9786543210a9786543210a6457981320a6457983120a5467983201⟩) (.leaf ⟨[577,324,290,224,148,82,49,15],578,578,[[15,1536,6144,1552,1568,1664,1792],[148,290,577,2056,5120],[224,520,2064,4352,1544],[49,4160,640,3072,642,648,896],[36,4112,1152,2560,1153,1154,1160,1408],[257,1032,2176,4608,1096],[516,2112,4224,1280,1281,1288,1296],[2049,4098,40,1088,768,784],[324,129,2050,4104,1040,544],[82,4097,1028,136,2304,1540],[1026,2052,24,4128,384,1538],[130,264,528,1056],[1025,514,4100,72,272,2080]],0x9a8765432109a8765432108a976543210a6594872031⟩))
private def part80 : BTree Row := (.node (.leaf ⟨[648,388,82,49,15],649,649,[[388,2056,1536,1568,1600],[82,648,2049,4100,1056,1312],[15,4160,1152,2304,1184],[129,34,4104,1280,2560,1296,1344],[130,2064,96,768,5120],[514,68,1040,2080,4352,1168],[20,1032,160,320,4608],[49,1026,516,2112,4224],[1025,4098,40,272,576,2176],[257,2050,1028,4112,544,192],[65,36,264,528,6144,1552],[513,258,72,144,4128,3072],[4097,2052,24,288,1088,1216]],0x7654a9810327564a98013264759a802136475a9802317654a98103267459a820136745a98203157649a821035764a9821307a98654321069a847513026a9847531027a98564320169a874513206a9874531207a98654321059a876403215a987643021a6547981023a6549781032a6549871032a5468972103a5469872130⟩) (.leaf ⟨[548,392,321,290,148,82,49,15],549,549,[[82,392,548,2049,5120],[15,192,6144,1296,1552,1792],[321,2056,4112,1152,1154,1184,1664],[49,4098,260,576,3072,584,704],[514,2064,1088,4352,1092,1096,1120,1216],[148,4128,1536,1537,1538,1544,1600],[290,1025,24,4160,2560,1153],[4100,1032,96,640,2304,641,642],[72,272,1056,2176,4608],[1028,40,528,2112,4224],[4097,2050,68,520,160,1280],[129,1026,4104,2080,768],[513,130,2052,1040]],0x8a476592301876a94532108a976543210a7698453210⟩))
private def part81 : BTree Row := (.node (.leaf ⟨[656,388,82,49,15],657,657,[[15,656,1280,6144,1312,1344],[388,2049,34,4112,1536,1544,1600],[4097,258,36,24,1088,2560,1216],[65,130,4100,2056,768,800,1792],[1025,514,40,272,2112,4224],[82,1028,136,4128,2304,1540],[49,576,2176,5120,832],[2050,20,1032,288,192,4608],[129,1026,2052,4104,544,320],[257,520,2080,4160,1152],[513,4098,264,96,3072],[68,2064,1056,4352,1184,1568],[516,72,1040,160,1296]],0x87a9564320187a965432106a4598710325a4689731025a4698731209a8765432108a9756432018a9765432107a9865432107a9856423016a9847531027a9856432017a9865423106a9874531207a9865432107a9865423105a987643021a6459871032a5468973102a5469873120⟩) (.leaf ⟨[548,385,324,290,148,82,49,15],549,549,[[15,192,1280,6144,1296,1792],[4097,1032,2064,768,1096,1160],[82,385,40,4608,3072],[290,2052,576,5120,577,704],[65,130,4100,264,528,1056],[4128,2304,1536,1537,1538,1544,1552,1600,1664],[4104,272,1152,2560,1154,1184,1216],[4112,2080,1088,640,642,648,1089],[148,2050,520,96,1120],[548,2049,1026,136,4160],[324,513,4098,2056,1040,160],[49,1028,72,2176,4352,584],[1025,514,24,2112,4224]],0x8a467593201876a94532108a976543210a7698453210a6487591203⟩))
private def part82 : BTree Row := (.node (.leaf ⟨[672,388,82,49,15],673,673,[[15,672,320,6144,1344],[82,388,2049,1032,4128,1544],[49,4104,1088,2304,1216,1600],[4097,514,2056,144,1280,1312],[129,1028,40,2064,576,4352],[34,136,2112,1536,1540,1552,1792],[130,36,72,272,4608,3072],[68,264,4112,1056,2560],[1025,4098,2052,24,768,832],[65,1026,4100,528,288,2176],[258,20,520,2080,192,5120],[513,2050,1040,96,4224],[257,516,4160,1152]],0x87a9564320187a965432109a7865432109a7865432108a7956432015a4698731209a8765432109a8765432108a9756432018a9765432107a9865432107a9856423016a9847531027a9856432016a9874513206a9874531206a9874532107a9865423105a987643021a9786543210a6459781032a5469783102a5469783120⟩) (.leaf ⟨[552,385,324,290,148,82,49,15],553,553,[[82,385,552,1028],[15,2064,576,5120,704],[49,1152,2304,4608,1160,1216],[36,2112,4224,1280,1296,1792],[513,2050,4104,272,1056,1120,1184],[324,1536,6144,1537,1538,1552,1664],[514,1032,4112,2176,1096],[148,1025,2080,4160,768],[130,516,2056,96,4352,1540],[1026,264,4128,192,2560],[4097,2052,24,160,1088,1600],[290,65,4100,136,528,3072],[2049,4098,72,1040,640]],0x8a4675932019a8576430219a475683012786a94532108a976543210a7698452310a9857643021a9475683012⟩))
private def part83 : BTree Row := (.node (.leaf ⟨[672,400,82,49,15],673,673,[[15,672,320,6144,1344],[400,2056,4128,1536,1600],[82,4100,2176,1280,1312,1792],[49,1152,2304,4608,1216],[1025,130,20,2080,576,832],[132,40,1040,2112,4352,1552],[129,1026,36,24,4160,768],[65,34,1032,4224,2560],[257,2050,1028,520,4112,96],[513,4098,68,264,2064,1056],[2049,260,72,528,5120],[258,516,4104,192,3072],[4097,514,2052,136,288,1088]],0x87a9654231087a9654321087a9564320187a965432108a7965423108a7965432108a7956432018a7965432108a9765423108a9765432108a9756432018a9765432107a9865432107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210a8796542310a8796543210a8795643201a8796543210⟩) (.leaf ⟨[448,290,280,168,148,100,82,49,15],449,449,[[15,448,1536,6144,1552,1568],[129,260,72,528,4128,3072],[82,168,257,2560,5120],[513,2050,4104,1056,577,641,769],[2080,1537,1538,1540,1544,1600,1664,1792],[1025,4098,2052,544,1089,1153,1281],[148,290,2049,1088,4608,1096],[49,516,4160,1152,772,1154],[65,2056,4112,640,1280,642,1284],[280,1026,4100,576,2176],[520,1040,4224,2304,584],[100,514,1032,2064,4352],[4097,130,1028,2112,768]],0x0⟩))
private def part84 : BTree Row := (.node (.leaf ⟨[416,336,193,49,15],417,417,[[15,144,2112,1536,1568,1792],[4128,1537,1538,1540,1544,1552,1600,1664],[2064,576,4224,1280,608,1281,1282,1284,1288],[1025,4098,36,72,640,2304,656],[4112,1088,2176,768,769,770,772,776,1120],[49,66,260,136,4608,3072],[2049,258,516,24,96,5120],[193,34,2052,520,1040,4352],[257,514,20,1032,2080,4160],[513,18,132,264,1056,6144],[336,4097,130,1028,40,2560],[2050,68,4104,544,1152,1168],[416,1026,4100,2056,528]],0x6a9457813206a9457831206a9457832106a9548713206a9548731206a9548732106a9784513206a9784531206a9784532106a9875413206a9875431206a987543210a6945781320a6945783120a6945783210a6954871320a6954873120a6954873210a6978451320a6978453120a6978453210a6987541320a6987543120a6987543210⟩) (.leaf ⟨[577,290,280,168,148,100,82,49,15],578,578,[[148,290,577,2056,5120],[15,4160,768,3072,896],[129,1536,6144,1538,1540,1544,1552,1568,1792],[82,4100,544,1153,1281,1408],[49,130,2052,1088,4608,1096,1344],[100,280,1026,2560,1154],[168,2049,4098,528,1280,1284],[4097,72,1056,640,2304,642],[257,516,4104,1040,2176],[2050,1152,4352,1216,1664],[1028,520,4112,2112,384],[514,1032,2080,320,4224],[1025,260,2064,4128,192,772]],0x0⟩))
private def part85 : BTree Row := (.node (.leaf ⟨[608,336,193,49,15],609,609,[[15,1152,4352,1168,1184,1664],[608,1025,4098,20,2056,384],[49,2112,768,5120,770,772,776,896],[4160,1280,2560,1281,1282,1284,1288,1312,1408],[34,68,2176,1536,1537,1544,1552,1792],[1026,36,24,4224,2304,1538],[336,514,136,1056,6144],[257,2052,72,1040,160,4608],[513,130,260,1032,2064,4128],[193,2050,516,40,4112,1540],[66,132,4104,528,288,3072],[2049,18,4100,264,1088,640],[4097,258,1028,520,144,2080]],0x6a9458713206a9458731206a9458732106a9548713206a9548731206a95487321069a8745132069a8745312069a874532106a9875413206a9875431206a987543210a7698543210a8976453210a6945781320a6945783120a6945783210⟩) (.leaf ⟨[584,290,280,168,148,100,82,49,15],585,585,[[148,290,584,3072],[15,2112,640,5120,896],[49,2050,4608,1216,1344,1408],[1536,6144,1537,1538,1540,1552,1568,1664,1792],[2049,514,4160,1280,642,1284],[4097,2080,1152,768,772,1154],[82,168,1025,4352,2560],[100,280,513,1026,4224],[130,4100,544,1088,2304],[65,2052,4104,528,1056,384],[129,1028,2064,4128,320],[257,4098,516,2056,1040,192],[260,1032,4112,2176]],0x9a6875413209a8674512309a876543210a9687541320a9867451230⟩))
private def part86 : BTree Row := (.leaf ⟨[672,336,193,49,15],673,673,[[15,336,672,5120],[132,40,2304,1536,1537,1538,1552,1600],[2064,4160,1280,1281,1282,1284,1288,1312,1408],[4128,768,3072,769,770,772,776],[2049,514,36,136,1040,4352],[49,4098,260,1032,576,2176],[1026,4100,520,144,288,2112],[4097,18,516,2056,1088,384],[193,258,2052,4104,528,1056],[513,130,1028,264,96,6144],[257,2050,68,24,1152,4608],[1025,34,20,72,4224,2560],[66,4112,2080,1540,1544,1792]],0x8a94576321069a4578132069a4578312069a457832108a9764532106a9548713206a9548731206a95487321069a7845132069a7845312069a784532106a9875413206a9875431206a987543210⟩)
private def part87 : BTree Row := (.leaf ⟨[416,336,194,49,15],417,417,[[15,336,1536,6144,1568,1664],[2049,4098,1540,1544,1552,1600,1792],[1028,24,96,4224,2560,1284],[4097,514,68,40,1152,2304,1168],[4112,1056,2176,768,772,776,1120],[194,513,260,2056,1040],[257,2050,36,72,528,5120,656],[49,1026,2052,264,4160,640],[1025,34,132,520,2112,4352],[129,20,1032,4128,576,1288],[4100,136,2064,544,1280,608],[416,65,18,4608,3072],[258,516,4104,144,2080,1088]],0x76a5498320176a985432107a6549832017a6985432106a9457813026a9457831025a9467832106a9548713026a9548731025a9648732106a9784513206a9784531205a9784632016a9875413206a9875431205a987643201a7654983201a7698543210a6945781302a6945783102a5946783210a6954871302a6954873102a5964873210a6978451320a6978453120a5978463201a6987541320a6987543120a5987643201⟩)
private def part88 : BTree Row := (.leaf ⟨[608,336,194,49,15],609,609,[[15,1040,4128,768,896],[4097,2050,516,72,1152,1168,1184,1408],[336,129,2052,4104,1056],[49,194,6144,1288,1544,1792],[65,18,4224,1280,2560,1284,1312],[1026,20,40,4160,640,2304],[34,2056,4352,1536,1540,1552,1664],[68,1032,2064,384,4608],[1025,4098,132,264,528,2080],[257,36,520,4112,1088,2176],[513,258,1028,24,160,2112],[608,2049,260,144,5120],[514,4100,136,288,3072]],0x76a5489320176a984532107a6549832017a6985432106a9458713026a9458731025a9468732106a9548713026a9548731025a96487321069a8745132069a8745312059a874632016a9875413206a9875431205a987643201a7698541320a7698543120a5476983201a7698543210a8976453210a6945781302a6945783102a5946783210⟩)
private def part89 : BTree Row := (.leaf ⟨[672,336,194,49,15],673,673,[[15,336,672,5120],[4097,34,2304,1536,1540,1544,1552,1600],[65,2064,1280,4608,1284,1288,1312,1408],[49,194,768,3072,772,776],[129,2050,68,40,1040,4352],[513,18,4100,1032,288,2176],[260,520,96,1152,6144],[1026,516,2056,4128,384],[1025,258,2052,4104,144,576],[257,36,24,1088,4224,2560],[2049,132,264,528,1056,4160],[4098,20,72,2080,1792],[514,1028,136,4112,2112]],0x76a4589320176a894532107a6549832017a6985432108a94576320169a4578130269a4578310259a467832108a9764532106a9548713026a9548731025a96487321069a7845132069a7845312059a784632016a9875413206a9875431205a987643201a7654983201a7698543210⟩)
private def part90 : BTree Row := (.leaf ⟨[162,148,100,82,49,15],163,777,[[15,2176,768,5120,784,800,832],[513,258,1028,40,2064,192],[49,1026,516,72,4224,2304],[65,2056,1040,4128,384,896],[82,288,1152,4608,1153,1160],[148,2049,264,544,4160,1288],[4097,2050,1032,320,640,1048,1064],[162,1025,2052,24,576,4352],[4104,1280,2560,1281,1282,1284,1296,1312,1344,1408],[129,260,520,4112,1056,2112],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[100,257,4098,136,528,3072],[514,4100,272,2080,1088,1089,1096,1216]],0xc1a9876453120000000000c0000000000bfa8976543210a8967453210a8967453210a8976543210a8976543210a8967453210a8976543210000000000bea9867453210a9867453210000000000bd000000000bca9867453210000000000bb000000000ba000000000b9⟩)
private def part91 : BTree Row := (.leaf ⟨[168,148,100,82,49,15],169,773,[[65,768,5120,776,784,800,896],[82,168,513,4352,3072],[258,4112,544,1088,2176,1089,1096],[1280,6144,1281,1282,1284,1288,1296,1312,1344,1408,1792],[4098,2304,1536,1537,1540,1544,1552,1568,1600,1664],[2049,34,516,1032,4160,384,1048],[4100,520,2064,288,1152,1153,1154,1216],[148,4097,2056,1056,576,832,1058],[15,1040,2080,320,640],[100,257,1026,24,4224,2560],[1025,130,260,4104,528,2112],[49,2050,1028,264,192,4608],[129,514,2052,72,272,4128,1538]],0xc8000000000c7000000000c6a8976543210a8967451230a8967451230a8976543210a8976543210a8967451230a8976543210000000000c5a9867451230a9867451230000000000c4000000000c3a9867451230000000000c2a9875643201⟩)
private def part92 : BTree Row := (.leaf ⟨[280,148,100,82,49,15],281,801,[[15,2080,4160,640,896,1664],[148,65,1056,2560,1058,1064],[4104,1280,1281,1282,1284,1312,1344,1408,1792],[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[2050,260,4112,544,1088,1089,1096,1216],[1025,34,136,768,6144,832],[280,513,130,1028,4128,2112],[82,129,4100,520,288,3072],[2052,320,1152,4608,1153,1154,1160,1184],[100,4097,514,1032,2064,384],[2049,1026,40,528,192,4352],[257,4098,2056,1040,160,576],[49,258,516,72,2176,5120]],0xd2000000000d1a9875643201000000000d0a9875643201000000000cf000000000cea9875643201000000000cda9875643201a9875643201000000000cc000000000cba9875643201000000000caa9875643201000000000c9a9685741302a9687541320⟩)
private def part93 : BTree Row := (.leaf ⟨[290,148,100,82,49,15],291,777,[[15,2080,768,5120,784,832,896],[290,129,516,72,4112,3072],[4098,40,1280,2560,1281,1284,1296,1344,1408],[4224,1536,1537,1538,1540,1544,1552,1568,1600,1792],[148,544,1088,2304,1089,1096],[260,2064,4160,1152,1153,1154,1160,1184,1664],[100,4097,2050,264,1040,640],[82,2049,4100,520,1056,384],[49,514,1028,4104,320,2176],[513,2056,272,4128,192,1216],[65,130,2052,1032,4608,1288],[1025,136,528,2112,4352],[257,1026,24,160,576,6144]],0x8a7964531208a976543210a9786453120a9786453120a9786453120000000000dc000000000db000000000da000000000d9000000000d8000000000d7000000000d6a8796453120a8976543210000000000d5000000000d4000000000d3a9785463021a9785463021⟩)
private def part94 : BTree Row := (.leaf ⟨[296,148,100,82,49,15],297,673,[[15,272,2080,576,5120,704],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[65,34,1028,4112,640,2304],[2056,160,1280,4608,1281,1282,1284,1296,1344],[1032,4128,2176,768,769,770,772,784,832],[516,2064,4160,1152,1153,1154,1160,1184,1408],[100,2049,130,520,1040,4352],[49,4098,2052,1088,384,896,1096],[4097,514,260,136,1056,2112],[82,296,513,4224,3072],[257,2050,4104,528,192,1216],[148,1025,258,72,2560],[129,1026,4100,24,544,320]],0x8a9756432017a8964531208a976543210000000000e4000000000e3000000000e2000000000e1000000000e0a8975643201a7896453120a8976543210000000000df000000000de000000000dda9784563012⟩)
private def part95 : BTree Row := (.leaf ⟨[385,148,100,82,49,15],386,649,[[2112,4352,1536,1537,1538,1540,1544,1552,1568,1664],[100,1025,514,136,4112,2304],[4097,2056,544,1280,672,1282,1284,1296,1344],[258,4100,24,2080,1088,1216,1600],[2049,4224,768,770,772,776,784,800,832,1792],[130,1028,72,272,4128,2560],[513,2050,4104,1040,160,320],[82,520,288,2176,5120],[260,2064,576,1152,1154,1160,1184],[15,1056,640,6144,704,1312],[148,65,34,264,4608,3072],[385,1026,2052,40,528,4160],[49,4098,516,1032,192,1288]],0x8a9756432018a9756432018a9765432108a9765432108a976543210000000000e6000000000e5a8975643201a8975643201a8976543210a8976543210a8976543210⟩)
private def part96 : BTree Row := (.leaf ⟨[392,148,100,82,49,15],393,393,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[4097,1026,24,288,192,2560],[528,2080,4224,1280,1281,1282,1284,1344],[4104,1088,2176,768,769,770,772,784,800],[100,392,513,2050,5120],[257,514,2056,1040,160,4160],[15,272,4128,576,704,1296],[49,130,4100,320,3072,832],[82,129,2052,520,1056,1312],[65,4098,260,1032,2064,544,672],[34,1028,72,4112,640,2304],[148,1025,258,40,2112,4608],[2049,516,1152,4352,1184,1216]],0x8a9756432018a9765432108a9756432018a9756432018a9765432108a9765432108a976543210a8975643201a8976543210a8975643201a8975643201a8976543210a8976543210a8976543210⟩)
private def part97 : BTree Row := (.leaf ⟨[416,148,100,82,49,15],417,417,[[15,416,1536,6144,1552,1600],[2064,4160,1537,1538,1540,1544,1568,1664,1792],[2176,1280,4608,1281,1282,1284,1288,1296,1344],[2080,192,768,5120,769,770,772,776,784],[49,1028,2056,576,704,832],[82,2052,1032,640,4352],[148,513,34,4104,320,3072],[257,2050,4100,520,1088,1216],[100,4097,258,24,1152,2560],[2049,4098,516,136,272,1056],[1025,130,260,72,4112,544],[129,1026,264,528,4128,2112],[65,514,40,1040,4224,2304]],0x8a9765432108a9756432018a9765432108a9756432018a9756432018a9765432108a9765432108a976543210a8976543210a8975643201a8976543210a8975643201a8975643201a8976543210a8976543210a8976543210⟩)
private def part98 : BTree Row := (.leaf ⟨[769,148,100,82,49,15],770,770,[[82,769,40,4224,3072],[15,4112,640,2304,1664],[100,2050,4104,528,1152,1408],[2176,1280,4608,1282,1284,1288,1296,1312,1344],[129,2112,4352,1536,1538,1540,1544,1552,1568],[148,264,1056,4160,2560],[1025,4098,520,2080,384],[49,258,2052,1032,576],[2049,4100,136,288,1088,1600],[4097,130,2056,1040,544,320],[1026,516,72,272,160,6144],[65,514,1028,2064,4128],[34,260,24,192,5120]],0x8a9756432018a9765432108a9765432108a9756432018a9765432108a9756432018a9756432018a9765432108a9765432108a976543210⟩)
private def part99 : BTree Row := (.leaf ⟨[772,148,100,82,49,15],773,773,[[82,264,544,4224,3072],[15,272,2080,4160,1152,1664],[49,772,72,2176,5120],[148,513,258,4104,1056,2112],[100,1025,520,4112,384],[34,136,528,320,6144,1344],[65,4098,2056,1040,160,1296,1552],[257,1028,40,2064,640],[1026,24,192,4352,2560],[2049,130,1032,288,4608],[129,2050,4100,1536,1544,1568,1600],[4097,2052,576,1280,1288,1312,1408],[514,4128,1088,2304]],0x98a7564320198a765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432108a9756432017a9846531028a9765432107a9864531208a976543210⟩)
private def part100 : BTree Row := (.leaf ⟨[776,148,100,82,49,15],777,777,[[776,65,4224,3072],[15,528,2080,4160,1152,1408],[148,2050,1280,4608,1312,1344],[130,4104,2304,1536,1552,1568,1600],[49,72,384,2560,5120],[100,1040,640,6144,1296],[34,1032,576,2176,4352],[1025,2052,136,4112,544,320],[4097,1026,516,2056,288,192],[129,514,4100,272,1056,2112],[257,4098,1028,2064,160],[513,258,24,4128,1088],[82,2049,260,40,1664]],0x98a7654321098a7564320198a765432109a8765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432108a9756432018a9756432018a9765432108a9765432108a976543210⟩)
private def part101 : BTree Row := (.leaf ⟨[784,148,100,82,49,15],785,785,[[15,784,4224,3072],[100,24,1152,6144,1408,1664],[49,516,4104,1088,2176,1344],[82,2049,260,136,1056,1568],[148,65,34,520,2304,5120],[1032,2080,384,4608],[1025,72,160,4352,2560],[1026,264,4128,2112,640],[257,4098,2056,1040,544,192],[4097,130,1028,2064,288,576],[129,258,2052,40,4112,1536,1600],[514,4160,1280,1312],[513,2050,4100,320]],0x98a7654321098a7654321098a7564320198a765432109a8765432109a8765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432108a9756432018a9756432018a9765432108a9765432108a976543210⟩)
private def part102 : BTree Row := (.leaf ⟨[800,148,100,82,49,15],801,801,[[15,800,4224,3072],[82,4097,260,40,1152,1664],[148,4098,2056,1088,1344,1600],[100,24,640,2304,5120],[49,1032,320,2176,4608],[1056,192,4352,2560],[520,2080,4160,384,1408],[1025,130,4100,264,528,2112],[257,2050,136,4112,1536],[129,34,4104,2064,576,1280],[513,1026,2052,72,272,160],[2049,514,1028,4128],[65,258,516,1040,6144]],0x98a7654321098a7654321098a7654321098a7564320198a765432109a8765432109a8765432109a8765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432108a9756432018a9756432018a9765432107a9864531208a976543210⟩)
private def part103 : BTree Row := (.leaf ⟨[896,148,100,82,49,15],897,897,[[15,896,1056,6144],[82,2052,136,288,4608],[49,520,192,2304,5120],[100,130,2056,4352,1536],[148,65,34,4104,1280,2560],[514,1032,4128,320,2176],[513,264,2080,1088,4224],[4097,272,544,2112,1152],[257,2050,516,1040,160,4160],[1025,4098,260,40,2064,576],[2049,1026,72,4112],[129,258,1028,528],[4100,24,3072]],0x98a7564320198a7654321098a7654321098a7654321098a7654321098a7564320198a765432109a8756432019a8765432109a8765432109a8765432109a8765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432108a9756432018a9756432018a9765432108a9765432108a976543210⟩)
private def part104 : BTree Row := (.leaf ⟨[296,152,100,82,49,15],297,673,[[100,2049,514,1032,272,4224],[2112,4352,1536,1537,1538,1540,1544,1552,1568,1664],[72,160,1280,4608,1281,1282,1284,1296],[82,257,1028,520,4128,2176],[1088,768,6144,769,770,772,784,896,1096],[4112,1152,2560,1153,1154,1156,1184,1216,1408],[65,34,516,2064,384,5120],[15,1040,544,192,2304],[49,130,4100,2056,832,1344,1600,1792],[4097,1026,132,528,2080,320],[129,258,20,4104,576,3072],[152,513,2050,260,1056,4160],[296,1025,4098,2052,640,704]],0x7a9846531027a8964531207a986543210000000000ee000000000ed000000000ec000000000eb000000000eaa7984653102a7896453120a7986543210000000000e9a9786453120000000000e8000000000e7a9784563012⟩)
private def part105 : BTree Row := (.leaf ⟨[385,152,100,82,49,15],386,643,[[72,528,4128,1152,2304,1154,1156],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[544,4224,1280,1282,1284,1288,1296,1344],[2050,516,40,272,1088,1216],[1025,4160,2176,768,770,772,776,784,800],[15,2064,160,576,5120,832],[152,65,34,1028,4352,2560],[100,385,1026,2056,4608],[4097,258,2052,1040,640,672,704],[82,2049,132,4104,288,644,1312],[49,130,4100,520,320,3072],[513,4098,20,264,1056,2112,1184],[514,260,1032,4112,2080,192]],0x8a9756432017a9846531028a9765432107a9864531207a986543210000000000efa8975643201a7984653102a8976543210a7986453120a7986543210⟩)
private def part106 : BTree Row := (.leaf ⟨[388,152,100,82,49,15],389,389,[[2080,4160,1536,1537,1538,1540,1544,1552,1664,1792],[1025,516,40,272,192,6144],[15,528,4128,1088,2176,1344],[4224,768,3072,769,770,776,784,800,832],[82,1028,4104,544,2304,672],[4097,258,20,1152,2560,1184,1216],[513,1026,2056,4112,160,320],[152,257,4098,2052,1056,1568],[49,2050,264,576,704,1600],[100,2049,130,520,1040,4352],[129,514,72,288,5120],[4100,2112,640,1280,1281,1282,1288,1296,1312],[388,65,34,1032,2064,4608]],0x8a9756432018a9765432108a9756432017a9846531028a9765432107a9864531207a986543210a8975643201a8976543210a8975643201a7984653102a8976543210a7986453120a7986543210⟩)
private def part107 : BTree Row := (.leaf ⟨[416,152,100,82,49,15],417,417,[[15,4112,2080,832,1344,1600,1792],[4160,2304,1536,1537,1538,1540,1544,1552,1568,1664],[152,4097,514,2052,1056,320],[576,1280,6144,704,1281,1282,1284,1288,1296],[4128,1152,768,769,770,772,776,784,1216],[82,257,132,4608,3072],[100,130,1032,272,2560],[129,2050,1028,72,544,4352],[2049,258,20,4104,1088,640],[1025,4098,260,40,528,2176],[49,1026,516,264,2112,4224],[416,65,520,2064,5120],[513,34,4100,2056,1040,192]],0x8a9765432108a9756432018a9765432108a9756432017a9846531028a9765432107a9864531207a986543210a8976543210a8975643201a8976543210a8975643201a7984653102a8976543210a7986453120a7986543210⟩)
private def part108 : BTree Row := (.leaf ⟨[769,152,100,82,49,15],770,770,[[152,769,34,3072],[15,640,2304,5120],[82,260,4104,2080,1152,1664],[49,4098,2052,1088,1344,1600],[20,520,1056,2112,4224,1312],[65,2050,516,40,4112,384,1408],[160,4160,1280,2560,1282,1284,1288,1296],[2049,192,4352,1536,1538,1540,1544,1552,1568],[132,1032,288,576,6144],[130,4100,2056,1040,544,320],[129,514,1028,72,272,4128],[100,4097,1026,264,528,2176],[1025,258,2064,4608]],0x8a9756432018a9765432108a9765432108a9756432018a9765432108a9756432017a9846531028a9765432107a9864531207a986543210⟩)
private def part109 : BTree Row := (.leaf ⟨[772,152,100,82,49,15],773,773,[[152,772,4128,3072],[15,2080,4160,1152,1408,1664],[82,257,40,640,5120],[258,72,4112,544,2176,1568],[49,2056,1088,4224,1344,1600],[100,2049,130,4352,1536,1544,1552],[2112,1280,4608,1288,1296,1312],[1025,34,20,4104,384,2560],[129,1028,520,288,6144],[4098,264,2064,1056,576],[4097,514,2052,1032,272,192],[513,2050,132,1040,320],[65,1026,4100,528,160,2304]],0x98a7564320198a765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432107a9846531027a9846531027a9864531207a9864531207a986543210⟩)
private def part110 : BTree Row := (.leaf ⟨[776,152,100,82,49,15],777,777,[[100,776,129,4098,3072],[15,2080,4160,1152,1408,1664],[152,2050,1280,4608,1312,1344],[130,4100,2056,1536,1552,1568,1600],[82,40,384,2560,5120],[49,1028,2112,640,4352],[272,4128,576,2176,1296],[1025,132,544,320,6144],[4097,1026,2052,528,288,192],[65,514,4104,1040,2304],[257,516,1032,4112,160],[513,34,260,2064,1088],[2049,258,20,72,1056,4224]],0x98a7654321098a7564320198a765432109a8765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432108a9756432017a9846531028a9765432107a9864531207a986543210⟩)
private def part111 : BTree Row := (.leaf ⟨[784,152,100,82,49,15],785,785,[[15,784,4224,3072],[100,258,1152,6144,1664],[152,4098,516,2080,1088,1344],[82,4104,1056,2176,1312,1568],[49,72,640,2304,5120],[1025,34,20,2112,384,4608],[65,1032,160,4352,2560],[257,2050,1028,520,4128,192],[4097,132,2056,288,576,1600],[130,2052,264,1040,544,4160],[129,4100,40,2064,320,1536],[2049,514,4112,1280,1408],[513,1026,260]],0x98a7654321098a7654321098a7564320198a765432109a8765432109a8765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432108a9756432017a9846531028a9765432107a9864531207a986543210⟩)
private def part112 : BTree Row := (.leaf ⟨[800,152,100,82,49,15],801,801,[[15,800,4224,3072],[82,4097,40,1152,1408,1664],[152,4100,2080,1088,1344,1600],[100,640,2304,5120],[49,1032,320,2176,4608],[20,1056,192,4352,2560],[2050,520,1040,4160,384],[1025,130,516,264,4128,2112],[257,4098,1028,2056,160,576],[2049,34,132,4104,272,1536],[129,514,2052,72,4112,1280],[513,1026,260,2064],[65,258,528,6144]],0x98a7654321098a7654321098a7654321098a7564320198a765432109a8765432109a8765432109a8765432109a8756432019a8765432108a9756432018a9765432108a9765432108a9756432018a9765432108a9756432017a9846531027a9864531207a9864531207a986543210⟩)
private def part113 : BTree Row := (.leaf ⟨[642,385,100,82,49,15],643,643,[[4097,2056,144,1280,1282,1284,1312,1344,1792],[100,385,24,2560,5120],[258,1536,6144,1537,1540,1544,1552,1568,1600],[49,642,1028,264,4160],[15,4224,768,3072,784,800,832],[513,4098,2080,320,1152,1156,1160,1168],[132,520,1040,4128,2112,776],[2049,20,544,1088,4352,1216],[82,516,4104,1056,2304,1184],[65,2050,4100,1032,528,160,1288],[34,72,272,2176,4608,1296],[1025,2052,136,4112,288,576],[1026,260,40,2064,192,772]],0x79a8465310279a846531027a9864531207a9864531207a9865432107a986543210⟩)
private def part114 : BTree Row := (.leaf ⟨[648,385,100,82,49,15],649,649,[[2049,4100,24,192,1280,1312,1792],[82,385,40,2560,5120],[100,130,1032,2064,4608,1288],[2176,4352,1536,1537,1538,1540,1552,1568,1600],[4097,260,544,2112,1152,1168],[15,4224,768,3072,784,800,832],[49,648,4098,1028,2304],[34,132,1040,4160,1296],[2052,528,4128,320,1344],[1025,258,4104,144,2080,576],[514,20,2056,288,1088,1216],[65,2050,516,264,4112,1056,1184],[513,1026,72,272,160,6144]],0x9a7864531209a7865432109a8764531209a8765432107a9846531027a9846531027a9864531207a9864531207a9865432107a986543210a9786453120a9786543210⟩)
private def part115 : BTree Row := (.leaf ⟨[656,385,100,82,49,15],657,657,[[100,656,4352,3072],[2049,4098,72,160,1280,1296,1792],[24,1152,2304,4608,1184,1216],[385,4112,1536,1538,1540,1544,1568,1600],[20,40,320,4224,2560,1344],[15,2176,768,5120,800,832],[82,1025,4100,264,2080,1537],[49,258,132,1032,576,6144],[4097,2050,520,1056,192,1312],[130,1028,4104,272,544,2112],[65,1026,516,2056,288],[514,260,136,2064,4128,1088],[513,34,2052,1040,4160]],0x9a7865432109a7864531209a7865432109a8765432109a8764531209a8765432107a9846531027a9846531027a9864531207a9864531207a9865432107a986543210a9786543210a9786453120a9786543210⟩)
private def part116 : BTree Row := (.leaf ⟨[704,385,100,82,49,15],705,705,[[15,704,4352,3072],[49,136,1280,6144,1344,1792],[385,4100,2112,1536,1544,1552,1568],[82,132,288,2560,5120],[100,24,1152,2304,4608],[1025,130,264,2064,4128,1537],[65,1032,4112,2080,768],[258,1028,2056,528,4224],[34,520,272,4160,2176],[2049,514,260,4104,1040,160],[4097,2050,516,72,144,1056],[4098,2052,544,1088],[513,1026,20,40,320]],0x87a9456301287a946531029a7864531209a7865432109a7865432109a7864531209a7865432109a8764531209a8765432109a8765432108a9754630218a9756432017a9846531027a9846531027a9864531207a9864531207a9865432107a986543210a9786453120a9786543210a9786543210a8795463021a8795643201⟩)
private def part117 : BTree Row := (.leaf ⟨[656,392,100,82,49,15],657,657,[[100,4097,130,1032,2304,1544],[392,20,1536,6144,1568,1600],[49,2112,4224,768,1792],[15,2176,1280,4608,1296,1312,1344],[24,1152,4352,2560,1184,1216],[4104,160,576,3072,832],[82,1025,2052,520,4128],[129,1026,72,2064,288,800],[2050,1028,4112,544,320],[257,514,132,1040,2080,4160],[513,258,4100,40,1088],[2049,34,516,272,192,5120],[656,65,4098,260,2056,1056]],0x87a9546302187a9564320187a965432108a7954630218a7956432018a7965432108a9754630218a9756432018a9765432107a9846531027a9846531027a9864531207a9864531207a9865432107a986543210a8795463021a8795643201a8796543210⟩)
private def part118 : BTree Row := (.leaf ⟨[280,224,148,82,49,15],281,771,[[15,224,528,2304,5120],[2049,1026,68,4104,768,800,896],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[2056,1280,4608,1281,1282,1284,1312,1344,1408],[257,34,1028,520,2112,4224],[260,2064,4128,576,1152,1153,1154,1160],[2050,136,544,1088,4352,1089,1092],[65,4112,1056,384,2560,1058,1060,1064],[4097,130,516,1040,2080,772],[82,513,4100,1032,288,2176],[280,129,514,36,4160,3072],[148,1025,4098,40,320,832],[49,258,2052,72,640,1096]],0xa9875643201000000000f2a9857643021a9856743012a9857643021a9875643201a9865743102a9875643201000000000f1a9867543120000000000f0a9657841023a9658741032a9675841203a9685741302a9678541230a9687541320⟩)
private def part119 : BTree Row := (.leaf ⟨[290,224,148,82,49,15],291,649,[[15,224,1040,4352,2560],[40,528,1088,384,6144,1089,1092],[4224,1536,1537,1538,1540,1544,1552,1568,1600,1792],[1026,2056,4128,768,769,772,784,832,896],[4098,2080,576,1280,1281,1284,1288,1296,1408],[4097,36,272,2112,1152,1154,1160,1664],[49,514,260,136,4160,3072],[82,2049,4100,264,1056,640],[513,130,2052,4104,320,1344],[290,129,516,72,2064,5120],[148,257,2050,1032,4608,1064,1096],[1025,68,24,544,2304,1153],[65,1028,520,4112,2176,776,1060]],0x8a976543210000000000fd000000000fca8957643021000000000fb000000000fa000000000f9000000000f8000000000f7a8976543210000000000f6a9857643021000000000f5000000000f4000000000f3⟩)
private def part120 : BTree Row := (.leaf ⟨[296,224,148,82,49,15],297,297,[[15,1056,2112,384,1568],[2080,4352,1536,1537,1538,1540,1544,1552,1600,1664],[72,544,1280,6144,1281,1282,1284,1296,1408],[4104,2176,768,769,770,772,784,832,1792],[49,1026,68,136,2304,4608],[4097,130,36,1032,272,576],[129,514,2052,24,320,5120],[148,513,2050,4128,1088,1096,1344],[65,34,1028,2056,4112,640,896],[224,257,4098,1040,2560],[2049,260,528,4160,1152,1160],[1025,258,4100,520,2064,584,648],[82,296,516,4224,3072]],0x8a9567430128a9576430218a9657431028a9756432018a9675431208a9765432108a976543210a8956743012a8957643021a8965743102a8975643201a8967543120a8976543210a8976543210a9856743012a9857643021a9865743102a9875643201⟩)
private def part121 : BTree Row := (.leaf ⟨[769,224,148,82,49,15],770,770,[[224,769,1028,4104,2064],[68,544,2304,5120],[2056,4352,1536,1538,1540,1552,1568,1600,1664],[2049,1280,4608,1282,1284,1288,1296,1312,1344,1408],[82,264,1056,4224,2560],[148,34,520,320,6144,1544],[49,2050,4100,1032,576,384],[15,4112,288,1088,640],[4097,258,72,528,2080,1152],[1025,514,2052,136,272,4160],[65,1026,260,40,2176],[130,516,1040,4128,2112],[129,4098,36,24,3072]],0x8a9576430218a9567430128a9576430218a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210⟩)
private def part122 : BTree Row := (.leaf ⟨[776,224,148,82,49,15],777,777,[[224,776,4112,3072],[15,1280,4608,1296,1312,1344,1408],[4098,2304,1536,1552,1568,1600,1664],[82,136,288,2560,5120],[49,4100,1032,576,2176],[148,1025,544,320,6144],[514,1028,24,2080,4160,384],[257,1026,4128,2112,640],[513,68,2056,272,1056,4224],[129,2050,260,40,528,1088],[4097,258,516,72,2064,1152],[65,34,2052,1040,4352],[2049,130,36,4104]],0x98a5764302198a7564320198a765432109a8576430219a8756432019a8765432108a9576430218a9567430128a9576430218a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210⟩)
private def part123 : BTree Row := (.leaf ⟨[784,224,148,82,49,15],785,785,[[15,224,784,3072],[82,516,40,1152,6144,1408],[49,258,4104,1088,2176,1600],[148,2056,1056,4160,1312,1568],[130,72,544,2304,5120],[65,1032,2080,384,4608],[1025,34,68,136,4352,2560],[1028,520,288,2112,4224],[129,1026,2052,264,4128,576],[4097,2050,36,1040,320,640],[257,4100,2064,1536,1664],[2049,514,4112,1280,1344],[513,4098,260,24]],0x98a7654321098a5764302198a7564320198a765432109a8765432109a8576430219a8756432019a8765432108a9576430218a9567430128a9576430218a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210⟩)
private def part124 : BTree Row := (.leaf ⟨[800,224,148,82,49,15],801,801,[[15,800,2064,4224],[224,520,2304,5120],[148,40,1088,6144,1344,1600],[82,4100,2056,1152,1408,1664],[49,1032,320,2176,4608],[130,72,1056,4352,2560],[1025,2050,36,264,4160,640],[2049,514,1028,4104,384],[257,34,2052,136,4112,1536],[129,4098,24,2080,576,1280],[513,260,1040,4128,2112],[65,1026,516,272],[4097,258,68,528,3072]],0x98a7654321098a7654321098a5764302198a7564320198a765432109a8765432109a8765432109a8576430219a8756432019a8765432108a9576430218a9567430128a9576430218a9756432018a9657431028a9756432018a9765432108a9675431208a9765432108a976543210⟩)
private def part125 : BTree Row := (.leaf ⟨[546,280,148,82,49,15],547,770,[[15,96,640,2304,5120],[148,65,258,520,4128,3072],[2080,4352,1536,1537,1540,1544,1552,1600,1664],[2056,4112,192,1280,1281,1282,1284,1312,1792],[280,129,36,576,6144,1060],[4100,528,2112,1152,1153,1154,1160,1184,1408],[2050,1088,4608,1089,1092,1096,1120,1216,1344],[257,130,68,1056,2560,1064],[82,4097,1028,40,384,896],[546,2049,260,72,1040,4224],[513,1026,2052,4104,160,320],[49,4098,1032,2176,768,772,832],[1025,516,136,2064,288,4160]],0xa95876403210000000010100000000100a9857643021a9786542310000000000ff000000000fe⟩)
private def part126 : BTree Row := (.leaf ⟨[608,280,148,82,49,15],609,609,[[15,608,1040,2176,4352],[34,68,2056,768,5120,896],[1152,6144,1184,1216,1408,1664],[148,2050,4104,1280,1312,1344,1792],[65,4224,2304,1536,1538,1540,1544,1552],[280,2049,1056,192,4608],[4128,1088,384,2560],[82,1025,4100,2080,640],[4097,1026,516,136,288,2112],[49,130,1028,520,320],[257,514,36,1032,2064,4160],[513,258,2052,72,4112,160,1537],[129,4098,260,40,528,3072]],0x9a5687401329a5867403129a5876403219a6587410329a8567430129a8576430219a6857413029a8657431029a8756432019a6875413209a8675431209a876543210a9568740132a9586740312a9587640321a9658741032a9856743012a9857643021⟩)
private def part127 : BTree Row := (.leaf ⟨[321,290,148,82,49,15],322,773,[[4098,1028,136,272,96,2560],[15,528,2112,384,5120],[1026,36,2056,4160,768,784,896],[2080,4224,1536,1537,1538,1540,1544,1552,1600,1792],[148,321,4104,544,1568],[49,514,4100,1032,2304,1096,1160],[2052,24,1152,1153,1154,1184,1216,1408,1664],[2049,130,1056,576,4352,1060,1064],[82,129,260,40,4608,3072],[68,520,1040,160,6144,776],[4097,264,2064,1088,640,1092,1120],[513,2050,4128,192,1280,1284,1288,1296],[290,1025,516,72,4112,2176]],0x8a97654321000000000109a98756432010000000010800000000107a98756432010000000010600000000105a9875643201a98756432010000000010400000000103a897654321000000000102⟩)
private def part128 : BTree Row := (.leaf ⟨[324,290,148,82,49,15],325,770,[[15,4112,96,768,3072,896],[290,129,1028,4104,2064,576],[514,4100,160,2112,1280,1281,1288,1296],[2056,1536,1537,1538,1540,1552,1568,1600,1664,1792],[324,2049,4098,136,1040,544],[4097,2050,1032,272,192,784,1064],[2052,1152,4608,1153,1154,1160,1184,1216,1408],[513,24,1056,384,6144,1060,1120],[257,72,2080,640,5120],[148,65,1026,264,4128,2560],[82,1025,516,40,2176,4352],[36,528,1088,4224,2304,1089,1096],[49,130,520,4160,776,1544]],0x8a976543210000000001160000000011500000000114000000001130000000011200000000111000000001100000000010f0000000010e0000000010d0000000010ca89765432100000000010b0000000010a⟩)
private def part129 : BTree Row := (.leaf ⟨[328,290,148,82,49,15],329,581,[[4160,1536,1537,1538,1540,1544,1552,1568,1664,1792],[513,2050,4104,96,1280,1284,1296,1408],[2052,272,1152,4608,1153,1154,1160,1184,1216],[1025,130,68,40,768,6144,784],[129,514,24,1056,2304,1060,1120],[148,257,4098,2056,576,608,1600],[36,4112,640,3072,641,642,648,704,896],[82,2049,4100,1032,544,384],[49,328,1028,4224,2560],[290,4097,520,1088,2176,1092],[15,1040,160,2112,4352,672],[1026,516,2064,4128,192,772],[65,260,136,528,2080,5120]],0x7a4956803127a5948603127a6984523107a986542310a749568031200000000118a7594860312a769845231000000000117a7986542310a9857643021⟩)
private def part130 : BTree Row := (.leaf ⟨[392,290,148,82,49,15],393,642,[[1025,68,40,4352,2560,1153],[15,272,544,2112,5120,672],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[4097,260,24,2080,192,704,1284],[392,513,4098,2052,1040,96],[82,129,516,1032,4128,2304],[4104,1152,768,769,772,784,1154,1184,1216],[36,2056,4160,640,1280,642,1281,1296],[2049,130,4112,1056,576,832,1060,1064],[257,514,1028,72,2064,160],[148,290,65,4608,3072],[49,1026,4100,520,320,2176],[2050,528,1088,4224,1089,1092,1096,1120,1344]],0x8a976543210a67498520310000000011e0000000011d0000000011c0000000011b0000000011a00000000119a8976543210⟩)
private def part131 : BTree Row := (.leaf ⟨[448,290,148,82,49,15],449,642,[[15,448,528,4128,3072],[290,1025,2052,136,4112,648,1089],[129,4098,520,2064,1088,776,1092,1120],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[2050,516,160,4160,1280,1281,1288,1296],[4100,24,576,1152,2304,1153,1154,1184],[514,36,72,1040,2176,4352],[49,1028,264,2112,640,642],[65,130,272,1056,4608,1060,1064],[257,1026,68,40,4224,2560],[4097,1032,2080,768,772,784,1096,1160],[148,513,2056,96,5120,769],[82,2049,260,4104,544,672,1284]],0x8a9765432100000000012500000000124000000001230000000012200000000121000000001200000000011fa8976543210⟩)
private def part132 : BTree Row := (.leaf ⟨[548,290,148,82,49,15],549,549,[[15,272,96,640,5120],[82,548,1032,2304,1160],[513,260,72,1040,2080,4224],[2049,130,4100,264,528,1056,1120],[514,1088,6144,1089,1092,1096,1216,1344],[129,4128,2112,1280,1284,1288,1296,1792],[49,1026,2052,4104,576,384],[290,4097,1028,520,2064,192],[257,68,136,4112,2560,1281],[2176,4352,1536,1537,1538,1544,1552,1600],[148,1025,2050,40,320,4608],[65,4098,24,160,768,3072],[2056,4160,1152,1153,1154,1184,1408,1664]],0x876a94532108a976543210a6789453120a7698453210a7698453210a6598472103a6598473102a8967543120a8967543120a8967543120a8967543120a8967543120a8975643201⟩)
private def part133 : BTree Row := (.leaf ⟨[552,290,148,82,49,15],553,553,[[15,160,4160,768,3072],[129,4098,516,2056,1040,96,1296],[82,2049,4100,264,1056,640],[68,1152,2304,4608,1153,1154,1160,1184],[272,1088,4224,2560,1089,1092,1096,1120],[4104,2080,1536,1537,1538,1540,1552,1600,1664,1792],[514,2064,1280,1281,1284,1288,1344,1408],[257,36,24,192,6144,704,1216],[148,290,513,2112,5120],[49,1028,136,576,4352],[552,65,1026,260,4112,2176],[1025,2050,72,4128,384,896],[4097,130,2052,1032,528,320]],0x786a94532107a986542310a7698452310a7698452310a6598471203a6598471302a8956743012a8957643021a7698452310a5798460321⟩)
private def part134 : BTree Row := (.leaf ⟨[577,290,148,82,49,15],578,578,[[148,290,577,2056,5120],[15,544,4160,384,3072],[129,4098,2112,1536,1540,1544,1552,1568,1792],[130,2080,1280,4608,1281,1284,1288,1296,1344],[1056,768,6144,772,776,784,896,1120],[49,68,1032,4352,2560,1160],[82,1025,4100,40,640,2304],[36,520,1040,320,2176],[4104,2064,1152,1153,1154,1184,1216,1408,1664],[1028,264,528,96,4224],[257,2050,516,136,4112,1088],[4097,514,2052,72,272,160],[2049,1026,260,24,4128,192,1538]],0x98a7564320198a756432019a8765432109a8765432108a976543210a8975643201a8975643201a8956743012⟩)
private def part135 : BTree Row := (.leaf ⟨[580,290,148,82,49,15],581,581,[[290,580,1025,24,2176],[15,96,4224,768,3072,784],[2050,4128,1280,1281,1284,1288,1296,1344,1408,1792],[260,4160,1536,1537,1538,1544,1552,1568,1664],[65,514,1032,272,160,6144],[82,1152,4352,2560,1153,1160,1184],[148,2049,264,1088,4608],[257,130,4100,72,1040,2080,769],[129,1028,4104,2064,544,320],[49,4098,2052,520,192,776,1216],[36,2056,640,5120,896],[4097,136,528,1056,2304,1120],[513,1026,40,4112,2112,384]],0x98a6574310298a6574310289a756432019a8765432109a8765432108a976543210a8965743102a8965743102a8965743102a8965743102⟩)
private def part136 : BTree Row := (.leaf ⟨[584,290,148,82,49,15],585,585,[[148,290,584,4097,3072],[15,2064,320,640,5120,672],[2112,4352,1536,1537,1538,1540,1552,1568,1664],[130,4112,2080,1280,1281,1284,1288,1344,1792],[1056,768,6144,769,772,784,1120,1184],[49,68,1152,2560,1154,1160,1408],[82,1025,2052,4104,384,896],[65,1028,24,544,4224,2304],[514,40,1040,4160,2176,1296],[129,2050,36,264,1088,4608],[257,516,2056,4128,192,1216],[2049,4098,260,1032,528,160],[513,1026,4100,136,272,96]],0x8a95764302189a6574310289a756432019a8765432109a8765432107a986542310a8956743012a8957643021⟩)
private def part137 : BTree Row := (.leaf ⟨[608,290,148,82,49,15],609,609,[[290,4097,1028,520,2064,192],[2050,1280,4608,1281,1284,1288,1296,1344,1408],[49,130,516,1032,4160,2304],[4128,2112,1536,1537,1538,1540,1544,1552,1664,1792],[4098,68,136,272,2080,648,1160],[1152,768,6144,769,772,776,784,1154,1184,1216],[82,1025,2052,4104,384,896],[257,36,72,4112,640,3072],[148,513,2056,320,5120],[15,528,1056,2176,4352],[2049,514,260,40,1088,4224],[608,129,4100,264,1040],[65,1026,24,160,2560]],0x8a9576430219a8765432109a8765432109a8765432109a8765432109a8765432108a976543210a8956743012a8957643021⟩)
private def part138 : BTree Row := (.leaf ⟨[642,290,148,82,49,15],643,643,[[15,384,1536,6144,1552,1568,1600],[642,2080,1280,1281,1284,1288,1296,1344],[2064,160,4160,1537,1540,1544,1792],[82,513,4100,2056,1152,1184,1408],[96,2176,768,5120,769,772,776,784],[49,1026,2052,136,576,4352],[148,4097,2050,264,544,1088],[129,36,1032,4112,320,832],[2049,4098,68,520,272,1056],[257,1028,72,4128,2560],[260,24,192,4608,3072],[65,516,40,1040,4224,2304],[290,1025,4104,528,2112]],0x98a5674301298a5674301289a576430219a8765432109a87654321089a657431028a9756432019a8765432108a9675431208a976543210⟩)
private def part139 : BTree Row := (.leaf ⟨[648,290,148,82,49,15],649,649,[[290,648,65,2064,5120],[15,4224,1536,1552,1568,1600,1792],[148,2049,1032,4128,320,832],[2050,96,1280,4608,1281,1284,1288,1296,1408],[72,1152,768,6144,769,772,784,1184],[24,160,2112,4352,1537,1538,1540],[49,4100,576,384,3072],[36,4112,1088,2560,1216,1344],[82,257,516,4104,1056,2176],[4097,130,260,2056,1040,544],[513,4098,1028,40,192,2304],[129,1026,68,264,528,2080],[1025,514,2052,272,4160]],0x89a5674301289a576430219a8765432109a8765432109a8765432109a8765432109a8765432108a9675431208a976543210⟩)
private def part140 : BTree Row := (.leaf ⟨[672,290,148,82,49,15],673,673,[[15,672,1280,6144,1296,1344],[49,1032,2112,384,4608],[2080,192,1536,1537,1540,1544,1552,1792],[2176,768,5120,769,772,776,784,832],[148,4097,1026,264,96,1538],[82,4128,2560,1281,1284,1288,1408],[130,1028,40,528,4160,2304],[129,4098,2052,520,1056,320],[290,2049,4100,24,1088,1216,1600],[1025,36,136,2064,576,4352],[257,514,68,2056,4112,1152],[513,2050,260,72,1040,4224],[65,516,4104,272,3072]],0x9a8765432109a8765432108a9576430219a8765432109a8765432109a8765432109a8765432109a8765432108a9675431208a976543210⟩)
private def part141 : BTree Row := (.leaf ⟨[704,290,148,82,49,15],705,705,[[15,704,2304,5120],[130,1536,6144,1537,1540,1544,1552,1792],[2080,1280,4608,1281,1284,1288,1296,1344,1408],[148,65,2056,4352,1538,1568],[160,4160,768,3072,769,772,776,784],[49,4104,1088,384,2560],[290,4100,72,2064,1152],[82,257,2052,1032,544,4224],[2049,4098,68,264,528,1056],[1025,2050,516,136,272,4128],[513,260,40,1040,2112],[4097,514,1028,24,96,2176],[129,1026,36,520,4112,320]],0x9a8765432109a87654321089a567430128a9576430219a8765432109a8765432109a8765432108a9756432019a8765432109a8765432108a976543210⟩)
private def part142 : BTree Row := (.leaf ⟨[769,290,148,82,49,15],770,770,[[148,769,72,4128,3072],[15,96,384,2560,5120],[2080,1280,4608,1284,1288,1296,1344,1408],[4097,2304,1536,1538,1540,1544,1552,1568,1600,1664],[290,4104,2064,1088,640],[82,1028,520,2176,4352],[49,264,576,1152,6144],[1025,36,2056,528,320,4224],[2050,516,1032,272,192],[2049,1026,260,136,544,4160],[514,4100,1040,160,2112],[65,130,2052,40,4112],[129,4098,68,24,1056]],0x9a8765432109a8765432109a8765432109a8765432108a9576430219a8765432109a8765432109a8765432109a8765432107a6984523107a6984532108a976543210⟩)
private def part143 : BTree Row := (.leaf ⟨[772,290,148,82,49,15],773,773,[[82,772,40,2176,5120],[15,2080,1280,4608,1296,1344,1408],[148,290,4104,576,3072],[49,1032,192,6144,1288,1544],[4100,2304,1536,1537,1538,1552,1568,1600,1664],[65,136,1056,4352,2560],[257,36,520,2064,4160,1152],[2049,130,264,4112,1088],[129,4098,1028,528,2112],[1025,2056,544,320,4224],[513,2050,72,1040,4128,384],[1026,2052,24,96,640],[4097,514,68,272,160]],0x9a8765432109a8765432109a8765432109a8765432109a8765432108a9576430219a8765432109a8765432109a8765432109a8765432107a6984523107a6984532108a976543210⟩)
private def part144 : BTree Row := (.leaf ⟨[776,290,148,82,49,15],777,777,[[148,776,4160,3072],[15,2080,1280,4608,1296,1344,1408],[82,36,384,2560,5120],[290,1536,6144,1537,1540,1552,1600,1664],[4098,1056,192,2304,1568],[49,1032,576,2176,4352],[257,2064,4128,1088,640],[4097,260,40,528,2112,1152],[1025,2052,24,544,320,4224],[513,2050,1028,72,272,160],[129,1026,4100,2056,96,1538],[65,130,516,4104,1040],[2049,514,68,136,4112]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a9576430219a8765432109a8765432109a8765432109a8765432107a6984523107a6984532107a986542310⟩)
private def part145 : BTree Row := (.leaf ⟨[784,290,148,82,49,15],785,785,[[15,784,2080,192,5120],[49,2050,1280,4608,1344,1408],[148,290,4104,576,3072],[2064,4352,1536,1537,1538,1540,1544,1568,1600,1664],[82,264,1056,4224,2560],[36,24,4160,1152,2304],[257,40,1088,640,6144],[4097,516,1032,96,2176],[1025,4098,260,520,160,2112],[513,2052,72,1040,4128,384],[2049,514,1028,136,4112,320],[129,1026,68],[65,130,4100,2056,544]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a9576430219a8765432109a8765432109a8765432109a8765432107a6984523107a6984532108a976543210⟩)
private def part146 : BTree Row := (.leaf ⟨[832,290,148,82,49,15],833,833,[[15,832,4224,3072],[49,2050,68,1152,4608,1408],[148,290,72,2560,5120],[36,264,1088,640,6144],[4160,2304,1536,1537,1538,1540,1544,1552,1568,1664],[82,1032,544,2176,4352],[129,4100,520,272,1056,2112],[2049,516,4104,160,1280],[513,2052,136,1040,4128],[1025,4098,260,24,2080,192],[65,514,1028,40,2064,384],[4097,1026,2056,528,96],[257,130,4112]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a9576430219a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a976543210⟩)
private def part147 : BTree Row := (.leaf ⟨[896,290,148,82,49,15],897,897,[[15,896,2112,5120],[49,4098,260,72,3072],[82,129,4104,1280,2560],[148,290,1088,6144,1600],[4100,264,2080,576,1152],[4160,2176,1536,1537,1538,1540,1544,1552,1568],[4097,1032,2064,544,192],[2049,68,520,272,1056,4224],[1025,130,2056,528,96,4352],[2050,516,136,1040,4128,320],[513,1028,40,4112,2304],[65,1026,2052,24,160,4608],[257,514,36]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a9576430219a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a976543210⟩)
private def part148 : BTree Row := (.leaf ⟨[448,296,148,82,49,15],449,449,[[15,2064,4128,1536,1600,1664,1792],[448,6144,1537,1538,1540,1544,1552,1568],[129,1026,516,24,96,2304],[2049,4104,544,1280,608,672,1282,1284,1296],[49,130,260,72,2560,5120],[82,2052,520,1056,4352,648],[148,1025,4098,2080,576,584,1281],[1088,4224,768,769,770,772,784,1096,1120],[258,4100,528,2112,1152,1160,1184],[257,34,2056,1040,4160,640],[513,2050,68,1032,4112,160],[65,36,136,272,4608,3072],[296,4097,514,1028,2176]],0x8a9567430128a9576430218a9657431028a9756432018a9675431208a9765432106a987541320a8956743012a8957643021a8965743102a8975643201a8967543120a8976543210a6987541320⟩)
private def part149 : BTree Row := (.leaf ⟨[584,296,148,82,49,15],585,585,[[296,2052,4160,1536,1537,1538,1552,1664],[4224,1280,1281,1282,1284,1296,1344,1792],[15,2064,544,1088,4352,1216],[129,258,4100,528,96,3072],[1032,160,768,6144,769,770,772,784],[65,514,36,136,1040,2304],[148,257,4098,1056,2560,1120],[2049,1026,516,272,4128,192],[82,1025,4104,2080,640,896],[49,130,1028,2056,320,4608],[584,34,260,2176,5120],[513,2050,68,4112,1152,1160,1184,1408],[4097,24,2112,384,1540,1568]],0x89a567430128a95764302189a6574310289a756432018a9675431208a9765432106a987541320a8975643201a8956743012a8957643021⟩)
private def part150 : BTree Row := (.leaf ⟨[608,296,148,82,49,15],609,609,[[15,608,1280,6144,1296,1408],[2050,4100,1040,384,896],[2080,4160,1536,1537,1538,1540,1544,1552,1664,1792],[1026,2056,4128,192,768,769,772,784],[24,160,2560,1281,1282,1284,1344],[82,513,136,1056,4352],[4097,34,516,272,1088,2176],[2049,130,1028,520,4112,320],[49,260,2112,640,5120],[257,514,2052,4104,1152,1184,1216],[65,258,36,1032,2064,4224,770],[296,129,4098,68,528,3072],[148,1025,72,2304,4608]],0x9a8675431208a9567430128a9576430219a8765432108a9657431028a9756432018a9675431208a9765432106a987541320a8957643021a8956743012a8957643021⟩)
private def part151 : BTree Row := (.leaf ⟨[704,296,148,82,49,15],705,705,[[15,704,2304,5120],[82,296,129,4608,3072],[2056,4128,1280,1281,1282,1284,1296,1344,1408],[2176,4352,1536,1537,1538,1540,1544,1552,1568],[160,1088,768,6144,769,770,772,784],[49,2050,516,4104,320,1152],[148,257,4098,520,1056,2112],[1025,4100,72,2064,544,384],[2049,1026,260,136,528,4160],[4097,514,1028,272,2080],[513,258,2052,1040,96,4224],[34,68,1032,4112,2560],[65,130,36,24,1792]],0x9a8675431208a95764302189a567430128a9576430219a8765432108a97564320189a657431028a9756432018a9675431208a9765432106a987541320⟩)
private def part152 : BTree Row := (.leaf ⟨[352,193,162,82,49,15],353,401,[[15,352,6144,656,1168,1552,1664],[4112,2176,1536,1537,1538,1540,1544,1568,1600,1792],[2112,1280,4608,1281,1284,1288,1296,1408],[2080,768,5120,769,770,772,776,784,896],[2049,68,40,528,1152,4352],[193,4100,520,272,3072],[162,260,4104,1040,2560],[49,258,2052,1032,4160,640],[82,4097,1028,2056,544,384],[4098,516,264,144,1088],[257,2050,20,136,1056,576],[1025,514,132,24,4128,2304],[513,1026,36,72,2064,4224,1282]],0x7a9456823107a9456832107a9548623107a9548632107a9684523107a9684532107a9865423107a986543210a7945682310a7945683210a7954862310a7954863210a7968452310a7968453210a7986542310a798654321000000000126a9745682310a9745683210⟩)
private def part153 : BTree Row := (.leaf ⟨[352,196,162,82,49,15],353,353,[[352,1025,4100,2056,640,656],[2304,1536,1537,1538,1540,1544,1552,1568,1600,1664],[49,1026,260,72,4224,2560],[4112,1056,2112,768,769,770,772,776,896],[2080,4160,1280,1281,1282,1284,1288,1296,1408,1792],[15,272,544,1152,6144],[162,65,2052,520,1040,4352],[4097,258,1028,136,2064,576],[196,257,514,24,5120],[513,2050,20,1032,4128,384],[36,4104,528,1088,2176,784],[2049,4098,516,40,144,400,1168],[82,129,264,4608,3072]],0x7a9456820137a9456830127a9548620137a9548630127a9684523107a9684532107a9865423107a986543210a7945682013a7945683012a7954862013a7954863012a7968452310a7968453210a7986542310a7986543210a9745682013a9745683012⟩)
private def part154 : BTree Row := (.leaf ⟨[769,196,162,82,49,15],770,770,[[162,769,4104,1040],[15,144,544,2304,5120],[2049,4352,1536,1538,1540,1544,1552,1568,1600,1664],[65,2052,1280,4608,1282,1288,1296,1312,1408],[82,264,1056,4224,2560],[196,1025,520,272,6144],[49,2050,4100,1032,576,384],[129,4098,36,2056,528,1088,1344],[516,4112,2080,320,1152],[260,72,2064,4128,640,1284],[258,1028,40,4160,2176],[4097,1026,20,136,288,2112],[514,24,96,3072]],0x8a9674532107a9456820137a9456830128a9765432107a9548620137a9548630127a9684523107a9684532107a9865423107a986543210⟩)
private def part155 : BTree Row := (.leaf ⟨[388,321,162,82,49,15],389,389,[[49,388,1536,6144,1538,1544,1600],[4097,2052,576,1280,608,704,1296],[2112,1537,1540,1552,1568,1664,1792],[1025,4098,20,2056,192,768,800],[513,258,4104,1040,96,1168],[2049,514,136,4112,1056,1120,1312],[162,321,24,4608,3072],[82,129,36,264,2560,5120],[1028,72,528,4128,2176,784],[15,2064,544,1152,4352,1216],[2050,516,1032,144,288,4160],[1026,68,520,272,2080,4224],[4100,40,1088,640,2304,656]],0x7a4659821306a4759832107a6495821036a7495832017a6948523017a6948532017a9684523107a9684532107a9865423107a986543210a7465982130a6475983210a7649582103a6749583201a7694852301a7694853201a7968452310a7968453210a7986542310a7986543210⟩)
private def part156 : BTree Row := (.leaf ⟨[400,321,162,82,49,15],401,401,[[2050,516,1032,4128,192,772],[2056,4352,1536,1537,1538,1540,1552,1568,1600,1664],[136,4160,1280,2560,1282,1284,1312],[4097,2052,24,544,1088,800,1216],[1026,4112,288,640,641,644,648,704],[4098,20,576,1152,2304,608,1153,1160],[82,129,4100,2080,776,1288,1544,1792],[1025,68,40,2064,4224,768,770],[162,2049,260,72,528,5120],[15,400,96,4608,3072],[321,514,36,4104,1040,2176],[49,258,1028,520,2112,1156],[513,132,264,1056,6144,1120]],0x7a6948523017a6948532017a9684523107a9684532107a9865423107a986543210a7694852301a7694853201a7968452310a7968453210a7986542310a7986543210⟩)
private def part157 : BTree Row := (.leaf ⟨[608,321,162,82,49,15],609,657,[[49,258,132,72,4608,1156],[129,1280,6144,1282,1284,1288,1296,1312,1792],[321,20,520,4224,3072],[40,4160,2304,1536,1537,1538,1540,1552,1664],[2050,36,528,1152,1153,1160,1216,1408],[2049,4098,1056,192,768,772,776,784],[4097,1026,516,24,288,2176],[514,260,136,4112,2080,1088],[608,2052,264,144,5120],[15,1040,4352,2560,1168],[162,4100,1032,272,2112,1544],[82,513,1028,2056,4128,384],[1025,68,4104,2064,640,896]],0x7a6948523017a6948532017a9684523107a9684532107a9865423107a986543210a869475320100000000128a987654231000000000127a8967453210⟩)
private def part158 : BTree Row := (.leaf ⟨[641,321,162,82,49,15],642,642,[[96,1280,6144,1282,1284,1288,1296,1408,1792],[641,4100,72,2064,1056,1312],[2052,272,4224,1536,1538,1544,1568,1600],[15,288,1088,2560,1216],[4097,1152,768,770,772,784,800],[82,1028,264,4128,2176,1540],[162,260,2056,528,4160,1552],[4098,20,1032,2080,576,384],[1025,258,516,136,4112,2112],[2049,1026,132,24,544,4352],[49,2050,68,520,5120,776],[40,1040,192,2304,4608],[321,514,36,4104,144,3072]],0x98a6745321076a4958230176a495832019a8765432107a6948523017a69485320179a6845231079a684532107a9865423107a986543210⟩)
private def part159 : BTree Row := (.leaf ⟨[644,321,162,82,49,15],645,645,[[321,644,2050,1032,4128],[2112,1280,4608,1284,1288,1296,1312,1408],[15,4112,1088,2304,1216,1600],[129,2052,1040,4160,768,776,800],[162,68,4104,528,3072,784],[4100,96,2176,1536,1537,1538,1544,1552,1792],[49,1026,136,4352,2560],[82,264,1056,6144,1568],[2049,514,1028,40,272,4224],[4098,260,72,2064,544,1152],[513,20,2056,288,192,5120],[1025,24,2080,576,384],[4097,258,36,520,144,1168]],0x9a78564320176a4958210367a495832019a8765432107a6948523017a69485320179a6845231079a684532107a9865423107a986543210a9785643201⟩)
private def part160 : BTree Row := (.leaf ⟨[656,321,162,82,49,15],657,657,[[15,656,96,4352,3072],[2112,1280,4608,1296,1312,1408],[162,321,24,2560,5120],[20,1088,768,6144,800,1216],[2064,4224,1536,1537,1538,1540,1544,1568,1600,1792],[82,129,4100,520,1056,2304],[49,4098,260,1032,576,2176],[2050,1028,264,544,4160],[516,4104,1040,2080,384],[513,258,68,2056,4128,1152],[1025,514,132,72,4112,288],[4097,1026,2052,40,272,192],[2049,36,136]],0x9a7856423019a7856432019a7856432019a8765423109a87654321089a674532109a8765432107a6948523017a69485320179a6845231079a684532107a9865423107a986543210a9785642301a9785643201a9785643201⟩)
private def part161 : BTree Row := (.leaf ⟨[704,321,162,82,49,15],705,705,[[15,704,1056,6144,1312],[49,258,68,2056,1152,4608],[82,132,4104,768,3072,800],[162,321,24,2560,5120],[2112,4224,1536,1537,1538,1540,1544,1552,1568,1792],[129,1032,528,4128,2304],[1028,520,144,2080,4352],[516,264,4112,1088,2176],[4097,2050,260,136,1040,544],[513,4100,40,2064,1280,1408],[1025,514,36,272,4160],[1026,2052,72,288],[2049,4098,20,96,384]],0x9a7856432019a7856423019a7856432019a7856432019a8765432109a8765423109a8765432109a8765432109a8765432107a6948523017a6948532017a9684523107a9684532107a9865423107a986543210a9785643201a9785642301a9785643201a8694753201⟩)
private def part162 : BTree Row := (.leaf ⟨[392,324,162,82,49,15],393,393,[[49,392,1536,6144,1538,1540,1600],[162,65,2056,1040,4608,1296],[2049,20,4104,576,1280,608,704],[129,2052,1032,4160,768,784,800],[257,4100,544,1152,1168,1216],[15,528,2080,1088,4352,656],[324,4097,514,40,144,3072],[36,272,192,2560,5120],[4098,2112,1537,1544,1552,1568,1664,1792],[2050,132,520,4112,1056,1120,1312],[513,258,1028,24,96,2176],[82,1025,4128,640,2304],[1026,516,72,2064,288,4224]],0x6a4759820137a4659810326a5487901236a7495823016a5849710236a7948532017a9684523107a9684532107a9865423107a986543210a6475982013a7465981032a6548790123a6749582301a6584971023a6794853201a7968452310a7968453210a7986542310a7986543210⟩)
private def part163 : BTree Row := (.leaf ⟨[400,324,162,82,49,15],401,401,[[129,514,1028,72,288,6144],[4104,2176,1536,1537,1538,1540,1552,1568,1600,1792],[324,4097,2050,136,1040,544],[516,2064,96,4224,1280,1281,1282,1288],[513,258,4100,2080,1088,1216],[2056,4160,1152,768,769,770,800,1156],[162,65,20,1032,4352,2560],[15,400,576,5120,608],[82,4128,2304,1160,1544,1664],[49,4098,264,640,3072,644,704],[257,1026,2052,40,528,192],[1025,36,520,4112,2112,648,776],[2049,132,24,1056,4608,1120,1312]],0x8a9674532107a6948521036a7948532017a9684523107a9684532107a9865423107a986543210a8967453210a7694852103a6794853201a7968452310a7968453210a7986542310a7986543210⟩)
private def part164 : BTree Row := (.leaf ⟨[608,324,162,82,49,15],609,609,[[15,528,1056,2112,656,784],[2176,4352,1536,1537,1538,1540,1544,1552],[132,1280,6144,1281,1282,1288,1296,1312,1792],[129,1026,264,2064,4128,776],[49,258,1028,2056,192,4608],[513,4098,2080,1152,1156,1160,1168,1216,1408],[608,1025,136,4112,2304],[82,2052,40,768,5120,769,896],[324,2049,520,1040,4224],[4097,2050,20,72,288,640,1664],[514,4100,24,1088,384],[162,65,516,4104,272,3072],[257,36,1032,144,4160,2560]],0x8a9674532107a6948521036a7948532017a9684523107a9684532107a9865423107a986543210a7594863012a8967452310a8967453210a8967453210⟩)
private def part165 : BTree Row := (.leaf ⟨[644,324,162,82,49,15],645,645,[[72,4224,1536,1537,1538,1552,1568,1792],[49,324,514,1032,6144],[15,2080,1152,4608,1216,1408],[162,513,24,4352,3072],[20,2112,768,5120,769,776,800],[192,1280,2560,1281,1282,1288,1296,1312],[82,2049,4100,520,1056,384],[2050,136,272,4128,1088,784],[129,2052,264,1040,544,4160],[65,1028,4104,528,288,2176],[1025,4098,40,144,576,2304],[644,257,1026,2056,4112,96],[4097,258,36,2064,1544,1600]],0x98a6745321076a4958210367a495832019a8765432107a6948521036a79485320179a6845231079a684532107a9865423107a986543210a5476983102⟩)
private def part166 : BTree Row := (.leaf ⟨[648,324,162,82,49,15],649,649,[[49,324,648,3072],[15,272,2080,1152,4608,1216],[4224,2304,1536,1537,1538,1540,1552,1568,1600],[36,4160,1280,2560,1281,1282,1288,1296,1408],[2052,72,768,5120,769,770,784,800],[82,513,132,2056,1056,4352],[162,257,1040,576,6144],[2050,1032,4112,544,384],[129,514,1028,4104,2064,96],[4097,258,20,40,1088,2176],[1025,516,264,144,4128,2112],[65,1026,4100,528,288],[2049,4098,24,192,1312,1792]],0x98a6745231067a4958210367a495823019a8765432106a7948512036a79485320179a6845231079a684532107a9865423107a986543210⟩)
private def part167 : BTree Row := (.leaf ⟨[656,324,162,82,49,15],657,657,[[15,656,96,4352,3072],[324,1536,6144,1537,1538,1544,1568],[162,4104,1540,1600,1792],[49,2056,1152,4608,1216,1408],[4224,1280,2560,1281,1282,1288,1296,1312],[65,20,2176,768,5120,770,776,800],[82,2049,4100,520,1056,384],[2050,516,1032,4112,288,192],[129,1028,264,2064,544,4160],[257,4098,2052,40,1088,769],[513,258,132,72,1040,2080],[1025,514,136,272,4128,2112],[4097,1026,36,24,576,2304]],0x89a6745231089a6745321089a674532109a8765432107a6948521036a79485320179a6845231079a684532107a9865423107a986543210⟩)
private def part168 : BTree Row := (.leaf ⟨[704,324,162,82,49,15],705,705,[[15,528,1056,4160,2304],[49,324,1536,6144,1538,1544],[2052,1280,4608,1281,1282,1288,1296,1312,1408],[2050,1088,4224,768,769,776,784,800],[72,2176,1537,1540,1552,1568,1792],[1026,4104,144,96,2560],[162,257,4100,520,1040,2112],[513,4098,20,136,288,3072],[129,2056,272,544,5120],[65,516,1032,2064,4128,384],[1025,514,132,24,2080,4352],[704,2049,258,1028,40,4112],[82,4097,36,264,1152]],0x9a8765432109a8765432109a8765432108a9674532109a8765432107a6948521036a7948532017a9684523107a9684532107a9865423107a986543210a7594863012⟩)
private def part169 : BTree Row := (.leaf ⟨[400,352,162,82,49,15],401,401,[[15,400,1536,6144,1568,1600],[4160,1537,1538,1540,1544,1552,1664,1792],[4112,2080,576,1280,704,1281,1282,1284,1288],[2064,4128,1088,768,769,770,772,776,1216],[82,4097,36,264,640,3072],[162,2049,260,72,528,5120],[49,132,1032,2304,4608],[65,1028,520,2176,4352],[257,2050,68,4104,544,1152],[129,258,4100,40,1040,2560],[1025,4098,516,136,2112],[352,513,1026,2052,24,4224],[514,20,2056,1056,192]],0x8a9674523108a9674532108a9674532108a9765423108a9765432108a9765432107a9684523107a9684532107a9865423107a986543210a8967452310a8967453210a8967453210a8976542310a8976543210a8976543210a7968452310a7968453210a7986542310a7986543210⟩)
private def part170 : BTree Row := (.leaf ⟨[352,200,164,82,49,15],353,353,[[15,352,6144,656,1168,1552,1664],[2064,4224,1536,1537,1538,1540,1544,1568,1600,1792],[528,2080,4160,1280,1281,1282,1284,1288,1408],[2112,768,5120,769,770,772,776,784,896],[82,2049,516,40,1152,4352],[49,4098,68,264,640,3072],[200,4097,2052,1040,544,1296],[257,2050,1032,144,4608],[65,514,260,24,1056,2176],[164,513,258,4112,1088],[1025,130,20,520,4128,2304],[129,34,1028,4104,272,2560],[1026,4100,2056,576,384,400]],0x6a9457802136a9475820316a9548701236a9748523016a9584710326a9784532106a9857413026a987543120a6945780213a6947582031a6954870123a6974852301a6958471032a6978453210a6985741302a6987543120a9645780213a9647582031⟩)
private def part171 : BTree Row := (.leaf ⟨[769,200,164,82,49,15],770,770,[[82,164,769,4104,3072],[15,144,544,2112,5120],[2052,4352,1536,1538,1544,1552,1568,1600,1664],[2049,1280,4608,1282,1284,1288,1296,1312,1344,1408],[200,4098,20,1056,2560],[1025,40,528,384,6144],[49,258,4100,2056,1088,640],[2050,4112,288,576,1152],[514,1040,2080,320,4224],[34,260,1032,4160,2176],[65,130,1028,264,2064,4128],[4097,1026,68,520,272],[129,516,24,96,2304,1540]],0x8a9674531206a9457802136a9475820318a9765432106a9548701236a9748523016a9584710326a9784532106a9857413026a987543120⟩)
private def part172 : BTree Row := (.leaf ⟨[400,324,164,82,49,15],401,401,[[129,258,2052,4104,528,1088,1120],[4160,2304,1536,1537,1538,1540,1544,1552,1568,1664],[257,1028,4112,2080,640,642,648,704],[24,1152,768,6144,769,800,1154,1216],[82,164,4097,520,3072,776],[49,324,136,2560,5120],[15,1040,96,2176,4608],[1026,2056,544,4352,608],[34,20,2112,4224,1280,1281,1288,1792],[513,130,4100,72,2064,1056,1312],[1025,2050,516,264,4128,192],[400,2049,4098,40,576,1600],[65,514,1032,288,1160]],0x7a5948630127a9584630217a6948521036a7948532017a9684521306a9784532107a9865423106a987543120a7594863012a7958463021a7694852103a6794853201a7968452130a6978453210a7986542310a6987543120⟩)
private def part173 : BTree Row := (.leaf ⟨[608,324,164,82,49,15],609,649,[[15,528,1056,4160,2176,784],[2050,1280,4608,1281,1288,1296,1312,1408],[1026,264,144,2080,656],[72,1536,6144,1537,1538,1540,1552,1664,1792],[4100,288,1152,2560,1154,1160,1168,1216],[82,164,4097,768,3072,776],[257,514,2052,4104,1040,192],[324,513,130,40,2064,5120],[65,34,20,520,4224,2304,1544],[1025,24,4128,2112,384,896],[129,258,516,2056,4112,1088],[608,2049,4098,1028,136,272],[49,1032,640,4352]],0x7a5948630127a9584630217a6948521036a7948532017a9684521306a9784532107a9865423106a987543120a7594863012a869475310200000000129a8967453120a7958463021⟩)
private def part174 : BTree Row := (.leaf ⟨[642,324,164,82,49,15],643,643,[[49,324,642,4104,3072],[4224,1536,1544,1552,1568,1600,1792],[82,2052,1280,4608,1281,1288,1312,1408],[1088,768,6144,769,776,784,800,1216],[513,34,136,2112,4352,1537],[65,20,40,384,2560,5120],[129,1026,4100,2056,272,544],[257,2050,520,144,1056,4160],[15,1040,2080,192,1296],[1032,4112,288,576,2176],[2049,258,1028,72,528,4128],[4097,516,24,96,1152,2304],[164,1025,4098,264,2064]],0x75a496831027a59486301298a6745312076a4958201367a495830219a8765432107a6948521036a79485320179a6845213069a784532107a9865423106a987543120⟩)
private def part175 : BTree Row := (.leaf ⟨[648,324,164,82,49,15],649,649,[[49,324,648,4098,3072],[82,4100,1280,1288,1312,1408,1792],[15,1152,768,6144,800,1168,1216],[40,4224,2304,1536,1537,1538,1552,1600],[164,528,2112,5120,784],[130,72,1040,2080,4608,1296],[65,144,1056,4352,2560],[2049,34,1032,4112,576,384],[1025,272,544,4160,2176],[257,514,1028,4104,2064,96],[513,258,2052,24,4128,1088],[129,1026,516,2056,288],[4097,2050,20,264,192,1568]],0x75a496801327a5948630129a78564320167a4958201367a495820319a8765432107a6948521036a79485320168a5947103269a784532107a9865423106a987543120a7594863012a9785643201⟩)
private def part176 : BTree Row := (.leaf ⟨[656,324,164,82,49,15],657,657,[[15,656,96,4352,3072],[4098,516,2112,1280,1296,1312,1408],[49,324,136,2560,5120],[4097,24,1088,768,800,1216],[164,2064,1536,1537,1538,1544,1600,1792],[82,1056,4224,2304,1568],[257,130,1032,4112,2080,576],[65,1028,264,4128,2176,1540],[1025,258,20,2056,544,4160],[2049,34,4100,520,1040,384],[514,2052,4104,288,1152],[513,1026,40,272,192,6144],[129,2050,72,4608]],0x9a7856432017a5948630129a7856432019a87654321089a6745312079a584630219a8765432107a6948521036a79485320179a6845213069a784532107a9865423106a987543120a9785643201a7594863012a9785643201⟩)
private def part177 : BTree Row := (.leaf ⟨[704,324,164,82,49,15],705,705,[[15,704,1056,6144,1312],[49,2050,1032,384,4608],[82,129,4104,768,3072,800],[324,34,144,2560,5120],[164,4160,1536,1537,1538,1544,1552,1792],[65,1028,136,528,4128,2304],[1025,130,20,520,2080,4352],[264,2064,4224,1540,1568],[257,4100,72,1040,544,2176],[2049,514,4112,96,1280,1408],[4098,516,40,272,2112,1152],[513,1026,2052,24,288],[4097,258,2056,1088]],0x9a7856432019a7856432017a5948630129a7856432019a8765432109a8765432109a8765432107a9584630219a8765432107a6948521036a7948532017a9684521306a9784532107a9865423106a987543120a9785643201a9785643201a7594863012a8694753102⟩)
private def part178 : BTree Row := (.leaf ⟨[400,328,164,82,49,15],401,401,[[15,400,6144,608,1120,1568,1600],[164,1025,4104,2064,576],[2049,4112,640,1280,648,704,1284,1312],[4097,2050,1152,768,772,800,1160,1216],[49,130,68,520,3072],[82,129,260,1056,4608],[4128,2112,1536,1537,1538,1540,1544,1552,1664,1792],[258,4100,24,544,1088,2176],[514,20,40,192,2304,5120],[257,1026,516,136,2080,4160],[328,34,1040,4224,2560],[513,2052,1032,96,4352],[65,4098,1028,2056,528,288]],0x7a5948603128a6947513028a9674531207a9584630217a6948512036a7948523017a9684521306a9784532106a8957413026a987543120a7594860312a8694751302a8967453120a7958463021a7694851203a6794852301a7968452130a6978453210a6895741302a6987543120⟩)
private def part179 : BTree Row := (.leaf ⟨[608,328,164,82,49,15],609,609,[[15,1040,384,4608],[65,34,1028,4104,528,2176,784],[513,2050,260,1152,1160,1168,1216],[2049,4098,1280,1284,1296,1312,1408,1792],[328,1536,6144,1537,1538,1540,1552,1664],[130,520,2064,288,4160,1544],[257,514,20,40,4224,3072],[49,4100,2056,1088,640,896],[82,1025,516,136,2080,4352],[68,1032,144,4128,2304,656],[608,129,2052,272,5120],[4097,258,24,1056,192,2560],[164,1026,4112,2112,768]],0x7a5948603128a6947513028a9674531207a9584630216a7948521036a7948523016a9784512306a9784532106a8957413026a987543120a8694751302a7594860312a8694751302a8967453120a8967453120a7958463021⟩)
private def part180 : BTree Row := (.leaf ⟨[648,328,164,82,49,15],649,649,[[328,129,1536,6144,1538,1552,1568],[82,2049,1280,4608,1284,1312,1408],[15,4112,288,1088,1216,1600],[2052,24,4160,768,800,1792],[164,65,4098,272,3072,784],[260,144,544,2112,5120],[513,130,68,4104,1040,2080,1296],[20,1056,192,4352,2560],[648,1025,258,2064,4128],[4097,2050,1032,528,96,384],[257,34,1028,2056,576,4224],[514,4100,40,1152,2304],[49,1026,516,2176]],0x75a4968013286a495710327a5948603128a69475130298a6745312067a4958201367a495820319a8765432106a7948521036a79485230168a5947103269a784532106a8957413026a987543120a4658790132a6485970312a5476981320⟩)
private def part181 : BTree Row := (.leaf ⟨[656,328,164,82,49,15],657,657,[[15,656,96,4352,3072],[164,328,2560,5120],[2112,1280,4608,1296,1312,1408],[24,288,1088,6144,800,1216],[2064,4224,1536,1537,1538,1540,1544,1568,1600,1792],[82,129,4100,520,1056,2304],[49,4098,260,1032,576,2176],[1025,130,20,2056,544,4160],[257,514,1028,4104,2080,192],[513,2050,68,1040,4128,384],[2049,258,516,4112,1152],[4097,1026,2052,40,272],[65,34,136,768]],0x9a7856423017a5948603128a69475130289a6745312089a6745312079a584630219a8765432106a7948521036a79485230179a6845213069a784532106a8957413026a987543120a9785642301a7594860312a8694751302⟩)
private def part182 : BTree Row := (.leaf ⟨[400,352,164,82,49,15],401,401,[[15,4112,192,2304,1536,1568],[2080,1537,1538,1540,1544,1552,1600,1664,1792],[40,576,1280,6144,704,1281,1282,1284],[2064,4128,1152,768,769,770,772,776,1216],[4097,130,264,528,3072],[49,258,68,136,2560,5120],[2049,34,20,1032,4160,640,1288],[164,513,1026,2112,4352],[257,4098,516,72,1040,2176],[82,1025,2052,4104,544],[514,260,2056,1088,4224],[352,129,1028,24,4608],[400,65,2050,4100,520,1056]],0x8a9674531208a9674531207a9584630218a9765432108a9765432107a9856432017a9684521306a9784532107a9865423106a987543120a8967453120a8967453120a7958463021a8976543210a8976543210a7985643201a7968452130a6978453210a7986542310a6987543120⟩)
private def part183 : BTree Row := (.leaf ⟨[642,385,224,82,49,15],643,643,[[49,642,2052,1280,1344],[15,224,6144,784,1296,1552,1792],[385,4098,2064,1536,1568,1600],[82,2049,1028,4104,768,800],[4100,2080,320,1152,832,1168],[65,20,264,2560,5120],[1026,68,40,272,4608],[1025,516,72,144,4128,2304],[34,520,1040,2176,4352],[2056,528,288,1088,4224],[513,2050,132,24,1056,4160,1312],[258,36,136,4112,576,3072],[4097,260,1032,544,2112]],0x75649a8230175649a8320175649a832017654a9823107654a9832107654a9832107654a9823107654a98321079a8564230179a8564320179a856432017a9865423107a9865432107a9865432107a9865423107a986543210a6549872310a6549873210⟩)
private def part184 : BTree Row := (.leaf ⟨[644,385,224,82,49,15],645,645,[[82,644,4097,1280,1312],[15,224,6144,784,1296,1552,1792],[385,2056,4112,1536,1568,1600],[49,2050,4104,320,1152,832],[4098,1040,2112,768,800,1168],[65,34,20,264,2560,5120],[513,130,36,72,4352,3072],[1026,68,528,4128,2304],[1025,258,2052,40,4608],[2049,514,1028,24,288,4224],[260,1032,144,2080,576],[520,272,1056,4160,2176],[4100,136,2064,544,1088,1344]],0x7564a9820317564a9830217564a9830217654a9821307654a9831206745a9832107654a9821306754a9832107a9856423017a9856432017a9856432017a9865423107a9865432107a9865432107a9865423107a986543210a6549872130a6459873210⟩)
private def part185 : BTree Row := (.leaf ⟨[193,162,148,100,82,49,15],194,585,[[2176,4352,1536,1537,1538,1540,1544,1552,1568,1600],[768,6144,769,770,772,776,784,832,896,1792],[148,4097,2056,544,1088,800],[162,257,516,24,2112,5120],[49,1026,2052,4104,320,640],[82,1025,4100,520,288,648],[15,272,2080,4160,1152,1664],[2050,260,1032,4608,1048,1064,1096,1160],[2049,514,72,1040,4128,384],[193,4098,1028,40,528,2304],[100,513,258,136,4112,3072],[1280,2560,1281,1282,1284,1288,1296,1312,1344,1408],[264,2064,1056,576,4224]],0xa8954763210a8967453210a8976543210a9845673210a9854763210a98674532100000000012a⟩)
private def part186 : BTree Row := (.leaf ⟨[200,162,148,100,82,49,15],201,386,[[100,4097,528,384,3072,536],[4352,1536,1537,1538,1540,1544,1552,1568,1600,1664],[2049,1280,4608,1282,1284,1288,1296,1312,1344,1408],[768,6144,769,770,772,776,784,800,832,896,1792],[162,65,260,4104,1040,2560],[513,258,4100,1032,2176,577,1048,1064],[129,1026,520,272,4128,2112],[49,2050,1028,264,576,4224],[82,2056,288,640,5120,641],[148,4098,40,1088,2304,552,1089],[15,2064,544,320,1152],[200,257,514,2052,4112,1056],[1025,516,24,2080,4160,1153,1281]],0xa9845670213a9854760213a98674532100000000012b⟩)
private def part187 : BTree Row := (.leaf ⟨[280,162,148,100,82,49,15],281,770,[[15,2080,384,5120,896],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[148,40,576,3072,832],[72,2064,1280,4608,1281,1282,1284,1312,1408],[4097,1088,768,770,772,800,1096,1216],[162,65,260,1032,4112,2560],[280,1025,2052,4128,640,1089],[100,129,2050,520,1040,4352],[513,1026,136,4160,2304],[82,257,1028,4104,544,2176],[4098,516,288,2112,1152,1153,1160],[49,514,2056,320,4224,1344],[2049,258,4100,528,1056,192,1064]],0x13200000000131a9867543120a9867543120000000001300000000012f0000000012e0000000012da98675431200000000012c⟩)
private def part188 : BTree Row := (.leaf ⟨[321,162,148,100,82,49,15],322,393,[[4104,2304,1536,1537,1538,1540,1552,1568,1600,1664],[15,2080,576,384,5120],[162,1025,516,72,272,6144],[148,4128,2112,776,1288,1544,1792],[100,2064,1152,4608,1153,1160,1408],[2049,520,4224,1280,584,1282,1284,1296,1312],[1032,768,770,772,784,800,896,1096],[129,258,1028,2056,528,4160],[513,2050,40,1040,192,4352],[1026,2052,4112,288,640,641,648,704],[82,4097,260,136,544,3072],[49,4098,264,1088,2560,1216],[321,514,4100,24,1056,2176]],0x8a9764531208a976543210a8976453120a897654321000000000133⟩)
private def part189 : BTree Row := (.leaf ⟨[328,162,148,100,82,49,15],329,329,[[4097,2304,1536,1538,1540,1552,1568,1664],[15,2064,1056,576,384],[162,2052,4112,1537,1544,1600,1792],[136,4160,1280,2560,1281,1282,1284,1296,1312],[2112,768,5120,769,770,772,784,800,896],[49,2050,1028,640,4352,648,704],[148,257,520,1088,6144],[328,2049,1040,544,4224],[82,129,260,40,4608,3072],[100,1025,258,4104,528,2176],[514,24,4128,1152,1216,1408],[65,4098,516,1032,272,2080,1160],[513,1026,4100,2056,288,192]],0x8a9674532108a9765432108a9764531208a976543210a8967453210a8976543210a8976453120a8976543210a9867453210⟩)
private def part190 : BTree Row := (.leaf ⟨[448,162,148,100,82,49,15],449,449,[[49,448,1026,4104,2560],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[162,4100,264,1040,2112,776],[82,4097,516,2056,288,1312],[136,4160,768,3072,769,770,772,784,800],[2080,1280,4608,1281,1282,1284,1288,1296],[148,2049,258,1032,576],[129,4098,2052,520,272,1056],[257,2050,640,5120],[100,513,24,1152,4352],[1025,260,72,528,4128,2176],[15,4112,544,1088,2304],[65,514,1028,40,2064,4224]],0x8a9674532108a9674532108a9765432108a9765432108a9674532108a976543210a8967453210a8967453210a8976543210a8976543210a8967453210a8976543210⟩)
private def part191 : BTree Row := (.leaf ⟨[769,162,148,100,82,49,15],770,770,[[82,2056,384,5120],[15,272,192,4608,3072],[4097,2304,1536,1538,1540,1544,1552,1568,1600,1664],[4112,1280,2560,1282,1284,1288,1312,1344,1408],[148,1032,2080,576,4352],[162,1025,520,320,6144],[100,2049,4098,264,528,1152],[49,2050,260,4104,1088,640],[129,4100,1040,544,2112,1296],[258,516,136,2064,1056],[769,1026,2052,40,4160],[514,72,288,4224],[65,1028,24,4128,2176]],0x8a9765432108a9674532108a9674532108a9765432108a9765432108a9674532108a976543210⟩)
private def part192 : BTree Row := (.leaf ⟨[770,162,148,100,82,49,15],771,771,[[148,770,65,2056,5120],[15,4112,320,3072],[4097,1280,2560,1284,1288,1296,1312,1344,1408],[4098,2304,1536,1540,1544,1552,1568,1600,1664],[100,1025,520,2176,4352],[49,260,1032,640,6144],[82,513,2052,264,4128,1152],[162,257,4104,528,1088],[2049,4100,40,1040,576,384],[1026,516,2064,288,192],[136,272,1056,2112,4608],[2050,1028,72,544,4224],[129,24,2080,4160]],0x98a765432109a8765432108a9765432108a9674532108a9674532108a9765432108a9765432108a9674532108a976543210⟩)
private def part193 : BTree Row := (.leaf ⟨[776,162,148,100,82,49,15],777,777,[[82,776,2176,5120],[4100,2304,1536,1552,1568,1600,1664],[49,136,320,4608,3072],[15,1280,2560,1296,1312,1344,1408],[148,1032,2080,576,4352],[162,1025,260,72,528,6144],[100,4097,1026,2056,272,640],[513,1028,24,4128,2112,384],[514,2064,288,4160,1152],[257,2052,544,1088,4224],[2049,258,516,4104,1040,192],[129,2050,4112,1056],[65,4098,40]],0x98a7645312098a7654321098a765432109a8764531209a8765432109a8765432108a9765432108a9674532108a9674532108a9765432108a9765432108a9674532108a976543210⟩)
private def part194 : BTree Row := (.leaf ⟨[280,168,148,100,82,49,15],281,705,[[15,2064,1056,4160,384,896],[513,2056,4112,1280,1282,1284,1312,1344,1408],[2050,1040,4224,768,769,772,800,832],[100,257,130,4104,2560,1281],[1536,1537,1538,1540,1544,1552,1568,1600,1664,1792],[129,1026,260,576,6144,1058],[514,4100,2080,1088,770,1089,1096,1216],[2049,1032,544,192,4352],[82,1025,288,2176,4608],[280,516,4128,2112,1152,1153,1154],[168,65,258,2052,528,5120],[49,4098,1028,72,640,2304],[148,4097,34,520,320,3072]],0x13c0000000013b0000000013a00000000139000000001380000000013700000000136a9758642031a97586420310000000013500000000134⟩)
private def part195 : BTree Row := (.leaf ⟨[321,168,148,100,82,49,15],322,322,[[4128,1536,1537,1538,1540,1544,1552,1600,1664,1792],[15,2064,544,192,4352,1568],[148,2049,258,72,1056,4608],[100,129,1026,520,4112,2304],[1088,2176,768,770,772,776,784,800],[168,321,4098,516,3072],[82,1025,4104,2080,384,896],[4100,2056,528,288,1152,1153,1154,1216],[2050,260,24,640,5120,641,704],[4160,1280,2560,1282,1284,1288,1296,1312,1408],[4097,514,264,1040,2112,642],[513,34,2052,1032,272,4224,1096],[49,130,1028,576,6144,386,584]],0x8a9674512308a976543210a8967451230a8976543210⟩)
private def part196 : BTree Row := (.leaf ⟨[328,168,148,100,82,49,15],329,329,[[520,2112,1280,1281,1282,1284,1296,1312,1408],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[148,257,34,1088,4608],[1026,2056,4224,768,769,772,784,800],[2050,4100,272,1056,576,704],[15,528,4128,1152,2304,1216],[100,4097,24,384,3072,386,896],[65,258,1032,4112,544,2176],[82,168,1025,4352,2560],[513,130,260,2064,4160,1154],[129,514,1028,4104,2080,770],[49,328,2052,640,5120,642],[2049,4098,516,1040,288,192]],0x8a9674512308a9765432108a9674512308a976543210a8967451230a8976543210a8967451230a8976543210a9867451230⟩)
private def part197 : BTree Row := (.leaf ⟨[448,168,148,100,82,49,15],449,449,[[15,448,2560,5120],[4352,1536,1537,1538,1540,1544,1552,1568,1600,1664],[82,2049,516,4104,288,1312],[4128,768,3072,769,770,772,776,784],[2080,4160,1280,1281,1282,1284,1288,1296,1792],[148,257,2050,1056,576],[129,1026,2052,72,4112,544,800],[168,513,258,1040,6144],[49,514,260,1032,2112,4224],[100,4098,2056,528,1152],[4097,34,520,272,1088,2176],[1025,4100,264,2064,640],[65,130,1028,24,2304,4608]],0x8a9674512308a9674512308a9765432108a9765432108a9674512308a976543210a8967451230a8967451230a8976543210a8976543210a8967451230a8976543210⟩)
private def part198 : BTree Row := (.leaf ⟨[769,168,148,100,82,49,15],770,770,[[82,168,769,5120],[15,2064,384,4608],[148,34,1088,6144,1344,1600],[100,4098,2056,1152,1408,1664],[2050,260,4104,528,1056,192],[1025,516,24,4160,2304],[129,2112,4352,1536,1538,1540,1544,1552,1568],[65,4224,1280,2560,1282,1284,1288,1296,1312],[2049,514,1032,272,4128],[49,258,4100,576,3072],[4097,1026,2052,72,288,640],[130,1028,520,4112,2080,320],[264,1040,544,2176]],0x8a9765432108a9674512308a9674512308a9765432108a9765432108a9674512308a976543210⟩)
private def part199 : BTree Row := (.leaf ⟨[770,168,148,100,82,49,15],771,771,[[168,770,2049,5120],[15,320,4608,3072],[4097,1280,2560,1284,1288,1296,1312,1344,1408],[4098,2304,1536,1540,1544,1552,1568,1600,1664],[148,1025,34,2056,576,4352],[100,1026,272,640,6144],[82,2052,520,288,1152],[49,2050,516,4104,1088,384],[513,264,1040,4128,192],[257,1032,528,4160,2176],[260,72,2064,1056,4224],[129,1028,4112,544,2112],[65,130,4100,24,2080]],0x98a765432109a8765432108a9765432108a9674512308a9674512308a9765432108a9765432108a9674512308a976543210⟩)
private def part200 : BTree Row := (.leaf ⟨[772,168,148,100,82,49,15],773,773,[[82,168,772,2049,5120],[15,2304,1536,1552,1568,1600,1664],[49,130,320,4608,3072],[4097,34,1280,2560,1296,1344,1408],[148,1026,2080,576,4352],[100,1032,272,640,6144],[1025,528,4128,2112,384],[520,2064,288,4160,1152],[513,258,2056,1088,4224],[257,514,2052,4104,1040,192],[65,1028,264,4112,544,2176],[129,4098,72,1056,1312],[2050,4100,24]],0x98a6745123098a7654321098a765432109a8674512309a8765432109a8765432108a9765432108a9674512308a9674512308a9765432108a9765432108a9674512308a976543210⟩)
private def part201 : BTree Row := (.leaf ⟨[385,280,148,100,82,49,15],386,673,[[15,2080,576,5120,704,832],[1536,1537,1538,1540,1544,1552,1568,1600,1664,1792],[148,34,1032,2304,4608,1096],[4097,72,160,1280,2560,1282,1284],[1025,130,260,520,2064,4160],[258,2052,136,4112,544,1088,1089],[280,513,2050,1028,4128,192],[40,1040,2112,4224,768,770,772],[2049,4100,288,1152,800,1154,1160,1216],[82,516,1056,6144,1064,1184,1312],[100,385,4098,528,3072],[65,1026,2056,640,4352,1058],[49,514,4104,320,2176,1344]],0x141a9658741032a9658741032000000001400000000013f0000000013e0000000013d⟩)
private def part202 : BTree Row := (.leaf ⟨[416,280,148,100,82,49,15],417,578,[[4097,1032,2064,192,768,770,772,1064],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[15,1040,2080,320,4224,832],[82,129,260,4104,1056,2560],[2049,4098,136,544,1088,1344],[148,257,514,72,4128,1096],[100,513,130,2056,5120,769],[1028,2112,640,4352,641,642,648],[416,1025,2050,4100,520,1089],[49,258,576,3072,584,704],[40,528,4160,2176,1280,1281,1282,1284],[34,516,4112,1152,2304,1153,1160,1216],[280,65,1026,2052,4608,1058,1154]],0x1440000000014300000000142⟩)
private def part203 : BTree Row := (.leaf ⟨[546,280,148,100,82,49,15],547,642,[[4097,2080,1536,1540,1544,1552,1600,1664,1792],[1025,258,4100,40,576,2176],[49,1028,4104,192,2304,704],[82,513,2056,4128,384,1537],[136,2064,1280,4608,1281,1282,1284,1312,1344],[2052,528,1152,1153,1154,1160,1184,1216,1408],[129,1026,516,72,4112,288],[4098,1032,2112,768,769,772,896,1064],[100,257,2050,640,5120,648],[2049,130,260,520,1056,4160],[148,1088,4352,2560,1089,1096],[15,1040,160,320,6144,832],[280,546,65,4224,3072]],0x145a7985463021a7985463021⟩)
private def part204 : BTree Row := (.leaf ⟨[552,280,148,100,82,49,15],553,643,[[2056,160,1536,1537,1538,1540,1552,1600,1792],[49,258,4104,640,3072,704],[552,1280,6144,1281,1282,1284,1344,1408],[82,129,4100,1056,2560,1312],[280,65,514,1028,2080,4224],[100,1025,4098,528,384],[2064,4128,1088,768,769,770,772,896,1096],[4160,1152,2304,1153,1154,1160,1184,1664],[2049,34,516,192,4352,1216],[148,4097,2050,1032,320,832],[15,288,576,2176,5120],[513,1026,260,136,4112,2112],[257,130,2052,72,1040,4608]],0x9a8756432019a8765432100000000014700000000146a7984563012⟩)
private def part205 : BTree Row := (.leaf ⟨[641,280,148,100,82,49,15],642,642,[[15,4112,1056,320,2560],[49,1032,4224,768,772,832],[192,1536,6144,1538,1540,1544,1552,1568,1792],[2056,1280,4608,1281,1282,1284,1312,1344,1408],[4097,258,2064,1152,770,1160,1184,1216],[257,1026,4100,40,576,2176],[148,2080,1088,4352,1600],[100,514,384,3072],[130,2052,520,288,4160,1154],[82,2049,1028,4104,544,800],[280,1025,4098,516,160,2112],[641,2050,260,72,1040,4128],[65,34,136,528,2304,5120]],0x9a8756432019a8756432019a8765432109a876543210⟩)
private def part206 : BTree Row := (.leaf ⟨[648,280,148,100,82,49,15],649,649,[[648,65,34,2304,5120],[15,2176,1536,1552,1568,1600,1792],[4112,1280,2560,1281,1282,1284,1312,1344,1408],[148,4104,768,3072,769,770,800,832],[280,129,4128,2112,1538,1540],[100,2049,258,1152,4608],[49,1026,576,384,6144],[82,257,2052,1032,544,4224],[4097,514,2056,288,1088,1216],[1025,130,4100,2080,320,1537],[513,260,2064,1056,4160,1184],[4098,516,72,1040,160,772],[2050,1028,40,528,192,4352]],0x9a8756432019a8765432109a8756432019a8756432019a8765432109a876543210⟩)
private def part207 : BTree Row := (.leaf ⟨[672,280,148,100,82,49,15],673,673,[[15,672,2112,5120],[280,4097,2050,1088,1216,1600],[136,2080,1536,1537,1538,1540,1552,1792],[40,4224,768,3072,769,770,772,832],[4104,528,1280,1281,1282,1284,1312,1344,1408],[100,2049,1026,384,4608],[82,257,516,1056,6144],[49,4098,2052,520,320,1152],[148,1025,258,2056,4128,576],[65,260,1032,4112,2176,1544],[130,1040,288,4160,2560],[513,34,1028,2064,192,4352],[129,514,4100,72,2304]],0x9a8765432109a8756432019a8765432109a8756432019a8756432019a8765432109a876543210⟩)
private def part208 : BTree Row := (.leaf ⟨[769,280,148,100,82,49,15],770,770,[[100,769,2050,5120],[15,384,4608,3072],[82,516,2056,4128,1152,1408],[2049,520,4224,1280,1282,1284,1312,1344],[280,129,1536,6144,1538,1540,1568,1600],[148,34,1032,4160,2304,1544],[1025,40,528,2112,4352],[49,514,260,136,1088],[4098,2052,1040,288,192,1552],[130,4104,2064,1056,576],[1026,4100,544,320,2176],[65,258,1028,4112,160,2560],[4097,72,2080,640,1664]],0x9a8756432019a8765432109a8765432109a8756432019a8765432109a8756432019a8756432019a8765432109a876543210⟩)
private def part209 : BTree Row := (.leaf ⟨[772,280,148,100,82,49,15],773,773,[[82,772,2056,160,5120],[15,4112,1280,2560,1312,1344,1408],[100,280,129,4608,3072],[4100,2304,1536,1537,1538,1544,1552,1568,1600,1664],[49,2050,576,1152,4352],[257,1026,4128,2112,640],[148,65,258,1032,544,6144],[520,2080,1088,4224],[1025,514,4104,2064,288,192],[513,1056,4160,2176],[4097,34,2052,72,1040,384],[2049,130,1028,40,528,320],[4098,136]],0x9a8756432019a8765432109a8756432019a8765432109a8765432109a8756432019a8765432109a8756432019a8756432019a8765432109a876543210⟩)
private def part210 : BTree Row := (.leaf ⟨[800,280,148,100,82,49,15],801,801,[[15,800,2176,5120],[49,2050,1280,4608,1344,1408],[100,280,4098,640,3072],[4128,2304,1536,1537,1538,1540,1544,1552,1600,1664],[82,40,1152,4352,2560],[148,258,1056,576,6144],[257,1026,520,2112,4224],[1025,514,260,2056,4112,192],[513,1032,2080,4160,384],[2049,34,4100,136,528,1088],[129,516,72,1040],[65,130,1028,4104,2064],[4097,2052,160,320]],0x9a8765432109a8756432019a8765432109a8756432019a8765432109a8765432109a8756432019a8765432109a8756432019a8756432019a8765432109a876543210⟩)
private def part211 : BTree Row := (.leaf ⟨[385,290,148,100,82,49,15],386,578,[[136,1536,6144,1537,1538,1540,1552,1568,1600,1792],[49,4098,576,3072,584,704,832],[148,1025,514,40,4160,2304],[82,385,2056,1056,4608],[1032,2080,4224,768,772,784,1096],[2052,264,4112,544,1088,1089,1216],[260,4104,528,2112,1152,1154,1184],[2049,640,1280,642,672,1284,1288,1296,1344],[100,4097,2050,272,648,1160,1544,1664],[15,1040,192,4352,2560],[65,1026,4100,520,2064,160,776],[290,516,72,2176,5120],[513,130,1028,24,4128,320]],0x8a7964531208a97654321000000000148a8796453120a8976543210⟩)
private def part212 : BTree Row := (.leaf ⟨[392,290,148,100,82,49,15],393,393,[[2112,1536,1537,1538,1540,1544,1552,1568,1664,1792],[15,528,2080,192,4352,1216],[148,4128,576,3072,577,584,832],[257,1026,4100,2064,640,672,704],[100,513,2050,4104,1040,641,769],[514,40,1280,6144,642,1281,1284,1296,1344],[49,130,260,72,2560,5120],[2056,4160,1152,768,772,784,1153,1154,1184],[4097,2052,272,160,1088,1096,1600],[82,129,1032,2304,4608],[392,1025,4098,544,1089],[290,65,1028,520,4112,2176],[2049,516,24,1056,320,4224]],0x8a7964531208a976543210a8796453120a8976543210⟩)
private def part213 : BTree Row := (.leaf ⟨[448,290,148,100,82,49,15],449,449,[[15,448,2064,544,5120],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[49,2052,1032,4608,1096,1160,1288],[82,2049,1028,520,4352,648],[260,72,4112,1152,2560,1153,1154,1184],[100,264,1040,640,641,642],[129,2050,4128,576,1280,584,1284,1296],[1026,4160,2176,768,769,772,776,784],[148,257,514,4104,2080,1088],[1025,4098,24,160,2112,672,1281],[290,513,4100,136,3072,577],[65,40,528,4224,2304,1089],[4097,130,516,2056,272,1056]],0x8a7964531208a976543210a8796453120a8976543210⟩)
private def part214 : BTree Row := (.leaf ⟨[577,290,148,100,82,49,15],578,578,[[15,2080,4160,768,896],[148,290,577,4104,3072],[1536,6144,1538,1540,1544,1552,1568,1664,1792],[2064,1152,4608,1153,1154,1160,1184,1216,1408],[2050,4128,640,1280,1281,1284,1288,1296,1344],[4100,24,1088,384,2560],[82,1032,544,4224,2304],[100,129,520,1040,4352],[2049,4098,516,136,272,1056],[4097,1028,264,528,160,2112],[1025,130,2056,4112,320],[257,1026,2052,40,192],[49,514,260,72,2176,5120]],0x87a946531028a7964531208a976543210a8795463021a8795463021a8795463021a8975643201a8975643201a8975643201⟩)
private def part215 : BTree Row := (.leaf ⟨[584,290,148,100,82,49,15],585,585,[[148,290,584,2049,5120],[15,384,6144,896,1408],[260,4104,1040,640,641,642,672],[4160,2304,1536,1537,1538,1540,1552,1568,1664],[49,2050,264,1088,4608,1216],[100,4097,130,1032,272,2560],[4128,2176,1280,1281,1284,1288,1296,1344,1792],[2112,1152,768,772,784,1153,1154,1160,1184],[257,4098,24,544,192,3072],[129,4100,2056,528,1056,320],[82,1025,516,136,2080,4352],[513,1026,2052,4112,160,769],[65,514,1028,40,2064,4224]],0x78a946531028a7964531208a976543210⟩)
private def part216 : BTree Row := (.leaf ⟨[641,290,148,100,82,49,15],642,642,[[136,2080,768,5120,772,784,832],[15,4160,2304,1536,1552,1568],[148,257,1026,72,544,6144],[2050,4112,1280,1281,1284,1288,1344,1408,1792],[49,2176,4352,1538,1540,1544,1600],[65,260,2064,1152,4608,1154,1160,1184],[82,2052,520,1056,4224,776],[4098,1028,2056,272,160,576],[641,4100,1032,320],[290,2049,4104,528,1088,1216],[4097,40,1040,192,2560,1296],[1025,130,516,264,4128,2112],[100,514,24,384,3072]],0x9a8765432109a8765432108a7964531208a976543210⟩)
private def part217 : BTree Row := (.leaf ⟨[642,290,148,100,82,49,15],643,643,[[100,642,4097,264,3072],[2050,4224,1536,1537,1540,1544,1552,1568,1600,1792],[15,2080,1280,4608,1296,1344,1408],[148,290,520,2112,5120],[49,4100,1032,2560,1160,1288],[82,260,4104,2176,772,1284],[65,1152,768,6144,776,784,1184],[257,2052,136,1040,4128,576],[1025,516,72,2064,160,4352],[2049,4098,272,544,1088,1216],[1028,40,528,4160,384],[129,2056,4112,1056,320,832],[513,1026,24,192,2304]],0x9a7864531209a8765432109a8765432108a9756432018a7964531208a976543210a9786453120⟩)
private def part218 : BTree Row := (.leaf ⟨[648,290,148,100,82,49,15],649,649,[[290,648,1025,2064,4160],[2080,1280,4608,1288,1296,1344,1408],[15,1152,768,6144,784,1184,1216],[148,4128,576,3072,832],[2056,4224,1536,1537,1538,1540,1552,1568,1600,1792],[82,129,1032,4352,2560],[100,513,130,4104,1040,2304],[24,544,2112,384,5120],[49,514,260,1088,2176],[257,4098,1028,40,528,192],[2049,1026,516,4112,160,320],[65,2050,4100,264,1056],[4097,2052,72,272]],0x9a7864531209a7864531209a8765432109a8765432109a8765432109a8765432108a7964531208a976543210a9786453120a9786453120⟩)
private def part219 : BTree Row := (.leaf ⟨[672,290,148,100,82,49,15],673,673,[[672,65,1028,4352],[49,2056,1152,4608,1216,1408],[15,4224,768,3072,784,832],[4097,136,1280,2560,1296,1344],[82,1536,6144,1537,1540,1544,1792],[148,290,2049,4104,576,1600],[129,1026,260,40,4112,2112,1538],[100,257,1032,528,2176],[513,2050,1056,4160,384],[4098,2052,264,1040,192,1552],[1025,4100,520,2064,320],[130,516,72,272,2080,5120],[514,24,4128,1088,2304]],0x9a7864531209a7864531209a7864531209a8765432109a8765432109a8765432109a8765432109a8765432108a7964531208a976543210a9786453120a9786453120a9786453120⟩)
private def part220 : BTree Row := (.leaf ⟨[704,290,148,100,82,49,15],705,705,[[15,704,2304,5120],[49,2056,1280,4608,1344,1408],[148,290,520,4160,3072],[82,1032,2176,4352,1544],[100,24,1152,768,6144],[65,264,1056,4224,2560],[4104,2112,1536,1537,1538,1540,1552,1568,1792],[257,4098,2052,136,1040,544],[1025,2050,260,72,528,4128],[513,130,4100,272,2080,1088],[2049,514,1028,40,4112,384],[4097,1026,516,2064,160,320],[129]],0x9a7864531209a7864531209a7864531209a7864531209a8765432109a8765432109a8765432109a8765432109a8765432108a9756432018a7964531208a976543210a9786453120a9786453120a9786453120a9786453120⟩)
private def part221 : BTree Row := (.leaf ⟨[385,296,148,100,82,49,15],386,386,[[2050,1536,1537,1540,1544,1552,1568,1600,1664,1792],[385,2052,1032,528,4128,1096],[15,2064,160,1088,4608,1344],[148,296,4097,514,2112,1538],[1152,768,6144,770,772,784,1160,1184,1216],[513,136,2080,4160,1280,1282,1284,1296],[65,640,4352,3072,642,648,672],[1025,130,516,72,4112,2304],[82,2049,260,520,1056,4224],[34,4100,1040,576,584,832],[49,258,2056,192,5120,704],[100,1026,4104,272,2560,1154],[4098,1028,24,544,320,2176]],0x8a9756432017a8964531208a976543210a8975643201a7896453120a8976543210⟩)
private def part222 : BTree Row := (.leaf ⟨[386,296,148,100,82,49,15],387,387,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[49,386,2052,72,5120,584],[514,4100,272,2080,1088,1096,1216],[148,296,4097,576,3072],[4098,1152,768,772,784,832,1153,1160,1184],[82,2049,1028,136,544,4352],[100,257,1026,24,4224,2560],[15,528,4128,320,2176,1344],[129,260,520,4112,1056,2112],[1025,516,4104,192,2304],[2050,640,1280,648,672,704,1281,1284],[65,2056,1040,160,4608,1296],[513,34,1032,2064,4160,641,769]],0x8a9756432017a8964531208a976543210a8975643201a7896453120a8976543210⟩)
private def part223 : BTree Row := (.leaf ⟨[448,296,148,100,82,49,15],449,449,[[15,448,1536,6144,1552,1568],[4112,2080,1537,1538,1540,1544,1600,1664,1792],[49,4098,1028,520,2304,648],[2056,272,640,5120,641,642,672],[65,1026,516,24,4128,1154,1282],[72,4224,768,3072,769,770,772,784],[82,1152,4352,2560,1153,1160,1184],[4097,34,576,2176,1280,584,1284,1296],[148,257,2050,1032,544,1096],[100,1025,136,2064,4608,1281],[513,130,260,4104,1056,2112],[296,129,514,2052,1040,4160],[2049,258,4100,528,160,1088]],0x8a9756432017a8964531208a976543210a8975643201a7896453120a8976543210⟩)
private def part224 : BTree Row := (.leaf ⟨[584,296,148,100,82,49,15],585,585,[[65,34,2064,384,5120,896],[4128,2176,1280,1281,1282,1284,1296,1344,1792],[4160,2304,1536,1537,1538,1540,1552,1568,1664],[148,296,513,4098,3072],[584,2052,1152,1153,1154,1184,1408],[136,768,6144,769,770,772,784,1160],[100,2049,258,4104,1040,640],[49,1026,320,4224,2560],[15,4112,544,1088,1216],[82,129,260,1032,2080,4608],[4097,514,1028,272,160,2112],[257,130,4100,2056,528,1056],[1025,2050,516,24,192,4352]],0x78a946531027a8964531208a976543210a8975643201a8975643201a8975643201⟩)
private def part225 : BTree Row := (.leaf ⟨[641,296,148,100,82,49,15],642,642,[[82,296,641,4100,3072],[1536,6144,1538,1544,1552,1568,1600,1792],[4097,1056,768,770,784,832],[65,34,24,4224,2304,1540],[72,2080,1280,4608,1281,1282,1284,1296,1408],[2049,260,1152,772,1154,1160,1184,1216],[100,130,1040,4352,2560],[15,4112,544,1088,2176,1344],[49,4098,2052,1032,576,384],[148,2050,520,320,5120],[258,1028,2056,528,4128,192],[1025,514,4104,272,160,2112],[257,1026,516,136,2064,4160]],0x9a8765432108a9756432017a8964531208a976543210⟩)
private def part226 : BTree Row := (.leaf ⟨[642,296,148,100,82,49,15],643,643,[[296,642,65,2064,5120],[15,1536,6144,1552,1568,1600,1792],[82,2176,4352,1537,1540,1544],[72,4128,1280,2560,1281,1282,1284,1296,1408],[34,136,768,3072,769,772,784,832],[1152,2304,4608,1160,1184,1216],[100,257,4098,520,1040],[148,4097,2056,544,1088,1344],[1025,2052,4104,528,160,320],[49,2050,260,1032,576,4224],[513,1026,4100,272,2080,192],[129,258,516,4112,1056,2112],[2049,1028,24,4160,384]],0x9a8765432108a9756432018a9756432017a8964531208a976543210⟩)
private def part227 : BTree Row := (.leaf ⟨[648,296,148,100,82,49,15],649,649,[[82,648,2304,5120],[296,2176,1536,1537,1538,1540,1552,1600],[15,4112,2560,1216,1344,1408],[65,2064,1056,4352,1184,1568],[1032,4224,768,769,770,772,784,832],[4104,160,2112,1280,1281,1282,1284,1296,1792],[148,4097,1026,2056,544,320],[100,129,514,1040,6144],[49,258,4100,576,3072],[257,130,2052,528,4128,1088],[1025,2050,516,24,4160,384],[513,4098,260,72,2080,1152],[2049,34,1028,272,192,4608]],0x9a8765432109a8765432109a8765432108a9756432017a8964531208a976543210⟩)
private def part228 : BTree Row := (.leaf ⟨[672,296,148,100,82,49,15],673,673,[[15,672,1040,2304],[296,2050,516,4112,1088,1216],[136,2080,4352,1536,1537,1538,1540,1552,1600],[2056,1280,4608,1281,1282,1284,1296,1344,1408],[72,4224,768,3072,769,770,772,784],[1025,514,4100,24,2112,384],[148,257,1026,576,6144],[100,513,4098,1032,272,2176],[82,129,2560,5120],[49,258,2052,520,4160,1152],[65,130,260,4104,528,1056],[2049,1028,4128,320,832],[4097,34,2064,192,1544,1792]],0x9a8765432109a8765432109a8765432109a8765432108a9756432017a8964531208a976543210⟩)
private def part229 : BTree Row := (.leaf ⟨[642,385,148,100,82,49,15],643,643,[[1025,4104,288,192,2560],[642,1280,6144,1284,1288,1296,1312,1344],[4224,2304,1536,1537,1540,1544,1552,1568,1600],[15,272,160,4160,3072,784],[49,1026,260,72,2176,4608],[2049,4112,1152,768,772,776,800,1216],[148,4097,258,520,2080,1088],[82,2052,1032,544,4352,1160],[513,2050,4100,40,1040,320],[4098,516,264,1056,2112,1184],[100,385,2056,528,5120],[34,1028,24,576,832],[65,136,2064,4128,1282,1792]],0x89a7564320189a756432018a9765432108a9765432108a976543210⟩)
private def part230 : BTree Row := (.leaf ⟨[648,385,148,100,82,49,15],649,649,[[648,1280,6144,1282,1284,1296,1312,1344],[385,4100,2056,1536,1538,1552,1568,1600],[100,4098,1032,528,1288],[2176,768,5120,770,784,800,832],[82,1025,260,4104,2080,1537],[15,272,4128,1088,2560,1216],[49,130,1028,576,2304],[65,514,40,2064,1152,4352],[148,4097,1026,264,544,2112],[2050,516,72,1040,288,4224],[513,258,2052,24,1056,4160,1184],[160,320,4608,3072],[2049,34,4112,192,772,1540,1792]],0x9a8765432108a9756432018a9756432018a9765432108a9765432108a976543210⟩)
private def part231 : BTree Row := (.leaf ⟨[385,296,152,100,82,49,15],386,386,[[4100,1536,1537,1538,1544,1552,1568,1600,1664,1792],[100,385,4098,520,3072],[15,1040,4128,192,2560,1296],[1025,130,20,2080,576,4352,584],[296,513,1026,132,4112,2112],[2176,768,5120,770,772,784,832],[4097,2050,1032,272,640,644,672,704],[152,65,544,1280,6144,1282,1284],[49,2056,320,1152,4608,1154,1156],[34,2052,528,1088,1096,1216,1344],[82,516,4104,160,2304,1184],[258,1028,72,2064,4224,1540],[2049,514,260,1056,4160,642]],0x7a9846531027a8964531207a986543210a7984653102a7896453120a7986543210⟩)
private def part232 : BTree Row := (.leaf ⟨[386,296,152,100,82,49,15],387,387,[[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[152,65,516,4128,3072],[129,514,2052,4112,1088,1096,1344],[49,2050,260,576,5120,584,704],[82,2049,1028,4104,544,1156,1284],[4098,2056,160,768,769,772,784,832,1792],[72,640,1280,6144,644,672,1281,1296],[20,1152,4352,1153,1184,1216,1664],[15,1056,320,2176,4608],[257,34,132,1032,528,2112],[1025,4100,520,272,2080,192],[100,386,4097,1040,2560],[296,513,1026,2064,4160,641]],0x7a9846531027a8964531207a986543210a7984653102a7896453120a7986543210⟩)
private def part233 : BTree Row := (.leaf ⟨[448,296,152,100,82,49,15],449,449,[[15,448,2064,1056,4608],[2049,4100,1536,1538,1544,1552,1568,1600,1664,1792],[20,640,2304,5120,641,642,672],[49,1026,260,520,2112,1154],[2050,1032,160,4160,768,769,772,784],[82,4104,1152,2560,1153,1156,1184],[2080,576,4224,1280,584,1281,1282,1284,1296],[296,513,130,1040,6144],[152,65,514,1028,4128,770],[129,258,2052,4112,544,1088,1096],[257,4098,132,72,528,3072],[4097,34,516,2056,272,644,1540],[100,1025,2176,4352,1537]],0x7a9846531027a8964531207a986543210a7984653102a7896453120a7986543210⟩)
private def part234 : BTree Row := (.leaf ⟨[584,296,152,100,82,49,15],585,585,[[15,192,768,5120],[82,296,129,516,3072],[1536,6144,1537,1538,1540,1552,1568,1664,1792],[2064,1152,4608,1153,1154,1156,1184,1216,1408],[4224,1280,2560,1281,1282,1284,1296,1344],[152,513,2050,260,4128,1088],[49,2052,1032,4160,384,896],[584,34,20,2176,4352],[65,130,4104,528,1056,2304],[100,257,1026,2056,4112,640],[1025,258,4100,160,2112],[2049,4098,1028,272,544],[4097,514,132,1040,2080,320]],0x78a946531027a8964531207a986543210a8795463021a8795463021a7894563012a8795463021a8975643201a7984653102a8975643201a8975643201⟩)
private def part235 : BTree Row := (.leaf ⟨[641,296,152,100,82,49,15],642,642,[[82,296,641,2052,5120],[15,2112,4224,1536,1552,1568,1792],[72,160,768,3072,770,772,784],[49,6144,1538,1540,1544,1600],[2080,1280,4608,1281,1282,1284,1296,1344,1408],[257,4104,1152,2560,1154,1156,1184,1216],[100,4097,258,520,1040,2176],[152,2049,4098,260,544,1088],[1025,2050,132,272,4128,576],[130,1028,2056,4112,320,832],[1026,4100,528,192,2304],[34,516,1032,2064,4160,384],[65,514,20,1056,4352]],0x9a8765432107a9846531027a8964531207a986543210⟩)
private def part236 : BTree Row := (.leaf ⟨[642,296,152,100,82,49,15],643,643,[[296,642,20,2112,5120],[15,4224,768,3072,784,832],[4128,1280,2560,1282,1284,1296,1344,1408],[4098,2176,1536,1537,1540,1544,1552,1568,1600,1792],[65,516,4104,2064,1152,772,1184],[100,129,1040,2304,4608],[82,2049,1028,544,4352,1156],[152,257,1026,4100,2080,576],[1025,34,2052,72,4112,384],[49,132,1032,320,6144],[4097,260,2056,528,192,1216],[513,2050,272,1056,4160],[258,520,160,1088]],0x9a7864531209a8765432108a9756432017a9846531027a8964531207a986543210a9786453120⟩)
private def part237 : BTree Row := (.leaf ⟨[644,296,152,100,82,49,15],645,645,[[82,296,644,2049,5120],[15,4112,2560,1216,1344,1408],[4104,2176,1536,1537,1538,1552,1568,1600,1792],[4224,768,3072,770,784,832],[100,129,2056,1280,4608,1282,1296],[4098,20,576,1152,2304,1184],[152,1026,544,2112,4352],[513,2050,260,1040,160,4160],[49,514,1088,384,6144],[1025,130,2052,528,4128,320],[257,34,1028,520,2064,192],[65,4100,1032,272,2080,1544],[4097,258,72,1056]],0x9a7864531209a7864531209a8765432109a8765432109a8765432107a9846531027a8964531207a986543210a9786453120⟩)
private def part238 : BTree Row := (.leaf ⟨[672,296,152,100,82,49,15],673,673,[[672,20,72,2304,5120],[49,2050,1152,4608,1216,1408],[4097,34,132,768,3072,784,832],[129,4098,516,1280,1296,1344],[82,296,1536,6144,1537,1540],[65,4100,2176,1538,1544,1552,1792],[152,2049,1088,4352,1600],[513,130,260,4104,1040,2112],[100,1025,514,2064,384],[258,2052,1032,528,4128,192],[257,1026,2056,4112,576],[1028,520,2080,320,4224],[15,272,1056,4160,2560]],0x9a7864531209a7864531209a7864531209a8765432109a8765432109a8765432109a8765432107a9846531027a8964531207a986543210a9786453120a9786453120a9786453120⟩)
private def part239 : BTree Row := (.leaf ⟨[642,385,152,100,82,49,15],643,643,[[100,385,520,6144,1544],[49,642,72,4352,3072],[4224,1280,2560,1282,1284,1288,1296,1312,1344],[1025,4098,2052,192,768,784,800],[2050,40,1536,1537,1540,1552,1600,1792],[264,2064,1152,4608,1156,1184,1216],[82,2049,260,160,5120,772],[15,1040,4128,576,2176,832],[34,516,1032,272,4160],[4097,1026,20,2056,544,320],[152,65,4100,1056,2304,1568],[513,258,132,4112,2080,1088],[1028,4104,528,288,2112]],0x89a7564320179a846531028a9765432107a9864531207a986543210a6549872310⟩)
private def part240 : BTree Row := (.leaf ⟨[546,280,224,148,82,49,15],547,578,[[2049,258,4224,1536,1540,1544,1552,1600],[130,4112,288,1088,2560,1089,1092,1096],[148,4104,1056,768,769,832],[129,2052,40,528,320,5120],[65,4098,516,1032,2064,772,1064,1160],[260,520,4128,2112,1152,1153,1154],[640,1280,6144,648,1281,1282,1284,1312,1344],[82,4097,36,2056,896,1408,1664,1792],[280,513,2050,1028,4160,641,1060],[15,224,1040,2304,4608],[546,257,68,136,3072],[1025,4100,72,2080,384,1537],[49,1026,576,2176,4352,580,584]],0x149⟩)
private def part241 : BTree Row := (.leaf ⟨[552,280,224,148,82,49,15],553,553,[[4112,1280,2560,1281,1282,1284,1312,1344,1408],[82,552,1028,2176,4352],[2056,4128,1536,1537,1538,1540,1552,1600,1664],[15,224,528,2304,5120],[130,4104,2112,768,769,1792],[513,1026,2052,72,288,4224],[49,258,516,4160,1152,1160],[129,514,36,1040,320,6144],[4097,2050,260,1032,576],[2049,136,1056,770,772,832],[1025,4098,68,2064,384,896],[280,65,34,4100,640,3072],[148,257,2080,1088,4608,1096]],0x9a8567430129a8576430219a8657431029a8756432019a8675431209a876543210a9856743012a9857643021a9865743102a9875643201⟩)
private def part242 : BTree Row := (.leaf ⟨[769,280,224,148,82,49,15],770,770,[[224,769,2052,5120],[130,36,320,4608,3072],[4104,1280,2560,1282,1284,1312,1344,1408],[280,1536,6144,1538,1540,1568,1600,1664],[82,129,1032,4128,2304,1544],[148,1025,544,2112,4352],[49,258,4100,2056,576,1152],[4098,2064,288,1088,640],[15,1040,2080,4160,384,1552],[2050,516,72,1056,4224],[65,34,260,520,4112,2176],[2049,514,1028,136],[4097,1026,68,40,528]],0x9a8576430219a8567430129a8576430219a8756432019a8657431029a8756432019a8765432109a8675431209a876543210⟩)
private def part243 : BTree Row := (.leaf ⟨[321,290,224,148,82,49,15],322,393,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[514,260,40,1040,2112,4224],[224,4097,1026,2052,768,776,784],[1025,130,36,2056,272,576],[148,290,513,72,5120],[264,528,4128,1088,2176,1092],[2049,4098,520,1280,552,584,648,1284,1296],[49,4100,1032,2560,1096,1160,1288],[68,24,640,4352,3072,641,642],[15,2080,4160,384,896,1408],[321,2050,1028,136,4112,544],[516,4104,2064,1152,548,580,772,1153,1154],[82,129,1056,2304,4608,1060,1064]],0x8a976543210a89765432100000000014a⟩)
private def part244 : BTree Row := (.leaf ⟨[324,290,224,148,82,49,15],325,578,[[4097,1536,1538,1540,1544,1552,1568,1600,1664,1792],[1025,72,4112,2080,384,1537],[2049,514,36,136,272,5120],[49,130,520,3072,584,776],[82,257,1028,40,2176,4608],[2052,4128,576,1280,1281,1288,1296,1408],[2050,4100,1032,768,769,784,1064,1096,1160],[516,24,2112,1152,4352,1153,1154],[148,290,65,4104,2560,1089],[2064,1056,4160,640,641,642,648,896,1060],[15,528,1088,4224,2304],[324,129,4098,2056,1040,544],[224,513,1026,264,6144]],0x8a9765432100000000014f0000000014e0000000014da89765432100000000014c0000000014b⟩)
private def part245 : BTree Row := (.leaf ⟨[328,290,224,148,82,49,15],329,329,[[2056,1536,1537,1538,1540,1552,1568,1600,1664,1792],[328,129,1026,2052,528,4128],[148,257,4104,576,1281],[65,544,1280,6144,552,1284,1296,1408],[49,514,260,136,4160,3072],[82,4097,1028,520,2080,384],[290,1025,4100,24,2560,1089,1153],[2050,40,1088,4224,768,769,784,1092],[36,2112,640,5120,641,642,648,896],[2049,516,4112,1152,548,580,772,1154,1160],[513,4098,272,1056,2176,577,1060,1064],[15,224,1040,2304,4608],[130,68,1032,2064,4352,1544]],0x8a976543210a8976543210a9857643021⟩)
private def part246 : BTree Row := (.leaf ⟨[392,290,224,148,82,49,15],393,393,[[15,1536,6144,1552,1568,1600,1664,1792],[224,4112,2304,1537,1538,1540,1544],[148,290,1088,2560,1089,1096],[82,392,4097,516,3072,548],[2050,544,4224,1280,552,1281,1284,1296,1344],[129,1028,2056,528,4352,1060,1092],[2049,130,1032,4160,768,772,784,1064],[65,2052,40,272,1152,4608],[1026,2064,4128,576,577,580,584,832,1154],[257,4098,68,520,1056,2176],[1025,514,4100,24,2080,320,1153],[49,260,72,640,5120,642],[513,36,4104,1040,2112,641,769]],0x8a976543210a8976543210⟩)
private def part247 : BTree Row := (.leaf ⟨[548,290,224,148,82,49,15],549,549,[[15,2064,768,5120,832,896],[65,130,264,4608,3072],[2050,4104,1280,1281,1284,1296,1344,1408,1792],[4100,40,2304,1536,1537,1538,1552,1600,1664],[514,4112,2080,1088,384,1089,1092,1096],[548,272,2112,1152,1153,1154],[148,257,1056,576,6144,1064],[224,513,2056,1040,4352],[82,4097,260,136,2560,1160],[2049,1026,520,320,4224],[49,4098,68,1032,2176,1288,1544],[129,1028,72,528,4128,784],[290,1025,2052,24,4160,640]],0x8a976543210a6598472103a6598473102a8967543120a8967543120a8967543120a8967543120a8975643201⟩)
private def part248 : BTree Row := (.leaf ⟨[552,290,224,148,82,49,15],553,553,[[15,2080,768,5120,784,832,896],[148,552,4097,320,3072],[224,4104,1536,1537,1538,1540,1552,1792],[4098,1280,2560,1281,1284,1288,1296,1344,1408],[290,1088,2176,1089,1092,1096,1600],[68,2064,1152,4352,1153,1154,1160,1664],[2049,4100,24,1056,576,384],[82,129,1032,2304,4608],[257,2052,1040,4160,640],[49,1026,516,264,2112,4224],[513,130,1028,72,272,6144],[1025,2050,260,136,528,4128],[65,514,36,2056,4112]],0x9a8765432108a976543210a6598471203a6598471302a8956743012a8957643021a8965743102a8975643201⟩)
private def part249 : BTree Row := (.leaf ⟨[577,290,224,148,82,49,15],578,578,[[15,2080,768,5120,784,896],[148,290,577,4104,3072],[129,2112,4352,1536,1538,1540,1544,1552,1568],[4128,1280,1281,1284,1288,1296,1344,1408,1792],[1152,6144,772,776,1153,1154],[82,36,1032,2304,4608,1160],[224,257,4098,2052,520,1040],[49,514,4100,2056,1088,384],[2050,68,264,4112,640,1664],[2049,1028,136,272,544,4160],[4097,1026,40,528,320,2176],[1025,130,260,24,2560],[516,72,2064,1056,4224]],0x98a7564320198a756432019a8765432109a8765432108a976543210a8975643201a8956743012⟩)
private def part250 : BTree Row := (.leaf ⟨[580,290,224,148,82,49,15],581,581,[[4100,72,2304,1536,1537,1552,1664],[290,580,2049,136,5120],[2080,1280,4608,1281,1284,1288,1296,1344,1408],[15,4128,768,3072,784,896],[148,4097,2112,1538,1544,1568,1792],[36,272,4160,1152,2560,1153,1160],[49,130,260,520,1088,6144],[82,129,2052,264,1056,776],[224,513,4098,2056,1040,769],[257,2050,1032,528,4224],[65,1028,24,544,2176,4352],[1026,4104,2064,320,640],[1025,514,40,4112,384]],0x98a6574310298a6574310289a756432019a8765432109a8765432108a976543210a8965743102a8965743102a8965743102⟩)
private def part251 : BTree Row := (.leaf ⟨[584,290,224,148,82,49,15],585,585,[[15,2064,4160,1536,1568,1664,1792],[148,290,584,2049,5120],[2050,1280,4608,1281,1284,1288,1296,1344,1408],[1026,68,4104,2080,768,769,784,896],[224,24,2304,1537,1538,1540],[49,1152,4352,2560,1154,1160],[513,2052,40,4112,1088,384],[82,1025,4100,264,640],[257,36,2056,1040,4224,1552],[129,1028,272,544,6144],[4098,528,1056,320,2176],[4097,130,516,1032,2112,772],[65,514,260,136,4128,3072]],0x8a95764302189a6574310289a756432019a8765432109a8765432108a976543210a8956743012a8957643021⟩)
private def part252 : BTree Row := (.leaf ⟨[642,290,224,148,82,49,15],643,643,[[15,4224,1536,1552,1568,1600,1792],[290,1032,4112,2112,1544],[2050,1280,4608,1281,1284,1288,1296,1344],[49,4100,72,1152,2560,1408],[2080,768,5120,769,772,776,784,832],[148,65,264,544,3072],[224,1025,2052,24,4352,1537],[4097,36,520,272,1088,2176],[642,68,4104,1056,2304],[257,2056,1040,4128,576],[82,513,1028,40,384,6144],[129,4098,516,2064,320,1540],[2049,1026,260,136,528,4160]],0x98a5674301289a576430219a87654321089a657431028a9756432019a8765432108a9675431208a976543210⟩)
private def part253 : BTree Row := (.leaf ⟨[648,290,224,148,82,49,15],649,649,[[129,24,544,2112,5120],[15,4112,2080,832,1344,1600,1792],[2056,4160,384,1536,1537,1538,1540,1552,1568],[2050,1280,4608,1281,1284,1288,1296,1408],[224,4104,768,3072,769,772,784],[513,130,36,2064,1088,4352],[82,648,260,1056,6144],[257,2052,40,1040,576,4224],[2049,1028,528,4128,320],[148,1025,4098,264,2560],[290,65,516,1032,2176],[4097,514,68,272,1152],[49,1026,4100,72,2304]],0x89a5674301289a576430219a8765432109a8765432109a8765432109a8765432108a9675431208a976543210⟩)
private def part254 : BTree Row := (.leaf ⟨[577,546,280,148,82,49,15],578,578,[[15,528,2080,4160,384,1408],[2049,40,320,1536,1540,1552,1664],[280,130,68,4128,3072],[577,258,36,4104,1040,2176],[2064,4224,1280,1281,1282,1284,1312,1344,1792],[516,2056,4112,1152,772,1153,1154,1184,1216],[49,4098,260,1032,1096,1160,1544],[4097,2050,1088,640,648,896,1092,1120],[82,257,2052,520,160,5120],[1056,192,2304,4608,1060,1064],[129,1026,4100,72,288,2560],[1028,136,96,768,6144],[148,546,1025,2112,4352]],0x0⟩)
private def part255 : BTree Row := (.leaf ⟨[580,546,280,148,82,49,15],581,581,[[15,1040,160,320,6144,1552],[580,257,1026,136,4112,2080],[546,1025,72,4224,2304],[82,2049,520,288,5120,648],[2052,528,1152,1153,1154,1160,1184,1216,1408],[2064,96,4352,1536,1537,1544,1664],[4104,2176,1280,1281,1282,1284,1312,1344,1792],[49,2050,4100,1088,384,896,1096],[129,258,2056,1056,4608,1060,1120],[4097,260,1032,192,2560,1064],[513,130,36,4160,3072,769],[148,65,4098,40,768,1089],[280,1028,4128,2112,640,641]],0x0⟩)
private def table : BTree Row := (.node (.node (.node (.node (.node (.node (.node (.node part0 part128) (.node part64 part192)) (.node (.node part32 part160) (.node part96 part224))) (.node (.node (.node part16 part144) (.node part80 part208)) (.node (.node part48 part176) (.node part112 part240)))) (.node (.node (.node (.node part8 part136) (.node part72 part200)) (.node (.node part40 part168) (.node part104 part232))) (.node (.node (.node part24 part152) (.node part88 part216)) (.node (.node part56 part184) (.node part120 part248))))) (.node (.node (.node (.node (.node part4 part132) (.node part68 part196)) (.node (.node part36 part164) (.node part100 part228))) (.node (.node (.node part20 part148) (.node part84 part212)) (.node (.node part52 part180) (.node part116 part244)))) (.node (.node (.node (.node part12 part140) (.node part76 part204)) (.node (.node part44 part172) (.node part108 part236))) (.node (.node (.node part28 part156) (.node part92 part220)) (.node (.node part60 part188) (.node part124 part252)))))) (.node (.node (.node (.node (.node (.node part2 part130) (.node part66 part194)) (.node (.node part34 part162) (.node part98 part226))) (.node (.node (.node part18 part146) (.node part82 part210)) (.node (.node part50 part178) (.node part114 part242)))) (.node (.node (.node (.node part10 part138) (.node part74 part202)) (.node (.node part42 part170) (.node part106 part234))) (.node (.node (.node part26 part154) (.node part90 part218)) (.node (.node part58 part186) (.node part122 part250))))) (.node (.node (.node (.node (.node part6 part134) (.node part70 part198)) (.node (.node part38 part166) (.node part102 part230))) (.node (.node (.node part22 part150) (.node part86 part214)) (.node (.node part54 part182) (.node part118 part246)))) (.node (.node (.node (.node part14 part142) (.node part78 part206)) (.node (.node part46 part174) (.node part110 part238))) (.node (.node (.node part30 part158) (.node part94 part222)) (.node (.node part62 part190) (.node part126 part254))))))) (.node (.node (.node (.node (.node (.node (.node part1 part129) (.node part65 part193)) (.node (.node part33 part161) (.node part97 part225))) (.node (.node (.node part17 part145) (.node part81 part209)) (.node (.node part49 part177) (.node part113 part241)))) (.node (.node (.node (.node part9 part137) (.node part73 part201)) (.node (.node part41 part169) (.node part105 part233))) (.node (.node (.node part25 part153) (.node part89 part217)) (.node (.node part57 part185) (.node part121 part249))))) (.node (.node (.node (.node (.node part5 part133) (.node part69 part197)) (.node (.node part37 part165) (.node part101 part229))) (.node (.node (.node part21 part149) (.node part85 part213)) (.node (.node part53 part181) (.node part117 part245)))) (.node (.node (.node (.node part13 part141) (.node part77 part205)) (.node (.node part45 part173) (.node part109 part237))) (.node (.node (.node part29 part157) (.node part93 part221)) (.node (.node part61 part189) (.node part125 part253)))))) (.node (.node (.node (.node (.node (.node part3 part131) (.node part67 part195)) (.node (.node part35 part163) (.node part99 part227))) (.node (.node (.node part19 part147) (.node part83 part211)) (.node (.node part51 part179) (.node part115 part243)))) (.node (.node (.node (.node part11 part139) (.node part75 part203)) (.node (.node part43 part171) (.node part107 part235))) (.node (.node (.node part27 part155) (.node part91 part219)) (.node (.node part59 part187) (.node part123 part251))))) (.node (.node (.node (.node (.node part7 part135) (.node part71 part199)) (.node (.node part39 part167) (.node part103 part231))) (.node (.node (.node part23 part151) (.node part87 part215)) (.node (.node part55 part183) (.node part119 part247)))) (.node (.node (.node (.node part15 part143) (.node part79 part207)) (.node (.node part47 part175) (.node part111 part239))) (.node (.node (.node part31 part159) (.node part95 part223)) (.node (.node part63 part191) (.node part127 part255))))))))

set_option maxHeartbeats 20000000 in
private def checked0 : PLift (visit (checkRow 15 table) part0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked1 : PLift (visit (checkRow 15 table) part1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked2 : PLift (visit (checkRow 15 table) part2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked3 : PLift (visit (checkRow 15 table) part3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked4 : PLift (visit (checkRow 15 table) part4 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked5 : PLift (visit (checkRow 15 table) part5 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked6 : PLift (visit (checkRow 15 table) part6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked7 : PLift (visit (checkRow 15 table) part7 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked8 : PLift (visit (checkRow 15 table) part8 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked9 : PLift (visit (checkRow 15 table) part9 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked10 : PLift (visit (checkRow 15 table) part10 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked11 : PLift (visit (checkRow 15 table) part11 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked12 : PLift (visit (checkRow 15 table) part12 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked13 : PLift (visit (checkRow 15 table) part13 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked14 : PLift (visit (checkRow 15 table) part14 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked15 : PLift (visit (checkRow 15 table) part15 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked16 : PLift (visit (checkRow 15 table) part16 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked17 : PLift (visit (checkRow 15 table) part17 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked18 : PLift (visit (checkRow 15 table) part18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked19 : PLift (visit (checkRow 15 table) part19 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked20 : PLift (visit (checkRow 15 table) part20 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked21 : PLift (visit (checkRow 15 table) part21 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked22 : PLift (visit (checkRow 15 table) part22 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked23 : PLift (visit (checkRow 15 table) part23 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked24 : PLift (visit (checkRow 15 table) part24 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked25 : PLift (visit (checkRow 15 table) part25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked26 : PLift (visit (checkRow 15 table) part26 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked27 : PLift (visit (checkRow 15 table) part27 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked28 : PLift (visit (checkRow 15 table) part28 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked29 : PLift (visit (checkRow 15 table) part29 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked30 : PLift (visit (checkRow 15 table) part30 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked31 : PLift (visit (checkRow 15 table) part31 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked32 : PLift (visit (checkRow 15 table) part32 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked33 : PLift (visit (checkRow 15 table) part33 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked34 : PLift (visit (checkRow 15 table) part34 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked35 : PLift (visit (checkRow 15 table) part35 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked36 : PLift (visit (checkRow 15 table) part36 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked37 : PLift (visit (checkRow 15 table) part37 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked38 : PLift (visit (checkRow 15 table) part38 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked39 : PLift (visit (checkRow 15 table) part39 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked40 : PLift (visit (checkRow 15 table) part40 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked41 : PLift (visit (checkRow 15 table) part41 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked42 : PLift (visit (checkRow 15 table) part42 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked43 : PLift (visit (checkRow 15 table) part43 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked44 : PLift (visit (checkRow 15 table) part44 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked45 : PLift (visit (checkRow 15 table) part45 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked46 : PLift (visit (checkRow 15 table) part46 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked47 : PLift (visit (checkRow 15 table) part47 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked48 : PLift (visit (checkRow 15 table) part48 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked49 : PLift (visit (checkRow 15 table) part49 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked50 : PLift (visit (checkRow 15 table) part50 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked51 : PLift (visit (checkRow 15 table) part51 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked52 : PLift (visit (checkRow 15 table) part52 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked53 : PLift (visit (checkRow 15 table) part53 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked54 : PLift (visit (checkRow 15 table) part54 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked55 : PLift (visit (checkRow 15 table) part55 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked56 : PLift (visit (checkRow 15 table) part56 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked57 : PLift (visit (checkRow 15 table) part57 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked58 : PLift (visit (checkRow 15 table) part58 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked59 : PLift (visit (checkRow 15 table) part59 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked60 : PLift (visit (checkRow 15 table) part60 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked61 : PLift (visit (checkRow 15 table) part61 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked62 : PLift (visit (checkRow 15 table) part62 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked63 : PLift (visit (checkRow 15 table) part63 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked64 : PLift (visit (checkRow 15 table) part64 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked65 : PLift (visit (checkRow 15 table) part65 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked66 : PLift (visit (checkRow 15 table) part66 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked67 : PLift (visit (checkRow 15 table) part67 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked68 : PLift (visit (checkRow 15 table) part68 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked69 : PLift (visit (checkRow 15 table) part69 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked70 : PLift (visit (checkRow 15 table) part70 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked71 : PLift (visit (checkRow 15 table) part71 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked72 : PLift (visit (checkRow 15 table) part72 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked73 : PLift (visit (checkRow 15 table) part73 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked74 : PLift (visit (checkRow 15 table) part74 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked75 : PLift (visit (checkRow 15 table) part75 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked76 : PLift (visit (checkRow 15 table) part76 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked77 : PLift (visit (checkRow 15 table) part77 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked78 : PLift (visit (checkRow 15 table) part78 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked79 : PLift (visit (checkRow 15 table) part79 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked80 : PLift (visit (checkRow 15 table) part80 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked81 : PLift (visit (checkRow 15 table) part81 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked82 : PLift (visit (checkRow 15 table) part82 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked83 : PLift (visit (checkRow 15 table) part83 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked84 : PLift (visit (checkRow 15 table) part84 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked85 : PLift (visit (checkRow 15 table) part85 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked86 : PLift (visit (checkRow 15 table) part86 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked87 : PLift (visit (checkRow 15 table) part87 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked88 : PLift (visit (checkRow 15 table) part88 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked89 : PLift (visit (checkRow 15 table) part89 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked90 : PLift (visit (checkRow 15 table) part90 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked91 : PLift (visit (checkRow 15 table) part91 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked92 : PLift (visit (checkRow 15 table) part92 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked93 : PLift (visit (checkRow 15 table) part93 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked94 : PLift (visit (checkRow 15 table) part94 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked95 : PLift (visit (checkRow 15 table) part95 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked96 : PLift (visit (checkRow 15 table) part96 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked97 : PLift (visit (checkRow 15 table) part97 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked98 : PLift (visit (checkRow 15 table) part98 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked99 : PLift (visit (checkRow 15 table) part99 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked100 : PLift (visit (checkRow 15 table) part100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked101 : PLift (visit (checkRow 15 table) part101 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked102 : PLift (visit (checkRow 15 table) part102 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked103 : PLift (visit (checkRow 15 table) part103 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked104 : PLift (visit (checkRow 15 table) part104 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked105 : PLift (visit (checkRow 15 table) part105 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked106 : PLift (visit (checkRow 15 table) part106 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked107 : PLift (visit (checkRow 15 table) part107 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked108 : PLift (visit (checkRow 15 table) part108 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked109 : PLift (visit (checkRow 15 table) part109 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked110 : PLift (visit (checkRow 15 table) part110 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked111 : PLift (visit (checkRow 15 table) part111 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked112 : PLift (visit (checkRow 15 table) part112 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked113 : PLift (visit (checkRow 15 table) part113 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked114 : PLift (visit (checkRow 15 table) part114 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked115 : PLift (visit (checkRow 15 table) part115 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked116 : PLift (visit (checkRow 15 table) part116 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked117 : PLift (visit (checkRow 15 table) part117 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked118 : PLift (visit (checkRow 15 table) part118 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked119 : PLift (visit (checkRow 15 table) part119 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked120 : PLift (visit (checkRow 15 table) part120 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked121 : PLift (visit (checkRow 15 table) part121 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked122 : PLift (visit (checkRow 15 table) part122 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked123 : PLift (visit (checkRow 15 table) part123 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked124 : PLift (visit (checkRow 15 table) part124 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked125 : PLift (visit (checkRow 15 table) part125 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked126 : PLift (visit (checkRow 15 table) part126 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked127 : PLift (visit (checkRow 15 table) part127 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked128 : PLift (visit (checkRow 15 table) part128 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked129 : PLift (visit (checkRow 15 table) part129 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked130 : PLift (visit (checkRow 15 table) part130 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked131 : PLift (visit (checkRow 15 table) part131 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked132 : PLift (visit (checkRow 15 table) part132 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked133 : PLift (visit (checkRow 15 table) part133 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked134 : PLift (visit (checkRow 15 table) part134 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked135 : PLift (visit (checkRow 15 table) part135 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked136 : PLift (visit (checkRow 15 table) part136 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked137 : PLift (visit (checkRow 15 table) part137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked138 : PLift (visit (checkRow 15 table) part138 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked139 : PLift (visit (checkRow 15 table) part139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked140 : PLift (visit (checkRow 15 table) part140 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked141 : PLift (visit (checkRow 15 table) part141 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked142 : PLift (visit (checkRow 15 table) part142 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked143 : PLift (visit (checkRow 15 table) part143 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked144 : PLift (visit (checkRow 15 table) part144 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked145 : PLift (visit (checkRow 15 table) part145 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked146 : PLift (visit (checkRow 15 table) part146 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked147 : PLift (visit (checkRow 15 table) part147 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked148 : PLift (visit (checkRow 15 table) part148 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked149 : PLift (visit (checkRow 15 table) part149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked150 : PLift (visit (checkRow 15 table) part150 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked151 : PLift (visit (checkRow 15 table) part151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked152 : PLift (visit (checkRow 15 table) part152 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked153 : PLift (visit (checkRow 15 table) part153 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked154 : PLift (visit (checkRow 15 table) part154 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked155 : PLift (visit (checkRow 15 table) part155 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked156 : PLift (visit (checkRow 15 table) part156 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked157 : PLift (visit (checkRow 15 table) part157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked158 : PLift (visit (checkRow 15 table) part158 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked159 : PLift (visit (checkRow 15 table) part159 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked160 : PLift (visit (checkRow 15 table) part160 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked161 : PLift (visit (checkRow 15 table) part161 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked162 : PLift (visit (checkRow 15 table) part162 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked163 : PLift (visit (checkRow 15 table) part163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked164 : PLift (visit (checkRow 15 table) part164 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked165 : PLift (visit (checkRow 15 table) part165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked166 : PLift (visit (checkRow 15 table) part166 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked167 : PLift (visit (checkRow 15 table) part167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked168 : PLift (visit (checkRow 15 table) part168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked169 : PLift (visit (checkRow 15 table) part169 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked170 : PLift (visit (checkRow 15 table) part170 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked171 : PLift (visit (checkRow 15 table) part171 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked172 : PLift (visit (checkRow 15 table) part172 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked173 : PLift (visit (checkRow 15 table) part173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked174 : PLift (visit (checkRow 15 table) part174 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked175 : PLift (visit (checkRow 15 table) part175 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked176 : PLift (visit (checkRow 15 table) part176 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked177 : PLift (visit (checkRow 15 table) part177 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked178 : PLift (visit (checkRow 15 table) part178 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked179 : PLift (visit (checkRow 15 table) part179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked180 : PLift (visit (checkRow 15 table) part180 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked181 : PLift (visit (checkRow 15 table) part181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked182 : PLift (visit (checkRow 15 table) part182 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked183 : PLift (visit (checkRow 15 table) part183 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked184 : PLift (visit (checkRow 15 table) part184 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked185 : PLift (visit (checkRow 15 table) part185 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked186 : PLift (visit (checkRow 15 table) part186 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked187 : PLift (visit (checkRow 15 table) part187 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked188 : PLift (visit (checkRow 15 table) part188 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked189 : PLift (visit (checkRow 15 table) part189 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked190 : PLift (visit (checkRow 15 table) part190 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked191 : PLift (visit (checkRow 15 table) part191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked192 : PLift (visit (checkRow 15 table) part192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked193 : PLift (visit (checkRow 15 table) part193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked194 : PLift (visit (checkRow 15 table) part194 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked195 : PLift (visit (checkRow 15 table) part195 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked196 : PLift (visit (checkRow 15 table) part196 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked197 : PLift (visit (checkRow 15 table) part197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked198 : PLift (visit (checkRow 15 table) part198 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked199 : PLift (visit (checkRow 15 table) part199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked200 : PLift (visit (checkRow 15 table) part200 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked201 : PLift (visit (checkRow 15 table) part201 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked202 : PLift (visit (checkRow 15 table) part202 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked203 : PLift (visit (checkRow 15 table) part203 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked204 : PLift (visit (checkRow 15 table) part204 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked205 : PLift (visit (checkRow 15 table) part205 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked206 : PLift (visit (checkRow 15 table) part206 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked207 : PLift (visit (checkRow 15 table) part207 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked208 : PLift (visit (checkRow 15 table) part208 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked209 : PLift (visit (checkRow 15 table) part209 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked210 : PLift (visit (checkRow 15 table) part210 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked211 : PLift (visit (checkRow 15 table) part211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked212 : PLift (visit (checkRow 15 table) part212 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked213 : PLift (visit (checkRow 15 table) part213 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked214 : PLift (visit (checkRow 15 table) part214 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked215 : PLift (visit (checkRow 15 table) part215 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked216 : PLift (visit (checkRow 15 table) part216 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked217 : PLift (visit (checkRow 15 table) part217 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked218 : PLift (visit (checkRow 15 table) part218 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked219 : PLift (visit (checkRow 15 table) part219 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked220 : PLift (visit (checkRow 15 table) part220 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked221 : PLift (visit (checkRow 15 table) part221 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked222 : PLift (visit (checkRow 15 table) part222 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked223 : PLift (visit (checkRow 15 table) part223 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked224 : PLift (visit (checkRow 15 table) part224 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked225 : PLift (visit (checkRow 15 table) part225 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked226 : PLift (visit (checkRow 15 table) part226 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked227 : PLift (visit (checkRow 15 table) part227 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked228 : PLift (visit (checkRow 15 table) part228 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked229 : PLift (visit (checkRow 15 table) part229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked230 : PLift (visit (checkRow 15 table) part230 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked231 : PLift (visit (checkRow 15 table) part231 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked232 : PLift (visit (checkRow 15 table) part232 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked233 : PLift (visit (checkRow 15 table) part233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked234 : PLift (visit (checkRow 15 table) part234 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked235 : PLift (visit (checkRow 15 table) part235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked236 : PLift (visit (checkRow 15 table) part236 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked237 : PLift (visit (checkRow 15 table) part237 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked238 : PLift (visit (checkRow 15 table) part238 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked239 : PLift (visit (checkRow 15 table) part239 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked240 : PLift (visit (checkRow 15 table) part240 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked241 : PLift (visit (checkRow 15 table) part241 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked242 : PLift (visit (checkRow 15 table) part242 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked243 : PLift (visit (checkRow 15 table) part243 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked244 : PLift (visit (checkRow 15 table) part244 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked245 : PLift (visit (checkRow 15 table) part245 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked246 : PLift (visit (checkRow 15 table) part246 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked247 : PLift (visit (checkRow 15 table) part247 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked248 : PLift (visit (checkRow 15 table) part248 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked249 : PLift (visit (checkRow 15 table) part249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked250 : PLift (visit (checkRow 15 table) part250 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked251 : PLift (visit (checkRow 15 table) part251 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked252 : PLift (visit (checkRow 15 table) part252 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked253 : PLift (visit (checkRow 15 table) part253 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked254 : PLift (visit (checkRow 15 table) part254 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked255 : PLift (visit (checkRow 15 table) part255 = true) := ⟨by decide +kernel⟩

private theorem checked : visit (checkRow 15 table) table = true := by
  have h0 := (visit_node (visit_node (visit_node (visit_node checked0.down checked128.down) (visit_node checked64.down checked192.down)) (visit_node (visit_node checked32.down checked160.down) (visit_node checked96.down checked224.down))) (visit_node (visit_node (visit_node checked16.down checked144.down) (visit_node checked80.down checked208.down)) (visit_node (visit_node checked48.down checked176.down) (visit_node checked112.down checked240.down))))
  have h1 := (visit_node (visit_node (visit_node (visit_node checked1.down checked129.down) (visit_node checked65.down checked193.down)) (visit_node (visit_node checked33.down checked161.down) (visit_node checked97.down checked225.down))) (visit_node (visit_node (visit_node checked17.down checked145.down) (visit_node checked81.down checked209.down)) (visit_node (visit_node checked49.down checked177.down) (visit_node checked113.down checked241.down))))
  have h2 := (visit_node (visit_node (visit_node (visit_node checked2.down checked130.down) (visit_node checked66.down checked194.down)) (visit_node (visit_node checked34.down checked162.down) (visit_node checked98.down checked226.down))) (visit_node (visit_node (visit_node checked18.down checked146.down) (visit_node checked82.down checked210.down)) (visit_node (visit_node checked50.down checked178.down) (visit_node checked114.down checked242.down))))
  have h3 := (visit_node (visit_node (visit_node (visit_node checked3.down checked131.down) (visit_node checked67.down checked195.down)) (visit_node (visit_node checked35.down checked163.down) (visit_node checked99.down checked227.down))) (visit_node (visit_node (visit_node checked19.down checked147.down) (visit_node checked83.down checked211.down)) (visit_node (visit_node checked51.down checked179.down) (visit_node checked115.down checked243.down))))
  have h4 := (visit_node (visit_node (visit_node (visit_node checked4.down checked132.down) (visit_node checked68.down checked196.down)) (visit_node (visit_node checked36.down checked164.down) (visit_node checked100.down checked228.down))) (visit_node (visit_node (visit_node checked20.down checked148.down) (visit_node checked84.down checked212.down)) (visit_node (visit_node checked52.down checked180.down) (visit_node checked116.down checked244.down))))
  have h5 := (visit_node (visit_node (visit_node (visit_node checked5.down checked133.down) (visit_node checked69.down checked197.down)) (visit_node (visit_node checked37.down checked165.down) (visit_node checked101.down checked229.down))) (visit_node (visit_node (visit_node checked21.down checked149.down) (visit_node checked85.down checked213.down)) (visit_node (visit_node checked53.down checked181.down) (visit_node checked117.down checked245.down))))
  have h6 := (visit_node (visit_node (visit_node (visit_node checked6.down checked134.down) (visit_node checked70.down checked198.down)) (visit_node (visit_node checked38.down checked166.down) (visit_node checked102.down checked230.down))) (visit_node (visit_node (visit_node checked22.down checked150.down) (visit_node checked86.down checked214.down)) (visit_node (visit_node checked54.down checked182.down) (visit_node checked118.down checked246.down))))
  have h7 := (visit_node (visit_node (visit_node (visit_node checked7.down checked135.down) (visit_node checked71.down checked199.down)) (visit_node (visit_node checked39.down checked167.down) (visit_node checked103.down checked231.down))) (visit_node (visit_node (visit_node checked23.down checked151.down) (visit_node checked87.down checked215.down)) (visit_node (visit_node checked55.down checked183.down) (visit_node checked119.down checked247.down))))
  have h8 := (visit_node (visit_node (visit_node (visit_node checked8.down checked136.down) (visit_node checked72.down checked200.down)) (visit_node (visit_node checked40.down checked168.down) (visit_node checked104.down checked232.down))) (visit_node (visit_node (visit_node checked24.down checked152.down) (visit_node checked88.down checked216.down)) (visit_node (visit_node checked56.down checked184.down) (visit_node checked120.down checked248.down))))
  have h9 := (visit_node (visit_node (visit_node (visit_node checked9.down checked137.down) (visit_node checked73.down checked201.down)) (visit_node (visit_node checked41.down checked169.down) (visit_node checked105.down checked233.down))) (visit_node (visit_node (visit_node checked25.down checked153.down) (visit_node checked89.down checked217.down)) (visit_node (visit_node checked57.down checked185.down) (visit_node checked121.down checked249.down))))
  have h10 := (visit_node (visit_node (visit_node (visit_node checked10.down checked138.down) (visit_node checked74.down checked202.down)) (visit_node (visit_node checked42.down checked170.down) (visit_node checked106.down checked234.down))) (visit_node (visit_node (visit_node checked26.down checked154.down) (visit_node checked90.down checked218.down)) (visit_node (visit_node checked58.down checked186.down) (visit_node checked122.down checked250.down))))
  have h11 := (visit_node (visit_node (visit_node (visit_node checked11.down checked139.down) (visit_node checked75.down checked203.down)) (visit_node (visit_node checked43.down checked171.down) (visit_node checked107.down checked235.down))) (visit_node (visit_node (visit_node checked27.down checked155.down) (visit_node checked91.down checked219.down)) (visit_node (visit_node checked59.down checked187.down) (visit_node checked123.down checked251.down))))
  have h12 := (visit_node (visit_node (visit_node (visit_node checked12.down checked140.down) (visit_node checked76.down checked204.down)) (visit_node (visit_node checked44.down checked172.down) (visit_node checked108.down checked236.down))) (visit_node (visit_node (visit_node checked28.down checked156.down) (visit_node checked92.down checked220.down)) (visit_node (visit_node checked60.down checked188.down) (visit_node checked124.down checked252.down))))
  have h13 := (visit_node (visit_node (visit_node (visit_node checked13.down checked141.down) (visit_node checked77.down checked205.down)) (visit_node (visit_node checked45.down checked173.down) (visit_node checked109.down checked237.down))) (visit_node (visit_node (visit_node checked29.down checked157.down) (visit_node checked93.down checked221.down)) (visit_node (visit_node checked61.down checked189.down) (visit_node checked125.down checked253.down))))
  have h14 := (visit_node (visit_node (visit_node (visit_node checked14.down checked142.down) (visit_node checked78.down checked206.down)) (visit_node (visit_node checked46.down checked174.down) (visit_node checked110.down checked238.down))) (visit_node (visit_node (visit_node checked30.down checked158.down) (visit_node checked94.down checked222.down)) (visit_node (visit_node checked62.down checked190.down) (visit_node checked126.down checked254.down))))
  have h15 := (visit_node (visit_node (visit_node (visit_node checked15.down checked143.down) (visit_node checked79.down checked207.down)) (visit_node (visit_node checked47.down checked175.down) (visit_node checked111.down checked239.down))) (visit_node (visit_node (visit_node checked31.down checked159.down) (visit_node checked95.down checked223.down)) (visit_node (visit_node checked63.down checked191.down) (visit_node checked127.down checked255.down))))
  exact (visit_node (visit_node (visit_node (visit_node h0 h8) (visit_node h4 h12)) (visit_node (visit_node h2 h10) (visit_node h6 h14))) (visit_node (visit_node (visit_node h1 h9) (visit_node h5 h13)) (visit_node (visit_node h3 h11) (visit_node h7 h15))))

private theorem certified (I : Instance 15) : Colored I.lines := by
  have hroot : (table.get? 0).map (fun r => (r.pre,r.start)) = some ([15],0) := by decide
  generalize hh : table.get? 0 = res at hroot
  cases res with
  | none => simp at hroot
  | some r =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hroot
    apply tree_sound I table (visit_mem table checked) r 0 hh
    · simp [hroot.1]
    · simpa only [hroot.1,List.mem_singleton,forall_eq] using I.seedMem
    · intro x hx hlt
      rw [hroot.2] at hlt
      omega

end Prefix13

open Prefix13 Finset in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  classical
  intro L hs hl _ _ _ _ hmax hone hw
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hone
  have hbf : b ∈ L.filter (fun a => a.card = 4) := by rw [hb]; simp
  have hbL := (Finset.mem_filter.mp hbf).1
  have hb4 := (Finset.mem_filter.mp hbf).2
  apply transfer L hs hl b hbL 4 15 hb4 (by decide) _ hw.le (by decide +kernel) (by decide) certified
  intro a ha h3 hne
  have hn4 : a.card ≠ 4 := by
    intro h4
    have hm : a ∈ L.filter (fun t => t.card = 4) := Finset.mem_filter.mpr ⟨ha,h4⟩
    rw [hb, Finset.mem_singleton] at hm
    exact hne hm
  have := hmax a ha
  omega
