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

private def part0 : BTree Row := (.node (.leaf ⟨[7],8,1793,[[7,4104,48,2112,384,1536],[513,10,68,272,2080,4224],[258,72,1040,2176,4608],[2049,18,260,4128,1088,640],[257,66,20,136,544,5120],[65,130,2056,4112,1056,768],[129,12,528,96,4352,3072],[17,36,520,320,1152,6144],[34,132,24,4160,1280,2560],[4097,1026,516,40,144,2304],[9,2050,1028,80,288],[1025,4098,2052,264,160,576],[33,514,4100,1032,2064,192]],0x543a987621054a3987621054a9387621054a9837621054a9873621054a9876321043a9876502143a9876520143a987652105a4398762105a4938762105a4983762105a4987362105a4987632104a3987650214a3987652014a3987652105a9438762105a9483762105a9487362105a9487632104a9387650214a9387652014a9387652105a9843762105a9847362105a9847632104a9837650214a9837652014a9837652105a9874362105a9874632104a9873650214a9873652014a9873652105a9876432104a9876350214a9876352014a9876352104a9876530214a9876532014a987653210a5439876210a5493876210a5498376210a5498736210a5498763210a4398765021a4398765201a4398765210a5943876210a5948376210a5948736210a5948763210a4938765021a4938765201a4938765210a5984376210a5984736210a5984763210a4983765021a4983765201a4983765210a5987436210a5987463210a4987365021a4987365201a4987365210a5987643210a4987635021a4987635201a4987635210a4987653021a4987653201a4987653210a9543876210a9548376210a9548736210a9548763210a9438765021a9438765201a9438765210a9584376210a9584736210a9584763210a9483765021a9483765201a9483765210a9587436210a9587463210a9487365021a9487365201a9487365210a9587643210a9487635021a9487635201a9487635210a9487653021a9487653201a9487653210a9854376210a9854736210a9854763210a9843765021a9843765201a9843765210a9857436210a9857463210a9847365021a9847365201a9847365210a9857643210a9847635021a9847635201a9847635210a9847653021a9847653201a9847653210a9875436210a9875463210a9874365021a9874365201a9874365210a9875643210a9874635021a9874635201a9874635210a9874653021a9874653201a987465321000000000002a9876435021a9876435201a9876435210a9876453021a9876453201a9876453210a9876543021a987654320100000000001⟩) (.leaf ⟨[385,322,164,84,42,25,7],386,609,[[7,2056,528,1088,4352,656,1120],[84,4097,2080,776,1288,1544,1792],[322,33,4100,1152,2560,1168],[25,164,4608,3072],[42,385,2064,576,5120],[4104,2304,1536,1537,1538,1540,1552,1568,1600,1664],[4098,260,136,1040,544,2112],[2050,520,4112,192,1280],[1032,48,4160,2176,768],[1025,18,2052,72,4128,640],[65,1026,516,144,288,6144],[513,130,1028,264,96],[2049,514,12,272,1056,4224]],0x8a5374960218a5739460125a3648791028a3547692018a7593641025a6384970128a7956341205a6839470218a9765432105a8693742015a8967342105a987643120a8537496021a8573946012a5364879102a8354769201a8759364102a563849701200000000181a8795634120a5683947021a8976543210a5869374201a5896734210a5987643120⟩))
private def part1 : BTree Row := (.node (.leaf ⟨[25,7],26,1313,[[513,10,36,4112,2112,1280,1408],[7,40,272,192,2560,5120],[257,66,20,4104,2080,1152,1664],[2049,4098,1028,144,544,320],[384,1536,6144,1537,1538,1540,1544,1552,1568,1600],[130,4100,264,2064,1056,576],[65,1026,12,528,160,4352],[25,2050,96,4224,768,1792],[1025,34,260,520,4160,2176],[258,516,136,80,4128,3072],[33,18,132,2056,1088,4608,1344],[129,514,68,1032,48,2304],[4097,2052,72,1040,288,640]],0x7a6985432106a5987124306a5987214306a5987431206a5987432106a5987432107a9658432107a9685432106a9587124306a9587214306a9587431206a9587432106a9587432107a9865432106a9857124306a9857214306a9857431206a9857432106a9857432106a9875124306a9875214306a9875431206a9875432106a9875432105a9876341205a9876342105a9876431205a987643210a7659843210a7695843210a7698543210a6598712430a6598721430a6598743120a6598743210a6598743210a7965843210a7968543210a6958712430a6958721430a6958743120a6958743210a6958743210a7986543210a6985712430a6985721430a6985743120a6985743210a6985743210a6987512430a6987521430a6987543120a6987543210a6987543210a5987634120a5987634210a5987643120a5987643210a9765843210a9768543210a9658712430a9658721430a9658743120a9658743210a9658743210a9786543210a9685712430a9685721430a9685743120a9685743210a9685743210a9687512430a9687521430a9687543120a9687543210a9687543210a9587634120a9587634210a9587643120a958764321000000000006a9865712430a9865721430a9865743120a9865743210a9865743210a9867512430a9867521430a9867543120a9867543210a9867543210a9857634120a9857634210a9857643120a9857643210a9876512430a9876521430a98765431200000000000500000000004a9875634120a9875634210a9875643120a9875643210a9876534120a9876534210a987654312000000000003⟩) (.leaf ⟨[392,322,164,84,42,25,7],393,393,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[322,33,2052,1040,4608,1168],[164,257,2050,1032,528,4160],[18,1028,72,4128,2176,768,769],[392,2049,514,4112,1056,1120],[25,4098,516,288,1088,1216],[42,84,129,1280,2560],[7,520,48,192,2304,5120],[1026,12,272,544,2112,4224],[4097,260,144,576,3072,608],[513,2064,96,1152,4352],[65,130,4104,2080,784,1296],[1025,4100,2056,640,656,704,1281]],0x5a1273906486a2918573045a6380924178a6490723156a1524937085a7918260438a9765432105a8693742015a8967342105a987643120a5127390648a6291857304a5638092417a8649072315a6152493708a5791826043a8976543210a5869374201a5896734210a5987643120⟩))
private def part2 : BTree Row := (.node (.leaf ⟨[56,7],57,1217,[[7,56,1088,4224,2304,1600],[257,4100,520,80,2080,1152],[33,10,2052,192,768,5120],[9,34,260,4160,640,3072],[65,18,1028,264,160,4608],[66,12,4112,384,2560,1408],[2050,68,1032,144,544,4352],[129,258,20,1056,576,6144],[1025,514,136,272,4128,2112],[4097,516,72,1040,288,2176],[513,1026,132,4104,2064,320],[2049,130,36,528,1280,1344],[17,4098,2056,96,1536,1664,1792]],0x43a9802176543a9820176543a9821076543a9876502143a9876520143a987652104a3980217654a3982017654a3982107654a3987650214a3987652014a3987652108a9765432104a9380217654a9382017654a9382107654a9387650214a9387652014a9387652104a9830217654a9832017654a9832107654a9837650214a9837652014a9837652102a9871650432a9871654032a9871654302a9876150432a9876154032a9876154302a9876510432a9876514032a987651430a8769543210a8796543210a4398021765a4398201765a4398210765a4398765021a4398765201a4398765210a8976543210a4938021765a4938201765a4938210765a4938765021a4938765201a4938765210a4983021765a4983201765a4983210765a4983765021a4983765201a4983765210a2987165043a2987165403a2987165430a2987615043a2987615403a2987615430a2987651043a2987651403a298765143000000000007a9438021765a9438201765a9438210765a9438765021a9438765201a9438765210a9483021765a9483201765a9483210765a9483765021a9483765201a9483765210a9287165043a9287165403a9287165430a9287615043a9287615403a9287615430a9287651043a9287651403a9287651430a9843021765a9843201765a9843210765a9843765021a9843765201a9843765210a9827165043a9827165403a9827165430a9827615043a9827615403a9827615430a9827651043a9827651403a9827651430a9872165043a9872165403a9872165430a9872615043a9872615403a9872615430a9872651043a9872651403a9872651430⟩) (.leaf ⟨[608,322,164,84,42,25,7],609,609,[[25,514,2080,384,5120],[257,1026,12,528,2176],[42,84,1025,6144,1153,1281,1537],[7,264,1040,4128,640],[4097,2052,288,192,1536,1544,1552],[608,260,4104,144,3072],[2049,72,4112,896,1408,1664,1792],[65,1152,2304,4608,1160,1168],[322,33,1028,520,2064,4224],[129,4098,2056,48,1088,768],[2050,516,136,272,1056,4160],[164,513,18,1032,2112,4352],[130,4100,1280,2560,1288,1296]],0x6294105837a6249018573a652a1394708692a185730465a2314907869a28175034564a32918075a79182604356a423190875a9781624035a8967342105a987643120a2093618547a5291384607a2083659147a4092678513a5923148067a2906381457a2806395417a4906287153⟩))
private def part3 : BTree Row := (.node (.leaf ⟨[42,25,7],43,1283,[[4097,514,1280,1284,1288,1296,1312,1344,1408],[25,130,260,2080,576,5120],[18,2052,4104,544,320,1152],[192,1536,6144,1537,1538,1540,1544,1552,1568,1792],[65,258,12,2064,4128,640,1664],[33,4098,20,2056,1088,384,1600],[2050,132,520,1040,96,4352],[2049,1026,516,272,160,4160],[1025,36,72,528,4224,2304],[7,1032,144,288,2112,4608],[257,4100,136,80,1056,2560],[513,66,1028,264,48,2176],[42,129,68,4112,768,3072]],0x7a6984532017a6985432108a9765432107a9682514037a9685214307a9684205317a9685432107a9684532017a9685432107a9862514037a9865214307a9864205317a9865432107a9864532017a9865432106a9874205316a9874532016a9872514036a9875432106a9875214306a987543210a8769543210a8796543210a7698251403a7698521430a7698420531a7698543210a7698453201a7698543210a8976543210a7968251403a7968521430a7968420531a7968543210a7968453201a7968543210a7986251403a7986521430a7986420531a7986543210a7986453201a7986543210a6987420531a6987453201a6987251403a6987543210a6987521430a69875432100000000000da9768251403a9768521430a9768420531a9768543210a9768453201a9768543210a9786251403a9786521430a9786420531a9786543210a9786453201a9786543210a9687420531a9687453201a9687251403a9687543210a9687521430a9687543210a9876251403a9876521430a98764205310000000000ca98764532010000000000ba9867420531a9867453201a9867251403a9867543210a9867521430a9867543210a9876420531a9876453201a98762514030000000000aa98765214300000000000900000000008⟩) (.leaf ⟨[641,322,164,84,42,25,7],642,642,[[322,641,2056,48,5120],[33,4224,2304,1536,1538,1544,1552,1600],[2050,4160,1280,1281,1288,1296,1312,1408,1792],[7,1088,768,6144,776,784,800,1216],[42,84,384,4608,3072],[25,1028,576,2176,4352],[164,4097,514,1032,272,2112],[65,4098,2052,264,144,544,1568],[2049,130,4100,520,1040,288],[1026,260,72,528,4128],[257,516,4104,2064,1056,192],[1025,136,4112,2080],[18,12,96,1152,2560]],0x62a195873406a29185730498a6745320187a5936410257a192860349a8765432108a7956341205a7918260438a97654321058a693742015a8967342105a987643120a6281957304⟩))
private def part4 : BTree Row := (.node (.leaf ⟨[97,25,7],98,1282,[[34,2052,1032,4112,576,384],[258,12,144,544,2112,5120],[4224,1280,2560,1282,1284,1288,1296,1312,1344],[97,4098,1028,136,528,2304],[2064,4352,1536,1537,1538,1540,1544,1568,1600,1664],[129,1026,4100,520,80,288],[25,514,260,1056,192,6144],[7,2056,272,4128,1088,640],[257,18,516,72,160,3072],[513,2050,20,40,4160,1152,1408],[4097,10,36,1040,320,2176,1552],[1025,130,68,264,2080,4608],[2049,66,132,4104,48,768,1792]],0x8a7965432108a9712654308a9721654308a9765124308a9765214308a9765431208a9765432108a9765432105a9834127605a9834217605a9834761205a9834762105a9843127605a9843217605a9843761205a9843762105a9876341205a9876342105a9876431205a98764321000000000010a8791265430a8792165430a8796512430a8796521430a8796543120a8796543210a8796543210a8971265430a8972165430a8976512430a8976521430a8976543120a8976543210a8976543210a5983412760a5983421760a5983476120a5983476210a5984312760a5984321760a5984376120a5984376210a5987634120a5987634210a5987643120a5987643210a9871265430a9872165430a9876512430a9876521430a98765431200000000000f0000000000ea9583412760a9583421760a9583476120a9583476210a9584312760a9584321760a9584376120a9584376210a9587634120a9587634210a9587643120a9587643210a9853412760a9853421760a9853476120a9853476210a9854312760a9854321760a9854376120a9854376210a9857634120a9857634210a9857643120a9857643210⟩) (.leaf ⟨[648,322,164,84,42,25,7],649,649,[[322,648,33,2064,5120],[84,1280,6144,1288,1312,1408,1792],[42,2049,4100,1152,768,1168,1216],[164,65,4098,528,3072,784],[72,4224,2304,1536,1537,1538,1540,1552],[25,130,1056,4352,2560],[7,1040,96,2176,4608,1296],[1025,12,4112,544,2112,384],[257,1026,2052,4104,48,576],[513,2050,1032,272,4128,192],[514,1028,2056,144,288,4160],[129,18,260,2080,1088,1600],[4097,516,264]],0x62a193805476a2918573049a78563412057a1908423678a593641029a8765432108a7956341205a7918260438a97654321059a781624035a8967342105a987643120a2618390547a6291857304a9785634120⟩))
private def part5 : BTree Row := (.node (.leaf ⟨[98,25,7],99,1185,[[98,2049,1028,136,4112,768],[7,40,1040,2112,384,4608],[25,258,2052,4128,1152,1216,1664],[4098,2176,1536,1540,1544,1552,1568,1600,1792],[513,2050,4160,1280,1284,1288,1296,1312,1408],[514,132,72,272,2080,5120],[129,18,12,544,320,6144,1344],[65,4100,1032,2064,288,640],[33,10,516,144,1088,4352],[4097,68,264,528,160,3072],[1026,260,4104,48,192,2560],[1025,130,36,520,80,2304],[257,20,2056,1056,576,4224]],0x65a9438720165a987432106a5943872016a5987432108a9743652018a9765342108a9765432108a9765432106a9543872016a9587432107a9856342107a9856432105a9834761024a9835762107a9865342107a9865432105a9843761024a9853762105a9876341204a9876352015a9876431204a98765320100000000014a8793465201a8794365201a8796534210a8796543210a8796543210a6594387201a6598743210a8973465201a8974365201a8976534210a8976543210a8976543210a6954387201a6958743210a7985634210a7985643210a5983476102a4983576210a7986534210a7986543210a5984376102a4985376210a5987634120a4987635201a5987643120a4987653201a9873465201a9874365201a98765342100000000001300000000012a9654387201a9658743210a9785634210a9785643210a9583476102a9483576210a9786534210a9786543210a9584376102a9485376210a9587634120a9487635201a9587643120a9487653201a9875634210a9875643210a9853476102a9843576210a987653421000000000011a9854376102a9845376210a9857634120a9847635201a9857643120a9847653201⟩) (.leaf ⟨[656,322,164,84,42,25,7],657,657,[[322,656,33,2056,5120],[42,84,4097,1280,2560,1408],[25,4100,2176,800,1312,1568,1792],[164,4112,2304,1536,1537,1538,1544,1600],[2049,1028,4128,192,768,776],[7,72,288,4608,3072],[65,130,260,4104,1040,2080],[18,2052,544,1152,4352],[257,1026,520,2112,4224],[4098,136,272,1056,576],[513,2050,1032,96,1288],[129,516,264,48,1088,6144],[1025,514,12,2064,4160,384]],0x62a145083979a7856341206a2918573049a78563412065a324190879a87654321069a2817503489a674532019a8765432108a7956341205a79182604356a2413907859a781624035a8967342105a987643120a6280947315a9785634120⟩))
private def part6 : BTree Row := (.node (.leaf ⟨[224,25,7],225,801,[[25,68,1056,384,6144,896],[7,4112,544,1088,2176,1344],[4097,130,20,2080,768,832,1792],[65,2052,264,48,1152,4608],[258,4104,2064,1536,1568,1600,1664],[33,1026,132,520,80,4352],[1025,34,72,272,4224,2560],[513,66,36,136,1040,2304],[129,514,260,1032,4128,2112],[2049,10,4100,576,1280,1312,1408],[224,257,4098,1028,2056,528],[2050,516,40,144,320,5120],[18,12,288,4160,640,3072]],0x65a9871243065a9872143065a9874312065a9874321065a987432106a5987124306a5987214306a5987431206a5987432106a5987432104a9387026514a9387206514a9387650214a9387652012a9187654304a9837026514a9837206514a9837650214a9837652012a9817654304a9873026514a9873206514a9873650214a9873652012a9871654305a9876341205a9876342105a9876431205a98764321000000000015a6598712430a6598721430a6598743120a6598743210a6598743210a4938702651a4938720651a4938765021a4938765201a2918765430a4983702651a4983720651a4983765021a4983765201a2981765430a4987302651a4987320651a4987365021a4987365201a2987165430a5987634120a5987634210a5987643120a5987643210a9438702651a9438720651a9438765021a9438765201a9218765430a9483702651a9483720651a9483765021a9483765201a9281765430a9487302651a9487320651a9487365021a9487365201a9287165430a9587634120a9587634210a9587643120a9587643210⟩) (.leaf ⟨[704,322,164,84,42,25,7],705,705,[[25,704,4100,1280,1312],[42,84,4097,1152,2560,1408],[164,322,2049,520,5120],[7,136,4112,768,3072,800],[12,4160,2176,1536,1537,1538,1552,1568,1792],[129,1032,48,2304,4608],[513,1028,72,144,2080,4352],[65,2050,264,528,1056,4224],[4098,2056,272,544,1088],[257,130,516,1040,4128,2112],[1025,514,4104,2064,288],[33,1026,260,6144],[18,2052,96,384,1544]],0x6281054a3799a7856341209a7856341206a2918573049a78563412056a324190879a87654321069a281750349a87654321056a231490788a7956341205a7918260438a9765432105a9781624035a8967342105a987643120a2163809457a9785634120a2063859147a8694735021⟩))
private def part7 : BTree Row := (.node (.leaf ⟨[448,56,7],449,449,[[7,56,448,2560,5120],[33,258,132,80,4608,3072],[17,130,72,288,1536,6144],[2050,36,264,528,4160,1152],[257,1026,516,4104,2064,160],[129,514,20,1032,4128,2304],[1025,18,12,2080,576,4224],[2049,66,260,4112,1056,640],[513,34,1028,136,2112,4352],[4097,10,2052,272,544,1088],[4098,520,96,2176,1280],[65,4100,2056,144,768],[9,68,1040]],0x43021a9876543201a9876543210a9876543a9802176543a9820176543a9821076543a9876502143a9876520143a987652102a1650439872a1654039872a1654309872a1659870432a1659874032a1659874302a6150439872a6154039872a6154309872a6159870432a6159874032a6159874302a6510439872a6514039872a6514309872a6519870432a6519874032a6519874302a9871650432a9871654032a9871654302a9876150432a9876154032a9876154302a9876510432a9876514032a987651430a2165043987a2165403987a2165430987a2165987043a2165987403a2165987430a2615043987a2615403987a2615430987a2615987043a2615987403a2615987430a2651043987a2651403987a2651430987a2651987043a2651987403a2651987430a2987165043a2987165403a2987165430a2987615043a2987615403a2987615430a2987651043a2987651403a2987651430⟩) (.leaf ⟨[642,385,224,84,42,25,7],643,643,[[42,84,385,2560,5120],[25,642,36,4352,3072],[33,2056,1040,4160,1168,1296,1552],[65,4112,2080,1536,1540,1544,1792],[2064,1280,4608,1284,1288,1312,1344],[224,1025,18,2052,4104,768],[1026,4100,72,144,544,2304],[7,520,272,1056,2112,4224],[66,260,1032,528,6144],[4098,1028,264,48,576,2176],[2049,516,136,288,1088],[513,2050,12,4128,320,1152],[4097,258,132,1600]],0x629153a4807625197a84036521a98743054a362918076543a9872107a98561234046a201857396a9827150437a9865214307a98654321069a872514035a9867342105a987643120a0132698745a0235197846a3108957642a0319684725a5439876210⟩))
private def part8 : BTree Row := (.node (.leaf ⟨[52,42,25,7],53,1217,[[42,4097,68,2176,768,1792],[52,2049,258,136,1088,1600],[4224,1280,2560,1281,1282,1284,1288,1296,1312,1344],[7,1032,4112,2080,576,384],[33,66,4100,2056,528,1152,1408],[1025,4098,132,520,2064,320],[129,1026,12,80,544,4352],[4160,2304,1536,1537,1538,1540,1544,1552,1568,1664],[513,130,72,272,1056,6144],[257,2050,1028,144,96,4608],[65,2052,264,1040,4128,640],[18,516,4104,288,192,3072],[25,514,260,160,2112,5120]],0x8a9765432107a9680423157a9684023517a9684205317a9684350217a9684532017a9685432107a9860423157a9864023517a9864205317a9864350217a9864532017a9865432106a9873541026a9875341206a987543210a8769543210a8796543210a7698042315a7698402351a7698420531a7698435021a7698453201a7698543210a8976543210a7968042315a7968402351a7968420531a7968435021a7968453201a7968543210a7986042315a7986402351a7986420531a7986435021a7986453201a7986543210a6987354102a6987534120a698754321000000000018a9768042315a9768402351a9768420531a9768435021a9768453201a9768543210a9786042315a9786402351a9786420531a9786435021a9786453201a9786543210a9687354102a9687534120a9687543210a9876042315a9876402351a9876420531a9876435021a987645320100000000017a9867354102a9867534120a9867543210a9876354102a987653412000000000016⟩) (.leaf ⟨[770,385,224,84,42,25,7],771,771,[[84,770,136,4128,3072],[25,224,260,2560,5120],[42,385,1536,6144,1540,1552,1600],[7,2176,1280,4608,1288,1296,1312,1344],[65,4100,2064,1544,1568,1664],[1025,36,72,528,4224,2304],[4098,520,2080,320,1152],[2050,1028,4104,48,576],[1026,2052,264,144,544,4160],[4097,516,2056,272,1056],[2049,18,12,288,1088,640],[513,130,1032,4112,2112],[33,66,132,1040,4352]],0x6215a8974036534a9872109a8756123409a8765214309a8756341205621a9874307a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9867342105a987643120⟩))
private def part9 : BTree Row := (.node (.leaf ⟨[76,42,25,7],77,1185,[[25,66,516,1056,2176,4352],[7,4104,1040,544,2112,384],[76,513,258,48,4224,3072],[257,4098,2052,528,160,1088],[129,2050,1032,4112,288,576],[42,2049,20,1152,4608,1216,1408],[33,514,1028,136,272,4160],[1025,4100,264,144,96,2560],[2304,1536,1537,1538,1540,1544,1552,1568,1600,1664],[192,1280,6144,1281,1282,1284,1288,1296,1312,1792],[65,1026,132,2064,4128,768],[4097,18,36,2056,320,640,1344],[130,260,520,80,2080,5120]],0x8a9764532018a9765432108a9765432108a9746530218a9764532018a9765432107a9854631027a9856431207a9845630127a9846530217a9865432107a9854631027a9864532017a9856431207a9865432100000000001fa8794653021a8796453201a8796543210a8796543210a8794653021a8796453201a8796543210a8974653021a8976453201a8976543210a8976543210a8974653021a8976453201a8976543210a7985463102a7985643120a7984563012a7984653021a7986543210a7985463102a7986453201a7985643120a7986543210a9874653021a98764532010000000001e0000000001da9874653021a98764532010000000001ca9785463102a9785643120a9784563012a9784653021a9786543210a9785463102a9786453201a9785643120a9786543210a9875463102a9875643120a9874563012a98746530210000000001ba9875463102a9876453201a98756431200000000001a00000000019a9875463102a9875643120⟩) (.leaf ⟨[385,97,82,76,52,42,25,7],386,645,[[4104,2304,1536,1537,1538,1540,1552,1568,1600,1664],[76,4098,528,1056,2176,1312],[544,192,1280,6144,1282,1284,1288,1296],[52,2050,136,1088,4608,1344],[4097,272,1152,2560,1154,1156,1160,1184,1216],[2049,4224,768,770,772,776,784,800,832,1792],[7,264,1040,4128,576,1168],[82,385,4100,1032,2080,1544],[1025,258,2052,640,648,656,672,704],[97,130,260,520,2064,5120],[1026,516,2056,144,288,4160],[25,514,1028,160,2112,4352],[42,513,132,4112,320,3072]],0xa987564312000000000182⟩))
private def part10 : BTree Row := (.node (.leaf ⟨[84,42,25,7],85,1185,[[42,513,260,1040,192,6144],[84,33,4098,520,384,3072],[25,66,2052,288,640,5120],[4160,1280,2560,1281,1282,1284,1288,1296,1312,1408],[7,72,528,1056,4224,2304],[2176,1536,1537,1538,1540,1544,1552,1568,1600,1792],[2049,514,12,144,4128,320,1344],[130,1028,4104,272,544,2112],[65,2050,1032,4112,160,768],[1025,132,264,2064,96,4608],[129,18,516,2080,1088,4352],[4097,258,36,2056,1152,1216,1664],[257,1026,4100,136,48,576]],0x8a9765432108a9756123408a9765214308a9756341208a9765432108a9765432107a9865432107a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9876124305a98764312000000000025a8795634120a8796543210a8795612340a8796521430a8795634120a8796543210a8796543210a8975634120a8976543210a8975612340a8976521430a8975634120a8976543210a8976543210a7986543210a7985612340a7985634120a6982715043a7986521430a7986543210a6987251403a5987612430a5987643120a987563412000000000024a9875612340a9876521430a98756341200000000002300000000022a9786543210a9785612340a9785634120a9682715043a9786521430a9786543210a9687251403a9587612430a958764312000000000021a9875612340a9875634120a9862715043a987652143000000000020a9867251403a9857612430a9857643120a9876251403⟩) (.leaf ⟨[321,161,82,76,52,42,25,7],322,649,[[2304,1536,1537,1538,1540,1544,1552,1568,1600,1664],[42,2049,132,272,576,5120],[25,2112,4224,1280,1282,1284,1312,1792],[76,161,1026,528,4352],[513,1152,6144,1154,1156,1160,1168,1216,1408],[4160,768,3072,770,772,776,784,800,896],[258,2052,144,1056,4608,1120],[2050,260,1032,4128,640,656,704],[52,4098,264,192,2560,1288],[82,1025,4100,520,288,2176],[321,514,1028,136,4112,2080],[4097,130,516,2056,1040,96,1296],[7,4104,2064,544,1088,384]],0xa9876521430a98765341200000000018500000000184a9876512340a9876521430a987653412000000000183⟩))
private def part11 : BTree Row := (.node (.leaf ⟨[193,42,25,7],194,1169,[[2049,258,68,4104,528,1152,1184],[4100,72,2064,544,384,1568],[42,1025,20,576,2176,4352],[4097,1026,132,520,80,288],[513,2050,12,48,1088,4224,1344],[514,260,1032,144,2080,4160],[2112,1280,1281,1282,1284,1288,1296,1312,1408,1792],[4128,2304,1536,1537,1538,1540,1544,1552,1600,1664],[33,130,516,2056,272,5120],[25,4098,2052,1056,320,640],[193,18,36,264,4608,3072],[7,136,1040,96,768,6144],[257,66,1028,4112,160,2560]],0x8a9675214308a9675214308a9675432108a9675432108a9765432108a9765214308a9765214308a9765432108a9765432106a9874205316a9874532016a9872514036a9875432106a9875214306a987543210a98675432100000000002d0000000002ca9876521430a98765214300000000002b0000000002a00000000029a8967543210a8967521430a8967521430a8967543210a8967543210a8976543210a8976521430a8976521430a8976543210a8976543210a6987420531a6987453201a6987251403a6987543210a6987521430a6987543210a9867543210a9867521430a9867521430a9867543210a986754321000000000028a9876521430a98765214300000000002700000000026a9687420531a9687453201a9687251403a9687543210a9687521430a9687543210⟩) (.leaf ⟨[386,161,82,76,52,42,25,7],387,645,[[1536,1537,1538,1540,1544,1552,1568,1600,1664,1792],[161,1026,516,2056,4112,320],[4224,1280,2560,1281,1284,1288,1296,1312,1344],[4098,192,768,3072,769,772,776,784,800],[7,264,144,4128,2112,1168],[272,544,1152,6144,1156,1160,1216],[42,65,132,1040,2304,4608],[25,2050,4100,1056,576,704,832],[386,4097,2052,1032,528,96],[82,513,1028,4104,288,2176],[52,2049,514,136,1088,4352],[76,257,2080,640,5120,656],[1025,260,520,2064,4160,648]],0x8a9760423158a97654321000000000186a8976042315a8976543210⟩))
private def part12 : BTree Row := (.node (.leaf ⟨[196,42,25,7],197,1121,[[42,196,4112,768,3072],[1026,260,136,48,2112,4608],[7,264,2080,4160,1152,1168,1664],[257,130,2056,80,544,5120],[4097,18,2176,1536,1540,1568,1600,1792],[2049,514,4104,1280,1284,1296,1312,1344,1408],[65,12,1040,4128,384,2560],[513,2052,1032,144,96,4352],[33,1028,520,2064,320,4224],[66,516,272,1056,1184],[129,2050,4100,72,528,288,1552],[25,4098,36,1088,640,2304],[1025,258,20,160,576,6144]],0x76a9842053176a9845320176a985432107a6984205317a6984532017a6985432107a9684205317a9684532017a9685432108a9764532018a9765432107a9864205317a9864532017a9865432106a9874205315a9873641026a9872514035a9876341206a9875214304a987653021a986754321000000000031a987645320100000000030a76984205310000000002fa7698453201a7698543210a8967453201a8967543210a7968420531a7968453201a7968543210a8976453201a8976543210a7986420531a7986453201a7986543210a6987420531a5987364102a6987251403a5987634120a6987521430a4987653021a9867453201a9867543210a9768420531a9768453201a9768543210a98764532010000000002ea9786420531a9786453201a9786543210a9687420531a9587364102a9687251403a9587634120a9687521430a9487653021⟩) (.leaf ⟨[448,161,82,76,52,42,25,7],449,449,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[42,65,2052,144,4352],[130,4160,768,3072,769,772,776,784,800],[4224,1280,2560,1281,1282,1284,1288,1296,1312],[76,640,2304,5120],[7,2056,272,96,1152,4608],[82,257,4100,520,1056,2176],[4097,258,132,1032,2064,544],[161,2050,264,528,1088],[52,1025,514,4104,2112,770],[2049,4098,516,136,1040,288],[25,1026,260,4128,576],[448,513,1028,4112,2080]],0x8a9760132458a9760314258a9765341208a9765432108a9760423158a976543210a8976013245a8976031425a8976534120a8976543210a8976042315a8976543210⟩))
private def part13 : BTree Row := (.node (.leaf ⟨[448,42,25,7],449,449,[[42,448,20,2560,5120],[4097,18,36,1536,1600,1664,1792],[7,136,272,96,4608,3072],[25,1028,4160,640,2304],[33,260,1040,2112,4224],[516,80,1056,2176,4352],[513,66,4100,1032,2064,288],[1025,258,2052,520,144,4128],[129,514,264,4112,2080,1088],[2050,68,4104,48,1152,768],[2049,130,12,576,1280],[257,1026,72,528,160,6144],[65,4098,132,2056,544]],0x76a9825140376a9852143076a9842053176a9854321076a9845320176a985432107a6982514037a6985214307a6984205317a6985432107a6984532017a6985432107a9682514037a9685214307a9684205317a9685432107a9684532017a9685432107a9862514037a9865214307a9864205317a9865432107a9864532017a9865432106a9874205316a9874532016a9872514036a9875432106a9875214306a987543210a7698251403a7698521430a7698420531a7698543210a7698453201a7698543210a7968251403a7968521430a7968420531a7968543210a7968453201a7968543210a7986251403a7986521430a7986420531a7986543210a7986453201a7986543210a6987420531a6987453201a6987251403a6987543210a6987521430a6987543210⟩) (.leaf ⟨[769,161,82,76,52,42,25,7],770,770,[[82,769,2052,4128],[76,161,2050,272,5120],[42,65,516,1152,6144,1408],[52,4104,1088,2176,1344,1600],[2049,192,1280,4608,1282,1284,1288,1296,1312],[4160,2304,1536,1538,1540,1544,1552,1568,1664],[1025,2112,640,4352],[7,1032,4112,2080,576,384],[4098,136,1040,320,2560],[25,514,260,1056,4224],[4097,130,1028,2056,528,288],[1026,132,264,2064,544],[258,4100,520,144,96,3072]],0x8a9765432108a9765123408a9765214308a9765341208a9765432108a9760423158a976543210⟩))
private def part14 : BTree Row := (.node (.leaf ⟨[385,97,25,7],386,386,[[97,10,132,272,2560,5120],[25,258,36,192,4608,3072],[7,520,1040,160,4160,2304],[385,4100,1032,528,2112],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[514,1028,72,2064,288,4224],[4097,130,12,48,1088,768],[1026,2052,264,144,4128,576],[2049,4098,516,40,320,1152],[66,20,2056,544,1280],[2050,260,4104,80,1056,640],[513,18,68,136,2080,4352],[1025,34,4112,2176]],0x5a3412987605a3421987605a3498127605a3498217605a3498761205a3498762105a4312987605a4321987605a4398127605a4398217605a4398761205a4398762105a9834127605a9834217605a9834761205a9834762105a9843127605a9843217605a9843761205a9843762105a9876341205a9876342105a9876431205a987643210a5341298760a5342198760a5349812760a5349821760a5349876120a5349876210a5431298760a5432198760a5439812760a5439821760a5439876120a5439876210a5983412760a5983421760a5983476120a5983476210a5984312760a5984321760a5984376120a5984376210a5987634120a5987634210a5987643120a5987643210⟩) (.leaf ⟨[770,161,82,76,52,42,25,7],771,771,[[76,161,1040,4352,2560],[82,520,1152,6144,1408],[25,516,320,3072],[52,2049,264,1088,4224,1600],[7,528,288,4160,2176,1552],[513,4100,1032,272,2080,192],[42,4097,1028,144,2112,1284,1540],[770,132,4104,2064,1056],[260,2056,96,640,5120],[65,1026,136,4112,544,2304],[130,1280,4608,1288,1296,1344],[257,4098,2052,1536,1544,1664],[1025,2050,4128,576,384]],0x98a7604231598a765432109a8760423159a8765432108a9765432108a9760132458a9760314258a9765341208a9765432108a9760423158a976543210⟩))
private def part15 : BTree Row := (.node (.leaf ⟨[386,97,25,7],387,833,[[25,386,1028,544,2112],[97,514,132,264,2064,5120],[513,66,4100,2056,144,288,1168],[2050,136,1280,4608,1296,1312,1344],[7,4112,2080,320,1152,1160,1664],[4097,2176,1536,1538,1540,1544,1552,1568,1600,1792],[1026,20,72,160,768,6144],[2049,10,516,272,1056,4160,1184],[129,18,2052,1032,4128,576,1288],[34,260,520,80,4224,3072],[12,48,1088,4352,2560,1216],[257,4098,68,40,1040,640],[1025,36,4104,528,192,2304]],0x87a965432105a3498761024a3598762105a4398761024a5398762105a9834127605a9834217605a9834761205a9834762105a9843127605a9843217605a9843761205a9843762105a9876341205a9876342105a9876431205a987643210a9783465210a9784365210a9786534210a9786543210a5349876102a4359876210a9873465210a9874365210a987653421000000000032a5439876102a4539876210a5983412760a5983421760a5983476120a5983476210a5984312760a5984321760a5984376120a5984376210a5987634120a5987634210a5987643120a5987643210⟩) (.leaf ⟨[642,385,82,76,52,42,25,7],643,643,[[76,385,4112,544,3072],[160,576,1280,6144,1282,1284,1288,1296],[2176,4352,1536,1537,1540,1544,1552,1568,1600],[52,65,1026,520,4224,2304],[2056,144,768,772,800,832,1792],[258,4100,1152,2560,1160,1168,1184,1216],[25,4098,516,1056,2112,1312],[4097,136,528,2080,1088,1344],[82,1025,2052,264,4128,776],[642,2049,260,4104,1040,96],[7,1032,2064,288,192,4608],[33,2050,1028,272,4160,784,1156],[42,513,132,320,5120]],0x79a850324167a9856342107a986543210⟩))
private def part16 : BTree Row := (.node (.leaf ⟨[896,97,25,7],897,897,[[896,66,40,1040,6144],[25,2050,132,544,320,5120],[97,514,264,4112,3072],[10,1028,528,288,4160,2176],[513,4098,2052,1032,272],[257,130,4100,80,2080,1536],[34,20,4104,1152,2560],[129,18,12,4128,2112,1280],[4097,1026,68,2064,160],[516,2056,1056,192,4352],[7,520,48,1088,4224,2304],[2049,260,72,144,4608],[1025,258,36,136,576]],0x87a9126543087a9216543087a9651243087a9652143087a9654312087a9654321021a987654308a7912654308a7921654308a7965124308a7965214308a7965431208a7965432102a1987654308a9712654308a9721654308a9765124308a9765214308a9765431208a9765432102a9187654305a9834127605a9834217605a9834761205a9834762105a9843127605a9843217605a9843761205a9843762105a9876341205a9876342105a9876431205a987643210⟩) (.leaf ⟨[672,385,82,76,52,42,25,7],673,673,[[76,672,4352,3072],[82,132,2560,5120],[25,130,1280,6144,1312,1344,1792],[42,4097,1088,2304,1216,1600],[52,264,4160,2176,1536,1537],[7,1032,2080,4224,768,832],[33,1028,136,272,2112,4608],[2049,260,4128,576,1152],[385,2050,4100,520,1040],[65,1026,2052,4104,528,288],[514,2064,1056,192],[1025,258,516,2056,4112,96],[513,4098,144,320]],0x97a8601324597a8603142597a8602413597a860423159a7865123409a7865214309a7865341209a7865432109a8765123409a8765214309a8765341209a87654321079a850324167a9856342107a986543210a9786512340a9786521430a9786534120a9786543210⟩))
private def part17 : BTree Row := (.node (.leaf ⟨[168,98,25,7],169,897,[[7,168,272,576,6144,1600],[25,98,1028,2304,4608,1156],[10,4128,1280,2560,1284,1296,1344,1408],[257,514,20,2056,1056,192],[260,520,1040,4224,1104],[130,4100,264,528,2080,1088],[33,2050,68,144,768,5120],[1025,36,4104,2064,320,640],[513,18,132,72,4352,3072],[4097,1026,516,80,288,2176],[65,2052,1032,4112,544,384],[2049,258,12,48,4160,1152,1664],[129,4098,2112,1536,1540,1552,1792]],0x65a4209381765a4932087165a9438720165a987432106a5420938176a5493208716a5943872016a5987432105a9310847265a9384107624a9321857064a9385217604a9231708565a9834761024a9835762104a9270318654a9720863152a9851764305a9876341204a9876352014a9786203512a987651403a9826140753a9862175403a6542093817a9867521430a654932087100000000034a6594387201a6598743210a5931084726a5938410762a8967521430a4932185706a4938521760a8976543210a4923170856a5983476102a4983576210a4927031865a4972086315a2985176430a5987634120a4987635201a4978620351a2987651403a9531084726a9538410762a9867521430a9432185706a943852176000000000033a9423170856a9583476102a9483576210a9427031865a9472086315a9285176430a9587634120a9487635201a9478620351a9287651403a9804231765a9840276315a9810375642⟩) (.leaf ⟨[289,193,146,76,52,42,25,7],290,593,[[2304,1536,1537,1538,1540,1544,1552,1568,1600,1664],[160,768,6144,770,772,776,784,832,1792],[516,2080,4160,1280,1282,1288,1296,1408],[52,66,2056,384,5120,896],[513,258,2052,1032,4112,96,1160],[25,4098,1028,544,2176,608,1284],[2050,4104,272,576,1152,1156,1184],[42,1025,260,528,2112,4224],[2049,1026,80,640,4352,644,648,672],[7,136,1040,4128,320,2560],[76,146,289,4608,3072],[4097,132,520,1088,1090,1104,1120,1344],[193,514,4100,264,2064,1056]],0xa987651234000000000188a9867521430a9867534120a987651234000000000187⟩))
private def part18 : BTree Row := (.node (.leaf ⟨[388,98,25,7],389,389,[[25,98,388,2560,5120],[7,1536,6144,1544,1552,1568,1600,1664,1792],[257,18,40,192,4608,3072],[2050,4100,72,528,288,1152],[513,258,2052,1032,80,4224],[33,516,264,4112,1088,2176],[130,36,4104,2064,576,1280],[1025,20,136,544,2112,4352],[129,514,2056,4128,320],[520,144,1056,4160,2304],[65,10,1028,48,768],[2049,4098,12,1040,160],[4097,1026,68,272,2080,640]],0x6543a98702165a9438720165a987432107a5634981027a5643981027a5698341207a5698431204a3576981024a3598761207a6534981027a6543981027a6598341207a6598431204a5376981024a5398761207a9856342107a9856432104a7635980124a9835762107a9865342107a9865432104a7653980124a9853762104a7698350214a9876352014a7698530214a987653201a7563498102a7564398102a7569834120a7569843120a4357698102a4359876120a7653498102a7654398102a7659834120a7659843120a4537698102a4539876120a7985634210a7985643210a4763598012a4983576210a7986534210a7986543210a4765398012a4985376210a4769835021a4987635201a4769853021a4987653201⟩) (.leaf ⟨[322,193,146,76,52,42,25,7],323,649,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[514,2052,4160,1280,1281,1288,1296,1312,1408],[76,513,2050,272,160,5120],[52,2049,1026,4104,576,384],[4128,1088,2176,768,769,772,776,784],[146,4097,1028,520,96,2304],[25,288,4224,3072,800],[257,4100,2056,528,1056,1120,1184],[7,1032,80,640,672,896],[322,33,2064,1152,4608,1156,1160],[1025,4098,132,264,544,2112],[42,193,260,4112,2560,1284],[516,136,1040,2080,4352,1104]],0x8a9765432100000000018f0000000018e0000000018d0000000018ca89765432100000000018b0000000018a00000000189⟩))
private def part19 : BTree Row := (.node (.leaf ⟨[392,98,25,7],393,705,[[98,392,20,2560,5120],[25,514,1028,160,2112,4352],[7,2064,576,4224,1280,1312],[18,12,2080,1088,4608,1216,1344],[129,10,36,4112,768,3072,832],[65,2050,132,1040,288,800],[257,1026,2052,72,4128,640],[2049,130,260,520,1056,4160],[4097,68,272,544,2176,1568],[1025,258,40,528,192,6144],[4100,2056,48,1536,1600,1664,1792],[33,4098,516,1032,144,320],[513,4104,80,1152,2304,1184]],0x8765a9214306543a92087187a9654321065a9438720165a987432105a3498107626a5798431204a3965872014a3598217605a4398107626a7598431204a9365872014a5398217606a9857124304a6539208715a9834761024a9835762106a9875124304a6593208715a9843761024a9853762105a9876341204a9876352014a7698203512a987651403a5349810762a6579843120a4396587201a4359821760a987564321000000000035a5439810762a6759843120a4936587201a4539821760a6985712430a4653920871a5983476102a4983576210a6987512430a4659320871a5984376102a4985376210a5987634120a4987635201a4769820351a2987651403⟩) (.leaf ⟨[352,193,146,76,52,42,25,7],353,353,[[2052,4160,1536,1537,1538,1544,1552,1664,1792],[146,2056,4352,1540,1568,1600],[4097,66,260,2064,1056,640],[2112,768,5120,769,770,772,776,784,896],[544,1280,6144,672,1281,1282,1284,1288,1296],[25,4100,576,1152,1184,1408],[42,193,516,272,3072],[7,352,1032,2176,4608],[257,4098,132,520,1040,2080],[52,513,2050,264,1088,4224],[1025,514,136,80,4128,2304],[76,33,1026,4112,384,2560],[2049,258,1028,4104,528,160]],0x8a9675214308a9675341208a9765123408a9765432108a976543210a8967521430a8967534120a8976512340a8976543210a8976543210a9867521430a9867534120⟩))
private def part20 : BTree Row := (.node (.leaf ⟨[896,98,25,7],897,897,[[25,98,896,1028,6144],[7,264,80,544,2176,5120],[514,12,144,288,4160,3072],[513,2052,4104,1040,160,320],[257,130,68,1032,4112,2080],[2049,10,4100,272,192,1536],[258,20,520,4128,2112,1152],[65,132,40,2064,1280,4608],[129,18,2056,1056,576,4352],[516,48,1088,4224,2304],[4097,2050,260,72,528],[1025,4098,36,136],[33,1026,2560]],0x65a9128740365a9218740365a9871243065a9872143043a9876502143a9658720143a987652106a5912874036a5921874036a5987124306a5987214304a3987650214a3965872014a3987652106a9512874036a9521874036a9587124306a9587214304a9387650214a9365872014a9387652107a9856342107a9856432105a9834761024a9835762107a9865342107a9865432105a9843761024a9853762105a9876341204a9876352015a9876431204a987653201⟩) (.leaf ⟨[769,193,146,76,52,42,25,7],770,770,[[76,146,769,4128,3072],[42,193,260,2560,5120],[4097,2304,1536,1538,1540,1544,1552,1568,1600,1664],[2052,1280,4608,1282,1288,1296,1312,1344,1408],[25,66,1056,640,4352],[52,514,1088,384,6144],[1025,2056,544,320,4224],[7,4104,528,288,2112,1152],[132,1032,272,2080,4160],[2049,4098,516,264,1040,160],[258,1028,520,4112,96,2176],[33,1026,4100,2064,576],[2050,136,80,1284]],0x8a9675341208a9675214308a9675341208a9765432108a9765123408a9765432108a976543210⟩))
private def part21 : BTree Row := (.node (.leaf ⟨[800,224,25,7],801,801,[[7,224,264,1040,6144],[25,800,68,2176,5120],[65,34,260,4104,144,3072],[4098,1028,40,272,2112,640],[129,2050,516,1032,4112,320],[258,2052,136,48,1088,4608],[257,130,4100,72,2064,1536],[33,1026,20,4352,2560],[36,2056,528,4160,1152],[2049,10,576,4224,1280],[4097,66,132,520,1056,2304],[1025,514,12,80,2080,384],[513,18,4128]],0x534120a9876534210a9876216a9504873216a9540873216a9587043216a9587403218a9765430543120a9876543210a9876261a9504873261a9540873261a9587043261a9587403281a97654302a9165048732a9165408732a9165870432a9165874032a9187654302a9615048732a9615408732a9615870432a9615874032a98176543026543018a9726543081a97265430a9187265430a98172a9871654305a9876341205a9876342105a9876431205a987643210⟩) (.leaf ⟨[770,193,146,76,52,42,25,7],771,771,[[52,193,770,4104,3072],[76,146,288,2560,5120],[4097,66,2304,1536,1540,1544,1552,1568,1664],[2049,1280,4608,1284,1288,1296,1312,1344,1408],[42,1025,576,2176,4352],[25,1056,320,640,6144],[7,2056,4112,1088,384,1600],[513,260,4128,2112,1152],[257,1026,516,2064,160,4160],[2052,1032,272,96,4224],[4098,132,520,1040,2080],[33,2050,1028,264,528],[4100,136,80,544]],0x98a765432109a8765432108a9675341208a9675214308a9675341208a9765432108a9765123408a9765432108a976543210⟩))
private def part22 : BTree Row := (.node (.leaf ⟨[76,52,42,25,7],77,1121,[[25,1026,132,288,4160,2560],[42,257,4100,528,192,3072],[52,2049,258,1032,576,4224],[76,4097,2050,1040,160,768],[513,18,2052,4104,96,384,1408],[2176,1536,1537,1538,1540,1544,1552,1568,1600,1792],[129,66,1028,4112,544,2304],[7,136,2064,1056,320,4608],[640,1280,6144,1281,1282,1284,1288,1296,1312,1344],[2112,1152,4352,1153,1154,1156,1160,1168,1184,1664],[33,4098,516,2056,272,1088,1216],[1025,130,260,520,80,4128],[65,514,264,144,2080,5120]],0x7a9860423157a9864023517a9864532017a9865432107a9864532017a9865432100000000003ca8796543210a8796042315a8796402351a8796512340a8796543210a8796453201a8796543210a8976543210a8976042315a8976402351a8976512340a8976543210a8976453201a8976543210a7986042315a7986402351a7986453201a7986543210a7986453201a79865432100000000003ba9876042315a9876402351a98765123400000000003aa987645320100000000039a9786042315a9786402351a9786453201a9786543210a9786453201a9786543210a9876042315a9876402351a987645320100000000038a987645320100000000037a987645320100000000036⟩) (.leaf ⟨[448,289,146,76,52,42,25,7],449,578,[[4098,2304,1536,1537,1540,1544,1552,1568,1600,1664],[132,1088,768,6144,776,784,1089,1090,1120],[1026,4104,272,2112,640,641,644,672],[2049,1028,136,576,4352,578,592,608],[129,2050,96,1280,4608,1284,1288,1296],[7,448,1032,4112,544],[52,65,2056,4224,770,1282,1538,1792],[1025,258,4100,520,80,2080,648],[4097,66,2052,264,528,1056,1184],[42,513,260,1040,2176,1104],[25,516,160,4160,3072,772],[514,2064,4128,1152,1153,1156,1160],[76,146,289,2560,5120]],0x190⟩))
private def part23 : BTree Row := (.node (.leaf ⟨[193,52,42,25,7],194,1105,[[52,257,130,1032,4160,2560],[513,18,2052,4104,1088,384,1120],[2049,1026,260,72,528,160],[96,1152,2304,4608,1154,1156,1160,1168],[25,514,132,288,2112,5120],[258,1028,136,2064,4128,576],[4097,2050,12,80,1056,768,1184],[33,4098,68,2056,272,640,1664],[7,520,1040,2080,320,4224],[42,193,516,4112,3072],[1025,66,4100,264,144,544],[1280,6144,1281,1282,1284,1288,1296,1312,1344,1408,1792],[2176,4352,1536,1537,1538,1540,1544,1552,1568,1600]],0x8a9765123408a9765214308a9765341208a9765432106a9873541026a9875341206a987543210a98675432100000000004200000000041a9876512340a9876521430a9876534120000000000400000000003fa8967543210a8967512340a8967521430a8967534120a8967543210a8976543210a8976512340a8976521430a8976534120a8976543210a6987354102a6987534120a6987543210a9867543210a9867512340a9867521430a9867534120a98675432100000000003ea9876512340a9876521430a98765341200000000003da9687354102a9687534120a9687543210⟩) (.leaf ⟨[577,289,146,76,52,42,25,7],578,645,[[2049,1026,4100,272,640,648,672],[2112,4352,1536,1538,1540,1544,1552,1568,1664],[4098,132,264,80,544,3072],[76,146,289,2560,5120],[136,2080,1280,1282,1284,1296,1344,1792],[514,260,4112,1152,1153,1160,1184,1216],[42,4097,516,1040,192,2304],[52,577,2050,1032,4224,1288],[25,66,2052,4128,384,896,1408],[129,520,1088,6144,776,1090,1104,1120],[258,1028,2064,96,4608,1156],[1025,2056,160,4160,768,770,772,784],[7,4104,528,1056,320,2176]],0x191⟩))
private def part24 : BTree Row := (.node (.leaf ⟨[448,52,42,25,7],449,449,[[42,448,4608,3072],[12,1536,6144,1600,1664,1792],[7,264,80,160,2560,5120],[52,129,1026,520,4160,2304],[257,516,1040,2112,4224],[513,66,1032,2176,4352],[1025,258,2052,72,528,4128],[65,4100,2064,544,1152],[33,130,2056,4112,576,1280],[25,4098,132,2080,1088,768],[2049,514,1028,4104,144,288],[4097,2050,68,272,1056,640],[18,260,136,96]],0x76a9804231576a9840235176a9842053176a9843502176a9845320176a985432107a6980423157a6984023517a6984205317a6984350217a6984532017a6985432107a9680423157a9684023517a9684205317a9684350217a9684532017a9685432107a9860423157a9864023517a9864205317a9864350217a9864532017a9865432106a9873541026a9875341206a987543210a7698042315a7698402351a7698420531a7698435021a7698453201a7698543210a7968042315a7968402351a7968420531a7968435021a7968453201a7968543210a7986042315a7986402351a7986420531a7986435021a7986453201a7986543210a6987354102a6987534120a6987543210⟩) (.leaf ⟨[704,289,146,76,52,42,25,7],705,705,[[289,704,4100,3072],[42,1280,6144,1344,1408,1792],[76,146,2080,768,5120],[2112,4352,1536,1537,1538,1540,1544,1552,1568],[25,260,1088,4224,2560],[7,80,1152,2304,4608],[513,272,1056,4160,2176],[52,4097,514,1032,384],[1025,2050,132,264,4112,544],[65,258,2052,520,1040,4128],[2049,1026,4104,528,160,320],[129,4098,1028,2056,96],[66,516,136,2064]],0x9a6872041539a6782405139a6783450129a6873541029a8670314259a7684205319a7684350219a8675341209a8760132459a7864023519a7864532019a876543210a9687301452a9678310542a9678345012a9687354102⟩))
private def part25 : BTree Row := (.node (.leaf ⟨[112,76,42,25,7],113,1091,[[25,514,36,192,2304,5120],[65,258,1028,520,4112,2080,1156],[4097,2050,264,144,544,1088],[513,18,132,1056,2112,4352],[384,1536,6144,1537,1538,1540,1544,1552,1568,1600],[257,66,20,2056,4128,640,1664],[4224,1280,1281,1282,1284,1288,1296,1312,1344,1792],[42,129,2052,1040,4160,768],[112,2049,130,260,1032,4608],[76,1025,4098,528,288,2176],[33,1026,516,136,2064,320],[4100,1152,2560,1153,1154,1160,1168,1184,1216,1408],[7,4104,272,160,576,3072]],0x7a9845630127a9846530217a9854631027a9864532017a9856431207a98654321000000000046a8790213465a8792013645a8792103654a8796543210a8794653021a8796453201a8796543210a8970213465a8972013645a8972103654a8976543210a8974653021a8976453201a8976543210a7984563012a7984653021a7985463102a7986453201a7985643120a7986543210a9870213465a9872013645a987210365400000000045a9874653021a987645320100000000044a9784563012a9784653021a9785463102a9786453201a9785643120a9786543210a9874563012a9874653021a9875463102a9876453201a987564312000000000043⟩) (.leaf ⟨[388,321,146,76,52,42,25,7],389,593,[[4224,1536,1537,1538,1540,1544,1552,1568,1600,1792],[513,66,2052,1032,272,4128,1160],[146,2049,520,288,5120],[129,516,2080,4160,1280,1282,1288,1296],[7,2056,528,1056,192,1312],[4097,264,1088,2560,1090,1104,1120,1216],[52,4098,640,2304,641,648,704,1664],[33,258,136,1040,576,6144],[42,388,80,4608,3072],[4100,2112,1152,768,770,776,784,1153,1184],[76,1025,2050,4112,544,672,800],[25,1026,96,2176,4352,608],[321,514,1028,4104,2064,160]],0x8a9765432100000000019300000000192a8976543210⟩))
private def part26 : BTree Row := (.node (.leaf ⟨[146,76,42,25,7],147,1154,[[2049,528,4160,1152,1156,1160,1184,1408],[42,65,20,384,4608,3072],[4097,2050,1028,272,160,576],[4128,2304,1536,1537,1538,1540,1544,1552,1600,1664],[25,1026,132,96,768,6144],[513,2052,264,48,192,5120],[7,1032,4112,2080,320,640],[33,514,260,4104,2064,1088,1216],[76,257,4098,544,2176,1568],[258,4100,136,80,1056,2560],[146,1025,36,520,2112,4352],[4224,1280,1281,1282,1284,1288,1296,1312,1344,1792],[129,66,516,2056,1040,288]],0x7a9486025318a9765432108a9765432108a9765432107a9846530218a9675214308a9765432108a9765432108a976543210a98675214300000000005300000000052a9867521430a986752143000000000051000000000500000000004fa8976543210a8967521430a8967521430a8967521430a7948602531a8976543210a8976543210a8976543210a7984653021a8967521430a8976543210a8976543210a89765432100000000004ea9867521430a9867521430a9867521430a97486025310000000004d0000000004c0000000004ba9784653021a98675214300000000004a000000000490000000004800000000047a9862751043a9867521430a9857410632⟩) (.leaf ⟨[416,321,146,76,52,42,25,7],417,579,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[146,321,516,1032,2080],[2050,1028,4104,576,592,608,704,1284],[76,1025,4098,272,544,1153],[33,514,2064,1152,4352,1156,1160,1216],[258,2056,1040,4128,640,641,644,1104],[132,520,4112,1088,2304,1090,1120],[7,264,80,1056,2176,4608],[25,416,66,4100,2560],[52,4097,1026,136,2112,648],[2049,192,768,5120,770,772,776,784],[513,2052,96,4224,1280,1282,1288,1296],[42,129,260,528,4160,3072]],0x8a97654321000000000194a8976543210⟩))
private def part27 : BTree Row := (.node (.leaf ⟨[176,76,42,25,7],177,1105,[[76,33,258,528,2176,5120],[4097,130,2056,272,1056,576],[25,4098,132,1088,2560,1120,1344],[2064,288,1152,4608,1153,1154,1156,1160,1216],[513,18,1028,96,384,6144],[129,514,36,264,1040,2112],[42,65,20,4224,768,3072],[7,1032,80,4128,640,2304],[2049,66,260,136,4112,544,1284],[176,1025,2050,516,4104,320],[257,1026,4100,520,2080,192],[2052,4160,1280,1281,1282,1288,1296,1312,1408,1792],[4352,1536,1537,1538,1540,1544,1552,1568,1600,1664]],0x8a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a9875214300000000005e0000000005da98764532010000000005c0000000005b0000000005aa987645320100000000059a8976543210a8976543210a8976543210a8976453201a8976543210a8976453201a8976543210a7984563012a7984653021a7985463102a6987251403a7985643120a6987521430000000000580000000005700000000056a987645320100000000055a987645320100000000054a9784563012a9784653021a9785463102a9687251403a9785643120a9687521430a9874563012a9874653021⟩) (.leaf ⟨[578,321,146,76,52,42,25,7],579,579,[[2050,4352,1536,1537,1540,1544,1552,1568,1664],[2049,4160,1280,1282,1284,1288,1296,1312,1408,1792],[7,520,80,160,2304,5120],[42,4097,1088,640,644,896,1104],[129,1026,96,768,6144,772,776,784],[4100,272,1152,2560,1153,1160,1184,1216],[513,1028,2056,4112,288,192],[52,578,264,4224,3072],[132,4104,2064,544,800,1156],[76,1025,4098,528,2080,384],[25,258,516,1056,2176,1120],[146,33,260,1032,2112,4608],[321,2052,136,1040,4128,648]],0x8a976543210a8967031425a8967534120⟩))
private def part28 : BTree Row := (.node (.leaf ⟨[385,76,42,25,7],386,801,[[4097,514,36,2056,272,192,1296],[385,4098,20,1032,96,2560],[528,2112,4224,1280,1282,1284,1288,1312],[33,18,4100,136,320,3072,832],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[2049,288,1152,4608,1154,1156,1160,1168,1216],[76,2050,4112,1056,768,1184],[65,258,516,48,2176,5120],[130,1028,4104,80,544,2304],[42,1025,260,2064,4160,640],[7,520,144,2080,1088,1344],[513,66,132,264,1040,4128],[25,1026,2052,160,576,4352]],0x7a9854631027a9856431207a9845630127a9846530217a9865432107a9854631027a9864532017a9856431207a986543210a9786543210a9786543210a9786543210a9785643120a9786543210a9875643120000000000620000000006100000000060a98756431200000000005fa7985463102a7985643120a7984563012a7984653021a7986543210a7985463102a7986453201a7985643120a7986543210⟩) (.leaf ⟨[608,321,146,76,52,42,25,7],609,609,[[42,4100,80,640,896,1664],[4097,2112,1280,1282,1284,1288,1296,1312,1408,1792],[146,608,1025,4104,2304],[2052,160,4352,1536,1537,1538,1544,1552],[52,321,2050,1032,4608,1160],[1152,768,6144,770,776,784,1153,1156,1184,1216],[25,516,2080,1088,4224,772],[514,132,2056,288,5120],[33,1026,264,528,4160,2176],[7,520,272,192,3072],[129,66,260,1040,4128,2560],[76,513,4098,2064,1056,384],[2049,258,1028,136,4112,1540]],0x9a8765123409a8765432108a976543210a8976042315a8976013245a8976042315⟩))
private def part29 : BTree Row := (.node (.leaf ⟨[392,76,42,25,7],393,801,[[7,4352,1536,1544,1552,1568,1600,1664],[2049,1026,520,144,288,4160],[4097,18,36,1032,320,2176,832],[42,513,4100,1152,2304,1168,1216],[76,257,2050,48,640,5120],[1025,514,2052,272,96,4224],[25,4098,260,544,192,3072],[129,2056,80,1280,4608,1312],[65,20,160,768,6144,1792],[130,4104,528,2080,1088,1344],[258,516,4112,1056,2112,1184],[66,132,1040,4128,2560,1296],[392,33,1028,2064,576]],0x87a9465302187a9645320187a965432108a7946530218a7964532018a7965432108a9746530218a9764532018a9765432107a9854631027a9856431206a9825710346a9827510437a9865432106a9852713046a9872514036a9857213406a987521430a9786453201a9786543210a8794653021a8796453201a8796543210a9874653021a987645320100000000063a8974653021a8976453201a8976543210a7985463102a7985643120a6982571034a6982751043a7986543210a6985271304a6987251403a6985721340a6987521430⟩) (.leaf ⟨[641,321,146,76,52,42,25,7],642,642,[[641,4100,2112,1280,1282,1288,1296,1312],[321,2050,4224,1536,1540,1544,1552,1568],[42,4112,1152,2560,1216,1408],[52,2056,1088,384,1600],[4160,768,770,772,776,784,800,1792],[76,146,544,2304,5120],[25,66,260,160,4608,3072],[7,4104,1040,288,576,2176],[4097,258,132,1032,528,2080],[1025,514,264,2064,4128,192],[516,272,1056,6144],[2049,4098,1028,520,96,1284],[33,1026,2052,136,80,4352,1538]],0x98a6753412098a6752143098a675341209a8765432109a8765123409a8765432108a976543210⟩))
private def part30 : BTree Row := (.node (.leaf ⟨[400,76,42,25,7],401,705,[[400,2050,36,4104,1088,1600],[42,4100,2112,1536,1552,1664,1792],[25,4098,2052,1152,768,800,1216],[65,20,1032,160,2304,4608],[76,4097,1026,528,288,2176],[258,132,520,96,5120],[257,66,516,136,48,3072],[129,260,2064,544,4160,1568],[1025,18,2080,576,4224,832],[513,130,1028,2056,4128,320],[7,80,1056,4352,2560,1184],[2049,4112,640,1280,1312,1344],[33,514,264,1040,192,6144]],0x87a9654321087a9465302187a9645320187a965432108a7965432108a7946530218a7964532018a7965432108a9765432108a9746530218a9764532018a9765432107a9854631027a9856431207a9845630127a9846530217a9865432107a9854631027a9864532016a9857213406a987521430a8796543210a8794653021a8796453201a8796543210a987564312000000000064a8976543210a8974653021a8976453201a8976543210a7985463102a7985643120a7984563012a7984653021a7986543210a7985463102a7986453201a6985721340a6987521430⟩) (.leaf ⟨[644,321,146,76,52,42,25,7],645,645,[[42,644,272,4160,3072],[2176,4352,1536,1537,1538,1544,1552,1568,1600],[52,4098,1152,2560,1160,1216,1408],[129,2112,768,770,776,784,800,1792],[2049,192,1280,4608,1282,1284,1288,1296,1312],[146,513,1032,4128,2304],[7,4104,1040,2080,576,384],[25,514,2052,288,1088,4224],[1025,2050,4100,264,80,544],[321,1026,520,160,6144],[76,33,258,528,5120],[1028,2056,4112,96],[4097,66,260,136,2064,1056]],0x89a6702413589a675341209a8765432109a8765123409a8765432108a976543210⟩))
private def part31 : BTree Row := (.node (.leaf ⟨[896,76,42,25,7],897,897,[[7,896,80,4128,3072],[25,514,260,96,2176,5120],[42,257,132,1040,576,6144],[76,130,2080,1280,4608],[33,18,520,1088,4224,2304],[513,48,2112,1152,4352],[129,272,1056,4160,2560],[65,2052,4112,288,1536],[1026,4100,136,2064,544,320],[1025,2050,20,4104,160],[2049,4098,1028,264,528],[4097,258,516,2056,192],[66,36,1032,144]],0x87a9465302187a9645320187a9654321087a9654321087a9465302187a9645320187a965432108a7946530218a7964532018a7965432108a7965432108a7946530218a7964532018a7965432108a9746530218a9764532018a9765432108a9765432108a9746530218a9764532018a9765432107a9854631027a9856431207a9845630127a9846530217a9865432107a9854631027a9864532017a9856431207a986543210⟩) (.leaf ⟨[672,321,146,76,52,42,25,7],673,673,[[321,672,2052,1032,4112],[25,258,4100,1152,2560,1216],[4224,2304,1536,1537,1538,1540,1544,1552,1600],[2112,1280,4608,1282,1284,1288,1296,1312,1408],[129,96,768,3072,770,772,776,784],[76,146,513,1056,4352],[42,528,1088,384,6144],[7,264,1040,4128,576,2176],[52,2049,1026,136,4160],[4097,514,1028,2056,272,192],[1025,2050,516,4104,80,288],[33,66,260,520,2064,5120],[4098,132,2080,1792]],0x98a6703142598a6702413589a675341208a9760132459a8765123409a8765432108a976543210⟩))
private def part32 : BTree Row := (.node (.leaf ⟨[164,84,42,25,7],165,1097,[[4097,514,12,2064,1088,384,1120],[1025,66,2052,264,144,544],[7,136,4112,1056,320,2560],[4098,2080,1152,768,1153,1160,1168,1216],[164,257,2050,72,528,5120],[129,258,4100,520,1040,96],[513,1026,4104,48,192,2304],[42,65,1028,272,2176,4608],[33,18,260,2056,576,4224,1600],[84,2049,1032,4128,640],[1280,6144,1281,1282,1284,1288,1296,1312,1344,1408,1792],[2112,4352,1536,1537,1538,1540,1544,1552,1568,1664],[25,130,516,288,4160,3072]],0x6a9281750348a9765432108a9765432106a9827150438a9765432105a9781624035a9876124305a987643120a98674532010000000006fa98674532010000000006e0000000006d0000000006ca98674532010000000006ba8976543210a8967453201a8967453201a6928175034a8967453201a8976543210a8976543210a8976543210a6982715043a8976543210a5978162403a5987612430a59876431200000000006aa9867453201a9867453201a9628175034a9867453201000000000690000000006800000000067a968271504300000000066a9578162403a9587612430a958764312000000000065a9804276135a9840726153⟩) (.leaf ⟨[704,321,146,76,52,42,25,7],705,705,[[704,1280,6144,1282,1284,1288,1296,1312],[129,4160,2304,1536,1538,1544,1552,1568],[25,4100,96,1152,2560,1408],[52,1025,4098,264,2112,1537],[2049,4224,768,770,772,776,784,800,1792],[76,513,258,2064,160,5120],[42,2052,1040,384,4608],[7,520,80,1056,4352],[2050,260,136,4112,544,1088],[321,1026,516,2056,4128],[66,132,4104,528,288,3072],[33,514,1032,272,2176],[146,4097,1028,2080,1540]],0x9a8765432109a8765123409a8765432109a8765432109a8765432109a8765123409a8765432108a976543210⟩))
private def part33 : BTree Row := (.node (.leaf ⟨[224,84,42,25,7],225,801,[[65,2050,4100,136,528,288,1312],[33,18,2052,4104,1088,384,896],[513,66,36,264,1040,4224],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[42,1025,260,144,2112,4608],[4128,1280,2560,1281,1282,1284,1288,1296,1344,1408],[544,4160,1152,2304,1153,1154,1156,1160,1168],[224,257,514,12,2064,5120],[84,4097,258,520,1056,2176],[25,1026,132,2080,768,832],[2049,130,516,1032,4112,320],[129,4098,1028,2056,272,576],[7,72,48,640,4352,3072]],0x7a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9876124305a98764312000000000074a9875612340a9876521430a98756341200000000007300000000072a8975612340a8976521430a8975634120a8976543210a8976543210a7985612340a7985634120a6982715043a7986521430a7986543210a6987251403a5987612430a5987643120a9875612340a9876521430a98756341200000000007100000000070a9785612340a9785634120a9682715043a9786521430a9786543210a9687251403a9587612430a9587643120⟩) (.leaf ⟨[770,321,146,76,52,42,25,7],771,771,[[52,770,4224,3072],[146,321,4100,2560],[2112,1280,4608,1284,1288,1296,1312,1408],[4098,2304,1536,1537,1540,1544,1552,1568,1600,1664],[25,2080,1088,640,4352],[76,33,272,1152,6144],[7,2056,4112,1056,576,384],[42,1025,516,4160,2176],[4097,1026,260,520,2064,160],[2049,66,132,1032,528,288],[513,2052,264,1040,4128,192],[2050,136,96,5120],[129,1028,4104,80,544]],0x9a8765432109a8765432109a8765123409a8765432109a8765432109a8765432109a8765123409a8765432108a976543210⟩))
private def part34 : BTree Row := (.node (.leaf ⟨[385,84,42,25,7],386,785,[[1025,66,132,2056,4112,288,800],[84,2049,1026,4104,160,768],[4224,1280,2560,1282,1284,1288,1296,1312,1344],[2080,1536,1537,1538,1540,1544,1552,1600,1664,1792],[4097,576,1152,832,1154,1156,1160,1168,1184],[25,258,516,96,2176,5120],[42,513,4100,144,320,3072],[33,514,12,2064,1088,4352,1216],[2050,1028,264,48,192,4608],[130,2052,520,272,1056,4160],[385,4098,36,1032,528,2112],[7,72,1040,4128,640,2304],[65,18,260,136,544,6144,1568]],0x7a9865432107a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9876124305a987643120a9785612340a9786521430a9785634120a9786543210a987563412000000000076a9875612340a9876521430a987563412000000000075a7986543210a7985612340a7985634120a6982715043a7986521430a7986543210a6987251403a5987612430a5987643120⟩) (.leaf ⟨[772,321,146,76,52,42,25,7],773,773,[[146,772,2049,4128],[7,4160,1280,2560,1288,1312,1408],[42,321,2064,640,5120],[4100,2304,1536,1537,1538,1544,1552,1568,1600,1664],[25,258,2052,160,1088,4608],[52,2056,576,1152,4352],[76,513,2050,272,1056,4224],[66,4104,1040,544,2176],[1028,520,288,192,6144],[4097,1026,136,528,2080],[1025,514,4112,2112,384],[129,4098,1032,96],[33,132,264,80,3072]],0x9a8765123409a8765432109a8765432109a8765432109a8765123409a8765432109a8765432109a8765432109a8765123409a8765432108a976543210⟩))
private def part35 : BTree Row := (.node (.leaf ⟨[386,84,42,25,7],387,785,[[513,260,136,2064,96,5120],[25,1026,132,544,4160,800],[2049,66,4224,1280,1284,1288,1296,1312,1792],[33,4098,320,1152,2560,1156,1160,1168],[2176,4352,1536,1538,1540,1544,1552,1568,1600],[386,1025,516,72,4112,2080],[2050,12,272,1056,576,1184],[42,257,4100,528,192,3072],[65,1028,2056,144,288,4608],[84,129,514,1032,4128,2304],[2052,4104,1040,160,768,832],[7,520,48,1088,6144,1216,1344],[4097,18,36,264,2112,640,1664]],0x87a965432108a7965432108a9765432107a9865432107a9856123407a9856341206a9827150437a9865214306a9874532016a9872514035a9867342105a987643120a9786543210a9786543210a9786543210a87965432100000000007b0000000007a000000000790000000007800000000077a8976543210a7986543210a7985612340a7985634120a6982715043a7986521430a6987453201a6987251403a5986734210a5987643120⟩) (.leaf ⟨[388,322,146,76,52,42,25,7],389,389,[[2056,272,1536,1537,1538,1568,1600,1664],[129,2080,4160,1540,1544,1552,1792],[76,2176,768,5120,769,784,800],[2050,4100,576,1280,592,704,1281,1288,1312],[146,1025,2052,264,96,4608],[42,2049,516,1040,4224,1104,1296],[25,4098,544,1152,2304,1216],[7,520,4112,160,1088,776],[33,80,640,4352,3072,648],[52,257,1026,4104,192,2560],[388,4097,514,1056,2112],[322,513,1032,2064,4128,1160],[65,1028,136,528,288,6144]],0x8a9670241358a9675341208a9760423158a9765432107a986453201a8967024135a8967534120a8976042315a8976543210a7986453201⟩))
private def part36 : BTree Row := (.node (.leaf ⟨[416,84,42,25,7],417,417,[[84,130,264,4608,3072],[25,260,1536,6144,1568,1600,1664],[42,129,2052,576,5120,832],[7,4128,1088,2560,1216,1344],[33,1026,12,4160,640,2304],[257,36,1032,528,2112,4224],[18,4100,520,2176,1280],[4098,72,144,2080,768,1792],[1025,2050,48,192,4352,704],[513,258,4104,2064,96,1152],[416,65,514,1028,4112],[4097,132,2056,1040,544,320],[2049,66,516,136,272,1056]],0x87a9561234087a9652143087a9563412087a9654321087a965432108a7956123408a7965214308a7956341208a7965432108a7965432108a9756123408a9765214308a9756341208a9765432108a9765432107a9865432107a9856123407a9856341206a9827150436a9874205316a9874532016a9872514035a9876124305a987643120a8795612340a8796521430a8795634120a8796543210a8796543210a8975612340a8976521430a8975634120a8976543210a8976543210a7986543210a7985612340a7985634120a6982715043a6987420531a6987453201a6987251403a5987612430a5987643120⟩) (.leaf ⟨[592,322,146,76,52,42,25,7],593,593,[[1026,4112,2176,768,769,772,776,800],[2052,4352,1536,1537,1538,1544,1568,1664],[4160,1280,1281,1288,1296,1312,1408,1792],[592,4097,2050,260,1032,160],[322,33,2064,1152,4608,1156,1160],[7,520,4128,192,2304,1216],[76,513,1056,384,6144],[146,2049,4100,264,544,1088],[25,514,132,288,2112,5120],[42,257,1040,4224,2560],[52,1025,2056,640,896],[129,516,4104,272,96,3072],[65,4098,1028,136,2080,1284,1540]],0x8a9670314258a9675341208a9760423158a9765432107a986453201a8967024135a8976512340a8976013245a8967521430⟩))
private def part37 : BTree Row := (.node (.leaf ⟨[896,84,42,25,7],897,897,[[42,84,896,4097,3072],[7,264,528,96,2176,5120],[25,130,576,1280,6144],[257,12,144,2080,1088,4608],[514,260,1056,2112,4224],[33,18,72,1152,4352,2560],[4128,192,2304,1536],[513,2052,136,1040,288,4160],[129,1026,4100,2056,544,320],[65,2050,132,1032,4112],[1025,258,516,4104,2064,160],[2049,4098,1028,520,48],[66,36,272]],0x87a9563412087a9654321087a9561234087a9652143087a9563412087a9654321087a965432108a7956341208a7965432108a7956123408a7965214308a7956341208a7965432108a7965432108a9756341208a9765432108a9756123408a9765214308a9756341208a9765432108a9765432107a9865432107a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9876124305a987643120⟩) (.leaf ⟨[644,322,146,76,52,42,25,7],645,645,[[25,322,644,4128,3072],[42,4097,1152,2560,1216,1408],[4224,2304,1536,1537,1538,1544,1552,1568,1600],[2080,192,768,5120,769,776,784],[2112,1280,4608,1281,1284,1288,1296,1312],[76,146,513,1056,4352],[52,1025,4098,2056,576,384],[257,1032,4112,544,2176],[7,136,528,288,1088,6144],[33,514,2052,264,1040,4160],[65,2050,1028,520,272,160],[129,1026,260,4104,2064,96],[2049,4100,80,800,1792]],0x89a6702413598a6753412089a675341208a9760423159a8765432108a9765432107a986453201⟩))
private def part38 : BTree Row := (.node (.leaf ⟨[322,193,42,25,7],323,785,[[4098,260,544,2112,1152,1160,1168],[257,130,4100,1032,528,2080,1096],[193,18,36,1280,2560,1288],[25,1026,516,96,2176,4352],[1025,68,2056,48,384,4608],[7,136,80,768,6144,800,1792],[4112,2304,1536,1537,1538,1540,1544,1568,1600,1664],[2049,514,20,4104,1056,1120,1184,1312],[42,513,132,272,4160,3072],[322,4097,1028,520,2064,160],[12,144,288,576,5120],[2052,264,4128,1088,640,1104],[33,2050,72,1040,4224,1296,1552]],0x6a4209875316a4538972016a2518974036a5439872106a5219874306a5439872106a9874205316a8974532016a8972514036a9875432106a9875214306a987543210a6420987531a9786453201a9453786201a6453897201a62518974030000000007f0000000007ea9543876210a6543987210a6521987430a97864532010000000007d0000000007ca6543987210a6987420531a6897453201a6897251403a6987543210a6987521430a6987543210a9031486725a9301846752a9310875642a9543876210⟩) (.leaf ⟨[388,322,193,76,52,42,25,7],389,389,[[4224,1536,1537,1538,1540,1544,1552,1568,1600,1792],[76,513,4098,2176,1280,1296,1312],[42,144,576,4352,3072],[388,4097,1026,520,2064,96],[7,1056,768,6144,776,784,1120,1184],[322,2049,1028,4112,640,648,672],[2050,4104,1040,544,608,800,1168],[272,2080,4160,1152,1160,1664],[257,130,516,2056,80,4128,1104],[25,514,4100,160,1088,2304],[33,2052,1032,528,592,656,1288],[52,193,264,2560,5120],[1025,18,136,288,2112,4608]],0x7a4538962017a5439862107a8964532017a986543210a7453896201a7543986210a7896453201a7986543210⟩))
private def part39 : BTree Row := (.node (.leaf ⟨[324,193,42,25,7],325,673,[[257,130,20,520,96,5120],[513,4098,132,2112,1280,1288,1296,1312],[7,72,528,2080,384,1552],[25,514,2052,1056,4352,1120,1184],[18,516,264,4128,1088,2176],[2064,4224,1536,1537,1538,1540,1544,1568,1600,1792],[2049,66,36,4104,272,1152,1664],[1025,136,80,544,6144,800],[42,324,4112,640,3072],[33,258,4100,2056,1040,576,1168],[4097,1032,144,288,2560],[2050,1028,160,4160,768,776,784],[193,1026,12,48,2304,4608]],0x6a4209873516a4539870216a2519870438a9675214306a5219873405a6349872108a5219673408a9765214305a6439872106a9874205316a9874532016a9872514035a9876341206a9875214305a987643120a6420987351a6453987021a62519870430000000008200000000081a8967521430a6521987340a563498721000000000080a8521967340a8976521430a5643987210a6987420531a6987453201a6987251403a5987634120a6987521430a5987643120a9420687351a9310857462a9310875462a9534876210⟩) (.leaf ⟨[392,322,193,76,52,42,25,7],393,645,[[42,2052,4352,1536,1537,1552,1600,1664],[193,4112,1538,1540,1544,1568,1792],[130,520,1280,6144,1281,1284,1296,1312],[7,272,1056,2176,4608,1120],[25,2050,4100,288,1088,640],[514,260,2056,144,96,5120],[513,4160,1152,2304,1154,1156,1168,1184],[1040,2080,4224,768,769,772,1104],[257,132,1032,80,4128,2560],[76,4097,18,544,3072,672,800],[33,4098,1028,528,2112,656,784],[52,392,2049,1026,576],[322,1025,516,4104,2064,160]],0x7a8964532017a9865432100000000019700000000196a978645320100000000195a7896453201a7986543210⟩))
private def part40 : BTree Row := (.node (.leaf ⟨[352,193,42,25,7],353,353,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[1025,66,4100,2056,272,160,784],[2050,1032,48,4160,768,769,772,896],[514,12,4112,2080,1088,384],[4098,36,520,2176,1280,1281,1296],[4097,258,20,136,544,3072],[7,4104,528,2112,1152,1184,1408],[513,2052,72,144,1056,4352],[257,1026,132,80,4128,2560],[42,193,260,2064,4608,1284],[25,352,130,516,5120],[2049,68,264,1040,640,672],[33,18,1028,576,4224,2304]],0x4a3951708264a3951827068a9675214308a9675214308a9675432108a9675432108a9765214307a9864205318a9765432107a9864532016a9874205316a9874532014a8970625136a9875432106a9875214306a987543210a4395170826a4395182706a8967521430a8967521430a8967543210a8967543210a8976521430a7986420531a8976543210a7986453201a6987420531a6987453201a4897062513a6987543210a6987521430a6987543210a9402635871a9013472865a9402687351a9013486725⟩) (.leaf ⟨[400,322,193,76,52,42,25,7],401,401,[[4104,2080,1536,1537,1538,1540,1552,1600,1664,1792],[42,193,516,1040,6144,772],[513,4100,288,2112,1152,1154,1160],[7,2056,80,544,4224,800,1568],[25,514,260,1056,1120,1184],[4097,1088,640,2304,642,644,648,672,1104],[2050,1028,4112,96,768,769,776,1156],[4098,528,2176,1280,592,1281,1284,1288,1312],[76,257,1026,2064,160,4608],[400,33,2052,1032,4160,1544],[322,1025,136,4128,2560],[52,130,520,4352,3072],[2049,18,132,264,576,5120,608]],0x7a8964532017a986543210a7896453201a7986543210⟩))
private def part41 : BTree Row := (.node (.leaf ⟨[769,193,42,25,7],770,770,[[193,258,12,48,4608,3072],[769,36,80,2176,5120],[7,2064,1088,4224,1344,1600],[25,2050,4160,1152,1408,1664],[42,516,1040,2112,4352],[33,1028,4112,384,2560],[18,132,4104,1056,576,2304],[1026,68,264,144,544,6144],[2049,66,4100,1032,528,288],[2052,72,4128,640,1280],[4098,260,136,96,1536],[1025,130,20,520,2080,320],[4097,514,2056,272,160]],0x867a9543210867a9521430867a9521430867a9543210867a9543210876a9543210876a9521430876a9521430876a9543210876a95432108a9675432108a9675214308a9675214308a9675432108a9675432108a9765432108a9765214308a9765214308a9765432108a9765432106a9874205316a9874532016a9872514036a9875432106a9875214306a987543210⟩) (.leaf ⟨[592,322,193,76,52,42,25,7],593,593,[[130,4100,2056,1280,1281,1296,1312,1792],[4098,1040,2112,768,769,772,776,800,896],[4112,96,2304,1536,1537,1538,1540,1544,1664],[592,33,1026,2052,136,4352],[4097,1152,2560,1154,1156,1160,1168,1184,1408],[25,2050,260,4128,1088,640],[52,2049,1032,384,4608],[193,1028,544,6144,1284],[76,1025,514,2064,288,4224],[322,520,160,5120],[7,4104,272,1056,2176,1120,1568],[42,257,516,144,3072],[513,18,132,264,2080,4160,1288]],0x7a8964532017a986543210a7986402351a8976512340a8976512340a8976512340⟩))
private def part42 : BTree Row := (.node (.leaf ⟨[770,193,42,25,7],771,771,[[193,770,20,4128,3072],[25,4100,1088,2176,1344,1600],[42,2049,260,4160,1152,1664],[7,520,272,160,2112,5120],[132,1032,96,2304,4608],[4097,130,1028,80,288,2560],[513,68,2056,144,1056,4352],[66,1040,544,384,6144],[516,72,4112,2080,1280,1408],[1025,4098,36,136,2064,576],[33,1026,2052,4104,528,320],[2050,264,48,4224,1536],[257,18,12,640]],0x867a9251403867a9453201867a9251403867a9453201768a9543210876a9251403876a9453201876a9251403876a9453201786a95432108a9675432108a9675214308a9675214308a9675432107a9684532018a9765432108a9765214308a9765214308a9765432107a9864532016a987420531687a9453201687a92514036a9875432106a9875214306a987543210⟩) (.leaf ⟨[642,322,193,76,52,42,25,7],643,643,[[52,642,257,4104,3072],[18,384,1536,1537,1540,1544,1568,1600],[4160,1280,2560,1281,1284,1288,1296,1312,1408],[25,1026,516,96,2176,4352],[2050,1088,4224,768,769,772,776,784,800],[4097,544,1152,2304,1156,1160,1168],[42,193,260,1040,6144,1552],[76,2049,528,288,5120],[4100,520,272,1056,2112,1184],[1025,2052,264,144,4128,576],[7,1032,2064,160,4608],[322,513,1028,136,4112,2080],[33,4098,132,2056,80,1792]],0x9a7864532019a8765432107a8964532017a986543210⟩))
private def part43 : BTree Row := (.node (.leaf ⟨[772,193,42,25,7],773,773,[[42,193,772,4112,3072],[7,2056,4352,1536,1552,1568,1600,1664],[2050,132,1280,4608,1296,1312,1344],[25,68,160,2560,5120],[2049,4100,144,544,320],[1026,12,272,4128,576,2176],[514,2052,1032,48,4160,384],[4098,1040,288,2112,640],[1025,264,528,96,6144],[4097,258,20,136,2080,1088],[257,66,520,2064,1056,4224],[513,18,36,72,1152,1408],[33,130,1028,4104,80,2304]],0x768a9420531768a9453201768a9543210786a9420531786a9453201786a95432108a9675432108a9675214308a9675214305a9348761208a9675432108a9765432108a9765214308a9765214305a9438761208a9765432106a9874205316a9874532016a9872514035a9876341206a9875214305a987643120⟩) (.leaf ⟨[644,322,193,76,52,42,25,7],645,645,[[25,322,644,4128,3072],[2052,4224,1536,1537,1538,1544,1552,1568,1600,1792],[33,4098,1280,2560,1284,1288,1296,1408],[193,2050,768,5120,776,784,800],[7,80,1152,2304,4608,1160,1184],[4104,528,2080,1088,384],[52,1026,520,2112,4352],[76,257,1040,544,6144,1168],[514,136,2064,288,4160,1312],[513,130,4100,2056,272,1056],[2049,260,1032,4112,160,576],[42,4097,1028,144],[1025,18,264,96,2176]],0x9a7864532019a8765432109a7864532019a8765432107a8964532017a986543210a9786453201⟩))
private def part44 : BTree Row := (.node (.leaf ⟨[800,193,42,25,7],801,801,[[193,800,4098,12,3072],[7,4104,48,1088,2176,1344,1600],[25,2052,4160,1152,1408,1664],[42,2049,528,384,5120],[18,1028,160,2304,4608],[33,260,72,1040,4224,2560],[132,1032,2064,576,4352],[66,516,136,272,1056,6144],[513,1026,68,264,144,4128],[2050,4100,96,640,1280],[1025,514,20,2056,320],[4097,258,80,2080,1536],[257,130,36,520,4112,2112]],0x98a76521430768a924051398a76543210768a9251403768a95432109a876521430786a92405139a876543210786a9251403786a95432108a9675432108a9675214307a9684205318a9675432107a9684532018a9765432108a9765214307a9864205318a9765432107a9864532016a9874205316a987453201487a90625136a9875432106a9875214306a987543210⟩) (.leaf ⟨[648,322,193,76,52,42,25,7],649,649,[[52,322,648,4097,3072],[7,2056,1056,4160,768,784,1184],[25,544,2176,5120,800],[4100,96,2560,1168,1296,1408],[193,4098,2064,1280,1288,1312,1792],[264,144,1536,6144,1537,1538,1540,1568,1600],[76,1040,160,2304,1552],[130,260,4104,528,2080,1088],[1025,514,132,272,4128,2112],[513,1026,2052,4112,288],[257,2050,1028,576,4224],[33,18,1032,384,4608],[42,2049,516,80,1152,4352]],0x9a7864532019a7864532019a8765432109a8765432109a7864532018a9765123407a8964532017a986543210a9786453201a9786453201⟩))
private def part45 : BTree Row := (.node (.leaf ⟨[832,193,42,25,7],833,833,[[42,832,2049,20,4224],[193,12,272,2560,5120],[7,48,1152,6144,1408,1664],[25,66,260,1056,2176,4608],[2050,1028,72,528,160,4352],[514,132,1040,4128,2304],[4098,68,2056,144,544,1280],[516,1032,4112,2080,384],[513,4100,136,2064,288,1088],[257,1026,4104,2112,640],[33,130,2052,4160,1536],[1025,258,36,520,80],[4097,18,264,96,3072]],0x98a7654321098a7652143098a7652143098a7654321098a7654321098a765432109a8765432109a8765214309a8765214309a8765432109a8765432109a8765432108a9675432105a9348127605a9348217605a9348761205a9348762108a9765432105a9438127605a9438217605a9438761205a9438762106a9874205316a9874532016a9872514036a9875432106a9875214306a987543210⟩) (.leaf ⟨[656,322,193,76,52,42,25,7],657,657,[[322,656,4128,3072],[76,33,4098,1280,2560,1296,1408],[25,130,1056,4160,2304,1568],[193,2050,1040,768,800],[160,1536,6144,1537,1540,1544,1600,1792],[52,513,1032,2176,4352],[7,264,2064,544,1088,4224],[1026,132,4112,288,2112,1538],[1025,260,136,2080,4608],[257,514,4100,2056,96,1152],[2049,18,1028,4104,576,384],[42,516,272,5120],[4097,2052,520,80,1184,1312]],0x9a7864532019a7864532019a7864532019a8765432109a8765432109a8765432109a7864532018a9765123407a8964532017a986543210a9786453201a9786453201a9786453201⟩))
private def part46 : BTree Row := (.node (.leaf ⟨[336,196,42,25,7],337,673,[[42,2049,4352,1536,1540,1552,1600,1664],[25,2050,4224,800,1312,1568,1792],[196,257,4098,520,48,3072],[4097,18,2052,264,576,1152,1184],[7,4104,2064,1056,640,896,1120],[66,1028,2056,144,4128,768],[65,12,528,2080,384,5120],[1026,20,72,288,2176,4608],[129,260,1040,544,2112],[513,130,36,4112,1088,2304],[33,514,4160,1280,1408],[336,4100,1032,160,2560],[1025,258,516,136,96,6144]],0x769a842053176a9845320176a985432107a6984205314a3219580767a6984532014a3958127604a2319075867a9684205317a9684532014a9358761207a8964205317a9864532012a8519673405a8973106425a9873641026a9872514035a9876341204a8976025314a987653021a7698420531a4321958076a7698453201a439581276000000000085a4231907586a7968420531a7968453201a493587612000000000084a7896420531a7986453201a2851967340a5897310642a5987364102a6987251403a5987634120a4897602531a498765302100000000083a9024831675a9204867315a9103857462⟩) (.leaf ⟨[672,322,193,76,52,42,25,7],673,673,[[7,672,1280,6144,1296],[25,4098,96,1152,2560,1408],[52,322,136,4608,3072],[42,193,2052,768,5120,784],[2080,4224,1536,1537,1538,1540,1544,1552,1600,1792],[76,513,130,1040,4128,2304],[528,1056,2176,4352],[4097,260,520,2064,1088],[257,514,132,1032,4112,2112],[2049,1026,4100,264,144,576],[18,1028,2056,288,4160],[1025,2050,516,4104,272],[33,80,384]],0x9a7864532019a7864532019a7864532019a7864532019a8765432109a8765432109a8765432109a8765432109a7864532019a8765432107a8964532017a986543210a9786453201a9786453201a9786453201⟩))
private def part47 : BTree Row := (.node (.leaf ⟨[772,196,42,25,7],773,773,[[25,196,288,4608,3072],[42,772,65,2064,5120],[7,520,80,160,1280,6144],[20,264,544,4160,2176],[514,12,272,1056,2112,4224],[513,144,2080,1088,4352],[257,18,4128,576,1152],[1026,4112,96,384,2560],[129,2050,4104,48,320,1536],[1025,4098,36,2056,528],[2049,258,4100,1032,640],[4097,130,1028,72,2304],[33,66,2052,136,1040]],0x53412a9807653421a98076867a9453201867a9543210768a9420531435a9786102435a987612054312a9807654321a98076876a9453201876a9543210786a9420531453a9786102453a98761208a9674532018a9675432107a9684205314a9357861024a9358761208a9764532018a9765432107a9864205314a9537861024a9538761206a9874205315a9873641026a9872514035a9876341206a9875214304a987653021⟩) (.leaf ⟨[386,352,193,76,52,42,25,7],387,387,[[4100,2056,1536,1537,1538,1552,1568,1600,1664,1792],[42,193,1028,2064,4352,1540],[7,1032,528,4128,2304,656],[76,2050,1040,4608,1168,1296],[1026,272,4160,640,644,648,672],[513,80,1152,6144,769,1156,1160,1184],[514,4112,160,2112,1280,1281,1284,1288],[52,386,2049,520,1544],[25,66,260,544,4224,3072],[257,516,136,2080,5120],[33,4098,1088,2176,768,772,776,784],[352,1025,18,132,4104,2560],[4097,2052,264,144,1056,576]],0x7a9864023517a9864532017a9864532017a986543210a7986402351a7986453201a7986453201a7986543210⟩))
private def part48 : BTree Row := (.node (.leaf ⟨[784,196,42,25,7],785,785,[[42,196,784,4097,3072],[7,520,4128,1088,2176,1344],[25,2080,4160,1152,1408,1664],[257,514,12,160,2112,5120],[129,20,72,1056,2304,4608],[1026,80,288,4224,2560],[66,2052,1032,144,544,4352],[33,1040,576,384,6144],[1025,18,260,4104,96,640],[513,2050,1028,136,4112,320],[65,130,516,2056,48,1280],[2049,258,4100,1536,1600],[4098,36,264,2064]],0x867a9420531768a9420531768a9543210768a9453201768a9521430876a9420531786a9420531786a9543210786a9453201786a95214308a9674532017a9685214307a9684205317a9684532017a9685432108a9764532017a9865214307a9864205317a9864532017a986543210587a93106425a9873641026a9872514035a987634120487a96025314a987653021⟩) (.leaf ⟨[388,352,193,76,52,42,25,7],389,389,[[2056,4224,1536,1537,1538,1540,1552,1568,1600,1792],[193,2050,1028,4104,528,784],[4160,640,1280,656,672,1281,1282,1288],[25,352,1026,516,6144,1154],[4100,2112,1152,768,769,770,776,1168,1184],[7,520,1040,4128,2176,1296],[18,2080,4352,648,1160,1544,1664],[76,33,258,144,4608,3072],[52,4097,514,1032,2304,642],[257,130,2052,4112,1056,576],[42,388,1025,80,2560],[2049,66,136,272,544,5120],[513,4098,264,2064,160,1088]],0x7a8961032547a9864532017a9864532017a986543210a7896103254a7986453201a7986453201a7986543210⟩))
private def part49 : BTree Row := (.node (.leaf ⟨[832,196,42,25,7],833,833,[[25,832,36,4224,3072],[42,196,272,2560,5120],[7,96,1152,6144,1408,1664],[257,12,80,1056,2176,4608],[514,2052,72,1040,160,4352],[513,1026,144,4128,2304],[66,4100,136,528,2080,1280],[65,2050,1032,4112,544,384],[1025,130,516,4104,2064,288],[129,4098,260,2056,1088],[2049,258,1028,48,4160,640],[4097,20,264,2112,1536],[33,18,520]],0x98a7645320198a7654321076a9842053143521a9807676a9845320176a985432109a8764532019a8765432107a69842053145321a980767a6984532017a6985432108a9674532018a9675432107a9684205314a9357861024a9358761208a9764532018a9765432107a9864205314a9537861024a9538761206a9874205315a9873641026a9872514035a9876341206a9875214304a987653021⟩) (.leaf ⟨[642,352,193,76,52,42,25,7],643,643,[[25,352,642,4100,3072],[4098,2056,1536,1537,1540,1552,1568,1600,1792],[33,4160,1280,2560,1282,1284,1288,1296,1408],[18,2176,768,5120,769,772,776],[2049,576,1152,4352,1156,1160,1168,1184],[52,513,136,1088,2304],[2050,1028,4104,272,160,784],[193,1026,2052,264,528,4128],[7,520,1040,384,6144],[4097,258,516,144,1056,2112],[66,260,1032,4112,2080,1544],[76,257,2064,544,4224],[42,1025,132,80,4608,1281]],0x7a9864023517a9864532017a9864532017a986543210⟩))
private def part50 : BTree Row := (.node (.leaf ⟨[648,386,97,25,7],649,649,[[97,386,1028,4104,1540],[7,648,1280,6144,1296,1312,1344],[25,66,2052,544,4352,1568],[10,4100,2064,1152,768,1184,1216],[513,18,260,72,4128,3072],[129,34,264,528,2112,5120],[132,1040,2080,320,4608],[1026,12,48,576,4224,2304],[257,1032,80,160,2560],[1025,514,68,40,4112,2176],[4098,20,2056,288,1088,1600],[4097,2050,516,272,1056,192],[2049,36,144,4160,1536]],0x5310a9847265384a9107624321a9857064385a9217604231a9708565834a9761024835a9762104270a9318654720a9863152851a97643059a8341276059a834217605a9834761205a98347621059a8431276059a843217605a9843761205a9843762105a9876341204876a9352014786a9203512876a951403a3105984726a3109584726a0429831765a4029876315a1039875642⟩) (.leaf ⟨[644,352,193,76,52,42,25,7],645,645,[[25,352,644,4098,3072],[2064,4224,1536,1537,1538,1544,1568,1600,1792],[52,66,2176,768,5120,769,776],[4112,160,1280,2560,1281,1284,1288],[7,80,1152,2304,4608,1160,1184],[42,193,2052,1040,4352,1552],[76,4097,1026,272,544],[2049,514,4104,384,1408],[258,520,144,1056,6144],[1025,130,4100,264,528,2112],[513,18,260,1032,2080,4160],[257,1028,2056,4128,576],[33,2050,136,1088]],0x9a7860132459a7860423159a8765123409a8765432107a9864023517a9864532017a9864532017a986543210a9786013245a9786042315⟩))
private def part51 : BTree Row := (.node (.leaf ⟨[336,168,98,25,7],337,645,[[7,168,336,4608,3072],[25,98,1152,4352,2560,1156],[33,132,4104,1040,2112,768],[4098,72,48,1280,1284,1408,1792],[129,18,516,2080,772,1540],[20,2056,288,4160,1536,1664],[10,2052,4128,1088,640,896],[2049,1026,260,576,4224],[65,2050,4100,528,1056,384],[1025,514,36,264,4112,2176],[513,258,68,1032,144,6144],[257,130,12,2064,544,5120],[4097,1028,520,192,2304]],0x652a041893765a24081937652a180497365a2814097365a9438720165a987432104a3710569284a3756109824a3912587064a3958127604a7301659284a7365019824a9321857064a9385217602a8413609574a7902683152a8915674302a8460139754a9720863152a9851764304a7968023512a8967154034a9786203512a987651403a4371056928a4375610982a4391258706a4395812760a4730165928a473650198200000000087a4932185706a4938521760a2841360957a4790268315a2891567430a2846013975a4972086315a2985176430a4796802351a2896715403a4978620351a298765140300000000086a9432165807a9436521870⟩) (.leaf ⟨[644,386,193,76,52,42,25,7],645,645,[[2050,260,160,4160,1536,1537,1544,1552],[514,4224,1280,1281,1288,1296,1312,1344],[25,1026,96,2304,4608],[42,193,1028,528,6144,1284],[2176,768,5120,769,776,784,800,832],[66,520,272,4128,3072],[7,4112,320,1152,2560,1160,1184],[644,2049,18,4104,288,1088],[257,4098,1032,144,544,2112],[52,386,1025,2056,576],[4097,2052,264,80,1056,1568],[76,513,1040,2080,4352,1168],[33,4100,136,2064,1538,1600,1792]],0x8a97654321089a765123408a9765432107a9864532017a986543210⟩))
private def part52 : BTree Row := (.node (.leaf ⟨[772,168,98,25,7],773,773,[[25,98,772,4224,3072],[7,168,4112,1088,1344,1600],[4097,258,520,80,2080,1152],[33,4098,2052,1040,192,1296,1552],[12,144,320,2560,5120],[129,1026,72,48,2304,4608],[10,68,528,1056,2176,4352],[1025,514,36,2064,4160,384],[1028,4104,272,2112,640],[2049,18,132,1032,288,576],[513,20,2056,4128,1280,1408],[257,2050,4100,1536,1664],[65,130,264,544,6144]],0x65a4209381765a49320871435a7698102435a98761206a5420938176a549320871453a7698102453a98761205a9310847265a9384107622651a8970434a9321857064a9385217608a9765432104a923170856476a35980124a9835762104a9270318652a9740861352a985176430476a98350214a9876352012a9786401532a987651403⟩) (.leaf ⟨[648,386,193,76,52,42,25,7],649,649,[[386,1536,6144,1537,1540,1552,1568,1600],[648,2050,1280,1281,1284,1296,1312,1344],[52,193,1026,2056,4352,1538],[4098,132,768,3072,769,784,800,832],[7,1032,4112,96,2560,1288],[25,260,1056,2112,4608,1184],[76,2049,272,544,5120],[4097,2052,1040,288,576],[42,257,4100,528,1088,2176],[33,514,4104,2064,320,1152],[1025,516,264,80,2080,4224],[513,66,1028,144,4128,2304],[18,160,4160,772,1792]],0x89a765123409a8765432108a97654321089a765123408a9765432107a9864532017a986543210⟩))
private def part53 : BTree Row := (.node (.leaf ⟨[672,392,98,25,7],673,673,[[7,392,80,4608,3072],[25,98,2052,768,5120],[672,65,18,1280,6144],[129,1028,520,2064,288,4160],[33,130,20,2112,4352,1536],[4100,40,528,1088,2304],[1026,12,4112,320,2560],[257,516,2056,1056,4224],[1025,2050,132,272,4128,576],[2049,4098,260,1032,144],[4097,514,36,72,1040,2176],[513,258,68,4104,2080,1152],[10,48,192]],0x53109472a86539410a87266543a71098243219570a8665a74398102439521a870621a89765430645310a792842317095a685934a8107626a5798431202a1865974034935a821760427031a69584720a6319852640a593187259143a87062951a8437606a9857124302a65184097359a8347610249a8357621026a5401893725439170a8647a6209831529a851764305a9876341204a9876352014a7698203512a987651403a0423196857a4029631875a1039584276a0245396817a2049653871⟩) (.leaf ⟨[656,386,193,76,52,42,25,7],657,657,[[656,1280,6144,1281,1284,1288,1312,1344],[4098,2304,1536,1537,1540,1544,1568,1600],[76,513,1026,2064,160,4352],[42,193,1040,2560,1296],[18,4224,768,3072,769,772,776,800,832],[25,66,260,1056,4608,1184],[52,2049,264,576,5120],[7,4104,272,544,1088,2176],[514,2052,1032,288,4160],[33,2050,4100,520,320,1152],[386,1025,516,2056,4112,96],[257,1028,136,4128,2112],[4097,132,80,2080,1538,1792]],0x98a765123409a8765432108a97654321089a765123408a9765432107a9864532017a986543210⟩))
private def part54 : BTree Row := (.node (.leaf ⟨[82,76,52,42,25,7],83,1090,[[129,514,4100,2064,288,1088],[52,65,4098,136,768,3072],[7,4104,1040,160,320,2560],[4097,2050,1028,520,96,384],[513,130,260,2056,4112,1056,1120],[25,258,516,2080,192,5120],[1152,4608,1153,1154,1156,1160,1168,1184,1216,1408],[76,2049,1026,272,544,4224],[1025,132,264,528,4128,2112],[42,257,144,576,6144,1600],[2176,1280,1281,1282,1284,1288,1296,1312,1344,1792],[82,33,2052,1032,640,4352],[4160,2304,1536,1537,1538,1540,1544,1552,1568,1664]],0x7a9856342107a9865432100000000008ca8790624315a8796042315a8796512340a8796521430a8796534120a8796543210a8796543210a8970624315a8976042315a8976512340a8976521430a8976534120a8976543210a8976543210a7985032416a7985634210a7986543210a9870624315a9876042315a9876512340a9876521430a98765341200000000008b0000000008aa9785032416a9785634210a9786543210a9875032416a98756342100000000008900000000088⟩) (.leaf ⟨[672,386,193,76,52,42,25,7],673,673,[[33,2176,1280,1284,1288,1296,1344,1792],[386,2080,4160,1536,1537,1540,1544,1552],[25,132,4128,1088,2304,1600],[76,528,1056,4224,1312],[4098,768,3072,769,772,776,784,832],[193,516,264,2064,5120],[7,2056,272,1152,4608],[42,2052,1040,576,4352],[52,513,1026,320,6144],[4097,2050,1028,520,80,288],[2049,514,260,4104,144,96,1538],[672,257,18,4100,1032,2112],[1025,66,136,4112,2560,1281]],0x9a8765432109a8765432109a8765432108a9765432108a9765123408a9765432107a9864532017a986543210⟩))
private def part55 : BTree Row := (.node (.leaf ⟨[146,76,52,42,25,7],147,1090,[[76,146,33,768,6144,1792],[257,1026,2056,4112,544,192],[4097,2052,1088,640,1090,1104,1120,1344],[4098,272,2080,1152,1153,1156,1160,1216,1664],[129,516,4104,1040,96,2304],[4160,1280,2560,1281,1282,1284,1288,1296,1312,1408],[52,1025,514,264,2112,4224],[25,2050,132,288,576,5120],[2176,4352,1536,1537,1538,1540,1544,1552,1568,1600],[42,2049,1028,80,384,4608],[65,258,4100,520,2064,1056,1184],[7,1032,528,160,320],[513,66,260,136,4128,3072]],0x8a9765432108a976543210a986753412000000000094a9876042315a9876512340a9867521430a98675341200000000009300000000092a8976543210a8967024135a8967521430a8967534120a8967534120a8976042315a8976512340a8976543210a8976543210a897654321000000000091a9867024135a9867521430a9867534120a9867534120a9876042315a9876512340000000000900000000008f0000000008ea98760423150000000008da9867435021⟩) (.leaf ⟨[584,388,322,193,52,42,25,7],585,585,[[52,2049,514,264,1088,4224],[4128,2112,1536,1537,1538,1540,1552,1664,1792],[257,2050,516,4112,1152,1160,1184],[7,136,528,96,2304,5120],[68,2064,1280,4608,1288,1312],[4098,12,272,1056,2176,1120,1568],[25,160,4160,2560],[4097,130,1028,2056,80,288,800],[322,1025,4104,640,656,672],[42,193,4100,768,3072,784],[513,1040,2080,1104,1168,1296],[388,18,1032,544,6144],[584,33,1026,2052,144,4352]],0x6a3547981026a5349781206a5439872106a7983541026a9785341206a987543210a6240897513a6420987531⟩))
private def part56 : BTree Row := (.node (.leaf ⟨[193,76,52,42,25,7],194,1091,[[52,193,4098,2056,768,1792],[42,1025,516,4112,320,2176],[7,136,1040,4128,2304,1104,1552],[76,130,288,4608,3072],[257,514,1032,144,2080,4160],[513,96,1152,6144,1154,1156,1160,1168,1408],[25,1026,4100,544,2112,384],[2064,4352,1536,1537,1538,1540,1544,1568,1600,1664],[4224,1280,2560,1281,1282,1284,1288,1296,1312,1344],[66,2052,520,272,160,5120],[33,2050,1028,264,80,640],[2049,258,132,4104,528,1088,1120],[4097,18,260,1056,576,1184]],0x8a9765432107a9864532017a9865432100000000009f0000000009e0000000009da9876512340a98765123400000000009c0000000009b0000000009aa8976543210a8976512340a8976512340a8976543210a8976543210a8976543210a8976512340a8976543210a7986453201a798654321000000000099a9876512340a9876512340000000000980000000009700000000096a987651234000000000095a9786453201a9786543210⟩) (.leaf ⟨[592,388,322,193,52,42,25,7],593,593,[[42,388,592,4097,3072],[7,144,1056,768,6144,776,1120],[2050,4100,544,1280,672,1288,1296],[52,322,2049,648,1160,1544,1664],[25,130,68,288,2560,5120],[4104,2176,1536,1537,1538,1540,1568,1792],[193,1032,272,2080,4608],[18,2052,520,1152,4352,1184],[257,2056,4128,1088,640],[514,12,1040,96,4224,2304],[33,4098,1028,136,2112],[1025,516,264,2064,4160],[513,1026,72,4112,160]],0x9a6873541026a3457890129a5348671206a5349781209a8765432106a5439872106a7983541026a9785341206a987543210a9687354102a6310978542a6420978531⟩))
private def part57 : BTree Row := (.node (.leaf ⟨[385,76,52,42,25,7],386,771,[[4160,2304,1536,1537,1538,1540,1544,1552,1568,1664],[130,1028,520,4112,2080,320],[2049,576,4224,1280,1282,1284,1288,1296,1312],[4097,18,1088,2176,768,772,776,800],[76,513,2050,272,1056,1184],[33,1152,4352,2560,1154,1156,1160,1168,1216],[7,136,2064,4128,832,1344,1600,1792],[52,65,258,4104,640,3072],[4098,260,1032,144,544,2112],[514,132,264,1040,96,6144],[42,385,516,80,5120],[1025,66,4100,2056,528,160,784],[25,1026,2052,288,192,4608]],0x7a9860423157a9864023517a9864532017a9865432107a9864532017a986543210a9786543210000000000a3000000000a2a9876512340a9876512340000000000a1000000000a0a7986042315a7986402351a7986453201a7986543210a7986453201a7986543210⟩) (.leaf ⟨[580,392,322,193,52,42,25,7],581,581,[[392,580,33,4112,3072],[2080,4352,1536,1537,1538,1544,1552,1664],[2049,514,12,80,160,5120],[130,4104,1280,1281,1284,1296,1312,1792],[7,1088,640,2304,656,1096,1120],[4097,2052,72,528,1152,784,1154,1184],[193,2050,4100,272,1056,1568],[18,1028,288,4160,2560,1156],[513,4098,260,2056,144,96,1168],[52,1032,2112,4224,768],[25,1026,544,6144,672,800],[42,257,1040,2176,4608,1104],[322,1025,132,520,2064,4128]],0x6a7982514036a9785214306a987543210a4062897513a4602987531⟩))
private def part58 : BTree Row := (.node (.leaf ⟨[388,76,52,42,25,7],389,389,[[272,96,1536,6144,1540,1544,1664],[76,4097,130,2080,768,1792],[25,2050,1028,576,704,832],[7,2056,160,1088,4352,1600],[513,18,4100,1152,2304,1160,1216],[52,257,66,1032,4224,2560],[1026,520,4160,2176,776],[1025,4098,2052,80,288,640,648],[33,514,136,4112,320,3072],[42,388,65,528,5120],[2049,516,144,4128,1280,1288,1344],[129,258,4104,1040,544,2112],[264,2064,1056,192,4608]],0x87a9601324587a9610325487a9645320187a965432108a7960132458a7961032548a7964532018a7965432108a9760132458a9761032548a9764532018a9765432107a9860132457a9861032547a9864532017a9865432106a9873541026a987534120a8796013245a8796103254a8796453201a8796543210a8976013245a8976103254a8976453201a8976543210a7986013245a7986103254a7986453201a7986543210a6987354102a6987534120⟩) (.leaf ⟨[584,392,322,193,52,42,25,7],585,585,[[1025,4104,528,160,2304],[18,260,1056,4608,1120,1184],[513,1026,4100,288,2112,1154],[33,130,516,1088,6144,772,1104],[25,1028,96,2560,1156,1284],[514,2052,144,4128,1280,1281],[193,4098,12,2080,784,1296,1552,1792],[52,322,4097,2056,1152,1664],[584,2050,132,272,5120],[7,1032,80,544,2176,4352],[392,2064,4160,1536,1537,1538,1540,1568],[257,4112,640,3072,644,672],[42,2049,68,1040,4224,768]],0x9a6872514039a8675214309a8765432106a7982514036a9785214306a987543210a4260593817a5302974861a4620953871a5032794816⟩))
private def part59 : BTree Row := (.node (.leaf ⟨[448,76,52,42,25,7],449,449,[[42,65,144,4608,3072],[25,1536,6144,1600,1664,1792],[76,129,272,2560,5120],[7,1056,2112,640,4352],[52,514,4160,1152,2304],[513,2064,96,4224,1280],[1025,66,4112,2176,768],[4097,1026,260,2056,80,544],[257,130,4100,520,1040,2080],[2049,4098,1028,264,528,160],[448,2050,516,1032,4128],[33,258,132,4104,576],[18,2052,136,288,1088]],0x87a9604231587a9640235187a9651234087a9654321087a9645320187a965432108a7960423158a7964023518a7965123408a7965432108a7964532018a7965432108a9760423158a9764023518a9765123408a9765432108a9764532018a9765432107a9860423157a9864023517a9864532017a9865432107a9864532017a986543210a8796042315a8796402351a8796512340a8796543210a8796453201a8796543210a8976042315a8976402351a8976512340a8976543210a8976453201a8976543210a7986042315a7986402351a7986453201a7986543210a7986453201a7986543210⟩) (.leaf ⟨[592,392,322,193,52,42,25,7],593,593,[[7,392,592,4128,3072],[1536,6144,1537,1538,1544,1568,1664,1792],[25,2050,4100,1056,768,1120,1184],[4104,160,2112,1280,672,1284,1296],[42,2049,4352,644,1156,1540],[193,12,288,2560,5120],[52,322,513,1032,2176],[257,4098,1028,520,144,2080],[33,18,516,4160,1152,772],[4097,1026,2052,272,96,640],[260,2064,544,1088,4224],[1025,514,132,72,4112,2304],[130,68,2056,1040,4608]],0x9a6872514039a6872514039a8675214309a8675214309a8765432109a8765432106a7982514036a9785214306a987543210a9687251403a9687251403a9867521430⟩))
private def part60 : BTree Row := (.node (.leaf ⟨[896,76,52,42,25,7],897,897,[[7,896,96,5120],[25,516,192,1280,6144],[42,144,576,4352,3072],[52,513,4160,1152,2304],[76,258,1056,4224,2560],[18,288,1088,2176,4608],[129,2050,4112,320,1536],[1025,4098,260,136,2064,544],[4097,1026,132,264,528,2080],[257,130,520,1040,4128,2112],[2049,514,4100,1032,80,160],[65,2052,4104,272],[33,66,1028,2056]],0x87a9654321087a9604231587a9640235187a9651234087a9654321087a9645320187a965432108a7965432108a7960423158a7964023518a7965123408a7965432108a7964532018a7965432108a9765432108a9760423158a9764023518a9765123408a9765432108a9764532018a9765432107a9860423157a9864023517a9864532017a9865432107a9864532017a986543210⟩) (.leaf ⟨[580,400,322,193,52,42,25,7],581,581,[[42,400,580,4097,3072],[52,193,2050,768,5120,776],[2049,4100,96,1536,1538,1544,1552,1664,1792],[7,1032,4128,2560,1096,1160,1288],[25,1152,2304,4608,1154,1156,1184],[4098,2112,640,1280,648,1281,1284,1312],[257,2052,520,1088,4224,1104,1120],[322,4104,2064,544,672,1568],[33,1028,136,528,4352],[514,12,1040,288,4160,2176],[513,1026,260,2056,4112,160],[1025,130,264,80,2080,1537],[18,132,72,1056,6144]],0x698a735410269a875341206a987543210a8796354102a1063978542a4602978531⟩))
private def part61 : BTree Row := (.node (.leaf ⟨[322,193,52,42,25,7],323,801,[[33,18,12,4160,640,3072,896],[52,193,2056,768,5120],[514,2112,1280,1281,1284,1288,1296,1312,1408],[2049,80,1152,4352,1154,1156,1160,1184,1664],[132,1536,6144,1537,1538,1544,1552,1568,1600,1792],[42,257,1088,2176,4608,1092,1104],[322,1025,4100,520,2064,160],[25,1026,2052,288,576,4224],[7,1032,4112,544,384,1096],[4097,2050,516,136,272,96,1540],[513,4098,68,264,1040,2080,1168],[130,1028,72,528,4128,2304],[260,4104,144,1056,2560,1120]],0x6a8973541026a9875341206a987543210a9786453201a9786453201a9786453201a9786453201a9786453201000000000ae000000000ad000000000ac000000000ab000000000aaa9786453201000000000a9000000000a8000000000a7a6897354102a6987534120a6987543210a9786453201000000000a6000000000a5000000000a4⟩) (.leaf ⟨[584,400,322,193,52,42,25,7],585,585,[[7,400,584,4128,3072],[52,193,2050,768,5120],[25,2112,1152,4352,1154,1156,1184,1664],[42,1040,4224,2304,1104,1552],[2056,4160,1536,1537,1538,1540,1568,1792],[130,68,4112,1280,2560,1281,1288,1312],[18,516,1056,6144,644,772,1120],[322,4097,12,2064,544,672],[2049,132,1032,80,288,4608],[257,4100,2080,1088,640],[1025,4098,2052,264,528,160],[513,1026,260,136,96],[33,514,1028,4104,2176,1284]],0x9a8675123409a876543210698a725140369a875214306a987543210a8796251403a8796251403a8976521430⟩))
private def part62 : BTree Row := (.node (.leaf ⟨[352,193,52,42,25,7],353,353,[[42,2049,4100,80,896,1408,1664,1792],[2176,4352,1536,1537,1538,1540,1544,1552,1568,1600],[352,1025,130,2064,4608],[52,513,2050,1088,4224,769],[7,4104,1056,576,2304,1184],[66,12,1040,544,384,6144],[257,18,516,2056,4160,1152],[25,1026,260,2112,640,672],[193,1028,264,4128,2560],[132,520,272,5120],[4097,258,2052,1032,528,160],[514,68,136,4112,2080,1280,1281],[33,4098,72,144,768,3072]],0x8a6970132458a6970314258a6970241358a6970423158a9675123408a9675214308a9675341208a9675432107a9864023517a9864205317a9864350217a9864532016a9873541026a9875341206a987543210a8697013245a8697031425a8697024135a8697042315a8967512340a8967521430a8967534120a8967543210a7986402351a7986420531a7986435021a7986453201a6987354102a6987534120a6987543210a9768402351a9768420531a9768435021a9768453201⟩) (.leaf ⟨[592,400,322,193,52,42,25,7],593,593,[[42,592,132,4352,3072],[7,400,520,1056,6144,1120],[322,4112,2080,1536,1537,1540,1544,1664],[257,1026,12,4128,1154,1538],[25,2052,544,5120,672,800],[130,4160,1280,2560,1281,1284,1288,1312],[4097,2050,1152,768,772,776,1184],[193,1028,2056,288,4608],[2049,18,260,1032,96,640],[513,4100,264,2064,160,1088],[33,4098,516,136,1040,2112],[68,4104,2176,1568,1792],[52,1025,514,72,4224,2304]],0x9a8675123409a8675123409a8765432109a8765432106a8973541026a9875341206a987543210a5302947861a4620935871a8967534120a4132958706⟩))
private def part63 : BTree Row := (.node (.leaf ⟨[769,193,52,42,25,7],770,770,[[42,769,132,2112,5120],[52,193,520,4352,3072],[7,4112,2304,1536,1600,1664],[25,4098,2080,1280,1344,1408],[264,1040,544,4160,2176],[2050,1028,272,576,4224],[18,2052,1032,96,384,4608],[12,1056,320,640,6144],[1026,260,136,80,4128,2560],[4097,514,68,2056,288,1152],[2049,258,516,4104,144,1088],[1025,66,4100,528,160],[33,130,72,2064]],0x867a9543210867a9512340867a9521430867a9534120867a9543210876a9543210876a9512340876a9521430876a9534120876a95432108a9675432108a9675123408a9675214308a9675341208a9675432108a9765432108a9765123408a9765214308a9765341208a9765432106a9873541026a9875341206a987543210⟩) (.leaf ⟨[608,400,322,193,52,42,25,7],609,609,[[7,400,608,4104,3072],[25,322,4100,1152,1184,1664],[42,193,2052,768,5120],[18,4160,1280,2560,1281,1284,1288,1312],[52,136,1088,2304,4608],[160,1536,6144,1537,1538,1540,1544,1552,1792],[33,130,516,2056,1040,4352],[4097,1026,260,72,2080,640],[257,1028,520,80,4128,2176],[513,2050,132,1032,4112,288],[1025,514,68,264,2064],[2049,4098,12,528,1056],[2112,4224]],0x9a8675123409a8675123409a8675123409a8765432109a8765432109a8765432106a8973541026a9875341206a987543210a8796152304a8796152304a8796152304a9867512340a9867512340a9867512340⟩))
private def part64 : BTree Row := (.node (.leaf ⟨[770,193,52,42,25,7],771,771,[[52,193,770,2056,5120],[25,66,2080,4352,1536,1664],[42,4112,1280,2560,1344,1408],[7,264,4160,640,3072],[33,12,1040,576,4224,2304],[18,1028,2112,384,4608],[4100,1032,544,320,2176],[513,260,136,80,1056,6144],[4098,2052,520,272,96,1152],[2049,132,4104,528,288,1088],[1025,2050,68,144,4128],[257,1026,516,72,2064,160],[4097,130,1600]],0x867a9152304867a9453201867a9251403867a9354102768a9543210876a9152304876a9453201876a9251403876a9354102786a95432108a9675432108a9675123408a9675214308a9675341207a9684532018a9765432108a9765123408a9765214308a9765341207a986453201687a93541026a9875341206a987543210⟩) (.leaf ⟨[896,580,322,193,52,42,25,7],897,897,[[25,896,4128,3072],[42,193,272,2560,5120],[52,1026,264,6144,1154,1538],[1025,136,4112,2112,1281,1537],[2056,544,4160,1152,1156,1168],[33,18,132,1088,2304,4608,1096],[260,72,2064,1056,1184,1568],[580,4098,2176,1280,1288,1296,1312],[322,4097,2052,160,1536,1544,1552],[513,2050,12,144,96,4352,1120],[7,520,1040,288,4224,1104],[257,514,4100,1032,80,2080,1160],[2049,130,1028,4104,528,1284]],0x698a735410269a875341206a987543210⟩))
private def part65 : BTree Row := (.node (.leaf ⟨[800,193,52,42,25,7],801,801,[[193,800,12,2064,5120],[7,2056,96,4352,1536,1664],[25,4100,1280,2560,1344,1408],[42,272,4160,640,3072],[52,1026,576,4224,2304],[33,1040,2112,384,4608],[514,1028,4104,320,2176],[513,130,260,1032,80,6144],[258,516,72,4112,2080,1152],[257,2050,136,528,4128,1088],[1025,4098,68,264,144],[2049,66,132,520,1056],[4097,18,2052,160,1600]],0x768a9103254768a9130524768a9125034768a9152304768a9543210786a9103254786a9130524786a9125034786a9152304786a95432107a9680423157a9684023517a9684205317a9684350217a9684532017a9860423157a9864023517a9864205317a9864350217a9864532016a9873541026a9875341206a987543210⟩) (.leaf ⟨[193,164,146,112,76,42,25,7],194,323,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[1280,2560,1281,1282,1284,1288,1296,1312,1344,1408],[768,5120,769,770,772,776,784,800,832,896],[76,146,1056,2304,4608,1057],[25,1026,4100,288,576,2176],[7,112,520,4352,3072,648],[4097,528,2080,1088,384,392,532,1090],[513,258,1028,2056,4224,545,1044],[193,2050,260,1032,4112,544],[42,257,2052,1040,4160,640],[33,4098,516,136,272,2112,1160],[2049,66,20,264,4128,1152,578],[164,1025,514,4104,2064,320]],0xa9834567120a987546310200000000198⟩))
private def part66 : BTree Row := (.node (.leaf ⟨[832,193,52,42,25,7],833,833,[[42,832,2176,5120],[52,193,514,4352,3072],[7,72,1152,6144,1408,1664],[25,68,4224,1280,2560],[66,12,1040,160,2304,4608],[257,1026,4100,136,2064,544],[33,2050,4104,272,1088,640],[4098,516,2056,80,1056,384],[130,260,2080,4160,1536],[513,1028,264,144,4128,2112],[2049,132,1032,528,288],[1025,258,2052,520,4112,96],[4097,18]],0x98a7654321098a7651234098a7652143098a7653412098a7654321098a765432109a8765432109a8765123409a8765214309a8765341209a8765432109a8765432108a9675432108a9675123408a9675214308a9675341208a9675432108a9765432108a9765123408a9765214308a9765341208a9765432106a9873541026a9875341206a987543210⟩) (.leaf ⟨[276,164,146,112,76,42,25,7],277,770,[[4097,66,2052,1040,768,776,800,896],[1536,1537,1538,1540,1544,1552,1568,1600,1664,1792],[42,257,4160,640,3072],[4100,1280,2560,1281,1282,1288,1312,1344,1408],[7,4112,544,1152,2304,1160,1216],[276,520,2080,1088,4224,1089,1090],[76,33,514,2064,384,5120],[146,513,1028,264,4128,2112],[2049,1026,4104,528,288,192],[25,4098,1056,576,2176,832],[164,65,258,1032,6144,770],[112,129,516,2056,4352,1153],[1025,2050,136,320,4608,1057]],0x19ca9860341257a9807145236a9807145236a98603412570000000019b0000000019aa9524037168a9718054236a9548736102a9673150428a958263017400000000199⟩))
private def part67 : BTree Row := (.node (.leaf ⟨[146,112,76,42,25,7],147,1058,[[76,146,513,2080,4352,1537],[65,4098,20,1032,160,768],[129,258,4104,528,1056,2112,1060],[4100,2064,288,1088,640,1089,1090],[42,2049,1028,4160,384,1540],[2050,272,1152,4608,1153,1156,1160,1184,1216],[1280,2560,1281,1282,1284,1288,1296,1312,1344,1408],[112,257,1026,516,136,6144],[33,66,260,520,4224,3072],[7,264,1040,4128,576,2176],[1025,132,2056,4112,544,320],[25,514,36,192,2304,5120],[4097,2052,1536,1538,1544,1552,1568,1600,1664,1792]],0x8a9765432108a976543210000000000baa9872013645a9872013645a9872013645000000000b9000000000b8000000000b7000000000b6a8972013645a8972013645a8976543210a8976543210a8976543210a8972013645a7984653021a8976543210a8976543210a8976543210a9872013645a9872013645000000000b5000000000b4000000000b3a9872013645a9784653021000000000b2000000000b1000000000b0a9874653021000000000afa9856320741⟩) (.leaf ⟨[289,164,146,112,76,42,25,7],290,579,[[192,1536,6144,1537,1538,1540,1544,1552,1568,1792],[25,514,1028,2080,320,4224],[2049,4104,544,1280,1282,1284,1296,1344,1408],[513,258,136,4160,3072],[4097,1056,768,770,772,776,784,832,896],[7,264,2064,4128,704,1216,1600,1664],[516,2056,4112,1088,384,1089,1090],[112,2050,260,1152,4608,1153,1160],[146,65,4100,1032,2560,1288],[164,1025,4098,520,272,2112],[76,289,1026,528,2176],[66,20,640,2304,5120,641,648],[42,129,2052,1040,576,4352]],0x8a976543210000000001a00000000019fa89765432100000000019ea98675214300000000019d⟩))
private def part68 : BTree Row := (.node (.leaf ⟨[385,112,76,42,25,7],386,773,[[112,2049,514,260,136,5120],[4097,2112,640,1280,1282,1284,1288,1296,1312],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[7,4104,1056,2176,768,784,832],[528,1152,4352,1154,1156,1160,1184,1216],[76,4098,1040,288,2560,1168],[513,18,36,2056,320,4224,1344],[42,516,272,192,3072],[65,2050,4100,1032,144,544,800],[25,258,2052,160,1088,4608],[33,1026,132,264,2064,4160,776],[385,66,1028,520,4112,2080],[1025,130,20,4128,576,2304]],0x7a9845630127a9846530217a9854631027a9864532017a9856431207a986543210a9785643120a9786543210a9875643120000000000be000000000bd000000000bca9875643120000000000bba7984563012a7984653021a7985463102a7986453201a7985643120a7986543210⟩) (.leaf ⟨[321,164,146,112,76,42,25,7],322,322,[[4097,2112,1536,1538,1540,1544,1552,1568,1664,1792],[25,2050,4128,1088,384,1600],[76,146,513,2080,4352,1537],[640,1280,6144,641,704,1282,1284,1288,1296,1312],[2049,768,5120,770,772,776,784,800,896],[4098,516,2064,1152,1153,1216,1408],[164,66,1032,272,4608],[42,321,1028,528,2176],[7,520,4112,288,192,3072],[129,514,2052,264,1056,4160],[112,1025,258,4100,136,2560],[33,1026,20,4104,576,2304],[260,2056,1040,544,4224]],0x8a9071452368a9701234568a9765432108a976543210a8907145236a8970123456a8976543210a8976543210a9807145236⟩))
private def part69 : BTree Row := (.node (.leaf ⟨[392,112,76,42,25,7],393,393,[[7,112,392,4608,3072],[42,65,20,1536,6144,1664,1792],[25,130,288,2560,5120],[76,514,2080,1152,4352],[18,36,1032,4224,2304,1544],[4097,1028,528,320,2176],[513,2050,4100,272,160,1088],[129,4098,2052,544,1280],[1025,66,260,2064,4128,640],[257,1026,4104,144,576],[2049,132,1040,4160,768],[258,516,2056,4112,1056,192],[33,520,2112]],0x87a9021346587a9201364587a9210365487a9465302187a9645320187a965432108a7902134658a7920136458a7921036548a7946530218a7964532018a7965432108a9702134658a9720136458a9721036548a9746530218a9764532018a9765432107a9845630127a9846530217a9854631027a9864532017a9856431207a986543210a8790213465a8792013645a8792103654a8794653021a8796453201a8796543210a8970213465a8972013645a8972103654a8974653021a8976453201a8976543210a7984563012a7984653021a7985463102a7986453201a7985643120a7986543210⟩) (.leaf ⟨[769,164,146,112,76,42,25,7],770,770,[[76,146,769,4128,3072],[7,112,384,2560,5120],[4097,2304,1536,1538,1540,1544,1552,1568,1600,1664],[164,1025,2050,320,4608],[1280,6144,1282,1284,1288,1296,1312,1344,1408],[42,2064,1088,640,4352],[25,4098,2052,288,576,1152],[33,260,1032,528,2112,4224],[514,20,264,1056,4160,2176],[1026,4100,520,272,2080,192],[129,258,2056,1040,544],[2049,66,1028,136,4112],[65,516,4104]],0x8a9603412578a9071452368a9675214308a9701234568a9765432108a9765432108a976543210⟩))
private def part70 : BTree Row := (.node (.leaf ⟨[896,112,76,42,25,7],897,897,[[7,112,896,2056,5120],[25,514,132,1280,6144],[42,129,20,576,4352,3072],[76,33,18,1152,2304,4608],[65,1028,520,288,4224],[66,4100,272,2176,1536],[513,4098,136,2064,1056,320],[258,2052,1040,544,4160],[257,1026,516,144,4128,2112],[4097,2050,260,528,160,1088],[1025,130,264,4112,2080],[2049,36,1032,192],[4104,2560]],0x87a9021346587a9201364587a9210365487a9654321087a9465302187a9645320187a965432108a7902134658a7920136458a7921036548a7965432108a7946530218a7964532018a7965432108a9702134658a9720136458a9721036548a9765432108a9746530218a9764532018a9765432107a9845630127a9846530217a9854631027a9864532017a9856431207a986543210⟩) (.leaf ⟨[770,164,146,112,76,42,25,7],771,771,[[25,164,770,4160,3072],[76,146,257,2560,5120],[65,2176,1280,4608,1284,1288,1296,1312],[112,4224,2304,1536,1540,1544],[7,2056,192,4352,1552,1568],[42,20,1088,640,6144],[513,4112,2080,320,1152],[1025,4104,2064,576,384],[129,1026,2052,264,528,4128],[4097,516,1032,288,2112],[2049,66,4100,520,272,1056],[2050,260,136,1040,544],[33,4098,1028]],0x98a0632541798a6034125798a765432109a8063254179a8603412579a8765432108a9063254178a9063254178a9071452368a9603412578a9765432108a9765432108a976543210⟩))
private def part71 : BTree Row := (.node (.leaf ⟨[224,146,76,42,25,7],225,1045,[[129,66,20,1032,2080,768],[146,65,36,520,4352,3072],[25,1026,132,4128,320,2560],[513,2050,1028,136,272,4160,1060],[7,224,264,528,6144,1552],[2052,4104,288,1088,640,1089,1090,1104],[257,48,2112,1152,4608,1156,1160],[42,2049,4100,1040,576,384],[33,514,260,80,2176,5120],[76,1025,4098,2064,544,1153,1281],[4097,1280,1282,1284,1288,1296,1312,1344,1408,1792],[4112,2304,1536,1537,1538,1540,1544,1568,1600,1664],[258,516,2056,1056,4224,1057,1072]],0x8a976543210a9867521430000000000c9000000000c8a9867521430a9867521430000000000c7000000000c6000000000c5a8967521430a8967521430a8967521430a8976543210a8976543210a8976543210a8967521430a8976543210a8976543210a8976543210a9867521430a9867521430a9867521430000000000c4000000000c3000000000c2a9867521430000000000c1000000000c0000000000bf⟩) (.leaf ⟨[772,164,146,112,76,42,25,7],773,773,[[146,772,33,4160,3072],[25,164,320,2560,5120],[7,112,2176,1280,4608],[42,129,1040,6144,1296,1552],[76,513,2064,1152,4352],[4112,1088,640,2304],[257,20,2112,4224,1536],[1025,4098,136,2080,576],[2049,514,4100,1032,288,192],[4097,2050,264,528,1056],[65,1026,2052,520,272,4128],[258,1028,2056,544],[66,4104,384]],0x98a0714523698a6034125798a0714523698a6034125798a7654321098a765432109a8071452369a8603412579a8071452369a8603412579a8765432109a8765432108a9603412578a9071452368a9071452368a9603412578a9765432108a9765432108a976543210⟩))
private def part72 : BTree Row := (.node (.leaf ⟨[276,146,76,42,25,7],277,1090,[[76,146,2049,4128,768,1792],[42,257,132,2064,576,5120],[4097,2052,288,1088,1090,1104,1216,1600],[516,48,2176,1280,1281,1282,1288,1344],[528,4160,1152,1153,1156,1160,1184,1408],[25,2050,4100,1056,640,1120,1312],[320,1536,6144,1537,1538,1540,1544,1552,1568,1664],[65,258,1028,2056,160,4608],[7,1032,80,544,4224,2304],[276,513,4098,136,96,3072],[129,1026,36,520,2112,4352],[1025,514,264,4112,2080,192],[33,66,4104,1040,384,2560]],0x9a7856431209a8675214309a8765432109a876543210a9658734210a9685721340a9658734210a9576812340a9567834120a9576812340000000000cda9867521430a9758612430a9658734210a9758612430000000000cca9685721340a9785643120a9785643120a9867521430000000000cb000000000caa9576812340a9758612430a9658734210a9548736102a9785643120a9685721340a9584710362a9687251403⟩) (.leaf ⟨[392,276,146,112,76,42,25,7],393,673,[[129,4098,2052,1040,288,576],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[258,520,1056,2112,1057,1060,1184],[112,392,4097,514,3072],[76,2176,1280,4608,1281,1282,1312],[1025,4100,2056,768,770,800,1089,1153],[42,513,2064,4160,1152,769,1156],[276,33,2050,640,5120,704],[25,132,4128,1088,2560,1090,1344],[2049,1026,36,320,4224,832],[146,65,1028,4104,544,2304],[7,528,2080,192,4352,1216],[257,66,516,1032,4112,160]],0x1a3a9658734210a9658734210a9785643120a9785643120000000001a2000000001a1⟩))
private def part73 : BTree Row := (.node (.leaf ⟨[289,146,76,42,25,7],290,833,[[76,4097,1026,48,640,2304],[129,258,36,2056,4112,576,1600],[513,4128,2176,1280,1282,1284,1288,1296,1344],[4098,2064,1152,1153,1156,1160,1184,1216,1408,1664],[25,514,4100,96,384,3072],[2112,4224,1536,1537,1538,1540,1544,1552,1568,1792],[2052,520,1088,4352,1089,1090,1104,1120],[2049,260,528,1056,192],[7,4104,1040,160,320,2560],[289,2050,132,1032,80,4608],[146,65,516,264,2080,5120],[66,1028,136,272,544,6144],[42,1025,20,4160,768,896]],0x8a7694205318a7964532018a976543210a9786453201a9678240513a9678240513a9687251403a9687251403000000000d1a9768420531a9768420531a9867521430a9867521430a9786453201000000000d0a9786453201000000000cfa8769420531a8796453201a8976543210000000000cea9628503714a9768420531a9786453201a9682571034⟩) (.leaf ⟨[416,276,146,112,76,42,25,7],417,579,[[4224,1536,1537,1538,1540,1544,1552,1568,1600,1792],[76,146,513,2080,5120,769],[416,2049,514,1032,4160],[276,4097,1026,2056,544,192],[7,520,1056,2112,4352,648],[1025,258,516,4104,2064,1057,1089,1153],[112,132,1280,2560,1281,1282,1288],[257,2050,4128,1152,1156,1160,1216,1664],[65,1028,4112,2176,768,770,776,1060],[66,264,1040,640,6144,641,644],[42,129,2052,320,4608,1344],[33,4100,136,528,1088,2304,1090],[25,4098,36,576,3072,704,832]],0x1a7000000001a6000000001a5000000001a4⟩))
private def part74 : BTree Row := (.node (.leaf ⟨[292,146,76,42,25,7],293,897,[[33,258,136,80,2560,5120],[25,1026,132,2080,320,4608],[146,2052,4104,1088,1089,1120,1344,1600],[42,4097,516,272,192,3072],[292,1025,66,520,2064,1153],[65,1028,2056,528,4128,384],[96,640,1280,6144,1281,1282,1288,1296],[2049,514,4112,1152,1156,1160,1184,1216,1408],[257,20,1032,544,4160,2176],[76,129,4098,48,768,1792],[7,1056,576,4224,2304,1072],[513,2050,4100,264,1040,160,1104],[2112,4352,1536,1537,1538,1540,1544,1552,1568,1664]],0x8a7954631027a8964532018a976543210000000000e0000000000df000000000de000000000dd000000000dc000000000db000000000da000000000d9000000000d8000000000d7a7948602531000000000d6000000000d5a8795463102000000000d4000000000d3a7896453201a8976543210000000000d2a9748501632a9748602531a9785463102a9584170326a9685271304⟩) (.leaf ⟨[545,276,146,112,76,42,25,7],546,546,[[76,146,545,4352,3072],[129,2080,1536,1538,1540,1544,1552,1600,1792],[2049,4100,1056,768,770,776,832,896],[2052,520,4224,1280,1281,1282,1312,1344],[66,1152,6144,1153,1156,1160,1184,1408,1664],[25,1026,132,288,4160,2560],[36,4104,528,1088,2304,1089,1090,1216],[276,1025,4098,2056,160,576],[112,257,2050,640,5120,644,648],[7,264,4112,192,704,1288],[4097,514,1028,136,2064,320,1060],[42,1040,2112,384,4608],[65,258,516,1032,4128,2176]],0xa7982103654⟩))
private def part75 : BTree Row := (.node (.leaf ⟨[322,146,76,42,25,7],323,770,[[516,4160,2176,1280,1281,1288,1296,1312],[129,36,2056,528,1088,4352],[2080,1536,1537,1538,1540,1544,1552,1600,1664,1792],[2049,4098,1032,48,576,384],[42,1025,260,2064,192,4608],[2050,4112,544,1152,1156,1160,1216,1408],[25,1026,4100,96,640,2304],[7,520,80,288,4224,3072],[4097,1028,2112,768,776,784,800,896],[322,33,20,136,2560,5120],[513,132,264,1040,4128,1104],[65,514,2052,4104,272,160,1184],[76,146,257,1056,6144,1568]],0x7a4906821357a9486025318a6925710347a8946530218a9675214307a8954631027a9864532017a985643120a7490682135a9784563012000000000e7000000000e6000000000e5000000000e4a7948602531a8692571034000000000e3a7894653021a8967521430a7895463102a7986453201a7985643120000000000e2000000000e1a9042876315a9407826513⟩) (.leaf ⟨[548,276,146,112,76,42,25,7],549,549,[[129,66,4112,288,3072,641],[2052,160,1536,1537,1538,1544,1552,1600,1792],[258,2064,1152,4608,1153,1156,1160,1184,1216],[548,65,2056,384,5120],[4100,528,2112,1280,1281,1282,1288,1312,1408],[25,514,4128,1088,2176,1344],[76,1025,4098,2080,768,896],[42,2049,640,4352,704,1664],[276,33,1026,4104,192,2560],[112,257,2050,1028,520,4224],[7,136,1056,320,6144,648],[146,4097,1032,576,2304],[513,132,264,1040,4160]],0x79a810235469a7856431209a876543210a4592016378a7890123456a7890123456a8790213465a5983260417a7891203564⟩))
private def part76 : BTree Row := (.node (.leaf ⟨[336,146,76,42,25,7],337,773,[[7,136,2064,288,1088,800],[513,2050,4104,48,1152,1156,1216,1408],[25,4098,516,96,384,3072],[20,264,160,4160,2560,1184],[76,146,257,544,5120],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[4112,2112,640,1280,1281,1282,1284,1288,1312],[336,129,1026,2052,520,4128],[2049,4100,1056,768,776,896,1120],[4097,514,260,1032,2080,192],[1025,258,36,2056,576,4224],[33,66,132,1040,2304,4608],[42,65,1028,528,2176,4352]],0x8a9675214307a9486025318a9765432107a9846530218a9675214308a9765432108a9765432106a985721340000000000f0000000000ef000000000ee000000000ed000000000eca8967521430000000000eba7948602531000000000eaa8976543210a7984653021a8967521430a8976543210a8976543210a6985721340000000000e9a9024831765000000000e8a9407815623⟩) (.leaf ⟨[641,276,146,112,76,42,25,7],642,642,[[42,276,641,2112,5120],[4100,1280,2560,1281,1282,1288,1312,1344,1408],[4104,2304,1536,1538,1540,1552,1568,1600],[65,36,2176,768,770,776,1792],[2049,514,1152,4352,1156,1160,1184,1216],[146,33,1028,2056,320,4608],[76,1025,2064,544,4224,800],[112,1026,516,264,6144],[7,136,4112,1056,576,832],[4097,2050,520,1040,288,192],[257,4098,2052,528,160,1088],[25,66,4128,384,3072],[258,132,1032,2080,4160,1544]],0x9a7856431209a7856431209a8765432109a876543210⟩))
private def part77 : BTree Row := (.node (.leaf ⟨[352,146,76,42,25,7],353,353,[[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[42,65,20,384,4608,3072],[146,33,2052,1032,576,4352],[513,4098,132,2056,80,1056,769],[2049,4128,1088,768,770,772,776,784,1216],[640,1280,6144,672,704,1281,1282,1284,1288,1296],[25,66,260,544,2176,5120],[7,352,136,1040,2560],[258,516,4104,2064,1152,1184],[129,1026,36,264,528,4160],[257,1028,520,4112,160,2112],[76,4097,2050,48,896,1408,1664,1792],[1025,514,4100,272,2080,192]],0x8a9675214308a9675214307a9486025318a9765432106a8925710347a9846530218a9675214308a9765432107a9864532018a976543210a8967521430a8967521430a7948602531a8976543210a6892571034a7984653021a8967521430a8976543210a7986453201a8976543210a9867521430a9867521430a9748602531⟩) (.leaf ⟨[644,276,146,112,76,42,25,7],645,645,[[42,644,65,4352,3072],[36,4224,1536,1537,1538,1544,1552,1600,1792],[4097,1280,2560,1282,1288,1312,1344,1408],[146,2049,768,5120,776,800,832],[276,33,2050,192,4608,1216],[112,257,514,1028,4104,2176],[25,66,1056,384,6144,1568],[76,4098,528,1152,2304,1184],[129,2056,4112,288,1088],[7,520,1040,2080,320],[513,1026,4100,264,160,2112],[1032,2064,4128,576,1160],[1025,258,2052,136,544,4160]],0x9a7856431209a8765432109a7856431209a7856431209a8765432109a876543210a5419807326a9785643120⟩))
private def part78 : BTree Row := (.node (.leaf ⟨[448,146,76,42,25,7],449,449,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[25,4098,516,288,2112,1312],[2049,132,264,80,544,5120],[7,4104,272,160,1088,2560],[65,258,1028,520,48,2176],[146,33,4100,1032,576,2304],[2064,4128,640,1280,1281,1282,1284,1288],[129,4160,768,3072,770,772,776,784,800],[76,514,1040,2080,4224,1296],[513,1026,20,2056,96,4352],[4097,66,260,136,528,1056],[42,448,1025,2052,4608],[257,2050,36,4112,1152,769]],0x8a9675214308a9675214308a9675214307a9486025318a9765432108a9765432108a9765432107a9846530218a9675214308a9765432108a9765432108a976543210a8967521430a8967521430a8967521430a7948602531a8976543210a8976543210a8976543210a7984653021a8967521430a8976543210a8976543210a8976543210⟩) (.leaf ⟨[648,276,146,112,76,42,25,7],649,649,[[7,112,648,4352,3072],[25,544,1088,6144,800,1216],[42,2176,768,5120,832],[276,2112,4224,1536,1537,1538,1568],[76,4097,1152,2560,1184,1408],[146,2049,1280,1288,1312,1344,1792],[33,4098,2304,1540,1552,1600],[1025,66,132,264,2080,4608],[257,1028,4112,160,576],[513,1026,4100,2064,288,192],[129,514,2052,4104,1056,320],[65,258,516,2056,1040,4128],[2050,36,1032,528,4160,384]],0x9a7856431209a7856431209a8765432109a8765432109a7856431209a7856431209a8765432109a876543210a9785643120a9785643120⟩))
private def part79 : BTree Row := (.node (.leaf ⟨[769,146,76,42,25,7],770,770,[[76,146,769,4128,3072],[25,66,36,640,2304,5120],[33,2052,80,1152,1408,1664],[2176,4352,1536,1538,1540,1544,1552,1568,1600],[4224,1280,2560,1282,1284,1288,1296,1312,1344],[7,136,2064,1056,320,4608],[42,1025,132,576,6144],[4098,20,2056,544,1088,384],[2050,1028,264,528,160,4160],[4097,260,520,1040,2080,192],[2049,1026,516,4104,272,96],[65,514,1032,4112,288],[129,258,4100,48,2112]],0x8a9765432108a9675214308a9675214308a9675214307a9486025318a9765432108a9765432108a9765432107a9846530218a9675214308a9765432108a9765432108a976543210⟩) (.leaf ⟨[672,276,146,112,76,42,25,7],673,673,[[276,672,4160,3072],[7,4104,1280,2560,1312,1344,1408],[25,4100,1088,2304,1216,1600],[146,2049,768,5120,832],[112,1536,6144,1537,1538,1540,1544,1792],[76,1025,258,2176,4608],[42,129,1040,2112,4352,1552],[257,2050,1056,576,4224],[513,1028,136,4112,2080,320],[65,514,2052,1032,4128,384],[4097,66,132,520,2064,288],[33,4098,516,264,1152],[1026,36,2056,528,192]],0x9a7856431209a7856431209a7856431209a8765432109a8765432109a8765432107a9810235469a7856431209a8765432109a876543210a9785643120a9785643120a9785643120⟩))
private def part80 : BTree Row := (.node (.leaf ⟨[770,146,76,42,25,7],771,771,[[76,770,2064,160,5120],[25,2052,96,640,4352],[4097,2304,1536,1540,1544,1552,1568,1600,1664],[4098,1280,2560,1284,1288,1296,1312,1344,1408],[146,1025,36,2056,320,4608],[7,1056,576,384,6144],[42,2049,260,528,4160,1152],[2050,132,4104,272,544,1088],[513,1028,4112,2080,192],[257,516,136,1040,4128,2112],[33,1026,264,80,4224],[65,4100,1032,48,2176],[129,66,20,520,288,3072]],0x98a765432109a8765432108a9765432108a9675214308a9675214308a9675214307a9486025318a9765432108a9765432108a9765432107a9846530218a9675214308a9765432107a9864532018a976543210⟩) (.leaf ⟨[704,276,146,112,76,42,25,7],705,705,[[7,704,1280,6144,1312],[42,4160,1152,2560,1408],[76,146,4097,768,3072,800],[276,65,544,2176,5120],[2112,4224,1536,1537,1538,1540,1544,1552,1568,1792],[25,160,1088,2304,4608],[112,1025,514,2052,136,4352],[513,2050,4100,264,1056],[257,1026,132,520,2064,4128],[129,258,516,1032,4112,2080],[2049,66,1028,4104,528,288],[33,4098,2056,1040,384],[36,320]],0x9a7856431209a7856431209a7856431209a7856431209a8765432109a8765432109a8765432109a8765432107a9810235469a7856431209a8765432109a876543210a9785643120a9785643120a9785643120⟩))
private def part81 : BTree Row := (.node (.leaf ⟨[772,146,76,42,25,7],773,773,[[2050,136,272,96,5120],[7,2056,4352,1536,1552,1568,1600,1664],[4097,1280,2560,1296,1312,1344,1408],[25,160,320,4608,3072],[42,1025,4100,80,640,2304],[76,528,1056,384,6144],[2049,4098,20,1032,544,192],[4104,2064,288,576,1152],[513,1026,132,264,4128,2112],[146,257,1028,520,2080,4160],[129,514,2052,48,1088],[65,258,36,1040,4224],[772,33,66,4112,2176]],0x98a6752143098a7654321098a765432109a8675214309a8765432109a8765432108a9765432108a9675214308a9675214308a9675214307a9486025318a9765432108a9765432107a9845630127a9846530218a9675214308a9765432108a9765432107a985643120⟩) (.leaf ⟨[388,289,146,112,76,42,25,7],389,389,[[2056,4224,1536,1537,1538,1540,1552,1568,1600,1792],[146,289,1032,2112,4608],[42,4097,20,1088,2560,1216,1344],[25,4098,2052,576,1152,832,1184],[2049,516,160,4160,1280,1282,1288,1296],[1025,768,6144,770,776,784,1153],[7,112,4352,648,1160,1544,1664],[76,513,258,1040,4128,2176],[1026,36,520,4112,192,2304],[129,2050,4104,528,1056,320],[1028,264,2064,640,641,672,704],[66,4100,136,272,544,3072],[388,65,514,2080,5120]],0x8a9720136458a7921036548a7964532018a976543210a8972013645a8792103654a8796453201a8976543210⟩))
private def part82 : BTree Row := (.node (.leaf ⟨[800,146,76,42,25,7],801,801,[[76,146,800,2049,5120],[7,4104,2064,1536,1600,1664],[25,4098,1280,2560,1344,1408],[42,260,192,4608,3072],[20,1056,4160,640,2304],[1025,36,264,528,2112,4224],[33,1028,4112,576,2176],[513,1040,96,384,6144],[2050,516,4128,320,1152],[129,1026,520,80,2080,4352],[4097,514,132,2056,272,1088],[65,258,2052,1032,160],[257,66,4100,136,48]],0x98a6752143098a6752143098a7654321098a7654321098a765432109a8675214309a8675214309a8765432109a8765432109a8765432108a9765432108a9675214308a9675214308a9675214307a9486025318a9765432108a9765432108a9765432107a9846530218a9675214308a9765432106a9872514038a976543210⟩) (.leaf ⟨[392,289,146,112,76,42,25,7],393,393,[[4097,66,516,3072,644,772],[146,2049,36,4104,832,1344,1600,1792],[7,112,392,2560,5120],[42,1028,640,6144,704,1284],[2112,4352,1536,1537,1538,1540,1544,1552,1568,1664],[289,2050,520,4112,1152,1156,1216],[65,514,1032,272,2176],[25,4098,2052,160,1088,768],[1025,258,20,2056,4128,576],[132,528,1056,4160,2304],[260,1040,2080,192,4608],[129,1026,4100,2064,544,320],[76,513,4224,1280]],0x8a2671439508a2690537418a6274139058a6295037148a9720136458a7921036548a7964532018a976543210a8267143950a8269053741a8627413905a8629503714a8972013645a8792103654a8796453201a8976543210⟩))
private def part83 : BTree Row := (.node (.leaf ⟨[832,146,76,42,25,7],833,833,[[146,832,2056,5120],[7,48,1152,6144,1408,1664],[25,258,516,4224,3072],[42,528,1088,2176,4352],[76,129,1056,2304,4608],[65,4112,160,1280,2560],[1025,66,260,2064,4128,640],[33,4100,2112,384,1536],[257,2050,20,4104,544,192],[513,132,264,1040,2080,4160],[2049,1026,36,136,272],[4097,514,2052,1032,96],[4098,1028,520,80,288]],0x98a7654321098a6752143098a6752143098a7654321098a7654321098a765432109a8765432109a8675214309a8675214309a8765432109a8765432109a8765432108a9765432108a9675214308a9675214308a9675214307a9486025318a9765432108a9765432107a9845630127a9846530218a9675214308a9765432108a9765432107a985643120⟩) (.leaf ⟨[641,289,146,112,76,42,25,7],642,642,[[76,641,258,4112,3072],[132,2056,4352,1536,1538,1552,1568,1600],[2049,4128,1280,1282,1284,1288,1296,1344,1408,1792],[146,289,2052,576,5120],[1056,768,6144,770,772,776,784,832,1184],[2050,544,320,1152,1156,1160],[42,1028,528,2112,4224],[65,1026,20,4104,384,2560],[112,4097,516,264,2176,1540],[1025,4098,36,520,272,192],[25,514,4100,1088,2304,1216],[7,1032,2064,160,4160,1544],[66,260,136,1040,2080,4608]],0x8a9720136458a7921036548a7964532018a976543210⟩))
private def part84 : BTree Row := (.node (.leaf ⟨[336,176,76,42,25,7],337,771,[[7,192,768,3072,776,800],[516,2064,4160,1280,1281,1282,1288,1312,1408],[65,1026,36,520,4112,384],[129,2050,260,4104,96,772,1284],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[528,2080,1152,4352,1153,1154,1156,1160,1216],[25,66,132,288,2560,5120],[76,1025,18,544,4224,2304],[42,4097,1040,2112,640,896],[2049,258,1028,136,4128,576],[513,4098,20,264,1056,2176,1120],[176,257,514,4100,2056,1088],[336,33,130,2052,1032,4608]],0x7a8945630126a8927510437a9854631026a9872514036a8957213406a987521430a9785643120a9785643120000000000f8000000000f7000000000f6000000000f5000000000f4000000000f3a7894563012a6892751043a7985463102a6987251403a6895721340a6987521430a9206431875a9785643120000000000f2000000000f1⟩) (.leaf ⟨[644,289,146,112,76,42,25,7],645,645,[[25,644,4098,320,3072],[146,2049,544,1280,1284,1288,1344],[7,2064,4128,1088,768,776,1216],[42,129,20,576,5120,832],[4100,264,2176,1536,1537,1538,1552,1568,1600],[112,4097,1032,2304,1160,1544],[76,4112,2080,1408,1792],[258,36,4104,1040,192,2560],[1025,2056,384,4608],[1026,520,272,2112,4224],[65,2050,1028,528,160,4352],[513,66,260,136,1056,6144],[289,514,2052,4160,1152]],0x9a7821036549a7864532019a8720136459a8765432108a9720136458a7921036548a7964532018a976543210a9782103654a9786453201⟩))
private def part85 : BTree Row := (.node (.leaf ⟨[385,176,76,42,25,7],386,705,[[2052,4112,1536,1537,1538,1544,1568,1600,1664,1792],[640,1280,6144,1282,1284,1288,1296,1312,1344],[1025,130,20,2056,4128,576,832],[2049,192,768,5120,770,772,776,784,800],[4097,18,1028,136,2080,320,1540],[385,2050,36,1032,80,4608],[7,264,1040,96,4224,2560],[65,4098,132,520,1056,2304],[66,4100,528,288,2176,1552],[33,1026,516,4104,272,2112,1154],[25,258,544,4160,1152,1156],[42,513,260,2064,1088,1216],[76,176,514,4352,3072]],0x5a7192038648a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430000000000fba5719203864000000000fa000000000f9a8976453201a8976543210a7984563012a7984653021a7985463102a6987251403a7985643120a6987521430⟩) (.leaf ⟨[648,289,146,112,76,42,25,7],649,649,[[289,648,66,4100,3072],[7,112,1280,6144,1288,1408,1792],[76,146,2080,768,5120],[2176,4352,1536,1537,1538,1540,1552,1568,1600],[42,1028,320,4224,2560],[25,132,1088,2304,4608],[516,272,4128,2112,1152],[4097,2050,260,1040,160,576],[129,258,2052,528,1056,4160],[1025,514,36,2056,4112,384],[513,1026,4104,2064,192],[2049,4098,20,1032,544],[65,264]],0x9a7821036549a7821036549a7864532019a7864532019a8720136459a8720136459a8765432109a8765432108a9720136458a7921036548a7964532018a976543210a9782103654a9782103654a9786453201a9786453201⟩))
private def part86 : BTree Row := (.node (.leaf ⟨[388,176,76,42,25,7],389,389,[[2304,1536,1537,1538,1540,1544,1568,1600,1664],[25,4098,2052,544,1088,1216,1344],[42,1025,4112,576,2176,832],[516,192,1280,6144,1281,1282,1288,1296,1312],[2112,4224,768,769,770,776,784,800,1792],[76,129,18,288,2560,5120],[33,514,136,80,4352,3072],[4097,2050,20,264,1056,640,704],[7,176,1032,320,4608],[388,65,1026,4104,528,2080],[2049,66,1028,520,272,4128,648],[513,258,36,2064,4160,1152,1160],[257,130,4100,2056,1040,96,1552]],0x8a9764532018a9765432108a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430a8976453201a8976543210a8976453201a8976543210a7984563012a7984653021a7985463102a6987251403a7985643120a6987521430⟩) (.leaf ⟨[385,292,146,112,76,42,25,7],386,386,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[146,292,513,4104,3072,577],[4098,20,520,2080,1088,776,1089,1216],[7,264,528,4128,192,1288],[4097,2064,640,1280,644,648,672,1282,1344],[2049,4160,1152,768,770,784,1156,1160,1184],[66,132,2056,1040,4608,1296],[76,33,514,272,2176,5120],[42,1028,4112,576,2304,704],[25,1026,2052,160,320,832],[385,4100,1032,544,2112],[112,1025,258,4224,2560],[65,2050,516,136,1056,4352]],0x7a9810235467a8964532018a976543210a7981023546a7896453201a8976543210⟩))
private def part87 : BTree Row := (.node (.leaf ⟨[392,176,76,42,25,7],393,393,[[7,176,6144,832,1344,1600,1792],[42,516,1040,4160,2176,772],[25,4098,2052,1088,768,1216],[2112,4352,1536,1537,1538,1540,1544,1552,1568,1664],[76,257,130,4112,1056,2560],[513,18,132,1032,4128,320],[1025,514,20,96,4224,2304],[2050,36,272,576,5120,704],[392,4097,1026,528,2080],[2049,1028,4104,80,288,640],[129,66,2056,544,1280,1284],[65,258,4100,520,2064,1152],[33,260,192,4608,3072]],0x7a4091238567a4092138658a6290137458a6291037548a9765432107a5190238467a5192038648a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430a7409123856a7409213865a8629013745a8629103754a8976543210a7519023846a7519203864a8976453201a8976543210a7984563012a7984653021a7985463102a6987251403a7985643120a6987521430⟩) (.leaf ⟨[392,292,146,112,76,42,25,7],393,393,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[112,513,4100,1032,641,769],[4097,1026,20,520,192,2304],[129,66,516,4104,272,2080,1153],[292,4098,2056,528,1088,1089,1216],[42,65,1040,2176,4352,577],[146,1025,2052,544,320],[257,2050,640,5120,644,672,704],[7,4112,160,576,3072,832],[76,2049,1056,4224,768,770,784],[132,4128,1280,2560,1281,1282,1296,1344],[25,258,2112,1152,4608,1156,1184],[392,33,514,1028,2064,4160]],0x7a9810235467a8964532018a976543210a7981023546a7896453201a8976543210⟩))
private def part88 : BTree Row := (.node (.leaf ⟨[448,176,76,42,25,7],449,449,[[2056,4160,1536,1537,1538,1540,1552,1568,1792],[7,272,4128,1544,1600,1664],[2176,1280,4608,1281,1282,1284,1288,1296,1312],[1032,2112,4224,768,769,770,772,784,800],[42,129,260,80,2560,5120],[25,448,514,36,3072],[33,2050,132,528,1088,4352],[176,1025,258,2052,4104,576],[4097,130,1028,520,2064,96,776],[2049,1026,516,136,4112,288],[76,257,4098,1040,2080,640],[513,66,20,264,1056,6144],[65,18,4100,544,1152,2304]],0x8a9765432108a9765432108a9764532018a9765432108a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430a8976543210a8976543210a8976453201a8976543210a8976453201a8976543210a7984563012a7984653021a7985463102a6987251403a7985643120a6987521430⟩) (.leaf ⟨[577,292,146,112,76,42,25,7],578,578,[[42,4097,132,768,3072],[146,292,577,2056,5120],[2049,66,4104,1536,1540,1552,1568,1664,1792],[4128,1280,2560,1281,1282,1288,1296,1344,1408],[2050,528,1152,4352,1153,1156,1160,1184,1216],[76,33,4098,1040,640,2304],[25,2080,1088,384,896],[112,1025,514,2052,264,4224],[1026,4100,520,272,2176],[258,1028,136,4112,544,2112],[7,2064,1056,192,4608],[129,516,1032,320,6144],[257,20,160,4160,1538,1544]],0x789a45630127a89645320179a85643120a7891203564a8795463102a8795463102a8972013645a7984653021a7984653021⟩))
private def part89 : BTree Row := (.node (.leaf ⟨[769,176,76,42,25,7],770,770,[[76,176,769,4098,3072],[42,516,80,2304,5120],[7,4112,96,1152,1408,1664],[25,130,4100,2080,1088,1344,1600],[2049,192,4352,1536,1538,1540,1544,1552,1568],[1025,18,132,4128,320,2560],[129,2112,1280,4608,1282,1284,1288,1296,1312],[2050,20,4104,1056,576,384],[33,260,520,1040,4160,2176],[65,1026,2056,272,544,4224],[258,1028,136,528,6144],[4097,66,36,264,2064,640],[514,2052,1032,288]],0x8a9765432108a9765432108a9765432108a9764532018a9765432108a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430⟩) (.leaf ⟨[641,292,146,112,76,42,25,7],642,642,[[292,641,1026,2056,4160],[4128,1280,2560,1281,1282,1288,1296,1344,1408],[384,1536,6144,1538,1540,1544,1552,1568,1600],[146,65,2052,768,5120,776],[4097,1152,770,784,832,1156,1160,1184],[76,1040,544,2176,4352],[42,20,1088,2304,4608,1216],[112,1025,2050,516,264,4224],[25,258,4100,160,576,3072],[7,1032,528,2080,320],[2049,4098,1028,520,272,192],[257,514,136,4112,1056,2112],[33,66,132,4104,2064,1792]],0x7a9810235469a8765432107a8964532018a976543210⟩))
private def part90 : BTree Row := (.node (.leaf ⟨[772,176,76,42,25,7],773,773,[[176,772,2050,5120],[25,4128,1088,2176,1344,1600],[42,80,1152,6144,1408,1664],[76,33,18,640,4352,3072],[7,4224,2304,1536,1544,1552,1568],[129,20,4160,1280,2560,1288,1312],[1025,66,36,520,2064,384],[4097,514,272,2080,192,1296],[2049,1028,136,4112,544,320],[513,258,132,4104,1056,2112],[257,130,4100,2056,1040,576],[65,4098,2052,1032,528,288],[1026,264,96,4608]],0x98a7645320198a765432109a8764532019a8765432108a9765432108a9765432108a9765432108a9764532018a9765432107a9854631027a9856431207a9845630127a9846530217a9854631026a9872514037a9856431206a987521430⟩) (.leaf ⟨[644,292,146,112,76,42,25,7],645,645,[[644,4128,2112,1280,1281,1282,1288,1296],[2176,4352,1536,1537,1538,1544,1552,1568,1600],[25,4098,1152,2560,1184,1216,1408],[146,292,65,4608,3072],[2080,192,768,5120,769,770,776,784],[7,1032,4160,2304,1160],[42,1025,20,576,384,6144],[129,2050,4100,520,1040,320],[76,2049,1026,272,544,4224],[513,264,2064,160,1088],[112,257,514,1028,4104],[4097,258,2056,528,1056],[33,66,2052,136,4112,1792]],0x9a7801234569a8765432107a9810235469a8765432107a8964532018a976543210a9780123456⟩))
private def part91 : BTree Row := (.node (.leaf ⟨[776,176,76,42,25,7],777,777,[[7,176,776,2112,5120],[2049,4352,1536,1552,1568,1600,1664],[4100,1280,2560,1296,1312,1344,1408],[76,33,18,384,4608,3072],[25,4098,1028,96,640,2304],[513,1026,20,2056,4128,192],[42,1025,260,4112,576,2176],[514,36,320,1152,6144],[258,516,2064,1088,4224],[257,2050,132,4104,80,1056],[129,1040,544,4160],[65,130,2052,1032,528,288],[4097,66,136,272,2080]],0x98a7654321098a7645320198a765432109a8765432109a8764532019a8765432108a9765432108a9765432108a9765432108a9764532018a9765432108a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430⟩) (.leaf ⟨[648,292,146,112,76,42,25,7],649,649,[[292,648,65,4098,3072],[7,4104,1152,2560,1184,1216,1408],[112,2176,768,5120,769,770],[20,160,2112,1280,1281,1282,1288,1792],[2056,4352,1536,1537,1538,1540,1552,1568,1600],[76,146,1025,2304,4608],[42,2049,1028,4112,576,384],[129,2050,4100,1040,544,320],[25,514,132,1088,6144],[513,1026,272,2080,4160],[257,66,2052,1032,528,4128],[4097,258,516,2064,1056,192],[33,264,4224]],0x9a7801234569a7801234569a8765432109a8765432107a9810235469a8765432107a8964532018a976543210a9780123456a9780123456⟩))
private def part92 : BTree Row := (.node (.leaf ⟨[784,176,76,42,25,7],785,785,[[76,784,2176,5120],[7,176,520,320,6144,1344],[42,2052,4160,1152,1408,1664],[25,2050,4100,1056,192,1312,1568],[18,96,640,4352,3072],[129,66,1028,288,4608],[65,1026,20,4128,384,2560],[1025,258,2080,576,4224],[257,514,132,1032,4112,2112],[513,130,36,4104,1040,2304],[2049,4098,516,136,80,1280],[33,260,2056,1536,1600],[4097,264,2064,544,1088]],0x98a7654321098a7654321098a7645320198a765432109a8765432109a8765432109a8764532019a8765432108a9765432106a9281037548a9765432108a9764532018a9765432108a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430⟩) (.leaf ⟨[672,292,146,112,76,42,25,7],673,673,[[76,672,1280,6144,1281,1282],[7,4104,1152,2560,1216,1408],[112,4224,768,3072,769,770],[146,292,2049,576,5120],[4128,2176,1536,1537,1538,1540,1544,1552,1600,1792],[42,1025,2052,320,4608],[25,514,1028,2112,4352],[513,66,4100,136,1040,2304],[129,2050,516,1032,272,4160],[4097,520,2064,1088,384],[65,1026,132,264,528,2080],[257,4098,20,2056,1056,192],[33,258,4112]],0x9a7801234569a7801234569a7801234569a8765432109a8765432109a8765432107a9810235468a9720136457a8964532018a976543210a9780123456a9780123456a9780123456⟩))
private def part93 : BTree Row := (.node (.leaf ⟨[832,176,76,42,25,7],833,833,[[7,176,832,2056,5120],[25,66,36,1152,6144,1408,1664],[42,513,272,4224,3072],[76,514,1056,2176,4352],[129,18,4100,264,96,2560],[65,130,1028,520,2304],[4098,2052,1040,288,640],[1026,2064,544,4160,384],[257,2050,132,528,4128,1088],[1025,258,516,4112,2080,192],[4097,260,136,2112,1536],[2049,1032,80,4608],[33,20,4104,1280]],0x98a7645320198a7654321098a7654321098a7654321098a7645320198a765432109a8764532019a8765432109a8765432109a8765432109a8764532019a8765432108a9765432108a9765432108a9765432108a9764532018a9765432107a9854631027a9856431207a9845630127a9846530217a9854631026a9872514037a9856431206a987521430⟩) (.leaf ⟨[704,292,146,112,76,42,25,7],705,705,[[42,704,20,1280,6144,1281],[7,112,4104,1152,2560,1408],[25,292,4608,3072],[76,146,257,2080,5120,769],[2112,4224,1536,1537,1538,1540,1544,1552,1568,1792],[513,4100,136,1088,2304],[1025,66,544,2176,4352],[2049,1026,132,264,528,4128],[4097,514,2052,1040,384],[129,258,516,1032,2064,4160],[33,4098,1028,520,272],[65,2050,4112,1056,768],[2056,160,320]],0x9a7801234569a7801234569a7801234569a7801234569a8765432109a8765432109a8765432109a8765432107a9810235468a9720136457a8964532018a976543210a9780123456a9780123456a9780123456⟩))
private def part94 : BTree Row := (.node (.leaf ⟨[896,176,76,42,25,7],897,897,[[7,896,2056,5120],[76,176,514,1280,6144],[25,130,36,576,4352,3072],[42,129,20,4160,2304,1536],[18,4100,136,288,1088,2560],[33,1028,2064,320,4608],[513,4098,2052,272,1056,192],[65,2050,260,1040,544,4224],[4097,1026,516,264,80,2080],[2049,258,528,4128,1152],[1025,520,4112,96,2176],[257,66,132,1032],[4104,2112]],0x98a7654321098a7645320198a7654321098a7654321098a7654321098a7645320198a765432109a8765432109a8764532019a8765432109a8765432109a8765432109a8764532019a8765432108a9765432106a9281037548a9765432108a9764532018a9765432108a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430⟩) (.leaf ⟨[644,385,146,112,76,42,25,7],645,645,[[112,644,4098,264,3072],[146,4100,1536,1544,1568,1600,1792],[42,1025,2052,272,4160,1537],[65,4224,1280,2560,1282,1284,1288,1296,1312],[7,2176,768,5120,776,784,800,832],[2064,288,1152,4608,1160,1216],[76,513,258,1056,6144,1184],[36,2056,192,4352,1538,1552],[25,2050,1028,544,320],[2049,514,20,136,4128,1088,1344],[33,1026,260,520,4112,2112],[4097,66,1032,528,160,2304],[385,4104,1040,2080,576]],0x8a9720136458a9720136458a9765432108a9765432108a976543210a5438967120⟩))
private def part95 : BTree Row := (.node (.leaf ⟨[642,385,76,42,25,7],643,643,[[4097,144,1280,1282,1284,1288,1312,1344,1792],[258,4160,2176,1536,1537,1540,1544,1552,1568],[2049,66,520,48,1152,4352,1156],[25,1026,132,288,576,6144],[36,4224,768,3072,776,784,832],[42,2052,272,1088,1216,1600],[65,2050,1028,136,4112,544,800],[513,4100,2064,160,320,1184],[642,1025,20,264,4128,2112],[7,4104,1040,96,2560,1168,1296],[18,260,2056,1056,192,4608],[33,4098,516,1032,80,2304,1160],[76,385,528,2080,5120]],0x79a854631027a98564312079a845630127a9846530217a98654321079a8546310279a864532017a9856431207a986543210a5439876210⟩) (.leaf ⟨[648,385,146,112,76,42,25,7],649,649,[[112,2049,1026,132,264,4608],[7,544,192,2304,5120],[25,66,260,1152,6144,772,1184],[2056,160,1536,1537,1538,1540,1552,1600,1792],[65,1028,4104,2064,768,800],[4224,1280,2560,1282,1284,1288,1296,1312,1344],[76,4097,258,1056,2176,1568],[42,4112,576,3072,832],[648,33,2050,4100,272,1088],[146,1025,516,4128,320],[514,2052,1040,288,4160],[385,4098,36,1032,528,2112],[513,20,2080,4352,1216]],0x9a87654321089a7201364589a720136458a9765432108a9765432108a976543210a5439821760a5639701842⟩))
private def part96 : BTree Row := (.node (.leaf ⟨[648,385,76,42,25,7],649,649,[[130,576,1280,6144,1288,1296,1312],[4104,272,2176,1536,1537,1538,1540,1568,1600],[25,514,1056,4160,2304,1184],[42,65,516,2064,5120],[385,2050,4100,1040,96,1552],[648,1025,66,20,2080,4352],[76,4098,144,288,3072,800],[2049,258,1028,80,544,4224],[33,132,1032,4112,320,2560],[4097,36,528,1088,1216,1344],[1026,2052,264,48,192,4608],[513,18,260,4128,2112,1152],[7,2056,160,768,832,1792]],0x9a7856431209a7865432106543a9218709a8756431209a8765432107a9854631027a98564312069a825710347a9846530217a98654321069a852713047a9864532016a9857213406a987521430a5439821760a9785643120a9786543210⟩) (.leaf ⟨[545,276,224,146,76,42,25,7],546,546,[[276,4097,514,136,3072],[224,1536,6144,1538,1540,1544,1552,1792],[76,146,545,2304,5120],[516,4112,1280,1281,1282,1288,1312,1344,1408],[2050,4128,320,1152,1153,1156,1160,1664],[42,2052,1088,384,1089,1104,1600],[2049,1056,4160,768,770,776,896,1060,1072],[7,1032,528,2176,4352,592],[65,4098,264,1040,2080,640,644],[25,1026,132,288,2112,4608],[257,66,36,520,2064,4224,1090],[1025,4100,2056,48,576,832],[129,258,1028,4104,80,2560]],0xa6928503714a6982571034⟩))
private def part97 : BTree Row := (.node (.leaf ⟨[656,385,76,42,25,7],657,657,[[7,656,1280,6144,1312,1344],[42,1040,4160,2560,1296],[385,4112,1536,1538,1540,1544,1568,1600],[25,260,1056,2112,4608,1184],[18,4100,2080,576,1152,832],[76,1026,544,2176,4352],[1025,2050,20,264,96,4224,1537],[33,514,132,1032,80,2304],[2049,4098,288,1088,800,1216],[65,516,4104,272,160,3072],[513,130,1028,2056,4128,320],[258,36,520,2064,192,5120],[4097,66,2052,136,48,768,1792]],0x9a7865432109a7856431209a7865432105643a9218709a8756431209a8765432107a9854631027a9856431207a9845630127a9846530217a9865432107a9854631027a9864532016a9857213406a987521430a5349821760a9785643120a9786543210⟩) (.leaf ⟨[548,276,224,146,76,42,25,7],549,549,[[224,4100,2304,1536,1537,1538,1544,1552],[2049,4112,1280,1282,1288,1312,1344,1408,1792],[4097,66,1032,528,288,2176],[132,264,2064,1088,4608,1089,1090],[33,2052,768,5120,770,776,832,896],[258,48,2112,1152,1153,1156,1160,1664],[513,2050,4104,1040,641,769,1072,1104],[42,257,1028,80,640,6144],[276,65,4098,136,1056,2560],[7,2056,4128,576,384,592,1600],[25,548,1026,320,4224],[76,129,514,4352,3072],[146,1025,520,2080,4160,1281]],0x9a876543210a1904372568a5974180326a6985271304⟩))
private def part98 : BTree Row := (.node (.leaf ⟨[672,385,76,42,25,7],673,673,[[76,672,2050,272,5120],[25,132,1280,6144,1312,1344,1792],[42,2064,1088,4352,1216,1600],[385,2080,4160,1536,1540,1544,1552],[7,136,4112,576,3072,832],[1025,130,4100,520,80,2304],[514,260,1040,96,4224],[33,1026,20,264,2112,4608],[65,2052,4104,48,1152,768],[4097,18,516,1056,320,2176],[2049,258,1028,528,4128,192],[66,1032,144,288,2560],[513,4098,36,2056,1537]],0x87a964532019a7865432109a7865432109a7856431209a7865432109a8765432109a8765432109a8756431208a9764532017a9854631027a9856431207a9845630127a9846530217a9865432107a9854631027a9864532017a9856431207a986543210a9786543210a9786543210a9785643120a8796453201⟩) (.leaf ⟨[577,276,224,146,76,42,25,7],578,578,[[42,276,577,4224,3072],[129,2112,1536,1538,1540,1544,1552,1568,1792],[25,224,258,2052,5120,770],[66,36,4104,1152,2560,1153,1408],[2176,1280,4608,1281,1282,1288,1312,1344],[2049,4100,1088,768,800,896,1090,1104],[33,2050,80,640,4352,648,1664],[76,1025,4098,528,2080,384],[146,257,520,1056,4160],[7,1032,4112,544,2304,1160],[514,1028,264,48,6144,1156],[4097,132,2056,1040,288,644],[1026,516,136,2064,4128,320]],0x9a8675214309a8765432109a876543210a6285903174⟩))
private def part99 : BTree Row := (.node (.leaf ⟨[656,392,76,42,25,7],657,657,[[7,656,1280,6144,1312,1344],[392,2049,1026,4112,96],[25,66,36,1152,4352,2560],[4098,2052,160,1536,1544,1600,1792],[42,20,576,2176,5120,832],[76,18,4224,768,3072,800],[33,130,1028,80,2304,4608],[257,514,132,1040,2080,4160],[513,1032,272,4128,2112],[1025,2050,516,4104,48,320],[129,4100,520,2064,288,1088],[65,260,2056,1056,1184,1568],[4097,258,544,192,1216]],0x87a9465302187a9645320187a965432106521a8309748a7946530218a7964532018a7965432108a9746530218a9764532014653a9218707a9854631027a9856431206a9825710346a9827510437a9865432106a9852713046a9872514036a9857213406a987521430a8794653021a8796453201a4359821760⟩) (.leaf ⟨[578,276,224,146,76,42,25,7],579,579,[[578,129,36,264,3072],[4160,2304,1536,1537,1540,1544,1552,1568,1664],[4112,1280,2560,1281,1282,1288,1312,1344,1408],[4100,2112,768,769,776,800,896,1792],[42,2049,1040,384,4608,1104],[4097,258,2064,544,1152,1156,1160],[7,224,1032,528,4352],[25,4098,2052,1056,320,640],[76,513,1026,2080,4224],[146,65,1028,520,288,6144],[257,516,4104,48,1088,2176],[1025,132,2056,80,4128],[276,33,2050,136,5120]],0x9a8675214309a8765432109a8675214309a8765432109a876543210a5943072618a0923685147a9867521430⟩))
private def part100 : BTree Row := (.node (.leaf ⟨[672,400,76,42,25,7],673,673,[[76,33,2050,768,5120],[25,672,1280,6144,1344],[42,2049,4100,192,1536,1552,1792],[7,400,1056,2112,4608],[514,36,2064,1152,4352,1216],[129,4112,320,3072,832],[513,130,1028,48,4160,2304],[1025,18,2052,520,96,4224],[4097,1026,260,136,2080,576],[257,516,1032,80,4128,2176],[258,20,4104,1088,1600],[65,4098,132,264,1040,2560],[66,2056,528,288,1312]],0x87a9645320187a9456301287a9645320187a965432108a7965432108a7946530218a7964532018a7965432108a9765432108a97465302189a764532018a97654321079a854631027a98564312079a845630127a9846530217a98654321069a8527130469a872514036a9857213406a987521430a8796543210a8794653021a7896453201a8796543210⟩) (.leaf ⟨[592,276,224,146,76,42,25,7],593,593,[[65,4100,2304,1536,1538,1544,1568,1664],[42,592,129,4352,3072],[76,2049,768,770,800,896,1792],[25,66,4128,1152,2560,1156,1408],[2176,1280,4608,1281,1282,1288,1312,1344],[224,257,4098,1028,1540],[7,520,4112,1056,2112,384],[258,4104,1040,2080,640,644],[513,1026,2052,288,4224],[276,2056,544,5120],[4097,514,36,136,2064,1088],[146,33,516,1032,320,6144],[1025,2050,132,264,48,4160,1537]],0x9a8675214309a8675214309a8765432109a8765432109a8675214309a8765432109a876543210a5491832076a6592830174a0932614857a9867521430⟩))
private def part101 : BTree Row := (.node (.leaf ⟨[200,164,84,42,25,7],201,770,[[25,66,516,1056,2176,4352],[2049,768,5120,770,772,776,784,800,832,896],[2080,1280,4608,1281,1282,1284,1288,1296,1344,1408],[84,4097,2050,1032,544,384],[4098,1536,1537,1540,1544,1552,1568,1600,1664,1792],[258,2052,4104,48,576,1152,1153],[129,514,260,2056,1040,4160,1072],[7,264,528,96,4224,3072],[65,130,520,2064,288,1312],[33,12,272,1088,640,6144,1090],[200,513,18,1028,4128,2304],[164,257,1026,4112,2112,1538],[42,1025,4100,144,320,2560]],0x5a9306142875a9170842365a9031642785a9718042635a9683742015a9867342105a987643120000000000fda5930614287a5917084236a8957162304a5903164278a8975612340a5971804263a8976543210a5968374201a5986734210a5987643120a9530614287a9517084236a9857162304a9503164278a9875612340a9571804263000000000fca9568374201a9586734210a9587643120⟩) (.leaf ⟨[769,276,224,146,76,42,25,7],770,770,[[224,769,4100,3072],[42,276,129,2560,5120],[2052,1280,4608,1282,1288,1312,1344,1408],[4097,2304,1536,1538,1540,1544,1552,1568,1600,1664],[76,146,1025,544,4352],[25,1056,576,384,6144],[7,2056,4112,288,1088,640],[4098,520,1040,2080,320],[514,1028,264,48,4160,2176],[258,528,4128,2112,1152],[33,2050,516,1032,80,4224],[65,1026,36,136,2064],[2049,66,132,4104]],0x9a8675214309a8675214309a8675214309a8765432109a8765432109a8765432109a8675214309a8765432109a876543210⟩))
private def part102 : BTree Row := (.node (.leaf ⟨[304,164,84,42,25,7],305,771,[[42,65,1028,528,384],[257,514,12,144,2112,5120],[33,18,2056,4224,832,1344,1600,1792],[304,2050,1152,4608,1153,1160,1216],[129,516,4128,1088,2304,1090,1096],[320,1536,6144,1537,1538,1540,1544,1552,1568,1664],[164,1025,4098,264,2064,576],[2049,1026,260,520,4112,192],[84,4097,258,1032,544,2176],[7,4104,96,640,3072,896],[25,130,2052,1056,4160,768],[513,66,136,1040,2080,4352],[4100,72,1280,2560,1281,1282,1408]],0x6a2981037546a2541073986a5241390786a9281750346a5423190876a9827150435a8791624035a8976124305a987643120a6298103754a6254107398a9678240513a9687420531000000000ffa6524139078a9768251403a6928175034a9867453201a6542319087a9786521430000000000fea6982715043a5879162403a5897612430a5987643120a9542318076a9028341657a9208365417a9768251403a9082431675a9786521430a9280635471⟩) (.leaf ⟨[336,289,224,146,76,42,25,7],337,389,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[76,146,289,4608,3072],[25,66,1028,544,2304,1156],[224,2049,768,5120,770,772,776],[2064,4128,640,1280,641,648,1282,1284],[7,4104,1040,2112,384,896,1072],[513,1026,20,264,2080,4224,577],[514,2052,4112,1152,578,1153,1160,1408],[132,2056,528,1088,4352,560,1089,1090],[1025,258,36,520,4160,2176],[42,336,129,4100,2560],[4097,2050,260,136,1056,576],[65,4098,516,1032,48,644,1288]],0x8a7964532018a976543210a8796453201a8976543210a9130425867000000001a8⟩))
private def part103 : BTree Row := (.node (.leaf ⟨[322,164,84,42,25,7],323,777,[[42,513,1028,272,192,6144],[2052,144,576,1280,1281,1288,1312],[25,260,1056,4224,2560,1120],[33,130,4104,2112,784,1296,1552,1792],[2064,4352,1536,1537,1538,1540,1544,1568,1600,1664],[2050,516,4128,1152,1153,1160,1168,1216,1408],[2049,4098,264,48,1088,640],[1025,12,528,288,4160,2176],[7,72,768,5120,800,896],[322,129,4100,520,1040,2080],[164,65,514,1032,4112,2304],[257,18,136,96,4608,3072],[84,4097,1026,2056,544,384]],0x6a2918573046a9281750348a7956341205a7918260438a9765432105a9781624035a8967342105a987643120a9785634120a6291857304a9785634120000000001060000000010500000000104a69281750340000000010300000000102a8795634120a5791826043a8976543210a5978162403a5896734210a5987643120a97856341200000000010100000000100⟩) (.leaf ⟨[548,289,224,146,76,42,25,7],549,549,[[76,146,289,4608,3072],[25,66,2052,384,5120,896],[2049,4098,80,1152,1156,1160,1408,1664],[7,4104,1040,2176,768,1072,1104],[224,1536,6144,1537,1538,1544,1552,1792],[513,2080,1280,641,1282,1284,1288,1296,1344],[20,520,4128,1088,2304,1089,1090],[4097,2050,260,136,48,576,1600],[42,1028,272,4224,2560],[548,1025,258,4160,1153],[65,1026,132,2056,528,4352],[4100,1032,2064,320,640],[129,514,264,4112,1056,2112]],0x8a976543210a5796182304a7598162403a6598374201a5498376120a4951382067a6895271304a5974180326a6895271304⟩))
private def part104 : BTree Row := (.node (.leaf ⟨[328,164,84,42,25,7],329,329,[[1025,514,136,2064,96,4352],[84,33,2050,4104,896,1408,1664,1792],[2049,4128,1152,768,770,772,1160,1168,1216],[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[65,640,1280,6144,648,656,1282,1284,1312],[328,513,130,4100,1040,2080],[4098,1028,520,48,2112,384],[25,258,516,1056,2176,1120],[257,1026,12,4112,576,608,704],[18,2052,544,192,5120,800],[164,4097,66,1032,272,2560],[42,129,260,528,4160,3072],[7,2056,144,288,1088,4608]],0x6a2918305748a6947023516a9281750348a9674532017a8956341205a7918042637a9865214305a9781624035a8967342105a987643120a6291830574a8694702351a6928175034a8967453201a7895634120a5791804263a7986521430a5978162403a5896734210a5987643120a9260831475a9628074135a9867453201⟩) (.leaf ⟨[577,289,224,146,76,42,25,7],578,578,[[2049,4104,1536,1538,1540,1552,1568,1664,1792],[2052,528,4128,1280,1282,1288,1344,1408],[146,577,260,1056,6144],[224,4097,768,3072,770,772,776,784],[42,132,2064,320,5120,644],[129,1026,36,264,4112,2560,1090],[66,48,1152,2304,4608,1153,1156,1160],[25,4098,1028,2080,640,1284],[76,514,272,4224,1296],[289,2050,4100,520,1088,648,1104],[7,1032,80,2176,4352,1544],[516,2056,1040,4160,384],[1025,258,20,136,544,2112]],0x9a8675214309a8765432108a976543210a5421096873⟩))
private def part105 : BTree Row := (.node (.leaf ⟨[352,164,84,42,25,7],353,353,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[33,130,4104,1040,576,1296],[7,264,144,4160,2560,1168],[1028,2080,192,768,769,770,776,784],[4100,528,2112,1280,1281,1282,1288,1408],[164,257,514,2056,4112,1088],[65,4098,520,272,1056,2176],[4097,18,260,136,544,3072],[25,66,1152,2304,4608],[129,2050,516,1032,48,4352],[352,513,1026,12,2064,4224],[42,84,2049,384,5120,896],[1025,258,2052,72,4128,640,656]],0x6a2410583796a5231490788a9674532016a9281750348a9674532018a9765432108a9765432106a9827150435a6423190875a9781624035a9876124305a987643120a6241058379a6523149078a8967453201a6928175034a8967453201a8976543210a8976543210a6982715043a5642319087a5978162403a5987612430a5987643120a9532418076a9206381457a9206385417a9758364102⟩) (.leaf ⟨[578,289,224,146,76,42,25,7],579,579,[[2050,4160,1536,1537,1540,1544,1552,1568,1664],[289,578,20,136,5120],[65,4098,36,2176,768,776,1792],[4128,1280,2560,1282,1284,1288,1296,1344,1408],[42,4097,1028,272,2112,784,1156],[146,260,2056,1088,772],[25,2052,1056,384,4608],[224,1025,520,2064,4352],[76,4112,640,3072,896],[129,516,4104,1040,2304,1104],[513,1026,132,264,48,6144],[7,1032,528,2080,320,4224],[2049,258,4100,80,544,1152,1160]],0x9a8675214309a8765432109a8675214309a8765432108a976543210a5943072618a0923685147a9867521430⟩))
private def part106 : BTree Row := (.node (.leaf ⟨[448,164,84,42,25,7],449,449,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[66,2176,1280,4608,1281,1288,1296,1312],[42,257,4100,2064,576,1152],[129,12,2112,768,5120,770,784,800],[25,448,4098,1056,2560],[164,65,264,4112,3072,776],[7,1032,48,4160,640,2304],[513,18,2080,1088,4224,769],[1025,514,260,2056,144,4128],[84,4097,258,136,544,1282],[2050,516,4104,1040,288],[33,1026,2052,72,528,4352],[2049,130,1028,520,272,96]],0x6a2105493875a6324190878a9674532016a9281750348a9674532015a6231490788a9765432108a9765432106a9827150438a9765432105a9781624035a9876124305a987643120a6210549387a5632419087a8967453201a6928175034a8967453201a5623149078a8976543210a8976543210a6982715043a8976543210a5978162403a5987612430a5987643120⟩) (.leaf ⟨[592,289,224,146,76,42,25,7],593,593,[[289,592,4098,2056,1152,1156],[2064,4352,1536,1537,1538,1540,1544,1568,1664],[48,4160,768,3072,770,772,776,896],[4097,36,1280,2560,1282,1288,1296,1344,1408],[42,65,132,272,5120,644],[76,146,1056,2304,4608],[224,2049,1028,520,1284],[129,514,260,1032,4112,2112],[25,2050,4100,544,1088,384],[1025,66,2052,264,4128,640],[513,1026,20,2080,320,4224],[258,516,136,1040,6144],[7,4104,2176,1792]],0x9a8675214309a8675214309a8765432109a8765432109a8675214309a8765432108a976543210a0932614857a9867521430⟩))
private def part107 : BTree Row := (.node (.leaf ⟨[769,164,84,42,25,7],770,770,[[42,84,769,4224,3072],[25,164,258,576,5120],[7,2056,4112,96,1152,1408,1664],[2050,516,136,4128,1088,1344],[2049,192,4352,1536,1538,1540,1544,1552,1568],[1025,4098,12,144,320,2560],[129,2112,1280,4608,1282,1284,1288,1296,1312],[18,2052,264,1056,4160,640],[33,514,72,1040,384,6144],[65,1026,4104,272,544,2176],[66,260,1032,528,2080],[4097,130,1028,520,2064,288],[4100,48,2304,1600]],0x8a9765432108a9674532018a9674532016a9281750348a9674532018a9765432108a9765432108a9765432106a9827150438a9765432105a9781624035a9876124305a987643120⟩) (.leaf ⟨[336,292,224,146,76,42,25,7],337,337,[[25,224,258,516,5120],[42,257,20,4160,2560,385,1281],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[1025,2056,48,384,896,1089],[76,514,2064,4128,1152,1153,1408],[146,2049,1028,264,4608],[65,132,4104,1040,2080,768,770],[292,2050,4112,1088,640,641,648],[7,1056,576,2176,4352,1072],[4097,66,1032,544,2304,1160],[129,4100,528,2112,1280,560,1282],[336,33,1026,2052,520,4224],[513,4098,136,3072,577,769]],0x8a4513720698a4513720698a6952713048a6952713048a976543210a8451372069a8451372069a8695271304a8695271304a8976543210a9203461578⟩))
private def part108 : BTree Row := (.node (.leaf ⟨[772,164,84,42,25,7],773,773,[[25,772,2050,192,5120],[42,4097,144,1088,1344,1600],[84,2056,4128,1152,1408,1664],[164,18,576,4352,3072],[7,4160,2304,1536,1544,1552,1568],[65,4224,1280,2560,1288,1296,1312],[257,1026,12,2064,96,4608],[1025,2052,4104,48,320,640],[129,514,264,4112,1056,2112],[33,258,4100,520,1040,2176],[513,66,1028,136,272,2080],[130,1032,528,288,6144],[2049,4098,72,544,384]],0x98a6745320198a765432109a8674532019a8765432108a9765432108a9674532018a9674532016a9281750347a9583641028a9765432108a9765432107a9856341206a9827150438a9765432105a9781624035a9876124305a987643120⟩) (.leaf ⟨[560,292,224,146,76,42,25,7],561,561,[[2080,1280,1281,1282,1288,1296,1344,1408,1792],[1536,6144,1537,1538,1540,1544,1600,1664],[76,560,129,4098,2304,1153],[33,132,2064,768,5120,770,776,832],[292,4097,66,640,3072],[264,1088,2176,4608,1089,1090,1104],[25,2050,576,1152,4352,1156],[224,1025,258,516,2056,4112],[146,2049,4100,520,1056,320],[7,4104,1040,2112,384,896],[257,514,2052,1032,80,4128,1160],[42,65,1028,272,4224,2560],[513,1026,20,136,4160,769]],0x8a9765432108a976543210a5947132806a8967521430a6958230714a1940356728a7984653021⟩))
private def part109 : BTree Row := (.node (.leaf ⟨[776,164,84,42,25,7],777,777,[[84,776,33,2176,5120],[25,164,514,1088,6144,1344],[42,4097,260,2064,1536,1600,1664],[7,2056,1040,288,192,1552],[1025,18,96,4352,2560],[257,4098,12,144,1056,2112,1568],[129,1026,72,48,2304,4608],[66,516,4128,384,3072],[1032,272,2080,576,4224],[2049,1028,136,4112,544,320],[513,130,4100,1280,1296,1312],[65,258,2052,4104,640],[2050,528,4160,1152,1408]],0x98a7654321098a6745320198a765432109a8765432109a8674532019a8765432108a9765432108a9674532017a9581623046a9281750348a9674532018a9765432107a9856123408a9765432106a9827150436a9874205315a9781624035a9876124305a987643120⟩) (.leaf ⟨[577,292,224,146,76,42,25,7],578,578,[[146,292,577,4104,3072],[4097,2112,1536,1538,1540,1544,1552,1568,1664,1792],[76,2049,48,768,5120,770,896],[4100,1280,2560,1281,1282,1288,1296,1344,1408],[4128,1088,640,2304,648,1090,1104],[66,2064,1152,4608,1153,1156,1160],[25,514,1056,384,6144],[7,224,520,1040,4352],[33,1026,2052,264,528,4224],[42,1028,272,4160,2176,784],[257,2050,516,136,4112],[1025,258,132,2056,80,544],[129,4098,20,1032,2080,320]],0x9a8765432108a9765432108a976543210a7485091326a0941785362⟩))
private def part110 : BTree Row := (.node (.leaf ⟨[784,164,84,42,25,7],785,785,[[164,784,2112,5120],[42,2049,516,1088,4224,1344],[84,2056,4128,1152,1408,1664],[7,264,1056,192,6144,1568],[25,66,640,4352,3072],[129,1026,72,288,4608],[1025,258,12,48,4160,2560],[33,18,260,1032,576,2176],[4097,514,136,1040,2080,320],[513,130,1028,4112,96,2304],[65,4098,2052,520,144,1280,1312],[4104,2064,384,1536,1600],[257,2050,4100,544]],0x98a7654321098a7654321098a6745320198a765432109a8765432109a8765432109a8674532019a8765432108a9765432108a9674532018a9674532016a9281750348a9674532018a9765432107a9856123407a9856341206a9827150437a9865214305a9781624035a9876124305a987643120⟩) (.leaf ⟨[578,292,224,146,76,42,25,7],579,579,[[25,292,578,4224,3072],[33,2050,4104,640,1104,1296,1344],[7,224,768,5120,784],[65,258,1536,6144,1540,1544,1552,1568,1664],[80,4128,1152,2560,1153,1156,1160,1408],[20,2176,1280,1281,1282,1288,1792],[76,146,1056,2304,4608],[42,4097,516,1040,2112,384],[129,1026,520,2064,4352],[257,1028,136,528,2080,4160],[2049,132,264,4112,544,1088],[1025,4100,2056,272,1537],[513,4098,2052,1032,48,320]],0x9a8765432109a8765432108a9765432108a976543210a6753190428a2671493508a7684290315a5843072619a0923685147a5871490236⟩))
private def part111 : BTree Row := (.node (.leaf ⟨[832,164,84,42,25,7],833,833,[[25,164,832,2050,5120],[42,84,1152,6144,1408,1664],[7,520,288,4224,3072],[514,2052,72,1056,4352],[65,4098,136,48,1280,2560],[129,66,12,1040,2304,4608],[257,1026,4104,2064,96,640],[513,18,2056,4128,1088,384],[1025,130,516,272,2080,4160],[2049,258,4112,192,1536],[4097,260,1032,144,544,2112],[33,1028,264,528,2176],[4100]],0x98a6745320198a7654321098a7654321098a7654321098a6745320198a765432109a8674532019a8765432109a8765432109a8765432109a8674532019a8765432108a9765432108a9674532018a9674532016a9281750348a9674532018a9765432107a9856123407a9856341206a9827150438a9765432105a9781624035a9876124305a987643120⟩) (.leaf ⟨[592,292,224,146,76,42,25,7],593,593,[[292,592,1026,2056,4224],[4112,1536,1537,1538,1540,1544,1568,1664,1792],[4100,1280,2560,1281,1282,1288,1296,1344,1408],[65,2052,48,768,5120,770,776,896],[33,66,1152,2304,4608,1156,1160],[76,146,513,1056,6144,769],[42,1025,132,272,2112,644],[7,224,520,4352,3072],[25,514,1028,2080,4160,384],[257,516,4104,1040,2176],[129,4098,264,2064,544,1153],[2049,258,136,4128,1088],[4097,2050,20,1032,320,640]],0x9a8765432109a8765432109a8765432108a9765432108a976543210a0932614857a0914736852⟩))
private def part112 : BTree Row := (.node (.leaf ⟨[385,224,84,42,25,7],386,771,[[1536,6144,1538,1540,1544,1552,1568,1600,1664,1792],[2049,136,1280,4608,1282,1284,1296,1312,1344],[42,84,513,2176,4352,1537],[4098,144,768,3072,772,776,800,832],[25,224,260,2560,5120],[65,514,36,1152,2304,1160,1168],[1025,130,12,272,2080,4160,784],[66,516,264,2064,1056,4224],[7,2056,1040,4128,320,640],[385,18,2052,4104,544,1088],[33,258,1028,520,4112,2112,1156],[4097,2050,132,1032,48,576,1288],[1026,4100,72,528,288,1154]],0x7a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9876124305a98764312000000000108a9875612340a9876521430a987563412000000000107a7985612340a7985634120a6982715043a7986521430a7986543210a6987251403a5987612430a5987643120⟩) (.leaf ⟨[641,292,224,146,76,42,25,7],642,642,[[292,641,4104,80,3072],[20,4128,1280,2560,1281,1282,1288,1344,1408],[2049,4352,1536,1538,1540,1544,1552,1568,1600],[33,132,768,5120,770,776,784,832],[66,48,1152,2304,4608,1156,1160],[146,516,264,1088,6144],[76,4097,514,1040,2080,1296],[25,258,2052,1056,576,4224],[42,1025,4100,272,2112],[224,257,2050,1028,520,4112],[7,1032,528,320,2176],[1026,2056,544,4160,384],[65,4098,136,2064,1792]],0x9a8765432109a8765432109a8765432108a9675214308a9765432108a976543210⟩))
private def part113 : BTree Row := (.node (.leaf ⟨[386,224,84,42,25,7],387,387,[[84,386,4097,2056,1056,1568],[36,1536,6144,1537,1538,1544,1552,1600,1664,1792],[514,4128,2176,1280,1281,1284,1288,1296,1344],[48,4224,768,3072,769,772,776,832],[42,1025,132,272,4160,2560],[33,1026,2052,72,640,4352,656],[7,264,1040,576,1168],[25,4098,516,288,2112,644,1540],[129,66,1028,520,4112,2304],[65,260,136,2064,544,5120],[257,2050,12,144,1088,4608],[224,2049,4100,1032,528,784],[513,18,4104,2080,320,1152,1156]],0x6a2153948075a4362918078a9765432107a9856123404a6201857396a9827150437a9865214307a9865432106a9872514035a9867342105a987643120a6215394807a5436291807a8976543210a7985612340a4620185739a6982715043a7986521430a7986543210a6987251403a5986734210a5987643120⟩) (.leaf ⟨[644,292,224,146,76,42,25,7],645,645,[[25,644,66,2080,4352],[4224,2304,1536,1537,1538,1544,1552,1568,1600],[224,2056,768,5120,769,770,784],[4128,1280,1281,1282,1288,1296,1344,1408,1792],[292,2049,80,1152,4608,1160],[146,1025,264,576,6144],[42,513,4100,1040,320,2176],[7,520,272,1056,2112],[4097,2050,528,1088,384],[76,257,1026,4112,2560],[65,258,1028,4104,2064,544],[129,514,2052,1032,48,4160],[33,4098,20,136,3072]],0x9a8765432109a8765432109a8765432109a8765432108a9675214308a9765432108a976543210a5412086379a6520184379⟩))
private def part114 : BTree Row := (.node (.leaf ⟨[769,224,84,42,25,7],770,770,[[224,769,18,4100,3072],[42,84,640,2304,5120],[25,2050,36,4160,1152,1408,1664],[2176,4352,1536,1538,1540,1544,1552,1568,1600],[1025,4098,72,48,384,2560],[129,1280,4608,1282,1284,1288,1296,1312,1344],[7,264,1040,544,2112,4224],[4097,1026,516,136,272,2080],[65,514,260,2056,144,1056],[33,258,1028,4104,2064,576],[130,2052,1032,528,4128,320],[132,520,288,1088,6144],[2049,66,12,4112]],0x8a9756123408a9765214308a9756341208a9765432108a9765432107a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9876124305a987643120⟩) (.leaf ⟨[648,292,224,146,76,42,25,7],649,649,[[292,648,4097,80,3072],[224,2050,768,5120,769,784],[25,1088,2176,1344,1600],[33,4160,1280,2560,1282,1288,1296,1408],[2112,4352,1536,1537,1538,1540,1552,1568],[76,146,1025,2304,4608],[7,4104,1040,2080,576,384],[2049,514,132,4112,1056,320],[42,513,1028,272,4224],[257,66,4100,2056,528,1152],[65,258,516,1032,2064,4128],[129,1026,20,264,544,6144],[4098,2052,48,1281,1792]],0x9a8765432109a8765432109a8765432109a8765432109a8765432108a9675214308a9765432108a976543210a2603481579a7640391258⟩))
private def part115 : BTree Row := (.node (.leaf ⟨[770,224,84,42,25,7],771,771,[[25,224,770,2052,5120],[42,84,4097,640,3072],[7,72,2064,4128,1152,1408,1664],[4224,2304,1536,1540,1544,1552,1568,1600],[1025,66,4100,48,384,2560],[2176,1280,4608,1284,1288,1296,1312,1344],[1026,132,2056,272,544,4160],[513,4098,260,136,1040,2080],[65,516,264,144,1056,6144],[257,130,1028,4104,576],[129,2050,36,1032,528,320],[2049,520,4112,288,1088],[33,18,12,2112,4352]],0x98a765432109a8765432108a9756123408a9765214308a9756341208a9765432108a9765432107a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9867342105a987643120⟩) (.leaf ⟨[769,292,224,146,76,42,25,7],770,770,[[76,146,769,4128,3072],[25,292,66,2560,5120],[33,2052,1280,4608,1282,1288,1296,1344,1408],[224,4097,2304,1536,1538,1540,1544,1552],[7,2064,4352,1568,1600,1664],[42,1025,132,528,320,6144],[2056,272,1056,576,4224],[264,4112,2080,1088,640],[2049,4098,1028,520,80,384],[514,20,4104,2112,1152],[258,1040,544,4160,2176],[129,2050,516,1032,48],[65,1026,4100,136]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432108a9765432108a976543210⟩))
private def part116 : BTree Row := (.node (.leaf ⟨[800,224,84,42,25,7],801,801,[[84,800,2176,5120],[7,224,528,4352,3072],[25,2050,260,4160,1152,1664],[42,2052,1088,4224,1344,1600],[129,18,1028,72,2304,4608],[33,1026,12,4112,384,2560],[65,36,1032,272,640,6144],[1025,514,132,264,4128,2112],[2049,258,4100,520,1040],[513,130,2056,48,1280],[257,4098,136,2064,1056,576],[4104,144,2080,320,1536],[4097,66,516,1408]],0x98a7561234098a7652143098a7563412098a7654321098a765432109a8756123409a8765214309a8756341209a8765432109a8765432108a9756123408a9765214308a9756341208a9765432108a9765432107a9856123407a9856341206a9827150437a9865214307a9865432106a9872514035a9876124305a987643120⟩) (.leaf ⟨[392,321,224,146,76,42,25,7],393,393,[[146,321,36,4608,3072],[7,2056,80,640,5120],[514,260,48,1152,6144,578,1153],[4112,1536,1537,1538,1540,1544,1568,1600,1664,1792],[513,4100,272,2080,1088,641,1090],[25,2050,1056,4224,768],[392,4097,1040,2112,1552],[42,1028,528,4160,2176],[224,2049,4098,516,1280],[76,1025,2064,544,4352],[33,1026,132,4104,576,2304],[129,258,20,1032,4128,2560],[66,2052,520,288]],0x8a4012935678a2609534718a2609534718a5174239068a4012935678a2609534718a5174239068a9765432108a9765432108a976543210a8401293567a8260953471a8260953471a8517423906a8401293567a8260953471a8517423906a8976543210a8976543210a8976543210⟩))
private def part117 : BTree Row := (.node (.leaf ⟨[642,385,84,42,25,7],643,643,[[42,84,385,2560,5120],[25,36,576,4352,3072],[7,1152,768,6144,1160,1168,1184,1216],[65,2050,4224,1280,1284,1288,1296,1312,1792],[33,4098,2304,1536,1540,1544,1552,1600],[1025,132,72,2064,288,4608],[12,4112,544,320,2176,1568],[1026,4100,264,144,96],[4097,18,2052,520,160,1088,1344],[258,1028,136,528,2080,4160],[642,1032,48,2112],[513,260,2056,1040,4128,192],[2049,66,516,4104,272,1056]],0x6251a8974036521a9874306543a9872107a9865432107a9856123407a9856341206a9827150437a9865214307a98654321069a872514035a9867342105a987643120a4206978531a0319486725a3108957642a3109875642a5439876210⟩) (.leaf ⟨[578,321,224,146,76,42,25,7],579,579,[[25,132,4128,768,3072],[146,321,4100,1056,2560],[42,513,2052,1040,4352,1104],[578,2064,288,1152,1153,1156,1160],[76,2049,258,4112,1568,1664],[224,1536,6144,1537,1540,1544,1552,1792],[2112,1280,4608,1282,1284,1288,1296,1312,1408],[33,1028,4104,80,640,896],[1025,4098,36,2056,528,384],[7,136,544,2304,5120],[4097,260,520,48,1088,2176],[1026,20,264,2080,4224],[129,2050,516,1032,272,4160]],0x8a9675214308a9765432108a9765432108a976543210a5791682034a7591862043a6593874021a5493876210a5943072618a0923685147a5971480236⟩))
private def part118 : BTree Row := (.node (.leaf ⟨[672,385,84,42,25,7],673,673,[[672,65,18,2304,5120],[84,520,1280,6144,1312],[42,2052,272,1152,4608,1216],[7,136,4112,576,3072,832],[2080,1536,1538,1540,1544,1552,1600,1792],[1025,130,12,48,2112,4352,1537],[33,258,132,1032,4160,2560],[513,1028,264,2064,96,4224],[4097,66,260,528,1056,2176],[514,4100,2056,144,288,1088],[2049,1026,4104,192,768],[385,2050,516,72,1040,4128],[25,4098,36,320,1344]],0x9a7856123409a7865214309a7856341209a7865432109a8756123409a8765214309a8756341209a8765432107a9865432107a9856123407a9856341206a9827150437a9865214307a98654321069a872514035a9876124305a987643120a4029635871a0139472865a4029687351a0139486725⟩) (.leaf ⟨[592,321,224,146,76,42,25,7],593,593,[[76,4098,768,3072,800,896],[4112,2112,1536,1537,1538,1540,1544,1568,1664,1792],[4097,1280,2560,1282,1284,1288,1296,1312,1408],[42,2049,20,640,5120],[66,48,1152,2304,4608,1153,1156,1160],[146,321,4100,520,1056],[25,1026,132,2080,4352,644],[7,2056,1040,544,384],[513,2052,288,1088,4224],[592,33,260,4104,2176],[1025,2050,516,136,272,4128],[129,258,36,1032,2064,4160,770],[224,514,1028,264,6144]],0x9a8765432108a9675214308a9765432108a9765432108a976543210a5483912670a6593820471a0932614857a0814736952⟩))
private def part119 : BTree Row := (.node (.leaf ⟨[644,386,84,42,25,7],645,645,[[25,386,96,2560,5120],[42,644,65,4352,3072],[7,4224,1536,1544,1552,1568,1600,1792],[1025,260,2056,48,192,4608],[84,257,520,1056,6144,1184],[4097,2050,12,272,160,576,1296],[2080,4160,1152,768,1160,1168],[2052,136,528,1280,1312,1344],[2049,1026,4104,144,544,320],[513,18,1028,72,4128,2304],[129,514,36,1032,4112,2112,1288],[33,66,4100,264,1040,2176],[4098,2064,288,1088,1216]],0x62518a7903487a956341206521a8973048a7965432104653a9872107a98654321079a8561234069a8473502169a827150437a9865214306a9874532016a9872514035a98673421059a87643120a1305978246a3109587426a1307958246a3109785426a4359876210⟩) (.leaf ⟨[577,448,289,146,76,42,25,7],578,578,[[42,448,20,4608,3072],[7,4104,1088,640,2304,1104,1120],[146,577,260,2080,5120],[2049,36,4224,1280,1282,1288,1296,1792],[2112,4352,1536,1538,1540,1544,1552,1568,1664],[66,272,1152,6144,784,1153,1156,1160,1184],[76,289,4098,1040,2560],[25,1028,544,4160,2176,1284],[1025,2050,516,264,48],[1026,4100,520,2064,160],[4097,258,132,2056,528,1056],[129,514,1032,80,4128],[2052,136,4112,96,768]],0x87a946530218a7694205318a7964532018a976543210a0471863592a0482796351a2086497513a2315087964a2860953471a4970862153⟩))
private def part120 : BTree Row := (.node (.leaf ⟨[648,386,84,42,25,7],649,649,[[84,386,33,2560,5120],[7,648,1280,6144,1296,1344],[25,66,2080,4224,1536,1540,1792],[42,516,1152,2304,1216],[4097,18,160,320,3072,832],[132,528,1056,2112,4352],[1025,514,2052,144,288,4160],[129,1028,4104,2064,96,768],[260,1032,4128,576,2176],[257,2050,12,4112,1088,1600],[513,1026,4100,264,48,192],[65,4098,2056,1040,544],[2049,36,72,272,4608]],0x6453a28091797a865214306251a48093787a965214306543a2918076521a4938079a7865432108a7965432106543a29180798a765214309a8765432108a9765432107a98654321079a856123407a9856341206a98271504369a874205316a9874532016a9872514035a98673421059a86721340a5439281706a0319742856a3019785426a1039875642⟩) (.leaf ⟨[592,448,289,146,76,42,25,7],593,593,[[289,592,1028,136,6144],[448,4112,1536,1537,1538,1540,1544,1568],[25,2050,4100,1056,768,1120,1184],[129,514,2056,4160,1280,1284,1296],[42,65,516,3072,644,772],[146,36,2560,5120],[7,2064,4128,1664,1792],[66,1152,2304,4608,1156],[76,1040,2080,640,4352],[513,2052,264,48,1088,4224],[1025,4098,260,520,96,2176],[2049,1026,132,4104,272,544],[4097,258,20,1032,160,2112,672]],0x9a6782405139a6872514039a7684205319a8675214309a7864532019a8765432108a7694205318a7964532018a976543210a9678240513a2531906847a0824931765a4907815623⟩))
private def part121 : BTree Row := (.node (.leaf ⟨[656,386,84,42,25,7],657,657,[[25,386,1536,6144,1568,1600],[42,656,4097,2052,1088,1344],[7,2056,4112,1152,768,1184,1216],[2049,12,160,4160,1280,1296,1792],[84,129,288,2560,5120],[18,132,264,96,4608,3072],[1026,36,72,2064,4352,1538],[2050,1032,544,320,4224],[33,1028,136,272,576],[1025,4098,260,520,48,2112],[513,66,4100,1056,2176,1312],[257,516,4104,2080,192],[65,514,1040,4128,2304]],0x97a8561234097a8561234087a956123409a7865432109a7865432108a79654321089a765214308a9756341208a9765432107a98654321069a847023517a98563412069a8270415379a865214306a9874532016a9872514035a9867342105a987643120a0423918567a4029365817a0139742856a1037958246a1038957642⟩) (.leaf ⟨[560,448,292,146,76,42,25,7],561,561,[[7,448,520,4112,3072],[25,292,66,2176,5120],[2112,4224,1280,1281,1282,1288,1296,1792],[2050,20,1056,4160,768,769,1184],[42,1025,4100,640,2304,1089],[560,65,1028,4104,1156],[129,258,516,2056,1088,1104,1120],[257,2064,4128,1536,1538,1540,1544,1600,1664],[76,2049,1026,272,160,4608],[4097,132,264,1040,96,2560],[146,33,2052,1032,576,4352],[513,4098,136,80,2080,1537],[514,1152,6144,1153]],0x87a594106328a7954631027a8964532018a976543210a0489123756a4098175236a5849132706a7958410632a6958230714a7894563012a7984653021⟩))
private def part122 : BTree Row := (.node (.leaf ⟨[672,386,84,42,25,7],673,673,[[84,672,2304,5120],[386,48,1536,6144,1540,1600],[25,2052,1088,4608,1216,1344],[7,4112,2176,768,832,1792],[42,513,132,272,4160,3072],[65,36,1032,144,4352,2560],[129,12,2064,576,1280],[18,260,520,1056,2112,4224],[1025,514,4100,72,288],[4097,2050,1028,264,528,96],[33,4098,516,2056,320,1152],[257,1026,4104,2080,192],[2049,66,136,1040,4128,1552]],0x6453a0928176251a09483787a965432106521a3948079a7865432105634a2918079a7865432108a7965432109a8765432105643a2918079a8765432108a9765432107a9865432107a9856123407a9856341206a9827150436a9874205316a9874532016a9872514035a9867342105a987643120a4209365817a5349281706a3019587426a3109486725⟩) (.leaf ⟨[577,448,292,146,76,42,25,7],578,578,[[42,448,20,4608,3072],[7,4104,160,1088,768,1104],[146,292,577,2056,5120],[25,66,2080,4352,1156,1540,1664],[76,640,1280,6144,672,1281,1282,1296],[4097,2176,1536,1538,1544,1552,1568,1792],[2050,4100,528,1152,784,1153,1160,1184],[129,4098,272,1056,2560,1120],[136,1040,544,4160,2304],[1025,258,132,520,48,2112],[2049,1026,516,264,4112,96],[257,514,1028,2064,4128],[33,2052,1032,80,4224,1288]],0x789a45630129a8765432107a89645320179a85643120a6285093147a7496082315a2860953471a4970862153⟩))
private def part123 : BTree Row := (.node (.leaf ⟨[704,386,84,42,25,7],705,705,[[42,704,2304,5120],[25,386,1056,6144,1568],[7,2056,144,4128,1280,1344,1792],[84,129,2080,4352,1536,1538,1544],[18,132,72,288,4608,3072],[1028,264,4112,96,2560],[65,36,4104,1040,768],[513,2050,12,272,4160,1152],[1025,66,260,2064,544,4224],[257,4098,516,1032,48,2176],[4097,2052,528,160,1088],[2049,1026,4100,520,320],[33,514,136,2112]],0x87a9561234087a9563412087a956341209a7865432109a7865432109a7865432109a7865432108a7965432109a8765432108a9756123409a8765432108a9756341208a9765432107a9865432107a9856123406a98473502169a827150437a9865214306a9874532016a9872514035a9867342105a987643120a9786543210a0243918567a9786543210a1035978246a2046978531⟩) (.leaf ⟨[592,448,292,146,76,42,25,7],593,593,[[42,2049,132,1040,4608],[292,592,1025,4098,2056,1153],[25,4100,1056,2304,1120,1184,1568],[76,129,4112,2080,1282,1538,1792],[640,1280,6144,644,672,1281,1288,1296],[146,2052,96,768,5120,769,776],[2050,48,4352,1536,1537,1540,1544,1664],[65,258,1152,2560,1156,1160],[7,264,2064,544,1088,4224],[513,66,1032,4128,2176],[4097,514,1028,136,272,2112],[257,20,520,160,4160,3072],[448,33,1026,516,4104]],0x8a7954631029a8765432109a8765432107a8964532018a976543210a2531906847a0824931765a4907815623⟩))
private def part124 : BTree Row := (.node (.leaf ⟨[584,322,193,42,25,7],585,585,[[42,193,1028,4112,2304,1540],[7,584,160,1280,6144,1296],[25,322,4100,1056,2560,1184],[2049,18,260,640,5120],[132,80,288,4608,3072],[36,264,2064,4224,1536],[513,20,2080,1152,4352],[130,2052,1040,4128,768],[4097,2050,68,1032,544,384],[1025,516,4104,144,96],[257,1026,12,528,4160,2176],[33,514,2056,272,1088],[4098,136,48,2112]],0x642805a391764820a53971645a328091764a5382097162591480a3762951840a7368420a97531654a3291807652914a38076a453897201692518a740365a4392187065921a438706a54398721069521a87430654a329180765a439218706a54398721068a974205316a897453201698a72514036a98754321069a875214306a987543210a2103986754a5493281706a0472831965a4072896315a2053986741a0742381956a5943821760a4702986351a2503896714⟩) (.leaf ⟨[608,448,292,146,76,42,25,7],609,609,[[146,608,4352,3072],[25,448,2560,5120],[76,2080,4224,1280,1281,1282,1296,1792],[292,66,2056,4112,641,1153,1537,1664],[2049,4098,1152,768,784,1156,1160,1184],[257,4100,2176,1536,1538,1544,1552],[7,4104,48,1088,640,2304],[42,129,2052,1040,4608],[1025,516,264,2064,160,4160],[513,258,1028,136,80,6144],[4097,514,132,272,1056,2112],[33,2050,1032,528],[65,1026,20,520,4128]],0x854713a2069764823a10599a876543210786a42903159a8765432109a8765432107a8964532018a976543210a5471392068a6582390147a6582390147a5263194078a4153096278⟩))
private def part125 : BTree Row := (.node (.leaf ⟨[592,322,193,42,25,7],593,593,[[42,193,4112,1536,1540,1792],[7,592,2056,1056,1184,1312],[322,513,12,2064,4128,1152],[132,2080,1280,4608,1288,1296],[18,36,72,4224,768,3072],[2052,144,4352,1120,1568],[4097,1026,68,288,2176,1538],[25,96,640,2304,5120],[1025,260,4104,48,2560],[33,2050,516,1032,4160,384],[4098,1028,520,272,160,2112],[2049,130,4100,264,1040,544],[257,514,20,136,1088,6144]],0x64820a3597164a5390287162840a1597368420a795316a4538972016a25189740365921a3487056a349218706a54398721069521a7843056a439218706a54398721069a874205316a8974532016a8972514036a98754321059a876124306a987543210a1203957864a4092365817a0183742956a4072968315a0253947861a4820635971a5934821760a3801957462a2503968714⟩) (.leaf ⟨[769,560,292,146,76,42,25,7],770,770,[[76,769,4098,160,3072],[1026,132,4104,96,2560],[129,80,2080,4352,1536,1538,1540,1544],[560,258,4100,2056,1089,1153,1216],[65,2176,1280,4608,1282,1288,1296],[7,520,272,1056,192,6144],[42,516,1040,4224,2304,1104],[2050,1028,264,4112,576,1156],[146,1025,2052,4128,320],[33,514,20,1032,2112,384],[25,292,66,640,5120],[4097,136,2064,1088,1120,1344,1600],[2049,4160,1152,1184,1408,1664]],0x87a594106328a7954631026a8972514038a976543210⟩))
private def part126 : BTree Row := (.node (.leaf ⟨[656,322,193,42,25,7],657,657,[[42,656,68,2304,5120],[25,322,4100,1056,1184,1568],[7,136,1280,6144,1296,1312,1792],[193,2080,4352,1536,1538,1540],[4097,18,132,72,544,3072,800],[1028,80,4128,384,2560],[36,1032,272,2176,4608],[2050,260,520,48,1088,4224],[2049,4098,96,1152,768],[1025,130,516,4104,2064,288],[33,2052,264,1040,576],[513,1026,20,2056,160,4160],[257,514,12,4112,2112]],0x64902a3587164a3590287162a1590487369420a785319a4537862016a4538972016a25189740356a349218706a54398721059612a784309a78645320156921a3487056a439218706a54398721069a784205316a8974532016a8972514036a98754321059a786124306a987543210a4635902871a6453978201a1504926873⟩) (.leaf ⟨[592,392,322,146,76,42,25,7],593,593,[[42,592,1025,4100,2176,1281],[7,392,1056,6144,1568],[25,322,2080,644,1156,1540,1664],[76,146,4128,768,3072,769],[129,260,48,2560,5120],[33,1028,192,2304,4608],[36,2112,4224,1536,1537,1538,1544,1792],[2049,132,1040,544,4352],[4097,2050,516,272,160,1088],[65,4098,2056,640,1280],[513,20,4104,288,1152],[257,514,1032,2064,4160],[1026,2052,520,4112,96]],0x7a1254608397a1056429387a1506934287a0146528397a2164509387a5196038247a2614935087a8946530217a6294138057a8954631027a9864532017a985643120a7125460839a2083965147a7216450938a2806935741⟩))
private def part127 : BTree Row := (.node (.leaf ⟨[672,322,193,42,25,7],673,673,[[7,672,72,1040,6144,1296],[25,322,1028,2080,4224,1540],[42,193,2052,768,5120,784],[18,264,96,4608,3072],[4100,2176,1536,1537,1538,1544,1552,1600,1792],[130,12,80,1056,4352,2560],[257,516,4104,2064,1152],[33,132,2056,528,4160,1280],[36,1032,4112,576,2304],[2049,4098,260,520,48,1088],[1025,514,20,4128,2112,384],[513,1026,68,144,288],[4097,2050,136,272]],0x6a2408975139a4537862019a4537862016a4538972016a2518974039a87654321079a684205316a5439872105a612987430792406a85139a8765432109a8765432106a4538972016a9874205316a8974532015a8971624036a9875432106a9875214306a987543210a4365280917a6453798201a5140798623⟩) (.leaf ⟨[322,304,200,164,84,42,25,7],323,323,[[2056,4112,1088,385,641,769,896],[84,1025,4098,520,2080,1153,1281],[7,200,304,4608,3072],[25,164,322,2560,5120],[2304,1536,1537,1538,1540,1544,1552,1568,1600,1664],[513,18,96,1152,6144,1408],[129,12,528,1056,2112,4352],[42,257,1040,576,4224],[65,514,1028,264,4128,2176],[33,130,2052,4160,768,1792],[2049,1026,260,4104,144,544],[4097,2050,516,1032,384],[4100,2064,640,1280]],0x5a3860419275a3806291475a8306142975a8360924175a0813467295a8719042635a8791624035a8967342105a987643120a5386041927a5380629147a5830614297a5836092417a5081346729a5871904263a5879162403a5896734210a5987643120⟩))
private def part128 : BTree Row := (.node (.leaf ⟨[608,324,193,42,25,7],609,609,[[7,608,2056,1040,4352,1168],[25,66,1056,2176,4608,1312],[130,2064,4128,1288,1544,1792],[42,193,272,5120,784],[324,4104,2080,1536,1538,1552,1664],[257,4098,12,528,160,3072],[2049,258,1028,72,4112,640],[1025,36,80,384,2560],[33,4100,520,144,1088,2304],[1026,516,264,48,2112,4224],[513,18,132,1032,288,6144],[2050,20,4160,1152,768,1184],[4097,514,2052,136,1280,1296]],0x862407a9153438215a9670684207a93515a364897012682407a91538a9675214306a5219873405a6349872108a5219673408a9765214304a65389720169a874205315a89736410248a970625135a9876341206a9875214305a987643120a2103698574a0294381657a1083597426a2053698471a4902635871a0913472865a4501798362a1803597624⟩) (.leaf ⟨[578,304,200,164,84,42,25,7],579,579,[[304,578,1025,12,6144,1153],[130,4100,2112,1536,1537,1552,1568,1792],[4112,1280,2560,1281,1282,1344,1408],[42,84,768,3072,769,896],[7,200,544,2304,5120],[25,164,1026,320,4608],[2049,18,1032,96,640,4352],[257,2050,1028,520,4224],[513,4098,2064,1056,384],[129,516,264,1040,2080,4160],[4097,260,528,1088,2176],[33,258,2052,4104,1152,1664],[65,2056,144,4128]],0x62a4058371962a918573046a2981037546a2450173895a83061429758a3609241758a0137246958a719042635a8791624035a8976124305a987643120a6298013745a6254107389a2913705468a8964702351⟩))
private def part129 : BTree Row := (.node (.leaf ⟨[656,324,193,42,25,7],657,657,[[42,324,656,2049,5120],[7,72,6144,800,1312,1568,1792],[25,66,516,160,4352,3072],[193,1026,20,520,4128,2304],[4097,136,48,1280,2560],[12,272,2080,1152,4608],[514,2056,4112,1056,384],[513,2050,132,4104,288,1088],[33,4098,1028,264,2064,576],[36,1040,4160,2176,768],[258,1032,544,2112,4224],[257,18,2052,96,1536],[1025,130,4100,80]],0x64902a3578164a3590287195812a3467095a3481276062a1590487369420a7835198521a673409a5438761206a4539870216a25198704398a6752143056a3492187059612a783405a6349872109a87654321056921a3478056a439218705a64398721069a784205316a9874532016a9872514035a98763412059a786124305a987643120a4635902781a6453978021a5140978263⟩) (.leaf ⟨[608,385,322,164,84,42,25,7],609,609,[[25,608,130,4352,3072],[42,84,385,2560,5120],[322,2049,4104,1536,1552,1664],[164,65,2050,4112,1288,1544,1792],[1025,136,272,6144,1537],[7,2056,144,1056,4608],[33,12,528,1088,4224,2304],[4097,1028,520,2064,288,192],[1026,4100,72,48,2176,768],[18,260,1032,2080,4160,640],[514,2052,4128,1280],[4098,516,264,2112,1152],[513,1040,1168]],0x6294105837a6249018573a561923a48078a5739460125a3467891205691324a0878a7593641025a437698210564a32918075a68394702156a423190875a8693742015a8967342105a987643120a2093618547a5394281706a5346789120a5932418076a2906381457a5437698210⟩))
private def part130 : BTree Row := (.node (.leaf ⟨[672,324,193,42,25,7],673,673,[[324,672,2049,18,5120],[25,130,1280,6144,1312,1792],[42,193,4100,768,3072,784],[136,2080,4352,1536,1537,1540,1552,1600],[20,1056,4160,384,2560],[7,72,48,1152,2304,4608],[1026,132,264,528,4128,2112],[257,514,2052,1032,4112,96],[4097,258,1028,520,2064],[33,2050,4104,1040,576,1296],[4098,516,2056,144,288,1088],[1025,66,12,272,2176],[513,36,80,4224]],0x43a5917082643a591827066a4209873519a5438761205a3648970126a25198704389a6752143079a684205315a6129873405a6349872109a8765432108a5219673408a9765214304a65389720169a784205316a98745320148a790625135a9876341206a9875214305a987643120a9543876120a5364798012a5140798263⟩) (.leaf ⟨[642,385,97,82,76,52,42,25,7],643,643,[[82,385,516,2080,5120],[642,260,2056,4112,1056],[4224,2304,1536,1537,1540,1544,1552,1568],[4160,2176,1280,1282,1284,1288,1296,1312,1792],[2049,520,1152,4352,1156,1168,1184,1216],[1025,6144,772,776,784,800,832],[42,4097,2052,272,576,1600],[25,4098,1028,160,320,2560],[7,136,528,4128,1088,1344],[76,144,288,4608,3072],[2050,4100,264,1040,544,192],[52,513,258,1032,2112,1160],[97,1026,132,4104,2064,768]],0x0⟩))
private def part131 : BTree Row := (.node (.leaf ⟨[416,336,196,42,25,7],417,417,[[42,336,129,1028,6144,1540],[25,416,66,4608,3072],[7,4104,2304,1536,1552,1568],[196,264,48,2560,5120],[33,514,4100,1032,2064],[257,2052,520,4112,96,1152],[513,4098,20,136,2080,1088],[65,2050,12,4128,640,1280],[1025,18,36,2056,576,4224],[4097,1026,144,2112,768],[2049,130,72,1040,544,4352],[260,528,1056,4160,2176],[258,516]],0x760314285a97630145a2897631054a298768a942053176a8945320176a985432102a1856309744a3216590877a6892514037a6985214304a2316085977a8692405132a8156973047a9685432104a2130685797a8964205317a9864532012a8519673405a7983106425a9783641024a8790625135a9876341204a8976025314a987653021a2185630974a4321659087a7689251403a7698521430a4231608597a7869240513a2815697304a7968543210a4213068579a7896420531a7986453201a2851967340a5798310642a5978364102a4879062513a5987634120a4897602531a4987653021⟩) (.leaf ⟨[386,321,161,82,76,52,42,25,7],387,387,[[2052,4352,1536,1537,1538,1544,1552,1568,1600,1664],[52,514,136,4160,3072],[640,1280,6144,644,648,704,1296,1312],[1025,2050,4100,192,768,776,784,800],[321,4098,132,520,2064,1056],[161,1026,516,264,4112,2112],[76,528,288,5120,656],[544,1152,2304,608,1156,1160,1168],[7,4104,272,1088,2560,1120,1216],[4097,2056,144,96,772,1284,1540,1792],[42,2049,260,1040,576,4224],[25,386,1028,2080,4608],[82,513,1032,4128,2176,1288]],0x0⟩))
private def part132 : BTree Row := (.node (.leaf ⟨[608,336,196,42,25,7],609,609,[[7,608,264,2176,5120],[25,196,514,1280,6144],[42,336,129,4608,3072],[65,12,48,1152,4352,2560],[33,20,72,4224,2304,1536],[257,4098,2052,1040,640],[66,1028,2056,528,4128,384],[2050,4100,136,1056,768],[1026,260,520,4112,2080],[2049,258,516,1032,160,4160],[1025,130,4104,2064,288],[4097,36,144,2112],[513,18,1088]],0x531704286a95371046a289432a1506987439a517082643a2159806743a9518270676a985432105731064a298423a1056978493a57108624a3219580767a6984532014a39581276042a310975684a2319075867a96842053149a357861024a935876120285a163097428a516973042a851967340598a731064259a8736410248a970625135a9876341204a8976025314a987653021a2103659487a1093542876a2143659087a0294365817a2094635871a2413608597a0924381657a1903587426a2904687351⟩) (.leaf ⟨[608,321,161,82,76,52,42,25,7],609,609,[[42,513,260,4112,3072],[25,608,258,132,5120],[1152,6144,1154,1156,1160,1168,1216,1408,1664],[4160,2176,1280,1282,1284,1288,1296,1312,1792],[2050,192,4352,1536,1537,1540,1544,1552],[4098,2052,136,1088,768],[7,4104,2064,1056,640,896],[52,2049,1026,520,384],[82,161,1032,2304,4608],[4097,130,516,1040,288,2112],[76,1025,272,4224,2560],[321,1028,2056,528,4128],[514,4100,264,144,2080,1538]],0xa8790613425a8790631245a8790642135a8790624315a8976013245a8976031425a8976024135a8976042315⟩))
private def part133 : BTree Row := (.node (.leaf ⟨[672,336,196,42,25,7],673,673,[[7,336,672,2056,5120],[42,196,1536,6144,1552,1792],[25,130,2052,1056,4608,1312],[129,514,72,48,4352,3072],[33,66,1028,520,4112,2304],[65,18,260,1032,4128,2560],[36,4104,2064,1152,768],[513,4100,264,144,2080,1088],[1025,4098,20,576,384],[257,1026,516,2112,4224],[4097,258,12,1040,96,2176],[2050,136,528,4160,1280],[2049,288]],0x4371056a28976a8924051343a1259806743a5918270676a895432104730165a2987a6984205314a3219580767a6984532014a3958127602a41390758678a6924051328a1569730479a6854321024a310975687a8964205317a9864532012a8519673405a89731064259a7836410248a790625135a9876341204a8976025314a987653021a7698420531a4321659087a6789251403a7698521430⟩) (.leaf ⟨[642,321,161,82,76,52,42,25,7],643,643,[[52,642,4097,264,1088],[384,1536,6144,1537,1540,1544,1552,1568,1600],[4160,1280,2560,1282,1284,1288,1296,1312,1408],[2176,768,5120,772,776,784,800],[1152,2304,4608,1156,1160,1168,1216],[76,2050,528,1056,4352],[161,4098,260,520,1040,2112],[25,1026,2052,288,576,4224],[42,513,4100,272,192,3072],[82,2049,516,1032,4128],[321,1028,2056,144,544],[1025,258,132,4104,2064,96],[7,136,4112,2080,1792]],0x9a876543210⟩))
private def part134 : BTree Row := (.node (.leaf ⟨[388,336,168,98,25,7],389,389,[[25,98,388,2560,5120],[7,168,336,1536,6144],[258,36,72,144,4608,3072],[129,514,1028,2064,4352],[65,130,2052,4104,544,1280],[513,18,4100,1032,2080,192],[257,4098,12,1040,576,2176],[33,2050,20,4160,1152,768],[1026,68,4128,640,2304],[4097,516,2056,288,1088],[1025,10,528,2112,4224],[2049,520,4112,1056],[264,48]],0x65024a391876520a493187654a023981765a42093817654a390287165a493208716543a98702165a9438720165a987432102a1630578492a1657308942a1567893042a1589673402a6103758492a6175038942a5176983042a5198763402a5716309842a6715890342a8915674302a7561039842a7651980342a9851764302a6789150432a8967154032a7698510432a987651403a2163057849a2165730894a2156789304a2158967340a2610375849a2617503894a2517698304a2519876340a2571630984a2671589034a2891567430a2756103984a2765198034a2985176430a2678915043a2896715403a2769851043a2987651403⟩) (.leaf ⟨[644,386,161,82,76,52,42,25,7],645,645,[[644,1280,6144,1281,1288,1296,1312,1344],[2052,4160,1536,1537,1544,1552,1568,1792],[25,1026,4100,192,2304,1538],[82,161,1028,4104,2560,1284],[4224,768,3072,769,776,784,800,832],[76,2049,528,288,5120],[257,2080,1152,4608,1160,1168,1216],[42,513,144,1088,4352],[7,520,4112,1056,320,2176],[1025,4098,260,136,2064,96],[386,65,2056,1040,544],[514,1032,272,4128,2112],[52,4097,2050,264,576,1600]],0x8a9760423158a976543210⟩))
private def part135 : BTree Row := (.node (.leaf ⟨[644,336,168,98,25,7],645,645,[[336,644,33,2056,5120],[25,98,1536,6144,1792],[7,168,4608,3072],[129,68,1032,48,4352,2560],[65,130,1028,520,4112,2304],[514,4100,264,1040,2080,192],[4097,10,2064,288,576,1152],[513,4098,2052,1088,384],[2050,20,72,544,4224,1280],[257,12,528,1056,4160,2176],[1025,18,4128,2112,768],[2049,1026,260,4104,144],[258,36]],0x652a041893743a17092568652a180497343a1927058643a5769810243a598761206250a4931874a3710569284a3756109826251a8970434a3912587064a3958127604a7301659284a73650198228a1439560728a195436702a8413609574a7902683152a8915674302a84601397528a640971352a9851764304a7968023512a89671540328a697401532a987651403a2163057849a2165730894a2183459607a2185934670⟩) (.leaf ⟨[322,289,193,146,76,52,42,25,7],323,323,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[42,260,80,4224,3072,772],[193,1028,520,2064,4128,776],[76,1025,272,160,2560],[2049,1040,384,4608,388,392,1104],[7,4112,1088,640,2304,648,672],[52,514,136,2112,4352,1160],[289,1026,132,2056,528,4160],[25,322,516,2080,5120,644],[4098,544,2176,1280,608,1284,1288,1296],[146,513,4100,264,1056,1120],[2050,4104,576,1152,592,1156,1184,1408],[4097,2052,1032,96,768,784,896]],0x0⟩))
private def part136 : BTree Row := (.node (.leaf ⟨[97,82,76,52,42,25,7],98,777,[[4100,2056,768,784,800,832,896,1792],[257,130,1028,528,4128,2112],[4224,2304,1536,1537,1538,1540,1544,1552,1568,1600],[640,1280,6144,1281,1282,1284,1288,1296,1312,1344],[1152,1153,1154,1156,1160,1168,1184,1216,1408,1664],[25,1026,2052,288,192,4608],[97,2050,516,4104,1040,384],[7,264,144,544,4160,3072],[82,513,132,1032,2080,4352],[76,1025,4098,272,160,2560],[2049,514,136,4112,1056,320],[52,4097,258,520,1088,2176],[42,129,260,2064,576,5120]],0xa8796420531a8794653021a8796453201a8796543210a8970246531a8972064531a8974602531a8976420531a8974653021a8976453201a8976543210a9870246531a9872064531a9874602531a9876420531a9874653021a987645320100000000109⟩) (.leaf ⟨[578,289,193,146,76,52,42,25,7],579,579,[[4104,80,2080,1152,1156,1408],[2050,4160,1536,1537,1540,1544,1552,1568,1664,1792],[4097,160,1280,2560,1282,1284,1288,1296,1344],[7,4128,768,3072,776,784,896],[76,146,544,2304,5120],[25,260,1056,6144,772,1120,1184],[2049,1040,640,4352,644,648,672,1104],[52,193,258,1032,4608],[42,1028,528,2112,384],[1026,4100,520,320,2176],[1025,516,264,2064,96,4224],[513,4098,132,2056,272,1088],[289,578,2052,136,4112,1160]],0x0⟩))
private def part137 : BTree Row := (.node (.leaf ⟨[161,82,76,52,42,25,7],162,773,[[514,260,4104,2064,1088,1089,1120,1216],[42,257,132,1040,2112,4608],[76,161,258,528,3072],[2176,4352,1536,1537,1538,1540,1544,1552,1568,1600],[4224,1280,1281,1282,1284,1288,1296,1312,1344,1792],[82,4097,264,2080,640,1664],[65,4128,1152,2560,1154,1156,1160,1168,1408],[25,130,1028,544,320,6144],[4098,2052,1032,144,288,576],[7,520,4112,1056,192,2304],[2049,516,136,272,96,5120],[1025,2050,4100,768,776,784,800,832,896],[52,513,1026,2056,4160,384]],0xa98765341200000000010e0000000010da8976543210a8976013245a8976031425a8976534120a8976543210a8976042315a89765432100000000010ca9876013245a9876031425a98765341200000000010ba98760423150000000010a⟩) (.leaf ⟨[388,322,193,146,76,52,42,25,7],389,389,[[1536,1537,1538,1540,1544,1552,1568,1600,1664,1792],[76,514,4112,288,3072],[4097,2050,1056,768,776,784,1120,1184],[193,4128,1280,2560,1288,1296],[42,388,2049,1088,4608,1104],[25,1026,4100,544,2176,608,800],[52,322,513,1152,6144,1160],[7,520,1040,96,4224,2304],[516,1032,80,2080,4352],[257,4098,1028,2056,528,160,592],[146,2052,4104,576,1312],[33,136,272,2112,5120,648],[1025,264,2064,4160,640,672]],0x8a5439762108a976543210a8543976210a8976543210⟩))
private def part138 : BTree Row := (.node (.leaf ⟨[385,82,76,52,42,25,7],386,673,[[2052,4128,1536,1537,1538,1544,1552,1600,1664,1792],[33,258,4100,2056,1040,576,704],[65,640,1280,6144,1282,1284,1288,1296,1312],[25,4098,516,288,192,3072],[1025,4224,768,770,772,776,784,800,832],[1152,2304,4608,1154,1156,1160,1168,1184,1216],[52,4097,130,1032,320,2560],[2050,132,520,272,96,5120],[82,260,4104,544,2176,1568],[76,2049,514,144,1056,4352],[7,136,528,2080,1088,1344],[42,385,1028,4112,2112,1540],[513,1026,264,2064,160,4160]],0x7a9850324167a9856342107a98654321000000000110a9876512340a9876521430a98765341200000000010fa7985032416a7985634210a7986543210⟩) (.leaf ⟨[392,322,193,146,76,52,42,25,7],393,393,[[4352,1536,1537,1538,1540,1544,1552,1600,1664],[193,4104,2064,800,1312,1568,1792],[33,2050,516,80,5120,772],[146,1028,520,96,6144,1284],[52,322,1025,4224,2560],[4100,2056,544,1280,608,672,1281,1296],[4098,2052,1056,768,769,784,1120,1184],[7,392,1040,2080,576],[25,288,4160,640,3072,644],[42,4097,528,1152,2304,592,1156],[257,514,132,1032,4112,2112],[76,513,1026,272,4128,2176],[2049,260,160,1088,4608,1104]],0x8a976543210a8976543210⟩))
private def part139 : BTree Row := (.node (.leaf ⟨[386,82,76,52,42,25,7],387,387,[[257,2056,1536,1538,1540,1552,1664],[82,129,2052,4128,776,1288,1544,1792],[76,4097,160,1280,2560,1296],[52,386,1025,2112,4608],[288,1088,640,6144,644,648,656],[42,65,4224,768,3072,772,784],[132,1032,528,4352],[7,520,272,1056,4160,2176],[514,4112,2080,320,1152,1156,1160],[25,2050,260,544,192,5120],[513,4098,1028,136,2064,96,1284],[33,1026,516,4104,144,2304],[2049,4100,264,1040,576,1168]],0x87a9062431587a9604231587a965432108a7906243158a7960423158a7965432108a9706243158a9760423158a9765432107a9850324167a9856342107a986543210a8790624315a8796042315a8796543210a8970624315a8976042315a8976543210a7985032416a7985634210a7986543210⟩) (.leaf ⟨[416,322,193,146,76,52,42,25,7],417,417,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[25,322,4100,640,3072],[4098,260,136,2064,1056,772],[76,33,1040,4224,2560,1296],[52,257,1026,2176,4608],[2050,96,768,769,776,784,1120],[2049,516,1032,4112,644,1288],[4097,576,1152,2304,592,608,1156,1160],[7,520,2080,1088,4352,648,1104],[193,1028,264,528,4128],[42,513,132,272,2112,5120],[146,2056,544,4160,1280,1281,1284],[416,1025,514,2052,4104,80]],0x8a976543210a8976543210⟩))
private def part140 : BTree Row := (.node (.leaf ⟨[896,82,76,52,42,25,7],897,897,[[82,260,4128,3072],[7,160,576,1280,6144],[25,288,192,2560,5120],[42,65,2176,4352,1536],[52,513,1088,4224,2304],[76,257,2080,1152,4608],[2049,258,136,528,1056,4160],[1025,4098,264,144,544,2112],[4097,1026,132,520,2064,320],[129,2050,4100,1032,272,96],[33,514,1028,4104],[130,516,2056,1040],[896,2052,4112]],0x87a9062431587a9604231587a9651234087a9652143087a9653412087a9654321087a965432108a7906243158a7960423158a7965123408a7965214308a7965341208a7965432108a7965432108a9706243158a9760423158a9765123408a9765214308a9765341208a9765432108a9765432107a9850324167a9856342107a986543210⟩) (.leaf ⟨[592,322,193,146,76,52,42,25,7],593,593,[[272,1536,6144,1537,1538,1540,1544,1568,1664],[193,2050,4104,1280,1284,1296,1312,1792],[4098,96,768,3072,769,772,776,896],[42,592,2052,384,1408],[322,2049,1152,4608,1156,1160,1184],[25,4100,1056,640,2304,1120],[52,1025,520,4160,2176,1281],[7,2056,288,5120,800],[76,257,1026,2064,544,4224],[146,513,1028,264,4128],[4097,516,1032,160,2112,1288],[33,260,136,4112,1088,2560],[514,132,1040,2080,4352]],0x8a976543210a8976512340a8976512340a8976512340⟩))
private def part141 : BTree Row := (.node (.leaf ⟨[193,146,76,52,42,25,7],194,773,[[7,768,776,784,800,832,896,1792],[52,4097,66,264,640,3072],[33,4100,136,1088,2560,1090,1104,1344],[2176,4352,1536,1537,1538,1540,1544,1552,1568,1600],[2112,1280,4608,1281,1282,1284,1288,1296,1312,1408],[42,1025,516,80,384,6144],[25,514,132,2080,320,5120],[146,513,1028,2056,288,4160],[257,2050,4112,96,1152,1156,1160,1664],[4098,260,1032,2064,160,576],[4104,528,1056,2304,1057,1120,1184],[193,258,2052,520,1040,4128],[76,2049,1026,272,544,4224]],0xa98675341200000000011500000000114a8967534120a8967521430a8967534120a8976543210a8976512340a8976543210a8976543210a9867534120a9867521430a986753412000000000113a98765123400000000011200000000111⟩) (.leaf ⟨[608,322,193,146,76,52,42,25,7],609,609,[[25,608,1026,384,6144],[4100,160,2304,1536,1537,1538,1544,1552],[2052,4128,1088,768,769,776,784,896],[4098,1280,2560,1281,1284,1288,1296,1312,1408],[322,2049,1152,4608,1156,1160,1184],[76,1040,2080,640,4352],[146,4097,260,520,3072],[52,1025,514,264,4160,2176],[193,516,1032,4112,772],[42,513,1028,272,2112,4224],[257,132,2056,528,1056],[7,136,2064,288,5120],[33,2050,4104,80,1540,1664,1792]],0x9a8765432108a976543210a8967521430a8967534120⟩))
private def part142 : BTree Row := (.node (.leaf ⟨[289,146,76,52,42,25,7],290,705,[[2176,1536,1537,1538,1540,1544,1552,1568,1600,1792],[7,4104,528,2112,384,1408],[513,160,1280,6144,1282,1284,1288,1296,1344],[76,2049,514,272,1056,4224],[4098,2064,320,1152,1153,1156,1160,1184,1664],[260,2056,1088,4608,1089,1090,1104,1120,1216],[146,1025,4100,264,96,2560],[25,1026,2052,544,192,4352],[65,4128,768,3072,770,772,776,784,896],[289,2050,516,136,1040,4160],[52,4097,66,1032,640,2304],[258,132,520,80,2080,5120],[42,129,1028,4112,576,832]],0x118a9867024135a9768420531a9768435021a9867534120a9876042315a9786402351a97864532010000000011700000000116a9768420531a9768435021a9786402351a9786453201⟩) (.leaf ⟨[644,322,193,146,76,52,42,25,7],645,645,[[25,322,644,4128,3072],[2052,4224,1536,1537,1538,1544,1552,1568,1600],[4160,1280,2560,1281,1284,1288,1296,1312,1408],[2176,768,5120,769,776,784,800],[193,520,2064,1056,4352],[42,257,1040,2112,4608],[52,2049,4098,1032,576,384],[76,4097,2050,272,544,1152],[1025,4100,2056,528,288],[146,513,264,2080,1088],[33,1026,260,4104,80],[514,1028,136,4112,96,2304],[7,160,6144,1792]],0x98a6753412098a675341209a8765432109a8765432108a976543210⟩))
private def part143 : BTree Row := (.node (.leaf ⟨[321,146,76,52,42,25,7],322,773,[[7,4160,2176,768,776,784,800,1792],[129,260,4104,544,1088,1090,1104],[513,4128,2112,1280,1282,1284,1288,1296,1408],[2050,4352,1536,1537,1540,1544,1552,1568,1600,1664],[25,4098,132,288,576,3072],[258,4112,1152,2560,1153,1156,1160,1184,1216],[42,1028,80,640,6144,896],[76,2049,514,272,160,5120],[52,321,1026,2056,4224,1538],[33,4100,1032,528,192,2304],[146,1025,2052,264,96,4608],[66,520,1040,2080,384],[4097,516,136,2064,1056,1120,1312]],0x8a9765432100000000012200000000121000000001200000000011fa98765123400000000011e0000000011d0000000011ca98765123400000000011ba89765432100000000011aa987651234000000000119⟩) (.leaf ⟨[648,322,193,146,76,52,42,25,7],649,649,[[52,322,648,4097,3072],[2056,4224,1536,1537,1538,1540,1552,1568,1600,1792],[4160,1280,2560,1281,1284,1288,1296,1312,1408],[2176,768,5120,769,772,784,800],[25,2052,1056,576,4352],[7,1040,288,2112,4608],[193,1028,272,544,6144],[42,4100,528,1152,2304],[76,1025,514,2064,4128,384],[146,513,260,4104,2080,1088],[33,1026,516,264,4112],[2049,4098,132,1032,96],[257,2050,80,160]],0x98a6752143089a675341209a8765432108a9765123408a976543210⟩))
private def part144 : BTree Row := (.node (.leaf ⟨[322,146,76,52,42,25,7],323,645,[[2176,1536,1537,1538,1540,1544,1552,1568,1600,1792],[1025,4100,136,80,544,2304],[4098,2056,576,1280,1281,1284,1296,1312,1408],[76,146,513,1056,4352],[1088,768,6144,769,772,776,800,896,1104],[42,65,2052,1040,384,4608],[52,257,2050,640,5120,648,704],[7,264,4128,192,2560,1288],[33,1026,132,4104,528,2112,784],[129,516,1032,272,2080,4160],[2049,4112,288,1152,1156,1160,1216,1664],[25,514,260,96,4224,3072],[322,4097,1028,520,2064,160]],0x8a9670314258a9675341208a9760423158a9765432107a986453201a896703142500000000125a8967534120a897604231500000000124a8976543210a7986453201a9867031425a987604231500000000123a9867534120⟩) (.leaf ⟨[577,448,289,146,76,52,42,25,7],578,578,[[448,4100,1536,1538,1544,1552,1568],[146,577,2052,1032,4128,1288],[4098,80,1152,2304,1153,1156,1160,1184,1664],[76,289,4608,3072],[2050,272,640,5120,644,648,672],[4104,96,2176,1280,1282,1284,1296,1792],[2049,1088,4224,768,772,776,1090,1104,1120],[42,129,1028,528,6144,784],[52,1025,514,2056,4160,770],[25,66,132,1056,4352,2560],[7,264,1040,544,2112],[4097,1026,260,520,2064,160],[258,516,136,4112,2080,1540]],0x0⟩))
private def part145 : BTree Row := (.node (.leaf ⟨[448,146,76,52,42,25,7],449,449,[[448,1536,6144,1537,1538,1540,1544,1552,1568],[42,4097,2064,1600,1664,1792],[576,4224,1280,1281,1282,1284,1288,1296,1312],[2176,768,5120,769,770,772,776,784,800],[25,66,132,288,4608,3072],[7,2056,80,544,1152,4352],[146,65,1028,264,4128,2560],[2049,514,4100,160,1088],[76,257,2050,4112,1056,640],[33,1026,2052,520,272,4160],[52,513,258,1032,2112],[1025,4098,260,136,528,2080],[129,516,4104,1040,96,2304]],0x8a9670314258a9675214308a9675341208a9675341208a9760132458a9765123408a9765432108a9765432108a976543210a8967031425a8967521430a8967534120a8967534120a8976013245a8976512340a8976543210a8976543210a8976543210⟩) (.leaf ⟨[644,577,289,146,76,52,42,25,7],645,645,[[289,644,2050,4112],[146,520,96,2304,5120],[2049,192,1536,1538,1544,1552,1568,1792],[4128,1280,2560,1282,1284,1288,1296,1344,1408],[1152,768,6144,770,784,1153,1160,1184,1216],[4100,264,1088,2176,776,1090,1104,1120],[42,129,2052,1040,320,4608],[76,4097,1026,2064,544,384],[25,514,1028,160,2112,4352],[52,577,258,1032,4224],[1025,66,4104,272,2080],[7,136,528,4160,3072],[4098,260,2056,80,1056]],0x0⟩))
private def part146 : BTree Row := (.node (.leaf ⟨[769,146,76,52,42,25,7],770,770,[[76,146,769,4128,3072],[42,132,320,2560,5120],[2050,4352,1536,1540,1544,1552,1568,1600,1664],[2049,1280,4608,1282,1284,1288,1296,1312,1344,1408],[52,1025,4160,640,2304],[25,288,576,1152,6144],[7,4104,2064,544,1088,384],[4098,260,520,1056,192],[258,4100,1032,528,96,2176],[33,516,264,1040,2112,4224],[65,1026,2052,272,160,1538],[4097,514,1028,136,80,2080],[129,66,2056,4112]],0x8a9765432108a9670241358a9675214308a9675341208a9675341208a9760423158a9765123408a9765432108a9765432108a976543210⟩) (.leaf ⟨[578,388,321,146,76,52,42,25,7],579,579,[[25,388,578,4128,3072],[4097,2112,1536,1540,1544,1552,1568,1664,1792],[321,1026,2064,640,648,672],[513,96,1280,6144,641,1282,1288,1296],[4098,2052,1152,768,776,784,1153,1184,1216],[146,2049,4100,520,1056,1120,1312],[7,4104,1040,544,2176,800,1104],[42,1025,272,4224,1537],[52,1032,192,2304,4608],[76,129,2050,528,288,5120],[1028,2056,80,160,4352],[33,264,4112,1088,2560],[258,516,136,2080,4160,1160]],0x8a976543210⟩))
private def part147 : BTree Row := (.node (.leaf ⟨[770,146,76,52,42,25,7],771,771,[[76,770,2049,1040,4224],[2080,4352,1536,1540,1544,1552,1600,1664],[33,4100,1280,2560,1288,1296,1344,1408],[146,576,2304,5120],[52,1025,320,2176,4608],[25,4098,260,1056,2112,640],[42,257,2052,528,4160,1152],[7,4104,2064,544,1088,384],[513,1026,2056,4112,288,192],[129,2050,516,1032,272,96],[65,132,520,4128,3072],[4097,1028,264,80,160],[66,136,6144,1284]],0x98a7604231598a765432109a8760423159a8765432108a9765432108a9670314258a9670314258a9675341208a9675341208a9760423158a9765123408a9765432108a9765432107a986453201⟩) (.leaf ⟨[592,388,321,146,76,52,42,25,7],593,593,[[388,513,66,4104,3072],[2064,4128,1536,1537,1538,1540,1544,1664,1792],[42,129,1040,2560],[2052,4160,640,1280,641,1282,1288,1296,1312],[2049,4112,768,770,776,1120,1184,1216],[4098,544,2112,1152,800,1153,1160],[52,4097,1026,520,2304,648],[7,1032,272,2080,192,4608],[25,258,96,2176,5120],[76,1025,514,288,4224],[592,1028,264,160,6144],[146,33,516,2056,1088,4352],[321,2050,4100,136,1056,1568]],0x9a8765432108a976543210a8967024135⟩))
private def part148 : BTree Row := (.node (.leaf ⟨[832,146,76,52,42,25,7],833,833,[[146,832,1025,2052,4104],[7,96,1152,6144,1408,1664],[25,258,544,2176,5120],[42,1028,272,4224,2560],[52,2049,192,4352,1536],[76,129,1056,2304,4608],[257,4098,520,2064,160,1088],[2080,4160,640,1280],[513,1026,4100,2112,384],[4097,2050,132,1032,528,288],[65,514,136,4112,3072],[33,66,516,264,1040],[260,2056,80,4128]],0x98a7601324598a7651234098a6752143098a6753412098a7654321098a765432109a8760132459a8765123409a8675214309a8675341209a8765432109a8765432108a9765432108a9670241358a9675214308a9675341208a9675341208a9760132458a9765123408a9765432108a9765432108a976543210⟩) (.leaf ⟨[578,416,321,146,76,52,42,25,7],579,579,[[25,416,578,4100,3072],[258,2112,1536,1537,1540,1544,1552,1568,1664],[146,513,2052,4128],[33,4160,2176,1280,1282,1284,1288,1296,1792],[76,528,1056,6144,784],[4097,2050,136,1088,768,772,1104,1120],[4098,544,1152,2304,1153,1156,1160,1216],[52,129,1032,4352,2560],[7,520,80,2080,5120,648,776],[1025,516,264,2064,96,4224],[42,260,1040,192,4608],[2049,1026,132,4104,272,644],[321,1028,2056,4112,640]],0x8a976543210a8967534120⟩))
private def part149 : BTree Row := (.node (.leaf ⟨[322,193,76,52,42,25,7],323,673,[[514,2112,4224,1280,1281,1284,1288,1296,1312],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[4098,1040,2176,768,769,772,776,800,1104],[52,193,520,2304,5120],[7,264,2064,1056,4608,1120,1184],[257,4128,1152,2560,1154,1156,1160,1168],[76,2049,4112,544,384,1408],[42,4100,80,640,3072,896],[25,1026,2052,160,576,4352],[322,4097,516,1032,144,2080],[33,2050,132,4104,272,1088,784],[513,18,1028,136,288,4160],[1025,130,260,2056,528,96]],0x7a8964532017a9865432100000000012e0000000012d0000000012c0000000012b0000000012aa978645320100000000129a7896453201a7986543210a9786453201000000001280000000012700000000126⟩) (.leaf ⟨[592,392,322,193,76,52,42,25,7],593,593,[[7,392,592,4128,3072],[52,2112,1536,1537,1538,1544,1664,1792],[25,2050,260,544,5120,672],[193,4100,1040,288,2560],[4097,2052,144,1056,1120,1312,1568],[33,130,1028,2056,272,4160,1540],[76,513,1026,4112,2080,769,1154],[257,4104,2064,96,640,642,644,1281],[42,1025,132,2304,4608],[322,516,1032,160,6144],[2049,514,1152,4352,1156,1168,1184],[4098,520,2176,1280,1284,1296],[18,1088,4224,768,772,800]],0x7a8964532017a986543210⟩))
private def part150 : BTree Row := (.node (.leaf ⟨[352,193,76,52,42,25,7],353,657,[[25,130,260,2080,1088,4608],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[4128,576,2176,1280,1281,1282,1284,1288,1296],[2049,514,4112,1152,1156,1160,1184,1408],[160,2112,768,5120,769,770,772,776,784],[4097,66,132,264,1040,2560],[52,513,258,136,4160,3072],[352,1026,4100,2056,528,1154],[33,18,1028,4104,384,896],[7,1032,2064,640,4352,672],[193,4098,2052,520,272,1056],[76,257,2050,144,544,1168],[42,1025,516,80,4224,2304]],0x7a9864023517a9864532017a9864532017a986543210a9876512340a98765123400000000013200000000131a7986402351a7986453201a7986453201a7986543210a9876512340a9876512340000000001300000000012f⟩) (.leaf ⟨[642,392,322,193,76,52,42,25,7],643,643,[[52,642,4097,3072],[392,2050,4112,1536,1537,1540,1568,1600],[193,2056,768,5120,772,784,800],[18,2080,4224,1280,1281,1284,1792],[322,2049,1152,4608,1156,1168,1184],[7,1032,80,4128,2304,1544],[42,1025,516,2176,4352],[76,1040,544,6144,1296],[257,4100,528,160,2112,1552],[25,4098,132,288,1088,2560],[2052,144,1056,576,1312],[33,1026,260,520,2064,4160],[513,1028,4104,272,96]],0x9a7864532019a8765432107a8964532017a986543210a5320986741⟩))
private def part151 : BTree Row := (.node (.leaf ⟨[386,193,76,52,42,25,7],387,673,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[4098,2112,640,1280,1281,1284,1288,1296,1312],[257,66,1028,520,2064,160],[2050,144,768,5120,769,772,776,800,832],[42,193,4100,272,3072,784],[18,2080,320,1152,4608,1156],[52,513,2056,1088,4224,1344],[76,386,1025,4112,544],[7,264,1056,4160,2560,1184],[2049,514,260,4104,1040,96,1168],[33,2052,136,528,4352,1160],[25,1026,132,4128,576,2304],[4097,516,1032,80,288,2176]],0x8a9765432108a9765123408a9765432107a9864532017a98654321000000000136000000001350000000013400000000133a8976543210a8976512340a8976543210a7986453201a7986543210⟩) (.leaf ⟨[644,392,322,193,76,52,42,25,7],645,645,[[25,322,644,4128,3072],[193,4098,1280,2560,1284,1296,1312],[52,392,2050,576,5120],[7,144,96,2304,4608,1168],[4100,2112,1536,1537,1538,1544,1552,1568,1792],[76,4097,1026,2176,768,784,800],[1025,130,528,2080,4352],[42,513,260,1040,6144],[33,2056,4112,1152],[257,514,4104,2064,1056,1184],[18,1032,544,4160],[2049,1028,520,80,288,4224],[2052,272,160,1088,1600]],0x9a7864532019a8765432109a7864532019a8765432107a8964532017a986543210a9786453201⟩))
private def part152 : BTree Row := (.node (.leaf ⟨[388,193,76,52,42,25,7],389,389,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[42,388,1025,80,2560],[130,2052,1280,4608,1281,1288,1296,1312,1344],[4224,768,3072,769,770,776,784,800,832],[25,66,4100,160,2304,672,1184],[52,193,514,264,5120],[257,1032,528,4128,2112,1160],[76,513,1026,4112,2080,1282],[7,136,2064,544,1088,4352],[258,516,4104,1040,96,2176],[33,2050,1028,272,4160,640,648],[4097,18,2056,288,576,1152],[2049,4098,520,144,1056,320]],0x8a9765123408a9765432108a9765432108a9765123408a9765432107a9864532017a986543210a8976512340a8976543210a8976543210a8976512340a8976543210a7986453201a7986543210⟩) (.leaf ⟨[276,193,164,146,112,76,42,25,7],277,290,[[2049,4352,1536,1538,1540,1544,1552,1568,1600,1664],[42,513,1028,2064,320,4224],[193,1026,516,2056,4112,288],[76,33,2050,1040,384,4608],[276,66,1032,544,2176,545],[112,4097,514,1152,770,1160],[164,258,4104,528,3072,322],[7,520,1056,4160,2304,648],[4100,1280,2560,1281,1282,1288,1312,1344,1408],[146,768,6144,769,776,800,832,1792],[25,2052,4128,1088,640,896,1090],[257,136,2080,576,5120,578],[1025,4098,264,2112,392,1057,1537]],0x1a9⟩))
private def part153 : BTree Row := (.node (.leaf ⟨[416,193,76,52,42,25,7],417,417,[[2064,4128,1536,1537,1538,1540,1544,1600,1664,1792],[25,66,4100,544,2304,1568],[132,768,5120,769,770,776,784,832],[4224,1280,2560,1281,1282,1284,1288,1296,1344],[76,33,258,144,4608,3072],[52,2049,1026,136,576,4352],[7,4104,528,2080,320,1152],[42,4097,2052,272,1088,640],[193,514,260,1032,6144],[513,4098,1028,264,80,2176],[257,18,520,1056,2112],[416,2050,1040,4160,1552],[1025,130,516,2056,4112,96,772]],0x8a9765123408a9765123408a9765432108a9765432108a9765432108a9765123408a9765432107a9864532017a986543210a8976512340a8976512340a8976543210a8976543210a8976543210a8976512340a8976543210a7986453201a7986543210⟩) (.leaf ⟨[289,276,164,146,112,76,42,25,7],290,578,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[258,2064,1152,4608,1153,1160,1216],[112,4098,1028,640,2304,641,648],[129,66,2052,264,4112,1056,578],[25,2050,576,5120,704,832],[7,520,1040,4160,2176,776],[164,4097,528,1280,1282,1288,1344],[76,289,1026,4224,2560],[42,276,513,192,3072],[65,514,2056,4128,384,1408],[516,136,2080,1088,4352,1089,1090],[146,2049,4100,1032,544,320],[1025,4104,2112,768,770,896]],0x1aaa9245318076a9138425067a9786453201⟩))
private def part154 : BTree Row := (.node (.leaf ⟨[769,193,76,52,42,25,7],770,770,[[42,769,80,4224,3072],[52,193,258,2056,5120],[76,4098,2080,1152,1408,1664],[2176,4352,1536,1538,1540,1544,1552,1568,1600],[2049,1280,4608,1282,1284,1288,1296,1312,1344],[7,1040,4128,640,2304],[1025,2050,4104,528,96,384],[25,1026,132,288,576,6144],[4097,514,2052,272,160,1088],[4100,520,144,1056,320],[130,260,1032,4112,544,2112],[33,18,1028,264,4160,2560],[66,516,136,2064]],0x8a9765432108a9765123408a9765123408a9765432108a9765432108a9765432108a9765123408a9765432107a9864532017a986543210⟩) (.leaf ⟨[545,276,164,146,112,76,42,25,7],546,546,[[76,146,545,2304,5120],[257,1536,6144,1538,1540,1544,1552,1600,1664],[164,65,4112,768,3072,770,776],[2052,1280,1281,1282,1288,1312,1344,1408,1792],[2056,528,4128,1088,384,1089,1090],[66,2064,288,1152,4608,1153,1160],[42,2049,192,4352,704,1216],[7,1032,2080,4160,640,896],[4097,2050,516,136,1040,320],[112,1026,264,4224,2560],[25,4098,1028,576,2176,832],[1025,258,4100,520,2112,648],[276,129,514,4104,1056,578]],0x0⟩))
private def part155 : BTree Row := (.node (.leaf ⟨[770,193,76,52,42,25,7],771,771,[[52,193,770,4104,3072],[33,66,2064,384,5120],[25,2080,4160,1152,1408,1664],[4097,2176,1536,1540,1544,1552,1568,1600],[2050,132,1280,4608,1288,1296,1312,1344],[42,1025,4112,640,2304],[76,2049,1026,528,288,4224],[7,136,1040,544,320,6144],[4098,2052,520,272,160,1088],[257,4100,2056,144,1056,576],[130,516,1032,2112,4352],[1028,264,80,4128,2560],[513,18,260,96,1284]],0x98a765432109a8765432108a9765432108a9765123408a9765123408a9765432108a9765432108a9765432108a9765123407a9864532017a9864532017a986543210⟩) (.leaf ⟨[577,276,164,146,112,76,42,25,7],578,578,[[42,276,577,4224,3072],[112,2049,768,5120,770,776,896],[4097,2304,1536,1538,1540,1544,1552,1568,1664],[2052,1280,4608,1281,1282,1288,1312,1344,1408],[2050,520,1152,4352,1153,1216],[25,164,1026,320,6144],[146,257,1032,544,2112],[7,2056,528,1056,4160,384],[76,4098,1040,2080,640],[514,264,4128,1088,2176],[33,258,1028,136,4112,2560],[1025,516,4104,2064,288,192],[129,66,4100,800,1792]],0x9a8071452369a8701234569a876543210a9807145236⟩))
private def part156 : BTree Row := (.node (.leaf ⟨[772,193,76,52,42,25,7],773,773,[[42,193,772,4112,3072],[76,4097,2080,1152,1408,1664],[7,2176,4352,1536,1544,1568,1600],[18,4224,1280,2560,1288,1312,1344],[25,96,640,2304,5120],[52,1026,2112,384,4608],[514,136,1040,288,6144],[1025,4100,2056,528,160,320],[2049,130,4104,272,544,1088],[258,1028,144,4128,576],[257,2050,132,520,1056,4160],[513,66,1032,2064],[33,4098,2052,264,80]],0x98a7651234098a7654321098a765432109a8765123409a8765432109a8765432108a9765432108a9765123408a9765123408a9765432108a9765432108a9765432108a9765123408a9765432107a9864532017a986543210⟩) (.leaf ⟨[769,276,164,146,112,76,42,25,7],770,770,[[42,769,4112,192,3072],[276,4097,66,136,2560],[2064,1280,4608,1282,1288,1312,1344,1408],[2049,4352,1536,1538,1540,1544,1552,1568,1600,1664],[76,146,1025,544,2304],[25,164,514,1088,6144],[7,112,4104,1152],[1026,2056,4128,320,640],[33,2050,4100,1032,576,384],[258,516,1056,4160,2176],[1028,528,288,2112,4224],[65,4098,264,1040,2080],[129,2052,520,5120]],0x9a8603412579a8071452369a8675214309a8701234569a8765432109a876543210⟩))
private def part157 : BTree Row := (.node (.leaf ⟨[800,193,76,52,42,25,7],801,801,[[193,800,4098,3072],[76,33,18,1152,6144,1408,1664],[7,4104,528,1088,2176,1344],[25,66,2052,384,5120],[42,1040,2112,640,4352],[52,1026,576,4224,2304],[1025,2050,516,144,320],[130,4100,272,2080,1536,1600],[257,514,132,1032,80,4128],[2049,258,1028,136,96,4608],[520,2064,160,4160,1280],[4097,264,1056,2560],[513,260,2056,4112]],0x98a7651234098a7651234098a7654321098a7654321098a765432109a8765123409a8765123409a8765432109a8765432109a8765432108a9765432108a9765123408a9765123408a9765432108a9765432107a9860423157a9864023517a9864532017a9864532017a986543210⟩) (.leaf ⟨[322,289,164,146,112,76,42,25,7],323,323,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[2056,4128,640,1280,641,704,1284,1296],[25,4100,1056,2112,384,896],[4098,2080,1152,768,772,776,784,1153,1216],[76,146,289,4608,3072],[164,322,1025,2560],[7,2064,544,4160,392,1160,1288,1408],[65,2052,520,1040,4352,648],[112,516,1032,4224,2304],[42,2049,260,528,192,5120],[129,2050,1028,264,4112,576],[513,1026,4104,272,2176],[4097,514,20,136,1088]],0x8a7945630128a976543210a8794563012a8976543210⟩))
private def part158 : BTree Row := (.node (.leaf ⟨[832,193,76,52,42,25,7],833,833,[[42,832,4100,2064],[52,193,258,2560,5120],[7,96,1152,6144,1408,1664],[25,1026,260,544,4160,2176],[76,33,130,1040,2304,4608],[4097,264,144,2080,1536],[257,2050,4104,1056,640],[514,2056,4112,160,1280],[1025,132,528,4128,2112],[2049,66,1032,272,4224],[513,18,1028,136,288],[4098,2052,520,1088,384],[516,80,4352,3072]],0x98a7654321098a7651234098a7651234098a7654321098a7654321098a765432109a8765432109a8765123409a8765123409a8765432109a8765432109a8765432108a9765432108a9765123408a9765123408a9765432108a9765432108a9765432108a9765123408a9765432107a9864532017a986543210⟩) (.leaf ⟨[448,289,164,146,112,76,42,25,7],449,449,[[4100,2304,1536,1537,1538,1544,1552,1568,1600,1664],[25,4098,2176,772,1284,1540,1792],[76,146,289,2560,5120],[7,264,528,4224,3072],[129,66,260,2064,1056,4608],[164,2049,1026,4160,768,776,784],[42,513,1028,2112,4352,641],[2052,272,4128,1088,640,648,1089,1090],[20,1032,576,577,578,1160,1288],[448,2050,4104,1040,544],[65,514,2056,4112,1152,770],[112,1025,258,520,6144,1153],[4097,516,136,2080,1280,1282,1296]],0x8a976543210a8976543210⟩))
private def part159 : BTree Row := (.node (.leaf ⟨[896,193,76,52,42,25,7],897,897,[[42,896,4112,3072],[52,193,514,1280,6144],[7,136,272,96,2560,5120],[25,66,132,2080,4352,1536],[76,33,1026,144,2304,4608],[4098,1040,544,320,2176],[2050,528,288,1088,4224],[258,520,2064,4160,1152],[1025,130,516,264,4128,2112],[2049,18,260,4104,1056,576],[4097,2052,1032,80,160],[257,1028,2056],[513,4100]],0x98a7654321098a7654321098a7651234098a7651234098a7654321098a7654321098a765432109a8765432109a8765432109a8765123409a8765123409a8765432109a8765432109a8765432108a9765432108a9765123408a9765123408a9765432108a9765432108a9765432108a9765123408a9765432107a9864532017a986543210⟩) (.leaf ⟨[577,289,164,146,112,76,42,25,7],578,578,[[146,577,260,4104,3072],[129,4160,2304,1536,1538,1540,1544,1552,1568],[112,2049,768,5120,770,772,776,896],[4097,1280,2560,1282,1284,1288,1296,1344,1408],[258,2052,1152,4608,1153,1160,1216],[289,1026,4100,2056,640,1090],[42,1028,528,384,6144],[76,514,1040,4128,2176],[164,4098,1032,2064,320],[7,520,272,1056,2112,4224],[1025,2050,516,264,4112,192],[20,136,544,1088,4352],[25,66,2080,1664,1792]],0x8a976543210a4590126783a8907145236⟩))
private def part160 : BTree Row := (.node (.leaf ⟨[642,385,76,52,42,25,7],643,643,[[2050,4160,1536,1537,1540,1544,1552,1568,1792],[642,2049,4112,1280,1284,1288,1312,1344],[76,258,2064,160,4608,1282],[52,513,1026,2056,192,4352],[1025,4128,2176,768,772,776,784,832],[33,1028,4104,144,320,2560],[4098,576,1152,2304,1156,1160,1168,1184],[7,1032,80,288,4224,800],[42,65,516,1040,6144,1296],[4097,132,264,528,96,3072],[66,2052,136,272,544,5120],[385,18,4100,520,1056,2112],[25,260,2080,1088,1216,1600]],0x79a860423157a98640235179a864532017a98654321079a864532017a986543210⟩) (.leaf ⟨[578,289,164,146,112,76,42,25,7],579,579,[[578,20,264,4224,3072],[1056,768,6144,772,776,784,896],[2056,1536,1537,1540,1552,1568,1664,1792],[4097,1280,2560,1282,1284,1288,1296,1344,1408],[7,112,1152,2304,4608,1160],[76,146,1025,544,4352],[164,2049,4098,520,320,1544],[25,2050,1028,4160,384],[289,2052,4112,1088,640],[65,516,1032,272,4128,2176],[513,1026,260,4104,2064,192],[258,136,528,2080,5120],[42,129,4100,1040,2112]],0x98a603412579a8675214309a8765432108a976543210a8960341257a8970123456⟩))
private def part161 : BTree Row := (.node (.leaf ⟨[644,385,76,52,42,25,7],645,645,[[4097,2050,192,1280,1284,1288,1312,1792],[4100,136,272,1536,1537,1538,1568,1600],[42,144,576,4352,3072],[7,80,1152,2304,4608,1160,1184],[76,1025,514,4112,288,2176],[130,2056,1040,544,4160,800],[513,258,1028,4104,160,2112],[18,2052,1056,4224,768,776,832],[52,2049,520,1088,1216,1344],[25,644,2080,320,5120],[33,66,264,528,6144,1552],[385,4098,1032,2064,96,1544],[65,1026,260,4128,2560]],0x9a7865123409a7865432109a8765123409a87654321079a860132457a9864023517a9864532017a9865432107a9864532016a987534120a9786512340a9786543210⟩) (.leaf ⟨[545,392,276,146,112,76,42,25,7],546,546,[[545,258,132,1040,4160],[7,2080,576,5120,704,832],[36,1536,6144,1538,1544,1552,1600,1664,1792],[392,4100,1088,2560,1089,1090],[25,2176,1280,4608,1282,1312,1344],[4112,2112,1152,768,770,1153,1156,1184],[146,2049,520,1056,320,1060],[276,65,1026,2056,4128,640],[112,2050,516,1032,4352,644],[42,4097,192,2304,1216],[76,257,514,4224,3072],[1025,66,2052,4104,528,160,1281],[129,4098,1028,2064,288,1540]],0xa7982103654⟩))
private def part162 : BTree Row := (.node (.leaf ⟨[672,385,76,52,42,25,7],673,673,[[76,385,18,2560,5120],[25,672,1280,6144,1344],[42,513,4112,1088,2304,1216],[52,2056,4224,1536,1537,1600,1792],[7,144,4128,320,3072,832],[65,1056,2176,4608,1312],[2049,1026,136,576,4352],[33,2050,132,1040,4160,768],[4097,258,2052,1032,528,96],[514,1028,264,80,2080],[66,4100,520,272,1152],[1025,4098,260,2064,192],[130,516,4104,288,2112]],0x97a8601324597a8604231597a8601324597a860423159a7865123409a7865123409a7865432109a7865432108a9764023519a8765123409a8765432108a97645320179a860423157a9864023517a9864532017a9865432107a9864532017a986543210a8796402351a9786512340a9786543210a8796453201⟩) (.leaf ⟨[548,392,276,146,112,76,42,25,7],549,549,[[548,129,66,3072],[42,276,2049,4160,640,1664],[146,4100,1536,1537,1544,1600,1792],[25,1152,768,6144,770,1156,1184,1216],[7,4224,1280,2560,1312,1344],[76,33,1026,4112,2176,1282,1538],[65,132,1040,4128,2304,1552],[112,392,1025,2050,4608],[520,2064,160,1088,4352,1090],[4098,2052,1032,288,576,704],[4097,2056,528,1056,320],[513,258,2112,5120],[257,514,1028,4104,2080,192]],0x9a5678341209a6587342109a7856431209a876543210a5492106387a9567834120a9658734210a5983260417a7891203564⟩))
private def part163 : BTree Row := (.node (.leaf ⟨[704,385,76,52,42,25,7],705,705,[[42,704,260,4112,3072],[52,4104,1088,2560,1344],[76,385,2050,544,5120],[7,2176,1536,1544,1552,1568,1792],[25,96,1152,2304,4608],[33,1026,132,272,4160,1538],[130,1040,4128,2112,768],[258,136,6144,1537,1540],[65,514,264,2064,1056,4224],[2049,66,4100,528,160,1280],[1025,4098,2052,520,80,288],[4097,18,516,1032,2080,320],[513,1028,2056,144,4352]],0x9a7865432109a7865123409a7865123409a7865432109a7865432109a8765432109a8765123409a8765123409a8765432109a8765432107a9860423157a9864023517a9864532017a9865432107a9864532017a986543210a9786543210a9786512340a9786512340a9786543210a9786543210⟩) (.leaf ⟨[672,392,276,146,112,76,42,25,7],673,673,[[76,672,4352,3072],[7,2056,4224,1280,1312,1344],[42,276,2049,1088,4608,1216],[25,2052,768,5120,832],[112,392,1536,6144,1537,1538,1540],[146,1025,4128,576,2304],[4097,2050,132,1544,1552,1600,1792],[513,1026,4100,288,2112],[257,514,1028,2080,4160],[65,258,516,4104,2064,1152],[129,4098,528,1056,320],[33,66,520,1040,2176],[36,1032,4112,192,2560]],0x9a5678341209a5678341209a6587342109a6587342109a7856431209a7856431209a8765432109a876543210a5129460837a9567834120⟩))
private def part164 : BTree Row := (.node (.leaf ⟨[388,322,193,52,42,25,7],389,649,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[7,2056,1056,640,4352,656,1120],[42,388,2064,576,5120],[322,1025,2052,4104,528,160],[33,136,80,2304,4608,1104],[4098,516,72,1040,2080,1168,1296],[18,1032,288,4224,2560,1096],[25,1026,4100,544,2112,672,800],[193,12,4128,768,3072,784],[2049,130,1028,264,4112,96,776],[52,257,520,1088,2176],[513,2050,272,4160,1152,1160,1184],[4097,514,68,144,1280,1288,1312]],0x6a3547981026a5349781206a5439872106a7983541026a9785341206a987543210a6354798102a9867534120a6534978120a97864532010000000013800000000137a6543987210a6798354102a6978534120a6987543210⟩) (.leaf ⟨[545,416,276,146,112,76,42,25,7],546,546,[[76,146,545,4352,3072],[416,4097,1536,1538,1540,1544,1552,1600],[7,2056,576,5120,704,832],[4098,36,2176,1280,1281,1288,1344,1792],[2049,1028,4160,768,770,776,1060,1156],[42,276,1152,6144,1153,1216,1664],[4128,1088,640,2304,644,648,1089,1090],[112,257,1032,2560,1160],[25,1026,2052,192,4608,1282],[514,4100,136,2064,1056,320],[129,258,516,4104,1040,2112],[1025,66,132,520,4112,2080],[65,2050,264,528,4224]],0xa7982103654⟩))
private def part165 : BTree Row := (.node (.leaf ⟨[392,322,193,52,42,25,7],393,645,[[2080,4352,1536,1537,1538,1540,1544,1552,1600,1664],[52,257,514,1032,4160,2176],[392,33,1026,4100,80,2560],[130,2064,96,1280,4608,1281,1284],[1028,520,272,4128,1092,1156],[513,260,4104,2112,1152,1154,1168,1184],[72,144,1056,768,6144,769,772],[42,193,2052,528,5120,784],[4097,2050,12,1040,544,672,1104,1296],[322,1025,516,2056,4112,160],[25,4098,132,288,576,3072],[7,1088,640,2304,656,1096,1120],[2049,18,68,4224,800,1312,1568,1792]],0x6a7982514036a9785214306a987543210a9867521430a9867521430a97864532010000000013b0000000013a00000000139a6798251403a6978521430a6987543210⟩) (.leaf ⟨[548,416,276,146,112,76,42,25,7],549,549,[[258,4128,1536,1537,1544,1552,1600,1664],[276,65,4098,640,3072,648],[257,66,1032,4224,2560],[112,1152,768,6144,770,1153,1156,1160],[42,4097,2052,528,1088,1216,1344],[129,4100,2112,1280,1282,1288,1792],[76,513,2050,4112,1056,641,769],[146,548,1025,2056,1089,1281],[514,132,264,2064,4160,1538],[25,1028,2080,192,4352,704],[33,1026,136,2304,4608,1090],[7,520,320,2176,5120],[416,2049,4104,1040,576]],0x9a876543210a5361207489a7890123456a5983260417a7891203564⟩))
private def part166 : BTree Row := (.node (.leaf ⟨[400,322,193,52,42,25,7],401,645,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[322,513,4100,2056,1040,160],[42,193,516,4112,3072,772],[18,576,2176,1280,1281,1284,1288,1312],[7,80,640,2304,5120,648,672],[1025,132,72,528,2080,4352],[257,514,2052,136,4128,1088,1104],[130,1028,4104,544,2112,800],[25,2050,260,1056,4608,1120,1184],[52,4098,1032,768,769,1096,1160],[400,4097,1026,12,96,2560],[33,264,2064,4160,1152,776,1154,1156],[2049,68,520,288,4224,1092]],0x6a8973541026a9875341206a987543210a9867512340a98675123400000000013f0000000013e0000000013d0000000013ca6897354102a6987534120a6987543210⟩) (.leaf ⟨[577,416,276,146,112,76,42,25,7],578,578,[[416,577,2050,1028,4112],[1536,6144,1538,1540,1544,1552,1568,1664,1792],[76,146,257,1056,2560],[42,1025,132,2112,4608,1281],[25,4098,2052,544,1088,1216,1344],[112,4097,1152,768,770,1156,1160],[2049,516,4160,1280,644,1282,1288],[276,33,4104,640,3072],[7,1032,528,2176,4352],[66,264,1040,2080,4224,776],[1026,136,4128,2304,648,1090],[129,514,4100,2056,320,1153],[258,36,520,2064,192,5120]],0x9a8765432109a876543210⟩))
private def part167 : BTree Row := (.node (.leaf ⟨[580,322,193,52,42,25,7],581,897,[[42,193,4100,272,3072],[322,4097,136,528,2080,1160],[7,160,1088,2304,4608,1096,1104],[1026,132,4104,2064,96,768],[52,257,2050,1032,4160,640],[25,4098,1056,384,1120,1568],[130,1280,2560,1281,1284,1288,1296,1312],[580,33,264,1040,6144,1168],[514,12,80,288,2176,5120],[513,2056,4112,1152,1154,1156,1184,1408],[2052,4128,1536,1537,1538,1544,1552,1664,1792],[2049,1028,72,144,544,4352],[1025,18,260,520,2112,4224]],0x698a735410269a875341206a98754321000000000140a8796354102a7896345012a8796354102a5463798102a7986435021a8976534120a8976534120a5643978120⟩) (.leaf ⟨[578,416,276,146,112,76,42,25,7],579,579,[[25,416,578,4100,3072],[76,513,2080,5120,641,769],[1536,6144,1537,1540,1544,1552,1568,1664,1792],[2052,4128,640,1280,1281,1282,1288,1344],[1152,4352,2560,1153,1156,1160,1216],[42,276,1025,2176,4608],[7,1056,2112,4224,768,776],[112,4097,1026,516,136,2304],[146,257,36,520,1088],[129,2050,264,1040,544,4160],[2049,4098,132,1032,528,320],[65,258,1028,2056,4112],[33,4104,2064,192]],0x9a8765432109a8765432109a876543210a6952014837a7981023546⟩))
private def part168 : BTree Row := (.node (.leaf ⟨[584,322,193,52,42,25,7],585,585,[[2049,18,12,544,1088,384],[42,4100,80,768,3072,896],[1536,6144,1537,1538,1540,1552,1568,1664,1792],[4097,1152,2560,1154,1156,1160,1168,1184,1408],[4098,2112,640,1280,1281,1284,1288,1296,1312],[52,1025,130,2304,4608],[322,33,2052,1032,528,4224],[25,68,288,2176,5120],[584,1028,144,2080,4352],[7,136,272,1056,4160],[193,514,260,2056,1040,4128],[513,2050,132,264,4112,96],[257,1026,516,4104,2064,160]],0x987a625140398a765214309a876543210698a725140369a875214306a987543210a8796251403a7896240513a8796251403a8796251403a7986420531a8976521430a8976521430a8976521430⟩) (.leaf ⟨[388,336,289,224,146,76,42,25,7],389,389,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[42,388,1088,2560],[7,336,136,4608,3072],[513,2052,4128,1280,577,641,1282,1288],[1025,4100,2080,768,770,776,1089,1153],[25,66,544,4224,2304,1090],[289,2050,20,520,5120,648],[76,146,2049,1056,4352],[224,4097,1026,516,264,2064],[65,4098,36,1032,528,2176],[129,1028,4104,48,576,578],[258,2056,1040,4160,640],[514,4112,2112,1152,1160]],0x8a7694205318a7964532018a976543210a8769420531a8796453201a8976543210⟩))
private def part169 : BTree Row := (.node (.leaf ⟨[592,322,193,52,42,25,7],593,593,[[4097,130,12,272,96,2560],[25,2080,640,5120,896],[7,4104,1056,2176,768,1120],[42,1028,144,2112,1284,1540],[4098,2052,1280,1281,1288,1296,1312,1408,1792],[68,2064,4352,1536,1537,1538,1544,1568,1664],[1152,2304,4608,1154,1156,1160,1168,1184],[193,1026,260,2056,4112,544],[592,1025,2050,4100,264,160],[2049,516,72,1040,288,4224],[322,513,132,1032,4128],[52,257,514,136,4160,3072],[33,18,520,1088,384,6144]],0x89a765214308a9765341206a8973541026a9875341206a987543210a7698042315a6798310542a7698345012a7698543210a7986402351a8976512340a8976512340a8976512340⟩) (.leaf ⟨[289,276,193,164,146,112,76,42,25,7],290,290,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[2049,4112,768,770,776,832,896],[2080,1280,4608,1282,1288,1344,1408],[42,193,276,2560,5120],[289,66,4100,1032,2064,578,1160],[76,146,1025,544,4352],[4097,1088,640,2304,648,1090],[112,513,2050,264,1152],[1026,2052,136,4128,576,392],[258,516,4104,1040,2176,322],[7,2056,528,1056,320,4224],[4098,1028,520,2112,384],[25,164,514,4160,3072]],0x0⟩))
private def part170 : BTree Row := (.node (.leaf ⟨[642,322,193,52,42,25,7],643,643,[[52,322,1536,6144,1537,1544],[25,642,68,2304,5120],[2050,1280,4608,1281,1284,1288,1296,1312,1408],[33,2056,4224,1540,1552,1600,1792],[193,4098,768,3072,772,776,784,800],[7,1032,2064,160,576],[42,257,1028,528,4160,2176],[2049,4100,264,80,544,1152],[132,520,4112,288,1088],[260,4104,144,1056,2112,1568],[4097,516,72,1040,2080,384],[513,1026,2052,136,272,4128],[1025,18,12,96,4352,2560]],0x97a6845320198a6754321098a6754321098a675432109a7864532019a8765432109a8765432109a8765432106a8973541026a9875341206a987543210a5410987632⟩) (.leaf ⟨[577,289,276,164,146,112,76,42,25,7],578,578,[[146,577,4104,3072],[4160,1536,1538,1540,1544,1552,1568,1664,1792],[112,129,2052,768,5120,770,776],[4112,1280,2560,1282,1288,1344,1408],[276,2080,1152,4608,1153,1160,1216],[289,1026,520,6144,648,1090],[164,4097,258,1032,2064],[42,1040,2112,384,896],[76,1025,514,2176,4352],[25,2050,516,1056,320,4224],[2049,4098,1028,264,544,192],[7,2056,4128,1088,640],[66,4100,136,528,2304]],0x0⟩))
private def part171 : BTree Row := (.leaf ⟨[644,322,193,52,42,25,7],645,645,[[25,322,644,4128,3072],[4097,260,2176,1536,1538,1544,1552,1568,1600],[42,4160,1280,2560,1284,1296,1408],[193,2050,4100,768,776,784,800,1792],[52,130,1032,2112,4608,1288],[7,520,2064,1056,4224,1312],[1025,68,4104,528,160,2304],[264,4112,2080,576,1152],[257,4098,2056,144,544,1088],[513,12,1040,96,384,6144],[33,1026,2052,72,272],[2049,514,1028,136,80,4352],[18,288,5120]],0x97a684350219a78645320197a6843502198a6753412098a6753412089a675432109a7864532019a8765432109a8765432108a9765341206a89735410269a785341206a987543210a9786453201⟩)
private def part172 : BTree Row := (.leaf ⟨[648,322,193,52,42,25,7],649,649,[[52,322,648,2049,5120],[7,1280,6144,1288,1296,1312,1408,1792],[42,193,4100,768,3072],[25,4224,2304,1536,1538,1540,1568,1600],[68,1040,160,4352,2560],[1025,130,260,80,2080,4608],[1028,528,288,4160,2176],[257,18,2052,72,544,1152],[513,132,2056,272,4128,1088],[33,4098,1032,2064,576,384],[4097,1026,516,264,144,2112],[514,4104,1056],[2050,12,4112,96]],0x97a6842053197a684205319a7864532019a78645320197a6842053198a6752143089a6753412089a675432109a7864532018a9765123408a9765214309a8765432106a89735410269a785214306a987543210a7698042315a7968420531a9786453201a9786453201⟩)
private def part173 : BTree Row := (.leaf ⟨[656,322,193,52,42,25,7],657,657,[[322,656,4128,3072],[42,132,272,1536,6144,1600],[52,4160,1152,2560,1408],[193,4098,12,2064,800,1312,1568,1792],[7,72,1040,2080,384,4608],[25,1026,160,2112,4352,1538],[18,96,2176,768,5120],[33,1028,520,80,4224,2304],[257,2050,516,1032,4112],[2049,130,4100,264,1056,576],[1025,260,136,544],[513,2052,4104,288,1088],[4097,514,68,2056,1280,1296]],0x97a6840235197a6840235197a684023519a7864532019a7864532019a78645320197a6840235189a6752143089a6753412089a675432109a7864532018a9765123408a9765214308a9765341206a8973541026a9875341206a987543210a7968402351a9786453201a9786453201⟩)
private def part174 : BTree Row := (.leaf ⟨[672,322,193,52,42,25,7],673,673,[[25,322,672,4100,3072],[7,4104,96,1280,2560,1296,1408],[42,193,2052,768,5120,784],[52,1536,6144,1537,1538,1544,1600,1792],[33,130,1028,72,2064,4352,1540],[12,144,1056,2304,4608],[4098,264,528,2112,1152],[257,516,4112,1088,2176],[2049,18,260,1032,576,4224],[2056,1040,4160,384,1552],[1025,2050,132,520,80,288],[513,1026,68,136,272,4128],[4097,514,2080]],0x9a7864532019a7864532019a7864532019a78645320179a6840235179a6842053179a6843502179a684532019a7864532019a8765432109a8765432109a8765432106a8973541026a9875341206a987543210a7698240513a8697354102a9786453201⟩)
private def part175 : BTree Row := (.leaf ⟨[164,146,112,76,42,25,7],165,777,[[7,4104,768,3072,784,800,832,896],[112,129,514,260,2056,5120],[4097,1280,1282,1284,1288,1296,1312,1344,1408,1792],[2112,4352,1536,1537,1538,1540,1544,1552,1568,1664],[42,513,2052,1040,4160,384],[4098,20,544,1152,2304,1153,1160,1216],[164,264,528,1088,6144,1089,1090],[76,146,257,1056,2560],[25,258,2080,576,4224,1600],[33,4100,1032,2064,320,640],[2049,1026,520,272,4128,192],[1025,66,516,4112,2176,1057,1281],[65,2050,1028,136,288,4608,1044]],0xa9860341257000000001470000000014600000000145a8960341257a8907145236a8907145236a8960341257a8976543210a8976543210a8976543210a9860341257a9807145236a9807145236a986034125700000000144000000001430000000014200000000141⟩)
private def part176 : BTree Row := (.leaf ⟨[276,146,112,76,42,25,7],277,833,[[146,257,36,2056,576,5120],[513,66,1028,4104,288,2176],[7,112,384,4608,3072],[65,1026,4100,136,544,2304],[4097,514,2064,1152,1156,1160,1184,1216,1408],[25,132,2080,1088,4352,1090,1600],[2052,4112,640,1280,1281,1282,1288,1312,1344],[4160,1536,1537,1538,1540,1544,1552,1568,1664,1792],[2050,264,528,1056,192,1057,1060],[42,2049,516,1040,320,4224],[33,4098,1032,2112,768,896],[76,129,258,4128,2560,1153],[276,1025,520,160,6144,1089]],0xa9785643120a9785643120a9785643120a9785643120a9785643120000000001500000000014f0000000014e0000000014d0000000014ca9785643120a97856431200000000014b0000000014aa97856431200000000014900000000148a9548736102a9785643120a9584710362a9786453201⟩)
private def part177 : BTree Row := (.leaf ⟨[289,146,112,76,42,25,7],290,771,[[129,66,516,2056,272,1056],[4097,36,1280,2560,1282,1288,1296,1344,1408],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[76,146,289,4608,3072],[514,4112,1152,2304,1153,1156,1160,1184,1216],[112,2049,1028,4104,640,896],[25,4098,2052,544,1088,384],[7,264,1040,4128,576,2176],[513,1026,20,136,2112,4352],[42,132,2064,320,5120,832],[258,4100,1032,528,2080,192],[1025,2050,160,4160,768,772,776,784],[65,260,520,4224,1284]],0x8a9720136458a7921036548a7964532018a976543210a9786453201a9872013645a9872013645000000001550000000015400000000153a8972013645a8792103654a8796453201a8976543210a98720136450000000015200000000151a9684301752⟩)
private def part178 : BTree Row := (.leaf ⟨[292,146,112,76,42,25,7],293,770,[[7,264,1040,160,4160,2560],[320,1536,6144,1537,1538,1540,1544,1552,1568,1664],[2052,4128,192,1280,1281,1282,1288,1296,1792],[25,66,4100,1056,640,2304],[112,257,2050,516,136,5120],[514,4112,1152,1153,1156,1160,1184,1216,1408],[33,258,20,4104,576,2176,1600],[4097,1028,2080,768,770,776,784,832,896],[76,129,1026,2064,544,4352],[513,4098,1032,2112,384],[42,2049,528,1088,4224,1344],[146,292,1025,2056,4608,1089],[65,132,520,272,3072]],0x7a9810235467a8964532018a976543210a97801234560000000015d0000000015c0000000015b0000000015a00000000159a798102354600000000158a7896453201a8976543210a97801234560000000015700000000156a9583260417a9785463102⟩)
private def part179 : BTree Row := (.leaf ⟨[385,146,112,76,42,25,7],386,649,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[112,385,1026,516,2056],[33,4224,1280,2560,1282,1284,1288,1296,1344],[65,4098,1028,520,272,2080,1156],[2049,192,768,5120,770,772,776,784,800],[513,2050,20,1152,4352,1160,1184,1216],[76,146,1056,2304,4608],[7,1032,4128,320,640],[25,260,160,4160,3072,672],[4097,66,2052,136,528,288,1312],[42,1025,4100,2064,576,704,832],[258,132,4104,1040,544,2112],[514,36,264,4112,1088,2176]],0x8a9720136458a9720136458a9765432108a9765432108a9765432100000000015f0000000015ea8972013645a8972013645a8976543210a8976543210a8976543210⟩)
private def part180 : BTree Row := (.leaf ⟨[388,146,112,76,42,25,7],389,389,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[112,388,2049,520,5120],[514,2052,4224,1280,1281,1288,1296,1312,1344],[1028,4128,2176,768,769,770,776,784,832],[42,513,4100,272,192,3072],[25,1026,576,2304,704],[7,136,1056,2112,4352,648],[146,1025,516,4104,2080,320],[65,4098,2064,544,1152,800,1160],[4097,2050,36,264,528,1088,1216],[257,20,1032,160,4160,2560],[76,33,258,4112,640,1282],[129,66,2056,1040,288,4608]],0x8a9720136458a9765432108a9720136458a9720136458a9765432108a9765432108a976543210a8972013645a8976543210a8972013645a8972013645a8976543210a8976543210a8976543210⟩)
private def part181 : BTree Row := (.leaf ⟨[392,146,112,76,42,25,7],393,393,[[1536,6144,1537,1538,1540,1552,1568,1600,1664,1792],[7,112,1032,4224,2304,1544],[129,4104,1280,2560,1282,1284,1296,1312,1344],[2050,768,5120,769,772,784,800,832],[76,146,288,4608,3072],[25,66,516,1056,4352],[2049,20,544,320,1152],[42,257,4100,576,2176,1281],[513,4098,260,2064,160,1088],[1025,258,36,4112,2112,640],[392,65,1026,2052,528,4128],[33,514,132,2056,1040,4160,770],[4097,1028,520,272,2080,192]],0x8a9720136458a9720136458a9765432108a9765432108a9720136458a9720136458a9765432108a9765432108a976543210a8972013645a8972013645a8976543210a8976543210a8972013645a8972013645a8976543210a8976543210a8976543210⟩)
private def part182 : BTree Row := (.leaf ⟨[769,146,112,76,42,25,7],770,770,[[76,146,769,4128,3072],[7,112,384,2560,5120],[42,4100,2112,1152,1408,1664],[2176,4352,1536,1538,1540,1544,1552,1568,1600],[1025,66,132,2304,4608],[2049,640,1280,1282,1284,1288,1296,1312,1344],[25,2050,1028,544,320,4224],[4098,516,136,2064,288,1088],[129,260,2056,4112,1056,576],[4097,514,36,264,1040,192],[2052,1032,272,160,4160],[65,1026,4104,528,2080],[33,258,20,520,6144]],0x8a9720136458a9720136458a9765432108a9765432108a9765432108a9720136457a9846530218a9765432108a9765432108a976543210⟩)
private def part183 : BTree Row := (.leaf ⟨[770,146,112,76,42,25,7],771,771,[[2049,132,1032,272,4608],[7,528,1280,6144,1344,1408],[146,33,516,2056,320,5120],[25,1028,544,4160,2176,1284],[4097,2080,1088,384,1600],[1026,4100,520,2064,288,192],[42,1025,20,2112,640,4352],[65,2052,136,1040,4128,1296,1552],[66,260,1056,4224,2560],[76,770,129,4112,3072],[112,2304,1536,1540,1544,1664],[513,4098,264,160,1288],[257,2050,36,4104,576,1152]],0x98a7201364598a765432109a8720136459a8765432108a9720136458a9720136458a9765432108a9765432108a9765432108a9720136457a9846530218a9765432107a9864532018a976543210⟩)
private def part184 : BTree Row := (.leaf ⟨[772,146,112,76,42,25,7],773,773,[[146,772,33,4160,3072],[76,258,528,1152,6144],[25,4128,1088,2176,1344,1600],[7,112,1032,4224,1288,1544],[42,65,20,384,2560,5120],[1025,36,2112,640,4352],[1056,192,2304,4608],[4097,1026,136,2064,544,320],[513,4098,132,2056,1040,288],[257,2050,1028,4104,160,576],[66,264,4112,2080,1536,1664],[2049,4100,520,1280,1408],[129,514,2052,272]],0x98a7201364598a7201364598a7654321098a765432109a8720136459a8720136459a8765432109a8765432108a9720136458a9720136458a9765432108a9765432108a9765432107a9810235467a9846530218a9765432108a9765432107a985643120⟩)
private def part185 : BTree Row := (.leaf ⟨[776,146,112,76,42,25,7],777,777,[[146,776,65,4128,3072],[7,112,1152,6144,1408,1664],[76,257,544,2176,5120],[25,288,1088,4224,2560],[42,132,2112,4352,1536],[1025,20,192,2304,4608],[4097,1028,2080,320,640],[129,514,2052,272,1056,4160],[513,2050,4104,160,1280],[2049,1026,36,4112,576,384],[33,4098,260,136,1040],[258,516,1032,2064],[66,4100,2056,528]],0x98a7201364598a7201364598a7201364598a7654321098a7654321098a765432109a8720136459a8720136459a8720136459a8765432109a8765432109a8765432108a9720136458a9720136458a9765432108a9765432108a9765432108a9720136457a9846530218a9765432108a9765432108a976543210⟩)
private def part186 : BTree Row := (.leaf ⟨[896,146,112,76,42,25,7],897,897,[[7,112,896,4104,3072],[76,146,513,1280,6144],[25,66,260,160,2560,5120],[42,65,2052,4352,1536],[132,1056,2304,4608],[257,4100,544,1088,2176],[516,272,4128,2112,1152],[1025,20,264,2080,576,4224],[2049,514,1028,136,288,4160],[4097,1026,36,2056,528,320],[33,2050,1032,4112,192],[129,4098,520,1040],[258,2064]],0x98a7201364598a7201364598a7201364598a7654321098a7654321098a7654321098a765432109a8720136459a8720136459a8720136459a8765432109a8765432109a8765432109a8765432108a9720136458a9720136458a9765432108a9765432108a9765432108a9720136458a9720136458a9765432108a9765432108a976543210⟩)
private def part187 : BTree Row := (.leaf ⟨[642,385,112,76,42,25,7],643,643,[[112,385,516,4104,3072],[642,4097,1280,1284,1288,1296,1312,1344],[2050,4224,1536,1537,1540,1544,1552,1568,1600,1792],[76,1026,144,4128,2560,1282],[7,2176,768,5120,776,784,800,832],[513,66,20,1032,2080,4352,1160],[1025,2052,136,4112,288,576],[25,260,544,192,6144,1216],[65,4098,36,1040,2304,1168],[33,258,132,2056,528,1088],[42,2049,272,4160,1152,1156],[18,1028,264,160,2112,4608],[4100,520,2064,1056,320,1184]],0x79a845630127a98465302179a8546310279a864532017a9856431207a986543210a5439876210⟩)
private def part188 : BTree Row := (.leaf ⟨[648,385,112,76,42,25,7],649,649,[[7,112,648,4352,3072],[385,1536,6144,1538,1540,1552,1568,1600],[65,18,260,160,2560,5120],[66,1028,4112,2176,768,800],[130,2052,1280,1288,1296,1312,1344,1792],[42,1025,144,4160,2304,1537],[76,272,2080,1152,4608],[513,258,20,1032,4128,2112],[2049,4098,132,264,544,1088],[25,4100,1056,576,832,1184],[4097,514,2064,288,192,1216],[33,2050,516,4104,1040,320,1168],[1026,36,2056,528,4224]],0x9a7856431209a7865432109a8756431209a8765432107a9845630127a9846530217a9854631027a9864532017a9856431207a986543210a5439821760a9785643120a9786543210⟩)
private def part189 : BTree Row := (.leaf ⟨[656,385,112,76,42,25,7],657,657,[[112,385,1536,6144,1538,1540],[7,656,1280,1312,1344],[42,65,2052,768,5120],[76,33,258,4608,3072],[18,4100,160,2112,1537,1792],[4098,36,1040,192,2560,1296],[25,544,4160,1152,2304],[4097,2050,20,264,1056,576],[1026,260,136,2064,4128],[2049,66,516,1032,272,4224],[514,132,2056,4112,288,1088],[513,130,1028,4104,2080,320],[1025,520,2176,4352]],0x97a8120356497a8210365497a821036549a7865432109a7856431209a78654321098a7120356498a721036549a8765432109a8756431209a8765432107a98456301279a812035647a98546310279a821036547a9856431207a986543210a7981203564a7982103654a5349821760a9785643120a9786543210⟩)
private def part190 : BTree Row := (.leaf ⟨[672,385,112,76,42,25,7],673,673,[[112,385,1028,6144,1540],[7,672,2056,4112,1088,1344],[76,4098,2176,1280,1312,1792],[42,513,4100,192,2304,1537],[25,66,260,2560,5120],[65,130,36,272,4608,3072],[33,1026,2052,144,576,4352],[20,4128,2112,1152,768],[2049,258,516,136,1040,4160],[514,1032,2064,320,4224],[4097,2050,132,264,528,1056],[18,4104,288,1536],[1025,520,2080]],0x97a8102354697a8201364597a8201364597a820136459a7865432109a7865432109a7856431209a78654321098a7102354689a721036549a8765432109a8756431208a97645320179a810235467a98465302179a801234567a9864532017a9856431207a986543210a7981023546a7892103654a9786543210a9785643120a8796453201⟩)
private def part191 : BTree Row := (.leaf ⟨[276,224,146,76,42,25,7],277,770,[[224,276,4097,2050,520],[33,132,2064,768,5120,770,776,832],[2052,4112,1280,1281,1282,1288,1312,1344,1408,1792],[2304,1536,1537,1538,1540,1544,1552,1568,1600,1664],[136,544,1088,6144,800,1089,1090,1104],[257,66,2080,1152,4608,1156,1160],[65,4098,2056,1056,640,896,1060,1072],[146,513,4100,1032,288,2112],[76,129,1026,48,4352,2560],[42,2049,1028,528,320,4224],[7,264,1040,4128,576,2176],[1025,258,516,4104,80,1057,1153],[25,514,36,4160,384,3072]],0x165a9867521430a9867521430a9867521430000000001640000000016300000000162a98675214300000000016100000000160a9658734210a9548736102a9685721340a9584710362a9687251403⟩)
private def part192 : BTree Row := (.leaf ⟨[289,224,146,76,42,25,7],290,645,[[2064,4224,1536,1537,1538,1540,1544,1568,1600,1792],[513,4128,2176,1280,1282,1284,1288,1296,1344],[76,129,2050,1040,4352,1072,1552],[7,48,320,640,648,1664],[514,132,264,4112,1056,2112],[4097,66,516,1032,272,2080,1160],[289,1026,2052,136,528,4160],[36,2056,1088,384,4608,1089,1090,1104],[224,1025,4098,20,520,2304],[146,65,260,4104,544,3072],[25,258,1028,576,6144,1060,1156],[2049,768,5120,770,772,776,784,832,896],[42,4100,80,1152,2560,1153,1408]],0x8a976543210a9867521430a98675214300000000016a0000000016900000000168a986752143000000000167a8976543210a9047163852a986752143000000000166a9074185632⟩)
private def part193 : BTree Row := (.leaf ⟨[292,224,146,76,42,25,7],293,770,[[25,224,258,2560,5120],[4097,2052,1056,768,770,776,784,832,896],[292,2056,1088,640,1089,1090,1104],[4112,1536,1537,1538,1540,1544,1568,1600,1664,1792],[7,4104,1040,2112,384,1072,1552],[66,2064,544,1152,4352,1153,1156,1160],[42,65,1028,528,4224,2304],[33,516,1280,6144,1282,1288,1296,1344,1408],[76,513,1026,272,4128,2176],[1025,4098,132,520,80,2080],[146,2049,1032,320,4608],[129,514,20,264,4160,3072],[257,2050,4100,136,48,576,1281]],0x8a9765432108a976543210000000001730000000017200000000171000000001700000000016f0000000016e0000000016d0000000016ca8976543210a8976543210a9451382067a97486025310000000016ba9574180326a9685271304⟩)
private def part194 : BTree Row := (.leaf ⟨[321,224,146,76,42,25,7],322,593,[[260,1536,6144,1537,1538,1544,1552,1568,1600,1664],[224,2049,258,1028,4104,528],[4097,2052,576,1280,1282,1288,1296,1312,1408],[132,2112,768,5120,770,776,784,800],[1026,2064,4128,640,641,644,648,896,1090],[7,264,48,1088,2176,4608],[513,36,136,1040,4352,1104],[25,66,516,1056,4224,2304],[76,129,4098,272,544,3072],[2050,520,4112,288,1152,1153,1156],[321,514,20,1032,2080,1160],[146,33,2056,4160,772,1284,1540,1792],[42,1025,4100,80,384,2560]],0x8a9675214308a9765432108a9765432108a9765432100000000017600000000175a8967521430a8976543210a8976543210a897654321000000000174a9041785362⟩)
private def part195 : BTree Row := (.leaf ⟨[322,224,146,76,42,25,7],323,323,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[224,513,1026,2052,264,4112],[2050,132,4160,768,769,776,784,800,1156],[322,4097,20,136,544,3072],[2112,1280,4608,1281,1284,1288,1296,1312,1408],[76,1025,514,2064,4128,384],[7,1032,528,288,4224,592],[42,129,1028,80,4352,2560],[2049,260,48,1152,772,1160],[25,4098,2080,1088,640,644,896],[65,516,4104,272,1056,2176],[146,257,36,2056,576,5120],[33,4100,520,1040,2304,648,1104]],0x8a9675214308a9765432108a9675214308a9765432108a9765432108a976543210a8967521430a8976543210a8967521430a8976543210a8976543210a8976543210a9543072618a9023685147a9571480236⟩)
private def part196 : BTree Row := (.leaf ⟨[336,224,146,76,42,25,7],337,337,[[4100,1536,1537,1538,1544,1552,1568,1600,1664,1792],[7,136,1040,2080,576,4352],[132,4160,1280,2560,1281,1282,1288,1312],[2112,768,5120,769,770,772,776,800,896],[33,2050,520,4112,388,1156,1284,1408],[336,2049,516,4128,1152],[1025,4098,36,2056,528,384],[42,257,1088,640,6144,644],[146,65,260,4104,544,3072],[224,4097,514,20,1032,2304],[25,66,1028,288,2176,1540],[129,1026,2052,264,48,4608],[76,513,258,2064,1056,4224]],0x8a9675214308a9675214308a9765432108a9765432108a9675214308a9765432108a9765432108a976543210a8967521430a8967521430a8976543210a8976543210a8967521430a8976543210a8976543210a8976543210a9032614857a9014736852⟩)
private def part197 : BTree Row := (.leaf ⟨[769,224,146,76,42,25,7],770,770,[[224,769,1032,4112],[76,146,288,2560,5120],[2056,4352,1536,1538,1540,1552,1568,1600,1664],[42,1025,132,80,2304,4608],[1280,6144,1282,1284,1288,1296,1312,1344,1408],[7,4104,1040,2080,320,640],[25,258,516,4128,2112,1152],[33,4098,1028,272,576,2176],[4097,2050,36,528,1088,384],[65,514,260,2064,1056,4224],[20,136,544,4160,3072],[129,1026,2052,264,48],[2049,66,4100,520,1544]],0x8a9675214308a9675214308a9675214308a9765432108a9765432108a9765432108a9675214308a9765432108a9765432108a976543210⟩)
private def part198 : BTree Row := (.leaf ⟨[770,224,146,76,42,25,7],771,771,[[25,224,770,4100,3072],[76,146,4097,288,2560],[2056,1280,4608,1284,1296,1312,1344,1408],[2049,4352,1536,1540,1544,1552,1568,1600,1664],[1025,516,136,4112,2304],[7,4104,1040,2080,320,640],[4098,36,520,272,2112,1152],[257,1028,48,576,2176],[65,1026,2052,528,4128,384],[42,513,260,2064,1088,4224],[132,264,80,1056,6144],[33,2050,20,1032,4160,1288],[129,66,544,5120]],0x98a765432109a8765432108a9675214308a9675214308a9675214308a9765432108a9765432108a9765432108a9675214308a9765432108a9765432108a976543210⟩)
private def part199 : BTree Row := (.leaf ⟨[772,224,146,76,42,25,7],773,773,[[25,224,772,4098,3072],[7,4104,1280,2560,1296,1312,1344,1408],[146,2049,36,4352,1536,1600],[42,4160,2304,1552,1664],[66,2064,288,640,5120],[1025,20,136,2080,320,4608],[76,513,1026,272,4128,2176],[257,2050,1032,48,576,4224],[33,1028,528,2112,384],[65,132,264,1040,544,6144],[258,2052,520,4112,1152],[129,514,4100,2056,1088],[4097,80,1056,1568]],0x98a6752143098a7654321098a765432109a8675214309a8765432109a8765432108a9675214308a9675214308a9675214308a9765432108a9765432108a9765432108a9675214308a9765432108a9765432108a976543210⟩)
private def part200 : BTree Row := (.leaf ⟨[800,224,146,76,42,25,7],801,801,[[76,146,800,4097,3072],[7,224,4104,272,2560],[25,2052,1280,4608,1344,1408],[42,2064,4352,1536,1600,1664],[513,66,36,1040,4224,2304],[1025,260,528,4160,2176],[257,1032,4112,2112,640],[129,1026,516,48,320,6144],[2049,4100,1056,576,384],[65,514,132,264,5120],[258,520,80,2080,1152],[33,4098,20,2056,1088],[2050,1028,136,4128]],0x98a6752143098a6752143098a7654321098a7654321098a765432109a8675214309a8675214309a8765432109a8765432109a8765432108a9675214308a9675214308a9675214308a9765432108a9765432108a9765432108a9675214308a9765432108a9765432108a976543210⟩)
private def part201 : BTree Row := (.leaf ⟨[832,224,146,76,42,25,7],833,833,[[146,832,33,4100,3072],[7,224,272,2560,5120],[25,36,1152,6144,1408,1664],[42,513,1040,2176,4352],[76,48,4224,2304,1536],[1025,66,132,520,2064,288],[65,258,2052,4112,1056,640],[129,4098,1028,2056,80,544],[4097,516,136,2080,1280],[2049,1026,260,528,4128],[2050,20,4104,1088,384],[257,514,1032,4160],[264,2112,4608]],0x98a7654321098a6752143098a6752143098a7654321098a7654321098a765432109a8765432109a8675214309a8675214309a8765432109a8765432109a8765432108a9675214308a9675214308a9675214308a9765432108a9765432108a9765432108a9675214308a9765432108a9765432108a976543210⟩)
private def part202 : BTree Row := (.leaf ⟨[545,276,146,76,42,25,7],546,546,[[76,545,2050,384,5120],[25,4098,160,576,3072,832],[129,4128,2304,1536,1538,1540,1544,1552,1600],[4112,2112,1152,1153,1156,1160,1184,1408,1664],[2052,520,1088,4352,1089,1090,1104,1120,1216],[42,4097,1028,528,320,2176],[132,2064,1280,4608,1281,1282,1288,1312,1344],[257,514,136,1056,4160,1060,1072],[2049,66,36,264,1040,640],[146,65,516,1032,288,6144],[7,4104,80,2080,768,896,1792],[276,1026,96,4224,2560],[1025,258,4100,2056,48,192,704]],0xa4789051623a4798062513a6829503714a7968420531a7986453201a6892571034⟩)
private def part203 : BTree Row := (.leaf ⟨[548,276,146,76,42,25,7],549,549,[[160,2112,4352,1536,1537,1538,1544,1552],[42,276,4097,576,3072,704],[146,257,1028,520,2080,4160],[65,2052,4112,640,1280,1282,1288,1312],[4098,2064,1152,1156,1160,1184,1216,1408,1664],[2049,66,1056,768,776,896,1072],[129,4100,264,1088,2560,1090,1104,1120],[76,513,258,1040,4128,2176],[7,2056,48,4224,832,1344,1600,1792],[25,1026,288,192,4608],[514,136,96,2304,5120],[33,132,1032,528,320,6144],[548,1025,2050,4104,80,384]],0x9a5678341209a7586124309a7856431209a876543210a0289467315a4089726153a7849501632a7849602531a7985463102a5984170326a6985271304⟩)
private def part204 : BTree Row := (.leaf ⟨[608,276,146,76,42,25,7],609,609,[[146,608,4097,1032,2304],[42,2049,320,640,5120],[76,4098,1280,2560,1312,1408],[258,2052,1040,160,4608],[276,2080,4160,1536,1537,1538,1544,1664],[65,4128,2176,1540,1552,1792],[257,1028,520,48,2112,4224],[7,80,1056,384,6144,896],[513,1026,36,136,2064,4352],[33,66,132,264,528,3072],[129,514,4104,1088,1344],[1025,516,2056,4112,288,192],[25,2050,4100,1152,768,1184,1216]],0x9a5768123409a5678341209a5768123409a7586124309a6587342109a7586124309a6857213409a7856431209a7856431209a8675214309a8765432109a876543210a9576812340a9567834120a9576812340a9758612430a9658734210a9758612430⟩)
private def part205 : BTree Row := (.leaf ⟨[704,276,146,76,42,25,7],705,705,[[25,704,1280,6144,1312],[7,2056,80,544,5120,800],[42,276,129,4608,3072],[76,257,4128,1152,2560],[4160,2176,1536,1537,1538,1540,1544,1552,1568,1792],[146,4097,2080,1088,768],[513,66,132,4104,1056,2304],[1025,2052,520,96,4352],[33,1026,264,528,2112,4224],[2049,514,4100,136,1040,288],[65,258,516,1032,48],[4098,1028,2064,160,320],[2050,36,4112,384]],0x9a5678341209a5768123409a5768123409a5678341209a5768123409a8675214309a7586124309a6587342109a7586124309a8765432109a6857213409a7856431209a7856431209a8675214309a8765432109a876543210a9576812340a9567834120a9576812340⟩)
private def part206 : BTree Row := (.leaf ⟨[448,289,146,76,42,25,7],449,593,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[7,4104,272,1056,2560,1120,1184],[2049,258,132,1032,4112,576,608],[42,129,2052,1040,4608,1104,1296],[65,4098,516,2056,48,644,772,1089],[513,96,4224,1280,1282,1284,1288],[76,1025,4128,2176,768,770,784],[289,1026,4100,136,528,2112],[25,448,514,36,3072],[2050,260,80,640,5120,641,648,672],[66,2064,544,1152,4352,1153,1156,1160],[146,1028,264,2080,4160,776],[4097,20,520,160,1088,2304,1090]],0x8a7694205318a7964532018a97654321000000000178a978645320100000000177a8769420531a8796453201a8976543210⟩)
private def part207 : BTree Row := (.leaf ⟨[577,289,146,76,42,25,7],578,578,[[132,4104,272,544,2112,1568],[289,4160,1536,1538,1540,1544,1552,1664],[129,2052,96,768,5120,776,784],[4128,2176,1280,1282,1284,1288,1296,1344,1792],[577,258,20,136,1056,6144],[7,520,1040,2080,4224,1104],[66,4112,1152,2560,1153,1156,1160,1184,1408],[42,4100,80,384,3072,896],[1025,514,260,2056,48,192],[4098,516,264,2064,1088,1120,1216],[146,2049,36,1032,320,4608],[76,4097,1026,528,160,2304],[25,2050,1028,640,4352,672]],0x87a946530218a7694205318a7964532018a976543210a0492786351a4097286531a4970851263a4970862153⟩)
private def part208 : BTree Row := (.leaf ⟨[592,289,146,76,42,25,7],593,593,[[289,592,1028,136,6144],[2064,4160,1536,1537,1538,1540,1544,1568,1664,1792],[42,1280,2560,1284,1296,1344,1408],[76,4112,640,3072,672,896],[25,2080,1088,4224,768,772],[146,2049,36,1032,320,4608],[129,514,20,4104,1056,2304,1120],[7,1152,4352,1184,1216],[513,66,2052,48,384,5120],[65,1026,260,520,4128,2176],[4098,516,264,1040,160,2112],[1025,258,4100,2056,544,192],[4097,2050,132,272,96,644,1156]],0x9a6782405139a6872514039a7684205319a8675214309a7864532019a8765432108a7694205318a7964532018a976543210a9678240513a9687251403a0924831765a4907815623⟩)
private def part209 : BTree Row := (.leaf ⟨[704,289,146,76,42,25,7],705,705,[[289,2050,136,80,5120],[42,129,4100,1280,2560,1344],[146,96,4608,3072],[1536,6144,1537,1538,1540,1544,1552,1568,1792],[25,66,1028,4128,2176,768],[7,528,4160,1152,2304],[132,2064,544,1088,4352],[258,36,4104,1040,2112],[2049,260,520,4112,1056],[76,1025,514,272,2080,4224],[513,4098,20,1032,160,320],[704,4097,1026,2052,264],[65,516,2056,48,384,1408]],0x9a6782405139a6782405139a6872514039a6872514039a7684205319a7684205319a8675214309a8675214309a7864532019a8765432109a7864532019a8765432108a7694205318a7964532018a976543210a9678240513a9678240513a9687251403a9687251403⟩)
private def part210 : BTree Row := (.leaf ⟨[448,292,146,76,42,25,7],449,609,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[448,2049,514,4100,1032,48],[42,257,1028,80,2176,4608],[25,2050,1056,4352,1120,1184],[258,2056,1088,640,641,644,672,1104],[1025,132,2064,4128,768,770,776,1089],[516,96,4224,1280,1281,1282,1288,1296],[33,4098,528,2112,1152,784,1156,1160],[292,65,1026,136,4112,2560],[76,146,513,2080,5120,769],[4097,20,264,160,576,3072],[7,520,1040,4160,2304,648,1072],[129,66,2052,4104,272,544,1153]],0x8a7954631027a8964532018a9765432100000000017c0000000017ba87954631020000000017a00000000179a7896453201a8976543210⟩)
private def part211 : BTree Row := (.leaf ⟨[560,292,146,76,42,25,7],561,770,[[292,513,1032,4160,2176],[146,2049,4104,576,832,1600],[132,2080,1280,1281,1282,1288,1296,1344,1792],[2064,96,4352,1536,1537,1538,1540,1544,1664],[257,4100,1088,2560,1104,1120,1216],[2050,80,1152,4608,1153,1156,1184,1408],[76,33,4098,1040,384,896],[7,520,4112,1056,192,2304],[560,1025,258,2056,4224,1089],[4097,1026,20,136,2112,768],[25,514,1028,160,320,6144],[129,66,516,264,4128,3072],[42,65,2052,272,640,5120]],0x87a594106328a7954631026a8972514038a976543210a0489123756a40981752360000000017da8967521430a5849132706a7958410632a6958230714a7894563012a7984653021⟩)
private def part212 : BTree Row := (.leaf ⟨[577,292,146,76,42,25,7],578,578,[[33,2050,20,520,384,5120],[146,292,577,4104,3072],[76,4097,1040,544,2176,1296],[514,1152,6144,1153,1156,1160,1184,1216,1408],[2052,48,4224,1280,1281,1282,1288,1344,1792],[2112,4352,1536,1538,1540,1544,1552,1568,1664],[25,516,1056,192,2304],[7,2056,4112,1088,768,896],[1026,272,160,4160,2560],[42,129,4100,528,320],[1025,4098,132,264,2064,96],[2049,258,1032,80,4128,640],[257,66,1028,136,2080,4608]],0x987a546310297a84653021789a45630129a8765432107a89645320179a85643120a8795463102a7495081326a7496082315a7984653021a4970851263a4970862153⟩)
private def part213 : BTree Row := (.leaf ⟨[592,292,146,76,42,25,7],593,593,[[292,2049,66,136,1040,4608],[129,320,1536,6144,1538,1540,1544,1568],[33,1026,4104,2112,640,644,896],[4128,2176,1280,1281,1282,1288,1296,1344,1792],[2050,20,1088,4224,768,769,776,1120],[4112,2080,1152,1153,1156,1160,1216,1408,1664],[146,4097,1028,264,96,2560],[65,514,2052,1032,48,384],[42,592,257,132,5120],[7,520,1056,4160,2304,1184],[1025,4098,516,2056,272,192],[76,513,2064,160,4352,1537],[25,258,4100,544,3072,672]],0x8a79546310279a846530219a8765432107a8964532018a976543210a7496082315a0924831765a4907815623⟩)
private def part214 : BTree Row := (.leaf ⟨[608,292,146,76,42,25,7],609,609,[[146,608,4352,3072],[65,2080,640,644,648,896,1664],[7,2056,4128,1280,1296,1344,1408,1792],[292,2112,4224,1536,1537,1538,1544,1552],[4098,272,1152,2560,1153,1156,1160,1184,1216],[25,2050,1028,4160,384,1540],[76,33,1026,4112,2176,768],[42,129,1040,2304,4608],[513,258,20,1032,192,6144],[4097,2052,264,528,160,1088],[1025,514,4100,136,48,320],[2049,516,4104,80,1056],[257,66,132,520,2064,5120]],0x875a4190326986a5271304986a52713049a876543210786a4290315897a54631029a8765432107a8964532018a976543210a8695271304a5491382067a6592380147a7594180326a7948602531⟩)
private def part215 : BTree Row := (.leaf ⟨[644,292,146,76,42,25,7],645,645,[[2049,4104,1040,544,192,1296],[80,384,1536,6144,1537,1538,1544,1568],[25,514,1056,4160,2304,1184],[257,4098,20,1152,2560,1160,1216],[768,3072,769,770,776,784,832],[76,129,258,528,4128,1552],[42,644,1025,2112,4352],[146,33,2052,264,576,5120],[7,2056,48,1088,4224,1344,1600],[65,1026,136,272,2080,4608],[4097,2050,1028,520,160,320],[292,513,66,1032,4112,2176],[4100,2064,96,1280,1281,1282,1288,1408,1792]],0x79a486025319a8765432109a8765432108a7954631029a8765432108a9675214307a8964532018a976543210⟩)
private def part216 : BTree Row := (.leaf ⟨[648,292,146,76,42,25,7],649,649,[[292,648,65,1026,2064],[146,33,4100,576,3072,832],[25,4098,516,1152,1184,1216,1408],[4104,192,2304,1536,1537,1538,1540,1552,1568],[4128,2176,1280,1281,1282,1288,1296,1344,1792],[7,2056,528,96,4352],[257,1028,80,2080,4608],[513,2050,20,1056,320,4224],[42,129,272,1088,6144,1600],[4097,258,1040,544,2112],[1025,132,264,4160,2560],[76,2049,514,48,384,5120],[66,2052,1032,4112,160,768,769]],0x9a87654321078a496025319a8765432109a8765432108a7954631029a87654321078a594106326a89725140379a58612430a4709613825a7496082315⟩)
private def part217 : BTree Row := (.leaf ⟨[672,292,146,76,42,25,7],673,673,[[672,2049,4100,1280,1282,1288,1296,1344],[25,2050,1088,4352,1216,1600],[4128,768,3072,769,776,784,832],[76,33,4112,1152,2560,1408],[2112,1536,1537,1538,1540,1544,1552,1792],[146,292,4097,1032,576],[7,136,1040,2080,320,4608],[42,1025,2052,528,4160,384],[65,514,2056,272,1056,4224],[257,4098,516,80,2176,1281],[513,258,1028,4104,2064,192],[129,1026,20,264,96,6144],[66,132,520,48,2304,5120]],0x9a8765432109a87654321079a486025319a8765432109a8765432108a7954631029a8765432108a9675214306a8972514038a976543210a4078195236⟩)
private def part218 : BTree Row := (.leaf ⟨[704,292,146,76,42,25,7],705,705,[[25,292,704,2050,5120],[2052,4128,1280,1281,1282,1288,1296,1344,1408],[136,4160,2304,1536,1537,1538,1540,1552,1568],[4100,96,768,3072,769,770,776,784],[146,257,2056,1088,4608],[42,513,2064,1152,4352],[7,4104,1040,544,320,2176],[76,1025,514,272,160,6144],[2049,4098,528,1056,384],[4097,1026,132,520,48,2112],[65,258,516,1032,4112,2080],[33,1028,264,80,4224,2560],[129,66,20,1544,1792]],0x9a8765432109a8765432109a8765432107a9486025319a8765432109a8765432108a7954631029a8765432109a8765432107a8964532018a976543210⟩)
private def part219 : BTree Row := (.leaf ⟨[769,292,146,76,42,25,7],770,770,[[76,146,769,2080,5120],[25,292,192,4608,3072],[7,4128,1280,2560,1288,1296,1344,1408],[4097,2304,1536,1538,1540,1544,1552,1568,1600,1664],[20,1056,576,2176,4352],[42,1025,80,640,6144],[33,4098,2056,528,320,1152],[4100,2064,544,1088,384],[1026,520,272,2112,4224],[2049,514,1028,136,48,4160],[129,258,516,4104,1040,96],[66,2052,1032,4112,160],[65,2050,132,264]],0x794a60823159a8765432109a8765432109a8765432109a8765432107a948602531896a52713049a8765432108a7954631028a7954631029a8765432107a8964532018a976543210⟩)
private def part220 : BTree Row := (.leaf ⟨[770,292,146,76,42,25,7],771,771,[[146,292,65,4608,3072],[25,770,96,2176,5120],[76,2049,4112,1152,1408,1664],[7,1040,2112,4224,1296,1552],[42,129,20,1088,4352,2560],[1025,48,4160,640,2304],[4097,2064,1056,576,384],[1032,272,544,192,6144],[4100,2056,160,320,1536],[257,2050,1028,136,528,4128],[513,1026,132,4104,80,2080],[33,4098,2052,520,1280],[66,516,264]],0x974a6082315740a8195236974a6082315974a6082315974a6082315974a6082315874a6092315974a60823159a8765432109a8765432109a8765432109a8765432107a948602531896a52713049a8765432108a7954631028a7954631029a8765432107a8964532018a976543210⟩)
private def part221 : BTree Row := (.leaf ⟨[776,292,146,76,42,25,7],777,777,[[146,776,33,2112,5120],[7,4160,1280,2560,1296,1408],[25,292,192,4608,3072],[4104,2304,1536,1537,1538,1540,1552,1568,1600,1664],[42,20,1088,640,4352],[76,257,4098,528,1056,2176],[258,48,576,1152,6144],[1025,2052,80,544,4224],[513,1026,2056,4112,160,320],[129,514,4100,1032,272,2080],[65,2050,1028,4128,384],[2049,516,136,1040,96],[4097,66,132,2064]],0x862a5093147784a60923159a8765432109a8765432109a8765432109a8765432109a8765432107a948602531785a41903269a8765432108a7954631028a7954631029a8765432106a8972514038a976543210⟩)
private def part222 : BTree Row := (.leaf ⟨[784,292,146,76,42,25,7],785,785,[[76,33,2050,384,5120],[42,4097,20,1280,2560,1344,1408],[146,292,65,4608,3072],[4112,2304,1536,1537,1538,1540,1544,1568,1600,1664],[7,2056,1056,576,4224],[25,544,2112,1152,4352],[257,48,1088,640,6144],[513,258,4104,1040,2080,192],[1025,2052,520,160,4160],[129,1026,4100,264,2064,96],[2049,514,132,1032,4128,320],[784,66,1028,2176],[4098,516,136,80]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432107a9486025319a8765432109a8765432108a7954631028a7954631029a8765432107a8964532018a976543210⟩)
private def part223 : BTree Row := (.leaf ⟨[832,292,146,76,42,25,7],833,833,[[146,832,4104,3072],[25,4098,96,1152,2560,1408],[292,65,2064,640,5120],[7,1536,6144,1544,1552,1568,1664],[42,1025,20,2176,4352,1537],[129,48,1088,2304,4608],[76,513,2050,272,1056,4224],[4097,258,136,1040,544,2112],[2049,1028,264,4112,160,1540],[4100,1032,528,2080,192],[257,1026,132,520,4160],[33,514,2052,80,384,1538],[66,516,2056,4128,1280]],0x9a876543210682a5093147794a60823159a8765432109a8765432109a8765432109a8765432109a8765432107a948602531896a52713049a8765432108a7954631028a7954631029a8765432107a8964532018a976543210⟩)
private def part224 : BTree Row := (.leaf ⟨[896,292,146,76,42,25,7],897,897,[[25,896,2112,5120],[76,146,33,4608,3072],[42,129,20,4160,1280,2560],[292,136,1088,6144,1600],[7,264,2064,4128,576,1152],[2176,4352,1536,1537,1538,1540,1544,1552,1568],[1025,258,2052,4104,528,96],[65,4098,132,2056,1040,544],[513,4100,80,1056,2304],[2049,1026,520,4112,192],[4097,514,1032,2080,320],[257,66,1028,48,4224],[2050,516,272,160]],0x9a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432109a8765432107a9486025319a8765432109a8765432108a7954631029a8765432109a8765432107a8964532018a976543210⟩)
private def part225 : BTree Row := (.leaf ⟨[392,322,146,76,42,25,7],393,593,[[42,2049,516,1040,4352,644,1104],[76,4098,2080,769,1281,1537,1792],[25,322,4128,1152,2560,1156],[7,392,96,4608,3072],[4097,2304,1536,1538,1540,1544,1552,1568,1600,1664],[129,260,528,2112,5120],[132,2056,272,1056,576],[257,2050,1028,4112,544,192],[1025,20,160,768,6144],[146,513,36,4160,1280],[4104,2064,288,1088,640],[65,514,2052,1032,48,4224],[33,1026,4100,520,80,2176]],0x7a1524836097a4086139257a1506934287a0416835297a5184239067a5196038247a2614935087a8946530217a6294138057a8954631027a9864532017a985643120a7152483609a7408613925a7150693428a7041683529a7518423906a7519603824a72614935080000000017ea7894653021a7629413805a7895463102a7986453201a7985643120⟩)
private def part226 : BTree Row := (.leaf ⟨[416,322,146,76,42,25,7],417,417,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[7,4104,80,2176,592,1104],[4098,2080,640,1280,644,704,1281,1296],[2056,4128,1152,768,769,784,1156,1216],[76,33,272,2560,5120],[25,322,36,4608,3072],[146,65,1028,544,4352],[129,260,520,2064,1056,4160],[42,513,20,1088,4224,2304],[416,1025,516,4112,2112],[257,1026,2052,136,48,576],[4097,2050,132,1032,528,96],[2049,514,4100,264,1040,192]],0x6a3450728197a4906821356a4370529187a9486025318a6925710347a8946530218a9675214307a8954631027a9864532017a985643120a6345072819a7490682135a6437052918a7948602531a8692571034a7894653021a8967521430a7895463102a7986453201a7985643120⟩)
private def part227 : BTree Row := (.leaf ⟨[592,322,146,76,42,25,7],593,593,[[42,592,4097,384,3072],[96,1536,6144,1537,1538,1540,1544,1664,1792],[4098,2112,640,1280,644,672,1281,1288,1296],[146,2049,4100,288,800,1312],[76,2050,160,768,5120,769],[7,4112,1152,2560,1160,1184,1216,1408],[25,1028,544,4352,1156],[129,260,2056,1056,4160,1568],[322,1025,20,520,2080,4224],[65,516,136,1040,4128,2304],[33,132,264,2064,1088,4608],[513,1026,36,4104,272,2176],[257,514,2052,1032,48,192]],0x794a068213579a48602531896a25710347a89465302189a675214307a8954631027a9864532017a985643120a2541906837a0293841567a4091875326a0924831765a4907815623⟩)
private def part228 : BTree Row := (.leaf ⟨[644,322,146,76,42,25,7],645,645,[[25,322,644,4128,3072],[2050,4160,1280,1281,1288,1296,1312,1408,1792],[2049,160,4352,1536,1538,1544,1552,1600],[36,2176,768,5120,769,776,784],[7,520,80,1152,2304,1184],[42,4097,2052,1040,576,384],[76,146,1025,544,6144,800],[129,1028,4104,528,288,2112],[2056,272,1056,4224,1568],[33,514,260,1032,4112,192],[257,4098,48,1088,2560,1216],[65,1026,20,264,2080,4608],[513,4100,136,2064,96,1537]],0x7a49068213589a6752143079a486025318a6925710349a8765432107a89465302189a675214307a8954631027a98645320169a58734210⟩)
private def part229 : BTree Row := (.leaf ⟨[648,322,146,76,42,25,7],649,649,[[322,648,20,2080,5120],[25,2050,4128,1152,768,1216],[7,4104,2112,1280,1296,1312,1408,1792],[257,4224,1536,1538,1540,1568,1600],[42,129,260,80,4608,3072],[76,146,1056,4352,2560],[1025,514,288,4160,2176],[4098,1028,2064,544,192,800],[33,2052,1040,576,384],[513,4100,2056,272,160,1088],[2049,516,1032,4112,96,1288],[65,1026,132,264,48,6144],[4097,36,528,2304]],0x74a0961382597a485016327a4906821359a78456301286a2950371498a6752143078a496025318a6925710349a8765432107a89465302178a594106327a8954631027a9864532017a985643120a4709613825a7490682135a9784563012⟩)
private def part230 : BTree Row := (.leaf ⟨[672,322,146,76,42,25,7],673,673,[[25,322,672,4100,3072],[76,4097,1280,2560,1296,1312,1408],[7,1152,768,6144,784,1216],[146,36,576,2304,5120],[2080,4224,1536,1537,1538,1540,1544,1552,1600,1792],[42,257,1040,2176,4608],[33,2050,1028,136,80,4352],[1025,516,264,4112,2112],[129,260,2056,528,1056,4160],[514,1032,2064,96,384],[2049,132,520,272,4128,1088],[65,1026,20,4104,288],[513,4098,2052,48,192]],0x9a7845630127a4906821359a78456301268a295037149a87654321079a486025318a6925710349a8765432107a89465302189a675214307a8954631027a9864532017a985643120a9784563012a7490682135a9784563012⟩)
private def part231 : BTree Row := (.leaf ⟨[704,322,146,76,42,25,7],705,705,[[42,65,20,1280,6144,1792],[25,4100,1152,2560,1408],[76,146,2080,768,5120],[322,132,48,4608,3072],[7,136,4112,1056,2304,1568],[160,2112,4352,1536,1537,1538,1540,1544,1552],[2049,1028,528,288,4224],[129,260,2064,544,1088],[1025,4098,516,264,96,2176],[513,2050,1032,80,4128,384],[257,2052,520,1040,4160],[704,4097,1026,36,2056,272],[33,514,4104,1296]],0x9a7845630129a7845630127a4906821359a7845630129a8765432109a8765432109a8765432107a9486025318a6925710349a8765432107a8946530218a9675214307a8954631027a9864532017a985643120a9784563012a5324918706a4071693528a4071895326a9784563012⟩)
private def part232 : BTree Row := (.leaf ⟨[388,336,146,76,42,25,7],389,389,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[42,388,2049,576,5120],[25,288,1088,2176,4608],[4097,20,544,3072,608,672,800],[65,2050,36,520,1152,4352],[76,257,1026,528,2080,4224],[7,4104,48,192,2304,704,1216],[2064,4160,640,1280,1281,1282,1288,1312],[66,2052,1040,160,768,769,776],[146,1025,516,264,4128,2112],[513,258,4100,2056,1056,1120,1184],[336,33,4098,1028,136,2560],[129,514,1032,4112,96,770]],0x8a9675214307a9486025318a9765432107a9846530218a9675214308a9765432108a9765432106a958734210a8967521430a7948602531a8976543210a7984653021a8967521430a8976543210a8976543210a6958734210⟩)
private def part233 : BTree Row := (.leaf ⟨[416,336,146,76,42,25,7],417,417,[[129,4104,48,1536,1538,1540,1600,1792],[258,4100,2112,1537,1544,1552,1568,1664],[2052,4112,576,1280,608,704,1281,1282,1288],[25,66,516,2080,5120,644,772],[2064,4128,1152,768,769,770,776,1156,1216],[336,513,2050,36,1032,4224],[4097,1026,132,520,96,2304],[76,146,1025,4352,2560],[42,65,260,1040,2176,4608],[33,514,1028,2056,192,1284],[257,136,544,4160,3072],[2049,4098,20,264,1056,640,1120],[7,416,528,1088,6144]],0x6a8295037147a9486025318a9765432107a9846530218a9675214308a9765432108a9765432106a985721340a6829503714a7948602531a8976543210a7984653021a8967521430a8976543210a8976543210a6985721340⟩)
private def part234 : BTree Row := (.leaf ⟨[608,336,146,76,42,25,7],609,609,[[146,65,36,520,4352,3072],[76,2080,768,5120,769,770,896],[4128,1536,1537,1538,1540,1544,1664,1792],[4112,192,1280,2560,1281,1282,1284,1288,1312],[7,608,1032,4224,2304],[25,2050,516,1152,1184,1216,1408],[129,1026,260,48,6144,772],[513,20,264,1056,4160,2176],[42,257,132,2064,4608,1156],[336,1025,4098,2056,640],[33,514,1028,4104,2112,384],[4097,258,2052,528,160,1088],[2049,66,4100,136,1040,288,1552]],0x8a9675214307a948602531689a25710347a9846530218a9675214308a9765432108a9765432106a985721340a0293461578a8967521430a8967521430a7948602531⟩)
private def part235 : BTree Row := (.leaf ⟨[644,336,146,76,42,25,7],645,645,[[42,336,644,4097,3072],[36,2176,4352,1536,1537,1538,1544,1552,1600],[4104,1280,2560,1281,1282,1284,1312,1408],[2052,4112,1152,768,769,770,776,800,1216],[25,160,576,2304,5120],[7,1056,2112,384,1568],[76,146,1025,288,4608],[257,1026,136,2064,544,4160],[513,66,264,1040,2080,4224],[33,514,260,1032,192,6144],[65,258,1028,2056,528,4128],[129,2050,4100,520,48,1088],[2049,4098,20,96,1288,1792]],0x98a6752143089a6752143079a486025319a8765432108a9765432107a98465302189a675214308a9765432108a97654321069a58734210⟩)
private def part236 : BTree Row := (.leaf ⟨[672,336,146,76,42,25,7],673,673,[[7,336,520,4128,3072],[4112,2112,1280,1281,1282,1284,1288,1312,1408,1792],[33,2176,4352,1536,1538,1540,1544,1552,1600],[48,1152,768,6144,769,770,772,776,1216],[76,146,513,2304,1537],[65,1026,2052,384,4608],[25,2050,260,1056,576,4224],[129,514,1028,264,2080,4160],[4097,516,136,2064,288,1088],[42,257,4100,1040,2560],[1025,258,132,4104,528,96],[2049,4098,36,1032,192],[672,66,20,2056,5120]],0x68a2950371489a6752143079a486025319a8765432108a9765432107a98465302189a675214308a9765432108a9765432106a985721340⟩)
private def part237 : BTree Row := (.leaf ⟨[704,336,146,76,42,25,7],705,705,[[7,704,1032,48,4352],[4128,2176,1536,1537,1538,1540,1544,1552,1792],[146,2056,768,5120,769,772,800],[4160,1280,2560,1281,1282,1284,1288,1312,1408],[42,129,4100,528,1088,2304],[25,2050,260,1056,1568],[76,257,4098,2064,544,1152],[1025,514,20,136,288,6144],[336,513,36,4224,3072],[33,258,1028,520,4112,2112],[4097,66,516,2080,384],[2049,132,264,1040,96,4608],[65,1026,2052,4104,160]],0x9a8765432108a9675214309a8765432107a9486025319a8765432108a9765432107a9846530218a9675214308a9765432108a9765432106a985721340a2063941587a5231906847⟩)
private def part238 : BTree Row := (.leaf ⟨[769,336,146,76,42,25,7],770,770,[[42,769,132,4160,3072],[7,336,160,2560,5120],[129,2112,1280,4608,1282,1284,1288,1312],[2049,4352,1536,1538,1540,1544,1552,1568,1600,1664],[76,146,1025,544,2304],[25,66,516,288,1152,6144],[260,2064,4128,1088,640],[65,2052,520,4112,1056,384],[4098,36,264,1040,576,2176],[514,1028,2056,96,4224],[4097,258,1032,528,2080,192],[1026,4100,136,48],[33,2050,20,4104,1408]],0x9a8765432109a8765432108a9675214309a8765432107a9486025319a8765432108a9765432106a8927510438a9675214308a9765432108a9765432106a985721340⟩)
private def part239 : BTree Row := (.leaf ⟨[770,336,146,76,42,25,7],771,771,[[76,770,2049,160,5120],[42,336,132,4608,3072],[4097,2112,1280,1284,1288,1312,1408],[4098,2304,1536,1537,1540,1544,1552,1568,1600,1664],[25,66,2052,1056,640,4352],[7,264,544,1152,6144],[146,516,4104,288,1088],[1025,36,520,2064,4160,384],[257,1026,20,4128,576,2176],[513,1028,136,4112,2080],[33,260,2056,1040,192],[129,2050,4100,1032,528,96],[65,48,4224,2560]],0x9a8765432109a8765432109a8765432108a9675214309a8765432107a9486025319a8765432108a9765432106a8927510438a9675214308a9765432108a9765432106a985721340⟩)
private def part240 : BTree Row := (.leaf ⟨[772,336,146,76,42,25,7],773,773,[[42,772,65,1040,4224],[7,4160,1280,2560,1288,1312,1408],[336,2080,640,5120],[146,2052,4352,1536,1537,1544,1568,1600],[25,66,4128,1152,2304,1664],[76,257,160,6144,1538,1552],[1028,48,2176,4608],[1025,258,136,4112,544,2112],[33,2050,4100,520,1088,384],[513,4098,20,2056,1056,192],[129,1026,4104,2064,288,576],[4097,514,132,264,96,3072],[2049,36,1032,528]],0x9a8765432109a8765432109a8765432109a8765432108a9675214309a8765432107a9486025319a8765432107a9845630126a8927510438a9675214308a9765432108a9765432106a985721340⟩)
private def part241 : BTree Row := (.leaf ⟨[385,336,176,76,42,25,7],386,386,[[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[25,514,4128,2112,1280,642,1284],[4097,1026,516,96,772,1154],[65,2056,4112,1152,768,770,1156],[385,4098,2052,1032,544,608],[42,336,513,1028,2176],[33,258,132,2064,4160,644,1282],[76,176,2560,5120],[66,20,136,288,4608,3072],[1025,18,36,4104,640,2304],[7,520,1040,2080,192,4352],[2049,130,4100,264,1056,576],[2050,260,528,1088,4224,1120]],0x7a1054369826a3457128907a0145368926a4375129807a8945630126a8927510437a9854631026a9872514036a8957213406a987521430a7105436982a6345712890a7014536892a6437512980a7894563012a6892751043a7985463102a6987251403a6895721340a6987521430⟩)
private def part242 : BTree Row := (.leaf ⟨[386,336,176,76,42,25,7],387,387,[[4100,2176,1536,1537,1538,1544,1552,1568,1600,1792],[386,2049,36,1032,4112,576],[2050,20,4128,640,1280,704,1281,1288],[76,33,514,1040,4224,2304],[513,2052,1056,4160,641,769],[4097,260,136,544,3072,608],[25,1026,132,288,2112,4608],[7,2056,528,1088,4352,1120,1216],[176,65,1028,520,1284],[1025,4098,2064,192,768,772,776],[18,264,96,1152,6144,1153,1156,1664],[257,66,516,4104,2080,644,1540],[42,336,129,2560,5120]],0x5a1073469285a6380419277a8945630126a8927510437a9854631026a9872514036a8957213406a987521430a5107346928a5638041927a7894563012a6892751043a7985463102a6987251403a6895721340a6987521430⟩)
private def part243 : BTree Row := (.leaf ⟨[608,336,176,76,42,25,7],609,609,[[7,336,2056,640,5120],[76,176,1025,4098,768],[36,1536,6144,1537,1538,1544,1552,1664,1792],[25,66,1056,4224,2560,1312],[257,18,516,2080,1088,1216],[608,4112,1152,2304,1153,1154,1156,1160],[42,65,2052,384,4608,1408],[528,4160,2176,1280,1281,1282,1284,1288],[129,2050,1028,4104,288,1540],[33,1026,132,520,2064,4352],[2049,258,4100,136,1040],[513,130,260,1032,4128,2112],[4097,514,20,264,192,3072]],0x689a2571034698a275104368a9527130469a872514036a8957213406a987521430a5423106987a2093641587a8794653021a7894563012a8794653021a2906341857a7985463102a8976453201a8976453201⟩)
private def part244 : BTree Row := (.leaf ⟨[641,336,176,76,42,25,7],642,642,[[42,336,641,4100,3072],[33,2176,1536,1538,1540,1544,1552,1600,1792],[4160,1280,2560,1281,1282,1284,1288,1312,1408],[2049,20,192,768,5120,770,776,800],[25,514,4128,1152,2304,1156,1216],[76,258,1056,6144,1568],[7,176,264,1088,4608],[1025,18,260,2080,576,4224],[130,516,4104,2064,96,772,1154],[65,4098,2052,520,1040,288],[257,2050,132,1032,4112,544],[4097,66,1028,2056,528,384],[1026,36,136,2112,4352]],0x57a192038649a8765432107a8945630126a8927510437a9854631026a9872514036a8957213406a987521430⟩)
private def part245 : BTree Row := (.leaf ⟨[642,336,176,76,42,25,7],643,643,[[336,642,36,2056,5120],[33,528,4160,1280,1282,1284,1288,1408],[4224,2304,1536,1537,1540,1544,1552,1568,1600],[2064,1152,768,776,800,1156,1216],[176,65,258,516,4104,3072],[76,2049,18,1056,384,4608],[42,1025,2052,576,4352],[7,1032,4112,544,2176],[25,1026,260,4128,2112,772],[257,4098,1028,520,2080,192],[513,2050,4100,136,288,1088],[4097,132,264,1040,96,2560],[129,66,20,6144,1312,1792]],0x9a78564312057a190238469a8765432108a9764532017a8945630126a8927510437a9854631026a9872514036a8957213406a987521430a9785643120⟩)
private def part246 : BTree Row := (.leaf ⟨[644,336,176,76,42,25,7],645,645,[[42,336,644,4097,3072],[65,4098,1280,2560,1288,1312,1408],[2052,4224,1536,1537,1538,1544,1552,1568,1600,1792],[20,1088,768,6144,770,776,800,1216],[76,176,514,2304,5120],[7,288,2112,1152,4608,1160],[25,1026,2080,576,4352],[1025,2050,520,4112,96,384],[257,130,4100,2056,528,1056],[33,258,1028,4104,2176],[129,66,264,1040,544],[2049,18,260,1032,4128,192],[513,36,136,2064,4160,1282]],0x9a7856431209a7856431209a8765432109a8765432109a8765432107a8945630126a8927510437a9854631026a9872514036a8957213406a987521430a9785643120⟩)
private def part247 : BTree Row := (.leaf ⟨[648,336,176,76,42,25,7],649,649,[[7,336,648,2080,5120],[42,4097,20,1152,2560,1216,1408],[18,4160,2176,1280,1288,1312,1792],[176,4104,2304,1536,1537,1538,1540,1600],[76,33,4224,768,3072],[258,132,1040,2112,4608],[25,66,1028,544,4352],[257,130,1056,576,6144],[513,1026,260,2056,4128,192],[1025,2050,516,4112,96,384],[129,4098,2052,528,288,1088],[65,514,4100,1032,2064],[2049,36,264]],0x74a0912385674a092138659a7856431209a7856431209a7856431209a87654321075a1902384675a192038649a8765432107a8945630126a8927510437a9854631026a9872514036a8957213406a987521430a2608341957a9785643120a9785643120a9785643120⟩)
private def part248 : BTree Row := (.leaf ⟨[704,336,176,76,42,25,7],705,705,[[704,18,1280,6144,1312],[42,4097,20,1152,2560,1408],[76,176,2049,768,5120],[336,33,132,4608,3072],[4160,2176,1536,1537,1538,1540,1544,1552,1568,1792],[25,4098,1028,544,2304],[129,1026,516,2080,4352],[513,258,2052,136,4128,1088],[1025,514,260,2056,96,4224],[257,2050,4100,1032,528],[7,520,4112,1056,2112,384],[65,130,36,264,1040],[66,4104,2064,288]],0x9a7856431209a7856431209a7856431209a7856431209a8765432109a8765432109a8765432109a8765432109a8765432107a8945630126a8927510437a9854631026a9872514036a8957213406a987521430a5324106987a2063841597a9785643120a9785643120a9785643120⟩)
private def part249 : BTree Row := (.leaf ⟨[642,385,176,76,42,25,7],643,643,[[7,176,768,5120,776,832],[20,264,96,4608,3072],[42,4097,2064,320,1152,1156],[642,65,1280,6144,1284,1288,1296,1312],[4098,192,2304,1536,1537,1540,1544,1552,1568],[25,1026,2052,4128,576,1282],[2049,260,4104,528,1088,1216],[385,66,516,1032,4112,2080],[4100,520,272,1056,2112],[513,2050,132,1040,288,4160],[76,1025,544,2176,4352],[33,258,1028,136,80,2560],[18,36,2056,4224,1344,1600,1792]],0x5871a20396489a764532018a97654321079a845630127a98465302179a8546310269a872514037a9856431206a987521430a0239157846a2039517864a5439876210⟩)
private def part250 : BTree Row := (.leaf ⟨[644,385,176,76,42,25,7],645,645,[[7,176,768,3072,776,832],[42,4097,260,2064,1088,1216,1600],[385,18,36,520,2112,5120],[513,4224,1280,1282,1288,1296,1312,1344],[76,2176,4352,1536,1537,1538,1552,1568],[25,2050,1028,96,4608,1284],[1026,20,4128,576,2304],[1025,4098,136,528,2080,320],[514,4100,2056,80,288,1152],[644,33,66,1032,272,6144],[258,2052,4104,1040,544,192],[65,130,264,4112,1056,2560],[2049,4160,1544,1792]],0x5971a2038649a8765432108a9764532018a97654321079a8456301279a8465302179a854631026a9872514037a9856431206a987521430a2039157684a2039517684a5349876210⟩)
private def part251 : BTree Row := (.leaf ⟨[704,385,176,76,42,25,7],705,705,[[514,1280,6144,1284,1296,1312,1344],[4128,2112,1536,1537,1538,1540,1544,1552,1792],[33,2050,132,264,80,1288],[65,2064,768,5120,770,772,776,800],[176,1025,4098,260,520],[7,136,272,96,4608,3072],[25,258,36,4160,1152,2560],[4097,130,1028,2056,528,320],[76,513,1026,4112,2080,1282],[2049,18,516,288,1088,4224],[385,2052,4104,1056,1568],[66,20,1032,544,2176,4352],[42,704,4100,1040,2304]],0x5a7192038649a8765432109a8765432108a9764532018a9765432107a9845630127a9846530217a9854631026a9872514037a9856431206a987521430a4017536982⟩)
private def part252 : BTree Row := (.leaf ⟨[304,200,164,84,42,25,7],305,579,[[4100,2056,528,1280,1281,1282,1344,1408],[33,12,768,5120,770,832,896],[1536,6144,1537,1538,1540,1544,1552,1568,1600,1664,1792],[304,2050,516,4160,1152,1153],[25,164,66,2304,4608,1090],[200,513,4098,1028,2064,769],[7,1040,320,4224,2560],[84,1025,514,4104,2080,384],[42,257,2052,4112,1088,640],[129,18,1056,2112,4352,641],[65,1026,264,544,2176],[4097,130,260,520,96,3072],[2049,258,1032,144,4128,576]],0x6a2981037546a2541073985a8306142975a9170842365a8031642795a9718042635a8791624035a8976124305a987643120a6298103754a6254107398a5830614297a5917084236a580316427900000000180a5971804263a5879162403a5897612430a5987643120a9208365417a98674532010000000017fa9280635471⟩)
private def part253 : BTree Row := (.leaf ⟨[769,200,164,84,42,25,7],770,770,[[200,769,4098,48,3072],[42,84,129,2560,5120],[2049,4352,1536,1538,1540,1544,1552,1568,1600,1664],[4097,2052,1280,1282,1288,1296,1312,1344,1408],[164,1025,66,4104,528,2304],[25,1026,4100,288,2112,640],[7,2064,544,320,1152],[514,12,272,2080,1088,4224],[258,1040,4128,576,2176],[2050,516,264,144,1056,4160],[130,1028,520,96,6144,1284],[65,260,1032,4112],[33,18,2056,384,4608]],0x5a9107324865a9170842368a9517032645a9031642788a9756123405a9638024718a9765432105a9683742015a9867342105a987643120⟩)
private def part254 : BTree Row := (.leaf ⟨[578,304,164,84,42,25,7],579,579,[[164,2050,1040,4160,768,769],[4098,136,2112,1536,1537,1552,1568,1792],[513,4104,2064,1280,1282,1344,1408],[7,520,144,2080,1088,4352],[25,578,1028,384,6144],[42,84,257,2176,4608,1281],[4097,264,544,192,3072],[33,130,12,320,2560,5120],[65,260,2056,528,1056,4224],[1025,18,516,72,4128,2304,1153],[304,129,2052,1032,1096,1544],[1026,4100,96,640,641,648,896],[2049,258,4112,1152,1160,1216,1664]],0x62a918573046a2981037546a2450173896a5241390786a9281750346a54231908757a918260435a8791624035a8976124305a987643120a6298013745a2690847315a5614239078⟩)
private def part255 : BTree Row := (.leaf ⟨[704,304,164,84,42,25,7],705,705,[[7,304,704,4104,3072],[18,1280,6144,1344,1408,1792],[42,84,257,2560,5120],[2176,4352,1536,1537,1538,1544,1552,1568],[164,4097,2050,1032,768],[129,1026,72,528,2304],[33,514,264,4112,2112,1152],[1025,258,516,2056,96,4224],[513,4098,260,136,2064,1088],[2049,130,1028,520,4128,320],[25,2052,1056,4160,384],[65,4100,1040,544],[66,12,144,2080,4608]],0x6271054a3986a298103754672541083a99a6782405139a6874205315673241a0989a7682514036a9281750349a8674532015672314a0899a7865214309a8765432106a9827150435a8791624035a8976124305a987643120a6298103754a6254107398a9678240513a9687420531⟩)
private def table : BTree Row := (.node (.node (.node (.node (.node (.node (.node (.node part0 part128) (.node part64 part192)) (.node (.node part32 part160) (.node part96 part224))) (.node (.node (.node part16 part144) (.node part80 part208)) (.node (.node part48 part176) (.node part112 part240)))) (.node (.node (.node (.node part8 part136) (.node part72 part200)) (.node (.node part40 part168) (.node part104 part232))) (.node (.node (.node part24 part152) (.node part88 part216)) (.node (.node part56 part184) (.node part120 part248))))) (.node (.node (.node (.node (.node part4 part132) (.node part68 part196)) (.node (.node part36 part164) (.node part100 part228))) (.node (.node (.node part20 part148) (.node part84 part212)) (.node (.node part52 part180) (.node part116 part244)))) (.node (.node (.node (.node part12 part140) (.node part76 part204)) (.node (.node part44 part172) (.node part108 part236))) (.node (.node (.node part28 part156) (.node part92 part220)) (.node (.node part60 part188) (.node part124 part252)))))) (.node (.node (.node (.node (.node (.node part2 part130) (.node part66 part194)) (.node (.node part34 part162) (.node part98 part226))) (.node (.node (.node part18 part146) (.node part82 part210)) (.node (.node part50 part178) (.node part114 part242)))) (.node (.node (.node (.node part10 part138) (.node part74 part202)) (.node (.node part42 part170) (.node part106 part234))) (.node (.node (.node part26 part154) (.node part90 part218)) (.node (.node part58 part186) (.node part122 part250))))) (.node (.node (.node (.node (.node part6 part134) (.node part70 part198)) (.node (.node part38 part166) (.node part102 part230))) (.node (.node (.node part22 part150) (.node part86 part214)) (.node (.node part54 part182) (.node part118 part246)))) (.node (.node (.node (.node part14 part142) (.node part78 part206)) (.node (.node part46 part174) (.node part110 part238))) (.node (.node (.node part30 part158) (.node part94 part222)) (.node (.node part62 part190) (.node part126 part254))))))) (.node (.node (.node (.node (.node (.node (.node part1 part129) (.node part65 part193)) (.node (.node part33 part161) (.node part97 part225))) (.node (.node (.node part17 part145) (.node part81 part209)) (.node (.node part49 part177) (.node part113 part241)))) (.node (.node (.node (.node part9 part137) (.node part73 part201)) (.node (.node part41 part169) (.node part105 part233))) (.node (.node (.node part25 part153) (.node part89 part217)) (.node (.node part57 part185) (.node part121 part249))))) (.node (.node (.node (.node (.node part5 part133) (.node part69 part197)) (.node (.node part37 part165) (.node part101 part229))) (.node (.node (.node part21 part149) (.node part85 part213)) (.node (.node part53 part181) (.node part117 part245)))) (.node (.node (.node (.node part13 part141) (.node part77 part205)) (.node (.node part45 part173) (.node part109 part237))) (.node (.node (.node part29 part157) (.node part93 part221)) (.node (.node part61 part189) (.node part125 part253)))))) (.node (.node (.node (.node (.node (.node part3 part131) (.node part67 part195)) (.node (.node part35 part163) (.node part99 part227))) (.node (.node (.node part19 part147) (.node part83 part211)) (.node (.node part51 part179) (.node part115 part243)))) (.node (.node (.node (.node part11 part139) (.node part75 part203)) (.node (.node part43 part171) (.node part107 part235))) (.node (.node (.node part27 part155) (.node part91 part219)) (.node (.node part59 part187) (.node part123 part251))))) (.node (.node (.node (.node (.node part7 part135) (.node part71 part199)) (.node (.node part39 part167) (.node part103 part231))) (.node (.node (.node part23 part151) (.node part87 part215)) (.node (.node part55 part183) (.node part119 part247)))) (.node (.node (.node (.node part15 part143) (.node part79 part207)) (.node (.node part47 part175) (.node part111 part239))) (.node (.node (.node part31 part159) (.node part95 part223)) (.node (.node part63 part191) (.node part127 part255))))))))

set_option maxHeartbeats 20000000 in
private def checked0 : PLift (visit (checkRow 7 table) part0 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked1 : PLift (visit (checkRow 7 table) part1 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked2 : PLift (visit (checkRow 7 table) part2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked3 : PLift (visit (checkRow 7 table) part3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked4 : PLift (visit (checkRow 7 table) part4 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked5 : PLift (visit (checkRow 7 table) part5 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked6 : PLift (visit (checkRow 7 table) part6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked7 : PLift (visit (checkRow 7 table) part7 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked8 : PLift (visit (checkRow 7 table) part8 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked9 : PLift (visit (checkRow 7 table) part9 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked10 : PLift (visit (checkRow 7 table) part10 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked11 : PLift (visit (checkRow 7 table) part11 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked12 : PLift (visit (checkRow 7 table) part12 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked13 : PLift (visit (checkRow 7 table) part13 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked14 : PLift (visit (checkRow 7 table) part14 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked15 : PLift (visit (checkRow 7 table) part15 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked16 : PLift (visit (checkRow 7 table) part16 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked17 : PLift (visit (checkRow 7 table) part17 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked18 : PLift (visit (checkRow 7 table) part18 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked19 : PLift (visit (checkRow 7 table) part19 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked20 : PLift (visit (checkRow 7 table) part20 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked21 : PLift (visit (checkRow 7 table) part21 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked22 : PLift (visit (checkRow 7 table) part22 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked23 : PLift (visit (checkRow 7 table) part23 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked24 : PLift (visit (checkRow 7 table) part24 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked25 : PLift (visit (checkRow 7 table) part25 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked26 : PLift (visit (checkRow 7 table) part26 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked27 : PLift (visit (checkRow 7 table) part27 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked28 : PLift (visit (checkRow 7 table) part28 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked29 : PLift (visit (checkRow 7 table) part29 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked30 : PLift (visit (checkRow 7 table) part30 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked31 : PLift (visit (checkRow 7 table) part31 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked32 : PLift (visit (checkRow 7 table) part32 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked33 : PLift (visit (checkRow 7 table) part33 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked34 : PLift (visit (checkRow 7 table) part34 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked35 : PLift (visit (checkRow 7 table) part35 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked36 : PLift (visit (checkRow 7 table) part36 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked37 : PLift (visit (checkRow 7 table) part37 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked38 : PLift (visit (checkRow 7 table) part38 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked39 : PLift (visit (checkRow 7 table) part39 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked40 : PLift (visit (checkRow 7 table) part40 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked41 : PLift (visit (checkRow 7 table) part41 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked42 : PLift (visit (checkRow 7 table) part42 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked43 : PLift (visit (checkRow 7 table) part43 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked44 : PLift (visit (checkRow 7 table) part44 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked45 : PLift (visit (checkRow 7 table) part45 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked46 : PLift (visit (checkRow 7 table) part46 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked47 : PLift (visit (checkRow 7 table) part47 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked48 : PLift (visit (checkRow 7 table) part48 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked49 : PLift (visit (checkRow 7 table) part49 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked50 : PLift (visit (checkRow 7 table) part50 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked51 : PLift (visit (checkRow 7 table) part51 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked52 : PLift (visit (checkRow 7 table) part52 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked53 : PLift (visit (checkRow 7 table) part53 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked54 : PLift (visit (checkRow 7 table) part54 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked55 : PLift (visit (checkRow 7 table) part55 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked56 : PLift (visit (checkRow 7 table) part56 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked57 : PLift (visit (checkRow 7 table) part57 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked58 : PLift (visit (checkRow 7 table) part58 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked59 : PLift (visit (checkRow 7 table) part59 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked60 : PLift (visit (checkRow 7 table) part60 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked61 : PLift (visit (checkRow 7 table) part61 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked62 : PLift (visit (checkRow 7 table) part62 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked63 : PLift (visit (checkRow 7 table) part63 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked64 : PLift (visit (checkRow 7 table) part64 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked65 : PLift (visit (checkRow 7 table) part65 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked66 : PLift (visit (checkRow 7 table) part66 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked67 : PLift (visit (checkRow 7 table) part67 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked68 : PLift (visit (checkRow 7 table) part68 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked69 : PLift (visit (checkRow 7 table) part69 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked70 : PLift (visit (checkRow 7 table) part70 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked71 : PLift (visit (checkRow 7 table) part71 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked72 : PLift (visit (checkRow 7 table) part72 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked73 : PLift (visit (checkRow 7 table) part73 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked74 : PLift (visit (checkRow 7 table) part74 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked75 : PLift (visit (checkRow 7 table) part75 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked76 : PLift (visit (checkRow 7 table) part76 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked77 : PLift (visit (checkRow 7 table) part77 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked78 : PLift (visit (checkRow 7 table) part78 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked79 : PLift (visit (checkRow 7 table) part79 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked80 : PLift (visit (checkRow 7 table) part80 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked81 : PLift (visit (checkRow 7 table) part81 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked82 : PLift (visit (checkRow 7 table) part82 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked83 : PLift (visit (checkRow 7 table) part83 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked84 : PLift (visit (checkRow 7 table) part84 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked85 : PLift (visit (checkRow 7 table) part85 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked86 : PLift (visit (checkRow 7 table) part86 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked87 : PLift (visit (checkRow 7 table) part87 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked88 : PLift (visit (checkRow 7 table) part88 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked89 : PLift (visit (checkRow 7 table) part89 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked90 : PLift (visit (checkRow 7 table) part90 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked91 : PLift (visit (checkRow 7 table) part91 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked92 : PLift (visit (checkRow 7 table) part92 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked93 : PLift (visit (checkRow 7 table) part93 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked94 : PLift (visit (checkRow 7 table) part94 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked95 : PLift (visit (checkRow 7 table) part95 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked96 : PLift (visit (checkRow 7 table) part96 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked97 : PLift (visit (checkRow 7 table) part97 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked98 : PLift (visit (checkRow 7 table) part98 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked99 : PLift (visit (checkRow 7 table) part99 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked100 : PLift (visit (checkRow 7 table) part100 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked101 : PLift (visit (checkRow 7 table) part101 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked102 : PLift (visit (checkRow 7 table) part102 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked103 : PLift (visit (checkRow 7 table) part103 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked104 : PLift (visit (checkRow 7 table) part104 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked105 : PLift (visit (checkRow 7 table) part105 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked106 : PLift (visit (checkRow 7 table) part106 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked107 : PLift (visit (checkRow 7 table) part107 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked108 : PLift (visit (checkRow 7 table) part108 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked109 : PLift (visit (checkRow 7 table) part109 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked110 : PLift (visit (checkRow 7 table) part110 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked111 : PLift (visit (checkRow 7 table) part111 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked112 : PLift (visit (checkRow 7 table) part112 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked113 : PLift (visit (checkRow 7 table) part113 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked114 : PLift (visit (checkRow 7 table) part114 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked115 : PLift (visit (checkRow 7 table) part115 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked116 : PLift (visit (checkRow 7 table) part116 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked117 : PLift (visit (checkRow 7 table) part117 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked118 : PLift (visit (checkRow 7 table) part118 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked119 : PLift (visit (checkRow 7 table) part119 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked120 : PLift (visit (checkRow 7 table) part120 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked121 : PLift (visit (checkRow 7 table) part121 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked122 : PLift (visit (checkRow 7 table) part122 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked123 : PLift (visit (checkRow 7 table) part123 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked124 : PLift (visit (checkRow 7 table) part124 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked125 : PLift (visit (checkRow 7 table) part125 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked126 : PLift (visit (checkRow 7 table) part126 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked127 : PLift (visit (checkRow 7 table) part127 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked128 : PLift (visit (checkRow 7 table) part128 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked129 : PLift (visit (checkRow 7 table) part129 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked130 : PLift (visit (checkRow 7 table) part130 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked131 : PLift (visit (checkRow 7 table) part131 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked132 : PLift (visit (checkRow 7 table) part132 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked133 : PLift (visit (checkRow 7 table) part133 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked134 : PLift (visit (checkRow 7 table) part134 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked135 : PLift (visit (checkRow 7 table) part135 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked136 : PLift (visit (checkRow 7 table) part136 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked137 : PLift (visit (checkRow 7 table) part137 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked138 : PLift (visit (checkRow 7 table) part138 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked139 : PLift (visit (checkRow 7 table) part139 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked140 : PLift (visit (checkRow 7 table) part140 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked141 : PLift (visit (checkRow 7 table) part141 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked142 : PLift (visit (checkRow 7 table) part142 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked143 : PLift (visit (checkRow 7 table) part143 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked144 : PLift (visit (checkRow 7 table) part144 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked145 : PLift (visit (checkRow 7 table) part145 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked146 : PLift (visit (checkRow 7 table) part146 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked147 : PLift (visit (checkRow 7 table) part147 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked148 : PLift (visit (checkRow 7 table) part148 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked149 : PLift (visit (checkRow 7 table) part149 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked150 : PLift (visit (checkRow 7 table) part150 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked151 : PLift (visit (checkRow 7 table) part151 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked152 : PLift (visit (checkRow 7 table) part152 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked153 : PLift (visit (checkRow 7 table) part153 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked154 : PLift (visit (checkRow 7 table) part154 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked155 : PLift (visit (checkRow 7 table) part155 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked156 : PLift (visit (checkRow 7 table) part156 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked157 : PLift (visit (checkRow 7 table) part157 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked158 : PLift (visit (checkRow 7 table) part158 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked159 : PLift (visit (checkRow 7 table) part159 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked160 : PLift (visit (checkRow 7 table) part160 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked161 : PLift (visit (checkRow 7 table) part161 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked162 : PLift (visit (checkRow 7 table) part162 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked163 : PLift (visit (checkRow 7 table) part163 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked164 : PLift (visit (checkRow 7 table) part164 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked165 : PLift (visit (checkRow 7 table) part165 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked166 : PLift (visit (checkRow 7 table) part166 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked167 : PLift (visit (checkRow 7 table) part167 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked168 : PLift (visit (checkRow 7 table) part168 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked169 : PLift (visit (checkRow 7 table) part169 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked170 : PLift (visit (checkRow 7 table) part170 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked171 : PLift (visit (checkRow 7 table) part171 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked172 : PLift (visit (checkRow 7 table) part172 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked173 : PLift (visit (checkRow 7 table) part173 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked174 : PLift (visit (checkRow 7 table) part174 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked175 : PLift (visit (checkRow 7 table) part175 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked176 : PLift (visit (checkRow 7 table) part176 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked177 : PLift (visit (checkRow 7 table) part177 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked178 : PLift (visit (checkRow 7 table) part178 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked179 : PLift (visit (checkRow 7 table) part179 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked180 : PLift (visit (checkRow 7 table) part180 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked181 : PLift (visit (checkRow 7 table) part181 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked182 : PLift (visit (checkRow 7 table) part182 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked183 : PLift (visit (checkRow 7 table) part183 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked184 : PLift (visit (checkRow 7 table) part184 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked185 : PLift (visit (checkRow 7 table) part185 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked186 : PLift (visit (checkRow 7 table) part186 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked187 : PLift (visit (checkRow 7 table) part187 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked188 : PLift (visit (checkRow 7 table) part188 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked189 : PLift (visit (checkRow 7 table) part189 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked190 : PLift (visit (checkRow 7 table) part190 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked191 : PLift (visit (checkRow 7 table) part191 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked192 : PLift (visit (checkRow 7 table) part192 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked193 : PLift (visit (checkRow 7 table) part193 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked194 : PLift (visit (checkRow 7 table) part194 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked195 : PLift (visit (checkRow 7 table) part195 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked196 : PLift (visit (checkRow 7 table) part196 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked197 : PLift (visit (checkRow 7 table) part197 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked198 : PLift (visit (checkRow 7 table) part198 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked199 : PLift (visit (checkRow 7 table) part199 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked200 : PLift (visit (checkRow 7 table) part200 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked201 : PLift (visit (checkRow 7 table) part201 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked202 : PLift (visit (checkRow 7 table) part202 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked203 : PLift (visit (checkRow 7 table) part203 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked204 : PLift (visit (checkRow 7 table) part204 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked205 : PLift (visit (checkRow 7 table) part205 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked206 : PLift (visit (checkRow 7 table) part206 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked207 : PLift (visit (checkRow 7 table) part207 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked208 : PLift (visit (checkRow 7 table) part208 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked209 : PLift (visit (checkRow 7 table) part209 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked210 : PLift (visit (checkRow 7 table) part210 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked211 : PLift (visit (checkRow 7 table) part211 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked212 : PLift (visit (checkRow 7 table) part212 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked213 : PLift (visit (checkRow 7 table) part213 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked214 : PLift (visit (checkRow 7 table) part214 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked215 : PLift (visit (checkRow 7 table) part215 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked216 : PLift (visit (checkRow 7 table) part216 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked217 : PLift (visit (checkRow 7 table) part217 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked218 : PLift (visit (checkRow 7 table) part218 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked219 : PLift (visit (checkRow 7 table) part219 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked220 : PLift (visit (checkRow 7 table) part220 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked221 : PLift (visit (checkRow 7 table) part221 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked222 : PLift (visit (checkRow 7 table) part222 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked223 : PLift (visit (checkRow 7 table) part223 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked224 : PLift (visit (checkRow 7 table) part224 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked225 : PLift (visit (checkRow 7 table) part225 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked226 : PLift (visit (checkRow 7 table) part226 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked227 : PLift (visit (checkRow 7 table) part227 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked228 : PLift (visit (checkRow 7 table) part228 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked229 : PLift (visit (checkRow 7 table) part229 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked230 : PLift (visit (checkRow 7 table) part230 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked231 : PLift (visit (checkRow 7 table) part231 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked232 : PLift (visit (checkRow 7 table) part232 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked233 : PLift (visit (checkRow 7 table) part233 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked234 : PLift (visit (checkRow 7 table) part234 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked235 : PLift (visit (checkRow 7 table) part235 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked236 : PLift (visit (checkRow 7 table) part236 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked237 : PLift (visit (checkRow 7 table) part237 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked238 : PLift (visit (checkRow 7 table) part238 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked239 : PLift (visit (checkRow 7 table) part239 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked240 : PLift (visit (checkRow 7 table) part240 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked241 : PLift (visit (checkRow 7 table) part241 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked242 : PLift (visit (checkRow 7 table) part242 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked243 : PLift (visit (checkRow 7 table) part243 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked244 : PLift (visit (checkRow 7 table) part244 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked245 : PLift (visit (checkRow 7 table) part245 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked246 : PLift (visit (checkRow 7 table) part246 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked247 : PLift (visit (checkRow 7 table) part247 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked248 : PLift (visit (checkRow 7 table) part248 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked249 : PLift (visit (checkRow 7 table) part249 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked250 : PLift (visit (checkRow 7 table) part250 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked251 : PLift (visit (checkRow 7 table) part251 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked252 : PLift (visit (checkRow 7 table) part252 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked253 : PLift (visit (checkRow 7 table) part253 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked254 : PLift (visit (checkRow 7 table) part254 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 20000000 in
private def checked255 : PLift (visit (checkRow 7 table) part255 = true) := ⟨by decide +kernel⟩

private theorem checked : visit (checkRow 7 table) table = true := by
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

private theorem certified (I : Instance 7) : Colored I.lines := by
  have hroot : (table.get? 0).map (fun r => (r.pre,r.start)) = some ([7],8) := by decide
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
      rcases I.bigType x hx with he | ht
      · simp [hroot.1,he]
      · have hmin : triples.all (fun a => decide (7 ≤ a)) = true := by decide
        have hle : 7 ≤ x := of_decide_eq_true (List.all_eq_true.mp hmin x ht)
        have : x = 7 := by omega
        simp [hroot.1,this]

end Prefix13

open Prefix13 Finset in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
  classical
  intro L hs hl _ _ _ hcount hmax hw
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (L.filter (fun b => 3 ≤ b.card)).card by omega)
  have hbL := (Finset.mem_filter.mp hb).1
  have hb3 := le_antisymm (hmax b hbL) (Finset.mem_filter.mp hb).2
  exact transfer L hs hl b hbL 3 7 hb3 (by decide)
    (fun a ha h3 _ => le_antisymm (hmax a ha) h3) hw.le (by decide +kernel) (by decide) certified
