import OMAStatements.S_mo_441235

-- Problem: Large values of characters of the symmetric group (MO 441235)
-- Upstream: formal-conjectures statements/mo-441235.lean:0 (declaration OMA.S_mo_441235.main)
-- Credit: @kent234535

open CategoryTheory BigOperators
open scoped Finset

namespace OMA.Mo441235Proof

open OMA.S_mo_441235

noncomputable section

/-! ## Part 1: Centralizer order and partition fibers in `S n` -/

/-- The partition of `n` associated to a permutation `g : S n`. -/
def permPart {n : ℕ} (g : S n) : Nat.Partition n where
  parts := g.partition.parts
  parts_pos := g.partition.parts_pos
  parts_sum := by simpa using g.partition.parts_sum

@[simp]
lemma permPart_parts {n : ℕ} (g : S n) : (permPart g).parts = g.partition.parts := rfl

lemma permPart_eq_iff_isConj {n : ℕ} {g h : S n} :
    permPart g = permPart h ↔ IsConj g h := by
  rw [Equiv.Perm.partition_eq_of_isConj, Nat.Partition.ext_iff, Nat.Partition.ext_iff]
  rfl

lemma permPart_inv {n : ℕ} (g : S n) : permPart g⁻¹ = permPart g := by
  rw [permPart_eq_iff_isConj, Equiv.Perm.isConj_iff_cycleType_eq, Equiv.Perm.cycleType_inv]

lemma permPart_conj {n : ℕ} (g h : S n) : permPart (h * g * h⁻¹) = permPart g := by
  rw [permPart_eq_iff_isConj]
  exact isConj_iff.mpr ⟨h⁻¹, by group⟩

lemma centralizerOrder_eq_nat_card {n : ℕ} (g : S n) :
    centralizerOrder g.partition.parts = Nat.card (Subgroup.centralizer ({g} : Set (S n))) := by
  rw [Equiv.Perm.nat_card_centralizer g, centralizerOrder, Equiv.Perm.parts_partition,
    Fintype.card_fin, ← Equiv.Perm.sum_cycleType]
  set k := n - g.cycleType.sum
  have h1_not_mem : (1 : ℕ) ∉ g.cycleType := fun h => by
    have := Equiv.Perm.two_le_of_mem_cycleType h
    omega
  have hprod : (g.cycleType + Multiset.replicate k 1).prod = g.cycleType.prod := by
    rw [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  rw [hprod]
  by_cases hk : k = 0
  · rw [hk]
    simp
  · have htoFinset :
        (g.cycleType + Multiset.replicate k 1).toFinset = insert 1 g.cycleType.toFinset := by
      ext m
      simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate,
        Finset.mem_insert, hk, ne_eq, not_false_eq_true, true_and]
      tauto
    have h1_not_fin : (1 : ℕ) ∉ g.cycleType.toFinset := by
      simpa using h1_not_mem
    rw [htoFinset, Finset.prod_insert h1_not_fin]
    have hcount1 : (g.cycleType + Multiset.replicate k 1).count 1 = k := by
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr h1_not_mem, zero_add,
        Multiset.count_replicate_self]
    have hprod_rest :
        ∏ j ∈ g.cycleType.toFinset, ((g.cycleType + Multiset.replicate k 1).count j).factorial =
          ∏ j ∈ g.cycleType.toFinset, (g.cycleType.count j).factorial := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hj1 : j ≠ 1 := fun h => h1_not_fin (h ▸ hj)
      rw [Multiset.count_add, Multiset.count_replicate, if_neg hj1.symm, add_zero]
    rw [hcount1, hprod_rest]
    ring

lemma exists_perm_with_permPart {n : ℕ} (μ : Nat.Partition n) :
    ∃ g : S n, permPart g = μ := by
  set m := μ.parts.filter (2 ≤ ·)
  have hm_sum : m.sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← μ.parts_sum, ← Multiset.filter_add_not (2 ≤ ·) μ.parts,
      Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hm_ge2 : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨hm_sum, hm_ge2⟩
  refine ⟨g, ?_⟩
  ext1
  rw [permPart_parts, Equiv.Perm.parts_partition, Fintype.card_fin, ← Equiv.Perm.sum_cycleType, hg]
  have hnot2 : μ.parts.filter (fun a => ¬ 2 ≤ a) = Multiset.replicate (μ.parts.count 1) 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Multiset.count_eq_card_filter_eq]
      congr 1
      refine Multiset.filter_congr fun a ha => ?_
      have hpos : 0 < a := μ.parts_pos ha
      omega
    · have hmem := (Multiset.mem_filter.mp ha).1
      have hlt := (Multiset.mem_filter.mp ha).2
      have hpos := μ.parts_pos hmem
      omega
  have hsplit : m + Multiset.replicate (μ.parts.count 1) 1 = μ.parts := by
    rw [← hnot2]
    exact Multiset.filter_add_not _ _
  have hcount : μ.parts.count 1 = n - m.sum := by
    have hsum := congr_arg Multiset.sum hsplit
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, μ.parts_sum] at hsum
    omega
  rw [← hcount]
  exact hsplit

lemma centralizerOrder_pos {n : ℕ} (μ : Nat.Partition n) :
    0 < centralizerOrder μ.parts := by
  obtain ⟨g, rfl⟩ := exists_perm_with_permPart μ
  rw [permPart_parts, centralizerOrder_eq_nat_card g]
  exact Nat.card_pos

lemma card_permPart_fiber_mul {n : ℕ} (μ : Nat.Partition n) :
    #(Finset.univ.filter (fun g : S n => permPart g = μ)) * centralizerOrder μ.parts =
      n.factorial := by
  obtain ⟨g, rfl⟩ := exists_perm_with_permPart μ
  have hcard :
      #(Finset.univ.filter (fun h : S n => permPart h = permPart g)) =
        Nat.card {h : S n | IsConj g h} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun h => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [permPart_eq_iff_isConj, isConj_comm]
  rw [hcard, permPart_parts, centralizerOrder_eq_nat_card g, Equiv.Perm.nat_card_centralizer g]
  simpa [Fintype.card_fin] using Equiv.Perm.card_isConj_mul_eq g

/-! ## Part 2: Sorted `n`-tuples `PartN n`, bijection with `Nat.Partition n`, and Vandermonde -/

/-- Partitions of `n` represented as antitone `n`-tuples summing to `n`. -/
abbrev PartN (n : ℕ) := { lam : Fin n → ℕ // Antitone lam ∧ ∑ i : Fin n, lam i = n }

/-- The staircase exponent `δ_n(i) = n - 1 - i`. -/
def deltaExp (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => n - 1 - i.val)

@[simp]
lemma deltaExp_apply (n : ℕ) (i : Fin n) : deltaExp n i = n - 1 - i.val := rfl

/-- The Frobenius exponent `λ + δ_n`. -/
def frobExp (n : ℕ) (lam : PartN n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => lam.1 i + (n - 1 - i.val))

@[simp]
lemma frobExp_apply (n : ℕ) (lam : PartN n) (i : Fin n) :
    frobExp n lam i = lam.1 i + (n - 1 - i.val) := rfl

lemma frobExp_strictAnti (n : ℕ) (lam : PartN n) : StrictAnti (frobExp n lam) := by
  intro i j hij
  simp only [frobExp_apply]
  have hle : lam.1 j ≤ lam.1 i := lam.2.1 hij.le
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hij' : i.val < j.val := hij
  omega

lemma frobExp_injective (n : ℕ) : Function.Injective (frobExp n) := by
  intro a b hab
  apply Subtype.ext
  funext i
  have h := congr_arg (fun e : Fin n →₀ ℕ => e i) hab
  simp only [frobExp_apply] at h
  omega

lemma frobExp_sum (n : ℕ) (lam : PartN n) :
    ∑ i : Fin n, frobExp n lam i = n + ∑ i : Fin n, deltaExp n i := by
  simp only [frobExp_apply, deltaExp_apply, Finset.sum_add_distrib, lam.2.2]

/-- Map a sorted `n`-tuple to a `Nat.Partition n` by keeping positive entries. -/
def partNToPartition (n : ℕ) (lam : PartN n) : Nat.Partition n where
  parts := (Finset.univ.val.map lam.1).filter (0 < ·)
  parts_pos ha := (Multiset.mem_filter.mp ha).2
  parts_sum := by
    have hzero : ((Finset.univ.val.map lam.1).filter (fun x => ¬ 0 < x)).sum = 0 := by
      apply Multiset.sum_eq_zero
      intro x hx
      have := (Multiset.mem_filter.mp hx).2
      omega
    have hsplit := congr_arg Multiset.sum
      (Multiset.filter_add_not (fun x : ℕ => 0 < x) (Finset.univ.val.map lam.1))
    rw [Multiset.sum_add, hzero, add_zero] at hsplit
    rw [hsplit]
    exact lam.2.2

/-- Map a `Nat.Partition n` to a sorted `n`-tuple by sorting descending and zero-padding. -/
def partitionToPartN (n : ℕ) (μ : Nat.Partition n) : PartN n :=
  let L : List ℕ := μ.parts.sort (· ≥ ·)
  have hL_perm : (L : Multiset ℕ) = μ.parts := Multiset.sort_eq μ.parts (· ≥ ·)
  have hL_sum : L.sum = n := by
    rw [← Multiset.sum_coe, hL_perm, μ.parts_sum]
  have hL_pos : ∀ x ∈ L, 0 < x := fun x hx => by
    have : x ∈ (L : Multiset ℕ) := Multiset.mem_coe.mpr hx
    rw [hL_perm] at this
    exact μ.parts_pos this
  have hL_len : L.length ≤ n := by
    rw [← hL_sum]
    have hle : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.sum_cons]
        have ha : 1 ≤ a := hl a List.mem_cons_self
        have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
        omega
    exact hle L hL_pos
  ⟨fun i => L.getD i.val 0,
    by
      intro i j hij
      have hpair : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort μ.parts (· ≥ ·)
      simp only [List.getD_eq_getElem?_getD]
      by_cases hj : j.val < L.length
      · have hi : i.val < L.length := lt_of_le_of_lt hij hj
        simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hpair i.val j.val hi hj hlt
      · simp only [List.getElem?_eq_none (le_of_not_gt hj), Option.getD_none]
        exact Nat.zero_le _,
    by
      have hsum_fin : ∑ i : Fin n, L.getD i.val 0 = ∑ k ∈ Finset.range n, L.getD k 0 :=
        Fin.sum_univ_eq_sum_range (fun k => L.getD k 0) n
      rw [hsum_fin, ← Finset.sum_subset (Finset.range_mono hL_len)]
      · rw [← Fin.sum_univ_eq_sum_range]
        have hget : ∀ i : Fin L.length, L.getD i.val 0 = L[i.val] := fun i => by
          simp [List.getD_eq_getElem?_getD, i.isLt]
        simp_rw [hget]
        rw [← List.sum_ofFn, List.ofFn_getElem]
        exact hL_sum
      · intro k _ hk
        simp only [Finset.mem_range, not_lt] at hk
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]⟩

lemma list_eq_of_antitone_perm {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·)) (hp : l₁.Perm l₂) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ h12 h21 => le_antisymm h21 h12) h₁ h₂

lemma fin_univ_map_eq_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    Finset.univ.val.map f = ((List.ofFn f) : Multiset α) := by
  have h : (Finset.univ : Finset (Fin n)).val = ((List.finRange n) : Multiset (Fin n)) := rfl
  rw [h, Multiset.map_coe, List.ofFn_eq_map]

def partN_equiv_partition (n : ℕ) : PartN n ≃ Nat.Partition n where
  toFun := partNToPartition n
  invFun := partitionToPartN n
  left_inv lam := by
    apply Subtype.ext
    have hmult :
        Finset.univ.val.map (partitionToPartN n (partNToPartition n lam)).1 =
          Finset.univ.val.map lam.1 := by
      have hpos_eq :
          (Finset.univ.val.map (partitionToPartN n (partNToPartition n lam)).1).filter (0 < ·) =
            (Finset.univ.val.map lam.1).filter (0 < ·) := by
        set μ := partNToPartition n lam
        set L := μ.parts.sort (· ≥ ·)
        have hL_perm : (L : Multiset ℕ) = μ.parts := Multiset.sort_eq μ.parts (· ≥ ·)
        have hL_pos : ∀ x ∈ L, 0 < x := fun x hx =>
          μ.parts_pos (hL_perm ▸ Multiset.mem_coe.mpr hx)
        have hL_len : L.length ≤ n := by
          have hsum : L.sum = n := by rw [← Multiset.sum_coe, hL_perm, μ.parts_sum]
          have hle : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons a t ih =>
              have ha := hl a List.mem_cons_self
              have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
              simp only [List.length_cons, List.sum_cons]
              omega
          exact hsum ▸ hle L hL_pos
        have hlist :
            (Finset.univ.val.map (fun i : Fin n => L.getD i.val 0)).filter (0 < ·) =
              (L : Multiset ℕ) := by
          rw [fin_univ_map_eq_ofFn, Multiset.filter_coe]
          congr 1
          have hsplit : List.ofFn (fun i : Fin n => L.getD i.val 0) =
              L ++ List.replicate (n - L.length) 0 := by
            apply List.ext_getElem
            · simp [Nat.add_sub_of_le hL_len]
            · intro i hi1 hi2
              simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
              by_cases hi : i < L.length
              · simp [List.getElem?_eq_getElem hi, List.getElem_append_left hi]
              · have hge : L.length ≤ i := le_of_not_gt hi
                simp [List.getElem?_eq_none hge, List.getElem_append_right hge]
          rw [hsplit, List.filter_append]
          have hf1 : L.filter (fun x => decide (0 < x)) = L :=
            List.filter_eq_self.mpr fun x hx => decide_eq_true (hL_pos x hx)
          have hf2 : (List.replicate (n - L.length) 0).filter (fun x => decide (0 < x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            rw [List.eq_of_mem_replicate hx]
            decide
          simp [hf1, hf2]
        exact hlist.trans hL_perm
      ext x
      by_cases hx : x = 0
      · subst hx
        have hcard1 : (Finset.univ.val.map (partitionToPartN n (partNToPartition n lam)).1).card =
            n := by simp
        have hcard2 : (Finset.univ.val.map lam.1).card = n := by simp
        have hs1 := congr_arg Multiset.card
          (Multiset.filter_add_not (fun a : ℕ => 0 < a)
            (Finset.univ.val.map (partitionToPartN n (partNToPartition n lam)).1))
        have hs2 := congr_arg Multiset.card
          (Multiset.filter_add_not (fun a : ℕ => 0 < a) (Finset.univ.val.map lam.1))
        rw [Multiset.card_add, hcard1] at hs1
        rw [Multiset.card_add, hcard2] at hs2
        have hzero_count : ∀ f : Fin n → ℕ,
            ((Finset.univ.val.map f).filter (fun a => ¬ 0 < a)).card =
              (Finset.univ.val.map f).count 0 := fun f => by
          rw [Multiset.count_eq_card_filter_eq]
          congr 1
          exact Multiset.filter_congr fun a _ => by omega
        rw [hzero_count, hpos_eq] at hs1
        rw [hzero_count] at hs2
        omega
      · have hpos : 0 < x := Nat.pos_of_ne_zero hx
        have hc := congr_arg (Multiset.count x) hpos_eq
        rw [Multiset.count_filter_of_pos hpos, Multiset.count_filter_of_pos hpos] at hc
        exact hc
    have hperm :
        (List.ofFn (partitionToPartN n (partNToPartition n lam)).1).Perm (List.ofFn lam.1) := by
      rw [← Multiset.coe_eq_coe, ← fin_univ_map_eq_ofFn, ← fin_univ_map_eq_ofFn]
      exact hmult
    have hpw : ∀ f : PartN n, (List.ofFn f.1).Pairwise (· ≥ ·) := fun f => by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      exact f.2.1 (Fin.mk_le_mk.mpr hij.le)
    have hlist_eq := list_eq_of_antitone_perm (hpw _) (hpw _) hperm
    funext i
    have := congr_arg (fun l : List ℕ => l[i.val]?) hlist_eq
    simpa [List.getElem?_ofFn, i.isLt] using this
  right_inv μ := by
    ext1
    set L := μ.parts.sort (· ≥ ·)
    have hL_perm : (L : Multiset ℕ) = μ.parts := Multiset.sort_eq μ.parts (· ≥ ·)
    have hL_pos : ∀ x ∈ L, 0 < x := fun x hx =>
      μ.parts_pos (hL_perm ▸ Multiset.mem_coe.mpr hx)
    have hL_len : L.length ≤ n := by
      have hsum : L.sum = n := by rw [← Multiset.sum_coe, hL_perm, μ.parts_sum]
      have hle : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t ih =>
          have ha := hl a List.mem_cons_self
          have ht := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          simp only [List.length_cons, List.sum_cons]
          omega
      exact hsum ▸ hle L hL_pos
    change (Finset.univ.val.map (fun i : Fin n => L.getD i.val 0)).filter (0 < ·) = μ.parts
    rw [fin_univ_map_eq_ofFn, Multiset.filter_coe, ← hL_perm]
    congr 1
    have hsplit : List.ofFn (fun i : Fin n => L.getD i.val 0) =
        L ++ List.replicate (n - L.length) 0 := by
      apply List.ext_getElem
      · simp [Nat.add_sub_of_le hL_len]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
        by_cases hi : i < L.length
        · simp [List.getElem?_eq_getElem hi, List.getElem_append_left hi]
        · have hge : L.length ≤ i := le_of_not_gt hi
          simp [List.getElem?_eq_none hge, List.getElem_append_right hge]
    rw [hsplit, List.filter_append]
    have hf1 : L.filter (fun x => decide (0 < x)) = L :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (hL_pos x hx)
    have hf2 : (List.replicate (n - L.length) 0).filter (fun x => decide (0 < x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.eq_of_mem_replicate hx]
      decide
    simp [hf1, hf2]

instance (n : ℕ) : Fintype (PartN n) :=
  Fintype.ofEquiv (Nat.Partition n) (partN_equiv_partition n).symm

lemma card_partN (n : ℕ) : Fintype.card (PartN n) = Fintype.card (Nat.Partition n) :=
  Fintype.card_congr (partN_equiv_partition n)

/-- Generic Vandermonde product `∏_{i < j} (x i - x j)` over any commutative ring `R`. -/
def vandermondeRing {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    (x ij.1 - x ij.2)

lemma vandermondeRing_eq_det {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    vandermondeRing x = Matrix.det (Matrix.of fun (i j : Fin n) => x i ^ (n - 1 - j.val)) := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => x i ^ (n - 1 - j.val)
  have hsub : M.submatrix Fin.revPerm Fin.revPerm = Matrix.vandermonde (x ∘ Fin.rev) := by
    ext i j
    simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.vandermonde_apply,
      Function.comp_apply, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    have hj : j.val < n := j.isLt
    omega
  have hdet_eq : Matrix.det M = Matrix.det (Matrix.vandermonde (x ∘ Fin.rev)) := by
    have hsplit : M.submatrix Fin.revPerm Fin.revPerm =
        (M.submatrix Fin.revPerm id).submatrix id Fin.revPerm := rfl
    rw [← hsub, hsplit, Matrix.det_permute', Matrix.det_permute, ← mul_assoc]
    have hsq : (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : R) *
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : R) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
        simp [h]
    rw [hsq, one_mul]
  rw [hdet_eq, Matrix.det_vandermonde, vandermondeRing, Finset.prod_sigma']
  symm
  refine Finset.prod_bij (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.rev_lt_rev.mpr hp
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    cases p₁; cases p₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨Fin.rev_injective h.2, Fin.rev_injective h.1⟩
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    refine ⟨⟨Fin.rev ij.2, Fin.rev ij.1⟩, ?_, by simp⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
    exact Fin.rev_lt_rev.mpr hij
  · intro p _; rfl

lemma vandermondeRing_eq_sum {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    vandermondeRing x =
      ∑ σ : S n, (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, x i ^ (n - 1 - (σ i).val) := by
  rw [vandermondeRing_eq_det, Matrix.det_apply]
  refine (Equiv.sum_comp (Equiv.inv (S n)) _).symm.trans ?_
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, Matrix.of_apply]
  congr 1
  have hprod := Equiv.prod_comp σ⁻¹ (fun j : Fin n => x j ^ (n - 1 - (σ j).val))
  simpa using hprod

lemma vandermondeRing_perm {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (σ : S n) :
    vandermondeRing (x ∘ σ) = (Equiv.Perm.sign σ : ℤ) • vandermondeRing x := by
  rw [vandermondeRing_eq_det, vandermondeRing_eq_det]
  have h : (Matrix.of fun (i j : Fin n) => (x ∘ σ) i ^ (n - 1 - j.val)) =
      (Matrix.of fun (i j : Fin n) => x i ^ (n - 1 - j.val)).submatrix σ id := by
    ext i j; rfl
  rw [h, Matrix.det_permute]
  simp [zsmul_eq_mul]

/-- The Vandermonde polynomial `∏_{i < j} (X i - X j)` over `ℤ`. -/
def vandermondePoly (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  vandermondeRing (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ)

lemma frobeniusPolynomial_eq (n : ℕ) (parts : Multiset ℕ) :
    frobeniusPolynomial n parts = vandermondePoly n * (parts.map (powerSum n)).prod := rfl

/-- Permuted staircase exponent `δ_n ∘ σ`. -/
def permDeltaExp (n : ℕ) (σ : S n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => n - 1 - (σ i).val)

@[simp]
lemma permDeltaExp_apply (n : ℕ) (σ : S n) (i : Fin n) :
    permDeltaExp n σ i = n - 1 - (σ i).val := rfl

lemma permDeltaExp_sum (n : ℕ) (σ : S n) :
    ∑ i : Fin n, permDeltaExp n σ i = ∑ i : Fin n, deltaExp n i := by
  simp only [permDeltaExp_apply, deltaExp_apply]
  exact Equiv.sum_comp σ (fun j : Fin n => n - 1 - j.val)

lemma prod_X_pow_eq_monomial {R : Type*} [CommSemiring R] {n : ℕ} (e : Fin n →₀ ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (e i)) =
      MvPolynomial.monomial e (1 : R) := by
  simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype]

lemma vandermondePoly_eq_sum (n : ℕ) :
    vandermondePoly n =
      ∑ σ : S n, MvPolynomial.monomial (permDeltaExp n σ) (Equiv.Perm.sign σ : ℤ) := by
  rw [vandermondePoly, vandermondeRing_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - (σ i).val)) =
      MvPolynomial.monomial (permDeltaExp n σ) (1 : ℤ) :=
    prod_X_pow_eq_monomial (permDeltaExp n σ)
  rw [hprod, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

lemma powerSum_rename (n j : ℕ) (σ : S n) :
    MvPolynomial.rename σ (powerSum n j) = powerSum n j := by
  simp only [powerSum, map_sum, map_pow, MvPolynomial.rename_X]
  exact Equiv.sum_comp σ (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ j)

lemma powerSumProd_rename (n : ℕ) (parts : Multiset ℕ) (σ : S n) :
    MvPolynomial.rename σ (parts.map (powerSum n)).prod = (parts.map (powerSum n)).prod := by
  induction parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, powerSum_rename, ih]

lemma vandermondePoly_rename (n : ℕ) (σ : S n) :
    MvPolynomial.rename σ (vandermondePoly n) = (Equiv.Perm.sign σ : ℤ) • vandermondePoly n := by
  have h : MvPolynomial.rename σ (vandermondePoly n) =
      vandermondeRing ((MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) ∘ σ) := by
    simp only [vandermondePoly, vandermondeRing, map_prod, map_sub, MvPolynomial.rename_X,
      Function.comp_apply]
  rw [h, vandermondeRing_perm]
  rfl

lemma frobeniusPolynomial_rename (n : ℕ) (parts : Multiset ℕ) (σ : S n) :
    MvPolynomial.rename σ (frobeniusPolynomial n parts) =
      (Equiv.Perm.sign σ : ℤ) • frobeniusPolynomial n parts := by
  rw [frobeniusPolynomial_eq, map_mul, vandermondePoly_rename, powerSumProd_rename,
    smul_mul_assoc]

lemma coeff_rename_perm {R : Type*} [CommRing R] {n : ℕ} (P : MvPolynomial (Fin n) R)
    (σ : S n) (b : Fin n →₀ ℕ) :
    (MvPolynomial.rename σ P).coeff b =
      P.coeff (Finsupp.equivFunOnFinite.symm (fun i => b (σ i))) := by
  have hmap : Finsupp.mapDomain σ (Finsupp.equivFunOnFinite.symm (fun i => b (σ i))) = b := by
    ext j
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  conv_lhs => rw [← hmap]
  exact MvPolynomial.coeff_rename_mapDomain _ σ.injective _ _

lemma frobeniusPolynomial_coeff_perm (n : ℕ) (parts : Multiset ℕ) (σ : S n) (b : Fin n →₀ ℕ) :
    (frobeniusPolynomial n parts).coeff (Finsupp.equivFunOnFinite.symm (fun i => b (σ i))) =
      (Equiv.Perm.sign σ : ℤ) * (frobeniusPolynomial n parts).coeff b := by
  rw [← coeff_rename_perm, frobeniusPolynomial_rename, MvPolynomial.coeff_smul, smul_eq_mul]

lemma powerSum_isHomogeneous (n j : ℕ) : (powerSum n j).IsHomogeneous j := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  simpa using (MvPolynomial.isHomogeneous_X ℤ i).pow j

lemma powerSumProd_isHomogeneous (n : ℕ) (parts : Multiset ℕ) :
    (parts.map (powerSum n)).prod.IsHomogeneous parts.sum := by
  induction parts using Multiset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_one]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact (powerSum_isHomogeneous n a).mul ih

lemma vandermondePoly_isHomogeneous (n : ℕ) :
    (vandermondePoly n).IsHomogeneous (∑ i : Fin n, deltaExp n i) := by
  rw [vandermondePoly_eq_sum]
  apply MvPolynomial.IsHomogeneous.sum
  intro σ _
  apply MvPolynomial.isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum]
  exact permDeltaExp_sum n σ

lemma frobeniusPolynomial_isHomogeneous (n : ℕ) (parts : Multiset ℕ) :
    (frobeniusPolynomial n parts).IsHomogeneous (∑ i : Fin n, deltaExp n i + parts.sum) :=
  (vandermondePoly_isHomogeneous n).mul (powerSumProd_isHomogeneous n parts)

lemma strictAnti_fin_sub_le {n : ℕ} {f : Fin n → ℕ} (hf : StrictAnti f) :
    ∀ (i j : Fin n), i ≤ j → f j + (j.val - i.val) ≤ f i := by
  intro i j hij
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j.val = i.val + k := ⟨j.val - i.val, by omega⟩
  have hstep : ∀ (k : ℕ) (a : Fin n) (h : a.val + k < n),
      f ⟨a.val + k, h⟩ + k ≤ f a := by
    intro k
    induction k with
    | zero => intro a _; simp
    | succ k ih =>
      intro a h
      have h1 : a.val + k < n := by omega
      have hlt : f ⟨a.val + (k + 1), h⟩ < f ⟨a.val + k, h1⟩ :=
        hf (Fin.mk_lt_mk.mpr (by omega))
      have h2 := ih a h1
      omega
  have hj_eq : j = ⟨i.val + k, by omega⟩ := Fin.ext hk
  rw [hj_eq]
  have := hstep k i (by omega)
  simpa [hk] using this

lemma exists_partN_of_mem_support {n : ℕ} {parts : Multiset ℕ} (hsum : parts.sum = n)
    {b : Fin n →₀ ℕ} (hb : b ∈ (frobeniusPolynomial n parts).support) :
    ∃ lam : PartN n,
      ((frobeniusPolynomial n parts).coeff b).natAbs =
        ((frobeniusPolynomial n parts).coeff (frobExp n lam)).natAbs := by
  have hb_ne : (frobeniusPolynomial n parts).coeff b ≠ 0 := MvPolynomial.mem_support_iff.mp hb
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    have hfix : Finsupp.equivFunOnFinite.symm (fun k => b (Equiv.swap i j k)) = b := by
      ext k
      change b (Equiv.swap i j k) = b k
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hij]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hcoeff := frobeniusPolynomial_coeff_perm n parts (Equiv.swap i j) b
    rw [hfix, Equiv.Perm.sign_swap hne] at hcoeff
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at hcoeff
    omega
  have hb_sum : ∑ i : Fin n, b i = n + ∑ i : Fin n, deltaExp n i := by
    have hdeg := frobeniusPolynomial_isHomogeneous n parts hb_ne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hdeg
    simp only [smul_eq_mul, Pi.one_apply, mul_one] at hdeg
    omega
  let s : Finset ℕ := Finset.univ.image b
  have hs_card : s.card = n := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃o s := s.orderIsoOfFin hs_card
  let f : Fin n → ℕ := fun i => (e (Fin.rev i)).1
  have hf_strictAnti : StrictAnti f := fun i j hij =>
    e.strictMono (Fin.rev_lt_rev.mpr hij)
  let bEquiv : Fin n ≃ s := Equiv.ofBijective (fun i => ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩)
    ⟨fun i j h => hb_inj (congr_arg Subtype.val h), fun y => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.2
      exact ⟨i, Subtype.ext hi⟩⟩
  let σ : S n := (Fin.revPerm.trans e.toEquiv).trans bEquiv.symm
  have hσ_apply : ∀ i : Fin n, b (σ i) = f i := fun i =>
    congr_arg Subtype.val (bEquiv.apply_symm_apply (e (Fin.rev i)))
  have hf_ge : ∀ i : Fin n, n - 1 - i.val ≤ f i := by
    intro i
    have hi : i.val < n := i.isLt
    let lastFin : Fin n := ⟨n - 1, by omega⟩
    have hle := strictAnti_fin_sub_le hf_strictAnti i lastFin
      (Fin.le_iff_val_le_val.mpr (show i.val ≤ n - 1 by omega))
    dsimp only [lastFin] at hle
    omega
  let lam : PartN n :=
    ⟨fun i => f i - (n - 1 - i.val),
      by
        intro i j hij
        dsimp only
        have hle := strictAnti_fin_sub_le hf_strictAnti i j hij
        have hi : i.val < n := i.isLt
        have hj : j.val < n := j.isLt
        have hij' : i.val ≤ j.val := hij
        omega,
      by
        dsimp only
        have hadd : ∑ i : Fin n, (f i - (n - 1 - i.val)) + ∑ i : Fin n, deltaExp n i =
            ∑ i : Fin n, f i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [deltaExp_apply]
          exact Nat.sub_add_cancel (hf_ge i)
        have hf_sum : ∑ i : Fin n, f i = ∑ i : Fin n, b i := by
          simp_rw [← hσ_apply]
          exact Equiv.sum_comp σ (fun i => b i)
        omega⟩
  refine ⟨lam, ?_⟩
  have hexp : frobExp n lam = Finsupp.equivFunOnFinite.symm (fun i => b (σ i)) := by
    ext i
    change lam.1 i + (n - 1 - i.val) = b (σ i)
    rw [hσ_apply]
    exact Nat.sub_add_cancel (hf_ge i)
  rw [hexp, frobeniusPolynomial_coeff_perm, Int.natAbs_mul]
  have hsign_abs : (Equiv.Perm.sign σ : ℤ).natAbs = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign_abs, one_mul]

/-- The Frobenius class function `χ_λ(g) = [X^{λ + δ}] Δ(X) p_{g.partition}(X)`. -/
def frobCharPart (n : ℕ) (lam : PartN n) (μ : Nat.Partition n) : ℤ :=
  (frobeniusPolynomial n μ.parts).coeff (frobExp n lam)

def frobChar (n : ℕ) (lam : PartN n) (g : S n) : ℤ :=
  frobCharPart n lam (permPart g)

lemma frobChar_inv (n : ℕ) (lam : PartN n) (g : S n) :
    frobChar n lam g⁻¹ = frobChar n lam g := by
  simp [frobChar, permPart_inv]

/-! ## Part 3: Unified orbit expansion, permutation representations, and simple decomposition -/

/-- The finite index set of orbits of `g : S n` (nontrivial cycles plus fixed points). -/
abbrev OrbitIdx {n : ℕ} (g : S n) :=
  { c : S n // c ∈ g.cycleFactorsFinset } ⊕ { x : Fin n // x ∉ g.support }

def orbitSet {n : ℕ} (g : S n) : OrbitIdx g → Finset (Fin n)
  | Sum.inl c => c.1.support
  | Sum.inr x => {x.1}

def orbitSize {n : ℕ} (g : S n) (o : OrbitIdx g) : ℕ :=
  (orbitSet g o).card

def orbitOf {n : ℕ} (g : S n) (x : Fin n) : OrbitIdx g :=
  if hx : x ∈ g.support then
    Sum.inl ⟨g.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx⟩
  else
    Sum.inr ⟨x, hx⟩

lemma mem_orbitSet_iff {n : ℕ} (g : S n) (x : Fin n) (o : OrbitIdx g) :
    x ∈ orbitSet g o ↔ orbitOf g x = o := by
  cases o with
  | inl c =>
    simp only [orbitSet, orbitOf]
    by_cases hx : x ∈ g.support
    · rw [dif_pos hx]
      simp only [Sum.inl.injEq]
      constructor
      · intro hxc
        exact Subtype.ext (Equiv.Perm.cycle_is_cycleOf hxc c.2).symm
      · intro heq
        rw [← congr_arg Subtype.val heq]
        exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hx⟩
    · rw [dif_neg hx]
      simp only [reduceCtorEq, iff_false]
      intro hxc
      have hgx : c.1 x = g x := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).2 x hxc
      exact hx (Equiv.Perm.mem_support.mpr (hgx ▸ Equiv.Perm.mem_support.mp hxc))
  | inr y =>
    simp only [orbitSet, orbitOf, Finset.mem_singleton]
    by_cases hx : x ∈ g.support
    · rw [dif_pos hx]
      simp only [reduceCtorEq, iff_false]
      intro hxy
      exact y.2 (hxy ▸ hx)
    · rw [dif_neg hx]
      simp only [Sum.inr.injEq, Subtype.ext_iff]

lemma orbitOf_apply {n : ℕ} (g : S n) (x : Fin n) : orbitOf g (g x) = orbitOf g x := by
  have hsupp : g x ∈ g.support ↔ x ∈ g.support := by
    simp [Equiv.Perm.mem_support]
  simp only [orbitOf]
  by_cases hx : x ∈ g.support
  · rw [dif_pos (hsupp.mpr hx), dif_pos hx]
    congr 1; apply Subtype.ext
    have hsc : g.SameCycle (g x) x := ⟨-1, by simp⟩
    exact hsc.cycleOf_eq
  · rw [dif_neg (by rwa [hsupp]), dif_neg hx]
    congr 1; apply Subtype.ext
    exact Equiv.Perm.notMem_support.mp hx

lemma orbitOf_surjective {n : ℕ} (g : S n) : Function.Surjective (orbitOf g) := by
  intro o
  cases o with
  | inl c =>
    have hne : c.1.support.Nonempty :=
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (mem_orbitSet_iff g x (Sum.inl c)).mp hx⟩
  | inr y =>
    exact ⟨y.1, (mem_orbitSet_iff g y.1 (Sum.inr y)).mp (Finset.mem_singleton_self _)⟩

lemma orbitOf_eq_iff_sameCycle {n : ℕ} (g : S n) (x y : Fin n) :
    orbitOf g x = orbitOf g y ↔ g.SameCycle x y := by
  constructor
  · intro h
    by_cases hx : x ∈ g.support
    · have hy : y ∈ g.support := by
        by_contra hy
        simp [orbitOf, hx, hy] at h
      simp only [orbitOf, dif_pos hx, dif_pos hy, Sum.inl.injEq, Subtype.mk.injEq] at h
      have hmem : y ∈ (g.cycleOf x).support := by
        rw [h]
        exact Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hy⟩
      exact (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
    · have hy : y ∉ g.support := by
        intro hy
        simp [orbitOf, hx, hy] at h
      simp only [orbitOf, dif_neg hx, dif_neg hy, Sum.inr.injEq, Subtype.mk.injEq] at h
      rw [h]
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, orbitOf_apply, ih]

lemma orbitSizes_eq_partition_parts {n : ℕ} (g : S n) :
    Finset.univ.val.map (orbitSize g) = g.partition.parts := by
  rw [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_def]
  have hsum_univ :
      (Finset.univ : Finset (OrbitIdx g)).val =
        (Finset.univ : Finset { c : S n // c ∈ g.cycleFactorsFinset }).val.map Sum.inl +
        (Finset.univ : Finset { x : Fin n // x ∉ g.support }).val.map Sum.inr := by
    have hnd1 : (Finset.univ : Finset (OrbitIdx g)).val.Nodup := Finset.nodup _
    have hnd2 :
        ((Finset.univ : Finset { c : S n // c ∈ g.cycleFactorsFinset }).val.map Sum.inl +
         (Finset.univ : Finset { x : Fin n // x ∉ g.support }).val.map Sum.inr).Nodup := by
      rw [Multiset.nodup_add]
      refine ⟨(Finset.nodup _).map Sum.inl_injective, (Finset.nodup _).map Sum.inr_injective, ?_⟩
      rw [Multiset.disjoint_left]
      intro o ho1 ho2
      obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp ho1
      obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp ho2
      exact absurd hy (by simp)
    exact (Multiset.Nodup.ext hnd1 hnd2).mpr fun o => by
      cases o with
      | inl c =>
        simp only [Finset.mem_val, Finset.mem_univ, Multiset.mem_add, Multiset.mem_map,
          Sum.inl.injEq, reduceCtorEq, exists_eq_right, true_iff]
        exact Or.inl trivial
      | inr y =>
        simp only [Finset.mem_val, Finset.mem_univ, Multiset.mem_add, Multiset.mem_map,
          reduceCtorEq, Sum.inr.injEq, exists_eq_right, true_iff]
        exact Or.inr trivial
  rw [hsum_univ, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · have h1 : (Finset.univ : Finset { c : S n // c ∈ g.cycleFactorsFinset }).val.map Subtype.val =
        g.cycleFactorsFinset.val := by
      have hnd1 : ((Finset.univ : Finset { c : S n // c ∈ g.cycleFactorsFinset }).val.map Subtype.val).Nodup :=
        (Finset.nodup _).map Subtype.val_injective
      have hnd2 : g.cycleFactorsFinset.val.Nodup := Finset.nodup _
      exact (Multiset.Nodup.ext hnd1 hnd2).mpr fun c => by
        simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hc => ⟨⟨c, hc⟩, rfl⟩⟩
    rw [← h1, Multiset.map_map]
    rfl
  · have hcard : Fintype.card { x : Fin n // x ∉ g.support } =
        Fintype.card (Fin n) - #g.support := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hconst : Multiset.map (orbitSize g ∘ Sum.inr)
        (Finset.univ : Finset { x : Fin n // x ∉ g.support }).val =
        Multiset.replicate (Fintype.card { x : Fin n // x ∉ g.support }) 1 := by
      apply Multiset.eq_replicate.mpr
      refine ⟨by simp only [Multiset.card_map, Finset.card_val, Finset.card_univ], fun a ha => ?_⟩
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp ha
      simp [orbitSize, orbitSet]
    rw [hconst, hcard]

/-- Unified orbit expansion: `∏_{c ∈ g.partition.parts} (∑_a w(a)^c)` equals the sum over
`g`-invariant functions `f : Fin n → α` of `∏_x w(f x)`. -/
lemma orbit_expansion {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (g : S n) (w : α → R) :
    (g.partition.parts.map (fun c => ∑ a : α, w a ^ c)).prod =
      ∑ f ∈ (Finset.univ : Finset (Fin n → α)).filter (fun f => ∀ x, f (g x) = f x),
        ∏ x : Fin n, w (f x) := by
  rw [← orbitSizes_eq_partition_parts g, Multiset.map_map]
  change (∏ o : OrbitIdx g, ∑ a : α, w a ^ orbitSize g o) = _
  rw [Fintype.prod_sum]
  refine Finset.sum_bij (fun (col : OrbitIdx g → α) _ => fun x => col (orbitOf g x)) ?_ ?_ ?_ ?_
  · intro col _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x
    rw [orbitOf_apply]
  · intro col₁ _ col₂ _ h
    funext o
    obtain ⟨x, rfl⟩ := orbitOf_surjective g o
    exact congr_fun h x
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let col : OrbitIdx g → α := fun o => f (orbitOf_surjective g o).choose
    refine ⟨col, Finset.mem_univ _, ?_⟩
    funext x
    have hsame : g.SameCycle x (orbitOf_surjective g (orbitOf g x)).choose := by
      rw [← orbitOf_eq_iff_sameCycle]
      exact (orbitOf_surjective g (orbitOf g x)).choose_spec.symm
    obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
    have hpow : ∀ m : ℕ, f ((g ^ m) x) = f x := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
    simpa [col, ← hk] using hpow k
  · intro col _
    have hpart :
        ∏ x : Fin n, w (col (orbitOf g x)) =
          ∏ o : OrbitIdx g, ∏ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => orbitOf g x = o),
            w (col (orbitOf g x)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := orbitOf g) (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    refine Finset.prod_congr rfl fun o _ => ?_
    have hset : (Finset.univ : Finset (Fin n)).filter (fun x => orbitOf g x = o) = orbitSet g o := by
      ext x
      simp [mem_orbitSet_iff]
    rw [hset]
    calc w (col o) ^ orbitSize g o
        = ∏ _x ∈ orbitSet g o, w (col o) := by simp [orbitSize]
      _ = ∏ x ∈ orbitSet g o, w (col (orbitOf g x)) := by
          refine Finset.prod_congr rfl fun x hx => ?_
          rw [(mem_orbitSet_iff g x o).mp hx]

/-- Colorings of `Fin n` with color multiplicities `ν`. -/
abbrev ColSet (n : ℕ) (ν : Fin n →₀ ℕ) :=
  { f : Fin n → Fin n // ∀ j : Fin n, #((Finset.univ : Finset (Fin n)).filter (fun x => f x = j)) = ν j }

instance (n : ℕ) (ν : Fin n →₀ ℕ) : MulAction (S n) (ColSet n ν) where
  smul g f := ⟨fun x => f.1 (g⁻¹ x), fun j => by
    have hbij : #((Finset.univ : Finset (Fin n)).filter (fun x => f.1 (g⁻¹ x) = j)) =
        #((Finset.univ : Finset (Fin n)).filter (fun x => f.1 x = j)) := by
      refine Finset.card_bij (fun x _ => g⁻¹ x) ?_ ?_ ?_
      · intro x hx; simpa using hx
      · intro x₁ _ x₂ _ h; exact g⁻¹.injective h
      · intro y hy; exact ⟨g y, by simpa using hy, by simp⟩
    rw [hbij, f.2 j]⟩
  one_smul f := by apply Subtype.ext; funext x; rfl
  mul_smul g h f := by
    apply Subtype.ext; funext x
    change f.1 ((g * h)⁻¹ x) = f.1 (h⁻¹ (g⁻¹ x))
    simp [mul_inv_rev]

lemma smul_colSet_eq_self_iff {n : ℕ} {ν : Fin n →₀ ℕ} (g : S n) (f : ColSet n ν) :
    g • f = f ↔ ∀ x : Fin n, f.1 (g x) = f.1 x := by
  constructor
  · intro h x
    have := congr_fun (congr_arg Subtype.val h) (g x)
    simpa [HSMul.hSMul, SMul.smul] using this.symm
  · intro h
    apply Subtype.ext
    funext x
    have := h (g⁻¹ x)
    simpa [HSMul.hSMul, SMul.smul] using this.symm

lemma coeff_powerSumProd_eq_card_fixed {n : ℕ} (g : S n) (ν : Fin n →₀ ℕ) :
    ((g.partition.parts.map (powerSum n)).prod).coeff ν =
      (#((Finset.univ : Finset (ColSet n ν)).filter (fun f => g • f = f)) : ℤ) := by
  have hexp := orbit_expansion g (fun j : Fin n => (MvPolynomial.X j : MvPolynomial (Fin n) ℤ))
  change ((g.partition.parts.map (fun c => ∑ j : Fin n,
      (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ c)).prod).coeff ν = _
  rw [hexp, MvPolynomial.coeff_sum]
  have hterm : ∀ f : Fin n → Fin n,
      (∏ x : Fin n, (MvPolynomial.X (f x) : MvPolynomial (Fin n) ℤ)).coeff ν =
        if ∀ j : Fin n, #((Finset.univ : Finset (Fin n)).filter (fun x => f x = j)) = ν j
        then 1 else 0 := by
    intro f
    let e : Fin n →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm
        (fun j => #((Finset.univ : Finset (Fin n)).filter (fun x => f x = j)))
    have hprod : (∏ x : Fin n, (MvPolynomial.X (f x) : MvPolynomial (Fin n) ℤ)) =
        MvPolynomial.monomial e (1 : ℤ) := by
      rw [← prod_X_pow_eq_monomial e]
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      calc ∏ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => f x = j),
              (MvPolynomial.X (f x) : MvPolynomial (Fin n) ℤ)
          = ∏ _x ∈ (Finset.univ : Finset (Fin n)).filter (fun x => f x = j),
              (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) :=
            Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
        _ = (MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ^ (e j) := by
            rw [Finset.prod_const]; rfl
    rw [hprod, MvPolynomial.coeff_monomial]
    have hiff : e = ν ↔
        ∀ j : Fin n, #((Finset.univ : Finset (Fin n)).filter (fun x => f x = j)) = ν j := by
      constructor
      · intro h j; simpa [e] using congr_arg (fun u : Fin n →₀ ℕ => u j) h
      · intro h; ext j; simpa [e] using h j
    by_cases h : e = ν
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact (smul_colSet_eq_self_iff g ⟨f, hf.2⟩).mpr hf.1
  · intro f₁ _ f₂ _ h; exact congr_arg Subtype.val h
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    refine ⟨f.1, ?_, Subtype.eta f _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(smul_colSet_eq_self_iff g f).mp hf, f.2⟩

/-- The permutation representation of `S n` on `ColSet n ν → ℂ`. -/
def permRep (n : ℕ) (ν : Fin n →₀ ℕ) : FDRep ℂ (S n) :=
  FDRep.of
    ({ toFun := fun g =>
        { toFun := fun v f => v (g⁻¹ • f)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
       map_one' := by ext v f; simp
       map_mul' := fun g h => by ext v f; simp [mul_inv_rev, mul_smul] } :
      Representation ℂ (S n) (ColSet n ν → ℂ))

lemma permRep_character (n : ℕ) (ν : Fin n →₀ ℕ) (g : S n) :
    (permRep n ν).character g =
      (#((Finset.univ : Finset (ColSet n ν)).filter (fun f => g • f = f)) : ℂ) := by
  classical
  rw [permRep, FDRep.character, FDRep.of_ρ']
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ColSet n ν)), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  have hdiag : ∀ f : ColSet n ν,
      ((Pi.single f (1 : ℂ) : ColSet n ν → ℂ) (g⁻¹ • f)) = if g • f = f then 1 else 0 := by
    intro f
    rw [Pi.single_apply]
    have hiff : g⁻¹ • f = f ↔ g • f = f := by
      constructor
      · intro h; calc g • f = g • (g⁻¹ • f) := by rw [h]
          _ = f := by simp
      · intro h; calc g⁻¹ • f = g⁻¹ • (g • f) := by rw [h]
          _ = f := by simp
    by_cases h : g • f = f
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  change ∑ f : ColSet n ν, (Pi.single f (1 : ℂ) : ColSet n ν → ℂ) (g⁻¹ • f) = _
  simp_rw [hdiag]
  rw [Finset.sum_boole]

lemma frobChar_eq_sum_permRep (n : ℕ) (lam : PartN n) (g : S n) :
    (frobChar n lam g : ℂ) =
      ∑ σ : S n,
        if permDeltaExp n σ ≤ frobExp n lam then
          (Equiv.Perm.sign σ : ℂ) * (permRep n (frobExp n lam - permDeltaExp n σ)).character g
        else 0 := by
  have hint : frobChar n lam g =
      ∑ σ : S n,
        if permDeltaExp n σ ≤ frobExp n lam then
          (Equiv.Perm.sign σ : ℤ) *
            ((g.partition.parts.map (powerSum n)).prod).coeff (frobExp n lam - permDeltaExp n σ)
        else 0 := by
    rw [frobChar, frobCharPart, permPart_parts, frobeniusPolynomial_eq, vandermondePoly_eq_sum,
      Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [MvPolynomial.coeff_monomial_mul']
  rw [hint, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with hle
  · rw [Int.cast_mul, coeff_powerSumProd_eq_card_fixed, permRep_character]
    simp
  · simp

/-- Decompose any finite-dimensional complex representation of `S n` into simple characters. -/
lemma exists_simple_list_char {n : ℕ} (W : FDRep ℂ (S n)) :
    ∃ L : List (FDRep ℂ (S n)),
      (∀ V ∈ L, Simple V) ∧ ∀ g : S n, W.character g = (L.map (fun V => V.character g)).sum := by
  have hcard_ne : (Nat.card (S n) : ℂ) ≠ 0 := by
    have : 0 < Nat.card (S n) := Nat.card_pos
    exact Nat.cast_ne_zero.mpr this.ne'
  have : NeZero (Nat.card (S n) : ℂ) := ⟨hcard_ne⟩
  let _ : Invertible (Fintype.card (S n) : ℂ) := invertibleOfNonzero (by
    rw [Fintype.card_eq_nat_card]; exact hcard_ne)
  suffices ∀ (d : ℕ) (W : FDRep ℂ (S n)), Module.finrank ℂ W = d →
      ∃ L : List (FDRep ℂ (S n)),
        (∀ V ∈ L, Simple V) ∧ ∀ g : S n, W.character g = (L.map (fun V => V.character g)).sum by
    exact this (Module.finrank ℂ W) W rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W hd
    by_cases hd0 : d = 0
    · refine ⟨[], by simp, fun g => ?_⟩
      have hsub : Subsingleton W := Module.finrank_zero_iff.mp (hd.trans hd0)
      have hzero : W.ρ g = 0 := Subsingleton.elim _ _
      simp [FDRep.character, hzero]
    · by_cases hS : Simple W
      · exact ⟨[W], by simp [hS], fun g => by simp⟩
      · have hpos : 0 < Module.finrank ℂ W := by omega
        have hnot1 : Module.finrank ℂ (W ⟶ W) ≠ 1 :=
          mt (FDRep.simple_iff_end_is_rank_one W).mpr hS
        have h1_ne : (𝟙 W : W ⟶ W) ≠ 0 := by
          intro h0
          have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
          obtain ⟨v, hv⟩ := exists_ne (0 : W)
          have : (𝟙 W : W ⟶ W).hom.hom.hom v = 0 := by rw [h0]; rfl
          exact hv this
        have hgt1 : 1 < Module.finrank ℂ (W ⟶ W) := by
          have hge1 : 1 ≤ Module.finrank ℂ (W ⟶ W) := by
            by_contra hlt
            have hzero : Module.finrank ℂ (W ⟶ W) = 0 := by omega
            have : Subsingleton (W ⟶ W) := Module.finrank_zero_iff.mp hzero
            exact h1_ne (Subsingleton.elim _ _)
          omega
        have hexists_f : ∃ f : W ⟶ W, ∀ μ : ℂ, f ≠ μ • 𝟙 W := by
          by_contra hall
          push Not at hall
          have hspan : Submodule.span ℂ ({𝟙 W} : Set (W ⟶ W)) = ⊤ := by
            rw [eq_top_iff]
            intro f _
            obtain ⟨μ, rfl⟩ := hall f
            exact Submodule.smul_mem _ μ (Submodule.subset_span rfl)
          have hle1 : Module.finrank ℂ (W ⟶ W) ≤ 1 := by
            rw [← finrank_top, ← hspan]
            exact (finrank_span_le_card ({𝟙 W} : Set (W ⟶ W))).trans (by simp)
          omega
        obtain ⟨f, hf⟩ := hexists_f
        have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (f.hom.hom.hom : W →ₗ[ℂ] W)
        let e : W ⟶ W := f - μ • 𝟙 W
        have he_ne : e ≠ 0 := fun h0 => hf μ (sub_eq_zero.mp h0)
        have he_hom_ne : e.hom.hom.hom ≠ 0 := by
          intro h0
          apply he_ne
          ext x
          exact congr_arg (fun L : W →ₗ[ℂ] W => L x) h0
        have he_comm : ∀ g : S n, ∀ v : W, e.hom.hom.hom (W.ρ g v) = W.ρ g (e.hom.hom.hom v) := by
          intro g v
          have hc := e.comm g
          have h1 := congr_arg (fun (m : W.V ⟶ W.V) => m.hom.hom v) hc
          simpa [FDRep.hom_hom_action_ρ] using h1
        let K : Subrepresentation W.ρ :=
          { toSubmodule := LinearMap.ker e.hom.hom.hom
            apply_mem_toSubmodule := fun g v hv => by
              rw [LinearMap.mem_ker] at hv ⊢
              rw [he_comm g v, hv, map_zero] }
        have hK_ne_bot : K.toSubmodule ≠ ⊥ := by
          intro hbot
          have heig : Module.End.eigenspace f.hom.hom.hom μ ≠ ⊥ := hμ
          have he_apply : ∀ v : W, e.hom.hom.hom v = f.hom.hom.hom v - μ • v := fun v => rfl
          have hker_eq : LinearMap.ker e.hom.hom.hom = Module.End.eigenspace f.hom.hom.hom μ := by
            ext v
            rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, he_apply, sub_eq_zero]
          exact heig (hker_eq ▸ hbot)
        have hK_ne_top : K.toSubmodule ≠ ⊤ := fun htop =>
          he_hom_ne (LinearMap.ker_eq_top.mp htop)
        have : Representation.IsSemisimpleRepresentation W.ρ := inferInstance
        obtain ⟨K', hcompl⟩ := exists_isCompl K
        have hcompl_sub : IsCompl K.toSubmodule K'.toSubmodule := by
          refine ⟨?_, ?_⟩
          · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, hcompl.inf_eq_bot]; rfl
          · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, hcompl.sup_eq_top]; rfl
        let W₁ : FDRep ℂ (S n) := FDRep.of K.toRepresentation
        let W₂ : FDRep ℂ (S n) := FDRep.of K'.toRepresentation
        have hfin_add : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = Module.finrank ℂ W := by
          simpa [W₁, W₂] using Submodule.finrank_add_eq_of_isCompl hcompl_sub
        have hfin1_pos : 0 < Module.finrank ℂ W₁ :=
          Module.finrank_pos_iff_exists_ne_zero.mpr (by
            obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
            exact ⟨⟨v, hv⟩, fun h => hv0 (congr_arg Subtype.val h)⟩)
        have hfin2_pos : 0 < Module.finrank ℂ W₂ := by
          have hK'_ne_bot : K'.toSubmodule ≠ ⊥ := by
            intro hbot
            have htop : K.toSubmodule = ⊤ := by
              have := hcompl_sub.sup_eq_top
              rwa [hbot, sup_bot_eq] at this
            exact hK_ne_top htop
          exact Module.finrank_pos_iff_exists_ne_zero.mpr (by
            obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK'_ne_bot
            exact ⟨⟨v, hv⟩, fun h => hv0 (congr_arg Subtype.val h)⟩)
        have hlt1 : Module.finrank ℂ W₁ < d := by omega
        have hlt2 : Module.finrank ℂ W₂ < d := by omega
        obtain ⟨L₁, hL₁S, hL₁c⟩ := ih (Module.finrank ℂ W₁) hlt1 W₁ rfl
        obtain ⟨L₂, hL₂S, hL₂c⟩ := ih (Module.finrank ℂ W₂) hlt2 W₂ rfl
        refine ⟨L₁ ++ L₂, ?_, ?_⟩
        · intro V hV
          rcases List.mem_append.mp hV with h1 | h2
          · exact hL₁S V h1
          · exact hL₂S V h2
        · intro g
          rw [List.map_append, List.sum_append, ← hL₁c g, ← hL₂c g]
          let eProd : (K.toSubmodule × K'.toSubmodule) ≃ₗ[ℂ] W :=
            Submodule.prodEquivOfIsCompl K.toSubmodule K'.toSubmodule hcompl_sub
          have hconj : W.ρ g = eProd.conj (LinearMap.prodMap (W₁.ρ g) (W₂.ρ g)) := by
            ext v
            obtain ⟨⟨x, y⟩, rfl⟩ := eProd.surjective v
            simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
              LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]
            change W.ρ g (x.1 + y.1) = W.ρ g x.1 + W.ρ g y.1
            exact map_add (W.ρ g) x.1 y.1
          change LinearMap.trace ℂ W (W.ρ g) =
            LinearMap.trace ℂ W₁ (W₁.ρ g) + LinearMap.trace ℂ W₂ (W₂.ρ g)
          rw [hconj, LinearMap.trace_conj', LinearMap.trace_prodMap']

open scoped Classical in
/-- Deduplicate a list of `(simple rep, int coeff)` modulo isomorphism. -/
def dedupSimple {n : ℕ} : List (FDRep ℂ (S n) × ℤ) → List (FDRep ℂ (S n) × ℤ)
  | [] => []
  | (V, a) :: rest =>
    let L := dedupSimple rest
    if ∃ p ∈ L, Nonempty (V ≅ p.1) then
      L.map (fun p => if Nonempty (V ≅ p.1) then (p.1, p.2 + a) else p)
    else
      (V, a) :: L

open scoped Classical in
lemma dedupSimple_spec {n : ℕ} (L : List (FDRep ℂ (S n) × ℤ))
    (hS : ∀ p ∈ L, Simple p.1) :
    let D := dedupSimple L
    (∀ p ∈ D, Simple p.1) ∧
    D.Pairwise (fun p q => ¬ Nonempty (p.1 ≅ q.1)) ∧
    (∀ g : S n, (D.map (fun p => (p.2 : ℂ) * p.1.character g)).sum =
      (L.map (fun p => (p.2 : ℂ) * p.1.character g)).sum) := by
  induction L with
  | nil => simp [dedupSimple]
  | cons hd tl ih =>
    rcases hd with ⟨V, a⟩
    have hV : Simple V := hS (V, a) List.mem_cons_self
    obtain ⟨hDS, hDpw, hDsum⟩ := ih (fun p hp => hS p (List.mem_cons_of_mem _ hp))
    set D := dedupSimple tl
    simp only [dedupSimple]
    by_cases hex : ∃ p ∈ D, Nonempty (V ≅ p.1)
    · rw [if_pos hex]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        split_ifs <;> exact hDS q hq
      · rw [List.pairwise_map]
        refine hDpw.imp fun {p q} hpq => ?_
        split_ifs <;> exact hpq
      · intro g
        rw [List.map_cons, List.sum_cons, ← hDsum g]
        have huniq : ∀ M : List (FDRep ℂ (S n) × ℤ),
            M.Pairwise (fun p q => ¬ Nonempty (p.1 ≅ q.1)) →
            (∃ p ∈ M, Nonempty (V ≅ p.1)) →
            ((M.map (fun p => if Nonempty (V ≅ p.1) then (p.1, p.2 + a) else p)).map
              (fun p => (p.2 : ℂ) * p.1.character g)).sum =
            (a : ℂ) * V.character g + (M.map (fun p => (p.2 : ℂ) * p.1.character g)).sum := by
          intro M hMpw hMex
          induction M with
          | nil => simp at hMex
          | cons m ms ihm =>
            rw [List.pairwise_cons] at hMpw
            by_cases hm : Nonempty (V ≅ m.1)
            · have hnone : ∀ q ∈ ms, ¬ Nonempty (V ≅ q.1) := fun q hq hqV =>
                hMpw.1 q hq ⟨hm.some.symm.trans hqV.some⟩
              have hms_map :
                  ms.map (fun p => if Nonempty (V ≅ p.1) then (p.1, p.2 + a) else p) = ms := by
                clear hMpw ihm hMex
                induction ms with
                | nil => rfl
                | cons q qs ihqs =>
                  simp only [List.map_cons, if_neg (hnone q List.mem_cons_self),
                    ihqs (fun r hr => hnone r (List.mem_cons_of_mem q hr))]
              simp only [List.map_cons, if_pos hm, hms_map, List.sum_cons, Int.cast_add]
              rw [FDRep.char_iso hm.some]
              ring
            · have hms_ex : ∃ p ∈ ms, Nonempty (V ≅ p.1) := by
                rcases hMex with ⟨p, hp, hpV⟩
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact absurd hpV hm
                · exact ⟨p, hp', hpV⟩
              simp only [List.map_cons, if_neg hm, List.sum_cons]
              rw [ihm hMpw.2 hms_ex]
              ring
        exact huniq D hDpw hex
    · rw [if_neg hex]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hV
        · exact hDS p hp'
      · rw [List.pairwise_cons]
        refine ⟨fun p hp h => hex ⟨p, hp, h⟩, hDpw⟩
      · intro g
        simp only [List.map_cons, List.sum_cons]
        exact congr_arg ((a : ℂ) * V.character g + ·) (hDsum g)

lemma frobChar_eq_dedup_simple (n : ℕ) (lam : PartN n) :
    ∃ D : List (FDRep ℂ (S n) × ℤ),
      (∀ p ∈ D, Simple p.1) ∧
      D.Pairwise (fun p q => ¬ Nonempty (p.1 ≅ q.1)) ∧
      ∀ g : S n, (frobChar n lam g : ℂ) = (D.map (fun p => (p.2 : ℂ) * p.1.character g)).sum := by
  have hraw : ∃ L : List (FDRep ℂ (S n) × ℤ),
      (∀ p ∈ L, Simple p.1) ∧
      ∀ g : S n, (frobChar n lam g : ℂ) = (L.map (fun p => (p.2 : ℂ) * p.1.character g)).sum := by
    have hterm : ∀ σ : S n, ∃ L : List (FDRep ℂ (S n) × ℤ),
        (∀ p ∈ L, Simple p.1) ∧
        ∀ g : S n,
          (if permDeltaExp n σ ≤ frobExp n lam then
            (Equiv.Perm.sign σ : ℂ) * (permRep n (frobExp n lam - permDeltaExp n σ)).character g
          else 0) = (L.map (fun p => (p.2 : ℂ) * p.1.character g)).sum := by
      intro σ
      by_cases hle : permDeltaExp n σ ≤ frobExp n lam
      · obtain ⟨Ls, hLsS, hLsc⟩ :=
          exists_simple_list_char (permRep n (frobExp n lam - permDeltaExp n σ))
        refine ⟨Ls.map (fun V => (V, (Equiv.Perm.sign σ : ℤ))), ?_, ?_⟩
        · intro p hp
          obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hp
          exact hLsS V hV
        · intro g
          rw [if_pos hle, hLsc g, List.map_map]
          have hsum : ∀ M : List (FDRep ℂ (S n)),
              (Equiv.Perm.sign σ : ℂ) * (M.map (fun V => V.character g)).sum =
                (M.map (fun V => ((Equiv.Perm.sign σ : ℤ) : ℂ) * V.character g)).sum := by
            intro M
            induction M with
            | nil => simp
            | cons V Vs ih =>
              simp only [List.map_cons, List.sum_cons, mul_add, ih]
          simpa [Function.comp_def] using hsum Ls
      · exact ⟨[], by simp, fun g => by simp [hle]⟩
    choose Lf hLfS hLfc using hterm
    refine ⟨((Finset.univ : Finset (S n)).toList.map Lf).flatten, ?_, ?_⟩
    · intro p hp
      rw [List.mem_flatten] at hp
      obtain ⟨M, hM, hpM⟩ := hp
      obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hM
      exact hLfS σ p hpM
    · intro g
      rw [frobChar_eq_sum_permRep]
      have htoList : ∀ (F : S n → ℂ),
          ∑ σ : S n, F σ = ((Finset.univ : Finset (S n)).toList.map F).sum := fun F => by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [htoList]
      have hflat : ∀ (xs : List (S n)),
          (xs.map (fun σ =>
            if permDeltaExp n σ ≤ frobExp n lam then
              (Equiv.Perm.sign σ : ℂ) * (permRep n (frobExp n lam - permDeltaExp n σ)).character g
            else 0)).sum =
          (((xs.map Lf).flatten).map (fun p => (p.2 : ℂ) * p.1.character g)).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons σ σs ih =>
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_cons,
            List.sum_append, hLfc σ g, ih]
      exact hflat (Finset.univ : Finset (S n)).toList
  obtain ⟨L, hLS, hLc⟩ := hraw
  obtain ⟨hDS, hDpw, hDsum⟩ := dedupSimple_spec L hLS
  exact ⟨dedupSimple L, hDS, hDpw, fun g => (hLc g).trans (hDsum g).symm⟩

/-! ## Part 4: Cauchy determinant identity, Burnside lemma, and orthogonality of `frobChar` -/

lemma vandermondeRing_succ {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n + 1) → R) :
    vandermondeRing x =
      (∏ i : Fin n, (x i.castSucc - x (Fin.last n))) * vandermondeRing (fun i : Fin n => x i.castSucc) := by
  simp only [vandermondeRing]
  set S_all := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun ij => ij.1 < ij.2)
  set S_last := S_all.filter (fun ij => ij.2 = Fin.last n)
  set S_rest := S_all.filter (fun ij => ij.2 ≠ Fin.last n)
  have hsplit : ∏ ij ∈ S_all, (x ij.1 - x ij.2) =
      (∏ ij ∈ S_last, (x ij.1 - x ij.2)) * (∏ ij ∈ S_rest, (x ij.1 - x ij.2)) :=
    (Finset.prod_filter_mul_prod_filter_not S_all (fun ij => ij.2 = Fin.last n) _).symm
  rw [hsplit]
  congr 1
  · symm
    refine Finset.prod_bij (fun (i : Fin n) _ => (i.castSucc, Fin.last n)) ?_ ?_ ?_ ?_
    · intro i _
      simp [S_last, S_all, Fin.castSucc_lt_last]
    · intro i₁ _ i₂ _ h
      exact Fin.castSucc_injective n (Prod.mk.inj h).1
    · intro ij hij
      simp only [S_last, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      rcases hij with ⟨hlt, h2⟩
      have h1_lt : ij.1.val < n := by
        have := hlt; rw [h2] at this; exact this
      refine ⟨⟨ij.1.val, h1_lt⟩, Finset.mem_univ _, Prod.ext rfl h2.symm⟩
    · intro i _; rfl
  · symm
    refine Finset.prod_bij (fun (ij : Fin n × Fin n) _ => (ij.1.castSucc, ij.2.castSucc))
      ?_ ?_ ?_ ?_
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp only [S_rest, S_all, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hij, Fin.castSucc_ne_last ij.2⟩
    · intro ij₁ _ ij₂ _ h
      exact Prod.ext (Fin.castSucc_injective n (Prod.mk.inj h).1)
        (Fin.castSucc_injective n (Prod.mk.inj h).2)
    · intro ij hij
      simp only [S_rest, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      have h2_lt : ij.2.val < n := by
        have hlt := ij.2.isLt
        have hne : ij.2.val ≠ n := fun h => hij.2 (Fin.ext h)
        omega
      have h1_lt : ij.1.val < n := lt_trans hij.1 h2_lt
      refine ⟨(⟨ij.1.val, h1_lt⟩, ⟨ij.2.val, h2_lt⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hij.1
      · ext <;> rfl
    · intro ij _; rfl

/-- Cauchy determinant identity over any commutative ring `R`. -/
theorem cauchy_det_eq {R : Type*} [CommRing R] :
    ∀ (n : ℕ) (x y : Fin n → R) (u : Matrix (Fin n) (Fin n) R),
      (∀ i j, (1 - x i * y j) * u i j = 1) →
      Matrix.det u = vandermondeRing x * vandermondeRing y * ∏ i : Fin n, ∏ j : Fin n, u i j := by
  intro n
  induction n with
  | zero =>
    intro x y u _
    simp [vandermondeRing]
  | succ n ih =>
    intro x y u hu
    -- Step 1: Subtract last row from rows `i < n` via upper-triangular `L` with `det L = 1`.
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i k =>
      if i = k then 1 else if k = Fin.last n then -1 else 0
    have hL_tri : L.IsUpperTriangular := by
      intro i k hik
      have hne : i ≠ k := ne_of_gt hik
      have hk_ne : k ≠ Fin.last n := fun hk => not_lt_of_ge (hk ▸ Fin.le_last i) hik
      simp [L, hne, hk_ne]
    have hL_det : L.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hL_tri]
      simp [L]
    let dL : Fin (n + 1) → R := fun i => if i = Fin.last n then 1 else x i - x (Fin.last n)
    let dR : Fin (n + 1) → R := fun j => u (Fin.last n) j
    let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j =>
      if i = Fin.last n then 1 else y j * u i j
    have hLu : L * u = Matrix.diagonal dL * M₂ * Matrix.diagonal dR := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hi : i = Fin.last n
      · subst hi
        have hsum : ∑ k : Fin (n + 1), L (Fin.last n) k * u k j = u (Fin.last n) j := by
          rw [Finset.sum_eq_single (Fin.last n)]
          · simp [L]
          · intro k _ hk; simp [L, hk.symm, hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        simp [dL, M₂, dR]
      · have hsum : ∑ k : Fin (n + 1), L i k * u k j = u i j - u (Fin.last n) j := by
          have hpair : ∑ k : Fin (n + 1), L i k * u k j =
              ∑ k ∈ ({i, Fin.last n} : Finset (Fin (n + 1))), L i k * u k j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [L, Ne.symm hk.1, hk.2]
          rw [hpair, Finset.sum_pair hi]
          simp [L, hi, sub_eq_add_neg]
        rw [hsum]
        simp only [dL, M₂, dR, Matrix.of_apply, if_neg hi]
        have h1 := hu i j
        have h2 := hu (Fin.last n) j
        calc u i j - u (Fin.last n) j
            = u i j * ((1 - x (Fin.last n) * y j) * u (Fin.last n) j) -
              ((1 - x i * y j) * u i j) * u (Fin.last n) j := by rw [h1, h2]; ring
          _ = (x i - x (Fin.last n)) * (y j * u i j) * u (Fin.last n) j := by ring
    -- Step 2: Subtract last column from columns `j < n` via lower-triangular `Rmat`.
    let Rmat : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun k j =>
      if k = j then 1 else if k = Fin.last n then -1 else 0
    have hR_tri : Rmat.IsLowerTriangular := by
      intro k j hkj
      have hne : k ≠ j := ne_of_lt hkj
      have hk_ne : k ≠ Fin.last n := fun hk => not_lt_of_ge (hk ▸ Fin.le_last j) hkj
      simp [Rmat, hne, hk_ne]
    have hR_det : Rmat.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular Rmat hR_tri]
      simp [Rmat]
    let M₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := M₂ * Rmat
    have hM₃_last_row : ∀ j : Fin (n + 1), M₃ (Fin.last n) j = if j = Fin.last n then 1 else 0 := by
      intro j
      simp only [M₃, Matrix.mul_apply, M₂, Matrix.of_apply, ↓reduceIte, one_mul]
      by_cases hj : j = Fin.last n
      · subst hj
        rw [Finset.sum_eq_single (Fin.last n)]
        · simp [Rmat]
        · intro k _ hk; simp [Rmat, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hpair : ∑ k : Fin (n + 1), Rmat k j =
            ∑ k ∈ ({j, Fin.last n} : Finset (Fin (n + 1))), Rmat k j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [Rmat, hk.1, hk.2]
        rw [hpair, Finset.sum_pair hj]
        simp [Rmat, hj, Ne.symm hj]
    have hM₃_sub : ∀ (i j : Fin n),
        M₃ i.castSucc j.castSucc =
          u i.castSucc (Fin.last n) * u i.castSucc j.castSucc * (y j.castSucc - y (Fin.last n)) := by
      intro i j
      have hi : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
      have hj : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      simp only [M₃, Matrix.mul_apply]
      have hpair : ∑ k : Fin (n + 1), M₂ i.castSucc k * Rmat k j.castSucc =
          ∑ k ∈ ({j.castSucc, Fin.last n} : Finset (Fin (n + 1))),
            M₂ i.castSucc k * Rmat k j.castSucc := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Rmat, hk.1, hk.2]
      rw [hpair, Finset.sum_pair hj]
      simp only [M₂, Rmat, Matrix.of_apply, if_neg hi, ↓reduceIte, if_neg hj.symm, mul_one,
        mul_neg]
      have h1 := hu i.castSucc j.castSucc
      have h2 := hu i.castSucc (Fin.last n)
      calc y j.castSucc * u i.castSucc j.castSucc + -(y (Fin.last n) * u i.castSucc (Fin.last n))
          = y j.castSucc * u i.castSucc j.castSucc *
              ((1 - x i.castSucc * y (Fin.last n)) * u i.castSucc (Fin.last n)) -
            y (Fin.last n) * ((1 - x i.castSucc * y j.castSucc) * u i.castSucc j.castSucc) *
              u i.castSucc (Fin.last n) := by rw [h1, h2]; ring
        _ = u i.castSucc (Fin.last n) * u i.castSucc j.castSucc *
              (y j.castSucc - y (Fin.last n)) := by ring
    -- Step 3: Laplace expansion of `M₃` along row `Fin.last n`
    have hM₃_det : M₃.det =
        (∏ i : Fin n, u i.castSucc (Fin.last n)) *
        (∏ j : Fin n, (y j.castSucc - y (Fin.last n))) *
        Matrix.det (Matrix.of fun (i j : Fin n) => u i.castSucc j.castSucc) := by
      rw [Matrix.det_succ_row M₃ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
      · rw [hM₃_last_row (Fin.last n), if_pos rfl, mul_one]
        have hpow : (-1 : R) ^ ((Fin.last n : Fin (n + 1)).val + (Fin.last n : Fin (n + 1)).val) = 1 := by
          rw [← two_mul, pow_mul]
          norm_num
        rw [hpow, one_mul]
        have hsub_eq : M₃.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
            Matrix.diagonal (fun i : Fin n => u i.castSucc (Fin.last n)) *
              (Matrix.of fun (i j : Fin n) => u i.castSucc j.castSucc) *
              Matrix.diagonal (fun j : Fin n => y j.castSucc - y (Fin.last n)) := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.mul_diagonal,
            Matrix.diagonal_mul, Matrix.of_apply, hM₃_sub]
        rw [hsub_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
        ring
      · intro j _ hj
        rw [hM₃_last_row j, if_neg hj, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Step 4: Combine everything with IH!
    have hdet_u : u.det = (∏ i : Fin (n + 1), dL i) * (∏ j : Fin (n + 1), dR j) * M₃.det := by
      have h1 : u.det = (L * u).det := by rw [Matrix.det_mul, hL_det, one_mul]
      have h2 : M₂.det = M₃.det := by rw [show M₃ = M₂ * Rmat from rfl, Matrix.det_mul, hR_det, mul_one]
      rw [h1, hLu, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, h2]
      ring
    have hdL_prod : ∏ i : Fin (n + 1), dL i = ∏ i : Fin n, (x i.castSucc - x (Fin.last n)) := by
      rw [Fin.prod_univ_castSucc]
      simp only [dL, Fin.castSucc_ne_last, ↓reduceIte, mul_one]
    have hprod_u :
        ∏ i : Fin (n + 1), ∏ j : Fin (n + 1), u i j =
          (∏ j : Fin (n + 1), u (Fin.last n) j) *
          (∏ i : Fin n, u i.castSucc (Fin.last n)) *
          (∏ i : Fin n, ∏ j : Fin n, u i.castSucc j.castSucc) := by
      rw [Fin.prod_univ_castSucc]
      have hinner : ∏ i : Fin n, ∏ j : Fin (n + 1), u i.castSucc j =
          (∏ i : Fin n, ∏ j : Fin n, u i.castSucc j.castSucc) *
          (∏ i : Fin n, u i.castSucc (Fin.last n)) := by
        simp_rw [Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
      rw [hinner]
      ring
    rw [hdet_u, hdL_prod, hM₃_det,
      ih (fun i => x i.castSucc) (fun j => y j.castSucc)
        (Matrix.of fun i j => u i.castSucc j.castSucc) (fun i j => hu i.castSucc j.castSucc),
      vandermondeRing_succ x, vandermondeRing_succ y, hprod_u]
    simp only [dR, Matrix.of_apply]
    ring

/-- Pair exponent `(a, b)` in `Fin n ⊕ Fin n →₀ ℕ`. -/
def pairExp {n : ℕ} (a b : Fin n →₀ ℕ) : Fin n ⊕ Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim a b)

@[simp]
lemma pairExp_inl {n : ℕ} (a b : Fin n →₀ ℕ) (i : Fin n) :
    pairExp a b (Sum.inl i) = a i := rfl

@[simp]
lemma pairExp_inr {n : ℕ} (a b : Fin n →₀ ℕ) (j : Fin n) :
    pairExp a b (Sum.inr j) = b j := rfl

lemma pairExp_add {n : ℕ} (a₁ a₂ b₁ b₂ : Fin n →₀ ℕ) :
    pairExp (a₁ + a₂) (b₁ + b₂) = pairExp a₁ b₁ + pairExp a₂ b₂ := by
  ext s; cases s <;> simp

/-- Geometric power series `(1 - X_i Y_j)⁻¹ = ∑_{k=0}^∞ (X_i Y_j)^k` in `MvPowerSeries`. -/
def geomXY {n : ℕ} (i j : Fin n) : MvPowerSeries (Fin n ⊕ Fin n) ℚ :=
  fun e =>
    if e = Finsupp.single (Sum.inl i) (e (Sum.inl i)) +
        Finsupp.single (Sum.inr j) (e (Sum.inl i))
    then 1 else 0

lemma coeff_geomXY_iff {n : ℕ} (i j : Fin n) (e : Fin n ⊕ Fin n →₀ ℕ) :
    (e = Finsupp.single (Sum.inl i) (e (Sum.inl i)) +
      Finsupp.single (Sum.inr j) (e (Sum.inl i))) ↔
    ∃ k : ℕ, e = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k := by
  constructor
  · intro h; exact ⟨e (Sum.inl i), h⟩
  · rintro ⟨k, rfl⟩
    have hk : ((Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k :
        Fin n ⊕ Fin n →₀ ℕ)) (Sum.inl i) = k := by
      simp
    rw [hk]

open scoped Classical in
lemma coeff_geomXY {n : ℕ} (i j : Fin n) (e : Fin n ⊕ Fin n →₀ ℕ) :
    (geomXY i j).coeff e =
      if ∃ k : ℕ, e = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k then 1 else 0 := by
  change (if e = Finsupp.single (Sum.inl i) (e (Sum.inl i)) +
      Finsupp.single (Sum.inr j) (e (Sum.inl i)) then (1 : ℚ) else 0) = _
  by_cases h : ∃ k : ℕ, e = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k
  · rw [if_pos ((coeff_geomXY_iff i j e).mpr h), if_pos h]
  · rw [if_neg (mt (coeff_geomXY_iff i j e).mp h), if_neg h]

lemma one_sub_XY_mul_geomXY {n : ℕ} (i j : Fin n) :
    (1 - MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j)) * geomXY i j = 1 := by
  classical
  ext e
  rw [sub_mul, one_mul, map_sub, MvPowerSeries.coeff_one]
  have hXY : (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr j) :
      MvPowerSeries (Fin n ⊕ Fin n) ℚ) =
      MvPowerSeries.monomial (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) 1 := by
    rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [hXY, MvPowerSeries.coeff_monomial_mul]
  rw [coeff_geomXY]
  by_cases h : ∃ k : ℕ, e = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos ⟨k, rfl⟩]
    cases k with
    | zero =>
      have h0 : Finsupp.single (Sum.inl i) 0 + Finsupp.single (Sum.inr j) 0 =
          (0 : Fin n ⊕ Fin n →₀ ℕ) := by simp
      rw [h0, if_pos rfl]
      have hnotle : ¬ (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 ≤
          (0 : Fin n ⊕ Fin n →₀ ℕ)) := by
        intro hle
        have := hle (Sum.inl i)
        simp at this
      rw [if_neg hnotle, sub_zero]
    | succ k =>
      have hne0 : Finsupp.single (Sum.inl i) (k + 1) + Finsupp.single (Sum.inr j) (k + 1) ≠ 0 := by
        intro h0
        have := congr_arg (fun f : Fin n ⊕ Fin n →₀ ℕ => f (Sum.inl i)) h0
        simp at this
      rw [if_neg hne0]
      have hle : Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 ≤
          Finsupp.single (Sum.inl i) (k + 1) + Finsupp.single (Sum.inr j) (k + 1) := by
        rw [Finsupp.le_def]
        intro s
        cases s with
        | inl a =>
          simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq,
            ↓reduceIte, add_zero]
          split_ifs <;> omega
        | inr b =>
          simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
            Sum.inr.injEq, zero_add]
          split_ifs <;> omega
      rw [if_pos hle, one_mul, coeff_geomXY]
      have hsub : (Finsupp.single (Sum.inl i) (k + 1) + Finsupp.single (Sum.inr j) (k + 1)) -
          (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) =
          Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k := by
        ext s
        cases s with
        | inl a =>
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq,
            reduceCtorEq, ↓reduceIte, add_zero]
          split_ifs <;> omega
        | inr b =>
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq,
            ↓reduceIte, Sum.inr.injEq, zero_add]
          split_ifs <;> omega
      rw [hsub, if_pos ⟨k, rfl⟩, sub_self]
  · rw [if_neg h]
    have hne0 : e ≠ 0 := fun h0 => h ⟨0, by simp [h0]⟩
    rw [if_neg hne0]
    split_ifs with hle
    · rw [one_mul, coeff_geomXY]
      have hnot : ¬ ∃ k : ℕ, e - (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1) =
          Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr j) k := by
        rintro ⟨k, hk⟩
        apply h
        refine ⟨k + 1, ?_⟩
        rw [← tsub_add_cancel_of_le hle, hk]
        ext s; cases s <;> simp [Finsupp.single_apply]
      rw [if_neg hnot, sub_zero]
    · simp

/-- Coefficient of `X^{λ+δ} Y^{μ+δ}` in `det(geomXY)` is `δ_{λ, μ}`. -/
lemma coeff_det_geomXY {n : ℕ} (lam mu : PartN n) :
    (Matrix.det (Matrix.of fun (i j : Fin n) => geomXY i j)).coeff
        (pairExp (frobExp n lam) (frobExp n mu)) =
      if lam = mu then 1 else 0 := by
  classical
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : S n,
      ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (Matrix.of fun (i j : Fin n) => geomXY i j) (σ i) i).coeff
          (pairExp (frobExp n lam) (frobExp n mu)) =
        if σ = 1 ∧ lam = mu then 1 else 0 := by
    intro σ
    have hprod_re :
        (∏ i : Fin n, (Matrix.of fun (i j : Fin n) => geomXY i j) (σ i) i) =
          ∏ i : Fin n, geomXY i (σ⁻¹ i) := by
      simp only [Matrix.of_apply]
      simpa using Equiv.prod_comp σ (fun j : Fin n => geomXY j (σ⁻¹ j))
    rw [hprod_re, map_zsmul, MvPowerSeries.coeff_prod]
    let d₀ : Fin n →₀ (Fin n ⊕ Fin n →₀ ℕ) :=
      Finsupp.equivFunOnFinite.symm fun i =>
        Finsupp.single (Sum.inl i) (frobExp n lam i) +
        Finsupp.single (Sum.inr (σ⁻¹ i)) (frobExp n lam i)
    have hprod_eq : ∀ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n))
            (pairExp (frobExp n lam) (frobExp n mu)),
        (∏ i : Fin n, (geomXY i (σ⁻¹ i)).coeff (l i)) =
          if l = d₀ ∧ (∀ i, frobExp n mu (σ⁻¹ i) = frobExp n lam i) then 1 else 0 := by
      intro l hl
      rw [Finset.mem_finsuppAntidiag] at hl
      by_cases h1 : ∀ i : Fin n, ∃ k : ℕ,
          l i = Finsupp.single (Sum.inl i) k + Finsupp.single (Sum.inr (σ⁻¹ i)) k
      · choose k hk using h1
        have hk_eq : ∀ i : Fin n, k i = frobExp n lam i := by
          intro i
          have hsum := congr_arg (fun f : Fin n ⊕ Fin n →₀ ℕ => f (Sum.inl i)) hl.1
          rw [Finsupp.finsetSum_apply, pairExp_inl] at hsum
          rw [Finset.sum_eq_single i] at hsum
          · simpa [hk i] using hsum
          · intro j _ hji; simp [hk j, hji]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hl_eq : l = d₀ := by
          refine Finsupp.ext fun i => ?_
          rw [hk i, hk_eq i]; rfl
        have hmu_eq : ∀ i : Fin n, frobExp n mu (σ⁻¹ i) = frobExp n lam i := by
          intro i
          have hsum := congr_arg (fun f : Fin n ⊕ Fin n →₀ ℕ => f (Sum.inr (σ⁻¹ i))) hl.1
          rw [Finsupp.finsetSum_apply, pairExp_inr] at hsum
          rw [Finset.sum_eq_single i] at hsum
          · simpa [hk i, hk_eq i] using hsum.symm
          · intro j _ hji
            have hne : σ.symm j ≠ σ.symm i := fun h => hji (σ.symm.injective h)
            simp [hk j, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [if_pos ⟨hl_eq, hmu_eq⟩]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [coeff_geomXY, if_pos ⟨k i, hk i⟩]
      · have hnot : ¬ (l = d₀ ∧ ∀ i, frobExp n mu (σ⁻¹ i) = frobExp n lam i) := by
          rintro ⟨rfl, _⟩
          exact h1 fun i => ⟨frobExp n lam i, rfl⟩
        rw [if_neg hnot]
        push Not at h1
        obtain ⟨i, hi⟩ := h1
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [coeff_geomXY, if_neg (not_exists.mpr hi)])
    rw [Finset.sum_congr rfl hprod_eq]
    by_cases hcond : σ = 1 ∧ lam = mu
    · rcases hcond with ⟨rfl, rfl⟩
      have hd₀_mem : d₀ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n))
          (pairExp (frobExp n lam) (frobExp n lam)) := by
        rw [Finset.mem_finsuppAntidiag]
        refine ⟨?_, Finset.subset_univ _⟩
        ext s
        rw [Finsupp.finsetSum_apply]
        cases s with
        | inl i =>
          rw [pairExp_inl, Finset.sum_eq_single i]
          · simp [d₀]
          · intro j _ hji; simp [d₀, hji]
          · intro h; exact absurd (Finset.mem_univ _) h
        | inr j =>
          rw [pairExp_inr, Finset.sum_eq_single j]
          · simp [d₀]
          · intro i _ hij; simp [d₀, hij]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [Finset.sum_eq_single d₀]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd hd₀_mem h
    · have hzero : ∀ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n))
          (pairExp (frobExp n lam) (frobExp n mu)),
          (if l = d₀ ∧ ∀ i, frobExp n mu (σ⁻¹ i) = frobExp n lam i then (1 : ℚ) else 0) = 0 := by
        intro l _
        rw [if_neg]
        rintro ⟨_, hmu_eq⟩
        apply hcond
        have hσ_mono : StrictMono (σ⁻¹ : S n) := by
          intro i j hij
          by_contra hnot
          have hle : σ⁻¹ j ≤ σ⁻¹ i := le_of_not_gt hnot
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact hij.ne (σ⁻¹.injective heq.symm)
          · have h1 := frobExp_strictAnti n mu hlt
            rw [hmu_eq i, hmu_eq j] at h1
            exact not_lt_of_gt (frobExp_strictAnti n lam hij) h1
        have hσinv1 : (σ⁻¹ : S n) = 1 := by
          ext i
          have hle : ∀ k : ℕ, ∀ x : Fin n, x.val = k → k ≤ (σ⁻¹ x).val := by
            intro k
            induction k with
            | zero => intro _ _; exact Nat.zero_le _
            | succ k ih =>
              intro x hx
              have hlt := hσ_mono (show (⟨k, by omega⟩ : Fin n) < x from Fin.mk_lt_mk.mpr (by omega))
              have := ih ⟨k, by omega⟩ rfl
              omega
          have hge : ∀ x : Fin n, x.val ≤ (σ⁻¹ x).val := fun x => hle x.val x rfl
          have hsum_eq : ∑ x : Fin n, (σ⁻¹ x).val = ∑ x : Fin n, x.val :=
            Equiv.sum_comp σ⁻¹ (fun x : Fin n => x.val)
          have hfin := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
            (f := fun x : Fin n => x.val) (g := fun x : Fin n => (σ⁻¹ x).val)
            (fun x _ => hge x)).mp hsum_eq.symm
          exact (hfin i (Finset.mem_univ i)).symm
        have hσ1 : σ = 1 := by
          rw [← inv_inv σ, hσinv1, inv_one]
        have hlam_mu : lam = mu := by
          apply frobExp_injective n
          ext i
          simpa [hσinv1] using (hmu_eq i).symm
        exact ⟨hσ1, hlam_mu⟩
      rw [Finset.sum_eq_zero hzero, smul_zero, if_neg hcond]
  have hconv :
      ∑ σ : S n,
        (MvPowerSeries.coeff (pairExp (frobExp n lam) (frobExp n mu)))
          (Equiv.Perm.sign σ • ∏ i : Fin n, (Matrix.of fun (i j : Fin n) => geomXY i j) (σ i) i) =
      ∑ σ : S n, if σ = 1 ∧ lam = mu then (1 : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    simpa [Units.smul_def] using hterm σ
  rw [hconv]
  by_cases hlm : lam = mu
  · subst hlm
    rw [if_pos rfl, Finset.sum_eq_single (1 : S n)]
    · simp
    · intro σ _ hσ; simp [hσ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hlm]
    exact Finset.sum_eq_zero fun σ _ => by simp [hlm]

/-- Nonnegative integer `n × n` matrices with prescribed row sums `α` and column sums `β`. -/
abbrev MatSet (n : ℕ) (α β : Fin n →₀ ℕ) :=
  { A : Fin n × Fin n → ℕ //
    (∀ i : Fin n, ∑ j : Fin n, A (i, j) = α i) ∧
    (∀ j : Fin n, ∑ i : Fin n, A (i, j) = β j) }

instance (n : ℕ) (α β : Fin n →₀ ℕ) : Fintype (MatSet n α β) := by
  let B : ℕ := (∑ i : Fin n, α i) + 1
  refine Fintype.ofInjective
    (fun A : MatSet n α β => fun p : Fin n × Fin n =>
      (⟨A.1 p, by
        have h1 : A.1 p ≤ ∑ j : Fin n, A.1 (p.1, j) :=
          Finset.single_le_sum (f := fun j => A.1 (p.1, j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.2)
        have h2 : α p.1 ≤ ∑ i : Fin n, α i :=
          Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.1)
        have h3 := A.2.1 p.1
        omega⟩ : Fin B)) ?_
  intro A₁ A₂ h
  apply Subtype.ext
  funext p
  exact congr_arg Fin.val (congr_fun h p)

lemma coeff_prod_geomXY {n : ℕ} (α β : Fin n →₀ ℕ) :
    (∏ p : Fin n × Fin n, geomXY p.1 p.2).coeff (pairExp α β) =
      (Fintype.card (MatSet n α β) : ℚ) := by
  classical
  rw [MvPowerSeries.coeff_prod]
  let mkL : MatSet n α β → ((Fin n × Fin n) →₀ (Fin n ⊕ Fin n →₀ ℕ)) := fun A =>
    Finsupp.equivFunOnFinite.symm fun p =>
      Finsupp.single (Sum.inl p.1) (A.1 p) + Finsupp.single (Sum.inr p.2) (A.1 p)
  have hmkL_mem : ∀ A : MatSet n α β,
      mkL A ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n × Fin n)) (pairExp α β) := by
    intro A
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    ext s
    rw [Finsupp.finsetSum_apply]
    cases s with
    | inl i =>
      rw [pairExp_inl, ← A.2.1 i, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => ?_; simp [mkL]
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun j _ => by simp [mkL, hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    | inr j =>
      rw [pairExp_inr, ← A.2.2 j, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun i _ => ?_; simp [mkL]
      · intro j' _ hj'
        exact Finset.sum_eq_zero fun i _ => by simp [mkL, hj']
      · intro h; exact absurd (Finset.mem_univ _) h
  have hterm : ∀ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin n × Fin n)) (pairExp α β),
      (∏ p : Fin n × Fin n, (geomXY p.1 p.2).coeff (l p)) =
        if ∃ A : MatSet n α β, mkL A = l then (1 : ℚ) else 0 := by
    intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    by_cases h : ∀ p : Fin n × Fin n, ∃ k : ℕ,
        l p = Finsupp.single (Sum.inl p.1) k + Finsupp.single (Sum.inr p.2) k
    · choose k hk using h
      have hrow : ∀ i : Fin n, ∑ j : Fin n, k (i, j) = α i := by
        intro i
        have hsum := congr_arg (fun f : Fin n ⊕ Fin n →₀ ℕ => f (Sum.inl i)) hl.1
        rw [Finsupp.finsetSum_apply, pairExp_inl, Fintype.sum_prod_type] at hsum
        rw [Finset.sum_eq_single i] at hsum
        · simpa [hk] using hsum
        · intro i' _ hi'
          exact Finset.sum_eq_zero fun j _ => by simp [hk (i', j), hi']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hcol : ∀ j : Fin n, ∑ i : Fin n, k (i, j) = β j := by
        intro j
        have hsum := congr_arg (fun f : Fin n ⊕ Fin n →₀ ℕ => f (Sum.inr j)) hl.1
        rw [Finsupp.finsetSum_apply, pairExp_inr, Fintype.sum_prod_type_right] at hsum
        rw [Finset.sum_eq_single j] at hsum
        · simpa [hk] using hsum
        · intro j' _ hj'
          exact Finset.sum_eq_zero fun i _ => by simp [hk (i, j'), hj']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      let A : MatSet n α β := ⟨k, hrow, hcol⟩
      have hAl : mkL A = l := by
        refine Finsupp.ext fun p => ?_
        exact (hk p).symm
      rw [if_pos ⟨A, hAl⟩]
      exact Finset.prod_eq_one fun p _ => by rw [coeff_geomXY, if_pos ⟨k p, hk p⟩]
    · have hnot : ¬ ∃ A : MatSet n α β, mkL A = l := by
        rintro ⟨A, rfl⟩
        exact h fun p => ⟨A.1 p, rfl⟩
      rw [if_neg hnot]
      push Not at h
      obtain ⟨p, hp⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ p)
        (by rw [coeff_geomXY, if_neg (not_exists.mpr hp)])
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun A _ => mkL A) ?_ ?_ ?_
  · intro A _
    exact Finset.mem_filter.mpr ⟨hmkL_mem A, ⟨A, rfl⟩⟩
  · intro A₁ _ A₂ _ h
    apply Subtype.ext
    funext p
    have := congr_arg (fun g : (Fin n × Fin n) →₀ (Fin n ⊕ Fin n →₀ ℕ) => g p (Sum.inl p.1)) h
    simpa [mkL] using this
  · intro l hl
    obtain ⟨_, A, rfl⟩ := Finset.mem_filter.mp hl
    exact ⟨A, Finset.mem_univ _, rfl⟩

/-- Functions `φ : Fin n → Fin n × Fin n` with prescribed marginal counts `(α, β)`. -/
abbrev PairColSet (n : ℕ) (α β : Fin n →₀ ℕ) :=
  { φ : Fin n → Fin n × Fin n //
    (∀ i : Fin n, #((Finset.univ : Finset (Fin n)).filter (fun k => (φ k).1 = i)) = α i) ∧
    (∀ j : Fin n, #((Finset.univ : Finset (Fin n)).filter (fun k => (φ k).2 = j)) = β j) }

instance (n : ℕ) (α β : Fin n →₀ ℕ) : MulAction (S n) (PairColSet n α β) where
  smul g φ := ⟨fun k => φ.1 (g⁻¹ k),
    ⟨fun i => by
      have hbij : #((Finset.univ : Finset (Fin n)).filter (fun k => (φ.1 (g⁻¹ k)).1 = i)) =
          #((Finset.univ : Finset (Fin n)).filter (fun k => (φ.1 k).1 = i)) := by
        refine Finset.card_bij (fun k _ => g⁻¹ k) ?_ ?_ ?_
        · intro k hk; simpa using hk
        · intro k₁ _ k₂ _ h; exact g⁻¹.injective h
        · intro y hy; exact ⟨g y, by simpa using hy, by simp⟩
      rw [hbij, φ.2.1 i],
     fun j => by
      have hbij : #((Finset.univ : Finset (Fin n)).filter (fun k => (φ.1 (g⁻¹ k)).2 = j)) =
          #((Finset.univ : Finset (Fin n)).filter (fun k => (φ.1 k).2 = j)) := by
        refine Finset.card_bij (fun k _ => g⁻¹ k) ?_ ?_ ?_
        · intro k hk; simpa using hk
        · intro k₁ _ k₂ _ h; exact g⁻¹.injective h
        · intro y hy; exact ⟨g y, by simpa using hy, by simp⟩
      rw [hbij, φ.2.2 j]⟩⟩
  one_smul φ := by apply Subtype.ext; funext k; rfl
  mul_smul g h φ := by
    apply Subtype.ext; funext k
    change φ.1 ((g * h)⁻¹ k) = φ.1 (h⁻¹ (g⁻¹ k))
    simp [mul_inv_rev]

lemma smul_pairColSet_eq_self_iff {n : ℕ} {α β : Fin n →₀ ℕ} (g : S n) (φ : PairColSet n α β) :
    g • φ = φ ↔ ∀ k : Fin n, φ.1 (g k) = φ.1 k := by
  constructor
  · intro h k
    have := congr_fun (congr_arg Subtype.val h) (g k)
    simpa [HSMul.hSMul, SMul.smul] using this.symm
  · intro h
    apply Subtype.ext
    funext k
    have := h (g⁻¹ k)
    simpa [HSMul.hSMul, SMul.smul] using this.symm

lemma card_orbits_pairColSet {n : ℕ} {α β : Fin n →₀ ℕ}
    [Fintype (Quotient (MulAction.orbitRel (S n) (PairColSet n α β)))]
    (hα : ∑ i : Fin n, α i = n) :
    Fintype.card (Quotient (MulAction.orbitRel (S n) (PairColSet n α β))) =
      Fintype.card (MatSet n α β) := by
  let countMat : PairColSet n α β → MatSet n α β := fun φ =>
    ⟨fun p => #((Finset.univ : Finset (Fin n)).filter (fun k => φ.1 k = p)),
      ⟨fun i => by
        rw [← φ.2.1 i]
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin n)).filter (fun k => (φ.1 k).1 = i))
          (t := (Finset.univ : Finset (Fin n))) (f := fun k => (φ.1 k).2)
          (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun j _ => ?_
        apply congr_arg Finset.card
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff],
       fun j => by
        rw [← φ.2.2 j]
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Fin n)).filter (fun k => (φ.1 k).2 = j))
          (t := (Finset.univ : Finset (Fin n))) (f := fun k => (φ.1 k).1)
          (fun _ _ => Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun i _ => ?_
        apply congr_arg Finset.card
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, and_comm]⟩⟩
  have hinv : ∀ (φ₁ φ₂ : PairColSet n α β),
      (MulAction.orbitRel (S n) (PairColSet n α β)) φ₁ φ₂ → countMat φ₁ = countMat φ₂ := by
    intro φ₁ φ₂ ⟨g, hg⟩
    apply Subtype.ext
    funext p
    simp only [countMat, ← hg]
    refine Finset.card_bij (fun k _ => g⁻¹ k) ?_ ?_ ?_
    · intro k hk; simpa [HSMul.hSMul, SMul.smul] using hk
    · intro k₁ _ k₂ _ h; exact g⁻¹.injective h
    · intro y hy; exact ⟨g y, by simpa [HSMul.hSMul, SMul.smul] using hy, by simp⟩
  let f : Quotient (MulAction.orbitRel (S n) (PairColSet n α β)) → MatSet n α β :=
    Quotient.lift countMat hinv
  refine Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun φ₁ φ₂ h => ?_) hq
    apply Quotient.sound
    have hcard : ∀ p : Fin n × Fin n,
        Fintype.card { k : Fin n // φ₁.1 k = p } = Fintype.card { k : Fin n // φ₂.1 k = p } := by
      intro p
      have h' : countMat φ₁ = countMat φ₂ := h
      have := congr_fun (congr_arg Subtype.val h') p
      simpa [countMat, Fintype.card_subtype] using this
    let eFib : ∀ p : Fin n × Fin n,
        { k : Fin n // φ₁.1 k = p } ≃ { k : Fin n // φ₂.1 k = p } :=
      fun p => Fintype.equivOfCardEq (hcard p)
    let g : S n :=
      ((Equiv.sigmaFiberEquiv φ₁.1).symm.trans (Equiv.sigmaCongrRight eFib)).trans
        (Equiv.sigmaFiberEquiv φ₂.1)
    refine ⟨g⁻¹, ?_⟩
    apply Subtype.ext
    funext k
    change φ₂.1 ((g⁻¹)⁻¹ k) = φ₁.1 k
    rw [inv_inv]
    have hgk : g k = (eFib (φ₁.1 k) ⟨k, rfl⟩).1 := rfl
    rw [hgk]
    exact (eFib (φ₁.1 k) ⟨k, rfl⟩).2
  · intro A
    have hsumA : ∑ p : Fin n × Fin n, A.1 p = n := by
      rw [Fintype.sum_prod_type]
      simp_rw [A.2.1]
      exact hα
    have hcard_sig : Fintype.card (Fin n) = Fintype.card (Σ p : Fin n × Fin n, Fin (A.1 p)) := by
      rw [Fintype.card_fin, Fintype.card_sigma]
      simp [hsumA]
    let e : Fin n ≃ Σ p : Fin n × Fin n, Fin (A.1 p) := Fintype.equivOfCardEq hcard_sig
    let φFun : Fin n → Fin n × Fin n := fun k => (e k).1
    have hcnt : ∀ p : Fin n × Fin n,
        #((Finset.univ : Finset (Fin n)).filter (fun k => φFun k = p)) = A.1 p := by
      intro p
      rw [← Fintype.card_subtype]
      have hbi : { k : Fin n // (e k).1 = p } ≃ Fin (A.1 p) :=
        { toFun := fun k => cast (by rw [k.2]) (e k.1).2
          invFun := fun r => ⟨e.symm ⟨p, r⟩, by simp⟩
          left_inv := fun k => by
            apply Subtype.ext
            apply e.injective
            rw [e.apply_symm_apply]
            exact Sigma.ext k.2.symm (by simp)
          right_inv := fun r => eq_of_heq ((cast_heq _ _).trans (by rw [e.apply_symm_apply])) }
      simpa using Fintype.card_congr hbi
    let φ : PairColSet n α β :=
      ⟨φFun,
        ⟨fun i => by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset (Fin n)).filter (fun k => (φFun k).1 = i))
            (t := (Finset.univ : Finset (Fin n))) (f := fun k => (φFun k).2)
            (fun _ _ => Finset.mem_univ _)
          rw [hfib, ← A.2.1 i]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hcnt (i, j)]
          congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff],
         fun j => by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset (Fin n)).filter (fun k => (φFun k).2 = j))
            (t := (Finset.univ : Finset (Fin n))) (f := fun k => (φFun k).1)
            (fun _ _ => Finset.mem_univ _)
          rw [hfib, ← A.2.2 j]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hcnt (i, j)]
          congr 1; ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, and_comm]⟩⟩
    refine ⟨Quotient.mk _ φ, ?_⟩
    apply Subtype.ext
    funext p
    exact hcnt p

lemma burnside_powerSum_coeff {n : ℕ} {α β : Fin n →₀ ℕ} (hα : ∑ i : Fin n, α i = n) :
    ((n.factorial : ℚ)⁻¹ *
      ∑ g : S n,
        (((g.partition.parts.map (powerSum n)).prod.coeff α : ℤ) : ℚ) *
        (((g.partition.parts.map (powerSum n)).prod.coeff β : ℤ) : ℚ)) =
      (∏ p : Fin n × Fin n, geomXY p.1 p.2).coeff (pairExp α β) := by
  classical
  have hterm : ∀ g : S n,
      (((g.partition.parts.map (powerSum n)).prod.coeff α : ℤ) : ℚ) *
      (((g.partition.parts.map (powerSum n)).prod.coeff β : ℤ) : ℚ) =
        (Fintype.card (MulAction.fixedBy (PairColSet n α β) g) : ℚ) := by
    intro g
    rw [coeff_powerSumProd_eq_card_fixed g α, coeff_powerSumProd_eq_card_fixed g β]
    push_cast
    rw [← Nat.cast_mul]
    congr 1
    have heq :
        #((Finset.univ : Finset (ColSet n α)).filter (fun f => g • f = f)) *
        #((Finset.univ : Finset (ColSet n β)).filter (fun f => g • f = f)) =
        #((Finset.univ : Finset (PairColSet n α β)).filter (fun φ => g • φ = φ)) := by
      rw [← Finset.card_product]
      refine Finset.card_bij
        (fun p _ => ⟨fun k => (p.1.1 k, p.2.1 k), ⟨p.1.2, p.2.2⟩⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [smul_pairColSet_eq_self_iff]
        intro k
        exact Prod.ext ((smul_colSet_eq_self_iff g p.1).mp hp.1 k)
          ((smul_colSet_eq_self_iff g p.2).mp hp.2 k)
      · intro p₁ _ p₂ _ h
        apply Prod.ext <;> apply Subtype.ext <;> funext k
        · exact congr_arg Prod.fst (congr_fun (congr_arg Subtype.val h) k)
        · exact congr_arg Prod.snd (congr_fun (congr_arg Subtype.val h) k)
      · intro φ hφ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
        let f₁ : ColSet n α := ⟨fun k => (φ.1 k).1, φ.2.1⟩
        let f₂ : ColSet n β := ⟨fun k => (φ.1 k).2, φ.2.2⟩
        refine ⟨(f₁, f₂), ?_, by ext k <;> rfl⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfix := (smul_pairColSet_eq_self_iff g φ).mp hφ
        exact ⟨(smul_colSet_eq_self_iff g f₁).mpr fun k => congr_arg Prod.fst (hfix k),
          (smul_colSet_eq_self_iff g f₂).mpr fun k => congr_arg Prod.snd (hfix k)⟩
    rw [heq]
    rw [← Fintype.card_subtype]
    rfl
  simp_rw [hterm, ← Nat.cast_sum]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (S n) (PairColSet n α β)
  rw [hburn, card_orbits_pairColSet hα, Fintype.card_perm, Fintype.card_fin, Nat.cast_mul]
  have hfact_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← coeff_prod_geomXY α β]
  field_simp [hfact_ne]

lemma prod_X_pow_mvPowerSeries {n : ℕ} (e : Fin n →₀ ℕ) (f : Fin n → Fin n ⊕ Fin n)
    (hf : Function.Injective f) :
    (∏ i : Fin n, (MvPowerSeries.X (f i) : MvPowerSeries (Fin n ⊕ Fin n) ℚ) ^ (e i)) =
      MvPowerSeries.monomial (e.mapDomain f) (1 : ℚ) := by
  have hstep : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, (MvPowerSeries.X (f i) : MvPowerSeries (Fin n ⊕ Fin n) ℚ) ^ (e i)) =
        MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single (f i) (e i)) (1 : ℚ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_eq_C]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      have hpow : (MvPowerSeries.X (f a) : MvPowerSeries (Fin n ⊕ Fin n) ℚ) ^ (e a) =
          MvPowerSeries.monomial (Finsupp.single (f a) (e a)) (1 : ℚ) := by
        induction e a with
        | zero => simp [MvPowerSeries.monomial_zero_eq_C]
        | succ k ihk =>
          rw [pow_succ, ihk, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
            ← Finsupp.single_add]
      rw [hpow, MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [hstep Finset.univ]
  apply congr_arg (fun d => MvPowerSeries.monomial d (1 : ℚ))
  ext x
  rw [Finsupp.finsetSum_apply]
  by_cases hx : ∃ i : Fin n, f i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [Finsupp.mapDomain_apply hf, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [show f j ≠ f i from fun h => hji (hf h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hx
    have h0 : e.mapDomain f x = 0 := by
      rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun i _ => by simp [hx i]
    rw [h0]
    exact Finset.sum_eq_zero fun i _ => by simp [hx i]

lemma frobChar_orthonormal_rat {n : ℕ} (lam mu : PartN n) :
    ((n.factorial : ℚ)⁻¹ * ∑ g : S n, (frobChar n lam g : ℚ) * (frobChar n mu g : ℚ)) =
      if lam = mu then 1 else 0 := by
  have hexp : ∀ (nu : PartN n) (g : S n),
      (frobChar n nu g : ℚ) =
        ∑ σ : S n,
          if permDeltaExp n σ ≤ frobExp n nu then
            (Equiv.Perm.sign σ : ℚ) *
              (((g.partition.parts.map (powerSum n)).prod.coeff
                (frobExp n nu - permDeltaExp n σ) : ℤ) : ℚ)
          else 0 := by
    intro nu g
    have hint : frobChar n nu g =
        ∑ σ : S n,
          if permDeltaExp n σ ≤ frobExp n nu then
            (Equiv.Perm.sign σ : ℤ) *
              ((g.partition.parts.map (powerSum n)).prod).coeff (frobExp n nu - permDeltaExp n σ)
          else 0 := by
      rw [frobChar, frobCharPart, permPart_parts, frobeniusPolynomial_eq, vandermondePoly_eq_sum,
        Finset.sum_mul, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [MvPolynomial.coeff_monomial_mul']
    rw [hint, Int.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  have hlhs :
      ((n.factorial : ℚ)⁻¹ * ∑ g : S n, (frobChar n lam g : ℚ) * (frobChar n mu g : ℚ)) =
        ∑ σ : S n, ∑ τ : S n,
          if permDeltaExp n σ ≤ frobExp n lam ∧ permDeltaExp n τ ≤ frobExp n mu then
            (Equiv.Perm.sign σ : ℚ) * (Equiv.Perm.sign τ : ℚ) *
              (∏ p : Fin n × Fin n, geomXY p.1 p.2).coeff
                (pairExp (frobExp n lam - permDeltaExp n σ) (frobExp n mu - permDeltaExp n τ))
          else 0 := by
    simp_rw [hexp lam, hexp mu, Finset.sum_mul]
    have hcomm_inner :
        ∑ g : S n, ∑ σ : S n,
          (if permDeltaExp n σ ≤ frobExp n lam then
            (Equiv.Perm.sign σ : ℚ) *
              (((g.partition.parts.map (powerSum n)).prod.coeff
                (frobExp n lam - permDeltaExp n σ) : ℤ) : ℚ)
          else 0) *
          (∑ τ : S n,
            if permDeltaExp n τ ≤ frobExp n mu then
              (Equiv.Perm.sign τ : ℚ) *
                (((g.partition.parts.map (powerSum n)).prod.coeff
                  (frobExp n mu - permDeltaExp n τ) : ℤ) : ℚ)
            else 0) =
        ∑ σ : S n, ∑ τ : S n, ∑ g : S n,
          (if permDeltaExp n σ ≤ frobExp n lam then
            (Equiv.Perm.sign σ : ℚ) *
              (((g.partition.parts.map (powerSum n)).prod.coeff
                (frobExp n lam - permDeltaExp n σ) : ℤ) : ℚ)
          else 0) *
          (if permDeltaExp n τ ≤ frobExp n mu then
            (Equiv.Perm.sign τ : ℚ) *
              (((g.partition.parts.map (powerSum n)).prod.coeff
                (frobExp n mu - permDeltaExp n τ) : ℤ) : ℚ)
          else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    rw [hcomm_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hcond : permDeltaExp n σ ≤ frobExp n lam ∧ permDeltaExp n τ ≤ frobExp n mu
    · rw [if_pos hcond]
      have hα : ∑ i : Fin n, (frobExp n lam - permDeltaExp n σ) i = n := by
        have hadd : ∑ i : Fin n, (frobExp n lam - permDeltaExp n σ) i +
            ∑ i : Fin n, permDeltaExp n σ i = ∑ i : Fin n, frobExp n lam i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hcond.1 i)
        rw [permDeltaExp_sum, frobExp_sum] at hadd
        omega
      have hsum_eq :
          (∑ g : S n,
            (if permDeltaExp n σ ≤ frobExp n lam then
              (Equiv.Perm.sign σ : ℚ) *
                (((g.partition.parts.map (powerSum n)).prod.coeff
                  (frobExp n lam - permDeltaExp n σ) : ℤ) : ℚ)
            else 0) *
            (if permDeltaExp n τ ≤ frobExp n mu then
              (Equiv.Perm.sign τ : ℚ) *
                (((g.partition.parts.map (powerSum n)).prod.coeff
                  (frobExp n mu - permDeltaExp n τ) : ℤ) : ℚ)
            else 0)) =
          (Equiv.Perm.sign σ : ℚ) * (Equiv.Perm.sign τ : ℚ) *
            ∑ g : S n,
              (((g.partition.parts.map (powerSum n)).prod.coeff
                (frobExp n lam - permDeltaExp n σ) : ℤ) : ℚ) *
              (((g.partition.parts.map (powerSum n)).prod.coeff
                (frobExp n mu - permDeltaExp n τ) : ℤ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [if_pos hcond.1, if_pos hcond.2]
        ring
      rw [hsum_eq, ← mul_assoc, mul_comm ((n.factorial : ℚ)⁻¹), mul_assoc,
        burnside_powerSum_coeff hα]
    · rw [if_neg hcond]
      have hzero : ∀ g : S n,
          (if permDeltaExp n σ ≤ frobExp n lam then
            (Equiv.Perm.sign σ : ℚ) *
              (((g.partition.parts.map (powerSum n)).prod.coeff
                (frobExp n lam - permDeltaExp n σ) : ℤ) : ℚ)
          else 0) *
          (if permDeltaExp n τ ≤ frobExp n mu then
            (Equiv.Perm.sign τ : ℚ) *
              (((g.partition.parts.map (powerSum n)).prod.coeff
                (frobExp n mu - permDeltaExp n τ) : ℤ) : ℚ)
          else 0) = 0 := by
        intro g
        by_cases h1 : permDeltaExp n σ ≤ frobExp n lam
        · have h2 : ¬ permDeltaExp n τ ≤ frobExp n mu := fun h2 => hcond ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      rw [Finset.sum_eq_zero fun g _ => hzero g, mul_zero]
  rw [hlhs, ← coeff_det_geomXY lam mu]
  have hcauchy := cauchy_det_eq n
    (fun i => (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) ℚ))
    (fun j => (MvPowerSeries.X (Sum.inr j) : MvPowerSeries (Fin n ⊕ Fin n) ℚ))
    (Matrix.of fun i j => geomXY i j)
    (fun i j => one_sub_XY_mul_geomXY i j)
  simp only [Matrix.of_apply] at hcauchy
  rw [hcauchy]
  have hprod_flat : (∏ i : Fin n, ∏ j : Fin n, geomXY i j) =
      ∏ p : Fin n × Fin n, geomXY p.1 p.2 :=
    (Fintype.prod_prod_type (fun p : Fin n × Fin n => geomXY p.1 p.2)).symm
  rw [hprod_flat]
  set G : MvPowerSeries (Fin n ⊕ Fin n) ℚ := ∏ p : Fin n × Fin n, geomXY p.1 p.2
  rw [vandermondeRing_eq_sum, vandermondeRing_eq_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hX : (∏ i : Fin n, (MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin n ⊕ Fin n) ℚ) ^
      (n - 1 - (σ i).val)) =
      MvPowerSeries.monomial ((permDeltaExp n σ).mapDomain Sum.inl) (1 : ℚ) :=
    prod_X_pow_mvPowerSeries (permDeltaExp n σ) Sum.inl Sum.inl_injective
  have hY : (∏ j : Fin n, (MvPowerSeries.X (Sum.inr j) : MvPowerSeries (Fin n ⊕ Fin n) ℚ) ^
      (n - 1 - (τ j).val)) =
      MvPowerSeries.monomial ((permDeltaExp n τ).mapDomain Sum.inr) (1 : ℚ) :=
    prod_X_pow_mvPowerSeries (permDeltaExp n τ) Sum.inr Sum.inr_injective
  have hpair_eq : (permDeltaExp n σ).mapDomain Sum.inl + (permDeltaExp n τ).mapDomain Sum.inr =
      pairExp (permDeltaExp n σ) (permDeltaExp n τ) := by
    ext s
    cases s with
    | inl i =>
      simp only [Finsupp.add_apply, pairExp_inl, Finsupp.mapDomain_apply Sum.inl_injective]
      have h0 : (permDeltaExp n τ).mapDomain Sum.inr (Sum.inl i) = 0 := by
        rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun j _ => by simp
      rw [h0, add_zero]
    | inr j =>
      simp only [Finsupp.add_apply, pairExp_inr, Finsupp.mapDomain_apply Sum.inr_injective]
      have h0 : (permDeltaExp n σ).mapDomain Sum.inl (Sum.inr j) = 0 := by
        rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun i _ => by simp
      rw [h0, zero_add]
  rw [hX, hY, smul_mul_assoc, mul_smul_comm, MvPowerSeries.monomial_mul_monomial, mul_one,
    hpair_eq, smul_mul_assoc, smul_mul_assoc, map_zsmul, map_zsmul,
    MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle_iff : pairExp (permDeltaExp n σ) (permDeltaExp n τ) ≤
      pairExp (frobExp n lam) (frobExp n mu) ↔
      permDeltaExp n σ ≤ frobExp n lam ∧ permDeltaExp n τ ≤ frobExp n mu := by
    constructor
    · intro h
      exact ⟨fun i => h (Sum.inl i), fun j => h (Sum.inr j)⟩
    · rintro ⟨h1, h2⟩ s
      cases s with
      | inl i => exact h1 i
      | inr j => exact h2 j
  have hsub_eq : pairExp (frobExp n lam) (frobExp n mu) -
      pairExp (permDeltaExp n σ) (permDeltaExp n τ) =
      pairExp (frobExp n lam - permDeltaExp n σ) (frobExp n mu - permDeltaExp n τ) := by
    ext s; cases s <;> simp
  by_cases hcond : permDeltaExp n σ ≤ frobExp n lam ∧ permDeltaExp n τ ≤ frobExp n mu
  · rw [if_pos hcond, if_pos (hle_iff.mpr hcond), hsub_eq]
    simp only [zsmul_eq_mul]
    ring
  · rw [if_neg hcond, if_neg (mt hle_iff.mp hcond), smul_zero, smul_zero]

lemma frobChar_orthonormal_complex {n : ℕ} (lam mu : PartN n) :
    ((Nat.card (S n) : ℂ)⁻¹ *
      ∑ g : S n, (frobChar n lam g : ℂ) * (frobChar n mu g⁻¹ : ℂ)) =
      if lam = mu then 1 else 0 := by
  have hcard : Nat.card (S n) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  simp_rw [frobChar_inv, hcard]
  have hrat := frobChar_orthonormal_rat lam mu
  have hcast := congr_arg (Rat.cast (K := ℂ)) hrat
  split_ifs at hcast ⊢ <;> simpa [map_mul, map_inv₀, map_sum] using hcast

/-! ## Part 5: Matching simple representations with `frobChar` and proving `OMA.solution` -/

lemma list_sum_sq_eq_one {α : Type*} :
    ∀ (L : List (α × ℤ)),
      (L.map (fun p => p.2 ^ 2)).sum = 1 →
      ∃ p ∈ L, (p.2 = 1 ∨ p.2 = -1) ∧ ∀ q ∈ L, q ≠ p → q.2 = 0 := by
  intro L
  induction L with
  | nil => simp
  | cons hd tl ih =>
    intro hsum
    simp only [List.map_cons, List.sum_cons] at hsum
    have htl_nonneg : 0 ≤ (tl.map (fun p => p.2 ^ 2)).sum := by
      clear hsum ih
      induction tl with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.map_cons, List.sum_cons]
        have hx : 0 ≤ x.2 ^ 2 := sq_nonneg x.2
        omega
    have hhd_nonneg : 0 ≤ hd.2 ^ 2 := sq_nonneg hd.2
    by_cases hhd0 : hd.2 = 0
    · have htl1 : (tl.map (fun p => p.2 ^ 2)).sum = 1 := by
        rw [hhd0, zero_pow (by decide : 2 ≠ 0), zero_add] at hsum
        exact hsum
      obtain ⟨p, hp_mem, hp_pm, hp_rest⟩ := ih htl1
      refine ⟨p, List.mem_cons_of_mem hd hp_mem, hp_pm, fun q hq hqp => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hhd0
      · exact hp_rest q hq' hqp
    · have hhd_ge1 : 1 ≤ hd.2 ^ 2 := by
        have hpos : 0 < hd.2 ^ 2 := sq_pos_of_ne_zero hhd0
        omega
      have hhd_eq1 : hd.2 ^ 2 = 1 := by omega
      have htl_eq0 : (tl.map (fun p => p.2 ^ 2)).sum = 0 := by omega
      have hhd_pm : hd.2 = 1 ∨ hd.2 = -1 := sq_eq_one_iff.mp hhd_eq1
      have htl_zero : ∀ q ∈ tl, q.2 = 0 := by
        clear hsum ih hhd_nonneg hhd0 hhd_ge1 hhd_eq1 hhd_pm htl_nonneg
        induction tl with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons] at htl_eq0
          have hx : 0 ≤ x.2 ^ 2 := sq_nonneg x.2
          have hxs : 0 ≤ (xs.map (fun p => p.2 ^ 2)).sum := by
            clear htl_eq0 ihx hx
            induction xs with
            | nil => simp
            | cons y ys ihy =>
              simp only [List.map_cons, List.sum_cons]
              have := sq_nonneg y.2
              omega
          have hx0 : x.2 = 0 := sq_eq_zero_iff.mp (by omega)
          have hxs0 : (xs.map (fun p => p.2 ^ 2)).sum = 0 := by omega
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hx0
          · exact ihx hxs0 q hq'
      refine ⟨hd, List.mem_cons_self, hhd_pm, fun q hq hqne => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd rfl hqne
      · exact htl_zero q hq'

/-- Every `frobChar n lam` equals `± V.character` for some simple `V : FDRep ℂ (S n)`. -/
lemma exists_simple_of_partN {n : ℕ} (lam : PartN n) :
    ∃ (V : FDRep ℂ (S n)), Simple V ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ g : S n, (frobChar n lam g : ℂ) = (ε : ℂ) * V.character g := by
  have hcard_ne : (Nat.card (S n) : ℂ) ≠ 0 := by
    have : 0 < Nat.card (S n) := Nat.card_pos
    exact Nat.cast_ne_zero.mpr this.ne'
  let _ : Invertible (Nat.card (S n) : ℂ) := invertibleOfNonzero hcard_ne
  obtain ⟨D, hDS, hDpw, hDsum⟩ := frobChar_eq_dedup_simple n lam
  have hnorm : (((D.map (fun p => p.2 ^ 2)).sum : ℤ) : ℂ) = 1 := by
    have horth := frobChar_orthonormal_complex lam lam
    rw [if_pos rfl] at horth
    rw [← horth]
    simp_rw [hDsum]
    have hsum_ip :
        ∀ (M : List (FDRep ℂ (S n) × ℤ)),
          (∀ p ∈ M, Simple p.1) →
          M.Pairwise (fun p q => ¬ Nonempty (p.1 ≅ q.1)) →
          (Nat.card (S n) : ℂ)⁻¹ *
            ∑ g : S n,
              (M.map (fun p => (p.2 : ℂ) * p.1.character g)).sum *
              (M.map (fun p => (p.2 : ℂ) * p.1.character g⁻¹)).sum =
            (((M.map (fun p => p.2 ^ 2)).sum : ℤ) : ℂ) := by
      intro M hMS hMpw
      induction M with
      | nil => simp
      | cons hd tl ih =>
        rw [List.pairwise_cons] at hMpw
        have hhdS : Simple hd.1 := hMS hd List.mem_cons_self
        have htlS : ∀ p ∈ tl, Simple p.1 := fun p hp => hMS p (List.mem_cons_of_mem hd hp)
        have hcross1 :
            (Nat.card (S n) : ℂ)⁻¹ *
              ∑ g : S n,
                ((hd.2 : ℂ) * hd.1.character g) *
                (tl.map (fun p => (p.2 : ℂ) * p.1.character g⁻¹)).sum = 0 := by
          have hinner : ∀ (N : List (FDRep ℂ (S n) × ℤ)),
              (∀ p ∈ N, Simple p.1) →
              (∀ p ∈ N, ¬ Nonempty (hd.1 ≅ p.1)) →
              (Nat.card (S n) : ℂ)⁻¹ *
                ∑ g : S n,
                  ((hd.2 : ℂ) * hd.1.character g) *
                  (N.map (fun p => (p.2 : ℂ) * p.1.character g⁻¹)).sum = 0 := by
            intro N hNS hNno
            induction N with
            | nil => simp
            | cons q qs ihq =>
              have hqS : Simple q.1 := hNS q List.mem_cons_self
              have hqno : ¬ Nonempty (hd.1 ≅ q.1) := hNno q List.mem_cons_self
              simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
              rw [ihq (fun p hp => hNS p (List.mem_cons_of_mem q hp))
                (fun p hp => hNno p (List.mem_cons_of_mem q hp)), add_zero]
              have hterm :
                  (Nat.card (S n) : ℂ)⁻¹ *
                    ∑ g : S n, ((hd.2 : ℂ) * hd.1.character g) * ((q.2 : ℂ) * q.1.character g⁻¹) =
                  (hd.2 : ℂ) * (q.2 : ℂ) *
                    ((Nat.card (S n) : ℂ)⁻¹ * ∑ g : S n, hd.1.character g * q.1.character g⁻¹) := by
                rw [mul_left_comm, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
                congr 1; ext g; ring
              rw [hterm, FDRep.char_orthonormal hd.1 q.1, if_neg hqno]
              simp
          exact hinner tl htlS hMpw.1
        have hcross2 :
            (Nat.card (S n) : ℂ)⁻¹ *
              ∑ g : S n,
                (tl.map (fun p => (p.2 : ℂ) * p.1.character g)).sum *
                ((hd.2 : ℂ) * hd.1.character g⁻¹) = 0 := by
          have hinner : ∀ (N : List (FDRep ℂ (S n) × ℤ)),
              (∀ p ∈ N, Simple p.1) →
              (∀ p ∈ N, ¬ Nonempty (hd.1 ≅ p.1)) →
              (Nat.card (S n) : ℂ)⁻¹ *
                ∑ g : S n,
                  (N.map (fun p => (p.2 : ℂ) * p.1.character g)).sum *
                  ((hd.2 : ℂ) * hd.1.character g⁻¹) = 0 := by
            intro N hNS hNno
            induction N with
            | nil => simp
            | cons q qs ihq =>
              have hqS : Simple q.1 := hNS q List.mem_cons_self
              have hqno : ¬ Nonempty (q.1 ≅ hd.1) := fun h => hNno q List.mem_cons_self ⟨h.some.symm⟩
              simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, mul_add]
              rw [ihq (fun p hp => hNS p (List.mem_cons_of_mem q hp))
                (fun p hp => hNno p (List.mem_cons_of_mem q hp)), add_zero]
              have hterm :
                  (Nat.card (S n) : ℂ)⁻¹ *
                    ∑ g : S n, ((q.2 : ℂ) * q.1.character g) * ((hd.2 : ℂ) * hd.1.character g⁻¹) =
                  (q.2 : ℂ) * (hd.2 : ℂ) *
                    ((Nat.card (S n) : ℂ)⁻¹ * ∑ g : S n, q.1.character g * hd.1.character g⁻¹) := by
                rw [mul_left_comm, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
                congr 1; ext g; ring
              rw [hterm, FDRep.char_orthonormal q.1 hd.1, if_neg hqno]
              simp
          exact hinner tl htlS hMpw.1
        have hdiag :
            (Nat.card (S n) : ℂ)⁻¹ *
              ∑ g : S n, ((hd.2 : ℂ) * hd.1.character g) * ((hd.2 : ℂ) * hd.1.character g⁻¹) =
            ((hd.2 ^ 2 : ℤ) : ℂ) := by
          have hterm :
              (Nat.card (S n) : ℂ)⁻¹ *
                ∑ g : S n, ((hd.2 : ℂ) * hd.1.character g) * ((hd.2 : ℂ) * hd.1.character g⁻¹) =
              (hd.2 : ℂ) * (hd.2 : ℂ) *
                ((Nat.card (S n) : ℂ)⁻¹ * ∑ g : S n, hd.1.character g * hd.1.character g⁻¹) := by
            rw [mul_left_comm, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            congr 1; ext g; ring
          rw [hterm, FDRep.char_orthonormal hd.1 hd.1, if_pos ⟨Iso.refl hd.1⟩]
          simp [sq]
        have hexpand :
            (Nat.card (S n) : ℂ)⁻¹ *
              ∑ g : S n,
                ((hd.2 : ℂ) * hd.1.character g +
                  (tl.map (fun p => (p.2 : ℂ) * p.1.character g)).sum) *
                ((hd.2 : ℂ) * hd.1.character g⁻¹ +
                  (tl.map (fun p => (p.2 : ℂ) * p.1.character g⁻¹)).sum) =
            ((Nat.card (S n) : ℂ)⁻¹ *
              ∑ g : S n, ((hd.2 : ℂ) * hd.1.character g) * ((hd.2 : ℂ) * hd.1.character g⁻¹)) +
            ((Nat.card (S n) : ℂ)⁻¹ *
              ∑ g : S n, ((hd.2 : ℂ) * hd.1.character g) *
                (tl.map (fun p => (p.2 : ℂ) * p.1.character g⁻¹)).sum) +
            ((Nat.card (S n) : ℂ)⁻¹ *
              ∑ g : S n, (tl.map (fun p => (p.2 : ℂ) * p.1.character g)).sum *
                ((hd.2 : ℂ) * hd.1.character g⁻¹)) +
            ((Nat.card (S n) : ℂ)⁻¹ *
              ∑ g : S n,
                (tl.map (fun p => (p.2 : ℂ) * p.1.character g)).sum *
                (tl.map (fun p => (p.2 : ℂ) * p.1.character g⁻¹)).sum) := by
          simp_rw [add_mul, mul_add, Finset.sum_add_distrib, mul_add]
          ring
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        rw [hexpand, hdiag, hcross1, hcross2, ih htlS hMpw.2]
        ring
    exact (hsum_ip D hDS hDpw).symm
  have hnorm_int : (D.map (fun p => p.2 ^ 2)).sum = 1 := by exact_mod_cast hnorm
  obtain ⟨p, hp_mem, hp_pm, hp_rest⟩ := list_sum_sq_eq_one D hnorm_int
  refine ⟨p.1, hDS p hp_mem, p.2, hp_pm, fun g => ?_⟩
  rw [hDsum g]
  have hnodup : D.Nodup :=
    List.Pairwise.imp (fun {a b} (h : ¬ Nonempty (a.1 ≅ b.1)) (hEq : a = b) =>
      h (hEq ▸ ⟨Iso.refl a.1⟩)) hDpw
  have hsingle : ∀ (M : List (FDRep ℂ (S n) × ℤ)),
      M.Nodup → p ∈ M → (∀ q ∈ M, q ≠ p → q.2 = 0) →
      (M.map (fun q => (q.2 : ℂ) * q.1.character g)).sum = (p.2 : ℂ) * p.1.character g := by
    intro M hMnd hpM hrest
    induction M with
    | nil => simp at hpM
    | cons x xs ihx =>
      rw [List.nodup_cons] at hMnd
      rcases List.mem_cons.mp hpM with rfl | hpxs
      · have hxs0 : (xs.map (fun q => (q.2 : ℂ) * q.1.character g)).sum = 0 := by
          apply List.sum_eq_zero
          intro z hz
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
          have hqp : q ≠ p := fun h => hMnd.1 (h ▸ hq)
          rw [hrest q (List.mem_cons_of_mem p hq) hqp]
          simp
        simp [hxs0]
      · have hxp : x ≠ p := fun h => hMnd.1 (h ▸ hpxs)
        have hx0 : x.2 = 0 := hrest x List.mem_cons_self hxp
        simp only [List.map_cons, List.sum_cons, hx0, Int.cast_zero, zero_mul, zero_add]
        exact ihx hMnd.2 hpxs (fun q hq => hrest q (List.mem_cons_of_mem x hq))
  exact hsingle D hnodup hp_mem hp_rest

/-- Every simple `V : FDRep ℂ (S n)` has `V.character = ± frobChar n lam` for some `lam : PartN n`. -/
lemma exists_partN_of_simple {n : ℕ} (V : FDRep ℂ (S n)) [Simple V] :
    ∃ (lam : PartN n) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      ∀ g : S n, V.character g = (ε : ℂ) * (frobChar n lam g : ℂ) := by
  have hcard_ne : (Nat.card (S n) : ℂ) ≠ 0 := by
    have : 0 < Nat.card (S n) := Nat.card_pos
    exact Nat.cast_ne_zero.mpr this.ne'
  let _ : Invertible (Nat.card (S n) : ℂ) := invertibleOfNonzero hcard_ne
  -- Weighted bilinear form on class functions `Nat.Partition n → ℂ`
  let B : (Nat.Partition n → ℂ) → (Nat.Partition n → ℂ) → ℂ := fun u w =>
    ∑ ρ : Nat.Partition n, ((centralizerOrder ρ.parts : ℂ))⁻¹ * u ρ * w ρ
  have hB_eq_ip : ∀ u w : Nat.Partition n → ℂ,
      (Nat.card (S n) : ℂ)⁻¹ * ∑ g : S n, u (permPart g) * w (permPart g⁻¹) = B u w := by
    intro u w
    have hcard : Nat.card (S n) = n.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [hcard]
    simp_rw [permPart_inv]
    rw [← Finset.sum_fiberwise_of_maps_to (g := permPart) (fun _ _ => Finset.mem_univ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hconst : ∑ g ∈ (Finset.univ : Finset (S n)).filter (fun g => permPart g = ρ),
        u (permPart g) * w (permPart g) =
        (#((Finset.univ : Finset (S n)).filter (fun g => permPart g = ρ)) : ℂ) * (u ρ * w ρ) := by
      have h1 : ∀ g ∈ (Finset.univ : Finset (S n)).filter (fun g => permPart g = ρ),
          u (permPart g) * w (permPart g) = u ρ * w ρ := fun g hg => by
        rw [(Finset.mem_filter.mp hg).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hfib := congr_arg (Nat.cast (R := ℂ)) (card_permPart_fiber_mul ρ)
    rw [Nat.cast_mul] at hfib
    have hc_ne : (centralizerOrder ρ.parts : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (centralizerOrder_pos ρ).ne'
    have hf_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hratio : (n.factorial : ℂ)⁻¹ *
        (#((Finset.univ : Finset (S n)).filter (fun g => permPart g = ρ)) : ℂ) =
        (centralizerOrder ρ.parts : ℂ)⁻¹ := by
      field_simp [hc_ne, hf_ne]
      exact hfib
    rw [← mul_assoc, hratio, mul_assoc]
  -- Vectors `v lam : Nat.Partition n → ℂ` are orthonormal under `B`
  let v : PartN n → (Nat.Partition n → ℂ) := fun lam ρ => (frobCharPart n lam ρ : ℂ)
  have hv_orth : ∀ lam mu : PartN n, B (v lam) (v mu) = if lam = mu then 1 else 0 := by
    intro lam mu
    rw [← hB_eq_ip (v lam) (v mu)]
    exact frobChar_orthonormal_complex lam mu
  have hB_add_left : ∀ u₁ u₂ w, B (u₁ + u₂) w = B u₁ w + B u₂ w := fun u₁ u₂ w => by
    simp only [B, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  have hB_smul_left : ∀ (c : ℂ) u w, B (c • u) w = c * B u w := fun c u w => by
    simp only [B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  have hB_sum_left : ∀ (s : Finset (PartN n)) (f : PartN n → (Nat.Partition n → ℂ)) w,
      B (∑ i ∈ s, f i) w = ∑ i ∈ s, B (f i) w := by
    intro s f w
    induction s using Finset.induction_on with
    | empty => simp [B]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_add_left, ih]
  have hB_symm : ∀ u w, B u w = B w u := fun u w => by
    simp only [B]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc mu
    have h0 : B (∑ lam : PartN n, c lam • v lam) (v mu) = 0 := by
      rw [hc]; simp [B]
    rw [hB_sum_left] at h0
    have heval : ∑ lam : PartN n, B (c lam • v lam) (v mu) = c mu := by
      rw [Finset.sum_eq_single mu]
      · rw [hB_smul_left, hv_orth mu mu, if_pos rfl, mul_one]
      · intro lam _ hne
        rw [hB_smul_left, hv_orth lam mu, if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact heval ▸ h0
  have hcard_eq : Fintype.card (PartN n) = Module.finrank ℂ (Nat.Partition n → ℂ) := by
    rw [card_partN, Module.finrank_pi]
  have : Nonempty (PartN n) := ⟨(partN_equiv_partition n).symm (permPart (1 : S n))⟩
  let b : Module.Basis (PartN n) ℂ (Nat.Partition n → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hv_li hcard_eq
  -- Represent `V.character` as a function `fV : Nat.Partition n → ℂ`
  let fV : Nat.Partition n → ℂ := fun ρ => V.character (exists_perm_with_permPart ρ).choose
  have hfV_eq : ∀ g : S n, fV (permPart g) = V.character g := by
    intro g
    have hconj : IsConj (exists_perm_with_permPart (permPart g)).choose g :=
      permPart_eq_iff_isConj.mp (exists_perm_with_permPart (permPart g)).choose_spec
    obtain ⟨h, hh⟩ := isConj_iff.mp hconj
    change V.character (exists_perm_with_permPart (permPart g)).choose = V.character g
    conv_rhs => rw [← hh, FDRep.char_conj]
  let a : PartN n → ℂ := fun lam => b.repr fV lam
  have hfV_expand : fV = ∑ lam : PartN n, a lam • v lam := by
    have h := (b.sum_repr fV).symm
    simpa [b, a, coe_basisOfLinearIndependentOfCardEqFinrank] using h
  -- For each `lam`, `a lam = B fV (v lam) = ε_lam * ⟨V, V_lam⟩ ∈ {0, 1, -1}`
  have ha_eq : ∀ mu : PartN n, a mu = B fV (v mu) := by
    intro mu
    rw [hfV_expand, hB_sum_left, Finset.sum_eq_single mu]
    · rw [hB_smul_left, hv_orth mu mu, if_pos rfl, mul_one]
    · intro lam _ hne
      rw [hB_smul_left, hv_orth lam mu, if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have ha_int : ∀ mu : PartN n, a mu = 0 ∨ a mu = 1 ∨ a mu = -1 := by
    intro mu
    obtain ⟨W, hWS, ε, hε, hW⟩ := exists_simple_of_partN mu
    rw [ha_eq mu, ← hB_eq_ip fV (v mu)]
    have hsum :
        (Nat.card (S n) : ℂ)⁻¹ * ∑ g : S n, fV (permPart g) * v mu (permPart g⁻¹) =
          (ε : ℂ) * ((Nat.card (S n) : ℂ)⁻¹ * ∑ g : S n, V.character g * W.character g⁻¹) := by
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hfV_eq g]
      change V.character g * (frobChar n mu g⁻¹ : ℂ) = (ε : ℂ) * (V.character g * W.character g⁻¹)
      rw [hW g⁻¹]
      ring
    rw [hsum, FDRep.char_orthonormal V W]
    by_cases hiso : Nonempty (V ≅ W)
    · rw [if_pos hiso]
      rcases hε with rfl | rfl
      · right; left; simp
      · right; right; simp
    · rw [if_neg hiso]
      left; simp
  have hnormV : ∑ lam : PartN n, (a lam) ^ 2 = 1 := by
    have h1 : B fV fV = 1 := by
      rw [← hB_eq_ip fV fV]
      have hsum : ∑ g : S n, fV (permPart g) * fV (permPart g⁻¹) =
          ∑ g : S n, V.character g * V.character g⁻¹ :=
        Finset.sum_congr rfl fun g _ => by rw [hfV_eq g, hfV_eq g⁻¹]
      rw [hsum, FDRep.char_orthonormal V V, if_pos ⟨Iso.refl V⟩]
    have h2 : B fV fV = ∑ lam : PartN n, (a lam) ^ 2 := by
      calc B fV fV
          = B (∑ lam : PartN n, a lam • v lam) fV := by rw [hfV_expand]
        _ = ∑ lam : PartN n, B (a lam • v lam) fV := hB_sum_left _ _ _
        _ = ∑ lam : PartN n, (a lam) ^ 2 := by
            refine Finset.sum_congr rfl fun lam _ => ?_
            rw [hB_smul_left, hB_symm, ← ha_eq lam, sq]
    exact h2.symm.trans h1
  -- Since each `a lam ∈ {0, 1, -1}`, each `(a lam)^2 ∈ {0, 1}` and their sum is `1`,
  -- so there is a unique `lam₀` with `a lam₀ = ±1` and all others `0`.
  have hsq_nat : ∀ lam : PartN n, ∃ k : ℕ, (a lam) ^ 2 = (k : ℂ) ∧ (k = 0 ∨ k = 1) := by
    intro lam
    rcases ha_int lam with h | h | h
    · exact ⟨0, by simp [h], Or.inl rfl⟩
    · exact ⟨1, by simp [h], Or.inr rfl⟩
    · exact ⟨1, by simp [h], Or.inr rfl⟩
  choose k hk_eq hk_01 using hsq_nat
  have hk_sum : ∑ lam : PartN n, k lam = 1 := by
    have hcast : ((∑ lam : PartN n, k lam : ℕ) : ℂ) = 1 := by
      rw [Nat.cast_sum]
      simpa [hk_eq] using hnormV
    exact_mod_cast hcast
  have hex_one : ∃ lam₀ : PartN n, k lam₀ = 1 ∧ ∀ lam : PartN n, lam ≠ lam₀ → k lam = 0 := by
    have hne_all0 : ∃ lam₀ : PartN n, k lam₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ lam : PartN n, k lam = 0 := Finset.sum_eq_zero fun lam _ => hall lam
      omega
    obtain ⟨lam₀, hne0⟩ := hne_all0
    have hk0 : k lam₀ = 1 := by rcases hk_01 lam₀ with h | h; exact absurd h hne0; exact h
    refine ⟨lam₀, hk0, fun lam hne => ?_⟩
    by_contra hlam_ne0
    have hklam : k lam = 1 := by rcases hk_01 lam with h | h; exact absurd h hlam_ne0; exact h
    have hle : k lam₀ + k lam ≤ ∑ x : PartN n, k x := by
      have hpair : ∑ x ∈ ({lam₀, lam} : Finset (PartN n)), k x = k lam₀ + k lam :=
        Finset.sum_pair hne.symm
      rw [← hpair]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  obtain ⟨lam₀, hlam₀_one, hrest0⟩ := hex_one
  have ha_rest : ∀ lam : PartN n, lam ≠ lam₀ → a lam = 0 := by
    intro lam hne
    have hsq0 : (a lam) ^ 2 = 0 := by rw [hk_eq lam, hrest0 lam hne]; simp
    exact sq_eq_zero_iff.mp hsq0
  have ha_lam₀ : a lam₀ = 1 ∨ a lam₀ = -1 := by
    rcases ha_int lam₀ with h | h | h
    · exfalso
      have := hk_eq lam₀
      rw [h, hlam₀_one] at this
      norm_num at this
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨ε, hε_pm, hε_eq⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ a lam₀ = (ε : ℂ) := by
    rcases ha_lam₀ with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  refine ⟨lam₀, ε, hε_pm, fun g => ?_⟩
  rw [← hfV_eq g, hfV_expand, Finset.sum_apply, Finset.sum_eq_single lam₀]
  · simp [hε_eq, v, frobChar]
  · intro lam _ hne
    simp [ha_rest lam hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end
end OMA.Mo441235Proof

open OMA.S_mo_441235 OMA.Mo441235Proof

theorem OMA.solution : type_of% @OMA.S_mo_441235.main := by
  intro δ _hδ n g
  constructor
  · rintro ⟨V, hSV, hlt⟩
    have : Simple V := hSV
    obtain ⟨lam, ε, hε, hchar⟩ := exists_partN_of_simple V
    have hnorm : ‖V.character g‖ = ((frobChar n lam g).natAbs : ℝ) := by
      rw [hchar g, norm_mul]
      have hε_norm : ‖(ε : ℂ)‖ = 1 := by
        rcases hε with rfl | rfl <;> simp
      rw [hε_norm, one_mul, Complex.norm_intCast]
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← centralizerOrder_eq_nat_card g, hnorm] at hlt
    have hthresh_nonneg :
        0 ≤ Real.sqrt (centralizerOrder g.partition.parts) * Real.exp (-δ * Real.sqrt n) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
    have hcoeff_ne : (frobeniusPolynomial n g.partition.parts).coeff (frobExp n lam) ≠ 0 := by
      intro h0
      have h0' : ((frobChar n lam g).natAbs : ℝ) = 0 := by
        simp [frobChar, frobCharPart, permPart_parts, h0]
      linarith
    refine ⟨frobExp n lam, MvPolynomial.mem_support_iff.mpr hcoeff_ne, ?_⟩
    simpa [frobChar, frobCharPart, permPart_parts] using hlt
  · rintro ⟨b, hb, hlt⟩
    have hsum : g.partition.parts.sum = n := by simpa using g.partition.parts_sum
    obtain ⟨lam, habs⟩ := exists_partN_of_mem_support hsum hb
    obtain ⟨V, hSV, ε, hε, hchar⟩ := exists_simple_of_partN lam
    refine ⟨V, hSV, ?_⟩
    rw [← centralizerOrder_eq_nat_card g]
    have hnorm : ‖V.character g‖ = (((frobeniusPolynomial n g.partition.parts).coeff b).natAbs : ℝ) := by
      have h1 : ‖(frobChar n lam g : ℂ)‖ = ‖V.character g‖ := by
        rw [hchar g, norm_mul]
        have hε_norm : ‖(ε : ℂ)‖ = 1 := by
          rcases hε with rfl | rfl <;> simp
        rw [hε_norm, one_mul]
      rw [← h1, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      simp only [frobChar, frobCharPart, permPart_parts, habs]
    rw [hnorm]
    exact hlt

