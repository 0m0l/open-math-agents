import OMAReductions.R_arxiv_2610_34772_R1

-- Credit: @dynamicwebpaige

/-!
# Elementary positivity for single-column normalized modified Macdonald polynomials

Proof of `OMA.R_arxiv_2610_34772_R1.H1`: for every single-column Young diagram `μ`
(`2 ≤ μ.card` and `μ.rowLen 0 ≤ 1`, i.e. `μ = (1^n)`) and every `k > 0`, there exist
power-sum coefficients `a : n.Partition → Coeff` and non-negative integer polynomials
`b : n.Partition → Polynomial ℕ` satisfying both identities of Conjecture 1.1.

Proof structure:
1. Single-column combinatorics: every cell lies in column `0`, `Attacks` is empty so `inv f = 0`,
   and reversing the column turns `maj f` into the classical word major index `listMaj`.
2. Orbit expansion and stabilizer swap: for any `σ : Equiv.Perm (Fin n)`, expanding
   `psumPart (permPartition σ)` over `σ`-invariant functions `g : Fin n → Fin n` yields a
   unified master identity powering both equations.
3. Equation 2 (Newton-Girard for `e_n`): specializing to `φ σ = sign σ` kills every non-injective
   `g` by a transposition involution and leaves `n! * e_n`.
4. Equation 1 (Cycle index + MacMahon `q`-multinomial theorem):
   - Specializing to `φ σ = ∏_{r ∈ σ.partition.parts} (1 - t^r)⁻¹` factors the stabilizer sum
     across fibers `g⁻¹(i)`.
   - The cycle-index sum over `Equiv.Perm (Fin m)` evaluates to `m! * ∏_{j=1}^m (1 - t^j)⁻¹`
     by a cycle-of-0 decomposition and an elementary telescoping recurrence.
   - Foata's block-rotation bijection matches `listMaj` with `listInv` on each content class,
     and `listInv` satisfies the telescoping `q`-multinomial recurrence.
-/

open scoped BigOperators
open OMA.S_arxiv_2610_34772 OMA.R_arxiv_2610_34772_R1

section BasicAlgebra

private lemma q_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) : q ^ m - 1 ≠ 0 := by
  intro h
  have hmap : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ m - 1) = 0 := by
    rw [map_sub, map_pow, map_one, RatFunc.algebraMap_X]
    exact h
  have hpoly : (Polynomial.X : Polynomial ℚ) ^ m - 1 = 0 :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by simpa using hmap)
  have hev := congrArg (Polynomial.eval (0 : ℚ)) hpoly
  simp [zero_pow hm.ne'] at hev

private lemma one_sub_t_pow_ne_zero {k r : ℕ} (hk : 0 < k) (hr : 0 < r) :
    (1 : Coeff) - (q ^ k) ^ r ≠ 0 := by
  have hkr : 0 < k * r := Nat.mul_pos hk hr
  have hne : q ^ (k * r) - 1 ≠ 0 := q_pow_sub_one_ne_zero hkr
  intro h
  apply hne
  rw [pow_mul]
  have h1 : (q ^ k) ^ r = 1 := sub_eq_zero.mp h |>.symm
  rw [h1, sub_self]

private lemma plethysticFactor_ne_zero {n k : ℕ} (hk : 0 < k) (ν : n.Partition) :
    plethysticFactor k ν ≠ 0 := by
  unfold plethysticFactor
  intro h0
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
  obtain ⟨r, hr, hr0⟩ := h0
  exact q_pow_sub_one_ne_zero (Nat.mul_pos hk (ν.parts_pos hr)) hr0

private lemma prod_map_inv_eq {α : Type*} (s : Multiset α) (f : α → Coeff) :
    (s.map fun r => (f r)⁻¹).prod = (s.map f).prod⁻¹ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp [ih, mul_comm]

private lemma plethysticFactor_eq_neg_one_pow_mul {n k : ℕ} (ν : n.Partition) :
    plethysticFactor k ν =
      (-1 : Coeff) ^ (Multiset.card ν.parts) * (ν.parts.map fun r => 1 - (q ^ k) ^ r).prod := by
  unfold plethysticFactor
  have hfun : (fun r : ℕ => q ^ (k * r) - 1) = fun r => (-1 : Coeff) * (1 - (q ^ k) ^ r) := by
    funext r
    rw [pow_mul]
    ring
  rw [hfun]
  induction ν.parts using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, ih, pow_succ]
    ring

private lemma prod_Icc_t_sub_one (n k : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, ((q ^ k) ^ j - 1)) =
      (-1 : Coeff) ^ n * ∏ j ∈ Finset.Icc 1 n, (1 - (q ^ k) ^ j) := by
  have hterm : ∀ j ∈ Finset.Icc 1 n, ((q ^ k) ^ j - 1) = (-1 : Coeff) * (1 - (q ^ k) ^ j) := by
    intro j _
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  simp

private lemma multiset_card_le_sum_of_pos (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    Multiset.card s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : Multiset.card t ≤ t.sum := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma partition_parts_card_le {n : ℕ} (ν : n.Partition) :
    Multiset.card ν.parts ≤ n := by
  calc Multiset.card ν.parts ≤ ν.parts.sum := multiset_card_le_sum_of_pos ν.parts (fun _ h => ν.parts_pos h)
    _ = n := ν.parts_sum

private lemma neg_one_pow_cancel {n c : ℕ} (hc : c ≤ n) :
    (-1 : Coeff) ^ (n - c) * ((-1 : Coeff) ^ n / (-1 : Coeff) ^ c) = 1 := by
  have hn : (-1 : Coeff) ^ n = (-1 : Coeff) ^ (n - c) * (-1 : Coeff) ^ c := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  have hcne : (-1 : Coeff) ^ c ≠ 0 := pow_ne_zero c (by norm_num)
  rw [hn, mul_div_cancel_right₀ _ hcne, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma coefficientValue_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial ℕ) :
    coefficientValue (∏ j ∈ s, f j) = ∏ j ∈ s, coefficientValue (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [coefficientValue]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    unfold coefficientValue
    exact Polynomial.eval₂_mul _ _

private lemma mul_coefficientValue_prod_geom (n k : ℕ) :
    (q - 1) ^ n *
      coefficientValue (∏ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range (k * j), Polynomial.X ^ m) =
      ∏ j ∈ Finset.Icc 1 n, ((q ^ k) ^ j - 1) := by
  rw [coefficientValue_finset_prod]
  have hqpow : (q - 1) ^ n = ∏ _j ∈ Finset.Icc 1 n, (q - 1) := by
    rw [Finset.prod_const, Nat.card_Icc]
    simp
  rw [hqpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_coefficientValue_geom_sum, pow_mul]

private lemma prod_Icc_one_sub_ne_zero {k m : ℕ} (hk : 0 < k) :
    (∏ j ∈ Finset.Icc 1 m, ((1 : Coeff) - (q ^ k) ^ j)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_Icc] at hj
  exact one_sub_t_pow_ne_zero hk (by omega)

end BasicAlgebra

section SingleColumn

private def listMaj {α : Type*} [LinearOrder α] (l : List α) : ℕ :=
  ∑ i ∈ Finset.range (l.length - 1),
    if h : i + 1 < l.length then
      if l[i + 1] < l[i]'(by omega) then i + 1 else 0
    else 0

private lemma listMaj_nil {α : Type*} [LinearOrder α] : listMaj ([] : List α) = 0 := by
  simp [listMaj]

private lemma listMaj_singleton {α : Type*} [LinearOrder α] (x : α) : listMaj [x] = 0 := by
  simp [listMaj]

private lemma listMaj_append_singleton {α : Type*} [LinearOrder α] (l : List α) (hl : l ≠ [])
    (x : α) :
    listMaj (l ++ [x]) = listMaj l + if x < l.getLast hl then l.length else 0 := by
  unfold listMaj
  have hlen : (l ++ [x]).length - 1 = l.length := by simp
  have hpos : 0 < l.length := List.length_pos_of_ne_nil hl
  have hsplit : Finset.range ((l ++ [x]).length - 1) = Finset.range ((l.length - 1) + 1) := by
    rw [hlen, Nat.sub_add_cancel hpos]
  rw [hsplit, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hi1 : i + 1 < l.length := by omega
    have hi1' : i + 1 < (l ++ [x]).length := by simp; omega
    have hi0 : i < l.length := by omega
    rw [dif_pos hi1', dif_pos hi1]
    rw [List.getElem_append_left hi1, List.getElem_append_left hi0]
  · have hlast_lt : (l.length - 1) + 1 < (l ++ [x]).length := by simp; omega
    rw [dif_pos hlast_lt]
    have hx_get : (l ++ [x])[(l.length - 1) + 1]'hlast_lt = x := by
      have hidx : (l.length - 1) + 1 = l.length := by omega
      simp [hidx]
    have hprev_get : (l ++ [x])[l.length - 1]'(by omega) = l.getLast hl := by
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
    rw [hx_get, hprev_get]
    have hidx : (l.length - 1) + 1 = l.length := by omega
    simp [hidx]

private lemma cell_snd_eq_zero {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) {c : ℕ × ℕ}
    (hc : c ∈ μ.cells) : c.2 = 0 := by
  have h1 : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have h2 : μ.rowLen c.1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 c.1 (Nat.zero_le c.1)
  omega

private lemma col_zero_eq_cells {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) :
    μ.col 0 = μ.cells := by
  ext c
  simp only [YoungDiagram.mem_col_iff, YoungDiagram.mem_cells, and_iff_left_iff_imp]
  exact cell_snd_eq_zero hr

private lemma colLen_zero_eq_card {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) :
    μ.colLen 0 = μ.card := by
  rw [YoungDiagram.colLen_eq_card, col_zero_eq_cells hr]

private lemma mem_cells_iff_of_rowLen_le_one {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1)
    (c : ℕ × ℕ) : c ∈ μ.cells ↔ c.1 < μ.card ∧ c.2 = 0 := by
  constructor
  · intro hc
    have h2 : c.2 = 0 := cell_snd_eq_zero hr hc
    have h1 : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
    rw [h2, colLen_zero_eq_card hr] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases c with ⟨r, c2⟩
    simp only at h1 h2
    subst h2
    rw [← colLen_zero_eq_card hr] at h1
    exact YoungDiagram.mem_iff_lt_colLen.mpr h1

private def revCellEquiv {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) : Fin μ.card ≃ Cell μ where
  toFun j := ⟨(μ.card - 1 - j.val, 0),
    (mem_cells_iff_of_rowLen_le_one hr _).mpr ⟨by omega, rfl⟩⟩
  invFun u := ⟨μ.card - 1 - u.val.1, by
    have h := ((mem_cells_iff_of_rowLen_le_one hr u.val).mp u.property).1
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp only
    omega
  right_inv u := by
    apply Subtype.ext
    have h := (mem_cells_iff_of_rowLen_le_one hr u.val).mp u.property
    rcases u with ⟨⟨r, c2⟩, hu⟩
    simp only at h ⊢
    ext
    · simp only; omega
    · exact h.2.symm

private lemma inv_eq_zero_of_rowLen_le_one {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1)
    (f : Filling μ) : inv f = 0 := by
  classical
  unfold inv
  have hfilt : (Finset.univ : Finset (Cell μ × Cell μ)).filter
      (fun p => Attacks p.1 p.2 ∧ f p.2 < f p.1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have h1 : p.1.val.2 = 0 := cell_snd_eq_zero hr p.1.property
    have h2 : p.2.val.2 = 0 := cell_snd_eq_zero hr p.2.property
    rcases hp.1 with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
  simp [hfilt]

private lemma maj_eq_listMaj_of_rowLen_le_one {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1)
    (f : Filling μ) : maj f = listMaj (List.ofFn (f ∘ revCellEquiv hr)) := by
  classical
  unfold maj listMaj
  have hsum_cells :
      (∑ u ∈ descents f, (μ.colLen u.val.2 - u.val.1)) =
        ∑ u : Cell μ, if u ∈ descents f then μ.card - u.val.1 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext u; simp) fun u _ => ?_
    rw [cell_snd_eq_zero hr u.property, colLen_zero_eq_card hr]
  rw [hsum_cells]
  rw [← Equiv.sum_comp (revCellEquiv hr)]
  simp only [List.length_ofFn]
  by_cases hcard : μ.card = 0
  · have : IsEmpty (Fin μ.card) := ⟨fun j => by have := j.isLt; omega⟩
    simp [hcard]
  · have hpos : 0 < μ.card := Nat.pos_of_ne_zero hcard
    have hfin : (∑ j : Fin μ.card,
        if revCellEquiv hr j ∈ descents f then μ.card - (revCellEquiv hr j).val.1 else 0) =
        ∑ i ∈ Finset.range μ.card,
          if hi : i < μ.card then
            if revCellEquiv hr ⟨i, hi⟩ ∈ descents f then
              μ.card - (revCellEquiv hr ⟨i, hi⟩).val.1
            else 0
          else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i =>
        if hi : i < μ.card then
          if revCellEquiv hr ⟨i, hi⟩ ∈ descents f then
            μ.card - (revCellEquiv hr ⟨i, hi⟩).val.1
          else 0
        else 0)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.isLt]
    rw [hfin]
    have hsplit : Finset.range μ.card = Finset.range ((μ.card - 1) + 1) := by
      rw [Nat.sub_add_cancel hpos]
    rw [hsplit, Finset.sum_range_succ]
    have hlast : (if hi : μ.card - 1 < μ.card then
        if revCellEquiv hr ⟨μ.card - 1, hi⟩ ∈ descents f then
          μ.card - (revCellEquiv hr ⟨μ.card - 1, hi⟩).val.1
        else 0
      else 0) = 0 := by
      rw [dif_pos (by omega)]
      have hnot : revCellEquiv hr ⟨μ.card - 1, by omega⟩ ∉ descents f := by
        simp only [descents, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        intro v hv
        have : (revCellEquiv hr ⟨μ.card - 1, by omega⟩).val.1 = 0 := by
          simp [revCellEquiv]
        omega
      simp [hnot]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hi1 : i + 1 < μ.card := by omega
    have hi0 : i < μ.card := by omega
    rw [dif_pos hi0, dif_pos hi1]
    have hdesc_iff :
        revCellEquiv hr ⟨i, hi0⟩ ∈ descents f ↔
          (List.ofFn (f ∘ revCellEquiv hr))[i + 1]'(by simp; exact hi1) <
            (List.ofFn (f ∘ revCellEquiv hr))[i]'(by simp; exact hi0) := by
      simp only [descents, Finset.mem_filter, Finset.mem_univ, true_and, List.getElem_ofFn,
        Function.comp_apply]
      constructor
      · rintro ⟨v, hv1, _, hfv⟩
        have hv_eq : v = revCellEquiv hr ⟨i + 1, hi1⟩ := by
          apply Subtype.ext
          have hv2 : v.val.2 = 0 := cell_snd_eq_zero hr v.property
          have hu1 : (revCellEquiv hr ⟨i, hi0⟩).val.1 = μ.card - 1 - i := rfl
          rcases v with ⟨⟨r, c2⟩, hv⟩
          simp only at hv1 hv2 hu1 ⊢
          ext
          · change r = μ.card - 1 - (i + 1); omega
          · exact hv2
        rw [← hv_eq]
        exact hfv
      · intro hlt
        refine ⟨revCellEquiv hr ⟨i + 1, hi1⟩, ?_, rfl, hlt⟩
        change μ.card - 1 - (i + 1) + 1 = μ.card - 1 - i
        omega
    have hwt : μ.card - (revCellEquiv hr ⟨i, hi0⟩).val.1 = i + 1 := by
      change μ.card - (μ.card - 1 - i) = i + 1
      omega
    rw [hwt]
    by_cases hd : revCellEquiv hr ⟨i, hi0⟩ ∈ descents f
    · rw [if_pos hd, if_pos (hdesc_iff.mp hd)]
    · rw [if_neg hd, if_neg (mt hdesc_iff.mpr hd)]

private lemma modified_eq_sum_words {μ : YoungDiagram} (hr : μ.rowLen 0 ≤ 1) (k : ℕ) :
    modified μ k =
      ∑ w : Fin μ.card → Fin μ.card,
        MvPolynomial.C (σ := Fin μ.card) ((q ^ k) ^ listMaj (List.ofFn w)) *
          ∏ j : Fin μ.card, MvPolynomial.X (w j) := by
  classical
  unfold modified
  let e : Filling μ ≃ (Fin μ.card → Fin μ.card) :=
    Equiv.arrowCongr (revCellEquiv hr).symm (Equiv.refl (Fin μ.card))
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hf_comp : e.symm w ∘ revCellEquiv hr = w := by
    funext j
    simp [e]
  rw [inv_eq_zero_of_rowLen_le_one hr, zero_add, maj_eq_listMaj_of_rowLen_le_one hr, hf_comp,
    pow_mul]
  congr 1
  rw [← Equiv.prod_comp (revCellEquiv hr)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [e]

end SingleColumn

section PermutationPartition

private def permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : n.Partition where
  parts := σ.partition.parts
  parts_pos := σ.partition.parts_pos
  parts_sum := σ.partition.parts_sum.trans (Fintype.card_fin n)

private lemma permPartition_parts {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPartition σ).parts = σ.partition.parts := rfl

private lemma partition_parts_permCongr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    (Equiv.permCongr e σ).partition.parts = σ.partition.parts := by
  let f : α ≃ {b : β // True} := e.trans (Equiv.subtypeUnivEquiv (fun _ => trivial)).symm
  have hext : σ.extendDomain f = Equiv.permCongr e σ := by
    ext b
    simp [Equiv.Perm.extendDomain_apply_subtype, f]
  have hct : (Equiv.permCongr e σ).cycleType = σ.cycleType := by
    rw [← hext, Equiv.Perm.cycleType_extendDomain]
  have hsup : (Equiv.permCongr e σ).support.card = σ.support.card := by
    rw [← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, hct]
  rw [Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, hct, hsup, Fintype.card_congr e]

private lemma partition_parts_of_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (σ : Equiv.Perm α) : σ.partition.parts = 0 := by
  have h1 : σ = 1 := Subsingleton.elim σ 1
  rw [h1, Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one,
    Finset.card_empty, Fintype.card_eq_zero]
  simp

private lemma partition_parts_eq_add_of_invariant {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (S : Finset α) (hS : ∀ x, σ x ∈ S ↔ x ∈ S) :
    σ.partition.parts =
      (σ.subtypePerm (p := fun x => x ∈ S) hS).partition.parts +
        (σ.subtypePerm (p := fun x => x ∉ S) (fun x => not_congr (hS x))).partition.parts := by
  let σ₁ := σ.subtypePerm (p := fun x => x ∈ S) hS
  let σ₂ := σ.subtypePerm (p := fun x => x ∉ S) (fun x => not_congr (hS x))
  have hd : Equiv.Perm.Disjoint (Equiv.Perm.ofSubtype σ₁) (Equiv.Perm.ofSubtype σ₂) := by
    intro x
    by_cases hx : x ∈ S
    · exact Or.inr (Equiv.Perm.ofSubtype_apply_of_not_mem σ₂ (not_not.mpr hx))
    · exact Or.inl (Equiv.Perm.ofSubtype_apply_of_not_mem σ₁ hx)
  have hprod : Equiv.Perm.ofSubtype σ₁ * Equiv.Perm.ofSubtype σ₂ = σ := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hx : x ∈ S
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ₂ (not_not.mpr hx),
        Equiv.Perm.ofSubtype_apply_of_mem σ₁ hx]
      rfl
    · have hσx : σ x ∉ S := (not_congr (hS x)).mpr hx
      rw [Equiv.Perm.ofSubtype_apply_of_mem σ₂ hx]
      exact Equiv.Perm.ofSubtype_apply_of_not_mem σ₁ hσx
  have hct : σ.cycleType = σ₁.cycleType + σ₂.cycleType := by
    rw [← hprod, hd.cycleType_mul, Equiv.Perm.cycleType_ofSubtype, Equiv.Perm.cycleType_ofSubtype]
  have hsup : σ.support.card = σ₁.support.card + σ₂.support.card := by
    rw [← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, hct,
      Multiset.sum_add]
  have hcard : Fintype.card α = Fintype.card {x // x ∈ S} + Fintype.card {x // x ∉ S} := by
    rw [Fintype.card_subtype_compl]
    exact (Nat.add_sub_of_le (Fintype.card_subtype_le _)).symm
  have hle1 : σ₁.support.card ≤ Fintype.card {x // x ∈ S} := Finset.card_le_univ _
  have hle2 : σ₂.support.card ≤ Fintype.card {x // x ∉ S} := Finset.card_le_univ _
  have hsub : Fintype.card α - σ.support.card =
      (Fintype.card {x // x ∈ S} - σ₁.support.card) +
        (Fintype.card {x // x ∉ S} - σ₂.support.card) := by
    omega
  rw [Equiv.Perm.parts_partition, Equiv.Perm.parts_partition, Equiv.Perm.parts_partition,
    hct, hsub, Multiset.replicate_add]
  abel

private lemma minimalPeriod_pos_of_perm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) : 0 < Function.minimalPeriod σ x₀ := by
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr hfin
  have hper : Function.IsPeriodicPt σ (orderOf σ) x₀ := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  exact hper.minimalPeriod_pos hpos

private noncomputable def orbitList {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (x₀ : α) : List α :=
  List.ofFn (fun i : Fin (Function.minimalPeriod σ x₀) => σ^[i.val] x₀)

private lemma orbitList_nodup {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) : (orbitList σ x₀).Nodup := by
  unfold orbitList
  rw [List.nodup_ofFn]
  intro i j hij
  apply Fin.ext
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hij

private lemma orbitList_length {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) : (orbitList σ x₀).length = Function.minimalPeriod σ x₀ := by
  simp [orbitList]

private lemma mem_orbitList_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ x : α) :
    x ∈ orbitList σ x₀ ↔ ∃ j < Function.minimalPeriod σ x₀, σ^[j] x₀ = x := by
  simp only [orbitList, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨j, hj, hxj⟩
    exact ⟨⟨j, hj⟩, hxj⟩

private lemma minimalPeriod_le_card_of_perm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) : Function.minimalPeriod σ x₀ ≤ Fintype.card α := by
  have hinj : Function.Injective (fun i : Fin (Function.minimalPeriod σ x₀) => σ^[i.val] x₀) := by
    intro i j hij
    apply Fin.ext
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hij
  simpa using Fintype.card_le_of_injective _ hinj

private lemma orbitFinset_invariant {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) (x : α) :
    σ x ∈ (orbitList σ x₀).toFinset ↔ x ∈ (orbitList σ x₀).toFinset := by
  set r := Function.minimalPeriod σ x₀
  have hr : 0 < r := minimalPeriod_pos_of_perm σ x₀
  have hper : σ^[r] x₀ = x₀ := Function.isPeriodicPt_minimalPeriod σ x₀
  simp only [List.mem_toFinset, mem_orbitList_iff]
  constructor
  · rintro ⟨j, hj, hxj⟩
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨r - 1, by omega, ?_⟩
      apply σ.injective
      rw [← Function.iterate_succ_apply' σ (r - 1) x₀, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hr, hper]
      exact hxj
    · refine ⟨j - 1, by omega, ?_⟩
      apply σ.injective
      have hj1 : 1 ≤ j := by omega
      rw [← Function.iterate_succ_apply' σ (j - 1) x₀, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hj1]
      exact hxj
  · rintro ⟨j, hj, rfl⟩
    by_cases hlast : j + 1 < r
    · exact ⟨j + 1, hlast, Function.iterate_succ_apply' σ j x₀⟩
    · have hjeq : j + 1 = r := by omega
      refine ⟨0, hr, ?_⟩
      rw [Function.iterate_zero_apply, ← Function.iterate_succ_apply' σ j x₀,
        Nat.succ_eq_add_one, hjeq, hper]

private lemma orbit_subtypePerm_partition_parts {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) :
    (σ.subtypePerm (orbitFinset_invariant σ x₀)).partition.parts =
      {Function.minimalPeriod σ x₀} := by
  set r := Function.minimalPeriod σ x₀
  have hr : 0 < r := minimalPeriod_pos_of_perm σ x₀
  set O := (orbitList σ x₀).toFinset
  set τ := σ.subtypePerm (orbitFinset_invariant σ x₀)
  have hcardO : Fintype.card {x // x ∈ O} = r := by
    rw [Fintype.card_coe, List.toFinset_card_of_nodup (orbitList_nodup σ x₀), orbitList_length]
  by_cases hr1 : r = 1
  · have hsub : Subsingleton {x // x ∈ O} :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hτ1 : τ = 1 := Subsingleton.elim τ 1
    rw [hτ1, Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one,
      Finset.card_empty, Nat.sub_zero, hcardO, hr1, zero_add, Multiset.replicate_one]
  · have hr2 : 2 ≤ r := by omega
    let l : List {x // x ∈ O} :=
      List.ofFn (fun i : Fin r =>
        ⟨σ^[i.val] x₀, List.mem_toFinset.mpr ((mem_orbitList_iff σ x₀ _).mpr ⟨i.val, i.isLt, rfl⟩)⟩)
    have hlnodup : l.Nodup := by
      rw [List.nodup_ofFn]
      intro i j hij
      apply Fin.ext
      have hval := congrArg Subtype.val hij
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp hval
    have hllen : l.length = r := by simp [l]
    have hτ_eq : τ = l.formPerm := by
      ext u
      have hu : u.val ∈ O := u.property
      rw [List.mem_toFinset, mem_orbitList_iff] at hu
      obtain ⟨j, hj, hju⟩ := hu
      have hu_get : u = l[j]'(by rw [hllen]; exact hj) := by
        apply Subtype.ext
        simp [l, hju]
      rw [hu_get, List.formPerm_apply_getElem l hlnodup j (by rw [hllen]; exact hj)]
      simp only [τ, Equiv.Perm.subtypePerm_apply, l, List.getElem_ofFn, hllen]
      rw [← Function.iterate_succ_apply' σ j x₀, Nat.succ_eq_add_one]
      by_cases hlt : j + 1 < r
      · rw [Nat.mod_eq_of_lt hlt]
      · have hjeq : j + 1 = r := by omega
        rw [hjeq, Nat.mod_self, Function.iterate_zero_apply]
        exact Function.isPeriodicPt_minimalPeriod σ x₀
    have hcyc : τ.IsCycle := by
      rw [hτ_eq]
      exact List.isCycle_formPerm hlnodup (by omega)
    have hsup : τ.support = l.toFinset := by
      rw [hτ_eq]
      apply List.support_formPerm_of_nodup l hlnodup
      intro y hy
      have hlen1 := congrArg List.length hy
      simp [hllen] at hlen1
      omega
    have hsup_card : τ.support.card = r := by
      rw [hsup, List.toFinset_card_of_nodup hlnodup, hllen]
    rw [Equiv.Perm.parts_partition, hcyc.cycleType, hsup_card, hcardO, Nat.sub_self,
      Multiset.replicate_zero, add_zero]

private lemma orbit_invariant_const {α β : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x₀ : α) (g : α → β) (hg : ∀ x, g (σ x) = g x)
    {x : α} (hx : x ∈ (orbitList σ x₀).toFinset) : g x = g x₀ := by
  rw [List.mem_toFinset, mem_orbitList_iff] at hx
  obtain ⟨j, -, rfl⟩ := hx
  induction j with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', hg, ih]

private lemma prod_psum_partition_eq_sum_invariant {n : ℕ} :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α],
      Fintype.card α = m → ∀ (σ : Equiv.Perm α),
        (σ.partition.parts.map (MvPolynomial.psum (Fin n) Coeff)).prod =
          ∑ g ∈ Finset.univ.filter (fun g : α → Fin n => ∀ x, g (σ x) = g x),
            ∏ x : α, MvPolynomial.X (g x) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α _ _ hcard σ
    by_cases hm0 : m = 0
    · have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp (hcard.trans hm0)
      have hpart0 : σ.partition.parts = 0 := by
        rw [Equiv.Perm.parts_partition]
        have hσ1 : σ = 1 := Subsingleton.elim σ 1
        rw [hσ1, Equiv.Perm.cycleType_one, Equiv.Perm.support_one, Finset.card_empty,
          hcard, hm0]
        simp
      rw [hpart0, Multiset.map_zero, Multiset.prod_zero]
      let g₀ : α → Fin n := fun x => (hempty.false x).elim
      have hfilt : Finset.univ.filter (fun g : α → Fin n => ∀ x, g (σ x) = g x) = {g₀} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _
          funext x
          exact (hempty.false x).elim
        · intro _ x
          exact (hempty.false x).elim
      rw [hfilt, Finset.sum_singleton]
      simp
    · have hpos : 0 < Fintype.card α := by omega
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
      set O := (orbitList σ x₀).toFinset
      set r := Function.minimalPeriod σ x₀
      have hr : 0 < r := minimalPeriod_pos_of_perm σ x₀
      have hcardO : O.card = r := by
        rw [List.toFinset_card_of_nodup (orbitList_nodup σ x₀), orbitList_length]
      have hcardO_sub : Fintype.card {x // x ∈ O} = r := by
        rw [Fintype.card_coe, hcardO]
      have hcardC : Fintype.card {x // x ∉ O} = m - r := by
        rw [Fintype.card_subtype_compl, hcardO_sub, hcard]
      have hlt : m - r < m := by omega
      have hO_inv := orbitFinset_invariant σ x₀
      have hsplit := partition_parts_eq_add_of_invariant σ O hO_inv
      rw [hsplit, orbit_subtypePerm_partition_parts σ x₀, Multiset.map_add, Multiset.prod_add,
        Multiset.map_singleton, Multiset.prod_singleton]
      set σC := σ.subtypePerm (p := fun x => x ∉ O) (fun x => not_congr (hO_inv x))
      rw [ih (m - r) hlt hcardC σC]
      rw [MvPolynomial.psum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_nbij'
        (fun p => fun x => if hx : x ∈ O then p.1 else p.2 ⟨x, hx⟩)
        (fun g => (g x₀, fun x => g x.val))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
        intro x
        by_cases hx : x ∈ O
        · have hσx : σ x ∈ O := (hO_inv x).mpr hx
          simp [hx, hσx]
        · have hσx : σ x ∉ O := (not_congr (hO_inv x)).mpr hx
          simp only [hx, hσx, dite_false]
          exact hp ⟨x, hx⟩
      · intro g hg
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hg ⊢
        intro x
        exact hg x.val
      · intro p _
        apply Prod.ext
        · have hx0 : x₀ ∈ O :=
            List.mem_toFinset.mpr ((mem_orbitList_iff σ x₀ x₀).mpr ⟨0, hr, rfl⟩)
          simp [hx0]
        · funext x
          simp [x.property]
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        funext x
        by_cases hx : x ∈ O
        · simp only [hx, dite_true]
          exact (orbit_invariant_const σ x₀ g hg hx).symm
        · simp [hx]
      · intro p _
        have hprod_split :
            (∏ x : α, (MvPolynomial.X (if hx : x ∈ O then p.1 else p.2 ⟨x, hx⟩) :
                MvPolynomial (Fin n) Coeff)) =
              (∏ x ∈ O, MvPolynomial.X p.1) *
                (∏ x : {x // x ∉ O}, MvPolynomial.X (p.2 x)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ O)]
          congr 1
          · rw [show Finset.univ.filter (· ∈ O) = O by ext x; simp]
            refine Finset.prod_congr rfl fun x hx => ?_
            simp [hx]
          · rw [Finset.prod_subtype (p := fun x => x ∉ O) (Finset.univ.filter (· ∉ O))
              (by intro x; simp)]
            refine Finset.prod_congr rfl fun x _ => ?_
            simp [x.property]
        rw [hprod_split, Finset.prod_const, hcardO]

private lemma master_perm_swap {n : ℕ} (φ : Equiv.Perm (Fin n) → Coeff) :
    (∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.C (σ := Fin n) (φ σ) *
          MvPolynomial.psumPart (Fin n) Coeff (permPartition σ)) =
      ∑ g : Fin n → Fin n,
        MvPolynomial.C (σ := Fin n)
            (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x), φ σ) *
          ∏ x : Fin n, MvPolynomial.X (g x) := by
  have h1 : ∀ σ : Equiv.Perm (Fin n),
      MvPolynomial.psumPart (Fin n) Coeff (permPartition σ) =
        ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin n => ∀ x, g (σ x) = g x),
          ∏ x : Fin n, MvPolynomial.X (g x) := fun σ => by
    unfold MvPolynomial.psumPart
    rw [permPartition_parts]
    convert prod_psum_partition_eq_sum_invariant (n := n) n (Fintype.card_fin n) σ
  simp_rw [h1, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

end PermutationPartition

section EquationTwo

private lemma sign_eq_neg_one_pow_partition {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : Coeff) =
      (-1 : Coeff) ^ (n - Multiset.card (permPartition σ).parts) := by
  have hsign : Equiv.Perm.sign σ =
      (-1 : ℤˣ) ^ (σ.cycleType.sum + Multiset.card σ.cycleType) :=
    Equiv.Perm.sign_of_cycleType σ
  have hcast : ((Equiv.Perm.sign σ : ℤ) : Coeff) =
      (-1 : Coeff) ^ (σ.cycleType.sum + Multiset.card σ.cycleType) := by
    rw [hsign]
    simp
  rw [hcast]
  have hle1 : Multiset.card σ.cycleType ≤ σ.cycleType.sum :=
    multiset_card_le_sum_of_pos σ.cycleType fun x hx =>
      Nat.lt_of_lt_of_le (by decide) (Equiv.Perm.two_le_of_mem_cycleType hx)
  have hle2 : σ.cycleType.sum ≤ n := by
    simpa [Fintype.card_fin] using σ.sum_cycleType_le
  have hcard_part : Multiset.card (permPartition σ).parts =
      Multiset.card σ.cycleType + (n - σ.cycleType.sum) := by
    rw [permPartition_parts, Equiv.Perm.parts_partition, Multiset.card_add,
      Multiset.card_replicate, Equiv.Perm.sum_cycleType, Fintype.card_fin]
  have hexp : σ.cycleType.sum + Multiset.card σ.cycleType =
      (n - Multiset.card (permPartition σ).parts) + 2 * Multiset.card σ.cycleType := by
    omega
  rw [hexp, pow_add, pow_mul]
  norm_num

private lemma sum_sign_stab {n : ℕ} (g : Fin n → Fin n) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x),
        ((Equiv.Perm.sign σ : ℤ) : Coeff)) =
      if Function.Injective g then 1 else 0 := by
  set S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x)
  by_cases hg : Function.Injective g
  · rw [if_pos hg]
    have hS : S = {1} := by
      ext σ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        exact Equiv.Perm.ext fun x => hg (h x)
      · rintro rfl x
        rfl
    rw [hS, Finset.sum_singleton]
    simp
  · rw [if_neg hg]
    have hnot : ∃ a b : Fin n, a ≠ b ∧ g a = g b := by
      unfold Function.Injective at hg
      push Not at hg
      obtain ⟨a, b, hab, hne⟩ := hg
      exact ⟨a, b, hne, hab⟩
    obtain ⟨a, b, hab, hgab⟩ := hnot
    let τ : Equiv.Perm (Fin n) := Equiv.swap a b
    have hτg : ∀ x, g (τ x) = g x := fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [τ, hgab]
      · by_cases hxb : x = b
        · subst hxb; simp [τ, hgab]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    have hsum_neg :
        (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff)) =
          - ∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun σ => τ * σ) (fun σ => τ * σ) ?_ ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        intro x
        rw [Equiv.Perm.mul_apply, hτg, hσ]
      · intro σ hσ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        intro x
        rw [Equiv.Perm.mul_apply, hτg, hσ]
      · intro σ _
        simp [τ, ← mul_assoc]
      · intro σ _
        simp [τ, ← mul_assoc]
      · intro σ _
        rw [map_mul, Equiv.Perm.sign_swap hab]
        simp
    have htwo : (2 : Coeff) * (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff)) = 0 := by
      have : (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff)) +
          (∑ σ ∈ S, ((Equiv.Perm.sign σ : ℤ) : Coeff)) = 0 := by
        conv_lhs => rhs; rw [hsum_neg]
        ring
      rw [two_mul]
      exact this
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

private lemma esymm_eq_prod_univ (n : ℕ) :
    MvPolynomial.esymm (Fin n) Coeff n = ∏ i : Fin n, MvPolynomial.X i := by
  unfold MvPolynomial.esymm
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa [hcard] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hpow, Finset.sum_singleton]

private lemma sum_sign_psumPart_eq_factorial_mul_esymm (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n),
        MvPolynomial.C (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : Coeff) *
          MvPolynomial.psumPart (Fin n) Coeff (permPartition σ)) =
      MvPolynomial.C (σ := Fin n) (n.factorial : Coeff) *
        MvPolynomial.esymm (Fin n) Coeff n := by
  rw [master_perm_swap]
  simp_rw [sum_sign_stab]
  rw [esymm_eq_prod_univ]
  have hfilt :
      (∑ g : Fin n → Fin n,
          MvPolynomial.C (σ := Fin n) (if Function.Injective g then (1 : Coeff) else 0) *
            ∏ x : Fin n, MvPolynomial.X (g x)) =
        ∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin n => Function.Injective g),
          ∏ i : Fin n, MvPolynomial.X i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : Function.Injective g
    · rw [if_pos hg, if_pos hg, map_one, one_mul]
      have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp hg
      exact Equiv.prod_comp (Equiv.ofBijective g hbij) (fun i => MvPolynomial.X i)
    · simp [hg]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← map_natCast (MvPolynomial.C (σ := Fin n))]
  congr 2
  have hcard_inj :
      (Finset.univ.filter (fun g : Fin n → Fin n => Function.Injective g)).card = n.factorial := by
    have heq : Fintype.card {g : Fin n → Fin n // Function.Injective g} =
        Fintype.card (Equiv.Perm (Fin n)) := by
      refine Fintype.card_congr
        { toFun := fun g => Equiv.ofBijective g.val (Finite.injective_iff_bijective.mp g.property)
          invFun := fun σ => ⟨σ, σ.injective⟩
          left_inv := fun g => by ext x; rfl
          right_inv := fun σ => by ext x; rfl }
    rw [← Fintype.card_subtype, heq, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hcard_inj

end EquationTwo

section StabilizerAndCycleIndex

private def content {m n : ℕ} (g : Fin m → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun x : Fin m => g x = i)).card

private def wordsOfContent (m n : ℕ) (α : Fin n → ℕ) : Finset (Fin m → Fin n) :=
  Finset.univ.filter (fun g => content g = α)

private lemma sum_content {m n : ℕ} (g : Fin m → Fin n) :
    ∑ i : Fin n, content g i = m := by
  unfold content
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n))) (f := g) (fun _ _ => Finset.mem_univ _)
  simpa [Fintype.card_fin] using h.symm

private lemma prod_X_eq_prod_pow_content {m n : ℕ} (g : Fin m → Fin n) :
    (∏ x : Fin m, (MvPolynomial.X (g x) : MvPolynomial (Fin n) Coeff)) =
      ∏ i : Fin n, MvPolynomial.X i ^ content g i := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  calc (∏ x ∈ Finset.univ.filter (fun x : Fin m => g x = i),
          (MvPolynomial.X (g x) : MvPolynomial (Fin n) Coeff))
      = ∏ _x ∈ Finset.univ.filter (fun x : Fin m => g x = i), MvPolynomial.X i := by
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
    _ = MvPolynomial.X i ^ content g i := by
        rw [Finset.prod_const, content]

private def stabEquiv {n : ℕ} (g : Fin n → Fin n) :
    {σ : Equiv.Perm (Fin n) // ∀ x, g (σ x) = g x} ≃
      ∀ i : Fin n, Equiv.Perm {x : Fin n // g x = i} where
  toFun σ i := σ.val.subtypePerm (fun x => by simp [σ.property x])
  invFun τ :=
    ⟨{ toFun := fun x => (τ (g x) ⟨x, rfl⟩).val
       invFun := fun x => ((τ (g x))⁻¹ ⟨x, rfl⟩).val
       left_inv := fun x => by
         dsimp only
         have hg : g (τ (g x) ⟨x, rfl⟩).val = g x := (τ (g x) ⟨x, rfl⟩).property
         have hcast : ∀ (i j : Fin n) (h : i = j) (u : {y : Fin n // g y = i}),
             ((τ i)⁻¹ u).val = ((τ j)⁻¹ ⟨u.val, h ▸ u.property⟩).val := by
           intro i j h u
           subst h
           rfl
         rw [hcast (g (τ (g x) ⟨x, rfl⟩).val) (g x) hg ⟨(τ (g x) ⟨x, rfl⟩).val, rfl⟩]
         simp
       right_inv := fun x => by
         dsimp only
         have hg : g ((τ (g x))⁻¹ ⟨x, rfl⟩).val = g x := ((τ (g x))⁻¹ ⟨x, rfl⟩).property
         have hcast : ∀ (i j : Fin n) (h : i = j) (u : {y : Fin n // g y = i}),
             (τ i u).val = (τ j ⟨u.val, h ▸ u.property⟩).val := by
           intro i j h u
           subst h
           rfl
         rw [hcast (g ((τ (g x))⁻¹ ⟨x, rfl⟩).val) (g x) hg ⟨((τ (g x))⁻¹ ⟨x, rfl⟩).val, rfl⟩]
         simp },
     fun x => (τ (g x) ⟨x, rfl⟩).property⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    rfl
  right_inv τ := by
    funext i
    ext ⟨x, hx⟩
    subst hx
    rfl

private lemma stab_partition_parts_eq_sum {n : ℕ} (g : Fin n → Fin n)
    (σ : {σ : Equiv.Perm (Fin n) // ∀ x, g (σ x) = g x}) :
    σ.val.partition.parts = ∑ i : Fin n, (stabEquiv g σ i).partition.parts := by
  have hgen : ∀ (s : Finset (Fin n)),
      (σ.val.subtypePerm (p := fun x : Fin n => g x ∈ s)
        (fun x => by simp [σ.property x])).partition.parts =
      ∑ i ∈ s, (stabEquiv g σ i).partition.parts := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : IsEmpty {x : Fin n // g x ∈ (∅ : Finset (Fin n))} :=
        ⟨fun x => by simpa using x.property⟩
      rw [partition_parts_of_isEmpty, Finset.sum_empty]
    | @insert a s ha ih =>
      have hU : ∀ x, g (σ.val x) ∈ insert a s ↔ g x ∈ insert a s := fun x => by
        simp [σ.property x]
      set τU := σ.val.subtypePerm (p := fun x : Fin n => g x ∈ insert a s) hU
      set Sa : Finset {x : Fin n // g x ∈ insert a s} := Finset.univ.filter (fun x => g x.val = a)
      have hSa : ∀ x, τU x ∈ Sa ↔ x ∈ Sa := fun x => by simp [Sa, τU, σ.property x.val]
      rw [partition_parts_eq_add_of_invariant τU Sa hSa, Finset.sum_insert ha]
      congr 1
      · let e1 : {x : {y : Fin n // g y ∈ insert a s} // x ∈ Sa} ≃ {x : Fin n // g x = a} :=
          { toFun := fun x => ⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩
            invFun := fun x =>
              ⟨⟨x.val, Finset.mem_insert.mpr (Or.inl x.property)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hconj : Equiv.permCongr e1 (τU.subtypePerm (p := fun x => x ∈ Sa) hSa) =
            stabEquiv g σ a := by
          ext x
          rfl
        rw [← hconj, partition_parts_permCongr]
      · have hUs : ∀ x, g (σ.val x) ∈ s ↔ g x ∈ s := fun x => by simp [σ.property x]
        let e2 : {x : {y : Fin n // g y ∈ insert a s} // x ∉ Sa} ≃ {x : Fin n // g x ∈ s} :=
          { toFun := fun x => ⟨x.val.val, by
              have h1 := x.val.property
              have h2 : g x.val.val ≠ a := by simpa [Sa] using x.property
              exact (Finset.mem_insert.mp h1).resolve_left h2⟩
            invFun := fun x => ⟨⟨x.val, Finset.mem_insert_of_mem x.property⟩, by
              simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and]
              intro hga
              exact ha (hga ▸ x.property)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hconj : Equiv.permCongr e2
            (τU.subtypePerm (p := fun x => x ∉ Sa) (fun x => not_congr (hSa x))) =
            σ.val.subtypePerm (p := fun x : Fin n => g x ∈ s) hUs := by
          ext x
          rfl
        rw [← ih, ← hconj, partition_parts_permCongr]
  specialize hgen Finset.univ
  let eAll : {x : Fin n // g x ∈ (Finset.univ : Finset (Fin n))} ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, Finset.mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hconj : Equiv.permCongr eAll
      (σ.val.subtypePerm (p := fun x : Fin n => g x ∈ (Finset.univ : Finset (Fin n)))
        (fun x => by simp)) = σ.val := by
    ext x
    rfl
  rw [← hconj, partition_parts_permCongr]
  exact hgen

private lemma card_wordsOfContent_mul_factorial {n : ℕ} (g₀ : Fin n → Fin n) :
    (wordsOfContent n n (content g₀)).card * (∏ i : Fin n, (content g₀ i).factorial) =
      n.factorial := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      (g₀ ∘ σ) ∈ wordsOfContent n n (content g₀) := by
    intro σ _
    simp only [wordsOfContent, Finset.mem_filter, Finset.mem_univ, true_and]
    funext i
    unfold content
    refine Finset.card_nbij (fun x => σ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply] at hx ⊢
      exact hx
    · intro x _ y _ hxy
      exact σ.injective hxy
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨σ.symm y, by simp [hy], σ.apply_symm_apply y⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => g₀ ∘ σ)
    (s := Finset.univ) (t := wordsOfContent n n (content g₀)) hmaps
  have hcard_each : ∀ g ∈ wordsOfContent n n (content g₀),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g₀ ∘ σ = g)).card =
        ∏ i : Fin n, (content g₀ i).factorial := by
    intro g hg
    simp only [wordsOfContent, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hex : ∃ σ₀ : Equiv.Perm (Fin n), g₀ ∘ σ₀ = g := by
      have heq_card : ∀ i : Fin n,
          Fintype.card {x : Fin n // g x = i} = Fintype.card {x : Fin n // g₀ x = i} := fun i => by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact congrFun hg i
      let e : ∀ i : Fin n, {x : Fin n // g x = i} ≃ {x : Fin n // g₀ x = i} :=
        fun i => Fintype.equivOfCardEq (heq_card i)
      let σ₀ : Equiv.Perm (Fin n) :=
        { toFun := fun x => (e (g x) ⟨x, rfl⟩).val
          invFun := fun y => ((e (g₀ y)).symm ⟨y, rfl⟩).val
          left_inv := fun x => by
            dsimp only
            have h1 : g₀ (e (g x) ⟨x, rfl⟩).val = g x := (e (g x) ⟨x, rfl⟩).property
            have hcast : ∀ (i j : Fin n) (h : i = j) (u : {y : Fin n // g₀ y = i}),
                ((e i).symm u).val = ((e j).symm ⟨u.val, h ▸ u.property⟩).val := by
              intro i j h u
              subst h
              rfl
            rw [hcast (g₀ (e (g x) ⟨x, rfl⟩).val) (g x) h1 ⟨(e (g x) ⟨x, rfl⟩).val, rfl⟩]
            simp
          right_inv := fun y => by
            dsimp only
            have h1 : g ((e (g₀ y)).symm ⟨y, rfl⟩).val = g₀ y := ((e (g₀ y)).symm ⟨y, rfl⟩).property
            have hcast : ∀ (i j : Fin n) (h : i = j) (u : {x : Fin n // g x = i}),
                (e i u).val = (e j ⟨u.val, h ▸ u.property⟩).val := by
              intro i j h u
              subst h
              rfl
            rw [hcast (g ((e (g₀ y)).symm ⟨y, rfl⟩).val) (g₀ y) h1 ⟨((e (g₀ y)).symm ⟨y, rfl⟩).val, rfl⟩]
            simp }
      refine ⟨σ₀, ?_⟩
      funext x
      exact (e (g x) ⟨x, rfl⟩).property
    obtain ⟨σ₀, hσ₀⟩ := hex
    have heq_stab :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g₀ ∘ σ = g)).card =
          Fintype.card {σ : Equiv.Perm (Fin n) // ∀ x, g₀ (σ x) = g₀ x} := by
      rw [Fintype.card_subtype]
      refine Finset.card_nbij (fun σ => σ * σ₀⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        intro x
        have hx1 : g₀ (σ (σ₀⁻¹ x)) = g (σ₀⁻¹ x) := congrFun hσ (σ₀⁻¹ x)
        have hx2 : g (σ₀⁻¹ x) = g₀ x := by
          have := congrFun hσ₀ (σ₀⁻¹ x)
          simpa using this.symm
        exact hx1.trans hx2
      · intro σ₁ _ σ₂ _ h12
        exact mul_right_cancel h12
      · intro τ hτ
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        refine ⟨τ * σ₀, ?_, by simp⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        funext x
        simp only [Function.comp_apply, Equiv.Perm.mul_apply, hτ]
        exact congrFun hσ₀ x
    rw [heq_stab, Fintype.card_congr (stabEquiv g₀), Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    rfl
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul] at hfib
  have hperm_card : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hperm_card] at hfib
  exact hfib.symm

private noncomputable def qPochInv (t : Coeff) (m : ℕ) : Coeff :=
  ∏ j ∈ Finset.Icc 1 m, (1 - t ^ j)⁻¹

private lemma qPochInv_zero (t : Coeff) : qPochInv t 0 = 1 := by
  simp [qPochInv]

private lemma qPochInv_succ (t : Coeff) (m : ℕ) :
    qPochInv t (m + 1) = qPochInv t m * (1 - t ^ (m + 1))⁻¹ := by
  unfold qPochInv
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

private lemma one_sub_pow_mul_qPochInv_succ {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) (m : ℕ) :
    (1 - t ^ (m + 1)) * qPochInv t (m + 1) = qPochInv t m := by
  rw [qPochInv_succ, mul_left_comm, mul_inv_cancel₀ (ht (m + 1) (Nat.succ_pos m)), mul_one]

private lemma t_pow_mul_qPochInv_succ {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) (m : ℕ) :
    t ^ (m + 1) * qPochInv t (m + 1) = qPochInv t (m + 1) - qPochInv t m := by
  have h := one_sub_pow_mul_qPochInv_succ ht m
  linear_combination -h

private lemma qPochInv_recurrence {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) :
    ∀ m : ℕ, (m : Coeff) * qPochInv t m =
      ∑ r ∈ Finset.Icc 1 m, (1 - t ^ r)⁻¹ * qPochInv t (m - r) := by
  intro m
  let h : ℕ → Coeff := fun k =>
    (k : Coeff) * qPochInv t k - ∑ r ∈ Finset.Icc 1 k, (1 - t ^ r)⁻¹ * qPochInv t (k - r)
  suffices hzero : ∀ k : ℕ, h k = 0 from sub_eq_zero.mp (hzero m)
  intro k
  induction k with
  | zero => simp [h]
  | succ n ih =>
    have hstep : (1 - t ^ (n + 1)) * h (n + 1) = h n := by
      have hterm1 : (1 - t ^ (n + 1)) * ((n + 1 : Coeff) * qPochInv t (n + 1)) =
          (n : Coeff) * qPochInv t n + qPochInv t n := by
        calc (1 - t ^ (n + 1)) * ((n + 1 : Coeff) * qPochInv t (n + 1))
            = (n + 1 : Coeff) * ((1 - t ^ (n + 1)) * qPochInv t (n + 1)) := by ring
          _ = (n + 1 : Coeff) * qPochInv t n := by rw [one_sub_pow_mul_qPochInv_succ ht n]
          _ = (n : Coeff) * qPochInv t n + qPochInv t n := by ring
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hsum_split :
          (1 - t ^ (n + 1)) *
              (∑ r ∈ Finset.Icc 1 (n + 1), (1 - t ^ r)⁻¹ * qPochInv t (n + 1 - r)) =
            (∑ r ∈ Finset.Icc 1 n, (1 - t ^ r)⁻¹ * qPochInv t (n - r)) + qPochInv t n := by
        rw [hIcc, Finset.sum_insert (by simp)]
        have htop : (1 - t ^ (n + 1)) * ((1 - t ^ (n + 1))⁻¹ * qPochInv t (n + 1 - (n + 1))) = 1 := by
          rw [Nat.sub_self, qPochInv_zero, mul_one, mul_inv_cancel₀ (ht (n + 1) (Nat.succ_pos n))]
        rw [mul_add, htop]
        have htail :
            (1 - t ^ (n + 1)) * (∑ r ∈ Finset.Icc 1 n, (1 - t ^ r)⁻¹ * qPochInv t (n + 1 - r)) -
              (∑ r ∈ Finset.Icc 1 n, (1 - t ^ r)⁻¹ * qPochInv t (n - r)) =
            qPochInv t n - 1 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hterm : ∀ r ∈ Finset.Icc 1 n,
              (1 - t ^ (n + 1)) * ((1 - t ^ r)⁻¹ * qPochInv t (n + 1 - r)) -
                (1 - t ^ r)⁻¹ * qPochInv t (n - r) =
              qPochInv t (n + 1 - r) - qPochInv t (n - r) := by
            intro r hr
            rw [Finset.mem_Icc] at hr
            have hnr : n + 1 - r = (n - r) + 1 := by omega
            have hpow : t ^ (n + 1) = t ^ r * t ^ (n + 1 - r) := by
              rw [← pow_add]
              congr 1
              omega
            have htf : t ^ (n + 1 - r) * qPochInv t (n + 1 - r) =
                qPochInv t (n + 1 - r) - qPochInv t (n - r) := by
              rw [hnr]
              exact t_pow_mul_qPochInv_succ ht (n - r)
            have hinv : (1 - t ^ r) * (1 - t ^ r)⁻¹ = 1 :=
              mul_inv_cancel₀ (ht r (by omega))
            have hcalc : (1 - t ^ (n + 1)) * ((1 - t ^ r)⁻¹ * qPochInv t (n + 1 - r)) -
                (1 - t ^ r)⁻¹ * qPochInv t (n - r) =
                ((1 - t ^ r) * (1 - t ^ r)⁻¹) * (qPochInv t (n + 1 - r) - qPochInv t (n - r)) := by
              have hsub : t ^ (n + 1) * qPochInv t (n + 1 - r) =
                  t ^ r * (qPochInv t (n + 1 - r) - qPochInv t (n - r)) := by
                rw [hpow, mul_assoc, htf]
              linear_combination -(1 - t ^ r)⁻¹ * hsub
            rw [hcalc, hinv, one_mul]
          rw [Finset.sum_congr rfl hterm]
          have hreidx :
              (∑ r ∈ Finset.Icc 1 n, (qPochInv t (n + 1 - r) - qPochInv t (n - r))) =
                ∑ j ∈ Finset.range n, (qPochInv t (j + 1) - qPochInv t j) := by
            refine Finset.sum_nbij' (fun r => n - r) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
            · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
            · intro r hr; rw [Finset.mem_Icc] at hr; omega
            · intro j hj; rw [Finset.mem_range] at hj; omega
            · intro r hr
              rw [Finset.mem_Icc] at hr
              have : n + 1 - r = n - r + 1 := by omega
              rw [this]
          rw [hreidx, Finset.sum_range_sub (qPochInv t) n, qPochInv_zero]
        linear_combination htail
      dsimp only [h]
      rw [mul_sub, Nat.cast_add, Nat.cast_one, hterm1, hsum_split]
      ring
    rw [ih] at hstep
    exact (mul_eq_zero.mp hstep).resolve_left (ht (n + 1) (Nat.succ_pos n))

private def cycleList {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : List (Fin (m + 1)) :=
  (0 : Fin (m + 1)) :: List.ofFn (fun i : Fin r.val => (v i).val)

private lemma cycleList_nodup {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : (cycleList v).Nodup := by
  unfold cycleList
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_ofFn, not_exists]
    intro i hi
    exact (v i).property hi
  · rw [List.nodup_ofFn]
    intro i j hij
    exact v.injective (Subtype.ext hij)

private lemma cycleList_length {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : (cycleList v).length = r.val + 1 := by
  simp [cycleList]

private def cycleSet {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : Finset (Fin (m + 1)) :=
  (cycleList v).toFinset

private lemma cycleSet_card {m : ℕ} {r : Fin (m + 1)}
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}) : (cycleSet v).card = r.val + 1 := by
  rw [cycleSet, List.toFinset_card_of_nodup (cycleList_nodup v), cycleList_length]

private def fromCycleDecomp {m : ℕ}
    (d : Σ (r : Fin (m + 1)), Σ (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}),
      Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v}) : Equiv.Perm (Fin (m + 1)) :=
  (cycleList d.2.1).formPerm * Equiv.Perm.ofSubtype d.2.2

private lemma fromCycleDecomp_iterate_zero {m : ℕ} (r : Fin (m + 1))
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v}) :
    ∀ j : ℕ, (fromCycleDecomp ⟨r, v, τ⟩)^[j] 0 =
      (cycleList v)[j % (r.val + 1)]'(by rw [cycleList_length]; exact Nat.mod_lt j (Nat.succ_pos _)) := by
  intro j
  induction j with
  | zero => simp [cycleList]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hmem : (cycleList v)[k % (r.val + 1)]'(by rw [cycleList_length]; exact Nat.mod_lt k (Nat.succ_pos _)) ∈
        cycleSet v :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    unfold fromCycleDecomp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr hmem),
      List.formPerm_apply_getElem (cycleList v) (cycleList_nodup v)]
    congr 1
    rw [cycleList_length]
    simp [Nat.add_mod]

private lemma fromCycleDecomp_minimalPeriod {m : ℕ} (r : Fin (m + 1))
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v}) :
    Function.minimalPeriod (fromCycleDecomp ⟨r, v, τ⟩) 0 = r.val + 1 := by
  set σ := fromCycleDecomp ⟨r, v, τ⟩
  have hper : Function.IsPeriodicPt σ (r.val + 1) 0 := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, fromCycleDecomp_iterate_zero]
    simp [cycleList]
  have hle : Function.minimalPeriod σ 0 ≤ r.val + 1 :=
    hper.minimalPeriod_le (Nat.succ_pos r.val)
  have hpos : 0 < Function.minimalPeriod σ 0 := minimalPeriod_pos_of_perm σ 0
  by_contra hne
  have hlt : Function.minimalPeriod σ 0 < r.val + 1 := by omega
  have h0 : σ^[Function.minimalPeriod σ 0] 0 = 0 := Function.isPeriodicPt_minimalPeriod σ 0
  rw [fromCycleDecomp_iterate_zero] at h0
  simp only [Nat.mod_eq_of_lt hlt] at h0
  have hgt : ∃ j : ℕ, Function.minimalPeriod σ 0 = j + 1 ∧ j < r.val :=
    ⟨Function.minimalPeriod σ 0 - 1, by omega, by omega⟩
  obtain ⟨j, hj, hjlt⟩ := hgt
  simp only [hj, cycleList, List.getElem_cons_succ, List.getElem_ofFn] at h0
  exact (v ⟨j, hjlt⟩).property h0

private lemma fromCycleDecomp_injective {m : ℕ} :
    Function.Injective (fromCycleDecomp (m := m)) := by
  rintro ⟨r₁, v₁, τ₁⟩ ⟨r₂, v₂, τ₂⟩ heq
  have hr_val : r₁.val + 1 = r₂.val + 1 := by
    rw [← fromCycleDecomp_minimalPeriod r₁ v₁ τ₁, ← fromCycleDecomp_minimalPeriod r₂ v₂ τ₂, heq]
  have hr : r₁ = r₂ := Fin.ext (by omega)
  subst hr
  have hv : v₁ = v₂ := by
    apply DFunLike.ext
    intro i
    apply Subtype.ext
    have h1 := fromCycleDecomp_iterate_zero r₁ v₁ τ₁ (i.val + 1)
    have h2 := fromCycleDecomp_iterate_zero r₁ v₂ τ₂ (i.val + 1)
    rw [heq] at h1
    have hmod : (i.val + 1) % (r₁.val + 1) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hval := h1.symm.trans h2
    simp only [hmod, cycleList, List.getElem_cons_succ, List.getElem_ofFn] at hval
    simpa using hval
  subst hv
  have hτ : τ₁ = τ₂ := by
    ext x
    have hx : x.val ∉ cycleSet v₁ := x.property
    have h1 : fromCycleDecomp ⟨r₁, v₁, τ₁⟩ x.val = (τ₁ x).val := by
      unfold fromCycleDecomp
      rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ₁ hx]
      exact List.formPerm_apply_of_notMem (by
        intro hmem
        exact (τ₁ x).property (List.mem_toFinset.mpr hmem))
    have h2 : fromCycleDecomp ⟨r₁, v₁, τ₂⟩ x.val = (τ₂ x).val := by
      unfold fromCycleDecomp
      rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ₂ hx]
      exact List.formPerm_apply_of_notMem (by
        intro hmem
        exact (τ₂ x).property (List.mem_toFinset.mpr hmem))
    rw [← h1, ← h2, heq]
  subst hτ
  rfl

private noncomputable def toCycleDecomp {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Σ (r : Fin (m + 1)), Σ (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}),
      Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v} :=
  let p := Function.minimalPeriod σ 0
  have hp_pos : 0 < p := minimalPeriod_pos_of_perm σ 0
  have hp_le : p ≤ m + 1 := by
    simpa [Fintype.card_fin] using minimalPeriod_le_card_of_perm σ 0
  let r : Fin (m + 1) := ⟨p - 1, by omega⟩
  let v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0} :=
    ⟨fun i => ⟨σ^[i.val + 1] 0, fun h0 => by
        have h0' : σ^[i.val + 1] 0 = σ^[0] 0 := h0
        have hi : i.val < p - 1 := i.isLt
        have heq := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) hp_pos).mp h0'
        omega⟩,
      fun i j hij => by
        apply Fin.ext
        have hval : σ^[i.val + 1] 0 = σ^[j.val + 1] 0 := congrArg Subtype.val hij
        have hi : i.val < p - 1 := i.isLt
        have hj : j.val < p - 1 := j.isLt
        have heq := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).mp hval
        omega⟩
  have hlist_eq : cycleList v = orbitList σ 0 := by
    apply List.ext_getElem
    · rw [cycleList_length, orbitList_length]
      dsimp [r, p]
      omega
    · intro i hi1 hi2
      cases i with
      | zero => simp [cycleList, orbitList]
      | succ j =>
        simp [cycleList, orbitList, v]
  have hset_eq : cycleSet v = (orbitList σ 0).toFinset := by
    rw [cycleSet, hlist_eq]
  have hinv : ∀ x, σ x ∉ cycleSet v ↔ x ∉ cycleSet v := fun x => by
    rw [hset_eq]
    exact not_congr (orbitFinset_invariant σ 0 x)
  ⟨r, v, σ.subtypePerm (p := fun x => x ∉ cycleSet v) hinv⟩

private lemma fromCycleDecomp_toCycleDecomp {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    fromCycleDecomp (toCycleDecomp σ) = σ := by
  set p := Function.minimalPeriod σ 0
  have hp_pos : 0 < p := minimalPeriod_pos_of_perm σ 0
  have hp_le : p ≤ m + 1 := by
    simpa [Fintype.card_fin] using minimalPeriod_le_card_of_perm σ 0
  have hlist_eq : cycleList (toCycleDecomp σ).2.1 = orbitList σ 0 := by
    apply List.ext_getElem
    · rw [cycleList_length, orbitList_length]
      dsimp [toCycleDecomp]
      omega
    · intro i hi1 hi2
      cases i with
      | zero => simp [cycleList, orbitList, toCycleDecomp]
      | succ j =>
        simp only [cycleList, List.getElem_cons_succ, List.getElem_ofFn, orbitList, toCycleDecomp]
        rfl
  have hset_eq : cycleSet (toCycleDecomp σ).2.1 = (orbitList σ 0).toFinset := by
    rw [cycleSet, hlist_eq]
  ext x
  unfold fromCycleDecomp
  rw [Equiv.Perm.mul_apply]
  by_cases hx : x ∈ cycleSet (toCycleDecomp σ).2.1
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => y ∉ cycleSet (toCycleDecomp σ).2.1)
      (toCycleDecomp σ).2.2 (not_not.mpr hx)]
    rw [hset_eq, List.mem_toFinset, mem_orbitList_iff] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hxget : x = (cycleList (toCycleDecomp σ).2.1)[j]'(by rw [hlist_eq, orbitList_length]; exact hj) := by
      simp [hlist_eq, orbitList, hxj]
    rw [hxget, List.formPerm_apply_getElem _ (cycleList_nodup _)]
    simp only [hlist_eq, orbitList, List.length_ofFn, List.getElem_ofFn]
    rw [← Function.iterate_succ_apply' σ j 0, Nat.succ_eq_add_one]
    by_cases hlt : j + 1 < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have hjeq : j + 1 = p := by omega
      rw [hjeq, Nat.mod_self, Function.iterate_zero_apply]
      exact congrArg Fin.val (Function.isPeriodicPt_minimalPeriod σ 0).symm
  · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => y ∉ cycleSet (toCycleDecomp σ).2.1)
      (toCycleDecomp σ).2.2 hx]
    have hσx : ((toCycleDecomp σ).2.2 ⟨x, hx⟩).val = σ x := rfl
    have hnot : σ x ∉ cycleList (toCycleDecomp σ).2.1 := by
      intro hmem
      have h1 : σ x ∈ cycleSet (toCycleDecomp σ).2.1 := List.mem_toFinset.mpr hmem
      rw [hset_eq, orbitFinset_invariant σ 0 x, ← hset_eq] at h1
      exact hx h1
    rw [hσx, List.formPerm_apply_of_notMem hnot]

private noncomputable def cycleDecompEquiv (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) ≃
      Σ (r : Fin (m + 1)), Σ (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}),
        Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v} where
  toFun := toCycleDecomp
  invFun := fromCycleDecomp
  left_inv := fromCycleDecomp_toCycleDecomp
  right_inv d := fromCycleDecomp_injective (fromCycleDecomp_toCycleDecomp (fromCycleDecomp d))

private lemma fromCycleDecomp_partition_parts {m : ℕ} (r : Fin (m + 1))
    (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0})
    (τ : Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v}) :
    (fromCycleDecomp ⟨r, v, τ⟩).partition.parts = (r.val + 1) ::ₘ τ.partition.parts := by
  set σ := fromCycleDecomp ⟨r, v, τ⟩
  have hper : Function.minimalPeriod σ 0 = r.val + 1 := fromCycleDecomp_minimalPeriod r v τ
  have hlist_eq : orbitList σ 0 = cycleList v := by
    apply List.ext_getElem
    · rw [orbitList_length, cycleList_length, hper]
    · intro i hi1 hi2
      simp only [orbitList, List.getElem_ofFn]
      rw [fromCycleDecomp_iterate_zero]
      have hlt : i < r.val + 1 := by rw [orbitList_length, hper] at hi1; exact hi1
      simp only [Nat.mod_eq_of_lt hlt]
  have hset_eq : (orbitList σ 0).toFinset = cycleSet v := by
    rw [hlist_eq, cycleSet]
  have hO := orbitFinset_invariant σ 0
  rw [partition_parts_eq_add_of_invariant σ (orbitList σ 0).toFinset hO,
    orbit_subtypePerm_partition_parts σ 0, hper, Multiset.singleton_add]
  congr 1
  let e : {x : Fin (m + 1) // x ∉ (orbitList σ 0).toFinset} ≃
      {x : Fin (m + 1) // x ∉ cycleSet v} :=
    Equiv.subtypeEquivRight (fun x => by rw [hset_eq])
  have hconj : Equiv.permCongr e
      (σ.subtypePerm (p := fun x => x ∉ (orbitList σ 0).toFinset) (fun x => not_congr (hO x))) =
      τ := by
    apply Equiv.Perm.ext
    intro x
    apply Subtype.ext
    have hx : x.val ∉ cycleSet v := x.property
    change fromCycleDecomp ⟨r, v, τ⟩ x.val = (τ x).val
    unfold fromCycleDecomp
    rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ hx]
    exact List.formPerm_apply_of_notMem (fun hmem => (τ x).property (List.mem_toFinset.mpr hmem))
  rw [← hconj, partition_parts_permCongr]

private lemma descFactorial_mul_factorial_eq (m j : ℕ) (hj : j ≤ m) :
    m.descFactorial j * (m - j).factorial = m.factorial := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ m := by omega
    rw [Nat.descFactorial_succ, mul_assoc, mul_left_comm (m - k)]
    have hfac : (m - k) * (m - (k + 1)).factorial = (m - k).factorial := by
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      conv_lhs => rw [hsub]
      rw [← Nat.factorial_succ, ← hsub]
    rw [hfac]
    exact ih hk

private lemma sum_perm_cycle_weight_fin {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) :
    ∀ m : ℕ,
      (∑ σ : Equiv.Perm (Fin m), (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) =
        (m.factorial : Coeff) * qPochInv t m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have h1 : ∀ σ : Equiv.Perm (Fin 0), σ = 1 := fun σ => Subsingleton.elim σ 1
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))
        (fun σ _ hσ => (hσ (h1 σ)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, Equiv.Perm.support_one]
      simp [qPochInv_zero]
    | succ m =>
      rw [← Equiv.sum_comp (cycleDecompEquiv m).symm]
      simp only [cycleDecompEquiv, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_sigma]
      have hinner : ∀ r : Fin (m + 1),
          (∑ u : Σ (v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0}),
              Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v},
              ((fromCycleDecomp ⟨r, u.1, u.2⟩).partition.parts.map fun j => (1 - t ^ j)⁻¹).prod) =
            (m.factorial : Coeff) * (1 - t ^ (r.val + 1))⁻¹ * qPochInv t (m - r.val) := by
        intro r
        rw [Fintype.sum_sigma]
        have hconst : ∀ v : Fin r.val ↪ {x : Fin (m + 1) // x ≠ 0},
            (∑ τ : Equiv.Perm {x : Fin (m + 1) // x ∉ cycleSet v},
              ((fromCycleDecomp ⟨r, v, τ⟩).partition.parts.map fun j => (1 - t ^ j)⁻¹).prod) =
            (1 - t ^ (r.val + 1))⁻¹ * (((m - r.val).factorial : Coeff) * qPochInv t (m - r.val)) := by
          intro v
          simp_rw [fromCycleDecomp_partition_parts, Multiset.map_cons, Multiset.prod_cons,
            ← Finset.mul_sum]
          congr 1
          have hcard_compl : Fintype.card {x : Fin (m + 1) // x ∉ cycleSet v} = m - r.val := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe, cycleSet_card, Fintype.card_fin]
            omega
          let e : {x : Fin (m + 1) // x ∉ cycleSet v} ≃ Fin (m - r.val) :=
            Fintype.equivOfCardEq (by rw [hcard_compl, Fintype.card_fin])
          rw [← Equiv.sum_comp (Equiv.permCongr e).symm]
          have hcongr : ∀ σ : Equiv.Perm (Fin (m - r.val)),
              (((Equiv.permCongr e).symm σ).partition.parts.map fun j => (1 - t ^ j)⁻¹).prod =
                (σ.partition.parts.map fun j => (1 - t ^ j)⁻¹).prod := fun σ => by
            rw [Equiv.permCongr_symm, partition_parts_permCongr]
          simp_rw [hcongr]
          exact ih (m - r.val) (by omega)
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
          Fintype.card_fin]
        have hcard_ne0 : Fintype.card {x : Fin (m + 1) // x ≠ 0} = m := by
          have hcard_eq0 : Fintype.card {x : Fin (m + 1) // x = 0} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hcard_eq0, Fintype.card_fin]
          omega
        rw [hcard_ne0]
        have hfac : ((m.descFactorial r.val : ℕ) : Coeff) * ((m - r.val).factorial : Coeff) =
            (m.factorial : Coeff) := by
          exact_mod_cast descFactorial_mul_factorial_eq m r.val (by omega)
        calc ((m.descFactorial r.val : ℕ) : Coeff) *
              ((1 - t ^ (r.val + 1))⁻¹ * (((m - r.val).factorial : Coeff) * qPochInv t (m - r.val)))
            = (((m.descFactorial r.val : ℕ) : Coeff) * ((m - r.val).factorial : Coeff)) *
                (1 - t ^ (r.val + 1))⁻¹ * qPochInv t (m - r.val) := by ring
          _ = (m.factorial : Coeff) * (1 - t ^ (r.val + 1))⁻¹ * qPochInv t (m - r.val) := by
              rw [hfac]
      simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
      have hreidx :
          (∑ r : Fin (m + 1), (1 - t ^ (r.val + 1))⁻¹ * qPochInv t (m - r.val)) =
            ∑ j ∈ Finset.Icc 1 (m + 1), (1 - t ^ j)⁻¹ * qPochInv t (m + 1 - j) := by
        refine Finset.sum_nbij' (fun r => r.val + 1)
          (fun j => if hj : j ≤ m + 1 then ⟨j - 1, by omega⟩ else ⟨0, Nat.zero_lt_succ m⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro r _; rw [Finset.mem_Icc]; omega
        · intro j _; exact Finset.mem_univ _
        · intro r _
          have hr : r.val + 1 ≤ m + 1 := by omega
          rw [dif_pos hr]
          apply Fin.ext
          simp
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [dif_pos hj.2]
          dsimp only
          omega
        · intro r _
          congr 2
          omega
      rw [hreidx, ← qPochInv_recurrence ht (m + 1), Nat.factorial_succ, Nat.cast_mul]
      ring

private lemma multiset_map_finset_sum {ι α β : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

private lemma sum_perm_cycle_weight {α : Type*} [Fintype α] [DecidableEq α]
    {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0) :
    (∑ σ : Equiv.Perm α, (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) =
      ((Fintype.card α).factorial : Coeff) * qPochInv t (Fintype.card α) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [← Equiv.sum_comp (Equiv.permCongr e).symm]
  have hcongr : ∀ σ : Equiv.Perm (Fin (Fintype.card α)),
      (((Equiv.permCongr e).symm σ).partition.parts.map fun r => (1 - t ^ r)⁻¹).prod =
        (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod := fun σ => by
    rw [Equiv.permCongr_symm, partition_parts_permCongr]
  simp_rw [hcongr]
  exact sum_perm_cycle_weight_fin ht (Fintype.card α)

private lemma sum_stab_cycle_weight {n : ℕ} {t : Coeff} (ht : ∀ r, 0 < r → 1 - t ^ r ≠ 0)
    (g : Fin n → Fin n) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x),
        (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) =
      ∏ i : Fin n, ((content g i).factorial : Coeff) * qPochInv t (content g i) := by
  have hsub :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x),
          (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) =
        ∑ σ : {σ : Equiv.Perm (Fin n) // ∀ x, g (σ x) = g x},
          (σ.val.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod := by
    exact Finset.sum_subtype (p := fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x)
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ x, g (σ x) = g x))
      (fun _ => by simp) (fun σ => (σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod)
  rw [hsub]
  have hparts : ∀ σ : {σ : Equiv.Perm (Fin n) // ∀ x, g (σ x) = g x},
      (σ.val.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod =
        ∏ i : Fin n, ((stabEquiv g σ i).partition.parts.map fun r => (1 - t ^ r)⁻¹).prod := by
    intro σ
    rw [stab_partition_parts_eq_sum g σ, multiset_map_finset_sum, Multiset.prod_sum]
  simp_rw [hparts]
  rw [Equiv.sum_comp (stabEquiv g) (fun τ : ∀ i : Fin n, Equiv.Perm {x : Fin n // g x = i} =>
    ∏ i : Fin n, ((τ i).partition.parts.map fun r => (1 - t ^ r)⁻¹).prod)]
  rw [← Fintype.prod_sum (fun i (τ : Equiv.Perm {x : Fin n // g x = i}) =>
    (τ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sum_perm_cycle_weight ht, Fintype.card_subtype]
  rfl

end StabilizerAndCycleIndex

section FoataAndMacMahon

private def listInv {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: t => t.countP (fun b => decide (b < a)) + listInv t

private def crossInv {α : Type*} [LinearOrder α] (l₁ l₂ : List α) : ℕ :=
  (l₁.map fun a => l₂.countP (fun b => decide (b < a))).sum

private lemma listInv_append {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    listInv (l₁ ++ l₂) = listInv l₁ + listInv l₂ + crossInv l₁ l₂ := by
  induction l₁ with
  | nil => simp [listInv, crossInv]
  | cons a t ih =>
    simp only [List.cons_append, listInv, List.countP_append, crossInv, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]
    omega

private lemma listInv_append_singleton {α : Type*} [LinearOrder α] (l : List α) (x : α) :
    listInv (l ++ [x]) = listInv l + l.countP (fun a => decide (x < a)) := by
  rw [listInv_append]
  have hsing : listInv [x] = 0 := by simp [listInv]
  have hcross : crossInv l [x] = l.countP (fun a => decide (x < a)) := by
    induction l with
    | nil => simp [crossInv]
    | cons a t ih =>
      unfold crossInv at ih ⊢
      simp only [List.map_cons, List.sum_cons, List.countP_cons, List.countP_nil, Nat.zero_add] at ih ⊢
      rw [ih]
      by_cases hxa : x < a
      · simp [hxa]; omega
      · simp [hxa]
  rw [hsing, hcross]
  omega

private lemma crossInv_perm_left {α : Type*} [LinearOrder α] {l₁ l₁' : List α}
    (h : l₁.Perm l₁') (l₂ : List α) : crossInv l₁ l₂ = crossInv l₁' l₂ :=
  (h.map _).sum_eq

private lemma crossInv_perm_right {α : Type*} [LinearOrder α] (l₁ : List α) {l₂ l₂' : List α}
    (h : l₂.Perm l₂') : crossInv l₁ l₂ = crossInv l₁ l₂' := by
  unfold crossInv
  congr 1
  refine List.map_congr_left fun a _ => h.countP_eq _

private def splitBlocksEnd {α : Type*} (p : α → Bool) : List α → List (List α)
  | [] => []
  | a :: t =>
    if p a then
      [a] :: splitBlocksEnd p t
    else
      match splitBlocksEnd p t with
      | [] => [[a]]
      | b :: bs => (a :: b) :: bs

private def IsEndBlock {α : Type*} (p : α → Bool) (b : List α) : Prop :=
  ∃ u v, b = u ++ [v] ∧ p v = true ∧ ∀ a ∈ u, p a = false

private def IsStartBlock {α : Type*} (p : α → Bool) (b : List α) : Prop :=
  ∃ v u, b = v :: u ∧ p v = true ∧ ∀ a ∈ u, p a = false

private lemma splitBlocksEnd_flatten {α : Type*} (p : α → Bool) (l : List α) :
    (splitBlocksEnd p l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    unfold splitBlocksEnd
    by_cases hp : p a = true
    · simp [hp, ih]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      cases hst : splitBlocksEnd p t with
      | nil =>
        rw [hst] at ih
        simp only [List.flatten_nil] at ih
        subst ih
        rfl
      | cons b bs =>
        rw [hst] at ih
        simp [← ih]

private lemma splitBlocksEnd_isEndBlock {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (hl : l ≠ []), p (l.getLast hl) = true →
      splitBlocksEnd p l ≠ [] ∧ ∀ b ∈ splitBlocksEnd p l, IsEndBlock p b := by
  intro l
  induction l with
  | nil => intro h; exact (h rfl).elim
  | cons a t ih =>
    intro hl hlast
    cases t with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      simp only [splitBlocksEnd, hlast, ↓reduceIte]
      refine ⟨List.cons_ne_nil _ _, ?_⟩
      intro b hb
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      subst hb
      exact ⟨[], a, rfl, hlast, by simp⟩
    | cons a' t' =>
      have hlast' : p ((a' :: t').getLast (List.cons_ne_nil a' t')) = true := by
        simpa using hlast
      obtain ⟨hne, hall⟩ := ih (List.cons_ne_nil a' t') hlast'
      unfold splitBlocksEnd
      by_cases hp : p a = true
      · simp only [hp, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, List.mem_cons, true_and]
        rintro b (rfl | hb)
        · exact ⟨[], a, rfl, hp, by simp⟩
        · exact hall b hb
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        cases hst : splitBlocksEnd p (a' :: t') with
        | nil => exact (hne hst).elim
        | cons b bs =>
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          intro c hc
          rw [List.mem_cons] at hc
          rcases hc with rfl | hc
          · obtain ⟨u, v, rfl, hv, hu⟩ := hall b (by rw [hst]; simp)
            refine ⟨a :: u, v, rfl, hv, ?_⟩
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Bool.eq_false_iff.mpr hp
            · exact hu x hx
          · exact hall c (by rw [hst]; exact List.mem_cons_of_mem _ hc)

private lemma splitBlocksEnd_flatten_eq {α : Type*} (p : α → Bool) (bs : List (List α))
    (hbs : ∀ b ∈ bs, IsEndBlock p b) : splitBlocksEnd p bs.flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨u, v, rfl, hv, hu⟩ := hbs b (List.mem_cons_self ..)
    have ih' : splitBlocksEnd p bs.flatten = bs :=
      ih (fun c hc => hbs c (List.mem_cons_of_mem _ hc))
    clear hbs ih
    simp only [List.flatten_cons]
    induction u with
    | nil =>
      simp [splitBlocksEnd, hv, ih']
    | cons a u' ihu =>
      have ha : p a = false := hu a (List.mem_cons_self ..)
      have hu' : ∀ x ∈ u', p x = false := fun x hx => hu x (List.mem_cons_of_mem _ hx)
      have hrec := ihu hu'
      simp only [List.cons_append, splitBlocksEnd, ha, Bool.false_eq_true, ↓reduceIte]
      rw [hrec]

private def splitBlocksStart {α : Type*} (p : α → Bool) (l : List α) : List (List α) :=
  ((splitBlocksEnd p l.reverse).reverse).map List.reverse

private lemma isEndBlock_reverse_of_isStartBlock {α : Type*} {p : α → Bool} {b : List α}
    (hb : IsStartBlock p b) : IsEndBlock p b.reverse := by
  obtain ⟨v, u, rfl, hv, hu⟩ := hb
  refine ⟨u.reverse, v, by simp, hv, ?_⟩
  intro a ha
  exact hu a (List.mem_reverse.mp ha)

private lemma splitBlocksStart_flatten_eq {α : Type*} (p : α → Bool) (bs : List (List α))
    (hbs : ∀ b ∈ bs, IsStartBlock p b) : splitBlocksStart p bs.flatten = bs := by
  unfold splitBlocksStart
  have hrev_flat : ∀ cs : List (List α), cs.flatten.reverse = (cs.reverse.map List.reverse).flatten := by
    intro cs
    induction cs with
    | nil => rfl
    | cons b t ih => simp [ih]
  rw [hrev_flat bs]
  have hend : ∀ c ∈ bs.reverse.map List.reverse, IsEndBlock p c := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    exact isEndBlock_reverse_of_isStartBlock (hbs b (List.mem_reverse.mp hb))
  rw [splitBlocksEnd_flatten_eq p _ hend]
  simp [List.map_reverse]

private def rotRight {α : Type*} (b : List α) : List α :=
  match b.reverse with
  | [] => []
  | v :: revU => v :: revU.reverse

private def rotLeft {α : Type*} : List α → List α
  | [] => []
  | v :: u => u ++ [v]

private lemma rotRight_append_singleton {α : Type*} (u : List α) (v : α) :
    rotRight (u ++ [v]) = v :: u := by
  simp [rotRight]

private lemma rotLeft_rotRight_of_endBlock {α : Type*} {p : α → Bool} {b : List α}
    (hb : IsEndBlock p b) : rotLeft (rotRight b) = b := by
  obtain ⟨u, v, rfl, _, _⟩ := hb
  simp [rotRight_append_singleton, rotLeft]

private lemma isStartBlock_rotRight {α : Type*} {p : α → Bool} {b : List α}
    (hb : IsEndBlock p b) : IsStartBlock p (rotRight b) := by
  obtain ⟨u, v, rfl, hv, hu⟩ := hb
  exact ⟨v, u, rotRight_append_singleton u v, hv, hu⟩

private lemma rotRight_perm {α : Type*} (b : List α) : (rotRight b).Perm b := by
  unfold rotRight
  cases h : b.reverse with
  | nil =>
    have hb : b = [] := List.reverse_eq_nil_iff.mp h
    subst hb
    exact List.Perm.refl []
  | cons v revU =>
    have hb : b = revU.reverse ++ [v] := by
      have := congrArg List.reverse h
      simpa using this
    rw [hb]
    exact List.perm_append_singleton v revU.reverse |>.symm

private lemma flatten_map_rotRight_perm {α : Type*} (bs : List (List α)) :
    (bs.map rotRight).flatten.Perm bs.flatten := by
  induction bs with
  | nil => exact List.Perm.refl []
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (rotRight_perm b).append ih

private def gammaStep {α : Type*} [LinearOrder α] (x : α) (u : List α) : List α :=
  if hu : u = [] then []
  else
    let p : α → Bool :=
      if x < u.getLast hu then fun y => decide (x < y) else fun y => decide (y ≤ x)
    ((splitBlocksEnd p u).map rotRight).flatten

private def gammaStepInv {α : Type*} [LinearOrder α] (x : α) (u : List α) : List α :=
  match u with
  | [] => []
  | a :: _ =>
    let p : α → Bool := if x < a then fun y => decide (x < y) else fun y => decide (y ≤ x)
    ((splitBlocksStart p u).map rotLeft).flatten

private lemma gammaStep_perm {α : Type*} [LinearOrder α] (x : α) (u : List α) :
    (gammaStep x u).Perm u := by
  unfold gammaStep
  by_cases hu : u = []
  · rw [dif_pos hu, hu]
  · rw [dif_neg hu]
    simpa [splitBlocksEnd_flatten] using flatten_map_rotRight_perm (splitBlocksEnd _ u)

private lemma gammaStepInv_gammaStep {α : Type*} [LinearOrder α] (x : α) (u : List α) :
    gammaStepInv x (gammaStep x u) = u := by
  by_cases hu : u = []
  · subst hu; rfl
  · unfold gammaStep
    rw [dif_neg hu]
    set p : α → Bool :=
      if x < u.getLast hu then fun y => decide (x < y) else fun y => decide (y ≤ x)
    have hlast_p : p (u.getLast hu) = true := by
      dsimp only [p]
      split_ifs with hlt
      · simp [hlt]
      · simp [le_of_not_gt hlt]
    obtain ⟨hne, hend⟩ := splitBlocksEnd_isEndBlock p u hu hlast_p
    set bs := splitBlocksEnd p u
    set bs' := bs.map rotRight
    have hstart : ∀ c ∈ bs', IsStartBlock p c := by
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      exact isStartBlock_rotRight (hend b hb)
    cases hbs : bs with
    | nil => exact (hne hbs).elim
    | cons b₀ bs_tail =>
      obtain ⟨v₀, u₀, hb₀', hv₀, _⟩ := hstart (rotRight b₀) (by simp [bs', hbs])
      have hflat : bs'.flatten = v₀ :: (u₀ ++ (bs_tail.map rotRight).flatten) := by
        simp [bs', hbs, hb₀']
      have hp_match :
          (if x < v₀ then fun y => decide (x < y) else fun y => decide (y ≤ x)) = p := by
        dsimp only [p] at hv₀ ⊢
        by_cases h1 : x < u.getLast hu
        · rw [if_pos h1] at hv₀ ⊢
          have hv0_gt : x < v₀ := by simpa using hv₀
          rw [if_pos hv0_gt]
        · rw [if_neg h1] at hv₀ ⊢
          have hv0_le : v₀ ≤ x := by simpa using hv₀
          rw [if_neg (not_lt.mpr hv0_le)]
      show gammaStepInv x bs'.flatten = u
      rw [hflat]
      unfold gammaStepInv
      dsimp only
      rw [hp_match, ← hflat, splitBlocksStart_flatten_eq p bs' hstart]
      have hmap : bs'.map rotLeft = bs := by
        dsimp only [bs']
        rw [List.map_map]
        have hcomp : ∀ b ∈ bs, (rotLeft ∘ rotRight) b = b := fun b hb =>
          rotLeft_rotRight_of_endBlock (hend b hb)
        rw [List.map_congr_left hcomp, List.map_id']
      rw [hmap]
      exact splitBlocksEnd_flatten p u

private lemma listInv_rotRight_blocks_gt {α : Type*} [LinearOrder α] (x : α) (bs : List (List α))
    (hbs : ∀ b ∈ bs, IsEndBlock (fun y => decide (x < y)) b) :
    listInv (bs.map rotRight).flatten + bs.flatten.countP (fun y => decide (x < y)) =
      listInv bs.flatten + bs.flatten.length := by
  induction bs with
  | nil => simp [listInv]
  | cons b t ih =>
    obtain ⟨u, v, rfl, hv, hu⟩ := hbs b (List.mem_cons_self ..)
    have ih' := ih (fun c hc => hbs c (List.mem_cons_of_mem _ hc))
    have hxv : x < v := by simpa using hv
    have hux : ∀ a ∈ u, a ≤ x := fun a ha => by
      have := hu a ha
      simpa using this
    have hblock_inv : listInv (v :: u) = listInv (u ++ [v]) + u.length := by
      rw [listInv_append_singleton]
      have h1 : u.countP (fun a => decide (v < a)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        simp [not_lt.mpr ((hux a ha).trans hxv.le)]
      have h2 : u.countP (fun a => decide (a < v)) = u.length := by
        rw [List.countP_eq_length]
        intro a ha
        simp [lt_of_le_of_lt (hux a ha) hxv]
      simp [listInv, h1, h2]
      omega
    have hblock_cnt : (u ++ [v]).countP (fun y => decide (x < y)) = 1 := by
      rw [List.countP_append]
      have h1 : u.countP (fun y => decide (x < y)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        simp [not_lt.mpr (hux a ha)]
      simp [h1, hxv]
    have hcross : crossInv (v :: u) (t.map rotRight).flatten = crossInv (u ++ [v]) t.flatten := by
      calc crossInv (v :: u) (t.map rotRight).flatten
          = crossInv (u ++ [v]) (t.map rotRight).flatten :=
            crossInv_perm_left (by simpa [rotRight_append_singleton] using rotRight_perm (u ++ [v])) _
        _ = crossInv (u ++ [v]) t.flatten :=
            crossInv_perm_right _ (flatten_map_rotRight_perm t)
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, rotRight_append_singleton,
      listInv_append (v :: u), listInv_append (u ++ [v]),
      List.countP_append (l₁ := u ++ [v]) (l₂ := t.flatten),
      List.length_append, List.length_append, List.length_singleton,
      hcross, hblock_inv, hblock_cnt]
    omega

private lemma listInv_rotRight_blocks_le {α : Type*} [LinearOrder α] (x : α) (bs : List (List α))
    (hbs : ∀ b ∈ bs, IsEndBlock (fun y => decide (y ≤ x)) b) :
    listInv (bs.map rotRight).flatten + bs.flatten.countP (fun y => decide (x < y)) =
      listInv bs.flatten := by
  induction bs with
  | nil => simp [listInv]
  | cons b t ih =>
    obtain ⟨u, v, rfl, hv, hu⟩ := hbs b (List.mem_cons_self ..)
    have ih' := ih (fun c hc => hbs c (List.mem_cons_of_mem _ hc))
    have hvx : v ≤ x := by simpa using hv
    have hux : ∀ a ∈ u, x < a := fun a ha => by
      have := hu a ha
      simpa using this
    have hblock_inv : listInv (v :: u) + u.length = listInv (u ++ [v]) := by
      rw [listInv_append_singleton]
      have h1 : u.countP (fun a => decide (v < a)) = u.length := by
        rw [List.countP_eq_length]
        intro a ha
        simp [lt_of_le_of_lt hvx (hux a ha)]
      have h2 : u.countP (fun a => decide (a < v)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        simp [not_lt.mpr (hvx.trans (hux a ha).le)]
      simp [listInv, h1, h2]
    have hblock_cnt : (u ++ [v]).countP (fun y => decide (x < y)) = u.length := by
      rw [List.countP_append]
      have h1 : u.countP (fun y => decide (x < y)) = u.length := by
        rw [List.countP_eq_length]
        intro a ha
        simp [hux a ha]
      simp [h1, not_lt.mpr hvx]
    have hcross : crossInv (v :: u) (t.map rotRight).flatten = crossInv (u ++ [v]) t.flatten := by
      calc crossInv (v :: u) (t.map rotRight).flatten
          = crossInv (u ++ [v]) (t.map rotRight).flatten :=
            crossInv_perm_left (by simpa [rotRight_append_singleton] using rotRight_perm (u ++ [v])) _
        _ = crossInv (u ++ [v]) t.flatten :=
            crossInv_perm_right _ (flatten_map_rotRight_perm t)
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, rotRight_append_singleton,
      listInv_append (v :: u), listInv_append (u ++ [v]),
      List.countP_append (l₁ := u ++ [v]) (l₂ := t.flatten),
      hcross, hblock_cnt]
    omega

private lemma listInv_gammaStep_append_singleton {α : Type*} [LinearOrder α] (x : α)
    (u : List α) (hu : u ≠ []) :
    listInv (gammaStep x u ++ [x]) =
      listInv u + if x < u.getLast hu then u.length else 0 := by
  rw [listInv_append_singleton, (gammaStep_perm x u).countP_eq]
  unfold gammaStep
  rw [dif_neg hu]
  split_ifs with hlt
  · have hlast : (fun y => decide (x < y)) (u.getLast hu) = true := by simp [hlt]
    have hbs := (splitBlocksEnd_isEndBlock (fun y => decide (x < y)) u hu hlast).2
    have h := listInv_rotRight_blocks_gt x (splitBlocksEnd (fun y => decide (x < y)) u) hbs
    simpa [splitBlocksEnd_flatten] using h
  · have hlast : (fun y => decide (y ≤ x)) (u.getLast hu) = true := by simp [le_of_not_gt hlt]
    have hbs := (splitBlocksEnd_isEndBlock (fun y => decide (y ≤ x)) u hu hlast).2
    have h := listInv_rotRight_blocks_le x (splitBlocksEnd (fun y => decide (y ≤ x)) u) hbs
    simpa [splitBlocksEnd_flatten] using h

private def foataAux {α : Type*} [LinearOrder α] : List α → List α
  | [] => []
  | x :: t => gammaStep x (foataAux t) ++ [x]

private def foata {α : Type*} [LinearOrder α] (w : List α) : List α :=
  foataAux w.reverse

private lemma foata_nil {α : Type*} [LinearOrder α] : foata ([] : List α) = [] := rfl

private lemma foata_append_singleton {α : Type*} [LinearOrder α] (w : List α) (x : α) :
    foata (w ++ [x]) = gammaStep x (foata w) ++ [x] := by
  simp [foata, foataAux]

private lemma foata_perm {α : Type*} [LinearOrder α] (w : List α) : (foata w).Perm w := by
  induction w using List.reverseRecOn with
  | nil => exact List.Perm.refl []
  | append_singleton u x ih =>
    rw [foata_append_singleton]
    exact ((gammaStep_perm x (foata u)).trans ih).append_right [x]

private lemma foata_length {α : Type*} [LinearOrder α] (w : List α) : (foata w).length = w.length :=
  (foata_perm w).length_eq

private lemma foata_getLast {α : Type*} [LinearOrder α] (w : List α) (hw : w ≠ []) :
    (foata w).getLast (by intro h; exact hw (List.eq_nil_of_length_eq_zero (by rw [← foata_length, h]; rfl))) =
      w.getLast hw := by
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton u x _ =>
    simp [foata_append_singleton]

private lemma foata_injective {α : Type*} [LinearOrder α] :
    Function.Injective (foata (α := α)) := by
  intro w₁
  induction w₁ using List.reverseRecOn with
  | nil =>
    intro w₂ h
    have hlen : w₂.length = 0 := by
      rw [← foata_length, ← h, foata_nil]
      rfl
    exact (List.eq_nil_of_length_eq_zero hlen).symm
  | append_singleton u₁ x₁ ih =>
    intro w₂ h
    have hw₂ : w₂ ≠ [] := by
      intro hnil
      subst hnil
      have hlen := congrArg List.length h
      simp [foata_length] at hlen
    have hconcat : w₂.dropLast ++ [w₂.getLast hw₂] = w₂ := List.dropLast_append_getLast hw₂
    set u₂ := w₂.dropLast
    set x₂ := w₂.getLast hw₂
    rw [← hconcat] at h ⊢
    rw [foata_append_singleton, foata_append_singleton] at h
    have hx : x₁ = x₂ := by
      have hlast : (some x₁ : Option α) = some x₂ := by
        have := congrArg List.getLast? h
        simpa using this
      exact Option.some.inj hlast
    rw [hx] at h ⊢
    have hpref : gammaStep x₂ (foata u₁) = gammaStep x₂ (foata u₂) :=
      List.append_cancel_right h
    have hfoata : foata u₁ = foata u₂ := by
      have := congrArg (gammaStepInv x₂) hpref
      rwa [gammaStepInv_gammaStep, gammaStepInv_gammaStep] at this
    rw [ih hfoata]

private lemma listInv_foata {α : Type*} [LinearOrder α] (w : List α) :
    listInv (foata w) = listMaj w := by
  induction w using List.reverseRecOn with
  | nil => simp [foata_nil, listInv, listMaj_nil]
  | append_singleton u x ih =>
    by_cases hu : u = []
    · subst hu
      simp [foata, foataAux, gammaStep, listInv, listMaj_singleton]
    · have hfu : foata u ≠ [] := by
        intro h
        exact hu (List.eq_nil_of_length_eq_zero (by rw [← foata_length, h]; rfl))
      rw [foata_append_singleton, listInv_gammaStep_append_singleton x (foata u) hfu,
        listMaj_append_singleton u hu x, ih, foata_getLast u hu, foata_length]

private def foataFn {m n : ℕ} (w : Fin m → Fin n) : Fin m → Fin n :=
  fun j => (foata (List.ofFn w))[j.val]'(by rw [foata_length, List.length_ofFn]; exact j.isLt)

private lemma ofFn_foataFn {m n : ℕ} (w : Fin m → Fin n) :
    List.ofFn (foataFn w) = foata (List.ofFn w) := by
  apply List.ext_getElem
  · simp [foata_length]
  · intro i hi1 _
    simp [foataFn]

private lemma content_eq_count {m n : ℕ} (w : Fin m → Fin n) (i : Fin n) :
    content w i = (List.ofFn w).count i := by
  unfold content
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  have h : (Finset.univ.filter (fun x : Fin m => w x = i)).card =
      ((List.finRange m).filter (fun x : Fin m => decide (w x = i))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1
    ext x
    simp
  rw [h, List.ofFn_eq_map, List.filter_map, List.length_map]
  congr 1

private lemma content_foataFn {m n : ℕ} (w : Fin m → Fin n) :
    content (foataFn w) = content w := by
  funext i
  rw [content_eq_count, content_eq_count, ofFn_foataFn]
  exact (foata_perm (List.ofFn w)).count_eq i

private lemma foataFn_injective {m n : ℕ} : Function.Injective (foataFn (m := m) (n := n)) := by
  intro w₁ w₂ h
  have h1 : List.ofFn (foataFn w₁) = List.ofFn (foataFn w₂) := congrArg List.ofFn h
  rw [ofFn_foataFn, ofFn_foataFn] at h1
  exact List.ofFn_injective (foata_injective h1)

private lemma sum_maj_eq_sum_inv {m n : ℕ} (α : Fin n → ℕ) (t : Coeff) :
    (∑ w ∈ wordsOfContent m n α, t ^ listMaj (List.ofFn w)) =
      ∑ w ∈ wordsOfContent m n α, t ^ listInv (List.ofFn w) := by
  have himg : (wordsOfContent m n α).image foataFn = wordsOfContent m n α := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      simp only [wordsOfContent, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [content_foataFn, hw]
    · rw [Finset.card_image_of_injective _ foataFn_injective]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun _ _ _ _ h => foataFn_injective h)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ofFn_foataFn, listInv_foata]

private lemma sum_inv_mul_qPoch (n : ℕ) (t : Coeff) :
    ∀ (m : ℕ) (α : Fin n → ℕ), (∑ i : Fin n, α i) = m →
      (∑ w ∈ wordsOfContent m n α, t ^ listInv (List.ofFn w)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (α i), (1 - t ^ j)) =
        ∏ j ∈ Finset.Icc 1 m, (1 - t ^ j) := by
  intro m
  induction m with
  | zero =>
    intro α hα
    have hα0 : α = fun _ => 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff.mp hα i (Finset.mem_univ i))
    subst hα0
    let w₀ : Fin 0 → Fin n := Fin.elim0
    have hW : wordsOfContent 0 n (fun _ => 0) = {w₀} := by
      ext w
      simp only [wordsOfContent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact i.elim0
      · rintro rfl; funext i; simp [content]
    rw [hW, Finset.sum_singleton]
    simp [listInv]
  | succ m ih =>
    intro α hα
    let dec : Fin n → (Fin n → ℕ) := fun a i => if i = a then α i - 1 else α i
    have hsplit :
        (∑ w ∈ wordsOfContent (m + 1) n α, t ^ listInv (List.ofFn w)) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin n => 0 < α a),
            t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) *
              ∑ w' ∈ wordsOfContent m n (dec a), t ^ listInv (List.ofFn w') := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin (m + 1) → Fin n => w 0)
        (t := Finset.univ.filter (fun a : Fin n => 0 < α a))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_filter] at ha
        rw [Finset.mul_sum]
        refine Finset.sum_nbij'
          (fun w => fun j : Fin m => w j.succ)
          (fun w' => Fin.cons a w')
          ?_ ?_ ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, wordsOfContent, Finset.mem_univ, true_and] at hw ⊢
          rcases hw with ⟨hcw, hw0⟩
          funext i
          have hcnt : content w i = (if i = a then 1 else 0) + content (fun j : Fin m => w j.succ) i := by
            rw [content_eq_count, content_eq_count, List.ofFn_succ, List.count_cons, hw0]
            by_cases hia : i = a
            · subst hia; simp [add_comm]
            · simp [hia, Ne.symm hia]
          have hci : content w i = α i := congrFun hcw i
          dsimp only [dec]
          by_cases hia : i = a
          · subst hia
            simp only [↓reduceIte] at hcnt ⊢
            omega
          · simp only [hia, ↓reduceIte] at hcnt ⊢
            omega
        · intro w' hw'
          simp only [Finset.mem_filter, wordsOfContent, Finset.mem_univ, true_and] at hw' ⊢
          refine ⟨?_, by simp⟩
          funext i
          rw [content_eq_count, List.ofFn_succ, List.count_cons, Fin.cons_zero]
          have htail : (List.ofFn fun j : Fin m => Fin.cons (α := fun _ => Fin n) a w' j.succ).count i =
              dec a i := by
            have heq : (fun j : Fin m => Fin.cons (α := fun _ => Fin n) a w' j.succ) = w' := by
              funext j; simp
            rw [heq, ← content_eq_count, hw']
          rw [htail]
          dsimp only [dec]
          by_cases hia : i = a
          · subst hia
            have hpos := ha.2
            simp; omega
          · simp [Ne.symm hia, hia]
        · intro w hw
          have hw0 : w 0 = a := (Finset.mem_filter.mp hw).2
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [hw0]
          · intro k; simp
        · intro w' _
          funext j
          simp
        · intro w hw
          simp only [Finset.mem_filter, wordsOfContent, Finset.mem_univ, true_and] at hw
          rcases hw with ⟨hcw, hw0⟩
          rw [List.ofFn_succ, listInv, hw0, pow_add]
          congr 2
          have htail_cnt :
              (List.ofFn fun j : Fin m => w j.succ).countP (fun b => decide (b < a)) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j := by
            have h1 : ∀ l : List (Fin n),
                l.countP (fun b => decide (b < a)) =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), l.count j := by
              intro l
              induction l with
              | nil => simp
              | cons b bs ihb =>
                rw [List.countP_cons, ihb]
                simp_rw [List.count_cons]
                rw [Finset.sum_add_distrib]
                congr 1
                by_cases hba : b < a
                · simp [hba, Finset.mem_filter]
                · simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte]
                  symm
                  refine Finset.sum_eq_zero fun j hj => ?_
                  have hja : j < a := (Finset.mem_filter.mp hj).2
                  have hne : b ≠ j := fun h => hba (h ▸ hja)
                  simp [hne]
            rw [h1]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hja : j < a := (Finset.mem_filter.mp hj).2
            have hne : a ≠ j := ne_of_gt hja
            have hfull : (List.ofFn w).count j = α j := by
              rw [← content_eq_count, hcw]
            rw [List.ofFn_succ, List.count_cons, hw0] at hfull
            simpa [hne] using hfull
          rw [htail_cnt]
      · intro w hw
        simp only [wordsOfContent, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [← hw]
        unfold content
        exact Finset.card_pos.mpr ⟨0, by simp⟩
    rw [hsplit, Finset.sum_mul]
    have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin n => 0 < α a),
        t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) *
          (∑ w' ∈ wordsOfContent m n (dec a), t ^ listInv (List.ofFn w')) *
          (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (α i), (1 - t ^ j)) =
        (∏ j ∈ Finset.Icc 1 m, (1 - t ^ j)) *
          (t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have hpos := ha.2
      have hsum_dec : ∑ i : Fin n, dec a i = m := by
        have hadd : (∑ i : Fin n, dec a i) + 1 = ∑ i : Fin n, α i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ α (Finset.mem_univ a)]
          have herase : ∑ i ∈ Finset.univ.erase a, dec a i = ∑ i ∈ Finset.univ.erase a, α i :=
            Finset.sum_congr rfl fun i hi => by simp [dec, (Finset.mem_erase.mp hi).1]
          rw [herase]
          simp only [dec, ↓reduceIte]
          omega
        omega
      have hprod_split :
          (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (α i), (1 - t ^ j)) =
            (1 - t ^ α a) * (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (dec a i), (1 - t ^ j)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
          ← Finset.mul_prod_erase _ (fun i => ∏ j ∈ Finset.Icc 1 (dec a i), (1 - t ^ j))
            (Finset.mem_univ a)]
        have herase :
            (∏ i ∈ Finset.univ.erase a, ∏ j ∈ Finset.Icc 1 (α i), (1 - t ^ j)) =
              ∏ i ∈ Finset.univ.erase a, ∏ j ∈ Finset.Icc 1 (dec a i), (1 - t ^ j) :=
          Finset.prod_congr rfl fun i hi => by simp [dec, (Finset.mem_erase.mp hi).1]
        rw [herase, ← mul_assoc]
        congr 1
        have hIcc : Finset.Icc 1 (α a) = insert (α a) (Finset.Icc 1 (α a - 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        simp only [dec, ↓reduceIte]
        rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [hprod_split]
      have hih := ih (dec a) hsum_dec
      calc t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) *
            (∑ w' ∈ wordsOfContent m n (dec a), t ^ listInv (List.ofFn w')) *
            ((1 - t ^ α a) * ∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (dec a i), (1 - t ^ j))
          = ((∑ w' ∈ wordsOfContent m n (dec a), t ^ listInv (List.ofFn w')) *
              ∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (dec a i), (1 - t ^ j)) *
            (t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) := by
              ring
        _ = (∏ j ∈ Finset.Icc 1 m, (1 - t ^ j)) *
            (t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) := by
              rw [hih]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hall :
        (∑ a ∈ Finset.univ.filter (fun a : Fin n => 0 < α a),
            t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) =
          ∑ a : Fin n,
            t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) * (1 - t ^ α a) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
      have hα0 : α a = 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at ha
        exact ha
      simp [hα0]
    rw [hall]
    have htele :
        (∑ a : Fin n,
            t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) =
          1 - t ^ (m + 1) := by
      let S : ℕ → ℕ := fun r => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r), α j
      have hS0 : S 0 = 0 := by simp [S]
      have hSn : S n = m + 1 := by
        have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
          ext j; simp
        simpa [S, hfilt] using hα
      have hreidx :
          (∑ a : Fin n,
              t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) =
            ∑ r ∈ Finset.range n, (t ^ S r - t ^ S (r + 1)) := by
        have hstep1 :
            (∑ a : Fin n,
                t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < a), α j) * (1 - t ^ α a)) =
              ∑ r ∈ Finset.range n,
                if hr : r < n then
                  t ^ (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < ⟨r, hr⟩), α j) * (1 - t ^ α ⟨r, hr⟩)
                else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [a.isLt]
        rw [hstep1]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        rw [dif_pos hr]
        have hlt_eq : Finset.univ.filter (fun j : Fin n => j < ⟨r, hr⟩) =
            Finset.univ.filter (fun j : Fin n => j.val < r) := by
          ext j; simp [Fin.lt_def]
        have hSsucc : S (r + 1) = S r + α ⟨r, hr⟩ := by
          dsimp only [S]
          have hfilt : Finset.univ.filter (fun j : Fin n => j.val < r + 1) =
              insert ⟨r, hr⟩ (Finset.univ.filter (fun j : Fin n => j.val < r)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          rw [hfilt, Finset.sum_insert (by simp), add_comm]
        rw [hlt_eq, mul_sub, mul_one, ← pow_add, ← hSsucc]
      rw [hreidx, Finset.sum_range_sub' (fun r => t ^ S r) n, hS0, hSn, pow_zero]
    rw [htele]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm]

private lemma sum_maj_mul_qPoch (n : ℕ) (t : Coeff) (m : ℕ) (α : Fin n → ℕ)
    (hα : ∑ i : Fin n, α i = m) :
    (∑ w ∈ wordsOfContent m n α, t ^ listMaj (List.ofFn w)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (α i), (1 - t ^ j)) =
      ∏ j ∈ Finset.Icc 1 m, (1 - t ^ j) := by
  rw [sum_maj_eq_sum_inv]
  exact sum_inv_mul_qPoch n t m α hα

end FoataAndMacMahon

theorem OMA.solution : OMA.R_arxiv_2610_34772_R1.H1 := by
  intro μ k hk hc2 hr
  set n := μ.card
  set t : Coeff := q ^ k
  have ht : ∀ r : ℕ, 0 < r → (1 : Coeff) - t ^ r ≠ 0 := fun r hr0 =>
    one_sub_t_pow_ne_zero hk hr0
  let cPart : n.Partition → ℕ := fun ν =>
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν)).card
  let a : n.Partition → Coeff := fun ν =>
    (-1 : Coeff) ^ (n - Multiset.card ν.parts) * ((cPart ν : Coeff) / (n.factorial : Coeff)) *
      (∏ j ∈ Finset.Icc 1 n, (t ^ j - 1)) / plethysticFactor k ν
  let b : n.Partition → Polynomial ℕ := fun ν =>
    if ν = Nat.Partition.indiscrete n then
      ∏ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range (k * j), Polynomial.X ^ m
    else 0
  have hnfac : (n.factorial : Coeff) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine ⟨a, b, ?_, ?_⟩
  · -- Equation 1: modified μ k = ∑ ν, C (a ν) * psumPart ν
    have ha_simp : ∀ ν : n.Partition,
        a ν = ((∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
          (cPart ν : Coeff) * (ν.parts.map fun r => (1 - t ^ r)⁻¹).prod := by
      intro ν
      dsimp only [a]
      rw [plethysticFactor_eq_neg_one_pow_mul ν, prod_Icc_t_sub_one n k, prod_map_inv_eq]
      have hsign := neg_one_pow_cancel (partition_parts_card_le ν)
      have hden1 : (-1 : Coeff) ^ Multiset.card ν.parts ≠ 0 := pow_ne_zero _ (by norm_num)
      have hden2 : (ν.parts.map fun r => 1 - (q ^ k) ^ r).prod ≠ 0 := by
        intro h0
        rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
        obtain ⟨r, hr0, hr_eq⟩ := h0
        exact ht r (ν.parts_pos hr0) hr_eq
      dsimp only [t]
      field_simp [hden1, hden2, hnfac]
      have hsign' : (-1 : Coeff) ^ (n - Multiset.card ν.parts) * (-1 : Coeff) ^ n =
          (-1 : Coeff) ^ Multiset.card ν.parts := by
        have := congrArg (· * (-1 : Coeff) ^ Multiset.card ν.parts) hsign
        field_simp [hden1] at this
        simpa [mul_assoc] using this
      calc (-1 : Coeff) ^ (n - Multiset.card ν.parts) * (cPart ν : Coeff) * (-1 : Coeff) ^ n *
            ∏ j ∈ Finset.Icc 1 n, (1 - (q ^ k) ^ j)
          = ((-1 : Coeff) ^ (n - Multiset.card ν.parts) * (-1 : Coeff) ^ n) *
              ((cPart ν : Coeff) * ∏ j ∈ Finset.Icc 1 n, (1 - (q ^ k) ^ j)) := by ring
        _ = (-1 : Coeff) ^ Multiset.card ν.parts *
              ((cPart ν : Coeff) * ∏ j ∈ Finset.Icc 1 n, (1 - (q ^ k) ^ j)) := by rw [hsign']
        _ = ((cPart ν : Coeff) * ∏ j ∈ Finset.Icc 1 n, (1 - (q ^ k) ^ j)) *
              (-1 : Coeff) ^ Multiset.card ν.parts := by ring
    have hrhs_perm :
        (∑ ν : n.Partition, MvPolynomial.C (σ := Fin n) (a ν) * MvPolynomial.psumPart (Fin n) Coeff ν) =
          MvPolynomial.C (σ := Fin n) ((∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
            ∑ σ : Equiv.Perm (Fin n),
              MvPolynomial.C (σ := Fin n) ((σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) *
                MvPolynomial.psumPart (Fin n) Coeff (permPartition σ) := by
      simp_rw [ha_simp, map_mul, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := permPartition)
        (t := (Finset.univ : Finset n.Partition)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hconst :
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν),
              MvPolynomial.C (σ := Fin n) ((σ.partition.parts.map fun r => (1 - t ^ r)⁻¹).prod) *
                MvPolynomial.psumPart (Fin n) Coeff (permPartition σ)) =
            ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν),
              MvPolynomial.C (σ := Fin n) ((ν.parts.map fun r => (1 - t ^ r)⁻¹).prod) *
                MvPolynomial.psumPart (Fin n) Coeff ν := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hEq : permPartition σ = ν := (Finset.mem_filter.mp hσ).2
        rw [← permPartition_parts σ, hEq]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, ← map_natCast (MvPolynomial.C (σ := Fin n))]
    rw [hrhs_perm, master_perm_swap, Finset.mul_sum]
    simp_rw [sum_stab_cycle_weight ht, ← mul_assoc, ← map_mul]
    rw [modified_eq_sum_words hr k]
    rw [← Finset.sum_fiberwise_of_maps_to (g := content)
      (t := Finset.univ.image (content (m := n) (n := n))) (fun g _ => Finset.mem_image_of_mem _ (Finset.mem_univ g))]
    conv_rhs =>
      rw [← Finset.sum_fiberwise_of_maps_to (g := content)
        (t := Finset.univ.image (content (m := n) (n := n))) (fun g _ => Finset.mem_image_of_mem _ (Finset.mem_univ g))]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mem_image] at hα
    obtain ⟨g₀, _, rfl⟩ := hα
    have hL :
        (∑ w ∈ Finset.univ.filter (fun g : Fin n → Fin n => content g = content g₀),
            MvPolynomial.C (σ := Fin n) (t ^ listMaj (List.ofFn w)) *
              ∏ j : Fin n, MvPolynomial.X (w j)) =
          MvPolynomial.C (σ := Fin n)
              (∑ w ∈ wordsOfContent n n (content g₀), t ^ listMaj (List.ofFn w)) *
            ∏ i : Fin n, MvPolynomial.X i ^ content g₀ i := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [prod_X_eq_prod_pow_content w, (Finset.mem_filter.mp hw).2]
    have hR :
        (∑ g ∈ Finset.univ.filter (fun g : Fin n → Fin n => content g = content g₀),
            MvPolynomial.C (σ := Fin n)
                (((∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
                  ∏ i : Fin n, ((content g i).factorial : Coeff) * qPochInv t (content g i)) *
              ∏ x : Fin n, MvPolynomial.X (g x)) =
          MvPolynomial.C (σ := Fin n)
              ((wordsOfContent n n (content g₀)).card *
                (((∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
                  ∏ i : Fin n, ((content g₀ i).factorial : Coeff) * qPochInv t (content g₀ i))) *
            ∏ i : Fin n, MvPolynomial.X i ^ content g₀ i := by
      have hterm : ∀ g ∈ Finset.univ.filter (fun g : Fin n → Fin n => content g = content g₀),
          MvPolynomial.C (σ := Fin n)
              (((∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
                ∏ i : Fin n, ((content g i).factorial : Coeff) * qPochInv t (content g i)) *
            ∏ x : Fin n, MvPolynomial.X (g x) =
          MvPolynomial.C (σ := Fin n)
              (((∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
                ∏ i : Fin n, ((content g₀ i).factorial : Coeff) * qPochInv t (content g₀ i)) *
            ∏ i : Fin n, MvPolynomial.X i ^ content g₀ i := by
        intro g hg
        rw [prod_X_eq_prod_pow_content g, (Finset.mem_filter.mp hg).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← map_natCast (MvPolynomial.C (σ := Fin n)), ← mul_assoc, ← map_mul]
      rfl
    rw [hL, hR]
    congr 2
    have hcnt_fac :
        ((wordsOfContent n n (content g₀)).card : Coeff) *
            (∏ i : Fin n, ((content g₀ i).factorial : Coeff)) =
          (n.factorial : Coeff) := by
      exact_mod_cast card_wordsOfContent_mul_factorial g₀
    have hqpoch_prod :
        (∏ i : Fin n, qPochInv t (content g₀ i)) =
          (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (content g₀ i), (1 - t ^ j))⁻¹ := by
      unfold qPochInv
      simp_rw [Finset.prod_inv_distrib]
    have hden_ne : (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (content g₀ i), (1 - t ^ j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact prod_Icc_one_sub_ne_zero hk
    have hmac := sum_maj_mul_qPoch n t n (content g₀) (sum_content g₀)
    have hmaj_eq :
        (∑ w ∈ wordsOfContent n n (content g₀), t ^ listMaj (List.ofFn w)) =
          (∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (content g₀ i), (1 - t ^ j))⁻¹ := by
      rw [← hmac, mul_inv_cancel_right₀ hden_ne]
    rw [hmaj_eq, Finset.prod_mul_distrib, hqpoch_prod]
    calc (∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (content g₀ i), (1 - t ^ j))⁻¹
        = (((wordsOfContent n n (content g₀)).card : Coeff) *
              ∏ i : Fin n, ((content g₀ i).factorial : Coeff)) / (n.factorial : Coeff) *
            (∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (content g₀ i), (1 - t ^ j))⁻¹ := by
          rw [hcnt_fac, div_self hnfac, one_mul]
      _ = ((wordsOfContent n n (content g₀)).card : Coeff) *
            (((∏ j ∈ Finset.Icc 1 n, (1 - t ^ j)) / (n.factorial : Coeff)) *
              ((∏ i : Fin n, ((content g₀ i).factorial : Coeff)) *
                (∏ i : Fin n, ∏ j ∈ Finset.Icc 1 (content g₀ i), (1 - t ^ j))⁻¹)) := by
          ring
  · -- Equation 2: ∑ ν, C (a ν * plethysticFactor k ν) * psumPart ν = C ((q - 1)^n) * ∑ ν, C (b ν) * esymmPart ν
    have ha_pleth : ∀ ν : n.Partition,
        a ν * plethysticFactor k ν =
          ((∏ j ∈ Finset.Icc 1 n, (t ^ j - 1)) / (n.factorial : Coeff)) *
            ((cPart ν : Coeff) * (-1 : Coeff) ^ (n - Multiset.card ν.parts)) := by
      intro ν
      dsimp only [a]
      rw [div_mul_cancel₀ _ (plethysticFactor_ne_zero hk ν)]
      ring
    simp_rw [ha_pleth, map_mul, mul_assoc, ← Finset.mul_sum]
    have hsum_sign :
        (∑ ν : n.Partition,
            MvPolynomial.C (σ := Fin n) (cPart ν : Coeff) *
              (MvPolynomial.C (σ := Fin n) ((-1 : Coeff) ^ (n - Multiset.card ν.parts)) *
                MvPolynomial.psumPart (Fin n) Coeff ν)) =
          ∑ σ : Equiv.Perm (Fin n),
            MvPolynomial.C (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : Coeff) *
              MvPolynomial.psumPart (Fin n) Coeff (permPartition σ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := permPartition)
        (t := (Finset.univ : Finset n.Partition)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hconst :
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν),
              MvPolynomial.C (σ := Fin n) ((Equiv.Perm.sign σ : ℤ) : Coeff) *
                MvPolynomial.psumPart (Fin n) Coeff (permPartition σ)) =
            ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permPartition σ = ν),
              MvPolynomial.C (σ := Fin n) ((-1 : Coeff) ^ (n - Multiset.card ν.parts)) *
                MvPolynomial.psumPart (Fin n) Coeff ν := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hEq : permPartition σ = ν := (Finset.mem_filter.mp hσ).2
        rw [sign_eq_neg_one_pow_partition σ, hEq]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, ← map_natCast (MvPolynomial.C (σ := Fin n))]
    rw [hsum_sign, sum_sign_psumPart_eq_factorial_mul_esymm n, ← mul_assoc, ← map_mul,
      div_mul_cancel₀ _ hnfac]
    have hrhs_single :
        (∑ ν : n.Partition,
            MvPolynomial.C (σ := Fin n) (coefficientValue (b ν)) *
              MvPolynomial.esymmPart (Fin n) Coeff ν) =
          MvPolynomial.C (σ := Fin n)
              (coefficientValue (∏ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range (k * j), Polynomial.X ^ m)) *
            MvPolynomial.esymm (Fin n) Coeff n := by
      rw [Finset.sum_eq_single (Nat.Partition.indiscrete n)]
      · simp [b]
      · intro ν _ hν
        simp [b, hν, coefficientValue]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hrhs_single, ← mul_assoc, ← map_mul, mul_coefficientValue_prod_geom]
