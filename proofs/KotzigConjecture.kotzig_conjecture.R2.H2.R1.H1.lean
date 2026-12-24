import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1
import Mathlib

/-!
Closed-form Kotzig rho-labeling for every finite tree of radius at most 2.
-/

open SimpleGraph Finset
open scoped Classical

private lemma card_edgeSet_ncard_eq_sub_one {V : Type} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ) (hn : T.edgeSet.ncard = n) :
    Fintype.card V = n + 1 := by
  have h1 : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have h2 : T.edgeSet.ncard = T.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  omega

private lemma prefix_sum_succ {k : ℕ} (d : Fin k → ℕ) (i : Fin k) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i.val + 1), d r) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i.val), d r) + d i := by
  have hdisj : Disjoint (Finset.univ.filter (fun r : Fin k => r.val < i.val)) {i} := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hunion :
      Finset.univ.filter (fun r : Fin k => r.val < i.val + 1) =
        Finset.univ.filter (fun r : Fin k => r.val < i.val) ∪ {i} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · intro h
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Fin.ext heq)
    · rintro (hlt | rfl)
      · omega
      · omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]

private lemma prefix_sum_mono {k : ℕ} (d : Fin k → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < a), d r) ≤
      (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < b), d r) := by
  apply Finset.sum_le_sum_of_subset
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  omega

private lemma exists_prefix_bin {k : ℕ} (d : Fin k → ℕ) :
    ∀ m : ℕ, m ≤ k → ∀ t : ℕ,
      t < (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), d r) →
      ∃ i : Fin k, i.val < m ∧
        (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i.val), d r) ≤ t ∧
        t < (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < i.val), d r) + d i := by
  intro m
  induction m with
  | zero =>
    intro _ t ht
    simp at ht
  | succ m ih =>
    intro hm t ht
    let i : Fin k := ⟨m, by omega⟩
    have hsplit := prefix_sum_succ d i
    change (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m + 1), d r) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), d r) + d i at hsplit
    rw [hsplit] at ht
    by_cases hlt : t < (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), d r)
    · obtain ⟨i', hi', hlo, hhi⟩ := ih (by omega) t hlt
      exact ⟨i', by omega, hlo, hhi⟩
    · exact ⟨i, by simp [i], by simpa [i] using Nat.le_of_not_lt hlt, by simpa [i] using ht⟩

private lemma rho_of_nat_labels {V : Type} (T : SimpleGraph V) (n : ℕ)
    (val : V → ℕ)
    (hlt : ∀ v : V, val v < 2 * n + 1)
    (hinj : Function.Injective val)
    (hcov : ∀ L : ℕ, 1 ≤ L → L ≤ n → ∃ u v : V, T.Adj u v ∧ val u + L = val v) :
    ∃ g : V ↪ Fin (2 * n + 1),
      ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d := by
  let g : V ↪ Fin (2 * n + 1) :=
    ⟨fun v => ⟨val v, hlt v⟩, fun u v h => hinj (congrArg Fin.val h)⟩
  refine ⟨g, fun d hd => ?_⟩
  have hd_pos : 0 < d.val := by
    by_contra h
    exact hd (Fin.ext (by simp only [Fin.val_zero]; omega))
  have hd_lt : d.val < 2 * n + 1 := d.isLt
  by_cases hle : d.val ≤ n
  · obtain ⟨u, v, huv, hdiff⟩ := hcov d.val hd_pos hle
    refine ⟨u, v, huv, ?_⟩
    apply Fin.ext
    rw [Fin.val_sub]
    change (2 * n + 1 - val u + val v) % (2 * n + 1) = d.val
    have h1 : 2 * n + 1 - val u + val v = (2 * n + 1) + d.val := by
      have := hlt u
      omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hd_lt]
  · let L : ℕ := 2 * n + 1 - d.val
    obtain ⟨u, v, huv, hdiff⟩ := hcov L (by omega) (by omega)
    refine ⟨v, u, huv.symm, ?_⟩
    apply Fin.ext
    rw [Fin.val_sub]
    change (2 * n + 1 - val v + val u) % (2 * n + 1) = d.val
    have h1 : 2 * n + 1 - val v + val u = d.val := by
      have := hlt v
      omega
    rw [h1, Nat.mod_eq_of_lt hd_lt]

private lemma radius_two_rho {V : Type} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ) (hn : T.edgeSet.ncard = n)
    (c : V) (hrad : ∀ v : V, T.dist c v ≤ 2) :
    ∃ g : V ↪ Fin (2 * n + 1),
      ∀ d : Fin (2 * n + 1), d ≠ 0 → ∃ u v, T.Adj u v ∧ g v - g u = d := by
  let U : Finset V := Finset.univ.filter (fun u => T.Adj c u)
  let W : Finset V := Finset.univ.filter (fun w => w ≠ c ∧ ¬ T.Adj c w)
  have hW_parent : ∀ w ∈ W, ∃! u : V, u ∈ U ∧ T.Adj u w := by
    intro w hw
    have hw_ne : w ≠ c := (Finset.mem_filter.mp hw).2.1
    have hw_nadj : ¬ T.Adj c w := (Finset.mem_filter.mp hw).2.2
    obtain ⟨p, hp_len⟩ := hT.connected.exists_walk_length_eq_dist c w
    have hdist : T.dist c w = 2 := by
      have hle := hrad w
      have hne0 : T.dist c w ≠ 0 := by
        intro h0
        exact hw_ne (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 |>.resolve_right
          (not_not.mpr (hT.connected c w))).symm
      have hne1 : T.dist c w ≠ 1 := by
        intro h1
        rw [h1] at hp_len
        cases p with
        | nil => simp at hp_len
        | cons hadj p' =>
          cases p' with
          | nil => exact hw_nadj hadj
          | cons _ _ => simp at hp_len
      omega
    rw [hdist] at hp_len
    cases p with
    | nil => simp at hp_len
    | @cons _ u _ hcu p' =>
      cases p' with
      | nil => simp at hp_len
      | @cons _ w' _ huw p'' =>
        cases p'' with
        | nil =>
          have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩
          refine ⟨u, ⟨huU, huw⟩, fun u' ⟨hu'U, hu'w⟩ => ?_⟩
          have hcu' : T.Adj c u' := (Finset.mem_filter.mp hu'U).2
          let q1 : T.Walk c w := Walk.cons hcu (Walk.cons huw Walk.nil)
          let q2 : T.Walk c w := Walk.cons hcu' (Walk.cons hu'w Walk.nil)
          have hq1 : q1.IsPath := by
            rw [Walk.isPath_def]
            simp [q1, hcu.ne, huw.ne, hw_ne.symm]
          have hq2 : q2.IsPath := by
            rw [Walk.isPath_def]
            simp [q2, hcu'.ne, hu'w.ne, hw_ne.symm]
          have hpeq : q1 = q2 := hT.existsUnique_path c w |>.unique hq1 hq2
          have hs : q1.support = q2.support := congrArg Walk.support hpeq
          simp only [q1, q2, Walk.support_cons, Walk.support_nil, List.cons.injEq] at hs
          exact hs.2.1.symm
        | cons _ _ => simp at hp_len
  let k : ℕ := U.card
  let eU : ↥U ≃ Fin k := U.equivFin
  let uOf (i : Fin k) : V := (eU.symm i).1
  have huOf_mem (i : Fin k) : uOf i ∈ U := (eU.symm i).2
  have huOf_adj (i : Fin k) : T.Adj c (uOf i) := (Finset.mem_filter.mp (huOf_mem i)).2
  let ch (i : Fin k) : Finset V := W.filter (fun w => T.Adj (uOf i) w)
  let d (i : Fin k) : ℕ := (ch i).card
  let D (m : ℕ) : ℕ := ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), d r
  have hch_disj : Pairwise (fun i₁ i₂ : Fin k => Disjoint (ch i₁) (ch i₂)) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hwW : w ∈ W := (Finset.mem_filter.mp hw₁).1
    have ha₁ : T.Adj (uOf i₁) w := (Finset.mem_filter.mp hw₁).2
    have ha₂ : T.Adj (uOf i₂) w := (Finset.mem_filter.mp hw₂).2
    have heq : uOf i₁ = uOf i₂ :=
      (hW_parent w hwW).unique ⟨huOf_mem i₁, ha₁⟩ ⟨huOf_mem i₂, ha₂⟩
    exact hne (eU.symm.injective (Subtype.ext heq))
  have hW_biUnion : W = Finset.univ.biUnion ch := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ch, Finset.mem_filter]
    constructor
    · intro hwW
      obtain ⟨u, ⟨huU, huw⟩, _⟩ := hW_parent w hwW
      refine ⟨eU ⟨u, huU⟩, hwW, ?_⟩
      simpa [uOf] using huw
    · rintro ⟨_, hwW, _⟩
      exact hwW
  have hW_card : W.card = D k := by
    rw [hW_biUnion, Finset.card_biUnion (fun i _ j _ hij => hch_disj hij)]
    simp [D, d]
  have hpart_disj1 : Disjoint ({c} : Finset V) U := by
    rw [Finset.disjoint_singleton_left]
    intro hcU
    exact T.loopless.irrefl c (Finset.mem_filter.mp hcU).2
  have hpart_disj2 : Disjoint ({c} ∪ U) W := by
    rw [Finset.disjoint_left]
    intro v hv1 hvW
    have hvW' := Finset.mem_filter.mp hvW
    rcases Finset.mem_union.mp hv1 with hvc | hvU
    · exact hvW'.2.1 (Finset.mem_singleton.mp hvc)
    · exact hvW'.2.2 (Finset.mem_filter.mp hvU).2
  have hpart_union : ({c} ∪ U) ∪ W = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, U, W, iff_true]
    by_cases hvc : v = c
    · exact Or.inl (Or.inl hvc)
    · by_cases hadj : T.Adj c v
      · exact Or.inl (Or.inr hadj)
      · exact Or.inr ⟨hvc, hadj⟩
  have hcard_total : 1 + k + D k = Fintype.card V := by
    have h1 : (({c} ∪ U) ∪ W).card = Fintype.card V := by
      rw [hpart_union, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hpart_disj2, Finset.card_union_of_disjoint hpart_disj1,
      Finset.card_singleton, hW_card] at h1
    exact h1
  have hcardV : Fintype.card V = n + 1 := card_edgeSet_ncard_eq_sub_one T hT n hn
  have hkn : k + D k = n := by omega
  let parentIdx (w : V) (hw : w ∈ W) : Fin k :=
    eU ⟨Classical.choose (hW_parent w hw).exists,
      (Classical.choose_spec (hW_parent w hw).exists).1⟩
  have hmem_ch (w : V) (hw : w ∈ W) : w ∈ ch (parentIdx w hw) := by
    refine Finset.mem_filter.mpr ⟨hw, ?_⟩
    have hspec := Classical.choose_spec (hW_parent w hw).exists
    have heq : uOf (parentIdx w hw) = Classical.choose (hW_parent w hw).exists := by
      dsimp [uOf, parentIdx]
      exact congrArg Subtype.val (eU.symm_apply_apply _)
    rw [heq]
    exact hspec.2
  have hparentIdx_of_ch (i : Fin k) (w : V) (hw : w ∈ ch i) :
      parentIdx w (Finset.mem_filter.mp hw).1 = i := by
    have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
    have hspec := Classical.choose_spec (hW_parent w hwW).exists
    have heq : Classical.choose (hW_parent w hwW).exists = uOf i :=
      (hW_parent w hwW).unique hspec ⟨huOf_mem i, (Finset.mem_filter.mp hw).2⟩
    dsimp [parentIdx]
    have hsub : (⟨Classical.choose (hW_parent w hwW).exists, hspec.1⟩ : ↥U) = eU.symm i :=
      Subtype.ext heq
    rw [hsub, eU.apply_symm_apply]
  let val (v : V) : ℕ :=
    if v = c then 0
    else if hvU : v ∈ U then (eU ⟨v, hvU⟩).val + 1
    else if hvW : v ∈ W then
      let i := parentIdx v hvW
      let j := ((ch i).equivFin ⟨v, hmem_ch v hvW⟩).val
      (i.val + 1) + k + D i.val + (j + 1)
    else 0
  have hval_c : val c = 0 := by simp [val]
  have hval_U (i : Fin k) : val (uOf i) = i.val + 1 := by
    have hne : uOf i ≠ c := (huOf_adj i).ne'
    have hm : uOf i ∈ U := huOf_mem i
    simp only [val, if_neg hne, dif_pos hm]
    have heq : (⟨uOf i, hm⟩ : ↥U) = eU.symm i := Subtype.ext rfl
    rw [heq, eU.apply_symm_apply]
  have hval_W (i : Fin k) (w : V) (hw : w ∈ ch i) :
      val w = (i.val + 1) + k + D i.val + (((ch i).equivFin ⟨w, hw⟩).val + 1) := by
    have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
    have hne : w ≠ c := (Finset.mem_filter.mp hwW).2.1
    have hnotU : w ∉ U := fun hU => (Finset.mem_filter.mp hwW).2.2 (Finset.mem_filter.mp hU).2
    simp only [val, if_neg hne, dif_neg hnotU, dif_pos hwW]
    have hpi : parentIdx w hwW = i := hparentIdx_of_ch i w hw
    generalize_proofs hpf
    revert hpf
    rw [hpi]
    intro hpf
    rfl
  have hlt : ∀ v : V, val v < 2 * n + 1 := by
    intro v
    by_cases hvc : v = c
    · subst hvc; rw [hval_c]; omega
    · by_cases hvU : v ∈ U
      · let i := eU ⟨v, hvU⟩
        have hv_eq : v = uOf i := by
          dsimp [uOf, i]
          exact (congrArg Subtype.val (eU.symm_apply_apply ⟨v, hvU⟩)).symm
        rw [hv_eq, hval_U]
        have := i.isLt
        omega
      · have hvW : v ∈ W := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, fun hadj => hvU ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        let i := parentIdx v hvW
        have hchv : v ∈ ch i := hmem_ch v hvW
        rw [hval_W i v hchv]
        have hjlt : ((ch i).equivFin ⟨v, hchv⟩).val < d i := ((ch i).equivFin ⟨v, hchv⟩).isLt
        have hDstep : D i.val + d i = D (i.val + 1) := (prefix_sum_succ d i).symm
        have hDle : D (i.val + 1) ≤ D k := prefix_sum_mono d (by omega)
        have hilt : i.val < k := i.isLt
        omega
  have hinj : Function.Injective val := by
    intro v₁ v₂ hveq
    have hclass (v : V) : v = c ∨ v ∈ U ∨ v ∈ W := by
      by_cases h1 : v = c
      · exact Or.inl h1
      · by_cases h2 : v ∈ U
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1,
            fun ha => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)⟩))
    have hrange_U (v : V) (hv : v ∈ U) : 1 ≤ val v ∧ val v ≤ k := by
      let i := eU ⟨v, hv⟩
      have hv_eq : v = uOf i := (congrArg Subtype.val (eU.symm_apply_apply ⟨v, hv⟩)).symm
      rw [hv_eq, hval_U]
      exact ⟨by omega, i.isLt⟩
    have hrange_W (v : V) (hv : v ∈ W) : k + 2 ≤ val v := by
      let i := parentIdx v hv
      rw [hval_W i v (hmem_ch v hv)]
      omega
    rcases hclass v₁ with rfl | h1U | h1W <;> rcases hclass v₂ with rfl | h2U | h2W
    · rfl
    · have := hrange_U v₂ h2U; rw [hval_c] at hveq; omega
    · have := hrange_W v₂ h2W; rw [hval_c] at hveq; omega
    · have := hrange_U v₁ h1U; rw [hval_c] at hveq; omega
    · have h1ne : v₁ ≠ c := (Finset.mem_filter.mp h1U).2.ne'
      have h2ne : v₂ ≠ c := (Finset.mem_filter.mp h2U).2.ne'
      simp only [val, if_neg h1ne, if_neg h2ne, dif_pos h1U, dif_pos h2U] at hveq
      have hfin : eU ⟨v₁, h1U⟩ = eU ⟨v₂, h2U⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (eU.injective hfin)
    · have := hrange_U v₁ h1U; have := hrange_W v₂ h2W; omega
    · have := hrange_W v₁ h1W; rw [hval_c] at hveq; omega
    · have := hrange_W v₁ h1W; have := hrange_U v₂ h2U; omega
    · let i₁ := parentIdx v₁ h1W
      let i₂ := parentIdx v₂ h2W
      have hc₁ : v₁ ∈ ch i₁ := hmem_ch v₁ h1W
      have hc₂ : v₂ ∈ ch i₂ := hmem_ch v₂ h2W
      rw [hval_W i₁ v₁ hc₁, hval_W i₂ v₂ hc₂] at hveq
      have hj₁ : ((ch i₁).equivFin ⟨v₁, hc₁⟩).val < d i₁ := ((ch i₁).equivFin ⟨v₁, hc₁⟩).isLt
      have hj₂ : ((ch i₂).equivFin ⟨v₂, hc₂⟩).val < d i₂ := ((ch i₂).equivFin ⟨v₂, hc₂⟩).isLt
      have hi_eq : i₁ = i₂ := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have h1 : D i₁.val + d i₁ = D (i₁.val + 1) := (prefix_sum_succ d i₁).symm
          have h2 : D (i₁.val + 1) ≤ D i₂.val := prefix_sum_mono d (by omega)
          omega
        · have h1 : D i₂.val + d i₂ = D (i₂.val + 1) := (prefix_sum_succ d i₂).symm
          have h2 : D (i₂.val + 1) ≤ D i₁.val := prefix_sum_mono d (by omega)
          omega
      have hc₂' : v₂ ∈ ch i₁ := hi_eq ▸ hc₂
      have hsub_gen : ∀ {a b : Fin k}, a = b → ∀ (ha : v₂ ∈ ch a) (hb : v₂ ∈ ch b),
          ((ch a).equivFin ⟨v₂, ha⟩).val = ((ch b).equivFin ⟨v₂, hb⟩).val := by
        rintro a _ rfl _ _
        rfl
      have hsub := hsub_gen hi_eq.symm hc₂ hc₂'
      have hival : i₁.val = i₂.val := congrArg Fin.val hi_eq
      have hj_eq : ((ch i₁).equivFin ⟨v₁, hc₁⟩).val = ((ch i₁).equivFin ⟨v₂, hc₂'⟩).val := by
        rw [hsub, hival] at hveq
        omega
      exact congrArg Subtype.val ((ch i₁).equivFin.injective (Fin.ext hj_eq))
  apply rho_of_nat_labels T n val hlt hinj
  intro L hL1 hLn
  by_cases hLk : L ≤ k
  · let i : Fin k := ⟨L - 1, by omega⟩
    refine ⟨c, uOf i, huOf_adj i, ?_⟩
    rw [hval_c, hval_U]
    simp [i]
    omega
  · let t : ℕ := L - k - 1
    have ht_lt : t < D k := by omega
    obtain ⟨i, _, hlo, hhi⟩ := exists_prefix_bin d k le_rfl t ht_lt
    have hlo' : D i.val ≤ t := hlo
    have hhi' : t < D i.val + (ch i).card := hhi
    let j : ℕ := t - D i.val
    have hj_lt : j < (ch i).card := by omega
    let wSub : ↥(ch i) := (ch i).equivFin.symm ⟨j, hj_lt⟩
    refine ⟨uOf i, wSub.1, (Finset.mem_filter.mp wSub.2).2, ?_⟩
    rw [hval_U i, hval_W i wSub.1 wSub.2]
    have hidx : ((ch i).equivFin wSub).val = j := by
      dsimp [wSub]
      rw [Equiv.apply_symm_apply]
    rw [hidx]
    omega

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R2_H2_R1.H1 := by
  intro V _ T hT n hn _ _ hrad
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨c, hc⟩ := hrad
  exact radius_two_rho T hT n hn c hc
