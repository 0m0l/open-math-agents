-- Dedicated in honour of Brigid Hemingway - I'm sorry for not getting you the A* in maths GCSE. I hope this makes up for it.
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2

open SimpleGraph Finset
open scoped Classical

private def Fits (C : SimpleGraph (Fin 19)) : Prop :=
  ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
    ¬ C.Adj (f i) (f j)

private def A : Finset (Fin 19) := Finset.univ.filter (fun i : Fin 19 => i.val < 6)
private def U : Finset (Fin 19) := Aᶜ

private lemma A_card : A.card = 6 := rfl

private lemma hNA_lem (C : SimpleGraph (Fin 19))
    (hInd : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (hAInd : ∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ C.Adj i j) :
    ∀ x ∈ U, 1 ≤ (A.filter (C.Adj x)).card := by
  intro x hx
  by_contra h
  rw [not_le] at h
  have h0 : (A.filter (C.Adj x)).card = 0 := by omega
  have hEmpty : A.filter (C.Adj x) = ∅ := Finset.card_eq_zero.mp h0
  have hNoAdj : ∀ a ∈ A, ¬ C.Adj x a := by
    intro a ha
    have : a ∉ A.filter (C.Adj x) := by simp [hEmpty]
    simpa [ha] using this
  let I := insert x A
  have hIcard : I.card = 7 := by
    rw [Finset.card_insert_of_notMem, A_card]
    exact Finset.mem_compl.mp hx
  have hIIndep : C.IsIndepSet (I : Set (Fin 19)) := by
    intro u hu v hv _ hAdj
    simp only [I, Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact C.loopless.irrefl _ hAdj
    · exact hNoAdj v hv hAdj
    · exact hNoAdj u hu hAdj.symm
    · exact hAInd u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 hAdj
  exact hInd I hIcard hIIndep

private def sketch_allowed (i j : Fin 5) : Bool :=
  if i == 0 then j < 4
  else if i == 1 then j < 4
  else if i == 2 then j == 3
  else if i == 3 then j == 1
  else if i == 4 then j == 4
  else false

private def f_inv (x : Fin 10) : Sum (Fin 5) (Fin 5) :=
  match x.val with
  | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1 | 3 => Sum.inl 1 | 4 => Sum.inr 2
  | 5 => Sum.inr 3 | 6 => Sum.inl 2 | 7 => Sum.inl 3 | 8 => Sum.inl 4 | _ => Sum.inr 4

private lemma f_inv_inj : ∀ x y : Fin 10, f_inv x = f_inv y → x = y := by decide

private lemma f_inv_mask_lr : ∀ x y : Fin 10, ∀ i j : Fin 5,
    x < y → f_inv x = Sum.inl i → f_inv y = Sum.inr j →
    (618970019714747783169716278 : ℕ).testBit (x.val * 10 + y.val) = false →
    sketch_allowed i j = false := by decide

private lemma f_inv_mask_rl : ∀ x y : Fin 10, ∀ i j : Fin 5,
    x < y → f_inv x = Sum.inr j → f_inv y = Sum.inl i →
    (618970019714747783169716278 : ℕ).testBit (x.val * 10 + y.val) = false →
    sketch_allowed i j = false := by decide

private def f_map (gP gQ : Fin 5 → Fin 19) (x : Fin 10) : Fin 19 :=
  match f_inv x with
  | Sum.inl i => gP i
  | Sum.inr j => gQ j

private lemma indep_apply {C : SimpleGraph (Fin 19)} {P : Finset (Fin 19)} (hInd : C.IsIndepSet (P : Set (Fin 19)))
    {x y : Fin 19} (hx : x ∈ P) (hy : y ∈ P) : ¬ C.Adj x y := fun h => hInd hx hy h.ne h

private lemma build_f {C : SimpleGraph (Fin 19)} {P Q : Finset (Fin 19)}
    (hDisj : Disjoint P Q) (hIndP : C.IsIndepSet (P : Set (Fin 19))) (hIndQ : C.IsIndepSet (Q : Set (Fin 19)))
    (gP gQ : Fin 5 → Fin 19)
    (hgP_mem : ∀ i, gP i ∈ P) (hgQ_mem : ∀ i, gQ i ∈ Q)
    (hgP_inj : Function.Injective gP) (hgQ_inj : Function.Injective gQ)
    (h_edges : ∀ i j : Fin 5, C.Adj (gP i) (gQ j) → sketch_allowed i j = true) :
    Fits C := by
  let f : Fin 10 ↪ Fin 19 := ⟨f_map gP gQ, by
    intro x y hxy
    simp only [f_map] at hxy
    rcases hx : f_inv x with i | j <;> rcases hy : f_inv y with i' | j'
    · rw [hx, hy] at hxy; dsimp only at hxy
      exact f_inv_inj x y (by rw [hx, hy, hgP_inj hxy])
    · rw [hx, hy] at hxy; dsimp only at hxy
      exact False.elim (Finset.disjoint_left.mp hDisj (hgP_mem i) (hxy ▸ hgQ_mem j'))
    · rw [hx, hy] at hxy; dsimp only at hxy
      exact False.elim (Finset.disjoint_left.mp hDisj (hgP_mem i') (hxy.symm ▸ hgQ_mem j))
    · rw [hx, hy] at hxy; dsimp only at hxy
      exact f_inv_inj x y (by rw [hx, hy, hgQ_inj hxy])
  ⟩
  refine ⟨f, ?_⟩
  intro x y hxy hmask hadj
  change C.Adj (f_map gP gQ x) (f_map gP gQ y) at hadj
  simp only [f_map] at hadj
  rcases hx : f_inv x with i | j <;> rcases hy : f_inv y with i' | j'
  · rw [hx, hy] at hadj; dsimp only at hadj
    exact indep_apply hIndP (hgP_mem i) (hgP_mem i') hadj
  · rw [hx, hy] at hadj; dsimp only at hadj
    have h1 := h_edges i j' hadj
    have h2 := f_inv_mask_lr x y i j' hxy hx hy hmask
    rw [h2] at h1; exact Bool.false_ne_true h1
  · rw [hx, hy] at hadj; dsimp only at hadj
    have h1 := h_edges i' j hadj.symm
    have h2 := f_inv_mask_rl x y i' j hxy hx hy hmask
    rw [h2] at h1; exact Bool.false_ne_true h1
  · rw [hx, hy] at hadj; dsimp only at hadj
    exact indep_apply hIndQ (hgQ_mem j) (hgQ_mem j') hadj

private lemma matching_bijection (adj : Fin 5 → Fin 5 → Bool) :
    ∀ k (P' Q' : Finset (Fin 5)), P'.card = k → Q'.card = k →
      (∀ i ∈ P', (Q'.filter fun j => adj i j = true).card ≤ 1) →
      (∀ j ∈ Q', (P'.filter fun i => adj i j = true).card ≤ 1) →
      ∃ (u : Fin k → Fin 5) (v : Fin k → Fin 5),
        Function.Injective u ∧ Function.Injective v ∧
        (∀ a, u a ∈ P') ∧ (∀ a, v a ∈ Q') ∧
        (∀ a b, adj (u a) (v b) = true → a = b) := by
  intro k
  induction k with
  | zero =>
    intro P' Q' _ _ _ _
    exact ⟨Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ k ih =>
    intro P' Q' hP' hQ' hdegP hdegQ
    by_cases hedge : ∃ i ∈ P', ∃ j ∈ Q', adj i j = true
    · rcases hedge with ⟨i, hi, j, hj, hij⟩
      have hP'e : (P'.erase i).card = k := by rw [Finset.card_erase_of_mem hi, hP']; omega
      have hQ'e : (Q'.erase j).card = k := by rw [Finset.card_erase_of_mem hj, hQ']; omega
      have hdegPe : ∀ i' ∈ P'.erase i, ((Q'.erase j).filter fun j' => adj i' j' = true).card ≤ 1 := fun i' hi' =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset j Q'))).trans
          (hdegP i' (Finset.mem_of_mem_erase hi'))
      have hdegQe : ∀ j' ∈ Q'.erase j, ((P'.erase i).filter fun i' => adj i' j' = true).card ≤ 1 := fun j' hj' =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset i P'))).trans
          (hdegQ j' (Finset.mem_of_mem_erase hj'))
      rcases ih (P'.erase i) (Q'.erase j) hP'e hQ'e hdegPe hdegQe with ⟨u, v, hu_inj, hv_inj, hu_mem, hv_mem, huv⟩
      let u' : Fin (k + 1) → Fin 5 := Fin.snoc u i
      let v' : Fin (k + 1) → Fin 5 := Fin.snoc v j
      have hu'_mem : ∀ a, u' a ∈ P' := Fin.lastCases (by simp [u', hi]) (fun a => by
        simp [u']; exact Finset.mem_of_mem_erase (hu_mem a))
      have hv'_mem : ∀ a, v' a ∈ Q' := Fin.lastCases (by simp [v', hj]) (fun a => by
        simp [v']; exact Finset.mem_of_mem_erase (hv_mem a))
      have hu'_inj : Function.Injective u' := by
        intro a b
        refine Fin.lastCases ?_ (fun a => ?_) a
        · refine Fin.lastCases (fun _ => rfl) (fun b hab => ?_) b
          simp [u'] at hab
          exact False.elim ((Finset.mem_erase.mp (hu_mem b)).1 hab.symm)
        · refine Fin.lastCases (fun hab => ?_) (fun b hab => ?_) b
          · simp [u'] at hab
            exact False.elim ((Finset.mem_erase.mp (hu_mem a)).1 hab)
          · simp [u'] at hab
            exact congrArg Fin.castSucc (hu_inj hab)
      have hv'_inj : Function.Injective v' := by
        intro a b
        refine Fin.lastCases ?_ (fun a => ?_) a
        · refine Fin.lastCases (fun _ => rfl) (fun b hab => ?_) b
          simp [v'] at hab
          exact False.elim ((Finset.mem_erase.mp (hv_mem b)).1 hab.symm)
        · refine Fin.lastCases (fun hab => ?_) (fun b hab => ?_) b
          · simp [v'] at hab
            exact False.elim ((Finset.mem_erase.mp (hv_mem a)).1 hab)
          · simp [v'] at hab
            exact congrArg Fin.castSucc (hv_inj hab)
      have huv' : ∀ a b, adj (u' a) (v' b) = true → a = b := by
        intro a b
        refine Fin.lastCases ?_ (fun a => ?_) a
        · refine Fin.lastCases (fun _ => rfl) (fun b hab => ?_) b
          simp [u', v'] at hab
          have h1 : j ∈ Q'.filter (fun x => adj i x = true) := Finset.mem_filter.mpr ⟨hj, hij⟩
          have h2 : v b ∈ Q'.filter (fun x => adj i x = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hv_mem b), hab⟩
          have heq : v b = j := Finset.card_le_one.mp (hdegP i hi) (v b) h2 j h1
          exact False.elim ((Finset.mem_erase.mp (hv_mem b)).1 heq)
        · refine Fin.lastCases (fun hab => ?_) (fun b hab => ?_) b
          · simp [u', v'] at hab
            have h1 : i ∈ P'.filter (fun x => adj x j = true) := Finset.mem_filter.mpr ⟨hi, hij⟩
            have h2 : u a ∈ P'.filter (fun x => adj x j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hu_mem a), hab⟩
            have heq : u a = i := Finset.card_le_one.mp (hdegQ j hj) (u a) h2 i h1
            exact False.elim ((Finset.mem_erase.mp (hu_mem a)).1 heq)
          · simp [u', v'] at hab
            exact congrArg Fin.castSucc (huv a b hab)
      exact ⟨u', v', hu'_inj, hv'_inj, hu'_mem, hv'_mem, huv'⟩
    · push Not at hedge
      let eP : Fin (k + 1) ≃ P' := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hP'])
      let eQ : Fin (k + 1) ≃ Q' := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hQ'])
      refine ⟨fun a => (eP a).val, fun b => (eQ b).val,
        Subtype.val_injective.comp eP.injective, Subtype.val_injective.comp eQ.injective,
        fun a => (eP a).prop, fun b => (eQ b).prop, ?_⟩
      intro a b hab
      have hne := hedge (eP a).val (eP a).prop (eQ b).val (eQ b).prop
      rw [hab] at hne
      exact False.elim (hne rfl)

private lemma deg_bounds (adj : Fin 5 → Fin 5 → Bool)
    (hsum : ∑ i : Fin 5, (Finset.univ.filter fun j : Fin 5 => adj i j = true).card ≤ 5)
    (hzero : (Finset.univ.filter fun i : Fin 5 => (Finset.univ.filter fun j : Fin 5 => adj i j = true).card = 0).card ≤ 1) :
    (∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 => adj i j = true).card ≤ 2) ∧
    (∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ →
      (Finset.univ.filter fun j : Fin 5 => adj i₁ j = true).card = 2 →
      (Finset.univ.filter fun j : Fin 5 => adj i₂ j = true).card = 2 → False) := by
  let d : Fin 5 → ℕ := fun i => (Finset.univ.filter fun j : Fin 5 => adj i j = true).card
  have hpos : 4 ≤ (Finset.univ.filter fun i : Fin 5 => 1 ≤ d i).card := by
    have hcomp : (Finset.univ.filter fun i : Fin 5 => d i = 0).card +
        (Finset.univ.filter fun i : Fin 5 => 1 ≤ d i).card = 5 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5))) (p := fun i => d i = 0)
      have h5 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
      rw [h5] at this
      have heq : (Finset.univ.filter fun i : Fin 5 => ¬ d i = 0) =
          Finset.univ.filter fun i : Fin 5 => 1 ≤ d i := by
        ext i; simp; omega
      rw [heq] at this; exact this
    have hzero' : (Finset.univ.filter fun i : Fin 5 => d i = 0).card ≤ 1 := hzero
    omega
  constructor
  · intro i
    by_contra hgt
    have hi3 : 3 ≤ d i := by change ¬ d i ≤ 2 at hgt; omega
    let S := (Finset.univ.filter fun x : Fin 5 => 1 ≤ d x).erase i
    have hScard : 3 ≤ S.card := by
      dsimp only [S]
      by_cases hm : i ∈ Finset.univ.filter (fun x : Fin 5 => 1 ≤ d x)
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    have hSsum : 3 ≤ ∑ x ∈ S, d x := by
      calc 3 ≤ S.card := hScard
        _ = ∑ _x ∈ S, 1 := by simp
        _ ≤ ∑ x ∈ S, d x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
    have hle : d i + ∑ x ∈ S, d x ≤ ∑ x : Fin 5, d x := by
      rw [← Finset.sum_insert (Finset.notMem_erase i _)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hsum' : ∑ x : Fin 5, d x ≤ 5 := hsum
    omega
  · intro i₁ i₂ hne h1 h2
    let S := ((Finset.univ.filter fun x : Fin 5 => 1 ≤ d x).erase i₁).erase i₂
    have hScard : 2 ≤ S.card := by
      have h1' : (Finset.univ.filter fun x : Fin 5 => 1 ≤ d x).card - 1 ≤
          ((Finset.univ.filter fun x : Fin 5 => 1 ≤ d x).erase i₁).card := by
        by_cases hm : i₁ ∈ Finset.univ.filter (fun x : Fin 5 => 1 ≤ d x)
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      have h2' : ((Finset.univ.filter fun x : Fin 5 => 1 ≤ d x).erase i₁).card - 1 ≤ S.card := by
        dsimp only [S]
        by_cases hm : i₂ ∈ (Finset.univ.filter fun x : Fin 5 => 1 ≤ d x).erase i₁
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      omega
    have hSsum : 2 ≤ ∑ x ∈ S, d x := by
      calc 2 ≤ S.card := hScard
        _ = ∑ _x ∈ S, 1 := by simp
        _ ≤ ∑ x ∈ S, d x := Finset.sum_le_sum fun x hx =>
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).2
    have hi2not : i₂ ∉ S := Finset.notMem_erase _ _
    have hi1not : i₁ ∉ insert i₂ S := by
      rw [Finset.mem_insert]; push Not
      exact ⟨hne, fun h => (Finset.notMem_erase i₁ _) (Finset.mem_of_mem_erase h)⟩
    have hle : d i₁ + d i₂ + ∑ x ∈ S, d x ≤ ∑ x : Fin 5, d x := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := insert i₁ (insert i₂ S)) (f := d) (fun _ => Nat.zero_le _)
      rw [Finset.sum_insert hi1not, Finset.sum_insert hi2not] at this
      omega
    have h1' : d i₁ = 2 := h1
    have h2' : d i₂ = 2 := h2
    have hsum' : ∑ x : Fin 5, d x ≤ 5 := hsum
    omega

private lemma exists_embedding_of_small_bip (adj : Fin 5 → Fin 5 → Bool)
    (hcard : (Finset.univ.filter fun e : Fin 5 × Fin 5 => adj e.1 e.2 = true).card ≤ 5)
    (hzeroP : (Finset.univ.filter fun i : Fin 5 => (Finset.univ.filter fun j : Fin 5 => adj i j = true).card = 0).card ≤ 1)
    (hzeroQ : (Finset.univ.filter fun j : Fin 5 => (Finset.univ.filter fun i : Fin 5 => adj i j = true).card = 0).card ≤ 1) :
    ∃ (p q : Fin 5 → Fin 5), Function.Injective p ∧ Function.Injective q ∧
      ∀ a b : Fin 5, adj (p a) (q b) = true → sketch_allowed a b = true := by
  let dP : Fin 5 → ℕ := fun i => (Finset.univ.filter fun j : Fin 5 => adj i j = true).card
  let dQ : Fin 5 → ℕ := fun j => (Finset.univ.filter fun i : Fin 5 => adj i j = true).card
  have hsumP : ∑ i : Fin 5, dP i ≤ 5 := by
    have heq : (Finset.univ.filter fun e : Fin 5 × Fin 5 => adj e.1 e.2 = true).card = ∑ i : Fin 5, dP i := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (∑ y, if adj i y = true then 1 else 0) = (Finset.univ.filter fun j : Fin 5 => adj i j = true).card
      rw [Finset.card_filter]
    omega
  have hsumQ : ∑ j : Fin 5, dQ j ≤ 5 := by
    have heq : (Finset.univ.filter fun e : Fin 5 × Fin 5 => adj e.1 e.2 = true).card = ∑ j : Fin 5, dQ j := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ x, if adj x j = true then 1 else 0) = (Finset.univ.filter fun i : Fin 5 => adj i j = true).card
      rw [Finset.card_filter]
    omega
  obtain ⟨hdP_le, hdP_uniq⟩ := deg_bounds adj hsumP hzeroP
  obtain ⟨hdQ_le, hdQ_uniq⟩ := deg_bounds (fun j i => adj i j) hsumQ hzeroQ
  have h_uniqP : ∀ i0, dP i0 = 2 → ∀ i, i ≠ i0 → dP i ≤ 1 := fun i0 h0 i hne => by
    have hle2 : dP i ≤ 2 := hdP_le i
    by_contra h
    have h2 : dP i = 2 := by omega
    exact hdP_uniq i i0 hne h2 h0
  have h_uniqQ : ∀ j0, dQ j0 = 2 → ∀ j, j ≠ j0 → dQ j ≤ 1 := fun j0 h0 j hne => by
    have hle2 : dQ j ≤ 2 := hdQ_le j
    by_contra h
    have h2 : dQ j = 2 := by omega
    exact hdQ_uniq j j0 hne h2 h0
  by_cases hP2 : ∃ i0 : Fin 5, dP i0 = 2
  · rcases hP2 with ⟨i0, hi0⟩
    by_cases hQ2 : ∃ j0 : Fin 5, dQ j0 = 2
    · rcases hQ2 with ⟨j0, hj0⟩
      by_cases hij : adj i0 j0 = true
      · -- Case 1a: degP i0 = 2, degQ j0 = 2, adj i0 j0 = true
        have hj1_ex : ∃ j1, j1 ≠ j0 ∧ adj i0 j1 = true := by
          have hmem : j0 ∈ Finset.univ.filter (fun j => adj i0 j = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
          have h1 : ((Finset.univ.filter (fun j => adj i0 j = true)).erase j0).card = 1 := by
            rw [Finset.card_erase_of_mem hmem]; change dP i0 - 1 = 1; rw [hi0]
          obtain ⟨j1, hj1⟩ := Finset.card_pos.mp (by rw [h1]; decide)
          exact ⟨j1, (Finset.mem_erase.mp hj1).1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj1)).2⟩
        rcases hj1_ex with ⟨j1, hj1_ne, hij1⟩
        have hi1_ex : ∃ i1, i1 ≠ i0 ∧ adj i1 j0 = true := by
          have hmem : i0 ∈ Finset.univ.filter (fun i => adj i j0 = true) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
          have h1 : ((Finset.univ.filter (fun i => adj i j0 = true)).erase i0).card = 1 := by
            rw [Finset.card_erase_of_mem hmem]; change dQ j0 - 1 = 1; rw [hj0]
          obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by rw [h1]; decide)
          exact ⟨i1, (Finset.mem_erase.mp hi1).1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi1)).2⟩
        rcases hi1_ex with ⟨i1, hi1_ne, hi1j0⟩
        let P' := (Finset.univ.erase i0).erase i1
        let Q' := (Finset.univ.erase j0).erase j1
        have hP'c : P'.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi1_ne, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hQ'c : Q'.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj1_ne, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hP'd : ∀ i ∈ P', (Q'.filter fun j => adj i j = true).card ≤ 1 := fun i hi =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
            (h_uniqP i0 hi0 i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1)
        have hQ'd : ∀ j ∈ Q', (P'.filter fun i => adj i j = true).card ≤ 1 := fun j hj =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
            (h_uniqQ j0 hj0 j (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1)
        rcases matching_bijection adj 3 P' Q' hP'c hQ'c hP'd hQ'd with ⟨u, v, hu_inj, hv_inj, hu_mem, hv_mem, huv⟩
        let p : Fin 5 → Fin 5 := ![i0, u 0, i1, u 1, u 2]
        let q : Fin 5 → Fin 5 := ![j1, v 1, v 0, j0, v 2]
        have hu_ne0 : ∀ k, u k ≠ i0 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hu_mem k))).1
        have hu_ne1 : ∀ k, u k ≠ i1 := fun k => (Finset.mem_erase.mp (hu_mem k)).1
        have hv_ne0 : ∀ k, v k ≠ j0 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hv_mem k))).1
        have hv_ne1 : ∀ k, v k ≠ j1 := fun k => (Finset.mem_erase.mp (hv_mem k)).1
        have h_i0_only : ∀ j, adj i0 j = true → j = j0 ∨ j = j1 := by
          intro j hj
          by_contra h; push Not at h
          have hsub : ({j, j0, j1} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun x => adj i0 x = true) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hc3 : ({j, j0, j1} : Finset (Fin 5)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_insert_of_notMem (by simp [hj1_ne.symm]), Finset.card_singleton]
          have hle3 : 3 ≤ (Finset.univ.filter (fun x => adj i0 x = true)).card := hc3 ▸ Finset.card_le_card hsub; change 3 ≤ dP i0 at hle3; omega
        have h_j0_only : ∀ i, adj i j0 = true → i = i0 ∨ i = i1 := by
          intro i hi
          by_contra h; push Not at h
          have hsub : ({i, i0, i1} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun x => adj x j0 = true) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hc3 : ({i, i0, i1} : Finset (Fin 5)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_insert_of_notMem (by simp [hi1_ne.symm]), Finset.card_singleton]
          have hle3 : 3 ≤ (Finset.univ.filter (fun x => adj x j0 = true)).card := hc3 ▸ Finset.card_le_card hsub; change 3 ≤ dQ j0 at hle3; omega
        have h_i1_only : ∀ j, adj i1 j = true → j = j0 := fun j hj =>
          Finset.card_le_one.mp (h_uniqP i0 hi0 i1 hi1_ne) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1j0⟩)
        have h_j1_only : ∀ i, adj i j1 = true → i = i0 := fun i hi =>
          Finset.card_le_one.mp (h_uniqQ j0 hj0 j1 hj1_ne) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1⟩)
        refine ⟨p, q, ?_, ?_, ?_⟩
        · intro a b hab; revert hab
          fin_cases a <;> fin_cases b <;> simp [p] <;> intro h <;>
          first | rfl | exact False.elim (hi1_ne h.symm) | exact False.elim (hi1_ne h)
                | exact False.elim (hu_ne0 _ h) | exact False.elim (hu_ne0 _ h.symm)
                | exact False.elim (hu_ne1 _ h) | exact False.elim (hu_ne1 _ h.symm)
                | (have := hu_inj h; revert this; decide)
        · intro a b hab; revert hab
          fin_cases a <;> fin_cases b <;> simp [q] <;> intro h <;>
          first | rfl | exact False.elim (hj1_ne h.symm) | exact False.elim (hj1_ne h)
                | exact False.elim (hv_ne0 _ h) | exact False.elim (hv_ne0 _ h.symm)
                | exact False.elim (hv_ne1 _ h) | exact False.elim (hv_ne1 _ h.symm)
                | (have := hv_inj h; revert this; decide)
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp [p, q, sketch_allowed] at hab ⊢
          all_goals
            first
            | (have := h_i1_only _ hab; exact False.elim (hv_ne0 _ this))
            | (have := h_i1_only _ hab; exact False.elim (hj1_ne this))
            | (have := h_j1_only _ hab; exact False.elim (hu_ne0 _ this))
            | (have := h_j0_only _ hab; rcases this with h | h; exact False.elim (hu_ne0 _ h); exact False.elim (hu_ne1 _ h))
            | (have := h_i0_only _ hab; rcases this with h | h; exact False.elim (hv_ne0 _ h); exact False.elim (hv_ne1 _ h))
            | (have := huv _ _ hab; revert this; decide)
      · -- Case 1b: degP i0 = 2, degQ j0 = 2, adj i0 j0 = false
        obtain ⟨j1, hj1m, j2, hj2m, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < dP i0)
        have hij1 : adj i0 j1 = true := (Finset.mem_filter.mp hj1m).2
        have hij2 : adj i0 j2 = true := (Finset.mem_filter.mp hj2m).2
        have hj1_ne0 : j1 ≠ j0 := fun h => by subst h; exact hij hij1
        have hj2_ne0 : j2 ≠ j0 := fun h => by subst h; exact hij hij2
        obtain ⟨i1, hi1m, i2, hi2m, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < dQ j0)
        have hi1j0 : adj i1 j0 = true := (Finset.mem_filter.mp hi1m).2
        have hi2j0 : adj i2 j0 = true := (Finset.mem_filter.mp hi2m).2
        have hi1_ne0 : i1 ≠ i0 := fun h => by subst h; exact hij hi1j0
        have hi2_ne0 : i2 ≠ i0 := fun h => by subst h; exact hij hi2j0
        let P' := ((Finset.univ.erase i0).erase i1).erase i2
        let Q' := ((Finset.univ.erase j0).erase j1).erase j2
        have hP'c : P'.card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_erase.mpr ⟨hi2_ne0, Finset.mem_univ _⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi1_ne0, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hQ'c : Q'.card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_erase.mpr ⟨hj2_ne0, Finset.mem_univ _⟩⟩),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj1_ne0, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hP'd : ∀ i ∈ P', (Q'.filter fun j => adj i j = true).card ≤ 1 := fun i hi =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
            (h_uniqP i0 hi0 i (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).1)
        have hQ'd : ∀ j ∈ Q', (P'.filter fun i => adj i j = true).card ≤ 1 := fun j hj =>
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
            (h_uniqQ j0 hj0 j (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))).1)
        rcases matching_bijection adj 2 P' Q' hP'c hQ'c hP'd hQ'd with ⟨u, v, hu_inj, hv_inj, hu_mem, hv_mem, huv⟩
        let p : Fin 5 → Fin 5 := ![i0, i1, i2, u 0, u 1]
        let q : Fin 5 → Fin 5 := ![j1, v 0, j2, j0, v 1]
        have hu_ne0 : ∀ k, u k ≠ i0 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hu_mem k)))).1
        have hu_ne1 : ∀ k, u k ≠ i1 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hu_mem k))).1
        have hu_ne2 : ∀ k, u k ≠ i2 := fun k => (Finset.mem_erase.mp (hu_mem k)).1
        have hv_ne0 : ∀ k, v k ≠ j0 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hv_mem k)))).1
        have hv_ne1 : ∀ k, v k ≠ j1 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hv_mem k))).1
        have hv_ne2 : ∀ k, v k ≠ j2 := fun k => (Finset.mem_erase.mp (hv_mem k)).1
        have h_i0_only : ∀ j, adj i0 j = true → j = j1 ∨ j = j2 := by
          intro j hj; by_contra h; push Not at h
          have hsub : ({j, j1, j2} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun x => adj i0 x = true) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hc3 : ({j, j1, j2} : Finset (Fin 5)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_insert_of_notMem (by simp [hj12]), Finset.card_singleton]
          have hle3 : 3 ≤ (Finset.univ.filter (fun x => adj i0 x = true)).card := hc3 ▸ Finset.card_le_card hsub; change 3 ≤ dP i0 at hle3; omega
        have h_j0_only : ∀ i, adj i j0 = true → i = i1 ∨ i = i2 := by
          intro i hi; by_contra h; push Not at h
          have hsub : ({i, i1, i2} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun x => adj x j0 = true) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hc3 : ({i, i1, i2} : Finset (Fin 5)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_insert_of_notMem (by simp [hi12]), Finset.card_singleton]
          have hle3 : 3 ≤ (Finset.univ.filter (fun x => adj x j0 = true)).card := hc3 ▸ Finset.card_le_card hsub; change 3 ≤ dQ j0 at hle3; omega
        have h_i1_only : ∀ j, adj i1 j = true → j = j0 := fun j hj =>
          Finset.card_le_one.mp (h_uniqP i0 hi0 i1 hi1_ne0) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1j0⟩)
        have h_i2_only : ∀ j, adj i2 j = true → j = j0 := fun j hj =>
          Finset.card_le_one.mp (h_uniqP i0 hi0 i2 hi2_ne0) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2j0⟩)
        have h_j1_only : ∀ i, adj i j1 = true → i = i0 := fun i hi =>
          Finset.card_le_one.mp (h_uniqQ j0 hj0 j1 hj1_ne0) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1⟩)
        have h_j2_only : ∀ i, adj i j2 = true → i = i0 := fun i hi =>
          Finset.card_le_one.mp (h_uniqQ j0 hj0 j2 hj2_ne0) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij2⟩)
        refine ⟨p, q, ?_, ?_, ?_⟩
        · intro a b hab; revert hab
          fin_cases a <;> fin_cases b <;> simp [p] <;> intro h <;>
          first | rfl | exact False.elim (hi1_ne0 h) | exact False.elim (hi1_ne0 h.symm)
                | exact False.elim (hi2_ne0 h) | exact False.elim (hi2_ne0 h.symm)
                | exact False.elim (hi12 h) | exact False.elim (hi12 h.symm)
                | exact False.elim (hu_ne0 _ h) | exact False.elim (hu_ne0 _ h.symm)
                | exact False.elim (hu_ne1 _ h) | exact False.elim (hu_ne1 _ h.symm)
                | exact False.elim (hu_ne2 _ h) | exact False.elim (hu_ne2 _ h.symm)
                | (have := hu_inj h; revert this; decide)
        · intro a b hab; revert hab
          fin_cases a <;> fin_cases b <;> simp [q] <;> intro h <;>
          first | rfl | exact False.elim (hj1_ne0 h) | exact False.elim (hj1_ne0 h.symm)
                | exact False.elim (hj2_ne0 h) | exact False.elim (hj2_ne0 h.symm)
                | exact False.elim (hj12 h) | exact False.elim (hj12 h.symm)
                | exact False.elim (hv_ne0 _ h) | exact False.elim (hv_ne0 _ h.symm)
                | exact False.elim (hv_ne1 _ h) | exact False.elim (hv_ne1 _ h.symm)
                | exact False.elim (hv_ne2 _ h) | exact False.elim (hv_ne2 _ h.symm)
                | (have := hv_inj h; revert this; decide)
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp [p, q, sketch_allowed] at hab ⊢
          all_goals
            first
            | (have := h_i0_only _ hab; rcases this with h | h; exact False.elim (hv_ne1 _ h); exact False.elim (hv_ne2 _ h))
            | (have := h_i1_only _ hab; exact False.elim (hv_ne0 _ this))
            | (have := h_i2_only _ hab; exact False.elim (hj1_ne0 this))
            | (have := h_i2_only _ hab; exact False.elim (hj2_ne0 this))
            | (have := h_i2_only _ hab; exact False.elim (hv_ne0 _ this))
            | (have := h_j1_only _ hab; exact False.elim (hu_ne0 _ this))
            | (have := h_j2_only _ hab; exact False.elim (hu_ne0 _ this))
            | (have := h_j0_only _ hab; rcases this with h | h; exact False.elim (hu_ne1 _ h); exact False.elim (hu_ne2 _ h))
            | (have := huv _ _ hab; revert this; decide)
    · -- Case 2: degP i0 = 2, ∀ j, degQ j ≤ 1
      have hQ1 : ∀ j : Fin 5, dQ j ≤ 1 := fun j => by
        have : dQ j ≤ 2 := hdQ_le j; by_contra h; exact hQ2 ⟨j, by omega⟩
      obtain ⟨j1, hj1m, j2, hj2m, hj12⟩ := Finset.one_lt_card.mp (by omega : 1 < dP i0)
      have hij1 : adj i0 j1 = true := (Finset.mem_filter.mp hj1m).2
      have hij2 : adj i0 j2 = true := (Finset.mem_filter.mp hj2m).2
      have hi_iso_ex : ∃ i_iso : Fin 5, i_iso ≠ i0 ∧ dP i_iso = 0 := by
        by_contra hall; push Not at hall
        have hge : ∀ i : Fin 5, i ≠ i0 → 1 ≤ dP i := fun i hne => Nat.pos_of_ne_zero (hall i hne)
        have h6 : 6 ≤ ∑ i : Fin 5, dP i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hi0]
          have h4 : 4 ≤ ∑ i ∈ Finset.univ.erase i0, dP i := by
            calc 4 = (Finset.univ.erase i0).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              _ = ∑ _i ∈ Finset.univ.erase i0, 1 := by simp
              _ ≤ ∑ i ∈ Finset.univ.erase i0, dP i := Finset.sum_le_sum fun i hi => hge i (Finset.mem_erase.mp hi).1
          omega
        omega
      rcases hi_iso_ex with ⟨i_iso, hi_iso_ne, hi_iso0⟩
      let P' := (Finset.univ.erase i0).erase i_iso
      let Q' := (Finset.univ.erase j1).erase j2
      have hP'c : P'.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi_iso_ne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hQ'c : Q'.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hP'd : ∀ i ∈ P', (Q'.filter fun j => adj i j = true).card ≤ 1 := fun i hi =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (h_uniqP i0 hi0 i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1)
      have hQ'd : ∀ j ∈ Q', (P'.filter fun i => adj i j = true).card ≤ 1 := fun j hj =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hQ1 j)
      rcases matching_bijection adj 3 P' Q' hP'c hQ'c hP'd hQ'd with ⟨u, v, hu_inj, hv_inj, hu_mem, hv_mem, huv⟩
      let p : Fin 5 → Fin 5 := ![i0, i_iso, u 0, u 1, u 2]
      let q : Fin 5 → Fin 5 := ![j1, v 1, j2, v 0, v 2]
      have hu_ne0 : ∀ k, u k ≠ i0 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hu_mem k))).1
      have hu_nei : ∀ k, u k ≠ i_iso := fun k => (Finset.mem_erase.mp (hu_mem k)).1
      have hv_ne1 : ∀ k, v k ≠ j1 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hv_mem k))).1
      have hv_ne2 : ∀ k, v k ≠ j2 := fun k => (Finset.mem_erase.mp (hv_mem k)).1
      have h_iso_none : ∀ j, adj i_iso j = true → False := fun j hj => by
        have hpos : 0 < dP i_iso := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        omega
      have h_i0_only : ∀ j, adj i0 j = true → j = j1 ∨ j = j2 := by
        intro j hj; by_contra h; push Not at h
        have hsub : ({j, j1, j2} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun x => adj i0 x = true) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have hc3 : ({j, j1, j2} : Finset (Fin 5)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_insert_of_notMem (by simp [hj12]), Finset.card_singleton]
        have hle3 : 3 ≤ (Finset.univ.filter (fun x => adj i0 x = true)).card := hc3 ▸ Finset.card_le_card hsub; change 3 ≤ dP i0 at hle3; omega
      have h_j1_only : ∀ i, adj i j1 = true → i = i0 := fun i hi =>
        Finset.card_le_one.mp (hQ1 j1) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij1⟩)
      have h_j2_only : ∀ i, adj i j2 = true → i = i0 := fun i hi =>
        Finset.card_le_one.mp (hQ1 j2) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) i0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij2⟩)
      refine ⟨p, q, ?_, ?_, ?_⟩
      · intro a b hab; revert hab
        fin_cases a <;> fin_cases b <;> simp [p] <;> intro h <;>
        first | rfl | exact False.elim (hi_iso_ne h) | exact False.elim (hi_iso_ne h.symm)
              | exact False.elim (hu_ne0 _ h) | exact False.elim (hu_ne0 _ h.symm)
              | exact False.elim (hu_nei _ h) | exact False.elim (hu_nei _ h.symm)
              | (have := hu_inj h; revert this; decide)
      · intro a b hab; revert hab
        fin_cases a <;> fin_cases b <;> simp [q] <;> intro h <;>
        first | rfl | exact False.elim (hj12 h) | exact False.elim (hj12 h.symm)
              | exact False.elim (hv_ne1 _ h) | exact False.elim (hv_ne1 _ h.symm)
              | exact False.elim (hv_ne2 _ h) | exact False.elim (hv_ne2 _ h.symm)
              | (have := hv_inj h; revert this; decide)
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [p, q, sketch_allowed] at hab ⊢
        all_goals
          first
          | exact False.elim (h_iso_none _ hab)
          | (have := h_i0_only _ hab; rcases this with h | h; exact False.elim (hv_ne1 _ h); exact False.elim (hv_ne2 _ h))
          | (have := h_j1_only _ hab; exact False.elim (hu_ne0 _ this))
          | (have := h_j2_only _ hab; exact False.elim (hu_ne0 _ this))
          | (have := huv _ _ hab; revert this; decide)
  · have hP1 : ∀ i : Fin 5, dP i ≤ 1 := fun i => by
      have : dP i ≤ 2 := hdP_le i; by_contra h; exact hP2 ⟨i, by omega⟩
    by_cases hQ2 : ∃ j0 : Fin 5, dQ j0 = 2
    · -- Case 3: ∀ i, degP i ≤ 1, degQ j0 = 2
      rcases hQ2 with ⟨j0, hj0⟩
      obtain ⟨i1, hi1m, i2, hi2m, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < dQ j0)
      have hi1j0 : adj i1 j0 = true := (Finset.mem_filter.mp hi1m).2
      have hi2j0 : adj i2 j0 = true := (Finset.mem_filter.mp hi2m).2
      have hj_iso_ex : ∃ j_iso : Fin 5, j_iso ≠ j0 ∧ dQ j_iso = 0 := by
        by_contra hall; push Not at hall
        have hge : ∀ j : Fin 5, j ≠ j0 → 1 ≤ dQ j := fun j hne => Nat.pos_of_ne_zero (hall j hne)
        have h6 : 6 ≤ ∑ j : Fin 5, dQ j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hj0]
          have h4 : 4 ≤ ∑ j ∈ Finset.univ.erase j0, dQ j := by
            calc 4 = (Finset.univ.erase j0).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              _ = ∑ _j ∈ Finset.univ.erase j0, 1 := by simp
              _ ≤ ∑ j ∈ Finset.univ.erase j0, dQ j := Finset.sum_le_sum fun j hj => hge j (Finset.mem_erase.mp hj).1
          omega
        omega
      rcases hj_iso_ex with ⟨j_iso, hj_iso_ne, hj_iso0⟩
      let P' := (Finset.univ.erase i1).erase i2
      let Q' := (Finset.univ.erase j0).erase j_iso
      have hP'c : P'.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hQ'c : Q'.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj_iso_ne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hP'd : ∀ i ∈ P', (Q'.filter fun j => adj i j = true).card ≤ 1 := fun i _ =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hP1 i)
      have hQ'd : ∀ j ∈ Q', (P'.filter fun i => adj i j = true).card ≤ 1 := fun j hj =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (h_uniqQ j0 hj0 j (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1)
      rcases matching_bijection adj 3 P' Q' hP'c hQ'c hP'd hQ'd with ⟨u, v, hu_inj, hv_inj, hu_mem, hv_mem, huv⟩
      let p : Fin 5 → Fin 5 := ![i1, u 0, i2, u 1, u 2]
      let q : Fin 5 → Fin 5 := ![v 0, v 1, j_iso, j0, v 2]
      have hu_ne1 : ∀ k, u k ≠ i1 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hu_mem k))).1
      have hu_ne2 : ∀ k, u k ≠ i2 := fun k => (Finset.mem_erase.mp (hu_mem k)).1
      have hv_ne0 : ∀ k, v k ≠ j0 := fun k => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hv_mem k))).1
      have hv_nei : ∀ k, v k ≠ j_iso := fun k => (Finset.mem_erase.mp (hv_mem k)).1
      have h_iso_none : ∀ i, adj i j_iso = true → False := fun i hi => by
        have hpos : 0 < dQ j_iso := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        omega
      have h_j0_only : ∀ i, adj i j0 = true → i = i1 ∨ i = i2 := by
        intro i hi; by_contra h; push Not at h
        have hsub : ({i, i1, i2} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun x => adj x j0 = true) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have hc3 : ({i, i1, i2} : Finset (Fin 5)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h.1, h.2]), Finset.card_insert_of_notMem (by simp [hi12]), Finset.card_singleton]
        have hle3 : 3 ≤ (Finset.univ.filter (fun x => adj x j0 = true)).card := hc3 ▸ Finset.card_le_card hsub; change 3 ≤ dQ j0 at hle3; omega
      have h_i1_only : ∀ j, adj i1 j = true → j = j0 := fun j hj =>
        Finset.card_le_one.mp (hP1 i1) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1j0⟩)
      have h_i2_only : ∀ j, adj i2 j = true → j = j0 := fun j hj =>
        Finset.card_le_one.mp (hP1 i2) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2j0⟩)
      refine ⟨p, q, ?_, ?_, ?_⟩
      · intro a b hab; revert hab
        fin_cases a <;> fin_cases b <;> simp [p] <;> intro h <;>
        first | rfl | exact False.elim (hi12 h) | exact False.elim (hi12 h.symm)
              | exact False.elim (hu_ne1 _ h) | exact False.elim (hu_ne1 _ h.symm)
              | exact False.elim (hu_ne2 _ h) | exact False.elim (hu_ne2 _ h.symm)
              | (have := hu_inj h; revert this; decide)
      · intro a b hab; revert hab
        fin_cases a <;> fin_cases b <;> simp [q] <;> intro h <;>
        first | rfl | exact False.elim (hj_iso_ne h) | exact False.elim (hj_iso_ne h.symm)
              | exact False.elim (hv_ne0 _ h) | exact False.elim (hv_ne0 _ h.symm)
              | exact False.elim (hv_nei _ h) | exact False.elim (hv_nei _ h.symm)
              | (have := hv_inj h; revert this; decide)
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [p, q, sketch_allowed] at hab ⊢
        all_goals
          first
          | exact False.elim (h_iso_none _ hab)
          | (have := h_j0_only _ hab; rcases this with h | h; exact False.elim (hu_ne1 _ h); exact False.elim (hu_ne2 _ h))
          | (have := h_i1_only _ hab; exact False.elim (hv_ne0 _ this))
          | (have := h_i2_only _ hab; exact False.elim (hv_ne0 _ this))
          | (have := huv _ _ hab; revert this; decide)
    · -- Case 4: ∀ i, degP i ≤ 1, ∀ j, degQ j ≤ 1
      have hQ1 : ∀ j : Fin 5, dQ j ≤ 1 := fun j => by
        have : dQ j ≤ 2 := hdQ_le j; by_contra h; exact hQ2 ⟨j, by omega⟩
      rcases matching_bijection adj 5 Finset.univ Finset.univ (by decide) (by decide)
        (fun i _ => hP1 i) (fun j _ => hQ1 j) with ⟨u, v, hu_inj, hv_inj, _, _, huv⟩
      let p : Fin 5 → Fin 5 := ![u 0, u 1, u 2, u 3, u 4]
      let q : Fin 5 → Fin 5 := ![v 0, v 3, v 1, v 2, v 4]
      refine ⟨p, q, ?_, ?_, ?_⟩
      · intro a b hab; revert hab
        fin_cases a <;> fin_cases b <;> simp [p] <;> intro h <;>
        first | rfl | (have := hu_inj h; revert this; decide)
      · intro a b hab; revert hab
        fin_cases a <;> fin_cases b <;> simp [q] <;> intro h <;>
        first | rfl | (have := hv_inj h; revert this; decide)
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp [p, q, sketch_allowed] at hab ⊢
        all_goals (have := huv _ _ hab; revert this; decide)

private lemma hBip55_lem (C : SimpleGraph (Fin 19))
    (hInd : ∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (hFits : ¬ Fits C) :
    ∀ P Q : Finset (Fin 19), P.card = 5 → Q.card = 5 → Disjoint P Q →
      C.IsIndepSet (P : Set (Fin 19)) → C.IsIndepSet (Q : Set (Fin 19)) →
      6 ≤ ((P ×ˢ Q).filter (fun e => C.Adj e.1 e.2)).card := by
  intro P Q hP hQ hDisj hPInd hQInd
  by_contra h_card
  have hle5 : ((P ×ˢ Q).filter (fun e => C.Adj e.1 e.2)).card ≤ 5 := by omega
  let eP : Fin 5 ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hP])
  let eQ : Fin 5 ≃ Q := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hQ])
  let adj : Fin 5 → Fin 5 → Bool := fun i j => decide (C.Adj (eP i).val (eQ j).val)
  have hcard' : (Finset.univ.filter fun e : Fin 5 × Fin 5 => adj e.1 e.2 = true).card ≤ 5 := by
    have hbij : (Finset.univ.filter fun e : Fin 5 × Fin 5 => adj e.1 e.2 = true).card =
        ((P ×ˢ Q).filter (fun e => C.Adj e.1 e.2)).card := by
      refine Finset.card_bij (fun e _ => ((eP e.1).val, (eQ e.2).val)) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_product.mpr ⟨(eP e.1).prop, (eQ e.2).prop⟩, ?_⟩
        simpa [adj] using he.2
      · intro e₁ _ e₂ _ h
        exact Prod.ext (eP.injective (Subtype.ext (congrArg Prod.fst h)))
          (eQ.injective (Subtype.ext (congrArg Prod.snd h)))
      · intro ⟨u, v⟩ huv
        rw [Finset.mem_filter, Finset.mem_product] at huv
        refine ⟨(eP.symm ⟨u, huv.1.1⟩, eQ.symm ⟨v, huv.1.2⟩), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp [adj, huv.2]
        · simp
    omega
  have hzeroP : (Finset.univ.filter fun i : Fin 5 => (Finset.univ.filter fun j : Fin 5 => adj i j = true).card = 0).card ≤ 1 := by
    by_contra hgt
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun i : Fin 5 => (Finset.univ.filter fun j : Fin 5 => adj i j = true).card = 0).card)
    have hno1 : ∀ q ∈ Q, ¬ C.Adj (eP i₁).val q := fun q hq hadj => by
      have h0 := (Finset.mem_filter.mp hi₁).2
      have hpos : 0 < (Finset.univ.filter fun j : Fin 5 => adj i₁ j = true).card :=
        Finset.card_pos.mpr ⟨eQ.symm ⟨q, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj, hadj]⟩⟩
      omega
    have hno2 : ∀ q ∈ Q, ¬ C.Adj (eP i₂).val q := fun q hq hadj => by
      have h0 := (Finset.mem_filter.mp hi₂).2
      have hpos : 0 < (Finset.univ.filter fun j : Fin 5 => adj i₂ j = true).card :=
        Finset.card_pos.mpr ⟨eQ.symm ⟨q, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj, hadj]⟩⟩
      omega
    have hne_val : (eP i₁).val ≠ (eP i₂).val := fun h => hne (eP.injective (Subtype.ext h))
    let I := insert (eP i₁).val (insert (eP i₂).val Q)
    have hIcard : I.card = 7 := by
      have h1 : (eP i₂).val ∉ Q := Finset.disjoint_left.mp hDisj (eP i₂).prop
      have h2 : (eP i₁).val ∉ insert (eP i₂).val Q := by
        rw [Finset.mem_insert]; push Not
        exact ⟨hne_val, Finset.disjoint_left.mp hDisj (eP i₁).prop⟩
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hQ]
    have hIind : C.IsIndepSet (I : Set (Fin 19)) := by
      intro u hu v hv hne' hadj
      simp only [I, Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
      · exact C.loopless.irrefl _ hadj
      · exact hPInd (eP i₁).prop (eP i₂).prop hne_val hadj
      · exact hno1 v hv hadj
      · exact hPInd (eP i₂).prop (eP i₁).prop hne_val.symm hadj
      · exact C.loopless.irrefl _ hadj
      · exact hno2 v hv hadj
      · exact hno1 u hu hadj.symm
      · exact hno2 u hu hadj.symm
      · exact hQInd hu hv hne' hadj
    exact hInd I hIcard hIind
  have hzeroQ : (Finset.univ.filter fun j : Fin 5 => (Finset.univ.filter fun i : Fin 5 => adj i j = true).card = 0).card ≤ 1 := by
    by_contra hgt
    obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun j : Fin 5 => (Finset.univ.filter fun i : Fin 5 => adj i j = true).card = 0).card)
    have hno1 : ∀ p ∈ P, ¬ C.Adj p (eQ j₁).val := fun p hp hadj => by
      have h0 := (Finset.mem_filter.mp hj₁).2
      have hpos : 0 < (Finset.univ.filter fun i : Fin 5 => adj i j₁ = true).card :=
        Finset.card_pos.mpr ⟨eP.symm ⟨p, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj, hadj]⟩⟩
      omega
    have hno2 : ∀ p ∈ P, ¬ C.Adj p (eQ j₂).val := fun p hp hadj => by
      have h0 := (Finset.mem_filter.mp hj₂).2
      have hpos : 0 < (Finset.univ.filter fun i : Fin 5 => adj i j₂ = true).card :=
        Finset.card_pos.mpr ⟨eP.symm ⟨p, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [adj, hadj]⟩⟩
      omega
    have hne_val : (eQ j₁).val ≠ (eQ j₂).val := fun h => hne (eQ.injective (Subtype.ext h))
    let I := insert (eQ j₁).val (insert (eQ j₂).val P)
    have hIcard : I.card = 7 := by
      have h1 : (eQ j₂).val ∉ P := Finset.disjoint_right.mp hDisj (eQ j₂).prop
      have h2 : (eQ j₁).val ∉ insert (eQ j₂).val P := by
        rw [Finset.mem_insert]; push Not
        exact ⟨hne_val, Finset.disjoint_right.mp hDisj (eQ j₁).prop⟩
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, hP]
    have hIind : C.IsIndepSet (I : Set (Fin 19)) := by
      intro u hu v hv hne' hadj
      simp only [I, Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
      · exact C.loopless.irrefl _ hadj
      · exact hQInd (eQ j₁).prop (eQ j₂).prop hne_val hadj
      · exact hno1 v hv hadj.symm
      · exact hQInd (eQ j₂).prop (eQ j₁).prop hne_val.symm hadj
      · exact C.loopless.irrefl _ hadj
      · exact hno2 v hv hadj.symm
      · exact hno1 u hu hadj
      · exact hno2 u hu hadj
      · exact hPInd hu hv hne' hadj
    exact hInd I hIcard hIind
  rcases exists_embedding_of_small_bip adj hcard' hzeroP hzeroQ with ⟨p, q, hp_inj, hq_inj, h_sk⟩
  exact hFits (build_f hDisj hPInd hQInd (fun i => (eP (p i)).val) (fun j => (eQ (q j)).val)
    (fun i => (eP (p i)).prop) (fun j => (eQ (q j)).prop)
    (Subtype.val_injective.comp (eP.injective.comp hp_inj))
    (Subtype.val_injective.comp (eQ.injective.comp hq_inj))
    (fun i j hadj => h_sk i j (by simp [adj, hadj])))

def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 6) →
    (∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 6))ᶜ, 1 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 6)).filter (C.Adj x)).card) →
    (∀ P Q : Finset (Fin 19), P.card = 5 → Q.card = 5 → Disjoint P Q → C.IsIndepSet (P : Set (Fin 19)) → C.IsIndepSet (Q : Set (Fin 19)) → 6 ≤ ((P ×ˢ Q).filter (fun e => C.Adj e.1 e.2)).card) →
    (∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 6 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))) →
    (∃ v, C.degree v = 6) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 6) →
    (∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 6))ᶜ, 1 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 6)).filter (C.Adj x)).card) →
    (∀ P Q : Finset (Fin 19), P.card = 5 → Q.card = 5 → Disjoint P Q → C.IsIndepSet (P : Set (Fin 19)) → C.IsIndepSet (Q : Set (Fin 19)) → 6 ≤ ((P ×ˢ Q).filter (fun e => C.Adj e.1 e.2)).card) →
    (∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 6 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))) →
    (∀ v, C.degree v ≤ 5) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 6) →
    (∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    (∀ x ∈ (Finset.univ.filter (fun i : Fin 19 => i.val < 6))ᶜ, 1 ≤ ((Finset.univ.filter (fun i : Fin 19 => i.val < 6)).filter (C.Adj x)).card) →
    (∀ P Q : Finset (Fin 19), P.card = 5 → Q.card = 5 → Disjoint P Q → C.IsIndepSet (P : Set (Fin 19)) → C.IsIndepSet (Q : Set (Fin 19)) → 6 ≤ ((P ×ˢ Q).filter (fun e => C.Adj e.1 e.2)).card) →
    ¬ (∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 6 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 C hClique hDeg hInd hAInd hBInd
  by_cases hFits : Fits C
  · exact hFits
  have hNA : ∀ x ∈ U, 1 ≤ (A.filter (C.Adj x)).card := hNA_lem C hInd hAInd
  have hBip55 := hBip55_lem C hInd hFits
  by_cases hB : ∃ B : Finset (Fin 19), B.card = 5 ∧ (∀ b ∈ B, 6 ≤ b.val) ∧ C.IsIndepSet (B : Set (Fin 19))
  · by_cases hDeg6 : ∃ v, C.degree v = 6
    · exact h1 C hClique hDeg hInd hAInd hBInd hNA hBip55 hB hDeg6
    · have hDeg5 : ∀ v, C.degree v ≤ 5 := fun v => by
        have hv := hDeg v
        have hne : C.degree v ≠ 6 := fun h => hDeg6 ⟨v, h⟩
        omega
      exact h2 C hClique hDeg hInd hAInd hBInd hNA hBip55 hB hDeg5
  · exact h3 C hClique hDeg hInd hAInd hBInd hNA hBip55 hB

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R2
