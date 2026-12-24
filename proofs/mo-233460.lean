import OMAStatements.S_mo_233460

namespace OMA.S_mo_233460_Proof

open OMA.S_mo_233460

private lemma pts_fst_mono {n k : ℕ} (S : Staircase n k) {t₁ t₂ : Fin (n + k + 1)} (h : t₁ ≤ t₂) :
    (S.pts t₁).1.val ≤ (S.pts t₂).1.val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing t₂ with
  | zero =>
    have : t₁ = t₂ := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    have ht : t₁.val + d < n + k := by omega
    let tm : Fin (n + k + 1) := ⟨t₁.val + d, by omega⟩
    have htm : (S.pts t₁).1.val ≤ (S.pts tm).1.val := ih (by change t₁.val ≤ t₁.val + d; omega) rfl
    have hstep := S.step ⟨t₁.val + d, ht⟩
    have hsucc : (⟨t₁.val + d, ht⟩ : Fin (n + k)).succ = t₂ := Fin.ext (by simp; omega)
    have hcast : (⟨t₁.val + d, ht⟩ : Fin (n + k)).castSucc = tm := Fin.ext rfl
    rw [hsucc, hcast] at hstep
    rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma pts_snd_mono {n k : ℕ} (S : Staircase n k) {t₁ t₂ : Fin (n + k + 1)} (h : t₁ ≤ t₂) :
    (S.pts t₁).2.val ≤ (S.pts t₂).2.val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing t₂ with
  | zero =>
    have : t₁ = t₂ := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    have ht : t₁.val + d < n + k := by omega
    let tm : Fin (n + k + 1) := ⟨t₁.val + d, by omega⟩
    have htm : (S.pts t₁).2.val ≤ (S.pts tm).2.val := ih (by change t₁.val ≤ t₁.val + d; omega) rfl
    have hstep := S.step ⟨t₁.val + d, ht⟩
    have hsucc : (⟨t₁.val + d, ht⟩ : Fin (n + k)).succ = t₂ := Fin.ext (by simp; omega)
    have hcast : (⟨t₁.val + d, ht⟩ : Fin (n + k)).castSucc = tm := Fin.ext rfl
    rw [hsucc, hcast] at hstep
    rcases hstep with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma pts_sum {n k : ℕ} (S : Staircase n k) (t : Fin (n + k + 1)) :
    (S.pts t).1.val + (S.pts t).2.val = t.val := by
  rcases t with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (n + k + 1)) = 0 := rfl
    rw [h0, S.start_eq]; rfl
  | succ m ih =>
    have hm' : m < n + k := by omega
    have hprev := ih (by omega)
    have hstep := S.step ⟨m, hm'⟩
    have hsucc : (⟨m, hm'⟩ : Fin (n + k)).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
    have hcast : (⟨m, hm'⟩ : Fin (n + k)).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
    rw [hsucc, hcast] at hstep
    dsimp only at *
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private def xSteps {n k : ℕ} (S : Staircase n k) : Finset (Fin (n + k)) :=
  Finset.univ.filter (fun t : Fin (n + k) => (S.pts t.succ).1.val = (S.pts t.castSucc).1.val + 1)

private lemma pts_fst_eq_card {n k : ℕ} (S : Staircase n k) (m : ℕ) (hm : m < n + k + 1) :
    (S.pts ⟨m, hm⟩).1.val = ((xSteps S).filter (fun t : Fin (n + k) => t.val < m)).card := by
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (n + k + 1)) = 0 := rfl
    rw [h0, S.start_eq]
    simp
  | succ m ih =>
    have hm' : m < n + k := by omega
    have hprev := ih (by omega)
    have hfilt : (xSteps S).filter (fun t : Fin (n + k) => t.val < m + 1) =
        if ⟨m, hm'⟩ ∈ xSteps S then
          insert ⟨m, hm'⟩ ((xSteps S).filter (fun t : Fin (n + k) => t.val < m))
        else
          (xSteps S).filter (fun t : Fin (n + k) => t.val < m) := by
      split_ifs with hmem
      · ext t
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨ht, hlt⟩
          by_cases heq : t.val = m
          · left; exact Fin.ext heq
          · right; exact ⟨ht, by omega⟩
        · rintro (rfl | ⟨ht, hlt⟩)
          · exact ⟨hmem, Nat.lt_succ_self m⟩
          · exact ⟨ht, by omega⟩
      · ext t
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ht, hlt⟩
          refine ⟨ht, ?_⟩
          by_contra hge
          have : t = ⟨m, hm'⟩ := Fin.ext (by dsimp only; omega)
          exact hmem (this ▸ ht)
        · rintro ⟨ht, hlt⟩
          exact ⟨ht, by omega⟩
    rw [hfilt]
    have hstep := S.step ⟨m, hm'⟩
    have hsucc : (⟨m, hm'⟩ : Fin (n + k)).succ = ⟨m + 1, hm⟩ := Fin.ext rfl
    have hcast : (⟨m, hm'⟩ : Fin (n + k)).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
    split_ifs with hmem
    · rw [Finset.card_insert_of_notMem (by simp)]
      simp only [xSteps, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [hsucc, hcast] at hmem
      omega
    · simp only [xSteps, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [hsucc, hcast] at hstep hmem
      rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 hmem
      · omega

private lemma xSteps_card {n k : ℕ} (S : Staircase n k) : (xSteps S).card = n := by
  have h := pts_fst_eq_card S (n + k) (Nat.lt_succ_self _)
  rw [S.end_eq] at h
  have hfilt : (xSteps S).filter (fun t : Fin (n + k) => t.val < n + k) = xSteps S := by
    ext t; simp [t.isLt]
  rw [hfilt] at h
  exact h.symm

private def fromFinset {n k : ℕ} (s : { s : Finset (Fin (n + k)) // s.card = n }) :
    Staircase n k where
  pts t :=
    let x := (s.val.filter (fun i : Fin (n + k) => i.val < t.val)).card
    have hx : x ≤ n := (Finset.card_filter_le _ _).trans s.2.le
    have hxt : x ≤ t.val := by
      have h1 : (s.val.filter (fun i : Fin (n + k) => i.val < t.val)) ⊆
          Finset.univ.filter (fun i : Fin (n + k) => i.val < t.val) := by
        intro i hi; simp at hi ⊢; exact hi.2
      have h2 : (Finset.univ.filter (fun i : Fin (n + k) => i.val < t.val)).card ≤ t.val := by
        calc (Finset.univ.filter (fun i : Fin (n + k) => i.val < t.val)).card
            ≤ (Finset.range t.val).card := by
              apply Finset.card_le_card_of_injOn (fun i => i.val)
              · intro i hi; simp at hi ⊢; exact hi
              · intro a _ b _ hab; exact Fin.ext hab
          _ = t.val := Finset.card_range t.val
      exact (Finset.card_le_card h1).trans h2
    have hy : t.val - x ≤ k := by
      have hsub : Finset.univ.filter (fun i : Fin (n + k) => i.val < t.val) =
          (s.val.filter (fun i : Fin (n + k) => i.val < t.val)) ∪
          ((Finset.univ \ s.val).filter (fun i : Fin (n + k) => i.val < t.val)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff]
        tauto
      have hdisj : Disjoint (s.val.filter (fun i : Fin (n + k) => i.val < t.val))
          ((Finset.univ \ s.val).filter (fun i : Fin (n + k) => i.val < t.val)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp at hi1 hi2
        exact hi2.1 hi1.1
      have hcard_lt : (Finset.univ.filter (fun i : Fin (n + k) => i.val < t.val)).card = t.val := by
        rw [← Finset.card_range t.val]
        apply Finset.card_bij (fun (i : Fin (n + k)) _ => i.val)
        · intro i hi; simp at hi ⊢; exact hi
        · intro a _ b _ hab; exact Fin.ext hab
        · intro b hb
          simp only [Finset.mem_range] at hb
          exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩
      have hcard_comp : (Finset.univ \ s.val).card = k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, s.2]
        omega
      have hle : ((Finset.univ \ s.val).filter (fun i : Fin (n + k) => i.val < t.val)).card ≤ k :=
        (Finset.card_filter_le _ _).trans hcard_comp.le
      have hadd := congrArg Finset.card hsub
      rw [hcard_lt, Finset.card_union_of_disjoint hdisj] at hadd
      omega
    (⟨x, Nat.lt_succ_of_le hx⟩, ⟨t.val - x, Nat.lt_succ_of_le hy⟩)
  start_eq := by
    ext <;> simp
  end_eq := by
    have hfilt : s.val.filter (fun i : Fin (n + k) => i.val < n + k) = s.val := by
      ext i; simp [i.isLt]
    ext <;> simp [hfilt, s.2]
  step t := by
    have hfilt : s.val.filter (fun i : Fin (n + k) => i.val < t.val + 1) =
        if t ∈ s.val then
          insert t (s.val.filter (fun i : Fin (n + k) => i.val < t.val))
        else
          s.val.filter (fun i : Fin (n + k) => i.val < t.val) := by
      split_ifs with hmem
      · ext i
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hi, hlt⟩
          by_cases heq : i.val = t.val
          · left; exact Fin.ext heq
          · right; exact ⟨hi, by omega⟩
        · rintro (rfl | ⟨hi, hlt⟩)
          · exact ⟨hmem, Nat.lt_succ_self _⟩
          · exact ⟨hi, by omega⟩
      · ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hi, hlt⟩
          refine ⟨hi, ?_⟩
          by_contra hge
          have : i = t := Fin.ext (by omega)
          exact hmem (this ▸ hi)
        · rintro ⟨hi, hlt⟩
          exact ⟨hi, by omega⟩
    dsimp only
    simp only [Fin.val_succ, Fin.val_castSucc, hfilt]
    split_ifs with hmem
    · left
      rw [Finset.card_insert_of_notMem (by simp)]
      have hle : (s.val.filter (fun i : Fin (n + k) => i.val < t.val)).card ≤ t.val := by
        calc (s.val.filter (fun i : Fin (n + k) => i.val < t.val)).card
            ≤ (Finset.range t.val).card := by
              apply Finset.card_le_card_of_injOn (fun i => i.val)
              · intro i hi; simp at hi ⊢; exact hi.2
              · intro a _ b _ hab; exact Fin.ext hab
          _ = t.val := Finset.card_range t.val
      omega
    · right
      have hle : (s.val.filter (fun i : Fin (n + k) => i.val < t.val)).card ≤ t.val := by
        calc (s.val.filter (fun i : Fin (n + k) => i.val < t.val)).card
            ≤ (Finset.range t.val).card := by
              apply Finset.card_le_card_of_injOn (fun i => i.val)
              · intro i hi; simp at hi ⊢; exact hi.2
              · intro a _ b _ hab; exact Fin.ext hab
          _ = t.val := Finset.card_range t.val
      omega

private lemma staircase_equiv_fin (n k : ℕ) :
    Nonempty (Staircase n k ≃ Fin (Nat.choose (n + k) n)) := by
  let e1 : Staircase n k ≃ { s : Finset (Fin (n + k)) // s.card = n } :=
    { toFun := fun S => ⟨xSteps S, xSteps_card S⟩
      invFun := fromFinset
      left_inv := fun S => by
        cases S with | mk pts hstart hend hstep =>
        dsimp only [fromFinset]
        congr 1
        funext t
        have h1 := pts_fst_eq_card ⟨pts, hstart, hend, hstep⟩ t.val t.isLt
        have h2 := pts_sum ⟨pts, hstart, hend, hstep⟩ t
        ext
        · exact h1.symm
        · dsimp only at h1 h2 ⊢
          rw [← h1, Fin.eta]
          omega
      right_inv := fun s => by
        ext t
        simp only [xSteps, Finset.mem_filter, Finset.mem_univ, true_and, fromFinset,
          Fin.val_succ, Fin.val_castSucc]
        have hfilt : s.val.filter (fun i : Fin (n + k) => i.val < t.val + 1) =
            if t ∈ s.val then
              insert t (s.val.filter (fun i : Fin (n + k) => i.val < t.val))
            else
              s.val.filter (fun i : Fin (n + k) => i.val < t.val) := by
          split_ifs with hmem
          · ext i
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hi, hlt⟩
              by_cases heq : i.val = t.val
              · left; exact Fin.ext heq
              · right; exact ⟨hi, by omega⟩
            · rintro (rfl | ⟨hi, hlt⟩)
              · exact ⟨hmem, Nat.lt_succ_self _⟩
              · exact ⟨hi, by omega⟩
          · ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hi, hlt⟩
              refine ⟨hi, ?_⟩
              by_contra hge
              have : i = t := Fin.ext (by omega)
              exact hmem (this ▸ hi)
            · rintro ⟨hi, hlt⟩
              exact ⟨hi, by omega⟩
        rw [hfilt]
        split_ifs with hmem
        · simp [Finset.card_insert_of_notMem, hmem]
        · simp [hmem] }
  have hcard : Fintype.card { s : Finset (Fin (n + k)) // s.card = n } = Nat.choose (n + k) n := by
    have heq : Fintype.card { s : Finset (Fin (n + k)) // s.card = n } =
        (Finset.powersetCard n (Finset.univ : Finset (Fin (n + k)))).card := by
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact
        { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
          invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact ⟨e1.trans (Fintype.equivFinOfCardEq hcard)⟩

private def uPot {n k : ℕ} (S : Staircase n k) (i : Fin (n + 1)) : ℝ :=
  - ∑ t ∈ Finset.univ.filter (fun t : Fin (n + k) =>
      (S.pts t.succ).1.val = (S.pts t.castSucc).1.val + 1 ∧ (S.pts t.castSucc).1.val < i.val),
      ((S.pts t.castSucc).2.val : ℝ)

private def vPot {n k : ℕ} (S : Staircase n k) (j : Fin (k + 1)) : ℝ :=
  - ∑ t ∈ Finset.univ.filter (fun t : Fin (n + k) =>
      (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧ (S.pts t.castSucc).2.val < j.val),
      ((S.pts t.castSucc).1.val : ℝ)

private lemma xStep_unique {n k : ℕ} (S : Staircase n k) {t₁ t₂ : Fin (n + k)}
    (h1 : (S.pts t₁.succ).1.val = (S.pts t₁.castSucc).1.val + 1)
    (h2 : (S.pts t₂.succ).1.val = (S.pts t₂.castSucc).1.val + 1)
    (heq : (S.pts t₁.castSucc).1.val = (S.pts t₂.castSucc).1.val) : t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : t₁.succ ≤ t₂.castSucc := by
      change t₁.val + 1 ≤ t₂.val; exact hlt
    have hm := pts_fst_mono S hle
    omega
  · have hle : t₂.succ ≤ t₁.castSucc := by
      change t₂.val + 1 ≤ t₁.val; exact hgt
    have hm := pts_fst_mono S hle
    omega

private lemma yStep_unique {n k : ℕ} (S : Staircase n k) {t₁ t₂ : Fin (n + k)}
    (h1 : (S.pts t₁.succ).2.val = (S.pts t₁.castSucc).2.val + 1)
    (h2 : (S.pts t₂.succ).2.val = (S.pts t₂.castSucc).2.val + 1)
    (heq : (S.pts t₁.castSucc).2.val = (S.pts t₂.castSucc).2.val) : t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : t₁.succ ≤ t₂.castSucc := by
      change t₁.val + 1 ≤ t₂.val; exact hlt
    have hm := pts_snd_mono S hle
    omega
  · have hle : t₂.succ ≤ t₁.castSucc := by
      change t₂.val + 1 ≤ t₁.val; exact hgt
    have hm := pts_snd_mono S hle
    omega

private lemma pot_eq_on_staircase {n k : ℕ} (S : Staircase n k) (t : Fin (n + k + 1)) :
    uPot S (S.pts t).1 + vPot S (S.pts t).2 =
      -((S.pts t).1.val : ℝ) * ((S.pts t).2.val : ℝ) := by
  rcases t with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (n + k + 1)) = 0 := rfl
    rw [h0, S.start_eq]
    simp [uPot, vPot]
  | succ m ih =>
    have hm' : m < n + k := by omega
    have hprev := ih (by omega)
    let tm : Fin (n + k) := ⟨m, hm'⟩
    have hsucc : tm.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
    have hcast : tm.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
    have hstep := S.step tm
    rw [← hsucc]
    rw [← hcast] at hprev
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv : vPot S (S.pts tm.succ).2 = vPot S (S.pts tm.castSucc).2 := by
        simp [vPot, h2]
      have hu : uPot S (S.pts tm.succ).1 = uPot S (S.pts tm.castSucc).1 - ((S.pts tm.castSucc).2.val : ℝ) := by
        unfold uPot
        have hset : Finset.univ.filter (fun s : Fin (n + k) =>
            (S.pts s.succ).1.val = (S.pts s.castSucc).1.val + 1 ∧ (S.pts s.castSucc).1.val < (S.pts tm.succ).1.val) =
          insert tm (Finset.univ.filter (fun s : Fin (n + k) =>
            (S.pts s.succ).1.val = (S.pts s.castSucc).1.val + 1 ∧ (S.pts s.castSucc).1.val < (S.pts tm.castSucc).1.val)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, h1]
          constructor
          · rintro ⟨hs1, hs2⟩
            by_cases heq : (S.pts s.castSucc).1.val = (S.pts tm.castSucc).1.val
            · left; exact xStep_unique S hs1 h1 heq
            · right; exact ⟨hs1, by omega⟩
          · rintro (rfl | ⟨hs1, hs2⟩)
            · exact ⟨h1, Nat.lt_succ_self _⟩
            · exact ⟨hs1, by omega⟩
        rw [hset, Finset.sum_insert (by simp)]
        ring
      rw [hu, hv, h1, h2]
      push_cast
      linarith
    · have hu : uPot S (S.pts tm.succ).1 = uPot S (S.pts tm.castSucc).1 := by
        simp [uPot, h1]
      have hv : vPot S (S.pts tm.succ).2 = vPot S (S.pts tm.castSucc).2 - ((S.pts tm.castSucc).1.val : ℝ) := by
        unfold vPot
        have hset : Finset.univ.filter (fun s : Fin (n + k) =>
            (S.pts s.succ).2.val = (S.pts s.castSucc).2.val + 1 ∧ (S.pts s.castSucc).2.val < (S.pts tm.succ).2.val) =
          insert tm (Finset.univ.filter (fun s : Fin (n + k) =>
            (S.pts s.succ).2.val = (S.pts s.castSucc).2.val + 1 ∧ (S.pts s.castSucc).2.val < (S.pts tm.castSucc).2.val)) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, h2]
          constructor
          · rintro ⟨hs1, hs2⟩
            by_cases heq : (S.pts s.castSucc).2.val = (S.pts tm.castSucc).2.val
            · left; exact yStep_unique S hs1 h2 heq
            · right; exact ⟨hs1, by omega⟩
          · rintro (rfl | ⟨hs1, hs2⟩)
            · exact ⟨h2, Nat.lt_succ_self _⟩
            · exact ⟨hs1, by omega⟩
        rw [hset, Finset.sum_insert (by simp)]
        ring
      rw [hu, hv, h1, h2]
      push_cast
      linarith

private lemma exists_fst_eq {n k : ℕ} (S : Staircase n k) (i : Fin (n + 1)) :
    ∃ t : Fin (n + k + 1), (S.pts t).1 = i := by
  rcases i with ⟨iv, hiv⟩
  induction iv with
  | zero =>
    exact ⟨0, by rw [S.start_eq]; rfl⟩
  | succ iv ih =>
    obtain ⟨t, ht⟩ := ih (by omega)
    have hlt : t.val < n + k := by
      by_contra hge
      have hteq : t = ⟨n + k, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
      rw [hteq, S.end_eq] at ht
      have : n = iv := congrArg Fin.val ht
      omega
    have hne : (Finset.univ.filter (fun s : Fin (n + k + 1) => iv + 1 ≤ (S.pts s).1.val)).Nonempty := by
      refine ⟨⟨n + k, Nat.lt_succ_self _⟩, ?_⟩
      simp [S.end_eq]
      omega
    let s := (Finset.univ.filter (fun s : Fin (n + k + 1) => iv + 1 ≤ (S.pts s).1.val)).min' hne
    have hs_mem : iv + 1 ≤ (S.pts s).1.val := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hs_pos : 0 < s.val := by
      by_contra h0
      have : s = 0 := Fin.ext (by change s.val = 0; omega)
      rw [this, S.start_eq] at hs_mem
      simp at hs_mem
    let sp : Fin (n + k) := ⟨s.val - 1, by omega⟩
    have hsp_lt : sp.castSucc < s := by change s.val - 1 < s.val; omega
    have hsp_not : ¬ (iv + 1 ≤ (S.pts sp.castSucc).1.val) := by
      intro hmem
      have hle := Finset.min'_le (Finset.univ.filter (fun s : Fin (n + k + 1) => iv + 1 ≤ (S.pts s).1.val))
        sp.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      exact not_lt.mpr hle hsp_lt
    have hstep := S.step sp
    have hsucc : sp.succ = s := Fin.ext (by simp [sp]; omega)
    rw [hsucc] at hstep
    refine ⟨s, Fin.ext ?_⟩
    dsimp only
    rcases hstep with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma exists_yStep {n k : ℕ} (S : Staircase n k) (j : ℕ) (hj : j < k) :
    ∃ t : Fin (n + k),
      (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧ (S.pts t.castSucc).2.val = j := by
  have hne : (Finset.univ.filter (fun s : Fin (n + k + 1) => j + 1 ≤ (S.pts s).2.val)).Nonempty := by
    refine ⟨⟨n + k, Nat.lt_succ_self _⟩, ?_⟩
    simp [S.end_eq]
    omega
  let s := (Finset.univ.filter (fun s : Fin (n + k + 1) => j + 1 ≤ (S.pts s).2.val)).min' hne
  have hs_mem : j + 1 ≤ (S.pts s).2.val := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
  have hs_pos : 0 < s.val := by
    by_contra h0
    have : s = 0 := Fin.ext (by change s.val = 0; omega)
    rw [this, S.start_eq] at hs_mem
    simp at hs_mem
  let sp : Fin (n + k) := ⟨s.val - 1, by omega⟩
  have hsp_lt : sp.castSucc < s := by change s.val - 1 < s.val; omega
  have hsp_not : ¬ (j + 1 ≤ (S.pts sp.castSucc).2.val) := by
    intro hmem
    have hle := Finset.min'_le (Finset.univ.filter (fun s : Fin (n + k + 1) => j + 1 ≤ (S.pts s).2.val))
      sp.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    exact not_lt.mpr hle hsp_lt
  have hstep := S.step sp
  have hsucc : sp.succ = s := Fin.ext (by simp [sp]; omega)
  rw [← hsucc] at hs_mem
  refine ⟨sp, ?_, ?_⟩
  · rcases hstep with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  · rcases hstep with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma yStep_filter_card {n k : ℕ} (S : Staircase n k) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ k) :
    (Finset.univ.filter (fun t : Fin (n + k) =>
      (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧
      a ≤ (S.pts t.castSucc).2.val ∧ (S.pts t.castSucc).2.val < b)).card = b - a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; simp
  | succ b ih =>
    by_cases hlt : a ≤ b
    · obtain ⟨t, ht1, ht2⟩ := exists_yStep S b (by omega)
      have hset : Finset.univ.filter (fun s : Fin (n + k) =>
          (S.pts s.succ).2.val = (S.pts s.castSucc).2.val + 1 ∧
          a ≤ (S.pts s.castSucc).2.val ∧ (S.pts s.castSucc).2.val < b + 1) =
        insert t (Finset.univ.filter (fun s : Fin (n + k) =>
          (S.pts s.succ).2.val = (S.pts s.castSucc).2.val + 1 ∧
          a ≤ (S.pts s.castSucc).2.val ∧ (S.pts s.castSucc).2.val < b)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hs1, hs2, hs3⟩
          by_cases heq : (S.pts s.castSucc).2.val = b
          · left; exact yStep_unique S hs1 ht1 (heq.trans ht2.symm)
          · right; exact ⟨hs1, hs2, by omega⟩
        · rintro (rfl | ⟨hs1, hs2, hs3⟩)
          · exact ⟨ht1, by omega, by omega⟩
          · exact ⟨hs1, hs2, by omega⟩
      rw [hset, Finset.card_insert_of_notMem (by simp [ht2]), ih hlt (by omega)]
      omega
    · have ha : a = b + 1 := by omega
      subst ha
      have hemp : Finset.univ.filter (fun s : Fin (n + k) =>
          (S.pts s.succ).2.val = (S.pts s.castSucc).2.val + 1 ∧
          b + 1 ≤ (S.pts s.castSucc).2.val ∧ (S.pts s.castSucc).2.val < b + 1) = ∅ := by
        ext s; simp
      rw [hemp]; simp

private lemma staircase_regular {n k : ℕ} (S : Staircase n k) :
    IsRegularFace (fun p => -((p.1.val : ℝ) * (p.2.val : ℝ))) S := by
  refine ⟨uPot S, vPot S, ?_, ?_⟩
  · rintro p ⟨t, rfl⟩
    simpa [neg_mul] using pot_eq_on_staircase S t
  · rintro ⟨i, j⟩ hnot
    have hne : (Finset.univ.filter (fun t : Fin (n + k + 1) => (S.pts t).1 = i)).Nonempty := by
      obtain ⟨t, ht⟩ := exists_fst_eq S i
      exact ⟨t, by simp [ht]⟩
    let Fi := Finset.univ.filter (fun t : Fin (n + k + 1) => (S.pts t).1 = i)
    let tmin := Fi.min' hne
    let tmax := Fi.max' hne
    have htmin_fst : (S.pts tmin).1 = i := (Finset.mem_filter.mp (Finset.min'_mem Fi hne)).2
    have htmax_fst : (S.pts tmax).1 = i := (Finset.mem_filter.mp (Finset.max'_mem Fi hne)).2
    have hcases : j.val < (S.pts tmin).2.val ∨ (S.pts tmax).2.val < j.val := by
      by_contra hmid
      push_neg at hmid
      have hne2 : (Finset.univ.filter (fun t : Fin (n + k + 1) =>
          tmin ≤ t ∧ t ≤ tmax ∧ j.val ≤ (S.pts t).2.val)).Nonempty := by
        refine ⟨tmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le Fi tmax (Finset.max'_mem Fi hne), le_rfl, hmid.2⟩⟩
      let s := (Finset.univ.filter (fun t : Fin (n + k + 1) =>
          tmin ≤ t ∧ t ≤ tmax ∧ j.val ≤ (S.pts t).2.val)).min' hne2
      have hs : tmin ≤ s ∧ s ≤ tmax ∧ j.val ≤ (S.pts s).2.val :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hne2)).2
      have hs_fst : (S.pts s).1 = i := by
        have h1 := pts_fst_mono S hs.1
        have h2 := pts_fst_mono S hs.2.1
        rw [htmin_fst] at h1; rw [htmax_fst] at h2
        exact Fin.ext (le_antisymm h2 h1)
      have hs_snd : (S.pts s).2 = j := by
        by_cases heq : s = tmin
        · rw [heq] at hs ⊢; exact Fin.ext (le_antisymm hmid.1 hs.2.2)
        · have hs_gt : tmin < s := lt_of_le_of_ne hs.1 (Ne.symm heq)
          let sp : Fin (n + k) := ⟨s.val - 1, by omega⟩
          have hsp_ge : tmin ≤ sp.castSucc := by change tmin.val ≤ s.val - 1; omega
          have hsp_le : sp.castSucc ≤ tmax := le_trans (by change s.val - 1 ≤ s.val; omega) hs.2.1
          have hsp_lt : sp.castSucc < s := by change s.val - 1 < s.val; omega
          have hsp_not : ¬ (j.val ≤ (S.pts sp.castSucc).2.val) := by
            intro hge
            have hle := Finset.min'_le (Finset.univ.filter (fun t : Fin (n + k + 1) =>
              tmin ≤ t ∧ t ≤ tmax ∧ j.val ≤ (S.pts t).2.val)) sp.castSucc
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp_ge, hsp_le, hge⟩)
            exact not_lt.mpr hle hsp_lt
          have hstep := S.step sp
          have hsucc : sp.succ = s := Fin.ext (by simp [sp]; omega)
          rw [hsucc] at hstep
          exact Fin.ext (by rcases hstep with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
      exact hnot ⟨s, Prod.ext hs_fst hs_snd⟩
    rcases hcases with hlt | hgt
    · have hon := pot_eq_on_staircase S tmin
      rw [htmin_fst] at hon
      let A := Finset.univ.filter (fun t : Fin (n + k) =>
        (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧ (S.pts t.castSucc).2.val < j.val)
      let B := Finset.univ.filter (fun t : Fin (n + k) =>
        (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧ (S.pts t.castSucc).2.val < (S.pts tmin).2.val)
      let D := Finset.univ.filter (fun t : Fin (n + k) =>
        (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧
        j.val ≤ (S.pts t.castSucc).2.val ∧ (S.pts t.castSucc).2.val < (S.pts tmin).2.val)
      have hB : B = A ∪ D := by
        ext t; simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hdisj : Disjoint A D := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [A, D, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
        omega
      have hv_diff : vPot S (S.pts tmin).2 = vPot S j - ∑ t ∈ D, ((S.pts t.castSucc).1.val : ℝ) := by
        unfold vPot
        change - ∑ t ∈ B, ((S.pts t.castSucc).1.val : ℝ) =
          - ∑ t ∈ A, ((S.pts t.castSucc).1.val : ℝ) - ∑ t ∈ D, ((S.pts t.castSucc).1.val : ℝ)
        rw [hB, Finset.sum_union hdisj]; ring
      have hD_card : D.card = (S.pts tmin).2.val - j.val :=
        yStep_filter_card S j.val (S.pts tmin).2.val hlt.le (Nat.le_of_lt_succ (S.pts tmin).2.isLt)
      have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_lt : ∑ t ∈ D, ((S.pts t.castSucc).1.val : ℝ) < ∑ _t ∈ D, (i.val : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty hD_ne
        intro t ht
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have ht_lt : t.castSucc < tmin := by
          by_contra hge
          have hm := pts_snd_mono S (not_lt.mp hge)
          omega
        have hfst_lt : (S.pts t.castSucc).1.val < i.val := by
          have hle := pts_fst_mono S ht_lt.le
          rw [htmin_fst] at hle
          have hne_i : (S.pts t.castSucc).1 ≠ i := by
            intro heq
            have := Finset.min'_le Fi t.castSucc (by simp [Fi, heq])
            exact not_lt.mpr this ht_lt
          have : (S.pts t.castSucc).1.val ≠ i.val := fun h => hne_i (Fin.ext h)
          omega
        exact_mod_cast hfst_lt
      rw [Finset.sum_const, nsmul_eq_mul, hD_card, Nat.cast_sub hlt.le] at hsum_lt
      linarith
    · have hon := pot_eq_on_staircase S tmax
      rw [htmax_fst] at hon
      let A := Finset.univ.filter (fun t : Fin (n + k) =>
        (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧ (S.pts t.castSucc).2.val < (S.pts tmax).2.val)
      let B := Finset.univ.filter (fun t : Fin (n + k) =>
        (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧ (S.pts t.castSucc).2.val < j.val)
      let D := Finset.univ.filter (fun t : Fin (n + k) =>
        (S.pts t.succ).2.val = (S.pts t.castSucc).2.val + 1 ∧
        (S.pts tmax).2.val ≤ (S.pts t.castSucc).2.val ∧ (S.pts t.castSucc).2.val < j.val)
      have hB : B = A ∪ D := by
        ext t; simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hdisj : Disjoint A D := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [A, D, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
        omega
      have hv_diff : vPot S j = vPot S (S.pts tmax).2 - ∑ t ∈ D, ((S.pts t.castSucc).1.val : ℝ) := by
        unfold vPot
        change - ∑ t ∈ B, ((S.pts t.castSucc).1.val : ℝ) =
          - ∑ t ∈ A, ((S.pts t.castSucc).1.val : ℝ) - ∑ t ∈ D, ((S.pts t.castSucc).1.val : ℝ)
        rw [hB, Finset.sum_union hdisj]; ring
      have hD_card : D.card = j.val - (S.pts tmax).2.val :=
        yStep_filter_card S (S.pts tmax).2.val j.val hgt.le (Nat.le_of_lt_succ j.isLt)
      have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_gt : ∑ _t ∈ D, (i.val : ℝ) < ∑ t ∈ D, ((S.pts t.castSucc).1.val : ℝ) := by
        apply Finset.sum_lt_sum_of_nonempty hD_ne
        intro t ht
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have ht_gt : tmax < t.castSucc := by
          by_contra hle
          have hle' : t.castSucc ≤ tmax := not_lt.mp hle
          rcases eq_or_lt_of_le hle' with heq | hlt'
          · have hstep := S.step t
            have hfst_eq : (S.pts t.succ).1 = i := by
              rcases hstep with ⟨h1, h2⟩ | ⟨h1, _⟩
              · omega
              · exact Fin.ext (by rw [h1, heq, htmax_fst])
            have hle_max : t.succ.val ≤ tmax.val := Finset.le_max' Fi t.succ (by simp [Fi, hfst_eq])
            have heq_val : t.val = tmax.val := congrArg Fin.val heq
            rw [Fin.val_succ] at hle_max
            omega
          · have hm := pts_snd_mono S (show t.succ ≤ tmax by change t.val + 1 ≤ tmax.val; exact hlt')
            omega
        have hfst_gt : i.val < (S.pts t.castSucc).1.val := by
          have hle := pts_fst_mono S ht_gt.le
          rw [htmax_fst] at hle
          have hne_i : (S.pts t.castSucc).1 ≠ i := by
            intro heq
            have := Finset.le_max' Fi t.castSucc (by simp [Fi, heq])
            exact not_lt.mpr this ht_gt
          have : (S.pts t.castSucc).1.val ≠ i.val := fun h => hne_i (Fin.ext h)
          omega
        exact_mod_cast hfst_gt
      rw [Finset.sum_const, nsmul_eq_mul, hD_card, Nat.cast_sub hgt.le] at hsum_gt
      linarith

end OMA.S_mo_233460_Proof

theorem OMA.solution : type_of% @OMA.S_mo_233460.main := by
  intro n k
  refine ⟨OMA.S_mo_233460_Proof.staircase_equiv_fin n k, ?_⟩
  exact ⟨fun p => -((p.1.val : ℝ) * (p.2.val : ℝ)), OMA.S_mo_233460_Proof.staircase_regular⟩
