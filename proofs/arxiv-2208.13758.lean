import OMAStatements.S_arxiv_2208_13758
import Mathlib

open OMA.S_arxiv_2208_13758

section Closed

variable {C : Type}

private lemma closed_surj_step {m m' : ℕ} {f : Fin (2 * m + 1) → C} {f' : Fin (2 * m' + 1) → C}
    {φ : Fin (2 * m + 1) → Fin (2 * m' + 1)} (h : IsClosedCoarsening m f m' f' φ) :
    ∀ j : Fin (2 * m), (φ ⟨j.1 + 1, by omega⟩).1 ≤ (φ ⟨j.1, by omega⟩).1 + 1 := by
  intro j
  by_contra hgt
  push Not at hgt
  have hlt : (φ ⟨j.1, by omega⟩).1 + 1 < 2 * m' + 1 := by have := (φ ⟨j.1 + 1, by omega⟩).2; omega
  obtain ⟨x, hx⟩ := h.2.1 ⟨(φ ⟨j.1, by omega⟩).1 + 1, hlt⟩
  have hx_val : (φ x).1 = (φ ⟨j.1, by omega⟩).1 + 1 := congrArg Fin.val hx
  have h1 : x.1 ≤ j.1 ∨ j.1 + 1 ≤ x.1 := by omega
  rcases h1 with hle | hge
  · have hle' := h.1 (show x ≤ (⟨j.1, by omega⟩ : Fin (2 * m + 1)) from Fin.le_def.mpr hle)
    have hle_nat : (φ x).1 ≤ (φ ⟨j.1, by omega⟩).1 := Fin.le_def.mp hle'
    linarith
  · have hge' := h.1 (show (⟨j.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≤ x from Fin.le_def.mpr hge)
    have hge_nat : (φ ⟨j.1 + 1, by omega⟩).1 ≤ (φ x).1 := Fin.le_def.mp hge'
    linarith

private lemma closed_even_preimage {m m' : ℕ} {f : Fin (2 * m + 1) → C} {f' : Fin (2 * m' + 1) → C}
    {φ : Fin (2 * m + 1) → Fin (2 * m' + 1)} (h : IsClosedCoarsening m f m' f' φ) :
    ∀ k : Fin (m' + 1), ∃! i : Fin (m + 1), (φ ⟨2 * i.1, by omega⟩).1 = 2 * k.1 := by
  intro k
  obtain ⟨x, hx⟩ := h.2.1 ⟨2 * k.1, by omega⟩
  have hx_val : (φ x).1 = 2 * k.1 := congrArg Fin.val hx
  have hx_even : x.1 % 2 = 0 := by
    by_contra hne
    have hodd : x.1 % 2 = 1 := by omega
    have := h.2.2.2.2.2 x hodd
    omega
  refine ⟨⟨x.1 / 2, by omega⟩, ?_, ?_⟩
  · have hx_eq : (⟨2 * (x.1 / 2), by omega⟩ : Fin (2 * m + 1)) = x := Fin.ext (by dsimp only; omega)
    dsimp only
    rw [hx_eq]; exact hx_val
  · intro i hi
    have hxi : x.1 = 2 * i.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hodd_lt : x.1 + 1 < 2 * i.1 := by omega
        have h1 : (φ ⟨x.1 + 1, by omega⟩).1 % 2 = 1 := h.2.2.2.2.2 ⟨x.1 + 1, by omega⟩ (by show (x.1 + 1) % 2 = 1; omega)
        have h2 : (φ x).1 ≤ (φ ⟨x.1 + 1, by omega⟩).1 :=
          h.1 (show x ≤ (⟨x.1 + 1, by omega⟩ : Fin (2 * m + 1)) from Fin.le_def.mpr (by dsimp only; omega))
        have h3 : (φ ⟨x.1 + 1, by omega⟩).1 ≤ (φ ⟨2 * i.1, by omega⟩).1 :=
          h.1 (show (⟨x.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * i.1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
        omega
      · have hodd_gt : 2 * i.1 + 1 < x.1 := by omega
        have h1 : (φ ⟨2 * i.1 + 1, by omega⟩).1 % 2 = 1 :=
          h.2.2.2.2.2 ⟨2 * i.1 + 1, by omega⟩ (by show (2 * i.1 + 1) % 2 = 1; omega)
        have h2 : (φ ⟨2 * i.1, by omega⟩).1 ≤ (φ ⟨2 * i.1 + 1, by omega⟩).1 :=
          h.1 (show (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * i.1 + 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
        have h3 : (φ ⟨2 * i.1 + 1, by omega⟩).1 ≤ (φ x).1 :=
          h.1 (show (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≤ x from Fin.le_def.mpr (by dsimp only; omega))
        omega
    exact Fin.ext (by dsimp only; omega)

private lemma closed_le_width {m m' : ℕ} {f : Fin (2 * m + 1) → C} {f' : Fin (2 * m' + 1) → C}
    {φ : Fin (2 * m + 1) → Fin (2 * m' + 1)} (h : IsClosedCoarsening m f m' f' φ) :
    m' ≤ m := by
  let g : Fin (m' + 1) → Fin (m + 1) := fun k => Classical.choose (closed_even_preimage h k)
  have hginj : Function.Injective g := by
    intro k₁ k₂ heq
    have h1 := (Classical.choose_spec (closed_even_preimage h k₁)).1
    have h2 := (Classical.choose_spec (closed_even_preimage h k₂)).1
    change (φ ⟨2 * (g k₁).1, by omega⟩).1 = 2 * k₁.1 at h1
    change (φ ⟨2 * (g k₂).1, by omega⟩).1 = 2 * k₂.1 at h2
    have hval : (g k₁).1 = (g k₂).1 := congrArg Fin.val heq
    have h1' : (φ ⟨2 * (g k₂).1, by omega⟩).1 = 2 * k₁.1 := by
      have hidx : (⟨2 * (g k₁).1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * (g k₂).1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [← hidx]
    exact Fin.ext (by omega)
  have := Fintype.card_le_of_injective g hginj
  simp only [Fintype.card_fin] at this
  omega

private lemma closed_id_of_eq {m m' : ℕ} {f : Fin (2 * m + 1) → C} {f' : Fin (2 * m' + 1) → C}
    {φ : Fin (2 * m + 1) → Fin (2 * m' + 1)} (h : IsClosedCoarsening m f m' f' φ) (heq : m' = m) :
    ∀ j : Fin (2 * m + 1), (φ j).1 = j.1 := by
  have hstep := closed_surj_step h
  have hle : ∀ j : Fin (2 * m + 1), (φ j).1 ≤ j.1 := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact (h.2.2.2.1).le
    | succ j ih =>
      have hs := hstep ⟨j, by omega⟩
      have hi := ih (by omega)
      simp only at hs hi ⊢
      omega
  have hge : ∀ j : Fin (2 * m + 1), j.1 ≤ (φ j).1 := by
    intro ⟨j, hj⟩
    suffices ∀ t : ℕ, t ≤ 2 * m → 2 * m - t ≤ (φ ⟨2 * m - t, by omega⟩).1 by
      have hsub := this (2 * m - j) (by omega)
      have hidx : (⟨2 * m - (2 * m - j), by omega⟩ : Fin (2 * m + 1)) = ⟨j, hj⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hsub
      dsimp only
      omega
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.sub_zero]
      rw [h.2.2.2.2.1, heq]
    | succ t ih =>
      have hi := ih (by omega)
      have hs := hstep ⟨2 * m - (t + 1), by omega⟩
      dsimp only at hs
      have heq_idx : (⟨2 * m - (t + 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m - t, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq_idx] at hs
      omega
  intro j
  exact le_antisymm (hle j) (hge j)

private noncomputable def closedKeepSet (m : ℕ) (f : Fin (2 * m + 1) → C) : Finset (Fin (m + 1)) := by
  classical
  exact Finset.univ.filter fun i : Fin (m + 1) =>
    i.1 = 0 ∨ i.1 = m ∨
      ∃ (h0 : 0 < i.1) (hi : i.1 < m),
        ¬ (f ⟨2 * i.1 - 1, by omega⟩ = f ⟨2 * i.1, by omega⟩ ∧
           f ⟨2 * i.1, by omega⟩ = f ⟨2 * i.1 + 1, by omega⟩)

private lemma mem_closedKeepSet {m : ℕ} {f : Fin (2 * m + 1) → C} (i : Fin (m + 1)) :
    i ∈ closedKeepSet m f ↔
      i.1 = 0 ∨ i.1 = m ∨
        ∃ (h0 : 0 < i.1) (hi : i.1 < m),
          ¬ (f ⟨2 * i.1 - 1, by omega⟩ = f ⟨2 * i.1, by omega⟩ ∧
             f ⟨2 * i.1, by omega⟩ = f ⟨2 * i.1 + 1, by omega⟩) := by
  classical
  simp [closedKeepSet]

private lemma closed_norm_iff {m : ℕ} {f : Fin (2 * m + 1) → C} :
    IsClosedNormalized m f ↔
      ∀ i : ℕ, (h0 : 0 < i) → (hi : i < m) →
        ¬ (f ⟨2 * i - 1, by omega⟩ = f ⟨2 * i, by omega⟩ ∧
           f ⟨2 * i, by omega⟩ = f ⟨2 * i + 1, by omega⟩) := by
  constructor
  · intro hnorm i h0 hi ⟨h1, h2⟩
    let m' : ℕ := m - 1
    let φ : Fin (2 * m + 1) → Fin (2 * m' + 1) := fun j =>
      if h1j : j.1 < 2 * i - 1 then ⟨j.1, by omega⟩
      else if h2j : j.1 ≤ 2 * i + 1 then ⟨2 * i - 1, by omega⟩
      else ⟨j.1 - 2, by omega⟩
    let f' : Fin (2 * m' + 1) → C := fun k =>
      if h1k : k.1 < 2 * i - 1 then f ⟨k.1, by omega⟩
      else if h2k : k.1 = 2 * i - 1 then f ⟨2 * i - 1, by omega⟩
      else f ⟨k.1 + 2, by omega⟩
    have hc : IsClosedCoarsening m f m' f' φ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        change (φ a).1 ≤ (φ b).1
        dsimp only [φ]
        split_ifs <;> dsimp only <;> omega
      · intro ⟨k, hk⟩
        by_cases h1k : k < 2 * i - 1
        · exact ⟨⟨k, by omega⟩, Fin.ext (by simp [φ, h1k])⟩
        · by_cases h2k : k = 2 * i - 1
          · exact ⟨⟨2 * i - 1, by omega⟩, Fin.ext (by
              dsimp only [φ]
              rw [dif_neg (by omega), dif_pos (by omega)]
              dsimp only; omega)⟩
          · exact ⟨⟨k + 2, by omega⟩, Fin.ext (by
              have ha : ¬ k + 2 < 2 * i - 1 := by omega
              have hb : ¬ k + 2 ≤ 2 * i + 1 := by omega
              simp [φ, ha, hb])⟩
      · intro j
        dsimp only [φ, f']
        by_cases h1j : j.1 < 2 * i - 1
        · simp [h1j]
        · by_cases h2j : j.1 ≤ 2 * i + 1
          · have hneq : ¬ (2 * i - 1 < 2 * i - 1) := lt_irrefl _
            simp only [dif_neg h1j, dif_pos h2j, dif_neg hneq, ↓reduceDIte]
            have hcase : j.1 = 2 * i - 1 ∨ j.1 = 2 * i ∨ j.1 = 2 * i + 1 := by omega
            rcases hcase with hc | hc | hc
            · exact congrArg f (Fin.ext (by dsimp only; omega))
            · rw [show j = ⟨2 * i, by omega⟩ from Fin.ext hc, h1]
            · rw [show j = ⟨2 * i + 1, by omega⟩ from Fin.ext hc, h1, h2]
          · have ha : ¬ j.1 - 2 < 2 * i - 1 := by omega
            have hb : ¬ j.1 - 2 = 2 * i - 1 := by omega
            simp only [dif_neg h1j, dif_neg h2j, dif_neg ha, dif_neg hb]
            exact congrArg f (Fin.ext (by dsimp only; omega))
      · have : (0 : ℕ) < 2 * i - 1 := by omega
        simp [φ, this]
      · have ha : ¬ 2 * m < 2 * i - 1 := by omega
        have hb : ¬ 2 * m ≤ 2 * i + 1 := by omega
        simp only [φ, dif_neg ha, dif_neg hb]
        omega
      · intro j hj
        dsimp only [φ]
        split_ifs <;> dsimp only <;> omega
    have := hnorm m' f' φ hc
    omega
  · intro hall m' f' φ hc
    have hstep := closed_surj_step hc
    have hkeep_even : ∀ i : Fin (m + 1), (φ ⟨2 * i.1, by omega⟩).1 % 2 = 0 := by
      intro i
      by_contra hne
      have hodd : (φ ⟨2 * i.1, by omega⟩).1 % 2 = 1 := by omega
      have h0 : 0 < i.1 := by
        by_contra h
        have hi0 : i.1 = 0 := by omega
        have hval := hc.2.2.2.1
        rw [show (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) = ⟨0, Nat.zero_lt_succ _⟩ from
          Fin.ext (by dsimp only; omega)] at hodd
        omega
      have hi : i.1 < m := by
        by_contra h
        have him : i.1 = m := by omega
        have hval := hc.2.2.2.2.1
        rw [show (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ from
          Fin.ext (by dsimp only; omega)] at hodd
        omega
      have hprev_eq : φ ⟨2 * i.1 - 1, by omega⟩ = φ ⟨2 * i.1, by omega⟩ := by
        have h1 : (φ ⟨2 * i.1 - 1, by omega⟩).1 % 2 = 1 :=
          hc.2.2.2.2.2 ⟨2 * i.1 - 1, by omega⟩ (by dsimp only; omega)
        have h2 : (φ ⟨2 * i.1 - 1, by omega⟩).1 ≤ (φ ⟨2 * i.1, by omega⟩).1 :=
          hc.1 (show (⟨2 * i.1 - 1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * i.1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
        have h3 := hstep ⟨2 * i.1 - 1, by omega⟩
        dsimp only at h3
        have heq_idx : (⟨2 * i.1 - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq_idx] at h3
        exact Fin.ext (by omega)
      have hnext_eq : φ ⟨2 * i.1 + 1, by omega⟩ = φ ⟨2 * i.1, by omega⟩ := by
        have h1 : (φ ⟨2 * i.1 + 1, by omega⟩).1 % 2 = 1 :=
          hc.2.2.2.2.2 ⟨2 * i.1 + 1, by omega⟩ (by dsimp only; omega)
        have h2 : (φ ⟨2 * i.1, by omega⟩).1 ≤ (φ ⟨2 * i.1 + 1, by omega⟩).1 :=
          hc.1 (show (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * i.1 + 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
        have h3 := hstep ⟨2 * i.1, by omega⟩
        dsimp only at h3
        exact Fin.ext (by omega)
      have hf1 : f ⟨2 * i.1 - 1, by omega⟩ = f ⟨2 * i.1, by omega⟩ := by
        rw [← hc.2.2.1 ⟨2 * i.1 - 1, by omega⟩, ← hc.2.2.1 ⟨2 * i.1, by omega⟩, hprev_eq]
      have hf2 : f ⟨2 * i.1, by omega⟩ = f ⟨2 * i.1 + 1, by omega⟩ := by
        rw [← hc.2.2.1 ⟨2 * i.1, by omega⟩, ← hc.2.2.1 ⟨2 * i.1 + 1, by omega⟩, hnext_eq]
      exact hall i.1 h0 hi ⟨hf1, hf2⟩
    have hinj : Function.Injective (fun i : Fin (m + 1) => (φ ⟨2 * i.1, by omega⟩).1 / 2) := by
      intro i₁ i₂ heq
      dsimp only at heq
      have h1 := hkeep_even i₁
      have h2 := hkeep_even i₂
      have hval : (φ ⟨2 * i₁.1, by omega⟩).1 = (φ ⟨2 * i₂.1, by omega⟩).1 := by omega
      have hpre := closed_even_preimage hc ⟨(φ ⟨2 * i₁.1, by omega⟩).1 / 2, by omega⟩
      have he1 : (φ ⟨2 * i₁.1, by omega⟩).1 = 2 * ((φ ⟨2 * i₁.1, by omega⟩).1 / 2) := by omega
      have he2 : (φ ⟨2 * i₂.1, by omega⟩).1 = 2 * ((φ ⟨2 * i₁.1, by omega⟩).1 / 2) := by omega
      exact hpre.unique (y₁ := i₁) (y₂ := i₂) he1 he2
    let g : Fin (m + 1) → Fin (m' + 1) := fun i => ⟨(φ ⟨2 * i.1, by omega⟩).1 / 2, by omega⟩
    have hg_inj : Function.Injective g := fun i₁ i₂ heq => hinj (congrArg Fin.val heq)
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard
    have hle := closed_le_width hc
    omega

private lemma closed_nf {m : ℕ} (f : Fin (2 * m + 1) → C) :
    ∃ (m' : ℕ) (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)),
      IsClosedCoarsening m f m' f' φ ∧
      IsClosedNormalized m' f' ∧
      (∀ (m'' : ℕ) (f'' : Fin (2 * m'' + 1) → C) (ψ : Fin (2 * m + 1) → Fin (2 * m'' + 1)),
        IsClosedCoarsening m f m'' f'' ψ →
        IsClosedNormalized m'' f'' →
        ∃ he : m'' = m',
          (∀ j : Fin (2 * m + 1), (ψ j).1 = (φ j).1) ∧
          (∀ j : Fin (2 * m' + 1), f'' ⟨j.1, by omega⟩ = f' j)) := by
  classical
  let K : Finset (Fin (m + 1)) := closedKeepSet m f
  have h0K : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ∈ K :=
    (mem_closedKeepSet _).mpr (Or.inl rfl)
  have hmK : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ K :=
    (mem_closedKeepSet _).mpr (Or.inr (Or.inl rfl))
  have hKpos : 1 ≤ K.card := Finset.one_le_card.mpr ⟨_, h0K⟩
  let m' : ℕ := K.card - 1
  have hKcard : K.card = m' + 1 := by omega
  let e : Fin (m' + 1) ↪o Fin (m + 1) := K.orderEmbOfFin hKcard
  have he_mem : ∀ k, e k ∈ K := fun k => K.orderEmbOfFin_mem hKcard k
  have he_range : Set.range e = (K : Set (Fin (m + 1))) := K.range_orderEmbOfFin hKcard
  have he0 : (e ⟨0, Nat.zero_lt_succ m'⟩).1 = 0 := by
    obtain ⟨k, hk⟩ : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ∈ Set.range e := he_range.symm ▸ h0K
    have := e.monotone (show (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) ≤ k from Nat.zero_le _)
    rw [hk] at this
    exact Nat.eq_zero_of_le_zero this
  have hem : (e ⟨m', Nat.lt_succ_self m'⟩).1 = m := by
    obtain ⟨k, hk⟩ : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ Set.range e := he_range.symm ▸ hmK
    have h1 := e.monotone (show k ≤ ⟨m', Nat.lt_succ_self m'⟩ from Nat.le_of_lt_succ k.2)
    rw [hk] at h1
    have h2 : (e ⟨m', Nat.lt_succ_self m'⟩).1 ≤ m := Nat.le_of_lt_succ (e _).2
    have h1' : m ≤ (e ⟨m', Nat.lt_succ_self m'⟩).1 := Fin.le_def.mp h1
    omega
  have hconst_gap : ∀ (k : Fin m') (j : Fin (2 * m + 1)),
      2 * (e ⟨k.1, by omega⟩).1 < j.1 → j.1 < 2 * (e ⟨k.1 + 1, by omega⟩).1 →
      f j = f ⟨2 * (e ⟨k.1, by omega⟩).1 + 1, by
        have := e.strictMono (show (⟨k.1, by omega⟩ : Fin (m' + 1)) < ⟨k.1 + 1, by omega⟩ by
          exact Nat.lt_succ_self _)
        have : (e ⟨k.1 + 1, by omega⟩).1 ≤ m := Nat.le_of_lt_succ (e _).2
        omega⟩ := by
    intro k ⟨j, hj⟩ hj1 hj2
    dsimp only at hj1 hj2
    have hlt_e : (e ⟨k.1, by omega⟩).1 < (e ⟨k.1 + 1, by omega⟩).1 :=
      e.strictMono (show (⟨k.1, by omega⟩ : Fin (m' + 1)) < ⟨k.1 + 1, by omega⟩ from Nat.lt_succ_self _)
    have hgap_notK : ∀ (s : ℕ), (e ⟨k.1, by omega⟩).1 < s → ∀ (hs2 : s < (e ⟨k.1 + 1, by omega⟩).1),
        (⟨s, lt_trans hs2 (e ⟨k.1 + 1, by omega⟩).2⟩ : Fin (m + 1)) ∉ K := by
      intro s hs1 hs2 hsK
      obtain ⟨r, hr⟩ : (⟨s, lt_trans hs2 (e ⟨k.1 + 1, by omega⟩).2⟩ : Fin (m + 1)) ∈ Set.range e := by
        rw [he_range]; exact hsK
      have hr1 : k.1 < r.1 := by
        by_contra h
        have hm := e.monotone (show r ≤ ⟨k.1, by omega⟩ by exact Nat.le_of_not_lt h)
        rw [hr] at hm; change s ≤ (e ⟨k.1, by omega⟩).1 at hm; omega
      have hr2 : r.1 < k.1 + 1 := by
        by_contra h
        have hm := e.monotone (show ⟨k.1 + 1, by omega⟩ ≤ r by exact Nat.le_of_not_lt h)
        rw [hr] at hm; change (e ⟨k.1 + 1, by omega⟩).1 ≤ s at hm; omega
      omega
    have hind : ∀ (t : ℕ) (_ht : 2 * (e ⟨k.1, by omega⟩).1 + 1 + t < 2 * (e ⟨k.1 + 1, by omega⟩).1),
        f ⟨2 * (e ⟨k.1, by omega⟩).1 + 1 + t, by
          have := Nat.le_of_lt_succ (e ⟨k.1 + 1, by omega⟩).2; omega⟩ =
        f ⟨2 * (e ⟨k.1, by omega⟩).1 + 1, by
          have := Nat.le_of_lt_succ (e ⟨k.1 + 1, by omega⟩).2; omega⟩ := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hprev := ih (by omega)
        let cur := 2 * (e ⟨k.1, by omega⟩).1 + 1 + (t + 1)
        by_cases hpar : cur % 2 = 0
        · let s : ℕ := cur / 2
          have hs1 : (e ⟨k.1, by omega⟩).1 < s := by omega
          have hs2 : s < (e ⟨k.1 + 1, by omega⟩).1 := by omega
          have hnotK := hgap_notK s hs1 hs2
          rw [mem_closedKeepSet] at hnotK
          push Not at hnotK
          have h0s : 0 < s := by omega
          have hsm : s < m := by have := (e ⟨k.1 + 1, by omega⟩).2; omega
          have hpair := hnotK.2.2 h0s hsm
          have : f ⟨cur, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ =
              f ⟨2 * (e ⟨k.1, by omega⟩).1 + 1 + t, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ := by
            have he1 : (⟨cur, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ : Fin (2 * m + 1)) =
                ⟨2 * s, by omega⟩ := Fin.ext (by dsimp only [cur, s]; omega)
            have he2 : (⟨2 * (e ⟨k.1, by omega⟩).1 + 1 + t, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ : Fin (2 * m + 1)) =
                ⟨2 * s - 1, by omega⟩ := Fin.ext (by dsimp only [cur, s]; omega)
            rw [he1, he2, hpair.1]
          exact this.trans hprev
        · let s : ℕ := (cur - 1) / 2
          have hs1 : (e ⟨k.1, by omega⟩).1 < s := by omega
          have hs2 : s < (e ⟨k.1 + 1, by omega⟩).1 := by omega
          have hnotK := hgap_notK s hs1 hs2
          rw [mem_closedKeepSet] at hnotK
          push Not at hnotK
          have h0s : 0 < s := by omega
          have hsm : s < m := by have := (e ⟨k.1 + 1, by omega⟩).2; omega
          have hpair := hnotK.2.2 h0s hsm
          have : f ⟨cur, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ =
              f ⟨2 * (e ⟨k.1, by omega⟩).1 + 1 + t, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ := by
            have he1 : (⟨cur, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ : Fin (2 * m + 1)) =
                ⟨2 * s + 1, by omega⟩ := Fin.ext (by dsimp only [cur, s]; omega)
            have he2 : (⟨2 * (e ⟨k.1, by omega⟩).1 + 1 + t, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ : Fin (2 * m + 1)) =
                ⟨2 * s, by omega⟩ := Fin.ext (by dsimp only [cur, s]; omega)
            rw [he1, he2, hpair.2]
          exact this.trans hprev
    have := hind (j - (2 * (e ⟨k.1, by omega⟩).1 + 1)) (by omega)
    have hidx : (⟨2 * (e ⟨k.1, by omega⟩).1 + 1 + (j - (2 * (e ⟨k.1, by omega⟩).1 + 1)),
        by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩ : Fin (2 * m + 1)) = ⟨j, hj⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [hidx] at this
  let f' : Fin (2 * m' + 1) → C := fun r =>
    if hr : r.1 % 2 = 0 then
      f ⟨2 * (e ⟨r.1 / 2, by omega⟩).1, by have := (e ⟨r.1 / 2, by omega⟩).2; omega⟩
    else
      f ⟨2 * (e ⟨r.1 / 2, by omega⟩).1 + 1, by
        have hlt_k : r.1 / 2 < m' := by omega
        have := e.strictMono (show (⟨r.1 / 2, by omega⟩ : Fin (m' + 1)) < ⟨r.1 / 2 + 1, by omega⟩ from Nat.lt_succ_self _)
        have := (e ⟨r.1 / 2 + 1, by omega⟩).2
        omega⟩
  let idx : Fin (2 * m + 1) → Fin (m' + 1) := fun j =>
    ((Finset.univ : Finset (Fin (m' + 1))).filter (fun k => 2 * (e k).1 ≤ j.1)).max'
      ⟨⟨0, Nat.zero_lt_succ m'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he0]; omega⟩⟩
  have hidx_le : ∀ j : Fin (2 * m + 1), 2 * (e (idx j)).1 ≤ j.1 := fun j =>
    (Finset.mem_filter.mp (Finset.max'_mem
      ((Finset.univ : Finset (Fin (m' + 1))).filter (fun k => 2 * (e k).1 ≤ j.1))
      ⟨⟨0, Nat.zero_lt_succ m'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he0]; omega⟩⟩)).2
  have hidx_max : ∀ (j : Fin (2 * m + 1)) (t : Fin (m' + 1)), 2 * (e t).1 ≤ j.1 → t ≤ idx j :=
    fun j t ht => Finset.le_max' _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  let φ : Fin (2 * m + 1) → Fin (2 * m' + 1) := fun j =>
    if heq : 2 * (e (idx j)).1 = j.1 then ⟨2 * (idx j).1, by omega⟩
    else ⟨2 * (idx j).1 + 1, by
      have hk_lt : (idx j).1 < m' := by
        by_contra h
        have hkm : idx j = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext (by show (idx j).1 = m'; omega)
        have h2e : 2 * (e (idx j)).1 = 2 * m := by rw [hkm, hem]
        have hj2 := j.2
        have hle := hidx_le j
        omega
      omega⟩
  have hφ_even_eq : ∀ k : Fin (m' + 1), (φ ⟨2 * (e k).1, by have := (e k).2; omega⟩).1 = 2 * k.1 := by
    intro k
    have hidx_eq : idx ⟨2 * (e k).1, by have := (e k).2; omega⟩ = k := by
      apply le_antisymm
      · refine Finset.max'_le _ _ k fun r hr => ?_
        have hmem : 2 * (e r).1 ≤ 2 * (e k).1 := (Finset.mem_filter.mp hr).2
        exact e.le_iff_le.mp (Fin.le_def.mpr (by omega))
      · exact hidx_max ⟨2 * (e k).1, by have := (e k).2; omega⟩ k (by dsimp only; exact le_rfl)
    dsimp only [φ]
    rw [dif_pos (by rw [hidx_eq])]
    dsimp only; rw [hidx_eq]
  have hφ_char : ∀ (j : Fin (2 * m + 1)) (k : Fin (m' + 1)),
      ((φ j).1 = 2 * k.1 ↔ j.1 = 2 * (e k).1) ∧
      (∀ hk : k.1 < m', (φ j).1 = 2 * k.1 + 1 ↔
        2 * (e k).1 < j.1 ∧ j.1 < 2 * (e ⟨k.1 + 1, by omega⟩).1) := by
    intro j k
    have hr_le := hidx_le j
    have hr_max := hidx_max j
    constructor
    · constructor
      · intro hval
        dsimp only [φ] at hval
        by_cases heq : 2 * (e (idx j)).1 = j.1
        · rw [dif_pos heq] at hval; dsimp only at hval
          have hrk : idx j = k := Fin.ext (by omega)
          rw [← hrk]; exact heq.symm
        · rw [dif_neg heq] at hval; dsimp only at hval; omega
      · intro hj
        have hrk : idx j = k := by
          apply le_antisymm
          · exact e.le_iff_le.mp (Fin.le_def.mpr (by omega : (e (idx j)).1 ≤ (e k).1))
          · exact hr_max k (by omega)
        dsimp only [φ]; rw [dif_pos (by rw [hrk]; exact hj.symm)]; dsimp only; rw [hrk]
    · intro hk
      constructor
      · intro hval
        dsimp only [φ] at hval
        by_cases heq : 2 * (e (idx j)).1 = j.1
        · rw [dif_pos heq] at hval; dsimp only at hval; omega
        · rw [dif_neg heq] at hval; dsimp only at hval
          have hrk : idx j = k := Fin.ext (by omega)
          rw [hrk] at hr_le heq
          refine ⟨by omega, ?_⟩
          by_contra hge
          have hm := hr_max ⟨k.1 + 1, by omega⟩ (by omega)
          rw [hrk] at hm
          exact absurd (Fin.le_def.mp hm) (by dsimp only; omega)
      · rintro ⟨hj1, hj2⟩
        have hrk : idx j = k := by
          apply le_antisymm
          · by_contra hgt
            have hle : (⟨k.1 + 1, by omega⟩ : Fin (m' + 1)) ≤ idx j :=
              Fin.le_def.mpr (by dsimp only; change ¬ (idx j).1 ≤ k.1 at hgt; omega)
            have hm := Fin.le_def.mp (e.monotone hle)
            omega
          · exact hr_max k (by omega)
        dsimp only [φ]; rw [dif_neg (by rw [hrk]; omega)]; dsimp only; rw [hrk]
  have hc : IsClosedCoarsening m f m' f' φ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      change (φ a).1 ≤ (φ b).1
      dsimp only [φ]
      have hle : (idx a).1 ≤ (idx b).1 :=
        Fin.le_def.mp (hidx_max b (idx a) (le_trans (hidx_le a) (Fin.le_def.mp hab)))
      have hlea := hidx_le a
      have hleb := hidx_le b
      by_cases ha : 2 * (e (idx a)).1 = a.1 <;>
        by_cases hb : 2 * (e (idx b)).1 = b.1
      · rw [dif_pos ha, dif_pos hb]; dsimp only; omega
      · rw [dif_pos ha, dif_neg hb]; dsimp only; omega
      · rw [dif_neg ha, dif_pos hb]; dsimp only
        by_cases heq : idx a = idx b
        · have hab_val : a.1 ≤ b.1 := Fin.le_def.mp hab
          rw [← heq] at hb; omega
        · have hlt : (idx a).1 < (idx b).1 := lt_of_le_of_ne hle (fun h => heq (Fin.ext h))
          omega
      · rw [dif_neg ha, dif_neg hb]; dsimp only; omega
    · intro ⟨r, hr⟩
      by_cases hpar : r % 2 = 0
      · let k : Fin (m' + 1) := ⟨r / 2, by omega⟩
        refine ⟨⟨2 * (e k).1, by have := (e k).2; omega⟩, Fin.ext ?_⟩
        rw [hφ_even_eq k]; dsimp only [k]; omega
      · let k : Fin m' := ⟨r / 2, by omega⟩
        have hlt_e : (e ⟨k.1, by omega⟩).1 < (e ⟨k.1 + 1, by omega⟩).1 :=
          e.strictMono (show (⟨k.1, by omega⟩ : Fin (m' + 1)) < ⟨k.1 + 1, by omega⟩ from Nat.lt_succ_self _)
        let j : Fin (2 * m + 1) := ⟨2 * (e ⟨k.1, by omega⟩).1 + 1, by have := (e ⟨k.1 + 1, by omega⟩).2; omega⟩
        refine ⟨j, Fin.ext ?_⟩
        have hch := (hφ_char j ⟨k.1, by omega⟩).2 k.2 |>.mpr ⟨by dsimp only [j]; omega, by dsimp only [j]; omega⟩
        simp only at hch ⊢
        dsimp only [k] at hch
        omega
    · intro j
      by_cases hpar : (φ j).1 % 2 = 0
      · let k : Fin (m' + 1) := ⟨(φ j).1 / 2, by omega⟩
        have hj := (hφ_char j k).1.mp (by dsimp only [k]; omega)
        dsimp only [f']
        rw [dif_pos hpar]
        exact congrArg f (Fin.ext hj.symm)
      · have hk_lt : (φ j).1 / 2 < m' := by omega
        let k : Fin m' := ⟨(φ j).1 / 2, hk_lt⟩
        have ⟨hj1, hj2⟩ := (hφ_char j ⟨k.1, by omega⟩).2 hk_lt |>.mp (by dsimp only [k]; omega)
        dsimp only [f']
        rw [dif_neg hpar]
        exact (hconst_gap k j hj1 hj2).symm
    · have h0 := hφ_even_eq ⟨0, Nat.zero_lt_succ m'⟩
      have hidx : (⟨2 * (e ⟨0, Nat.zero_lt_succ m'⟩).1, by have := (e ⟨0, Nat.zero_lt_succ m'⟩).2; omega⟩ : Fin (2 * m + 1)) =
          ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by dsimp only; rw [he0])
      rw [hidx] at h0
      exact h0
    · have hm := hφ_even_eq ⟨m', Nat.lt_succ_self m'⟩
      have hidx : (⟨2 * (e ⟨m', Nat.lt_succ_self m'⟩).1, by have := (e ⟨m', Nat.lt_succ_self m'⟩).2; omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * m, by omega⟩ := Fin.ext (by dsimp only; rw [hem])
      rw [hidx] at hm
      exact hm
    · intro j hj
      by_contra hne
      have hpar : (φ j).1 % 2 = 0 := by omega
      let k : Fin (m' + 1) := ⟨(φ j).1 / 2, by omega⟩
      have := (hφ_char j k).1.mp (by dsimp only [k]; omega)
      omega
  have hnorm' : IsClosedNormalized m' f' := by
    rw [closed_norm_iff]
    intro k hk0 hkm ⟨heq1, heq2⟩
    have hmem : e ⟨k, by omega⟩ ∈ K := he_mem ⟨k, by omega⟩
    rw [mem_closedKeepSet] at hmem
    have hgt0 : 0 < (e ⟨k, by omega⟩).1 := by
      have hs : (e ⟨0, Nat.zero_lt_succ m'⟩).1 < (e ⟨k, by omega⟩).1 :=
        e.strictMono (show (⟨0, Nat.zero_lt_succ m'⟩ : Fin (m' + 1)) < ⟨k, by omega⟩ from hk0)
      rw [he0] at hs; exact hs
    have hltm : (e ⟨k, by omega⟩).1 < m := by
      have hs : (e ⟨k, by omega⟩).1 < (e ⟨m', Nat.lt_succ_self m'⟩).1 :=
        e.strictMono (show (⟨k, by omega⟩ : Fin (m' + 1)) < ⟨m', Nat.lt_succ_self m'⟩ from hkm)
      rw [hem] at hs; exact hs
    rcases hmem with h | h | ⟨_, _, hneq⟩
    · omega
    · omega
    · apply hneq
      have hv_mid : f' ⟨2 * k, by omega⟩ = f ⟨2 * (e ⟨k, by omega⟩).1, by omega⟩ := by
        dsimp only [f']; rw [dif_pos (by omega)]
        exact congrArg f (Fin.ext (by
          show 2 * (e ⟨(2 * k) / 2, by omega⟩).1 = 2 * (e ⟨k, by omega⟩).1
          rw [show (⟨(2 * k) / 2, by omega⟩ : Fin (m' + 1)) = ⟨k, by omega⟩ from Fin.ext (by dsimp only; omega)]))
      have hv_prev : f' ⟨2 * k - 1, by omega⟩ = f ⟨2 * (e ⟨k, by omega⟩).1 - 1, by omega⟩ := by
        have hk_prev : (k - 1) < m' := by omega
        have hlt_e : (e ⟨k - 1, by omega⟩).1 < (e ⟨k, by omega⟩).1 :=
          e.strictMono (show (⟨k - 1, by omega⟩ : Fin (m' + 1)) < ⟨k, by omega⟩ by change k - 1 < k; omega)
        have hidx_succ : (⟨k - 1 + 1, by omega⟩ : Fin (m' + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hcg := hconst_gap ⟨k - 1, hk_prev⟩ ⟨2 * (e ⟨k, by omega⟩).1 - 1, by omega⟩
          (by dsimp only; omega)
          (by dsimp only; rw [hidx_succ]; omega)
        dsimp only [f']; rw [dif_neg (by omega)]
        have hidx : (⟨(2 * k - 1) / 2, by omega⟩ : Fin (m' + 1)) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hcg]
        exact congrArg f (Fin.ext (by
          show 2 * (e ⟨(2 * k - 1) / 2, by omega⟩).1 + 1 = 2 * (e ⟨k - 1, by omega⟩).1 + 1
          rw [hidx]))
      have hv_next : f' ⟨2 * k + 1, by omega⟩ = f ⟨2 * (e ⟨k, by omega⟩).1 + 1, by omega⟩ := by
        dsimp only [f']; rw [dif_neg (by omega)]
        exact congrArg f (Fin.ext (by
          show 2 * (e ⟨(2 * k + 1) / 2, by omega⟩).1 + 1 = 2 * (e ⟨k, by omega⟩).1 + 1
          rw [show (⟨(2 * k + 1) / 2, by omega⟩ : Fin (m' + 1)) = ⟨k, by omega⟩ from Fin.ext (by dsimp only; omega)]))
      rw [← hv_prev, ← hv_mid, ← hv_next]
      exact ⟨heq1, heq2⟩
  refine ⟨m', f', φ, hc, hnorm', ?_⟩
  intro m'' f'' ψ hψ hψ_norm
  have hstepψ := closed_surj_step hψ
  have hψ_even_iff : ∀ i : Fin (m + 1), (ψ ⟨2 * i.1, by omega⟩).1 % 2 = 0 ↔ i ∈ K := by
    intro i
    rw [mem_closedKeepSet]
    constructor
    · intro hev
      by_cases hi0 : i.1 = 0
      · exact Or.inl hi0
      · by_cases him : i.1 = m
        · exact Or.inr (Or.inl him)
        · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
          intro ⟨hf1, hf2⟩
          let r : ℕ := (ψ ⟨2 * i.1, by omega⟩).1 / 2
          have h0r : 0 < r := by
            have hpre0 := closed_even_preimage hψ ⟨0, Nat.zero_lt_succ m''⟩
            have h0eq : (ψ ⟨2 * 0, by omega⟩).1 = 2 * 0 := hψ.2.2.2.1
            by_contra hr0
            have hri : r = 0 := by omega
            have hu := hpre0.unique (y₁ := i) (y₂ := ⟨0, Nat.zero_lt_succ m⟩) (by dsimp only; omega) h0eq
            have hi_val : i.1 = 0 := by simpa using congrArg Fin.val hu
            omega
          have hrm : r < m'' := by
            have hprem := closed_even_preimage hψ ⟨m'', Nat.lt_succ_self m''⟩
            have hmeq : (ψ ⟨2 * m, by omega⟩).1 = 2 * m'' := hψ.2.2.2.2.1
            by_contra hrm'
            have hri : r = m'' := by omega
            have hu := hprem.unique (y₁ := i) (y₂ := ⟨m, Nat.lt_succ_self m⟩) (by dsimp only; omega) hmeq
            have hi_val : i.1 = m := by simpa using congrArg Fin.val hu
            omega
          have hprev : (ψ ⟨2 * i.1 - 1, by omega⟩).1 = 2 * r - 1 := by
            have h1 : (ψ ⟨2 * i.1 - 1, by omega⟩).1 % 2 = 1 :=
              hψ.2.2.2.2.2 ⟨2 * i.1 - 1, by omega⟩ (by dsimp only; omega)
            have h2 : (ψ ⟨2 * i.1 - 1, by omega⟩).1 ≤ (ψ ⟨2 * i.1, by omega⟩).1 :=
              hψ.1 (show (⟨2 * i.1 - 1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * i.1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
            have h3 := hstepψ ⟨2 * i.1 - 1, by omega⟩
            dsimp only at h3
            have heq_idx : (⟨2 * i.1 - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.1, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq_idx] at h3; omega
          have hnext : (ψ ⟨2 * i.1 + 1, by omega⟩).1 = 2 * r + 1 := by
            have h1 : (ψ ⟨2 * i.1 + 1, by omega⟩).1 % 2 = 1 :=
              hψ.2.2.2.2.2 ⟨2 * i.1 + 1, by omega⟩ (by dsimp only; omega)
            have h2 : (ψ ⟨2 * i.1, by omega⟩).1 ≤ (ψ ⟨2 * i.1 + 1, by omega⟩).1 :=
              hψ.1 (show (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * i.1 + 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
            have h3 := hstepψ ⟨2 * i.1, by omega⟩
            dsimp only at h3
            omega
          have hnf := (closed_norm_iff.mp hψ_norm) r h0r hrm
          apply hnf
          have hf_mid : f'' ⟨2 * r, by omega⟩ = f ⟨2 * i.1, by omega⟩ := by
            rw [← hψ.2.2.1 ⟨2 * i.1, by omega⟩]
            exact congrArg f'' (Fin.ext (by dsimp only; omega))
          have hf_prev : f'' ⟨2 * r - 1, by omega⟩ = f ⟨2 * i.1 - 1, by omega⟩ := by
            rw [← hψ.2.2.1 ⟨2 * i.1 - 1, by omega⟩]
            exact congrArg f'' (Fin.ext (by dsimp only; omega))
          have hf_next : f'' ⟨2 * r + 1, by omega⟩ = f ⟨2 * i.1 + 1, by omega⟩ := by
            rw [← hψ.2.2.1 ⟨2 * i.1 + 1, by omega⟩]
            exact congrArg f'' (Fin.ext (by dsimp only; omega))
          rw [hf_prev, hf_mid, hf_next]; exact ⟨hf1, hf2⟩
    · intro hmem
      rcases hmem with hi0 | him | ⟨h0i, him, hneq⟩
      · have : (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [this, hψ.2.2.2.1]
      · have : (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [this, hψ.2.2.2.2.1]; omega
      · by_contra hne
        have hodd : (ψ ⟨2 * i.1, by omega⟩).1 % 2 = 1 := by omega
        have hp : ψ ⟨2 * i.1 - 1, by omega⟩ = ψ ⟨2 * i.1, by omega⟩ := by
          have h1 := hψ.2.2.2.2.2 ⟨2 * i.1 - 1, by omega⟩ (by dsimp only; omega)
          have h2 : (ψ ⟨2 * i.1 - 1, by omega⟩).1 ≤ (ψ ⟨2 * i.1, by omega⟩).1 :=
            hψ.1 (show (⟨2 * i.1 - 1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * i.1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
          have h3 := hstepψ ⟨2 * i.1 - 1, by omega⟩
          dsimp only at h3
          have heq_idx : (⟨2 * i.1 - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq_idx] at h3; exact Fin.ext (by omega)
        have hn : ψ ⟨2 * i.1 + 1, by omega⟩ = ψ ⟨2 * i.1, by omega⟩ := by
          have h1 := hψ.2.2.2.2.2 ⟨2 * i.1 + 1, by omega⟩ (by dsimp only; omega)
          have h2 : (ψ ⟨2 * i.1, by omega⟩).1 ≤ (ψ ⟨2 * i.1 + 1, by omega⟩).1 :=
            hψ.1 (show (⟨2 * i.1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * i.1 + 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
          have h3 := hstepψ ⟨2 * i.1, by omega⟩
          dsimp only at h3
          exact Fin.ext (by omega)
        apply hneq
        exact ⟨by rw [← hψ.2.2.1, ← hψ.2.2.1, hp], by rw [← hψ.2.2.1, ← hψ.2.2.1, hn]⟩
  let g : ↥K → Fin (m'' + 1) := fun i => ⟨(ψ ⟨2 * i.1.1, by omega⟩).1 / 2, by omega⟩
  have hg_bij : Function.Bijective g := by
    constructor
    · intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
      have h1 := (hψ_even_iff i₁).mpr hi₁
      have h2 := (hψ_even_iff i₂).mpr hi₂
      have hv : (ψ ⟨2 * i₁.1, by omega⟩).1 = 2 * (g ⟨i₁, hi₁⟩).1 := by dsimp only [g]; omega
      have hv2 : (ψ ⟨2 * i₂.1, by omega⟩).1 = 2 * (g ⟨i₁, hi₁⟩).1 := by
        rw [heq]; dsimp only [g]; omega
      exact Subtype.ext ((closed_even_preimage hψ (g ⟨i₁, hi₁⟩)).unique hv hv2)
    · intro r
      obtain ⟨i, hi, _⟩ := closed_even_preimage hψ r
      have hiK : i ∈ K := (hψ_even_iff i).mp (by omega)
      exact ⟨⟨i, hiK⟩, Fin.ext (by dsimp only [g]; omega)⟩
  have hm_eq : m'' = m' := by
    have := Fintype.card_of_bijective hg_bij
    simp only [Fintype.card_coe, Fintype.card_fin] at this
    omega
  have hψ_e : ∀ k : Fin (m' + 1), (ψ ⟨2 * (e k).1, by have := (e k).2; omega⟩).1 = 2 * k.1 := by
    let h : Fin (m' + 1) → Fin (m' + 1) := fun k => ⟨(ψ ⟨2 * (e k).1, by have := (e k).2; omega⟩).1 / 2, by omega⟩
    have hh_mono : StrictMono h := by
      intro k₁ k₂ hlt
      have h1 := (hψ_even_iff (e k₁)).mpr (he_mem k₁)
      have h2 := (hψ_even_iff (e k₂)).mpr (he_mem k₂)
      have hle : (ψ ⟨2 * (e k₁).1, by have := (e k₁).2; omega⟩).1 ≤
          (ψ ⟨2 * (e k₂).1, by have := (e k₂).2; omega⟩).1 :=
        hψ.1 (show (⟨2 * (e k₁).1, by have := (e k₁).2; omega⟩ : Fin (2 * m + 1)) ≤ ⟨2 * (e k₂).1, by have := (e k₂).2; omega⟩ from
          Fin.le_def.mpr (by dsimp only; have := e.strictMono hlt; omega))
      have hne : (ψ ⟨2 * (e k₁).1, by have := (e k₁).2; omega⟩).1 ≠
          (ψ ⟨2 * (e k₂).1, by have := (e k₂).2; omega⟩).1 := by
        intro heq
        have hu := (closed_even_preimage hψ ⟨(ψ ⟨2 * (e k₁).1, by have := (e k₁).2; omega⟩).1 / 2, by omega⟩).unique
          (y₁ := e k₁) (y₂ := e k₂) (by dsimp only; omega) (by dsimp only; omega)
        exact hlt.ne (e.injective hu)
      change (ψ ⟨2 * (e k₁).1, _⟩).1 / 2 < (ψ ⟨2 * (e k₂).1, _⟩).1 / 2
      omega
    have hh_id : ∀ k : Fin (m' + 1), h k = k := by
      have hle : ∀ k : Fin (m' + 1), k.1 ≤ (h k).1 := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hi := ih (by omega)
          have hm := hh_mono (show (⟨k, by omega⟩ : Fin (m' + 1)) < ⟨k + 1, hk⟩ from Nat.lt_succ_self _)
          change (h ⟨k, by omega⟩).1 < (h ⟨k + 1, hk⟩).1 at hm
          dsimp only at hi ⊢
          omega
      have hge : ∀ k : Fin (m' + 1), (h k).1 ≤ k.1 := by
        intro ⟨k, hk⟩
        suffices ∀ t : ℕ, t ≤ m' → (h ⟨m' - t, by omega⟩).1 ≤ m' - t by
          have ht := this (m' - k) (by omega)
          have hidx : (⟨m' - (m' - k), by omega⟩ : Fin (m' + 1)) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx] at ht; dsimp only; omega
        intro t ht
        induction t with
        | zero => have := (h ⟨m', by omega⟩).2; omega
        | succ t ih =>
          have := ih (by omega)
          have := hh_mono (show (⟨m' - (t + 1), by omega⟩ : Fin (m' + 1)) < ⟨m' - t, by omega⟩ by
            change m' - (t + 1) < m' - t; omega)
          change (h ⟨m' - (t + 1), by omega⟩).1 < (h ⟨m' - t, by omega⟩).1 at this
          omega
      intro k; exact Fin.ext (le_antisymm (hge k) (hle k))
    intro k
    have hev := (hψ_even_iff (e k)).mpr (he_mem k)
    have hk := congrArg Fin.val (hh_id k)
    change (ψ ⟨2 * (e k).1, by have := (e k).2; omega⟩).1 / 2 = k.1 at hk
    omega
  have hψ_eq_φ : ∀ j : Fin (2 * m + 1), (ψ j).1 = (φ j).1 := by
    intro j
    by_cases hpar : (φ j).1 % 2 = 0
    · let k : Fin (m' + 1) := ⟨(φ j).1 / 2, by omega⟩
      have hj := (hφ_char j k).1.mp (by dsimp only [k]; omega)
      have hjeq : j = ⟨2 * (e k).1, by have := (e k).2; omega⟩ := Fin.ext hj
      rw [hjeq, hψ_e k, hφ_even_eq k]
    · have hk_lt : (φ j).1 / 2 < m' := by omega
      let k : Fin m' := ⟨(φ j).1 / 2, hk_lt⟩
      have ⟨hj1, hj2⟩ := (hφ_char j ⟨k.1, by omega⟩).2 hk_lt |>.mp (by dsimp only [k]; omega)
      have h1 : 2 * k.1 ≤ (ψ j).1 := by
        rw [← hψ_e ⟨k.1, by omega⟩]
        exact hψ.1 (Fin.le_def.mpr (by dsimp only; omega))
      have h2 : (ψ j).1 ≤ 2 * (k.1 + 1) := by
        rw [← hψ_e ⟨k.1 + 1, by omega⟩]
        exact hψ.1 (Fin.le_def.mpr (by
          show j.1 ≤ 2 * (e ⟨k.1 + 1, by omega⟩).1
          exact le_of_lt hj2))
      have hne1 : (ψ j).1 ≠ 2 * k.1 := by
        intro heq
        have hj_even : j.1 % 2 = 0 := by
          by_contra ho
          have := hψ.2.2.2.2.2 j (by omega); omega
        have hu := (closed_even_preimage hψ ⟨k.1, by omega⟩).unique
          (y₁ := ⟨j.1 / 2, by omega⟩) (y₂ := e ⟨k.1, by omega⟩)
          (by
            have hidx : (⟨2 * (j.1 / 2), by omega⟩ : Fin (2 * m + 1)) = j := Fin.ext (by dsimp only; omega)
            dsimp only; rw [hidx]; exact heq)
          (hψ_e ⟨k.1, by omega⟩)
        have : j.1 / 2 = (e ⟨k.1, by omega⟩).1 := congrArg Fin.val hu
        omega
      have hne2 : (ψ j).1 ≠ 2 * (k.1 + 1) := by
        intro heq
        have hj_even : j.1 % 2 = 0 := by
          by_contra ho
          have := hψ.2.2.2.2.2 j (by omega); omega
        have hu := (closed_even_preimage hψ ⟨k.1 + 1, by omega⟩).unique
          (y₁ := ⟨j.1 / 2, by omega⟩) (y₂ := e ⟨k.1 + 1, by omega⟩)
          (by
            have hidx : (⟨2 * (j.1 / 2), by omega⟩ : Fin (2 * m + 1)) = j := Fin.ext (by dsimp only; omega)
            dsimp only; rw [hidx]; exact heq)
          (hψ_e ⟨k.1 + 1, by omega⟩)
        have : j.1 / 2 = (e ⟨k.1 + 1, by omega⟩).1 := congrArg Fin.val hu
        have hlt_j : j.1 < 2 * (e ⟨k.1 + 1, by omega⟩).1 := hj2
        omega
      dsimp only [k] at h1 h2 hne1 hne2
      omega
  refine ⟨hm_eq, hψ_eq_φ, ?_⟩
  intro r
  obtain ⟨j, hj⟩ := hc.2.1 r
  have h1 : f'' (ψ j) = f j := hψ.2.2.1 j
  have h2 : f' (φ j) = f j := hc.2.2.1 j
  have hψr : ψ j = ⟨r.1, by omega⟩ := Fin.ext ((hψ_eq_φ j).trans (congrArg Fin.val hj))
  rw [hψr] at h1
  rw [hj] at h2
  exact h1.trans h2.symm

end Closed

section Open

variable {C : Type}

private def padOpen {m : ℕ} (f : Fin (2 * m + 1) → C) : Fin (2 * (m + 1) + 1) → Option C := fun j =>
  if h0 : j.1 = 0 then none
  else if h1 : j.1 ≤ 2 * m + 1 then some (f ⟨j.1 - 1, by omega⟩)
  else none

private def padMap {m m' : ℕ} (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)) :
    Fin (2 * (m + 1) + 1) → Fin (2 * (m' + 1) + 1) := fun j =>
  if h0 : j.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
  else if h1 : j.1 ≤ 2 * m + 1 then ⟨(φ ⟨j.1 - 1, by omega⟩).1 + 1, by have := (φ ⟨j.1 - 1, by omega⟩).2; omega⟩
  else ⟨2 * (m' + 1), by omega⟩

private lemma open_to_closed {m m' : ℕ} {f : Fin (2 * m + 1) → C} {f' : Fin (2 * m' + 1) → C}
    {φ : Fin (2 * m + 1) → Fin (2 * m' + 1)} (h : IsOpenCoarsening m f m' f' φ) :
    IsClosedCoarsening (m + 1) (padOpen f) (m' + 1) (padOpen f') (padMap φ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    change (padMap φ a).1 ≤ (padMap φ b).1
    dsimp only [padMap]
    split_ifs with ha0 ha1 hb0 hb1 hb0' hb1' <;> dsimp only
    · omega
    · omega
    · omega
    · omega
    · have := h.1 (show (⟨a.1 - 1, by omega⟩ : Fin (2 * m + 1)) ≤ ⟨b.1 - 1, by omega⟩ by
        change a.1 - 1 ≤ b.1 - 1; omega)
      change (φ ⟨a.1 - 1, by omega⟩).1 ≤ (φ ⟨b.1 - 1, by omega⟩).1 at this
      omega
    · have := (φ ⟨a.1 - 1, by omega⟩).2; omega
    · omega
    · omega
    · omega
  · intro ⟨r, hr⟩
    by_cases hr0 : r = 0
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.ext (by simp [padMap, hr0])⟩
    · by_cases hr1 : r ≤ 2 * m' + 1
      · obtain ⟨x, hx⟩ := h.2.1 ⟨r - 1, by omega⟩
        refine ⟨⟨x.1 + 1, by omega⟩, Fin.ext ?_⟩
        dsimp only [padMap]
        have h1 : x.1 + 1 ≠ 0 := by omega
        have h2 : x.1 + 1 ≤ 2 * m + 1 := by have := x.2; omega
        rw [dif_neg h1, dif_pos h2]
        have hidx : (⟨x.1 + 1 - 1, by omega⟩ : Fin (2 * m + 1)) = x := Fin.ext (by dsimp only; omega)
        have hxv : (φ x).1 = r - 1 := congrArg Fin.val hx
        dsimp only; rw [hidx, hxv]; omega
      · exact ⟨⟨2 * (m + 1), by omega⟩, Fin.ext (by
          dsimp only [padMap]
          have h1 : 2 * (m + 1) ≠ 0 := by omega
          have h2 : ¬ 2 * (m + 1) ≤ 2 * m + 1 := by omega
          rw [dif_neg h1, dif_neg h2]; dsimp only; omega)⟩
  · intro j
    dsimp only [padMap, padOpen]
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · by_cases hj1 : j.1 ≤ 2 * m + 1
      · rw [dif_neg hj0, dif_pos hj1, dif_neg hj0, dif_pos hj1]
        have hlt1 : (φ ⟨j.1 - 1, by omega⟩).1 + 1 ≠ 0 := by omega
        have hlt2 : (φ ⟨j.1 - 1, by omega⟩).1 + 1 ≤ 2 * m' + 1 := by have := (φ ⟨j.1 - 1, by omega⟩).2; omega
        dsimp only
        rw [dif_neg hlt1, dif_pos hlt2]
        have heq : (⟨(φ ⟨j.1 - 1, by omega⟩).1 + 1 - 1, by omega⟩ : Fin (2 * m' + 1)) =
            φ ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq, h.2.2.1]
      · rw [dif_neg hj0, dif_neg hj1, dif_neg hj0, dif_neg hj1]
        dsimp only
        rw [dif_neg (by omega), dif_neg (by omega)]
  · simp [padMap]
  · dsimp only [padMap]
    rw [dif_neg (by omega), dif_neg (by omega)]
  · intro j hj
    dsimp only [padMap]
    have h0 : j.1 ≠ 0 := by omega
    have h1 : j.1 ≤ 2 * m + 1 := by have := j.2; omega
    rw [dif_neg h0, dif_pos h1]
    dsimp only
    have := h.2.2.2 ⟨j.1 - 1, by omega⟩ (by dsimp only; omega)
    omega

private lemma closed_to_open {m m' : ℕ} {f : Fin (2 * m + 1) → C} {g' : Fin (2 * (m' + 1) + 1) → Option C}
    {Φ : Fin (2 * (m + 1) + 1) → Fin (2 * (m' + 1) + 1)}
    (hc : IsClosedCoarsening (m + 1) (padOpen f) (m' + 1) g' Φ) :
    ∃ (f' : Fin (2 * m' + 1) → C) (φ : Fin (2 * m + 1) → Fin (2 * m' + 1)),
      IsOpenCoarsening m f m' f' φ ∧
      (∀ r : Fin (2 * (m' + 1) + 1), g' r = padOpen f' r) ∧
      (∀ j : Fin (2 * (m + 1) + 1), (Φ j).1 = (padMap φ j).1) := by
  have hΦ_mid : ∀ j : Fin (2 * m + 1), 1 ≤ (Φ ⟨j.1 + 1, by omega⟩).1 ∧
      (Φ ⟨j.1 + 1, by omega⟩).1 ≤ 2 * m' + 1 := by
    intro j
    constructor
    · by_contra hlt
      have h0 : (Φ ⟨j.1 + 1, by omega⟩).1 = 0 := by omega
      have hpre := closed_even_preimage hc ⟨0, Nat.zero_lt_succ _⟩
      have h0eq : (Φ ⟨2 * 0, by omega⟩).1 = 2 * 0 := hc.2.2.2.1
      have hj_ev : (j.1 + 1) % 2 = 0 := by
        by_contra ho
        have := hc.2.2.2.2.2 ⟨j.1 + 1, by omega⟩ (by dsimp only; omega); omega
      have hu := hpre.unique (y₁ := ⟨(j.1 + 1) / 2, by omega⟩) (y₂ := ⟨0, Nat.zero_lt_succ _⟩) (by
        have hidx : (⟨2 * ((j.1 + 1) / 2), by omega⟩ : Fin (2 * (m + 1) + 1)) = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only; rw [hidx]; omega) h0eq
      have : (j.1 + 1) / 2 = 0 := congrArg Fin.val hu
      omega
    · by_contra hgt
      have htop : (Φ ⟨j.1 + 1, by omega⟩).1 = 2 * (m' + 1) := by
        have hlt_top := (Φ ⟨j.1 + 1, by omega⟩).2; omega
      have hpre := closed_even_preimage hc ⟨m' + 1, Nat.lt_succ_self _⟩
      have hteq : (Φ ⟨2 * (m + 1), by omega⟩).1 = 2 * (m' + 1) := hc.2.2.2.2.1
      have hj_ev : (j.1 + 1) % 2 = 0 := by
        by_contra ho
        have := hc.2.2.2.2.2 ⟨j.1 + 1, by omega⟩ (by dsimp only; omega); omega
      have hu := hpre.unique (y₁ := ⟨(j.1 + 1) / 2, by omega⟩) (y₂ := ⟨m + 1, Nat.lt_succ_self _⟩) (by
        have hidx : (⟨2 * ((j.1 + 1) / 2), by omega⟩ : Fin (2 * (m + 1) + 1)) = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        dsimp only; rw [hidx]; omega) hteq
      have : (j.1 + 1) / 2 = m + 1 := congrArg Fin.val hu
      have := j.2
      omega
  have hg_some : ∀ r : Fin (2 * m' + 1), ∃ c : C, g' ⟨r.1 + 1, by omega⟩ = some c := by
    intro r
    obtain ⟨x, hx⟩ := hc.2.1 ⟨r.1 + 1, by omega⟩
    have hx_val : (Φ x).1 = r.1 + 1 := congrArg Fin.val hx
    have hx0 : x.1 ≠ 0 := by
      intro h0
      have := hc.2.2.2.1
      rw [show x = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext h0] at hx_val; omega
    have hx1 : x.1 ≤ 2 * m + 1 := by
      by_contra hgt
      have ht : x = ⟨2 * (m + 1), by omega⟩ := Fin.ext (by dsimp only; have := x.2; omega)
      have := hc.2.2.2.2.1
      rw [ht] at hx_val; omega
    have hl : g' ⟨r.1 + 1, by omega⟩ = padOpen f x := by rw [← hx]; exact hc.2.2.1 x
    dsimp only [padOpen] at hl
    rw [dif_neg hx0, dif_pos hx1] at hl
    exact ⟨f ⟨x.1 - 1, by omega⟩, hl⟩
  let φ : Fin (2 * m + 1) → Fin (2 * m' + 1) := fun j =>
    ⟨(Φ ⟨j.1 + 1, by omega⟩).1 - 1, by have := hΦ_mid j; omega⟩
  let f' : Fin (2 * m' + 1) → C := fun r => Classical.choose (hg_some r)
  have hf'_eq : ∀ r : Fin (2 * m' + 1), g' ⟨r.1 + 1, by omega⟩ = some (f' r) := fun r =>
    Classical.choose_spec (hg_some r)
  have hopen : IsOpenCoarsening m f m' f' φ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab
      have := hc.1 (show (⟨a.1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) ≤ ⟨b.1 + 1, by omega⟩ by
        change a.1 + 1 ≤ b.1 + 1; omega)
      change (Φ ⟨a.1 + 1, by omega⟩).1 ≤ (Φ ⟨b.1 + 1, by omega⟩).1 at this
      change (Φ ⟨a.1 + 1, by omega⟩).1 - 1 ≤ (Φ ⟨b.1 + 1, by omega⟩).1 - 1
      omega
    · intro r
      obtain ⟨x, hx⟩ := hc.2.1 ⟨r.1 + 1, by omega⟩
      have hx_val : (Φ x).1 = r.1 + 1 := congrArg Fin.val hx
      have hx0 : x.1 ≠ 0 := by
        intro h0
        have := hc.2.2.2.1
        rw [show x = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext h0] at hx_val; omega
      have hx1 : x.1 ≤ 2 * m + 1 := by
        by_contra hgt
        have ht : x = ⟨2 * (m + 1), by omega⟩ := Fin.ext (by dsimp only; have := x.2; omega)
        have := hc.2.2.2.2.1
        rw [ht] at hx_val; omega
      refine ⟨⟨x.1 - 1, by omega⟩, Fin.ext ?_⟩
      change (Φ ⟨x.1 - 1 + 1, by omega⟩).1 - 1 = r.1
      have : (⟨x.1 - 1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) = x := Fin.ext (by dsimp only; omega)
      rw [this, hx_val]; omega
    · intro j
      have hlab := hc.2.2.1 ⟨j.1 + 1, by omega⟩
      have hm := hΦ_mid j
      have h1 : g' (Φ ⟨j.1 + 1, by omega⟩) = some (f' (φ j)) := by
        have := hf'_eq (φ j)
        have hidx : (⟨(φ j).1 + 1, by omega⟩ : Fin (2 * (m' + 1) + 1)) = Φ ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only [φ]; omega)
        rwa [hidx] at this
      have h2 : padOpen f ⟨j.1 + 1, by omega⟩ = some (f j) := by
        dsimp only [padOpen]
        rw [dif_neg (by omega), dif_pos (by have := j.2; omega)]
        exact congrArg (fun x => some (f x)) (Fin.ext (by dsimp only; omega))
      rw [h1, h2] at hlab
      exact Option.some.inj hlab
    · intro j hj
      have := hc.2.2.2.2.2 ⟨j.1 + 1, by omega⟩ (by dsimp only; omega)
      have hm := hΦ_mid j
      change ((Φ ⟨j.1 + 1, by omega⟩).1 - 1) % 2 = 0
      omega
  refine ⟨f', φ, hopen, ?_, ?_⟩
  · intro r
    dsimp only [padOpen]
    by_cases hr0 : r.1 = 0
    · rw [dif_pos hr0]
      have hlab := hc.2.2.1 ⟨0, Nat.zero_lt_succ _⟩
      have hΦ0 : Φ ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hc.2.2.2.1
      rw [show r = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext hr0, ← hΦ0, hlab]
      simp [padOpen]
    · by_cases hr1 : r.1 ≤ 2 * m' + 1
      · rw [dif_neg hr0, dif_pos hr1]
        have := hf'_eq ⟨r.1 - 1, by omega⟩
        have hidx : (⟨r.1 - 1 + 1, by omega⟩ : Fin (2 * (m' + 1) + 1)) = r := Fin.ext (by dsimp only; omega)
        rwa [hidx] at this
      · rw [dif_neg hr0, dif_neg hr1]
        have hlab := hc.2.2.1 ⟨2 * (m + 1), by omega⟩
        have hΦt : Φ ⟨2 * (m + 1), by omega⟩ = ⟨2 * (m' + 1), by omega⟩ := Fin.ext hc.2.2.2.2.1
        rw [show r = ⟨2 * (m' + 1), by omega⟩ from Fin.ext (by dsimp only; have := r.2; omega), ← hΦt, hlab]
        dsimp only [padOpen]
        rw [dif_neg (by omega), dif_neg (by omega)]
  · intro j
    dsimp only [padMap]
    by_cases hj0 : j.1 = 0
    · rw [dif_pos hj0]
      rw [show j = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext hj0, hc.2.2.2.1]
    · by_cases hj1 : j.1 ≤ 2 * m + 1
      · rw [dif_neg hj0, dif_pos hj1]
        have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * (m + 1) + 1)) = j := Fin.ext (by dsimp only; omega)
        have hm := hΦ_mid ⟨j.1 - 1, by omega⟩
        dsimp only [φ]
        rw [hidx]
        rw [hidx] at hm
        omega
      · rw [dif_neg hj0, dif_neg hj1]
        have ht : j = ⟨2 * (m + 1), by omega⟩ := Fin.ext (by dsimp only; have := j.2; omega)
        rw [ht, hc.2.2.2.2.1]

private lemma open_norm_iff_closed {m : ℕ} {f : Fin (2 * m + 1) → C} :
    IsOpenNormalized m f ↔ IsClosedNormalized (m + 1) (padOpen f) := by
  constructor
  · intro ho m' g' Φ hc
    by_cases hm0 : m' = 0
    · exfalso
      have hpre := closed_even_preimage hc ⟨0, Nat.zero_lt_succ _⟩
      have h0eq : (Φ ⟨2 * 0, by omega⟩).1 = 2 * 0 := hc.2.2.2.1
      have hteq : (Φ ⟨2 * (m + 1), by omega⟩).1 = 2 * 0 := by rw [hc.2.2.2.2.1, hm0]
      have hu := hpre.unique (y₁ := ⟨0, Nat.zero_lt_succ _⟩) (y₂ := ⟨m + 1, Nat.lt_succ_self _⟩) h0eq hteq
      have hval : (0 : ℕ) = m + 1 := by simpa using congrArg Fin.val hu
      omega
    · have hm' : m' = (m' - 1) + 1 := by omega
      let g'' : Fin (2 * ((m' - 1) + 1) + 1) → Option C := fun r => g' ⟨r.1, by omega⟩
      let Φ'' : Fin (2 * (m + 1) + 1) → Fin (2 * ((m' - 1) + 1) + 1) := fun j => ⟨(Φ j).1, by have := (Φ j).2; omega⟩
      have hc'' : IsClosedCoarsening (m + 1) (padOpen f) ((m' - 1) + 1) g'' Φ'' := by
        refine ⟨hc.1, ?_, hc.2.2.1, hc.2.2.2.1, ?_, hc.2.2.2.2.2⟩
        · intro ⟨r, hr⟩
          obtain ⟨x, hx⟩ := hc.2.1 ⟨r, by omega⟩
          have hxv : (Φ x).1 = r := congrArg Fin.val hx
          exact ⟨x, Fin.ext hxv⟩
        · dsimp only [Φ'']; rw [hc.2.2.2.2.1]; omega
      obtain ⟨f', φ, hopen, _, _⟩ := closed_to_open hc''
      have := ho (m' - 1) f' φ hopen
      omega
  · intro hc m' f' φ hopen
    have := hc (m' + 1) (padOpen f') (padMap φ) (open_to_closed hopen)
    omega

end Open

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_13758.main := by
  refine ⟨?_, ?_⟩
  · intro C m f
    refine ⟨?_, closed_norm_iff, closed_nf f⟩
    intro m' f' φ hc
    exact ⟨closed_even_preimage hc, closed_id_of_eq hc⟩
  · intro C m f
    refine ⟨?_, ?_, ?_⟩
    · intro m' f' φ hopen
      have hc := open_to_closed hopen
      have h0 : (φ ⟨0, Nat.zero_lt_succ _⟩).1 = 0 := by
        have hpre := closed_even_preimage hc ⟨0, Nat.zero_lt_succ _⟩
        have := (hopen.2.2.2 ⟨0, Nat.zero_lt_succ _⟩ rfl)
        have h1 : (padMap φ ⟨1, by omega⟩).1 = (φ ⟨0, Nat.zero_lt_succ _⟩).1 + 1 := by
          dsimp only [padMap]; rw [dif_neg (by omega), dif_pos (by omega)]
        -- direct: preimage of 0 is {0}, and preimage of 1 must contain 1!
        obtain ⟨x, hx⟩ := hc.2.1 ⟨1, by omega⟩
        have hxv : (padMap φ x).1 = 1 := congrArg Fin.val hx
        have hx0 : x.1 ≠ 0 := by
          intro h0'; rw [show x = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext h0', hc.2.2.2.1] at hxv; omega
        have hx1 : (padMap φ ⟨1, by omega⟩).1 ≤ 1 := by
          have := hc.1 (show (⟨1, by omega⟩ : Fin (2 * (m + 1) + 1)) ≤ x by change 1 ≤ x.1; omega)
          change (padMap φ ⟨1, by omega⟩).1 ≤ (padMap φ x).1 at this; omega
        omega
      have ht : (φ ⟨2 * m, by omega⟩).1 = 2 * m' := by
        obtain ⟨x, hx⟩ := hc.2.1 ⟨2 * m' + 1, by omega⟩
        have hxv : (padMap φ x).1 = 2 * m' + 1 := congrArg Fin.val hx
        have hxt : x.1 ≤ 2 * m + 1 := by
          by_contra hgt
          have : x = ⟨2 * (m + 1), by omega⟩ := Fin.ext (by dsimp only; have := x.2; omega)
          rw [this, hc.2.2.2.2.1] at hxv; omega
        have h1 : 2 * m' + 1 ≤ (padMap φ ⟨2 * m + 1, by omega⟩).1 := by
          have := hc.1 (show x ≤ ⟨2 * m + 1, by omega⟩ from hxt)
          change (padMap φ x).1 ≤ (padMap φ ⟨2 * m + 1, by omega⟩).1 at this; omega
        have h2 : (padMap φ ⟨2 * m + 1, by omega⟩).1 = (φ ⟨2 * m, by omega⟩).1 + 1 := by
          dsimp only [padMap]; rw [dif_neg (by omega), dif_pos (by omega)]
          rfl
        have h3 := (φ ⟨2 * m, by omega⟩).2
        omega
      refine ⟨h0, ht, ?_⟩
      intro heq j
      have hid := closed_id_of_eq hc (by omega) ⟨j.1 + 1, by omega⟩
      dsimp only [padMap] at hid
      rw [dif_neg (by omega), dif_pos (by have := j.2; omega)] at hid
      have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin (2 * m + 1)) = j := Fin.ext (by dsimp only; omega)
      dsimp only at hid; rw [hidx] at hid; omega
    · rw [open_norm_iff_closed, closed_norm_iff]
      constructor
      · intro hall i hi ⟨h1, h2⟩
        apply hall (i + 1) (by omega) (by omega)
        have ha : padOpen f ⟨2 * (i + 1) - 1, by omega⟩ = some (f ⟨2 * i, by omega⟩) := by
          dsimp only [padOpen]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun x => some (f x)) (Fin.ext (by dsimp only; omega))
        have hb : padOpen f ⟨2 * (i + 1), by omega⟩ = some (f ⟨2 * i + 1, by omega⟩) := by
          dsimp only [padOpen]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun x => some (f x)) (Fin.ext (by dsimp only; omega))
        have hc' : padOpen f ⟨2 * (i + 1) + 1, by omega⟩ = some (f ⟨2 * i + 2, by omega⟩) := by
          dsimp only [padOpen]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun x => some (f x)) (Fin.ext (by dsimp only; omega))
        rw [ha, hb, hc', h1, h2]; exact ⟨rfl, rfl⟩
      · intro hall i h0 hi ⟨h1, h2⟩
        apply hall (i - 1) (by omega)
        have ha : padOpen f ⟨2 * i - 1, by omega⟩ = some (f ⟨2 * (i - 1), by omega⟩) := by
          dsimp only [padOpen]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun x => some (f x)) (Fin.ext (by dsimp only; omega))
        have hb : padOpen f ⟨2 * i, by omega⟩ = some (f ⟨2 * (i - 1) + 1, by omega⟩) := by
          dsimp only [padOpen]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun x => some (f x)) (Fin.ext (by dsimp only; omega))
        have hc' : padOpen f ⟨2 * i + 1, by omega⟩ = some (f ⟨2 * (i - 1) + 2, by omega⟩) := by
          dsimp only [padOpen]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun x => some (f x)) (Fin.ext (by dsimp only; omega))
        rw [ha, hb] at h1; rw [hb, hc'] at h2
        exact ⟨Option.some.inj h1, Option.some.inj h2⟩
    · obtain ⟨M', g', Φ, hc, hnorm, huniq⟩ := closed_nf (padOpen f)
      have hM'pos : 1 ≤ M' := by
        by_contra h0
        have hM0 : M' = 0 := by omega
        obtain ⟨x, hx⟩ := hc.2.1 ⟨0, by omega⟩
        have h0eq := hc.2.2.2.1
        have hteq : (Φ ⟨2 * (m + 1), by omega⟩).1 = 0 := by rw [hc.2.2.2.2.1, hM0]
        have hodd := hc.2.2.2.2.2 ⟨1, by omega⟩ rfl
        have := (Φ ⟨1, by omega⟩).2
        omega
      let m' : ℕ := M' - 1
      have hM'eq : M' = m' + 1 := by omega
      let g'' : Fin (2 * (m' + 1) + 1) → Option C := fun r => g' ⟨r.1, by omega⟩
      let Φ'' : Fin (2 * (m + 1) + 1) → Fin (2 * (m' + 1) + 1) := fun j => ⟨(Φ j).1, by have := (Φ j).2; omega⟩
      have hc'' : IsClosedCoarsening (m + 1) (padOpen f) (m' + 1) g'' Φ'' := by
        refine ⟨hc.1, ?_, hc.2.2.1, hc.2.2.2.1, ?_, hc.2.2.2.2.2⟩
        · intro ⟨r, hr⟩
          obtain ⟨x, hx⟩ := hc.2.1 ⟨r, by omega⟩
          have hxv : (Φ x).1 = r := congrArg Fin.val hx
          exact ⟨x, Fin.ext hxv⟩
        · dsimp only [Φ'']; rw [hc.2.2.2.2.1]; omega
      obtain ⟨f', φ, hopen, hg_eq, hΦ_eq⟩ := closed_to_open hc''
      have hnorm_open : IsOpenNormalized m' f' := by
        rw [open_norm_iff_closed, closed_norm_iff]
        rw [closed_norm_iff] at hnorm
        intro k hk0 hkm ⟨h1, h2⟩
        apply hnorm k hk0 (by omega)
        have hv : ∀ t : ℕ, (ht : t < 2 * (m' + 1) + 1) →
            padOpen f' ⟨t, ht⟩ = g' ⟨t, by omega⟩ := fun t ht => (hg_eq ⟨t, ht⟩).symm
        rw [← hv (2 * k - 1) (by omega), ← hv (2 * k) (by omega), ← hv (2 * k + 1) (by omega)]
        exact ⟨h1, h2⟩
      refine ⟨m', f', φ, hopen, hnorm_open, ?_⟩
      intro m'' f'' ψ hψ hψ_norm
      have hψ_closed := open_to_closed hψ
      have hψ_cnorm : IsClosedNormalized (m'' + 1) (padOpen f'') := open_norm_iff_closed.mp hψ_norm
      obtain ⟨heM, hmap_eq, hval_eq⟩ := huniq (m'' + 1) (padOpen f'') (padMap ψ) hψ_closed hψ_cnorm
      have hem'' : m'' = m' := by omega
      refine ⟨hem'', ?_, ?_⟩
      · intro j
        have hm := hmap_eq ⟨j.1 + 1, by omega⟩
        have h1 : (padMap ψ ⟨j.1 + 1, by omega⟩).1 = (ψ j).1 + 1 := by
          dsimp only [padMap]; rw [dif_neg (by omega), dif_pos (by have := j.2; omega)]
          rfl
        have h2 : (Φ ⟨j.1 + 1, by omega⟩).1 = (φ j).1 + 1 := by
          have := hΦ_eq ⟨j.1 + 1, by omega⟩
          dsimp only [padMap, Φ''] at this
          rw [dif_neg (by omega), dif_pos (by have := j.2; omega)] at this
          simpa using this
        omega
      · intro j
        have hv := hval_eq ⟨j.1 + 1, by omega⟩
        have h1 : padOpen f'' ⟨j.1 + 1, by omega⟩ = some (f'' ⟨j.1, by omega⟩) := by
          dsimp only [padOpen]; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun x => some (f'' x)) (Fin.ext (by dsimp only; omega))
        have h2 : g' ⟨j.1 + 1, by omega⟩ = some (f' j) := by
          have := hg_eq ⟨j.1 + 1, by omega⟩
          dsimp only [padOpen, g''] at this
          rw [dif_neg (by omega), dif_pos (by omega)] at this
          rw [this]
          exact congrArg (fun x => some (f' x)) (Fin.ext (by dsimp only; omega))
        rw [h1, h2] at hv
        exact Option.some.inj hv
