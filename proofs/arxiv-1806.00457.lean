import OMAStatements.S_arxiv_1806_00457
import Mathlib

open OMA.S_arxiv_1806_00457

private lemma orderEmb_val_ge {n : ℕ} (f : Fin n ↪o Fin (n + 1)) (j : Fin n) :
    j.val ≤ (f j).val := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : f j.castSucc < f j.succ := f.strictMono Fin.castSucc_lt_succ
      have hval : (f j.castSucc).val < (f j.succ).val := hlt
      simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
      omega

private lemma prodMap_eval {c n : ℕ} (f : Fin n ↪o Fin (n + 1)) (e : Fin c × Fin n) :
    ((Function.Embedding.refl (Fin c)).prodMap f.toEmbedding) e = (e.1, f e.2) := rfl

private lemma rowWeight_rename {c n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (k : Fin c) (u : Exponents c n) :
    rowWeight i k (rename f u) = rowWeight i k u := by
  unfold rowWeight rename
  rw [Finsupp.support_embDomain, Finset.sup_map]
  apply Finset.sup_congr rfl
  intro e _
  simp only [Function.comp_apply, Finsupp.embDomain_apply_self]
  change (if e.1 = k ∧ i ≤ (f e.2).val then u e else 0) =
    if e.1 = k ∧ i ≤ e.2.val then u e else 0
  have hiff : i ≤ (f e.2).val ↔ i ≤ e.2.val := by
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      have := hf e.2 hlt
      omega
    · intro h
      exact le_trans h (orderEmb_val_ge f e.2)
  simp [hiff]

private lemma weight_rename {c n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (u : Exponents c n) :
    weight i (rename f u) = weight i u := by
  unfold weight
  apply Finset.sup_congr rfl
  intro k _
  exact rowWeight_rename f hf k u

private lemma rowWeight_mono {c n i : ℕ} {k : Fin c} {u v : Exponents c n} (h : u ≤ v) :
    rowWeight i k u ≤ rowWeight i k v := by
  unfold rowWeight
  refine Finset.sup_le fun e he => ?_
  have hev : e ∈ v.support := Finsupp.support_mono h he
  refine le_trans ?_ (Finset.le_sup (f := fun e => if e.1 = k ∧ i ≤ e.2.val then v e else 0) hev)
  split_ifs
  · exact h e
  · exact le_rfl

private lemma weight_mono {c n i : ℕ} {u v : Exponents c n} (h : u ≤ v) :
    weight i u ≤ weight i v := by
  unfold weight
  refine Finset.sup_le fun k hk => ?_
  exact le_trans (rowWeight_mono h) (Finset.le_sup (f := fun k => rowWeight i k v) hk)

private lemma rename_eq_zero_iff {c n : ℕ} (f : Fin n ↪o Fin (n + 1)) (u : Exponents c n) :
    rename f u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext e
    have h1 := congrArg (fun g : Exponents c (n + 1) => g (e.1, f e.2)) h
    dsimp only [rename] at h1
    rw [← prodMap_eval f e, Finsupp.embDomain_apply_self] at h1
    exact h1
  · rintro rfl
    ext x
    simp [rename]

private lemma support_rename_ge_iff {c n i : ℕ} (f : Fin n ↪o Fin (n + 1))
    (hf : ∀ j : Fin n, j.val < i → (f j).val = j.val) (u : Exponents c n) :
    (∀ e ∈ (rename f u).support, i ≤ e.2.val) ↔ (∀ e ∈ u.support, i ≤ e.2.val) := by
  unfold rename
  rw [Finsupp.support_embDomain]
  simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h e he
    have h1 : i ≤ (f e.2).val := h e he
    by_contra hlt
    push Not at hlt
    have := hf e.2 hlt
    omega
  · intro h e he
    change i ≤ (f e.2).val
    exact le_trans (h e he) (orderEmb_val_ge f e.2)

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_00457.main := by
  intro c n i G H _ hGanti hHanti hgen
  have hH_eq_rename : ∀ w ∈ H, ∃ u ∈ G, ∃ f : Fin n ↪o Fin (n + 1),
      (∀ j : Fin n, j.val < i → (f j).val = j.val) ∧ w = rename f u := by
    intro w hw
    obtain ⟨u, huG, f, hf, hle⟩ := (hgen w).mp ⟨w, hw, le_rfl⟩
    obtain ⟨w', hw'H, hw'le⟩ := (hgen (rename f u)).mpr ⟨u, huG, f, hf, le_rfl⟩
    have hww' : w' = w := hHanti w' hw'H w hw (le_trans hw'le hle)
    rw [hww'] at hw'le
    exact ⟨u, huG, f, hf, le_antisymm hw'le hle⟩
  have hrow_le : ∀ k, H.sup (rowWeight i k) ≤ G.sup (rowWeight i k) := by
    intro k
    refine Finset.sup_le fun w hw => ?_
    obtain ⟨u, huG, f, hf, rfl⟩ := hH_eq_rename w hw
    rw [rowWeight_rename f hf k u]
    exact Finset.le_sup huG
  have hsup_weight_le : H.sup (weight i) ≤ G.sup (weight i) := by
    refine Finset.sup_le fun w hw => ?_
    obtain ⟨u, huG, f, hf, rfl⟩ := hH_eq_rename w hw
    rw [weight_rename f hf u]
    exact Finset.le_sup huG
  refine ⟨hrow_le, ?_⟩
  classical
  unfold omegaWeight
  dsimp only
  set PG := G.filter (fun u => u ≠ 0 ∧ ∀ e ∈ u.support, i ≤ e.2.val)
  set PH := H.filter (fun u => u ≠ 0 ∧ ∀ e ∈ u.support, i ≤ e.2.val)
  split_ifs with hPH hPG hPG
  · refine Finset.le_inf' hPG _ fun u huPG => ?_
    have huG : u ∈ G := (Finset.mem_filter.mp huPG).1
    have hu_prop := (Finset.mem_filter.mp huPG).2
    let f0 : Fin n ↪o Fin (n + 1) := Fin.castSuccOrderEmb
    have hf0 : ∀ j : Fin n, j.val < i → (f0 j).val = j.val := fun _ _ => rfl
    obtain ⟨w0, hw0H, hw0le⟩ := (hgen (rename f0 u)).mpr ⟨u, huG, f0, hf0, le_rfl⟩
    have hw0_ne : w0 ≠ 0 := by
      intro h0
      obtain ⟨u', hu'G, f', _, hren⟩ := hH_eq_rename w0 hw0H
      rw [h0] at hren
      have hu'0 : u' = 0 := (rename_eq_zero_iff f' u').mp hren.symm
      have : u' = u := hGanti u' hu'G u huG (by rw [hu'0]; exact bot_le)
      exact hu_prop.1 (by rw [← this, hu'0])
    have hw0_supp : ∀ e ∈ w0.support, i ≤ e.2.val := by
      intro e he
      have he' : e ∈ (rename f0 u).support := Finsupp.support_mono hw0le he
      exact (support_rename_ge_iff f0 hf0 u).mpr hu_prop.2 e he'
    have hw0PH : w0 ∈ PH := Finset.mem_filter.mpr ⟨hw0H, hw0_ne, hw0_supp⟩
    calc PH.inf' hPH (weight i)
        ≤ weight i w0 := Finset.inf'_le (weight i) hw0PH
      _ ≤ weight i (rename f0 u) := weight_mono hw0le
      _ = weight i u := weight_rename f0 hf0 u
  · exfalso
    obtain ⟨w, hwPH⟩ := hPH
    have hwH := (Finset.mem_filter.mp hwPH).1
    have hw_prop := (Finset.mem_filter.mp hwPH).2
    obtain ⟨u, huG, f, hf, rfl⟩ := hH_eq_rename w hwH
    have hu_ne : u ≠ 0 := fun h0 => hw_prop.1 ((rename_eq_zero_iff f u).mpr h0)
    have hu_supp := (support_rename_ge_iff f hf u).mp hw_prop.2
    exact hPG ⟨u, Finset.mem_filter.mpr ⟨huG, hu_ne, hu_supp⟩⟩
  · exfalso
    obtain ⟨u, huPG⟩ := hPG
    have huG := (Finset.mem_filter.mp huPG).1
    have hu_prop := (Finset.mem_filter.mp huPG).2
    let f0 : Fin n ↪o Fin (n + 1) := Fin.castSuccOrderEmb
    have hf0 : ∀ j : Fin n, j.val < i → (f0 j).val = j.val := fun _ _ => rfl
    obtain ⟨w0, hw0H, hw0le⟩ := (hgen (rename f0 u)).mpr ⟨u, huG, f0, hf0, le_rfl⟩
    have hw0_ne : w0 ≠ 0 := by
      intro h0
      obtain ⟨u', hu'G, f', _, hren⟩ := hH_eq_rename w0 hw0H
      rw [h0] at hren
      have hu'0 : u' = 0 := (rename_eq_zero_iff f' u').mp hren.symm
      have : u' = u := hGanti u' hu'G u huG (by rw [hu'0]; exact bot_le)
      exact hu_prop.1 (by rw [← this, hu'0])
    have hw0_supp : ∀ e ∈ w0.support, i ≤ e.2.val := by
      intro e he
      have he' : e ∈ (rename f0 u).support := Finsupp.support_mono hw0le he
      exact (support_rename_ge_iff f0 hf0 u).mpr hu_prop.2 e he'
    exact hPH ⟨w0, Finset.mem_filter.mpr ⟨hw0H, hw0_ne, hw0_supp⟩⟩
  · exact hsup_weight_le
