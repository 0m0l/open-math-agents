import OMAReductions.R_Erdos1169_erdos_1169_variants_finite_blue_target_R1

-- Step Erdos1169.erdos_1169.variants.finite_blue_target.R1.H2: hypothesis H2 of reduction Erdos1169.erdos_1169.variants.finite_blue_target.R1
-- Credit: @pankajarm

/-!
# Countable free transversal of bounded double-limit sets (`Erdos1169` R1.H2)

Enumerates the countable family `Y` and recursively selects points `(t_n, c_n) ∈ Y (e n)` with
`c_n < t_n` avoiding all previously selected columns and directed neighborhoods `F`.
-/

open Set

theorem OMA.solution : OMA.R_Erdos1169_erdos_1169_variants_finite_blue_target_R1.H2 := by
  classical
  intro F hinj hdir μ ι hι Y tag _hle hlim hbelow
  by_cases hneι : Nonempty ι
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    let α := (Ordinal.omega 1 : Ordinal.{0}).ToType
    let V := α × α
    let PropAt (n : ℕ) (prev : ∀ k < n, V) (p : V) : Prop :=
      p ∈ Y (e n) ∧ p.2 < p.1 ∧
        (∀ k (hk : k < n), (prev k hk).2 < tag (e n) → (prev k hk).2 < p.2) ∧
        (∀ k (hk : k < n), p ∉ F (prev k hk))
    have hstep : ∀ (n : ℕ) (prev : ∀ k < n, V), ∃ p : V, PropAt n prev p := by
      intro n prev
      set τ := tag (e n) with hτ_def
      obtain ⟨⟨bInit, hbInit⟩, hdl⟩ := hlim (e n)
      -- Step 1: pick b₀ < τ dominating all prior columns that lie below τ
      let bOf (k : Fin n) : α :=
        if (prev k.val k.isLt).2 < τ then (prev k.val k.isLt).2 else bInit
      have hbOf_lt : ∀ k : Fin n, bOf k < τ := by
        intro k
        dsimp only [bOf]
        split_ifs with h
        · exact h
        · exact hbInit
      let Sb : Finset α := insert bInit (Finset.univ.image bOf)
      let b₀ : α := Sb.max' (Finset.insert_nonempty _ _)
      have hb₀_lt : b₀ < τ := by
        rw [Finset.max'_lt_iff]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hbInit
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'
          exact hbOf_lt k
      -- Step 2: choose column c with b₀ < c < τ witnessing the double-limit property
      obtain ⟨c, hbc, hc_lt, hcol⟩ := hdl b₀ hb₀_lt
      -- Step 3: pick a₀ < τ with c ≤ a₀ dominating any height t < τ with (t, c) ∈ F (prev k)
      let aOf (k : Fin n) : α :=
        if h : ∃ t : α, t < τ ∧ (t, c) ∈ F (prev k.val k.isLt) then h.choose else c
      have haOf_lt : ∀ k : Fin n, aOf k < τ := by
        intro k
        dsimp only [aOf]
        split_ifs with h
        · exact h.choose_spec.1
        · exact hc_lt
      let Sa : Finset α := insert c (Finset.univ.image aOf)
      let a₀ : α := Sa.max' (Finset.insert_nonempty _ _)
      have ha₀_lt : a₀ < τ := by
        rw [Finset.max'_lt_iff]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hc_lt
        · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'
          exact haOf_lt k
      have hc_le_a₀ : c ≤ a₀ := Finset.le_max' Sa c (Finset.mem_insert_self _ _)
      -- Step 4: choose height t with a₀ < t < τ and (t, c) ∈ Y (e n)
      obtain ⟨t, hat, ht_lt, htc_mem⟩ := hcol a₀ ha₀_lt
      refine ⟨(t, c), htc_mem, hc_le_a₀.trans_lt hat, ?_, ?_⟩
      · intro k hk hlt
        have hmem : bOf ⟨k, hk⟩ ∈ Sb :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem bOf (Finset.mem_univ _))
        have hle : bOf ⟨k, hk⟩ ≤ b₀ := Finset.le_max' Sb _ hmem
        have heq : bOf ⟨k, hk⟩ = (prev k hk).2 := by
          dsimp only [bOf]
          rw [if_pos hlt]
        exact (heq ▸ hle).trans_lt hbc
      · intro k hk hmemF
        have hex : ∃ t' : α, t' < τ ∧ (t', c) ∈ F (prev k hk) := ⟨t, ht_lt, hmemF⟩
        have ha_eq : aOf ⟨k, hk⟩ = hex.choose := dif_pos hex
        have hpair_eq : (t, c) = (hex.choose, c) :=
          hinj (prev k hk) hmemF hex.choose_spec.2 rfl
        have ht_eq : t = aOf ⟨k, hk⟩ := ha_eq ▸ congrArg Prod.fst hpair_eq
        have hmemSa : aOf ⟨k, hk⟩ ∈ Sa :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem aOf (Finset.mem_univ _))
        have hle : t ≤ a₀ := ht_eq ▸ Finset.le_max' Sa _ hmemSa
        exact hat.not_ge hle
    let seq : ℕ → V :=
      Nat.lt_wfRel.wf.fix (fun n prev => (hstep n prev).choose)
    have hseq : ∀ n : ℕ, PropAt n (fun k _ => seq k) (seq n) := by
      intro n
      have heq : seq n = (hstep n (fun k _ => seq k)).choose :=
        WellFounded.fix_eq Nat.lt_wfRel.wf (fun n prev => (hstep n prev).choose) n
      rw [heq]
      exact (hstep n (fun k _ => seq k)).choose_spec
    refine ⟨range seq, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact mem_iUnion.mpr ⟨e n, (hseq n).1⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hcol
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · exfalso
        by_cases hlt : (seq m).2 < tag (e n)
        · exact ((hseq n).2.2.1 m hmn hlt).ne hcol
        · have hsn : (seq n).2 < tag (e n) := (hbelow (e n) (seq n) (hseq n).1).2
          exact hlt (hcol ▸ hsn)
      · rfl
      · exfalso
        by_cases hlt : (seq n).2 < tag (e m)
        · exact ((hseq m).2.2.1 n hnm hlt).ne hcol.symm
        · have hsm : (seq m).2 < tag (e m) := (hbelow (e m) (seq m) (hseq m).1).2
          exact hlt (hcol.symm ▸ hsm)
    · rintro p q ⟨m, rfl⟩ ⟨n, rfl⟩ hmemF
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hd := hdir (seq m) (seq n) hmemF
        have hm_lt : (seq m).2 < tag (e n) :=
          ((hseq m).2.1.trans hd.1).trans (hbelow (e n) (seq n) (hseq n).1).1
        have hcol_lt := (hseq n).2.2.1 m hmn hm_lt
        exact (hcol_lt.trans hd.2).false
      · exact lt_irrefl _ (hdir _ _ hmemF).1
      · exact (hseq m).2.2.2 n hnm hmemF
    · intro i
      obtain ⟨n, rfl⟩ := he i
      exact ⟨seq n, ⟨n, rfl⟩, (hseq n).1⟩
  · refine ⟨∅, empty_subset _, injOn_empty _, fun _ _ hp => hp.elim, fun i => (hneι ⟨i⟩).elim⟩
