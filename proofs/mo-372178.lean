import OMAStatements.S_mo_372178

open OMA.S_mo_372178

private def pidx (n : ℕ) : ℕ := 2^(n+1)

private theorem pidx_mono : StrictMono pidx := by
  intro a b h
  exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem pidx_prim : Primrec pidx :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2) Primrec.succ

private theorem pad_eval (U : Numbering) (n x : ℕ) :
    padded U (pidx n) x = U n x := by
  simp [padded, pidx]

private theorem pad_mem (U : Numbering) (e x : ℕ) :
    produces (padded U) x e ↔ ∃ n, e = pidx n ∧ produces U x n := by
  constructor
  · intro h
    unfold produces padded at h
    split at h
    next hh =>
      refine ⟨Nat.log2 e - 1, ?_, h⟩
      have he : Nat.log2 e - 1 + 1 = Nat.log2 e := by omega
      simpa [pidx, he] using hh.2.symm
    next => exact (Part.notMem_none x h).elim
  · rintro ⟨n, rfl, hn⟩
    simpa [produces, pad_eval] using hn

private theorem pad_part (U : Numbering) (hU : Partrec₂ U) : Partrec₂ (padded U) := by
  let f : ℕ → ℕ → Option ℕ := fun e n => if e = pidx n then some n else none
  have hf : Primrec₂ f := by
    exact (Primrec.ite (Primrec.eq.comp Primrec.fst (pidx_prim.comp Primrec.snd))
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂
  have hr : Partrec fun e => Nat.rfindOpt (f e) := Partrec.rfindOpt hf.to_comp
  have hm (e n : ℕ) : n ∈ Nat.rfindOpt (f e) ↔ e = pidx n := by
    have aux (k a : ℕ) : a ∈ f e k ↔ e = pidx k ∧ a = k := by
      by_cases h : e = pidx k <;> simp [f, h, eq_comm]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Nat.rfindOpt_spec h
      obtain ⟨he, rfl⟩ := (aux k n).mp hk
      exact he
    · intro h
      have hd := Nat.rfindOpt_dom.mpr ⟨n, n, (aux n n).mpr ⟨h, rfl⟩⟩
      obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem hd)
      obtain ⟨he, ha⟩ := (aux k _).mp hk
      have : k = n := pidx_mono.injective (he.symm.trans h)
      rw [← this, ← ha]
      exact Part.get_mem hd
  have hb : Partrec (fun p : ℕ × ℕ =>
      (Nat.rfindOpt (f p.1)).bind (fun n => U n p.2)) :=
    Partrec.bind (hr.comp Computable.fst)
      (hU.comp₂ Computable.snd.to₂ (Computable.snd.comp₂ Computable.fst.to₂))
  unfold Partrec₂
  refine hb.of_eq ?_
  intro ⟨e, z⟩
  apply Part.ext
  intro x
  rw [Part.mem_bind_iff]
  change (∃ n, n ∈ Nat.rfindOpt (f e) ∧ x ∈ U n z) ↔ x ∈ padded U e z
  simp only [hm]
  constructor
  · rintro ⟨n, rfl, hn⟩
    simpa [pad_eval] using hn
  · intro h
    unfold padded at h
    split at h
    next hh =>
      refine ⟨Nat.log2 e - 1, ?_, h⟩
      have he : Nat.log2 e - 1 + 1 = Nat.log2 e := by omega
      simpa [pidx, he] using hh.2.symm
    next => exact (Part.notMem_none x h).elim

private theorem outputs (U : Numbering) (h : Acceptable U) (x : ℕ) :
    ∃ e, produces U x e := by
  obtain ⟨t, _, ht⟩ := h.2 (fun _ _ => Part.some x)
    ((Computable.const x : Computable (fun _ : ℕ × ℕ => x)).partrec.to₂)
  exact ⟨t 0, by simpa [produces, ← ht 0]⟩

private theorem min_index (U : Numbering) (h : Acceptable U) (x : ℕ) :
    produces U x (index U x) := Nat.sInf_mem (outputs U h x)

private theorem min_le {U : Numbering} {x e : ℕ} (h : produces U x e) :
    index U x ≤ e := Nat.sInf_le h

private theorem bit_mono : Monotone bitLength := by
  intro a b h
  unfold bitLength
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

private theorem comp_eq (U : Numbering) (h : Acceptable U) (x : ℕ) :
    complexity U x = bitLength (index U x) := by
  have hmem : bitLength (index U x) ∈ {l | ∃ e, produces U x e ∧ l = bitLength e} :=
    ⟨index U x, min_index U h x, rfl⟩
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨_, hmem⟩
  rintro l ⟨e, he, rfl⟩
  exact bit_mono (min_le he)

private theorem pidx_bits (n : ℕ) : bitLength (pidx n) = n+2 := by
  unfold bitLength pidx
  have hp : 1 < (2 : ℕ)^(n+1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ n+1 by omega)
    simpa using this
  have hl : Nat.log2 (2^(n+1)+1) = n+1 := by
    apply (Nat.log2_eq_iff (by omega)).2
    constructor
    · omega
    · rw [pow_succ]
      omega
  omega

private theorem twice_le_pow (k : ℕ) : 2*k ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      rw [pow_succ]
      omega

private theorem large_index (U : Numbering) (h : Acceptable U) (N : ℕ) :
    ∃ x, N ≤ index U x := by
  by_contra hh
  push_neg at hh
  let g : Fin (N+1) → Fin N := fun i => ⟨index U i, hh i⟩
  have hg : Function.Injective g := by
    intro a b hab
    have he : index U a = index U b := congrArg Fin.val hab
    apply Fin.ext
    exact Part.mem_unique (min_index U h a) (he.symm ▸ min_index U h b)
  have hc := Fintype.card_le_of_injective g hg
  simp at hc

theorem OMA.solution : type_of% @OMA.S_mo_372178.main := by
  constructor
  · intro U hU
    have hP : Acceptable (padded U) := by
      refine ⟨pad_part U hU.1, ?_⟩
      intro V hV
      obtain ⟨t, ht, he⟩ := hU.2 V hV
      refine ⟨pidx ∘ t, pidx_prim.to_comp.comp ht, ?_⟩
      intro i
      funext x
      simpa [Function.comp_def, pad_eval] using congrFun (he i) x
    have hi (x : ℕ) : index (padded U) x = pidx (index U x) := by
      apply le_antisymm
      · exact min_le ((pad_mem U _ _).2 ⟨_, rfl, min_index U hU x⟩)
      · obtain ⟨n, hn, hp⟩ := (pad_mem U _ _).1 (min_index _ hP x)
        rw [hn]
        exact pidx_mono.monotone (min_le hp)
    have hc (x : ℕ) : complexity (padded U) x = index U x + 2 := by
      rw [comp_eq _ hP, hi, pidx_bits]
    refine ⟨fun x => ⟨min_index U hU x, comp_eq U hU x⟩, hP,
      fun x => ⟨hi x, hc x⟩, ?_⟩
    intro C
    obtain ⟨x, hx⟩ := large_index U hU (2*C+2)
    refine ⟨x, ?_⟩
    rw [comp_eq U hU, hc]
    unfold bitLength
    have hp := twice_le_pow (Nat.log2 (index U x+1))
    have hl := Nat.log2_self_le (n := index U x+1) (by omega)
    omega
  · intro U V C t hU ht hb x
    rw [comp_eq U hU]
    have hp : produces V x (t (index U x)) := by
      unfold produces
      rw [← ht]
      exact min_index U hU x
    exact (Nat.sInf_le (s := {l | ∃ e, produces V x e ∧ l = bitLength e})
      ⟨_, hp, rfl⟩).trans (hb _)
