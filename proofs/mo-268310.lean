import OMAStatements.S_mo_268310

open Cardinal Ordinal OMA.S_mo_268310

theorem OMA.solution : type_of% @OMA.S_mo_268310.main := by
  intro α hα
  have hc : ℵ₀ < ((#α) ^ ℵ₀).ord.cof :=
    lt_cof_ord_power le_rfl (one_lt_aleph0.trans_le hα)
  have he : #(CountableSubsets α) = (#α) ^ ℵ₀ := by
    rw [← mk_nat, power_def]
    apply le_antisymm
    · have enum (s : CountableSubsets α) : Nonempty (ℕ ≃ ↥s.val) :=
        Cardinal.eq.mp (mk_nat.trans s.property.symm)
      let e (s : CountableSubsets α) := Classical.choice (enum s)
      let F (s : CountableSubsets α) (n : ℕ) : α := e s n
      have hr (s : CountableSubsets α) : Set.range (F s) = s.val := by
        ext x
        constructor
        · rintro ⟨n, rfl⟩
          exact (e s n).property
        · intro hx
          exact ⟨(e s).symm ⟨x, hx⟩, congrArg Subtype.val ((e s).apply_symm_apply ⟨x, hx⟩)⟩
      apply mk_le_of_injective (f := F)
      intro s t h
      exact Subtype.ext (by rw [← hr s, ← hr t, h])
    · have hp : #(α × ℕ) = #α := by
        simpa only [mk_prod, Cardinal.lift_id, mk_nat] using mul_aleph0_eq hα
      obtain ⟨p⟩ := Cardinal.eq.mp hp
      let g (f : ℕ → α) (n : ℕ) := p (f n, n)
      have hg (f : ℕ → α) : Function.Injective (g f) := by
        intro n m h
        exact congrArg Prod.snd (p.injective h)
      let G (f : ℕ → α) : CountableSubsets α :=
        ⟨Set.range (g f), (mk_range_eq _ (hg f)).trans mk_nat⟩
      apply mk_le_of_injective (f := G)
      intro f k h
      have hr : Set.range (g f) = Set.range (g k) := congrArg Subtype.val h
      funext n
      have hn : g f n ∈ Set.range (g k) := hr ▸ Set.mem_range_self n
      obtain ⟨m, hm⟩ := hn
      have heq : (k m, m) = (f n, n) := p.injective hm
      have hmn : m = n := congrArg Prod.snd heq
      subst m
      exact congrArg Prod.fst heq.symm
  refine ⟨he, hc, ?_, ?_, ?_⟩
  · change ¬ #(Set.univ : Set (CountableSubsets α)) < (#α) ^ ℵ₀
    rw [mk_univ, he]
    exact lt_irrefl _
  · intro X Y h hY
    exact (mk_le_mk_of_subset h).trans_lt hY
  · intro f hf
    change ∀ n, #(f n) < (#α) ^ ℵ₀ at hf
    change #(⋃ n, f n) < (#α) ^ ℵ₀
    have hn : #ℕ < ((#α) ^ ℵ₀).ord.cof := mk_nat.trans_lt hc
    have hb := hc.trans_le (cof_ord_le _)
    exact mk_iUnion_le_sum_mk.trans_lt <| (sum_le_mk_mul_iSup _).trans_lt <|
      mul_lt_of_lt hb.le (mk_nat.trans_lt hb) (iSup_lt_of_lt_cof_ord hn hf)
