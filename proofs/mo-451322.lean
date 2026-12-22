import OMAStatements.S_mo_451322
open OMA.S_mo_451322 Finset

-- Parts 1-2 as term-mode haves; part 3 by one contextual simp using gammaDom i iff 0 < i;
-- part 4 straight from Urysohn (exists_continuous_zero_one_of_isClosed) for {k} and the finite set q.
theorem OMA.solution : type_of% @OMA.S_mo_451322.main := by
  have A : ∀ s D v, (∃ i ∈ s, ¬ D i) → ∀ t, Compatible s D v t :=
    fun s D v ⟨k, hk, hn⟩ t => ⟨fun i => v i + if k = i then t - ∑ j ∈ s, v j else 0, fun i _ hd => by aesop, by simp [sum_add_distrib, hk]⟩
  have C : ∀ s D v, (∃! t, Compatible s D v t) ↔ ∀ i ∈ s, D i := fun s D v =>
    ⟨fun ⟨t, _, h⟩ => by by_contra! hn; linarith [h 0 (A s D v hn 0), h 1 (A s D v hn 1)],
     fun h => ⟨_, ⟨v, by simp, rfl⟩, fun y ⟨g, hg, e⟩ => e ▸ sum_congr rfl fun i hi => hg i hi (h i hi)⟩⟩
  have G (i : ℤ) : gammaDom i ↔ 0 < i := ⟨fun h => by by_contra! hn; exact h i.natAbs (by simp [abs_of_nonpos, hn]), fun h n e => by norm_cast at e; omega⟩
  refine ⟨C, A, fun a b f _ => ?_, fun a b q k _ hn => let ⟨g, h0, h1, h⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton q.isClosed (Set.disjoint_singleton_left.2 hn); ⟨g, g.continuous, h1, fun x => (h x).1, h0 rfl⟩⟩
  have H : (∀ i, a ≤ i → i ≤ b → 0 < i) ↔ b < a ∨ 0 < a := ⟨fun h => (lt_or_ge b a).imp_right (h a le_rfl), fun h i _ _ => by omega⟩
  simp +contextual [C, G, H, and_iff_left_of_imp, Real.Gamma_pos_of_pos]
