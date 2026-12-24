import OMAStatements.S_mo_223844

open OMA.S_mo_223844

theorem OMA.solution : type_of% @OMA.S_mo_223844.main := by
  intro k K _ _ p n hp _ A B _ _ _ _ TA TB ⟨e⟩
  let f : k × k → k × k := fun z => (z.1 ^ p, z.2 + z.1 ^ n)
  let g : k × k → k × k := fun z => (z.1, z.2 ^ p - z.1 ^ n)
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hf : admissible p n false true f := by
    refine ⟨Poly.pow Poly.fst p, Poly.add Poly.snd (Poly.pow Poly.fst n), ?_⟩
    intro z
    change (z.2 + z.1 ^ n) ^ p = (z.1 ^ p) ^ n ↔ z.2 = 0
    rw [add_pow_char, pow_right_comm z.1 p n]
    constructor
    · intro h
      apply (pow_eq_zero_iff hp0).mp
      exact add_right_cancel (h.trans (zero_add _).symm)
    · intro h
      simp [h, hp0]
  have hg : admissible p n true false g := by
    refine ⟨Poly.fst, Poly.sub (Poly.pow Poly.snd p) (Poly.pow Poly.fst n), ?_⟩
    intro z
    exact sub_eq_zero
  have hgf : g ∘ f = fr p := by
    funext z
    change (z.1 ^ p, (z.2 + z.1 ^ n) ^ p - (z.1 ^ p) ^ n) = (z.1 ^ p, z.2 ^ p)
    rw [add_pow_char, pow_right_comm z.1 p n, add_sub_cancel_right]
  have hfg : f ∘ g = fr p := by
    funext z
    change (z.1 ^ p, z.2 ^ p - z.1 ^ n + z.1 ^ n) = (z.1 ^ p, z.2 ^ p)
    rw [sub_add_cancel]
  have transfer (V : Bool → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      (T : Theory k K p n V) : Nonempty (V true ≃ₗ[K] V false) := by
    have invert {i : Bool} (s : k × k → k × k) (h : s = fr p)
        (a : admissible p n i i s) : Function.Bijective (T.pull a) := by
      subst s
      exact T.frobenius a
    have bijComp {i j : Bool} {u v : k × k → k × k}
        (a : admissible p n i j u) (b : admissible p n j i v)
        (h : v ∘ u = fr p) :
        Function.Bijective ((T.pull a : V j → V i) ∘ (T.pull b : V i → V j)) := by
      have c : admissible p n i i (v ∘ u) := by
        refine ⟨?_, ?_, fun z => (b.2.2 (u z)).trans (a.2.2 z)⟩
        · rw [h]
          exact Poly.pow Poly.fst p
        · rw [h]
          exact Poly.pow Poly.snd p
      have hc : ((T.pull a : V j → V i) ∘ (T.pull b : V i → V j)) =
          (T.pull c : V i → V i) := funext (T.comp a b c)
      rw [hc]
      exact invert _ h c
    exact ⟨LinearEquiv.ofBijective (T.pull hf)
      ⟨(bijComp hg hf hfg).injective.of_comp, (bijComp hf hg hgf).surjective.of_comp⟩⟩
  obtain ⟨eA⟩ := transfer A TA
  obtain ⟨eB⟩ := transfer B TB
  exact ⟨eA.trans (e.trans eB.symm)⟩
