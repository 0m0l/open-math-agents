import OMAStatements.S_mo_406268

open OMA.S_mo_406268

theorem OMA.solution : type_of% @OMA.S_mo_406268.main := by
  classical
  intro T M F K _ _ q hq a ha n hn hperiod flag hflag i j hij hmove
  intro pl iso nul realizes trivial hpl hconj hnull hfix hreal htriv
  let s : M → T := fun y => Classical.choose (hq.surjective y)
  have hs (y : M) : q (s y) = y := Classical.choose_spec (hq.surjective y)
  let f : M → M := fun y => q (a (s y))
  let r : M → M := fun y => q (a.symm (s y))
  have hf (x : T) : f (q x) = q (a x) := (ha _ _).mp (hs (q x))
  have hr (x : T) : r (q x) = q (a.symm x) := by
    apply (ha _ _).mpr
    simpa only [a.apply_symm_apply] using hs (q x)
  let g : M ≃ₜ M :=
    { toFun := f
      invFun := r
      left_inv := by
        intro y
        obtain ⟨x, rfl⟩ := hq.surjective y
        rw [hf, hr, a.symm_apply_apply]
      right_inv := by
        intro y
        obtain ⟨x, rfl⟩ := hq.surjective y
        rw [hr, hf, a.apply_symm_apply]
      continuous_toFun := hq.continuous_iff.mpr (by
        have eq : f ∘ q = q ∘ a := funext hf
        rw [eq]
        exact hq.continuous.comp a.continuous)
      continuous_invFun := hq.continuous_iff.mpr (by
        have eq : r ∘ q = q ∘ a.symm := funext hr
        rw [eq]
        exact hq.continuous.comp a.symm.continuous) }
  have hg (x : T) : g (q x) = q (a x) := hf x
  have hiter (m : ℕ) (x : T) : (⇑g)^[m] (q x) = q ((⇑a)^[m] x) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hg, ih]
  have hgperiod (y : M) : (⇑g)^[n] y = y := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [hiter, hperiod]
  obtain ⟨b, h, hhiso, hb⟩ := hconj g (hpl g hg) ⟨n, hn, hgperiod⟩
  have hgn : ¬ nul g := by
    intro hnul
    have hgid (y : M) : g y = y := by
      apply b.injective
      rw [hb, hfix h hhiso (hnull g b h hnul hb)]
    apply hij
    apply hflag
    change q (flag i) = q (flag j)
    calc
      q (flag i) = g (q (flag i)) := (hgid _).symm
      _ = q (flag j) := by rw [hg, hmove]
  obtain ⟨k, hk⟩ := hreal g
  exact ⟨g, k, hg, hgperiod, hgn, hk, fun ht => hgn (htriv k g hk ht)⟩
