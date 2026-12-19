import OMAStatements.S_mo_450356
open OMA.S_mo_450356

-- Off-diagonal entries are subsingleton on every page (surjective images of kernels), so all d r vanish;
-- on the diagonal the page-1 source of i is subsingleton, so f is injective and E 2 p p is iso to E 1 p p.
theorem OMA.solution : type_of% @OMA.S_mo_450356.main := by
  intro I dim Hc S hE ht hc
  have hs (r : ℕ) (hr : 1 ≤ r) (p q : ℤ) (h : q ≠ p) : Subsingleton (S.E r p q) := by
    induction r, hr using Nat.le_induction with
    | base =>
      have (i : {i // (dim i : ℤ) = p}) := hc i.1 (p + q) (by rw [i.2]; omega)
      exact (hE p q).some.injective.subsingleton
    | succ n hn ih => exact (S.next n hn p q).choose_spec.2.choose_spec.1.subsingleton
  have hd (r : ℕ) (hr : 1 ≤ r) (p q : ℤ) : S.d r p q = 0 := by
    ext x
    by_cases h : q = p
    exacts [(hs r hr _ _ (by omega)).elim _ _, (hs r hr _ _ h).elim x 0 ▸ map_zero _]
  refine ⟨fun p q => ?_, fun r hr p q => hd r (by omega) p q⟩
  by_cases h : q = p
  · subst q
    obtain ⟨i, -, f, hf, hk⟩ := S.next 1 le_rfl p p
    have (i : {i // (dim i : ℤ) = p}) := ht i.1 (p + p)
    let t := (AddEquiv.ofBijective (f.comp (AddMonoidHom.mk' (fun x => ⟨x, by simp [hd 1 le_rfl]⟩) fun _ _ => rfl)) ⟨(injective_iff_map_eq_zero _).2 fun x h => ((hk _).1 h).elim fun y hy => hy.symm.trans (by rw [(hs 1 le_rfl _ _ (by omega)).elim y 0, map_zero]), fun z => let ⟨x, h⟩ := hf z; ⟨x, h⟩⟩).symm.trans (hE p p).some
    exact t.injective.moduleIsTorsionFree t (map_zsmul t)
  · have := hs 2 (by omega) p q h
    infer_instance
