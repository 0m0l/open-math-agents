import OMAStatements.S_mo_406268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406268.main := by
  intro T M F K _ _ q hq a hc n hn ha flag hfl i j hij hij2 pl iso null realizes trivial
    hpl hgeo hconj hmost hreal htriv
  set s := Function.surjInv hq.surjective with hs
  have hqs : ∀ y, q (s y) = y := Function.surjInv_eq hq.surjective
  have k1 : ∀ x, q (a (s (q x))) = q (a x) := fun x => (hc _ _).1 (hqs _)
  have k2 : ∀ x, q (a.symm (s (q x))) = q (a.symm x) := fun x => by
    have := hc (a.symm (s (q x))) (a.symm x)
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.2 (hqs _)
  let g : M ≃ₜ M :=
    { toFun := fun y => q (a (s y))
      invFun := fun y => q (a.symm (s y))
      left_inv := fun y => by
        obtain ⟨x, rfl⟩ := hq.surjective y
        simp only [k1, k2, Homeomorph.symm_apply_apply]
      right_inv := fun y => by
        obtain ⟨x, rfl⟩ := hq.surjective y
        simp only [k1, k2, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        apply hq.continuous_iff.mpr
        have : (fun y => q (a (s y))) ∘ q = q ∘ a := funext fun x => k1 x
        rw [this]; exact hq.continuous.comp a.continuous
      continuous_invFun := by
        apply hq.continuous_iff.mpr
        have : (fun y => q (a.symm (s y))) ∘ q = q ∘ a.symm := funext fun x => k2 x
        rw [this]; exact hq.continuous.comp a.symm.continuous }
  have hg : ∀ x, g (q x) = q (a x) := k1
  have hsc : Function.Semiconj q a g := fun x => (hg x).symm
  have hgn : ∀ y, (⇑g)^[n] y = y := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [← (hsc.iterate_right n) x, ha]
  have hnull : ¬ null g := by
    intro hN
    obtain ⟨b, h, hiso, hb⟩ := hgeo g (hpl g hg) ⟨n, hn, hgn⟩
    have hh := hmost h hiso (hconj g b h hN hb)
    have : g (q (flag i)) = q (flag i) := by
      apply b.injective; rw [hb, hh]
    rw [hg, hij2] at this
    exact hij (hfl this).symm
  obtain ⟨k, hk⟩ := hreal g
  exact ⟨g, k, hg, hgn, hnull, hk, fun ht => hnull (htriv k g hk ht)⟩
