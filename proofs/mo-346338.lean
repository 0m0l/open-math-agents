import OMAStatements.S_mo_346338

-- Credit: @mjkang-estrella

namespace OMA.P_mo_346338

/-- Every element of `B` is `j b' + g a`. -/
theorem decomp {A A'' B' B B'' : Type}
    [AddCommGroup A] [AddCommGroup A''] [AddCommGroup B'] [AddCommGroup B]
    [AddCommGroup B'']
    (p : A →+ A'') (j : B' →+ B) (q : B →+ B'') (g : A →+ B) (h : A'' →+ B'')
    (hp : Function.Surjective p) (hB : j.range = q.ker)
    (hsq2 : q.comp g = h.comp p) (hh : Function.Bijective h) (b : B) :
    ∃ b' a, j b' + g a = b := by
  obtain ⟨c, hc⟩ := hh.2 (q b)
  obtain ⟨a, rfl⟩ := hp c
  have hqa : q (g a) = h (p a) := DFunLike.congr_fun hsq2 a
  have hmem : b - g a ∈ q.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hqa, hc, sub_self]
  rw [← hB] at hmem
  obtain ⟨b', hb'⟩ := hmem
  exact ⟨b', a, by rw [hb', sub_add_cancel]⟩

end OMA.P_mo_346338

open OMA.P_mo_346338 in
theorem OMA.solution : type_of% @OMA.S_mo_346338.main := by
  intro A' A A'' B' B B'' T _ _ _ _ _ _ _ i p j q f g h hA hp hB hj hsq1 hsq2 hh u v huv
  set Φ : B' × A →+ B := j.coprod g with hΦ
  set Ψ : B' × A →+ T := u.coprod v with hΨ
  have hsurj : Function.Surjective Φ := by
    intro b
    obtain ⟨b', a, hb⟩ := decomp p j q g h hp hB hsq2 hh b
    exact ⟨(b', a), by simpa [hΦ] using hb⟩
  have hker : Φ.ker ≤ Ψ.ker := by
    rintro ⟨b', a⟩ hx
    rw [AddMonoidHom.mem_ker] at hx ⊢
    simp only [hΦ, AddMonoidHom.coprod_apply] at hx
    simp only [hΨ, AddMonoidHom.coprod_apply]
    have hqa : q (g a) = 0 := by
      have : g a = -j b' := eq_neg_of_add_eq_zero_right hx
      rw [this, map_neg, neg_eq_zero, ← AddMonoidHom.mem_ker, ← hB]
      exact ⟨b', rfl⟩
    have hpa : p a = 0 := by
      apply hh.1
      rw [map_zero, ← hqa]
      exact (DFunLike.congr_fun hsq2 a).symm
    have hmem : a ∈ i.range := by rw [hA]; exact hpa
    obtain ⟨a', rfl⟩ := hmem
    have hga : g (i a') = j (f a') := DFunLike.congr_fun hsq1 a'
    have hb' : b' = -f a' := by
      apply hj
      rw [map_neg]
      rw [hga] at hx
      exact eq_neg_of_add_eq_zero_left hx
    have hva : v (i a') = u (f a') := (DFunLike.congr_fun huv a').symm
    rw [hb', map_neg, hva, neg_add_cancel]
  let e := QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj
  let w : B →+ T := (QuotientAddGroup.lift Φ.ker Ψ hker).comp e.symm.toAddMonoidHom
  have hw : ∀ x, w (Φ x) = Ψ x := by
    intro x
    have : e.symm (Φ x) = (QuotientAddGroup.mk x : (B' × A) ⧸ Φ.ker) := by
      rw [AddEquiv.symm_apply_eq]; rfl
    simp only [w, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, this,
      QuotientAddGroup.lift_mk]
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · ext b'
    have := hw (b', 0)
    simpa [hΦ, hΨ] using this
  · ext a
    have := hw (0, a)
    simpa [hΦ, hΨ] using this
  · rintro w' ⟨h1, h2⟩
    ext b
    obtain ⟨b', a, rfl⟩ := decomp p j q g h hp hB hsq2 hh b
    have e1 : w' (j b') = u b' := DFunLike.congr_fun h1 b'
    have e2 : w' (g a) = v a := DFunLike.congr_fun h2 a
    have := hw (b', a)
    simp only [hΦ, hΨ, AddMonoidHom.coprod_apply] at this
    rw [map_add, e1, e2, this]
