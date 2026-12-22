import OMAStatements.S_wp_maulik_nekrasov_okounkov_pandharipande_conjecture

open OMA.S_wp_maulik_nekrasov_okounkov_pandharipande_conjecture
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.P_wp_maulik_nekrasov_okounkov_pandharipande_conjecture

lemma scale_neg_fixed {X Y : Base} {i : X ⟶ Y} {E : Space X}
    {D : Deformation i} {j : E.obj ⟶ D.obj} (h : ConeFiber E D j)
    {U : Base} (x : U ⟶ E.obj) : E.scale (-1) x = x := by
  letI : IsClosedImmersion j.left := h.1
  letI : Mono j := Over.mono_of_mono_left j
  let u := x ≫ j
  have hu : u.left.appTop D.t = 0 := (h.2.2.1 U u).2 ⟨x, rfl⟩
  have he := h.2.2.2 U u (-1 : (Reg U)ˣ) u rfl (by rw [hu, mul_zero])
    U x (𝟙 U) (by simp [u])
  apply (cancel_mono j).mp
  simpa [u] using he.symm

lemma incompatible {X Y : Base} [IsIntegral X.left] {i : X ⟶ Y}
    (E : Space X) (hb : Bundle E 3) (hc : NormalCone i E) : False := by
  obtain ⟨D, j, hj⟩ := hc.2
  let x : X.left := Classical.choice inferInstance
  obtain ⟨U, f, _, ⟨u, _⟩, V, p, q, z, hp, lift, hs⟩ := hb x
  obtain ⟨a, ⟨ha, haz⟩, _⟩ := lift U (𝟙 U) (fun _ => 1)
  have hcoord := hs U a a (-1) rfl (scale_neg_fixed hj (a ≫ q)).symm 0
  simp only [haz, mul_one] at hcoord
  letI : Nonempty (↥(⊤ : U.left.Opens)) := ⟨⟨u, trivial⟩⟩
  let m : ℂ →+* Reg U :=
    U.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hn : (1 : ℂ) ≠ -1 := by norm_num
  exact hn (m.injective (by simpa only [map_one, map_neg] using hcoord))

end OMA.P_wp_maulik_nekrasov_okounkov_pandharipande_conjecture

theorem OMA.solution : type_of% @OMA.S_wp_maulik_nekrasov_okounkov_pandharipande_conjecture.main := by
  intro X hX K TX hb ht
  letI : IsIntegral X.left := hX.2.2.1
  obtain ⟨Y, a, b, i, _, _, _, hc⟩ := ht
  exact False.elim (OMA.P_wp_maulik_nekrasov_okounkov_pandharipande_conjecture.incompatible TX hb hc)
