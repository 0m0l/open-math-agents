import OMAStatements.S_mo_136381
import Mathlib.GroupTheory.GroupAction.ConjAct

-- Credit: @pankajarm

open OMA.S_mo_136381

theorem OMA.solution : type_of% @OMA.S_mo_136381.main := by
  intro G _ N H _ hInf
  let φ : H →* MulAut N := MulAut.conjNormal.comp H.subtype
  let f : SemidirectProduct N H φ →* G :=
    SemidirectProduct.lift N.subtype H.subtype (by
      intro h
      apply MonoidHom.ext
      intro n
      rfl)
  let g : SemidirectProduct N H φ →* ↥(N ⊔ H) :=
    f.codRestrict (N ⊔ H) fun a => Subgroup.mul_mem_sup a.left.property a.right.property
  have hInjective : Function.Injective g := by
    apply (MonoidHom.ker_eq_bot_iff g).mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    rintro ⟨n, h⟩ hk
    have hh : (n : G) * (h : G) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hk)
    have hnH : (n : G) ∈ H := by
      rw [eq_inv_of_mul_eq_one_left hh]
      exact H.inv_mem h.property
    have hn : (n : G) = 1 :=
      (Subgroup.eq_bot_iff_forall _).mp hInf n ⟨n.property, hnH⟩
    have h₁ : n = 1 := Subtype.ext hn
    have h₂ : h = 1 := Subtype.ext (show (h : G) = 1 by simpa only [hn, one_mul] using hh)
    rw [h₁, h₂]
    rfl
  have hSurjective : Function.Surjective g := by
    intro x
    obtain ⟨n, hn, h, hh, hx⟩ := Subgroup.mem_sup_of_normal_left.mp x.property
    exact ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, Subtype.ext hx⟩
  exact ⟨φ, MulEquiv.ofBijective g ⟨hInjective, hSurjective⟩, fun _ _ => rfl, fun _ _ => rfl⟩
