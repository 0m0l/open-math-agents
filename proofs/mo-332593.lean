import OMAStatements.S_mo_332593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332593.main := by
  intro K L g _ _ _ _ _ π hπ hker hsimple hperf hg D
  have memC : ∀ {M : Type} [LieRing M] [LieAlgebra K M] (z : M),
      z ∈ LieAlgebra.center K M ↔ ∀ y : M, ⁅y, z⁆ = 0 := by
    intro M _ _ z
    exact LieModule.mem_maxTrivSubmodule K M M z
  have had : ∀ {M : Type} [LieRing M] [LieAlgebra K M] (x z : M),
      LieDerivation.ad K M x z = ⁅x, z⁆ := by
    intro M _ _ x z; simp
  -- D maps the kernel of π into the kernel of π
  have hDker : ∀ z, π z = 0 → π (D z) = 0 := by
    intro z hz
    have hzc : z ∈ LieAlgebra.center K L := hker hz
    have hDz : D z ∈ LieAlgebra.center K L := by
      rw [memC] at hzc ⊢
      intro y
      have h1 := LieDerivation.apply_lie_eq_add D y z
      rw [hzc y, map_zero] at h1
      have h2 : ⁅D y, z⁆ = 0 := hzc (D y)
      rw [h2, add_zero] at h1
      exact h1.symm
    have hc : π (D z) ∈ LieAlgebra.center K g := by
      rw [memC] at hDz ⊢
      intro w
      obtain ⟨y, rfl⟩ := hπ w
      rw [← LieHom.map_lie, hDz y, map_zero]
    rw [LieAlgebra.center_eq_bot K g] at hc
    exact hc
  have hwell : ∀ x y, π x = π y → π (D x) = π (D y) := by
    intro x y hxy
    have := hDker (x - y) (by rw [map_sub, hxy, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this
  let s := Function.surjInv hπ
  have hs : ∀ w, π (s w) = w := Function.surjInv_eq hπ
  have hD' : ∀ x, π (D (s (π x))) = π (D x) := fun x => hwell _ _ (hs _)
  let Dbar : LieDerivation K g g :=
    { toFun := fun w => π (D (s w))
      map_add' := by
        intro w1 w2
        obtain ⟨x1, rfl⟩ := hπ w1
        obtain ⟨x2, rfl⟩ := hπ w2
        show π (D (s (π x1 + π x2))) = π (D (s (π x1))) + π (D (s (π x2)))
        rw [← map_add, hD', hD', hD', map_add, map_add]
      map_smul' := by
        intro c w
        obtain ⟨x, rfl⟩ := hπ w
        show π (D (s (c • π x))) = c • π (D (s (π x)))
        rw [← map_smul π c x, hD', hD', map_smul, map_smul]
      leibniz' := by
        intro w1 w2
        obtain ⟨x1, rfl⟩ := hπ w1
        obtain ⟨x2, rfl⟩ := hπ w2
        show π (D (s ⁅π x1, π x2⁆)) = ⁅π x1, π (D (s (π x2)))⁆ - ⁅π x2, π (D (s (π x1)))⁆
        rw [← LieHom.map_lie, hD', hD', hD', LieDerivation.apply_lie_eq_sub, map_sub,
          LieHom.map_lie, LieHom.map_lie] }
  have hDbar : ∀ x, Dbar (π x) = π (D x) := hD'
  obtain ⟨y, hy⟩ := hg Dbar
  obtain ⟨x0, rfl⟩ := hπ y
  refine ⟨x0, ?_⟩
  -- E = D - ad x0 takes values in the kernel, hence in the center
  have hE : ∀ a : L, D a - ⁅x0, a⁆ ∈ LieAlgebra.center K L := by
    intro a
    apply hker
    show π (D a - ⁅x0, a⁆) = 0
    rw [map_sub, LieHom.map_lie, ← hDbar, ← hy, had, sub_self]
  have hEbr : ∀ a b : L, D ⁅a, b⁆ - ⁅x0, ⁅a, b⁆⁆ = 0 := by
    intro a b
    have ha := (memC _).1 (hE a)
    have hb := (memC _).1 (hE b)
    have e : D ⁅a, b⁆ - ⁅x0, ⁅a, b⁆⁆ = ⁅a, D b - ⁅x0, b⁆⁆ - ⁅b, D a - ⁅x0, a⁆⁆ := by
      rw [LieDerivation.apply_lie_eq_sub, lie_sub, lie_sub, leibniz_lie x0 a b]
      rw [← lie_skew b ⁅x0, a⁆]
      abel
    rw [e, ha, hb, sub_zero]
  have hall : ∀ a : L, D a - ⁅x0, a⁆ = 0 := by
    intro a
    have ha : a ∈ LieSubmodule.toSubmodule (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆) := by
      rw [hperf]; trivial
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, v, rfl⟩ := hx
      exact hEbr _ _
    | zero => simp
    | add x z _ _ hx hz =>
      rw [map_add, lie_add]
      rw [sub_eq_zero] at hx hz
      rw [hx, hz, sub_self]
    | smul c x _ hx =>
      rw [map_smul, lie_smul, ← smul_sub, hx, smul_zero]
  ext a
  rw [had]
  exact (sub_eq_zero.1 (hall a)).symm
