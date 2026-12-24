import OMAStatements.S_arxiv_2303_05215
import Mathlib

open OMA.S_arxiv_2303_05215

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05215.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m B
    have hmem : ∀ x, B.delta_Fj1 x ∈ H1Znr B := by
      intro x
      show B.partial_Z1_j2 (B.delta_Fj1 x) = 0
      rw [B.comm_partial_delta]
      exact B.G1_Z_j2_tf _ (B.delta_G_j2_tors _)
    have hwd : ∀ x, B.restr_mu x = 0 → B.delta_Fj1 x = 0 := by
      intro x hx
      obtain ⟨β, rfl⟩ := (B.gysin_mu_exact x).1 hx
      rw [B.comm_delta_iota, B.G1_Z_j1_tf _ (B.delta_G_j1_tors β), map_zero]
    have hlift : ∀ c : Hmunr B, ∃ x, B.restr_mu x = c.1 := fun c => c.2
    choose s hs using hlift
    have heq : ∀ (c : Hmunr B) x, B.restr_mu x = c.1 → B.delta_Fj1 (s c) = B.delta_Fj1 x := by
      intro c x hx
      have := hwd (s c - x) (by rw [map_sub, hs, hx, sub_self])
      rwa [map_sub, sub_eq_zero] at this
    let Δ : Hmunr B →+ H1Znr B := AddMonoidHom.mk' (fun c => ⟨B.delta_Fj1 (s c), hmem _⟩) (by
      intro a b
      apply Subtype.ext
      show B.delta_Fj1 (s (a + b)) = B.delta_Fj1 (s a) + B.delta_Fj1 (s b)
      rw [← map_add]
      apply heq
      rw [map_add, hs, hs]
      rfl)
    have hΔ : ∀ x : B.H_mu_Fj1, (Δ ⟨B.restr_mu x, ⟨x, rfl⟩⟩).1 = B.delta_Fj1 x :=
      fun x => heq _ x rfl
    have h1 : ∀ a : HZnr B, redNr B a = 0 ↔ ∃ b : HZnr B, (m : ℤ) • b = a := by
      intro a
      constructor
      · intro h
        have h' : B.red_Fj a.1 = 0 := congrArg Subtype.val h
        obtain ⟨y, hy⟩ := (B.bock_Fj_exact _).1 h'
        have hp : B.partial_Z_j1 y = 0 := by
          apply B.G_Z_j1_tf
          rw [← map_zsmul, hy]
          exact (B.gysin_Z_exact _).2 a.2
        exact ⟨⟨y, (B.gysin_Z_exact _).1 hp⟩, Subtype.ext hy⟩
      · rintro ⟨b, rfl⟩
        apply Subtype.ext
        exact (B.bock_Fj_exact _).2 ⟨b.1, rfl⟩
    have h2 : ∀ c : Hmunr B, Δ c = 0 ↔ ∃ a : HZnr B, redNr B a = c := by
      intro c
      constructor
      · intro h
        have h' : B.delta_Fj1 (s c) = 0 := congrArg Subtype.val h
        obtain ⟨y, hy⟩ := (B.bock_Fj1_red_delta _).1 h'
        refine ⟨⟨B.restr_Z y, ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
        show B.red_Fj (B.restr_Z y) = c.1
        rw [← B.comm_restr_red, hy, hs]
      · rintro ⟨a, rfl⟩
        obtain ⟨y, hy⟩ := a.2
        apply Subtype.ext
        show B.delta_Fj1 (s (redNr B a)) = 0
        rw [heq (redNr B a) (B.red_Fj1 y) (by rw [B.comm_restr_red, hy]; rfl)]
        exact (B.bock_Fj1_red_delta _).2 ⟨y, rfl⟩
    have h3 : ∀ d : H1Znr B, (m : ℤ) • d = 0 ↔ ∃ c : Hmunr B, Δ c = d := by
      intro d
      constructor
      · intro h
        have h' : (m : ℤ) • d.1 = 0 := congrArg Subtype.val h
        obtain ⟨y, hy⟩ := (B.bock_Fj1_delta_mul _).1 h'
        exact ⟨⟨B.restr_mu y, ⟨y, rfl⟩⟩, Subtype.ext ((hΔ y).trans hy)⟩
      · rintro ⟨c, rfl⟩
        apply Subtype.ext
        exact (B.bock_Fj1_delta_mul _).2 ⟨s c, rfl⟩
    refine ⟨Δ, ⟨hΔ, h1, h2, h3, ?_⟩, ?_⟩
    · have hk : (redNr B).range = Δ.ker := by
        ext c
        exact (h2 c).symm
      have hr : Δ.range = (mulByM m (H1Znr B)).ker := by
        ext d
        exact (h3 d).symm
      exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
        ((QuotientAddGroup.quotientKerEquivRange Δ).trans (AddEquiv.addSubgroupCongr hr))⟩
    · rintro Δ' ⟨h', -⟩
      ext ⟨c, x, rfl⟩
      rw [h' x, hΔ x]
  · let B : BocksteinSystem 2 :=
      { H_Z_Fj := PUnit, H_Z_Fj1 := PUnit, H_mu_Fj := ZMod 2, H_mu_Fj1 := ZMod 2,
        H1_Z_Fj1 := ZMod 2, G_Z_j1 := PUnit, G_mu_j1 := PUnit, G1_Z_j1 := PUnit,
        G1_Z_j2 := PUnit, G1_mu_j2 := PUnit,
        restr_Z := 0, restr_mu := AddMonoidHom.id _, red_Fj := 0, red_Fj1 := 0,
        delta_Fj1 := AddMonoidHom.id _, partial_Z_j1 := 0, iota_mu_j1 := 0, delta_G_j1 := 0,
        iota_Z1_j1 := 0, partial_mu_j2 := 0, delta_G_j2 := 0, partial_Z1_j2 := 0,
        comm_restr_red := fun _ => rfl,
        comm_delta_iota := fun _ => rfl,
        comm_partial_delta := fun _ => rfl,
        gysin_Z_exact := fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩,
        gysin_mu_exact := fun x => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩,
        bock_Fj_exact := fun _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩,
        bock_Fj1_red_delta := fun x => ⟨fun h => ⟨PUnit.unit, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩,
        bock_Fj1_delta_mul := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => by
          have h2 : ∀ z : ZMod 2, ((2 : ℕ) : ℤ) • z = 0 := by decide
          exact h2 x⟩,
        delta_G_j1_tors := fun _ => rfl,
        delta_G_j2_tors := fun _ => rfl,
        G_Z_j1_tf := fun _ _ => rfl,
        G1_Z_j1_tf := fun _ _ => rfl,
        G1_Z_j2_tf := fun _ _ => rfl }
    refine ⟨B, ⟨(1 : ZMod 2), ⟨(1 : ZMod 2), rfl⟩⟩, ?_, ⟨(1 : ZMod 2), rfl⟩, ?_, ?_⟩
    · rintro ⟨a, ha⟩
      have : (0 : ZMod 2) = 1 := congrArg Subtype.val ha
      exact absurd this (by decide)
    · intro h
      have : (1 : ZMod 2) = 0 := congrArg Subtype.val h
      exact absurd this (by decide)
    · apply Subtype.ext
      show (2 : ℤ) • (1 : ZMod 2) = 0
      decide
  · let f : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
    refine ⟨ZMod 4, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance, f, f, 2, rfl,
      ?_, ⟨1, by decide, by decide⟩, 2, ?_, ?_, ?_⟩
    · show ∀ x : ZMod 4, f x = 0 ↔ ∃ y : ZMod 4, ((2 : ℕ) : ℤ) • y = x
      decide
    · show f 2 = 0
      decide
    · decide
    · show ¬ ∃ β : ZMod 4, f β = 0 ∧ ((2 : ℕ) : ℤ) • β = 2
      decide
