import OMAStatements.S_arxiv_2303_05215
import Mathlib

open OMA.S_arxiv_2303_05215

namespace OMA2303Proof

private lemma part1_bockstein (m : ℕ) (B : BocksteinSystem m) :
    ∃! (Δ : Hmunr B →+ H1Znr B),
      (∀ x : B.H_mu_Fj1, (Δ ⟨B.restr_mu x, ⟨x, rfl⟩⟩).1 = B.delta_Fj1 x) ∧
      (∀ a : HZnr B, redNr B a = 0 ↔ ∃ b : HZnr B, (m : ℤ) • b = a) ∧
      (∀ c : Hmunr B, Δ c = 0 ↔ ∃ a : HZnr B, redNr B a = c) ∧
      (∀ d : H1Znr B, (m : ℤ) • d = 0 ↔ ∃ c : Hmunr B, Δ c = d) ∧
      Nonempty ((Hmunr B ⧸ (redNr B).range) ≃+ (mulByM m (H1Znr B)).ker) := by
  have hdelta_mem : ∀ x : B.H_mu_Fj1, B.delta_Fj1 x ∈ H1Znr B := fun x => by
    change B.partial_Z1_j2 (B.delta_Fj1 x) = 0
    rw [B.comm_partial_delta]
    exact B.G1_Z_j2_tf _ (B.delta_G_j2_tors _)
  have hdelta_wd : ∀ x y : B.H_mu_Fj1, B.restr_mu x = B.restr_mu y →
      B.delta_Fj1 x = B.delta_Fj1 y := fun x y hxy => by
    apply sub_eq_zero.mp
    have hsub : B.restr_mu (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rcases (B.gysin_mu_exact (x - y)).mp hsub with ⟨β, hβ⟩
    rw [← map_sub, ← hβ, B.comm_delta_iota, B.G1_Z_j1_tf _ (B.delta_G_j1_tors β), map_zero]
  let Δ_fun : Hmunr B → H1Znr B := fun c =>
    ⟨B.delta_Fj1 c.2.choose, hdelta_mem c.2.choose⟩
  have hΔ_spec : ∀ x : B.H_mu_Fj1, (Δ_fun ⟨B.restr_mu x, ⟨x, rfl⟩⟩).1 = B.delta_Fj1 x :=
    fun x => hdelta_wd _ x (⟨x, rfl⟩ : ∃ y, B.restr_mu y = B.restr_mu x).choose_spec
  let Δ : Hmunr B →+ H1Znr B :=
    { toFun := Δ_fun
      map_zero' := Subtype.ext (by
        have := hΔ_spec 0
        rw [B.delta_Fj1.map_zero] at this
        have h0 : (⟨B.restr_mu 0, ⟨0, rfl⟩⟩ : Hmunr B) = 0 := Subtype.ext B.restr_mu.map_zero
        rw [h0] at this; exact this)
      map_add' := fun c1 c2 => Subtype.ext (by
        rcases c1 with ⟨_, ⟨x1, rfl⟩⟩
        rcases c2 with ⟨_, ⟨x2, rfl⟩⟩
        have hadd : (⟨B.restr_mu x1, ⟨x1, rfl⟩⟩ : Hmunr B) + ⟨B.restr_mu x2, ⟨x2, rfl⟩⟩ =
            ⟨B.restr_mu (x1 + x2), ⟨x1 + x2, rfl⟩⟩ := Subtype.ext (map_add B.restr_mu x1 x2).symm
        change (Δ_fun (⟨B.restr_mu x1, ⟨x1, rfl⟩⟩ + ⟨B.restr_mu x2, ⟨x2, rfl⟩⟩)).1 =
          (Δ_fun ⟨B.restr_mu x1, ⟨x1, rfl⟩⟩).1 + (Δ_fun ⟨B.restr_mu x2, ⟨x2, rfl⟩⟩).1
        rw [hadd, hΔ_spec, hΔ_spec, hΔ_spec, map_add]) }
  have hex1 : ∀ a : HZnr B, redNr B a = 0 ↔ ∃ b : HZnr B, (m : ℤ) • b = a := by
    intro a
    constructor
    · intro h0
      have hred0 : B.red_Fj a.1 = 0 := congrArg Subtype.val h0
      rcases (B.bock_Fj_exact a.1).mp hred0 with ⟨β, hβ⟩
      have hp0 : B.partial_Z_j1 a.1 = 0 := by
        rcases a.2 with ⟨x, hx⟩
        exact (B.gysin_Z_exact a.1).mpr ⟨x, hx⟩
      have hpβ_t : (m : ℤ) • B.partial_Z_j1 β = 0 := by
        rw [← map_zsmul, hβ, hp0]
      have hpβ : B.partial_Z_j1 β = 0 := B.G_Z_j1_tf _ hpβ_t
      have hβ_nr : β ∈ HZnr B := (B.gysin_Z_exact β).mp hpβ
      exact ⟨⟨β, hβ_nr⟩, Subtype.ext hβ⟩
    · rintro ⟨b, rfl⟩
      apply Subtype.ext
      change B.red_Fj ((m : ℤ) • b.1) = 0
      exact (B.bock_Fj_exact _).mpr ⟨b.1, rfl⟩
  have hex2 : ∀ c : Hmunr B, Δ c = 0 ↔ ∃ a : HZnr B, redNr B a = c := by
    intro c
    rcases c with ⟨_, ⟨x, rfl⟩⟩
    constructor
    · intro h0
      have hd0 : B.delta_Fj1 x = 0 := by
        have := congrArg Subtype.val h0
        change (Δ_fun ⟨B.restr_mu x, ⟨x, rfl⟩⟩).1 = 0 at this
        rwa [hΔ_spec] at this
      rcases (B.bock_Fj1_red_delta x).mp hd0 with ⟨y, hy⟩
      refine ⟨⟨B.restr_Z y, ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
      change B.red_Fj (B.restr_Z y) = B.restr_mu x
      rw [← B.comm_restr_red, hy]
    · rintro ⟨⟨_, ⟨y, rfl⟩⟩, heq⟩
      apply Subtype.ext
      have hval : B.restr_mu (B.red_Fj1 y) = B.restr_mu x := by
        rw [B.comm_restr_red]
        exact congrArg Subtype.val heq
      change (Δ_fun ⟨B.restr_mu x, ⟨x, rfl⟩⟩).1 = 0
      rw [hΔ_spec, ← hdelta_wd _ _ hval, (B.bock_Fj1_red_delta _).mpr ⟨y, rfl⟩]
  have hex3 : ∀ d : H1Znr B, (m : ℤ) • d = 0 ↔ ∃ c : Hmunr B, Δ c = d := by
    intro d
    constructor
    · intro h0
      have hm0 : (m : ℤ) • d.1 = 0 := congrArg Subtype.val h0
      rcases (B.bock_Fj1_delta_mul d.1).mp hm0 with ⟨x, hx⟩
      refine ⟨⟨B.restr_mu x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
      change (Δ_fun ⟨B.restr_mu x, ⟨x, rfl⟩⟩).1 = d.1
      rw [hΔ_spec, hx]
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      apply Subtype.ext
      change (m : ℤ) • (Δ_fun ⟨B.restr_mu x, ⟨x, rfl⟩⟩).1 = 0
      rw [hΔ_spec]
      exact (B.bock_Fj1_delta_mul _).mpr ⟨x, rfl⟩
  let toK : Hmunr B →+ (mulByM m (H1Znr B)).ker :=
    { toFun := fun c => ⟨Δ c, (hex3 (Δ c)).mpr ⟨c, rfl⟩⟩
      map_zero' := Subtype.ext Δ.map_zero
      map_add' := fun x y => Subtype.ext (Δ.map_add x y) }
  have htoK_surj : Function.Surjective toK := fun ⟨d, hd⟩ => by
    rcases (hex3 d).mp hd with ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc⟩
  have htoK_ker : toK.ker = (redNr B).range := by
    ext c
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    change (⟨Δ c, _⟩ : (mulByM m (H1Znr B)).ker) = 0 ↔ _
    rw [Subtype.ext_iff]
    exact hex2 c
  let e : (Hmunr B ⧸ (redNr B).range) ≃+ (mulByM m (H1Znr B)).ker :=
    (QuotientAddGroup.quotientAddEquivOfEq htoK_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective toK htoK_surj)
  refine ⟨Δ, ⟨hΔ_spec, hex1, hex2, hex3, ⟨e⟩⟩, ?_⟩
  intro Δ' hΔ'
  apply AddMonoidHom.ext
  rintro ⟨_, ⟨x, rfl⟩⟩
  apply Subtype.ext
  rw [hΔ'.1 x]
  exact (hΔ_spec x).symm

/-- Non-trivial witness for `m = 2`: `H_Z_Fj = H_Z_Fj1 = PUnit`, `H_mu_Fj = H_mu_Fj1 = ZMod 2`,
`H1_Z_Fj1 = ZMod 2`, all Gysin groups `PUnit`, `delta_Fj1 = id`. -/
private lemma part2_witness :
    ∃ B : BocksteinSystem 2,
      ∃ c : Hmunr B, c ∉ (redNr B).range ∧
      ∃ d : H1Znr B, d ≠ 0 ∧ (2 : ℤ) • d = 0 := by
  let B : BocksteinSystem 2 :=
    { H_Z_Fj := PUnit
      H_Z_Fj1 := PUnit
      H_mu_Fj := ZMod 2
      H_mu_Fj1 := ZMod 2
      H1_Z_Fj1 := ZMod 2
      G_Z_j1 := PUnit
      G_mu_j1 := PUnit
      G1_Z_j1 := PUnit
      G1_Z_j2 := PUnit
      G1_mu_j2 := PUnit
      restr_Z := AddMonoidHom.id PUnit
      restr_mu := AddMonoidHom.id (ZMod 2)
      red_Fj := 0
      red_Fj1 := 0
      delta_Fj1 := AddMonoidHom.id (ZMod 2)
      partial_Z_j1 := 0
      iota_mu_j1 := 0
      delta_G_j1 := 0
      iota_Z1_j1 := 0
      partial_mu_j2 := 0
      delta_G_j2 := 0
      partial_Z1_j2 := 0
      comm_restr_red := fun _ => rfl
      comm_delta_iota := fun _ => rfl
      comm_partial_delta := fun _ => rfl
      gysin_Z_exact := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
      gysin_mu_exact := fun x => ⟨fun h => ⟨PUnit.unit, h.symm⟩, by rintro ⟨_, h⟩; exact h.symm⟩
      bock_Fj_exact := fun x => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
      bock_Fj1_red_delta := fun x => ⟨fun h => ⟨PUnit.unit, h.symm⟩, by rintro ⟨_, h⟩; exact h.symm⟩
      bock_Fj1_delta_mul := fun x =>
        ⟨fun _ => ⟨x, rfl⟩, fun _ => by fin_cases x <;> decide⟩
      delta_G_j1_tors := fun _ => rfl
      delta_G_j2_tors := fun _ => rfl
      G_Z_j1_tf := fun _ _ => rfl
      G1_Z_j1_tf := fun _ _ => rfl
      G1_Z_j2_tf := fun _ _ => rfl }
  refine ⟨B, ⟨(1 : ZMod 2), ⟨(1 : ZMod 2), rfl⟩⟩, ?_, ⟨(1 : ZMod 2), rfl⟩, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have := congrArg Subtype.val ha
    change (0 : ZMod 2) = 1 at this
    exact (by decide : (0 : ZMod 2) ≠ 1) this
  · intro h
    have := congrArg Subtype.val h
    exact (by decide : (1 : ZMod 2) ≠ 0) this
  · apply Subtype.ext
    change (2 : ℤ) • (1 : ZMod 2) = 0
    decide

private lemma part3_counterexample :
    ∃ (A B1 C : Type) (_ : AddCommGroup A) (_ : AddCommGroup B1) (_ : AddCommGroup C)
      (r : A →+ B1) (p : A →+ C) (m : ℕ),
      m = 2 ∧
      (∀ x : A, r x = 0 ↔ ∃ y : A, (m : ℤ) • y = x) ∧
      (∃ z : C, z ≠ 0 ∧ (m : ℤ) • z = 0) ∧
      ∃ α ∈ p.ker, r α = 0 ∧ ¬ ∃ β ∈ p.ker, (m : ℤ) • β = α := by
  -- Take `A = ℤ`, `B1 = ZMod 2`, `C = ZMod 2`, `r = Int.castAddHom (ZMod 2)`, `p = Int.castAddHom (ZMod 2)`,
  -- `m = 2`, `α = 2`: `p(2) = 0`, `r(2) = 0`, `2 * β = 2 ⇒ β = 1`, and `p(1) = 1 ≠ 0`!
  refine ⟨ℤ, ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance,
    Int.castAddHom (ZMod 2), Int.castAddHom (ZMod 2), 2, rfl, ?_, ?_, 2, ?_, ?_, ?_⟩
  · intro x
    change (x : ZMod 2) = 0 ↔ ∃ y : ℤ, (2 : ℤ) • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by simpa [smul_eq_mul] using hy.symm⟩,
           fun ⟨y, hy⟩ => ⟨y, by simpa [smul_eq_mul] using hy.symm⟩⟩
  · exact ⟨1, by decide, by decide⟩
  · change ((2 : ℤ) : ZMod 2) = 0; decide
  · change ((2 : ℤ) : ZMod 2) = 0; decide
  · rintro ⟨β, hβp, hβ2⟩
    have hβ1 : β = 1 := by
      simp only [smul_eq_mul] at hβ2
      omega
    subst hβ1
    change ((1 : ℤ) : ZMod 2) = 0 at hβp
    exact (by decide : ((1 : ℤ) : ZMod 2) ≠ 0) hβp

end OMA2303Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05215.main :=
  ⟨fun m B => OMA2303Proof.part1_bockstein m B,
   OMA2303Proof.part2_witness,
   OMA2303Proof.part3_counterexample⟩
