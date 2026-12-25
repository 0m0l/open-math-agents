import OMAStatements.S_mo_424218
import Mathlib

open OMA.S_mo_424218

namespace OMA424218

lemma part1 (R H1X0 H1Xe H2X0 H2Xe : Type u) [CommRing R]
    [AddCommGroup H1X0] [Module R H1X0]
    [AddCommGroup H1Xe] [Module R H1Xe]
    [AddCommGroup H2X0] [Module R H2X0]
    [AddCommGroup H2Xe] [Module R H2Xe]
    (i1 : H1X0 →ₗ[R] H1Xe) (α : H1Xe →ₗ[R] R)
    (δ : R →ₗ[R] H2X0) (i2 : H2X0 →ₗ[R] H2Xe)
    (hi1 : Function.Injective i1)
    (hex1 : LinearMap.ker α = LinearMap.range i1)
    (hex2 : LinearMap.ker δ = LinearMap.range α)
    (hex3 : LinearMap.ker i2 = LinearMap.range δ)
    (hi2 : Function.Surjective i2) :
    (Function.Surjective α → δ = 0 ∧ Function.Bijective i2) ∧
    (α = 0 → Function.Bijective i1 ∧ Function.Injective δ) := by
  constructor
  · intro hα
    have hδ : δ = 0 := by
      apply LinearMap.ext; intro r
      obtain ⟨x, rfl⟩ := hα r
      exact LinearMap.mem_ker.mp (hex2.symm ▸ ⟨x, rfl⟩)
    have hinj : Function.Injective i2 := by
      rw [← LinearMap.ker_eq_bot, hex3, hδ, LinearMap.range_zero]
    exact ⟨hδ, hinj, hi2⟩
  · intro hα
    have hsurj : Function.Surjective i1 := by
      intro x
      have hx : x ∈ LinearMap.ker α := by rw [hα]; simp
      rw [hex1] at hx
      exact hx
    have hinjδ : Function.Injective δ := by
      rw [← LinearMap.ker_eq_bot, hex2, hα, LinearMap.range_zero]
    exact ⟨⟨hi1, hsurj⟩, hinjδ⟩

lemma part2 (k H1X0 H1Xe H2X0 H2Xe : Type u) [Field k]
    [AddCommGroup H1X0] [Module k H1X0]
    [AddCommGroup H1Xe] [Module k H1Xe]
    [AddCommGroup H2X0] [Module k H2X0]
    [AddCommGroup H2Xe] [Module k H2Xe]
    [FiniteDimensional k H1X0] [FiniteDimensional k H1Xe]
    [FiniteDimensional k H2X0] [FiniteDimensional k H2Xe]
    (i1 : H1X0 →ₗ[k] H1Xe) (α : H1Xe →ₗ[k] k)
    (δ : k →ₗ[k] H2X0) (i2 : H2X0 →ₗ[k] H2Xe)
    (hi1 : Function.Injective i1)
    (hex1 : LinearMap.ker α = LinearMap.range i1)
    (hex2 : LinearMap.ker δ = LinearMap.range α)
    (hex3 : LinearMap.ker i2 = LinearMap.range δ)
    (hi2 : Function.Surjective i2) :
    (α ≠ 0 → δ = 0 ∧ Function.Bijective i2 ∧
      Module.finrank k H1Xe = Module.finrank k H1X0 + 1 ∧
      Module.finrank k H2X0 = Module.finrank k H2Xe) ∧
    (α = 0 → Function.Bijective i1 ∧ Function.Injective δ ∧
      Module.finrank k H1X0 = Module.finrank k H1Xe ∧
      Module.finrank k H2X0 = Module.finrank k H2Xe + 1) := by
  have hp1 := part1 k H1X0 H1Xe H2X0 H2Xe i1 α δ i2 hi1 hex1 hex2 hex3 hi2
  constructor
  · intro hne
    have hsurj : Function.Surjective α := by
      have : ∃ x, α x ≠ 0 := by
        by_contra hall; push_neg at hall
        exact hne (LinearMap.ext hall)
      obtain ⟨x, hx⟩ := this
      intro r
      refine ⟨(r * (α x)⁻¹) • x, ?_⟩
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    obtain ⟨hδ, hbij2⟩ := hp1.1 hsurj
    have hdim1 : Module.finrank k H1Xe = Module.finrank k H1X0 + 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker α
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        hex1, LinearMap.finrank_range_of_inj hi1] at hrn
      omega
    have hdim2 : Module.finrank k H2X0 = Module.finrank k H2Xe :=
      (LinearEquiv.ofBijective i2 hbij2).finrank_eq
    exact ⟨hδ, hbij2, hdim1, hdim2⟩
  · intro h0
    obtain ⟨hbij1, hinjδ⟩ := hp1.2 h0
    have hdim1 : Module.finrank k H1X0 = Module.finrank k H1Xe :=
      (LinearEquiv.ofBijective i1 hbij1).finrank_eq
    have hdim2 : Module.finrank k H2X0 = Module.finrank k H2Xe + 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker i2
      rw [LinearMap.range_eq_top.mpr hi2, finrank_top, hex3,
        LinearMap.finrank_range_of_inj hinjδ, Module.finrank_self] at hrn
      omega
    exact ⟨hbij1, hinjδ, hdim1, hdim2⟩

lemma part3 (R H : Type u) [CommRing R] [AddCommGroup H] [Module R H]
    (ω : H →ₗ[R] H →ₗ[R] R) (γ : H)
    (halt : ∀ x : H, ω x x = 0)
    (hskew : ∀ x y : H, ω x y = -ω y x) :
    (plMonodromy ω γ).comp (plMonodromyInv ω γ) = LinearMap.id ∧
    (plMonodromyInv ω γ).comp (plMonodromy ω γ) = LinearMap.id ∧
    plMonodromy ω γ γ = γ ∧
    (plMonodromy ω γ - LinearMap.id).comp (plMonodromy ω γ - LinearMap.id) = 0 ∧
    (∀ x y : H, ω (plMonodromy ω γ x) (plMonodromy ω γ y) = ω x y) ∧
    ((∀ r : R, r • γ = 0 → r = 0) → ∀ x : H, plMonodromy ω γ x = x ↔ ω x γ = 0) := by
  have h1 : (plMonodromy ω γ).comp (plMonodromyInv ω γ) = LinearMap.id := by
    apply LinearMap.ext; intro x
    simp [plMonodromy, plMonodromyInv, LinearMap.smulRight_apply, map_sub, map_smul, halt γ]
  have h2 : (plMonodromyInv ω γ).comp (plMonodromy ω γ) = LinearMap.id := by
    apply LinearMap.ext; intro x
    simp [plMonodromy, plMonodromyInv, LinearMap.smulRight_apply, map_add, map_smul, halt γ]
  have hfix : plMonodromy ω γ γ = γ := by
    simp [plMonodromy, halt γ]
  have hunip : (plMonodromy ω γ - LinearMap.id).comp (plMonodromy ω γ - LinearMap.id) = 0 := by
    apply LinearMap.ext; intro x
    simp [plMonodromy, LinearMap.smulRight_apply, halt γ]
  have hpres : ∀ x y : H, ω (plMonodromy ω γ x) (plMonodromy ω γ y) = ω x y := by
    intro x y
    change ω (x + ω x γ • γ) (y + ω y γ • γ) = ω x y
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      halt γ, mul_zero, add_zero]
    rw [hskew γ y]; ring
  have hinv : (∀ r : R, r • γ = 0 → r = 0) → ∀ x : H, plMonodromy ω γ x = x ↔ ω x γ = 0 := by
    intro htf x
    constructor
    · intro h
      have h0 : ω x γ • γ = 0 := by
        change x + ω x γ • γ = x at h
        exact add_left_cancel (a := x) (by simpa using h)
      exact htf _ h0
    · intro h
      change x + ω x γ • γ = x
      rw [h, zero_smul, add_zero]
  exact ⟨h1, h2, hfix, hunip, hpres, hinv⟩

lemma part4 :
    Function.Surjective (stdSymp.flip ((1 : ℤ), (0 : ℤ))) ∧
    (∀ p : ℤ × ℤ, stdSymp.flip ((1 : ℤ), (0 : ℤ)) p = 0 ↔ ∃ n : ℤ, p = n • ((1 : ℤ), (0 : ℤ))) ∧
    (∀ (n : ℕ) (a b : ℤ), ((plMonodromy stdSymp ((1 : ℤ), (0 : ℤ))) ^ n) (a, b) =
      (a - (n : ℤ) * b, b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    refine ⟨(0, -r), ?_⟩
    change stdSymp (0, -r) (1, 0) = r
    simp [stdSymp]
  · intro ⟨a, b⟩
    constructor
    · intro h
      change stdSymp (a, b) (1, 0) = 0 at h
      have hb : b = 0 := by simp [stdSymp] at h; omega
      exact ⟨a, by simp [hb]⟩
    · rintro ⟨n, hn⟩
      cases hn
      simp [stdSymp]
  · intro n a b
    induction n generalizing a b with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      change (a - (k : ℤ) * b, b) + stdSymp (a - (k : ℤ) * b, b) (1, 0) • (1, 0) = _
      ext <;> simp [stdSymp]; ring

end OMA424218

theorem OMA.solution : type_of% @OMA.S_mo_424218.main :=
  ⟨OMA424218.part1, OMA424218.part2, OMA424218.part3, OMA424218.part4⟩
