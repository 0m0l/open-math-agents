import OMAStatements.S_mo_383501
import Mathlib
-- Credit: @pankajarm

namespace OMA.X274w1

theorem adj_dec {B : Type} [CommRing B] [Algebra ℚ B] (h x : B)
    (hx : x ∈ Algebra.adjoin ℚ ({h} : Set B)) :
    ∃ (c : ℚ) (g : B), x = algebraMap ℚ B c + h * g := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨f, rfl⟩ := hx
  refine ⟨f.coeff 0, Polynomial.aeval h f.divX, ?_⟩
  show Polynomial.aeval h f = _
  conv_lhs => rw [← Polynomial.X_mul_divX_add f]
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  ring

theorem hbeta {B : Type} [CommRing B] [Algebra ℚ B] (d : B →ₗ[ℚ] ℚ) (h z β : B) (c : ℚ)
    (hdz : d z = 1) (hhz : h * z = 0) (hb : h * β = algebraMap ℚ B c) : h * β = 0 := by
  by_cases hc : c = 0
  · rw [hb, hc, map_zero]
  · exfalso
    have : z = 0 := by
      calc z = (algebraMap ℚ B c⁻¹ * algebraMap ℚ B c) * z := by
              rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
        _ = algebraMap ℚ B c⁻¹ * β * (h * z) := by rw [← hb]; ring
        _ = 0 := by rw [hhz, mul_zero]
    rw [this, map_zero] at hdz
    exact zero_ne_one hdz

variable {A B M : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
  [AddCommGroup M] [Module ℚ M]

theorem pj_zero (p : A →ₗ[ℚ] M) (j : B →ₗ[ℚ] A) (d : B →ₗ[ℚ] ℚ)
    (hker : ∀ a, p a = 0 ↔ ∃ b, d b = 0 ∧ j b = a) (b : B) (hb : d b = 0) : p (j b) = 0 :=
  (hker _).2 ⟨b, hb, rfl⟩

theorem lift_ex (p : A →ₗ[ℚ] M) (j : B →ₗ[ℚ] A) (r : A →ₐ[ℚ] B) (d : B →ₗ[ℚ] ℚ)
    (h z : B) (hp : Function.Surjective p)
    (hker : ∀ a, p a = 0 ↔ ∃ b, d b = 0 ∧ j b = a)
    (hdz : d z = 1) (hhz : h * z = 0) (hrj : ∀ b, r (j b) = h * b)
    (hadj : ∀ a, r a ∈ Algebra.adjoin ℚ ({h} : Set B)) :
    ∀ x, ∃ a, p a = x ∧ OMA.S_mo_383501.Normalized r a := by
  intro x
  obtain ⟨a0, rfl⟩ := hp x
  obtain ⟨c, g, hcg⟩ := adj_dec h _ (hadj a0)
  have hd : d (g - d g • z) = 0 := by
    rw [map_sub, map_smul, hdz, smul_eq_mul, mul_one, sub_self]
  refine ⟨a0 - j (g - d g • z), ?_, c, ?_⟩
  · rw [map_sub, pj_zero p j d hker _ hd, sub_zero]
  · rw [map_sub, hrj, hcg, mul_sub, mul_smul_comm, hhz, smul_zero, sub_zero]
    ring

theorem wd (p : A →ₗ[ℚ] M) (j : B →ₗ[ℚ] A) (r : A →ₐ[ℚ] B) (d : B →ₗ[ℚ] ℚ)
    (h z : B)
    (hker : ∀ a, p a = 0 ↔ ∃ b, d b = 0 ∧ j b = a)
    (hdz : d z = 1) (hhz : h * z = 0) (hrj : ∀ b, r (j b) = h * b)
    (hproj : ∀ a b, a * j b = j (r a * b))
    (hadj : ∀ a, r a ∈ Algebra.adjoin ℚ ({h} : Set B))
    (a1 a2 b1 b2 : A) (h1 : OMA.S_mo_383501.Normalized r a1)
    (h2 : OMA.S_mo_383501.Normalized r a2) (ha : p a1 = p a2) (hb : p b1 = p b2) :
    p (a1 * b1) = p (a2 * b2) := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  have s1 : p (a1 * b1) = p (a1 * b2) := by
    obtain ⟨β, hβ, hjβ⟩ := (hker (b1 - b2)).1 (by rw [map_sub, hb, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← mul_sub, ← hjβ, hproj, hc1, ← Algebra.smul_def]
    exact pj_zero p j d hker _ (by rw [map_smul, hβ, smul_zero])
  have s2 : p (a1 * b2) = p (a2 * b2) := by
    obtain ⟨β, hβ, hjβ⟩ := (hker (a1 - a2)).1 (by rw [map_sub, ha, sub_self])
    have hrβ : h * β = algebraMap ℚ B (c1 - c2) := by
      rw [← hrj, hjβ, map_sub, hc1, hc2, map_sub]
    have h0 := hbeta d h z β _ hdz hhz hrβ
    obtain ⟨c, g, hcg⟩ := adj_dec h _ (hadj b2)
    rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← hjβ, mul_comm, hproj, hcg, add_mul,
      mul_assoc, mul_comm g, ← mul_assoc, h0, zero_mul, add_zero, ← Algebra.smul_def]
    exact pj_zero p j d hker _ (by rw [map_smul, hβ, smul_zero])
  rw [s1, s2]

end OMA.X274w1

open OMA.X274w1 in
theorem OMA.solution : type_of% @OMA.S_mo_383501.main := by
  intro A B M _ _ _ _ _ _ C _ _ p j r d h z u act hp hker hdz hhz hrj hproj hadj hu hact
  have hL := lift_ex p j r d h z hp hker hdz hhz hrj hadj
  have W := wd p j r d h z hker hdz hhz hrj hproj hadj
  have nmul : ∀ a b, OMA.S_mo_383501.Normalized r a → OMA.S_mo_383501.Normalized r b →
      OMA.S_mo_383501.Normalized r (a * b) := by
    rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c * c', by rw [map_mul, hc, hc', map_mul]⟩
  have n1 : OMA.S_mo_383501.Normalized r 1 := ⟨1, by rw [map_one, map_one]⟩
  refine ⟨hL, ?_⟩
  -- the product
  have key : ∀ μ : M → M → M, OMA.S_mo_383501.ProductRule p r μ →
      (∀ x, μ (p 1) x = x) ∧
      (∀ x y, μ x y = μ y x) ∧
      (∀ x y w, μ (μ x y) w = μ x (μ y w)) ∧
      (∀ x y w, μ x (y + w) = μ x y + μ x w) ∧
      (∀ x (q : ℚ) y, μ x (q • y) = q • μ x y) ∧
      (∀ c y, μ (p (u c)) y = act c y) := by
    intro μ hμ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨b, rfl⟩ := hp x
      rw [hμ 1 n1 b, one_mul]
    · intro x y
      obtain ⟨a, rfl, ha⟩ := hL x
      obtain ⟨b, rfl, hb⟩ := hL y
      rw [hμ a ha b, hμ b hb a, mul_comm]
    · intro x y w
      obtain ⟨a, rfl, ha⟩ := hL x
      obtain ⟨b, rfl, hb⟩ := hL y
      obtain ⟨c, rfl⟩ := hp w
      rw [hμ a ha b, hμ _ (nmul a b ha hb) c, hμ b hb c, hμ a ha, mul_assoc]
    · intro x y w
      obtain ⟨a, rfl, ha⟩ := hL x
      obtain ⟨b, rfl⟩ := hp y
      obtain ⟨c, rfl⟩ := hp w
      rw [← map_add, hμ a ha, hμ a ha, hμ a ha, mul_add, map_add]
    · intro x q y
      obtain ⟨a, rfl, ha⟩ := hL x
      obtain ⟨b, rfl⟩ := hp y
      rw [← map_smul, hμ a ha, hμ a ha, mul_smul_comm, map_smul]
    · intro c y
      obtain ⟨b, rfl⟩ := hp y
      rw [hμ _ (hu c) b, hact]
  let lf : M → A := fun x => Classical.choose (hL x)
  have lf1 : ∀ x, p (lf x) = x := fun x => (Classical.choose_spec (hL x)).1
  have lf2 : ∀ x, OMA.S_mo_383501.Normalized r (lf x) := fun x => (Classical.choose_spec (hL x)).2
  let sf : M → A := fun x => Classical.choose (hp x)
  have sf1 : ∀ x, p (sf x) = x := fun x => Classical.choose_spec (hp x)
  have hPR : OMA.S_mo_383501.ProductRule p r (fun x y => p (lf x * sf y)) := by
    intro a ha b
    exact W _ _ _ _ (lf2 _) ha (lf1 _) (sf1 _)
  refine ⟨fun x y => p (lf x * sf y), ⟨hPR, key _ hPR⟩, ?_⟩
  rintro μ ⟨hμ, -⟩
  funext x y
  rw [← lf1 x, ← sf1 y, hμ _ (lf2 x), lf1 x, sf1 y]
