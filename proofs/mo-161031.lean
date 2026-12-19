import OMAStatements.S_mo_161031
import Mathlib

namespace OMA.P161031

structure G where
  u : ZMod 341
  v : ZMod 341
  h : u ^ 5 = 1

lemma G.ext {a b : G} (hu : a.u = b.u) (hv : a.v = b.v) : a = b := by
  cases a; cases b; simp only [G.mk.injEq]; exact ⟨hu, hv⟩

instance : Mul G := ⟨fun a b => ⟨a.u * b.u, a.v + a.u * b.v, by rw [mul_pow, a.h, b.h, one_mul]⟩⟩
instance : One G := ⟨⟨1, 0, one_pow _⟩⟩
instance : Inv G :=
  ⟨fun a => ⟨a.u ^ 4, -(a.u ^ 4 * a.v), by rw [← pow_mul, mul_comm, pow_mul, a.h, one_pow]⟩⟩

@[simp] lemma mul_u (a b : G) : (a * b).u = a.u * b.u := rfl
@[simp] lemma mul_v (a b : G) : (a * b).v = a.v + a.u * b.v := rfl
@[simp] lemma one_u : (1 : G).u = 1 := rfl
@[simp] lemma one_v : (1 : G).v = 0 := rfl

instance : Group G := Group.ofLeftAxioms
  (fun a b c => G.ext (mul_assoc _ _ _) (by simp only [mul_v, mul_u]; ring))
  (fun a => G.ext (one_mul _) (by simp))
  (fun a => G.ext (by show a.u ^ 4 * a.u = 1; rw [← pow_succ, a.h])
    (by show -(a.u ^ 4 * a.v) + a.u ^ 4 * a.v = 0; ring))

instance : Finite G := Finite.of_injective (fun g : G => (g.u, g.v))
  (fun a b h => G.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

lemma pow_u (a : G) (k : ℕ) : (a ^ k).u = a.u ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

lemma pow_v (a : G) (hu : a.u = 1) (k : ℕ) : (a ^ k).v = k * a.v := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih, pow_u, hu]; ring

def n₀ : G := ⟨1, 1, one_pow _⟩
def g₁ : G := ⟨125, 1, by decide⟩
def g₂ : G := ⟨4, 0, by decide⟩

/-- every automorphism preserves the multiplier -/
lemma aut_u (α : MulAut G) (g : G) : (α g).u = g.u := by
  set m := α.symm n₀ with hm
  have hn : n₀ ^ 341 = 1 := G.ext (by simp [pow_u, n₀]) (by rw [pow_v _ rfl]; simp [n₀]; decide)
  have hm341 : m ^ 341 = 1 := by rw [hm, ← map_pow, hn, map_one]
  have hmu : m.u = 1 := by
    have h1 := congrArg G.u hm341
    rw [pow_u, one_u] at h1
    have h2 : m.u ^ 341 = (m.u ^ 5) ^ 68 * m.u := by ring
    rw [h2, m.h, one_pow, one_mul] at h1; exact h1
  have hrel : g * m = m ^ g.u.val * g := by
    refine G.ext (by simp [pow_u, hmu]) ?_
    simp only [mul_v, mul_u, pow_v _ hmu, pow_u, hmu, one_pow, one_mul, ZMod.natCast_zmod_val]
    ring
  have h2 := congrArg α hrel
  rw [map_mul, map_mul, map_pow, hm, MulEquiv.apply_symm_apply] at h2
  have h3 := congrArg G.v h2
  simp only [mul_v, mul_u, pow_v _ (rfl : n₀.u = 1), pow_u, ZMod.natCast_zmod_val] at h3
  simp only [n₀, one_pow, one_mul, mul_one] at h3
  linear_combination h3

def chi : G →* (ZMod 341)ˣ where
  toFun g := ⟨g.u, g.u ^ 4, by rw [← pow_succ', g.h], by rw [← pow_succ, g.h]⟩
  map_one' := Units.ext rfl
  map_mul' := fun _ _ => Units.ext rfl

lemma hgen : ∀ u : ZMod 341, u ^ 5 = 1 → ∃ i j : Fin 5, u = 125 ^ (i : ℕ) * 4 ^ (j : ℕ) := by
  decide +kernel

lemma all_mem (R : Subgroup G) (h1 : g₁ ∈ R) (h2 : g₂ ∈ R) (g : G) : g ∈ R := by
  have ht : (⟨1, -3, one_pow _⟩ : G) ∈ R := by
    have : (⟨1, -3, one_pow _⟩ : G) = g₁ * g₂ * (g₂ * g₁)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact G.ext (by decide) (by decide)
    rw [this]; exact R.mul_mem (R.mul_mem h1 h2) (R.inv_mem (R.mul_mem h2 h1))
  obtain ⟨i, j, hij⟩ := hgen g.u g.h
  obtain ⟨g', hg'R, hg'u⟩ : ∃ g' ∈ R, g'.u = g.u :=
    ⟨g₁ ^ (i : ℕ) * g₂ ^ (j : ℕ), R.mul_mem (R.pow_mem h1 _) (R.pow_mem h2 _),
      by simp only [mul_u, pow_u, hij, g₁, g₂]⟩
  have h227 : (227 * (-3) : ZMod 341) = 1 := by decide
  have : g = (⟨1, -3, one_pow _⟩ : G) ^ ((g.v - g'.v) * 227).val * g' := by
    refine G.ext ?_ ?_
    · simp only [mul_u, pow_u, one_pow, one_mul, hg'u]
    · simp only [mul_v, pow_v _ (rfl : (⟨1, -3, one_pow _⟩ : G).u = 1), pow_u, one_pow,
        one_mul, ZMod.natCast_zmod_val]
      linear_combination (g'.v - g.v) * h227
  rw [this]; exact R.mul_mem (R.pow_mem ht _) hg'R

open OMA.S_mo_161031 in
lemma factor {A : Type} [CommGroup A] (ψ : FreeGroup (Fin 2) →* A) (w : FreeGroup (Fin 2)) :
    ψ w = ψ (FreeGroup.of 0) ^ (Multiplicative.toAdd (expSum 0 w)) *
      ψ (FreeGroup.of 1) ^ (Multiplicative.toAdd (expSum 1 w)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => fin_cases i <;> simp [expSum]
  | inv_of i ih =>
    rw [map_inv ψ, ih, map_inv (expSum 0), map_inv (expSum 1), toAdd_inv, toAdd_inv, zpow_neg,
      zpow_neg, mul_inv]
  | mul x y hx hy =>
    rw [map_mul ψ, hx, hy, map_mul (expSum 0), map_mul (expSum 1), toAdd_mul, toAdd_mul,
      zpow_add, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

open OMA.S_mo_161031 in
lemma e_comp (φ : MulAut (FreeGroup (Fin 2))) (i : Fin 2) (w : FreeGroup (Fin 2)) :
    Multiplicative.toAdd (expSum i (φ w)) =
      Multiplicative.toAdd (expSum 0 w) * Multiplicative.toAdd (expSum i (φ (FreeGroup.of 0))) +
      Multiplicative.toAdd (expSum 1 w) * Multiplicative.toAdd (expSum i (φ (FreeGroup.of 1))) := by
  have := congrArg Multiplicative.toAdd (factor ((expSum i).comp φ.toMonoidHom) w)
  simpa [toAdd_mul, toAdd_zpow] using this

open OMA.S_mo_161031 in
lemma abDet_unit (θ : MulAut (FreeGroup (Fin 2))) : abDet θ = 1 ∨ abDet θ = -1 := by
  have h00 := e_comp θ⁻¹ 0 (θ (FreeGroup.of 0))
  have h01 := e_comp θ⁻¹ 1 (θ (FreeGroup.of 0))
  have h10 := e_comp θ⁻¹ 0 (θ (FreeGroup.of 1))
  have h11 := e_comp θ⁻¹ 1 (θ (FreeGroup.of 1))
  rw [MulAut.inv_apply_self] at h00 h01 h10 h11
  have e00 : Multiplicative.toAdd (expSum 0 (FreeGroup.of (0 : Fin 2))) = 1 := by simp [expSum]
  have e01 : Multiplicative.toAdd (expSum 1 (FreeGroup.of (0 : Fin 2))) = 0 := by simp [expSum]
  have e10 : Multiplicative.toAdd (expSum 0 (FreeGroup.of (1 : Fin 2))) = 0 := by simp [expSum]
  have e11 : Multiplicative.toAdd (expSum 1 (FreeGroup.of (1 : Fin 2))) = 1 := by simp [expSum]
  rw [e00] at h00; rw [e01] at h01; rw [e10] at h10; rw [e11] at h11
  have : abDet θ * abDet θ⁻¹ = 1 := by
    unfold abDet
    linear_combination
      (-(Multiplicative.toAdd (expSum 0 (θ (FreeGroup.of 1))) *
          Multiplicative.toAdd (expSum 1 (θ⁻¹ (FreeGroup.of 0))) +
        Multiplicative.toAdd (expSum 1 (θ (FreeGroup.of 1))) *
          Multiplicative.toAdd (expSum 1 (θ⁻¹ (FreeGroup.of 1))))) * h00 - h11 +
      (Multiplicative.toAdd (expSum 0 (θ (FreeGroup.of 1))) *
          Multiplicative.toAdd (expSum 0 (θ⁻¹ (FreeGroup.of 0))) +
        Multiplicative.toAdd (expSum 1 (θ (FreeGroup.of 1))) *
          Multiplicative.toAdd (expSum 0 (θ⁻¹ (FreeGroup.of 1)))) * h01
  exact Int.eq_one_or_neg_one_of_mul_eq_one this

lemma zpow5 (a : (ZMod 341)ˣ) (ha : a ^ 5 = 1) (n : ℤ) : a ^ n = a ^ (n % 5).toNat := by
  have h : n = ((n % 5).toNat : ℤ) + 5 * (n / 5) := by omega
  have h5 : a ^ (5 : ℤ) = 1 := by exact_mod_cast ha
  conv_lhs => rw [h]
  rw [zpow_add, zpow_natCast, zpow_mul, h5, one_zpow, mul_one]

lemma indep : ∀ i j : Fin 5, ((125 : ZMod 341) ^ (i : ℕ) * 4 ^ (j : ℕ) = 125 → i = 1 ∧ j = 0) ∧
    ((125 : ZMod 341) ^ (i : ℕ) * 4 ^ (j : ℕ) = 16 → i = 0 ∧ j = 2) := by
  decide +kernel

end OMA.P161031

open OMA.P161031 OMA.S_mo_161031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161031.main) := by
  intro H
  have hnc : ¬ ∀ g h : G, g * h = h * g := fun h => by
    have h' := congrArg G.v (h g₁ g₂)
    revert h'; decide
  let σ₁ : FreeGroup (Fin 2) →* G := FreeGroup.lift ![g₁, g₂]
  let σ₂ : FreeGroup (Fin 2) →* G := FreeGroup.lift ![g₁, g₂ ^ 2]
  have hs1 : Function.Surjective σ₁ := fun g => MonoidHom.mem_range.1
    (all_mem σ₁.range ⟨FreeGroup.of 0, by simp [σ₁]⟩ ⟨FreeGroup.of 1, by simp [σ₁]⟩ g)
  have hs2 : Function.Surjective σ₂ := fun g => MonoidHom.mem_range.1
    (all_mem σ₂.range ⟨FreeGroup.of 0, by simp [σ₂]⟩ (by
      have h5 : g₂ = (g₂ ^ 2) ^ 3 := G.ext (by decide) (by decide)
      have hm : g₂ ^ 2 ∈ σ₂.range := ⟨FreeGroup.of 1, by simp [σ₂]⟩
      rw [h5]; exact σ₂.range.pow_mem hm 3) g)
  have hAN : AlmostNice G := by
    rcases H G hnc ⟨σ₁, hs1⟩ with ⟨ρ, hρ, h⟩ | h
    · exact ⟨ρ, hρ, fun σ hσ => let ⟨α, φ, _, hw⟩ := h σ hσ; ⟨α, φ, hw⟩⟩
    · exact h
  obtain ⟨ρ, -, h⟩ := hAN
  obtain ⟨α₁, φ₁, h1⟩ := h σ₁ hs1
  obtain ⟨α₂, φ₂, h2⟩ := h σ₂ hs2
  have key : ∀ w, chi (σ₂ w) = (chi.comp σ₁) ((φ₁⁻¹ * φ₂) w) := by
    intro w
    apply Units.ext
    show (σ₂ w).u = (σ₁ ((φ₁⁻¹ * φ₂) w)).u
    rw [h2 w, h1, aut_u, aut_u, MulAut.mul_apply, MulAut.apply_inv_self]
  have hA5 : chi g₁ ^ 5 = 1 := Units.ext (by show (125 : ZMod 341) ^ 5 = 1; decide)
  have hB5 : chi g₂ ^ 5 = 1 := Units.ext (by show (4 : ZMod 341) ^ 5 = 1; decide)
  have kx := key (FreeGroup.of 0)
  have ky := key (FreeGroup.of 1)
  rw [factor (chi.comp σ₁)] at kx ky
  have e1 : (chi.comp σ₁) (FreeGroup.of 0) = chi g₁ := by simp [σ₁]
  have e2 : (chi.comp σ₁) (FreeGroup.of 1) = chi g₂ := by simp [σ₁]
  have e3 : σ₂ (FreeGroup.of 0) = g₁ := by simp [σ₂]
  have e4 : σ₂ (FreeGroup.of 1) = g₂ ^ 2 := by simp [σ₂]
  rw [e1, e2, zpow5 _ hA5, zpow5 _ hB5] at kx ky
  rw [e3] at kx; rw [e4] at ky
  set θ := φ₁⁻¹ * φ₂ with hθ
  set P := Multiplicative.toAdd (expSum 0 (θ (FreeGroup.of 0))) with hP
  set Q := Multiplicative.toAdd (expSum 1 (θ (FreeGroup.of 0))) with hQ
  set R := Multiplicative.toAdd (expSum 0 (θ (FreeGroup.of 1))) with hR
  set S := Multiplicative.toAdd (expSum 1 (θ (FreeGroup.of 1))) with hS
  have bP : (P % 5).toNat < 5 := by omega
  have bQ : (Q % 5).toNat < 5 := by omega
  have bR : (R % 5).toNat < 5 := by omega
  have bS : (S % 5).toNat < 5 := by omega
  have kx' : (125 : ZMod 341) ^ (P % 5).toNat * 4 ^ (Q % 5).toNat = 125 :=
    (congrArg Units.val kx).symm
  have hv : ((chi (g₂ ^ 2) : (ZMod 341)ˣ) : ZMod 341) = 16 := by
    show (g₂ ^ 2).u = 16
    rw [pow_u]; decide
  have ky' : (125 : ZMod 341) ^ (R % 5).toNat * 4 ^ (S % 5).toNat = 16 :=
    ((congrArg Units.val ky).symm).trans hv
  have i1 := (indep ⟨_, bP⟩ ⟨_, bQ⟩).1 kx'
  have i2 := (indep ⟨_, bR⟩ ⟨_, bS⟩).2 ky'
  have hP1 : P % 5 = 1 := by have := congrArg Fin.val i1.1; simp at this; omega
  have hQ0 : Q % 5 = 0 := by have := congrArg Fin.val i1.2; simp at this; omega
  have hR0 : R % 5 = 0 := by have := congrArg Fin.val i2.1; simp at this; omega
  have hS2 : S % 5 = 2 := by have := congrArg Fin.val i2.2; simp at this; omega
  have hdet : (P * S - Q * R) % 5 = 2 := by
    rw [Int.sub_emod, Int.mul_emod, Int.mul_emod Q R, hP1, hQ0, hR0, hS2]; rfl
  have hu : P * S - Q * R = 1 ∨ P * S - Q * R = -1 := abDet_unit θ
  rcases hu with hu | hu <;> rw [hu] at hdet <;> exact absurd hdet (by decide)
