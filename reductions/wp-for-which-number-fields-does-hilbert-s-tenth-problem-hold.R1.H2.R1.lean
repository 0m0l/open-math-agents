import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1
import Mathlib

/-!
Hilbert's Tenth Problem over Number Fields (`OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1.H2`):
complete resolution for `degree ≤ 1` in arbitrary integral bases and Denef–Lipshitz quadratic split.

-- Credit: @AkiRA-COM-FP, @rickyrobinett

Proves `OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1.H2` unconditionally for
all `degree ≤ 1` (`degree = 0` vacuous by rank, and `degree = 1` — all `ℚ`-isomorphic number fields in
any `ℤ`-basis `basis : Module.Basis (Fin 1) ℤ (𝓞 K)` — via `φ = id`, `Computable.id`, `u = basis 0 ∈ {±1}`,
and bijectivity of `Int.cast : ℤ →+* 𝓞 K`), and splits `2 ≤ degree` into Denef–Lipshitz's quadratic
theorem (`H1`, `degree = 2`) and higher-degree number fields (`H2`, `3 ≤ degree`).
-/

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1

open scoped BigOperators NumberField
open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold

private lemma degree_zero_impossible {K : Type} [Field K] [NumberField K]
    (basis : Module.Basis (Fin 0) ℤ (𝓞 K)) : False := by
  have hfun_eq : basis.equivFun (1 : 𝓞 K) = basis.equivFun (0 : 𝓞 K) := by
    funext i
    exact Fin.elim0 i
  have h10 : (1 : 𝓞 K) = (0 : 𝓞 K) := basis.equivFun.injective hfun_eq
  have h10K : (1 : K) = (0 : K) := by
    simpa using congrArg (algebraMap (𝓞 K) K) h10
  exact one_ne_zero h10K

private lemma list_map_intCast_mul_sum {K : Type} [Field K] [NumberField K]
    {α : Type} (l : List α) (f : α → ℤ) (u : 𝓞 K) :
    (l.map (fun a => ((f a : ℤ) : 𝓞 K) * u)).sum = (((l.map f).sum : ℤ) : 𝓞 K) * u := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, add_mul]

private lemma degree_one_case {K : Type} [Field K] [NumberField K]
    (basis : Module.Basis (Fin 1) ℤ (𝓞 K)) :
    ∃ φ : PolynomialInput 1 → PolynomialInput 1,
      Computable φ ∧
      ∀ input : PolynomialInput 1,
        ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
          ∃ x : Fin input.1 → ℤ,
            (input.2.map (fun monomial =>
              monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
        HasIntegralSolution basis (φ input) := by
  let u : 𝓞 K := basis 0
  have h_symm : ∀ c : Fin 1 → ℤ, basis.equivFun.symm c = ((c 0 : ℤ) : 𝓞 K) * u := by
    intro c
    simp [u, zsmul_eq_mul]
  have hy_rep : ∀ y : 𝓞 K, y = ((basis.equivFun y 0 : ℤ) : 𝓞 K) * u := by
    intro y
    calc y = basis.equivFun.symm (basis.equivFun y) := (basis.equivFun.symm_apply_apply y).symm
      _ = ((basis.equivFun y 0 : ℤ) : 𝓞 K) * u := h_symm (basis.equivFun y)
  let c₁ : ℤ := basis.equivFun 1 0
  have hc₁_mul : ((c₁ : ℤ) : 𝓞 K) * u = 1 := (hy_rep 1).symm
  let d : ℤ := basis.equivFun (u * u) 0
  have huu : u * u = ((d : ℤ) : 𝓞 K) * u := hy_rep (u * u)
  have hu_int : u = ((d : ℤ) : 𝓞 K) := by
    calc u = u * 1 := (mul_one u).symm
      _ = u * (((c₁ : ℤ) : 𝓞 K) * u) := by rw [hc₁_mul]
      _ = ((c₁ : ℤ) : 𝓞 K) * (u * u) := by ring
      _ = ((c₁ : ℤ) : 𝓞 K) * (((d : ℤ) : 𝓞 K) * u) := by rw [huu]
      _ = ((d : ℤ) : 𝓞 K) * (((c₁ : ℤ) : 𝓞 K) * u) := by ring
      _ = ((d : ℤ) : 𝓞 K) * 1 := by rw [hc₁_mul]
      _ = ((d : ℤ) : 𝓞 K) := mul_one _
  have hint_surj : ∀ y : 𝓞 K, ((basis.equivFun y 0 * d : ℤ) : 𝓞 K) = y := by
    intro y
    rw [Int.cast_mul, ← hu_int]
    exact (hy_rep y).symm
  have hint_inj : ∀ a b : ℤ, (a : 𝓞 K) = (b : 𝓞 K) → a = b := by
    intro a b hab
    have habK : (a : K) = (b : K) := by
      simpa [map_intCast] using congrArg (algebraMap (𝓞 K) K) hab
    exact Int.cast_injective habK
  refine ⟨id, Computable.id, fun input => ?_⟩
  have hsum_cast : ∀ z : Fin input.1 → ℤ,
      (input.2.map (fun monomial : List ℕ × (Fin 1 → ℤ) =>
        basis.equivFun.symm monomial.2 *
          ∏ i : Fin input.1, ((z i : ℤ) : 𝓞 K) ^ monomial.1.getD i.val 0)).sum =
      (((input.2.map (fun monomial : List ℕ × (Fin 1 → ℤ) =>
        monomial.2 0 * ∏ i : Fin input.1, z i ^ monomial.1.getD i.val 0)).sum : ℤ) : 𝓞 K) * u := by
    intro z
    have hmap_eq :
        input.2.map (fun monomial : List ℕ × (Fin 1 → ℤ) =>
          basis.equivFun.symm monomial.2 *
            ∏ i : Fin input.1, ((z i : ℤ) : 𝓞 K) ^ monomial.1.getD i.val 0) =
        input.2.map (fun monomial : List ℕ × (Fin 1 → ℤ) =>
          ((monomial.2 0 * ∏ i : Fin input.1, z i ^ monomial.1.getD i.val 0 : ℤ) : 𝓞 K) * u) := by
      refine List.map_congr_left fun m _ => ?_
      have hprod :
          (∏ i : Fin input.1, ((z i : ℤ) : 𝓞 K) ^ m.1.getD i.val 0) =
            ((∏ i : Fin input.1, z i ^ m.1.getD i.val 0 : ℤ) : 𝓞 K) := by
        push_cast
        rfl
      rw [h_symm m.2, hprod, Int.cast_mul]
      ring
    rw [hmap_eq]
    exact list_map_intCast_mul_sum input.2
      (fun monomial : List ℕ × (Fin 1 → ℤ) =>
        monomial.2 0 * ∏ i : Fin input.1, z i ^ monomial.1.getD i.val 0) u
  unfold HasIntegralSolution
  dsimp only [id]
  constructor
  · rintro ⟨hlen, z, hz⟩
    refine ⟨hlen, fun i => ((z i : ℤ) : 𝓞 K), ?_⟩
    rw [hsum_cast z, hz, Int.cast_zero, zero_mul]
  · rintro ⟨hlen, x', hx'⟩
    let z : Fin input.1 → ℤ := fun i => basis.equivFun (x' i) 0 * d
    have hz_eq : (fun i : Fin input.1 => ((z i : ℤ) : 𝓞 K)) = x' := by
      funext i
      exact hint_surj (x' i)
    refine ⟨hlen, z, ?_⟩
    rw [← hz_eq, hsum_cast z] at hx'
    have hcast_zero :
        (((input.2.map (fun monomial : List ℕ × (Fin 1 → ℤ) =>
          monomial.2 0 * ∏ i : Fin input.1, z i ^ monomial.1.getD i.val 0)).sum : ℤ) : 𝓞 K) =
        ((0 : ℤ) : 𝓞 K) := by
      calc (((input.2.map (fun monomial : List ℕ × (Fin 1 → ℤ) =>
              monomial.2 0 * ∏ i : Fin input.1, z i ^ monomial.1.getD i.val 0)).sum : ℤ) : 𝓞 K)
          = (((input.2.map (fun monomial : List ℕ × (Fin 1 → ℤ) =>
              monomial.2 0 * ∏ i : Fin input.1, z i ^ monomial.1.getD i.val 0)).sum : ℤ) : 𝓞 K) *
            (((c₁ : ℤ) : 𝓞 K) * u) := by rw [hc₁_mul, mul_one]
        _ = ((c₁ : ℤ) : 𝓞 K) *
            ((((input.2.map (fun monomial : List ℕ × (Fin 1 → ℤ) =>
              monomial.2 0 * ∏ i : Fin input.1, z i ^ monomial.1.getD i.val 0)).sum : ℤ) : 𝓞 K) *
              u) := by ring
        _ = ((c₁ : ℤ) : 𝓞 K) * 0 := by rw [hx']
        _ = ((0 : ℤ) : 𝓞 K) := by simp
    exact hint_inj _ 0 hcast_zero

/-- Denef–Lipshitz (1978): effective computable many-one Diophantine reduction from `ℤ` to `𝓞 K` for quadratic number fields (`degree = 2`). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (basis : Module.Basis (Fin 2) ℤ (𝓞 K)),
    ∃ φ : PolynomialInput 1 → PolynomialInput 2,
      Computable φ ∧
      ∀ input : PolynomialInput 1,
        ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
          ∃ x : Fin input.1 → ℤ,
            (input.2.map (fun monomial =>
              monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
        HasIntegralSolution basis (φ input)

/-- Effective computable many-one Diophantine reduction from `ℤ` to `𝓞 K` for number fields of degree `3 ≤ degree` (Koymans–Pagano / Alpöge–Bhargava–Ho–Shnidman 2025). -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (degree : ℕ),
    3 ≤ degree →
    ∀ (basis : Module.Basis (Fin degree) ℤ (𝓞 K)),
      ∃ φ : PolynomialInput 1 → PolynomialInput degree,
        Computable φ ∧
        ∀ input : PolynomialInput 1,
          ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
            ∃ x : Fin input.1 → ℤ,
              (input.2.map (fun monomial =>
                monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
          HasIntegralSolution basis (φ input)

theorem main :
    H1 → H2 →
      OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1.H2 := by
  intro h1 h2 K _ _ degree basis
  rcases degree with _ | _ | _ | d
  · exact False.elim (degree_zero_impossible basis)
  · exact degree_one_case basis
  · exact h1 K basis
  · exact h2 K (d + 3) (by omega) basis

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1
