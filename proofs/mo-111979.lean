import OMAStatements.S_mo_111979
import Mathlib

open OMA.S_mo_111979

theorem OMA.solution : type_of% @OMA.S_mo_111979.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ r hr hrK
    have htr_scal : ∀ lam : K, Matrix.trace (Matrix.scalar (Fin r) lam) = (r : K) * lam := by
      intro lam
      simp [Matrix.trace, Matrix.scalar_apply]
    have hbij : Function.Bijective (scalarTrace K r) := by
      constructor
      · intro a b hab
        exact mul_left_cancel₀ hrK hab
      · intro y
        exact ⟨(r : K)⁻¹ * y, by
          change (r : K) * ((r : K)⁻¹ * y) = y
          rw [← mul_assoc, mul_inv_cancel₀ hrK, one_mul]⟩
    have hker : LinearMap.ker (scalarTrace K r) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hbij.1
    have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin r) K K) := fun y =>
      ⟨Matrix.scalar (Fin r) ((r : K)⁻¹ * y), by
        change Matrix.trace (Matrix.scalar (Fin r) ((r : K)⁻¹ * y)) = y
        rw [htr_scal, ← mul_assoc, mul_inv_cancel₀ hrK, one_mul]⟩
    have hdim : Module.finrank K (tracelessMats K r) = r ^ 2 - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin r) K K)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at hrn
      have hsq : r * r = r ^ 2 := (sq r).symm
      rw [hsq] at hrn
      change Module.finrank K (LinearMap.ker (Matrix.traceLinearMap (Fin r) K K)) = r ^ 2 - 1
      omega
    refine ⟨htr_scal, hbij, hker, hdim, fun A => ?_⟩
    let lam : K := (r : K)⁻¹ * Matrix.trace A
    let B : Matrix (Fin r) (Fin r) K := A - Matrix.scalar (Fin r) lam
    have hB : B ∈ tracelessMats K r := by
      change Matrix.trace (A - Matrix.scalar (Fin r) lam) = 0
      rw [Matrix.trace_sub, htr_scal]
      simp [lam, ← mul_assoc, mul_inv_cancel₀ hrK]
    exact ⟨lam, ⟨B, hB⟩, by simp [B]⟩
  · intro K _ r hr
    classical
    constructor
    · intro u
      change Matrix.det (Matrix.diagonal (fun _ : Fin r => (u : K))) = 1 ↔ (u : K) ^ r = 1
      rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · let P : Polynomial K := Polynomial.X ^ r - 1
      have hP_ne : P ≠ 0 := by
        intro h0
        have hc := congrArg (Polynomial.coeff · r) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl,
          Polynomial.coeff_one, if_neg (show r ≠ 0 by omega), sub_zero,
          Polynomial.coeff_zero] at hc
        exact one_ne_zero hc
      have hfin : (P.roots.toFinset : Set K).Finite := Finset.finite_toSet _
      have hinj : Function.Injective (fun x : muSubgroup K r => (x.1 : K)) :=
        fun a b h => Subtype.ext (Units.ext h)
      have hmem : ∀ x : muSubgroup K r, (x.1 : K) ∈ (P.roots.toFinset : Set K) := fun x => by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
        have hx : (x.1 : K) ^ r = 1 := x.2
        simp [P, hx]
      exact Finite.of_injective
        (fun x : muSubgroup K r => (⟨(x.1 : K), hmem x⟩ : (P.roots.toFinset : Set K)))
        (fun a b h => hinj (congrArg Subtype.val h))
  · intro K _ E1 H1 E2 H2 _ _ _ _ _ _ _ _ _ _ tr1 tr2
    constructor <;> (ext x; simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]; exact Subsingleton.elim _ _)
  · intro K _ E0 E3 H0 H3 _ _ _ _ _ _ _ _ _ _ _ _ tr3 hE0 hH0 hE3 hH3 hsurj
    have hrn := LinearMap.finrank_range_add_finrank_ker tr3
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hH3, hE3, hE0, hH0] at hrn
    have hk0 : Module.finrank K (LinearMap.ker tr3) = 0 := by omega
    exact ⟨Submodule.finrank_eq_zero.mp hk0, hk0⟩
  · intro h0 h1 h2 h3 hh0 hh3 h12
    exact ⟨by omega, by omega⟩
  · intro e1 e2 h1 h2 hle1 hle2 he hh
    exact ⟨by omega, fun hpos => by omega⟩
