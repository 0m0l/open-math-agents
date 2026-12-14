import OMAStatements.S_mo_496157
import Mathlib

namespace OMA.S_mo_496157

open Polynomial
open scoped NumberField

private noncomputable def fPoly : ℚ[X] := X ^ 3 + X ^ 2 - 2 * X - 1

private noncomputable def fInt : ℤ[X] := X ^ 3 + X ^ 2 - 2 * X - 1

private lemma fPoly_natDegree : fPoly.natDegree = 3 := by
  unfold fPoly
  compute_degree!

private lemma fPoly_monic : fPoly.Monic := by
  unfold fPoly
  monicity!

private lemma fInt_monic : fInt.Monic := by
  unfold fInt
  monicity!

private lemma fPoly_irreducible : Irreducible fPoly := by
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [fPoly_natDegree]; omega) (by rw [fPoly_natDegree])]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [Polynomial.mem_roots fPoly_monic.ne_zero, Polynomial.IsRoot.def] at hr
  have heval : r ^ 3 + r ^ 2 - 2 * r - 1 = 0 := by
    simpa [fPoly] using hr
  have hmul : (r.num : ℚ) ^ 3 + (r.num : ℚ) ^ 2 * (r.den : ℚ) -
      2 * (r.num : ℚ) * (r.den : ℚ) ^ 2 - (r.den : ℚ) ^ 3 = 0 := by
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hr_eq] at heval
    field_simp [hden] at heval
    linarith
  have hint : r.num ^ 3 + r.num ^ 2 * (r.den : ℤ) -
      2 * r.num * (r.den : ℤ) ^ 2 - (r.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hmul
  have hnum_dvd : r.num ∣ (r.den : ℤ) ^ 3 :=
    ⟨r.num ^ 2 + r.num * (r.den : ℤ) - 2 * (r.den : ℤ) ^ 2, by linarith⟩
  have hden_dvd : (r.den : ℤ) ∣ r.num ^ 3 :=
    ⟨-(r.num ^ 2) + 2 * r.num * (r.den : ℤ) + (r.den : ℤ) ^ 2, by linarith⟩
  have ha_dvd : r.num.natAbs ∣ r.den ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr hnum_dvd
    simpa [Int.natAbs_pow] using this
  have hb_dvd : r.den ∣ r.num.natAbs ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr hden_dvd
    simpa [Int.natAbs_pow] using this
  have ha1 : r.num.natAbs = 1 :=
    Nat.eq_one_of_dvd_one ((r.reduced.pow_right 3).dvd_of_dvd_mul_left (by simpa using ha_dvd))
  have hb1 : r.den = 1 :=
    Nat.eq_one_of_dvd_one ((r.reduced.symm.pow_right 3).dvd_of_dvd_mul_left (by simpa using hb_dvd))
  have hnum_pm : r.num = 1 ∨ r.num = -1 := Int.natAbs_eq_iff.mp ha1
  rcases hnum_pm with hnum1 | hnum1 <;>
  · rw [hnum1, hb1] at hint
    norm_num at hint

private def normPoly (a₀ a₁ a₂ : ℤ) : ℤ :=
  a₀ * ((a₀ + 2 * a₂) * (a₀ - a₁ + 3 * a₂) - (2 * a₁ - a₂) * (a₁ - a₂))
    - a₂ * (a₁ * (a₀ - a₁ + 3 * a₂) - (2 * a₁ - a₂) * a₂)
    + (a₁ - a₂) * (a₁ * (a₁ - a₂) - (a₀ + 2 * a₂) * a₂)

private lemma normPoly_dvd_343_fin7 :
    ∀ r₀ r₁ r₂ : Fin 7, (343 : ℤ) ∣ normPoly r₀.val r₁.val r₂.val →
      r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0 := by
  decide

private lemma normPoly_dvd_3_fin3 :
    ∀ r₀ r₁ r₂ : Fin 3, (3 : ℤ) ∣ normPoly r₀.val r₁.val r₂.val →
      r₀ = 0 ∧ r₁ = 0 ∧ r₂ = 0 := by
  decide

private lemma normPoly_mod_eq (a₀ a₁ a₂ b₀ b₁ b₂ m : ℤ)
    (h0 : a₀ ≡ b₀ [ZMOD m]) (h1 : a₁ ≡ b₁ [ZMOD m]) (h2 : a₂ ≡ b₂ [ZMOD m]) :
    normPoly a₀ a₁ a₂ ≡ normPoly b₀ b₁ b₂ [ZMOD m] := by
  unfold normPoly
  gcongr

private lemma counterexample_type0 :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (_ : Module.finrank ℚ K = 3) (basis : Module.Basis (Fin 3) ℤ (𝓞 K)),
      basis 0 = 1 ∧ ∀ (a b : ℤ) (T : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ)),
        ¬ ∀ x, normForm basis x = (cubic a b (T x) : ℚ) := by
  have hIrr : Fact (Irreducible fPoly) := ⟨fPoly_irreducible⟩
  let K := AdjoinRoot fPoly
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis fPoly_monic.ne_zero
  let α : K := AdjoinRoot.root fPoly
  have hpb_dim : pb.dim = 3 := by
    rw [AdjoinRoot.powerBasis_dim, fPoly_natDegree]
  have hfin : FiniteDimensional ℚ K := pb.finite
  have hfinrank : Module.finrank ℚ K = 3 := by
    rw [pb.finrank, hpb_dim]
  have hCZ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hNF : NumberField K := NumberField.mk
  have hα_root0 : aeval α fPoly = 0 := by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root fPoly
  have hα3 : α ^ 3 = 1 + 2 * α - α ^ 2 := by
    have h0 := hα_root0
    simp only [fPoly, map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X] at h0
    linear_combination h0
  have hα4 : α ^ 4 = -1 - α + 3 * α ^ 2 := by
    calc α ^ 4 = α * α ^ 3 := by ring
      _ = α * (1 + 2 * α - α ^ 2) := by rw [hα3]
      _ = α + 2 * α ^ 2 - α ^ 3 := by ring
      _ = α + 2 * α ^ 2 - (1 + 2 * α - α ^ 2) := by rw [hα3]
      _ = -1 - α + 3 * α ^ 2 := by ring
  have hα5 : α ^ 5 = 3 + 5 * α - 4 * α ^ 2 := by
    calc α ^ 5 = α * α ^ 4 := by ring
      _ = α * (-1 - α + 3 * α ^ 2) := by rw [hα4]
      _ = -α - α ^ 2 + 3 * α ^ 3 := by ring
      _ = -α - α ^ 2 + 3 * (1 + 2 * α - α ^ 2) := by rw [hα3]
      _ = 3 + 5 * α - 4 * α ^ 2 := by ring
  have hSplit : IsSplittingField ℚ K fPoly := by
    refine ⟨?_, ?_⟩
    · have hfac : fPoly.map (algebraMap ℚ K) =
          (X - C α) * (X - C (α ^ 2 - 2)) * (X - C (-α ^ 2 - α + 1)) := by
        have h1 : α + (α ^ 2 - 2) + (-α ^ 2 - α + 1) = -1 := by ring
        have h2 : α * (α ^ 2 - 2) + α * (-α ^ 2 - α + 1) + (α ^ 2 - 2) * (-α ^ 2 - α + 1) = -2 := by
          linear_combination -hα4 - hα3
        have h3 : α * (α ^ 2 - 2) * (-α ^ 2 - α + 1) = 1 := by
          linear_combination -hα5 - hα4 + 3 * hα3
        have hexp : (X - C α) * (X - C (α ^ 2 - 2)) * (X - C (-α ^ 2 - α + 1)) =
            X ^ 3 - C (α + (α ^ 2 - 2) + (-α ^ 2 - α + 1)) * X ^ 2 +
            C (α * (α ^ 2 - 2) + α * (-α ^ 2 - α + 1) + (α ^ 2 - 2) * (-α ^ 2 - α + 1)) * X -
            C (α * (α ^ 2 - 2) * (-α ^ 2 - α + 1)) := by
          simp only [map_add, map_sub, map_mul]
          ring
        rw [hexp, h1, h2, h3]
        simp only [fPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
          map_neg, map_one, map_ofNat]
        ring
      rw [Polynomial.splits_iff_exists_multiset]
      refine ⟨{α, α ^ 2 - 2, -α ^ 2 - α + 1}, ?_⟩
      have hlc : (fPoly.map (algebraMap ℚ K)).leadingCoeff = 1 := by
        rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℚ K).injective,
          show fPoly.leadingCoeff = 1 from fPoly_monic, map_one]
      rw [hlc, hfac]
      simp [mul_assoc]
    · rw [eq_top_iff]
      intro z _
      have hα_root : α ∈ fPoly.rootSet K := by
        rw [Polynomial.mem_rootSet_of_ne fPoly_monic.ne_zero]
        exact hα_root0
      have htop : Algebra.adjoin ℚ ({α} : Set K) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hy := pb.basis.sum_repr y
        rw [← hy]
        refine Subalgebra.sum_mem _ fun i _ => ?_
        have hbi : pb.basis i = α ^ (i : ℕ) := by
          rw [pb.basis_eq_pow]; simp [pb, α, AdjoinRoot.powerBasis_gen]
        rw [hbi, Algebra.smul_def]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton α)) _)
      have hsub : Algebra.adjoin ℚ ({α} : Set K) ≤ Algebra.adjoin ℚ (fPoly.rootSet K) :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_root)
      exact hsub (htop ▸ Algebra.mem_top)
  have hNorm : Normal ℚ K := Normal.of_isSplittingField fPoly
  have hGal : IsGalois ℚ K := {}
  let b : Module.Basis (Fin 3) ℚ K := pb.basis.reindex (finCongr hpb_dim)
  have hb0 : b 0 = 1 := by
    have : b 0 = pb.basis ⟨0, by omega⟩ := by simp [b]
    rw [this, pb.basis_eq_pow]; simp
  have hb1 : b 1 = α := by
    have : b 1 = pb.basis ⟨1, by omega⟩ := by simp [b]
    rw [this, pb.basis_eq_pow]; simp [pb, α, AdjoinRoot.powerBasis_gen]
  have hb2 : b 2 = α ^ 2 := by
    have : b 2 = pb.basis ⟨2, by omega⟩ := by simp [b]
    rw [this, pb.basis_eq_pow]; simp [pb, α, AdjoinRoot.powerBasis_gen]
  have hlm : ∀ q₀ q₁ q₂ : ℚ,
      Algebra.leftMulMatrix b (algebraMap ℚ K q₀ + algebraMap ℚ K q₁ * α + algebraMap ℚ K q₂ * α ^ 2) =
      !![q₀, q₂, q₁ - q₂; q₁, q₀ + 2 * q₂, 2 * q₁ - q₂; q₂, q₁ - q₂, q₀ - q₁ + 3 * q₂] := by
    intro q₀ q₁ q₂
    have hmul0 : (algebraMap ℚ K q₀ + algebraMap ℚ K q₁ * α + algebraMap ℚ K q₂ * α ^ 2) * b 0 =
        q₀ • b 0 + q₁ • b 1 + q₂ • b 2 := by
      rw [hb0, hb1, hb2]; simp [Algebra.smul_def]
    have hmul1 : (algebraMap ℚ K q₀ + algebraMap ℚ K q₁ * α + algebraMap ℚ K q₂ * α ^ 2) * b 1 =
        q₂ • b 0 + (q₀ + 2 * q₂) • b 1 + (q₁ - q₂) • b 2 := by
      rw [hb0, hb1, hb2]
      simp only [Algebra.smul_def, eq_ratCast, Rat.cast_add, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_ofNat, mul_one]
      linear_combination (q₂ : K) * hα3
    have hmul2 : (algebraMap ℚ K q₀ + algebraMap ℚ K q₁ * α + algebraMap ℚ K q₂ * α ^ 2) * b 2 =
        (q₁ - q₂) • b 0 + (2 * q₁ - q₂) • b 1 + (q₀ - q₁ + 3 * q₂) • b 2 := by
      rw [hb0, hb1, hb2]
      simp only [Algebra.smul_def, eq_ratCast, Rat.cast_add, Rat.cast_sub,
        Rat.cast_mul, Rat.cast_ofNat, mul_one]
      linear_combination (q₁ : K) * hα3 + (q₂ : K) * hα4
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · change b.repr (_ * b 0) i = !![q₀, q₂, q₁ - q₂; q₁, q₀ + 2 * q₂, 2 * q₁ - q₂; q₂, q₁ - q₂, q₀ - q₁ + 3 * q₂] i 0
      rw [hmul0]; fin_cases i <;> simp
    · change b.repr (_ * b 1) i = !![q₀, q₂, q₁ - q₂; q₁, q₀ + 2 * q₂, 2 * q₁ - q₂; q₂, q₁ - q₂, q₀ - q₁ + 3 * q₂] i 1
      rw [hmul1]; fin_cases i <;> simp
    · change b.repr (_ * b 2) i = !![q₀, q₂, q₁ - q₂; q₁, q₀ + 2 * q₂, 2 * q₁ - q₂; q₂, q₁ - q₂, q₀ - q₁ + 3 * q₂] i 2
      rw [hmul2]; fin_cases i <;> simp
  have htrace_eq : ∀ q₀ q₁ q₂ : ℚ,
      Algebra.trace ℚ K (algebraMap ℚ K q₀ + algebraMap ℚ K q₁ * α + algebraMap ℚ K q₂ * α ^ 2) =
        3 * q₀ - q₁ + 5 * q₂ := by
    intro q₀ q₁ q₂
    rw [Algebra.trace_eq_matrix_trace b, hlm q₀ q₁ q₂]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    ring
  have hnorm_eq : ∀ q₀ q₁ q₂ : ℚ,
      Algebra.norm ℚ (algebraMap ℚ K q₀ + algebraMap ℚ K q₁ * α + algebraMap ℚ K q₂ * α ^ 2) =
        q₀ * ((q₀ + 2 * q₂) * (q₀ - q₁ + 3 * q₂) - (2 * q₁ - q₂) * (q₁ - q₂))
          - q₂ * (q₁ * (q₀ - q₁ + 3 * q₂) - (2 * q₁ - q₂) * q₂)
          + (q₁ - q₂) * (q₁ * (q₁ - q₂) - (q₀ + 2 * q₂) * q₂) := by
    intro q₀ q₁ q₂
    rw [Algebra.norm_eq_matrix_det b, hlm q₀ q₁ q₂]
    simp [Matrix.det_fin_three]
    ring
  have hα_int : IsIntegral ℤ α := by
    refine ⟨fInt, fInt_monic, ?_⟩
    have hmap : fInt.map (algebraMap ℤ ℚ) = fPoly := by
      simp [fInt, fPoly]
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ, hmap]
    exact hα_root0
  let αO : 𝓞 K := ⟨α, hα_int⟩
  have hOK_span : ∀ z : 𝓞 K, ∃ a₀ a₁ a₂ : ℤ,
      (z : K) = algebraMap ℚ K a₀ + algebraMap ℚ K a₁ * α + algebraMap ℚ K a₂ * α ^ 2 := by
    intro z
    let q₀ : ℚ := b.repr (z : K) 0
    let q₁ : ℚ := b.repr (z : K) 1
    let q₂ : ℚ := b.repr (z : K) 2
    have hz_eq : (z : K) = algebraMap ℚ K q₀ + algebraMap ℚ K q₁ * α + algebraMap ℚ K q₂ * α ^ 2 := by
      have hs := (b.sum_repr (z : K)).symm
      rw [Fin.sum_univ_three, hb0, hb1, hb2] at hs
      simpa [q₀, q₁, q₂, Algebra.smul_def] using hs
    have htr_int : ∀ y : 𝓞 K, ∃ t : ℤ, Algebra.trace ℚ K (y : K) = t := by
      intro y
      have hint : IsIntegral ℤ (Algebra.trace ℚ K (y : K)) :=
        Algebra.isIntegral_trace y.2
      obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      exact ⟨t, ht.symm⟩
    obtain ⟨t₀, ht₀⟩ := htr_int z
    obtain ⟨t₁, ht₁⟩ := htr_int (z * αO)
    obtain ⟨t₂, ht₂⟩ := htr_int (z * αO ^ 2)
    have he0 : 3 * q₀ - q₁ + 5 * q₂ = (t₀ : ℚ) := by
      rw [← ht₀, hz_eq, htrace_eq]
    have he1 : -q₀ + 5 * q₁ - 4 * q₂ = (t₁ : ℚ) := by
      have hz1 : ((z * αO : 𝓞 K) : K) =
          algebraMap ℚ K q₂ + algebraMap ℚ K (q₀ + 2 * q₂) * α + algebraMap ℚ K (q₁ - q₂) * α ^ 2 := by
        change (z : K) * α = _
        rw [hz_eq]
        simp only [map_add, map_sub, map_mul, map_ofNat]
        linear_combination (algebraMap ℚ K q₂) * hα3
      have := htrace_eq q₂ (q₀ + 2 * q₂) (q₁ - q₂)
      rw [← hz1, ht₁] at this
      linarith
    have he2 : 5 * q₀ - 4 * q₁ + 13 * q₂ = (t₂ : ℚ) := by
      have hz2 : ((z * αO ^ 2 : 𝓞 K) : K) =
          algebraMap ℚ K (q₁ - q₂) + algebraMap ℚ K (2 * q₁ - q₂) * α +
            algebraMap ℚ K (q₀ - q₁ + 3 * q₂) * α ^ 2 := by
        change (z : K) * α ^ 2 = _
        rw [hz_eq]
        simp only [map_add, map_sub, map_mul, map_ofNat]
        linear_combination (algebraMap ℚ K q₁) * hα3 + (algebraMap ℚ K q₂) * hα4
      have := htrace_eq (q₁ - q₂) (2 * q₁ - q₂) (q₀ - q₁ + 3 * q₂)
      rw [← hz2, ht₂] at this
      linarith
    let c₀ : ℤ := 7 * t₀ - t₁ - 3 * t₂
    let c₁ : ℤ := -t₀ + 2 * t₁ + t₂
    let c₂ : ℤ := -3 * t₀ + t₁ + 2 * t₂
    have h7q₀ : 7 * q₀ = (c₀ : ℚ) := by push_cast [c₀]; linarith
    have h7q₁ : 7 * q₁ = (c₁ : ℚ) := by push_cast [c₁]; linarith
    have h7q₂ : 7 * q₂ = (c₂ : ℚ) := by push_cast [c₂]; linarith
    let k₀ : ℤ := c₀ / 7
    let k₁ : ℤ := c₁ / 7
    let k₂ : ℤ := c₂ / 7
    let r₀ : ℤ := c₀ % 7
    let r₁ : ℤ := c₁ % 7
    let r₂ : ℤ := c₂ % 7
    have hr₀_eq : c₀ = 7 * k₀ + r₀ := (Int.mul_ediv_add_emod c₀ 7).symm
    have hr₁_eq : c₁ = 7 * k₁ + r₁ := (Int.mul_ediv_add_emod c₁ 7).symm
    have hr₂_eq : c₂ = 7 * k₂ + r₂ := (Int.mul_ediv_add_emod c₂ 7).symm
    let z' : 𝓞 K := z - ((k₀ : 𝓞 K) + (k₁ : 𝓞 K) * αO + (k₂ : 𝓞 K) * αO ^ 2)
    have hz'_eq : (z' : K) =
        algebraMap ℚ K ((r₀ : ℚ) / 7) + algebraMap ℚ K ((r₁ : ℚ) / 7) * α +
          algebraMap ℚ K ((r₂ : ℚ) / 7) * α ^ 2 := by
      have hsub : (z' : K) = (z : K) - (algebraMap ℚ K k₀ + algebraMap ℚ K k₁ * α + algebraMap ℚ K k₂ * α ^ 2) := by
        change (z : K) - ((k₀ : K) + (k₁ : K) * α + (k₂ : K) * α ^ 2) = _
        simp
      rw [hsub, hz_eq]
      have hq0' : q₀ - (k₀ : ℚ) = (r₀ : ℚ) / 7 := by
        have : (c₀ : ℚ) = 7 * (k₀ : ℚ) + (r₀ : ℚ) := by exact_mod_cast hr₀_eq
        linarith
      have hq1' : q₁ - (k₁ : ℚ) = (r₁ : ℚ) / 7 := by
        have : (c₁ : ℚ) = 7 * (k₁ : ℚ) + (r₁ : ℚ) := by exact_mod_cast hr₁_eq
        linarith
      have hq2' : q₂ - (k₂ : ℚ) = (r₂ : ℚ) / 7 := by
        have : (c₂ : ℚ) = 7 * (k₂ : ℚ) + (r₂ : ℚ) := by exact_mod_cast hr₂_eq
        linarith
      rw [← hq0', ← hq1', ← hq2']
      simp only [map_sub]
      ring
    have hnorm_int : ∃ N : ℤ, Algebra.norm ℚ (z' : K) = N := by
      have hint : IsIntegral ℤ (Algebra.norm ℚ (z' : K)) :=
        Algebra.isIntegral_norm ℚ z'.2
      obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
      exact ⟨N, hN.symm⟩
    obtain ⟨N, hN⟩ := hnorm_int
    have hnorm_z' : Algebra.norm ℚ (z' : K) = (normPoly r₀ r₁ r₂ : ℚ) / 343 := by
      rw [hz'_eq, hnorm_eq]
      unfold normPoly
      push_cast
      ring
    have hdvd343 : (343 : ℤ) ∣ normPoly r₀ r₁ r₂ := by
      refine ⟨N, ?_⟩
      have hq : (normPoly r₀ r₁ r₂ : ℚ) = 343 * (N : ℚ) := by linarith
      exact_mod_cast hq
    have h7ne : (7 : ℤ) ≠ 0 := by norm_num
    have h7pos : (0 : ℤ) < 7 := by norm_num
    have hr₀_ge : 0 ≤ r₀ := Int.emod_nonneg c₀ h7ne
    have hr₀_lt : r₀ < 7 := Int.emod_lt_of_pos c₀ h7pos
    have hr₁_ge : 0 ≤ r₁ := Int.emod_nonneg c₁ h7ne
    have hr₁_lt : r₁ < 7 := Int.emod_lt_of_pos c₁ h7pos
    have hr₂_ge : 0 ≤ r₂ := Int.emod_nonneg c₂ h7ne
    have hr₂_lt : r₂ < 7 := Int.emod_lt_of_pos c₂ h7pos
    let f₀ : Fin 7 := ⟨r₀.toNat, by omega⟩
    let f₁ : Fin 7 := ⟨r₁.toNat, by omega⟩
    let f₂ : Fin 7 := ⟨r₂.toNat, by omega⟩
    have hf₀ : (f₀.val : ℤ) = r₀ := Int.toNat_of_nonneg hr₀_ge
    have hf₁ : (f₁.val : ℤ) = r₁ := Int.toNat_of_nonneg hr₁_ge
    have hf₂ : (f₂.val : ℤ) = r₂ := Int.toNat_of_nonneg hr₂_ge
    rw [← hf₀, ← hf₁, ← hf₂] at hdvd343
    obtain ⟨h0z, h1z, h2z⟩ := normPoly_dvd_343_fin7 f₀ f₁ f₂ hdvd343
    have hr0 : r₀ = 0 := by rw [← hf₀, h0z]; rfl
    have hr1 : r₁ = 0 := by rw [← hf₁, h1z]; rfl
    have hr2 : r₂ = 0 := by rw [← hf₂, h2z]; rfl
    refine ⟨k₀, k₁, k₂, ?_⟩
    rw [hz_eq]
    have hqk0 : q₀ = (k₀ : ℚ) := by
      have : (c₀ : ℚ) = 7 * (k₀ : ℚ) := by rw [hr0, add_zero] at hr₀_eq; exact_mod_cast hr₀_eq
      linarith
    have hqk1 : q₁ = (k₁ : ℚ) := by
      have : (c₁ : ℚ) = 7 * (k₁ : ℚ) := by rw [hr1, add_zero] at hr₁_eq; exact_mod_cast hr₁_eq
      linarith
    have hqk2 : q₂ = (k₂ : ℚ) := by
      have : (c₂ : ℚ) = 7 * (k₂ : ℚ) := by rw [hr2, add_zero] at hr₂_eq; exact_mod_cast hr₂_eq
      linarith
    rw [hqk0, hqk1, hqk2]
  let bO_vec : Fin 3 → 𝓞 K := ![1, αO, αO ^ 2]
  have hcoe_comb : ∀ g₀ g₁ g₂ : ℤ,
      ((g₀ • bO_vec 0 + g₁ • bO_vec 1 + g₂ • bO_vec 2 : 𝓞 K) : K) =
        algebraMap ℚ K g₀ + algebraMap ℚ K g₁ * α + algebraMap ℚ K g₂ * α ^ 2 := by
    intro g₀ g₁ g₂
    rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    simp only [bO_vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_mul, map_pow, map_one, map_intCast,
      mul_one, αO]
    rfl
  have hli_O : LinearIndependent ℤ bO_vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgK : (g 0 : ℚ) • b 0 + (g 1 : ℚ) • b 1 + (g 2 : ℚ) • b 2 = 0 := by
      have hval := congrArg (fun x : 𝓞 K => (x : K)) hg
      rw [Fin.sum_univ_three, hcoe_comb] at hval
      rw [hb0, hb1, hb2]
      simpa [Algebra.smul_def] using hval
    have hlinQ := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (g i : ℚ))
      (by rw [Fin.sum_univ_three]; exact hgK)
    intro i
    exact_mod_cast hlinQ i
  have hsp_O : ⊤ ≤ Submodule.span ℤ (Set.range bO_vec) := by
    intro z _
    obtain ⟨a₀, a₁, a₂, hz⟩ := hOK_span z
    have hzeq : z = a₀ • bO_vec 0 + a₁ • bO_vec 1 + a₂ • bO_vec 2 := by
      apply Subtype.ext
      change (z : K) = ((a₀ • bO_vec 0 + a₁ • bO_vec 1 + a₂ • bO_vec 2 : 𝓞 K) : K)
      rw [hz, hcoe_comb]
    rw [hzeq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  let basis : Module.Basis (Fin 3) ℤ (𝓞 K) := Module.Basis.mk hli_O hsp_O
  have hbasis0 : basis 0 = 1 := by
    simp [basis, bO_vec]
  refine ⟨K, inferInstance, hNF, hGal, hfinrank, basis, hbasis0, ?_⟩
  intro a b_param T hform
  let v : Fin 3 → ℤ := ![-(a + b_param), 1, 0]
  let x : Fin 3 → ℤ := T.symm v
  have hfx := hform x
  rw [LinearEquiv.apply_symm_apply] at hfx
  have hnf : normForm basis x = (normPoly (x 0) (x 1) (x 2) : ℚ) := by
    unfold normForm
    have hsymm : ((basis.equivFun.symm x : 𝓞 K) : K) =
        algebraMap ℚ K (x 0 : ℚ) + algebraMap ℚ K (x 1 : ℚ) * α +
          algebraMap ℚ K (x 2 : ℚ) * α ^ 2 := by
      have hsum : basis.equivFun.symm x = ∑ i : Fin 3, x i • basis i :=
        basis.equivFun_symm_apply x
      have hbeq : ∀ i : Fin 3, basis i = bO_vec i := fun i => by simp [basis]
      rw [hsum, Fin.sum_univ_three, hbeq 0, hbeq 1, hbeq 2, hcoe_comb]
    rw [hsymm, hnorm_eq]
    unfold normPoly
    push_cast
    ring
  have heq_int : normPoly (x 0) (x 1) (x 2) = cubic a b_param v := by
    have : (normPoly (x 0) (x 1) (x 2) : ℚ) = (cubic a b_param v : ℚ) := hnf.symm.trans hfx
    exact_mod_cast this
  have hdvd3_cubic : (3 : ℤ) ∣ cubic a b_param v := by
    refine ⟨a ^ 3 + 2 * a * b_param ^ 2 - (a ^ 2 - a * b_param + b_param ^ 2) * (a + b_param), ?_⟩
    unfold cubic
    simp [v]
    ring
  have hdvd3_norm : (3 : ℤ) ∣ normPoly (x 0) (x 1) (x 2) := by
    rwa [heq_int]
  have h3ne : (3 : ℤ) ≠ 0 := by norm_num
  have h3pos : (0 : ℤ) < 3 := by norm_num
  let r₀ : Fin 3 := ⟨(x 0 % 3).toNat, by have := Int.emod_nonneg (x 0) h3ne; have := Int.emod_lt_of_pos (x 0) h3pos; omega⟩
  let r₁ : Fin 3 := ⟨(x 1 % 3).toNat, by have := Int.emod_nonneg (x 1) h3ne; have := Int.emod_lt_of_pos (x 1) h3pos; omega⟩
  let r₂ : Fin 3 := ⟨(x 2 % 3).toNat, by have := Int.emod_nonneg (x 2) h3ne; have := Int.emod_lt_of_pos (x 2) h3pos; omega⟩
  have hmod : normPoly (x 0) (x 1) (x 2) ≡ normPoly r₀.val r₁.val r₂.val [ZMOD 3] := by
    apply normPoly_mod_eq
    · have : (r₀.val : ℤ) = x 0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ h3ne)
      rw [this]; exact (Int.mod_modEq (x 0) 3).symm
    · have : (r₁.val : ℤ) = x 1 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ h3ne)
      rw [this]; exact (Int.mod_modEq (x 1) 3).symm
    · have : (r₂.val : ℤ) = x 2 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ h3ne)
      rw [this]; exact (Int.mod_modEq (x 2) 3).symm
  have hdvd3_r : (3 : ℤ) ∣ normPoly r₀.val r₁.val r₂.val := by
    rw [Int.dvd_iff_emod_eq_zero] at hdvd3_norm ⊢
    rw [← hmod]
    exact hdvd3_norm
  obtain ⟨hr0, hr1, hr2⟩ := normPoly_dvd_3_fin3 r₀ r₁ r₂ hdvd3_r
  have hx_dvd : ∀ i : Fin 3, (3 : ℤ) ∣ x i := by
    intro i
    fin_cases i
    · change (3 : ℤ) ∣ x 0
      rw [Int.dvd_iff_emod_eq_zero]
      have : (r₀.val : ℤ) = x 0 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ h3ne)
      rw [← this, hr0]; rfl
    · change (3 : ℤ) ∣ x 1
      rw [Int.dvd_iff_emod_eq_zero]
      have : (r₁.val : ℤ) = x 1 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ h3ne)
      rw [← this, hr1]; rfl
    · change (3 : ℤ) ∣ x 2
      rw [Int.dvd_iff_emod_eq_zero]
      have : (r₂.val : ℤ) = x 2 % 3 := Int.toNat_of_nonneg (Int.emod_nonneg _ h3ne)
      rw [← this, hr2]; rfl
  let y : Fin 3 → ℤ := fun i => x i / 3
  have hx_eq : x = (3 : ℤ) • y := by
    funext i
    simp only [y, Pi.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (hx_dvd i)).symm
  have hv_eq : v = (3 : ℤ) • T y := by
    calc v = T x := (LinearEquiv.apply_symm_apply T v).symm
      _ = T ((3 : ℤ) • y) := by rw [hx_eq]
      _ = (3 : ℤ) • T y := map_smul T (3 : ℤ) y
  have h1 : (1 : ℤ) = 3 * T y 1 := by
    have := congrFun hv_eq 1
    simpa [v] using this
  omega

private theorem w_disproof :
    ¬ (type_of% @OMA.S_mo_496157.main) := by
  intro hmain
  obtain ⟨K₀, hF₀, hNF₀, hGal₀, hfin₀, basis₀, hb₀, hno⟩ := counterexample_type0
  letI : Field K₀ := hF₀
  letI : NumberField K₀ := hNF₀
  letI : IsGalois ℚ K₀ := hGal₀
  let K := ULift K₀
  let e : K ≃ₐ[ℚ] K₀ :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hfin_K : FiniteDimensional ℚ K := e.symm.toLinearEquiv.finiteDimensional
  have hfinrank : Module.finrank ℚ K = 3 := e.toLinearEquiv.finrank_eq.trans hfin₀
  have hCZ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hNF : NumberField K := NumberField.mk
  have hGal : IsGalois ℚ K := IsGalois.of_algEquiv e.symm
  let eO : 𝓞 K₀ ≃ₗ[ℤ] 𝓞 K :=
    { toFun := fun z => ⟨e.symm (z : K₀), z.2.map (e.symm.toAlgHom.restrictScalars ℤ)⟩
      invFun := fun z => ⟨e (z : K), z.2.map (e.toAlgHom.restrictScalars ℤ)⟩
      left_inv := fun z => Subtype.ext (e.apply_symm_apply (z : K₀))
      right_inv := fun z => Subtype.ext (e.symm_apply_apply (z : K))
      map_add' := fun _ _ => Subtype.ext (map_add e.symm _ _)
      map_smul' := fun c z => Subtype.ext (map_zsmul e.symm c (z : K₀)) }
  let basis : Module.Basis (Fin 3) ℤ (𝓞 K) := basis₀.map eO
  have hbasis0 : basis 0 = 1 := by
    change eO (basis₀ 0) = 1
    rw [hb₀]
    exact Subtype.ext (map_one e.symm)
  obtain ⟨a, b_param, T, hform⟩ := hmain K hfinrank basis hbasis0
  refine hno a b_param T fun x => ?_
  rw [← hform x]
  unfold normForm
  have heq : e ((basis.equivFun.symm x : 𝓞 K) : K) = (basis₀.equivFun.symm x : 𝓞 K₀) := by
    have h1 : basis.equivFun.symm x = eO (basis₀.equivFun.symm x) := by
      rw [basis.equivFun_symm_apply, basis₀.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      rfl
    rw [h1]
    exact e.apply_symm_apply _
  rw [← heq]
  exact Algebra.norm_eq_of_algEquiv e _

end OMA.S_mo_496157

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496157.main) := OMA.S_mo_496157.w_disproof
