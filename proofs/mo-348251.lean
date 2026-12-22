import OMAStatements.S_mo_348251
import Mathlib

namespace LabA

open Polynomial OMA.S_mo_348251

/-- The quintic of the statement. -/
noncomputable def Phi : ℚ[X] := X ^ 5 - C 4 * X + C 2

/-- The same quintic over the integers. -/
noncomputable def PhiZ : ℤ[X] := X ^ 5 - C 4 * X + C 2

theorem map_PhiZ : PhiZ.map (Int.castRingHom ℚ) = Phi := by
  have h4 : (C (4 : ℚ) : ℚ[X]) = 4 := map_ofNat C 4
  have h2 : (C (2 : ℚ) : ℚ[X]) = 2 := map_ofNat C 2
  simp [PhiZ, Phi, h4, h2]

theorem natDegree_PhiZ : PhiZ.natDegree = 5 := by
  unfold PhiZ
  compute_degree!

theorem natDegree_Phi : Phi.natDegree = 5 := by
  unfold Phi
  compute_degree!

theorem monic_PhiZ : PhiZ.Monic := by
  unfold PhiZ
  monicity!

theorem monic_Phi : Phi.Monic := by
  unfold Phi
  monicity!

/-- Eisenstein at 2, then the Gauss lemma. This part and the root count below follow the
argument of the Mathlib Archive (Wiedijk100Theorems, AbelRuffini), specialised to 4 and 2. -/
theorem irreducible_Phi : Irreducible Phi := by
  rw [← map_PhiZ, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_PhiZ.isPrimitive]
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
  · rw [Ideal.span_singleton_prime (by norm_num)]
    exact Int.prime_two
  · rw [monic_PhiZ.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [Ideal.mem_span_singleton]
    rw [degree_eq_natDegree monic_PhiZ.ne_zero, natDegree_PhiZ] at hn
    norm_cast at hn
    interval_cases n <;> norm_num [PhiZ, coeff_X_pow, coeff_C, coeff_X]
  · rw [degree_eq_natDegree monic_PhiZ.ne_zero, natDegree_PhiZ]
    norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [PhiZ, coeff_X_pow, coeff_C, coeff_X]
  · exact monic_PhiZ.isPrimitive

theorem real_roots_le : Fintype.card (Phi.rootSet ℝ) ≤ 3 := by
  have h1 := card_rootSet_le_derivative (F := ℚ) Phi
  have h2 := card_rootSet_le_derivative (F := ℚ) (derivative Phi)
  have key : ∀ y : ℝ, y ∈ (derivative (derivative Phi)).rootSet ℝ → y = 0 := by
    intro y hy
    have hy' := aeval_eq_zero_of_mem_rootSet hy
    have e : aeval y (derivative (derivative Phi)) = 20 * y ^ 3 := by
      simp [Phi]
      ring
    rw [e] at hy'
    have h3 : y ^ 3 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp h3
  have h3 : Fintype.card ((derivative (derivative Phi)).rootSet ℝ) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    rintro ⟨y, hy⟩ ⟨z, hz⟩
    exact Subtype.ext ((key y hy).trans (key z hz).symm)
  omega

theorem real_roots_aux : ∃ x y : ℝ, x ≠ y ∧ aeval x Phi = 0 ∧ aeval y Phi = 0 := by
  let f : ℝ → ℝ := fun x : ℝ => aeval x Phi
  have hf : ∀ x : ℝ, f x = x ^ 5 - 4 * x + 2 := by
    intro x
    simp [f, Phi]
  have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => Phi.continuousOn_aeval
  have hf0 : 0 ≤ f 0 := by rw [hf]; norm_num
  have hf1 : f 1 < 0 := by rw [hf]; norm_num
  have hf2 : 0 ≤ f 2 := by rw [hf]; norm_num
  obtain ⟨x, ⟨-, hx1⟩, hx2⟩ :=
    intermediate_value_Ico' zero_le_one (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
  obtain ⟨y, ⟨hy1, -⟩, hy2⟩ :=
    intermediate_value_Ioc one_le_two (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf2⟩)
  exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩

theorem real_roots_ge : 2 ≤ Fintype.card (Phi.rootSet ℝ) := by
  have q_ne_zero : Phi ≠ 0 := monic_Phi.ne_zero
  obtain ⟨x, y, hxy, hx, hy⟩ := real_roots_aux
  have key : ↑({x, y} : Finset ℝ) ⊆ Phi.rootSet ℝ := by
    simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
    Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

theorem complex_roots (h : Phi.Separable) : Fintype.card (Phi.rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans natDegree_Phi

/-- The Abel-Ruffini instance: no root of the quintic is solvable by radicals. -/
theorem not_mem_solvableByRad (x : ℂ) (hx : aeval x Phi = 0) : x ∉ solvableByRad ℚ ℂ := by
  have h_irred := irreducible_Phi
  have hsplit : Fact ((Phi.map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom Phi ℂ) := by
    apply Polynomial.Gal.galActionHom_bijective_of_prime_degree' h_irred
    · rw [natDegree_Phi]
      norm_num
    · rw [complex_roots h_irred.separable]
      have := real_roots_le
      omega
    · rw [complex_roots h_irred.separable]
      have := real_roots_ge
      omega
  apply mt (isSolvable_gal_of_irreducible · h_irred hx)
  intro h
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_) (Group.isSolvable_of_surjective hbij.2)
  rw_mod_cast [Cardinal.mk_fintype, complex_roots h_irred.separable]

/-- Dickson polynomials of the first kind: `D_n(u + v, u v) = u ^ n + v ^ n`. -/
theorem dickson_eval_add {R : Type*} [CommRing R] (u v : R) :
    ∀ n : ℕ, (dickson 1 (u * v) n).eval (u + v) = u ^ n + v ^ n
  | 0 => by
    simp only [pow_zero, dickson_zero]
    norm_num
  | 1 => by simp only [eval_X, dickson_one, pow_one]
  | n + 2 => by
    simp only [eval_sub, eval_mul, dickson_eval_add u v _, eval_X, dickson_add_two, eval_C]
    ring

theorem mem_of_pow_add_pow {u v : ℂ} {i : ℕ} (hi : i ≠ 0)
    (hs : u ^ i + v ^ i ∈ solvableByRad ℚ ℂ) (hp : u * v ∈ solvableByRad ℚ ℂ) :
    u ∈ solvableByRad ℚ ℂ := by
  have h2 : (2 : ℂ) ∈ solvableByRad ℚ ℂ := ofNat_mem _ 2
  have h4 : (4 : ℂ) ∈ solvableByRad ℚ ℂ := ofNat_mem _ 4
  have hd : (2 * u ^ i - (u ^ i + v ^ i)) ^ 2 ∈ solvableByRad ℚ ℂ := by
    have e : (2 * u ^ i - (u ^ i + v ^ i)) ^ 2 = (u ^ i + v ^ i) ^ 2 - 4 * (u * v) ^ i := by
      ring
    rw [e]
    exact sub_mem (pow_mem hs 2) (mul_mem h4 (pow_mem hp i))
  have h1 : 2 * u ^ i - (u ^ i + v ^ i) ∈ solvableByRad ℚ ℂ :=
    solvableByRad.rad_mem two_ne_zero hd
  have h3 : (2 * u ^ i - (u ^ i + v ^ i) + (u ^ i + v ^ i)) / 2 ∈ solvableByRad ℚ ℂ :=
    div_mem (add_mem h1 hs) h2
  have e : (2 * u ^ i - (u ^ i + v ^ i) + (u ^ i + v ^ i)) / 2 = u ^ i := by ring
  rw [e] at h3
  exact solvableByRad.rad_mem hi h3

/-- The field of numbers solvable by radicals is closed under roots of `D_i(x, a) = α`. -/
theorem dickson_core {a x α : ℂ} {i : ℕ} (hi : i ≠ 0) (ha : a ∈ solvableByRad ℚ ℂ)
    (hα : α ∈ solvableByRad ℚ ℂ) (hx : (dickson 1 a i).eval x = α) :
    x ∈ solvableByRad ℚ ℂ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 2 - 4 * a) (n := 2) (by norm_num)
  have huv : (x + s) / 2 * ((x - s) / 2) = a := by
    have e : (x + s) / 2 * ((x - s) / 2) = (x ^ 2 - s ^ 2) / 4 := by ring
    rw [e, hs]
    ring
  have hsum : (x + s) / 2 + (x - s) / 2 = x := by ring
  have key : ((x + s) / 2) ^ i + ((x - s) / 2) ^ i = α := by
    have h := dickson_eval_add ((x + s) / 2) ((x - s) / 2) i
    rw [huv, hsum, hx] at h
    exact h.symm
  have hu : (x + s) / 2 ∈ solvableByRad ℚ ℂ :=
    mem_of_pow_add_pow hi (by rw [key]; exact hα) (by rw [huv]; exact ha)
  have hv : (x - s) / 2 ∈ solvableByRad ℚ ℂ :=
    mem_of_pow_add_pow hi (by rw [add_comm, key]; exact hα) (by rw [mul_comm, huv]; exact ha)
  have h := add_mem hu hv
  rwa [hsum] at h

theorem dickson_closed (a : ℚ) :
    IsGenRadClosed (fun i : ℕ => dickson 1 a i) (solvableByRad ℚ ℂ).toSubfield := by
  intro i hi α hα x hx
  rw [IntermediateField.mem_toSubfield] at hα ⊢
  have hx' : aeval x (dickson 1 a i) = α := hx
  have hi0 : i ≠ 0 := by omega
  refine dickson_core (a := algebraMap ℚ ℂ a) (i := i) hi0 (algebraMap_mem _ a) hα ?_
  rw [← hx', aeval_def, eval₂_eq_eval_map, map_dickson]

theorem chebyshev_closed :
    IsGenRadClosed (fun i : ℕ => Chebyshev.T ℚ (i : ℤ)) (solvableByRad ℚ ℂ).toSubfield := by
  intro i hi α hα x hx
  rw [IntermediateField.mem_toSubfield] at hα ⊢
  have hx' : (Chebyshev.T ℂ (i : ℤ)).eval x = α :=
    (Chebyshev.aeval_T x (i : ℤ)).symm.trans hx
  have h2 : (2 : ℂ) ∈ solvableByRad ℚ ℂ := ofNat_mem _ 2
  have h1 : (1 : ℂ) ∈ solvableByRad ℚ ℂ := one_mem _
  have hC : (dickson 1 (1 : ℂ) i).eval (2 * x) = 2 * α := by
    rw [dickson_one_one_eq_chebyshev_C, ← hx']
    have h := congrArg (eval x) (Chebyshev.C_comp_two_mul_X ℂ (i : ℤ))
    simpa [eval_comp] using h
  have hi0 : i ≠ 0 := by omega
  have h2x : 2 * x ∈ solvableByRad ℚ ℂ := dickson_core (i := i) hi0 h1 (mul_mem h2 hα) hC
  have h := div_mem h2x h2
  have e : 2 * x / 2 = x := by ring
  rwa [e] at h

theorem clause1 (i : ℕ) : (Chebyshev.T ℚ (i : ℤ)).natDegree = i := by
  rw [Chebyshev.natDegree_T]
  simp

theorem result :
    (∀ i : ℕ, (Chebyshev.T ℚ (i : ℤ)).natDegree = i) ∧
    (∀ x : ℂ, aeval x (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = 0 →
      ¬ GenRadExpressible (fun i : ℕ => Chebyshev.T ℚ (i : ℤ)) x) ∧
    (∀ a : ℚ, ∀ x : ℂ, aeval x (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = 0 →
      ¬ GenRadExpressible (fun i : ℕ => dickson 1 a i) x) := by
  refine ⟨clause1, ?_, ?_⟩
  · intro x hx h
    exact not_mem_solvableByRad x hx
      ((IntermediateField.mem_toSubfield _ _).mp (h _ chebyshev_closed))
  · intro a x hx h
    exact not_mem_solvableByRad x hx
      ((IntermediateField.mem_toSubfield _ _).mp (h _ (dickson_closed a)))

end LabA

theorem OMA.solution : type_of% @OMA.S_mo_348251.main := LabA.result
