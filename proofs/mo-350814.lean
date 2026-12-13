import OMAStatements.S_mo_350814
import Mathlib

-- Problem: mo-350814
-- Upstream: https://mathoverflow.net/questions/350814
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_350814

open MvPolynomial OMA.S_mo_350814

theorem degree_add {n d : ℕ} (A : Fin n → Fin d → ℤ) (u v : Fin n →₀ ℕ) :
    degA A (u + v) = degA A u + degA A v := by
  funext j
  simp only [degA, Pi.add_apply]
  rw [Finsupp.sum_add_index']
  · simp
  · intro i a b
    push_cast
    ring

theorem map_mono {K : Type} [Field K] {n d : ℕ} (A : Fin n → Fin d → ℤ)
    (u : Fin n →₀ ℕ) (c : K) :
    toricMap K A (monomial u c) = AddMonoidAlgebra.single (degA A u) c := by
  classical
  have H : toricMap K A (monomial u (1 : K)) = AddMonoidAlgebra.single (degA A u) 1 := by
    induction u using Finsupp.induction_linear with
    | zero =>
        have h : degA A 0 = 0 := by ext j; simp [degA]
        rw [h, ← AddMonoidAlgebra.one_def]
        change toricMap K A 1 = 1
        exact map_one _
    | add u v hu hv =>
        have h : monomial (u + v) (1 : K) = monomial u 1 * monomial v 1 := by
          rw [monomial_mul, mul_one]
        rw [h, map_mul, hu, hv, AddMonoidAlgebra.single_mul_single, degree_add, mul_one]
    | single i b =>
        have h : degA A (Finsupp.single i b) = b • A i := by
          ext j
          simp [degA, Finsupp.sum_single_index]
        rw [h, monomial_eq, toricMap]
        simp [Finsupp.prod_single_index, AddMonoidAlgebra.single_pow]
  calc
    toricMap K A (monomial u c) = toricMap K A (C c * monomial u 1) := by rw [C_mul_monomial, mul_one]
    _ = AddMonoidAlgebra.single (degA A u) c := by
      rw [map_mul, H]
      simp [toricMap, AddMonoidAlgebra.single_mul_single]

theorem mem_iff {K : Type} [Field K] {n d : ℕ} (A : Fin n → Fin d → ℤ)
    (u v : Fin n →₀ ℕ) :
    monicBinomial (K := K) u v ∈ toricIdeal K A ↔ degA A u = degA A v := by
  rw [toricIdeal, RingHom.mem_ker]
  change toricMap K A (monomial u 1 - monomial v 1) = 0 ↔ _
  rw [map_sub, map_mono, map_mono, sub_eq_zero]
  exact AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : K) ≠ 0)

theorem ker_le {K : Type} [Field K] {n d : ℕ} (A : Fin n → Fin d → ℤ)
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ u v, degA A u = degA A v → monicBinomial u v ∈ I) :
    toricIdeal K A ≤ I := by
  classical
  let rep : (Fin d → ℤ) → (Fin n →₀ ℕ) := fun a =>
    if h : ∃ u, degA A u = a then h.choose else 0
  have hrep (u : Fin n →₀ ℕ) : degA A (rep (degA A u)) = degA A u := by
    unfold rep
    rw [dif_pos (show ∃ v, degA A v = degA A u from ⟨u, rfl⟩)]
    exact (show ∃ v, degA A v = degA A u from ⟨u, rfl⟩).choose_spec
  let f : (Fin d → ℤ) → K → MvPolynomial (Fin n) K ⧸ I :=
    fun a c => Ideal.Quotient.mk I (monomial (rep a) c)
  have fzero (a) : f a 0 = 0 := by simp [f]
  have fadd (a) (b c : K) : f a (b + c) = f a b + f a c := by
    simp [f, map_add]
  let g : AddMonoidAlgebra K (Fin d → ℤ) → MvPolynomial (Fin n) K ⧸ I :=
    fun p => p.coeff.sum f
  have gzero : g 0 = 0 := by simp [g, Finsupp.sum]
  have gadd (p q : AddMonoidAlgebra K (Fin d → ℤ)) : g (p + q) = g p + g q :=
    Finsupp.sum_add_index' fzero fadd
  have gsingle (a : Fin d → ℤ) (c : K) : g (AddMonoidAlgebra.single a c) = f a c :=
    Finsupp.sum_single_index (fzero a)
  have heq (p : MvPolynomial (Fin n) K) : Ideal.Quotient.mk I p = g (toricMap K A p) := by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, gzero]
    | add p q hp hq => rw [map_add, map_add, gadd, hp, hq]
    | single u c =>
        change Ideal.Quotient.mk I (monomial u c) = g (toricMap K A (monomial u c))
        rw [map_mono, gsingle]
        change Ideal.Quotient.mk I (monomial u c) = Ideal.Quotient.mk I (monomial (rep (degA A u)) c)
        apply Ideal.Quotient.eq.mpr
        have h := I.mul_mem_left (C c) (hI u (rep (degA A u)) (hrep u).symm)
        simpa [monicBinomial, mul_sub, C_mul_monomial] using h
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [heq, show toricMap K A p = 0 from hp, gzero]


theorem mono_mul {K : Type} [CommRing K] {n : ℕ} (u v : Fin n →₀ ℕ) :
    monomial u (1 : K) * monomial v 1 = monomial (u + v) 1 := by
  rw [monomial_mul, mul_one]

theorem spoly_eq {K : Type} [CommRing K] {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n →₀ ℕ) :
    spolyBinomial (K := K) u₁ v₁ u₂ v₂ =
        monicBinomial ((u₁ ⊔ u₂) - u₂ + v₂) ((u₁ ⊔ u₂) - u₁ + v₁) := by
  unfold spolyBinomial monicBinomial
  simp only [mul_sub, mono_mul, tsub_add_cancel_of_le le_sup_left,
    tsub_add_cancel_of_le le_sup_right]
  ring

theorem reduce_eq {K : Type} [CommRing K] {n d : ℕ} (A : Fin n → Fin d → ℤ)
    (w z u v : Fin n →₀ ℕ) (h : u ≤ w) :
    monicBinomial (K := K) w z -
      monomial (w - u) 1 * monicBinomial u v =
      monicBinomial (w - u + v) z ∧
    (degA A u = degA A v → degA A (w - u + v) = degA A w) := by
  constructor
  · unfold monicBinomial
    rw [mul_sub, mono_mul, mono_mul, tsub_add_cancel_of_le h]
    ring
  · intro hdeg
    rw [degree_add, ← hdeg, ← degree_add, tsub_add_cancel_of_le h]

theorem disjoint_spoly {K : Type} [CommRing K] {n : ℕ}
    (u₁ v₁ u₂ v₂ : Fin n →₀ ℕ) (h : Disjoint u₁.support u₂.support) :
    spolyBinomial (K := K) u₁ v₁ u₂ v₂ =
      monomial v₂ 1 * monicBinomial u₁ v₁ -
        monomial v₁ 1 * monicBinomial u₂ v₂ := by
  have hsup : u₁ ⊔ u₂ = u₁ + u₂ := by
    ext i
    rw [Finsupp.sup_apply, Finsupp.add_apply]
    have hi : u₁ i = 0 ∨ u₂ i = 0 := by
      by_cases h1 : u₁ i = 0
      · exact Or.inl h1
      · exact Or.inr (by simpa [Finsupp.mem_support_iff] using
          (Finset.disjoint_left.mp h (Finsupp.mem_support_iff.mpr h1)))
    rcases hi with h1 | h2
    · simp [h1]
    · simp [h2]
  rw [spoly_eq, hsup, add_tsub_cancel_right, add_tsub_cancel_left]
  unfold monicBinomial
  simp only [mul_sub, mono_mul]
  rw [add_comm v₂ u₁, add_comm v₁ u₂, add_comm v₂ v₁]
  ring

noncomputable def pair (i j : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1

theorem pair_mono {K : Type} [CommRing K] (i j : Fin 4) :
    monomial (pair i j) (1 : K) = X i * X j := by
  unfold pair
  rw [← mono_mul]
  rfl

theorem deg_zero (u : Fin 4 →₀ ℕ) :
    degA twistedCubicMatrix u 0 = 3 * (u 0 : ℤ) + 2 * u 1 + u 2 := by
  unfold degA
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four]
  change (u 0 : ℤ) * 3 + (u 1 : ℤ) * 2 + (u 2 : ℤ) * 1 + (u 3 : ℤ) * 0 = _
  ring

theorem deg_one (u : Fin 4 →₀ ℕ) :
    degA twistedCubicMatrix u 1 = (u 1 : ℤ) + 2 * u 2 + 3 * u 3 := by
  unfold degA
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four]
  change (u 0 : ℤ) * 0 + (u 1 : ℤ) * 1 + (u 2 : ℤ) * 2 + (u 3 : ℤ) * 3 = _
  ring

def balanced (u : Fin 4 →₀ ℕ) : Prop :=
  (u 0 = 0 ∨ u 2 = 0) ∧ (u 0 = 0 ∨ u 3 = 0) ∧ (u 1 = 0 ∨ u 3 = 0)

theorem balanced_inj (u v : Fin 4 →₀ ℕ) (hu : balanced u) (hv : balanced v)
    (h : degA twistedCubicMatrix u = degA twistedCubicMatrix v) : u = v := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [deg_zero, deg_zero] at h0
  rw [deg_one, deg_one] at h1
  obtain ⟨hu₀, hu₁, hu₂⟩ := hu
  obtain ⟨hv₀, hv₁, hv₂⟩ := hv
  ext i
  fin_cases i
  · change u 0 = v 0
    omega
  · change u 1 = v 1
    omega
  · change u 2 = v 2
    omega
  · change u 3 = v 3
    omega

noncomputable def cubicIdeal (K : Type) [Field K] : Ideal (MvPolynomial (Fin 4) K) :=
  Ideal.span ({X (0 : Fin 4) * X 2 - X 1 ^ 2,
          X 0 * X 3 - X 1 * X 2,
          X 1 * X 3 - X 2 ^ 2} : Set (MvPolynomial (Fin 4) K))

theorem bin_pair_02 (K : Type) [Field K] :
    monicBinomial (K := K) (pair 0 2) (pair 1 1) ∈ cubicIdeal K := by
  unfold monicBinomial
  rw [pair_mono, pair_mono, ← pow_two]
  apply Ideal.subset_span
  simp

theorem bin_pair_03 (K : Type) [Field K] :
    monicBinomial (K := K) (pair 0 3) (pair 1 2) ∈ cubicIdeal K := by
  unfold monicBinomial
  rw [pair_mono, pair_mono]
  apply Ideal.subset_span
  simp

theorem bin_pair_13 (K : Type) [Field K] :
    monicBinomial (K := K) (pair 1 3) (pair 2 2) ∈ cubicIdeal K := by
  unfold monicBinomial
  rw [pair_mono, pair_mono, ← pow_two]
  apply Ideal.subset_span
  simp

theorem pair_deg_02 : degA twistedCubicMatrix (pair 0 2) = degA twistedCubicMatrix (pair 1 1) := by
  funext i
  fin_cases i
  · change degA twistedCubicMatrix (pair 0 2) 0 = degA twistedCubicMatrix (pair 1 1) 0
    norm_num [deg_zero, pair, Finsupp.add_apply, Finsupp.single_apply]
  · change degA twistedCubicMatrix (pair 0 2) 1 = degA twistedCubicMatrix (pair 1 1) 1
    norm_num [deg_one, pair, Finsupp.add_apply, Finsupp.single_apply]

theorem pair_deg_03 : degA twistedCubicMatrix (pair 0 3) = degA twistedCubicMatrix (pair 1 2) := by
  funext i
  fin_cases i
  · change degA twistedCubicMatrix (pair 0 3) 0 = degA twistedCubicMatrix (pair 1 2) 0
    norm_num [deg_zero, pair, Finsupp.add_apply, Finsupp.single_apply]
  · change degA twistedCubicMatrix (pair 0 3) 1 = degA twistedCubicMatrix (pair 1 2) 1
    norm_num [deg_one, pair, Finsupp.add_apply, Finsupp.single_apply]

theorem pair_deg_13 : degA twistedCubicMatrix (pair 1 3) = degA twistedCubicMatrix (pair 2 2) := by
  funext i
  fin_cases i
  · change degA twistedCubicMatrix (pair 1 3) 0 = degA twistedCubicMatrix (pair 2 2) 0
    norm_num [deg_zero, pair, Finsupp.add_apply, Finsupp.single_apply]
  · change degA twistedCubicMatrix (pair 1 3) 1 = degA twistedCubicMatrix (pair 2 2) 1
    norm_num [deg_one, pair, Finsupp.add_apply, Finsupp.single_apply]

theorem step {K : Type} [Field K] (u p q : Fin 4 →₀ ℕ) (h : p ≤ u)
    (hdeg : degA twistedCubicMatrix p = degA twistedCubicMatrix q)
    (hbin : monicBinomial (K := K) p q ∈ cubicIdeal K) :
    degA twistedCubicMatrix (u - p + q) = degA twistedCubicMatrix u ∧
    monicBinomial (K := K) u (u - p + q) ∈ cubicIdeal K := by
  constructor
  · exact (reduce_eq (K := K) twistedCubicMatrix u u p q h).2 hdeg
  · have hmul := (cubicIdeal K).mul_mem_left (monomial (u - p) 1) hbin
    simpa only [monicBinomial, mul_sub, mono_mul, tsub_add_cancel_of_le h] using hmul


theorem pair_le (u : Fin 4 →₀ ℕ) (i j : Fin 4) (hij : i ≠ j)
    (hi : 0 < u i) (hj : 0 < u j) : pair i j ≤ u := by
  intro k
  simp only [pair, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with hik hjk hjk
  · exact (hij (hik.trans hjk.symm)).elim
  · subst k
    omega
  · subst k
    omega
  · omega

theorem smaller_step (K : Type) [Field K] (u : Fin 4 →₀ ℕ) (hu : ¬ balanced u) :
    ∃ v : Fin 4 →₀ ℕ, v 0 + v 3 < u 0 + u 3 ∧
      degA twistedCubicMatrix v = degA twistedCubicMatrix u ∧
      monicBinomial (K := K) u v ∈ cubicIdeal K := by
  by_cases h02 : 0 < u 0 ∧ 0 < u 2
  · refine ⟨u - pair 0 2 + pair 1 1, ?_, step u _ _ (pair_le u 0 2 (by decide) h02.1 h02.2)
      pair_deg_02 (bin_pair_02 K)⟩
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    simp (disch := decide) [pair, Finsupp.add_apply]
    omega
  by_cases h03 : 0 < u 0 ∧ 0 < u 3
  · refine ⟨u - pair 0 3 + pair 1 2, ?_, step u _ _ (pair_le u 0 3 (by decide) h03.1 h03.2)
      pair_deg_03 (bin_pair_03 K)⟩
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    simp (disch := decide) [pair, Finsupp.add_apply]
    omega
  have h13 : 0 < u 1 ∧ 0 < u 3 := by
    unfold balanced at hu
    omega
  refine ⟨u - pair 1 3 + pair 2 2, ?_, step u _ _ (pair_le u 1 3 (by decide) h13.1 h13.2)
    pair_deg_13 (bin_pair_13 K)⟩
  simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  simp (disch := decide) [pair, Finsupp.add_apply]
  omega

theorem normalize (K : Type) [Field K] (u : Fin 4 →₀ ℕ) :
    ∃ v : Fin 4 →₀ ℕ, balanced v ∧ degA twistedCubicMatrix v = degA twistedCubicMatrix u ∧
      monicBinomial (K := K) u v ∈ cubicIdeal K := by
  by_cases hu : balanced u
  · exact ⟨u, hu, rfl, by simp [monicBinomial]⟩
  · obtain ⟨v, hlt, hd, hb⟩ := smaller_step K u hu
    obtain ⟨w, hw, hwd, hwb⟩ := normalize K v
    refine ⟨w, hw, hwd.trans hd, ?_⟩
    have h := (cubicIdeal K).add_mem hb hwb
    unfold monicBinomial at *
    convert h using 1
    ring
termination_by u 0 + u 3

theorem cubic_eq (K : Type) [Field K] : toricIdeal K twistedCubicMatrix = cubicIdeal K := by
  apply le_antisymm
  · apply ker_le
    intro u v huv
    obtain ⟨u', hub, hud, hu⟩ := normalize K u
    obtain ⟨v', hvb, hvd, hv⟩ := normalize K v
    have h : u' = v' := balanced_inj _ _ hub hvb (hud.trans (huv.trans hvd.symm))
    subst v'
    have hsub := (cubicIdeal K).sub_mem hu hv
    unfold monicBinomial at *
    convert hsub using 1
    ring
  · apply Ideal.span_le.mpr
    intro p hp
    change p ∈ ({X (0 : Fin 4) * X 2 - X 1 ^ 2,
          X 0 * X 3 - X 1 * X 2,
          X 1 * X 3 - X 2 ^ 2} : Set (MvPolynomial (Fin 4) K)) at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp
    · rw [hp, pow_two, ← pair_mono, ← pair_mono]
      exact (mem_iff (K := K) _ _ _).mpr pair_deg_02
    · rw [hp, ← pair_mono, ← pair_mono]
      exact (mem_iff (K := K) _ _ _).mpr pair_deg_03
    · rw [hp, pow_two, ← pair_mono, ← pair_mono]
      exact (mem_iff (K := K) _ _ _).mpr pair_deg_13

end OMA.Aux_mo_350814

open OMA.S_mo_350814 OMA.Aux_mo_350814 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_350814.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n d A
    refine ⟨mem_iff A, ?_, RingHom.ker_isPrime _⟩
    apply le_antisymm
    · apply ker_le
      intro u v h
      exact Ideal.subset_span ⟨u, v, h, rfl⟩
    · apply Ideal.span_le.mpr
      rintro b ⟨u, v, h, rfl⟩
      exact (mem_iff A u v).mpr h
  · intro K _ n d A u₁ v₁ u₂ v₂
    exact ⟨spoly_eq u₁ v₁ u₂ v₂, reduce_eq A⟩
  · intro K _ n u₁ v₁ u₂ v₂ h
    exact disjoint_spoly (K := K) u₁ v₁ u₂ v₂ h
  · exact cubic_eq
