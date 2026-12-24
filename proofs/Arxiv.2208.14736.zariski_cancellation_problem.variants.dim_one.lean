import FormalConjectures.Arxiv.«2208.14736».ZariskiCancellation
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Proof of Zariski Cancellation in Dimension One (`Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one`)

For any field `k` (in any characteristic) and any `k`-algebra `B` with `k[X][Y] ≃ₐ[k] B[Y]`,
we prove `k[X] ≃ₐ[k] B` via Abhyankar–Eakin–Heinzer's elementary method.
-/

-- Problem: Zariski Cancellation — dim one
-- Upstream: formal-conjectures FormalConjectures/Arxiv/2208.14736/ZariskiCancellation.lean:80 (declaration Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one)
-- Credit: @Dugongue (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial


universe u v

private lemma q1 {k : Type u} [Field k] {B : Type v} [CommRing B] [Algebra k B]
    (e : k[X][X] ≃ₐ[k] B[X]) : IsDomain B := by
  have : IsDomain B[X] := e.symm.injective.isDomain e.symm.toRingHom
  exact Polynomial.C_injective.isDomain (Polynomial.C : B →+* B[X])

private lemma q2 {k : Type u} [Field k] {B : Type v}
    [CommRing B] [Algebra k B] [IsDomain B] (e : k[X][X] ≃ₐ[k] B[X]) :
    IsIntegrallyClosed B := by
  let ι : B →+* k[X][X] := e.symm.toRingHom.comp Polynomial.C
  have z89 : Function.Injective ι := e.symm.injective.comp Polynomial.C_injective
  let L := FractionRing k[X][X]
  have : IsIntegrallyClosed k[X][X] := inferInstance
  have z45 : Function.Injective ((algebraMap k[X][X] L).comp ι) :=
    (IsFractionRing.injective k[X][X] L).comp z89
  let j : FractionRing B →+* L := IsFractionRing.lift z45
  have z29 : ∀ b : B, j (algebraMap B (FractionRing B) b) = algebraMap k[X][X] L (ι b) :=
    fun b => IsFractionRing.lift_algebraMap z45 b
  rw [isIntegrallyClosed_iff (FractionRing B)]
  intro x hx
  obtain ⟨P, hP_monic, hPx⟩ := hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  have z41 : (P.map ι).Monic := hP_monic.map ι
  have z49 : Polynomial.aeval (j (algebraMap B (FractionRing B) a /
      algebraMap B (FractionRing B) b)) (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have z37 : (algebraMap k[X][X] L).comp ι = j.comp (algebraMap B (FractionRing B)) := by
      ext r
      exact (z29 r).symm
    rw [z37, ← Polynomial.hom_eval₂]
    simpa [Polynomial.aeval_def] using congrArg j hPx
  have z86 : IsIntegral k[X][X] (j (algebraMap B (FractionRing B) a /
      algebraMap B (FractionRing B) b)) := ⟨P.map ι, z41, z49⟩
  obtain ⟨w, hw⟩ := (isIntegrallyClosed_iff L).mp inferInstance z86
  have z99 : algebraMap k[X][X] L (w * ι b) = algebraMap k[X][X] L (ι a) := by
    rw [map_mul, hw, ← z29, ← map_mul, div_mul_cancel₀ _ (by
      intro h0
      exact nonZeroDivisors.ne_zero hb ((IsFractionRing.injective B (FractionRing B))
        (by simpa using h0))), z29]
  have z121 : w * ι b = ι a := IsFractionRing.injective k[X][X] L z99
  have z117 : e w * C b = C a := by
    have := congrArg e z121
    simpa [ι] using this
  have z43 := congrArg (fun p : B[X] => p.coeff 0) z117
  simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero] at z43
  refine ⟨(e w).coeff 0, ?_⟩
  rw [eq_div_iff (by
    intro h0
    exact nonZeroDivisors.ne_zero hb ((IsFractionRing.injective B (FractionRing B))
      (by simpa using h0))), ← map_mul, z43]

private lemma q3 {k : Type u} [Field k] {B : Type v}
    [CommRing B] [Algebra k B] [IsDomain B] (e : k[X][X] ≃ₐ[k] B[X]) :
    ∃ b : B, b ∉ Set.range (algebraMap k B) := by
  by_contra h
  push Not at h
  have z107 : Function.Bijective (Algebra.ofId k B) :=
    ⟨RingHom.injective (algebraMap k B), h⟩
  let eB : k ≃ₐ[k] B := AlgEquiv.ofBijective (Algebra.ofId k B) z107
  let φ : k[X][X] ≃+* k[X] := (e.trans (Polynomial.mapAlgEquiv eB.symm)).toRingEquiv
  let I : Ideal k[X][X] := Ideal.span {(C X : k[X][X]), X}
  let J : Ideal k[X] := I.map φ.toRingHom
  obtain ⟨g₀, hg₀⟩ := IsPrincipalIdealRing.principal J
  let g : k[X][X] := φ.symm g₀
  have z79 : I = Ideal.span {g} := by
    have h1 : I = J.map φ.symm.toRingHom := by
      simp [J, Ideal.map_map]
    rw [h1, hg₀, Ideal.map_span, Set.image_singleton]
    rfl
  have z101 : C X ∈ Ideal.span {g} := z79 ▸ Ideal.subset_span (by simp)
  have hX : (X : k[X][X]) ∈ Ideal.span {g} := z79 ▸ Ideal.subset_span (by simp)
  rw [Ideal.mem_span_singleton] at z101 hX
  have z78 : (C X : k[X][X]) ≠ 0 := by simp
  have z85 : g.natDegree = 0 := by
    have z33 := Polynomial.natDegree_le_of_dvd z101 z78
    simp at z33
    exact z33
  have z65 : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero z85
  obtain ⟨q, hq⟩ := hX
  rw [z65] at hq
  have z104 := congrArg (fun p : k[X][X] => p.coeff 1) hq
  simp only [Polynomial.coeff_X_one, Polynomial.coeff_C_mul] at z104
  have z98 : IsUnit (g.coeff 0) := isUnit_iff_exists_inv.mpr ⟨q.coeff 1, z104.symm⟩
  have z77 : (1 : k[X][X]) ∈ I := by
    rw [z79, Ideal.mem_span_singleton, z65]
    obtain ⟨u, hu⟩ := z98
    refine ⟨C (u⁻¹ : k[X]ˣ), ?_⟩
    rw [← hu, ← map_mul]
    simp
  let ev : k[X][X] →+* k := (Polynomial.evalRingHom 0).comp (Polynomial.evalRingHom 0)
  have z52 : ∀ f ∈ I, ev f = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun a x _ hx => by simp [hx]) hf
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp [ev]
  have z115 := z52 1 z77
  simp [ev] at z115

private lemma q4 {k : Type u} [Field k] (p q : k[X]) :
    ∃ (m : ℕ) (c : Fin (m + 1) × Fin (m + 1) → k),
      c ≠ 0 ∧ ∑ ij : Fin (m + 1) × Fin (m + 1), c ij • (p ^ ij.1.1 * q ^ ij.2.1) = 0 := by
  let D : ℕ := max p.natDegree q.natDegree + 1
  let m : ℕ := 2 * D + 1
  let N : ℕ := 2 * m * D + 1
  let T : (Fin (m + 1) × Fin (m + 1) → k) →ₗ[k] (Fin N → k) :=
    { toFun := fun c r =>
        (∑ ij : Fin (m + 1) × Fin (m + 1), c ij • (p ^ ij.1.1 * q ^ ij.2.1)).coeff r.1
      map_add' := fun c₁ c₂ => by
        ext r
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext r
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Polynomial.finsetSum_coeff,
          Polynomial.coeff_smul, Finset.mul_sum, mul_assoc] }
  have z57 : ¬ Function.Injective T := by
    intro z28
    have z33 := LinearMap.finrank_le_finrank_of_injective z28
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at z33
    have z103 : N < (m + 1) * (m + 1) := by
      dsimp [N, m]
      nlinarith
    omega
  have z108 : ∃ c, c ≠ 0 ∧ T c = 0 := by
    by_contra h
    push Not at h
    apply z57
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    exact h c hc0 hc
  obtain ⟨c, hc0, hTc⟩ := z108
  refine ⟨m, c, hc0, ?_⟩
  ext r
  by_cases hr : r < N
  · have := congrFun hTc ⟨r, hr⟩
    simpa [T] using this
  · simp only [Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun ij _ => ?_
    rw [Polynomial.coeff_smul]
    have z3 : (p ^ ij.1.1 * q ^ ij.2.1).natDegree < N := by
      have hp : (p ^ ij.1.1).natDegree ≤ m * D := by
        calc (p ^ ij.1.1).natDegree ≤ ij.1.1 * p.natDegree := Polynomial.natDegree_pow_le
          _ ≤ m * D := Nat.mul_le_mul (Nat.le_of_lt_succ ij.1.2)
              (le_trans (le_max_left _ _) (Nat.le_succ _))
      have hq : (q ^ ij.2.1).natDegree ≤ m * D := by
        calc (q ^ ij.2.1).natDegree ≤ ij.2.1 * q.natDegree := Polynomial.natDegree_pow_le
          _ ≤ m * D := Nat.mul_le_mul (Nat.le_of_lt_succ ij.2.2)
              (le_trans (le_max_right _ _) (Nat.le_succ _))
      have hN : m * D + m * D < N := by
        dsimp [N]
        linarith
      exact lt_of_le_of_lt (le_trans Polynomial.natDegree_mul_le (add_le_add hp hq)) hN
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le z3 (not_lt.mp hr)), smul_zero]

private lemma q5 {k : Type u} [Field k] {B : Type v}
    [CommRing B] [Algebra k B] [IsDomain B] (e : k[X][X] ≃ₐ[k] B[X])
    (b₀ : B) (hb₀ : e.symm (C b₀) = X) : Nonempty (k[X] ≃ₐ[k] B) := by
  let z114 : k[X][X] →ₐ[k] k[X] := (Polynomial.aeval (R := k[X]) (0 : k[X])).restrictScalars k
  let π : B[X] →ₐ[k] k[X] := z114.comp e.symm.toAlgHom
  let f₀ : B →ₐ[k] k[X] := π.comp (Polynomial.CAlgHom (R := k) (A := B))
  have z48 : ∀ P : B[X], π P = 0 ↔ C b₀ ∣ P := by
    intro P
    have h1 : π P = 0 ↔ X ∣ e.symm P := by
      change (e.symm P).eval 0 = 0 ↔ X ∣ e.symm P
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    rw [h1]
    constructor
    · rintro ⟨Q, hQ⟩
      refine ⟨e Q, ?_⟩
      apply e.symm.injective
      rw [map_mul, hb₀, e.symm_apply_apply, hQ]
    · rintro ⟨Q, rfl⟩
      exact ⟨e.symm Q, by rw [map_mul, hb₀]⟩
  have z14 : ∀ b : B, f₀ b = 0 ↔ b₀ ∣ b := by
    intro b
    change π (C b) = 0 ↔ b₀ ∣ b
    rw [z48]
    constructor
    · rintro ⟨Q, hQ⟩
      refine ⟨Q.coeff 0, ?_⟩
      have := congrArg (fun p : B[X] => p.coeff 0) hQ
      simpa using this
    · rintro ⟨c, rfl⟩
      exact ⟨C c, by rw [map_mul]⟩
  have z20 : ∀ b : B, ∃ c : k, f₀ b = C c := by
    intro b
    by_contra hnc
    have z88 : 0 < (f₀ b).natDegree := by
      rcases Nat.eq_zero_or_pos (f₀ b).natDegree with h0 | z111
      · exfalso
        exact hnc ⟨(f₀ b).coeff 0, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
      · exact z111
    obtain ⟨m, c, hc0, hsum⟩ := q4 (f₀ b) (π X)
    let P : B[X] := ∑ j : Fin (m + 1), C (∑ i : Fin (m + 1), c (i, j) • b ^ i.1) * X ^ j.1
    have z122 : π P = 0 := by
      have h1 : π P = ∑ j : Fin (m + 1),
          (∑ i : Fin (m + 1), c (i, j) • (f₀ b) ^ i.1) * (π X) ^ j.1 := by
        dsimp [P]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, map_pow]
        congr 1
        change f₀ (∑ i : Fin (m + 1), c (i, j) • b ^ i.1) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, map_pow]
      rw [h1]
      have h2 : ∑ j : Fin (m + 1), (∑ i : Fin (m + 1), c (i, j) • (f₀ b) ^ i.1) * (π X) ^ j.1 =
          ∑ ij : Fin (m + 1) × Fin (m + 1), c ij • ((f₀ b) ^ ij.1.1 * (π X) ^ ij.2.1) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc]
      rw [h2, hsum]
    obtain ⟨Q, hPQ⟩ := (z48 P).mp z122
    have z36 : ∀ j : Fin (m + 1), b₀ ∣ ∑ i : Fin (m + 1), c (i, j) • b ^ i.1 := by
      intro j
      have hc := congrArg (fun p : B[X] => p.coeff j.1) hPQ
      rw [Polynomial.coeff_C_mul] at hc
      have z116 : P.coeff j.1 = ∑ i : Fin (m + 1), c (i, j) • b ^ i.1 := by
        dsimp [P]
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single j]
        · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
        · intro j' _ z2
          have z18 : j.1 ≠ j'.1 := fun h => z2 (Fin.ext h.symm)
          simp only [Polynomial.coeff_C_mul_X_pow, z18, ↓reduceIte]
        · intro z5
          exact absurd (Finset.mem_univ j) z5
      rw [z116] at hc
      exact ⟨Q.coeff j.1, hc⟩
    have z118 : ∃ ij : Fin (m + 1) × Fin (m + 1), c ij ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc0 (funext hall)
    obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := z118
    have z53 : f₀ (∑ i : Fin (m + 1), c (i, j₀) • b ^ i.1) = 0 :=
      (z14 _).mpr (z36 j₀)
    let g : k[X] := ∑ i : Fin (m + 1), C (c (i, j₀)) * X ^ i.1
    have z95 : g ≠ 0 := by
      intro z64
      have := congrArg (fun p : k[X] => p.coeff i₀.1) z64
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀] at this
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at this
        exact hij₀ this
      · intro i' _ z2
        have z18 : i₀.1 ≠ i'.1 := fun h => z2 (Fin.ext h.symm)
        simp only [Polynomial.coeff_C_mul_X_pow, z18, ↓reduceIte]
      · intro z5
        exact absurd (Finset.mem_univ i₀) z5
    have z16 : g.comp (f₀ b) = 0 := by
      dsimp [g]
      rw [Polynomial.sum_comp]
      have h3 : ∑ i : Fin (m + 1), (C (c (i, j₀)) * X ^ i.1).comp (f₀ b) =
          f₀ (∑ i : Fin (m + 1), c (i, j₀) • b ^ i.1) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, map_smul, map_pow,
          Polynomial.smul_eq_C_mul]
      rw [h3, z53]
    have z19 : (g.comp (f₀ b)).natDegree = g.natDegree * (f₀ b).natDegree :=
      Polynomial.natDegree_comp
    rw [z16, Polynomial.natDegree_zero] at z19
    have z74 : g.natDegree = 0 := by
      have := mul_eq_zero.mp z19.symm
      exact this.resolve_right z88.ne'
    have z84 : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero z74
    rw [z84, Polynomial.C_comp] at z16
    exact z95 (z84.trans z16)
  have z6 : ∀ d : ℕ, ∀ b : B, (e.symm (C b)).natDegree ≤ d →
      b ∈ Algebra.adjoin k ({b₀} : Set B) := by
    intro d
    induction d with
    | zero =>
      intro b z3
      obtain ⟨c, hc⟩ := z20 b
      have z51 : b₀ ∣ b - algebraMap k B c := by
        rw [← z14, map_sub, hc, AlgHom.commutes]
        simp
      obtain ⟨b', hb'⟩ := z51
      have z106 : b' = 0 := by
        by_contra z2
        have z39 : e.symm (C b') ≠ 0 := fun h0 =>
          z2 (Polynomial.C_injective (e.symm.injective (by simpa using h0)))
        have z25 : e.symm (C (algebraMap k B c)) = C (C c) := by
          change e.symm (algebraMap k B[X] c) = algebraMap k k[X][X] c
          exact e.symm.commutes c
        have z82 : e.symm (C b) - C (C c) = X * e.symm (C b') := by
          have := congrArg (fun r : B => e.symm (C r)) hb'
          simp only [map_sub, map_mul, hb₀, z25] at this
          exact this
        have z11 : (X * e.symm (C b')).natDegree = (e.symm (C b')).natDegree + 1 := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero z39, Polynomial.natDegree_X, add_comm]
        have z10 : (e.symm (C b) - C (C c)).natDegree = 0 := by
          have z33 : (e.symm (C b) - C (C c)).natDegree ≤ 0 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
            simp [Nat.le_zero.mp z3]
          exact Nat.le_zero.mp z33
        rw [z82, z11] at z10
        omega
      rw [z106, mul_zero, sub_eq_zero] at hb'
      rw [hb']
      exact Subalgebra.algebraMap_mem _ c
    | succ d ih =>
      intro b z3
      obtain ⟨c, hc⟩ := z20 b
      have z51 : b₀ ∣ b - algebraMap k B c := by
        rw [← z14, map_sub, hc, AlgHom.commutes]
        simp
      obtain ⟨b', hb'⟩ := z51
      have z35 : b = algebraMap k B c + b₀ * b' := eq_add_of_sub_eq' hb'
      rcases eq_or_ne b' 0 with rfl | z2
      · rw [mul_zero, add_zero] at z35
        rw [z35]
        exact Subalgebra.algebraMap_mem _ c
      · have z39 : e.symm (C b') ≠ 0 := fun h0 =>
          z2 (Polynomial.C_injective (e.symm.injective (by simpa using h0)))
        have z25 : e.symm (C (algebraMap k B c)) = C (C c) := by
          change e.symm (algebraMap k B[X] c) = algebraMap k k[X][X] c
          exact e.symm.commutes c
        have z82 : e.symm (C b) - C (C c) = X * e.symm (C b') := by
          have := congrArg (fun r : B => e.symm (C r)) hb'
          simp only [map_sub, map_mul, hb₀, z25] at this
          exact this
        have z11 : (X * e.symm (C b')).natDegree = (e.symm (C b')).natDegree + 1 := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero z39, Polynomial.natDegree_X, add_comm]
        have z10 : (e.symm (C b) - C (C c)).natDegree ≤ d + 1 := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
          simp [z3]
        rw [z82, z11] at z10
        have z71 : (e.symm (C b')).natDegree ≤ d := by omega
        rw [z35]
        exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ c)
          (Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) (ih b' z71))
  have z40 : Function.Surjective (Polynomial.aeval (R := k) b₀) := by
    intro b
    have hm := z6 (e.symm (C b)).natDegree b le_rfl
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    exact hm
  have z28 : Function.Injective (Polynomial.aeval (R := k) b₀) := by
    let ψ : k[X] →ₐ[k] k[X][X] :=
      (e.symm.toAlgHom.comp (Polynomial.CAlgHom (R := k) (A := B))).comp
        (Polynomial.aeval (R := k) b₀)
    have hψ : ψ = Polynomial.mapAlgHom (Algebra.ofId k k[X]) := by
      apply Polynomial.algHom_ext
      simp [ψ, hb₀]
    have z90 : Function.Injective ψ := by
      rw [hψ]
      exact Polynomial.map_injective (algebraMap k k[X]) Polynomial.C_injective
    exact Function.Injective.of_comp
      (f := (e.symm.toAlgHom.comp (Polynomial.CAlgHom (R := k) (A := B)))) z90
  exact ⟨AlgEquiv.ofBijective (Polynomial.aeval (R := k) b₀) ⟨z28, z40⟩⟩

private noncomputable def q6 (k : Type u) [CommRing k] : k[X][X] ≃ₐ[k] k[X][X] := by
  let z9 : k[X] →ₐ[k] k[X][X] := Polynomial.mapAlgHom (Algebra.ofId k k[X])
  let toFun : k[X][X] →ₐ[k] k[X][X] :=
    Polynomial.eval₂AlgHom z9 (C (X : k[X])) (fun _ => Commute.all _ _)
  have z66 : ∀ p : k[X], toFun (C p) = p.map C := fun p => by
    simp [toFun, z9]
  have z67 : toFun X = C X := by
    simp [toFun]
  have z87 : toFun.comp toFun = AlgHom.id k k[X][X] := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [z66, z67]
    · simp [z67, z66]
  exact AlgEquiv.ofAlgHom toFun toFun z87 z87

private lemma q7 {k : Type u} [CommRing k] (p : k[X]) :
    q6 k (C p) = p.map C := by
  simp [q6]

private lemma q8 {k : Type u} [CommRing k] :
    q6 k (X : k[X][X]) = C X := by
  simp [q6]

private lemma q9 {k : Type u} [CommRing k] (p : k[X]) :
    q6 k (p.map C) = C p := by
  rw [← q7 p]
  exact (q6 k).symm_apply_apply (C p)

private lemma q10 {k : Type u} [CommRing k] (F : k[X][X]) (i j : ℕ) :
    ((q6 k F).coeff j).coeff i = (F.coeff i).coeff j := by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ =>
    simp [map_add, h₁, h₂]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, q7, map_pow, q8,
      ← map_pow, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp

private lemma q11 {k : Type u} [CommRing k]
    (F : k[X][X]) (i : ℕ) :
    (F.coeff i).natDegree ≤ (q6 k F).natDegree := by
  rcases eq_or_ne (F.coeff i) 0 with h0 | z2
  · simp [h0]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    intro z100
    have hc := congrArg (fun p : k[X] => p.coeff i) z100
    rw [q10, Polynomial.coeff_zero] at hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr z2) hc

private lemma q12 {k : Type u} [Field k]
    (S : Subalgebra k k[X]) [IsIntegrallyClosed S]
    (hnonconst : ∃ u : S, 0 < u.1.natDegree) : Nonempty (k[X] ≃ₐ[k] S) := by
  classical
  have z13 : ∃ d : ℕ, 0 < d ∧ ∃ u : S, u.1.natDegree = d := by
    obtain ⟨u, hu⟩ := hnonconst
    exact ⟨u.1.natDegree, hu, u, rfl⟩
  let d : ℕ := Nat.find z13
  have z32 : 0 < d ∧ ∃ u : S, u.1.natDegree = d := Nat.find_spec z13
  have z7 : 0 < d := z32.1
  obtain ⟨u, hu_deg⟩ := z32.2
  have z109 : ∀ s : S, 0 < s.1.natDegree → d ≤ s.1.natDegree := by
    intro s hs
    exact Nat.find_min' z13 ⟨hs, s, rfl⟩
  let z0 : S → S[X] := fun s => s.1.map (algebraMap k S) - C s
  have z4 : ∀ s : S, Polynomial.aeval (R := S) (X : k[X]) (z0 s) = 0 := by
    intro s
    dsimp [z0]
    rw [map_sub (Polynomial.aeval (R := S) (X : k[X])), Polynomial.aeval_C,
      Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval (X : k[X]) s.1 - s.1 = 0
    simp
  have z97 : u.1 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hu_deg
    omega
  have z60 : u.1.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr z97
  have z91 : (z0 u).natDegree = d := by
    dsimp [z0]
    have z1 : (u.1.map (algebraMap k S)).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap k S)), hu_deg]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact z1
    · simp [z1, z7]
  have z38 : (z0 u).leadingCoeff = algebraMap k S u.1.leadingCoeff := by
    dsimp [z0]
    have z1 : (u.1.map (algebraMap k S)).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap k S)), hu_deg]
    have z17 : u.1.map (algebraMap k S) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at z1
      omega
    have z72 : (C u).degree < (u.1.map (algebraMap k S)).degree := by
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_eq_natDegree z17, z1]
      exact_mod_cast z7
    rw [Polynomial.leadingCoeff_sub_of_degree_lt z72,
      Polynomial.leadingCoeff_map_of_injective (RingHom.injective (algebraMap k S))]
  have z24 : IsIntegral S (X : k[X]) := by
    refine ⟨C (algebraMap k S u.1.leadingCoeff⁻¹) * z0 u, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, z38,
        ← map_mul, inv_mul_cancel₀ z60, map_one]
    · rw [← Polynomial.aeval_def, map_mul, z4 u, mul_zero]
  let m : S[X] := minpoly S (X : k[X])
  have z55 : m.Monic := minpoly.monic z24
  have z54 : m ∣ z0 u := minpoly.isIntegrallyClosed_dvd z24 (z4 u)
  obtain ⟨q, hq⟩ := z54
  have z46 : (z0 u).map S.val.toRingHom = u.1.map C - C u.1 := by
    dsimp [z0]
    rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]
    rfl
  let M : k[X][X] := q6 k (m.map S.val.toRingHom)
  let Q : k[X][X] := q6 k (q.map S.val.toRingHom)
  have z31 : C u.1 - u.1.map C = M * Q := by
    have h1 := congrArg (fun p : S[X] => q6 k (p.map S.val.toRingHom)) hq
    rw [z46, map_sub, q9, q7, Polynomial.map_mul, map_mul] at h1
    exact h1
  have z23 : (C u.1 - u.1.map C).natDegree = d := by
    have z1 : (u.1.map C).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hu_deg]
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt]
    · exact z1
    · simp [z1, z7]
  have z68 : (C u.1 - u.1.map C).leadingCoeff = C (-u.1.leadingCoeff) := by
    have z1 : (u.1.map C).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hu_deg]
    have z17 : (u.1.map C : k[X][X]) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at z1
      omega
    have z103 : (C u.1 : k[X][X]).degree < (u.1.map C).degree := by
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_eq_natDegree z17, z1]
      exact_mod_cast z7
    rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using z103),
      Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_map_of_injective Polynomial.C_injective,
      ← map_neg]
  have z30 : (C u.1 - u.1.map C : k[X][X]) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at z23
    omega
  have z62 : M ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at z31
    exact z30 z31
  have z63 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at z31
    exact z30 z31
  have z113 : d ≤ M.natDegree := by
    have z27 : ∃ i : ℕ, 0 < (m.coeff i).1.natDegree := by
      by_contra hall
      push Not at hall
      have z26 : ∀ i : ℕ, (m.coeff i).1 = C ((m.coeff i).1.coeff 0) :=
        fun i => Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (hall i))
      let m₀ : k[X] := ∑ i ∈ m.support, C ((m.coeff i).1.coeff 0) * X ^ i
      have z96 : m.map S.val.toRingHom = m₀.map C := by
        apply Polynomial.ext
        intro i
        rw [Polynomial.coeff_map, Polynomial.coeff_map]
        dsimp [m₀]
        rw [Polynomial.finsetSum_coeff]
        by_cases hi : i ∈ m.support
        · rw [Finset.sum_eq_single i]
          · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
            exact z26 i
          · intro j _ z2
            simp [z2.symm]
          · intro z5
            exact absurd hi z5
        · rw [Finset.sum_eq_zero]
          · have z119 : m.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
            simp [z119]
          · intro j hj
            have z2 : i ≠ j := fun h => hi (h ▸ hj)
            simp [z2]
      have z56 : m₀ = 0 := by
        have z80 : Polynomial.aeval (X : k[X]) m = 0 := minpoly.aeval S (X : k[X])
        have h1 : (m.map S.val.toRingHom).eval (X : k[X]) = 0 := by
          rw [Polynomial.eval_map]
          exact z80
        rw [z96, Polynomial.eval_map] at h1
        have h2 : Polynomial.eval₂ C (X : k[X]) m₀ = m₀ := Polynomial.eval₂_C_X
        exact h2.symm.trans h1
      have z75 : m = 0 := by
        apply Polynomial.ext
        intro i
        apply Subtype.ext
        rw [Polynomial.coeff_zero, ZeroMemClass.coe_zero, z26 i]
        have z44 : m₀.coeff i = 0 := by rw [z56, Polynomial.coeff_zero]
        dsimp [m₀] at z44
        rw [Polynomial.finsetSum_coeff] at z44
        by_cases hi : i ∈ m.support
        · rw [Finset.sum_eq_single i] at z44
          · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at z44
            simp [z44]
          · intro j _ z2
            simp [z2.symm]
          · intro z5
            exact absurd hi z5
        · have : m.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
          simp [this]
      exact z55.ne_zero z75
    obtain ⟨i, hi⟩ := z27
    calc d ≤ (m.coeff i).1.natDegree := z109 (m.coeff i) hi
      _ = ((m.map S.val.toRingHom).coeff i).natDegree := by simp
      _ ≤ M.natDegree := q11 _ i
  have z70 : Q.natDegree = 0 := by
    have z110 : (M * Q).natDegree = M.natDegree + Q.natDegree :=
      Polynomial.natDegree_mul z62 z63
    rw [← z31, z23] at z110
    omega
  have z34 : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero z70
  have z42 : Q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at z34
    exact z63 z34
  have z50 : (Q.coeff 0).natDegree = 0 := by
    have z102 := congrArg Polynomial.leadingCoeff z31
    rw [z68, Polynomial.leadingCoeff_mul, z34, Polynomial.leadingCoeff_C] at z102
    have z69 : M.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr z62
    have z3 := congrArg Polynomial.natDegree z102
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul z69 z42] at z3
    omega
  let c : k := (Q.coeff 0).coeff 0
  have z8 : Q.coeff 0 = C c := Polynomial.eq_C_of_natDegree_eq_zero z50
  have z93 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at z8
    exact z42 z8
  have z92 : Q = C (C c) := by
    rw [z34, z8]
  have z112 : q = C (algebraMap k S c) := by
    have h1 : q.map S.val.toRingHom = C (C c) := by
      have h2 := congrArg (q6 k).symm z92
      have h3 : (q6 k).symm (C (C c)) = C (C c) := by
        apply (q6 k).injective
        simp [q7]
      simpa [Q, h3] using h2
    apply Polynomial.map_injective S.val.toRingHom Subtype.val_injective
    rw [h1, Polynomial.map_C]
    rfl
  have z59 : z0 u ∣ m := by
    refine ⟨C (algebraMap k S c⁻¹), ?_⟩
    rw [hq, z112, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ z93, map_one, map_one,
      mul_one]
  have z6 : ∀ n : ℕ, ∀ s : S, s.1.natDegree ≤ n →
      s.1 ∈ Algebra.adjoin k ({u.1} : Set k[X]) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s z120
      have z81 : z0 u ∣ z0 s :=
        dvd_trans z59 (minpoly.isIntegrallyClosed_dvd z24 (z4 s))
      obtain ⟨g, hg⟩ := z81
      have z64 := congrArg (fun p : S[X] => p.coeff 0) hg
      simp only [z0, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_zero,
        Polynomial.mul_coeff_zero] at z64
      have z15 := congrArg Subtype.val z64
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul] at z15
      have z22 : s.1 = C (s.1.coeff 0) + (u.1 - C (u.1.coeff 0)) * (g.coeff 0).1 := by
        change C (s.1.coeff 0) - s.1 = (C (u.1.coeff 0) - u.1) * (g.coeff 0).1 at z15
        linear_combination -z15
      rcases eq_or_ne (g.coeff 0).1 0 with h0 | z2
      · rw [h0, mul_zero, add_zero] at z22
        rw [z22]
        exact Subalgebra.algebraMap_mem _ (s.1.coeff 0)
      · have z12 : (u.1 - C (u.1.coeff 0)).natDegree = d := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact hu_deg
          · simp [hu_deg, z7]
        have z47 : u.1 - C (u.1.coeff 0) ≠ 0 := by
          intro h0
          rw [h0, Polynomial.natDegree_zero] at z12
          omega
        have z21 : ((u.1 - C (u.1.coeff 0)) * (g.coeff 0).1).natDegree =
            d + (g.coeff 0).1.natDegree := by
          rw [Polynomial.natDegree_mul z47 z2, z12]
        have z105 : s.1.natDegree = d + (g.coeff 0).1.natDegree := by
          rw [z22, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
          · exact z21
          · rw [z21]
            have : (C (s.1.coeff 0) : k[X]).natDegree = 0 := Polynomial.natDegree_C _
            omega
        have z83 : (g.coeff 0).1.natDegree < n := by omega
        have z73 : (g.coeff 0).1 ∈ Algebra.adjoin k ({u.1} : Set k[X]) :=
          ih (g.coeff 0).1.natDegree z83 (g.coeff 0) le_rfl
        rw [z22]
        refine Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
          (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl)
            (Subalgebra.algebraMap_mem _ _)) z73)
  have z40 : Function.Surjective (Polynomial.aeval (R := k) u) := by
    intro s
    have z5 := z6 s.1.natDegree s le_rfl
    rw [Algebra.adjoin_singleton_eq_range_aeval] at z5
    obtain ⟨p, hp⟩ := z5
    refine ⟨p, Subtype.ext ?_⟩
    have z61 : (Polynomial.aeval (R := k) u p).1 = Polynomial.aeval (R := k) u.1 p := by
      have := Polynomial.aeval_algHom_apply S.val u p
      exact this.symm
    exact z61.trans hp
  have z28 : Function.Injective (Polynomial.aeval (R := k) u) := by
    intro p₁ p₂ h
    have z61 : Polynomial.aeval (R := k) u.1 p₁ = Polynomial.aeval (R := k) u.1 p₂ := by
      have h1 : Polynomial.aeval (R := k) u.1 p₁ = S.val (Polynomial.aeval (R := k) u p₁) :=
        Polynomial.aeval_algHom_apply S.val u p₁
      have h2 : Polynomial.aeval (R := k) u.1 p₂ = S.val (Polynomial.aeval (R := k) u p₂) :=
        Polynomial.aeval_algHom_apply S.val u p₂
      rw [h1, h2, h]
    have z58 : (p₁ - p₂).comp u.1 = 0 := by
      have z37 : (p₁ - p₂).comp u.1 = Polynomial.aeval (R := k) u.1 (p₁ - p₂) := rfl
      rw [z37, map_sub, z61, sub_self]
    by_contra z2
    have z76 : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr z2
    have z3 := Polynomial.natDegree_comp (p := p₁ - p₂) (q := u.1)
    rw [z58, Polynomial.natDegree_zero, hu_deg] at z3
    have z94 : (p₁ - p₂).natDegree = 0 :=
      (mul_eq_zero.mp z3.symm).resolve_right z7.ne'
    have hC := Polynomial.eq_C_of_natDegree_eq_zero z94
    rw [hC, Polynomial.C_comp] at z58
    exact z76 (hC.trans z58)
  exact ⟨AlgEquiv.ofBijective (Polynomial.aeval (R := k) u) ⟨z28, z40⟩⟩


theorem OMA.solution :
    type_of% @Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one := by
  intro k _ B _ _ _ ⟨e⟩
  have : IsDomain B := q1 e
  have : IsIntegrallyClosed B := q2 e
  by_cases hX : ∃ b₀ : B, e.symm (C b₀) = X
  · obtain ⟨b₀, hb₀⟩ := hX
    exact q5 e b₀ hb₀
  · let ev0 : k[X][X] →ₐ[k] k[X] := (Polynomial.aeval (R := k[X]) (0 : k[X])).restrictScalars k
    let f₀ : B →ₐ[k] k[X] :=
      ev0.comp (e.symm.toAlgHom.comp (Polynomial.CAlgHom (R := k) (A := B)))
    have z1 : Function.Injective f₀ := by
      rw [injective_iff_map_eq_zero]
      intro b hb
      by_contra hb0
      have z14 : e.symm (C b) ≠ 0 := fun h0 =>
        hb0 (Polynomial.C_injective (e.symm.injective (by simpa using h0)))
      have z11 : X ∣ e.symm (C b) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        exact hb
      obtain ⟨g, hg⟩ := z11
      have z15 : g ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hg
        exact z14 hg
      have z18 : C b = e X * e g := by
        have := congrArg e hg
        simpa [map_mul] using this
      have z8 : e X ≠ 0 := fun h0 => by simp at h0
      have z9 : e g ≠ 0 := fun h0 =>
        z15 (e.injective (by simpa using h0))
      have z16 := congrArg Polynomial.natDegree z18
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul z8 z9] at z16
      have z7 : (e X).natDegree = 0 := by omega
      have z13 : e X = C ((e X).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero z7
      exact hX ⟨(e X).coeff 0, by rw [← z13, e.symm_apply_apply]⟩
    let S : Subalgebra k k[X] := f₀.range
    let z0 : B ≃ₐ[k] S := AlgEquiv.ofInjective f₀ z1
    have z10 : IsIntegrallyClosed S := by
      rw [isIntegrallyClosed_iff (FractionRing S)]
      intro x hx
      have z4 : Function.Injective
          ((algebraMap B (FractionRing B)).comp z0.symm.toRingHom) :=
        (IsFractionRing.injective B (FractionRing B)).comp z0.symm.injective
      let j : FractionRing S →+* FractionRing B := IsFractionRing.lift z4
      have z3 : ∀ s : S, j (algebraMap S (FractionRing S) s) =
          algebraMap B (FractionRing B) (z0.symm s) :=
        fun s => IsFractionRing.lift_algebraMap z4 s
      obtain ⟨P, hP_monic, hPx⟩ := hx
      have z2 : (P.map z0.symm.toRingHom).Monic := hP_monic.map _
      have z6 : Polynomial.aeval (j x) (P.map z0.symm.toRingHom) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have z12 : (algebraMap B (FractionRing B)).comp z0.symm.toRingHom =
            j.comp (algebraMap S (FractionRing S)) := by
          ext s
          exact (z3 s).symm
        rw [z12, ← Polynomial.hom_eval₂]
        simpa [Polynomial.aeval_def] using congrArg j hPx
      obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp inferInstance
        ⟨P.map z0.symm.toRingHom, z2, z6⟩
      refine ⟨z0 b, (RingHom.injective j) ?_⟩
      rw [z3, z0.symm_apply_apply, hb]
    have z5 : ∃ u : S, 0 < u.1.natDegree := by
      obtain ⟨b, hb⟩ := q3 e
      refine ⟨z0 b, ?_⟩
      rcases Nat.eq_zero_or_pos (z0 b).1.natDegree with h0 | z17
      · exfalso
        have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
        have hf : f₀ b = f₀ (algebraMap k B ((z0 b).1.coeff 0)) := by
          rw [AlgHom.commutes]
          exact hC
        exact hb ⟨(z0 b).1.coeff 0, (z1 hf).symm⟩
      · exact z17
    have : IsIntegrallyClosed S := z10
    obtain ⟨eS⟩ := q12 S z5
    exact ⟨eS.trans z0.symm⟩
