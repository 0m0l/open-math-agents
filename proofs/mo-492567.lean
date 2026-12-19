import OMAStatements.S_mo_492567

namespace OMA.S_mo_492567

open scoped BigOperators Polynomial

private theorem polynomial_bound {F E : Type} [Field F] [Field E]
    [Algebra (RatFunc F) E] (v : AbsoluteValue E ℝ)
    (hadd : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (hc : ∀ c : F, v (polynomialScalar F E (Polynomial.C c)) ≤ 1)
    (ht : v (polynomialScalar F E Polynomial.X) ≤ 1) (p : F[X]) :
    v (polynomialScalar F E p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (hadd _ _).trans (max_le hp hq)
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, v.map_mul, v.map_pow]
    exact mul_le_one₀ (hc c) (pow_nonneg (v.nonneg _) _) (pow_le_one₀ (v.nonneg _) ht)

private theorem twice_le_two_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k =>
      rw [pow_succ]
      omega

private theorem dimension_bound (q d m l : ℕ) (hq : 2 ≤ q) (hl : 0 < l) :
    (l + 1) * (m * d) ≤ q ^ (l * d * m) := by
  calc
    (l + 1) * (m * d) ≤ (2 * l) * (m * d) := by
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (l * d * m) := by ring
    _ ≤ 2 ^ (l * d * m) := twice_le_two_pow _
    _ ≤ q ^ (l * d * m) := Nat.pow_le_pow_left hq _

set_option maxHeartbeats 1200000 in
private theorem approximation : Approximation := by
  classical
  intro F K Ω _ _ _ _ _ _ _ v hadd hconst ht m n X l a M hM ha hcut hcount
  let P := F[X]
  let B := RatFunc F
  let t : P := Polynomial.X
  let _ : Algebra P K := (polynomialScalar F K).toAlgebra
  let _ : IsScalarTower P B K := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.IsTorsionFree P (Fin m → K) := Module.IsTorsionFree.trans_faithfulSMul P B _
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hqR
  have hinv : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqR
  have hτ (τ : K →ₐ[B] Ω) (p : P) :
      τ (polynomialScalar F K p) = polynomialScalar F Ω p := by
    exact τ.commutes (algebraMap P B p)
  have hsmul (τ : K →ₐ[B] Ω) (p : P) (z : Fin m → K) (i : Fin m) :
      τ ((p • z) i) = polynomialScalar F Ω p * τ (z i) := by
    change τ (polynomialScalar F K p * z i) = _
    rw [map_mul, hτ]
  have hnormal : ∃ c : Fin n × Fin (X + 1) → F, c ≠ 0 ∧
      ∀ (τ : K →ₐ[B] Ω) i,
        v (τ (combination a c i)) ≤ (q : ℝ)⁻¹ ^ (l + 1) * M := by
    by_cases hl : l = 0
    · subst l
      have hX : 0 < X := hcut.resolve_left (by omega)
      have hn : 0 < n := by
        by_contra! h
        have : n = 0 := by omega
        simp [this] at hcount
      let chosen : Fin n × Fin (X + 1) := (⟨0, hn⟩, Fin.last X)
      let c : Fin n × Fin (X + 1) → F := fun j ↦ if j = chosen then 1 else 0
      refine ⟨c, ?_, ?_⟩
      · intro h
        have hh := congrFun h chosen
        simp [c] at hh
      · intro τ i
        have hcomb : combination a c i =
            polynomialScalar F K (t ^ X) * a i chosen.1 := by
          unfold combination
          rw [Finset.sum_eq_single chosen]
          · simp [c, chosen, t]
          · intro j _ hj
            simp [c, hj]
          · simp
        rw [hcomb, map_mul, hτ, map_pow, v.map_mul, v.map_pow, ht]
        have hXpow : (q : ℝ)⁻¹ ^ X ≤ (q : ℝ)⁻¹ := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hX.ne'
          rw [pow_succ]
          exact mul_le_of_le_one_left (by positivity)
            (pow_le_one₀ (by positivity) hinv)
        simpa using mul_le_mul hXpow (ha τ i chosen.1) (v.nonneg _) (by positivity)
    · -- The polynomial span stays bounded at every embedding and has rank at most m times d.
      let L : Submodule P (Fin m → K) := Submodule.span P (Set.range fun j : Fin n ↦ fun i ↦ a i j)
      let col (j : Fin n) : L :=
        ⟨fun i ↦ a i j, Submodule.subset_span (Set.mem_range_self j)⟩
      have : Module.Finite P L := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range _))
      obtain ⟨r, basis⟩ := Module.basisOfFiniteTypeTorsionFree' (R := P) (M := L)
      have hlin : LinearIndependent P (fun k : Fin r ↦ (basis k : Fin m → K)) :=
        basis.linearIndependent.map' L.subtype L.ker_subtype
      have hlinB : LinearIndependent B (fun k : Fin r ↦ (basis k : Fin m → K)) :=
        hlin.localization B (nonZeroDivisors P)
      have hr : r ≤ m * Module.finrank B K := by
        simpa [Module.finrank_pi_fintype, nsmul_eq_mul] using hlinB.fintype_card_le_finrank
      have htrunc : r * (l + 1) < n * (X + 1) := by
        calc
          r * (l + 1) ≤ (l + 1) * (m * Module.finrank B K) := by
            rw [Nat.mul_comm r]
            exact Nat.mul_le_mul_left _ hr
          _ ≤ q ^ (l * Module.finrank B K * m) := dimension_bound q _ m l hq (by omega)
          _ < n * (X + 1) := hcount
      have hL (τ : K →ₐ[B] Ω) (i : Fin m) (z : L) : v (τ (z.val i)) ≤ M := by
        refine Submodule.span_induction (p := fun u _ ↦ v (τ (u i)) ≤ M) ?_ ?_ ?_ ?_ z.property
        · rintro z ⟨j, rfl⟩
          exact ha τ i j
        · simpa using hM
        · intro x y _ _ hx hy
          change v (τ (x i + y i)) ≤ M
          rw [map_add]
          exact (hadd _ _).trans (max_le hx hy)
        · intro p z _ hz
          rw [hsmul, v.map_mul]
          exact (mul_le_of_le_one_left (v.nonneg _)
            (polynomial_bound v hadd hconst (ht.trans_le hinv) p)).trans hz
      let total (c : Fin n × Fin (X + 1) → F) : L :=
        ∑ j : Fin n × Fin (X + 1), (Polynomial.C (c j) * t ^ j.2.val) • col j.1
      -- These coordinates record the finite quotient by the (l + 1)-st power of t.
      let truncate (c : Fin n × Fin (X + 1) → F) (k : Fin r × Fin (l + 1)) : F :=
        (basis.equivFun (total c) k.1).coeff k.2.val
      have hcollision : ¬ Function.Injective truncate := by
        intro hinj
        have hcard := Fintype.card_le_of_injective truncate hinj
        have hd : q ^ (n * (X + 1)) ≤ q ^ (r * (l + 1)) := by
          simpa [Fintype.card_pi, Finset.prod_const, q] using hcard
        exact (not_le_of_gt (pow_lt_pow_right₀ (show 1 < q by omega) htrunc)) hd
      obtain ⟨u, w, huweq, huw⟩ := Function.not_injective_iff.mp hcollision
      have htotal : total (u - w) = total u - total w := by
        unfold total
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [Pi.sub_apply, map_sub, sub_mul]
        exact sub_smul (Polynomial.C (u j) * t ^ j.2.val)
          (Polynomial.C (w j) * t ^ j.2.val) (col j.1)
      have hdvd (k : Fin r) : t ^ (l + 1) ∣ basis.equivFun (total (u - w)) k := by
        apply Polynomial.X_pow_dvd_iff.mpr
        intro s hs
        have h := congrFun huweq (k, ⟨s, hs⟩)
        change (basis.equivFun (total u) k).coeff s =
          (basis.equivFun (total w) k).coeff s at h
        rw [htotal, map_sub, Pi.sub_apply, Polynomial.coeff_sub, h, sub_self]
      choose quot hquot using hdvd
      let z := basis.equivFun.symm quot
      have hz : total (u - w) = t ^ (l + 1) • z := by
        apply basis.equivFun.injective
        funext k
        rw [map_smul, Pi.smul_apply]
        change basis.equivFun (total (u - w)) k =
          t ^ (l + 1) * basis.equivFun (basis.equivFun.symm quot) k
        rw [LinearEquiv.apply_symm_apply]
        exact hquot k
      refine ⟨u - w, sub_ne_zero.mpr huw, ?_⟩
      intro τ i
      have heval (c : Fin n × Fin (X + 1) → F) : combination a c i = (total c).val i := by
        simp only [combination, total, Submodule.coe_sum, Finset.sum_apply]
        rfl
      rw [heval, hz]
      change v (τ ((t ^ (l + 1) • z.val) i)) ≤ _
      rw [hsmul, v.map_mul, map_pow, v.map_pow, ht]
      exact mul_le_mul_of_nonneg_left (hL τ i z) (by positivity)
  obtain ⟨c, hc, hcBound⟩ := hnormal
  refine ⟨c, hc, ?_⟩
  intro τ i
  rw [map_mul, map_pow, map_inv₀, hτ, v.map_mul, v.map_pow, map_inv₀, ht, inv_inv]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hcBound τ i) (pow_nonneg hqpos.le _)

private theorem boundaryFailure : BoundaryFailure := by
  classical
  intro F Ω _ _ _ _ v hconst
  let a : Fin 2 → Fin 2 → RatFunc F := fun i j ↦ if i = j then 1 else 0
  refine ⟨a, ?_, ?_⟩
  · intro τ i j
    by_cases h : i = j <;> simp [a, h, v.map_zero, v.map_one]
  · rintro ⟨c, hc, hbound⟩
    have hex : ∃ i : Fin 2, c (i, 0) ≠ 0 := by
      by_contra! h
      apply hc
      funext j
      obtain ⟨i, k⟩ := j
      have hk : k = 0 := by
        apply Fin.ext
        have hlt := k.isLt
        change k.val = 0
        omega
      simpa [hk] using h i
    obtain ⟨i, hi⟩ := hex
    have hsum : combination (X := 0) a c i =
        polynomialScalar F (RatFunc F) (Polynomial.C (c (i, 0))) := by
      rw [combination, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp [a]
      · intro j _ hne
        simp [a, Ne.symm hne]
      · simp
    have hb := hbound (Algebra.ofId (RatFunc F) Ω) i
    rw [hsum] at hb
    change v (polynomialScalar F Ω (Polynomial.C (c (i, 0)))) ≤ _ at hb
    have hunit : v (polynomialScalar F Ω (Polynomial.C (c (i, 0)))) *
        v (polynomialScalar F Ω (Polynomial.C (c (i, 0))⁻¹)) = 1 := by
      rw [← v.map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hi, map_one, map_one, v.map_one]
    have hlarge : 1 ≤ v (polynomialScalar F Ω (Polynomial.C (c (i, 0)))) :=
      hunit ▸ mul_le_of_le_one_right (v.nonneg _) (hconst _)
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast (Fintype.one_lt_card (α := F))
    exact (not_lt_of_ge (hlarge.trans hb)) (inv_lt_one_of_one_lt₀ hq)

end OMA.S_mo_492567

theorem OMA.solution : type_of% @OMA.S_mo_492567.main :=
  ⟨OMA.S_mo_492567.approximation, OMA.S_mo_492567.boundaryFailure⟩
