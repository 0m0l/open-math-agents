import OMAStatements.S_mo_371757

open Polynomial OMA.S_mo_371757

namespace OMA.P_mo_371757

lemma scaled_ideal_pow {R : Type*} [CommRing R] (a : R) (J : Ideal R) (n : ℕ) :
    (Ideal.span ({a} : Set R) * J) ^ n = Ideal.span ({a ^ n} : Set R) * J ^ n := by
  rw [mul_pow, Ideal.span_singleton_pow]

lemma scale_coeff {R : Type*} [CommRing R] (a : R) (p : Polynomial R) (n : ℕ) :
    (aeval (C a * X) p).coeff n = p.coeff n * a ^ n := by
  change (p.comp (C a * X)).coeff n = _
  exact comp_C_mul_X_coeff

lemma cartier_scaling {R : Type*} [CommRing R] [IsDomain R] {a : R} (ha : a ≠ 0)
    (J : Ideal R) : CartierScaling a J := by
  let f : reesAlgebra J →ₐ[R] reesAlgebra (Ideal.span ({a} : Set R) * J) :=
    ((aeval (C a * X)).comp (reesAlgebra J).val).codRestrict _ fun p n => by
      change (aeval (C a * X) p.val).coeff n ∈ _
      rw [scale_coeff, scaled_ideal_pow, Ideal.mem_span_singleton_mul]
      exact ⟨p.val.coeff n, p.property n, mul_comm _ _⟩
  have hf (p : reesAlgebra J) (n : ℕ) : (f p).val.coeff n = p.val.coeff n * a ^ n :=
    scale_coeff a p.val n
  have h_inj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    exact mul_right_cancel₀ (pow_ne_zero n ha) ((hf p n).symm.trans
      ((congrArg (fun r => r.val.coeff n) h).trans (hf q n)))
  have h_surj : Function.Surjective f := by
    classical
    intro q
    have h (n : ℕ) : ∃ r ∈ J ^ n, a ^ n * r = q.val.coeff n := by
      have hq := q.property n
      rwa [scaled_ideal_pow, Ideal.mem_span_singleton_mul] at hq
    choose c hc he using h
    let p : reesAlgebra J := ⟨∑ n ∈ q.val.support, monomial n (c n), by
      apply Subalgebra.sum_mem
      intro n _
      exact reesAlgebra.monomial_mem.mpr (hc n)⟩
    refine ⟨p, Subtype.ext (Polynomial.ext fun n => ?_)⟩
    rw [hf]
    change (∑ i ∈ q.val.support, monomial i (c i)).coeff n * a ^ n = _
    simp only [Polynomial.finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    by_cases hn : n ∈ q.val.support
    · simp only [if_pos hn, mul_comm (c n), he]
    · rw [if_neg hn, zero_mul, notMem_support_iff.mp hn]
  exact ⟨AlgEquiv.ofBijective f ⟨h_inj, h_surj⟩, hf⟩

variable {k : Type*} [Field k]

lemma y_ne_zero : y k ≠ 0 := by simp [y]

lemma line_prime : (line k).IsPrime := by
  have hp : Prime (y k) := by
    simpa only [y] using (Polynomial.prime_C_iff.2
      (prime_X : Prime (X : Polynomial k)))
  exact (Ideal.span_singleton_prime y_ne_zero).2 hp

lemma center_generators : center k = Ideal.span {x k * y k, y k ^ 2} := by
  rw [center, line, origin, Ideal.span_insert, Ideal.mul_sup,
    Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    mul_comm (y k) (x k), ← pow_two, ← Ideal.span_insert]

lemma center_radical : (center k).radical = line k := by
  rw [center, Ideal.radical_mul, line_prime.radical, inf_eq_left]
  exact (Ideal.span_le.mpr fun _ h => (Set.mem_singleton_iff.mp h).symm ▸
    Ideal.subset_span (by simp : y k ∈ ({x k, y k} : Set (Plane k)))).trans
    Ideal.le_radical

noncomputable def direction (c : k) : Plane k →+* Polynomial k :=
  evalRingHom (C c * X)

lemma direction_x (c : k) : direction c (x k) = C c * X := by simp [direction, x]

lemma direction_y (c : k) : direction c (y k) = X := by simp [direction, y]

lemma direction_center (c : k) :
    Ideal.map (direction c) (center k) ≤ Ideal.span ({(X : Polynomial k) ^ 2} : Set _) := by
  rw [center, Ideal.map_mul, line, origin, Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_insert_eq, Set.image_singleton, direction_x, direction_y,
    pow_two]
  have h : Ideal.span ({C c * X, X} : Set (Polynomial k)) ≤ Ideal.span {X} := by
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.mem_span_singleton.mpr ⟨C c, mul_comm _ _⟩
    · exact Ideal.mem_span_singleton_self _
  calc
    _ ≤ Ideal.span ({X} : Set (Polynomial k)) * Ideal.span {X} := Ideal.mul_mono_right h
    _ = _ := Ideal.span_singleton_mul_span_singleton _ _

noncomputable def mappedRees (c : k) :
    reesAlgebra (center k) →+* reesAlgebra (Ideal.span ({(X : Polynomial k) ^ 2} : Set _)) :=
  RingHom.codRestrict
    ((mapRingHom (direction c)).comp (reesAlgebra (center k)).val.toRingHom) _ fun p n => by
      change (p.val.map (direction c)).coeff n ∈ _
      rw [coeff_map]
      have h := Ideal.mem_map_of_mem (direction c) (p.property n)
      rw [Ideal.map_pow] at h
      exact pow_le_pow_left' (direction_center c) n h

noncomputable def directionRees (c : k)
    (e : reesAlgebra (⊤ : Ideal (Polynomial k)) ≃ₐ[Polynomial k]
      reesAlgebra (Ideal.span ({(X : Polynomial k) ^ 2} : Set _))) :
    reesAlgebra (center k) →+* Polynomial k :=
  (mapRingHom (evalRingHom (0 : k))).comp
    ((reesAlgebra (⊤ : Ideal (Polynomial k))).val.toRingHom.comp
      (e.symm.toRingEquiv.toRingHom.comp (mappedRees c)))

lemma directionRees_coeff (c : k)
    (e : reesAlgebra (⊤ : Ideal (Polynomial k)) ≃ₐ[Polynomial k]
      reesAlgebra (Ideal.span ({(X : Polynomial k) ^ 2} : Set _)))
    (he : ∀ p n, (e p).val.coeff n = p.val.coeff n * (X : Polynomial k) ^ (2 * n))
    (p : reesAlgebra (center k)) (n : ℕ) :
    (directionRees c e p).coeff n = (direction c (p.val.coeff n)).coeff (2 * n) := by
  let q := e.symm (mappedRees c p)
  have h := he q n
  have hh := congrArg (fun f : Polynomial k => f.coeff (0 + 2 * n)) h
  rw [coeff_mul_X_pow] at hh
  change (q.val.map (evalRingHom (0 : k))).coeff n = _
  rw [coeff_map]
  change (q.val.coeff n).eval 0 = _
  rw [← coeff_zero_eq_eval_zero, ← hh]
  have hq : e q = mappedRees c p := e.apply_symm_apply _
  rw [hq]
  simp only [zero_add]
  change ((p.val.map (direction c)).coeff n).coeff (2 * n) = _
  rw [coeff_map]

noncomputable def degreeOne {R : Type*} [CommRing R] {J : Ideal R} {r : R}
    (hr : r ∈ J) : reesAlgebra J :=
  ⟨monomial 1 r, reesAlgebra.monomial_mem.mpr (by simpa using hr)⟩

lemma kernel_blowup_point (c : k)
    (e : reesAlgebra (⊤ : Ideal (Polynomial k)) ≃ₐ[Polynomial k]
      reesAlgebra (Ideal.span ({(X : Polynomial k) ^ 2} : Set _)))
    (he : ∀ p n, (e p).val.coeff n = p.val.coeff n * (X : Polynomial k) ^ (2 * n)) :
    IsBlowupPoint (RingHom.ker (directionRees c e)) := by
  refine ⟨RingHom.ker_isPrime _, ?_, ?_⟩
  · intro p hp n
    rw [RingHom.mem_ker] at hp ⊢
    apply Polynomial.ext
    intro m
    rw [directionRees_coeff c e he]
    change (direction c ((monomial n (p.val.coeff n)).coeff m)).coeff (2 * m) = _
    by_cases h : n = m
    · subst m
      rw [coeff_monomial, if_pos rfl, ← directionRees_coeff c e he, hp]
    · simp [coeff_monomial, h]
  · have hy : y k * y k ∈ center k :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    refine ⟨degreeOne hy, 1, Nat.one_pos, ?_⟩
    rw [RingHom.mem_ker]
    intro h
    have hh := congrArg (fun f : Polynomial k => f.coeff 1) h
    rw [directionRees_coeff c e he] at hh
    change (direction c ((monomial 1 ((monomial 1 (y k * y k)).coeff 1)).coeff 1)).coeff 2 =
      (0 : Polynomial k).coeff 1 at hh
    simp [direction_y, ← pow_two] at hh

noncomputable def originEval : Plane k →+* k :=
  (evalRingHom (0 : k)).comp (evalRingHom (0 : Polynomial k))

lemma origin_eval_kernel : RingHom.ker (originEval (k := k)) = origin k := by
  apply le_antisymm
  · intro r hr
    have h : (r.coeff 0).coeff 0 = 0 := by
      simpa only [originEval, RingHom.mem_ker, RingHom.comp_apply, coe_evalRingHom,
        ← coeff_zero_eq_eval_zero] using hr
    have hC : C (r.coeff 0) ∈ origin k := by
      apply Ideal.mem_span_pair.mpr
      obtain ⟨a, ha⟩ := X_dvd_iff.mpr h
      refine ⟨0, C a, ?_⟩
      simp [y, ha, mul_comm]
    have hsub : r - C (r.coeff 0) ∈ origin k := by
      apply Ideal.mem_span_pair.mpr
      obtain ⟨b, hb⟩ := X_dvd_iff.mpr
        (by simp : (r - C (r.coeff 0)).coeff 0 = 0)
      refine ⟨b, 0, ?_⟩
      simpa only [zero_mul, add_zero, x, mul_comm b X] using hb.symm
    simpa using (origin k).add_mem hsub hC
  · apply Ideal.span_le.mpr
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> simp [originEval, x, y]

lemma kernel_contraction (c : k)
    (e : reesAlgebra (⊤ : Ideal (Polynomial k)) ≃ₐ[Polynomial k]
      reesAlgebra (Ideal.span ({(X : Polynomial k) ^ 2} : Set _)))
    (he : ∀ p n, (e p).val.coeff n = p.val.coeff n * (X : Polynomial k) ^ (2 * n)) :
    (RingHom.ker (directionRees c e)).comap
      (algebraMap (Plane k) (reesAlgebra (center k))) = origin k := by
  have hconst (r : Plane k) : (direction c r).coeff 0 = originEval r := by
    rw [coeff_zero_eq_eval_zero]
    change (evalRingHom (0 : k)) (r.eval (C c * X)) =
      (evalRingHom (0 : k)) (r.eval 0)
    simp only [← eval₂_at_apply]
    simp
  rw [← origin_eval_kernel]
  ext r
  rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
  constructor
  · intro h
    have hh := congrArg (fun f : Polynomial k => f.coeff 0) h
    rw [directionRees_coeff c e he] at hh
    change (direction c ((C r).coeff 0)).coeff 0 = _ at hh
    simpa [hconst] using hh
  · intro h
    apply Polynomial.ext
    intro n
    rw [directionRees_coeff c e he]
    change (direction c ((C r).coeff n)).coeff (2 * n) = _
    by_cases hn : n = 0
    · subst n
      simpa [hconst] using h
    · simp [coeff_C, hn]

lemma distinct_directions
    (e : reesAlgebra (⊤ : Ideal (Polynomial k)) ≃ₐ[Polynomial k]
      reesAlgebra (Ideal.span ({(X : Polynomial k) ^ 2} : Set _)))
    (he : ∀ p n, (e p).val.coeff n = p.val.coeff n * (X : Polynomial k) ^ (2 * n)) :
    RingHom.ker (directionRees (0 : k) e) ≠ RingHom.ker (directionRees 1 e) := by
  have hxy : y k * x k ∈ center k :=
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  let p := degreeOne hxy
  have hp : p ∈ RingHom.ker (directionRees (0 : k) e) := by
    rw [RingHom.mem_ker]
    apply Polynomial.ext
    intro n
    rw [directionRees_coeff _ e he]
    change (direction 0 ((monomial 1 (y k * x k)).coeff n)).coeff (2 * n) = _
    simp [coeff_monomial, apply_ite, direction_x, direction_y]
  intro h
  rw [h, RingHom.mem_ker] at hp
  have hh := congrArg (fun f : Polynomial k => f.coeff 1) hp
  rw [directionRees_coeff _ e he] at hh
  change (direction 1 ((monomial 1 (y k * x k)).coeff 1)).coeff 2 = _ at hh
  simp [direction_x, direction_y, ← pow_two] at hh

end OMA.P_mo_371757

open OMA.P_mo_371757 in
theorem OMA.solution : type_of% @OMA.S_mo_371757.main := by
  refine ⟨fun _ _ _ _ ha J => cartier_scaling ha J, ?_⟩
  intro k _
  refine ⟨center_generators, center_radical, cartier_scaling y_ne_zero _, ?_⟩
  have h := cartier_scaling (pow_ne_zero 2 (X_ne_zero (R := k))) ⊤
  unfold CartierScaling at h
  rw [Ideal.mul_top] at h
  obtain ⟨e, he⟩ := h
  simp only [← pow_mul] at he
  exact ⟨_, _, kernel_blowup_point 0 e he, kernel_blowup_point 1 e he,
    distinct_directions e he, kernel_contraction 0 e he, kernel_contraction 1 e he⟩
