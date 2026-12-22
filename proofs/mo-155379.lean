import OMAStatements.S_mo_155379

open OMA.S_mo_155379 MvPolynomial
open scoped BigOperators
namespace OMA

noncomputable abbrev generated (n k : ℕ) : Subalgebra ℂ (Poly n k) :=
  Algebra.adjoin ℂ {p | ∃ d, (monomial d (1 : ℂ)).totalDegree ≤ max n (n.choose 2) ∧ p = orbitSum d}

lemma fixed_iff {n k : ℕ} (p : Poly n k) : p ∈ invariantSubalgebra n k ↔ ∀ g, rowRename g p = p := by rfl

lemma row_comp {n k : ℕ} (g h : alternatingGroup (Fin n)) (p : Poly n k) :
    rowRename g (rowRename h p) = rowRename (g * h) p := by
  simp only [rowRename, rename_rename]
  rfl

noncomputable def average {n k : ℕ} : Poly n k →ₗ[ℂ] Poly n k := by
  classical
  letI := Fintype.ofFinite (alternatingGroup (Fin n))
  exact (Fintype.card (alternatingGroup (Fin n)) : ℂ)⁻¹ • ∑ g : alternatingGroup (Fin n), (rowRename (k := k) g).toLinearMap

lemma avg_apply {n k : ℕ} [F : Fintype (alternatingGroup (Fin n))] (p : Poly n k) :
    average p = (Fintype.card (alternatingGroup (Fin n)) : ℂ)⁻¹ • ∑ g : alternatingGroup (Fin n), rowRename g p := by
  classical
  have hF : F = Fintype.ofFinite (alternatingGroup (Fin n)) := Subsingleton.elim _ _
  cases hF
  simp [average]

lemma avg_fixed {n k : ℕ} {p : Poly n k} (hp : p ∈ invariantSubalgebra n k) : average p = p := by
  classical
  letI := Fintype.ofFinite (alternatingGroup (Fin n))
  have h : (Fintype.card (alternatingGroup (Fin n)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg_apply]
  simp only [(fixed_iff p).mp hp, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ h, one_smul]

lemma avg_row {n k : ℕ} (g : alternatingGroup (Fin n)) (p : Poly n k) : average (rowRename g p) = average p := by
  classical
  letI := Fintype.ofFinite (alternatingGroup (Fin n))
  simp only [avg_apply, row_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h => rowRename h p)

lemma avg_mul {n k : ℕ} {p : Poly n k} (hp : p ∈ invariantSubalgebra n k) (q : Poly n k) :
    average (p * q) = p * average q := by
  classical
  letI := Fintype.ofFinite (alternatingGroup (Fin n))
  simp only [avg_apply, map_mul, (fixed_iff p).mp hp, Finset.mul_sum, Algebra.mul_smul_comm]

lemma orbit_fixed {n k : ℕ} (d : (Fin n × Fin k) →₀ ℕ) : orbitSum d ∈ invariantSubalgebra n k := by
  classical
  rw [fixed_iff]
  intro g
  letI := Fintype.ofFinite (alternatingGroup (Fin n))
  let s := (Finset.univ : Finset (alternatingGroup (Fin n))).image (fun h => rowRename h (monomial d (1 : ℂ)))
  let f : Poly n k → Poly n k := rowRename g
  have he : s.image f = s := by
    dsimp only [s, f]
    rw [Finset.image_image]
    apply Finset.ext
    intro p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, row_comp]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨g * h, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨g⁻¹ * h, by simp⟩
  change rowRename g (∑ p ∈ s, p) = ∑ p ∈ s, p
  calc
    _ = ∑ p ∈ s, f p := map_sum (rowRename g) _ _
    _ = ∑ p ∈ s.image f, p := by
      symm
      apply Finset.sum_image
      intro a _ b _ hab
      change rowRename g a = rowRename g b at hab
      simpa only [row_comp, inv_mul_cancel, show ∀ p : Poly n k, rowRename 1 p = p from fun p => rename_id_apply p] using
        congrArg (rowRename g⁻¹) hab
    _ = _ := by rw [he]

lemma avg_small {n k : ℕ} (d : (Fin n × Fin k) →₀ ℕ) (hd : (monomial d (1 : ℂ)).totalDegree ≤ max n (n.choose 2)) :
    average (monomial d 1) ∈ generated n k := by
  classical
  letI := Fintype.ofFinite (alternatingGroup (Fin n))
  let s := (Finset.univ : Finset (alternatingGroup (Fin n))).image (fun g => rowRename g (monomial d (1 : ℂ)))
  have hs : s.Nonempty := ⟨rowRename 1 (monomial d 1), Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
  have h : (s.card : ℂ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hs' : (∑ p ∈ s, p) = orbitSum d := rfl
  have he : orbitSum d = (s.card : ℂ) • average (monomial d 1) := by
    calc
      orbitSum d = average (orbitSum d) := (avg_fixed (orbit_fixed d)).symm
      _ = ∑ p ∈ s, average p := by rw [← hs', map_sum]
      _ = ∑ _p ∈ s, average (monomial d 1) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hp
        exact avg_row g _
      _ = _ := by simp [Nat.cast_smul_eq_nsmul ℂ]
  have hm : orbitSum d ∈ generated n k := Algebra.subset_adjoin ⟨d, hd, rfl⟩
  have ht := (generated n k).smul_mem hm (s.card : ℂ)⁻¹
  rwa [he, smul_smul, inv_mul_cancel₀ h, one_smul] at ht

noncomputable abbrev Good (n k : ℕ) : Submodule ℂ (Poly n k) := (generated n k).toSubmodule.comap average

lemma of_monomials {n k : ℕ} (p : Poly n k) (h : ∀ d ∈ p.support, monomial d (1 : ℂ) ∈ Good n k) : p ∈ Good n k := by
  suffices (∑ d ∈ p.support, monomial d (coeff d p)) ∈ Good n k by rwa [← as_sum] at this
  apply Submodule.sum_mem
  intro d hd
  simpa only [smul_monomial, smul_eq_mul, mul_one] using (Good n k).smul_mem (coeff d p) (h d hd)

lemma good_small {n k : ℕ} (p : Poly n k) (hp : p.totalDegree ≤ max n (n.choose 2)) : p ∈ Good n k := by
  apply of_monomials
  intro d hd
  apply avg_small
  rw [totalDegree_monomial d one_ne_zero]
  exact (le_totalDegree hd).trans hp

lemma good_mul {n k : ℕ} {p q : Poly n k} (hp : p ∈ invariantSubalgebra n k) (hpg : p ∈ Good n k) (hq : q ∈ Good n k) :
    q * p ∈ Good n k := by
  change average (q * p) ∈ generated n k
  change average p ∈ generated n k at hpg
  rw [mul_comm, avg_mul hp]
  rw [avg_fixed hp] at hpg
  exact (generated n k).mul_mem hpg hq

lemma coeff_in {A : Type*} [AddCommGroup A] [Module ℂ A] (U : Submodule ℂ A) (f : ℕ → A) (N j : ℕ)
    (hj : j < N) (h : ∀ t : ℂ, (∑ i ∈ Finset.range N, t^i • f i) ∈ U) : f j ∈ U := by
  classical
  by_contra hn
  obtain ⟨l, hl, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn (by infer_instance)
  let P : Polynomial ℂ := ∑ i ∈ Finset.range N, Polynomial.monomial i (l (f i))
  have he (t : ℂ) : P.eval t = 0 := by
    have hh : l (∑ i ∈ Finset.range N, t^i • f i) ∈ U.map l := Submodule.mem_map_of_mem (h t)
    rw [hz, Submodule.mem_bot] at hh
    simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using hh
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff j) (Polynomial.zero_of_eval_zero P he)
  apply hl
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hj] using hc

lemma polar {A : Type*} [CommRing A] [Algebra ℂ A] (U V : Submodule ℂ A) (m : ℕ) (q : A)
    (h : ∀ x ∈ V, q * x^m ∈ U) : ∀ p ∈ V^m, q*p ∈ U := by
  induction m generalizing q with
  | zero =>
    have hq : q ∈ U := by simpa using h 0 V.zero_mem
    rw [pow_zero, Submodule.one_eq_span]
    intro p hp
    rw [Submodule.mem_span_singleton] at hp
    obtain ⟨c, rfl⟩ := hp
    simpa [Algebra.mul_smul_comm] using U.smul_mem c hq
  | succ m ih =>
    rw [pow_succ]
    suffices V^m * V ≤ U.comap (LinearMap.mul ℂ A q) from this
    apply Submodule.mul_le.mpr
    intro p hp y hy
    change q * (p*y) ∈ U
    rw [mul_comm p y, ← mul_assoc]
    apply ih (q*y) _ p hp
    intro x hx
    let f (j : ℕ) := q * ((y^j * x^(m+1-j)) * ((m+1).choose j : A))
    have hh (t : ℂ) : (∑ j ∈ Finset.range (m+2), t^j • f j) ∈ U := by
      have ht := h (t • y + x) (V.add_mem (V.smul_mem t hy) hx)
      rw [add_pow, Finset.mul_sum] at ht
      simpa only [f, smul_pow, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] using ht
    have hc := coeff_in U f (m+2) 1 (by omega) hh
    have hn : (↑(m+1) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    have he : f 1 = (↑(m+1) : ℂ) • (q*y*x^m) := by
      simp [f, Algebra.smul_def, mul_assoc, mul_comm]
    rw [he] at hc
    have ht := U.smul_mem ((↑(m+1) : ℂ)⁻¹) hc
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at ht

noncomputable def rowForm {n k : ℕ} (i : Fin n) : (Fin k → ℂ) →ₗ[ℂ] Poly n k where
  toFun c := ∑ j : Fin k, c j • X (i,j)
  map_add' c b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' t c := by simp [Finset.smul_sum, mul_smul]

noncomputable abbrev rowSpace {n : ℕ} (k : ℕ) (i : Fin n) := LinearMap.range (rowForm (k := k) i)

lemma X_row {n k : ℕ} (i : Fin n) (j : Fin k) : X (R := ℂ) (i,j) ∈ rowSpace k i := by
  classical
  refine ⟨fun b => if b = j then 1 else 0, ?_⟩
  simp [rowForm, Finset.sum_ite_eq']

lemma rename_form {n k : ℕ} (g : alternatingGroup (Fin n)) (i : Fin n) (c : Fin k → ℂ) :
    rowRename g (rowForm i c) = rowForm (g.val i) c := by
  simp [rowForm, map_smul, rowRename]

noncomputable def rowProfile {n : ℕ} (k : ℕ) (a : Fin n → ℕ) : Submodule ℂ (Poly n k) :=
  ∏ i : Fin n, (rowSpace k i)^a i

lemma profile_mul {n k : ℕ} (a b : Fin n → ℕ) : rowProfile k (a+b) = rowProfile k a * rowProfile k b := by
  simp only [rowProfile, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma profile_single {n k : ℕ} (i : Fin n) (m : ℕ) : rowProfile k (Pi.single i m) = (rowSpace k i)^m := by
  classical
  unfold rowProfile
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

lemma unit_sub {A : Type*} [CommSemiring A] [Algebra ℂ A] : (1 : A) ∈ (1 : Submodule ℂ A) := Submodule.one_le.mp le_rfl

lemma row_pow {n k : ℕ} (i : Fin n) (x : Poly n k) (hx : x ∈ rowSpace k i) (m : ℕ) : x^m ∈ (rowSpace k i)^m := by
  induction m with
  | zero => simpa only [pow_zero] using (unit_sub : (1 : Poly n k) ∈ (1 : Submodule ℂ (Poly n k)))
  | succ m ih => rw [pow_succ, pow_succ]; exact Submodule.mul_mem_mul ih hx

lemma sub_prod {A ι : Type*} [CommSemiring A] [Algebra ℂ A] (s : Finset ι) (f : ι → A) (V : ι → Submodule ℂ A)
    (h : ∀ i ∈ s, f i ∈ V i) : (∏ i ∈ s, f i) ∈ ∏ i ∈ s, V i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (unit_sub : (1 : A) ∈ (1 : Submodule ℂ A))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma profile_hom {n k : ℕ} (a : Fin n → ℕ) :
    rowProfile k a ≤ homogeneousSubmodule (Fin n × Fin k) ℂ (∑ i, a i) := by
  classical
  have hm (i : Fin n) : rowSpace k i ≤ homogeneousSubmodule (Fin n × Fin k) ℂ 1 := by
    rintro _ ⟨c, rfl⟩
    change (∑ j : Fin k, c j • X (i,j)) ∈ _
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (isHomogeneous_X ℂ (i,j))
  have hp (i : Fin n) (m : ℕ) : (rowSpace k i)^m ≤ homogeneousSubmodule (Fin n × Fin k) ℂ m := by
    induction m with
    | zero => exact Submodule.one_le.mpr (isHomogeneous_one (σ := Fin n × Fin k) (R := ℂ))
    | succ m ih => rw [pow_succ]; exact (mul_le_mul' ih (hm i)).trans (homogeneousSubmodule_mul m 1)
  unfold rowProfile
  let s : Finset (Fin n) := Finset.univ
  change (∏ i ∈ s, (rowSpace k i)^a i) ≤ homogeneousSubmodule (Fin n × Fin k) ℂ (∑ i ∈ s, a i)
  clear_value s
  induction s using Finset.induction_on with
  | empty => simpa using (Submodule.one_le.mpr (isHomogeneous_one (σ := Fin n × Fin k) (R := ℂ)))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (mul_le_mul' (hp i _) ih).trans (homogeneousSubmodule_mul _ _)

lemma profile_monomial {n k : ℕ} (d : (Fin n × Fin k) →₀ ℕ) :
    monomial d (1 : ℂ) ∈ rowProfile k (fun i => ∑ j : Fin k, d (i,j)) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type]
  unfold rowProfile
  apply sub_prod
  intro i _
  rw [← Finset.prod_pow_eq_pow_sum]
  apply sub_prod
  intro j _
  exact row_pow i _ (X_row i j) _

noncomputable def completeRow {n k : ℕ} (c : Fin k → ℂ) (s : Finset (Fin n)) (m : ℕ) : Poly n k :=
  PowerSeries.coeff m (∏ i ∈ s, PowerSeries.mk (fun j => (rowForm i c)^j))

lemma complete_fixed {n k : ℕ} (c : Fin k → ℂ) (m : ℕ) (g : alternatingGroup (Fin n)) :
    rowRename g (completeRow c Finset.univ m) = completeRow c Finset.univ m := by
  unfold completeRow
  change (rowRename g).toRingHom _ = _
  rw [← PowerSeries.coeff_map (rowRename g).toRingHom, map_prod]
  congr 1
  calc
    _ = ∏ i : Fin n, PowerSeries.mk (fun j => (rowForm (g.val i) c)^j) := by
      apply Finset.prod_congr rfl
      intro i hi
      apply PowerSeries.ext
      intro j
      simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_pow]
      change (rowRename g (rowForm i c)) ^ j = _
      rw [rename_form]
    _ = _ := Equiv.prod_comp g.val (fun i => PowerSeries.mk (fun j => (rowForm i c)^j))

lemma complete_terms {n k : ℕ} (c : Fin k → ℂ) (s : Finset (Fin n)) (m : ℕ) :
    completeRow c s m = ∑ a ∈ s.finsuppAntidiag m, ∏ i ∈ s, (rowForm i c) ^ a i := by
  simp [completeRow, PowerSeries.coeff_prod]

lemma complete_insert {n k : ℕ} (c : Fin k → ℂ) {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) (m : ℕ) :
    completeRow c (insert i s) m = ∑ j ∈ Finset.range (m+1), (rowForm i c)^j * completeRow c s (m-j) := by
  simp only [completeRow, Finset.prod_insert hi, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j l => (rowForm i c)^j * completeRow c s l) m

lemma complete_zero {n k : ℕ} (c : Fin k → ℂ) (s : Finset (Fin n)) : completeRow c s 0 = 1 := by
  simp [complete_terms]

lemma tail_remove {n k : ℕ} (c : Fin k → ℂ) {i : Fin n} {s : Finset (Fin n)} (hi : i ∉ s) (m : ℕ) :
    completeRow c s (m+1) = completeRow c (insert i s) (m+1) - rowForm i c * completeRow c (insert i s) m := by
  rw [complete_insert c hi (m+1), complete_insert c hi m, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  have he : (∑ j ∈ Finset.range (m+1), (rowForm i c)^(j+1) * completeRow c s (m+1-(j+1))) =
      ∑ j ∈ Finset.range (m+1), rowForm i c * ((rowForm i c)^j * completeRow c s (m-j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ', mul_assoc, Nat.add_sub_add_right]
  rw [he]
  abel

lemma complete_term_prof {n k : ℕ} (c : Fin k → ℂ) (s : Finset (Fin n)) (m : ℕ)
    {a : Fin n →₀ ℕ} (ha : a ∈ s.finsuppAntidiag m) :
    (∏ i ∈ s, (rowForm i c) ^ a i) ∈ rowProfile k a := by
  have he : (∏ i ∈ s, (rowForm i c) ^ a i) = ∏ i : Fin n, (rowForm i c) ^ a i := by
    apply Finset.prod_subset (Finset.subset_univ s)
    intro i _ hi
    rw [show a i = 0 from Finsupp.notMem_support_iff.mp (fun h => hi ((Finset.mem_finsuppAntidiag.mp ha).2 h)), pow_zero]
  rw [he]
  exact sub_prod _ _ _ (fun i _ => row_pow i _ ⟨c, rfl⟩ _)

lemma complete_good {n k : ℕ} (c : Fin k → ℂ) (m : ℕ) (hm : m ≤ n) : completeRow c Finset.univ m ∈ Good n k := by
  have hhom : completeRow c Finset.univ m ∈ homogeneousSubmodule (Fin n × Fin k) ℂ m := by
    rw [complete_terms]
    apply Submodule.sum_mem
    intro a ha
    rw [← (Finset.mem_finsuppAntidiag.mp ha).1]
    exact profile_hom a (complete_term_prof c _ _ ha)
  exact good_small _ ((IsHomogeneous.totalDegree_le hhom).trans (hm.trans (le_max_left _ _)))

noncomputable def tail (n t : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => t ≤ i.val)

lemma tail_zero (n : ℕ) : tail n 0 = Finset.univ := by simp [tail]

lemma tail_not {n : ℕ} (i : Fin n) : i ∉ tail n (i.val+1) := by simp [tail]

lemma tail_succ {n : ℕ} (i : Fin n) : insert i (tail n (i.val+1)) = tail n i.val := by
  ext j
  simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro (rfl | h) <;> omega
  · intro h
    by_cases he : j.val = i.val
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)

noncomputable def cost {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i, a i * (n-i.val)

lemma cost_add {n : ℕ} (a b : Fin n → ℕ) : cost (a+b) = cost a + cost b := by
  simp [cost, add_mul, Finset.sum_add_distrib]

lemma cost_single {n : ℕ} (i : Fin n) (m : ℕ) : cost (Pi.single i m) = m*(n-i.val) := by
  classical
  unfold cost
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji]
  · simp

lemma deg_single {n : ℕ} (i : Fin n) (m : ℕ) : (∑ j : Fin n, (Pi.single i m : Fin n → ℕ) j) = m := by
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji]
  · simp

lemma antideg {n t m : ℕ} {a : Fin n →₀ ℕ} (ha : a ∈ (tail n t).finsuppAntidiag m) : (∑ i, a i) = m := by
  obtain ⟨he, hs⟩ := Finset.mem_finsuppAntidiag.mp ha
  rw [← he]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => Finsupp.notMem_support_iff.mp (fun h => hj (hs h)))).symm

lemma cost_bound {n t m : ℕ} {a : Fin n →₀ ℕ} (ha : a ∈ (tail n t).finsuppAntidiag m) : cost a ≤ m*(n-t) := by
  rw [← antideg ha, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : a i = 0
  · simp [h]
  · have hs := (Finset.mem_finsuppAntidiag.mp ha).2 (Finsupp.mem_support_iff.mpr h)
    have ht : t ≤ i.val := (Finset.mem_filter.mp hs).2
    exact Nat.mul_le_mul_left _ (by omega)

lemma choose_sum (n : ℕ) : (∑ i : Fin n, (i : ℕ)) = n.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => a)]
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma split_profile {n : ℕ} (a : Fin n → ℕ) (i : Fin n) (m : ℕ) (hm : m ≤ a i) :
    (a - Pi.single i m) + Pi.single i m = a := by
  funext j
  change a j - (Pi.single i m : Fin n → ℕ) j + (Pi.single i m : Fin n → ℕ) j = a j
  apply Nat.sub_add_cancel
  by_cases h : j = i
  · subst j; simpa
  · simp [Pi.single_eq_of_ne h]

lemma cost_less {n m j : ℕ} (i : Fin n) (hj : j < m) : j * (n-i.val) + (m-j) * (n-(i.val+1)) < m*(n-i.val) := by
  have h := Nat.mul_lt_mul_of_pos_left (show n-(i.val+1) < n-i.val by omega) (show 0 < m-j by omega)
  have he : j*(n-i.val) + (m-j)*(n-i.val) = m*(n-i.val) := by rw [← Nat.add_mul, Nat.add_sub_of_le hj.le]
  omega

lemma tail_good {n k : ℕ} (c : Fin k → ℂ) (D : ℕ)
    (hd : ∀ a : Fin n → ℕ, (∑ i, a i) < D → rowProfile k a ≤ Good n k)
    (t m : ℕ) (a : Fin n → ℕ) (q : Poly n k) (hq : q ∈ rowProfile k a)
    (ht : t < m) (hm : m ≤ n) (he : (∑ i, a i) + m = D) : q * completeRow c (tail n t) m ∈ Good n k := by
  induction t generalizing m a q with
  | zero =>
    rw [tail_zero]
    exact good_mul ((fixed_iff _).mpr (complete_fixed c m)) (complete_good c m hm) (hd a (by omega) hq)
  | succ t ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    let i : Fin n := ⟨t, by omega⟩
    have hr : completeRow c (tail n (t+1)) (m+1) = completeRow c (tail n t) (m+1) - rowForm i c * completeRow c (tail n t) m := by
      simpa only [tail_succ i] using tail_remove c (tail_not i) m
    rw [hr, mul_sub, ← mul_assoc]
    apply Submodule.sub_mem
    · exact ih _ a q hq (by omega) hm he
    · have hxi : rowForm i c ∈ rowProfile k (Pi.single i 1) := by
        rw [profile_single, pow_one]
        exact ⟨c, rfl⟩
      have hqi : q * rowForm i c ∈ rowProfile k (a + Pi.single i 1) := by
        rw [profile_mul]
        exact Submodule.mul_mem_mul hq hxi
      exact ih m _ _ hqi (by omega) (by omega) (by
        simp only [Pi.add_apply, Finset.sum_add_distrib, deg_single]
        omega)

set_option maxHeartbeats 800000 in
lemma all_profiles (n k : ℕ) (a : Fin n → ℕ) : rowProfile k a ≤ Good n k := by
  suffices h : ∀ D, ∀ a : Fin n → ℕ, (∑ i, a i) = D → rowProfile k a ≤ Good n k from h _ a rfl
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    have low (b : Fin n → ℕ) (hb : (∑ i, b i) < D) : rowProfile k b ≤ Good n k := ih _ hb b rfl
    suffices h : ∀ C, ∀ a : Fin n → ℕ, cost a = C → (∑ i, a i) = D → rowProfile k a ≤ Good n k from
      fun a ha => h _ a rfl ha
    intro C
    induction C using Nat.strong_induction_on with
    | h C ihC =>
      intro a hC hD
      by_cases hsmall : D ≤ max n (n.choose 2)
      · intro p hp
        exact good_small p ((IsHomogeneous.totalDegree_le (profile_hom a hp)).trans (hD ▸ hsmall))
      have hex : ∃ i : Fin n, i.val < a i := by
        by_contra hn
        push Not at hn
        have hs : (∑ i, a i) ≤ ∑ i : Fin n, i.val := Finset.sum_le_sum (fun i _ => hn i)
        rw [choose_sum n, hD] at hs
        exact hsmall (hs.trans (le_max_right _ _))
      obtain ⟨i, hi⟩ := hex
      let m := i.val + 1
      let b := a - Pi.single i m
      have he : b + Pi.single i m = a := split_profile a i m hi
      have hbD : (∑ l, b l) + m = D := by
        have hh := congrArg (fun v : Fin n → ℕ => ∑ l, v l) he
        simpa only [Pi.add_apply, Finset.sum_add_distrib, deg_single, hD] using hh
      have hbC : cost b + m*(n-i.val) = C := by rw [← cost_single, ← cost_add, he, hC]
      rw [← he, profile_mul, profile_single]
      apply Submodule.mul_le.mpr
      intro q hq p hp
      apply polar (Good n k) (rowSpace k i) m q _ p hp
      rintro _ ⟨c, rfl⟩
      have hh := tail_good c D low i.val m b q hq (by dsimp [m]; omega) (by dsimp [m]; omega) hbD
      rw [← tail_succ i, complete_insert c (tail_not i), Finset.sum_range_succ, Nat.sub_self,
        complete_zero, mul_one, mul_add] at hh
      have hrest : q * (∑ j ∈ Finset.range m, (rowForm i c)^j * completeRow c (tail n (i.val+1)) (m-j)) ∈ Good n k := by
        rw [Finset.mul_sum]
        apply Submodule.sum_mem
        intro j hj
        rw [complete_terms, Finset.mul_sum, Finset.mul_sum]
        apply Submodule.sum_mem
        intro e he'
        let v : Fin n → ℕ := (b + Pi.single i j) + (e : Fin n → ℕ)
        have hji : j < m := Finset.mem_range.mp hj
        have hxj : (rowForm i c)^j ∈ rowProfile k (Pi.single i j) := by
          rw [profile_single]
          exact row_pow i _ ⟨c, rfl⟩ _
        rw [← mul_assoc]
        have hterm : (q * (rowForm i c)^j) * (∏ l ∈ tail n (i.val+1), (rowForm l c)^e l) ∈ rowProfile k v := by
          simp only [v, profile_mul]
          exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hq hxj) (complete_term_prof c _ _ he')
        have hlt : cost v < C := by
          dsimp only [v]
          rw [cost_add, cost_add, cost_single]
          have h1 := cost_less i hji
          have h2 := cost_bound he'
          omega
        have hdeg : (∑ l, v l) = D := by
          simp only [v, Pi.add_apply, Finset.sum_add_distrib, deg_single, antideg he']
          omega
        exact ihC _ hlt _ rfl hdeg hterm
      have hs := (Good n k).sub_mem hh hrest
      rwa [add_sub_cancel_left] at hs

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_155379.main := by
  intro n k
  apply le_antisymm
  · exact Algebra.adjoin_le (by rintro _ ⟨d, _, rfl⟩; exact OMA.orbit_fixed d)
  · intro p hp
    have hg : p ∈ OMA.Good n k := by
      apply OMA.of_monomials
      intro d _
      exact OMA.all_profiles n k _ (OMA.profile_monomial d)
    change OMA.average p ∈ OMA.generated n k at hg
    rwa [OMA.avg_fixed hp] at hg