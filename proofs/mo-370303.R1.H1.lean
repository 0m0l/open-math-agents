import OMAReductions.R_mo_370303_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_370303 MvPolynomial
open scoped BigOperators

private lemma exponents {ι : Type*} (m : ι →₀ ℕ) (hm : m.degree = 2) :
    ∃ i j, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  obtain ⟨g, hgm, hg⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
  have hsum : g + (m - g) = m := by
    ext i
    simpa only [Finsupp.add_apply, Finsupp.tsub_apply] using Nat.add_sub_of_le (hgm i)
  have hr : (m - g).degree = 1 := by
    have he := congrArg (fun a : ι →₀ ℕ => a.degree) hsum
    change Finsupp.degree (g + (m - g)) = Finsupp.degree m at he
    rw [map_add, hg, hm] at he
    omega
  have hg' : g ∈ Set.range (fun i : ι => Finsupp.single i (1 : ℕ)) := by
    rw [Finsupp.range_single_one]
    exact hg
  have hr' : m - g ∈ Set.range (fun i : ι => Finsupp.single i (1 : ℕ)) := by
    rw [Finsupp.range_single_one]
    exact hr
  obtain ⟨i, hi⟩ := hg'
  obtain ⟨j, hj⟩ := hr'
  exact ⟨i, j, hsum.symm.trans (congrArg₂ (· + ·) hi.symm hj.symm)⟩

private lemma quadratic_eval {K : Type} [Field K] {n : ℕ} (q : Forms K n)
    (hq : q.IsHomogeneous 2) :
    ∃ Q : QuadraticForm K (Vec K n), ∀ x, Q x = eval x q := by
  classical
  have h : ∀ m : {m // m ∈ q.support},
      ∃ i j, m.val = Finsupp.single i 1 + Finsupp.single j 1 :=
    fun m => exponents _ (by
      rw [Finsupp.degree_eq_weight_one]
      exact hq (MvPolynomial.mem_support_iff.mp m.property))
  choose i j hij using h
  refine ⟨∑ m : {m // m ∈ q.support}, coeff m.val q •
      QuadraticMap.linMulLin (LinearMap.proj (i m)) (LinearMap.proj (j m)), ?_⟩
  intro x
  conv_rhs => rw [q.as_sum, map_sum]
  conv_rhs => rw [← Finset.sum_coe_sort]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    QuadraticMap.linMulLin_apply, LinearMap.proj_apply]
  apply Finset.sum_congr rfl
  intro m _
  have hm : m.val = Finsupp.single (i m) 1 + Finsupp.single (j m) 1 := hij m
  have he : monomial m.val (coeff m.val q) =
      C (coeff m.val q) * X (i m) * X (j m) := by
    conv_lhs => arg 1; rw [hm]
    rw [monomial_add_single, ← C_mul_X_pow_eq_monomial, pow_one, pow_one]
  rw [he]
  simp [mul_assoc]

private lemma quad_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (x y : V) :
    Q (x + y) = Q x + Q y + Q.polarBilin x y := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  ring

private lemma partner {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (hn : 4 ≤ n) (Q : QuadraticForm K (Vec K n)) (u : Vec K n) (hqu : Q u = 0) :
    ∃ v : Vec K n, v ∉ Submodule.span K {u} ∧ Q v = 0 ∧ Q.polarBilin u v = 0 := by
  classical
  let B := Q.polarBilin u
  let S := LinearMap.ker B
  have hdim : 3 ≤ Module.finrank K S := by
    have hsum := B.finrank_range_add_finrank_ker
    have hle : Module.finrank K (LinearMap.range B) ≤ 1 := by
      simpa using (Submodule.finrank_le (LinearMap.range B))
    rw [Module.finrank_fin_fun] at hsum
    change 3 ≤ Module.finrank K (LinearMap.ker B)
    omega
  have huS : u ∈ S := by
    change Q.polarBilin u u = 0
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hqu, smul_zero]
  let u' : S := ⟨u, huS⟩
  have hu'dim : Module.finrank K (Submodule.span K ({u'} : Set S)) ≤ 1 := by
    simpa using (finrank_span_le_card (R := K) ({u'} : Set S))
  obtain ⟨w, hw⟩ := (Submodule.span K ({u'} : Set S)).exists_of_finrank_lt (by omega)
  let T := Submodule.span K ({u', w} : Set S)
  have hTdim : Module.finrank K T ≤ 2 := by
    have hrs : Set.range (![u', w] : Fin 2 → S) = {u', w} := by
      ext x
      simp [eq_comm, or_comm]
    have hh := finrank_range_le_card (R := K) (![u', w] : Fin 2 → S)
    change Module.finrank K (Submodule.span K (Set.range (![u', w] : Fin 2 → S))) ≤
      Fintype.card (Fin 2) at hh
    rw [hrs] at hh
    simpa [T] using hh
  obtain ⟨z, hz⟩ := T.exists_of_finrank_lt (by omega)
  have hnot : ∀ v : S, v ∉ Submodule.span K ({u'} : Set S) →
      (v : Vec K n) ∉ Submodule.span K {u} := by
    intro v hv hvs
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hvs
    exact hv (Submodule.mem_span_singleton.mpr ⟨a, Subtype.ext ha⟩)
  by_cases hwq : Q (w : Vec K n) = 0
  · exact ⟨w, hnot _ (by simpa using hw 1 one_ne_zero), hwq, w.property⟩
  let p : Polynomial K := Polynomial.C (Q (w : Vec K n)) * Polynomial.X ^ 2 +
    Polynomial.C (Q.polarBilin (z : Vec K n) (w : Vec K n)) * Polynomial.X +
    Polynomial.C (Q (z : Vec K n))
  have hp : p.degree ≠ 0 := by
    change (_ : Polynomial K).degree ≠ 0
    rw [show p.degree = 2 from Polynomial.degree_quadratic hwq]
    decide
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hp
  let v : S := z + t • w
  have hv : v ∉ Submodule.span K ({u'} : Set S) := by
    intro hv
    have hvT : v ∈ T := Submodule.span_mono (by simp) hv
    have hwT : w ∈ T := Submodule.subset_span (by simp)
    apply hz 1 one_ne_zero
    simpa [v] using T.sub_mem hvT (T.smul_mem t hwT)
  refine ⟨v, hnot _ hv, ?_, v.property⟩
  change Q ((z : Vec K n) + t • (w : Vec K n)) = 0
  change p.eval t = 0 at ht
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at ht
  rw [quad_add, Q.map_smul, map_smul]
  simp only [smul_eq_mul]
  linear_combination ht

private lemma line_from_pair {K : Type} [Field K] {n : ℕ} (q : Forms K n)
    (Q : QuadraticForm K (Vec K n)) (hQ : ∀ x, Q x = eval x q)
    (u v : Vec K n) (hu : u ≠ 0) (hv : v ∉ Submodule.span K {u})
    (hqu : Q u = 0) (hqv : Q v = 0) (huv : Q.polarBilin u v = 0) :
    ContainsProjectiveLine (Ideal.span {q}) := by
  classical
  let L : Vec K 2 →ₗ[K] Vec K n :=
    { toFun := fun x => x 0 • u + x 1 • v
      map_add' := by intro x y; simp only [Pi.add_apply, add_smul]; abel
      map_smul' := by intro a x; simp [smul_add, smul_smul] }
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change x 0 • u + x 1 • v = 0 at hx
    have hx1 : x 1 = 0 := by
      by_contra hn
      apply hv
      have hmem : x 1 • v ∈ Submodule.span K ({u} : Set (Vec K n)) := by
        refine Submodule.mem_span_singleton.mpr ⟨-x 0, ?_⟩
        rw [neg_smul]
        exact (eq_neg_of_add_eq_zero_right hx).symm
      simpa [smul_smul, hn] using (Submodule.span K {u}).smul_mem (x 1)⁻¹ hmem
    have hx0 : x 0 = 0 := by simpa [hx1, smul_eq_zero, hu] using hx
    funext i
    fin_cases i <;> assumption
  let F : Fin n → Forms K 2 := fun i => C (u i) * X 0 + C (v i) * X 1
  have he : ∀ x : Vec K 2, (fun i => eval x (F i)) = L x := by
    intro x
    funext i
    simp [F, L, mul_comm]
  have hd : ∀ x y : Vec K 2, (fun i => derivAt (F i) x y) = L y := by
    intro x y
    funext i
    simp [F, L, derivAt, Fin.sum_univ_two, pderiv_X, mul_comm]
  refine ⟨1, by decide, F, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((isHomogeneous_X K (0 : Fin 2)).C_mul _).add
      ((isHomogeneous_X K (1 : Fin 2)).C_mul _)
  · intro x hx
    change Cone (Ideal.span {q}) (fun i => eval x (F i))
    rw [he x]
    refine ⟨fun h => hx (hL (h.trans L.map_zero.symm)), ?_⟩
    intro f hf
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hf
    have hqx : Q (L x) = 0 := by
      change Q (x 0 • u + x 1 • v) = 0
      rw [quad_add, Q.map_smul, Q.map_smul, hqu, hqv, LinearMap.map_smul₂, map_smul, huv]
      simp
    rw [map_mul, ← hQ (L x), hqx, zero_mul]
  · intro x y _ _ a h
    change (fun i => eval y (F i)) = a • (fun i => eval x (F i)) at h
    rw [he y, he x, ← L.map_smul] at h
    exact ⟨a, hL h⟩
  · intro x y _ a h
    change (fun i => derivAt (F i) x y) = a • (fun i => eval x (F i)) at h
    rw [hd x y, he x, ← L.map_smul] at h
    exact ⟨a, hL h⟩

theorem OMA.solution : OMA.R_mo_370303_R1.H1 := by
  intro K _ _ n d I hs hn h
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨u, hu, huz⟩ := hs.2.2.1
  obtain ⟨Q, hQ⟩ := quadratic_eval q hq
  have hqu : Q u = 0 := (hQ u).trans (huz q (Ideal.subset_span (Set.mem_singleton q)))
  obtain ⟨v, hv, hqv, huv⟩ := partner hn Q u hqu
  exact line_from_pair q Q hQ u v hu hv hqu hqv huv
