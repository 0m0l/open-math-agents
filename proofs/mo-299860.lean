import OMAStatements.S_mo_299860

namespace OMA.S_mo_299860

open TensorProduct

noncomputable section

private theorem fiber_length_le_finrank {K B : Type*} [Field K] [Ring B] [Algebra K B]
    [Module.Finite K B] :
    Module.length B B ≤ (Module.finrank K B : ℕ∞) := by
  have h1 : Module.length B B ≤ Module.length K B := by
    unfold Module.length
    rw [← WithBot.coe_le_coe, WithBot.coe_unbot, WithBot.coe_unbot]
    unfold Order.krullDim
    apply iSup_le
    intro s
    exact le_iSup (fun (t : LTSeries (Submodule K B)) => (t.length : WithBot ℕ∞))
      ⟨s.length, fun i => (s i).restrictScalars K, fun i => s.step i⟩
  have h2 : Module.length K B = (Module.finrank K B : ℕ∞) :=
    Module.length_eq_finrank K B
  exact h1.trans_eq h2

private abbrev Poly (k : Type) [Field k] (n d : ℕ) := MvPolynomial (Fin d × Fin n) k

private def polyJ {k : Type} [Field k] (n d : ℕ) (j : Fin n) : Polynomial (Poly k n d) :=
  ∏ i : Fin d, (Polynomial.X - Polynomial.C (MvPolynomial.X (i, j)))

private theorem polyJ_coeff_mem {k : Type} [Field k] (n d : ℕ) (j : Fin n) (m : ℕ) :
    (polyJ n d j).coeff m ∈ Invariants k n d := by
  intro σ
  change (permAction σ).toRingHom ((polyJ n d j).coeff m) = (polyJ n d j).coeff m
  rw [← Polynomial.coeff_map]
  congr 1
  simp only [polyJ, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact Fintype.prod_equiv σ _ _ fun i => by simp [permAction]

private def remJ {k : Type} [Field k] (n d : ℕ) (j : Fin n) (r : ℕ) :
    Polynomial (Poly k n d) :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin d => r ≤ i.1),
    (Polynomial.X - Polynomial.C (MvPolynomial.X (i, j)))

private theorem remJ_monic {k : Type} [Field k] (n d : ℕ) (j : Fin n) (r : ℕ) :
    (remJ (k := k) n d j r).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private theorem remJ_natDegree {k : Type} [Field k] (n d : ℕ) (j : Fin n) (r : ℕ) (hr : r ≤ d) :
    (remJ (k := k) n d j r).natDegree = d - r := by
  unfold remJ
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← Finset.card_range (d - r)]
  refine Finset.card_bij (t := Finset.range (d - r)) (fun (i : Fin d) _ => i.1 - r) ?_ ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ h
    have h₁ := (Finset.mem_filter.mp hi₁).2
    have h₂ := (Finset.mem_filter.mp hi₂).2
    exact Fin.ext (by omega)
  · intro m hm
    have hm' := Finset.mem_range.mp hm
    refine ⟨⟨r + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    dsimp
    omega

private theorem remJ_eval_zero {k : Type} [Field k] (n d : ℕ) (j : Fin n) (r : ℕ) (hr : r < d) :
    (remJ (k := k) n d j r).eval (MvPolynomial.X (⟨r, hr⟩, j)) = 0 := by
  unfold remJ
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨r, hr⟩ : Fin d), le_rfl⟩) (by simp)

private theorem coeff_factor_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Subalgebra R A) (x : A) (hx : x ∈ S) (p q : Polynomial A)
    (hp : ∀ c, p.coeff c ∈ S) (heq : p = (Polynomial.X - Polynomial.C x) * q) :
    ∀ c, q.coeff c ∈ S := by
  have hdown : ∀ (k c : ℕ), q.natDegree + 1 ≤ c + k → q.coeff c ∈ S := by
    intro k
    induction k with
    | zero =>
      intro c hc
      have hlt : q.natDegree < c := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      exact S.zero_mem
    | succ k ih =>
      intro c hc
      have hsucc : q.coeff (c + 1) ∈ S := ih (c + 1) (by omega)
      have hcoeff : p.coeff (c + 1) = q.coeff c - x * q.coeff (c + 1) := by
        rw [heq, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hq : q.coeff c = p.coeff (c + 1) + x * q.coeff (c + 1) := by
        rw [hcoeff, sub_add_cancel]
      rw [hq]
      exact S.add_mem (hp (c + 1)) (S.mul_mem hx hsucc)
  intro c
  exact hdown (q.natDegree + 1) c (by omega)

private theorem remJ_step {k : Type} [Field k] (n d : ℕ) (j : Fin n) (r : ℕ) (hr : r < d) :
    remJ (k := k) n d j r =
      (Polynomial.X - Polynomial.C (MvPolynomial.X (⟨r, hr⟩, j))) * remJ n d j (r + 1) := by
  unfold remJ
  have hins : Finset.univ.filter (fun i : Fin d => r ≤ i.1) =
      insert (⟨r, hr⟩ : Fin d) (Finset.univ.filter (fun i : Fin d => r + 1 ≤ i.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotin : (⟨r, hr⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d => r + 1 ≤ i.1) := by
    intro h
    have h1 := (Finset.mem_filter.mp h).2
    dsimp at h1
    omega
  rw [hins, Finset.prod_insert hnotin]

private theorem remJ_coeff_mem {k : Type} [Field k] (n d : ℕ) (j : Fin n) (r : ℕ) (hr : r ≤ d)
    (S : Subalgebra (Invariants k n d) (Poly k n d))
    (hS : ∀ (m : ℕ) (hm : m < r), MvPolynomial.X (⟨m, hm.trans_le hr⟩, j) ∈ S) (c : ℕ) :
    (remJ (k := k) n d j r).coeff c ∈ S := by
  revert hr hS c
  induction r with
  | zero =>
    intro _ _ c
    have h0 : remJ (k := k) n d j 0 = polyJ n d j := by
      unfold remJ polyJ
      simp
    rw [h0]
    exact S.algebraMap_mem ⟨(polyJ n d j).coeff c, polyJ_coeff_mem n d j c⟩
  | succ r ih =>
    intro hr hS c
    have hprev : ∀ m, (remJ (k := k) n d j r).coeff m ∈ S :=
      ih (Nat.le_of_succ_le hr) (fun m hm => hS m (Nat.lt_succ_of_lt hm))
    exact coeff_factor_mem S (MvPolynomial.X (⟨r, hr⟩, j))
      (hS r (Nat.lt_succ_self r))
      (remJ n d j r) (remJ n d j (r + 1))
      hprev (remJ_step n d j r hr) c

private theorem adjoin_monic_span {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Subalgebra R A) (U : Finset A) (hU : Submodule.span R (U : Set A) = S.toSubmodule)
    (x : A) (q : Polynomial A) (hq_monic : q.Monic) (hm : 0 < q.natDegree)
    (hq_mem : ∀ c, q.coeff c ∈ S) (hq_eval : q.eval x = 0) :
    ∃ U' : Finset A, U'.card ≤ U.card * q.natDegree ∧
      Submodule.span R (U' : Set A) = (S ⊔ Algebra.adjoin R {x}).toSubmodule := by
  classical
  have huS : ∀ u ∈ U, u ∈ S := fun u hu => by
    change u ∈ S.toSubmodule
    rw [← hU]
    exact Submodule.subset_span (Finset.mem_coe.mpr hu)
  let U' : Finset A := U.biUnion fun u => (Finset.range q.natDegree).image fun t => u * x ^ t
  refine ⟨U', ?_, le_antisymm ?_ ?_⟩
  · calc U'.card
        ≤ ∑ u ∈ U, ((Finset.range q.natDegree).image fun t => u * x ^ t).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ U, (Finset.range q.natDegree).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = U.card * q.natDegree := by simp [Finset.card_range]
  · rw [Submodule.span_le]
    intro y hy
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨u, hu, hyu⟩
    rcases Finset.mem_image.mp hyu with ⟨t, _, rfl⟩
    have huS' : u ∈ S ⊔ Algebra.adjoin R {x} :=
      (le_sup_left : S ≤ S ⊔ Algebra.adjoin R {x}) (huS u hu)
    have hxS : x ∈ S ⊔ Algebra.adjoin R {x} :=
      (le_sup_right : Algebra.adjoin R {x} ≤ S ⊔ Algebra.adjoin R {x})
        (Algebra.subset_adjoin (Set.mem_singleton x))
    exact Subalgebra.mul_mem _ huS' (Subalgebra.pow_mem _ hxS t)
  · let M : Submodule R A := Submodule.span R (U' : Set A)
    have hSM : ∀ s ∈ S, ∀ t < q.natDegree, s * x ^ t ∈ M := by
      intro s hs t ht
      have hsU : s ∈ Submodule.span R (U : Set A) := hU.symm ▸ hs
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hsU
      · intro u hu
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨u, hu, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩⟩))
      · simp
      · intro a b _ _ ha hb
        simpa [add_mul] using add_mem ha hb
      · intro r a _ ha
        simpa [smul_mul_assoc] using M.smul_mem r ha
    have hS_sub : S.toSubmodule ≤ M := fun s hs => by
      simpa using hSM s hs 0 hm
    have hmul_x : ∀ a ∈ M, a * x ∈ M := by
      intro a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨u, hu, hyu⟩
        rcases Finset.mem_image.mp hyu with ⟨t, ht, rfl⟩
        have ht' : t < q.natDegree := Finset.mem_range.mp ht
        rw [mul_assoc, ← pow_succ]
        by_cases hlt : t + 1 < q.natDegree
        · exact hSM u (huS u hu) (t + 1) hlt
        · have heq : t + 1 = q.natDegree := by omega
          rw [heq]
          have hpow : x ^ q.natDegree = -∑ c ∈ Finset.range q.natDegree, q.coeff c * x ^ c := by
            have h0 := hq_eval
            rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hq_monic.coeff_natDegree,
              one_mul] at h0
            exact eq_neg_of_add_eq_zero_right h0
          rw [hpow, mul_neg, Finset.mul_sum]
          refine neg_mem (M.sum_mem fun c hc => ?_)
          rw [← mul_assoc]
          exact hSM (u * q.coeff c)
            (S.mul_mem (huS u hu) (hq_mem c))
            c (Finset.mem_range.mp hc)
      · simp
      · intro a b _ _ ha hb
        simpa [add_mul] using add_mem ha hb
      · intro r a _ ha
        simpa [smul_mul_assoc] using M.smul_mem r ha
    have hmul_S : ∀ s ∈ S, ∀ a ∈ M, s * a ∈ M := by
      intro s hs a ha
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨u, hu, hyu⟩
        rcases Finset.mem_image.mp hyu with ⟨t, ht, rfl⟩
        rw [← mul_assoc]
        exact hSM (s * u) (S.mul_mem hs (huS u hu)) t (Finset.mem_range.mp ht)
      · simp
      · intro a b _ _ ha hb
        simpa [mul_add] using add_mem ha hb
      · intro r a _ ha
        simpa [mul_smul_comm] using M.smul_mem r ha
    have hmul_pow : ∀ (k : ℕ) {a : A}, a ∈ M → a * x ^ k ∈ M := by
      intro k
      induction k with
      | zero => intro a ha; simpa using ha
      | succ k ih =>
        intro a ha
        rw [pow_succ, ← mul_assoc]
        exact hmul_x _ (ih ha)
    have hmul_MM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
      intro a ha b hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨u, hu, hyu⟩
        rcases Finset.mem_image.mp hyu with ⟨t, _, rfl⟩
        rw [← mul_assoc, mul_comm a u]
        exact hmul_pow t (hmul_S u (huS u hu) a ha)
      · simp
      · intro b₁ b₂ _ _ hb₁ hb₂
        simpa [mul_add] using add_mem hb₁ hb₂
      · intro r b _ hb'
        simpa [mul_smul_comm] using M.smul_mem r hb'
    let MAlg : Subalgebra R A :=
      { M with
        one_mem' := hS_sub S.one_mem
        mul_mem' := fun ha hb => hmul_MM _ ha _ hb
        algebraMap_mem' := fun r => hS_sub (S.algebraMap_mem r) }
    have hle : S ⊔ Algebra.adjoin R {x} ≤ MAlg := by
      refine sup_le ?_ ?_
      · exact fun s hs => hS_sub hs
      · rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        change x ∈ M
        simpa using hmul_x 1 (hS_sub S.one_mem)
    exact hle

private def stepBound (d t : ℕ) : ℕ :=
  ∏ m ∈ Finset.range t, (d - m % d)

private theorem prod_range_sub_eq_factorial (d : ℕ) :
    ∏ r ∈ Finset.range d, (d - r) = Nat.factorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ, mul_comm]
    refine congrArg ((d + 1) * ·) ?_
    rw [← ih]
    exact Finset.prod_congr rfl fun r _ => by omega

private theorem stepBound_mul (n d : ℕ) :
    stepBound d (n * d) = (Nat.factorial d) ^ n := by
  induction n with
  | zero => simp [stepBound]
  | succ n ih =>
    unfold stepBound at ih ⊢
    rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
    congr 1
    rw [← prod_range_sub_eq_factorial d]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    by_cases hd : d = 0
    · subst hd; simp at hr'
    · rw [mul_comm n d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr']

private theorem span_bound_aux {k : Type} [Field k] (n d : ℕ) (t : ℕ) (ht : t ≤ n * d) :
    ∃ (S : Subalgebra (Invariants k n d) (Poly k n d)) (U : Finset (Poly k n d)),
      U.card ≤ stepBound d t ∧
      Submodule.span (Invariants k n d) (U : Set (Poly k n d)) = S.toSubmodule ∧
      ∀ (j : Fin n) (i : Fin d), j.1 * d + i.1 < t → MvPolynomial.X (i, j) ∈ S := by
  induction t with
  | zero =>
    refine ⟨⊥, {1}, by simp [stepBound], ?_, fun _ _ h => by omega⟩
    ext x
    simp [Submodule.mem_span_singleton, Algebra.mem_bot, Algebra.smul_def]
  | succ t ih =>
    obtain ⟨S, U, hU_card, hU_span, hU_vars⟩ := ih (Nat.le_of_succ_le ht)
    have htd : t < n * d := ht
    have hd_pos : 0 < d := by
      by_contra h0
      have : d = 0 := by omega
      subst this
      simp at htd
    let j : Fin n := ⟨t / d, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let r : ℕ := t % d
    have hr_lt : r < d := Nat.mod_lt t hd_pos
    let x : Poly k n d := MvPolynomial.X (⟨r, hr_lt⟩, j)
    have hcoeff : ∀ c, (remJ (k := k) n d j r).coeff c ∈ S := by
      refine remJ_coeff_mem n d j r hr_lt.le S fun m hm => ?_
      apply hU_vars j ⟨m, hm.trans hr_lt⟩
      change (t / d) * d + m < t
      have hdiv : (t / d) * d + t % d = t := Nat.div_add_mod' t d
      omega
    obtain ⟨U', hU'card, hU'span⟩ := adjoin_monic_span S U hU_span x (remJ n d j r)
      (remJ_monic n d j r)
      (by rw [remJ_natDegree n d j r hr_lt.le]; omega)
      hcoeff
      (remJ_eval_zero n d j r hr_lt)
    refine ⟨S ⊔ Algebra.adjoin (Invariants k n d) {x}, U', ?_, hU'span, ?_⟩
    · rw [remJ_natDegree n d j r hr_lt.le] at hU'card
      have h_step : stepBound d (t + 1) = stepBound d t * (d - r) := by
        simp [stepBound, Finset.prod_range_succ, r]
      rw [h_step]
      exact hU'card.trans (Nat.mul_le_mul_right _ hU_card)
    · intro j' i' hlt
      by_cases hcur : j'.1 * d + i'.1 < t
      · exact (le_sup_left : S ≤ S ⊔ Algebra.adjoin (Invariants k n d) {x}) (hU_vars j' i' hcur)
      · have heq : j'.1 * d + i'.1 = t := by omega
        have hj' : j'.1 = t / d := by
          have hdiv1 : (j'.1 * d + i'.1) / d = t / d := congrArg (· / d) heq
          rw [add_comm, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt i'.2, zero_add] at hdiv1
          exact hdiv1
        have hr' : i'.1 = r := by
          rw [hj'] at heq
          have hdiv : (t / d) * d + r = t := Nat.div_add_mod' t d
          omega
        have hj_eq : j' = j := Fin.ext hj'
        have hi_eq : i' = ⟨r, hr_lt⟩ := Fin.ext hr'
        rw [hj_eq, hi_eq]
        exact (le_sup_right : Algebra.adjoin (Invariants k n d) {x} ≤
            S ⊔ Algebra.adjoin (Invariants k n d) {x})
          (Algebra.subset_adjoin (Set.mem_singleton x))

private theorem invariants_span_top (k : Type) [Field k] (n d : ℕ) :
    ∃ U : Finset (Poly k n d), U.card ≤ (Nat.factorial d) ^ n ∧
      Submodule.span (Invariants k n d) (U : Set (Poly k n d)) = ⊤ := by
  obtain ⟨S, U, hU_card, hU_span, hU_vars⟩ := span_bound_aux (k := k) n d (n * d) le_rfl
  rw [stepBound_mul] at hU_card
  have hStop : S = ⊤ := by
    rw [eq_top_iff]
    intro p _
    refine MvPolynomial.induction_on p ?_ ?_ ?_
    · intro a
      exact S.algebraMap_mem (algebraMap k (Invariants k n d) a)
    · intro p q hp hq
      exact S.add_mem hp hq
    · intro p v hp
      refine S.mul_mem hp (hU_vars v.2 v.1 ?_)
      have hlt : v.2.1 + 1 ≤ n := v.2.2
      calc v.2.1 * d + v.1.1
          < v.2.1 * d + d := Nat.add_lt_add_left v.1.2 _
        _ = (v.2.1 + 1) * d := by ring
        _ ≤ n * d := Nat.mul_le_mul_right d hlt
  rw [hStop, Algebra.top_toSubmodule] at hU_span
  exact ⟨U, hU_card, hU_span⟩

end

end OMA.S_mo_299860

open OMA.S_mo_299860 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_299860.main := by
  classical
  intro k _ n d p
  obtain ⟨U, hU_card, hU_span⟩ := invariants_span_top k n d
  let R := Invariants k n d
  let K := p.asIdeal.ResidueField
  let F := Fiber k n d p
  let UF : Finset F := U.image fun u => (1 : K) ⊗ₜ[R] u
  have hUF_span : Submodule.span K (UF : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine TensorProduct.induction_on z ?_ ?_ ?_
    · exact Submodule.zero_mem _
    · intro c a
      have ha : a ∈ Submodule.span R (U : Set (Poly k n d)) := hU_span ▸ Submodule.mem_top
      revert c
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · intro u hu c
        have hmem : (1 : K) ⊗ₜ[R] u ∈ Submodule.span K (UF : Set F) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
        simpa [TensorProduct.smul_tmul'] using Submodule.smul_mem _ c hmem
      · intro c; simp
      · intro a₁ a₂ _ _ h₁ h₂ c
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ (h₁ c) (h₂ c)
      · intro r a₁ _ h₁ c
        rw [TensorProduct.tmul_smul]
        exact h₁ (r • c)
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  have hfin : Module.Finite K F := ⟨⟨UF, hUF_span⟩⟩
  have hrank : Module.finrank K F ≤ (Nat.factorial d) ^ n := by
    have h1 : Module.finrank K (Submodule.span K (UF : Set F)) ≤ UF.card := by
      simpa using finrank_span_le_card (R := K) (s := (UF : Set F))
    rw [hUF_span, finrank_top] at h1
    exact h1.trans (Finset.card_image_le.trans hU_card)
  have hlen : Module.length F F ≤ ((Nat.factorial d) ^ n : ℕ∞) :=
    fiber_length_le_finrank.trans (by exact_mod_cast hrank)
  exact ⟨hfin, hrank, hlen⟩
