import OMAReductions.R_arxiv_2606_04014_R1

namespace OMA.P_arxiv_2606_04014_R1_H2

open OMA.S_arxiv_2606_04014 OMA.R_arxiv_2606_04014_R1

/-! ### Section 1: Elementary Milnor number lower bound -/

private def tupleFinset (n N : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range N).filter fun a => ∑ i, a i < N

private theorem mem_tupleFinset {n N : ℕ} {a : Fin n → ℕ} :
    a ∈ tupleFinset n N ↔ ∑ i, a i < N := by
  simp only [tupleFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h

private theorem card_tupleFinset_zero (n : ℕ) : (tupleFinset n 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have := mem_tupleFinset.mp ha
  omega

private theorem card_tupleFinset (n : ℕ) :
    ∀ N : ℕ, 1 ≤ N → (tupleFinset n N).card = Nat.choose (N - 1 + n) n := by
  induction n with
  | zero =>
    intro N hN
    have h1 : tupleFinset 0 N = {Fin.elim0} := by
      ext a
      simp only [mem_tupleFinset, Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun _ => hN⟩
    rw [h1, Finset.card_singleton, Nat.choose_zero_right]
  | succ n ihn =>
    intro N
    induction N with
    | zero => intro h; omega
    | succ N ihN =>
      intro _
      have hdisj : Disjoint
          ((tupleFinset (n + 1) (N + 1)).filter fun a => a 0 = 0)
          ((tupleFinset (n + 1) (N + 1)).filter fun a => a 0 ≠ 0) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : (tupleFinset (n + 1) (N + 1)).filter (fun a => a 0 = 0) ∪
          (tupleFinset (n + 1) (N + 1)).filter (fun a => a 0 ≠ 0) =
          tupleFinset (n + 1) (N + 1) := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hcard0 : ((tupleFinset (n + 1) (N + 1)).filter fun a => a 0 = 0).card =
          (tupleFinset n (N + 1)).card := by
        refine Finset.card_bij (fun a _ => Fin.tail a) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, mem_tupleFinset] at ha
          rw [mem_tupleFinset]
          have hsum := Fin.sum_univ_succ a
          rw [ha.2, zero_add] at hsum
          show ∑ i : Fin n, a i.succ < N + 1
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter] at ha hb
          ext i
          refine Fin.cases ?_ (fun j => congrFun hab j) i
          rw [ha.2, hb.2]
        · intro b hb
          refine ⟨Fin.cons (α := fun _ => ℕ) 0 b, ?_, by ext i; simp [Fin.tail]⟩
          simp only [Finset.mem_filter, mem_tupleFinset, Fin.cons_zero, and_true]
          rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
          simpa [Fin.tail_cons] using mem_tupleFinset.mp hb
      have hcard1 : ((tupleFinset (n + 1) (N + 1)).filter fun a => a 0 ≠ 0).card =
          (tupleFinset (n + 1) N).card := by
        refine Finset.card_bij (fun a _ => Function.update a 0 (a 0 - 1)) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, mem_tupleFinset] at ha
          rw [mem_tupleFinset]
          have hsum1 := Fin.sum_univ_succ a
          have hsum2 := Fin.sum_univ_succ (Function.update a 0 (a 0 - 1))
          simp only [Function.update_self] at hsum2
          have htail : ∑ i : Fin n, Function.update a 0 (a 0 - 1) i.succ = ∑ i : Fin n, a i.succ :=
            Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
          rw [htail] at hsum2
          omega
        · intro a ha b hb hab
          simp only [Finset.mem_filter] at ha hb
          ext i
          by_cases hi : i = 0
          · subst hi
            have h0 := congrFun hab 0
            simp only [Function.update_self] at h0
            omega
          · have h1 := congrFun hab i
            simpa [Function.update_of_ne hi] using h1
        · intro b hb
          refine ⟨Function.update b 0 (b 0 + 1), ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_tupleFinset, Function.update_self]
            refine ⟨?_, Nat.succ_ne_zero _⟩
            have hsum1 := Fin.sum_univ_succ b
            have hsum2 := Fin.sum_univ_succ (Function.update b 0 (b 0 + 1))
            simp only [Function.update_self] at hsum2
            have htail : ∑ i : Fin n, Function.update b 0 (b 0 + 1) i.succ = ∑ i : Fin n, b i.succ :=
              Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
            rw [htail] at hsum2
            have hb' := mem_tupleFinset.mp hb
            omega
          · ext i
            by_cases hi : i = 0
            · subst hi; simp
            · simp [Function.update_of_ne hi]
      rw [hcard0, hcard1, ihn (N + 1) (by omega)]
      cases N with
      | zero =>
        rw [card_tupleFinset_zero, add_zero]
        simp
      | succ N =>
        rw [ihN (by omega)]
        have heq1 : N + 1 + 1 - 1 + n = N + 1 + n := by omega
        have heq2 : N + 1 - 1 + (n + 1) = N + 1 + n := by omega
        have heq3 : N + 1 + 1 - 1 + (n + 1) = (N + 1 + n) + 1 := by omega
        rw [heq1, heq2, heq3, Nat.choose_succ_succ]

private theorem pow_le_factorial_mul_card_tupleFinset {n N : ℕ} (hN : 1 ≤ N) :
    N ^ n ≤ n.factorial * (tupleFinset n N).card := by
  rw [card_tupleFinset n N hN, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range]
  calc N ^ n = ∏ _i ∈ Finset.range n, N := by simp
    _ ≤ ∏ i ∈ Finset.range n, (N - 1 + n - i) := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => ?_
      rw [Finset.mem_range] at hi
      omega

private theorem factorial_mul_card_tupleFinset_le_pow {n N : ℕ} (hN : 1 ≤ N) :
    n.factorial * (tupleFinset n N).card ≤ (N + n) ^ n := by
  rw [card_tupleFinset n N hN, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range]
  calc ∏ i ∈ Finset.range n, (N - 1 + n - i) ≤ ∏ _i ∈ Finset.range n, (N + n) := by
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => ?_
        omega
    _ = (N + n) ^ n := by simp

private theorem coeff_eq_zero_of_mul_order {K : Type} [Field K] {n d₁ d₂ : ℕ}
    {x y : Series K n}
    (hx : ∀ a : Fin n →₀ ℕ, Finsupp.degree a < d₁ → MvPowerSeries.coeff a x = 0)
    (hy : ∀ a : Fin n →₀ ℕ, Finsupp.degree a < d₂ → MvPowerSeries.coeff a y = 0) :
    ∀ a : Fin n →₀ ℕ, Finsupp.degree a < d₁ + d₂ → MvPowerSeries.coeff a (x * y) = 0 := by
  classical
  intro a ha
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun bc hbc => ?_
  have hbc' : bc.1 + bc.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hbc
  have hdeg : Finsupp.degree bc.1 + Finsupp.degree bc.2 = Finsupp.degree a := by
    rw [← map_add, hbc']
  by_cases h1 : Finsupp.degree bc.1 < d₁
  · rw [hx bc.1 h1, zero_mul]
  · rw [hy bc.2 (by omega), mul_zero]

private theorem coeff_eq_zero_of_mem_span_order {K : Type} [Field K] {n D : ℕ}
    {g : Fin n → Series K n}
    (hg : ∀ i (a : Fin n →₀ ℕ), Finsupp.degree a < D → MvPowerSeries.coeff a (g i) = 0) :
    ∀ x ∈ Ideal.span (Set.range g), ∀ a : Fin n →₀ ℕ, Finsupp.degree a < D →
      MvPowerSeries.coeff a x = 0 := by
  intro x hx
  have hx' : x ∈ Submodule.span (Series K n) (Set.range g) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | zero =>
    intro a _
    exact map_zero _
  | add y z _ _ hy hz =>
    intro a ha
    rw [map_add, hy a ha, hz a ha, add_zero]
  | smul r y _ ih =>
    intro a ha
    rw [smul_eq_mul]
    have h0 : ∀ b : Fin n →₀ ℕ, Finsupp.degree b < 0 → MvPowerSeries.coeff b r = 0 :=
      fun _ hb => absurd hb (Nat.not_lt_zero _)
    have hmul := coeff_eq_zero_of_mul_order h0 ih a (by omega)
    exact hmul

private theorem coeff_eq_zero_of_mem_ideal_pow {K : Type} [Field K] {n D : ℕ}
    {g : Fin n → Series K n}
    (hg : ∀ i (a : Fin n →₀ ℕ), Finsupp.degree a < D → MvPowerSeries.coeff a (g i) = 0) :
    ∀ t : ℕ, ∀ x ∈ (Ideal.span (Set.range g)) ^ t, ∀ a : Fin n →₀ ℕ,
      Finsupp.degree a < D * t → MvPowerSeries.coeff a x = 0 := by
  intro t
  induction t with
  | zero =>
    intro _ _ _ ha
    simp at ha
  | succ t ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz a ha
      have h1 := coeff_eq_zero_of_mul_order (ih y hy)
        (coeff_eq_zero_of_mem_span_order hg z hz) a
      have heq : D * t + D = D * (t + 1) := by ring
      rw [heq] at h1
      exact h1 ha
    · intro y z hy hz a ha
      rw [map_add, hy a ha, hz a ha, add_zero]

private theorem ideal_pow_span_monomials {K : Type} [Field K] {n : ℕ}
    (g : Fin n → Series K n) :
    ∀ t : ℕ, (Ideal.span (Set.range g)) ^ t =
      Ideal.span (Set.image (fun a : Fin n → ℕ => ∏ i : Fin n, g i ^ a i)
        {a : Fin n → ℕ | ∑ i, a i = t}) := by
  classical
  intro t
  induction t with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    refine le_antisymm ?_ le_top
    rw [top_le_iff, Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ t ih =>
    rw [pow_succ, ih, Ideal.span_mul_span']
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      refine Ideal.subset_span ⟨Function.update a j (a j + 1), ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq] at ha ⊢
        have h1 : ∑ i : Fin n, Function.update a j (a j + 1) i = (∑ i : Fin n, a i) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
          have h2 : ∑ i ∈ Finset.univ.erase j, Function.update a j (a j + 1) i =
              ∑ i ∈ Finset.univ.erase j, a i :=
            Finset.sum_congr rfl fun i hi =>
              Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [h2]
          omega
        rw [h1, ha]
      · dsimp only
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, pow_succ]
        have h2 : ∏ i ∈ Finset.univ.erase j, g i ^ Function.update a j (a j + 1) i =
            ∏ i ∈ Finset.univ.erase j, g i ^ a i :=
          Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [h2]
        ring
    · rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_ofPred_eq] at ha
      have hex : ∃ j : Fin n, 0 < a j := by
        by_contra hcon
        push Not at hcon
        have h0 : ∑ i : Fin n, a i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (hcon i)
        omega
      obtain ⟨j, hj⟩ := hex
      let a' := Function.update a j (a j - 1)
      have ha' : ∑ i : Fin n, a' i = t := by
        have h1 : ∑ i : Fin n, a' i + 1 = ∑ i : Fin n, a i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ (fun i => a i) (Finset.mem_univ j)]
          simp only [a', Function.update_self]
          have h2 : ∑ i ∈ Finset.univ.erase j, Function.update a j (a j - 1) i =
              ∑ i ∈ Finset.univ.erase j, a i :=
            Finset.sum_congr rfl fun i hi =>
              Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [h2]
          omega
        omega
      have hprod : (∏ i : Fin n, g i ^ a' i) * g j = ∏ i : Fin n, g i ^ a i := by
        rw [← Finset.mul_prod_erase _ (fun i => g i ^ a' i) (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ (fun i => g i ^ a i) (Finset.mem_univ j)]
        simp only [a', Function.update_self]
        have h2 : ∏ i ∈ Finset.univ.erase j, g i ^ Function.update a j (a j - 1) i =
            ∏ i ∈ Finset.univ.erase j, g i ^ a i :=
          Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [h2]
        have hpow : g j ^ (a j - 1) * g j = g j ^ a j := by
          rw [← pow_succ, Nat.sub_add_cancel hj]
        calc g j ^ (a j - 1) * (∏ i ∈ Finset.univ.erase j, g i ^ a i) * g j
            = (g j ^ (a j - 1) * g j) * ∏ i ∈ Finset.univ.erase j, g i ^ a i := by ring
          _ = g j ^ a j * ∏ i ∈ Finset.univ.erase j, g i ^ a i := by rw [hpow]
      dsimp only
      rw [← hprod]
      exact Ideal.subset_span ⟨_, ⟨a', ha', rfl⟩, _, ⟨j, rfl⟩, rfl⟩

private theorem exists_mod_ideal_pow_span {K : Type} [Field K] {n : ℕ}
    {g : Fin n → Series K n} {μ : ℕ} (s : Fin μ → Series K n)
    (hs : ∀ x : Series K n, ∃ c : Fin μ → K,
      x - ∑ k : Fin μ, MvPowerSeries.C (c k) * s k ∈ Ideal.span (Set.range g)) :
    ∀ t : ℕ, ∀ x : Series K n,
      ∃ c : (Fin n → ℕ) → Fin μ → K,
        x - ∑ a ∈ tupleFinset n t, ∑ k : Fin μ,
          MvPowerSeries.C (c a k) * s k * ∏ i : Fin n, g i ^ a i ∈
          (Ideal.span (Set.range g)) ^ t := by
  classical
  intro t
  induction t with
  | zero =>
    intro x
    refine ⟨fun _ _ => 0, ?_⟩
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  | succ t ih =>
    intro x
    obtain ⟨c₀, hc₀⟩ := ih x
    set r := x - ∑ a ∈ tupleFinset n t, ∑ k : Fin μ,
      MvPowerSeries.C (c₀ a k) * s k * ∏ i : Fin n, g i ^ a i
    have hr : r ∈ (Ideal.span (Set.range g)) ^ t := hc₀
    rw [ideal_pow_span_monomials] at hr
    set S := (tupleFinset n (t + 1)).filter (fun a => ∑ i, a i = t)
    have hfin_eq : (Set.image (fun a : Fin n → ℕ => ∏ i : Fin n, g i ^ a i)
        {a : Fin n → ℕ | ∑ i, a i = t}) =
        Set.range (fun a : S => ∏ i : Fin n, g i ^ (a : Fin n → ℕ) i) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists,
        S, Finset.mem_filter, mem_tupleFinset]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ⟨by omega, ha⟩, rfl⟩
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
    rw [hfin_eq, Ideal.mem_span_range_iff_exists_fun] at hr
    obtain ⟨q, hq⟩ := hr
    choose d hd using fun a : S => hs (q a)
    let c₁ : (Fin n → ℕ) → Fin μ → K := fun a k =>
      if a ∈ tupleFinset n t then c₀ a k
      else if h2 : a ∈ S then d ⟨a, h2⟩ k
      else 0
    refine ⟨c₁, ?_⟩
    have hdisj : Disjoint (tupleFinset n t) S := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := mem_tupleFinset.mp ha1
      have h2 := (Finset.mem_filter.mp ha2).2
      omega
    have hunion : tupleFinset n t ∪ S = tupleFinset n (t + 1) := by
      ext a
      simp only [Finset.mem_union, S, Finset.mem_filter, mem_tupleFinset]
      omega
    have hsplit : ∑ a ∈ tupleFinset n (t + 1), ∑ k : Fin μ,
        MvPowerSeries.C (c₁ a k) * s k * ∏ i : Fin n, g i ^ a i =
        (∑ a ∈ tupleFinset n t, ∑ k : Fin μ,
          MvPowerSeries.C (c₀ a k) * s k * ∏ i : Fin n, g i ^ a i) +
        (∑ a : S, ∑ k : Fin μ,
          MvPowerSeries.C (d a k) * s k * ∏ i : Fin n, g i ^ (a : Fin n → ℕ) i) := by
      rw [← hunion, Finset.sum_union hdisj]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun a ha => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [c₁, if_pos ha]
      · rw [← Finset.sum_attach S (fun a => ∑ k : Fin μ,
            MvPowerSeries.C (c₁ a k) * s k * ∏ i : Fin n, g i ^ a i)]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : (a : Fin n → ℕ) ∉ tupleFinset n t :=
          Finset.disjoint_right.mp hdisj a.2
        simp only [c₁, if_neg hnot, dif_pos a.2]
    rw [hsplit]
    have hr' : r = ∑ a : S, q a * ∏ i : Fin n, g i ^ (a : Fin n → ℕ) i := hq.symm
    have hdiff : x - ((∑ a ∈ tupleFinset n t, ∑ k : Fin μ,
        MvPowerSeries.C (c₀ a k) * s k * ∏ i : Fin n, g i ^ a i) +
        ∑ a : S, ∑ k : Fin μ,
          MvPowerSeries.C (d a k) * s k * ∏ i : Fin n, g i ^ (a : Fin n → ℕ) i) =
        ∑ a : S, (q a - ∑ k : Fin μ, MvPowerSeries.C (d a k) * s k) *
          ∏ i : Fin n, g i ^ (a : Fin n → ℕ) i := by
      have h1 : x - ((∑ a ∈ tupleFinset n t, ∑ k : Fin μ,
          MvPowerSeries.C (c₀ a k) * s k * ∏ i : Fin n, g i ^ a i) +
          ∑ a : S, ∑ k : Fin μ,
            MvPowerSeries.C (d a k) * s k * ∏ i : Fin n, g i ^ (a : Fin n → ℕ) i) =
          r - ∑ a : S, ∑ k : Fin μ,
            MvPowerSeries.C (d a k) * s k * ∏ i : Fin n, g i ^ (a : Fin n → ℕ) i :=
        (sub_sub _ _ _).symm
      rw [h1, hr', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, ← sub_mul]
    rw [hdiff, pow_succ']
    refine Ideal.sum_mem _ fun a _ => Ideal.mul_mem_mul (hd a) ?_
    rw [ideal_pow_span_monomials]
    exact Ideal.subset_span ⟨(a : Fin n → ℕ), (Finset.mem_filter.mp a.2).2, rfl⟩

private theorem exists_lift_basis {K : Type} [Field K] {n : ℕ} (I : Ideal (Series K n))
    (hfin : Module.Finite K (Series K n ⧸ I)) :
    ∃ s : Fin (Module.finrank K (Series K n ⧸ I)) → Series K n,
      ∀ x : Series K n, ∃ c : Fin (Module.finrank K (Series K n ⧸ I)) → K,
        x - ∑ k, MvPowerSeries.C (c k) * s k ∈ I := by
  classical
  have : Module.Finite K (Series K n ⧸ I) := hfin
  let b := Module.finBasis K (Series K n ⧸ I)
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  choose s hs using fun k => hsurj (b k)
  refine ⟨s, fun x => ?_⟩
  refine ⟨fun k => b.repr (Ideal.Quotient.mk I x) k, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
  have h1 : Ideal.Quotient.mk I x = ∑ k, b.repr (Ideal.Quotient.mk I x) k • b k :=
    (b.sum_repr (Ideal.Quotient.mk I x)).symm
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hs k, ← Ideal.Quotient.mkₐ_eq_mk K I, ← MvPowerSeries.smul_eq_C_mul, map_smul]
  rw [Ideal.Quotient.mkₐ_eq_mk, ← h1]

private theorem pow_le_finrank_of_order {K : Type} [Field K] {n D : ℕ} (hD : 1 ≤ D)
    {g : Fin n → Series K n}
    (hg : ∀ i (a : Fin n →₀ ℕ), Finsupp.degree a < D → MvPowerSeries.coeff a (g i) = 0)
    (hfin : Module.Finite K (Series K n ⧸ Ideal.span (Set.range g))) :
    D ^ n ≤ Module.finrank K (Series K n ⧸ Ideal.span (Set.range g)) := by
  classical
  set I := Ideal.span (Set.range g)
  set μ := Module.finrank K (Series K n ⧸ I)
  obtain ⟨s, hs⟩ := exists_lift_basis I hfin
  have hbound : ∀ t : ℕ, 1 ≤ t →
      (tupleFinset n (D * t)).card ≤ μ * (tupleFinset n t).card := by
    intro t ht
    -- Spanning family of `Series K n ⧸ I ^ t` of size `μ * (tupleFinset n t).card`
    let gen : tupleFinset n t × Fin μ → Series K n ⧸ I ^ t := fun ak =>
      Ideal.Quotient.mkₐ K (I ^ t) (s ak.2 * ∏ i : Fin n, g i ^ (ak.1 : Fin n → ℕ) i)
    have hspan : Submodule.span K (Set.range gen) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := exists_mod_ideal_pow_span s hs t x
      have heq : Ideal.Quotient.mk (I ^ t) x =
          ∑ a : tupleFinset n t, ∑ k : Fin μ, c (a : Fin n → ℕ) k • gen (a, k) := by
        rw [← sub_eq_zero]
        have hsum : ∑ a : tupleFinset n t, ∑ k : Fin μ, c (a : Fin n → ℕ) k • gen (a, k) =
            Ideal.Quotient.mk (I ^ t) (∑ a ∈ tupleFinset n t, ∑ k : Fin μ,
              MvPowerSeries.C (c a k) * s k * ∏ i : Fin n, g i ^ a i) := by
          rw [map_sum, ← Finset.sum_coe_sort (tupleFinset n t)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [gen, ← Ideal.Quotient.mkₐ_eq_mk K (I ^ t),
            ← MvPowerSeries.smul_eq_C_mul, smul_mul_assoc, map_smul]
        rw [hsum, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hc
      rw [heq]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, k), rfl⟩)
    have hfin_t : Module.Finite K (Series K n ⧸ I ^ t) :=
      Module.Finite.of_fg_top (by rw [← hspan]; exact Submodule.fg_span (Set.finite_range gen))
    have hupper : Module.finrank K (Series K n ⧸ I ^ t) ≤ μ * (tupleFinset n t).card := by
      have h1 := finrank_span_le_card (R := K) (Set.range gen)
      rw [hspan, finrank_top] at h1
      have h2 : (Set.range gen).toFinset.card ≤ Fintype.card (tupleFinset n t × Fin μ) := by
        calc (Set.range gen).toFinset.card
            = (Finset.univ.image gen).card := by
              congr 1; ext z; simp
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = Fintype.card (tupleFinset n t × Fin μ) := rfl
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm] at h2
      exact le_trans h1 h2
    -- Linearly independent family of monomials of size `(tupleFinset n (D * t)).card`
    have hli : LinearIndependent K (fun b : tupleFinset n (D * t) =>
        Ideal.Quotient.mkₐ K (I ^ t)
          (MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (b : Fin n → ℕ)) (1 : K))) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc b₀
      have hc' : Ideal.Quotient.mkₐ K (I ^ t) (∑ b : tupleFinset n (D * t), c b •
          MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (b : Fin n → ℕ)) (1 : K)) = 0 := by
        rw [map_sum, ← hc]
        exact Finset.sum_congr rfl fun b _ => map_smul _ _ _
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hc'
      have hdeg : Finsupp.degree (Finsupp.equivFunOnFinite.symm (b₀ : Fin n → ℕ)) < D * t := by
        rw [Finsupp.degree_eq_sum]
        exact mem_tupleFinset.mp b₀.2
      have h0 := coeff_eq_zero_of_mem_ideal_pow hg t _ hc' _ hdeg
      rw [map_sum, Finset.sum_eq_single b₀] at h0
      · rw [map_smul, MvPowerSeries.coeff_monomial, if_pos rfl, smul_eq_mul, mul_one] at h0
        exact h0
      · intro b _ hne
        rw [map_smul, MvPowerSeries.coeff_monomial, if_neg, smul_zero]
        intro heq
        apply hne
        exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq.symm)
      · intro H
        exact absurd (Finset.mem_univ _) H
    have hlower : (tupleFinset n (D * t)).card ≤ Module.finrank K (Series K n ⧸ I ^ t) := by
      have : Module.Finite K (Series K n ⧸ I ^ t) := hfin_t
      simpa using hli.fintype_card_le_finrank
    exact le_trans hlower hupper
  -- Compare `(D * t) ^ n ≤ μ * (t + n) ^ n` for all `t ≥ 1`
  by_contra hlt
  push Not at hlt
  have hlt1 : μ + 1 ≤ D ^ n := hlt
  have hpoly : ∀ t : ℕ, 1 ≤ t → (D * t) ^ n ≤ μ * (t + n) ^ n := by
    intro t ht
    have hDt : 1 ≤ D * t := Nat.mul_le_mul hD ht
    have h1 := pow_le_factorial_mul_card_tupleFinset (n := n) hDt
    have h2 := Nat.mul_le_mul_left n.factorial (hbound t ht)
    have h3 := Nat.mul_le_mul_left μ (factorial_mul_card_tupleFinset_le_pow (n := n) ht)
    calc (D * t) ^ n ≤ n.factorial * (tupleFinset n (D * t)).card := h1
      _ ≤ n.factorial * (μ * (tupleFinset n t).card) := h2
      _ = μ * (n.factorial * (tupleFinset n t).card) := by ring
      _ ≤ μ * (t + n) ^ n := h3
  -- Take real limit: for large `t`, `((t + n) / t)^n < (μ + 1) / μ`
  by_cases hμ0 : μ = 0
  · have h0 := hpoly 1 le_rfl
    rw [hμ0, zero_mul, mul_one] at h0
    have hpos : 0 < D ^ n := pow_pos (by omega) n
    omega
  · have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hμ0
    have hratio : (1 : ℝ) < ((μ : ℝ) + 1) / (μ : ℝ) := by
      rw [one_lt_div hμpos]
      linarith
    have htend : Filter.Tendsto (fun t : ℕ => ((t : ℝ) + (n : ℝ)) / (t : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun t : ℕ => (1 : ℝ) + (n : ℝ) / (t : ℝ))
          Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht)
      field_simp [htR]
    have htend_pow : Filter.Tendsto (fun t : ℕ => (((t : ℝ) + (n : ℝ)) / (t : ℝ)) ^ n)
        Filter.atTop (nhds 1) := by
      simpa using htend.pow n
    have hev := (htend_pow.eventually (Iio_mem_nhds hratio)).and (Filter.eventually_ge_atTop 1)
    obtain ⟨t, ht1, ht2⟩ := hev.exists
    have hpt : (D * t) ^ n ≤ μ * (t + n) ^ n := hpoly t ht2
    have hpt2 : (μ + 1) * t ^ n ≤ μ * (t + n) ^ n := by
      calc (μ + 1) * t ^ n ≤ D ^ n * t ^ n := Nat.mul_le_mul_right _ hlt1
        _ = (D * t) ^ n := by rw [mul_pow]
        _ ≤ μ * (t + n) ^ n := hpt
    have hptR : ((μ : ℝ) + 1) * (t : ℝ) ^ n ≤ (μ : ℝ) * ((t : ℝ) + (n : ℝ)) ^ n := by
      exact_mod_cast hpt2
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hdiv : ((μ : ℝ) + 1) / (μ : ℝ) ≤ (((t : ℝ) + (n : ℝ)) / (t : ℝ)) ^ n := by
      rw [div_pow, div_le_div_iff₀ hμpos (pow_pos htpos n)]
      linarith
    exact not_lt.mpr hdiv ht1

private theorem prod_le_finrank_of_order {K : Type} [Field K] {n : ℕ}
    {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i)
    {g : Fin n → Series K n}
    (hg : ∀ i (a : Fin n →₀ ℕ), Finsupp.degree a < d i → MvPowerSeries.coeff a (g i) = 0)
    (hfin : Module.Finite K (Series K n ⧸ Ideal.span (Set.range g))) :
    ∏ i : Fin n, d i ≤ Module.finrank K (Series K n ⧸ Ideal.span (Set.range g)) := by
  classical
  set I := Ideal.span (Set.range g)
  set μ := Module.finrank K (Series K n ⧸ I)
  set D := ∏ i : Fin n, d i
  have hDpos : 1 ≤ D := Finset.one_le_prod' fun i _ => hd i
  let q : Fin n → ℕ := fun i => D / d i
  have hdq : ∀ i, d i * q i = D := fun i =>
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  let h : Fin n → Series K n := fun i => g i ^ q i
  set J := Ideal.span (Set.range h)
  -- Each `h i` has order `≥ D`
  have hh : ∀ i (a : Fin n →₀ ℕ), Finsupp.degree a < D → MvPowerSeries.coeff a (h i) = 0 := by
    intro i
    have hpow : ∀ k : ℕ, ∀ a : Fin n →₀ ℕ, Finsupp.degree a < d i * k →
        MvPowerSeries.coeff a (g i ^ k) = 0 := by
      intro k
      induction k with
      | zero => intro _ ha; simp at ha
      | succ k ih =>
        intro a ha
        rw [pow_succ]
        have h1 := coeff_eq_zero_of_mul_order ih (hg i) a
        have heq : d i * k + d i = d i * (k + 1) := by ring
        rw [heq] at h1
        exact h1 ha
    intro a ha
    rw [← hdq i] at ha
    exact hpow (q i) a ha
  by_cases hn0 : n = 0
  · subst hn0
    have hD1 : D = 1 := by simp [D]
    rw [hD1]
    have hIbot : I = ⊥ := by
      simp [I, Set.range_eq_empty]
    have h1 : (1 : Series K 0 ⧸ I) ≠ 0 := by
      rw [hIbot]
      intro h0
      have h0' := Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [Ideal.mem_bot] at h0'
      exact one_ne_zero h0'
    have hpos : 0 < Module.finrank K (Series K 0 ⧸ I) :=
      Module.finrank_pos_iff.mpr ⟨⟨1, 0, h1⟩⟩
    exact hpos
  · -- `I ^ (∑ i, q i) ≤ J`
    set N := ∑ i : Fin n, q i
    have hqpos_each : ∀ i, 1 ≤ q i := fun i => by
      have := hdq i
      by_contra hcon
      have hq0 : q i = 0 := by omega
      rw [hq0, mul_zero] at this
      omega
    have hNpos : 1 ≤ N := by
      have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      exact le_trans (hqpos_each i0)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
    have hINJ : I ^ N ≤ J := by
      rw [ideal_pow_span_monomials, Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_ofPred_eq] at ha
      have hex : ∃ i : Fin n, q i ≤ a i := by
        by_contra hcon
        push Not at hcon
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
        have hlt : ∑ i : Fin n, a i < ∑ i : Fin n, q i :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ => hcon i
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      have hsplit : ∏ i : Fin n, g i ^ a i =
          (g i₀ ^ (a i₀ - q i₀) * ∏ i ∈ Finset.univ.erase i₀, g i ^ a i) * h i₀ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        simp only [h]
        have hpow : g i₀ ^ (a i₀ - q i₀) * g i₀ ^ q i₀ = g i₀ ^ a i₀ := by
          rw [← pow_add, Nat.sub_add_cancel hi₀]
        calc g i₀ ^ a i₀ * ∏ i ∈ Finset.univ.erase i₀, g i ^ a i
            = (g i₀ ^ (a i₀ - q i₀) * g i₀ ^ q i₀) * ∏ i ∈ Finset.univ.erase i₀, g i ^ a i := by
              rw [hpow]
          _ = (g i₀ ^ (a i₀ - q i₀) * ∏ i ∈ Finset.univ.erase i₀, g i ^ a i) * g i₀ ^ q i₀ := by
              ring
      dsimp only
      rw [hsplit]
      exact Ideal.mul_mem_left J _ (Ideal.subset_span ⟨i₀, rfl⟩)
    -- Spanning family of `Series K n ⧸ J` of size `(∏ i, q i) * μ`
    obtain ⟨s, hs⟩ := exists_lift_basis I hfin
    let box := Fintype.piFinset fun i : Fin n => Finset.range (q i)
    let gen : box × Fin μ → Series K n ⧸ J := fun ak =>
      Ideal.Quotient.mkₐ K J (s ak.2 * ∏ i : Fin n, g i ^ (ak.1 : Fin n → ℕ) i)
    have hspan : Submodule.span K (Set.range gen) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := exists_mod_ideal_pow_span s hs N x
      have hJ : x - ∑ a ∈ tupleFinset n N, ∑ k : Fin μ,
          MvPowerSeries.C (c a k) * s k * ∏ i : Fin n, g i ^ a i ∈ J :=
        hINJ hc
      have heq : Ideal.Quotient.mk J x =
          ∑ a ∈ tupleFinset n N,
            if ha : a ∈ box then
              ∑ k : Fin μ, c a k • gen (⟨a, ha⟩, k)
            else 0 := by
        rw [← sub_eq_zero]
        have h1 : Ideal.Quotient.mk J x =
            ∑ a ∈ tupleFinset n N, ∑ k : Fin μ,
              Ideal.Quotient.mk J (MvPowerSeries.C (c a k) * s k *
                ∏ i : Fin n, g i ^ a i) := by
          have hsub0 : Ideal.Quotient.mk J (x - ∑ a ∈ tupleFinset n N, ∑ k : Fin μ,
              MvPowerSeries.C (c a k) * s k * ∏ i : Fin n, g i ^ a i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr hJ
          rw [map_sub, sub_eq_zero] at hsub0
          rw [hsub0, map_sum]
          refine Finset.sum_congr rfl fun a _ => map_sum (Ideal.Quotient.mk J) _ _
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a ∈ box
        · rw [dif_pos ha, sub_eq_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [gen, ← Ideal.Quotient.mkₐ_eq_mk K J,
            ← MvPowerSeries.smul_eq_C_mul, smul_mul_assoc, map_smul]
        · rw [dif_neg ha, sub_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [Ideal.Quotient.eq_zero_iff_mem]
          simp only [box, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at ha
          obtain ⟨i₀, hi₀⟩ := ha
          have hmem : ∏ i : Fin n, g i ^ a i ∈ J := by
            have hsplit : ∏ i : Fin n, g i ^ a i =
                (g i₀ ^ (a i₀ - q i₀) *
                  ∏ i ∈ Finset.univ.erase i₀, g i ^ a i) * h i₀ := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
              simp only [h]
              have hpow : g i₀ ^ (a i₀ - q i₀) * g i₀ ^ q i₀ = g i₀ ^ a i₀ := by
                rw [← pow_add, Nat.sub_add_cancel hi₀]
              calc g i₀ ^ a i₀ * ∏ i ∈ Finset.univ.erase i₀, g i ^ a i
                  = (g i₀ ^ (a i₀ - q i₀) * g i₀ ^ q i₀) *
                    ∏ i ∈ Finset.univ.erase i₀, g i ^ a i := by rw [hpow]
                _ = (g i₀ ^ (a i₀ - q i₀) *
                    ∏ i ∈ Finset.univ.erase i₀, g i ^ a i) * g i₀ ^ q i₀ := by ring
            rw [hsplit]
            exact Ideal.mul_mem_left J _ (Ideal.subset_span ⟨i₀, rfl⟩)
          exact Ideal.mul_mem_left J _ hmem
      rw [heq]
      refine Submodule.sum_mem _ fun a _ => ?_
      split_ifs with ha
      · exact Submodule.sum_mem _ fun k _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨a, ha⟩, k), rfl⟩)
      · exact Submodule.zero_mem _
    have hfinJ : Module.Finite K (Series K n ⧸ J) :=
      Module.Finite.of_fg_top (by rw [← hspan]; exact Submodule.fg_span (Set.finite_range gen))
    have hupper : Module.finrank K (Series K n ⧸ J) ≤ (∏ i : Fin n, q i) * μ := by
      have h1 := finrank_span_le_card (R := K) (Set.range gen)
      rw [hspan, finrank_top] at h1
      have h2 : (Set.range gen).toFinset.card ≤ Fintype.card (box × Fin μ) := by
        calc (Set.range gen).toFinset.card
            = (Finset.univ.image gen).card := by congr 1; ext z; simp
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = Fintype.card (box × Fin μ) := rfl
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h2
      have hbox : box.card = ∏ i : Fin n, q i := by
        simp [box, Fintype.card_piFinset]
      rw [hbox] at h2
      exact le_trans h1 h2
    have hlower : D ^ n ≤ Module.finrank K (Series K n ⧸ J) :=
      pow_le_finrank_of_order hDpos hh hfinJ
    have hprod : (∏ i : Fin n, d i) * (∏ i : Fin n, q i) = D ^ n := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ i : Fin n, (d i * q i) = ∏ _i : Fin n, D :=
            Finset.prod_congr rfl fun i _ => hdq i
        _ = D ^ n := by simp
    have hqpos : 0 < ∏ i : Fin n, q i := by
      refine Finset.prod_pos fun i _ => ?_
      have := hdq i
      by_contra hcon
      have hq0 : q i = 0 := by omega
      rw [hq0, mul_zero] at this
      omega
    have hineq : (∏ i : Fin n, q i) * (∏ i : Fin n, d i) ≤ (∏ i : Fin n, q i) * μ := by
      rw [Nat.mul_comm (∏ i, q i) (∏ i, d i), hprod]
      exact le_trans hlower hupper
    exact Nat.le_of_mul_le_mul_left hineq hqpos

/-! ### Section 2: Numerical inequalities for the Milnor bound -/

private theorem rpow_ge_of_pow_le {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x)
    (h : x ^ n ≤ y) : x ≤ Real.rpow y (1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (x ^ n) ^ (1 / (n : ℝ)) ≤ y ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hx n) h (div_nonneg zero_le_one hnR.le)
  rw [one_div, Real.pow_rpow_inv_natCast hx (by omega)] at h1
  rw [Real.rpow_eq_pow, one_div]
  exact h1

private theorem bound_le_inv_of_ge_add_two {p n d μ : ℕ} (hp : 2 ≤ p) (hn : n = p + 1)
    (hd : p + 2 ≤ d) (hμ : (d - 1) ^ n ≤ μ) :
    let t : ℝ := min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))
    t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ 1 / (d : ℝ) := by
  intro t
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hdR : (p : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hn1 : 1 ≤ n := by omega
  have hμR : ((d : ℝ) - 1) ^ n ≤ (μ : ℝ) := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [← hcast]
    exact_mod_cast hμ
  have hM : (d : ℝ) - 1 ≤ Real.rpow (μ : ℝ) (1 / (n : ℝ)) :=
    rpow_ge_of_pow_le hn1 (by linarith) hμR
  have hnR : (n : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hn
  have ht : t ≤ ((p : ℝ) + 1) / (d : ℝ) := by
    have h1 : t ≤ (n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))) := min_le_right _ _
    have h2 : (n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))) ≤ (n : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hdpos (by linarith)
    have h3 : (n : ℝ) / (d : ℝ) = ((p : ℝ) + 1) / (d : ℝ) := by rw [hnR]
    exact le_trans h1 (h3 ▸ h2)
  have htd : t * (d : ℝ) ≤ (p : ℝ) + 1 := (le_div_iff₀ hdpos).mp ht
  rw [hnR]
  have hgoal : (t - ((p : ℝ) + 1 - 1 - t) / (p : ℝ)) * ((p : ℝ) * (d : ℝ)) ≤
      1 / (d : ℝ) * ((p : ℝ) * (d : ℝ)) := by
    have h1 : (t - ((p : ℝ) + 1 - 1 - t) / (p : ℝ)) * ((p : ℝ) * (d : ℝ)) =
        ((p : ℝ) + 1) * (t * (d : ℝ)) - (p : ℝ) * (d : ℝ) := by
      field_simp [ne_of_gt hppos]
      ring
    have h2 : 1 / (d : ℝ) * ((p : ℝ) * (d : ℝ)) = (p : ℝ) := by
      field_simp [ne_of_gt hdpos]
    rw [h1, h2]
    nlinarith
  exact le_of_mul_le_mul_right hgoal (mul_pos hppos hdpos)

private theorem bound_le_inv_of_rank_one {p n μ : ℕ} (hp : 2 ≤ p) (hn : n = p + 1)
    (hμ : p * (p + 1) ^ p ≤ μ) :
    let t : ℝ := min 1 ((n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))))
    t - ((n : ℝ) - 1 - t) / (p : ℝ) ≤ 1 / ((p + 1 : ℕ) : ℝ) := by
  intro t
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1pos : (0 : ℝ) < (p : ℝ) + 1 := by linarith
  have hp2pos : (0 : ℝ) < (p : ℝ) + 2 := by linarith
  have hnR : (n : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hn
  -- Key real inequality: `(1 + (p + 1) / (p^2 * (p + 2))) ^ (p + 1) ≤ (1 + 1 / p) ^ p`
  have hkey : (1 + ((p : ℝ) + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 2))) ^ (p + 1) ≤
      (1 + 1 / (p : ℝ)) ^ p := by
    have hstep1 : 1 + ((p : ℝ) + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 2)) ≤ 1 + 1 / (p : ℝ) ^ 2 := by
      have hsub : ((p : ℝ) + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 2)) ≤ 1 / (p : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos (pow_pos hppos 2) hp2pos) (pow_pos hppos 2)]
        nlinarith
      linarith
    have hpow1 : (1 + ((p : ℝ) + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 2))) ^ (p + 1) ≤
        (1 + 1 / (p : ℝ) ^ 2) ^ (p + 1) :=
      pow_le_pow_left₀ (by positivity) hstep1 (p + 1)
    refine le_trans hpow1 ?_
    by_cases hp2 : p = 2
    · subst hp2
      norm_num
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      have hbern1 : (2 : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ p := by
        have h1 := one_add_mul_le_pow (a := 1 / (p : ℝ)) (by
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          linarith) p
        have h2 : (p : ℝ) * (1 / (p : ℝ)) = 1 := by field_simp [ne_of_gt hppos]
        linarith
      have hbern2 : (1 : ℝ) / 2 ≤ (1 - 1 / (p : ℝ) ^ 2) ^ (p + 1) := by
        have h1 := one_add_mul_le_pow (a := -(1 / (p : ℝ) ^ 2)) (by
          have : 1 / (p : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (pow_pos hppos 2)]
            nlinarith
          linarith) (p + 1)
        have h2 : 1 + ((p + 1 : ℕ) : ℝ) * -(1 / (p : ℝ) ^ 2) =
            1 - ((p : ℝ) + 1) / (p : ℝ) ^ 2 := by push_cast; ring
        have h3 : (1 : ℝ) / 2 ≤ 1 - ((p : ℝ) + 1) / (p : ℝ) ^ 2 := by
          have h3a : ((p : ℝ) + 1) / (p : ℝ) ^ 2 ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (pow_pos hppos 2) (by norm_num : (0 : ℝ) < 2)]
            nlinarith
          linarith
        have h4 : 1 + -(1 / (p : ℝ) ^ 2) = 1 - 1 / (p : ℝ) ^ 2 := by ring
        rw [h4] at h1
        linarith
      have hprod : (1 + 1 / (p : ℝ) ^ 2) ^ (p + 1) * (1 - 1 / (p : ℝ) ^ 2) ^ (p + 1) ≤ 1 := by
        rw [← mul_pow]
        have hsq : (1 + 1 / (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2) = 1 - 1 / (p : ℝ) ^ 4 := by ring
        rw [hsq]
        have hp4 : (1 : ℝ) ≤ (p : ℝ) ^ 4 := by
          have hsq2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
          have : (p : ℝ) ^ 4 = ((p : ℝ) ^ 2) ^ 2 := by ring
          rw [this]
          nlinarith
        have h0 : 0 ≤ 1 - 1 / (p : ℝ) ^ 4 := by
          have : 1 / (p : ℝ) ^ 4 ≤ 1 := (div_le_one (pow_pos hppos 4)).mpr hp4
          linarith
        have hle1 : 1 - 1 / (p : ℝ) ^ 4 ≤ 1 := by
          have : 0 ≤ 1 / (p : ℝ) ^ 4 := by positivity
          linarith
        exact pow_le_one₀ h0 hle1
      have hle2 : (1 + 1 / (p : ℝ) ^ 2) ^ (p + 1) ≤ 2 := by
        have hnonneg : 0 ≤ (1 + 1 / (p : ℝ) ^ 2) ^ (p + 1) := by positivity
        nlinarith
      exact le_trans hle2 hbern1
  -- Deduce `M ≥ p + (p + 1) / (p * (p + 2))`
  set A : ℝ := (p : ℝ) + ((p : ℝ) + 1) / ((p : ℝ) * ((p : ℝ) + 2))
  have hApow : A ^ n ≤ (μ : ℝ) := by
    rw [hn]
    have hAeq : A = (p : ℝ) * (1 + ((p : ℝ) + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 2))) := by
      simp only [A]
      field_simp [ne_of_gt hppos, ne_of_gt hp2pos]
    have hRHS : (p : ℝ) * ((p : ℝ) + 1) ^ p = (p : ℝ) ^ (p + 1) * (1 + 1 / (p : ℝ)) ^ p := by
      rw [pow_succ', mul_assoc, ← mul_pow]
      congr 1
      have : (p : ℝ) * (1 + 1 / (p : ℝ)) = (p : ℝ) + 1 := by
        field_simp [ne_of_gt hppos]
      rw [this]
    have hμR : (p : ℝ) * ((p : ℝ) + 1) ^ p ≤ (μ : ℝ) := by exact_mod_cast hμ
    calc A ^ (p + 1)
        = (p : ℝ) ^ (p + 1) * (1 + ((p : ℝ) + 1) / ((p : ℝ) ^ 2 * ((p : ℝ) + 2))) ^ (p + 1) := by
          rw [hAeq, mul_pow]
      _ ≤ (p : ℝ) ^ (p + 1) * (1 + 1 / (p : ℝ)) ^ p :=
          mul_le_mul_of_nonneg_left hkey (pow_nonneg hppos.le _)
      _ = (p : ℝ) * ((p : ℝ) + 1) ^ p := hRHS.symm
      _ ≤ (μ : ℝ) := hμR
  have hM : A ≤ Real.rpow (μ : ℝ) (1 / (n : ℝ)) :=
    rpow_ge_of_pow_le (by omega) (by positivity) hApow
  have h1A : 1 + A = ((p : ℝ) + 1) ^ 3 / ((p : ℝ) * ((p : ℝ) + 2)) := by
    simp only [A]
    field_simp [ne_of_gt hppos, ne_of_gt hp2pos]
    ring
  have ht : t ≤ (p : ℝ) * ((p : ℝ) + 2) / ((p : ℝ) + 1) ^ 2 := by
    have h1 : t ≤ (n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))) := min_le_right _ _
    have h2 : (n : ℝ) / (1 + Real.rpow (μ : ℝ) (1 / (n : ℝ))) ≤ (n : ℝ) / (1 + A) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    have h3 : (n : ℝ) / (1 + A) = (p : ℝ) * ((p : ℝ) + 2) / ((p : ℝ) + 1) ^ 2 := by
      rw [hnR, h1A]
      field_simp [ne_of_gt hppos, ne_of_gt hp1pos, ne_of_gt hp2pos]
    linarith
  rw [hnR]
  have hcast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hgoal : (t - ((p : ℝ) + 1 - 1 - t) / (p : ℝ)) * ((p : ℝ) * ((p : ℝ) + 1)) ≤
      1 / ((p : ℝ) + 1) * ((p : ℝ) * ((p : ℝ) + 1)) := by
    have h1 : (t - ((p : ℝ) + 1 - 1 - t) / (p : ℝ)) * ((p : ℝ) * ((p : ℝ) + 1)) =
        t * ((p : ℝ) + 1) ^ 2 - (p : ℝ) * ((p : ℝ) + 1) := by
      field_simp [ne_of_gt hppos]
      ring
    have h2 : 1 / ((p : ℝ) + 1) * ((p : ℝ) * ((p : ℝ) + 1)) = (p : ℝ) := by
      field_simp [ne_of_gt hp1pos]
    have h3 : t * ((p : ℝ) + 1) ^ 2 ≤ (p : ℝ) * ((p : ℝ) + 2) :=
      (le_div_iff₀ (pow_pos hp1pos 2)).mp ht
    rw [h1, h2]
    nlinarith
  exact le_of_mul_le_mul_right hgoal (mul_pos hppos hp1pos)

/-! ### Section 3: The `d = p + 1`, `rank(C) ≥ 2` F-pure threshold lower bound -/

private theorem coeff_pow_eq_homog {K : Type} [Field K] {n d : ℕ}
    {f : Series K n} {F : MvPolynomial (Fin n) K}
    (hf : ∀ a : Fin n →₀ ℕ, Finsupp.degree a < d → MvPowerSeries.coeff a f = 0)
    (hF_eq : ∀ a : Fin n →₀ ℕ, Finsupp.degree a = d →
      MvPolynomial.coeff a F = MvPowerSeries.coeff a f)
    (hF_ne : ∀ a : Fin n →₀ ℕ, Finsupp.degree a ≠ d → MvPolynomial.coeff a F = 0) :
    ∀ N : ℕ,
      (∀ a : Fin n →₀ ℕ, Finsupp.degree a < N * d → MvPowerSeries.coeff a (f ^ N) = 0) ∧
      (∀ a : Fin n →₀ ℕ, Finsupp.degree a ≠ N * d → MvPolynomial.coeff a (F ^ N) = 0) ∧
      (∀ a : Fin n →₀ ℕ, Finsupp.degree a = N * d →
        MvPolynomial.coeff a (F ^ N) = MvPowerSeries.coeff a (f ^ N)) := by
  classical
  intro N
  induction N with
  | zero =>
    refine ⟨fun _ ha => by simp at ha, fun a ha => ?_, fun a ha => ?_⟩
    · simp only [zero_mul] at ha
      rw [pow_zero, MvPolynomial.coeff_one, if_neg]
      intro h0
      apply ha
      rw [← h0]
      simp
    · simp only [zero_mul] at ha
      have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp ha
      subst ha0
      rw [pow_zero, pow_zero, MvPolynomial.coeff_one, if_pos rfl, MvPowerSeries.coeff_zero_one]
  | succ N ih =>
    obtain ⟨ihf, ihFne, ihFeq⟩ := ih
    have hdeg_eq : N * d + d = (N + 1) * d := by ring
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rw [pow_succ]
      rw [← hdeg_eq] at ha
      exact coeff_eq_zero_of_mul_order ihf hf a ha
    · intro a ha
      rw [pow_succ, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun bc hbc => ?_
      have hbc' : bc.1 + bc.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hbc
      have hdeg : Finsupp.degree bc.1 + Finsupp.degree bc.2 = Finsupp.degree a := by
        rw [← map_add, hbc']
      by_cases h1 : Finsupp.degree bc.1 = N * d
      · rw [hF_ne bc.2 (by omega), mul_zero]
      · rw [ihFne bc.1 h1, zero_mul]
    · intro a ha
      rw [pow_succ, pow_succ, MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun bc hbc => ?_
      have hbc' : bc.1 + bc.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hbc
      have hdeg : Finsupp.degree bc.1 + Finsupp.degree bc.2 = Finsupp.degree a := by
        rw [← map_add, hbc']
      by_cases h1 : Finsupp.degree bc.1 < N * d
      · rw [ihFne bc.1 (by omega), ihf bc.1 h1, zero_mul, zero_mul]
      · by_cases h2 : Finsupp.degree bc.2 < d
        · rw [hF_ne bc.2 (by omega), hf bc.2 h2, mul_zero, mul_zero]
        · have h1eq : Finsupp.degree bc.1 = N * d := by omega
          have h2eq : Finsupp.degree bc.2 = d := by omega
          rw [ihFeq bc.1 h1eq, hF_eq bc.2 h2eq]

private theorem poly_mem_variablePowerIdeal_iff {K : Type} [Field K] {n q : ℕ}
    {P : MvPolynomial (Fin n) K} :
    P ∈ Ideal.span (Set.range fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ q) ↔
      ∀ a : Fin n →₀ ℕ, (∀ i, a i < q) → MvPolynomial.coeff a P = 0 := by
  classical
  constructor
  · intro hP
    have hP' : P ∈ Submodule.span (MvPolynomial (Fin n) K)
        (Set.range fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ q) := hP
    clear hP
    induction hP' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro a ha
      dsimp only
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, if_neg]
      intro h
      have h2 := ha i
      rw [← h, Finsupp.single_eq_same] at h2
      exact lt_irrefl _ h2
    | zero => intro _ _; exact MvPolynomial.coeff_zero _
    | add x y _ _ hx hy => intro a ha; rw [MvPolynomial.coeff_add, hx a ha, hy a ha, add_zero]
    | smul r x _ ih =>
      intro a ha
      rw [smul_eq_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun bc hbc => ?_
      have hbc' : bc.1 + bc.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hbc
      have hc : ∀ i, bc.2 i < q := fun i => lt_of_le_of_lt
        (by rw [← hbc', Finsupp.add_apply]; exact Nat.le_add_left _ _) (ha i)
      rw [ih bc.2 hc, mul_zero]
  · intro h
    rw [P.as_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hne : MvPolynomial.coeff a P ≠ 0 := MvPolynomial.mem_support_iff.mp ha
    have hex : ∃ i : Fin n, q ≤ a i := by
      by_contra hcon
      push Not at hcon
      exact hne (h a hcon)
    obtain ⟨i, hi⟩ := hex
    have hle : Finsupp.single i q ≤ a := by
      refine Finsupp.le_def.mpr fun j => ?_
      by_cases hji : j = i
      · rw [hji, Finsupp.single_eq_same]; exact hi
      · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
    have hmul : MvPolynomial.monomial a (MvPolynomial.coeff a P) =
        MvPolynomial.monomial (a - Finsupp.single i q) (MvPolynomial.coeff a P) *
          (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ q := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one,
        tsub_add_cancel_of_le hle]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem sum_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) [CharP R p]
    {ι : Type*} (s : Finset ι) (f : ι → R) (e : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ e) = ∑ i ∈ s, (f i) ^ (p ^ e) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow (pow_ne_zero e hp.ne_zero)]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_pow_char_pow, ih]

private theorem aeval_linear_pow_mem {K : Type} [Field K] {n p : ℕ} (hp : p.Prime) [CharP K p]
    (A : Fin n → Fin n → K) (e : ℕ) {P : MvPolynomial (Fin n) K}
    (hP : P ∈ Ideal.span (Set.range fun i : Fin n =>
      (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (p ^ e))) :
    MvPolynomial.aeval (fun i => ∑ k : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X k) P ∈
      Ideal.span (Set.range fun i : Fin n =>
        (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (p ^ e)) := by
  classical
  let φ := MvPolynomial.aeval (R := K)
    (fun i : Fin n => ∑ k : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X k)
  have hP' : P ∈ Submodule.span (MvPolynomial (Fin n) K)
      (Set.range fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (p ^ e)) := hP
  clear hP
  induction hP' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    show φ ((MvPolynomial.X i) ^ (p ^ e)) ∈ _
    rw [map_pow]
    simp only [φ, MvPolynomial.aeval_X]
    rw [sum_pow_prime_pow hp]
    refine Ideal.sum_mem _ fun k _ => ?_
    rw [mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul r x _ ih =>
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ ih

private def lexLt {n : ℕ} (a b : Fin n →₀ ℕ) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → a j = b j) ∧ a i < b i

private theorem lexLt_irrefl {n : ℕ} (a : Fin n →₀ ℕ) : ¬ lexLt a a := by
  rintro ⟨i, _, hi⟩
  exact lt_irrefl _ hi

private theorem lexLt_trans {n : ℕ} {a b c : Fin n →₀ ℕ} (hab : lexLt a b) (hbc : lexLt b c) :
    lexLt a c := by
  obtain ⟨i, hi_eq, hi_lt⟩ := hab
  obtain ⟨j, hj_eq, hj_lt⟩ := hbc
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)),
      by rw [← hj_eq i hij]; exact hi_lt⟩
  · exact ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), lt_trans hi_lt hj_lt⟩
  · exact ⟨j, fun k hk => (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk),
      by rw [hi_eq j hji]; exact hj_lt⟩

private theorem lexLt_total {n : ℕ} (a b : Fin n →₀ ℕ) (hne : a ≠ b) :
    lexLt a b ∨ lexLt b a := by
  classical
  have hex : ∃ k : ℕ, ∃ i : Fin n, (i : ℕ) = k ∧ a i ≠ b i := by
    by_contra hcon
    push Not at hcon
    apply hne
    ext i
    exact hcon i i rfl
  obtain ⟨i, hik, hine⟩ := Nat.find_spec hex
  have hmin : ∀ j : Fin n, j < i → a j = b j := by
    intro j hj
    by_contra hne'
    have h1 := Nat.find_min' hex ⟨j, rfl, hne'⟩
    have h2 : (j : ℕ) < (i : ℕ) := Fin.lt_def.mp hj
    omega
  rcases lt_or_gt_of_ne hine with hlt | hgt
  · exact Or.inl ⟨i, hmin, hlt⟩
  · exact Or.inr ⟨i, fun j hj => (hmin j hj).symm, hgt⟩

private theorem lexLt_add {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n →₀ ℕ}
    (h1 : a₁ = b₁ ∨ lexLt a₁ b₁) (h2 : a₂ = b₂ ∨ lexLt a₂ b₂) :
    (a₁ + a₂ = b₁ + b₂ ∧ a₁ = b₁ ∧ a₂ = b₂) ∨ lexLt (a₁ + a₂) (b₁ + b₂) := by
  rcases h1 with rfl | ⟨i₁, hi₁_eq, hi₁_lt⟩
  · rcases h2 with rfl | ⟨i₂, hi₂_eq, hi₂_lt⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · refine Or.inr ⟨i₂, fun j hj => by simp [hi₂_eq j hj], ?_⟩
      simp only [Finsupp.add_apply]
      omega
  · rcases h2 with rfl | ⟨i₂, hi₂_eq, hi₂_lt⟩
    · refine Or.inr ⟨i₁, fun j hj => by simp [hi₁_eq j hj], ?_⟩
      simp only [Finsupp.add_apply]
      omega
    · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · refine Or.inr ⟨i₁, fun j hj => by simp [hi₁_eq j hj, hi₂_eq j (lt_trans hj hlt)], ?_⟩
        simp only [Finsupp.add_apply, hi₂_eq i₁ hlt]
        omega
      · refine Or.inr ⟨i₁, fun j hj => by simp [hi₁_eq j hj, hi₂_eq j hj], ?_⟩
        simp only [Finsupp.add_apply]
        omega
      · refine Or.inr ⟨i₂, fun j hj => by simp [hi₁_eq j (lt_trans hj hgt), hi₂_eq j hj], ?_⟩
        simp only [Finsupp.add_apply, hi₁_eq i₂ hgt]
        omega

private theorem exists_lex_max {n : ℕ} (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    ∃ m₀ ∈ S, ∀ m ∈ S, m = m₀ ∨ lexLt m m₀ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert x s hxs ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m₀, hm₀, hmax⟩ := ih hs
      by_cases hxm : x = m₀
      · refine ⟨m₀, Finset.mem_insert_of_mem hm₀, fun m hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hms
        · exact Or.inl hxm
        · exact hmax m hms
      · rcases lexLt_total x m₀ hxm with hlt | hgt
        · refine ⟨m₀, Finset.mem_insert_of_mem hm₀, fun m hm => ?_⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Or.inr hlt
          · exact hmax m hms
        · refine ⟨x, Finset.mem_insert_self x s, fun m hm => ?_⟩
          rcases Finset.mem_insert.mp hm with rfl | hms
          · exact Or.inl rfl
          · rcases hmax m hms with rfl | hlt'
            · exact Or.inr hgt
            · exact Or.inr (lexLt_trans hlt' hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, Finset.mem_singleton_self x, fun m hm => Or.inl (Finset.mem_singleton.mp hm)⟩

private theorem lex_max_pow_coeff {K : Type} [Field K] {n : ℕ}
    {G : MvPolynomial (Fin n) K} {m₀ : Fin n →₀ ℕ}
    (hm₀ : ∀ m ∈ G.support, m = m₀ ∨ lexLt m m₀) :
    ∀ N : ℕ,
      (∀ m ∈ (G ^ N).support, m = N • m₀ ∨ lexLt m (N • m₀)) ∧
      MvPolynomial.coeff (N • m₀) (G ^ N) = (MvPolynomial.coeff m₀ G) ^ N := by
  classical
  intro N
  induction N with
  | zero =>
    refine ⟨fun m hm => ?_, by simp⟩
    rw [pow_zero] at hm
    have hm0 : m = 0 := by
      have hne := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_one] at hne
      by_contra h
      exact hne (if_neg (Ne.symm h))
    exact Or.inl (by simp [hm0])
  | succ N ih =>
    obtain ⟨ihsup, ihcoeff⟩ := ih
    have hsmul : (N + 1) • m₀ = N • m₀ + m₀ := by rw [add_smul, one_smul]
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [pow_succ, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
      obtain ⟨bc, hbc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      have hbc' : bc.1 + bc.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hbc
      have hu : bc.1 ∈ (G ^ N).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have hv : bc.2 ∈ G.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
      rw [← hbc', hsmul]
      rcases lexLt_add (ihsup bc.1 hu) (hm₀ bc.2 hv) with ⟨heq, _, _⟩ | hlt
      · exact Or.inl heq
      · exact Or.inr hlt
    · rw [pow_succ, hsmul, MvPolynomial.coeff_mul]
      have hmem : (N • m₀, m₀) ∈ Finset.HasAntidiagonal.antidiagonal (N • m₀ + m₀) :=
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
      rw [Finset.sum_eq_single_of_mem (N • m₀, m₀) hmem]
      · rw [ihcoeff, pow_succ]
      · rintro ⟨u, v⟩ huv hne
        have huv' : u + v = N • m₀ + m₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        by_contra hterm
        have hu : u ∈ (G ^ N).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm)
        have hv : v ∈ G.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm)
        rcases lexLt_add (ihsup u hu) (hm₀ v hv) with ⟨_, hu_eq, hv_eq⟩ | hlt
        · exact hne (Prod.ext hu_eq hv_eq)
        · rw [huv'] at hlt
          exact lexLt_irrefl _ hlt

private theorem single_add_single_eq_iff {n p : ℕ} (hp : 2 ≤ p) {a b a' b' : Fin n} :
    Finsupp.single a 1 + Finsupp.single b p = Finsupp.single a' 1 + Finsupp.single b' p ↔
      a = a' ∧ b = b' := by
  constructor
  · intro h
    have hb : b = b' := by
      by_contra hne
      have h1 := DFunLike.congr_fun h b
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
      by_cases ha : a = b <;> by_cases ha' : a' = b
      · subst ha ha'; simp at h1; omega
      · subst ha; simp [Finsupp.single_eq_of_ne (Ne.symm ha')] at h1
      · subst ha'; simp [Finsupp.single_eq_of_ne (Ne.symm ha)] at h1; omega
      · simp [Finsupp.single_eq_of_ne (Ne.symm ha), Finsupp.single_eq_of_ne (Ne.symm ha')] at h1
        omega
    subst hb
    have ha : Finsupp.single a 1 = Finsupp.single a' 1 := add_right_cancel h
    have ha' : a = a' := by
      by_contra hne
      have h1 := DFunLike.congr_fun ha a
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
      omega
    exact ⟨ha', rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem inv_p_le_fPureThreshold_of_rank_two {K : Type} [Field K] [IsAlgClosed K]
    {n p : ℕ} (hp : p.Prime) [CharP K p] (hn : 1 ≤ n)
    {f : Series K n} (hfp : f ∈ (variablePowerIdeal p : Ideal (Series K n)))
    (hord : MvPowerSeries.order f = ((p + 1 : ℕ) : ℕ∞))
    {i₀ i₁ : Fin n}
    (hli : LinearIndependent K (fun b : Fin 2 =>
      if b = 0 then (fun j : Fin n => MvPowerSeries.coeff (Finsupp.single i₀ 1 + Finsupp.single j p) f)
      else (fun j : Fin n => MvPowerSeries.coeff (Finsupp.single i₁ 1 + Finsupp.single j p) f))) :
    1 / (p : ℝ) ≤ fPureThreshold p f := by
  classical
  have : ExpChar K p := ExpChar.prime hp
  have hp2 : 2 ≤ p := hp.two_le
  let z0 : Fin n := ⟨0, hn⟩
  let C : Fin n → Fin n → K :=
    fun i j => MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j p) f
  have hi01 : i₀ ≠ i₁ := by
    intro heq
    have h0 := Fintype.linearIndependent_iff.mp hli (fun b : Fin 2 => if b = 0 then (1 : K) else -1)
    have hsum : ∑ b : Fin 2, (if b = 0 then (1 : K) else -1) •
        (if b = 0 then C i₀ else C i₁) = 0 := by
      rw [Fin.sum_univ_two]
      simp [heq]
    have h1 := h0 hsum 0
    simp at h1
  -- Build the degree-(p+1) homogeneous polynomial `F`
  let F : MvPolynomial (Fin n) K :=
    ∑ i : Fin n, ∑ j : Fin n,
      MvPolynomial.C (C i j) * MvPolynomial.X i * MvPolynomial.X j ^ p
  have hcoeff_F : ∀ a b : Fin n,
      MvPolynomial.coeff (Finsupp.single a 1 + Finsupp.single b p) F = C a b := by
    intro a b
    simp only [F, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · have hmon : MvPolynomial.C (C a b) * (MvPolynomial.X a : MvPolynomial (Fin n) K) *
            MvPolynomial.X b ^ p =
            MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b p) (C a b) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            mul_one, MvPolynomial.monomial_mul, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro j _ hjb
        have hmon : MvPolynomial.C (C a j) * (MvPolynomial.X a : MvPolynomial (Fin n) K) *
            MvPolynomial.X j ^ p =
            MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single j p) (C a j) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            mul_one, MvPolynomial.monomial_mul, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        exact hjb ((single_add_single_eq_iff hp2).mp heq).2
      · intro H; exact absurd (Finset.mem_univ _) H
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      have hmon : MvPolynomial.C (C i j) * (MvPolynomial.X i : MvPolynomial (Fin n) K) *
          MvPolynomial.X j ^ p =
          MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j p) (C i j) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul, mul_one]
      rw [hmon, MvPolynomial.coeff_monomial, if_neg]
      intro heq
      exact hia ((single_add_single_eq_iff hp2).mp heq).1
    · intro H; exact absurd (Finset.mem_univ _) H
  have hf_lt : ∀ m : Fin n →₀ ℕ, Finsupp.degree m < p + 1 → MvPowerSeries.coeff m f = 0 := by
    intro m hm
    exact (MvPowerSeries.order_eq_nat.mp hord).2 m hm
  have hF_ne : ∀ m : Fin n →₀ ℕ, Finsupp.degree m ≠ p + 1 → MvPolynomial.coeff m F = 0 := by
    intro m hm
    simp only [F, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hmon : MvPolynomial.C (C i j) * (MvPolynomial.X i : MvPolynomial (Fin n) K) *
        MvPolynomial.X j ^ p =
        MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j p) (C i j) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hm
    rw [← heq, map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega
  have hF_eq : ∀ m : Fin n →₀ ℕ, Finsupp.degree m = p + 1 →
      MvPolynomial.coeff m F = MvPowerSeries.coeff m f := by
    intro m hm
    by_cases hmem : ∃ j : Fin n, p ≤ m j
    · obtain ⟨j, hj⟩ := hmem
      have hex_i : ∃ i : Fin n, m = Finsupp.single i 1 + Finsupp.single j p := by
        by_cases hjp : m j = p + 1
        · refine ⟨j, ?_⟩
          have hsum_eq : ∑ k : Fin n, m k = p + 1 := by rw [← Finsupp.degree_eq_sum]; exact hm
          have hzero : ∀ k : Fin n, k ≠ j → m k = 0 := by
            intro k hkj
            have h2 : m k + m j ≤ ∑ r : Fin n, m r := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
              have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
              have h3 := Finset.single_le_sum (f := fun r => m r) (fun _ _ => Nat.zero_le _) hk
              omega
            omega
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [hjp]; omega
          · rw [hzero k hkj, Finsupp.add_apply, Finsupp.single_eq_of_ne hkj,
              Finsupp.single_eq_of_ne hkj, add_zero]
        · have hmj : m j = p := by
            have hle : m j ≤ Finsupp.degree m := Finsupp.le_degree j m
            omega
          have hsum_erase : ∑ k ∈ Finset.univ.erase j, m k = 1 := by
            have h1 : m j + ∑ k ∈ Finset.univ.erase j, m k = Finsupp.degree m := by
              rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            omega
          obtain ⟨i, hi_mem, hi_pos⟩ : ∃ i ∈ Finset.univ.erase j, 0 < m i := by
            by_contra hcon
            push Not at hcon
            have h0 : ∑ k ∈ Finset.univ.erase j, m k = 0 :=
              Finset.sum_eq_zero fun k hk => Nat.le_zero.mp (hcon k hk)
            omega
          have hij : i ≠ j := Finset.ne_of_mem_erase hi_mem
          have hmi : m i = 1 := by
            have hle := Finset.single_le_sum (f := fun k => m k) (fun _ _ => Nat.zero_le _) hi_mem
            omega
          have hzero : ∀ k : Fin n, k ≠ i → k ≠ j → m k = 0 := by
            intro k hki hkj
            have hk_mem : k ∈ (Finset.univ.erase j).erase i :=
              Finset.mem_erase.mpr ⟨hki, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩⟩
            have h1 := Finset.add_sum_erase (Finset.univ.erase j) (fun r => m r) hi_mem
            have h2 := Finset.single_le_sum (f := fun r => m r) (fun _ _ => Nat.zero_le _) hk_mem
            omega
          refine ⟨i, ?_⟩
          ext k
          by_cases hki : k = i
          · subst hki; simp [hmi, Finsupp.single_eq_of_ne hij]
          · by_cases hkj : k = j
            · subst hkj; simp [hmj, Finsupp.single_eq_of_ne (Ne.symm hij)]
            · rw [hzero k hki hkj, Finsupp.add_apply, Finsupp.single_eq_of_ne hki,
                Finsupp.single_eq_of_ne hkj, add_zero]
      obtain ⟨i, rfl⟩ := hex_i
      rw [hcoeff_F]
    · push Not at hmem
      have hf0 : MvPowerSeries.coeff m f = 0 := coeff_eq_zero_of_mem_variablePowerIdeal hfp m hmem
      rw [hf0]
      simp only [F, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hmon : MvPolynomial.C (C i j) * (MvPolynomial.X i : MvPolynomial (Fin n) K) *
          MvPolynomial.X j ^ p =
          MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j p) (C i j) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul, mul_one]
      rw [hmon, MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have h1 := hmem j
      rw [← heq, Finsupp.add_apply, Finsupp.single_eq_same] at h1
      omega
  -- Find `A, Linv` giving a linear change of variables `L i = ∑ k, C (A i k) * X k`
  -- with `eval (A · z0) F = 0` and `(A · z0)^T C ≠ 0`
  have hex_change : ∃ (A : Fin n → Fin n → K) (Linv : Fin n → MvPolynomial (Fin n) K),
      (∀ i, MvPolynomial.aeval Linv
        (∑ k : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X k) = MvPolynomial.X i) ∧
      (∑ i : Fin n, ∑ j : Fin n, C i j * A i z0 * (A j z0) ^ p = 0) ∧
      (∃ j : Fin n, ∑ i : Fin n, A i z0 * C i j ≠ 0) := by
    by_cases hC11 : C i₁ i₁ = 0
    · let σ : Equiv.Perm (Fin n) := Equiv.swap z0 i₁
      let A : Fin n → Fin n → K := fun i k => if k = σ i then 1 else 0
      let Linv : Fin n → MvPolynomial (Fin n) K := fun k => MvPolynomial.X (σ k)
      refine ⟨A, Linv, ?_, ?_, ?_⟩
      · intro i
        have hsum : ∑ k : Fin n, MvPolynomial.C (A i k) * (MvPolynomial.X k : MvPolynomial (Fin n) K) =
            MvPolynomial.X (σ i) := by
          rw [Finset.sum_eq_single (σ i)]
          · simp [A]
          · intro k _ hne; simp [A, hne]
          · intro H; exact absurd (Finset.mem_univ _) H
        rw [hsum, MvPolynomial.aeval_X]
        simp [Linv, σ]
      · have hAz : ∀ i, A i z0 = if i = i₁ then 1 else 0 := by
          intro i
          simp only [A, σ]
          by_cases hi : i = i₁
          · subst hi; simp
          · rw [if_neg hi, if_neg]
            intro h
            have h2 := congrArg (Equiv.swap z0 i₁) h
            simp at h2
            exact hi h2.symm
        simp only [hAz]
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single i₁]
          · simp [hC11]
          · intro j _ hne; simp [hne, zero_pow hp.ne_zero]
          · intro H; exact absurd (Finset.mem_univ _) H
        · intro i _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [hne]
        · intro H; exact absurd (Finset.mem_univ _) H
      · have hne0 : C i₁ ≠ 0 := by
          intro h0
          have hdep := Fintype.linearIndependent_iff.mp hli (fun b : Fin 2 => if b = 1 then (1 : K) else 0)
          have hsum : ∑ b : Fin 2, (if b = 1 then (1 : K) else 0) •
              (if b = 0 then C i₀ else C i₁) = 0 := by
            rw [Fin.sum_univ_two]; simp [h0]
          have h1 := hdep hsum 1
          simp at h1
        have hexj : ∃ j : Fin n, C i₁ j ≠ 0 := by
          by_contra hcon; push Not at hcon; exact hne0 (funext hcon)
        obtain ⟨j, hj⟩ := hexj
        refine ⟨j, ?_⟩
        have hAz : ∀ i, A i z0 = if i = i₁ then 1 else 0 := by
          intro i
          simp only [A, σ]
          by_cases hi : i = i₁
          · subst hi; simp
          · rw [if_neg hi, if_neg]
            intro h
            have h2 := congrArg (Equiv.swap z0 i₁) h
            simp at h2
            exact hi h2.symm
        simp only [hAz]
        rw [Finset.sum_eq_single i₁]
        · simpa using hj
        · intro i _ hne; simp [hne]
        · intro H; exact absurd (Finset.mem_univ _) H
    · -- `C i₁ i₁ ≠ 0`: find a root `t` of `C i₁ i₁ T^(p+1) + C i₀ i₁ T^p + C i₁ i₀ T + C i₀ i₀`
      let P : Polynomial K :=
        Polynomial.C (C i₁ i₁) * Polynomial.X ^ (p + 1) +
        Polynomial.C (C i₀ i₁) * Polynomial.X ^ p +
        Polynomial.C (C i₁ i₀) * Polynomial.X +
        Polynomial.C (C i₀ i₀)
      have hPdeg : P.coeff (p + 1) = C i₁ i₁ := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        have h4 : ¬ (p = 0) := by omega
        simp [h4]
      have hPne0 : P.degree ≠ 0 := by
        intro hdeg0
        have hle : P.natDegree ≤ 0 := by
          have := Polynomial.natDegree_le_of_degree_le (le_of_eq hdeg0)
          exact this
        have hzero : P.coeff (p + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hPdeg] at hzero
        exact hC11 hzero
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P hPne0
      let σ : Equiv.Perm (Fin n) := Equiv.swap z0 i₀
      let A : Fin n → Fin n → K := fun i k =>
        (if k = σ i then 1 else 0) + (if i = i₁ ∧ k = z0 then t else 0)
      let Linv : Fin n → MvPolynomial (Fin n) K := fun k =>
        MvPolynomial.X (σ k) - (if k = σ i₁ then MvPolynomial.C t * MvPolynomial.X i₀ else 0)
      have hσ1 : σ i₁ ≠ z0 := by
        intro h
        have h2 := congrArg (Equiv.swap z0 i₀) h
        simp [σ] at h2
        exact hi01 h2.symm
      refine ⟨A, Linv, ?_, ?_, ?_⟩
      · intro i
        have hL : ∑ k : Fin n, MvPolynomial.C (A i k) * (MvPolynomial.X k : MvPolynomial (Fin n) K) =
            MvPolynomial.X (σ i) + (if i = i₁ then MvPolynomial.C t * MvPolynomial.X z0 else 0) := by
          have hsplit : ∑ k : Fin n, MvPolynomial.C (A i k) * (MvPolynomial.X k : MvPolynomial (Fin n) K) =
              (∑ k : Fin n, MvPolynomial.C (if k = σ i then (1 : K) else 0) * MvPolynomial.X k) +
              (∑ k : Fin n, MvPolynomial.C (if i = i₁ ∧ k = z0 then t else 0) * MvPolynomial.X k) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [A, map_add, add_mul]
          rw [hsplit]
          congr 1
          · rw [Finset.sum_eq_single (σ i)]
            · simp
            · intro k _ hne; simp [hne]
            · intro H; exact absurd (Finset.mem_univ _) H
          · rw [Finset.sum_eq_single z0]
            · by_cases hi : i = i₁ <;> simp [hi]
            · intro k _ hne; simp [hne]
            · intro H; exact absurd (Finset.mem_univ _) H
        rw [hL, map_add, MvPolynomial.aeval_X]
        by_cases hi : i = i₁
        · subst hi
          simp only [↓reduceIte, Linv, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            if_neg hσ1.symm, sub_zero, σ, Equiv.swap_apply_left]
          simp [MvPolynomial.algebraMap_eq]
        · have hne : σ i ≠ σ i₁ := fun h => hi (σ.injective h)
          simp only [if_neg hi, Linv, if_neg hne, sub_zero, map_zero, add_zero, σ,
            Equiv.swap_apply_self]
      · have hAz : ∀ i, A i z0 = (if i = i₀ then 1 else 0) + (if i = i₁ then t else 0) := by
          intro i
          simp only [A, σ, and_true]
          congr 1
          by_cases hi : i = i₀
          · subst hi; simp
          · rw [if_neg hi, if_neg]
            intro h
            have h2 := congrArg (Equiv.swap z0 i₀) h
            simp at h2
            exact hi h2.symm
        have hsum_v : ∀ g : Fin n → K,
            ∑ i : Fin n, A i z0 * g i = g i₀ + t * g i₁ := by
          intro g
          have h1 : ∑ i : Fin n, A i z0 * g i =
              (∑ i : Fin n, (if i = i₀ then (1 : K) else 0) * g i) +
              (∑ i : Fin n, (if i = i₁ then t else 0) * g i) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [hAz i, add_mul]
          rw [h1]
          congr 1
          · rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hne; simp [hne]
            · intro H; exact absurd (Finset.mem_univ _) H
          · rw [Finset.sum_eq_single i₁]
            · simp
            · intro i _ hne; simp [hne]
            · intro H; exact absurd (Finset.mem_univ _) H
        have hsum_vp : ∀ g : Fin n → K,
            ∑ j : Fin n, g j * (A j z0) ^ p = g i₀ + g i₁ * t ^ p := by
          have : Fact p.Prime := ⟨hp⟩
          intro g
          have hAzp : ∀ j, (A j z0) ^ p = (if j = i₀ then 1 else 0) + (if j = i₁ then t ^ p else 0) := by
            intro j
            rw [hAz j, add_pow_char]
            congr 1
            · by_cases hj : j = i₀ <;> simp [hj, zero_pow hp.ne_zero]
            · by_cases hj : j = i₁ <;> simp [hj, zero_pow hp.ne_zero]
          have h1 : ∑ j : Fin n, g j * (A j z0) ^ p =
              (∑ j : Fin n, g j * (if j = i₀ then (1 : K) else 0)) +
              (∑ j : Fin n, g j * (if j = i₁ then t ^ p else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by rw [hAzp j, mul_add]
          rw [h1]
          congr 1
          · rw [Finset.sum_eq_single i₀]
            · simp
            · intro j _ hne; simp [hne]
            · intro H; exact absurd (Finset.mem_univ _) H
          · rw [Finset.sum_eq_single i₁]
            · simp
            · intro j _ hne; simp [hne]
            · intro H; exact absurd (Finset.mem_univ _) H
        have hLHS : ∑ i : Fin n, ∑ j : Fin n, C i j * A i z0 * (A j z0) ^ p =
            Polynomial.eval t P := by
          have h1 : ∑ i : Fin n, ∑ j : Fin n, C i j * A i z0 * (A j z0) ^ p =
              ∑ i : Fin n, A i z0 * (∑ j : Fin n, C i j * (A j z0) ^ p) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [h1, hsum_v, hsum_vp, hsum_vp]
          simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
          ring
        rw [hLHS]
        exact ht
      · by_contra hcon
        push Not at hcon
        have hAz : ∀ i, A i z0 = (if i = i₀ then 1 else 0) + (if i = i₁ then t else 0) := by
          intro i
          simp only [A, σ, and_true]
          congr 1
          by_cases hi : i = i₀
          · subst hi; simp
          · rw [if_neg hi, if_neg]
            intro h
            have h2 := congrArg (Equiv.swap z0 i₀) h
            simp at h2
            exact hi h2.symm
        have hlin : C i₀ + t • C i₁ = 0 := by
          ext j
          have h0 := hcon j
          have h1 : ∑ i : Fin n, A i z0 * C i j = C i₀ j + t * C i₁ j := by
            have h2 : ∑ i : Fin n, A i z0 * C i j =
                (∑ i : Fin n, (if i = i₀ then (1 : K) else 0) * C i j) +
                (∑ i : Fin n, (if i = i₁ then t else 0) * C i j) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by rw [hAz i, add_mul]
            rw [h2]
            congr 1
            · rw [Finset.sum_eq_single i₀]
              · simp
              · intro i _ hne; simp [hne]
              · intro H; exact absurd (Finset.mem_univ _) H
            · rw [Finset.sum_eq_single i₁]
              · simp
              · intro i _ hne; simp [hne]
              · intro H; exact absurd (Finset.mem_univ _) H
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          rw [← h1]
          exact h0
        have hdep := Fintype.linearIndependent_iff.mp hli (fun b : Fin 2 => if b = 0 then (1 : K) else t)
        have hsum : ∑ b : Fin 2, (if b = 0 then (1 : K) else t) •
            (if b = 0 then C i₀ else C i₁) = 0 := by
          rw [Fin.sum_univ_two]
          simpa using hlin
        have h1 := hdep hsum 0
        simp at h1
  -- Apply `aeval L` to `F` to get `G`, and run the lex-max argument
  obtain ⟨A, Linv, hinv, hG00, j_nz, hj_nz⟩ := hex_change
  let L : Fin n → MvPolynomial (Fin n) K :=
    fun i => ∑ k : Fin n, MvPolynomial.C (A i k) * MvPolynomial.X k
  let G : MvPolynomial (Fin n) K := MvPolynomial.aeval L F
  let D : Fin n → Fin n → K := fun a b => ∑ i : Fin n, ∑ j : Fin n, C i j * A i a * (A j b) ^ p
  have hG_eq : G = ∑ a : Fin n, ∑ b : Fin n,
      MvPolynomial.C (D a b) * MvPolynomial.X a * MvPolynomial.X b ^ p := by
    simp only [G, F, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, map_pow]
    have hLp : ∀ j : Fin n, L j ^ p =
        ∑ b : Fin n, MvPolynomial.C ((A j b) ^ p) * (MvPolynomial.X b : MvPolynomial (Fin n) K) ^ p := by
      intro j
      simp only [L]
      have h1 := sum_pow_prime_pow hp Finset.univ
        (fun b : Fin n => MvPolynomial.C (A j b) * (MvPolynomial.X b : MvPolynomial (Fin n) K)) 1
      rw [pow_one] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_pow, ← map_pow]
    have hstep1 : ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (C i j) * L i * L j ^ p =
        ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hLp j]
      simp only [L, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul]
      ring
    rw [hstep1]
    -- Swap sums `(i, j)` and `(a, b)`
    have hswap1 : ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p =
        ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n,
          MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p := by
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p
          = ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
              MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n,
              MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p :=
            Finset.sum_comm
    have hswap2 : ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n,
          MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p =
        ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p := by
      refine Finset.sum_congr rfl fun a _ => ?_
      calc ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n,
            MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p
          = ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n,
              MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              MvPolynomial.C (C i j * A i a * (A j b) ^ p) * MvPolynomial.X a * MvPolynomial.X b ^ p :=
            Finset.sum_comm
    rw [hswap1, hswap2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [D, map_sum, Finset.sum_mul]
  have hcoeff_G : ∀ a b : Fin n,
      MvPolynomial.coeff (Finsupp.single a 1 + Finsupp.single b p) G = D a b := by
    intro a b
    rw [hG_eq]
    simp only [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · have hmon : MvPolynomial.C (D a b) * (MvPolynomial.X a : MvPolynomial (Fin n) K) *
            MvPolynomial.X b ^ p =
            MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b p) (D a b) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            mul_one, MvPolynomial.monomial_mul, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro b' _ hne
        have hmon : MvPolynomial.C (D a b') * (MvPolynomial.X a : MvPolynomial (Fin n) K) *
            MvPolynomial.X b' ^ p =
            MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b' p) (D a b') := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
            mul_one, MvPolynomial.monomial_mul, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial, if_neg]
        intro heq; exact hne ((single_add_single_eq_iff hp2).mp heq).2
      · intro H; exact absurd (Finset.mem_univ _) H
    · intro a' _ hne
      refine Finset.sum_eq_zero fun b' _ => ?_
      have hmon : MvPolynomial.C (D a' b') * (MvPolynomial.X a' : MvPolynomial (Fin n) K) *
          MvPolynomial.X b' ^ p =
          MvPolynomial.monomial (Finsupp.single a' 1 + Finsupp.single b' p) (D a' b') := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.monomial_mul, mul_one]
      rw [hmon, MvPolynomial.coeff_monomial, if_neg]
      intro heq; exact hne ((single_add_single_eq_iff hp2).mp heq).1
    · intro H; exact absurd (Finset.mem_univ _) H
  have hG_sup : ∀ m ∈ G.support, ∃ a b : Fin n, m = Finsupp.single a 1 + Finsupp.single b p := by
    intro m hm
    have hne : MvPolynomial.coeff m G ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [hG_eq, MvPolynomial.coeff_sum] at hne
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_sum] at ha
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hmon : MvPolynomial.C (D a b) * (MvPolynomial.X a : MvPolynomial (Fin n) K) *
        MvPolynomial.X b ^ p =
        MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b p) (D a b) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.monomial_mul, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial] at hb
    split_ifs at hb with heq
    · exact ⟨a, b, heq.symm⟩
    · exact absurd rfl hb
  have hD_nz : ∃ k : Fin n, k ≠ z0 ∧ D z0 k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hDall : ∀ k : Fin n, D z0 k = 0 := fun k => by
      by_cases hk : k = z0
      · subst hk; exact hG00
      · exact hcon k hk
    let u : Fin n → K := fun j => ∑ i : Fin n, A i z0 * C i j
    have huL : ∑ j : Fin n, MvPolynomial.C (u j) * (L j) ^ p = 0 := by
      have hLp : ∀ j : Fin n, L j ^ p =
          ∑ k : Fin n, MvPolynomial.C ((A j k) ^ p) * (MvPolynomial.X k : MvPolynomial (Fin n) K) ^ p := by
        intro j
        simp only [L]
        have h1 := sum_pow_prime_pow hp Finset.univ
          (fun k : Fin n => MvPolynomial.C (A j k) * (MvPolynomial.X k : MvPolynomial (Fin n) K)) 1
        rw [pow_one] at h1
        rw [h1]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, ← map_pow]
      calc ∑ j : Fin n, MvPolynomial.C (u j) * (L j) ^ p
          = ∑ j : Fin n, ∑ k : Fin n, MvPolynomial.C (u j * (A j k) ^ p) * MvPolynomial.X k ^ p := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hLp j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
        _ = ∑ k : Fin n, MvPolynomial.C (D z0 k) * MvPolynomial.X k ^ p := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hDk : D z0 k = ∑ j : Fin n, u j * (A j k) ^ p := by
              simp only [D, u, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
            rw [hDk, map_sum, Finset.sum_mul]
        _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hDall k, map_zero, zero_mul]
    have huX : ∑ j : Fin n, MvPolynomial.C (u j) * (MvPolynomial.X j : MvPolynomial (Fin n) K) ^ p = 0 := by
      have h1 := congrArg (MvPolynomial.aeval Linv) huL
      simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        map_pow, map_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hinv j]
    have hcoeff_j := congrArg (MvPolynomial.coeff (Finsupp.single j_nz p)) huX
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single j_nz] at hcoeff_j
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff_j
      exact hj_nz hcoeff_j
    · intro j _ hne
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have h1 := DFunLike.congr_fun heq j
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h1
      omega
    · intro H; exact absurd (Finset.mem_univ _) H
  obtain ⟨k_nz, hk_ne, hDk_nz⟩ := hD_nz
  have hmem_k : Finsupp.single z0 1 + Finsupp.single k_nz p ∈ G.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_G]
    exact hDk_nz
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := exists_lex_max G.support ⟨_, hmem_k⟩
  obtain ⟨a₀, b₀, hm₀_eq⟩ := hG_sup m₀ hm₀_mem
  have ha₀b₀ : a₀ ≠ b₀ := by
    intro heq
    subst heq
    have hm₀_z0 : 1 ≤ m₀ z0 := by
      rcases hm₀_max _ hmem_k with h1 | ⟨i, hi_eq, hi_lt⟩
      · rw [← h1, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      · by_cases hi0 : i = z0
        · subst hi0
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hi_lt
          omega
        · have hzlt : z0 < i := by
            have : (z0 : ℕ) = 0 := rfl
            have : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
            exact Fin.lt_def.mpr (by omega)
          have h1 := hi_eq z0 hzlt
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at h1
          omega
    have ha0 : a₀ = z0 := by
      by_contra hne
      rw [hm₀_eq, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne),
        Finsupp.single_eq_of_ne (Ne.symm hne)] at hm₀_z0
      omega
    subst ha0
    have hne : MvPolynomial.coeff m₀ G ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_mem
    rw [hm₀_eq, hcoeff_G] at hne
    exact hne hG00
  -- Deduce `1 / p ≤ fPureThreshold p f` via `le_of_forall_sub_inv_pow_le`
  apply le_of_forall_sub_inv_pow_le hp2
  intro e
  by_cases he0 : e = 0
  · subst he0
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have h1 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h2 : 0 ≤ fPureThreshold p f := fPureThreshold_nonneg hp2 f
    simp only [pow_zero, div_one]
    linarith
  · have he1 : 1 ≤ e := by omega
    set N := p ^ (e - 1) - 1
    have hN_not_mem : f ^ N ∉ (variablePowerIdeal (p ^ e) : Ideal (Series K n)) := by
      intro hmem
      have hFN_mem : F ^ N ∈ Ideal.span (Set.range fun i : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (p ^ e)) := by
        rw [poly_mem_variablePowerIdeal_iff]
        intro m hm
        have hhom := coeff_pow_eq_homog hf_lt hF_eq hF_ne N
        by_cases hdeg : Finsupp.degree m = N * (p + 1)
        · rw [hhom.2.2 m hdeg]
          exact coeff_eq_zero_of_mem_variablePowerIdeal hmem m hm
        · exact hhom.2.1 m hdeg
      have hGN_mem : G ^ N ∈ Ideal.span (Set.range fun i : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ (p ^ e)) := by
        have h1 := aeval_linear_pow_mem hp A e hFN_mem
        rw [map_pow] at h1
        exact h1
      have hcoeff_zero := (poly_mem_variablePowerIdeal_iff.mp hGN_mem) (N • m₀) (fun i => by
        rw [hm₀_eq, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply]
        have hpe : p ^ e = p * p ^ (e - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
        have hpe1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
        by_cases hia : i = a₀
        · subst hia
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne ha₀b₀, add_zero, mul_one]
          have : p ^ (e - 1) ≤ p ^ e := by rw [hpe]; exact Nat.le_mul_of_pos_left _ hp.pos
          omega
        · by_cases hib : i = b₀
          · subst hib
            rw [Finsupp.single_eq_of_ne ha₀b₀.symm, Finsupp.single_eq_same, zero_add]
            have h1 : N * p + p = p ^ e := by
              have hsub : N + 1 = p ^ (e - 1) := Nat.sub_add_cancel hpe1
              calc N * p + p = (N + 1) * p := by ring
                _ = p ^ (e - 1) * p := by rw [hsub]
                _ = p ^ e := by rw [hpe, Nat.mul_comm]
            omega
          · rw [Finsupp.single_eq_of_ne hia, Finsupp.single_eq_of_ne hib,
              add_zero, mul_zero]
            exact pow_pos hp.pos e)
      rw [(lex_max_pow_coeff hm₀_max N).2] at hcoeff_zero
      exact pow_ne_zero N (MvPolynomial.mem_support_iff.mp hm₀_mem) hcoeff_zero
    have hN_le : N ≤ p ^ e - 1 := by
      have hpe : p ^ (e - 1) ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
      omega
    have hN_nu : N ≤ nu p f e := le_nu hN_le hN_not_mem
    have hnu_le := nu_div_le_fPureThreshold hp2 f e
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hPe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hpR e
    have hNR : (N : ℝ) ≤ (nu p f e : ℝ) := by exact_mod_cast hN_nu
    have hN_eq : (N : ℝ) / (p : ℝ) ^ e = 1 / (p : ℝ) - 1 / (p : ℝ) ^ e := by
      have hpe1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
      have hcast : (N : ℝ) = (p : ℝ) ^ (e - 1) - 1 := by
        simp only [N]
        rw [Nat.cast_sub hpe1]
        simp
      have hpeR : (p : ℝ) ^ e = (p : ℝ) * (p : ℝ) ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
      rw [hcast, sub_div]
      congr 1
      rw [hpeR]
      have hne1 : (p : ℝ) ^ (e - 1) ≠ 0 := ne_of_gt (pow_pos hpR _)
      field_simp [ne_of_gt hpR, hne1]
    have hstep : (N : ℝ) / (p : ℝ) ^ e ≤ (nu p f e : ℝ) / (p : ℝ) ^ e :=
      div_le_div_of_nonneg_right hNR hPe.le
    linarith

/-! ### Section 4: Main theorem `H2` -/

private theorem ne_zero_of_finite_milnorAlgebra {K : Type} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {f : Series K n} (hfin : Module.Finite K (MilnorAlgebra f)) : f ≠ 0 := by
  classical
  intro hf0
  subst hf0
  have hjac : jacobian (0 : Series K n) = ⊥ := by
    unfold jacobian
    rw [Ideal.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    exact map_zero _
  let z0 : Fin n := ⟨0, hn⟩
  have hli : LinearIndependent K (fun k : ℕ =>
      Ideal.Quotient.mkₐ K (jacobian (0 : Series K n)) ((MvPowerSeries.X z0 : Series K n) ^ k)) := by
    rw [linearIndependent_iff']
    intro s g hg k hk
    have hg' : Ideal.Quotient.mkₐ K (jacobian (0 : Series K n))
        (∑ m ∈ s, g m • (MvPowerSeries.X z0 : Series K n) ^ m) = 0 := by
      rw [map_sum, ← hg]
      exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hjac, Ideal.mem_bot] at hg'
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single z0 k)) hg'
    rw [map_zero, map_sum, Finset.sum_eq_single k] at hcoeff
    · rw [map_smul, MvPowerSeries.coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one] at hcoeff
      exact hcoeff
    · intro m _ hmk
      rw [map_smul, MvPowerSeries.coeff_X_pow, if_neg, smul_zero]
      intro heq
      have h1 := DFunLike.congr_fun heq z0
      simp at h1
      exact hmk h1.symm
    · intro hnot
      exact absurd hk hnot
  have hcard : Cardinal.aleph0 ≤ Module.rank K (MilnorAlgebra (0 : Series K n)) := by
    have h1 := hli.cardinal_le_rank
    simpa using h1
  have hlt : Module.rank K (MilnorAlgebra (0 : Series K n)) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 K _
  exact not_lt.mpr hcard hlt

theorem main : H2 := by
  classical
  intro p hp K _ _ _ n hn f _ hfin hfp hord μ t _ hinv
  have hp2 : 2 ≤ p := hp.two_le
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hf_ne : f ≠ 0 := ne_zero_of_finite_milnorAlgebra hn1 hfin
  have hord_ne_top : MvPowerSeries.order f ≠ ⊤ := by
    have hex : ∃ a : Fin n →₀ ℕ, MvPowerSeries.coeff a f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf_ne (MvPowerSeries.ext hcon)
    obtain ⟨a, ha⟩ := hex
    have hle := MvPowerSeries.order_le ha
    intro htop
    rw [htop] at hle
    exact not_lt.mpr hle (ENat.natCast_lt_top _)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, MvPowerSeries.order f = (d : ℕ∞) :=
    ⟨(MvPowerSeries.order f).toNat, (ENat.natCast_toNat hord_ne_top).symm⟩
  have hpd : p < d := hord d hd
  have hinv_d : 1 / (d : ℝ) < t - ((n : ℝ) - 1 - t) / (p : ℝ) := hinv d hd
  by_cases hd2 : p + 2 ≤ d
  · -- Case 1: `d ≥ p + 2`, so every partial derivative has order `≥ d - 1`
    have hpd_ord : ∀ i (a : Fin n →₀ ℕ), Finsupp.degree a < d - 1 →
        MvPowerSeries.coeff a (MvPowerSeries.pderiv K i f) = 0 := by
      intro i a ha
      rw [MvPowerSeries.coeff_pderiv]
      have hdeg : Finsupp.degree (a + Finsupp.single i 1) < d := by
        rw [map_add, Finsupp.degree_single]
        omega
      rw [(MvPowerSeries.order_eq_nat.mp hd).2 _ hdeg, zero_mul]
    have hμ : (d - 1) ^ n ≤ μ :=
      pow_le_finrank_of_order (by omega) hpd_ord hfin
    have hle := bound_le_inv_of_ge_add_two hp2 hn hd2 hμ
    exact absurd hinv_d (not_lt.mpr hle)
  · -- Case 2: `d = p + 1`
    have hdeq : d = p + 1 := by omega
    subst hdeq
    let C : Fin n → Fin n → K :=
      fun i j => MvPowerSeries.coeff (Finsupp.single i 1 + Finsupp.single j p) f
    -- Find a nonzero entry `C i₀ j₀ ≠ 0`
    obtain ⟨m_nz, hm_nz, hm_deg⟩ := (MvPowerSeries.order_eq_nat.mp hd).1
    have hm_ge : ∃ j₀ : Fin n, p ≤ m_nz j₀ := by
      by_contra hcon
      push Not at hcon
      exact hm_nz (coeff_eq_zero_of_mem_variablePowerIdeal hfp m_nz hcon)
    obtain ⟨j₀, hj₀⟩ := hm_ge
    have hex_i0 : ∃ i₀ : Fin n, m_nz = Finsupp.single i₀ 1 + Finsupp.single j₀ p := by
      by_cases hjp : m_nz j₀ = p + 1
      · refine ⟨j₀, ?_⟩
        have hsum_eq : ∑ k : Fin n, m_nz k = p + 1 := by rw [← Finsupp.degree_eq_sum]; exact hm_deg
        have hzero : ∀ k : Fin n, k ≠ j₀ → m_nz k = 0 := by
          intro k hkj
          have h2 : m_nz k + m_nz j₀ ≤ ∑ r : Fin n, m_nz r := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have hk : k ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
            have h3 := Finset.single_le_sum (f := fun r => m_nz r) (fun _ _ => Nat.zero_le _) hk
            omega
          omega
        ext k
        by_cases hkj : k = j₀
        · subst hkj; simp [hjp]; omega
        · rw [hzero k hkj, Finsupp.add_apply, Finsupp.single_eq_of_ne hkj,
            Finsupp.single_eq_of_ne hkj, add_zero]
      · have hmj : m_nz j₀ = p := by
          have hle : m_nz j₀ ≤ Finsupp.degree m_nz := Finsupp.le_degree j₀ m_nz
          omega
        have hsum_erase : ∑ k ∈ Finset.univ.erase j₀, m_nz k = 1 := by
          have h1 : m_nz j₀ + ∑ k ∈ Finset.univ.erase j₀, m_nz k = Finsupp.degree m_nz := by
            rw [Finsupp.degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          omega
        obtain ⟨i₀, hi_mem, hi_pos⟩ : ∃ i₀ ∈ Finset.univ.erase j₀, 0 < m_nz i₀ := by
          by_contra hcon
          push Not at hcon
          have h0 : ∑ k ∈ Finset.univ.erase j₀, m_nz k = 0 :=
            Finset.sum_eq_zero fun k hk => Nat.le_zero.mp (hcon k hk)
          omega
        have hij : i₀ ≠ j₀ := Finset.ne_of_mem_erase hi_mem
        have hmi : m_nz i₀ = 1 := by
          have hle := Finset.single_le_sum (f := fun k => m_nz k) (fun _ _ => Nat.zero_le _) hi_mem
          omega
        have hzero : ∀ k : Fin n, k ≠ i₀ → k ≠ j₀ → m_nz k = 0 := by
          intro k hki hkj
          have hk_mem : k ∈ (Finset.univ.erase j₀).erase i₀ :=
            Finset.mem_erase.mpr ⟨hki, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩⟩
          have h1 := Finset.add_sum_erase (Finset.univ.erase j₀) (fun r => m_nz r) hi_mem
          have h2 := Finset.single_le_sum (f := fun r => m_nz r) (fun _ _ => Nat.zero_le _) hk_mem
          omega
        refine ⟨i₀, ?_⟩
        ext k
        by_cases hki : k = i₀
        · subst hki; simp [hmi, Finsupp.single_eq_of_ne hij]
        · by_cases hkj : k = j₀
          · subst hkj; simp [hmj, Finsupp.single_eq_of_ne (Ne.symm hij)]
          · rw [hzero k hki hkj, Finsupp.add_apply, Finsupp.single_eq_of_ne hki,
              Finsupp.single_eq_of_ne hkj, add_zero]
    obtain ⟨i₀, hi₀_eq⟩ := hex_i0
    have hCi0j0 : C i₀ j₀ ≠ 0 := by
      simp only [C, ← hi₀_eq]
      exact hm_nz
    by_cases hrank2 : ∃ i₁ : Fin n, LinearIndependent K (fun b : Fin 2 =>
        if b = 0 then C i₀ else C i₁)
    · -- Subcase 2b: `rank(C) ≥ 2` → `fPureThreshold p f ≥ 1 / p ≥ B`
      obtain ⟨i₁, hli⟩ := hrank2
      exact le_trans (bound_le_inv_of_mem hp2 hn2 hfp hfin)
        (inv_p_le_fPureThreshold_of_rank_two hp hn1 hfp hd hli)
    · -- Subcase 2a: `rank(C) = 1` → `μ ≥ p * (p + 1) ^ p`, contradicting `1 / (p + 1) < B`
      push Not at hrank2
      have hcol : ∀ i : Fin n, ∃ r : K, ∀ j : Fin n, C i j = r * C i₀ j := by
        intro i
        have hdep := hrank2 i
        rw [Fintype.linearIndependent_iff] at hdep
        push Not at hdep
        obtain ⟨c, hcsum, b₀, hcb₀⟩ := hdep
        rw [Fin.sum_univ_two] at hcsum
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        rw [if_pos rfl, if_neg hne10] at hcsum
        by_cases hc1 : c 1 = 0
        · exfalso
          rw [hc1, zero_smul, add_zero] at hcsum
          have h0 : c 0 * C i₀ j₀ = 0 := by
            have := congrFun hcsum j₀
            simpa using this
          have hc0 : c 0 = 0 := (mul_eq_zero.mp h0).resolve_right hCi0j0
          fin_cases b₀
          · exact hcb₀ hc0
          · exact hcb₀ hc1
        · refine ⟨-(c 0 / c 1), fun j => ?_⟩
          have hj := congrFun hcsum j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
          field_simp [hc1]
          linear_combination hj
      choose r hr using hcol
      let g : Fin n → Series K n := fun i =>
        if i = i₀ then MvPowerSeries.pderiv K i₀ f
        else MvPowerSeries.pderiv K i f - MvPowerSeries.C (r i) * MvPowerSeries.pderiv K i₀ f
      have hspan_eq : Ideal.span (Set.range g) = jacobian f := by
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          simp only [g]
          by_cases hi : i = i₀
          · rw [if_pos hi]; exact Ideal.subset_span ⟨i₀, rfl⟩
          · rw [if_neg hi]
            exact Ideal.sub_mem _ (Ideal.subset_span ⟨i, rfl⟩)
              (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₀, rfl⟩))
        · unfold jacobian
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          by_cases hi : i = i₀
          · dsimp only
            rw [hi]
            have hgi0 : g i₀ = MvPowerSeries.pderiv K i₀ f := by simp [g]
            rw [← hgi0]
            exact Ideal.subset_span ⟨i₀, rfl⟩
          · dsimp only
            have hgi0 : g i₀ = MvPowerSeries.pderiv K i₀ f := by simp [g]
            have hgi : g i = MvPowerSeries.pderiv K i f -
                MvPowerSeries.C (r i) * MvPowerSeries.pderiv K i₀ f := by simp [g, hi]
            have hsum : MvPowerSeries.pderiv K i f = g i + MvPowerSeries.C (r i) * g i₀ := by
              rw [hgi, hgi0]; ring
            rw [hsum]
            exact Ideal.add_mem _ (Ideal.subset_span ⟨i, rfl⟩)
              (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₀, rfl⟩))
      let deg : Fin n → ℕ := fun i => if i = i₀ then p else p + 1
      have hdeg_pos : ∀ i, 1 ≤ deg i := fun i => by
        simp only [deg]; split_ifs <;> omega
      have hg_ord : ∀ i (a : Fin n →₀ ℕ), Finsupp.degree a < deg i →
          MvPowerSeries.coeff a (g i) = 0 := by
        intro i a ha
        have hpd_lt : ∀ k (b : Fin n →₀ ℕ), Finsupp.degree b < p →
            MvPowerSeries.coeff b (MvPowerSeries.pderiv K k f) = 0 := by
          intro k b hb
          rw [MvPowerSeries.coeff_pderiv]
          have hdegb : Finsupp.degree (b + Finsupp.single k 1) < p + 1 := by
            rw [map_add, Finsupp.degree_single]; omega
          rw [(MvPowerSeries.order_eq_nat.mp hd).2 _ hdegb, zero_mul]
        by_cases hi : i = i₀
        · rw [hi] at ha ⊢
          simp only [g, deg, ↓reduceIte] at ha ⊢
          exact hpd_lt i₀ a ha
        · simp only [g, deg, if_neg hi] at ha ⊢
          by_cases hlt : Finsupp.degree a < p
          · rw [map_sub, ← MvPowerSeries.smul_eq_C_mul, map_smul, hpd_lt i a hlt, hpd_lt i₀ a hlt,
              smul_zero, sub_zero]
          · have haeq : Finsupp.degree a = p := by omega
            by_cases hexj : ∃ j : Fin n, p ≤ a j
            · obtain ⟨j, hj⟩ := hexj
              have haj : a = Finsupp.single j p := by
                have hle : a j ≤ Finsupp.degree a := Finsupp.le_degree j a
                have hajp : a j = p := by omega
                have hsum_eq : ∑ k : Fin n, a k = p := by rw [← Finsupp.degree_eq_sum]; exact haeq
                have hzero : ∀ k : Fin n, k ≠ j → a k = 0 := by
                  intro k hkj
                  have h2 : a k + a j ≤ ∑ r : Fin n, a r := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                    have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
                    have h3 := Finset.single_le_sum (f := fun r => a r) (fun _ _ => Nat.zero_le _) hk
                    omega
                  omega
                ext k
                by_cases hkj : k = j
                · subst hkj; simp [hajp]
                · rw [hzero k hkj, Finsupp.single_eq_of_ne hkj]
              subst haj
              have hpd_single : ∀ k : Fin n,
                  MvPowerSeries.coeff (Finsupp.single j p) (MvPowerSeries.pderiv K k f) = C k j := by
                intro k
                rw [MvPowerSeries.coeff_pderiv, add_comm (Finsupp.single j p) (Finsupp.single k 1)]
                by_cases hkj : k = j
                · subst hkj
                  simp only [Finsupp.single_eq_same, CharP.cast_eq_zero, zero_add, mul_one, C]
                · rw [Finsupp.single_eq_of_ne hkj]
                  simp only [Nat.cast_zero, zero_add, mul_one, C]
              rw [map_sub, ← MvPowerSeries.smul_eq_C_mul, map_smul, hpd_single i, hpd_single i₀,
                smul_eq_mul, hr i j, sub_self]
            · push Not at hexj
              rw [map_sub, ← MvPowerSeries.smul_eq_C_mul, map_smul,
                coeff_eq_zero_of_mem_variablePowerIdeal (pderiv_mem_variablePowerIdeal hfp i) a hexj,
                coeff_eq_zero_of_mem_variablePowerIdeal (pderiv_mem_variablePowerIdeal hfp i₀) a hexj,
                smul_zero, sub_zero]
      have hfin_g : Module.Finite K (Series K n ⧸ Ideal.span (Set.range g)) := by
        rw [hspan_eq]; exact hfin
      have hprod_le : ∏ i : Fin n, deg i ≤ Module.finrank K (Series K n ⧸ Ideal.span (Set.range g)) :=
        prod_le_finrank_of_order hdeg_pos hg_ord hfin_g
      rw [hspan_eq] at hprod_le
      have hprod_eq : ∏ i : Fin n, deg i = p * (p + 1) ^ p := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        simp only [deg, ↓reduceIte]
        congr 1
        have hcongr : ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then p else p + 1) =
            ∏ _i ∈ Finset.univ.erase i₀, (p + 1) :=
          Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
        rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, hn, Nat.add_sub_cancel]
      rw [hprod_eq] at hprod_le
      have hle := bound_le_inv_of_rank_one hp2 hn hprod_le
      exact absurd hinv_d (not_lt.mpr hle)

end OMA.P_arxiv_2606_04014_R1_H2

theorem OMA.solution : OMA.R_arxiv_2606_04014_R1.H2 := OMA.P_arxiv_2606_04014_R1_H2.main
