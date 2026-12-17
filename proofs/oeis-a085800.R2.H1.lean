import OMAReductions.R_oeis_a085800_R2

-- Proof of oeis-a085800.R2.H1
-- Constructs the extended staircase partition and proves the beta-set reverse-complementation
-- sign-twist theorem for Frobenius polynomials: characterValue dual c = sgn(c) * characterValue base c.

open Finset MvPolynomial OMA.S_oeis_a085800 OMA.R_oeis_a085800_R2

namespace OMA_A085800_R2_H1

/-! ### Part 1: Frobenius evaluation and permutation sign -/

private noncomputable def V (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ ij ∈ (univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)

private noncomputable def P (n : ℕ) (c : Multiset ℕ) : MvPolynomial (Fin n) ℤ :=
  (c.map (fun r => ∑ j : Fin n, (X j : MvPolynomial (Fin n) ℤ) ^ r)).prod

private noncomputable def evalF {n : ℕ} (c : Multiset ℕ) (d : Fin n →₀ ℕ) : ℤ :=
  coeff d (V n * P n c)

private lemma rename_V_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rename σ (V n) = (Equiv.Perm.sign σ : ℤ) • V n := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul f x y hxy ih =>
    have hcomp : rename (Equiv.swap x y * f) (V n) = rename (Equiv.swap x y) (rename f (V n)) := by
      change rename ((Equiv.swap x y) ∘ f) (V n) = _
      rw [← rename_rename]
    rw [hcomp, ih, map_zsmul]
    have hsw : rename (Equiv.swap x y) (V n) = -V n := Vswap x y hxy
    rw [hsw, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg, Units.val_one]
    simp [smul_neg, neg_smul]

private lemma evalF_embDomain {n : ℕ} (c : Multiset ℕ) (d : Fin n →₀ ℕ) (σ : Equiv.Perm (Fin n)) :
    evalF c (d.embDomain σ.toEmbedding) = (Equiv.Perm.sign σ : ℤ) * evalF c d := by
  unfold evalF
  have H := coeff_rename_embDomain σ.toEmbedding (V n * P n c) d
  change coeff (d.embDomain σ.toEmbedding) (rename σ (V n * P n c)) = coeff d (V n * P n c) at H
  have hP : rename σ (P n c) = P n c := powersPerm c σ
  rw [map_mul, rename_V_perm, hP, smul_mul_assoc, coeff_smul, zsmul_eq_mul] at H
  have hH : (Equiv.Perm.sign σ : ℤ) * coeff (d.embDomain σ.toEmbedding) (V n * P n c) = coeff d (V n * P n c) := by
    simpa using H
  have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  calc coeff (d.embDomain σ.toEmbedding) (V n * P n c)
      = ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ)) * coeff (d.embDomain σ.toEmbedding) (V n * P n c) := by
          rw [hsq, one_mul]
    _ = (Equiv.Perm.sign σ : ℤ) * ((Equiv.Perm.sign σ : ℤ) * coeff (d.embDomain σ.toEmbedding) (V n * P n c)) := by
          ring
    _ = (Equiv.Perm.sign σ : ℤ) * coeff d (V n * P n c) := by rw [hH]

/-! ### Part 2: Canonical descending beta-vector and cycle-removal recursion -/

private noncomputable def descVec {n : ℕ} (S : Finset ℕ) (hS : S.card = n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => S.orderEmbOfFin hS i.rev)

private lemma descVec_apply {n : ℕ} (S : Finset ℕ) (hS : S.card = n) (i : Fin n) :
    descVec S hS i = S.orderEmbOfFin hS i.rev := rfl

private lemma descVec_strictAnti {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    StrictAnti (fun i : Fin n => descVec S hS i) := by
  intro i j hij
  simp only [descVec_apply]
  exact (S.orderEmbOfFin hS).strictMono (Fin.rev_lt_rev.mpr hij)

private lemma descVec_image {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    univ.image (fun i : Fin n => descVec S hS i) = S := by
  ext x
  simp only [mem_image, mem_univ, true_and, descVec_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem S hS i.rev
  · intro hx
    have hr := Finset.range_orderEmbOfFin S hS
    have hx' : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [hr]; exact hx
    obtain ⟨j, hj⟩ := hx'
    exact ⟨j.rev, by simpa using hj⟩

private lemma eq_descVec_of_strictAnti {n : ℕ} {d : Fin n →₀ ℕ} {S : Finset ℕ} (hS : S.card = n)
    (hanti : StrictAnti (fun i : Fin n => d i))
    (him : univ.image (fun i : Fin n => d i) = S) :
    d = descVec S hS := by
  let g : Fin n ↪o ℕ := OrderEmbedding.ofStrictMono (fun i : Fin n => d i.rev) (by
    intro i j hij
    exact hanti (Fin.rev_lt_rev.mpr hij))
  have hrange : ∀ i : Fin n, g i ∈ S := by
    intro i
    rw [← him]
    exact mem_image.mpr ⟨i.rev, mem_univ _, rfl⟩
  have huniq := Finset.orderEmbOfFin_unique hS hrange g.strictMono
  ext i
  rw [descVec_apply, ← congrFun huniq i.rev]
  change d i = d i.rev.rev
  simp

private noncomputable def betaVal (n : ℕ) (c : Multiset ℕ) (S : Finset ℕ) : ℤ :=
  if hS : S.card = n then evalF c (descVec S hS) else 0

private lemma betaVal_eq {n : ℕ} (c : Multiset ℕ) (S : Finset ℕ) (hS : S.card = n) :
    betaVal n c S = evalF c (descVec S hS) :=
  dif_pos hS

private lemma betaVal_zero_eq_zero_of_ne_range {n : ℕ} (S : Finset ℕ) (hS : S.card = n)
    (hne : S ≠ Finset.range n) : betaVal n 0 S = 0 := by
  rw [betaVal_eq 0 S hS]
  unfold evalF P
  simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
  have hex : ∃ i : Fin n, n ≤ descVec S hS i := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ Finset.range n := by
      rw [← descVec_image S hS]
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hall i)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hS]))
  obtain ⟨i0, hi0⟩ := hex
  rw [V, Vdet, Matrix.det_apply, coeff_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rw [coeff_smul]
  suffices h0 : coeff (descVec S hS) (∏ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ (i : ℕ)) = 0 by
    have h0' : coeff (descVec S hS) (∏ i : Fin n, Matrix.vandermonde (fun i => -(X i : MvPolynomial (Fin n) ℤ)) (σ i) i) = 0 := by
      simpa [Matrix.vandermonde_apply] using h0
    rw [h0', smul_zero]
  have hprod : (∏ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ (i : ℕ)) =
      C (∏ i : Fin n, (-1 : ℤ) ^ (i : ℕ)) *
        monomial (Finsupp.equivFunOnFinite.symm (fun k : Fin n => (σ.symm k : ℕ))) (1 : ℤ) := by
    have h1 : ∀ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ (i : ℕ) =
        C ((-1 : ℤ) ^ (i : ℕ)) * monomial (Finsupp.single (σ i) (i : ℕ)) (1 : ℤ) := by
      intro i
      rw [neg_eq_neg_one_mul, mul_pow, ← X_pow_eq_monomial, ← C_1, ← C_neg, ← map_pow]
    have hprod_mon : ∀ (s : Finset (Fin n)) (f : Fin n → (Fin n →₀ ℕ)),
        (∏ i ∈ s, monomial (f i) (1 : ℤ)) = monomial (∑ i ∈ s, f i) (1 : ℤ) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [monomial_zero']
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul, one_mul]
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, ← map_prod, hprod_mon]
    congr 1
    apply congrArg (fun d : Fin n →₀ ℕ => monomial d (1 : ℤ))
    ext k
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply]
    change (∑ x : Fin n, if σ x = k then (x : ℕ) else 0) = (σ.symm k : ℕ)
    rw [Finset.sum_eq_single (σ.symm k)]
    · simp
    · intro j _ hj
      rw [if_neg (fun h => hj (by rw [← h, Equiv.symm_apply_apply]))]
    · intro h; exact (h (mem_univ _)).elim
  rw [hprod, coeff_C_mul, coeff_monomial]
  have hneq : Finsupp.equivFunOnFinite.symm (fun k : Fin n => (σ.symm k : ℕ)) ≠ descVec S hS := by
    intro heq
    have := congrArg (fun f : Fin n →₀ ℕ => f i0) heq
    change (σ.symm i0 : ℕ) = descVec S hS i0 at this
    have hlt := (σ.symm i0).isLt
    omega
  rw [if_neg hneq, mul_zero]

private def shiftPerm {n : ℕ} (i a : ℕ) (hia : i + a < n) : Equiv.Perm (Fin n) :=
  match a with
  | 0 => 1
  | a + 1 =>
    shiftPerm i a (by omega) * Equiv.swap ⟨i + a, by omega⟩ ⟨i + a + 1, hia⟩

private lemma shiftPerm_sign {n : ℕ} (i a : ℕ) (hia : i + a < n) :
    (Equiv.Perm.sign (shiftPerm i a hia) : ℤ) = (-1 : ℤ) ^ a := by
  induction a with
  | zero => simp [shiftPerm]
  | succ a ih =>
    simp only [shiftPerm, Equiv.Perm.sign_mul]
    have hne : (⟨i + a, by omega⟩ : Fin n) ≠ ⟨i + a + 1, hia⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Equiv.Perm.sign_swap hne, Units.val_mul, Units.val_neg, Units.val_one, ih (by omega), pow_succ]

private lemma shiftPerm_apply {n : ℕ} (i a : ℕ) (hia : i + a < n) (k : Fin n) :
    (shiftPerm i a hia k).val =
      if k.val = i + a then i
      else if i ≤ k.val ∧ k.val < i + a then k.val + 1
      else k.val := by
  induction a generalizing k with
  | zero =>
    simp only [shiftPerm, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | succ a ih =>
    change (shiftPerm i a (by omega) (Equiv.swap ⟨i + a, by omega⟩ ⟨i + a + 1, hia⟩ k)).val = _
    rw [ih (by omega)]
    by_cases h1 : k = ⟨i + a, by omega⟩
    · subst h1
      simp only [Equiv.swap_apply_left]
      split_ifs <;> omega
    · by_cases h2 : k = ⟨i + a + 1, hia⟩
      · subst h2
        simp only [Equiv.swap_apply_right]
        split_ifs <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hk1 : k.val ≠ i + a := fun h => h1 (Fin.ext h)
        have hk2 : k.val ≠ i + a + 1 := fun h => h2 (Fin.ext h)
        split_ifs <;> omega

private lemma betaVal_cons {n : ℕ} (r : ℕ) (hr : 0 < r) (c : Multiset ℕ)
    (S : Finset ℕ) (hS : S.card = n) :
    betaVal n (r ::ₘ c) S =
      ∑ x ∈ S.filter (fun x => r ≤ x ∧ x - r ∉ S),
        (-1 : ℤ) ^ (S.filter (fun y => x - r < y ∧ y < x)).card *
          betaVal n c (insert (x - r) (S.erase x)) := by
  classical
  rw [betaVal_eq (r ::ₘ c) S hS]
  let d := descVec S hS
  have hanti : StrictAnti (fun i : Fin n => d i) := descVec_strictAnti S hS
  have him : univ.image (fun i : Fin n => d i) = S := descVec_image S hS
  have hexp : V n * P n (r ::ₘ c) = ∑ i : Fin n, (V n * P n c) * X i ^ r := by
    simp [V, P, Finset.mul_sum, Finset.sum_mul, mul_comm, mul_assoc]
  have hsum_i : evalF (r ::ₘ c) d =
      ∑ i : Fin n, if r ≤ d i then evalF c (d - Finsupp.single i r) else 0 := by
    unfold evalF
    rw [hexp, coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [X_pow_eq_monomial, coeff_mul_monomial']
    have hiff : Finsupp.single i r ≤ d ↔ r ≤ d i := by
      constructor
      · intro h; simpa using h i
      · intro h j
        by_cases hji : j = i
        · subst hji; simpa using h
        · simp [hji]
    simp only [mul_one, hiff]
  rw [hsum_i, ← Finset.sum_filter]
  -- Drop indices i with d i - r ∈ S (they vanish by collision)
  have hdrop :
      (∑ i ∈ univ.filter (fun i : Fin n => r ≤ d i), evalF c (d - Finsupp.single i r)) =
      ∑ i ∈ univ.filter (fun i : Fin n => r ≤ d i ∧ d i - r ∉ S), evalF c (d - Finsupp.single i r) := by
    symm
    apply Finset.sum_subset
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
    · intro i hi hnot
      have hri : r ≤ d i := (mem_filter.mp hi).2
      have hmem : d i - r ∈ S := by
        by_contra hc
        exact hnot (mem_filter.mpr ⟨mem_univ _, hri, hc⟩)
      rw [← him] at hmem
      obtain ⟨j, _, hj⟩ := mem_image.mp hmem
      have hij : i ≠ j := by
        intro heq; subst heq; omega
      exact collide_shift d r c i j hij hj.symm
  rw [hdrop]
  -- Biject i with x = d i ∈ S.filter (fun x => r ≤ x ∧ x - r ∉ S)
  apply Finset.sum_nbij (fun i : Fin n => d i)
  · intro i hi
    obtain ⟨_, hri, hnot⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨by rw [← him]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩, hri, hnot⟩
  · intro i1 _ i2 _ heq
    exact hanti.injective heq
  · intro x hx
    obtain ⟨hxS, hrx, hnot⟩ := mem_filter.mp hx
    rw [← him] at hxS
    obtain ⟨i, _, hi⟩ := mem_image.mp hxS
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ hrx, hi.symm ▸ hnot⟩, hi⟩
  · intro i hi
    obtain ⟨_, hri, hnot⟩ := mem_filter.mp hi
    let x := d i
    let d' := d - Finsupp.single i r
    let S' := insert (x - r) (S.erase x)
    let a := (S.filter (fun y => x - r < y ∧ y < x)).card
    have hxS : x ∈ S := by rw [← him]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    have hS' : S'.card = n := by
      rw [card_insert_of_notMem (fun hm => hnot (mem_of_mem_erase hm)), card_erase_of_mem hxS]
      have hpos : 0 < S.card := card_pos.mpr ⟨x, hxS⟩
      omega
    -- Identify the elements strictly between x - r and x with indices i+1, ..., i+a
    have hbet_img :
        S.filter (fun y => x - r < y ∧ y < x) =
        (univ.filter (fun j : Fin n => x - r < d j ∧ d j < x)).image (fun j => d j) := by
      ext y
      simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hyS, h1, h2⟩
        rw [← him] at hyS
        obtain ⟨j, _, rfl⟩ := mem_image.mp hyS
        exact ⟨j, ⟨h1, h2⟩, rfl⟩
      · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
        exact ⟨by rw [← him]; exact mem_image.mpr ⟨j, mem_univ _, rfl⟩, h1, h2⟩
    have ha_eq : a = (univ.filter (fun j : Fin n => x - r < d j ∧ d j < x)).card := by
      dsimp only [a]
      rw [hbet_img, card_image_of_injective _ hanti.injective]
    have hia : i.val + a < n := by
      have hsub : univ.filter (fun j : Fin n => x - r < d j ∧ d j < x) ⊆
          univ.filter (fun j : Fin n => i.val < j.val) := by
        intro j hj
        have hlt : d j < d i := (mem_filter.mp hj).2.2
        have hij : i < j := by
          rcases lt_trichotomy i j with h | rfl | h
          · exact h
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (hanti h) (not_lt.mpr hlt.le)
        exact mem_filter.mpr ⟨mem_univ _, hij⟩
      have hle := card_le_card hsub
      have hcard_gt : (univ.filter (fun j : Fin n => i.val < j.val)).card = n - 1 - i.val := by
        have hbij : (univ.filter (fun j : Fin n => i.val < j.val)).image Fin.val =
            Ioo i.val n := by
          ext m
          simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ioo]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
        rw [← card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ioo]
        omega
      have hi_lt := i.isLt
      omega
    -- Show the filter of indices j with x - r < d j < x is exactly {j | i < j ≤ i + a}
    have hbet_iff : ∀ j : Fin n, (x - r < d j ∧ d j < x) ↔ (i.val < j.val ∧ j.val ≤ i.val + a) := by
      have hset : univ.filter (fun j : Fin n => x - r < d j ∧ d j < x) =
          univ.filter (fun j : Fin n => i.val < j.val ∧ j.val ≤ i.val + a) := by
        -- Both sets are prefixes of {j | i < j} with the same cardinality a!
        have hcard_rhs : (univ.filter (fun j : Fin n => i.val < j.val ∧ j.val ≤ i.val + a)).card = a := by
          have hbij : (univ.filter (fun j : Fin n => i.val < j.val ∧ j.val ≤ i.val + a)).image Fin.val =
              Ioc i.val (i.val + a) := by
            ext m
            simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ioc]
            constructor
            · rintro ⟨j, h, rfl⟩; exact h
            · rintro ⟨h1, h2⟩; exact ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩
          rw [← card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ioc]
          omega
        by_contra hne
        -- Since LHS and RHS have equal cardinality a, there exist j1 ∈ LHS \ RHS and j2 ∈ RHS \ LHS
        have hnot_sub : ¬ (univ.filter (fun j : Fin n => x - r < d j ∧ d j < x) ⊆
            univ.filter (fun j : Fin n => i.val < j.val ∧ j.val ≤ i.val + a)) := by
          intro hsub
          exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [← ha_eq, hcard_rhs]))
        rw [Finset.not_subset] at hnot_sub
        obtain ⟨j1, hj1L, hj1R⟩ := hnot_sub
        have hj1_lt : d j1 < d i := (mem_filter.mp hj1L).2.2
        have hj1_gt : x - r < d j1 := (mem_filter.mp hj1L).2.1
        have hi_lt_j1 : i.val < j1.val := by
          rcases lt_trichotomy i j1 with h | rfl | h
          · exact h
          · exact absurd hj1_lt (lt_irrefl _)
          · exact absurd (hanti h) (not_lt.mpr hj1_lt.le)
        have hj1_big : i.val + a < j1.val := by
          by_contra hle
          exact hj1R (mem_filter.mpr ⟨mem_univ _, hi_lt_j1, by omega⟩)
        -- Every j with i < j ≤ i + a has j < j1, hence d j > d j1 > x - r and d j < d i = x
        have hsub2 : univ.filter (fun j : Fin n => i.val < j.val ∧ j.val ≤ i.val + a) ⊆
            univ.filter (fun j : Fin n => x - r < d j ∧ d j < x) := by
          intro j hj
          obtain ⟨_, h1, h2⟩ := mem_filter.mp hj
          have hjj1 : j < j1 := by change j.val < j1.val; omega
          have hij : i < j := h1
          exact mem_filter.mpr ⟨mem_univ _, hj1_gt.trans (hanti hjj1), hanti hij⟩
        exact hne (Finset.eq_of_subset_of_card_le hsub2 (by rw [← ha_eq, hcard_rhs])).symm
      intro j
      have := Finset.ext_iff.mp hset j
      simpa only [mem_filter, mem_univ, true_and] using this
    -- Apply permutation τ = (shiftPerm i.val a hia).symm to d'
    let τ : Equiv.Perm (Fin n) := (shiftPerm i.val a hia).symm
    let e := d'.embDomain τ.toEmbedding
    have he_apply : ∀ k : Fin n, e k = d' (shiftPerm i.val a hia k) := by
      intro k
      have hk : k = τ (shiftPerm i.val a hia k) := by simp [τ]
      conv_lhs => rw [hk]
      exact Finsupp.embDomain_apply_self τ.toEmbedding d' (shiftPerm i.val a hia k)
    have hd'_apply : ∀ k : Fin n, d' k = if k = i then x - r else d k := by
      intro k
      simp only [d', Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hki : k = i
      · subst hki; simp [x]
      · simp [hki, Ne.symm hki]
    have he_val : ∀ k : Fin n, e k =
        if k.val = i.val + a then x - r
        else if h : i.val ≤ k.val ∧ k.val < i.val + a then d ⟨k.val + 1, by omega⟩
        else d k := by
      intro k
      rw [he_apply k, hd'_apply]
      have hsp := shiftPerm_apply i.val a hia k
      by_cases h2 : k.val = i.val + a
      · rw [if_pos h2]
        have hspi : shiftPerm i.val a hia k = i := Fin.ext (by rw [hsp, if_pos h2])
        rw [if_pos hspi]
      · rw [if_neg h2]
        by_cases h3 : i.val ≤ k.val ∧ k.val < i.val + a
        · rw [dif_pos h3]
          have hspv : (shiftPerm i.val a hia k).val = k.val + 1 := by rw [hsp, if_neg h2, if_pos h3]
          have hne : shiftPerm i.val a hia k ≠ i := fun h => by
            have := congrArg Fin.val h; omega
          rw [if_neg hne]
          exact congrArg d (Fin.ext hspv)
        · rw [dif_neg h3]
          have hspv : (shiftPerm i.val a hia k).val = k.val := by rw [hsp, if_neg h2, if_neg h3]
          have hne : shiftPerm i.val a hia k ≠ i := fun h => by
            have := congrArg Fin.val h; omega
          rw [if_neg hne]
          exact congrArg d (Fin.ext hspv)
    have he_anti : StrictAnti (fun k : Fin n => e k) := by
      intro k1 k2 hk
      change e k2 < e k1
      have h1_lt : ∀ k : Fin n, i.val < k.val → k.val ≤ i.val + a → x - r < d k ∧ d k < x :=
        fun k h1 h2 => (hbet_iff k).mpr ⟨h1, h2⟩
      have h2_lt : ∀ k : Fin n, i.val + a < k.val → d k < x - r := by
        intro k hk'
        have hnotbet : ¬ (x - r < d k ∧ d k < x) := fun h => by
          have := (hbet_iff k).mp h; omega
        have hdk_lt_x : d k < x := hanti (show i < k by change i.val < k.val; omega)
        have hdk_ne : d k ≠ x - r := fun heq => hnot (by rw [← heq, ← him]; exact mem_image.mpr ⟨k, mem_univ _, rfl⟩)
        omega
      have h0_gt : ∀ k : Fin n, k.val < i.val → x < d k :=
        fun k hk' => hanti (show k < i by exact hk')
      have hk_val : k1.val < k2.val := hk
      have he1_eq : k1.val = i.val + a → e k1 = x - r := fun h => by rw [he_val, if_pos h]
      have he1_mid : ∀ h : i.val ≤ k1.val ∧ k1.val < i.val + a, e k1 = d ⟨k1.val + 1, by omega⟩ :=
        fun h => by rw [he_val, if_neg (by omega), dif_pos h]
      have he1_out : k1.val < i.val ∨ i.val + a < k1.val → e k1 = d k1 :=
        fun h => by rw [he_val, if_neg (by omega), dif_neg (by omega)]
      have he2_eq : k2.val = i.val + a → e k2 = x - r := fun h => by rw [he_val, if_pos h]
      have he2_mid : ∀ h : i.val ≤ k2.val ∧ k2.val < i.val + a, e k2 = d ⟨k2.val + 1, by omega⟩ :=
        fun h => by rw [he_val, if_neg (by omega), dif_pos h]
      have he2_out : k2.val < i.val ∨ i.val + a < k2.val → e k2 = d k2 :=
        fun h => by rw [he_val, if_neg (by omega), dif_neg (by omega)]
      by_cases h1lt : k1.val < i.val
      · rw [he1_out (Or.inl h1lt)]
        by_cases h2lt : k2.val < i.val
        · rw [he2_out (Or.inl h2lt)]; exact hanti hk
        · by_cases h2mid : k2.val < i.val + a
          · rw [he2_mid ⟨by omega, h2mid⟩]
            exact hanti (show k1 < ⟨k2.val + 1, by omega⟩ by change k1.val < k2.val + 1; omega)
          · by_cases h2eq : k2.val = i.val + a
            · rw [he2_eq h2eq]; have := h0_gt k1 h1lt; omega
            · rw [he2_out (Or.inr (by omega))]; exact hanti hk
      · by_cases h1mid : k1.val < i.val + a
        · rw [he1_mid ⟨by omega, h1mid⟩]
          by_cases h2mid : k2.val < i.val + a
          · rw [he2_mid ⟨by omega, h2mid⟩]
            exact hanti (show (⟨k1.val + 1, by omega⟩ : Fin n) < ⟨k2.val + 1, by omega⟩ by change k1.val + 1 < k2.val + 1; omega)
          · by_cases h2eq : k2.val = i.val + a
            · rw [he2_eq h2eq]
              exact (h1_lt ⟨k1.val + 1, by omega⟩ (by show i.val < k1.val + 1; omega)
                (by show k1.val + 1 ≤ i.val + a; omega)).1
            · rw [he2_out (Or.inr (by omega))]
              have ha' := (h1_lt ⟨k1.val + 1, by omega⟩ (by show i.val < k1.val + 1; omega)
                (by show k1.val + 1 ≤ i.val + a; omega)).1
              have hb' := h2_lt k2 (by omega)
              omega
        · by_cases h1eq : k1.val = i.val + a
          · rw [he1_eq h1eq, he2_out (Or.inr (by omega))]
            exact h2_lt k2 (by omega)
          · rw [he1_out (Or.inr (by omega)), he2_out (Or.inr (by omega))]
            exact hanti hk
    have he_im : univ.image (fun k : Fin n => e k) = S' := by
      ext y
      simp only [mem_image, mem_univ, true_and, S', mem_insert, mem_erase]
      constructor
      · rintro ⟨k, rfl⟩
        rw [he_apply k, hd'_apply]
        split_ifs with hsp
        · exact Or.inl rfl
        · right
          refine ⟨fun heq => hsp (hanti.injective heq), ?_⟩
          rw [← him]; exact mem_image.mpr ⟨shiftPerm i.val a hia k, mem_univ _, rfl⟩
      · rintro (rfl | ⟨hne, hyS⟩)
        · refine ⟨⟨i.val + a, hia⟩, ?_⟩
          rw [he_val]; simp
        · rw [← him] at hyS
          obtain ⟨j, _, rfl⟩ := mem_image.mp hyS
          have hji : j ≠ i := fun h => hne (by rw [h])
          refine ⟨(shiftPerm i.val a hia).symm j, ?_⟩
          rw [he_apply, Equiv.apply_symm_apply, hd'_apply, if_neg hji]
    have he_eq : e = descVec S' hS' := eq_descVec_of_strictAnti hS' he_anti he_im
    have hsign_τ : (Equiv.Perm.sign τ : ℤ) = (-1 : ℤ) ^ a := by
      change (Equiv.Perm.sign (shiftPerm i.val a hia)⁻¹ : ℤ) = (-1 : ℤ) ^ a
      rw [Equiv.Perm.sign_inv]
      exact shiftPerm_sign i.val a hia
    have heval := evalF_embDomain c d' τ
    change evalF c e = (Equiv.Perm.sign τ : ℤ) * evalF c d' at heval
    rw [he_eq, hsign_τ] at heval
    have hsq : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
      rw [← mul_pow]; norm_num
    rw [betaVal_eq c S' hS']
    calc evalF c d'
        = ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a) * evalF c d' := by rw [hsq, one_mul]
      _ = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ a * evalF c d') := by ring
      _ = (-1 : ℤ) ^ a * evalF c (descVec S' hS') := by rw [← heval]

/-! ### Part 3: Reversed-complement sign-twist theorem -/

private def revComp (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (2 * n) \ S).image (fun y => 2 * n - 1 - y)

private lemma mem_revComp {n : ℕ} {S : Finset ℕ} {y : ℕ} :
    y ∈ revComp n S ↔ y < 2 * n ∧ 2 * n - 1 - y ∉ S := by
  simp only [revComp, mem_image, mem_sdiff, mem_range]
  constructor
  · rintro ⟨z, ⟨hz, hzS⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    have : 2 * n - 1 - (2 * n - 1 - z) = z := by omega
    rwa [this]
  · rintro ⟨hy, hnot⟩
    exact ⟨2 * n - 1 - y, ⟨by omega, hnot⟩, by omega⟩

private lemma revComp_subset {n : ℕ} (S : Finset ℕ) : revComp n S ⊆ Finset.range (2 * n) := by
  intro y hy
  exact mem_range.mpr (mem_revComp.mp hy).1

private lemma revComp_card {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range (2 * n)) (hS : S.card = n) :
    (revComp n S).card = n := by
  unfold revComp
  rw [card_image_of_injOn]
  · rw [card_sdiff_of_subset hsub, card_range, hS]; omega
  · intro x hx y hy heq
    dsimp only at heq
    have hx' := mem_range.mp (mem_sdiff.mp hx).1
    have hy' := mem_range.mp (mem_sdiff.mp hy).1
    omega

private lemma revComp_range (n : ℕ) : revComp n (Finset.range n) = Finset.range n := by
  ext y
  rw [mem_revComp, mem_range, mem_range]
  omega

private lemma betaVal_revComp {n : ℕ} (c : Multiset ℕ) (hc : ∀ r ∈ c, 0 < r) :
    ∀ S : Finset ℕ, S ⊆ Finset.range (2 * n) → S.card = n →
      betaVal n c (revComp n S) =
        (c.map (fun r => (-1 : ℤ) ^ (r - 1))).prod * betaVal n c S := by
  induction c using Multiset.induction_on with
  | empty =>
    intro S hsub hS
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
    have hS' : (revComp n S).card = n := revComp_card hsub hS
    by_cases hR : S = Finset.range n
    · subst hR; rw [revComp_range]
    · have hR' : revComp n S ≠ Finset.range n := by
        intro heq
        apply hR
        ext y
        have h1 := Finset.ext_iff.mp heq (2 * n - 1 - y)
        rw [mem_revComp, mem_range] at h1
        rw [mem_range]
        by_cases hy : y < 2 * n
        · have heq2 : 2 * n - 1 - (2 * n - 1 - y) = y := by omega
          rw [heq2] at h1
          constructor
          · intro hyS
            by_contra hyn
            have : y ∉ S := (h1.mpr (by omega)).2
            exact this hyS
          · intro hyn
            by_contra hyS
            have : 2 * n - 1 - y < n := h1.mp ⟨by omega, hyS⟩
            omega
        · constructor
          · intro hyS; exact absurd (mem_range.mp (hsub hyS)) hy
          · intro hyn; omega
      rw [betaVal_zero_eq_zero_of_ne_range _ hS hR, betaVal_zero_eq_zero_of_ne_range _ hS' hR']
  | cons r c ih =>
    intro S hsub hS
    have hr : 0 < r := hc r (Multiset.mem_cons_self r c)
    have hc' : ∀ r' ∈ c, 0 < r' := fun r' hr' => hc r' (Multiset.mem_cons_of_mem hr')
    have hS' : (revComp n S).card = n := revComp_card hsub hS
    rw [betaVal_cons r hr c (revComp n S) hS', betaVal_cons r hr c S hS]
    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.mul_sum]
    symm
    apply Finset.sum_nbij (fun x => 2 * n - 1 - (x - r))
    · intro x hx
      obtain ⟨hxS, hrx, hnot⟩ := mem_filter.mp hx
      have hxlt : x < 2 * n := mem_range.mp (hsub hxS)
      rw [mem_filter, mem_revComp, mem_revComp]
      refine ⟨⟨by omega, by rwa [show 2 * n - 1 - (2 * n - 1 - (x - r)) = x - r by omega]⟩, by omega, ?_⟩
      rintro ⟨_, hnot2⟩
      have heq : 2 * n - 1 - (2 * n - 1 - (x - r) - r) = x := by omega
      rw [heq] at hnot2
      exact hnot2 hxS
    · intro x1 hx1 x2 hx2 heq
      dsimp only at heq
      have h1 := mem_range.mp (hsub (mem_filter.mp hx1).1)
      have h2 := mem_range.mp (hsub (mem_filter.mp hx2).1)
      have hr1 := (mem_filter.mp hx1).2.1
      have hr2 := (mem_filter.mp hx2).2.1
      omega
    · intro y hy
      obtain ⟨hyR, hry, hnotR⟩ := mem_filter.mp hy
      obtain ⟨hylt, hy_notS⟩ := mem_revComp.mp hyR
      have hxS : 2 * n - 1 - (y - r) ∈ S := by
        by_contra hnot
        exact hnotR (mem_revComp.mpr ⟨by omega, hnot⟩)
      refine ⟨2 * n - 1 - (y - r), mem_filter.mpr ⟨hxS, by omega, ?_⟩, ?_⟩
      · rwa [show 2 * n - 1 - (y - r) - r = 2 * n - 1 - y by omega]
      · dsimp only; omega
    · intro x hx
      obtain ⟨hxS, hrx, hnot⟩ := mem_filter.mp hx
      have hxlt : x < 2 * n := mem_range.mp (hsub hxS)
      let y := 2 * n - 1 - (x - r)
      let S1 := insert (x - r) (S.erase x)
      have hS1_sub : S1 ⊆ Finset.range (2 * n) := by
        intro z hz
        simp only [S1, mem_insert, mem_erase] at hz
        rcases hz with rfl | ⟨_, hzS⟩
        · exact mem_range.mpr (by omega)
        · exact hsub hzS
      have hS1_card : S1.card = n := by
        rw [card_insert_of_notMem (fun hm => hnot (mem_of_mem_erase hm)), card_erase_of_mem hxS]
        have hpos : 0 < S.card := card_pos.mpr ⟨x, hxS⟩
        omega
      have hrev_eq : revComp n S1 = insert (y - r) ((revComp n S).erase y) := by
        ext z
        simp only [mem_revComp, mem_insert, mem_erase, S1]
        constructor
        · rintro ⟨hz, hnot1⟩
          push Not at hnot1
          obtain ⟨hz1, hz2⟩ := hnot1
          by_cases hzx : 2 * n - 1 - z = x
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, hz, hz2 hzx⟩
        · rintro (rfl | ⟨hzy, hz, hnotS⟩)
          · refine ⟨by omega, ?_⟩
            rintro (heq | ⟨hne, _⟩)
            · omega
            · exact hne (by omega)
          · refine ⟨hz, ?_⟩
            rintro (heq | ⟨_, hzS⟩)
            · exact hzy (by omega)
            · exact hnotS hzS
      -- Count between x - r and x vs between y - r and y
      have hcnt :
          (S.filter (fun z => x - r < z ∧ z < x)).card +
          ((revComp n S).filter (fun z => y - r < z ∧ z < y)).card = r - 1 := by
        have hbij : ((revComp n S).filter (fun z => y - r < z ∧ z < y)).card =
            ((Finset.range (2 * n) \ S).filter (fun w => x - r < w ∧ w < x)).card := by
          apply Finset.card_bij (fun z _ => 2 * n - 1 - z)
          · intro z hz
            obtain ⟨hzR, h1, h2⟩ := mem_filter.mp hz
            obtain ⟨hzlt, hnotS⟩ := mem_revComp.mp hzR
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega), hnotS⟩, by omega, by omega⟩
          · intro z1 hz1 z2 hz2 heq
            have h1 := (mem_revComp.mp (mem_filter.mp hz1).1).1
            have h2 := (mem_revComp.mp (mem_filter.mp hz2).1).1
            omega
          · intro w hw
            obtain ⟨hwD, h1, h2⟩ := mem_filter.mp hw
            obtain ⟨hwlt, hwS⟩ := mem_sdiff.mp hwD
            have hwlt' := mem_range.mp hwlt
            refine ⟨2 * n - 1 - w, mem_filter.mpr ⟨mem_revComp.mpr ⟨by omega, ?_⟩, by omega, by omega⟩, by omega⟩
            rwa [show 2 * n - 1 - (2 * n - 1 - w) = w by omega]
        rw [hbij]
        have hdisj : Disjoint (S.filter (fun z => x - r < z ∧ z < x))
            ((Finset.range (2 * n) \ S).filter (fun w => x - r < w ∧ w < x)) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        rw [← card_union_of_disjoint hdisj]
        have hunion : S.filter (fun z => x - r < z ∧ z < x) ∪
            (Finset.range (2 * n) \ S).filter (fun w => x - r < w ∧ w < x) =
            Ioo (x - r) x := by
          ext z
          simp only [mem_union, mem_filter, mem_sdiff, mem_range, mem_Ioo]
          constructor
          · rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hzS : z ∈ S
            · exact Or.inl ⟨hzS, h1, h2⟩
            · exact Or.inr ⟨⟨by omega, hzS⟩, h1, h2⟩
        rw [hunion, Nat.card_Ioo]
        omega
      have hsign_eq : (-1 : ℤ) ^ ((revComp n S).filter (fun z => y - r < z ∧ z < y)).card =
          (-1 : ℤ) ^ (r - 1) * (-1 : ℤ) ^ (S.filter (fun z => x - r < z ∧ z < x)).card := by
        set a := (S.filter (fun z => x - r < z ∧ z < x)).card
        set b := ((revComp n S).filter (fun z => y - r < z ∧ z < y)).card
        have hab : r - 1 = a + b := by omega
        have hsq : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by rw [← mul_pow]; norm_num
        rw [hab, pow_add]
        calc (-1 : ℤ) ^ b = (-1 : ℤ) ^ b * ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a) := by rw [hsq, mul_one]
          _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * (-1 : ℤ) ^ a := by ring
      have hih := ih hc' S1 hS1_sub hS1_card
      rw [hrev_eq] at hih
      change (-1 : ℤ) ^ (r - 1) * (c.map (fun r => (-1 : ℤ) ^ (r - 1))).prod *
          ((-1 : ℤ) ^ (S.filter (fun z => x - r < z ∧ z < x)).card * betaVal n c S1) =
        (-1 : ℤ) ^ ((revComp n S).filter (fun z => y - r < z ∧ z < y)).card *
          betaVal n c (insert (y - r) ((revComp n S).erase y))
      rw [hih, hsign_eq]
      ring

/-! ### Part 4: Extended staircase partition and conjugate beta-set identity -/

private def extList (k : ℕ) : List ℕ :=
  (k + 2) :: (List.range (k - 1)).map (fun t => k - 1 - t)

private lemma extList_length {k : ℕ} (hk : 1 ≤ k) : (extList k).length = k := by
  simp [extList]; omega

private lemma extList_getD {k i : ℕ} (hk : 2 ≤ k) :
    ((extList k)[i]?).getD 0 = extendedStaircase k i := by
  unfold extList extendedStaircase
  cases i with
  | zero => simp
  | succ i =>
    simp only [List.getElem?_cons_succ, Nat.succ_ne_zero, if_false]
    by_cases hi : i < k - 1
    · rw [List.getElem?_map, List.getElem?_range hi]
      simp only [Option.map_some, Option.getD_some]
      omega
    · have hlen : ((List.range (k - 1)).map (fun t => k - 1 - t)).length ≤ i := by
        simp; omega
      rw [List.getElem?_eq_none hlen]
      simp only [Option.getD_none]
      omega

private lemma extList_pairwise {k : ℕ} (hk : 2 ≤ k) : (extList k).Pairwise (· ≥ ·) := by
  unfold extList
  rw [List.pairwise_cons]
  constructor
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at ht
    omega
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {a b} hab => by omega)

private lemma extList_sum {k : ℕ} (hk : 2 ≤ k) : (extList k).sum = k * (k + 1) / 2 + 2 := by
  unfold extList
  rw [List.sum_cons]
  have hsum_range : ∀ m : ℕ, ((List.range m).map (fun t => m - t)).sum = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hcons : (List.range (m + 1)).map (fun t => m + 1 - t) =
          (m + 1) :: (List.range m).map (fun t => m - t) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.sub_zero, Function.comp_def, Nat.succ_eq_add_one, Nat.add_sub_add_right]
      rw [hcons, List.sum_cons, ih]
      have hev : Even (m * (m + 1)) := Nat.even_mul_succ_self m
      have hev2 : Even ((m + 1) * (m + 1 + 1)) := Nat.even_mul_succ_self (m + 1)
      have h1 := Nat.div_mul_cancel hev.two_dvd
      have h2 := Nat.div_mul_cancel hev2.two_dvd
      have halg : 2 * (m + 1) + m * (m + 1) = (m + 1) * (m + 1 + 1) := by ring
      omega
  rw [hsum_range (k - 1)]
  have hkm : (k - 1) * (k - 1 + 1) = (k - 1) * k := by congr 1; omega
  rw [hkm]
  have hev1 : Even ((k - 1) * k) := by
    have := Nat.even_mul_succ_self (k - 1)
    rwa [show k - 1 + 1 = k by omega] at this
  have hev2 : Even (k * (k + 1)) := Nat.even_mul_succ_self k
  have h1 := Nat.div_mul_cancel hev1.two_dvd
  have h2 := Nat.div_mul_cancel hev2.two_dvd
  have halg : 2 * (k + 2) + (k - 1) * k = k * (k + 1) + 4 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

private lemma extList_pos {k : ℕ} (x : ℕ) (hx : x ∈ extList k) : x ≠ 0 := by
  unfold extList at hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · omega
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx'
    rw [List.mem_range] at ht
    omega

private def mkBase {k : ℕ} (hk : 6 ≤ k) : Nat.Partition (k * (k + 1) / 2 + 2) where
  parts := (extList k : Multiset ℕ)
  parts_pos := fun {x} hx => Nat.pos_of_ne_zero (extList_pos x hx)
  parts_sum := by simpa using extList_sum (by omega : 2 ≤ k)

private lemma rowLength_mkBase {k : ℕ} (hk : 6 ≤ k) (i : ℕ) :
    rowLength (mkBase hk) i = extendedStaircase k i := by
  unfold rowLength mkBase
  have hsort : ((extList k : Multiset ℕ).sort (· ≥ ·)) = extList k := by
    have hperm : ((extList k : Multiset ℕ).sort (· ≥ ·)).Perm (extList k) := by
      rw [Multiset.coe_sort]
      exact List.mergeSort_perm _ _
    have hp1 : ((extList k : Multiset ℕ).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
      Multiset.pairwise_sort _ _
    have hp2 : (extList k).Pairwise (· ≥ ·) := extList_pairwise (by omega)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hp1 hp2
  rw [hsort]
  exact extList_getD (by omega)

private lemma extendedStaircase_antitone (k : ℕ) : Antitone (extendedStaircase k) := by
  intro a b hab
  unfold extendedStaircase
  split_ifs <;> omega

private lemma betaSet_conjugate {n : ℕ} (lam mu : ℕ → ℕ)
    (hanti : Antitone lam) (hle : ∀ i < n, lam i ≤ n)
    (hmu : ∀ i < n, mu i = ((Finset.range n).filter (fun j => i < lam j)).card) :
    (univ : Finset (Fin n)).image (fun i => mu i.val + (n - 1 - i.val)) =
      revComp n ((univ : Finset (Fin n)).image (fun i => lam i.val + (n - 1 - i.val))) := by
  have hmu_anti : AntitoneOn mu {i | i < n} := by
    intro a ha b hb hab
    rw [hmu a ha, hmu b hb]
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, lt_of_le_of_lt hab (mem_filter.mp hj).2⟩
  have hlam_inj : Function.Injective (fun i : Fin n => lam i.val + (n - 1 - i.val)) := by
    intro a b heq
    dsimp only at heq
    rcases lt_trichotomy a b with h | rfl | h
    · have : lam b.val ≤ lam a.val := hanti h.le
      have := a.isLt; have := b.isLt; omega
    · rfl
    · have : lam a.val ≤ lam b.val := hanti h.le
      have := a.isLt; have := b.isLt; omega
  have hmu_inj : Function.Injective (fun i : Fin n => mu i.val + (n - 1 - i.val)) := by
    intro a b heq
    dsimp only at heq
    rcases lt_trichotomy a b with h | rfl | h
    · have : mu b.val ≤ mu a.val := hmu_anti a.isLt b.isLt h.le
      have := a.isLt; have := b.isLt; omega
    · rfl
    · have : mu a.val ≤ mu b.val := hmu_anti b.isLt a.isLt h.le
      have := a.isLt; have := b.isLt; omega
  have hS_sub : (univ : Finset (Fin n)).image (fun i => lam i.val + (n - 1 - i.val)) ⊆ Finset.range (2 * n) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hi := i.isLt
    have hli := hle i.val hi
    exact mem_range.mpr (by omega)
  have hS_card : ((univ : Finset (Fin n)).image (fun i => lam i.val + (n - 1 - i.val))).card = n := by
    rw [card_image_of_injective _ hlam_inj, card_univ, Fintype.card_fin]
  have hM_card : ((univ : Finset (Fin n)).image (fun i => mu i.val + (n - 1 - i.val))).card = n := by
    rw [card_image_of_injective _ hmu_inj, card_univ, Fintype.card_fin]
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    have ha := a.isLt
    have hmu_le : mu a.val ≤ n := by
      rw [hmu a.val ha]
      exact (card_filter_le _ _).trans (by rw [card_range])
    rw [mem_revComp]
    refine ⟨by omega, ?_⟩
    rw [mem_image]
    rintro ⟨b, _, heq⟩
    have hb := b.isLt
    have hsum : lam b.val + mu a.val = a.val + b.val + 1 := by omega
    by_cases hcmp : a.val < lam b.val
    · have hsub : Finset.range (b.val + 1) ⊆ (Finset.range n).filter (fun j => a.val < lam j) := by
        intro j hj
        have hjb : j ≤ b.val := by have := mem_range.mp hj; omega
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), lt_of_lt_of_le hcmp (hanti hjb)⟩
      have hge : b.val + 1 ≤ mu a.val := by
        rw [hmu a.val ha]
        simpa [card_range] using card_le_card hsub
      omega
    · have hsub : (Finset.range n).filter (fun j => a.val < lam j) ⊆ Finset.range b.val := by
        intro j hj
        have hlt : a.val < lam j := (mem_filter.mp hj).2
        have hjb : j < b.val := by
          by_contra hge
          have : lam j ≤ lam b.val := hanti (by omega)
          omega
        exact mem_range.mpr hjb
      have hle' : mu a.val ≤ b.val := by
        rw [hmu a.val ha]
        simpa [card_range] using card_le_card hsub
      omega
  · rw [revComp_card hS_sub hS_card, hM_card]

private lemma characterValue_eq_betaVal {n : ℕ} (shape c : Nat.Partition n)
    (hanti : Antitone (fun i : Fin n => rowLength shape i.val)) :
    characterValue shape c =
      betaVal n c.parts ((univ : Finset (Fin n)).image (fun i => rowLength shape i.val + (n - 1 - i.val))) := by
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => rowLength shape i.val + (n - 1 - i.val))
  let S : Finset ℕ := (univ : Finset (Fin n)).image (fun i => rowLength shape i.val + (n - 1 - i.val))
  have hd_anti : StrictAnti (fun i : Fin n => d i) := by
    intro a b hab
    change rowLength shape b.val + (n - 1 - b.val) < rowLength shape a.val + (n - 1 - a.val)
    have h1 : rowLength shape b.val ≤ rowLength shape a.val := hanti hab.le
    have ha := a.isLt; have hb := b.isLt
    have hab' : a.val < b.val := hab
    omega
  have hS_card : S.card = n := by
    dsimp only [S]
    rw [show (fun i : Fin n => rowLength shape i.val + (n - 1 - i.val)) = (fun i : Fin n => d i) from rfl,
        card_image_of_injective _ hd_anti.injective, card_univ, Fintype.card_fin]
  have hd_eq : d = descVec S hS_card := eq_descVec_of_strictAnti hS_card hd_anti rfl
  rw [betaVal_eq c.parts S hS_card, ← hd_eq]
  rfl

end OMA_A085800_R2_H1

theorem OMA.solution : OMA.R_oeis_a085800_R2.H1 := by
  intro k hk
  let n := k * (k + 1) / 2 + 2
  refine ⟨OMA_A085800_R2_H1.mkBase hk, fun i => OMA_A085800_R2_H1.rowLength_mkBase hk i.val, ?_⟩
  intro dual hdual c
  have hkn : k + 2 ≤ n := by
    have hev : Even (k * (k + 1)) := Nat.even_mul_succ_self k
    have h2 := Nat.div_mul_cancel hev.two_dvd
    have : 2 * (k + 2) ≤ k * (k + 1) + 4 := by nlinarith
    dsimp only [n]; omega
  have hbase_row : ∀ i : Fin n, rowLength (OMA_A085800_R2_H1.mkBase hk) i.val = extendedStaircase k i.val :=
    fun i => OMA_A085800_R2_H1.rowLength_mkBase hk i.val
  have hbase_anti : Antitone (fun i : Fin n => rowLength (OMA_A085800_R2_H1.mkBase hk) i.val) := by
    intro a b hab
    dsimp only
    rw [hbase_row a, hbase_row b]
    exact OMA_A085800_R2_H1.extendedStaircase_antitone k hab
  have hdual_anti : Antitone (fun i : Fin n => rowLength dual i.val) := by
    intro a b hab
    dsimp only
    rw [hdual a, hdual b]
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, lt_of_le_of_lt hab (mem_filter.mp hj).2⟩
  let lam := extendedStaircase k
  let mu (i : ℕ) := ((Finset.range n).filter (fun j => i < lam j)).card
  have hmu_eq : ∀ i : Fin n, rowLength dual i.val = mu i.val := by
    intro i
    rw [hdual i]
    dsimp only [mu, lam]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hjk, hlt⟩; exact ⟨by omega, hlt⟩
    · rintro ⟨_, hlt⟩
      refine ⟨?_, hlt⟩
      by_contra hge
      unfold extendedStaircase at hlt
      split_ifs at hlt <;> omega
  have hlam_le : ∀ i < n, lam i ≤ n := by
    intro i _
    unfold lam extendedStaircase
    split_ifs <;> omega
  have hS_conj :
      (univ : Finset (Fin n)).image (fun i => rowLength dual i.val + (n - 1 - i.val)) =
      OMA_A085800_R2_H1.revComp n
        ((univ : Finset (Fin n)).image (fun i => rowLength (OMA_A085800_R2_H1.mkBase hk) i.val + (n - 1 - i.val))) := by
    have h1 : (univ : Finset (Fin n)).image (fun i => rowLength dual i.val + (n - 1 - i.val)) =
        (univ : Finset (Fin n)).image (fun i => mu i.val + (n - 1 - i.val)) := by
      congr 1; funext i; rw [hmu_eq i]
    have h2 : (univ : Finset (Fin n)).image (fun i => rowLength (OMA_A085800_R2_H1.mkBase hk) i.val + (n - 1 - i.val)) =
        (univ : Finset (Fin n)).image (fun i => lam i.val + (n - 1 - i.val)) := by
      congr 1; funext i; rw [hbase_row i]
    rw [h1, h2]
    exact OMA_A085800_R2_H1.betaSet_conjugate lam mu (OMA_A085800_R2_H1.extendedStaircase_antitone k) hlam_le (fun _ _ => rfl)
  have hS_sub : (univ : Finset (Fin n)).image (fun i => rowLength (OMA_A085800_R2_H1.mkBase hk) i.val + (n - 1 - i.val)) ⊆
      Finset.range (2 * n) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    rw [hbase_row i]
    have hi := i.isLt
    have hli : extendedStaircase k i.val ≤ n := hlam_le i.val hi
    exact mem_range.mpr (by omega)
  have hS_card : ((univ : Finset (Fin n)).image (fun i => rowLength (OMA_A085800_R2_H1.mkBase hk) i.val + (n - 1 - i.val))).card = n := by
    have hinj : Function.Injective (fun i : Fin n => rowLength (OMA_A085800_R2_H1.mkBase hk) i.val + (n - 1 - i.val)) := by
      intro a b heq
      dsimp only at heq
      rcases lt_trichotomy a b with h | rfl | h
      · have hle : rowLength (OMA_A085800_R2_H1.mkBase hk) b.val ≤ rowLength (OMA_A085800_R2_H1.mkBase hk) a.val := hbase_anti h.le
        have := a.isLt; have := b.isLt; omega
      · rfl
      · have hle : rowLength (OMA_A085800_R2_H1.mkBase hk) a.val ≤ rowLength (OMA_A085800_R2_H1.mkBase hk) b.val := hbase_anti h.le
        have := a.isLt; have := b.isLt; omega
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hc_pos : ∀ r ∈ c.parts, 0 < r := fun r hr => c.parts_pos hr
  have hrel : characterValue dual c =
      (c.parts.map (fun r => (-1 : ℤ) ^ (r - 1))).prod * characterValue (OMA_A085800_R2_H1.mkBase hk) c := by
    rw [OMA_A085800_R2_H1.characterValue_eq_betaVal dual c hdual_anti,
        OMA_A085800_R2_H1.characterValue_eq_betaVal (OMA_A085800_R2_H1.mkBase hk) c hbase_anti,
        hS_conj]
    exact OMA_A085800_R2_H1.betaVal_revComp c.parts hc_pos _ hS_sub hS_card
  have hsgn_ne : (c.parts.map (fun r => (-1 : ℤ) ^ (r - 1))).prod ≠ 0 := by
    intro h0
    obtain ⟨r, _, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
    exact pow_ne_zero (r - 1) (by decide : (-1 : ℤ) ≠ 0) hr0
  rw [hrel, mul_eq_zero]
  simp [hsgn_ne]
