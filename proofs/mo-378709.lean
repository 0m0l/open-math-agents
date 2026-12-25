import OMAStatements.S_mo_378709
import Mathlib

open LaurentPolynomial OMA.S_mo_378709

private lemma coeff_T_mul (m k : ℤ) (p : LaurentPolynomial ℤ) :
    (T m * p).coeff k = p.coeff (k - m) := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

private lemma coeff_C_mul (c : ℤ) (p : LaurentPolynomial ℤ) (k : ℤ) :
    (C c * p).coeff k = c * p.coeff k := by
  rw [← LaurentPolynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

private lemma coeff_add_at (p q : LaurentPolynomial ℤ) (k : ℤ) :
    (p + q).coeff k = p.coeff k + q.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma coeff_sub_at (p q : LaurentPolynomial ℤ) (k : ℤ) :
    (p - q).coeff k = p.coeff k - q.coeff k := by
  have h : p - q = p + (-q) := sub_eq_add_neg p q
  rw [h, coeff_add_at]
  have hneg : (-q).coeff k = -(q.coeff k) := by
    rw [show -q = (-1 : ℤ) • q by simp, AddMonoidAlgebra.coeff_smul_apply]; simp
  rw [hneg]; ring

private lemma coeff_zero_at (k : ℤ) : (0 : LaurentPolynomial ℤ).coeff k = 0 := by
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private lemma coeff_sum_at {ι : Type} (s : Finset ι)
    (f : ι → LaurentPolynomial ℤ) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.cons_induction with
  | empty => exact coeff_zero_at k
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, coeff_add_at, ih]

private lemma coeff_gvElem_props : ∀ g : ℕ,
    (∀ k : ℤ, g < k.natAbs → (gvElem g).coeff k = 0) ∧
    (gvElem g).coeff (g : ℤ) = 1 ∧
    (∀ k : ℤ, (gvElem g).coeff (-k) = (gvElem g).coeff k) := by
  intro g
  induction g with
  | zero =>
    refine ⟨fun k hk => ?_, ?_, fun k => ?_⟩
    · have hk0 : k ≠ 0 := by omega
      change (1 : LaurentPolynomial ℤ).coeff k = 0
      rw [show (1 : LaurentPolynomial ℤ) = T 0 by simp [T_zero],
        LaurentPolynomial.T_apply, if_neg hk0.symm]
    · change (1 : LaurentPolynomial ℤ).coeff 0 = 1
      rw [show (1 : LaurentPolynomial ℤ) = T 0 by simp [T_zero],
        LaurentPolynomial.T_apply, if_pos rfl]
    · change (1 : LaurentPolynomial ℤ).coeff (-k) = (1 : LaurentPolynomial ℤ).coeff k
      rw [show (1 : LaurentPolynomial ℤ) = T 0 by simp [T_zero],
        LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
      by_cases h : k = 0
      · subst h; simp
      · rw [if_neg (by omega), if_neg (by omega)]
  | succ g ih =>
    have hstep : ∀ k : ℤ, (gvElem (g + 1)).coeff k =
        (gvElem g).coeff (k - 1) - 2 * (gvElem g).coeff k + (gvElem g).coeff (k + 1) := by
      intro k
      unfold gvElem
      rw [pow_succ']
      change ((T 1 - 2 + T (-1)) * gvElem g).coeff k = _
      rw [add_mul, sub_mul, coeff_add_at, coeff_sub_at]
      rw [coeff_T_mul, coeff_T_mul, show k - (-1) = k + 1 by ring]
      have h2 : (2 * gvElem g).coeff k = 2 * (gvElem g).coeff k := by
        rw [show (2 : LaurentPolynomial ℤ) = C 2 by simp, coeff_C_mul]
      rw [h2]; rfl
    refine ⟨fun k hk => ?_, ?_, fun k => ?_⟩
    · rw [hstep k, ih.1 (k - 1) (by omega), ih.1 k (by omega), ih.1 (k + 1) (by omega)]
      ring
    · rw [hstep (g + 1 : ℕ)]
      rw [show ((g + 1 : ℕ) : ℤ) - 1 = (g : ℤ) by omega, ih.2.1,
        ih.1 ((g + 1 : ℕ) : ℤ) (by omega), ih.1 (((g + 1 : ℕ) : ℤ) + 1) (by omega)]
      ring
    · rw [hstep (-k), hstep k]
      have h1 : (gvElem g).coeff (-k - 1) = (gvElem g).coeff (k + 1) := by
        rw [show -k - 1 = -(k + 1) by ring, ih.2.2]
      have h2 : (gvElem g).coeff (-k) = (gvElem g).coeff k := ih.2.2 k
      have h3 : (gvElem g).coeff (-k + 1) = (gvElem g).coeff (k - 1) := by
        rw [show -k + 1 = -(k - 1) by ring, ih.2.2]
      rw [h1, h2, h3]; ring

private lemma sym_eq_symLaurent (p : LaurentPolynomial ℤ) (d : ℕ)
    (hbd : ∀ k : ℤ, d < k.natAbs → p.coeff k = 0)
    (hsym : ∀ k : ℤ, p.coeff (-k) = p.coeff k) :
    p = symLaurent d (fun k => p.coeff (k : ℤ)) := by
  ext k
  unfold symLaurent
  rw [coeff_add_at, coeff_sum_at]
  by_cases hgt : d < k.natAbs
  · rw [hbd k hgt, LaurentPolynomial.C_apply, if_neg (by omega), zero_add]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [coeff_C_mul, coeff_add_at, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
      if_neg (by omega), if_neg (by omega), add_zero, mul_zero]
  · by_cases hk0 : k = 0
    · subst hk0
      rw [LaurentPolynomial.C_apply, if_pos rfl]
      have hrest : ∑ j ∈ Finset.Icc 1 d, (C (p.coeff (j : ℤ)) * (T (j : ℤ) + T (-(j : ℤ)))).coeff 0 = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        rw [coeff_C_mul, coeff_add_at, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
          if_neg (by omega), if_neg (by omega), add_zero, mul_zero]
      rw [hrest, add_zero]; rfl
    · rw [LaurentPolynomial.C_apply, if_neg hk0, zero_add, Finset.sum_eq_single k.natAbs]
      · rw [coeff_C_mul, coeff_add_at, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
        dsimp only
        by_cases hpos : 0 < k
        · rw [if_pos (by omega), if_neg (by omega), add_zero, mul_one,
            show ((k.natAbs : ℤ)) = k by omega]
        · rw [if_neg (by omega), if_pos (by omega), zero_add, mul_one,
            show ((k.natAbs : ℤ)) = -k by omega, hsym k]
      · intro j hj hne
        have hj' := Finset.mem_Icc.mp hj
        rw [coeff_C_mul, coeff_add_at, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
          if_neg (by omega), if_neg (by omega), add_zero, mul_zero]
      · intro h
        exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h

theorem OMA.solution : type_of% @OMA.S_mo_378709.main := by
  refine ⟨coeff_gvElem_props, ?_, ?_, ?_, ?_⟩
  · intro d
    induction d with
    | zero =>
      intro c
      refine ⟨fun _ => c 0, ?_, rfl⟩
      unfold symLaurent gvElem
      simp
    | succ d ih =>
      intro c
      let rem : LaurentPolynomial ℤ := symLaurent (d + 1) c - C (c (d + 1)) * gvElem (d + 1)
      have hsym_c : ∀ k : ℤ, (symLaurent (d + 1) c).coeff (-k) = (symLaurent (d + 1) c).coeff k ∧
          (d + 1 < k.natAbs → (symLaurent (d + 1) c).coeff k = 0) := by
        intro k
        unfold symLaurent
        constructor
        · rw [coeff_add_at, coeff_add_at, coeff_sum_at, coeff_sum_at]
          congr 1
          · rw [LaurentPolynomial.C_apply, LaurentPolynomial.C_apply]
            by_cases h : k = 0
            · subst h; simp
            · rw [if_neg (by omega), if_neg (by omega)]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            rw [coeff_C_mul, coeff_C_mul, coeff_add_at, coeff_add_at,
              LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
              LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
            congr 1
            by_cases h1 : (j : ℤ) = k
            · rw [if_neg (by omega), if_pos (by omega), if_pos h1, if_neg (by omega), zero_add, add_zero]
            · by_cases h2 : -(j : ℤ) = k
              · rw [if_pos (by omega), if_neg (by omega), if_neg h1, if_pos h2, add_zero, zero_add]
              · rw [if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2]
        · intro hgt
          rw [coeff_add_at, coeff_sum_at, LaurentPolynomial.C_apply, if_neg (by omega), zero_add]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := Finset.mem_Icc.mp hj
          rw [coeff_C_mul, coeff_add_at, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
            if_neg (by omega), if_neg (by omega), add_zero, mul_zero]
      have htop_c : (symLaurent (d + 1) c).coeff ((d + 1 : ℕ) : ℤ) = c (d + 1) := by
        unfold symLaurent
        rw [coeff_add_at, coeff_sum_at, LaurentPolynomial.C_apply, if_neg (by omega), zero_add,
          Finset.sum_eq_single (d + 1)]
        · rw [coeff_C_mul, coeff_add_at, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
            if_pos rfl, if_neg (by omega), add_zero, mul_one]
        · intro j hj hne
          have hj' := Finset.mem_Icc.mp hj
          rw [coeff_C_mul, coeff_add_at, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
            if_neg (by omega), if_neg (by omega), add_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h
      have hrem_sym : ∀ k : ℤ, rem.coeff (-k) = rem.coeff k := fun k => by
        dsimp only [rem]
        rw [coeff_sub_at, coeff_sub_at, (hsym_c k).1,
          coeff_C_mul, coeff_C_mul, (coeff_gvElem_props (d + 1)).2.2]
      have hrem_bd : ∀ k : ℤ, d < k.natAbs → rem.coeff k = 0 := fun k hk => by
        by_cases hgt : d + 1 < k.natAbs
        · dsimp only [rem]
          rw [coeff_sub_at, (hsym_c k).2 hgt, coeff_C_mul,
            (coeff_gvElem_props (d + 1)).1 k hgt, mul_zero, sub_self]
        · have habs : k.natAbs = d + 1 := by omega
          by_cases hpos : 0 ≤ k
          · have hk_eq : k = ((d + 1 : ℕ) : ℤ) := by omega
            subst hk_eq; dsimp only [rem]
            rw [coeff_sub_at, htop_c, coeff_C_mul,
              (coeff_gvElem_props (d + 1)).2.1, mul_one, sub_self]
          · have hk_eq : k = -((d + 1 : ℕ) : ℤ) := by omega
            rw [hk_eq, hrem_sym]
            dsimp only [rem]
            rw [coeff_sub_at, htop_c, coeff_C_mul,
              (coeff_gvElem_props (d + 1)).2.1, mul_one, sub_self]
      have hrem_eq := sym_eq_symLaurent rem d hrem_bd hrem_sym
      obtain ⟨n', hn', _⟩ := ih (fun k => rem.coeff (k : ℤ))
      refine ⟨Fin.snoc n' (c (d + 1)), ?_, by
        rw [show (⟨d + 1, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) from rfl, Fin.snoc_last]⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      rw [← hn', ← hrem_eq]
      dsimp only [rem]; ring
  · intro d n1 n2 heq
    have hdiff : ∀ (m : ℕ) (a : Fin (m + 1) → ℤ),
        (∑ g : Fin (m + 1), C (a g) * gvElem g.val) = 0 → ∀ g, a g = 0 := by
      intro m
      induction m with
      | zero =>
        intro a ha g
        have hg : g = 0 := Fin.eq_zero g
        subst hg
        have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 0) ha
        rw [Fin.sum_univ_one] at hc
        change (C (a 0) * gvElem 0).coeff 0 = (0 : LaurentPolynomial ℤ).coeff 0 at hc
        rw [coeff_C_mul, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
          (coeff_gvElem_props 0).2.1, mul_one, coeff_zero_at] at hc
        exact hc
      | succ m ih =>
        intro a ha
        have htop : a (Fin.last (m + 1)) = 0 := by
          have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff ((m + 1 : ℕ) : ℤ)) ha
          rw [coeff_sum_at, coeff_zero_at, Fin.sum_univ_castSucc] at hc
          simp only [Fin.val_castSucc] at hc
          have hinit : ∑ i : Fin (m + 1), (C (a i.castSucc) * gvElem i.val).coeff ((m + 1 : ℕ) : ℤ) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [coeff_C_mul, (coeff_gvElem_props i.val).1 ((m + 1 : ℕ) : ℤ) (by omega),
              mul_zero]
          rw [hinit, zero_add, coeff_C_mul,
            show (Fin.last (m + 1)).val = m + 1 from rfl, (coeff_gvElem_props (m + 1)).2.1,
            mul_one] at hc
          exact hc
        have hrest : (∑ i : Fin (m + 1), C (a i.castSucc) * gvElem i.val) = 0 := by
          rw [Fin.sum_univ_castSucc, htop, map_zero, zero_mul, add_zero] at ha
          exact ha
        intro g
        refine Fin.lastCases htop (fun i => ih (fun j => a j.castSucc) hrest i) g
    have hz : (∑ g : Fin (d + 1), C (n1 g - n2 g) * gvElem g.val) = 0 := by
      have : (∑ g : Fin (d + 1), C (n1 g - n2 g) * gvElem g.val) =
          (∑ g : Fin (d + 1), C (n1 g) * gvElem g.val) -
          (∑ g : Fin (d + 1), C (n2 g) * gvElem g.val) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_; rw [map_sub, sub_mul]
      rw [this, heq, sub_self]
    funext g; exact sub_eq_zero.mp (hdiff d (fun g => n1 g - n2 g) hz g)
  · intro d n
    rw [map_sum]
    have hev : ∀ a b : ℤ, evalOne (AddMonoidAlgebra.single a b) = b := fun a b => by
      change (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)) (AddMonoidAlgebra.single a b) = b
      rw [AddMonoidAlgebra.lift_single]
      simp
    have hgv1 : ∀ g : ℕ, evalOne (gvElem g) = if g = 0 then 1 else 0 := by
      intro g
      unfold gvElem
      rw [map_pow]
      have hbase : evalOne (T 1 - 2 + T (-1)) = 0 := by
        rw [map_add, map_sub, map_ofNat, LaurentPolynomial.T, LaurentPolynomial.T, hev, hev]
        norm_num
      rw [hbase]
      by_cases hg : g = 0
      · subst hg; simp
      · simp [hg, zero_pow hg]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d + 1))]
    · rw [map_mul, hgv1 0, if_pos rfl, mul_one, ← LaurentPolynomial.single_eq_C, hev]
    · intro g _ hne
      have hg0 : g.val ≠ 0 := fun h => hne (Fin.ext h)
      rw [map_mul, hgv1 g.val, if_neg hg0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c0 c1 c2
    refine ⟨?_, ?_, ?_⟩
    · unfold symLaurent gvElem; simp
    · unfold symLaurent gvElem
      rw [show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
      simp only [Nat.cast_one, pow_zero, pow_one, mul_one, ↓reduceIte,
        show (0 : ℕ) ≠ 1 by decide, map_add, map_mul, map_ofNat]
      ring
    · unfold symLaurent gvElem
      rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
      simp only [Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_one, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        map_add, map_mul, map_ofNat]
      have hT2 : (T (2 : ℤ) : LaurentPolynomial ℤ) = T 1 * T 1 := by
        rw [← T_add]; norm_num
      have hTm2 : (T (-2 : ℤ) : LaurentPolynomial ℤ) = T (-1) * T (-1) := by
        rw [← T_add]; norm_num
      have hT1m1 : (T (1 : ℤ) : LaurentPolynomial ℤ) * T (-1) = 1 := by
        rw [← T_add]; simp [T_zero]
      rw [hT2, hTm2]
      linear_combination (-2 * C c2) * hT1m1
