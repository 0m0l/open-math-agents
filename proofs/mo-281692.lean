import OMAStatements.S_mo_281692
import Mathlib

open OMA.S_mo_281692

private abbrev deg3Set (m : ℕ) : Type :=
  { a : Fin 3 → ℕ // a 0 + a 1 + a 2 = m }

private noncomputable instance instFintypeDeg3Set (m : ℕ) : Fintype (deg3Set m) := by
  have : Finite (deg3Set m) :=
    Finite.of_injective
      (fun a : deg3Set m => (⟨a.1 0, by have := a.2; omega⟩,
        ⟨a.1 1, by have := a.2; omega⟩, ⟨a.1 2, by have := a.2; omega⟩) :
        deg3Set m → Fin (m + 1) × Fin (m + 1) × Fin (m + 1))
      (fun a b h => by
        apply Subtype.ext; funext i; fin_cases i
        · exact congrArg (fun x => x.1.1) h
        · exact congrArg (fun x => x.2.1.1) h
        · exact congrArg (fun x => x.2.2.1) h)
  exact Fintype.ofFinite _

private lemma card_deg3Set (m : ℕ) : Nat.card (deg3Set m) = Nat.choose (m + 2) 2 := by
  have hsum : ∀ n : ℕ, 2 * ∑ b : Fin (n + 1), (n + 1 - b.1) = (n + 1) * (n + 2) := by
    intro n
    rw [Fin.sum_univ_eq_sum_range (fun k => n + 1 - k)]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hshift : ∑ j ∈ Finset.range (k + 1), (k + 2 - (j + 1)) =
          ∑ j ∈ Finset.range (k + 1), (k + 1 - j) :=
        Finset.sum_congr rfl fun j _ => by omega
      rw [hshift]; linarith
  let f : deg3Set m → Σ b : Fin (m + 1), Fin (m + 1 - b.1) :=
    fun a => ⟨⟨a.1 1, by have ha : a.1 0 + a.1 1 + a.1 2 = m := a.2; omega⟩, ⟨a.1 2, by have ha : a.1 0 + a.1 1 + a.1 2 = m := a.2; dsimp only; omega⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have h1 : a.1 1 = b.1 1 := congrArg (fun x => x.1.1) hab
      have h2 : a.1 2 = b.1 2 := congrArg (fun x => x.2.1) hab
      have h0 : a.1 0 = b.1 0 := by have := a.2; have := b.2; omega
      apply Subtype.ext; funext i; fin_cases i <;> assumption
    · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
      dsimp only at hc; have hbc : b + c ≤ m := by omega
      refine ⟨⟨![m - b - c, b, c], by simp; omega⟩, ?_⟩
      dsimp only [f]
      have heq1 : (⟨b, by simp; omega⟩ : Fin (m + 1)) = ⟨b, hb⟩ := rfl
      refine Sigma.ext heq1 (heq_of_eq ?_)
      apply Fin.ext; simp
  have h1 : Nat.card (deg3Set m) = ∑ b : Fin (m + 1), (m + 1 - b.1) := by
    rw [Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  have hch : 2 * Nat.choose (m + 2) 2 = (m + 1) * (m + 2) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ (m + 2) * (m + 1) := (Nat.even_mul_pred_self (m + 2)).two_dvd
    have h := Nat.mul_div_cancel' hdiv
    exact h.trans (mul_comm _ _)
  have hm := hsum m
  omega

private noncomputable def homEquiv (K : Type) [Field K] (m : ℕ) :
    (deg3Set m → K) ≃ₗ[K] homForms K m := by
  let toF : (deg3Set m → K) →ₗ[K] homForms K m :=
    { toFun := fun v =>
        ⟨∑ a : deg3Set m, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (v a), by
          change MvPolynomial.IsHomogeneous _ m
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ => ?_
          apply MvPolynomial.isHomogeneous_monomial
          change Finsupp.degree (Finsupp.equivFunOnFinite.symm a.1) = m
          rw [Finsupp.degree_eq_sum]
          have : ∑ i : Fin 3, Finsupp.equivFunOnFinite.symm a.1 i = a.1 0 + a.1 1 + a.1 2 := by
            simp [Fin.sum_univ_three, add_assoc]
          exact this.trans a.2⟩
      map_add' := fun u v => by
        apply Subtype.ext; change ∑ a : deg3Set m, _ = _ + _
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => map_add _ _ _
      map_smul' := fun c v => by
        apply Subtype.ext; change ∑ a : deg3Set m, _ = c • ∑ a : deg3Set m, _
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => by
          rw [MvPolynomial.smul_monomial, smul_eq_mul]; rfl }
  have hbij : Function.Bijective toF := by
    constructor
    · intro u v huv
      funext a
      have hc := congrArg (fun F : homForms K m =>
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm a.1) F.1) huv
      simp only [toF, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      rw [Finset.sum_eq_single a, Finset.sum_eq_single a] at hc
      · simpa using hc
      · intro b _ hba
        simp only [ite_eq_right_iff]; intro heq; exfalso; apply hba; apply Subtype.ext
        exact Finsupp.equivFunOnFinite.symm.injective heq
      · intro h; exact absurd (Finset.mem_univ a) h
      · intro b _ hba
        simp only [ite_eq_right_iff]; intro heq; exfalso; apply hba; apply Subtype.ext
        exact Finsupp.equivFunOnFinite.symm.injective heq
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro F
      refine ⟨fun a => MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm a.1) F.1, ?_⟩
      apply Subtype.ext
      ext d
      simp only [toF, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hsum : d 0 + d 1 + d 2 = m
      · let a : deg3Set m := ⟨fun i => d i, hsum⟩
        have ha_eq : Finsupp.equivFunOnFinite.symm a.1 = d := by ext i; rfl
        rw [Finset.sum_eq_single a]
        · simp [ha_eq]
        · intro b _ hba
          simp only [ite_eq_right_iff]; intro heq; exfalso; apply hba; apply Subtype.ext
          exact Finsupp.equivFunOnFinite.symm.injective (heq.trans ha_eq.symm)
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [Finset.sum_eq_zero]
        · symm; by_contra hne
          have hwt : Finsupp.weight 1 d = m := F.2 hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hwt
          exact hsum (by simpa [Fin.sum_univ_three, add_assoc] using hwt)
        · intro b _
          simp only [ite_eq_right_iff]; intro heq; exfalso; apply hsum
          have := b.2
          have hd : ∀ i : Fin 3, b.1 i = d i := fun i => congrFun (congrArg DFunLike.coe heq) i
          rw [← hd 0, ← hd 1, ← hd 2]; exact this
  exact LinearEquiv.ofBijective toF hbij

private lemma finrank_homForms (K : Type) [Field K] (m : ℕ) :
    Module.finrank K (homForms K m) = Nat.choose (m + 2) 2 := by
  rw [← (homEquiv K m).finrank_eq, Module.finrank_pi, ← Nat.card_eq_fintype_card, card_deg3Set]

private noncomputable def restrictLine (K : Type) [Field K] (m : ℕ) :
    homForms K m →ₗ[K] (Fin (m + 1) → K) where
  toFun F j := MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![m - j.1, j.1, 0]) F.1
  map_add' F G := by funext j; simp
  map_smul' c F := by funext j; simp

private lemma eval_line_eq_poly (K : Type) [Field K] (m : ℕ) (F : homForms K m) (x : K) :
    MvPolynomial.eval ![1, x, 0] F.1 =
      (∑ j : Fin (m + 1), Polynomial.C (restrictLine K m F j) * Polynomial.X ^ j.1).eval x := by
  have hF := (homEquiv K m).apply_symm_apply F
  let v := (homEquiv K m).symm F
  have hv_eq : F.1 = ∑ a : deg3Set m, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (v a) :=
    congrArg Subtype.val hF.symm
  rw [hv_eq, map_sum, Polynomial.eval_finsetSum]
  have hline : ∀ j : Fin (m + 1), restrictLine K m F j =
      v ⟨![m - j.1, j.1, 0], by simp; omega⟩ := by
    intro j
    have hcoeff := congrArg (fun G : homForms K m =>
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![m - j.1, j.1, 0]) G.1) hF.symm
    change MvPolynomial.coeff _ F.1 = v _
    rw [hcoeff]
    rw [show (homEquiv K m v).1 = ∑ a : deg3Set m, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (v a) from rfl,
      MvPolynomial.coeff_sum, Finset.sum_eq_single (⟨![m - j.1, j.1, 0], by simp; omega⟩ : deg3Set m)]
    · simp
    · intro b _ hba
      simp only [MvPolynomial.coeff_monomial, ite_eq_right_iff]; intro heq; exfalso; apply hba; apply Subtype.ext
      exact Finsupp.equivFunOnFinite.symm.injective heq
    · intro h; exact absurd (Finset.mem_univ _) h
  trans (∑ a : deg3Set m, if a.1 2 = 0 then v a * x ^ (a.1 1) else 0)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod : ∏ i : Fin 3, (![1, x, 0] : Fin 3 → K) i ^ (Finsupp.equivFunOnFinite.symm a.1 i) =
        1 ^ a.1 0 * x ^ a.1 1 * 0 ^ a.1 2 := by
      simp [Fin.prod_univ_three]
    rw [hprod, one_pow, one_mul]
    by_cases h2 : a.1 2 = 0
    · simp [h2]
    · simp [h2, zero_pow h2]
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => (⟨![m - j.1, j.1, 0], by simp; omega⟩ : deg3Set m)) ?_ ?_ ?_ ?_
    · intro j _; simp
    · intro j1 _ j2 _ h
      exact Fin.ext (by simpa using congrFun (congrArg Subtype.val h) 1)
    · intro a ha
      have h2 : a.1 2 = 0 := (Finset.mem_filter.mp ha).2
      have h1 : a.1 1 < m + 1 := by have := a.2; omega
      refine ⟨⟨a.1 1, h1⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext; funext i; fin_cases i
      · simp; have := a.2; omega
      · simp
      · simp [h2]
    · intro j _
      simp [hline j, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma line_dvd_of_restrict_zero (K : Type) [Field K] (m : ℕ) (F : homForms K m)
    (h0 : restrictLine K m F = 0) :
    (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) K) ∣ F.1 := by
  have hF := (homEquiv K m).apply_symm_apply F
  let v := (homEquiv K m).symm F
  have hv_eq : F.1 = ∑ a : deg3Set m, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (v a) :=
    congrArg Subtype.val hF.symm
  rw [hv_eq]
  refine Finset.dvd_sum fun a _ => ?_
  by_cases h2 : a.1 2 = 0
  · have h1 : a.1 1 < m + 1 := by have := a.2; omega
    have ha_eq : a.1 = ![m - a.1 1, a.1 1, 0] := by
      funext i; fin_cases i
      · simp; have := a.2; omega
      · simp
      · simp [h2]
    have hcoeff0 : v a = 0 := by
      have hj := congrFun h0 ⟨a.1 1, h1⟩
      change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![m - a.1 1, a.1 1, 0]) F.1 = 0 at hj
      rw [← ha_eq, congrArg Subtype.val hF.symm] at hj
      rw [show (homEquiv K m v).1 = ∑ b : deg3Set m, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm b.1) (v b) from rfl,
        MvPolynomial.coeff_sum, Finset.sum_eq_single a] at hj
      · simpa using hj
      · intro b _ hba
        simp only [MvPolynomial.coeff_monomial, ite_eq_right_iff]; intro heq; exfalso; apply hba; apply Subtype.ext
        exact Finsupp.equivFunOnFinite.symm.injective heq
      · intro h; exact absurd (Finset.mem_univ a) h
    simp [hcoeff0]
  · let e' : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => if i = 2 then a.1 2 - 1 else a.1 i)
    have hdeq : Finsupp.equivFunOnFinite.symm a.1 = Finsupp.single (2 : Fin 3) 1 + e' := by
      ext i; fin_cases i <;> simp [e'] <;> omega
    rw [hdeq]
    refine ⟨MvPolynomial.monomial e' (v a), ?_⟩
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]

private lemma lineEval_factors (K : Type) [Field K] (m r : ℕ) (t : Fin r → K) :
    lineEval K t m =
      ({ toFun := fun c j => ∑ k : Fin (m + 1), c k * (t j) ^ k.1
         map_add' := fun c1 c2 => by funext j; simp [add_mul, Finset.sum_add_distrib]
         map_smul' := fun s c => by funext j; simp [mul_assoc, Finset.mul_sum] } :
        (Fin (m + 1) → K) →ₗ[K] (Fin r → K)).comp (restrictLine K m) := by
  ext F j
  change MvPolynomial.eval ![1, t j, 0] F.1 = ∑ k : Fin (m + 1), restrictLine K m F k * (t j) ^ k.1
  rw [eval_line_eq_poly, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

private lemma restrictLine_surj (K : Type) [Field K] (m : ℕ) :
    Function.Surjective (restrictLine K m) := by
  intro c
  refine ⟨homEquiv K m (fun a => if a.1 2 = 0 then c ⟨a.1 1, by have := a.2; omega⟩ else 0), ?_⟩
  funext j
  change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm ![m - j.1, j.1, 0])
    (∑ a : deg3Set m, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1)
      (if a.1 2 = 0 then c ⟨a.1 1, by have := a.2; omega⟩ else 0)) = c j
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single (⟨![m - j.1, j.1, 0], by simp; omega⟩ : deg3Set m)]
  · simp
  · intro b _ hba
    simp only [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq; exfalso; apply hba; apply Subtype.ext
    exact Finsupp.equivFunOnFinite.symm.injective heq
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma vandermonde_eval_props (K : Type) [Field K] (m r : ℕ) (t : Fin r → K)
    (ht : Function.Injective t) :
    let ev : (Fin (m + 1) → K) →ₗ[K] (Fin r → K) :=
      { toFun := fun c j => ∑ k : Fin (m + 1), c k * (t j) ^ k.1
        map_add' := fun c1 c2 => by funext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun s c => by funext j; simp [mul_assoc, Finset.mul_sum] }
    (m + 1 ≤ r → Function.Injective ev) ∧ (r ≤ m + 1 → Function.Surjective ev) := by
  classical
  intro ev
  constructor
  · intro hmr c1 c2 heq
    rw [← sub_eq_zero] at heq ⊢
    let p : Polynomial K := ∑ k : Fin (m + 1), Polynomial.C ((c1 - c2) k) * Polynomial.X ^ k.1
    have hev : ∀ j : Fin r, p.eval (t j) = 0 := by
      intro j
      have hj := congrFun heq j
      simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, sub_eq_zero] at hj
      rw [Polynomial.eval_finsetSum]
      have hterm : ∑ k : Fin (m + 1), (Polynomial.C ((c1 - c2) k) * Polynomial.X ^ k.1).eval (t j) =
          (∑ k : Fin (m + 1), c1 k * (t j) ^ k.1) - (∑ k : Fin (m + 1), c2 k * (t j) ^ k.1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
      rw [hterm]; simp only [Pi.zero_apply] at hj; exact hj
    have hp0 : p = 0 := by
      by_contra hne
      have hdeg : p.natDegree ≤ m :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            mul_ite, mul_one, mul_zero]
          exact Finset.sum_eq_zero fun l _ => by simp [show k ≠ l.1 by omega]
      have hsub : (Finset.univ.image t) ⊆ p.roots.toFinset := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hev j))
      have hcard1 : (Finset.univ.image t).card = r := by
        rw [Finset.card_image_of_injective _ ht, Finset.card_fin]
      have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
        le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
      have := Finset.card_le_card hsub
      omega
    funext k
    have hc := congrArg (fun q : Polynomial K => q.coeff k.1) hp0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single k] at hc
    · simpa using hc
    · intro l _ hlk; simp [show k.1 ≠ l.1 from fun h => hlk (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro hrm y
    let p : Polynomial K := ∑ j : Fin r,
      Polynomial.C (y j) * ∏ l ∈ Finset.univ.erase j,
        Polynomial.C ((t j - t l)⁻¹) * (Polynomial.X - Polynomial.C (t l))
    have hp_deg : p.natDegree ≤ m := by
      refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le m, fun j _ => ?_⟩
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
      have hterm : ∀ l ∈ Finset.univ.erase j,
          (Polynomial.C ((t j - t l)⁻¹) * (Polynomial.X - Polynomial.C (t l))).natDegree ≤ 1 := by
        intro l _
        exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (le_trans (Polynomial.natDegree_sub_le _ _) (by simp))
      have := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at this
      omega
    refine ⟨fun k => p.coeff k.1, ?_⟩
    funext j
    change ∑ k : Fin (m + 1), p.coeff k.1 * (t j) ^ k.1 = y j
    have hev : ∑ k : Fin (m + 1), p.coeff k.1 * (t j) ^ k.1 = p.eval (t j) := by
      rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun k => p.coeff k * (t j) ^ k)]
      symm
      exact Finset.sum_subset (Finset.range_mono (by omega : p.natDegree + 1 ≤ m + 1)) fun k _ hk => by
        rw [Finset.mem_range] at hk
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
    rw [hev]
    simp only [p, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single j]
    · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have h1 : ∏ x ∈ Finset.univ.erase j,
          (t j - t x)⁻¹ * Polynomial.eval (t j) (Polynomial.X - Polynomial.C (t x)) = 1 :=
        Finset.prod_eq_one fun l hl => by
          have hne : t j - t l ≠ 0 := sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hl (ht h).symm)
          simp [inv_mul_cancel₀ hne]
      rw [h1, mul_one]
    · intro i _ hij
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [Finset.prod_eq_zero hjmem (by simp)]
      ring
    · intro h; exact absurd (Finset.mem_univ j) h

theorem OMA.solution : type_of% @OMA.S_mo_281692.main := by
  refine ⟨finrank_homForms, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ m r t ht hmr F h0
    rw [lineEval_factors] at h0
    have hinj := (vandermonde_eval_props K m r t ht).1 hmr
    exact line_dvd_of_restrict_zero K m F (hinj (by funext j; simpa using congrFun h0 j))
  · intro K _ m r t ht
    constructor
    · intro hrm
      have hsurj : Function.Surjective (lineEval K t m) := by
        rw [lineEval_factors]
        exact ((vandermonde_eval_props K m r t ht).2 hrm).comp (restrictLine_surj K m)
      haveI : FiniteDimensional K (homForms K m) := Module.Finite.equiv (homEquiv K m)
      have hsum := LinearMap.finrank_range_add_finrank_ker (lineEval K t m)
      have hr : Module.finrank K (LinearMap.range (lineEval K t m)) = r := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
      rw [finrank_homForms] at hsum; omega
    · intro hmr
      have hker : LinearMap.ker (lineEval K t m) = LinearMap.ker (restrictLine K m) := by
        ext F; constructor
        · intro hF
          rw [LinearMap.mem_ker, lineEval_factors] at hF
          exact (vandermonde_eval_props K m r t ht).1 hmr (by funext j; simpa using congrFun hF j)
        · intro hF
          rw [LinearMap.mem_ker] at hF ⊢
          rw [lineEval_factors, LinearMap.comp_apply, hF, map_zero]
      rw [hker]
      haveI : FiniteDimensional K (homForms K m) := Module.Finite.equiv (homEquiv K m)
      have hsum := LinearMap.finrank_range_add_finrank_ker (restrictLine K m)
      have hr : Module.finrank K (LinearMap.range (restrictLine K m)) = m + 1 := by
        rw [LinearMap.range_eq_top.mpr (restrictLine_surj K m), finrank_top,
          Module.finrank_pi, Fintype.card_fin]
      rw [finrank_homForms] at hsum
      cases m with
      | zero => change Module.finrank K (LinearMap.ker (restrictLine K 0)) = 0; rw [show Nat.choose 2 2 = 1 by decide] at hsum; omega
      | succ n =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hch : Nat.choose (n + 3) 2 = Nat.choose (n + 2) 2 + (n + 2) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
        linarith [hr, hch, hsum]
  · intro d q r hq
    have hch : Nat.choose (d - 1 - q) 2 = Nat.choose (d - 2 - q) 2 + (d - 2 - q) := by
      rw [show d - 1 - q = (d - 2 - q) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    exact ⟨hch, by omega⟩
  · intro d q r hq hr
    have h2g : 2 * planeGenus d = (d - 1) * (d - 2) := by
      unfold planeGenus
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d - 1)).two_dvd
    have hch1 : 2 * Nat.choose (d - 1 - q) 2 = (d - 1 - q) * (d - 2 - q) := by
      rw [Nat.choose_two_right, show d - 1 - q - 1 = d - 2 - q by omega]
      exact Nat.mul_div_cancel' (by rw [← show d - 1 - q - 1 = d - 2 - q by omega]; exact (Nat.even_mul_pred_self (d - 1 - q)).two_dvd)
    have hch2 : 2 * Nat.choose (q + 2) 2 = (q + 2) * (q + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (q + 2)).two_dvd
    have hle : r ≤ Nat.choose (d - 1 - q) 2 := by
      have : d - 2 - q ≤ Nat.choose (d - 1 - q) 2 := by
        rw [show d - 1 - q = (d - 2 - q) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
        omega
      omega
    zify [hle, show 1 ≤ d by omega, show 2 ≤ d by omega,
          show q ≤ d - 1 by omega, show q ≤ d - 2 by omega] at h2g hch1 hch2 ⊢
    nlinarith
  · intro d q r hq hr1 hr2
    have h2g : 2 * planeGenus d = (d - 1) * (d - 2) := by
      unfold planeGenus
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d - 1)).two_dvd
    have hch1 : 2 * Nat.choose (d - 2 - q) 2 = (d - 2 - q) * (d - 3 - q) := by
      rw [Nat.choose_two_right, show d - 2 - q - 1 = d - 3 - q by omega]
      exact Nat.mul_div_cancel' (by rw [← show d - 2 - q - 1 = d - 3 - q by omega]; exact (Nat.even_mul_pred_self (d - 2 - q)).two_dvd)
    have hch2 : 2 * Nat.choose (q + 2) 2 = (q + 2) * (q + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (q + 2)).two_dvd
    have hqz : (q : ℤ) + 4 ≤ d := by exact_mod_cast hq
    zify [hr1, show 1 ≤ d by omega, show 2 ≤ d by omega, show 3 ≤ d by omega,
          show q ≤ d - 2 by omega, show q ≤ d - 3 by omega] at h2g hch1 hch2 ⊢
    nlinarith
  · decide
  · intro d q r hd hq hr hspec
    have h2g : 2 * planeGenus d = (d - 1) * (d - 2) := by
      unfold planeGenus
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d - 1)).two_dvd
    have hch2 : 2 * Nat.choose (q + 2) 2 = (q + 2) * (q + 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (q + 2)).two_dvd
    have hpos : 1 ≤ Nat.choose (q + 2) 2 := by
      have : 2 ≤ (q + 2) * (q + 1) := Nat.mul_le_mul (show 2 ≤ q + 2 by omega) (show 1 ≤ q + 1 by omega)
      omega
    unfold maxCollinearH0
    split_ifs with hle
    · zify [hpos] at hch2 ⊢; nlinarith
    · have hqz : (q : ℤ) + 3 ≤ d := by exact_mod_cast hq
      have hdz : (4 : ℤ) ≤ d := by exact_mod_cast hd
      have hrz : (r : ℤ) < d := by exact_mod_cast hr
      have hgpos : 1 ≤ planeGenus d := by
        have : 6 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul (show 3 ≤ d - 1 by omega) (show 2 ≤ d - 2 by omega)
        omega
      zify [hpos, show d - 2 - q ≤ r by omega,
            show 1 ≤ Nat.choose (q + 2) 2 + (r - (d - 2 - q)) by omega,
            show q ≤ d - 2 by omega, show 1 ≤ d by omega, show 2 ≤ d by omega,
            show 2 ≤ 2 * planeGenus d by omega] at h2g hch2 hspec ⊢
      have hq4 : (q : ℤ) + 4 ≤ d := by nlinarith
      nlinarith
