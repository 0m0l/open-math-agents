import OMAStatements.S_mo_389220

namespace Mathoverflow389220

section Helpers

open Filter Finset Polynomial

/-! ### Part 1: Arbitrary-rank Krull valuation and power-multiplicative positive converses -/

private lemma poly_splits_factorization {K : Type*} [Field K] [IsAlgClosed K]
    (P : K[X]) (hP : P.Monic) :
    ∃ (r : Fin P.natDegree → K), P = ∏ i : Fin P.natDegree, (X - C (r i)) := by
  induction hn : P.natDegree generalizing P with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [univ_eq_empty, prod_empty]
    exact Polynomial.eq_one_of_monic_natDegree_zero hP hn
  | succ d ih =>
    have hne : P.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hP.ne_zero, hn]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P hne
    have hdvd : X - C a ∣ P := Polynomial.dvd_iff_isRoot.mpr ha
    obtain ⟨Q, hQ⟩ := hdvd
    have hX : (X - C a : K[X]).Monic := Polynomial.monic_X_sub_C a
    have hQm : Q.Monic := by
      have h1 : (X - C a) * Q ≠ 0 := hQ ▸ hP.ne_zero
      have hQ0 : Q ≠ 0 := right_ne_zero_of_mul h1
      have hlc : Q.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hQ
        rw [hP.leadingCoeff, Polynomial.leadingCoeff_mul, hX.leadingCoeff, one_mul] at this
        exact this.symm
      exact hlc
    have hQd : Q.natDegree = d := by
      have := congrArg Polynomial.natDegree hQ
      rw [hn, hX.natDegree_mul hQm, Polynomial.natDegree_X_sub_C] at this
      omega
    obtain ⟨rQ, hrQ⟩ := ih Q hQm hQd
    refine ⟨Fin.cons a rQ, ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero, hQ, hrQ]
    congr 1

private lemma exists_factor_le_of_prod_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {d : ℕ} (hd : 0 < d) (f : Fin d → Γ₀) (B : Γ₀)
    (h : ∏ i : Fin d, f i ≤ B ^ d) :
    ∃ i : Fin d, f i ≤ B := by
  by_contra hall
  have hlt : ∀ i : Fin d, B < f i := fun i =>
    lt_of_not_ge (fun hi => hall ⟨i, hi⟩)
  have hprod : B ^ d < ∏ i : Fin d, f i := by
    have hcard : d = (univ : Finset (Fin d)).card := by rw [card_fin]
    have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
    have haux : ∀ (S : Finset (Fin d)), S.Nonempty → B ^ S.card < ∏ i ∈ S, f i := by
      intro S hS
      induction hS using Finset.Nonempty.cons_induction with
      | singleton a =>
        simp only [card_singleton, pow_one, prod_singleton]
        exact hlt a
      | cons a S haS _ ih =>
        rw [card_cons, pow_succ', prod_cons]
        have hpos : (0 : Γ₀) < ∏ i ∈ S, f i := lt_of_le_of_lt zero_le ih
        calc
          B * B ^ S.card ≤ B * ∏ i ∈ S, f i := mul_le_mul_right (le_of_lt ih) B
          _ < f a * ∏ i ∈ S, f i := (mul_lt_mul_iff_left₀ hpos).mpr (hlt a)
    simpa [← hcard] using haux univ hne
  exact not_lt_of_ge h hprod

private lemma val_sum_le {R Γ₀ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) (S : Finset ι) (g : ι → R) (B : Γ₀)
    (hg : ∀ i ∈ S, v (g i) ≤ B) :
    v (∑ i ∈ S, g i) ≤ B := by
  let _ : DecidableEq ι := Classical.decEq ι
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, Valuation.map_zero]
    exact zero_le
  | insert a S ha ih =>
    rw [sum_insert ha]
    refine le_trans (v.map_add _ _) (max_le ?_ ?_)
    · exact hg a (mem_insert_self a S)
    · exact ih (fun i hi => hg i (mem_insert_of_mem hi))

private lemma root_val_le {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation F Γ₀) {P : F[X]} (hP : P.Monic) (M : Γ₀) (hM1 : 1 ≤ M)
    (hcoeff : ∀ j < P.natDegree, v (P.coeff j) ≤ M) {x : F} (hx : P.eval x = 0) :
    v x ≤ M := by
  by_contra hnot
  have hgt : M < v x := lt_of_not_ge hnot
  have hvx1 : (1 : Γ₀) < v x := lt_of_le_of_lt hM1 hgt
  have hvx0 : (0 : Γ₀) < v x := lt_of_le_of_lt zero_le_one hvx1
  set d := P.natDegree
  have hsum : x ^ d = -∑ j ∈ range d, P.coeff j * x ^ j := by
    have hev := hx
    rw [Polynomial.eval_eq_sum_range, sum_range_succ, hP.coeff_natDegree, one_mul] at hev
    exact eq_neg_of_add_eq_zero_right hev
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · simp [hd0] at hsum
  · have hle : v (x ^ d) ≤ M * v x ^ (d - 1) := by
      rw [hsum, Valuation.map_neg]
      refine val_sum_le v (range d) _ _ (fun j hj => ?_)
      have hjd : j < d := mem_range.mp hj
      rw [Valuation.map_mul, Valuation.map_pow]
      have hpow : v x ^ j ≤ v x ^ (d - 1) := by
        have hle' : j ≤ d - 1 := Nat.le_sub_one_of_lt hjd
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle'
        rw [hk, pow_add]
        exact le_mul_of_one_le_right' (one_le_pow₀ (le_of_lt hvx1))
      exact mul_le_mul' (hcoeff j hjd) hpow
    have hlt : M * v x ^ (d - 1) < v (x ^ d) := by
      rw [Valuation.map_pow]
      have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hdpos).symm
      conv_rhs => rw [hd1, pow_succ']
      have hppos : (0 : Γ₀) < v x ^ (d - 1) := pow_pos hvx0 _
      exact (mul_lt_mul_iff_left₀ hppos).mpr hgt
    exact not_lt_of_ge hle hlt

private lemma isAlgClosed_of_dense_krullValuation_aux
    {F : Type*} [Field F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
    [(nhds (0 : F)).IsCountablyGenerated]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hnhds : ∀ U : Set F, U ∈ nhds (0 : F) ↔ ∃ γ : Γ₀, γ ≠ 0 ∧ ∀ x : F, v x < γ → x ∈ U)
    (F₁ : Subfield F) (hF₁ : IsAlgClosed F₁) (hdense : Dense (F₁ : Set F)) :
    IsAlgClosed F := by
  have hball : ∀ γ : Γ₀, γ ≠ 0 → {x : F | v x < γ} ∈ nhds (0 : F) := fun γ hγ =>
    (hnhds _).mpr ⟨γ, hγ, fun _ hx => hx⟩
  obtain ⟨B, hB⟩ := (nhds (0 : F)).exists_antitone_basis
  have hγex : ∀ n : ℕ, ∃ γ : Γ₀, γ ≠ 0 ∧ γ ≤ 1 ∧ ∀ x : F, v x < γ → x ∈ B n := by
    intro n
    obtain ⟨γ, hγ0, hγ⟩ := (hnhds (B n)).mp (hB.mem n)
    refine ⟨min γ 1, ?_, min_le_right _ _, fun x hx => hγ x (lt_of_lt_of_le hx (min_le_left _ _))⟩
    rcases min_cases γ 1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact hγ0
    · rw [h1]; exact one_ne_zero
  choose γ₀ hγ₀_ne hγ₀_le1 hγ₀_sub using hγex
  let γ : ℕ → Γ₀ := fun n => Nat.rec (γ₀ 0) (fun k prev => min prev (γ₀ (k + 1))) n
  have hγ_pos : ∀ n, (0 : Γ₀) < γ n := by
    intro n
    induction n with
    | zero => exact zero_lt_iff.mpr (hγ₀_ne 0)
    | succ k ih => exact lt_min ih (zero_lt_iff.mpr (hγ₀_ne (k + 1)))
  have hγ_le1 : ∀ n, γ n ≤ 1 := by
    intro n
    induction n with
    | zero => exact hγ₀_le1 0
    | succ k ih => exact le_trans (min_le_left _ _) ih
  have hγ_anti : Antitone γ :=
    antitone_nat_of_succ_le (fun _ => min_le_left _ _)
  have hγ_in_B : ∀ n x, v x < γ n → x ∈ B n := by
    intro n x hx
    cases n with
    | zero => exact hγ₀_sub 0 x hx
    | succ k => exact hγ₀_sub (k + 1) x (lt_of_lt_of_le hx (min_le_right _ _))
  by_cases hdisc : ∃ δ : Γ₀, δ ≠ 0 ∧ ∀ y : F, v y < δ → y = 0
  · obtain ⟨δ, hδ0, hδ⟩ := hdisc
    refine @IsAlgClosed.of_exists_root F _ (fun P _ hPirr => ?_)
    have hsurj : ∀ z : F, z ∈ F₁ := by
      intro z
      have hopen : IsOpen {w : F | v (w - z) < δ} := by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        have h0 : {u : F | v u < δ} ∈ nhds (0 : F) := hball δ hδ0
        have hadd : ContinuousAt (fun u : F => u - w) w := by
          have hc : Continuous (fun u : F => u - w) :=
            (IsUniformAddGroup.uniformContinuous_sub.comp
              (uniformContinuous_id.prodMk uniformContinuous_const)).continuous
          exact hc.continuousAt
        have hmem : (fun u : F => u - w) ⁻¹' {u : F | v u < δ} ∈ nhds w := by
          apply hadd.preimage_mem_nhds
          simpa [sub_self] using h0
        refine Filter.mem_of_superset hmem (fun u hu => ?_)
        have : u - w = 0 := hδ _ hu
        have huw : u = w := sub_eq_zero.mp this
        simpa [huw] using hw
      obtain ⟨w, hw1, hw2⟩ := hdense.inter_open_nonempty _ hopen ⟨z, by
        change v (z - z) < δ
        rw [sub_self, Valuation.map_zero]
        exact zero_lt_iff.mpr hδ0⟩
      have hwz : w = z := sub_eq_zero.mp (hδ _ hw1)
      exact hwz ▸ hw2
    let e : F₁ ≃+* F :=
      { toFun := Subtype.val
        invFun := fun z => ⟨z, hsurj z⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    let P₁ : F₁[X] := P.map e.symm.toRingHom
    have hP₁deg : P₁.degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
      exact ne_of_gt hPirr.degree_pos
    obtain ⟨r, hr⟩ := @IsAlgClosed.exists_root F₁ _ hF₁ P₁ hP₁deg
    refine ⟨e r, ?_⟩
    have h1 : (P₁.map e.toRingHom).eval (e r) = 0 := by
      have hh := (P₁.hom_eval₂ (RingHom.id _) e.toRingHom r).symm
      rw [RingHom.comp_id] at hh
      exact (Polynomial.eval_map e.toRingHom (e r)).trans
        (hh.trans ((congrArg e hr).trans (map_zero e)))
    have h2 : P₁.map e.toRingHom = P := by ext k; simp [P₁]
    rwa [h2] at h1
  · have hnondisc : ∀ δ : Γ₀, δ ≠ 0 → ∃ y : F, y ≠ 0 ∧ v y < δ := by
      intro δ hδ
      by_contra hno
      exact hdisc ⟨δ, hδ, fun y hy => by
        by_contra hy0
        exact hno ⟨y, hy0, hy⟩⟩
    have hcoinit : ∀ ε : Γ₀, ε ≠ 0 → ∃ n : ℕ, γ n < ε := by
      intro ε hε
      obtain ⟨y, hy0, hvy⟩ := hnondisc ε hε
      have hvy0 : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy0
      obtain ⟨n, -, hn⟩ := hB.1.mem_iff.mp (hball (v y) hvy0)
      obtain ⟨z, hz0, hvz⟩ := hnondisc (γ n) (ne_of_gt (hγ_pos n))
      have hvz0 : v z ≠ 0 := (Valuation.ne_zero_iff v).mpr hz0
      obtain ⟨m, -, hm⟩ := hB.1.mem_iff.mp (hball (v z) hvz0)
      refine ⟨m, ?_⟩
      have hgm_le : γ m ≤ v z := le_of_not_gt (fun hlt => lt_irrefl _ (hm (hγ_in_B m z hlt)))
      have hvz_lt_vy : v z < v y := hn (hγ_in_B n z hvz)
      exact lt_trans (lt_of_le_of_lt hgm_le hvz_lt_vy) hvy
    have happrox : ∀ (z : F) (δ : Γ₀), δ ≠ 0 → ∃ a : F₁, v ((a : F) - z) < δ := by
      intro z δ hδ
      have hopen : IsOpen {w : F | v (w - z) < δ} := by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        have hsub : Continuous (fun u : F => u - w) :=
          (IsUniformAddGroup.uniformContinuous_sub.comp
            (uniformContinuous_id.prodMk uniformContinuous_const)).continuous
        have hmem : (fun u : F => u - w) ⁻¹' {u : F | v u < δ} ∈ nhds w :=
          hsub.continuousAt.preimage_mem_nhds (by simpa [sub_self] using hball δ hδ)
        refine Filter.mem_of_superset hmem (fun u hu => ?_)
        have heq : u - z = (u - w) + (w - z) := by ring
        change v (u - z) < δ
        rw [heq]
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt hu hw)
      obtain ⟨w, hw1, hw2⟩ := hdense.inter_open_nonempty _ hopen ⟨z, by
        change v (z - z) < δ
        rw [sub_self, Valuation.map_zero]
        exact zero_lt_iff.mpr hδ⟩
      exact ⟨⟨w, hw2⟩, hw1⟩
    refine @IsAlgClosed.of_exists_root F _ (fun P hPm hPirr => ?_)
    set d := P.natDegree
    have hd : 0 < d := hPirr.natDegree_pos
    let M : Γ₀ := (range d).sup' ⟨0, mem_range.mpr hd⟩ (fun j => max 1 (v (P.coeff j)))
    have hM1 : (1 : Γ₀) ≤ M :=
      le_trans (le_max_left 1 _) (le_sup' (fun j => max 1 (v (P.coeff j))) (mem_range.mpr hd))
    have hMpos : (0 : Γ₀) < M := lt_of_lt_of_le zero_lt_one hM1
    have hMcoeff : ∀ j < d, v (P.coeff j) ≤ M := fun j hj =>
      le_trans (le_max_right 1 _) (le_sup' (fun j => max 1 (v (P.coeff j))) (mem_range.mpr hj))
    have hcoeff_approx : ∀ (m j : ℕ), ∃ a : F₁, v ((a : F) - P.coeff j) < γ m ^ d := fun m j =>
      happrox (P.coeff j) (γ m ^ d) (ne_of_gt (pow_pos (hγ_pos m) d))
    choose a ha using hcoeff_approx
    let Q : ℕ → F₁[X] := fun m => X ^ d + ∑ j ∈ range d, C (a m j) * X ^ j
    have hQmon : ∀ m, (Q m).Monic := by
      intro m
      refine Polynomial.monic_X_pow_add ?_
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr (fun j hj => ?_)
      have hjd : j < d := mem_range.mp hj
      refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j _) ?_
      exact WithBot.coe_lt_coe.mpr hjd
    have hQdeg : ∀ m, (Q m).natDegree = d := by
      intro m
      refine Polynomial.natDegree_eq_of_degree_eq_some ?_
      rw [Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow d
      · rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr (fun j hj => ?_)
        exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j _)
          (WithBot.coe_lt_coe.mpr (mem_range.mp hj))
    have hQcoeff : ∀ m j, j < d → (Q m).coeff j = a m j := by
      intro m j hj
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt hj), zero_add,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [sum_ite_eq, if_pos (mem_range.mpr hj)]
    have hQroots : ∀ m, ∃ r : Fin d → F₁, Q m = ∏ i : Fin d, (X - C (r i)) := by
      intro m
      obtain ⟨r, hr⟩ := @poly_splits_factorization F₁ _ hF₁ (Q m) (hQmon m)
      refine ⟨fun i => r (i.cast (hQdeg m).symm), hr.trans ?_⟩
      exact (Equiv.prod_comp (finCongr (hQdeg m).symm) (fun k => X - C (r k))).symm
    choose r hr using hQroots
    have hQeval0 : ∀ m (i : Fin d), ((Q m).map F₁.subtype).eval ((r m i : F₁) : F) = 0 := by
      intro m i
      have h1 : (Q m).eval (r m i) = 0 := by
        rw [hr m, Polynomial.eval_prod]
        refine prod_eq_zero (mem_univ i) ?_
        simp
      have hh := ((Q m).hom_eval₂ (RingHom.id _) F₁.subtype (r m i)).symm
      rw [RingHom.comp_id] at hh
      exact (Polynomial.eval_map F₁.subtype _).trans
        (hh.trans ((congrArg F₁.subtype h1).trans (map_zero F₁.subtype)))
    have hr_bound : ∀ m (i : Fin d), v ((r m i : F₁) : F) ≤ M := by
      intro m i
      have hQm' : ((Q m).map F₁.subtype).Monic := (hQmon m).map F₁.subtype
      have hQd' : ((Q m).map F₁.subtype).natDegree = d := by
        rw [hQmon m |>.natDegree_map, hQdeg m]
      refine root_val_le v hQm' M hM1 (fun j hj => ?_) (hQeval0 m i)
      rw [hQd'] at hj
      rw [Polynomial.coeff_map, hQcoeff m j hj]
      change v ((a m j : F₁) : F) ≤ M
      have heq : ((a m j : F₁) : F) = (((a m j : F₁) : F) - P.coeff j) + P.coeff j := by ring
      rw [heq]
      refine le_trans (v.map_add _ _) (max_le ?_ (hMcoeff j hj))
      exact le_trans (le_of_lt (ha m j))
        (le_trans (pow_le_one' (hγ_le1 m) _) hM1)
    have hstep : ∀ m (i : Fin d), ∃ i' : Fin d,
        v (((r m i : F₁) : F) - ((r (m + 1) i' : F₁) : F)) ≤ M * γ m := by
      intro m i
      set xm : F := ((r m i : F₁) : F)
      have hprod_val : ∏ k : Fin d, v (xm - ((r (m + 1) k : F₁) : F)) =
          v (((Q (m + 1)).map F₁.subtype).eval xm) := by
        conv_rhs => rw [hr (m + 1), Polynomial.map_prod, Polynomial.eval_prod, map_prod]
        refine Fintype.prod_congr _ _ (fun k => by simp)
      have hdiff : ((Q (m + 1)).map F₁.subtype).eval xm =
          ∑ j ∈ range d, (((a (m + 1) j : F₁) : F) - ((a m j : F₁) : F)) * xm ^ j := by
        have h0 := hQeval0 m i
        rw [← sub_zero (((Q (m + 1)).map F₁.subtype).eval xm), ← h0]
        simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C]
        change (xm ^ d + ∑ j ∈ range d, ((a (m + 1) j : F₁) : F) * xm ^ j) -
          (xm ^ d + ∑ j ∈ range d, ((a m j : F₁) : F) * xm ^ j) = _
        rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
        exact sum_congr rfl (fun j _ => (sub_mul _ _ _).symm)
      have hle : ∏ k : Fin d, v (xm - ((r (m + 1) k : F₁) : F)) ≤ (M * γ m) ^ d := by
        rw [hprod_val, hdiff, mul_pow]
        refine val_sum_le v (range d) _ _ (fun j hj => ?_)
        rw [Valuation.map_mul, Valuation.map_pow]
        have h1 : v (((a (m + 1) j : F₁) : F) - ((a m j : F₁) : F)) ≤ γ m ^ d := by
          have heq : ((a (m + 1) j : F₁) : F) - ((a m j : F₁) : F) =
              (((a (m + 1) j : F₁) : F) - P.coeff j) - (((a m j : F₁) : F) - P.coeff j) := by
            ring
          rw [heq]
          refine le_trans (v.map_sub _ _) (max_le ?_ (le_of_lt (ha m j)))
          exact le_trans (le_of_lt (ha (m + 1) j))
            (pow_le_pow_left' (hγ_anti (Nat.le_succ m)) d)
        have h2 : v xm ^ j ≤ M ^ d := by
          have hjd : j ≤ d := le_of_lt (mem_range.mp hj)
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjd
          calc
            v xm ^ j ≤ M ^ j := pow_le_pow_left' (hr_bound m i) j
            _ ≤ M ^ d := by
              rw [hk, pow_add]
              exact le_mul_of_one_le_right' (one_le_pow₀ hM1)
        rw [mul_comm (M ^ d)]
        exact mul_le_mul' h1 h2
      exact exists_factor_le_of_prod_le hd _ (M * γ m) hle
    choose nextIdx hnextIdx using hstep
    let idx : ℕ → Fin d := fun m => Nat.rec ⟨0, hd⟩ (fun k i => nextIdx k i) m
    let x : ℕ → F := fun m => ((r m (idx m) : F₁) : F)
    have htail : ∀ m n, m ≤ n → v (x m - x n) ≤ M * γ m := by
      intro m n hmn
      induction hmn with
      | refl =>
        rw [sub_self, Valuation.map_zero]
        exact zero_le
      | @step k hmk ih =>
        have heq : x m - x (k + 1) = (x m - x k) + (x k - x (k + 1)) := by ring
        rw [heq]
        refine le_trans (v.map_add _ _) (max_le ih ?_)
        refine le_trans (hnextIdx k (idx k)) ?_
        exact mul_le_mul_right (hγ_anti hmk) M
    have hcauchy : CauchySeq x := by
      rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero F,
        tendsto_comap_iff, tendsto_iff_forall_eventually_mem]
      intro U hU
      obtain ⟨ε, hε0, hεU⟩ := (hnhds U).mp hU
      obtain ⟨m₀, hm₀⟩ := hcoinit (M⁻¹ * ε) (mul_ne_zero (inv_ne_zero (ne_of_gt hMpos)) hε0)
      refine eventually_atTop.mpr ⟨(m₀, m₀), fun ⟨n₁, n₂⟩ ⟨hn₁, hn₂⟩ => hεU _ ?_⟩
      change v (x n₂ - x n₁) < ε
      have heq : x n₂ - x n₁ = (x n₂ - x m₀) - (x n₁ - x m₀) := by ring
      rw [heq]
      have hbd : M * γ m₀ < ε := by
        have := (mul_lt_mul_iff_right₀ hMpos).mpr hm₀
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hMpos), one_mul] at this
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_sub_swap]
        exact lt_of_le_of_lt (htail m₀ n₂ hn₂) hbd
      · rw [Valuation.map_sub_swap]
        exact lt_of_le_of_lt (htail m₀ n₁ hn₁) hbd
    obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hv_tend : ∀ (g : ℕ → F), (∀ ε : Γ₀, ε ≠ 0 → ∀ᶠ m in atTop, v (g m) < ε) →
        Tendsto g atTop (nhds 0) := by
      intro g hg
      rw [tendsto_iff_forall_eventually_mem]
      intro U hU
      obtain ⟨ε, hε0, hεU⟩ := (hnhds U).mp hU
      exact (hg ε hε0).mono (fun m hm => hεU _ hm)
    have hPeval : ∀ m, P.eval (x m) =
        ∑ j ∈ range d, (P.coeff j - ((a m j : F₁) : F)) * (x m) ^ j := by
      intro m
      have h0 : ((Q m).map F₁.subtype).eval (x m) = 0 := hQeval0 m (idx m)
      rw [← sub_zero (P.eval (x m)), ← h0]
      conv_lhs =>
        arg 1
        rw [Polynomial.eval_eq_sum_range, sum_range_succ, hPm.coeff_natDegree, one_mul, add_comm]
      simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C]
      change (x m ^ d + ∑ j ∈ range d, P.coeff j * x m ^ j) -
        (x m ^ d + ∑ j ∈ range d, ((a m j : F₁) : F) * x m ^ j) = _
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
      exact sum_congr rfl (fun j _ => (sub_mul _ _ _).symm)
    have hP0 : Tendsto (fun m => P.eval (x m)) atTop (nhds 0) := by
      refine hv_tend _ (fun ε hε0 => ?_)
      have hMd_pos : (0 : Γ₀) < M ^ d := pow_pos hMpos d
      obtain ⟨m₀, hm₀⟩ := hcoinit ((M ^ d)⁻¹ * ε)
        (mul_ne_zero (inv_ne_zero (ne_of_gt hMd_pos)) hε0)
      refine eventually_atTop.mpr ⟨m₀, fun m hm => ?_⟩
      rw [hPeval m]
      have h1 : v (∑ j ∈ range d, (P.coeff j - ((a m j : F₁) : F)) * (x m) ^ j) ≤
          γ m ^ d * M ^ d := by
        refine val_sum_le v (range d) _ _ (fun j hj => ?_)
        rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_sub_swap]
        have h2 : v (x m) ^ j ≤ M ^ d := by
          have hjd : j ≤ d := le_of_lt (mem_range.mp hj)
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hjd
          calc
            v (x m) ^ j ≤ M ^ j := pow_le_pow_left' (hr_bound m (idx m)) j
            _ ≤ M ^ d := by
              rw [hk, pow_add]
              exact le_mul_of_one_le_right' (one_le_pow₀ hM1)
        exact mul_le_mul' (le_of_lt (ha m j)) h2
      have hgm : γ m ≤ γ m₀ := hγ_anti hm
      have hgmd : γ m ^ d ≤ γ m₀ := by
        rw [← Nat.sub_add_cancel hd, pow_succ]
        exact le_trans (mul_le_of_le_one_left' (pow_le_one' (hγ_le1 m) _)) hgm
      have hlt : γ m₀ * M ^ d < ε := by
        have := (mul_lt_mul_iff_right₀ hMd_pos).mpr hm₀
        rw [mul_comm (γ m₀)]
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hMd_pos), one_mul] at this
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (mul_le_mul_left hgmd (M ^ d)) hlt)
    have hPdiff : ∀ ε : Γ₀, ε ≠ 0 → ∀ᶠ m in atTop, v (P.eval (x m) - P.eval xLim) < ε := by
      intro ε hε0
      have hxlim_le : ∃ B₀ : Γ₀, 1 ≤ B₀ ∧ v xLim ≤ B₀ ∧ M ≤ B₀ :=
        ⟨max M (v xLim), le_trans hM1 (le_max_left _ _), le_max_right _ _, le_max_left _ _⟩
      obtain ⟨B₀, hB₀1, hxlimB, hMB⟩ := hxlim_le
      let C₀ : Γ₀ := M * B₀ ^ d
      have hC₀pos : (0 : Γ₀) < C₀ :=
        mul_pos hMpos (pow_pos (lt_of_lt_of_le zero_lt_one hB₀1) d)
      have hδ0 : C₀⁻¹ * ε ≠ 0 := mul_ne_zero (inv_ne_zero (ne_of_gt hC₀pos)) hε0
      have hev : ∀ᶠ m in atTop, x m - xLim ∈ {u : F | v u < C₀⁻¹ * ε} := by
        have hsub : Tendsto (fun m => x m - xLim) atTop (nhds 0) := by
          simpa only [sub_self] using hxLim.sub_const xLim
        exact hsub (hball _ hδ0)
      refine hev.mono (fun m hm => ?_)
      have hpe : P.eval (x m) - P.eval xLim =
          (x m - xLim) * ((∑ i ∈ range d, (x m) ^ i * xLim ^ (d - 1 - i)) +
            ∑ j ∈ range d, P.coeff j * ∑ i ∈ range j, (x m) ^ i * xLim ^ (j - 1 - i)) := by
        have hevP : ∀ z : F, P.eval z = ∑ j ∈ range d, P.coeff j * z ^ j + z ^ d := by
          intro z
          rw [Polynomial.eval_eq_sum_range, sum_range_succ, hPm.coeff_natDegree, one_mul]
        rw [hevP (x m), hevP xLim]
        have hsub1 : (∑ j ∈ range d, P.coeff j * x m ^ j + x m ^ d) -
            (∑ j ∈ range d, P.coeff j * xLim ^ j + xLim ^ d) =
            (x m ^ d - xLim ^ d) + ∑ j ∈ range d, P.coeff j * (x m ^ j - xLim ^ j) := by
          have hs : (∑ j ∈ range d, P.coeff j * x m ^ j) - (∑ j ∈ range d, P.coeff j * xLim ^ j) =
              ∑ j ∈ range d, P.coeff j * (x m ^ j - xLim ^ j) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl (fun _ _ => (mul_sub _ _ _).symm)
          rw [← hs]; ring
        have hgs : ∀ k : ℕ, x m ^ k - xLim ^ k =
            (x m - xLim) * ∑ i ∈ range k, x m ^ i * xLim ^ (k - 1 - i) := by
          intro k
          rw [mul_comm, geom_sum₂_mul]
        rw [hsub1, hgs d, mul_add]
        congr 1
        rw [mul_sum]
        refine sum_congr rfl (fun j _ => ?_)
        rw [hgs j]
        ring
      rw [hpe, Valuation.map_mul]
      have hbig : v ((∑ i ∈ range d, (x m) ^ i * xLim ^ (d - 1 - i)) +
          ∑ j ∈ range d, P.coeff j * ∑ i ∈ range j, (x m) ^ i * xLim ^ (j - 1 - i)) ≤ C₀ := by
        have hpow_le : ∀ k, k ≤ d → ∀ i < k, v (x m ^ i * xLim ^ (k - 1 - i)) ≤ B₀ ^ d := by
          intro k hkd i hik
          rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          have hxmB : v (x m) ≤ B₀ := le_trans (hr_bound m (idx m)) hMB
          calc
            v (x m) ^ i * v xLim ^ (k - 1 - i) ≤ B₀ ^ i * B₀ ^ (k - 1 - i) :=
              mul_le_mul' (pow_le_pow_left' hxmB i) (pow_le_pow_left' hxlimB _)
            _ ≤ B₀ ^ d := by
              have hle' : i + (k - 1 - i) ≤ d := by omega
              obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle'
              have h1pow : (1 : Γ₀) ≤ B₀ ^ t := by
                simpa only [one_pow] using pow_le_pow_left' hB₀1 t
              calc
                B₀ ^ i * B₀ ^ (k - 1 - i) = B₀ ^ (i + (k - 1 - i)) * 1 := by
                  rw [← pow_add, mul_one]
                _ ≤ B₀ ^ (i + (k - 1 - i)) * B₀ ^ t := mul_le_mul' le_rfl h1pow
                _ = B₀ ^ d := by rw [← pow_add, ← ht]
        refine le_trans (v.map_add _ _) (max_le ?_ ?_)
        · refine val_sum_le v (range d) _ _ (fun i hi => ?_)
          refine le_trans (hpow_le d le_rfl i (mem_range.mp hi)) ?_
          exact le_mul_of_one_le_left' hM1
        · refine val_sum_le v (range d) _ _ (fun j hj => ?_)
          rw [Valuation.map_mul]
          refine mul_le_mul' (hMcoeff j (mem_range.mp hj)) ?_
          exact val_sum_le v (range j) _ _ (fun i hi =>
            hpow_le j (le_of_lt (mem_range.mp hj)) i (mem_range.mp hi))
      have hlt : v (x m - xLim) * C₀ < ε := by
        have := (mul_lt_mul_iff_right₀ hC₀pos).mpr hm
        rw [mul_comm _ C₀]
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hC₀pos), one_mul] at this
      exact lt_of_le_of_lt (mul_le_mul_right hbig _) hlt
    refine ⟨xLim, ?_⟩
    by_contra hne
    have hvne : v (P.eval xLim) ≠ 0 := (Valuation.ne_zero_iff v).mpr hne
    have h1 : ∀ᶠ m in atTop, v (P.eval (x m)) < v (P.eval xLim) := by
      have := hP0 (hball _ hvne)
      exact this
    have h2 := hPdiff (v (P.eval xLim)) hvne
    obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
    have heq : P.eval xLim = P.eval (x m) - (P.eval (x m) - P.eval xLim) := by ring
    have hlt : v (P.eval xLim) < v (P.eval xLim) := by
      conv_lhs => rw [heq]
      exact lt_of_le_of_lt (v.map_sub _ _) (max_lt hm1 hm2)
    exact lt_irrefl _ hlt

private lemma isAlgClosed_of_dense_ultrametric {C : Type*} [NormedField C] [CompleteSpace C]
    (hultra : ∀ x y : C, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (F₁ : Subfield C) (hF₁ : IsAlgClosed F₁) (hdense : Dense (F₁ : Set C)) :
    IsAlgClosed C := by
  let v : Valuation C NNReal :=
    { toFun := fun x => ‖x‖₊
      map_zero' := nnnorm_zero
      map_one' := nnnorm_one
      map_mul' := nnnorm_mul
      map_add_le_max' := fun x y => by
        exact_mod_cast hultra x y }
  refine isAlgClosed_of_dense_krullValuation_aux v ?_ F₁ hF₁ hdense
  intro U
  rw [Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨Real.toNNReal ε, ?_, fun x hx => hsub ?_⟩
    · exact ne_of_gt (Real.toNNReal_pos.mpr hε)
    · rw [Metric.mem_ball, dist_zero_right]
      have hx' : (‖x‖₊ : ℝ) < (Real.toNNReal ε : ℝ) := by exact_mod_cast hx
      simpa [Real.coe_toNNReal ε (le_of_lt hε)] using hx'
  · rintro ⟨γ, hγ, hsub⟩
    have hγpos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast zero_lt_iff.mpr hγ
    refine ⟨(γ : ℝ), hγpos, fun x hx => hsub x ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact_mod_cast hx

private lemma perfectField_of_dense_powMulNorm_aux
    {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    [MetricSpace F] [CompleteSpace F] [IsTopologicalRing F]
    (htrans : ∀ x y z : F, dist (x + z) (y + z) = dist x y)
    (hpow : ∀ x : F, dist (x ^ p) 0 = dist x 0 ^ p)
    (F₁ : Subfield F) (hF₁ : PerfectField F₁) (hdense : Dense (F₁ : Set F)) :
    PerfectField F := by
  have : CharP F₁ p := (RingHom.charP_iff F₁.subtype F₁.subtype.injective p).mpr inferInstance
  have : ExpChar F₁ p := ExpChar.prime hp.out
  have : ExpChar F p := ExpChar.prime hp.out
  have hdist_sub : ∀ x y : F, dist x y = dist (x - y) 0 := fun x y => by
    have := htrans x y (-y)
    simpa [sub_eq_add_neg] using this.symm
  have hsurj₁ : Function.Surjective (frobenius F₁ p) := surjective_frobenius F₁ p
  have hsurj : Function.Surjective (frobenius F p) := by
    intro z
    have happ : ∀ n : ℕ, ∃ a : F₁, dist ((a : F₁) : F) z < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨w, hw1, hw2⟩ := hdense.inter_open_nonempty (Metric.ball z (1 / ((n : ℝ) + 1)))
        Metric.isOpen_ball ⟨z, Metric.mem_ball_self hpos⟩
      rw [Metric.mem_ball] at hw1
      exact ⟨⟨w, hw2⟩, hw1⟩
    choose a ha using happ
    choose b hb using fun n => hsurj₁ (a n)
    have hbp : ∀ n, ((b n : F₁) : F) ^ p = ((a n : F₁) : F) := by
      intro n
      have := congrArg (F₁.subtype : F₁ → F) (hb n)
      simpa [frobenius_def] using this
    have hcauchy : CauchySeq (fun n => ((b n : F₁) : F)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hεp : (0 : ℝ) < ε ^ p := pow_pos hε p
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε ^ p)
      refine ⟨N, fun j hj k hk => ?_⟩
      have hsubp : dist ((b j : F₁) : F) ((b k : F₁) : F) ^ p < ε ^ p := by
        rw [hdist_sub, ← hpow, sub_pow_char, hbp j, hbp k, ← hdist_sub]
        have hhalf : ∀ m, N ≤ m → (1 : ℝ) / ((m : ℝ) + 1) < ε ^ p / 2 := by
          intro m hm
          have hNm : (2 : ℝ) / ε ^ p < (m : ℝ) + 1 := by
            have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
            linarith
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          have := (div_lt_iff₀ hεp).mp hNm
          linarith
        calc
          dist ((a j : F₁) : F) ((a k : F₁) : F)
              ≤ dist ((a j : F₁) : F) z + dist z ((a k : F₁) : F) := dist_triangle _ _ _
          _ = dist ((a j : F₁) : F) z + dist ((a k : F₁) : F) z := by rw [dist_comm z]
          _ < 1 / ((j : ℝ) + 1) + 1 / ((k : ℝ) + 1) := add_lt_add (ha j) (ha k)
          _ < ε ^ p / 2 + ε ^ p / 2 := add_lt_add (hhalf j hj) (hhalf k hk)
          _ = ε ^ p := add_halves _
      by_contra hge
      have : ε ^ p ≤ dist ((b j : F₁) : F) ((b k : F₁) : F) ^ p :=
        pow_le_pow_left₀ (le_of_lt hε) (le_of_not_gt hge) p
      exact not_lt_of_ge this hsubp
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, ?_⟩
    rw [frobenius_def]
    have hyp : Tendsto (fun n => ((b n : F₁) : F) ^ p) atTop (nhds (y ^ p)) := hy.pow p
    have haz : Tendsto (fun n => ((a n : F₁) : F)) atTop (nhds z) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      refine lt_trans (ha n) ?_
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : (1 : ℝ) < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).mp hN
        linarith [mul_comm (N : ℝ) ε]
      have h2 : (N : ℝ) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      nlinarith
    simp_rw [hbp] at hyp
    exact tendsto_nhds_unique hyp haz
  have hbij : Function.Bijective (frobenius F p) := ⟨frobenius_inj F p, hsurj⟩
  have hpr : PerfectRing F p := ⟨hbij⟩
  exact PerfectRing.toPerfectField F p

/-! ### Part 2: General weighted subfield-distance topological fields -/

private noncomputable def subDist {C : Type*} [NormedField C] (S : Subfield C) (x : C) : ℝ :=
  sInf (Set.range (fun a : S => ‖x - (a : C)‖))

private lemma subDist_bddBelow {C : Type*} [NormedField C] (S : Subfield C) (x : C) :
    BddBelow (Set.range (fun a : S => ‖x - (a : C)‖)) :=
  ⟨0, by rintro _ ⟨a, rfl⟩; exact norm_nonneg _⟩

private lemma subDist_range_nonempty {C : Type*} [NormedField C] (S : Subfield C) (x : C) :
    (Set.range (fun a : S => ‖x - (a : C)‖)).Nonempty :=
  ⟨‖x - ((0 : S) : C)‖, 0, rfl⟩

private lemma subDist_le_norm_sub {C : Type*} [NormedField C] (S : Subfield C) (x : C) (a : S) :
    subDist S x ≤ ‖x - (a : C)‖ :=
  csInf_le (subDist_bddBelow S x) ⟨a, rfl⟩

private lemma subDist_nonneg {C : Type*} [NormedField C] (S : Subfield C) (x : C) :
    0 ≤ subDist S x :=
  le_csInf (subDist_range_nonempty S x) (by rintro _ ⟨a, rfl⟩; exact norm_nonneg _)

private lemma subDist_le_norm {C : Type*} [NormedField C] (S : Subfield C) (x : C) :
    subDist S x ≤ ‖x‖ := by
  simpa using subDist_le_norm_sub S x 0

private lemma subDist_of_mem {C : Type*} [NormedField C] (S : Subfield C) {x : C} (hx : x ∈ S) :
    subDist S x = 0 :=
  le_antisymm (by simpa using subDist_le_norm_sub S x ⟨x, hx⟩) (subDist_nonneg S x)

private lemma subDist_neg {C : Type*} [NormedField C] (S : Subfield C) (x : C) :
    subDist S (-x) = subDist S x := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (subDist_range_nonempty S x) ?_
    rintro _ ⟨a, rfl⟩
    refine le_trans (subDist_le_norm_sub S (-x) (-a)) (le_of_eq ?_)
    have : -x - ((-a : S) : C) = -(x - (a : C)) := by simp only [NegMemClass.coe_neg]; ring
    rw [this, norm_neg]
  · refine le_csInf (subDist_range_nonempty S (-x)) ?_
    rintro _ ⟨a, rfl⟩
    refine le_trans (subDist_le_norm_sub S x (-a)) (le_of_eq ?_)
    have : x - ((-a : S) : C) = -(-x - (a : C)) := by simp only [NegMemClass.coe_neg]; ring
    rw [this, norm_neg]

private lemma exists_lt_subDist_add {C : Type*} [NormedField C] (S : Subfield C) (x : C)
    {η : ℝ} (hη : 0 < η) :
    ∃ a : S, ‖x - (a : C)‖ < subDist S x + η := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_lt_of_csInf_lt (subDist_range_nonempty S x)
    (lt_add_of_pos_right (subDist S x) hη)
  exact ⟨a, ha⟩

private lemma subDist_add_le {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖) (S : Subfield C) (x y : C) :
    subDist S (x + y) ≤ max (subDist S x) (subDist S y) := by
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  obtain ⟨a, ha⟩ := exists_lt_subDist_add S x hη
  obtain ⟨b, hb⟩ := exists_lt_subDist_add S y hη
  refine le_trans (subDist_le_norm_sub S (x + y) (a + b)) ?_
  have heq : x + y - ((a + b : S) : C) = (x - (a : C)) + (y - (b : C)) := by
    simp only [AddMemClass.coe_add]; ring
  rw [heq]
  refine le_trans (hultra _ _) (max_le ?_ ?_)
  · exact le_trans (le_of_lt ha) (add_le_add_left (le_max_left _ _) η)
  · exact le_trans (le_of_lt hb) (add_le_add_left (le_max_right _ _) η)

private lemma subDist_sub_le {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖) (S : Subfield C) (x y : C) :
    subDist S (x - y) ≤ max (subDist S x) (subDist S y) := by
  rw [sub_eq_add_neg, ← subDist_neg S y]
  exact subDist_add_le hultra S x (-y)

private lemma subDist_add_mem {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖) (S : Subfield C) (x : C) {y : C} (hy : y ∈ S) :
    subDist S (x + y) = subDist S x := by
  refine le_antisymm ?_ ?_
  · simpa [subDist_of_mem S hy, subDist_nonneg S x] using subDist_add_le hultra S x y
  · have h := subDist_add_le hultra S (x + y) (-y)
    simpa [add_neg_cancel_right, subDist_of_mem S (S.neg_mem hy),
      subDist_nonneg S (x + y)] using h

private lemma norm_eq_of_norm_sub_lt {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖) {x y : C} (h : ‖x - y‖ < ‖x‖) :
    ‖y‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · have heq : y = x + (-(x - y)) := by ring
    conv_lhs => rw [heq]
    refine le_trans (hultra _ _) (max_le le_rfl ?_)
    rw [norm_neg]; exact le_of_lt h
  · by_contra hlt
    have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
      simpa [sub_add_cancel] using hultra (x - y) y
    exact not_lt_of_ge h1 (max_lt h (lt_of_not_ge hlt))

private lemma subDist_mul_le {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖) (S : Subfield C) (x y : C) :
    subDist S (x * y) ≤ max (‖x‖ * subDist S y) (‖y‖ * subDist S x) := by
  by_cases hx0 : x = 0
  · simp [hx0, subDist_of_mem S S.zero_mem]
  by_cases hy0 : y = 0
  · simp [hy0, subDist_of_mem S S.zero_mem]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  rcases eq_or_lt_of_le (subDist_le_norm S x) with hxeq | hxlt
  · refine le_trans (subDist_le_norm S (x * y)) ?_
    rw [norm_mul, mul_comm, ← hxeq]
    exact le_max_right _ _
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    let η : ℝ := min ((‖x‖ - subDist S x) / 2) (min (ε / ‖x‖) (ε / ‖y‖))
    have hηpos : 0 < η :=
      lt_min (half_pos (sub_pos.mpr hxlt)) (lt_min (div_pos hε hxpos) (div_pos hε hypos))
    obtain ⟨a, ha⟩ := exists_lt_subDist_add S x hηpos
    obtain ⟨b, hb⟩ := exists_lt_subDist_add S y hηpos
    have halt : ‖x - (a : C)‖ < ‖x‖ := by
      have : η ≤ (‖x‖ - subDist S x) / 2 := min_le_left _ _
      linarith
    have hanorm : ‖(a : C)‖ = ‖x‖ := norm_eq_of_norm_sub_lt hultra halt
    refine le_trans (subDist_le_norm_sub S (x * y) (a * b)) ?_
    have heq : x * y - ((a * b : S) : C) = (a : C) * (y - (b : C)) + y * (x - (a : C)) := by
      simp only [MulMemClass.coe_mul]; ring
    rw [heq]
    refine le_trans (hultra _ _) (max_le ?_ ?_)
    · rw [norm_mul, hanorm]
      have h1 : ‖x‖ * ‖y - (b : C)‖ ≤ ‖x‖ * (subDist S y + η) :=
        mul_le_mul_of_nonneg_left (le_of_lt hb) (le_of_lt hxpos)
      have h2 : ‖x‖ * η ≤ ε := by
        have : η ≤ ε / ‖x‖ := le_trans (min_le_right _ _) (min_le_left _ _)
        exact le_trans (mul_le_mul_of_nonneg_left this (le_of_lt hxpos))
          (le_of_eq (mul_div_cancel₀ ε (ne_of_gt hxpos)))
      linarith [le_max_left (‖x‖ * subDist S y) (‖y‖ * subDist S x)]
    · rw [norm_mul]
      have h1 : ‖y‖ * ‖x - (a : C)‖ ≤ ‖y‖ * (subDist S x + η) :=
        mul_le_mul_of_nonneg_left (le_of_lt ha) (le_of_lt hypos)
      have h2 : ‖y‖ * η ≤ ε := by
        have : η ≤ ε / ‖y‖ := le_trans (min_le_right _ _) (min_le_right _ _)
        exact le_trans (mul_le_mul_of_nonneg_left this (le_of_lt hypos))
          (le_of_eq (mul_div_cancel₀ ε (ne_of_gt hypos)))
      linarith [le_max_right (‖x‖ * subDist S y) (‖y‖ * subDist S x)]

private lemma subDist_mul_mem {C : Type*} [NormedField C] (S : Subfield C)
    (x : C) {s : C} (hs : s ∈ S) :
    subDist S (x * s) = subDist S x * ‖s‖ := by
  by_cases hs0 : s = 0
  · simp [hs0, subDist_of_mem S S.zero_mem]
  have hspos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨a, ha⟩ := exists_lt_subDist_add S x (div_pos hε hspos)
    refine le_trans (subDist_le_norm_sub S (x * s) (a * ⟨s, hs⟩)) ?_
    have heq : x * s - ((a * ⟨s, hs⟩ : S) : C) = (x - (a : C)) * s := by
      simp only [MulMemClass.coe_mul]; ring
    rw [heq, norm_mul]
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt ha) (le_of_lt hspos)
    rw [add_mul, div_mul_cancel₀ ε (ne_of_gt hspos)] at h1
    exact h1
  · have hinv : s⁻¹ ∈ S := S.inv_mem hs
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    obtain ⟨a, ha⟩ := exists_lt_subDist_add S (x * s) hε
    have h1 : subDist S x ≤ ‖x - ((a * ⟨s⁻¹, hinv⟩ : S) : C)‖ :=
      subDist_le_norm_sub S x (a * ⟨s⁻¹, hinv⟩)
    have heq : x - ((a * ⟨s⁻¹, hinv⟩ : S) : C) = (x * s - (a : C)) * s⁻¹ := by
      simp only [MulMemClass.coe_mul]
      rw [sub_mul, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [heq, norm_mul, norm_inv] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hspos)
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hspos), mul_one] at h2
    linarith

private lemma subDist_inv_le {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖) (S : Subfield C) {x : C} (hx : x ≠ 0) :
    subDist S x⁻¹ ≤ ‖x‖⁻¹ ^ 2 * subDist S x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinv2 : 0 < ‖x‖⁻¹ ^ 2 := by positivity
  rcases eq_or_lt_of_le (subDist_le_norm S x) with hxeq | hxlt
  · refine le_trans (subDist_le_norm S x⁻¹) (le_of_eq ?_)
    rw [hxeq, norm_inv, sq, mul_assoc, inv_mul_cancel₀ (ne_of_gt hxpos), mul_one]
  · refine le_of_forall_pos_le_add (fun ε hε => ?_)
    let η : ℝ := min ((‖x‖ - subDist S x) / 2) (ε / ‖x‖⁻¹ ^ 2)
    have hηpos : 0 < η := lt_min (half_pos (sub_pos.mpr hxlt)) (div_pos hε hinv2)
    obtain ⟨a, ha⟩ := exists_lt_subDist_add S x hηpos
    have halt : ‖x - (a : C)‖ < ‖x‖ := by
      have : η ≤ (‖x‖ - subDist S x) / 2 := min_le_left _ _
      linarith
    have hanorm : ‖(a : C)‖ = ‖x‖ := norm_eq_of_norm_sub_lt hultra halt
    have ha0 : (a : C) ≠ 0 := norm_ne_zero_iff.mp (by rw [hanorm]; exact ne_of_gt hxpos)
    refine le_trans (subDist_le_norm_sub S x⁻¹ a⁻¹) ?_
    have heq : x⁻¹ - ((a⁻¹ : S) : C) = ((a : C) - x) * (x⁻¹ * (a : C)⁻¹) := by
      change x⁻¹ - (a : C)⁻¹ = _
      field_simp [hx, ha0]
    rw [heq, norm_mul, norm_mul, norm_inv, norm_inv, hanorm, norm_sub_rev, ← sq, mul_comm]
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt ha) (le_of_lt hinv2)
    have h2 : ‖x‖⁻¹ ^ 2 * η ≤ ε := by
      have : η ≤ ε / ‖x‖⁻¹ ^ 2 := min_le_right _ _
      exact le_trans (mul_le_mul_of_nonneg_left this (le_of_lt hinv2))
        (le_of_eq (mul_div_cancel₀ ε (ne_of_gt hinv2)))
    linarith

private def wMem {C : Type*} [NormedField C] (A : ℕ → Subfield C) (W : ℕ → ℝ) (x : C) : Prop :=
  Tendsto (fun n => W n * subDist (A n) x) atTop (nhds 0)

private noncomputable def wSubfield {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (A : ℕ → Subfield C) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) : Subfield C where
  carrier := {x : C | wMem A W x}
  zero_mem' := by
    change Tendsto (fun n => W n * subDist (A n) 0) atTop (nhds 0)
    simp_rw [subDist_of_mem _ (A _).zero_mem, mul_zero]
    exact tendsto_const_nhds
  one_mem' := by
    change Tendsto (fun n => W n * subDist (A n) 1) atTop (nhds 0)
    simp_rw [subDist_of_mem _ (A _).one_mem, mul_zero]
    exact tendsto_const_nhds
  neg_mem' {x} hx := by
    have hx' : Tendsto (fun n => W n * subDist (A n) x) atTop (nhds 0) := hx
    change Tendsto (fun n => W n * subDist (A n) (-x)) atTop (nhds 0)
    simpa only [subDist_neg] using hx'
  add_mem' {x y} hx hy :=
    squeeze_zero (fun n => mul_nonneg (hW n) (subDist_nonneg _ _))
      (fun n => by
        refine le_trans (mul_le_mul_of_nonneg_left (subDist_add_le hultra (A n) x y) (hW n)) ?_
        rw [mul_max_of_nonneg _ _ (hW n)])
      (by simpa only [max_self] using Tendsto.max hx hy)
  mul_mem' {x y} hx hy :=
    squeeze_zero (fun n => mul_nonneg (hW n) (subDist_nonneg _ _))
      (fun n => by
        refine le_trans (mul_le_mul_of_nonneg_left (subDist_mul_le hultra (A n) x y) (hW n)) ?_
        rw [mul_max_of_nonneg _ _ (hW n), ← mul_assoc, mul_comm (W n) ‖x‖, mul_assoc,
          ← mul_assoc (W n) ‖y‖, mul_comm (W n) ‖y‖, mul_assoc])
      (by
        have hx' : Tendsto (fun n => ‖y‖ * (W n * subDist (A n) x)) atTop (nhds 0) := by
          simpa only [mul_zero] using Tendsto.const_mul ‖y‖ hx
        have hy' : Tendsto (fun n => ‖x‖ * (W n * subDist (A n) y)) atTop (nhds 0) := by
          simpa only [mul_zero] using Tendsto.const_mul ‖x‖ hy
        simpa only [max_self] using Tendsto.max hy' hx')
  inv_mem' {x} hx := by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]
      change Tendsto (fun n => W n * subDist (A n) 0) atTop (nhds 0)
      simp_rw [subDist_of_mem _ (A _).zero_mem, mul_zero]
      exact tendsto_const_nhds
    · have hbd : ∀ n, W n * subDist (A n) x⁻¹ ≤ ‖x‖⁻¹ ^ 2 * (W n * subDist (A n) x) := fun n => by
        have h1 := mul_le_mul_of_nonneg_left (subDist_inv_le hultra (A n) hx0) (hW n)
        linarith
      have hlim : Tendsto (fun n => ‖x‖⁻¹ ^ 2 * (W n * subDist (A n) x)) atTop (nhds 0) := by
        simpa only [mul_zero] using Tendsto.const_mul (‖x‖⁻¹ ^ 2) hx
      exact squeeze_zero (fun n => mul_nonneg (hW n) (subDist_nonneg _ _)) hbd hlim

private lemma wSeq_bddAbove {C : Type*} [NormedField C]
    {A : ℕ → Subfield C} {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n) {x : C} (hx : wMem A W x) :
    BddAbove (Set.range (fun n => W n * subDist (A n) x)) := by
  have hfin : ∀ K : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ n < K, W n * subDist (A n) x ≤ M := by
    intro K
    induction K with
    | zero => exact ⟨1, le_rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨M, hM1, hM⟩ := ih
      refine ⟨max M (W k * subDist (A k) x), le_trans hM1 (le_max_left _ _), fun n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact le_trans (hM n hlt) (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx 1 zero_lt_one
  obtain ⟨M, hM1, hM⟩ := hfin N
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact hM n hn
  · have h1 := hN n (le_of_not_gt hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hW n) (subDist_nonneg _ _))] at h1
    exact le_trans (le_of_lt h1) hM1

private noncomputable def wNorm {C : Type*} [NormedField C]
    (A : ℕ → Subfield C) (W : ℕ → ℝ) (x : C) : ℝ :=
  max ‖x‖ (⨆ n : ℕ, W n * subDist (A n) x)

private lemma norm_le_wNorm {C : Type*} [NormedField C]
    (A : ℕ → Subfield C) (W : ℕ → ℝ) (x : C) :
    ‖x‖ ≤ wNorm A W x :=
  le_max_left _ _

private lemma term_le_wNorm {C : Type*} [NormedField C]
    {A : ℕ → Subfield C} {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n) {x : C} (hx : wMem A W x) (n : ℕ) :
    W n * subDist (A n) x ≤ wNorm A W x :=
  le_trans (le_ciSup (wSeq_bddAbove hW hx) n) (le_max_right _ _)

private lemma wNorm_le {C : Type*} [NormedField C]
    {A : ℕ → Subfield C} {W : ℕ → ℝ} {x : C} {B : ℝ}
    (h1 : ‖x‖ ≤ B) (h2 : ∀ n : ℕ, W n * subDist (A n) x ≤ B) :
    wNorm A W x ≤ B :=
  max_le h1 (Real.iSup_le h2 (le_trans (norm_nonneg x) h1))

private lemma wNorm_nonneg {C : Type*} [NormedField C]
    (A : ℕ → Subfield C) (W : ℕ → ℝ) (x : C) :
    0 ≤ wNorm A W x :=
  le_trans (norm_nonneg x) (le_max_left _ _)

private lemma wNorm_zero {C : Type*} [NormedField C]
    (A : ℕ → Subfield C) (W : ℕ → ℝ) :
    wNorm A W 0 = 0 :=
  le_antisymm (wNorm_le (by simp) (fun n => by simp [subDist_of_mem _ (A n).zero_mem]))
    (wNorm_nonneg A W 0)

private lemma wNorm_one {C : Type*} [NormedField C]
    (A : ℕ → Subfield C) (W : ℕ → ℝ) :
    wNorm A W 1 = 1 :=
  le_antisymm (wNorm_le (by simp) (fun n => by simp [subDist_of_mem _ (A n).one_mem]))
    (by simpa using norm_le_wNorm A W 1)

private lemma wNorm_of_mem_all {C : Type*} [NormedField C]
    (A : ℕ → Subfield C) (W : ℕ → ℝ) {x : C} (hx : ∀ n, x ∈ A n) :
    wNorm A W x = ‖x‖ :=
  le_antisymm (wNorm_le le_rfl (fun n => by
    rw [subDist_of_mem (A n) (hx n), mul_zero]
    exact norm_nonneg x)) (le_max_left _ _)

private lemma wNorm_neg {C : Type*} [NormedField C]
    (A : ℕ → Subfield C) (W : ℕ → ℝ) (x : C) :
    wNorm A W (-x) = wNorm A W x := by
  simp only [wNorm, norm_neg, subDist_neg]

private lemma wNorm_eq_zero {C : Type*} [NormedField C]
    (A : ℕ → Subfield C) (W : ℕ → ℝ) {x : C} (h : wNorm A W x = 0) :
    x = 0 :=
  norm_eq_zero.mp (le_antisymm (h ▸ norm_le_wNorm A W x) (norm_nonneg x))

private lemma wNorm_add_le {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    {A : ℕ → Subfield C} {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    {x y : C} (hx : wMem A W x) (hy : wMem A W y) :
    wNorm A W (x + y) ≤ max (wNorm A W x) (wNorm A W y) := by
  refine wNorm_le ?_ (fun n => ?_)
  · exact le_trans (hultra x y) (max_le_max (le_max_left _ _) (le_max_left _ _))
  · refine le_trans (mul_le_mul_of_nonneg_left (subDist_add_le hultra (A n) x y) (hW n)) ?_
    rw [mul_max_of_nonneg _ _ (hW n)]
    exact max_le_max (term_le_wNorm hW hx n) (term_le_wNorm hW hy n)

private lemma wNorm_mul_le {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    {A : ℕ → Subfield C} {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    {x y : C} (hx : wMem A W x) (hy : wMem A W y) :
    wNorm A W (x * y) ≤ wNorm A W x * wNorm A W y := by
  refine wNorm_le ?_ (fun n => ?_)
  · rw [norm_mul]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg y) (wNorm_nonneg A W x)
  · refine le_trans (mul_le_mul_of_nonneg_left (subDist_mul_le hultra (A n) x y) (hW n)) ?_
    rw [mul_max_of_nonneg _ _ (hW n)]
    refine max_le ?_ ?_
    · rw [← mul_assoc, mul_comm (W n) ‖x‖, mul_assoc]
      exact mul_le_mul (le_max_left _ _) (term_le_wNorm hW hy n)
        (mul_nonneg (hW n) (subDist_nonneg _ _)) (wNorm_nonneg A W x)
    · rw [← mul_assoc, mul_comm (W n) ‖y‖, mul_assoc, mul_comm ‖y‖]
      exact mul_le_mul (term_le_wNorm hW hx n) (le_max_left _ _)
        (norm_nonneg y) (wNorm_nonneg A W x)

private lemma wNorm_inv_le {C : Type*} [NormedField C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    {A : ℕ → Subfield C} {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    {x : C} (hx : wMem A W x) (hx0 : x ≠ 0) :
    wNorm A W x⁻¹ ≤ max ‖x‖⁻¹ (‖x‖⁻¹ ^ 2 * wNorm A W x) := by
  refine wNorm_le (by rw [norm_inv]; exact le_max_left _ _) (fun n => ?_)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans (mul_le_mul_of_nonneg_left (subDist_inv_le hultra (A n) hx0) (hW n)) ?_
  rw [← mul_assoc, mul_comm (W n), mul_assoc]
  exact mul_le_mul_of_nonneg_left (term_le_wNorm hW hx n) (sq_nonneg _)

private structure WData (C : Type*) [NormedField C] where
  hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖
  A : ℕ → Subfield C
  hA_mono : Monotone A
  W : ℕ → ℝ
  hW_one : ∀ n, 1 ≤ W n
  hW_mono : Monotone W

private lemma WData.hW_nonneg {C : Type*} [NormedField C] (D : WData C) (n : ℕ) :
    0 ≤ D.W n :=
  le_trans zero_le_one (D.hW_one n)

private structure WField {C : Type*} [NormedField C] (D : WData C) where
  val : C
  prop : wMem D.A D.W val

private lemma wField_ext {C : Type*} [NormedField C] {D : WData C} {x y : WField D}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private noncomputable abbrev WData.sub {C : Type*} [NormedField C] (D : WData C) : Subfield C :=
  wSubfield D.hultra D.A D.W D.hW_nonneg

private noncomputable instance wFieldField {C : Type*} [NormedField C] (D : WData C) :
    Field (WField D) where
  zero := ⟨0, D.sub.zero_mem⟩
  one := ⟨1, D.sub.one_mem⟩
  add x y := ⟨x.val + y.val, D.sub.add_mem x.prop y.prop⟩
  neg x := ⟨-x.val, D.sub.neg_mem x.prop⟩
  sub x y := ⟨x.val - y.val, D.sub.sub_mem x.prop y.prop⟩
  mul x y := ⟨x.val * y.val, D.sub.mul_mem x.prop y.prop⟩
  inv x := ⟨x.val⁻¹, D.sub.inv_mem x.prop⟩
  div x y := ⟨x.val / y.val, D.sub.div_mem x.prop y.prop⟩
  nsmul n x := ⟨n • x.val, D.sub.toAddSubgroup.nsmul_mem x.prop n⟩
  zsmul n x := ⟨n • x.val, D.sub.toAddSubgroup.zsmul_mem x.prop n⟩
  npow n x := ⟨x.val ^ n, D.sub.pow_mem x.prop n⟩
  zpow n x := ⟨x.val ^ n, D.sub.zpow_mem x.prop n⟩
  natCast n := ⟨n, natCast_mem D.sub n⟩
  intCast n := ⟨n, intCast_mem D.sub n⟩
  nnratCast q := ⟨q, by
    rw [NNRat.cast_def]; exact D.sub.div_mem (natCast_mem D.sub q.num) (natCast_mem D.sub q.den)⟩
  ratCast q := ⟨q, by
    rw [Rat.cast_def]; exact D.sub.div_mem (intCast_mem D.sub q.num) (natCast_mem D.sub q.den)⟩
  nnqsmul q x := ⟨q • x.val, by
    rw [NNRat.smul_def, NNRat.cast_def]
    exact D.sub.mul_mem (D.sub.div_mem (natCast_mem D.sub q.num) (natCast_mem D.sub q.den)) x.prop⟩
  qsmul q x := ⟨q • x.val, by
    rw [Rat.smul_def, Rat.cast_def]
    exact D.sub.mul_mem (D.sub.div_mem (intCast_mem D.sub q.num) (natCast_mem D.sub q.den)) x.prop⟩
  add_assoc _ _ _ := wField_ext (add_assoc _ _ _)
  zero_add _ := wField_ext (zero_add _)
  add_zero _ := wField_ext (add_zero _)
  nsmul_zero _ := wField_ext (zero_nsmul _)
  nsmul_succ n x := wField_ext (succ_nsmul x.val n)
  add_comm _ _ := wField_ext (add_comm _ _)
  neg_add_cancel _ := wField_ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := wField_ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := wField_ext (zero_zsmul _)
  zsmul_succ' n x := wField_ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := wField_ext (SubNegMonoid.zsmul_neg' n x.val)
  left_distrib _ _ _ := wField_ext (left_distrib _ _ _)
  right_distrib _ _ _ := wField_ext (right_distrib _ _ _)
  zero_mul _ := wField_ext (zero_mul _)
  mul_zero _ := wField_ext (mul_zero _)
  mul_assoc _ _ _ := wField_ext (mul_assoc _ _ _)
  one_mul _ := wField_ext (one_mul _)
  mul_one _ := wField_ext (mul_one _)
  npow_zero _ := wField_ext (pow_zero _)
  npow_succ n x := wField_ext (pow_succ x.val n)
  natCast_zero := wField_ext Nat.cast_zero
  natCast_succ n := wField_ext (Nat.cast_succ n)
  intCast_ofNat n := wField_ext (Int.cast_natCast n)
  intCast_negSucc n := wField_ext (Int.cast_negSucc n)
  mul_comm _ _ := wField_ext (mul_comm _ _)
  exists_pair_ne := ⟨⟨0, D.sub.zero_mem⟩, ⟨1, D.sub.one_mem⟩,
    fun h => zero_ne_one (congrArg WField.val h)⟩
  mul_inv_cancel x hx := wField_ext (mul_inv_cancel₀ (fun h => hx (wField_ext h)))
  inv_zero := wField_ext inv_zero
  div_eq_mul_inv _ _ := wField_ext (div_eq_mul_inv _ _)
  zpow_zero' _ := wField_ext (zpow_zero _)
  zpow_succ' n x := wField_ext (by
    change x.val ^ ((n.succ : ℕ) : ℤ) = x.val ^ (n : ℤ) * x.val
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zpow_neg' n x := wField_ext (by
    change x.val ^ Int.negSucc n = (x.val ^ ((n + 1 : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])
  nnratCast_def q := wField_ext (NNRat.cast_def q)
  ratCast_def q := wField_ext (Rat.cast_def q)
  nnqsmul_def q x := wField_ext (NNRat.smul_def q x.val)
  qsmul_def q x := wField_ext (Rat.smul_def q x.val)

private def wFieldValHom {C : Type*} [NormedField C] (D : WData C) : WField D →+* C where
  toFun := WField.val
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private noncomputable instance wFieldNormedCommRing {C : Type*} [NormedField C] (D : WData C) :
    NormedCommRing (WField D) where
  toCommRing := (wFieldField D).toCommRing
  norm x := wNorm D.A D.W x.val
  dist x y := wNorm D.A D.W (x.val - y.val)
  dist_self x := by rw [sub_self, wNorm_zero]
  dist_comm x y := by rw [← neg_sub, wNorm_neg]
  dist_triangle x y z := by
    have hmem1 : wMem D.A D.W (x.val - y.val) :=
      (wSubfield D.hultra D.A D.W D.hW_nonneg).sub_mem x.prop y.prop
    have hmem2 : wMem D.A D.W (y.val - z.val) :=
      (wSubfield D.hultra D.A D.W D.hW_nonneg).sub_mem y.prop z.prop
    have heq : x.val - z.val = (x.val - y.val) + (y.val - z.val) := by ring
    change wNorm D.A D.W (x.val - z.val) ≤ _
    rw [heq]
    refine le_trans (wNorm_add_le D.hultra D.hW_nonneg hmem1 hmem2) ?_
    exact max_le_add_of_nonneg (wNorm_nonneg D.A D.W _) (wNorm_nonneg D.A D.W _)
  edist_dist x y := (ENNReal.ofReal_eq_coe_nnreal (wNorm_nonneg D.A D.W _)).symm
  eq_of_dist_eq_zero h := wField_ext (sub_eq_zero.mp (wNorm_eq_zero D.A D.W h))
  dist_eq x y := by
    change wNorm D.A D.W (x.val - y.val) = wNorm D.A D.W (-x.val + y.val)
    rw [← wNorm_neg]; congr 1; ring
  norm_mul_le x y := wNorm_mul_le D.hultra D.hW_nonneg x.prop y.prop

private lemma wField_ultrametric {C : Type*} [NormedField C] (D : WData C) (x y : WField D) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  wNorm_add_le D.hultra D.hW_nonneg x.prop y.prop

private lemma wField_norm_one {C : Type*} [NormedField C] (D : WData C) :
    ‖(1 : WField D)‖ = 1 :=
  wNorm_one D.A D.W

private instance wFieldCompleteSpace {C : Type*} [NormedField C] [CompleteSpace C]
    (D : WData C) : CompleteSpace (WField D) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  have huC : CauchySeq (fun k => (u k).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hu ε hε
    refine ⟨K, fun j hj k hk => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_le_wNorm D.A D.W _) (hK j hj k hk)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete huC
  have htail : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
      ‖(u k).val - x‖ ≤ ε ∧ ∀ n : ℕ, D.W n * subDist (D.A n) ((u k).val - x) ≤ ε := by
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hx (ε / 2) (half_pos hε)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) hk
    refine ⟨le_trans (le_of_lt (by simpa [dist_eq_norm] using hK₂ k hk2)) (by linarith),
      fun n => ?_⟩
    obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hx (ε / (2 * D.W n))
      (div_pos hε (mul_pos zero_lt_two (lt_of_lt_of_le zero_lt_one (D.hW_one n))))
    let j := max K₁ K₃
    have hj1 : K₁ ≤ j := le_max_left _ _
    have hj3 : K₃ ≤ j := le_max_right _ _
    have heq : (u k).val - x = ((u k).val - (u j).val) + ((u j).val - x) := by ring
    rw [heq]
    refine le_trans
      (mul_le_mul_of_nonneg_left (subDist_add_le D.hultra (D.A n) _ _) (D.hW_nonneg n)) ?_
    rw [mul_max_of_nonneg _ _ (D.hW_nonneg n)]
    refine max_le ?_ ?_
    · have hkj : wMem D.A D.W ((u k).val - (u j).val) :=
        (wSubfield D.hultra D.A D.W D.hW_nonneg).sub_mem (u k).prop (u j).prop
      have h1 : D.W n * subDist (D.A n) ((u k).val - (u j).val) ≤
          wNorm D.A D.W ((u k).val - (u j).val) :=
        term_le_wNorm D.hW_nonneg hkj n
      have h2 : wNorm D.A D.W ((u k).val - (u j).val) < ε / 2 := hK₁ k hk1 j hj1
      linarith
    · have h1 : subDist (D.A n) ((u j).val - x) ≤ ‖(u j).val - x‖ := subDist_le_norm _ _
      have h2 : ‖(u j).val - x‖ < ε / (2 * D.W n) := by simpa [dist_eq_norm] using hK₃ j hj3
      have hWn : 0 < D.W n := lt_of_lt_of_le zero_lt_one (D.hW_one n)
      have h3 : D.W n * ‖(u j).val - x‖ ≤ D.W n * (ε / (2 * D.W n)) :=
        mul_le_mul_of_nonneg_left (le_of_lt h2) (le_of_lt hWn)
      have h4 : D.W n * (ε / (2 * D.W n)) = ε / 2 := by field_simp
      linarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hWn)]
  have hxmem : wMem D.A D.W x := by
    change Tendsto _ _ _
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := htail (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (u K).prop (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (D.hW_nonneg n) (subDist_nonneg _ _))]
    have heq : x = (u K).val + -((u K).val - x) := by ring
    rw [heq]
    have h1 : D.W n * subDist (D.A n) ((u K).val + -((u K).val - x)) ≤
        max (D.W n * subDist (D.A n) (u K).val) (D.W n * subDist (D.A n) ((u K).val - x)) := by
      rw [← mul_max_of_nonneg _ _ (D.hW_nonneg n)]
      have hs := subDist_add_le D.hultra (D.A n) (u K).val (-((u K).val - x))
      rw [subDist_neg] at hs
      exact mul_le_mul_of_nonneg_left hs (D.hW_nonneg n)
    have h2 : D.W n * subDist (D.A n) (u K).val < ε := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (D.hW_nonneg n) (subDist_nonneg _ _))] at this
      linarith
    have h3 : D.W n * subDist (D.A n) ((u K).val - x) < ε := by
      linarith [(hK K le_rfl).2 n]
    exact lt_of_le_of_lt h1 (max_lt h2 h3)
  refine ⟨⟨x, hxmem⟩, Metric.tendsto_atTop.mpr (fun ε hε => ?_)⟩
  obtain ⟨K, hK⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨K, fun k hk => ?_⟩
  have h1 : wNorm D.A D.W ((u k).val - x) ≤ ε / 2 := wNorm_le (hK k hk).1 (hK k hk).2
  exact lt_of_le_of_lt h1 (half_lt_self hε)

private instance wFieldTopDivRing {C : Type*} [NormedField C] (D : WData C) :
    IsTopologicalDivisionRing (WField D) where
  continuousAt_inv₀ x₀ hx₀ := by
    have hx₀C : x₀.val ≠ 0 := fun h => hx₀ (wField_ext h)
    have hpos : 0 < ‖x₀.val‖ := norm_pos_iff.mpr hx₀C
    let M : ℝ := max ‖x₀.val‖⁻¹ (‖x₀.val‖⁻¹ ^ 2 * ‖x₀‖)
    have hMpos : 0 < M := lt_of_lt_of_le (inv_pos.mpr hpos) (le_max_left _ _)
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min ‖x₀.val‖ (ε / M ^ 2), lt_min hpos (div_pos hε (sq_pos_of_pos hMpos)),
      fun x hx => ?_⟩
    have hx1 : ‖x - x₀‖ < ‖x₀.val‖ := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : ‖x - x₀‖ < ε / M ^ 2 := lt_of_lt_of_le hx (min_le_right _ _)
    have hxC_lt : ‖x₀.val - x.val‖ < ‖x₀.val‖ := by
      rw [norm_sub_rev]
      exact lt_of_le_of_lt (norm_le_wNorm D.A D.W (x.val - x₀.val)) hx1
    have hxnorm : ‖x.val‖ = ‖x₀.val‖ := norm_eq_of_norm_sub_lt D.hultra hxC_lt
    have hx0 : x ≠ 0 := fun h => by
      subst h
      change ‖(0 : C)‖ = ‖x₀.val‖ at hxnorm
      rw [norm_zero] at hxnorm
      exact ne_of_gt hpos hxnorm.symm
    have hxw : ‖x‖ ≤ ‖x₀‖ := by
      have heq : x = (x - x₀) + x₀ := by ring
      rw [heq]
      refine le_trans (wField_ultrametric D _ _) (max_le ?_ le_rfl)
      exact le_trans (le_of_lt hx1) (norm_le_wNorm D.A D.W x₀.val)
    have hx₀inv : ‖x₀⁻¹‖ ≤ M := wNorm_inv_le D.hultra D.hW_nonneg x₀.prop hx₀C
    have hxinv : ‖x⁻¹‖ ≤ M := by
      have h1 := wNorm_inv_le D.hultra D.hW_nonneg x.prop (fun h => hx0 (wField_ext h))
      rw [hxnorm] at h1
      refine le_trans h1 (max_le (le_max_left _ _) (le_trans ?_ (le_max_right _ _)))
      exact mul_le_mul_of_nonneg_left hxw (sq_nonneg _)
    have hid : x⁻¹ - x₀⁻¹ = (x₀ - x) * (x⁻¹ * x₀⁻¹) := by
      field_simp
    rw [dist_eq_norm, hid]
    calc
      ‖(x₀ - x) * (x⁻¹ * x₀⁻¹)‖ ≤ ‖x₀ - x‖ * ‖x⁻¹ * x₀⁻¹‖ := norm_mul_le _ _
      _ ≤ ‖x - x₀‖ * (‖x⁻¹‖ * ‖x₀⁻¹‖) := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖x - x₀‖ * M ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hxinv hx₀inv (norm_nonneg _) (le_of_lt hMpos)) (norm_nonneg _)
      _ < (ε / M ^ 2) * M ^ 2 :=
        mul_lt_mul_of_pos_right hx2 (sq_pos_of_pos hMpos)
      _ = ε := div_mul_cancel₀ ε (ne_of_gt (sq_pos_of_pos hMpos))

private lemma mem_wField_of_mem_A {C : Type*} [NormedField C] (D : WData C)
    (m : ℕ) {a : C} (ha : a ∈ D.A m) :
    wMem D.A D.W a :=
  tendsto_atTop_of_eventually_const (i₀ := m) (fun n hn => by
    rw [subDist_of_mem (D.A n) (D.hA_mono hn ha), mul_zero])

private def wDenseSubfield {C : Type*} [NormedField C] (D : WData C) : Subfield (WField D) where
  carrier := {x : WField D | ∃ m : ℕ, x.val ∈ D.A m}
  zero_mem' := ⟨0, (D.A 0).zero_mem⟩
  one_mem' := ⟨0, (D.A 0).one_mem⟩
  neg_mem' := by rintro x ⟨m, hm⟩; exact ⟨m, (D.A m).neg_mem hm⟩
  add_mem' := by
    rintro x y ⟨mx, hmx⟩ ⟨my, hmy⟩
    exact ⟨max mx my, (D.A _).add_mem
      (D.hA_mono (le_max_left _ _) hmx) (D.hA_mono (le_max_right _ _) hmy)⟩
  mul_mem' := by
    rintro x y ⟨mx, hmx⟩ ⟨my, hmy⟩
    exact ⟨max mx my, (D.A _).mul_mem
      (D.hA_mono (le_max_left _ _) hmx) (D.hA_mono (le_max_right _ _) hmy)⟩
  inv_mem' := by rintro x ⟨m, hm⟩; exact ⟨m, (D.A m).inv_mem hm⟩

private lemma wDenseSubfield_dense {C : Type*} [NormedField C] (D : WData C) :
    Dense (wDenseSubfield D : Set (WField D)) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp x.prop (ε / 2) (half_pos hε)
  have hdm : D.W m * subDist (D.A m) x.val < ε / 2 := by
    have := hm m le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (D.hW_nonneg m) (subDist_nonneg _ _))] at this
  have hWm_pos : 0 < D.W m := lt_of_lt_of_le zero_lt_one (D.hW_one m)
  have hlt : subDist (D.A m) x.val < ε / (2 * D.W m) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨a, ha⟩ := exists_lt_subDist_add (D.A m) x.1
    (sub_pos.mpr hlt)
  rw [add_sub_cancel] at ha
  let y : WField D := ⟨(a : C), mem_wField_of_mem_A D m a.2⟩
  refine ⟨y, ?_, ⟨m, a.2⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (b := ε / 2) ?_ (half_lt_self hε)
  refine wNorm_le ?_ (fun n => ?_)
  · have h1 : ε / (2 * D.W m) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [D.hW_one m]
    exact le_trans (le_of_lt ha) h1
  · by_cases hnm : n < m
    · have hWn : D.W n ≤ D.W m := D.hW_mono (le_of_lt hnm)
      calc
        D.W n * subDist (D.A n) (x.val - (a : C))
            ≤ D.W m * ‖x.val - (a : C)‖ :=
              mul_le_mul hWn (subDist_le_norm _ _) (subDist_nonneg _ _) (le_of_lt hWm_pos)
        _ ≤ D.W m * (ε / (2 * D.W m)) :=
              mul_le_mul_of_nonneg_left (le_of_lt ha) (le_of_lt hWm_pos)
        _ = ε / 2 := by field_simp
    · have hmn : m ≤ n := le_of_not_gt hnm
      have han : -(a : C) ∈ D.A n := (D.A n).neg_mem (D.hA_mono hmn a.2)
      change D.W n * subDist (D.A n) (x.val - (a : C)) ≤ ε / 2
      rw [sub_eq_add_neg, subDist_add_mem D.hultra (D.A n) x.val han]
      have h := hm n hmn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (D.hW_nonneg n) (subDist_nonneg _ _))] at h
      exact le_of_lt h

private lemma wDenseSubfield_isAlgClosed {C : Type*} [NormedField C] (D : WData C)
    (hA : ∀ n, IsAlgClosed (D.A n)) :
    IsAlgClosed (wDenseSubfield D) := by
  refine @IsAlgClosed.of_exists_root (wDenseSubfield D) _ (fun P _ hPirr => ?_)
  have hmem : ∀ j : ℕ, ∃ m : ℕ, (P.coeff j).val.val ∈ D.A m :=
    fun j => (P.coeff j).prop
  choose mf hmf using hmem
  let M : ℕ := (range (P.natDegree + 1)).sup mf
  have hcoeffM : ∀ j, (P.coeff j).val.val ∈ D.A M := by
    intro j
    by_cases hj : j ≤ P.natDegree
    · exact D.hA_mono (Finset.le_sup (f := mf) (mem_range.mpr (Nat.lt_succ_of_le hj)))
        (hmf j)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]
      exact (D.A M).zero_mem
  let ι : D.A M →+* wDenseSubfield D :=
    { toFun := fun a => ⟨⟨a.1, mem_wField_of_mem_A D M a.2⟩, ⟨M, a.2⟩⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let Q : (D.A M)[X] :=
    ∑ j ∈ range (P.natDegree + 1), Polynomial.C (⟨(P.coeff j).val.val, hcoeffM j⟩ : D.A M) * X ^ j
  have hQmap : Q.map ι = P := by
    ext j
    simp only [Q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j < P.natDegree + 1
    · rw [sum_eq_single j (fun i _ hij => if_neg (Ne.symm hij))
        (fun h => False.elim (h (mem_range.mpr hj))), if_pos rfl]
      rfl
    · have hz : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, sum_eq_zero (fun i hi => if_neg (by have := mem_range.mp hi; omega))]
  have hQdeg : Q.degree ≠ 0 := by
    intro h0
    have : P.degree = 0 := by
      rw [← hQmap, Polynomial.degree_map_eq_of_injective (RingHom.injective ι), h0]
    exact ne_of_gt hPirr.degree_pos this
  obtain ⟨r, hr⟩ := @IsAlgClosed.exists_root (D.A M) _ (hA M) Q hQdeg
  refine ⟨ι r, ?_⟩
  have hh := (Q.hom_eval₂ (RingHom.id _) ι r).symm
  rw [RingHom.comp_id] at hh
  rw [← hQmap, Polynomial.eval_map, hh]
  exact (congrArg ι hr).trans (map_zero ι)

private lemma wDenseSubfield_countable {C : Type*} [NormedField C] (D : WData C)
    (hcnt : ∀ n, Countable (D.A n)) :
    Countable (wDenseSubfield D) := by
  have hunion : (Set.univ : Set (wDenseSubfield D)) =
      ⋃ n : ℕ, Set.range (fun a : D.A n =>
        (⟨⟨a.1, mem_wField_of_mem_A D n a.2⟩, ⟨n, a.2⟩⟩ : wDenseSubfield D)) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n, ⟨x.1.1, hn⟩, rfl⟩
  rw [← Set.countable_univ_iff, hunion]
  exact Set.countable_iUnion (fun n =>
    have := hcnt n
    Set.countable_range _)

/-! ### Part 3: Separable closure of weighted subfield-distance fields -/

private noncomputable def polyDelta2 {R : Type*} [CommRing R] (Q : R[X]) (r ρ : R) : R :=
  ∑ j ∈ range (Q.natDegree + 1), Q.coeff j *
    ∑ i ∈ range j, ρ ^ (j - 1 - i) * ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l)

private lemma poly_taylor2 {R : Type*} [CommRing R] (Q : R[X]) (r ρ : R) :
    Q.eval r - Q.eval ρ =
      (r - ρ) * ((Polynomial.derivative Q).eval ρ + (r - ρ) * polyDelta2 Q r ρ) := by
  have hderiv : (Polynomial.derivative Q).eval ρ =
      ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * ((j : R) * ρ ^ (j - 1)) := by
    induction Q using Polynomial.induction_on' with
    | add p q hp hq =>
      let N := max p.natDegree q.natDegree + 1
      have hsum_ext : ∀ (f : R[X]), f.natDegree < N →
          ∑ j ∈ range (f.natDegree + 1), f.coeff j * ((j : R) * ρ ^ (j - 1)) =
          ∑ j ∈ range N, f.coeff j * ((j : R) * ρ ^ (j - 1)) := by
        intro f hf
        refine sum_subset (range_mono (Nat.succ_le_of_lt hf)) (fun j _ hj => ?_)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hj; omega), zero_mul]
      rw [Polynomial.derivative_add, Polynomial.eval_add, hp, hq,
        hsum_ext p (by omega), hsum_ext q (by omega),
        hsum_ext (p + q) (Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)),
        ← sum_add_distrib]
      refine sum_congr rfl (fun j _ => by rw [Polynomial.coeff_add, add_mul])
    | monomial n a =>
      rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
      have hsub : range (Polynomial.monomial n a).natDegree.succ ⊆ range (n + 1) :=
        range_mono (Nat.succ_le_succ (Polynomial.natDegree_monomial_le a))
      have hext : ∑ j ∈ range ((Polynomial.monomial n a).natDegree + 1),
          (Polynomial.monomial n a).coeff j * ((j : R) * ρ ^ (j - 1)) =
          ∑ j ∈ range (n + 1), (Polynomial.monomial n a).coeff j * ((j : R) * ρ ^ (j - 1)) := by
        refine sum_subset hsub (fun j _ hj => ?_)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [mem_range] at hj; omega), zero_mul]
      rw [hext]
      simp only [Polynomial.coeff_monomial, ite_mul, zero_mul, sum_ite_eq, mem_range,
        Nat.lt_succ_self, if_true]
      ring
  have hinner : ∀ j : ℕ, (j : R) * ρ ^ (j - 1) +
      (r - ρ) * (∑ i ∈ range j, ρ ^ (j - 1 - i) * ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l)) =
      ∑ i ∈ range j, r ^ i * ρ ^ (j - 1 - i) := by
    intro j
    rw [mul_sum]
    have h1 : ∀ i ∈ range j,
        (r - ρ) * (ρ ^ (j - 1 - i) * ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l)) =
        r ^ i * ρ ^ (j - 1 - i) - ρ ^ (j - 1) := by
      intro i hi
      have hij : i < j := mem_range.mp hi
      have hmul : (r - ρ) * ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l) = r ^ i - ρ ^ i := by
        rw [mul_comm, geom_sum₂_mul]
      calc
        (r - ρ) * (ρ ^ (j - 1 - i) * ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l))
            = ρ ^ (j - 1 - i) * ((r - ρ) * ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l)) := by ring
        _ = ρ ^ (j - 1 - i) * (r ^ i - ρ ^ i) := by rw [hmul]
        _ = r ^ i * ρ ^ (j - 1 - i) - ρ ^ (j - 1 - i + i) := by rw [pow_add]; ring
        _ = r ^ i * ρ ^ (j - 1 - i) - ρ ^ (j - 1) := by
          have : j - 1 - i + i = j - 1 := by omega
          rw [this]
    rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hderiv, polyDelta2, mul_sum, ← sum_add_distrib, mul_sum]
  have h2 : ∀ j ∈ range (Q.natDegree + 1),
      (r - ρ) * (Q.coeff j * ((j : R) * ρ ^ (j - 1)) +
        (r - ρ) * (Q.coeff j * ∑ i ∈ range j, ρ ^ (j - 1 - i) *
          ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l))) =
      Q.coeff j * (r ^ j - ρ ^ j) := by
    intro j _
    calc
      (r - ρ) * (Q.coeff j * ((j : R) * ρ ^ (j - 1)) +
          (r - ρ) * (Q.coeff j * ∑ i ∈ range j, ρ ^ (j - 1 - i) *
            ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l)))
          = Q.coeff j * ((r - ρ) * ((j : R) * ρ ^ (j - 1) +
            (r - ρ) * ∑ i ∈ range j, ρ ^ (j - 1 - i) *
              ∑ l ∈ range i, r ^ l * ρ ^ (i - 1 - l))) := by ring
      _ = Q.coeff j * ((r - ρ) * ∑ i ∈ range j, r ^ i * ρ ^ (j - 1 - i)) := by rw [hinner j]
      _ = Q.coeff j * (r ^ j - ρ ^ j) := by rw [mul_comm (r - ρ), geom_sum₂_mul]
  rw [sum_congr rfl h2]
  simp only [Polynomial.eval_eq_sum_range, ← sum_sub_distrib, mul_sub]

private lemma wField_isSepClosed {C : Type*} [NormedField C] [IsAlgClosed C]
    (D : WData C) (hA : ∀ n, IsAlgClosed (D.A n)) :
    IsSepClosed (WField D) := by
  have hexists_root : ∀ (P : (WField D)[X]), P.Monic → P.Separable → 0 < P.natDegree →
      ∃ r : WField D, P.eval r = 0 := by
    intro P hPm hPsep hd
    set d := P.natDegree
    let ι : WField D →+* C := wFieldValHom D
    let Pc : C[X] := P.map ι
    have hPcm : Pc.Monic := hPm.map ι
    have hPcsep : Pc.Separable := Polynomial.Separable.map hPsep
    have hPcdeg : Pc.natDegree = d := hPm.natDegree_map ι
    have hPcdne : Pc.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hPcm.ne_zero, hPcdeg]
      exact Nat.cast_ne_zero.mpr (ne_of_gt hd)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root Pc hPcdne
    have hderiv_ne : (Polynomial.derivative Pc).eval r ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hPcsep
      intro h0
      have := congrArg (Polynomial.eval r) huv
      have hr0 : Pc.eval r = 0 := hr
      simp [hr0, h0] at this
    set κ : ℝ := ‖(Polynomial.derivative Pc).eval r‖
    have hκpos : 0 < κ := norm_pos_iff.mpr hderiv_ne
    have hr_mem : wMem D.A D.W r := by
      let ε : ℕ → ℕ → ℝ := fun n j =>
        subDist (D.A n) (P.coeff j).val + 1 / (((n : ℝ) + 1) * D.W n)
      have hε_gt : ∀ n j, subDist (D.A n) (P.coeff j).val < ε n j := fun n j => by
        have hWn : 0 < D.W n := lt_of_lt_of_le zero_lt_one (D.hW_one n)
        exact lt_add_of_pos_right _ (by positivity)
      have happ : ∀ n j, ∃ a : D.A n, ‖(P.coeff j).val - (a : C)‖ < ε n j := fun n j => by
        have hWn : 0 < D.W n := lt_of_lt_of_le zero_lt_one (D.hW_one n)
        exact exists_lt_subDist_add (D.A n) (P.coeff j).val (by positivity)
      choose a ha using happ
      let η : ℕ → ℝ := fun n => (range d).sup' ⟨0, mem_range.mpr hd⟩ (fun j => ε n j)
      have hη_pos : ∀ n, 0 < η n := fun n =>
        lt_of_le_of_lt (subDist_nonneg _ _)
          (lt_of_lt_of_le (hε_gt n 0) (le_sup' (fun j => ε n j) (mem_range.mpr hd)))
      have hWη : Tendsto (fun n => D.W n * η n) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have heach : ∀ j ∈ range d, ∀ᶠ n in atTop, D.W n * ε n j < δ := by
          intro j _
          have ht1 : Tendsto (fun n => D.W n * subDist (D.A n) (P.coeff j).val) atTop (nhds 0) :=
            (P.coeff j).prop
          have ht2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have ht : Tendsto (fun n => D.W n * ε n j) atTop (nhds 0) := by
            have heq : (fun n => D.W n * ε n j) =
                (fun n => D.W n * subDist (D.A n) (P.coeff j).val + 1 / ((n : ℝ) + 1)) := by
              funext n
              have hWn : D.W n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (D.hW_one n))
              simp only [ε, mul_add]
              congr 1
              field_simp
            rw [heq]
            simpa using ht1.add ht2
          exact (Metric.tendsto_atTop.mp ht δ hδ |> fun ⟨N, hN⟩ =>
            eventually_atTop.mpr ⟨N, fun n hn => by
              have h := hN n hn
              rw [Real.dist_eq, sub_zero, abs_of_nonneg
                (mul_nonneg (D.hW_nonneg n) (le_of_lt (lt_of_le_of_lt (subDist_nonneg _ _)
                  (hε_gt n j))))] at h
              exact h⟩)
        have hall : ∀ᶠ n in atTop, ∀ j ∈ range d, D.W n * ε n j < δ := by
          have haux : ∀ S : Finset ℕ, S ⊆ range d → ∀ᶠ n in atTop, ∀ j ∈ S, D.W n * ε n j < δ := by
            intro S hS
            induction S using Finset.induction_on with
            | empty => exact Eventually.of_forall (fun _ _ h => False.elim (notMem_empty _ h))
            | insert k S hk ih =>
              refine ((heach k (hS (mem_insert_self k S))).and
                (ih (Subset.trans (subset_insert k S) hS))).mono (fun n ⟨h1, h2⟩ j hj => ?_)
              rcases mem_insert.mp hj with rfl | hj'
              · exact h1
              · exact h2 j hj'
          exact haux (range d) Subset.rfl
        obtain ⟨N, hN⟩ := eventually_atTop.mp hall
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (D.hW_nonneg n) (le_of_lt (hη_pos n)))]
        obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_sup' ⟨0, mem_range.mpr hd⟩ (fun j => ε n j)
        change D.W n * (range d).sup' _ _ < δ
        rw [hjeq]
        exact hN n hn j hj
      have hη0 : Tendsto η atTop (nhds 0) :=
        squeeze_zero (fun n => le_of_lt (hη_pos n))
          (fun n => le_mul_of_one_le_left (le_of_lt (hη_pos n)) (D.hW_one n)) hWη
      let Q : ℕ → C[X] := fun n => X ^ d + ∑ j ∈ range d, Polynomial.C ((a n j : D.A n) : C) * X ^ j
      let M : ℝ := (1 + ‖r‖) ^ d
      have hMpos : 0 < M := pow_pos (by positivity) d
      have hQeval : ∀ n, ‖(Q n).eval r‖ ≤ M * η n := by
        intro n
        have hdiff : (Q n).eval r =
            ∑ j ∈ range d, (((a n j : D.A n) : C) - (P.coeff j).val) * r ^ j := by
          rw [← sub_zero ((Q n).eval r), ← hr]
          have hPcev : Pc.eval r = r ^ d + ∑ j ∈ range d, (P.coeff j).val * r ^ j := by
            rw [Polynomial.eval_eq_sum_range, hPcdeg, sum_range_succ,
              show Pc.coeff d = 1 from hPcdeg ▸ hPcm.coeff_natDegree, one_mul, add_comm]
            congr 1
            exact sum_congr rfl (fun j _ => by simp [Pc, ι, wFieldValHom])
          rw [hPcev]
          simp only [Q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sub_mul]
        rw [hdiff]
        have hsum_ultra : ∀ (S : Finset ℕ) (g : ℕ → C) (B : ℝ), 0 ≤ B →
            (∀ j ∈ S, ‖g j‖ ≤ B) → ‖∑ j ∈ S, g j‖ ≤ B := by
          intro S g B hB hg
          induction S using Finset.induction_on with
          | empty => simpa using hB
          | insert k S hk ih =>
            rw [sum_insert hk]
            exact le_trans (D.hultra _ _) (max_le (hg k (mem_insert_self k S))
              (ih (fun j hj => hg j (mem_insert_of_mem hj))))
        refine hsum_ultra (range d) _ (M * η n)
          (mul_nonneg (le_of_lt hMpos) (le_of_lt (hη_pos n))) (fun j hj => ?_)
        rw [norm_mul, norm_pow, norm_sub_rev, mul_comm M]
        refine mul_le_mul ?_ ?_ (pow_nonneg (norm_nonneg r) j) (le_of_lt (hη_pos n))
        · exact le_trans (le_of_lt (ha n j)) (le_sup' (fun k => ε n k) hj)
        · calc
            ‖r‖ ^ j ≤ (1 + ‖r‖) ^ j :=
              pow_le_pow_left₀ (norm_nonneg r) (by linarith) j
            _ ≤ (1 + ‖r‖) ^ d :=
              pow_le_pow_right₀ (by linarith [norm_nonneg r]) (le_of_lt (mem_range.mp hj))
      have hroot : ∀ n, ∃ ρ : D.A n, (Q n).eval (ρ : C) = 0 ∧
          ‖r - (ρ : C)‖ ^ d ≤ M * η n := by
        intro n
        let Qn : (D.A n)[X] := X ^ d + ∑ j ∈ range d, Polynomial.C (a n j) * X ^ j
        have hQnm : Qn.Monic := by
          refine Polynomial.monic_X_pow_add ?_
          refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr (fun j hj => ?_)
          exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j _)
            (WithBot.coe_lt_coe.mpr (mem_range.mp hj))
        have hQnd : Qn.natDegree = d := by
          refine Polynomial.natDegree_eq_of_degree_eq_some ?_
          rw [Polynomial.degree_add_eq_left_of_degree_lt]
          · exact Polynomial.degree_X_pow d
          · rw [Polynomial.degree_X_pow]
            refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
            refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr (fun j hj => ?_)
            exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j _)
              (WithBot.coe_lt_coe.mpr (mem_range.mp hj))
        obtain ⟨rf, hrf⟩ := @poly_splits_factorization (D.A n) _ (hA n) Qn hQnm
        have hmap : Qn.map (D.A n).subtype = Q n := by
          simp [Qn, Q, Polynomial.map_sum]
        have hprod : ∏ i : Fin Qn.natDegree, ‖r - ((rf i : D.A n) : C)‖ = ‖(Q n).eval r‖ := by
          have hev : (Qn.map (D.A n).subtype).eval r =
              ∏ i : Fin Qn.natDegree, (r - ((rf i : D.A n) : C)) := by
            conv_lhs => rw [hrf]
            rw [Polynomial.map_prod, Polynomial.eval_prod]
            exact Fintype.prod_congr _ _ (fun _ => by simp)
          rw [← hmap, hev, norm_prod]
        have hmin : ∃ i : Fin Qn.natDegree, ‖r - ((rf i : D.A n) : C)‖ ^ d ≤ M * η n := by
          have hne : (univ : Finset (Fin Qn.natDegree)).Nonempty :=
            ⟨⟨0, hQnd ▸ hd⟩, mem_univ _⟩
          obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ (fun i => ‖r - ((rf i : D.A n) : C)‖) hne
          refine ⟨i₀, ?_⟩
          have h1 : ‖r - ((rf i₀ : D.A n) : C)‖ ^ Qn.natDegree ≤
              ∏ i : Fin Qn.natDegree, ‖r - ((rf i : D.A n) : C)‖ := by
            have h0 : 0 ≤ ‖r - ((rf i₀ : D.A n) : C)‖ := norm_nonneg _
            have haux : ∀ (S : Finset (Fin Qn.natDegree)),
                ‖r - ((rf i₀ : D.A n) : C)‖ ^ S.card ≤
                  ∏ i ∈ S, ‖r - ((rf i : D.A n) : C)‖ := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | insert k S hk ih =>
                rw [card_insert_of_notMem hk, pow_succ', prod_insert hk]
                exact mul_le_mul (hi₀ k (mem_univ k)) ih (pow_nonneg h0 _)
                  (norm_nonneg _)
            simpa using haux univ
          rw [← hQnd]
          exact le_trans h1 (hprod ▸ hQeval n)
        obtain ⟨i₀, hi₀⟩ := hmin
        refine ⟨rf i₀, ?_, hi₀⟩
        rw [← hmap, hrf, Polynomial.map_prod, Polynomial.eval_prod]
        exact prod_eq_zero (mem_univ i₀) (by simp)
      choose ρ hρ0 hρd using hroot
      have hρ_tend : Tendsto (fun n => ((ρ n : D.A n) : C)) atTop (nhds r) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        have hδd : 0 < δ ^ d := pow_pos hδ d
        have ht : Tendsto (fun n => M * η n) atTop (nhds 0) := by simpa using hη0.const_mul M
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (δ ^ d) hδd
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_comm, dist_eq_norm]
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (le_of_lt hMpos) (le_of_lt (hη_pos n)))] at h1
        have h2 : ‖r - ((ρ n : D.A n) : C)‖ ^ d < δ ^ d := lt_of_le_of_lt (hρd n) h1
        by_contra hge
        exact not_lt_of_ge (pow_le_pow_left₀ (le_of_lt hδ) (le_of_not_gt hge) d) h2
      have hQdeg : ∀ n, (Q n).natDegree = d := by
        intro n
        refine Polynomial.natDegree_eq_of_degree_eq_some ?_
        rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · exact Polynomial.degree_X_pow d
        · rw [Polynomial.degree_X_pow]
          refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr (fun j hj => ?_)
          exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j _)
            (WithBot.coe_lt_coe.mpr (mem_range.mp hj))
      have hQcoeff : ∀ n j, j < d → (Q n).coeff j = ((a n j : D.A n) : C) := by
        intro n j hj
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (ne_of_lt hj),
          zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [sum_ite_eq, if_pos (mem_range.mpr hj)]
      have hQcoeff_d : ∀ n, (Q n).coeff d = 1 := by
        intro n
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_true,
          Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [sum_eq_zero (fun j hj => if_neg (ne_of_gt (mem_range.mp hj))), add_zero]
      let Bc : ℝ := (range (d + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos d)⟩
        (fun j => ‖Pc.coeff j‖ + 1)
      have hBc_pos : 0 < Bc :=
        lt_of_lt_of_le (by positivity : 0 < ‖Pc.coeff 0‖ + 1)
          (le_sup' (fun j => ‖Pc.coeff j‖ + 1) (mem_range.mpr (Nat.succ_pos d)))
      let R₀ : ℝ := 1 + ‖r‖
      let B₂ : ℝ := ((d : ℝ) + 1) * Bc * ((d : ℝ) * ((d : ℝ) * R₀ ^ d))
      have hB₂_nonneg : 0 ≤ B₂ := by positivity
      have hΔ_bound : ∀ n, η n ≤ 1 → ‖r - ((ρ n : D.A n) : C)‖ ≤ 1 →
          ‖polyDelta2 (Q n) r ((ρ n : D.A n) : C)‖ ≤ B₂ := by
        intro n hη1 hρ1
        have hρR : ‖((ρ n : D.A n) : C)‖ ≤ R₀ := by
          have heq : ((ρ n : D.A n) : C) = r - (r - ((ρ n : D.A n) : C)) := by ring
          rw [heq]
          linarith [norm_sub_le r (r - ((ρ n : D.A n) : C))]
        have hrR : ‖r‖ ≤ R₀ := by linarith
        have hR1 : 1 ≤ R₀ := by linarith [norm_nonneg r]
        rw [polyDelta2, hQdeg n]
        have hqc : ∀ j ∈ range (d + 1), ‖(Q n).coeff j‖ ≤ Bc := by
          intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hj) with hjd | rfl
          · rw [hQcoeff n j hjd]
            have h1 : ‖((a n j : D.A n) : C)‖ ≤ ‖(P.coeff j).val‖ + 1 := by
              have heq : ((a n j : D.A n) : C) =
                  (P.coeff j).val - ((P.coeff j).val - ((a n j : D.A n) : C)) := by ring
              rw [heq]
              have h2 : ‖(P.coeff j).val - ((a n j : D.A n) : C)‖ ≤ 1 :=
                le_trans (le_trans (le_of_lt (ha n j))
                  (le_sup' (fun k => ε n k) (mem_range.mpr hjd))) hη1
              linarith [norm_sub_le (P.coeff j).val ((P.coeff j).val - ((a n j : D.A n) : C))]
            have hpc : ‖Pc.coeff j‖ = ‖(P.coeff j).val‖ := by simp [Pc, ι, wFieldValHom]
            exact le_trans (hpc ▸ h1) (le_sup' (fun k => ‖Pc.coeff k‖ + 1) hj)
          · rw [hQcoeff_d n, norm_one]
            refine le_trans (by linarith [norm_nonneg (Pc.coeff d)])
              (le_sup' (fun k => ‖Pc.coeff k‖ + 1) hj)
        calc
          ‖∑ j ∈ range (d + 1), (Q n).coeff j *
              ∑ i ∈ range j, ((ρ n : D.A n) : C) ^ (j - 1 - i) *
                ∑ l ∈ range i, r ^ l * ((ρ n : D.A n) : C) ^ (i - 1 - l)‖
              ≤ ∑ j ∈ range (d + 1), Bc * ((d : ℝ) * ((d : ℝ) * R₀ ^ d)) := by
            refine le_trans (norm_sum_le _ _) (sum_le_sum (fun j hj => ?_))
            rw [norm_mul]
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
            refine mul_le_mul (hqc j hj) ?_ (norm_nonneg _) (le_of_lt hBc_pos)
            calc
              ‖∑ i ∈ range j, ((ρ n : D.A n) : C) ^ (j - 1 - i) *
                  ∑ l ∈ range i, r ^ l * ((ρ n : D.A n) : C) ^ (i - 1 - l)‖
                  ≤ ∑ _i ∈ range j, (d : ℝ) * R₀ ^ d := by
                refine le_trans (norm_sum_le _ _) (sum_le_sum (fun i hi => ?_))
                have hij : i < j := mem_range.mp hi
                rw [norm_mul, norm_pow]
                calc
                  ‖((ρ n : D.A n) : C)‖ ^ (j - 1 - i) *
                      ‖∑ l ∈ range i, r ^ l * ((ρ n : D.A n) : C) ^ (i - 1 - l)‖
                      ≤ R₀ ^ (j - 1 - i) * (∑ _l ∈ range i, R₀ ^ (i - 1)) := by
                    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hρR _) ?_
                      (norm_nonneg _) (by positivity)
                    refine le_trans (norm_sum_le _ _) (sum_le_sum (fun l hl => ?_))
                    have hli : l < i := mem_range.mp hl
                    rw [norm_mul, norm_pow, norm_pow]
                    calc
                      ‖r‖ ^ l * ‖((ρ n : D.A n) : C)‖ ^ (i - 1 - l)
                          ≤ R₀ ^ l * R₀ ^ (i - 1 - l) :=
                        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hrR _)
                          (pow_le_pow_left₀ (norm_nonneg _) hρR _)
                          (by positivity) (by positivity)
                      _ = R₀ ^ (i - 1) := by
                        rw [← pow_add]; congr 1; omega
                  _ = (i : ℝ) * R₀ ^ (j - 1 - i + (i - 1)) := by
                    rw [sum_const, card_range, nsmul_eq_mul, pow_add]; ring
                  _ ≤ (d : ℝ) * R₀ ^ d := by
                    refine mul_le_mul (Nat.cast_le.mpr (by omega))
                      (pow_le_pow_right₀ hR1 (by omega)) (by positivity) (by positivity)
              _ = (j : ℝ) * ((d : ℝ) * R₀ ^ d) := by rw [sum_const, card_range, nsmul_eq_mul]
              _ ≤ (d : ℝ) * ((d : ℝ) * R₀ ^ d) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjd) (by positivity)
          _ = B₂ := by
            rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
      have hderiv_tend : Tendsto (fun n => (Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C))
          atTop (nhds ((Polynomial.derivative Pc).eval r)) := by
        have hPc_cont : Continuous (fun z : C => (Polynomial.derivative Pc).eval z) := by
          simp_rw [Polynomial.eval_eq_sum_range]
          exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_pow j))
        have h1 : Tendsto (fun n => (Polynomial.derivative Pc).eval ((ρ n : D.A n) : C))
            atTop (nhds ((Polynomial.derivative Pc).eval r)) :=
          (hPc_cont.tendsto r).comp hρ_tend
        have h2 : Tendsto (fun n =>
            (Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C) -
            (Polynomial.derivative Pc).eval ((ρ n : D.A n) : C)) atTop (nhds 0) := by
          have hsub : ∀ n, (Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C) -
              (Polynomial.derivative Pc).eval ((ρ n : D.A n) : C) =
              ∑ j ∈ range d, (((a n j : D.A n) : C) - (P.coeff j).val) *
                ((j : C) * ((ρ n : D.A n) : C) ^ (j - 1)) := by
            intro n
            have hPc_eq : Pc = X ^ d + ∑ j ∈ range d, Polynomial.C (P.coeff j).val * X ^ j := by
              ext k
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow,
                Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, mul_ite, mul_one, mul_zero]
              by_cases hkd : k < d
              · rw [if_neg (ne_of_lt hkd), zero_add, sum_eq_single k
                    (fun j _ hjk => if_neg hjk.symm)
                    (fun hk => False.elim (hk (mem_range.mpr hkd))), if_pos rfl]
                simp [Pc, ι, wFieldValHom]
              · rw [sum_eq_zero (fun j hj => if_neg (by have := mem_range.mp hj; omega)), add_zero]
                by_cases heq : k = d
                · subst heq
                  have hcd : Pc.coeff d = 1 := by
                    have := hPcm.coeff_natDegree; rwa [hPcdeg] at this
                  rw [if_pos rfl, hcd]
                · rw [if_neg heq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            rw [← Polynomial.eval_sub, ← Polynomial.derivative_sub]
            have hQP : Q n - Pc =
                ∑ j ∈ range d, Polynomial.C (((a n j : D.A n) : C) - (P.coeff j).val) * X ^ j := by
              conv_lhs => rw [hPc_eq]
              simp only [Q, add_sub_add_left_eq_sub, ← sum_sub_distrib, ← sub_mul, ← map_sub]
            rw [hQP, map_sum, Polynomial.eval_finsetSum]
            refine sum_congr rfl (fun j _ => ?_)
            cases j with
            | zero => simp
            | succ k =>
              rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
                Nat.add_sub_cancel, mul_assoc]
          have hbd : ∀ᶠ n in atTop, ‖((ρ n : D.A n) : C)‖ ≤ R₀ := by
            refine (Metric.tendsto_atTop.mp hρ_tend 1 zero_lt_one |> fun ⟨N, hN⟩ =>
              eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
            have h := hN n hn
            rw [dist_eq_norm] at h
            have heq : ((ρ n : D.A n) : C) = r + (((ρ n : D.A n) : C) - r) := by ring
            rw [heq]
            linarith [norm_add_le r (((ρ n : D.A n) : C) - r)]
          refine squeeze_zero_norm' (hbd.mono (fun n hn => ?_))
            (by simpa using hη0.const_mul (((d : ℝ) * (d : ℝ)) * R₀ ^ d))
          rw [hsub n]
          calc
            ‖∑ j ∈ range d, (((a n j : D.A n) : C) - (P.coeff j).val) *
                ((j : C) * ((ρ n : D.A n) : C) ^ (j - 1))‖
                ≤ ∑ _j ∈ range d, η n * ((d : ℝ) * R₀ ^ d) := by
              refine le_trans (norm_sum_le _ _) (sum_le_sum (fun j hj => ?_))
              have hjd : j < d := mem_range.mp hj
              rw [norm_mul, norm_mul, norm_pow, norm_sub_rev]
              refine mul_le_mul
                (le_trans (le_of_lt (ha n j)) (le_sup' (fun k => ε n k) hj)) ?_
                (by positivity) (le_of_lt (hη_pos n))
              refine mul_le_mul
                (le_trans (by simpa using @Nat.norm_cast_le C _ j) (Nat.cast_le.mpr (le_of_lt hjd)))
                (le_trans (pow_le_pow_left₀ (norm_nonneg _) hn _)
                  (pow_le_pow_right₀ (by linarith [norm_nonneg r]) (by omega)))
                (by positivity) (by positivity)
            _ = (((d : ℝ) * (d : ℝ)) * R₀ ^ d) * η n := by
              rw [sum_const, card_range, nsmul_eq_mul]; ring
        simpa using h2.add h1
      have hev_all : ∀ᶠ n in atTop, D.W n * subDist (D.A n) r ≤ (4 * M / κ) * (D.W n * η n) := by
        have he1 : ∀ᶠ n in atTop, η n ≤ 1 :=
          (Metric.tendsto_atTop.mp hη0 1 zero_lt_one |> fun ⟨N, hN⟩ =>
            eventually_atTop.mpr ⟨N, fun n hn => by
              have h := hN n hn
              rw [Real.dist_eq, sub_zero, abs_of_pos (hη_pos n)] at h
              exact le_of_lt h⟩)
        have he2 : ∀ᶠ n in atTop,
            ‖r - ((ρ n : D.A n) : C)‖ ≤ min 1 (κ / (4 * (B₂ + 1))) := by
          have hpos : 0 < min 1 (κ / (4 * (B₂ + 1))) := lt_min zero_lt_one (by positivity)
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hρ_tend _ hpos
          exact eventually_atTop.mpr ⟨N, fun n hn => by
            have h := hN n hn
            rw [dist_comm, dist_eq_norm] at h
            exact le_of_lt h⟩
        have he3 : ∀ᶠ n in atTop,
            κ / 2 ≤ ‖(Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C)‖ := by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hderiv_tend (κ / 2) (half_pos hκpos)
          exact eventually_atTop.mpr ⟨N, fun n hn => by
            have h := hN n hn
            rw [dist_comm, dist_eq_norm] at h
            have hsub := norm_add_le
              ((Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C))
              (((Polynomial.derivative Pc).eval r) -
                (Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C))
            rw [add_sub_cancel] at hsub
            linarith⟩
        refine (he1.and (he2.and he3)).mono (fun n ⟨h1, h2, h3⟩ => ?_)
        have h2a : ‖r - ((ρ n : D.A n) : C)‖ ≤ 1 := le_trans h2 (min_le_left _ _)
        have h2b : ‖r - ((ρ n : D.A n) : C)‖ * B₂ ≤ κ / 4 := by
          have := mul_le_mul_of_nonneg_right (le_trans h2 (min_le_right _ _)) (by positivity :
            0 ≤ B₂ + 1)
          have hsimp : κ / (4 * (B₂ + 1)) * (B₂ + 1) = κ / 4 := by field_simp
          rw [hsimp] at this
          have hle : ‖r - ((ρ n : D.A n) : C)‖ * B₂ ≤ ‖r - ((ρ n : D.A n) : C)‖ * (B₂ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          exact le_trans hle this
        have htay := congrArg norm (poly_taylor2 (Q n) r ((ρ n : D.A n) : C))
        rw [hρ0 n, sub_zero, norm_mul] at htay
        have hfac : κ / 4 ≤ ‖(Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C) +
            (r - ((ρ n : D.A n) : C)) * polyDelta2 (Q n) r ((ρ n : D.A n) : C)‖ := by
          set u := (Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C)
          set w := (r - ((ρ n : D.A n) : C)) * polyDelta2 (Q n) r ((ρ n : D.A n) : C)
          have hw : ‖w‖ ≤ κ / 4 := by
            rw [norm_mul]
            exact le_trans (mul_le_mul_of_nonneg_left (hΔ_bound n h1 h2a) (norm_nonneg _)) h2b
          have huw : ‖u‖ ≤ ‖u + w‖ + ‖w‖ := by
            simpa using norm_sub_le (u + w) w
          linarith
        have hdist : ‖r - ((ρ n : D.A n) : C)‖ ≤ (4 * M / κ) * η n := by
          have hmul : (κ / 4) * ‖r - ((ρ n : D.A n) : C)‖ ≤ M * η n := by
            calc
              (κ / 4) * ‖r - ((ρ n : D.A n) : C)‖
                  ≤ ‖r - ((ρ n : D.A n) : C)‖ *
                    ‖(Polynomial.derivative (Q n)).eval ((ρ n : D.A n) : C) +
                      (r - ((ρ n : D.A n) : C)) * polyDelta2 (Q n) r ((ρ n : D.A n) : C)‖ := by
                rw [mul_comm (κ / 4)]
                exact mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
              _ = ‖(Q n).eval r‖ := htay.symm
              _ ≤ M * η n := hQeval n
          rw [← le_div_iff₀' (by positivity : 0 < κ / 4)] at hmul
          refine le_trans hmul (le_of_eq ?_)
          field_simp
        calc
          D.W n * subDist (D.A n) r ≤ D.W n * ‖r - ((ρ n : D.A n) : C)‖ :=
            mul_le_mul_of_nonneg_left (subDist_le_norm_sub (D.A n) r (ρ n)) (D.hW_nonneg n)
          _ ≤ D.W n * ((4 * M / κ) * η n) :=
            mul_le_mul_of_nonneg_left hdist (D.hW_nonneg n)
          _ = (4 * M / κ) * (D.W n * η n) := by ring
      exact squeeze_zero' (Eventually.of_forall (fun n =>
          mul_nonneg (D.hW_nonneg n) (subDist_nonneg _ _))) hev_all
        (by simpa using hWη.const_mul (4 * M / κ))
    refine ⟨⟨r, hr_mem⟩, wField_ext ?_⟩
    have h1 : (P.eval ⟨r, hr_mem⟩).val = Pc.eval r := by
      change ι (P.eval ⟨r, hr_mem⟩) = (P.map ι).eval (ι ⟨r, hr_mem⟩)
      have hh := P.hom_eval₂ (RingHom.id _) ι ⟨r, hr_mem⟩
      rw [RingHom.comp_id] at hh
      rw [Polynomial.eval_map, ← hh]
      rfl
    exact h1.trans hr
  refine ⟨fun P hPsep => ?_⟩
  have haux : ∀ n (Q : (WField D)[X]), Q.natDegree = n → Q.Separable → Q.Splits := by
    intro n
    induction n with
    | zero =>
      intro Q hQ _
      exact Polynomial.Splits.of_natDegree_le_one (by omega)
    | succ k ih =>
      intro Q hQd hQsep
      have hQ0 : Q ≠ 0 := fun h => by simp [h] at hQd
      let c := Q.leadingCoeff
      have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
      let Q₁ : (WField D)[X] := Polynomial.C c⁻¹ * Q
      have hQ₁m : Q₁.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hc0]
      have hQ₁d : Q₁.natDegree = k + 1 := by
        dsimp only [Q₁]; rw [Polynomial.natDegree_C_mul (inv_ne_zero hc0), hQd]
      have hQ₁sep : Q₁.Separable := by
        obtain ⟨u, v, huv⟩ := hQsep
        refine ⟨u * Polynomial.C c, v * Polynomial.C c, ?_⟩
        have hd1 : Polynomial.derivative Q₁ = Polynomial.C c⁻¹ * Polynomial.derivative Q := by
          simp [Q₁]
        rw [hd1]
        calc
          u * Polynomial.C c * Q₁ +
            v * Polynomial.C c * (Polynomial.C c⁻¹ * Polynomial.derivative Q)
              = (Polynomial.C c⁻¹ * Polynomial.C c) * (u * Q + v * Polynomial.derivative Q) := by
            simp only [Q₁]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one, huv, mul_one]
      obtain ⟨r, hr⟩ := hexists_root Q₁ hQ₁m hQ₁sep (by omega)
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hXm : (X - Polynomial.C r : (WField D)[X]).Monic := Polynomial.monic_X_sub_C r
      have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ₁m.ne_zero)
      have hRd : R.natDegree = k := by
        have := congrArg Polynomial.natDegree hR
        rw [hQ₁d, Polynomial.natDegree_mul hXm.ne_zero hR0, Polynomial.natDegree_X_sub_C] at this
        omega
      have hRsep : R.Separable := Polynomial.Separable.of_mul_right (hR ▸ hQ₁sep)
      have hRspl : R.Splits := ih R hRd hRsep
      have hQ₁spl : Q₁.Splits := by
        rw [hR]
        exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C r) hRspl
      have hQeq : Q = Polynomial.C c * Q₁ := by
        dsimp only [Q₁]
        rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
      rw [hQeq]
      exact Polynomial.Splits.mul (Polynomial.Splits.C c) hQ₁spl
  exact haux P.natDegree P rfl hPsep

/-! ### Part 4: Transcendental base field `𝔽_p(v₀, v₁, …)` and discrete Laurent field `E_p` -/

private abbrev PolyBase (p : ℕ) : Type := MvPolynomial ℕ (ZMod p)

private abbrev BaseField (p : ℕ) [Fact p.Prime] : Type := FractionRing (PolyBase p)

private lemma polyBase_charP (p : ℕ) [Fact p.Prime] : CharP (PolyBase p) p := by
  refine charP_of_injective_algebraMap (R := ZMod p) ?_ p
  exact MvPolynomial.C_injective ℕ (ZMod p)

private instance baseFieldCharP (p : ℕ) [Fact p.Prime] : CharP (BaseField p) p := by
  have := polyBase_charP p
  exact charP_of_injective_algebraMap
    (IsFractionRing.injective (PolyBase p) (BaseField p)) p

private noncomputable def varBase (p : ℕ) [Fact p.Prime] (k : ℕ) : BaseField p :=
  algebraMap (PolyBase p) (BaseField p) (MvPolynomial.X k)

private noncomputable def baseSubfield (p : ℕ) [Fact p.Prime] (N : ℕ) : Subfield (BaseField p) :=
  Subfield.closure (Set.range (fun k : Fin N => varBase p k.1))

private lemma baseSubfield_mono (p : ℕ) [Fact p.Prime] : Monotone (baseSubfield p) := by
  intro m n hmn
  refine Subfield.closure_mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨k.1, lt_of_lt_of_le k.2 hmn⟩, rfl⟩

private lemma varBase_mem (p : ℕ) [Fact p.Prime] {k N : ℕ} (hk : k < N) :
    varBase p k ∈ baseSubfield p N :=
  Subfield.subset_closure ⟨⟨k, hk⟩, rfl⟩

private lemma polySubalg_transcendental (p : ℕ) [Fact p.Prime] (N : ℕ)
    (Q : (baseSubfield p N)[X]) (hQ : Q ≠ 0) :
    (Q.map (baseSubfield p N).subtype).eval (varBase p N) ≠ 0 := by
  let Rsub : Subalgebra (ZMod p) (PolyBase p) :=
    Algebra.adjoin (ZMod p) {f : PolyBase p | ∃ k < N, f = MvPolynomial.X k}
  let Ksub : Subfield (BaseField p) :=
    { carrier := {x : BaseField p | ∃ (a b : PolyBase p), a ∈ Rsub ∧ b ∈ Rsub ∧ b ≠ 0 ∧
        x * algebraMap (PolyBase p) (BaseField p) b = algebraMap (PolyBase p) (BaseField p) a}
      zero_mem' := ⟨0, 1, Rsub.zero_mem, Rsub.one_mem, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, Rsub.one_mem, Rsub.one_mem, one_ne_zero, by simp⟩
      neg_mem' := by
        rintro x ⟨a, b, ha, hb, hb0, h⟩
        exact ⟨-a, b, Rsub.neg_mem ha, hb, hb0, by rw [neg_mul, h, map_neg]⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
          Rsub.add_mem (Rsub.mul_mem ha₁ hb₂) (Rsub.mul_mem ha₂ hb₁),
          Rsub.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
        simp only [map_mul, map_add]
        calc
          (x + y) * (algebraMap (PolyBase p) (BaseField p) b₁ *
              algebraMap (PolyBase p) (BaseField p) b₂)
              = x * algebraMap (PolyBase p) (BaseField p) b₁ *
                  algebraMap (PolyBase p) (BaseField p) b₂ +
                y * algebraMap (PolyBase p) (BaseField p) b₂ *
                  algebraMap (PolyBase p) (BaseField p) b₁ := by ring
          _ = _ := by rw [h₁, h₂]
      mul_mem' := by
        rintro x y ⟨a₁, b₁, ha₁, hb₁, hb₁0, h₁⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, Rsub.mul_mem ha₁ ha₂, Rsub.mul_mem hb₁ hb₂,
          mul_ne_zero hb₁0 hb₂0, ?_⟩
        simp only [map_mul]
        calc
          x * y * (algebraMap (PolyBase p) (BaseField p) b₁ *
              algebraMap (PolyBase p) (BaseField p) b₂)
              = (x * algebraMap (PolyBase p) (BaseField p) b₁) *
                (y * algebraMap (PolyBase p) (BaseField p) b₂) := by ring
          _ = _ := by rw [h₁, h₂]
      inv_mem' := by
        rintro x ⟨a, b, ha, hb, hb0, h⟩
        have hinj := IsFractionRing.injective (PolyBase p) (BaseField p)
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero]
          exact ⟨0, 1, Rsub.zero_mem, Rsub.one_mem, one_ne_zero, by simp⟩
        · have ha0 : a ≠ 0 := fun ha' => by
            rw [ha', map_zero] at h
            rcases mul_eq_zero.mp h with h1 | h2
            · exact hx0 h1
            · exact hb0 (hinj (h2.trans (map_zero _).symm))
          have hma0 : algebraMap (PolyBase p) (BaseField p) a ≠ 0 :=
            fun h' => ha0 (hinj (h'.trans (map_zero _).symm))
          refine ⟨b, a, hb, ha, ha0, ?_⟩
          rw [inv_mul_eq_iff_eq_mul₀ hx0, ← h] }
  have hle : baseSubfield p N ≤ Ksub := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨MvPolynomial.X k.1, 1, Algebra.subset_adjoin ⟨k.1, k.2, rfl⟩,
      Rsub.one_mem, one_ne_zero, by simp [varBase]⟩
  have hrep : ∀ j : ℕ, ∃ (a b : PolyBase p), a ∈ Rsub ∧ b ∈ Rsub ∧ b ≠ 0 ∧
      ((Q.coeff j : baseSubfield p N) : BaseField p) *
        algebraMap (PolyBase p) (BaseField p) b =
        algebraMap (PolyBase p) (BaseField p) a := fun j => hle (Q.coeff j).2
  choose af bf haf hbf hbf0 hrel using hrep
  have hinj := IsFractionRing.injective (PolyBase p) (BaseField p)
  let S := range (Q.natDegree + 1)
  let D : PolyBase p := ∏ j ∈ S, bf j
  have hD_mem : D ∈ Rsub := Rsub.prod_mem (fun j _ => hbf j)
  have hD_ne : D ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => hbf0 j)
  let cf : ℕ → PolyBase p := fun j => af j * ∏ k ∈ S.erase j, bf k
  have hcf_mem : ∀ j ∈ S, cf j ∈ Rsub := fun j _ =>
    Rsub.mul_mem (haf j) (Rsub.prod_mem (fun k _ => hbf k))
  have hcf_eq : ∀ j ∈ S,
      ((Q.coeff j : baseSubfield p N) : BaseField p) *
        algebraMap (PolyBase p) (BaseField p) D =
      algebraMap (PolyBase p) (BaseField p) (cf j) := by
    intro j hj
    have hDsplit : D = bf j * ∏ k ∈ S.erase j, bf k := (mul_prod_erase S bf hj).symm
    rw [hDsplit, map_mul, ← mul_assoc, hrel j, ← map_mul]
  intro hev0
  have hsum0 : ∑ j ∈ S, cf j * (MvPolynomial.X N) ^ j = 0 := by
    apply hinj
    rw [map_zero, map_sum]
    have h1 : ∀ j ∈ S, algebraMap (PolyBase p) (BaseField p) (cf j * (MvPolynomial.X N) ^ j) =
        ((Q.coeff j : baseSubfield p N) : BaseField p) * (varBase p N) ^ j *
          algebraMap (PolyBase p) (BaseField p) D := by
      intro j hj
      rw [map_mul, map_pow, ← hcf_eq j hj]
      simp only [varBase]; ring
    rw [sum_congr rfl h1, ← sum_mul]
    have h2 : ∑ j ∈ S, ((Q.coeff j : baseSubfield p N) : BaseField p) * (varBase p N) ^ j =
        (Q.map (baseSubfield p N).subtype).eval (varBase p N) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      rfl
    rw [h2, hev0, zero_mul]
  let φ : PolyBase p →ₐ[ZMod p] (PolyBase p)[X] :=
    MvPolynomial.aeval (fun k : ℕ =>
      if k = N then (X : (PolyBase p)[X]) else C (MvPolynomial.X k))
  have hφ_Rsub : ∀ r ∈ Rsub, φ r = C r := by
    intro r hr
    refine Algebra.adjoin_induction (fun g hg => ?_) (fun c => ?_)
      (fun u v _ _ hu hv => by rw [map_add, hu, hv, map_add])
      (fun u v _ _ hu hv => by rw [map_mul, hu, hv, map_mul]) hr
    · obtain ⟨k, hk, rfl⟩ := hg
      simp [φ, MvPolynomial.aeval_X, ne_of_lt hk]
    · exact AlgHom.commutes φ c
  have hφ0 := congrArg φ hsum0
  rw [map_zero, map_sum] at hφ0
  have hφ_term : ∀ j ∈ S, φ (cf j * (MvPolynomial.X N) ^ j) = C (cf j) * X ^ j := by
    intro j hj
    rw [map_mul, map_pow, hφ_Rsub (cf j) (hcf_mem j hj)]
    simp [φ, MvPolynomial.aeval_X]
  rw [sum_congr rfl hφ_term] at hφ0
  have hj0 : ∃ j ∈ S, Q.coeff j ≠ 0 := by
    refine ⟨Q.natDegree, mem_range.mpr (Nat.lt_succ_self _), ?_⟩
    exact Polynomial.leadingCoeff_ne_zero.mpr hQ
  obtain ⟨j₀, hj₀S, hj₀ne⟩ := hj0
  have hcf0 : cf j₀ = 0 := by
    have h1 := congrArg (fun P : (PolyBase p)[X] => P.coeff j₀) hφ0
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hj₀S] using h1
  have hmul0 := hcf_eq j₀ hj₀S
  rw [hcf0, map_zero] at hmul0
  rcases mul_eq_zero.mp hmul0 with hq0 | hd0
  · exact hj₀ne (Subtype.ext hq0)
  · exact hD_ne (hinj (hd0.trans (map_zero _).symm))

/-! ### Part 5: Complete non-archimedean Laurent series field `K₀((s))` and `C_p` -/

private structure Laur (K : Type*) [Field K] where
  raw : HahnSeries ℤ K

private lemma laur_ext {K : Type*} [Field K] {x y : Laur K} (h : x.raw = y.raw) : x = y := by
  cases x; cases y; exact congrArg Laur.mk h

private noncomputable def laurEquiv (K : Type*) [Field K] : Laur K ≃ HahnSeries ℤ K where
  toFun := Laur.raw
  invFun := Laur.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private noncomputable instance laurField (K : Type*) [Field K] : Field (Laur K) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.raw + y.raw⟩
  neg x := ⟨-x.raw⟩
  sub x y := ⟨x.raw - y.raw⟩
  mul x y := ⟨x.raw * y.raw⟩
  inv x := ⟨x.raw⁻¹⟩
  div x y := ⟨x.raw / y.raw⟩
  nsmul n x := ⟨n • x.raw⟩
  zsmul n x := ⟨n • x.raw⟩
  npow n x := ⟨x.raw ^ n⟩
  zpow n x := ⟨x.raw ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  nnratCast q := ⟨q⟩
  ratCast q := ⟨q⟩
  nnqsmul q x := ⟨q • x.raw⟩
  qsmul q x := ⟨q • x.raw⟩
  add_assoc _ _ _ := laur_ext (add_assoc _ _ _)
  zero_add _ := laur_ext (zero_add _)
  add_zero _ := laur_ext (add_zero _)
  nsmul_zero _ := laur_ext (zero_nsmul _)
  nsmul_succ n x := laur_ext (succ_nsmul x.raw n)
  add_comm _ _ := laur_ext (add_comm _ _)
  neg_add_cancel _ := laur_ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := laur_ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := laur_ext (zero_zsmul _)
  zsmul_succ' n x := laur_ext (SubNegMonoid.zsmul_succ' n x.raw)
  zsmul_neg' n x := laur_ext (SubNegMonoid.zsmul_neg' n x.raw)
  left_distrib _ _ _ := laur_ext (left_distrib _ _ _)
  right_distrib _ _ _ := laur_ext (right_distrib _ _ _)
  zero_mul _ := laur_ext (zero_mul _)
  mul_zero _ := laur_ext (mul_zero _)
  mul_assoc _ _ _ := laur_ext (mul_assoc _ _ _)
  one_mul _ := laur_ext (one_mul _)
  mul_one _ := laur_ext (mul_one _)
  npow_zero _ := laur_ext (pow_zero _)
  npow_succ n x := laur_ext (pow_succ x.raw n)
  natCast_zero := laur_ext Nat.cast_zero
  natCast_succ n := laur_ext (Nat.cast_succ n)
  intCast_ofNat n := laur_ext (Int.cast_natCast n)
  intCast_negSucc n := laur_ext (Int.cast_negSucc n)
  mul_comm _ _ := laur_ext (mul_comm _ _)
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg Laur.raw h)⟩
  mul_inv_cancel x hx := laur_ext (mul_inv_cancel₀ (fun h => hx (laur_ext h)))
  inv_zero := laur_ext inv_zero
  div_eq_mul_inv _ _ := laur_ext (div_eq_mul_inv _ _)
  zpow_zero' _ := laur_ext (zpow_zero _)
  zpow_succ' n x := laur_ext (by
    change x.raw ^ ((n.succ : ℕ) : ℤ) = x.raw ^ (n : ℤ) * x.raw
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zpow_neg' n x := laur_ext (by
    change x.raw ^ Int.negSucc n = (x.raw ^ ((n + 1 : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])
  nnratCast_def q := laur_ext (NNRat.cast_def q)
  ratCast_def q := laur_ext (Rat.cast_def q)
  nnqsmul_def q x := laur_ext (NNRat.smul_def q x.raw)
  qsmul_def q x := laur_ext (Rat.smul_def q x.raw)

private def laurToHahn (K : Type*) [Field K] : Laur K ≃+* HahnSeries ℤ K where
  toFun := Laur.raw
  invFun := Laur.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private instance laurCharP (K : Type*) [Field K] (p : ℕ) [CharP K p] : CharP (Laur K) p := by
  let f : K →+* Laur K := (laurToHahn K).symm.toRingHom.comp HahnSeries.C
  have hf : Function.Injective f :=
    (laurToHahn K).symm.injective.comp HahnSeries.C_injective
  exact (RingHom.charP_iff f hf p).mp inferInstance

private noncomputable def hahnNorm {K : Type*} [Field K] (f : HahnSeries ℤ K) : ℝ :=
  @ite ℝ (f = 0) (Classical.propDecidable (f = 0)) 0 ((2 : ℝ) ^ (-f.order))

private lemma hahnNorm_zero {K : Type*} [Field K] : hahnNorm (0 : HahnSeries ℤ K) = 0 := by
  rw [hahnNorm, if_pos rfl]

private lemma hahnNorm_of_ne {K : Type*} [Field K] {f : HahnSeries ℤ K} (hf : f ≠ 0) :
    hahnNorm f = (2 : ℝ) ^ (-f.order) := by
  rw [hahnNorm, if_neg hf]

private lemma hahnNorm_pos {K : Type*} [Field K] {f : HahnSeries ℤ K} (hf : f ≠ 0) :
    0 < hahnNorm f := by
  rw [hahnNorm_of_ne hf]
  exact zpow_pos zero_lt_two _

private lemma hahnNorm_nonneg {K : Type*} [Field K] (f : HahnSeries ℤ K) :
    0 ≤ hahnNorm f := by
  by_cases hf : f = 0
  · simp [hf, hahnNorm_zero]
  · exact le_of_lt (hahnNorm_pos hf)

private lemma hahnNorm_neg {K : Type*} [Field K] (f : HahnSeries ℤ K) :
    hahnNorm (-f) = hahnNorm f := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [hahnNorm_of_ne (neg_ne_zero.mpr hf), hahnNorm_of_ne hf, HahnSeries.order_neg]

private lemma hahnNorm_mul {K : Type*} [Field K] (f g : HahnSeries ℤ K) :
    hahnNorm (f * g) = hahnNorm f * hahnNorm g := by
  by_cases hf : f = 0
  · simp [hf, hahnNorm_zero]
  by_cases hg : g = 0
  · simp [hg, hahnNorm_zero]
  rw [hahnNorm_of_ne (mul_ne_zero hf hg), hahnNorm_of_ne hf, hahnNorm_of_ne hg,
    HahnSeries.order_mul_of_ne_zero
      (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hf)
        (HahnSeries.leadingCoeff_ne_zero.mpr hg)), neg_add, zpow_add₀ two_ne_zero]

private lemma hahnNorm_add_le {K : Type*} [Field K] (f g : HahnSeries ℤ K) :
    hahnNorm (f + g) ≤ max (hahnNorm f) (hahnNorm g) := by
  by_cases hf : f = 0
  · simp [hf, hahnNorm_zero, hahnNorm_nonneg]
  by_cases hg : g = 0
  · simp [hg, hahnNorm_zero, hahnNorm_nonneg]
  by_cases hfg : f + g = 0
  · simp [hfg, hahnNorm_zero, hahnNorm_nonneg]
  rw [hahnNorm_of_ne hfg, hahnNorm_of_ne hf, hahnNorm_of_ne hg]
  have hord : min f.order g.order ≤ (f + g).order := by
    by_contra hlt
    have hc : (f + g).coeff (f + g).order = 0 := by
      rw [HahnSeries.coeff_add,
        HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (lt_of_not_ge hlt) (min_le_left _ _)),
        HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (lt_of_not_ge hlt) (min_le_right _ _)),
        add_zero]
    have hlc : (f + g).leadingCoeff = (f + g).coeff (f + g).order := by
      exact HahnSeries.leadingCoeff_eq
    exact HahnSeries.leadingCoeff_ne_zero.mpr hfg (hlc.trans hc)
  rcases min_cases f.order g.order with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at hord
    exact le_trans (zpow_le_zpow_right₀ one_le_two (neg_le_neg hord)) (le_max_left _ _)
  · rw [h1] at hord
    exact le_trans (zpow_le_zpow_right₀ one_le_two (neg_le_neg hord)) (le_max_right _ _)

private lemma hahn_coeff_zero_of_norm_lt {K : Type*} [Field K] {f : HahnSeries ℤ K} {m : ℤ}
    (h : hahnNorm f < (2 : ℝ) ^ (-m)) :
    f.coeff m = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [hahnNorm_of_ne hf] at h
    have hlt : -f.order < -m := (zpow_lt_zpow_iff_right₀ one_lt_two).mp h
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private lemma hahnNorm_le_of_coeff_zero {K : Type*} [Field K] {f : HahnSeries ℤ K} {m : ℤ}
    (h : ∀ k < m, f.coeff k = 0) :
    hahnNorm f ≤ (2 : ℝ) ^ (-m) := by
  by_cases hf : f = 0
  · rw [hf, hahnNorm_zero]; exact le_of_lt (zpow_pos zero_lt_two _)
  · rw [hahnNorm_of_ne hf]
    refine zpow_le_zpow_right₀ one_le_two (neg_le_neg ?_)
    by_contra hlt
    have hlc : f.leadingCoeff = f.coeff f.order := HahnSeries.leadingCoeff_eq
    exact HahnSeries.leadingCoeff_ne_zero.mpr hf (hlc.trans (h f.order (lt_of_not_ge hlt)))

private noncomputable instance laurNontriviallyNormedField (K : Type*) [Field K] :
    NontriviallyNormedField (Laur K) where
  norm x := hahnNorm x.raw
  dist x y := hahnNorm (x.raw - y.raw)
  dist_self x := by rw [sub_self, hahnNorm_zero]
  dist_comm x y := by rw [← neg_sub, hahnNorm_neg]
  dist_triangle x y z := by
    have heq : x.raw - z.raw = (x.raw - y.raw) + (y.raw - z.raw) := by ring
    rw [heq]
    exact le_trans (hahnNorm_add_le _ _)
      (max_le_add_of_nonneg (hahnNorm_nonneg _) (hahnNorm_nonneg _))
  edist_dist _ _ := (ENNReal.ofReal_eq_coe_nnreal (hahnNorm_nonneg _)).symm
  eq_of_dist_eq_zero {x y} h := by
    apply laur_ext
    by_contra hne
    exact ne_of_gt (hahnNorm_pos (sub_ne_zero.mpr hne)) h
  dist_eq x y := by
    change hahnNorm (x.raw - y.raw) = hahnNorm (-x.raw + y.raw)
    rw [← hahnNorm_neg]; congr 1; ring
  norm_mul x y := hahnNorm_mul x.raw y.raw
  non_trivial := by
    refine ⟨⟨HahnSeries.single (-1 : ℤ) 1⟩, ?_⟩
    change 1 < hahnNorm (HahnSeries.single (-1 : ℤ) (1 : K))
    have hne : HahnSeries.single (-1 : ℤ) (1 : K) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    rw [hahnNorm_of_ne hne, HahnSeries.order_single one_ne_zero]
    norm_num

private lemma laur_isNonarchimedean (K : Type*) [Field K] :
    IsNonarchimedean (norm : Laur K → ℝ) :=
  fun x y => hahnNorm_add_le x.raw y.raw

private instance laurIsUltrametricDist (K : Type*) [Field K] : IsUltrametricDist (Laur K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (laur_isNonarchimedean K)

private instance laurCompleteSpace (K : Type*) [Field K] : CompleteSpace (Laur K) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  have hM : ∀ m : ℤ, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      hahnNorm ((u j).raw - (u k).raw) < (2 : ℝ) ^ (-m) := fun m =>
    Metric.cauchySeq_iff.mp hu ((2 : ℝ) ^ (-m)) (zpow_pos zero_lt_two _)
  choose N hN using hM
  have hagree : ∀ (m r : ℤ), r ≤ m → ∀ j ≥ N m, ∀ k ≥ N m,
      (u j).raw.coeff r = (u k).raw.coeff r := by
    intro m r hrm j hj k hk
    have hlt : hahnNorm ((u j).raw - (u k).raw) < (2 : ℝ) ^ (-r) :=
      lt_of_lt_of_le (hN m j hj k hk) (zpow_le_zpow_right₀ one_le_two (neg_le_neg hrm))
    exact sub_eq_zero.mp (by simpa using hahn_coeff_zero_of_norm_lt hlt)
  let c : ℤ → K := fun m => (u (N m)).raw.coeff m
  have hbdd : ∃ m₀ : ℤ, ∀ r < m₀, c r = 0 := by
    by_cases hall : ∀ k ≥ N 0, (u k).raw = 0
    · refine ⟨0, fun r hr => ?_⟩
      let k := max (N 0) (N r)
      have := hagree r r le_rfl (N r) le_rfl k (le_max_right _ _)
      simp [c, this, hall k (le_max_left _ _)]
    · have hex : ∃ k₀ ≥ N 0, (u k₀).raw ≠ 0 := by
        by_contra h
        exact hall (fun k hk => by
          by_contra hk'
          exact h ⟨k, hk, hk'⟩)
      obtain ⟨k₀, hk₀, _⟩ := hex
      refine ⟨min 0 (u k₀).raw.order, fun r hr => ?_⟩
      have hr0 : r ≤ 0 := le_of_lt (lt_of_lt_of_le hr (min_le_left _ _))
      have hrord : r < (u k₀).raw.order := lt_of_lt_of_le hr (min_le_right _ _)
      let k := max k₀ (N r)
      have h1 : c r = (u k).raw.coeff r := hagree r r le_rfl (N r) le_rfl k (le_max_right _ _)
      have h2 : (u k).raw.coeff r = (u k₀).raw.coeff r :=
        hagree 0 r hr0 k (le_trans hk₀ (le_max_left _ _)) k₀ hk₀
      rw [h1, h2]
      exact HahnSeries.coeff_eq_zero_of_lt_order hrord
  obtain ⟨m₀, hm₀⟩ := hbdd
  have hwf : (Function.support c).IsWF :=
    BddBelow.isWF ⟨m₀, fun r hr => le_of_not_gt (fun h => hr (hm₀ r h))⟩
  let fLim : HahnSeries ℤ K :=
    { coeff := c
      isPWO_support' := hwf.isPWO }
  refine ⟨⟨fLim⟩, Metric.tendsto_atTop.mpr (fun ε hε => ?_)⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (2 : ℝ) ^ (-m) < ε := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(n : ℤ), ?_⟩
    simpa [one_div, zpow_neg, zpow_natCast] using hn
  refine ⟨N m, fun k hk => ?_⟩
  refine lt_of_le_of_lt (b := (2 : ℝ) ^ (-m)) ?_ hm
  refine hahnNorm_le_of_coeff_zero (fun r hr => ?_)
  change (u k).raw.coeff r - c r = 0
  let j := max k (N r)
  have h1 : (u k).raw.coeff r = (u j).raw.coeff r :=
    hagree m r (le_of_lt hr) k hk j (le_trans hk (le_max_left _ _))
  have h2 : c r = (u j).raw.coeff r :=
    hagree r r le_rfl (N r) le_rfl j (le_max_right _ _)
  rw [h1, h2, sub_self]

private noncomputable def laurC {K : Type*} [Field K] (a : K) : Laur K :=
  ⟨HahnSeries.C a⟩

private noncomputable def laurS (K : Type*) [Field K] : Laur K :=
  ⟨HahnSeries.single (1 : ℤ) 1⟩

private lemma laurS_ne_zero (K : Type*) [Field K] : laurS K ≠ 0 :=
  fun h => HahnSeries.single_ne_zero (one_ne_zero (α := K)) (congrArg Laur.raw h)

private lemma norm_laurS (K : Type*) [Field K] : ‖laurS K‖ = (1 / 2 : ℝ) := by
  change hahnNorm (HahnSeries.single (1 : ℤ) (1 : K)) = 1 / 2
  rw [hahnNorm_of_ne (HahnSeries.single_ne_zero one_ne_zero),
    HahnSeries.order_single one_ne_zero]
  norm_num

private lemma norm_laurC {K : Type*} [Field K] {a : K} (ha : a ≠ 0) : ‖laurC a‖ = 1 := by
  change hahnNorm (HahnSeries.single (0 : ℤ) a) = 1
  rw [hahnNorm_of_ne (HahnSeries.single_ne_zero ha), HahnSeries.order_single ha]
  norm_num

private noncomputable def laurMapSubfield {K : Type*} [Field K] (S : Subfield K) :
    Laur S →+* Laur K where
  toFun x := ⟨x.raw.map S.subtype.toNonUnitalRingHom⟩
  map_zero' := laur_ext (HahnSeries.ext (funext fun _ => rfl))
  map_one' := laur_ext (HahnSeries.ext (funext fun m => by
    change ((HahnSeries.single (0 : ℤ) (1 : S)).coeff m : K) =
      (HahnSeries.single (0 : ℤ) (1 : K)).coeff m
    by_cases hm : m = 0 <;> simp [hm]))
  map_add' _ _ := laur_ext (HahnSeries.ext (funext fun _ => rfl))
  map_mul' _ _ := laur_ext (HahnSeries.map_mul S.subtype.toNonUnitalRingHom)

private lemma laurMapSubfield_coeff {K : Type*} [Field K] (S : Subfield K) (y : Laur S) (m : ℤ) :
    (laurMapSubfield S y).raw.coeff m = ((y.raw.coeff m : S) : K) :=
  rfl

private lemma laurCoeffSubfield_mem {K : Type*} [Field K] (S : Subfield K) (x : Laur K)
    (hx : x ∈ (laurMapSubfield S).fieldRange) (m : ℤ) :
    x.raw.coeff m ∈ S := by
  obtain ⟨y, hy⟩ := hx
  rw [← hy, laurMapSubfield_coeff]
  exact (y.raw.coeff m).2

/-! ### Part 6: Algebraic closure `A_p`, completion `C_p`, and Polish field `F_p` -/

private abbrev LaurP (p : ℕ) [Fact p.Prime] : Type := Laur (BaseField p)

private abbrev AlgP (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (LaurP p)

private lemma isAlgClosed_of_ringEquiv {K L : Type*} [Field K] [Field L] [IsAlgClosed K]
    (e : K ≃+* L) : IsAlgClosed L := by
  refine IsAlgClosed.of_exists_root L (fun P _ hPirr => ?_)
  have hdeg : (P.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
    exact ne_of_gt hPirr.degree_pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (P.map e.symm.toRingHom) hdeg
  refine ⟨e r, ?_⟩
  have h1 : ((P.map e.symm.toRingHom).map e.toRingHom).eval (e r) = 0 := by
    have hh := ((P.map e.symm.toRingHom).hom_eval₂ (RingHom.id _) e.toRingHom r).symm
    rw [RingHom.comp_id] at hh
    exact (Polynomial.eval_map e.toRingHom (e r)).trans
      (hh.trans ((congrArg e hr).trans (map_zero e)))
  have h2 : (P.map e.symm.toRingHom).map e.toRingHom = P := by
    ext j; simp
  rwa [h2] at h1

private noncomputable instance algPNormedField (p : ℕ) [Fact p.Prime] :
    NontriviallyNormedField (AlgP p) :=
  spectralNorm.nontriviallyNormedField (LaurP p) (AlgP p)

private noncomputable instance algPNormedAlgebra (p : ℕ) [Fact p.Prime] :
    NormedAlgebra (LaurP p) (AlgP p) :=
  spectralNorm.normedAlgebra (LaurP p) (AlgP p)

private instance algPCharP (p : ℕ) [Fact p.Prime] : CharP (AlgP p) p :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap (LaurP p) (AlgP p))) p

private lemma algP_norm_extends (p : ℕ) [Fact p.Prime] (x : LaurP p) :
    ‖algebraMap (LaurP p) (AlgP p) x‖ = ‖x‖ :=
  spectralNorm_extends (K := LaurP p) (L := AlgP p) x

private lemma algP_ultrametric (p : ℕ) [Fact p.Prime] (x y : AlgP p) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  isNonarchimedean_spectralNorm (K := LaurP p) (L := AlgP p) x y

private abbrev ComplP (p : ℕ) [Fact p.Prime] : Type := UniformSpace.Completion (AlgP p)

private noncomputable def toCompl (p : ℕ) [Fact p.Prime] : AlgP p →+* ComplP p :=
  UniformSpace.Completion.coeRingHom

private lemma toCompl_norm (p : ℕ) [Fact p.Prime] (x : AlgP p) :
    ‖toCompl p x‖ = ‖x‖ :=
  UniformSpace.Completion.norm_coe x

private instance complPCharP (p : ℕ) [Fact p.Prime] : CharP (ComplP p) p :=
  (RingHom.charP_iff (toCompl p) (RingHom.injective (toCompl p)) p).mp inferInstance

private lemma complP_ultrametric (p : ℕ) [Fact p.Prime] (x y : ComplP p) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  refine UniformSpace.Completion.induction_on₂ x y ?_ (fun a b => ?_)
  · exact isClosed_le (continuous_norm.comp continuous_add)
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
  · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact algP_ultrametric p a b

private instance complPIsAlgClosed (p : ℕ) [Fact p.Prime] : IsAlgClosed (ComplP p) := by
  refine isAlgClosed_of_dense_ultrametric (complP_ultrametric p) (toCompl p).fieldRange ?_ ?_
  · let e : AlgP p ≃+* (toCompl p).fieldRange :=
      RingEquiv.ofBijective (toCompl p).rangeRestrict
        ⟨fun a b h => (RingHom.injective (toCompl p)) (congrArg Subtype.val h),
         fun y => by obtain ⟨a, ha⟩ := y.2; exact ⟨a, Subtype.ext ha⟩⟩
    exact isAlgClosed_of_ringEquiv e
  · have hd := UniformSpace.Completion.denseRange_coe (α := AlgP p)
    intro x
    refine mem_closure_iff.mpr (fun U hU hxU => ?_)
    obtain ⟨_, hyU, ⟨a, rfl⟩⟩ := mem_closure_iff.mp (hd x) U hU hxU
    exact ⟨(a : ComplP p), hyU, a, rfl⟩

private noncomputable def ratLaurSubfield (p : ℕ) [Fact p.Prime] (N : ℕ) : Subfield (LaurP p) :=
  Subfield.closure
    (insert (laurS (BaseField p))
      (Set.range (fun k : Fin N => laurC (varBase p k.1))))

private lemma ratLaurSubfield_mono (p : ℕ) [Fact p.Prime] : Monotone (ratLaurSubfield p) := by
  intro m n hmn
  refine Subfield.closure_mono ?_
  rintro x (rfl | ⟨k, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨⟨k.1, lt_of_lt_of_le k.2 hmn⟩, rfl⟩

private lemma ratLaurSubfield_le_coeff (p : ℕ) [Fact p.Prime] (N : ℕ) :
    ratLaurSubfield p N ≤ (laurMapSubfield (baseSubfield p N)).fieldRange := by
  refine Subfield.closure_le.mpr ?_
  rintro x (rfl | ⟨k, rfl⟩)
  · refine ⟨laurS (baseSubfield p N), laur_ext (HahnSeries.ext (funext fun m => ?_))⟩
    rw [laurMapSubfield_coeff]
    change ((HahnSeries.single (1 : ℤ) (1 : baseSubfield p N)).coeff m : BaseField p) =
      (HahnSeries.single (1 : ℤ) (1 : BaseField p)).coeff m
    by_cases hm : m = 1 <;> simp [hm]
  · refine ⟨laurC ⟨varBase p k.1, varBase_mem p k.2⟩,
      laur_ext (HahnSeries.ext (funext fun m => ?_))⟩
    rw [laurMapSubfield_coeff]
    change ((HahnSeries.single (0 : ℤ)
      (⟨varBase p k.1, varBase_mem p k.2⟩ : baseSubfield p N)).coeff m : BaseField p) =
      (HahnSeries.single (0 : ℤ) (varBase p k.1)).coeff m
    by_cases hm : m = 0 <;> simp [hm]

private lemma ratLaurSubfield_countable (p : ℕ) [Fact p.Prime] (N : ℕ) :
    Countable (ratLaurSubfield p N) := by
  have hgen : (insert (laurS (BaseField p))
      (Set.range (fun k : Fin N => laurC (varBase p k.1)))).Countable :=
    (Set.countable_range _).insert _
  let R₀ := Subring.closure
    (insert (laurS (BaseField p))
      (Set.range (fun k : Fin N => laurC (varBase p k.1))))
  have hR₀ : Countable R₀ := by
    let G := insert (laurS (BaseField p))
      (Set.range (fun k : Fin N => laurC (varBase p k.1)))
    have : Countable G := hgen.to_subtype
    let M₀ := Submonoid.closure G
    have hM₀_sub : (M₀ : Set (LaurP p)) ⊆
        Set.range (fun l : List G => (l.map Subtype.val).prod) := by
      let M' : Submonoid (LaurP p) :=
        { carrier := Set.range (fun l : List G => (l.map Subtype.val).prod)
          one_mem' := ⟨[], rfl⟩
          mul_mem' := by
            rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
            exact ⟨l₁ ++ l₂, by simp⟩ }
      exact (Submonoid.closure_le (s := G) (S := M')).mpr (fun x hx => ⟨[⟨x, hx⟩], by simp⟩)
    have hM₀ : Countable M₀ :=
      Set.countable_coe_iff.mpr ((Set.countable_range _).mono hM₀_sub)
    let evalBM : Bool × M₀ → LaurP p :=
      fun bm => if bm.1 then (bm.2 : LaurP p) else -(bm.2 : LaurP p)
    have hR₀_sub : (R₀ : Set (LaurP p)) ⊆
        Set.range (fun l : List (Bool × M₀) => (l.map evalBM).sum) := by
      let R' : Subring (LaurP p) :=
        { carrier := Set.range (fun l : List (Bool × M₀) => (l.map evalBM).sum)
          zero_mem' := ⟨[], rfl⟩
          one_mem' := ⟨[(true, ⟨1, M₀.one_mem⟩)], by simp [evalBM]⟩
          add_mem' := by
            rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
            exact ⟨l₁ ++ l₂, by simp⟩
          neg_mem' := by
            rintro _ ⟨l, rfl⟩
            refine ⟨l.map (fun bm => (!bm.1, bm.2)), ?_⟩
            induction l with
            | nil => simp
            | cons hd tl ih =>
              rcases hd with ⟨b, m⟩
              cases b <;>
                (dsimp only [evalBM] at ih ⊢;
                 simp only [List.map_cons, List.sum_cons, Bool.not_true, Bool.not_false,
                   Bool.false_eq_true, ↓reduceIte, ih]; ring)
          mul_mem' := by
            have hmul1 : ∀ (bm : Bool × M₀) (l : List (Bool × M₀)),
                evalBM bm * (l.map evalBM).sum ∈
                  Set.range (fun q : List (Bool × M₀) => (q.map evalBM).sum) := by
              rintro ⟨b₁, m₁⟩ l
              refine ⟨l.map (fun c => (!(xor b₁ c.1),
                ⟨m₁.1 * c.2.1, M₀.mul_mem m₁.2 c.2.2⟩)), ?_⟩
              induction l with
              | nil => simp
              | cons hd tl ih =>
                rcases hd with ⟨b₂, m₂⟩
                dsimp only [evalBM] at ih ⊢
                cases b₁ <;> cases b₂ <;>
                  simp only [List.map_cons, List.sum_cons, Bool.xor_true, Bool.xor_false,
                    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, ih] <;> ring
            rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
            induction l₁ with
            | nil => exact ⟨[], by simp⟩
            | cons hd tl ih =>
              obtain ⟨q₁, hq₁⟩ := hmul1 hd l₂
              obtain ⟨q₂, hq₂⟩ := ih
              exact ⟨q₁ ++ q₂, by simp [add_mul, hq₁, hq₂]⟩ }
      exact (@Subring.closure_le _ _ G R').mpr (fun x hx =>
        ⟨[(true, ⟨x, Submonoid.subset_closure hx⟩)], by simp [evalBM]⟩)
    exact Set.countable_coe_iff.mpr ((Set.countable_range _).mono hR₀_sub)
  have hsub : (ratLaurSubfield p N : Set (LaurP p)) ⊆
      Set.range (fun pq : R₀ × R₀ => (pq.1 : LaurP p) * (pq.2 : LaurP p)⁻¹) := by
    let K' : Subfield (LaurP p) :=
      { carrier := {x | ∃ a b : R₀, (b : LaurP p) ≠ 0 ∧ x = (a : LaurP p) * (b : LaurP p)⁻¹}
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        neg_mem' := by rintro x ⟨a, b, hb, rfl⟩; exact ⟨-a, b, hb, by simp [neg_mul]⟩
        add_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast; field_simp
        mul_mem' := by
          rintro x y ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
          refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
          push_cast; field_simp
        inv_mem' := by
          rintro x ⟨a, b, hb, rfl⟩
          by_cases ha : (a : LaurP p) = 0
          · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
          · exact ⟨b, a, ha, by field_simp⟩ }
    have hle : ratLaurSubfield p N ≤ K' := Subfield.closure_le.mpr (fun x hx =>
      ⟨⟨x, Subring.subset_closure hx⟩, 1, one_ne_zero, by simp⟩)
    intro x hx
    obtain ⟨a, b, -, rfl⟩ := hle hx
    exact ⟨(a, b), rfl⟩
  exact Set.countable_coe_iff.mpr ((Set.countable_range _).mono hsub)

private noncomputable def algSubfield (p : ℕ) [Fact p.Prime] (N : ℕ) : Subfield (AlgP p) :=
  (algebraicClosure (ratLaurSubfield p N) (AlgP p)).toSubfield

private lemma mem_algSubfield_iff (p : ℕ) [Fact p.Prime] (N : ℕ) (x : AlgP p) :
    x ∈ algSubfield p N ↔ IsAlgebraic (ratLaurSubfield p N) x :=
  mem_algebraicClosure_iff

private lemma isAlgebraic_subfield_mono {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E₁ E₂ : Subfield K} (h : E₁ ≤ E₂) {x : L} (hx : IsAlgebraic E₁ x) :
    IsAlgebraic E₂ x := by
  obtain ⟨Q, hQ0, hQx⟩ := hx
  refine ⟨Q.map (Subfield.inclusion h), Polynomial.map_ne_zero hQ0, ?_⟩
  have hcomp : (algebraMap E₂ L).comp (Subfield.inclusion h) = algebraMap E₁ L := by
    ext a; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
  exact hQx

private lemma algSubfield_mono (p : ℕ) [Fact p.Prime] : Monotone (algSubfield p) :=
  fun m n hmn x hx => (mem_algSubfield_iff p n x).mpr
    (isAlgebraic_subfield_mono (ratLaurSubfield_mono p hmn) ((mem_algSubfield_iff p m x).mp hx))

private lemma algSubfield_isAlgClosed (p : ℕ) [Fact p.Prime] (N : ℕ) :
    IsAlgClosed (algSubfield p N) := by
  let F := algebraicClosure (ratLaurSubfield p N) (AlgP p)
  let e : F ≃+* algSubfield p N :=
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun a => ⟨a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have : IsAlgClosed F := (algebraicClosure.isAlgClosure (ratLaurSubfield p N) (E := AlgP p)).1
  exact isAlgClosed_of_ringEquiv e

private lemma algSubfield_countable (p : ℕ) [Fact p.Prime] (N : ℕ) :
    Countable (algSubfield p N) := by
  have := ratLaurSubfield_countable p N
  let E := ratLaurSubfield p N
  have hpoly_cnt : Countable E[X] := by
    let f : (Σ d : ℕ, Fin d → E) → E[X] :=
      fun ⟨d, g⟩ => ∑ i : Fin d, Polynomial.C (g i) * X ^ (i : ℕ)
    have hsurj : Function.Surjective f := fun P => by
      refine ⟨⟨P.natDegree + 1, fun i => P.coeff i.1⟩, ?_⟩
      ext k
      simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < P.natDegree + 1
      · rw [sum_eq_single (⟨k, hk⟩ : Fin (P.natDegree + 1))
          (fun i _ hi => if_neg (fun h => hi (Fin.ext h.symm)))
          (fun h => False.elim (h (mem_univ _))), if_pos rfl]
      · rw [sum_eq_zero (fun i _ => if_neg (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact hsurj.countable
  have : Countable {P : E[X] // P ≠ 0} := Subtype.countable
  let rset : {P : E[X] // P ≠ 0} → Set (AlgP p) :=
    fun Q => {x : AlgP p | x ∈ Polynomial.roots (Polynomial.map (algebraMap E (AlgP p)) Q.1)}
  have hsub : (algSubfield p N : Set (AlgP p)) ⊆ ⋃ Q, rset Q := by
    intro x hx
    obtain ⟨Q, hQ0, hQx⟩ := (mem_algSubfield_iff p N x).mp hx
    refine Set.mem_iUnion.mpr ⟨⟨Q, hQ0⟩, ?_⟩
    change x ∈ Polynomial.roots (Polynomial.map (algebraMap E (AlgP p)) Q)
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hQ0), Polynomial.IsRoot,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hQx
  have hcnt_r : ∀ Q : {P : E[X] // P ≠ 0}, (rset Q).Countable := fun Q =>
    (Multiset.finite_toSet
      (Polynomial.roots (Polynomial.map (algebraMap E (AlgP p)) Q.1))).countable
  exact Set.countable_coe_iff.mpr ((Set.countable_iUnion hcnt_r).mono hsub)

private noncomputable def complSubfield (p : ℕ) [Fact p.Prime] (N : ℕ) : Subfield (ComplP p) :=
  (algSubfield p N).map (toCompl p)

private lemma complSubfield_mono (p : ℕ) [Fact p.Prime] : Monotone (complSubfield p) := by
  intro m n hmn x hx
  rcases hx with ⟨a, ha, hax⟩
  exact ⟨a, algSubfield_mono p hmn ha, hax⟩

private lemma complSubfield_isAlgClosed (p : ℕ) [Fact p.Prime] (N : ℕ) :
    IsAlgClosed (complSubfield p N) := by
  have := algSubfield_isAlgClosed p N
  let f : algSubfield p N →+* complSubfield p N :=
    { toFun := fun a => ⟨toCompl p a.1, ⟨a.1, a.2, rfl⟩⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => Subtype.ext (map_add (toCompl p) _ _)
      map_mul' := fun _ _ => Subtype.ext (map_mul (toCompl p) _ _) }
  have hbij : Function.Bijective f :=
    ⟨fun a b h => Subtype.ext (RingHom.injective (toCompl p) (congrArg Subtype.val h)),
     fun y => by obtain ⟨a, ha, hya⟩ := y.2; exact ⟨⟨a, ha⟩, Subtype.ext hya⟩⟩
  exact isAlgClosed_of_ringEquiv (RingEquiv.ofBijective f hbij)

private lemma complSubfield_countable (p : ℕ) [Fact p.Prime] (N : ℕ) :
    Countable (complSubfield p N) := by
  have := algSubfield_countable p N
  have hsurj : Function.Surjective
      (fun a : algSubfield p N => (⟨toCompl p a.1, ⟨a.1, a.2, rfl⟩⟩ : complSubfield p N)) :=
    fun y => by obtain ⟨a, ha, hya⟩ := y.2; exact ⟨⟨a, ha⟩, Subtype.ext hya⟩
  exact hsurj.countable

private noncomputable def elemS (p : ℕ) [Fact p.Prime] : ComplP p :=
  toCompl p (algebraMap (LaurP p) (AlgP p) (laurS (BaseField p)))

private noncomputable def elemV (p : ℕ) [Fact p.Prime] (k : ℕ) : ComplP p :=
  toCompl p (algebraMap (LaurP p) (AlgP p) (laurC (varBase p k)))

private lemma elemS_mem (p : ℕ) [Fact p.Prime] (N : ℕ) : elemS p ∈ complSubfield p N := by
  refine ⟨algebraMap (LaurP p) (AlgP p) (laurS (BaseField p)),
    (mem_algSubfield_iff p N _).mpr ?_, rfl⟩
  have hs : laurS (BaseField p) ∈ ratLaurSubfield p N := Subfield.subset_closure (Or.inl rfl)
  refine ⟨X - Polynomial.C ⟨laurS (BaseField p), hs⟩, Polynomial.X_sub_C_ne_zero _, ?_⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  exact sub_self _

private lemma elemS_norm (p : ℕ) [Fact p.Prime] : ‖elemS p‖ = (1 / 2 : ℝ) := by
  rw [elemS, toCompl_norm, algP_norm_extends, norm_laurS]

private lemma elemV_mem (p : ℕ) [Fact p.Prime] {k N : ℕ} (hk : k < N) :
    elemV p k ∈ complSubfield p N := by
  refine ⟨algebraMap (LaurP p) (AlgP p) (laurC (varBase p k)),
    (mem_algSubfield_iff p N _).mpr ?_, rfl⟩
  have hv : laurC (varBase p k) ∈ ratLaurSubfield p N :=
    Subfield.subset_closure (Or.inr ⟨⟨k, hk⟩, rfl⟩)
  refine ⟨X - Polynomial.C ⟨laurC (varBase p k), hv⟩, Polynomial.X_sub_C_ne_zero _, ?_⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  exact sub_self _

private lemma varBase_ne_zero (p : ℕ) [Fact p.Prime] (k : ℕ) : varBase p k ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (PolyBase p) (BaseField p)
  have hX : (MvPolynomial.X k : PolyBase p) = 0 := hinj (h.trans (map_zero _).symm)
  have := congrArg (MvPolynomial.aeval (fun _ : ℕ => (1 : ZMod p))) hX
  simp at this

private lemma elemV_norm (p : ℕ) [Fact p.Prime] (k : ℕ) : ‖elemV p k‖ = 1 := by
  rw [elemV, toCompl_norm, algP_norm_extends, norm_laurC (varBase_ne_zero p k)]

private lemma exists_elemU (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    ∃ u : ComplP p, u ∈ complSubfield p (k + 1) ∧ u ^ p = elemV p k ∧ ‖u‖ = 1 := by
  have := complSubfield_isAlgClosed p (k + 1)
  let vk : complSubfield p (k + 1) := ⟨elemV p k, elemV_mem p (Nat.lt_succ_self k)⟩
  let P : (complSubfield p (k + 1))[X] := X ^ p - C vk
  have hPdeg : P.degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C hp.out.pos]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root P hPdeg
  have hup : u.1 ^ p = elemV p k := by
    have := congrArg Subtype.val hu
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero] at this
    exact sub_eq_zero.mp this
  refine ⟨u.1, u.2, hup, ?_⟩
  have h1 : ‖u.1‖ ^ p = 1 := by rw [← norm_pow, hup, elemV_norm]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg u.1) hp.out.ne_zero).mp h1

private noncomputable def elemU (p : ℕ) [Fact p.Prime] (k : ℕ) : ComplP p :=
  (exists_elemU p k).choose

private lemma elemU_mem (p : ℕ) [Fact p.Prime] (k : ℕ) :
    elemU p k ∈ complSubfield p (k + 1) :=
  (exists_elemU p k).choose_spec.1

private lemma elemU_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    elemU p k ^ p = elemV p k :=
  (exists_elemU p k).choose_spec.2.1

private lemma elemU_norm (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ‖elemU p k‖ = 1 :=
  (exists_elemU p k).choose_spec.2.2

/-- Key residue-transcendence separation: `dist(u_N, A_N) = 1` for every `N`. -/
private lemma subDist_elemU (p : ℕ) [hp : Fact p.Prime] (N : ℕ) :
    subDist (complSubfield p N) (elemU p N) = 1 := by
  refine le_antisymm
    (by simpa [elemU_norm] using subDist_le_norm (complSubfield p N) (elemU p N)) ?_
  refine le_csInf (subDist_range_nonempty _ _) ?_
  rintro _ ⟨⟨_, ⟨a, ha, rfl⟩⟩, rfl⟩
  by_contra hlt'
  have hlt : ‖elemU p N - toCompl p a‖ < 1 := lt_of_not_ge hlt'
  have hpow_lt : ‖algebraMap (LaurP p) (AlgP p) (laurC (varBase p N)) - a ^ p‖ < 1 := by
    have h1 : ‖(elemU p N - toCompl p a) ^ p‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hlt hp.out.ne_zero
    rw [sub_pow_char, elemU_pow, ← map_pow, elemV, ← map_sub, toCompl_norm] at h1
    exact h1
  set vAlg : AlgP p := algebraMap (LaurP p) (AlgP p) (laurC (varBase p N))
  set b : AlgP p := a ^ p
  have hb_mem : b ∈ algSubfield p N := (algSubfield p N).pow_mem ha p
  obtain ⟨Q, hQ0, hQb⟩ := (mem_algSubfield_iff p N b).mp hb_mem
  have hvnorm : ‖vAlg‖ = 1 := by
    rw [algP_norm_extends, norm_laurC (varBase_ne_zero p N)]
  have hbnorm : ‖b‖ = 1 :=
    (norm_eq_of_norm_sub_lt (algP_ultrametric p) (hvnorm.symm ▸ hpow_lt)).trans hvnorm
  let _ : DecidablePred (fun j : ℕ => Q.coeff j ≠ 0) := Classical.decPred _
  let S : Finset ℕ := (range (Q.natDegree + 1)).filter (fun j => Q.coeff j ≠ 0)
  have hSne : S.Nonempty := ⟨Q.natDegree, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_self _), Polynomial.leadingCoeff_ne_zero.mpr hQ0⟩⟩
  obtain ⟨j₀, hj₀S, hj₀min⟩ := exists_min_image S
    (fun j => ((Q.coeff j : ratLaurSubfield p N) : LaurP p).raw.order) hSne
  set m₀ : ℤ := ((Q.coeff j₀ : ratLaurSubfield p N) : LaurP p).raw.order
  let c : ℕ → LaurP p := fun j =>
    ⟨HahnSeries.single (-m₀) 1⟩ * ((Q.coeff j : ratLaurSubfield p N) : LaurP p)
  have hc_norm : ∀ j, ‖c j‖ ≤ 1 := by
    intro j
    by_cases hj : Q.coeff j = 0
    · simp [c, hj]
    · by_cases hjr : j < Q.natDegree + 1
      · have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hjr, hj⟩
        have hord : m₀ ≤ ((Q.coeff j : ratLaurSubfield p N) : LaurP p).raw.order := hj₀min j hjS
        have hqj0 : ((Q.coeff j : ratLaurSubfield p N) : LaurP p).raw ≠ 0 :=
          fun h => hj (Subtype.ext (laur_ext h))
        have hs0 : (HahnSeries.single (-m₀) (1 : BaseField p)) ≠ 0 :=
          HahnSeries.single_ne_zero one_ne_zero
        change hahnNorm (HahnSeries.single (-m₀) 1 *
          ((Q.coeff j : ratLaurSubfield p N) : LaurP p).raw) ≤ 1
        rw [hahnNorm_of_ne (mul_ne_zero hs0 hqj0), HahnSeries.order_mul_of_ne_zero
            (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hs0)
              (HahnSeries.leadingCoeff_ne_zero.mpr hqj0)),
          HahnSeries.order_single one_ne_zero]
        exact zpow_le_one_of_nonpos₀ one_le_two (by omega)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at hj
        exact False.elim (hj rfl)
  have hc_mem : ∀ j m, (c j).raw.coeff m ∈ baseSubfield p N := by
    intro j m
    have hsm : (⟨HahnSeries.single (-m₀) 1⟩ : LaurP p) ∈ ratLaurSubfield p N := by
      have hs : laurS (BaseField p) ∈ ratLaurSubfield p N :=
        Subfield.subset_closure (Or.inl rfl)
      have hpow : (laurS (BaseField p)) ^ (-m₀) = ⟨HahnSeries.single (-m₀) 1⟩ := by
        apply laur_ext
        have hsp : ∀ n : ℕ, (HahnSeries.single (1 : ℤ) (1 : BaseField p)) ^ n =
            HahnSeries.single (n : ℤ) (1 : BaseField p) := by
          intro n
          induction n with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
            push_cast; rfl
        have hsz : ∀ z : ℤ, (HahnSeries.single (1 : ℤ) (1 : BaseField p)) ^ z =
            HahnSeries.single z (1 : BaseField p) := by
          intro z
          cases z with
          | ofNat n => simp [hsp n]
          | negSucc n =>
            rw [zpow_negSucc, hsp (n + 1)]
            refine inv_eq_of_mul_eq_one_right ?_
            rw [HahnSeries.single_mul_single, one_mul]
            have hz : (((n + 1 : ℕ) : ℤ) + Int.negSucc n) = 0 := by omega
            rw [hz]; rfl
        exact hsz (-m₀)
      exact hpow ▸ (ratLaurSubfield p N).zpow_mem hs (-m₀)
    have hcm : c j ∈ ratLaurSubfield p N :=
      (ratLaurSubfield p N).mul_mem hsm (Q.coeff j).2
    exact laurCoeffSubfield_mem (baseSubfield p N) (c j) (ratLaurSubfield_le_coeff p N hcm) m
  have hcj₀ : (c j₀).raw.coeff 0 ≠ 0 := by
    have hq0 : ((Q.coeff j₀ : ratLaurSubfield p N) : LaurP p).raw ≠ 0 :=
      fun h => (mem_filter.mp hj₀S).2 (Subtype.ext (laur_ext h))
    change (HahnSeries.single (-m₀) (1 : BaseField p) *
      ((Q.coeff j₀ : ratLaurSubfield p N) : LaurP p).raw).coeff 0 ≠ 0
    have hord : (HahnSeries.single (-m₀) (1 : BaseField p) *
        ((Q.coeff j₀ : ratLaurSubfield p N) : LaurP p).raw).order = 0 := by
      rw [HahnSeries.order_mul_of_ne_zero
          (mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr
            (HahnSeries.single_ne_zero one_ne_zero))
            (HahnSeries.leadingCoeff_ne_zero.mpr hq0)),
        HahnSeries.order_single one_ne_zero, neg_add_cancel]
    have hne' :=
      mul_ne_zero (HahnSeries.single_ne_zero (a := -m₀) (one_ne_zero (α := BaseField p))) hq0
    rw [← hord, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hne'
  let fLaur : LaurP p := ∑ j ∈ range (Q.natDegree + 1), c j * (laurC (varBase p N)) ^ j
  have hf_lt1 : ‖fLaur‖ < 1 := by
    rw [← algP_norm_extends p fLaur]
    have hzb : ∑ j ∈ range (Q.natDegree + 1),
        algebraMap (LaurP p) (AlgP p) (c j) * b ^ j = 0 := by
      have h1 : ∑ j ∈ range (Q.natDegree + 1),
          algebraMap (LaurP p) (AlgP p) ((Q.coeff j : ratLaurSubfield p N) : LaurP p) * b ^ j =
          0 := by
        rw [Polynomial.aeval_eq_sum_range] at hQb
        refine (sum_congr rfl (fun j _ => ?_)).trans hQb
        rw [Algebra.smul_def]; rfl
      have h2 : ∀ j ∈ range (Q.natDegree + 1),
          algebraMap (LaurP p) (AlgP p) (c j) * b ^ j =
          algebraMap (LaurP p) (AlgP p) ⟨HahnSeries.single (-m₀) 1⟩ *
            (algebraMap (LaurP p) (AlgP p) ((Q.coeff j : ratLaurSubfield p N) : LaurP p) *
              b ^ j) := fun j _ => by simp only [c, map_mul, mul_assoc]
      rw [sum_congr rfl h2, ← mul_sum, h1, mul_zero]
    have hdiff : algebraMap (LaurP p) (AlgP p) fLaur =
        ∑ j ∈ range (Q.natDegree + 1),
          algebraMap (LaurP p) (AlgP p) (c j) * (vAlg ^ j - b ^ j) := by
      rw [← sub_zero (algebraMap (LaurP p) (AlgP p) fLaur), ← hzb]
      simp only [fLaur, map_sum, map_mul, map_pow, ← sum_sub_distrib, ← mul_sub, vAlg]
    rw [hdiff]
    have hultra_sum : ∀ (T : Finset ℕ) (g : ℕ → AlgP p),
        (∀ j ∈ T, ‖g j‖ ≤ ‖vAlg - b‖) → ‖∑ j ∈ T, g j‖ ≤ ‖vAlg - b‖ := by
      intro T g hg
      induction T using Finset.induction_on with
      | empty => simp
      | insert k T hk ih =>
        rw [sum_insert hk]
        exact le_trans (algP_ultrametric p _ _)
          (max_le (hg k (mem_insert_self k T)) (ih (fun j hj => hg j (mem_insert_of_mem hj))))
    refine lt_of_le_of_lt (hultra_sum _ _ (fun j _ => ?_)) hpow_lt
    have hgs : vAlg ^ j - b ^ j = (∑ i ∈ range j, vAlg ^ i * b ^ (j - 1 - i)) * (vAlg - b) :=
      (geom_sum₂_mul vAlg b j).symm
    rw [norm_mul, algP_norm_extends p, hgs, norm_mul (∑ i ∈ range j, _)]
    calc
      ‖c j‖ * (‖∑ i ∈ range j, vAlg ^ i * b ^ (j - 1 - i)‖ * ‖vAlg - b‖)
          ≤ 1 * (1 * ‖vAlg - b‖) := by
        refine mul_le_mul (hc_norm j)
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (by positivity) zero_le_one
        have : ∀ (T : Finset ℕ), (∀ i ∈ T, ‖vAlg ^ i * b ^ (j - 1 - i)‖ ≤ 1) →
            ‖∑ i ∈ T, vAlg ^ i * b ^ (j - 1 - i)‖ ≤ 1 := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | insert k T hk ih =>
            rw [sum_insert hk]
            exact le_trans (algP_ultrametric p _ _)
              (max_le (hT k (mem_insert_self k T)) (ih (fun i hi => hT i (mem_insert_of_mem hi))))
        refine this (range j) (fun i _ => ?_)
        rw [norm_mul, norm_pow, norm_pow, hvnorm, hbnorm]
        simp
      _ = ‖vAlg - b‖ := by ring
  have hf_c0 : fLaur.raw.coeff 0 = 0 := by
    have : hahnNorm fLaur.raw < (2 : ℝ) ^ (-(0 : ℤ)) := by
      change ‖fLaur‖ < (2 : ℝ) ^ (-(0 : ℤ))
      simpa using hf_lt1
    exact hahn_coeff_zero_of_norm_lt this
  have hf_c0_eq : fLaur.raw.coeff 0 =
      ∑ j ∈ range (Q.natDegree + 1), (c j).raw.coeff 0 * (varBase p N) ^ j := by
    have hraw : fLaur.raw =
        ∑ j ∈ range (Q.natDegree + 1), (c j).raw * HahnSeries.C (varBase p N ^ j) := by
      change (laurToHahn (BaseField p)) fLaur = _
      simp only [fLaur, map_sum, map_mul, map_pow]
      exact sum_congr rfl (fun _ _ => rfl)
    rw [hraw, HahnSeries.coeff_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]
  let R : (baseSubfield p N)[X] :=
    ∑ j ∈ range (Q.natDegree + 1), C ⟨(c j).raw.coeff 0, hc_mem j 0⟩ * X ^ j
  have hR_coeff : ∀ j ∈ range (Q.natDegree + 1),
      R.coeff j = ⟨(c j).raw.coeff 0, hc_mem j 0⟩ := by
    intro j hj
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, sum_ite_eq,
      hj, if_true]
  have hR0 : R ≠ 0 := by
    intro h0
    have := congrArg Subtype.val (hR_coeff j₀ (mem_filter.mp hj₀S).1)
    rw [h0, Polynomial.coeff_zero] at this
    exact hcj₀ this.symm
  have hRev : (R.map (baseSubfield p N).subtype).eval (varBase p N) = 0 := by
    rw [← hf_c0, hf_c0_eq]
    simp only [R, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rfl
  exact polySubalg_transcendental p N R hR0 hRev

/-! ### Part 7: The field `F_p`, infinite imperfection, and universe lifting -/

private def sqExp (n : ℕ) : ℕ := (n + 1) ^ 2

private noncomputable def pWData (p : ℕ) [Fact p.Prime] : WData (ComplP p) where
  hultra := complP_ultrametric p
  A := complSubfield p
  hA_mono := complSubfield_mono p
  W := fun n => (2 : ℝ) ^ ((p + 1) * sqExp n)
  hW_one := fun _ => one_le_pow₀ one_le_two
  hW_mono := fun _ _ hmn =>
    pow_le_pow_right₀ one_le_two
      (Nat.mul_le_mul_left (p + 1) (Nat.pow_le_pow_left (Nat.add_le_add_right hmn 1) 2))

private abbrev FieldP (p : ℕ) [Fact p.Prime] : Type := WField (pWData p)

private instance fieldPCharP (p : ℕ) [Fact p.Prime] : CharP (FieldP p) p :=
  (RingHom.charP_iff (wFieldValHom (pWData p)) (fun _ _ => wField_ext) p).mpr inferInstance

private instance fieldPSeparableSpace (p : ℕ) [Fact p.Prime] :
    TopologicalSpace.SeparableSpace (FieldP p) := by
  have hcnt : Countable (wDenseSubfield (pWData p)) :=
    wDenseSubfield_countable (pWData p) (complSubfield_countable p)
  exact ⟨⟨(wDenseSubfield (pWData p) : Set (FieldP p)),
    Set.countable_coe_iff.mp hcnt, wDenseSubfield_dense (pWData p)⟩⟩

private instance fieldPPolishSpace (p : ℕ) [Fact p.Prime] : PolishSpace (FieldP p) :=
  inferInstance

private noncomputable def zTerm (p : ℕ) [Fact p.Prime] (m k : ℕ) : ComplP p :=
  if (Nat.unpair k).1 = m then elemV p k * (elemS p) ^ (p ^ 2 * sqExp k) else 0

private noncomputable def yTerm (p : ℕ) [Fact p.Prime] (m k : ℕ) : ComplP p :=
  if (Nat.unpair k).1 = m then elemU p k * (elemS p) ^ (p * sqExp k) else 0

private lemma norm_zTerm_le (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    ‖zTerm p m k‖ ≤ (1 / 2 : ℝ) ^ (p ^ 2 * sqExp k) := by
  simp only [zTerm]
  split_ifs
  · rw [norm_mul, norm_pow, elemV_norm, elemS_norm, one_mul]
  · rw [norm_zero]; positivity

private lemma norm_yTerm_le (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    ‖yTerm p m k‖ ≤ (1 / 2 : ℝ) ^ (p * sqExp k) := by
  simp only [yTerm]
  split_ifs
  · rw [norm_mul, norm_pow, elemU_norm, elemS_norm, one_mul]
  · rw [norm_zero]; positivity

private lemma yTerm_pow (p : ℕ) [hp : Fact p.Prime] (m k : ℕ) :
    (yTerm p m k) ^ p = zTerm p m k := by
  simp only [yTerm, zTerm]
  split_ifs
  · rw [mul_pow, elemU_pow, ← pow_mul]
    congr 2; ring
  · exact zero_pow hp.out.ne_zero

private lemma ultrametric_series_exists {C : Type*} [NormedField C] [CompleteSpace C]
    (hultra : ∀ x y : C, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (g : ℕ → C) (b : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k) (hb_anti : Antitone b)
    (hbt : Tendsto b atTop (nhds 0)) (hg : ∀ k, ‖g k‖ ≤ b k) :
    ∃ s : C, Tendsto (fun M => ∑ k ∈ range M, g k) atTop (nhds s) ∧
      ∀ N : ℕ, ‖s - ∑ k ∈ range N, g k‖ ≤ b N := by
  have hrange_bound : ∀ N M : ℕ, N ≤ M →
      ‖(∑ k ∈ range M, g k) - (∑ k ∈ range N, g k)‖ ≤ b N := by
    intro N M hNM
    induction hNM with
    | refl => rw [sub_self, norm_zero]; exact hb0 N
    | @step k hNk ih =>
      rw [sum_range_succ]
      have heq : (∑ i ∈ range k, g i + g k) - ∑ i ∈ range N, g i =
          (∑ i ∈ range k, g i - ∑ i ∈ range N, g i) + g k := by ring
      rw [heq]
      exact le_trans (hultra _ _) (max_le ih (le_trans (hg k) (hb_anti hNk)))
  have hcauchy : CauchySeq (fun M => ∑ k ∈ range M, g k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hbt ε hε
    refine ⟨N, fun j hj k hk => ?_⟩
    have hbN : b N < ε := by
      have := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 N)] at this
    rw [dist_eq_norm]
    have heq : (∑ i ∈ range j, g i) - (∑ i ∈ range k, g i) =
        ((∑ i ∈ range j, g i) - (∑ i ∈ range N, g i)) -
        ((∑ i ∈ range k, g i) - (∑ i ∈ range N, g i)) := by ring
    rw [heq, sub_eq_add_neg]
    refine lt_of_le_of_lt (hultra _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (hrange_bound N j hj) hbN
    · rw [norm_neg]; exact lt_of_le_of_lt (hrange_bound N k hk) hbN
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨s, hs, fun N => ?_⟩
  have ht : Tendsto (fun M => ‖(∑ k ∈ range M, g k) - ∑ k ∈ range N, g k‖) atTop
      (nhds ‖s - ∑ k ∈ range N, g k‖) :=
    (hs.sub_const _).norm
  exact le_of_tendsto ht (eventually_atTop.mpr ⟨N, fun M hM => hrange_bound N M hM⟩)

private lemma half_pow_tendsto (a : ℕ) (ha : 0 < a) :
    Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (a * sqExp k)) atTop (nhds 0) := by
  refine squeeze_zero (fun _ => by positivity) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
  refine pow_le_pow_of_le_one (by positivity) (by norm_num) ?_
  have h1 : k ≤ sqExp k := by
    rw [sqExp]
    nlinarith
  exact le_trans h1 (Nat.le_mul_of_pos_left _ ha)

private lemma exists_zC (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ∃ s : ComplP p, Tendsto (fun M => ∑ k ∈ range M, zTerm p m k) atTop (nhds s) ∧
      ∀ N : ℕ, ‖s - ∑ k ∈ range N, zTerm p m k‖ ≤ (1 / 2 : ℝ) ^ (p ^ 2 * sqExp N) :=
  ultrametric_series_exists (complP_ultrametric p) (zTerm p m)
    (fun k => (1 / 2 : ℝ) ^ (p ^ 2 * sqExp k)) (fun _ => by positivity)
    (fun _ _ hjk => pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hjk 1) 2)))
    (half_pow_tendsto (p ^ 2) (pow_pos hp.out.pos 2))
    (norm_zTerm_le p m)

private lemma exists_yC (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    ∃ s : ComplP p, Tendsto (fun M => ∑ k ∈ range M, yTerm p m k) atTop (nhds s) ∧
      ∀ N : ℕ, ‖s - ∑ k ∈ range N, yTerm p m k‖ ≤ (1 / 2 : ℝ) ^ (p * sqExp N) :=
  ultrametric_series_exists (complP_ultrametric p) (yTerm p m)
    (fun k => (1 / 2 : ℝ) ^ (p * sqExp k)) (fun _ => by positivity)
    (fun _ _ hjk => pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hjk 1) 2)))
    (half_pow_tendsto p hp.out.pos)
    (norm_yTerm_le p m)

private noncomputable def zC (p : ℕ) [Fact p.Prime] (m : ℕ) : ComplP p :=
  (exists_zC p m).choose

private noncomputable def yC (p : ℕ) [Fact p.Prime] (m : ℕ) : ComplP p :=
  (exists_yC p m).choose

private lemma yC_pow_eq_zC (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    (yC p m) ^ p = zC p m := by
  have hy := ((exists_yC p m).choose_spec.1).pow p
  have hz := (exists_zC p m).choose_spec.1
  have hsum : ∀ M : ℕ, (∑ k ∈ range M, yTerm p m k) ^ p = ∑ k ∈ range M, zTerm p m k := by
    intro M
    induction M with
    | zero => simp [zero_pow hp.out.ne_zero]
    | succ M ih => rw [sum_range_succ, add_pow_char, ih, yTerm_pow, sum_range_succ]
  simp_rw [hsum] at hy
  exact tendsto_nhds_unique hy hz

private lemma zC_mem_fieldP (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    wMem (pWData p).A (pWData p).W (zC p m) := by
  have hp2 : p + 1 + 1 ≤ p ^ 2 := by
    have := hp.out.two_le
    nlinarith
  refine squeeze_zero (g := fun n => (1 / 2 : ℝ) ^ sqExp n)
    (fun n => mul_nonneg ((pWData p).hW_nonneg n) (subDist_nonneg _ _))
    (fun N => ?_) (by simpa only [one_mul] using half_pow_tendsto 1 Nat.one_pos)
  have hpart : ∑ k ∈ range N, zTerm p m k ∈ complSubfield p N := by
    refine (complSubfield p N).sum_mem (fun k hk => ?_)
    simp only [zTerm]
    split_ifs
    · exact (complSubfield p N).mul_mem (elemV_mem p (mem_range.mp hk))
        ((complSubfield p N).pow_mem (elemS_mem p N) _)
    · exact (complSubfield p N).zero_mem
  have hd : subDist (complSubfield p N) (zC p m) ≤ (1 / 2 : ℝ) ^ (p ^ 2 * sqExp N) := by
    refine le_trans
      (subDist_le_norm_sub (complSubfield p N) (zC p m) ⟨_, hpart⟩)
      ((exists_zC p m).choose_spec.2 N)
  calc
    (2 : ℝ) ^ ((p + 1) * sqExp N) * subDist (complSubfield p N) (zC p m)
        ≤ (2 : ℝ) ^ ((p + 1) * sqExp N) * (1 / 2 : ℝ) ^ (p ^ 2 * sqExp N) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (2 : ℝ) ^ ((p + 1) * sqExp N) * (1 / 2 : ℝ) ^ ((p + 1 + 1) * sqExp N) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_of_le_one (by positivity) (by norm_num)
        (Nat.mul_le_mul_right (sqExp N) hp2)
    _ = (1 / 2 : ℝ) ^ sqExp N := by
      rw [show (p + 1 + 1) * sqExp N = (p + 1) * sqExp N + sqExp N by ring,
        pow_add, ← mul_assoc, ← mul_pow]
      norm_num

private noncomputable def zElem (p : ℕ) [Fact p.Prime] (m : ℕ) : FieldP p :=
  ⟨zC p m, zC_mem_fieldP p m⟩

/-- Infinite `F_p^p`-linear independence of `zElem p m` modulo `F_p^p`. -/
private lemma zElem_pIndep (p : ℕ) [hp : Fact p.Prime]
    (T : Finset ℕ) (c : ℕ → FieldP p) (c₀ : FieldP p)
    (hrel : (∑ m ∈ T, c m ^ p * zElem p m) = c₀ ^ p) :
    ∀ m ∈ T, c m = 0 := by
  intro m₀ hm₀
  by_contra hcm₀
  have hcm₀C : (c m₀).val ≠ 0 := fun h => hcm₀ (wField_ext h)
  set α : ℝ := ‖(c m₀).val‖
  have hαpos : 0 < α := norm_pos_iff.mpr hcm₀C
  have hlin : (∑ m ∈ T, (c m).val * yC p m) = c₀.val := by
    have hpow : (∑ m ∈ T, (c m).val * yC p m) ^ p = c₀.val ^ p := by
      have hsum_p : ∀ (S : Finset ℕ),
          (∑ m ∈ S, (c m).val * yC p m) ^ p = ∑ m ∈ S, (c m).val ^ p * (yC p m) ^ p := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [zero_pow hp.out.ne_zero]
        | insert a S ha ih =>
          rw [sum_insert ha, add_pow_char, mul_pow, ih, sum_insert ha]
      rw [hsum_p T]
      simp_rw [yC_pow_eq_zC]
      have hv := congrArg (wFieldValHom (pWData p)) hrel
      simp only [map_sum, map_mul, map_pow] at hv
      exact hv
    have h0 : ((∑ m ∈ T, (c m).val * yC p m) - c₀.val) ^ p = 0 := by
      rw [sub_pow_char, hpow, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff hp.out.ne_zero).mp h0)
  let B : ℝ := T.sup' ⟨m₀, hm₀⟩ (fun m => ‖(c m).val‖)
  have hBpos : 0 < B := lt_of_lt_of_le hαpos (le_sup' (fun m => ‖(c m).val‖) hm₀)
  have hc_tend : ∀ m ∈ T, ∀ᶠ N in atTop,
      (pWData p).W N * subDist (complSubfield p N) (c m).val < α / 4 := by
    intro m _
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (c m).prop (α / 4) (by positivity)
    exact eventually_atTop.mpr ⟨N₀, fun N hN => by
      have h := hN₀ N hN
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg ((pWData p).hW_nonneg N) (subDist_nonneg _ _))] at h⟩
  have hcall : ∀ᶠ N in atTop, ∀ m ∈ T,
        (pWData p).W N * subDist (complSubfield p N) (c m).val < α / 4 := by
      have haux : ∀ S : Finset ℕ, S ⊆ T → ∀ᶠ N in atTop, ∀ m ∈ S,
          (pWData p).W N * subDist (complSubfield p N) (c m).val < α / 4 := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => exact Eventually.of_forall (fun _ _ h => False.elim (notMem_empty _ h))
        | insert a S ha ih =>
          refine ((hc_tend a (hS (mem_insert_self a S))).and
            (ih (Subset.trans (subset_insert a S) hS))).mono (fun N ⟨h1, h2⟩ m hm => ?_)
          rcases mem_insert.mp hm with rfl | hm'
          · exact h1
          · exact h2 m hm'
      exact haux T Subset.rfl
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hcall
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp c₀.prop α hαpos
  obtain ⟨N₃, hN₃⟩ := exists_pow_lt_of_lt_one (div_pos hαpos (mul_pos zero_lt_two hBpos))
    (by norm_num : (1 / 2 : ℝ) < 1)
  let k : ℕ := max (max N₁ N₂) N₃
  let N : ℕ := Nat.pair m₀ k
  have hkN : k ≤ N := Nat.right_le_pair m₀ k
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hkN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkN
  have hN3 : N₃ ≤ N := le_trans (le_max_right _ _) hkN
  have hunp : (Nat.unpair N).1 = m₀ := by rw [Nat.unpair_pair]
  let part : ℕ → ComplP p := fun m => ∑ j ∈ range N, yTerm p m j
  have hpart_mem : ∀ m, part m ∈ complSubfield p N := fun m => by
    refine (complSubfield p N).sum_mem (fun j hj => ?_)
    simp only [yTerm]
    split_ifs
    · exact (complSubfield p N).mul_mem
        (complSubfield_mono p (Nat.succ_le_of_lt (mem_range.mp hj)) (elemU_mem p j))
        ((complSubfield p N).pow_mem (elemS_mem p N) _)
    · exact (complSubfield p N).zero_mem
  have hpart_norm : ∀ m, ‖part m‖ ≤ 1 := by
    intro m
    have haux : ∀ (S : Finset ℕ), ‖∑ j ∈ S, yTerm p m j‖ ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih =>
        rw [sum_insert hj]
        refine le_trans (complP_ultrametric p _ _) (max_le ?_ ih)
        exact le_trans (norm_yTerm_le p m j) (pow_le_one₀ (by positivity) (by norm_num))
    exact haux (range N)
  let tail : ℕ → ComplP p := fun m => yC p m - ∑ j ∈ range (N + 1), yTerm p m j
  have hsplit : c₀.val = (∑ m ∈ T, (c m).val * part m) +
      (c m₀).val * (elemU p N * (elemS p) ^ (p * sqExp N)) +
      (∑ m ∈ T, (c m).val * tail m) := by
    rw [← hlin]
    have hterm : ∀ m ∈ T, yC p m = part m + yTerm p m N + tail m := by
      intro m _
      simp only [part, tail, sum_range_succ]; ring
    have hmid : ∑ m ∈ T, (c m).val * yTerm p m N =
        (c m₀).val * (elemU p N * (elemS p) ^ (p * sqExp N)) := by
      simp only [yTerm, hunp, mul_ite, mul_zero]
      rw [sum_eq_single m₀ (fun m _ hm => if_neg (Ne.symm hm))
        (fun h => False.elim (h hm₀)), if_pos rfl]
    calc
      ∑ m ∈ T, (c m).val * yC p m
          = ∑ m ∈ T, ((c m).val * part m + (c m).val * yTerm p m N + (c m).val * tail m) :=
        sum_congr rfl (fun m hm => by rw [hterm m hm]; ring)
      _ = (∑ m ∈ T, (c m).val * part m) + (∑ m ∈ T, (c m).val * yTerm p m N) +
          (∑ m ∈ T, (c m).val * tail m) := by simp only [sum_add_distrib]
      _ = _ := by rw [hmid]
  set σ : ℝ := (1 / 2 : ℝ) ^ (p * sqExp N)
  have hσpos : 0 < σ := by positivity
  have hWσ : (1 : ℝ) / (pWData p).W N ≤ σ := by
    change 1 / (2 : ℝ) ^ ((p + 1) * sqExp N) ≤ (1 / 2 : ℝ) ^ (p * sqExp N)
    rw [← one_div_pow]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.le_succ p))
  have hd_g : subDist (complSubfield p N) (∑ m ∈ T, (c m).val * part m) < α * σ := by
    have hle : ∀ (S : Finset ℕ), S ⊆ T →
        subDist (complSubfield p N) (∑ m ∈ S, (c m).val * part m) ≤ (α / 4) * σ := by
      intro S hST
      induction S using Finset.induction_on with
      | empty =>
        rw [sum_empty, subDist_of_mem _ (complSubfield p N).zero_mem]
        positivity
      | insert m S hm ih =>
        rw [sum_insert hm]
        refine le_trans (subDist_add_le (complP_ultrametric p) _ _ _)
          (max_le ?_ (ih (Subset.trans (subset_insert m S) hST)))
        rw [subDist_mul_mem (complSubfield p N) (c m).val (hpart_mem m)]
        have hcm : subDist (complSubfield p N) (c m).val < (α / 4) * (1 / (pWData p).W N) := by
          have h := hN₁ N hN1 m (hST (mem_insert_self m S))
          have hWpos : 0 < (pWData p).W N := lt_of_lt_of_le zero_lt_one ((pWData p).hW_one N)
          rw [mul_one_div, lt_div_iff₀' hWpos]
          exact h
        calc
          subDist (complSubfield p N) (c m).val * ‖part m‖
              ≤ subDist (complSubfield p N) (c m).val * 1 :=
            mul_le_mul_of_nonneg_left (hpart_norm m) (subDist_nonneg _ _)
          _ ≤ (α / 4) * (1 / (pWData p).W N) := by linarith
          _ ≤ (α / 4) * σ := mul_le_mul_of_nonneg_left hWσ (by positivity)
    exact lt_of_le_of_lt (hle T Subset.rfl) (by nlinarith)
  have hd_tail : subDist (complSubfield p N) (∑ m ∈ T, (c m).val * tail m) < α * σ := by
    refine lt_of_le_of_lt (subDist_le_norm _ _) ?_
    have hgap : p * sqExp (N + 1) = p * sqExp N + p * (2 * N + 3) := by
      simp only [sqExp]; ring
    have hexp_ge : N₃ ≤ p * (2 * N + 3) := by
      have hp2 := hp.out.two_le
      nlinarith
    have hpow_lt : (1 / 2 : ℝ) ^ (p * (2 * N + 3)) < α / (2 * B) :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp_ge) hN₃
    have hle : ∀ (S : Finset ℕ), S ⊆ T →
        ‖∑ m ∈ S, (c m).val * tail m‖ ≤ B * (σ * (1 / 2 : ℝ) ^ (p * (2 * N + 3))) := by
      intro S hST
      induction S using Finset.induction_on with
      | empty => rw [sum_empty, norm_zero]; positivity
      | insert m S hm ih =>
        rw [sum_insert hm]
        refine le_trans (complP_ultrametric p _ _)
          (max_le ?_ (ih (Subset.trans (subset_insert m S) hST)))
        rw [norm_mul]
        refine mul_le_mul (le_sup' (fun i => ‖(c i).1‖) (hST (mem_insert_self m S))) ?_
          (norm_nonneg _) (le_of_lt hBpos)
        have ht := (exists_yC p m).choose_spec.2 (N + 1)
        rwa [hgap, pow_add] at ht
    refine lt_of_le_of_lt (hle T Subset.rfl) ?_
    calc
      B * (σ * (1 / 2 : ℝ) ^ (p * (2 * N + 3)))
          < B * (σ * (α / (2 * B))) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hpow_lt hσpos) hBpos
      _ = (α / 2) * σ := by field_simp
      _ < α * σ := by nlinarith
  have hd_mid : α * σ ≤
      subDist (complSubfield p N) ((c m₀).val * (elemU p N * (elemS p) ^ (p * sqExp N))) := by
    have hcm : subDist (complSubfield p N) (c m₀).val < (α / 4) * σ := by
      have h := hN₁ N hN1 m₀ hm₀
      have hWpos : 0 < (pWData p).W N := lt_of_lt_of_le zero_lt_one ((pWData p).hW_one N)
      have h1 : subDist (complSubfield p N) (c m₀).val < (α / 4) * (1 / (pWData p).W N) := by
        rw [mul_one_div, lt_div_iff₀' hWpos]; exact h
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hWσ (by positivity))
    obtain ⟨a, ha⟩ := exists_lt_subDist_add (complSubfield p N) (c m₀).val
      (sub_pos.mpr hcm)
    rw [add_sub_cancel] at ha
    have hσ1 : σ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have ha_lt_α : ‖(c m₀).val - (a : ComplP p)‖ < α := lt_of_lt_of_le ha (by nlinarith)
    have hanorm : ‖(a : ComplP p)‖ = α :=
      norm_eq_of_norm_sub_lt (complP_ultrametric p) ha_lt_α
    have ha_ne : (a : ComplP p) ≠ 0 := norm_ne_zero_iff.mp (hanorm.symm ▸ ne_of_gt hαpos)
    have hmain : subDist (complSubfield p N)
        ((a : ComplP p) * (elemU p N * (elemS p) ^ (p * sqExp N))) = α * σ := by
      have heq : (a : ComplP p) * (elemU p N * (elemS p) ^ (p * sqExp N)) =
          elemU p N * ((a : ComplP p) * (elemS p) ^ (p * sqExp N)) := by ring
      rw [heq, subDist_mul_mem (complSubfield p N) (elemU p N)
        ((complSubfield p N).mul_mem a.2 ((complSubfield p N).pow_mem (elemS_mem p N) _)),
        subDist_elemU, one_mul, norm_mul, hanorm, norm_pow, elemS_norm]
    have herr : subDist (complSubfield p N)
        (((c m₀).val - (a : ComplP p)) * (elemU p N * (elemS p) ^ (p * sqExp N))) < α * σ := by
      refine lt_of_le_of_lt (subDist_le_norm _ _) ?_
      rw [norm_mul, norm_mul, elemU_norm, one_mul, norm_pow, elemS_norm]
      have : ‖(c m₀).val - (a : ComplP p)‖ < α := ha_lt_α
      exact mul_lt_mul_of_pos_right this hσpos
    by_contra hlt
    have hsum : (a : ComplP p) * (elemU p N * (elemS p) ^ (p * sqExp N)) =
        (c m₀).val * (elemU p N * (elemS p) ^ (p * sqExp N)) -
        ((c m₀).val - (a : ComplP p)) * (elemU p N * (elemS p) ^ (p * sqExp N)) := by ring
    have h1 := subDist_sub_le (complP_ultrametric p) (complSubfield p N)
      ((c m₀).val * (elemU p N * (elemS p) ^ (p * sqExp N)))
      (((c m₀).val - (a : ComplP p)) * (elemU p N * (elemS p) ^ (p * sqExp N)))
    rw [← hsum, hmain] at h1
    exact not_lt_of_ge h1 (max_lt (lt_of_not_ge hlt) herr)
  have hd_c₀ : α * σ ≤ subDist (complSubfield p N) c₀.val := by
    by_contra hlt
    have heq : (c m₀).val * (elemU p N * (elemS p) ^ (p * sqExp N)) =
        (c₀.val - ∑ m ∈ T, (c m).val * part m) - ∑ m ∈ T, (c m).val * tail m := by
      rw [hsplit]; ring
    have h1 := subDist_sub_le (complP_ultrametric p) (complSubfield p N)
      (c₀.val - ∑ m ∈ T, (c m).val * part m) (∑ m ∈ T, (c m).val * tail m)
    have h2 := subDist_sub_le (complP_ultrametric p) (complSubfield p N)
      c₀.val (∑ m ∈ T, (c m).val * part m)
    rw [← heq] at h1
    exact not_lt_of_ge (le_trans hd_mid h1)
      (max_lt (lt_of_le_of_lt h2 (max_lt (lt_of_not_ge hlt) hd_g)) hd_tail)
  have hWc₀ : α ≤ (pWData p).W N * subDist (complSubfield p N) c₀.val := by
    calc
      α ≤ α * (2 : ℝ) ^ sqExp N :=
        le_mul_of_one_le_right (le_of_lt hαpos) (one_le_pow₀ one_le_two)
      _ = (pWData p).W N * (α * σ) := by
        change α * (2 : ℝ) ^ sqExp N =
          (2 : ℝ) ^ ((p + 1) * sqExp N) * (α * (1 / 2 : ℝ) ^ (p * sqExp N))
        rw [show (p + 1) * sqExp N = p * sqExp N + sqExp N by ring, pow_add]
        have : (2 : ℝ) ^ (p * sqExp N) * (1 / 2 : ℝ) ^ (p * sqExp N) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          α * (2 : ℝ) ^ sqExp N =
              α * (2 : ℝ) ^ sqExp N * ((2 : ℝ) ^ (p * sqExp N) * (1 / 2 : ℝ) ^ (p * sqExp N)) := by
            rw [this, mul_one]
          _ = _ := by ring
      _ ≤ (pWData p).W N * subDist (complSubfield p N) c₀.val :=
        mul_le_mul_of_nonneg_left hd_c₀ ((pWData p).hW_nonneg N)
  have hlt := hN₂ N hN2
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg ((pWData p).hW_nonneg N) (subDist_nonneg _ _))] at hlt
  exact not_lt_of_ge hWc₀ hlt

private lemma zElem_no_pth_root (p : ℕ) [Fact p.Prime] (m : ℕ) (y : FieldP p) :
    y ^ p ≠ zElem p m := by
  intro hy
  have hrel : (∑ i ∈ ({m} : Finset ℕ),
      (fun _ : ℕ => (1 : FieldP p)) i ^ p * zElem p i) = y ^ p := by
    simp [hy]
  exact one_ne_zero (zElem_pIndep p {m} (fun _ => 1) y hrel m (mem_singleton_self m))

private lemma Xp_sub_C_irreducible {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    {z : K} (hz : ∀ y : K, y ^ p ≠ z) :
    Irreducible (X ^ p - C z : K[X]) := by
  have hmon : (X ^ p - C z : K[X]).Monic := Polynomial.monic_X_pow_sub_C z hp.out.ne_zero
  have hdeg : (X ^ p - C z : K[X]).natDegree = p :=
    Polynomial.natDegree_X_pow_sub_C (n := p) (r := z)
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    exact hp.out.ne_zero (hdeg ▸ this)
  · by_contra hnot
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hmon.ne_zero)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hmon.ne_zero)
    have had : 0 < a.natDegree := by
      by_contra h0
      have hu : IsUnit a := Polynomial.isUnit_iff.mpr
        ⟨a.coeff 0, by
          have := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
          exact ⟨Ne.isUnit (fun h => ha0 (this.trans (by simp [h]))), this.symm⟩⟩
      exact hnot (Or.inl hu)
    have hbd : 0 < b.natDegree := by
      by_contra h0
      have hu : IsUnit b := Polynomial.isUnit_iff.mpr
        ⟨b.coeff 0, by
          have := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
          exact ⟨Ne.isUnit (fun h => hb0 (this.trans (by simp [h]))), this.symm⟩⟩
      exact hnot (Or.inr hu)
    have hsum : a.natDegree + b.natDegree = p := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    have hak_lt : a.natDegree < p := by omega
    let L := AlgebraicClosure K
    let ι : K →+* L := algebraMap K L
    have : CharP L p := charP_of_injective_algebraMap ι.injective p
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (X ^ p - C (ι z) : L[X]) (by
      rw [Polynomial.degree_X_pow_sub_C hp.out.pos]
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hyp : y ^ p = ι z := sub_eq_zero.mp (by simpa using hy)
    let a₁ : K[X] := C a.leadingCoeff⁻¹ * a
    have ha₁m : a₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0)]
    have ha₁d : a₁.natDegree = a.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha0))
    have hdvd : a₁.map ι ∣ (X - C y : L[X]) ^ p := by
      have hfac : (X ^ p - C z : K[X]).map ι = (X - C y : L[X]) ^ p := by
        rw [sub_pow_char, ← Polynomial.C_pow, hyp, Polynomial.map_sub, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C]
      rw [← hfac, hab]
      refine ⟨C (ι a.leadingCoeff) * b.map ι, ?_⟩
      have ha_eq : a₁.map ι * C (ι a.leadingCoeff) = a.map ι := by
        simp only [a₁, Polynomial.map_mul, Polynomial.map_C]
        rw [mul_comm, ← mul_assoc, ← C_mul, ← map_mul,
          mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr ha0), map_one, C_1, one_mul]
      rw [← mul_assoc, ha_eq, ← Polynomial.map_mul]
    have hirr : Irreducible (X - C y : L[X]) := Polynomial.irreducible_X_sub_C y
    obtain ⟨k, -, hassoc⟩ := (dvd_prime_pow hirr.prime p).mp hdvd
    have heq : a₁.map ι = (X - C y : L[X]) ^ k :=
      Polynomial.eq_of_monic_of_associated (ha₁m.map ι) ((Polynomial.monic_X_sub_C y).pow k) hassoc
    have hk : k = a.natDegree := by
      have := congrArg Polynomial.natDegree heq
      rw [ha₁m.natDegree_map, ha₁d, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
        mul_one] at this
      exact this.symm
    have hcoeff : (a₁.map ι).coeff (k - 1) = -(k : L) * y := by
      have hkpos : 0 < k := hk ▸ had
      have h1 : (X - C y : L[X]) ^ k = (X + C (-y)) ^ k := by rw [C_neg, sub_eq_add_neg]
      rw [heq, h1, add_pow, Polynomial.finsetSum_coeff]
      have hterm : ∀ i ∈ range (k + 1),
          (X ^ i * C (-y) ^ (k - i) * (Nat.choose k i : L[X])).coeff (k - 1) =
            if i = k - 1 then (-y) ^ (k - i) * (Nat.choose k i : L) else 0 := by
        intro i _
        rw [← C_pow, Polynomial.coeff_mul_natCast, mul_comm (X ^ i), Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hi : i = k - 1
        · rw [if_pos hi.symm, if_pos hi, mul_one]
        · rw [if_neg (Ne.symm hi), if_neg hi, mul_zero, zero_mul]
      rw [sum_congr rfl hterm, sum_eq_single (k - 1)
        (fun i _ hi => if_neg hi)
        (fun h => False.elim (h (mem_range.mpr (by omega)))), if_pos rfl]
      have hsubk : k - (k - 1) = 1 := by omega
      have hch : Nat.choose k (k - 1) = k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hkpos)
        simp
      rw [hsubk, hch, pow_one]
      ring
    rw [Polynomial.coeff_map] at hcoeff
    have hkne : (k : K) ≠ 0 := by
      intro h0
      have hdvd_k : p ∣ k := (CharP.cast_eq_zero_iff K p k).mp h0
      exact Nat.not_lt_of_ge (Nat.le_of_dvd (hk ▸ had) hdvd_k) (hk ▸ hak_lt)
    let y₀ : K := -((k : K)⁻¹ * a₁.coeff (k - 1))
    have hy₀ : ι y₀ = y := by
      have hkL : (k : L) ≠ 0 := fun h => hkne (ι.injective (by simpa using h))
      simp only [y₀, map_neg, map_mul, map_inv₀, map_natCast]
      rw [hcoeff, neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hkL, one_mul]
    exact hz y₀ (ι.injective (by rw [map_pow, hy₀, hyp]))

private lemma fieldP_not_isAlgClosed (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsAlgClosed (FieldP p) := by
  intro halg
  obtain ⟨y, hy⟩ := @IsAlgClosed.exists_root (FieldP p) _ halg (X ^ p - C (zElem p 0)) (by
    rw [Polynomial.degree_X_pow_sub_C hp.out.pos]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero)
  exact zElem_no_pth_root p 0 y (sub_eq_zero.mp (by simpa using hy))

private lemma fieldP_not_perfect (p : ℕ) [hp : Fact p.Prime] :
    ¬ PerfectField (FieldP p) := by
  intro hperf
  have hirr := Xp_sub_C_irreducible p (zElem_no_pth_root p 0)
  have hsep : (X ^ p - C (zElem p 0) : (FieldP p)[X]).Separable :=
    PerfectField.separable_of_irreducible hirr
  have hder : Polynomial.derivative (X ^ p - C (zElem p 0) : (FieldP p)[X]) = 0 := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
      CharP.cast_eq_zero, C_0, zero_mul]
  obtain ⟨u, v, huv⟩ := hsep
  rw [hder, mul_zero, add_zero] at huv
  have hu : IsUnit (X ^ p - C (zElem p 0) : (FieldP p)[X]) := isUnit_iff_exists_inv'.mpr ⟨u, huv⟩
  exact hirr.not_isUnit hu

private lemma fieldP_frobenius_dense (p : ℕ) [hp : Fact p.Prime] :
    Dense (((frobenius (FieldP p) p).range : Subring (FieldP p)) : Set (FieldP p)) := by
  have halg : IsAlgClosed (wDenseSubfield (pWData p)) :=
    wDenseSubfield_isAlgClosed (pWData p) (complSubfield_isAlgClosed p)
  refine (wDenseSubfield_dense (pWData p)).mono ?_
  intro x hx
  let x₁ : wDenseSubfield (pWData p) := ⟨x, hx⟩
  obtain ⟨y₁, hy₁⟩ := @IsAlgClosed.exists_root _ _ halg (X ^ p - C x₁) (by
    rw [Polynomial.degree_X_pow_sub_C hp.out.pos]
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨y₁.1, ?_⟩
  rw [frobenius_def]
  have := congrArg Subtype.val hy₁
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ZeroMemClass.coe_zero] at this
  exact sub_eq_zero.mp this

private lemma fieldP_frobenius_ne_top (p : ℕ) [Fact p.Prime] :
    (frobenius (FieldP p) p).range ≠ ⊤ := by
  intro htop
  have hmem : zElem p 0 ∈ (frobenius (FieldP p) p).range := htop ▸ Subring.mem_top _
  obtain ⟨y, hy⟩ := hmem
  exact zElem_no_pth_root p 0 y hy

private noncomputable def sElem (p : ℕ) [Fact p.Prime] : FieldP p :=
  ⟨elemS p, mem_wField_of_mem_A (pWData p) 0 (elemS_mem p 0)⟩

private lemma sElem_ne_zero (p : ℕ) [Fact p.Prime] : sElem p ≠ 0 := by
  intro h
  have := congrArg (fun x : FieldP p => ‖x.val‖) h
  change ‖elemS p‖ = ‖(0 : ComplP p)‖ at this
  rw [elemS_norm, norm_zero] at this
  norm_num at this

private lemma sElem_pow_tendsto (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => (sElem p) ^ n) atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have heq : (fun n : ℕ => ‖(sElem p) ^ n‖) = (fun n : ℕ => (1 / 2 : ℝ) ^ n) := by
    funext n
    change wNorm (pWData p).A (pWData p).W ((elemS p) ^ n) = (1 / 2 : ℝ) ^ n
    rw [wNorm_of_mem_all (pWData p).A (pWData p).W
      (fun k => (complSubfield p k).pow_mem (elemS_mem p k) n), norm_pow, elemS_norm]
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

/-! ### Universe lifting without deprecated lemmas -/

universe u v

private structure Lift.{w} (α : Type) : Type w where
  down : α

private lemma lift_ext.{w} {α : Type} {x y : Lift.{w} α} (h : x.down = y.down) : x = y := by
  cases x; cases y; exact congrArg Lift.mk h

private def liftEquiv.{w} (α : Type) : Lift.{w} α ≃ α where
  toFun := Lift.down
  invFun := Lift.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private noncomputable instance liftField.{w} (K : Type) [Field K] : Field (Lift.{w} K) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.down + y.down⟩
  neg x := ⟨-x.down⟩
  sub x y := ⟨x.down - y.down⟩
  mul x y := ⟨x.down * y.down⟩
  inv x := ⟨x.down⁻¹⟩
  div x y := ⟨x.down / y.down⟩
  nsmul n x := ⟨n • x.down⟩
  zsmul n x := ⟨n • x.down⟩
  npow n x := ⟨x.down ^ n⟩
  zpow n x := ⟨x.down ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  nnratCast q := ⟨q⟩
  ratCast q := ⟨q⟩
  nnqsmul q x := ⟨q • x.down⟩
  qsmul q x := ⟨q • x.down⟩
  add_assoc _ _ _ := lift_ext (add_assoc _ _ _)
  zero_add _ := lift_ext (zero_add _)
  add_zero _ := lift_ext (add_zero _)
  nsmul_zero _ := lift_ext (zero_nsmul _)
  nsmul_succ n x := lift_ext (succ_nsmul x.down n)
  add_comm _ _ := lift_ext (add_comm _ _)
  neg_add_cancel _ := lift_ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := lift_ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := lift_ext (zero_zsmul _)
  zsmul_succ' n x := lift_ext (SubNegMonoid.zsmul_succ' n x.down)
  zsmul_neg' n x := lift_ext (SubNegMonoid.zsmul_neg' n x.down)
  left_distrib _ _ _ := lift_ext (left_distrib _ _ _)
  right_distrib _ _ _ := lift_ext (right_distrib _ _ _)
  zero_mul _ := lift_ext (zero_mul _)
  mul_zero _ := lift_ext (mul_zero _)
  mul_assoc _ _ _ := lift_ext (mul_assoc _ _ _)
  one_mul _ := lift_ext (one_mul _)
  mul_one _ := lift_ext (mul_one _)
  npow_zero _ := lift_ext (pow_zero _)
  npow_succ n x := lift_ext (pow_succ x.down n)
  natCast_zero := lift_ext Nat.cast_zero
  natCast_succ n := lift_ext (Nat.cast_succ n)
  intCast_ofNat n := lift_ext (Int.cast_natCast n)
  intCast_negSucc n := lift_ext (Int.cast_negSucc n)
  mul_comm _ _ := lift_ext (mul_comm _ _)
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg Lift.down h)⟩
  mul_inv_cancel x hx := lift_ext (mul_inv_cancel₀ (fun h => hx (lift_ext h)))
  inv_zero := lift_ext inv_zero
  div_eq_mul_inv _ _ := lift_ext (div_eq_mul_inv _ _)
  zpow_zero' _ := lift_ext (zpow_zero _)
  zpow_succ' n x := lift_ext (by
    change x.down ^ ((n.succ : ℕ) : ℤ) = x.down ^ (n : ℤ) * x.down
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zpow_neg' n x := lift_ext (by
    change x.down ^ Int.negSucc n = (x.down ^ ((n + 1 : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])
  nnratCast_def q := lift_ext (NNRat.cast_def q)
  ratCast_def q := lift_ext (Rat.cast_def q)
  nnqsmul_def q x := lift_ext (NNRat.smul_def q x.down)
  qsmul_def q x := lift_ext (Rat.smul_def q x.down)

private def liftRingEquiv.{w} (K : Type) [Field K] : Lift.{w} K ≃+* K where
  toFun := Lift.down
  invFun := Lift.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private noncomputable instance liftMetricSpace.{w} (K : Type) [MetricSpace K] :
    MetricSpace (Lift.{w} K) where
  dist x y := dist x.down y.down
  dist_self x := dist_self x.down
  dist_comm x y := dist_comm x.down y.down
  dist_triangle x y z := dist_triangle x.down y.down z.down
  edist_dist x y := edist_dist x.down y.down
  eq_of_dist_eq_zero h := lift_ext (eq_of_dist_eq_zero h)

private instance liftCompleteSpace.{w} (K : Type) [MetricSpace K] [CompleteSpace K] :
    CompleteSpace (Lift.{w} K) := by
  refine Metric.complete_of_cauchySeq_tendsto (fun u hu => ?_)
  have hd : CauchySeq (fun n => (u n).down) :=
    Metric.cauchySeq_iff.mpr (fun ε hε => Metric.cauchySeq_iff.mp hu ε hε)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hd
  exact ⟨⟨x⟩, Metric.tendsto_atTop.mpr (fun ε hε => Metric.tendsto_atTop.mp hx ε hε)⟩

private instance liftTopDivRing.{w} (K : Type) [Field K] [MetricSpace K]
    [IsTopologicalDivisionRing K] :
    IsTopologicalDivisionRing (Lift.{w} K) :=
  let cUp : Continuous (Lift.mk : K → Lift.{w} K) :=
    Metric.continuous_iff.mpr (fun _ ε hε => ⟨ε, hε, fun _ h => h⟩)
  let cDn : Continuous (Lift.down : Lift.{w} K → K) :=
    Metric.continuous_iff.mpr (fun _ ε hε => ⟨ε, hε, fun _ h => h⟩)
  { continuous_add := cUp.comp ((cDn.comp continuous_fst).add (cDn.comp continuous_snd))
    continuous_mul := cUp.comp ((cDn.comp continuous_fst).mul (cDn.comp continuous_snd))
    continuous_neg := cUp.comp (cDn.neg)
    continuousAt_inv₀ := fun x hx => by
      have hxd : x.down ≠ 0 := fun h => hx (lift_ext h)
      have hc : ContinuousAt Inv.inv x.down := continuousAt_inv₀ hxd
      rw [Metric.continuousAt_iff] at hc ⊢
      exact fun ε hε => let ⟨δ, hδ, h⟩ := hc ε hε; ⟨δ, hδ, fun _ hxy => h hxy⟩ }

private instance liftPolishSpace.{w} (K : Type) [MetricSpace K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] :
    PolishSpace (Lift.{w} K) := by
  have hsep : TopologicalSpace.SeparableSpace (Lift.{w} K) := by
    obtain ⟨⟨S, hSc, hSd⟩⟩ := ‹TopologicalSpace.SeparableSpace K›
    refine ⟨⟨Lift.mk '' S, hSc.image _, ?_⟩⟩
    rw [Metric.dense_iff] at hSd ⊢
    intro x ε hε
    obtain ⟨y, hy1, hy2⟩ := hSd x.down ε hε
    exact ⟨⟨y⟩, hy1, ⟨y, hy2, rfl⟩⟩
  infer_instance

private lemma liftCharP.{w} (K : Type) [Field K] (p : ℕ) [CharP K p] :
    CharP (Lift.{w} K) p :=
  (RingHom.charP_iff (liftRingEquiv.{w} K).toRingHom (liftRingEquiv.{w} K).injective p).mpr
    inferInstance

private lemma liftIsSepClosed.{w} (K : Type) [Field K] (h : IsSepClosed K) :
    IsSepClosed (Lift.{w} K) := by
  refine ⟨fun P hPsep => ?_⟩
  let e := liftRingEquiv.{w} K
  have hsp : (P.map e.toRingHom).Splits := @IsSepClosed.splits_of_separable K _ h _ hPsep.map
  have hsp' : ((P.map e.toRingHom).map e.symm.toRingHom).Splits := hsp.map e.symm.toRingHom
  have heq : (P.map e.toRingHom).map e.symm.toRingHom = P := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id (p := P)
    ext x; exact e.symm_apply_apply x
  rwa [heq] at hsp'

end Helpers

/-! ### Main exported theorems -/

/-- For every prime `p` and every universe `u`, there exists a Polish, complete, unital,
non-archimedean submultiplicatively normed topological field `F : Type u` of characteristic `p`
with a nonzero topologically nilpotent element `s` and a countable, algebraically closed,
topologically dense subfield `F₁`, such that `F` is separably closed yet imperfect (hence not
algebraically closed), has a proper dense `p`-th power subfield, and possesses an infinite
family of elements `z m` whose `p`-th-root polynomials `X ^ p - C (z m)` are irreducible with
no roots in `F` and which are linearly independent modulo `p`-th powers over the `p`-th power
subfield. -/
theorem exists_polish_normed_counterexample.{u} (p : ℕ) [Fact p.Prime] :
    ∃ (F : Type u) (_ : Field F) (_ : CharP F p) (_ : MetricSpace F)
      (_ : CompleteSpace F) (_ : PolishSpace F) (_ : IsTopologicalDivisionRing F)
      (F₁ : Subfield F) (z : ℕ → F) (s : F),
      (∀ x y w : F, dist (x + w) (y + w) = dist x y) ∧
      (∀ x y : F, dist (x + y) 0 ≤ max (dist x 0) (dist y 0)) ∧
      (∀ x y : F, dist (x * y) 0 ≤ dist x 0 * dist y 0) ∧
      dist (1 : F) 0 = 1 ∧
      s ≠ 0 ∧ Filter.Tendsto (fun n : ℕ => s ^ n) Filter.atTop (nhds 0) ∧
      Countable F₁ ∧ IsAlgClosed F₁ ∧ Dense (F₁ : Set F) ∧
      IsSepClosed F ∧
      ¬ PerfectField F ∧
      ¬ IsAlgClosed F ∧
      Dense (((frobenius F p).range : Subring F) : Set F) ∧
      (frobenius F p).range ≠ ⊤ ∧
      (∀ m : ℕ, Irreducible (Polynomial.X ^ p - Polynomial.C (z m))) ∧
      (∀ m : ℕ, ∀ y : F, y ^ p ≠ z m) ∧
      (∀ (T : Finset ℕ) (c : ℕ → F) (c₀ : F),
        (∑ m ∈ T, c m ^ p * z m) = c₀ ^ p → ∀ m ∈ T, c m = 0) := by
  let F := Lift.{u} (FieldP p)
  let e := liftRingEquiv.{u} (FieldP p)
  have hchar : CharP F p := liftCharP.{u} (FieldP p) p
  let F₁ : Subfield F := (wDenseSubfield (pWData p)).map e.symm.toRingHom
  let z : ℕ → F := fun m => ⟨zElem p m⟩
  let s : F := ⟨sElem p⟩
  let fF₁ : wDenseSubfield (pWData p) →+* F₁ :=
    { toFun := fun a => ⟨e.symm a.1, ⟨a.1, a.2, rfl⟩⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  have hF₁_equiv : wDenseSubfield (pWData p) ≃+* F₁ :=
    RingEquiv.ofBijective fF₁
      ⟨fun _ _ h => Subtype.ext (e.symm.injective (congrArg Subtype.val h)),
       fun y => by obtain ⟨a, ha, hya⟩ := y.2; exact ⟨⟨a, ha⟩, Subtype.ext hya⟩⟩
  have hno_root : ∀ m : ℕ, ∀ y : F, y ^ p ≠ z m :=
    fun m y hy => zElem_no_pth_root p m y.down (congrArg Lift.down hy)
  have hirr : ∀ m : ℕ, Irreducible (Polynomial.X ^ p - Polynomial.C (z m)) :=
    fun m => @Xp_sub_C_irreducible F _ p _ hchar (z m) (hno_root m)
  refine ⟨F, inferInstance, hchar, inferInstance, inferInstance, inferInstance, inferInstance,
    F₁, z, s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hirr, hno_root, ?_⟩
  · exact fun x y w => dist_add_right x.down y.down w.down
  · intro x y
    change dist (x.down + y.down) 0 ≤ max (dist x.down 0) (dist y.down 0)
    simpa only [dist_zero_right] using wField_ultrametric (pWData p) x.down y.down
  · intro x y
    change dist (x.down * y.down) 0 ≤ dist x.down 0 * dist y.down 0
    simpa only [dist_zero_right] using norm_mul_le x.down y.down
  · change dist (1 : FieldP p) 0 = 1
    simpa only [dist_zero_right] using wField_norm_one (pWData p)
  · exact fun h => sElem_ne_zero p (congrArg Lift.down h)
  · exact Metric.tendsto_atTop.mpr (fun ε hε => Metric.tendsto_atTop.mp (sElem_pow_tendsto p) ε hε)
  · have := wDenseSubfield_countable (pWData p) (complSubfield_countable p)
    exact hF₁_equiv.toEquiv.symm.injective.countable
  · have := wDenseSubfield_isAlgClosed (pWData p) (complSubfield_isAlgClosed p)
    exact isAlgClosed_of_ringEquiv hF₁_equiv
  · rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨y, hy1, hy2⟩ := Metric.dense_iff.mp (wDenseSubfield_dense (pWData p)) x.down ε hε
    exact ⟨⟨y⟩, hy1, ⟨y, hy2, rfl⟩⟩
  · exact liftIsSepClosed.{u} (FieldP p)
      (wField_isSepClosed (pWData p) (complSubfield_isAlgClosed p))
  · intro hperf
    have : PerfectField F := hperf
    have hsep : (Polynomial.X ^ p - Polynomial.C (z 0) : Polynomial F).Separable :=
      PerfectField.separable_of_irreducible (hirr 0)
    have hder :
        Polynomial.derivative (Polynomial.X ^ p - Polynomial.C (z 0) : Polynomial F) = 0 := by
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        sub_zero, CharP.cast_eq_zero, Polynomial.C_0, zero_mul]
    obtain ⟨u, v, huv⟩ := hsep
    rw [hder, mul_zero, add_zero] at huv
    exact (hirr 0).not_isUnit (isUnit_iff_exists_inv'.mpr ⟨u, huv⟩)
  · intro halg
    exact fieldP_not_isAlgClosed p (@isAlgClosed_of_ringEquiv F (FieldP p) _ _ halg e)
  · rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨y, hy1, ⟨w, rfl⟩⟩ :=
      Metric.dense_iff.mp (fieldP_frobenius_dense p) x.down ε hε
    exact ⟨⟨w ^ p⟩, hy1, ⟨⟨w⟩, rfl⟩⟩
  · intro htop
    have hmem : z 0 ∈ (frobenius F p).range := htop ▸ Subring.mem_top _
    obtain ⟨y, hy⟩ := hmem
    exact hno_root 0 y hy
  · intro T c c₀ hrel m hm
    have hdown := congrArg e.toRingHom hrel
    simp only [map_sum, map_mul, map_pow] at hdown
    have h1 : (∑ i ∈ T, (c i).down ^ p * zElem p i) = c₀.down ^ p := hdown
    exact lift_ext (zElem_pIndep p T (fun i => (c i).down) c₀.down h1 m hm)

/-- Statement of MathOverflow question 389220 (Gerald Edgar, 2021): every complete topological
field equipped with a translation-invariant metric and containing a dense algebraically closed
subfield is itself algebraically closed. -/
def mathoverflow_389220.{u} : Prop :=
  ∀ (F : Type u) [Field F] [MetricSpace F] [CompleteSpace F] [IsTopologicalDivisionRing F],
    (∀ x y z : F, dist (x + z) (y + z) = dist x y) →
    ∀ F₁ : Subfield F, IsAlgClosed F₁ → Dense (F₁ : Set F) → IsAlgClosed F

/-- Negative resolution of MathOverflow question 389220 in every universe `u`. -/
theorem not_mathoverflow_389220.{u} : ¬ mathoverflow_389220.{u} := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨F, hField, _, hMet, hComp, _, hTopDiv, F₁, _, _,
    hTrans, _, _, _, _, _, _, hAlg₁, hDense, _, _, hNotAlg, _, _, _, _, _⟩ :=
    exists_polish_normed_counterexample.{u} 2
  exact hNotAlg (@h F hField hMet hComp hTopDiv hTrans F₁ hAlg₁ hDense)

/-- Positive converse for arbitrary-rank Krull valuations: if a complete first-countable uniform
additive-group field topology is generated at `0` by the open balls `{x | v x < γ}` (`γ ≠ 0`) of a
Krull valuation `v : Valuation F Γ₀` (of arbitrary rank and arbitrary characteristic), then any
field `F` containing a dense algebraically closed subfield `F₁` is algebraically closed. -/
theorem isAlgClosed_of_dense_krullValuation.{u, v}
    {F : Type u} [Field F] [UniformSpace F] [IsUniformAddGroup F] [CompleteSpace F]
    [(nhds (0 : F)).IsCountablyGenerated]
    {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
    (hnhds : ∀ U : Set F, U ∈ nhds (0 : F) ↔ ∃ γ : Γ₀, γ ≠ 0 ∧ ∀ x : F, v x < γ → x ∈ U)
    (F₁ : Subfield F) (hF₁ : IsAlgClosed F₁) (hdense : Dense (F₁ : Set F)) :
    IsAlgClosed F :=
  isAlgClosed_of_dense_krullValuation_aux v hnhds F₁ hF₁ hdense

/-- Positive converse for `p`-power-multiplicative translation-invariant metrics: in prime
characteristic `p`, any complete translation-invariant metric topological field satisfying
`dist (x ^ p) 0 = dist x 0 ^ p` that contains a dense perfect subfield is perfect. Consequently,
the topology of the counterexample field `F_p` cannot be induced by any complete
`p`-power-multiplicative ring norm or any Krull valuation of any rank. -/
theorem perfectField_of_dense_powMulNorm.{u}
    {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [MetricSpace F] [CompleteSpace F] [IsTopologicalRing F]
    (htrans : ∀ x y z : F, dist (x + z) (y + z) = dist x y)
    (hpow : ∀ x : F, dist (x ^ p) 0 = dist x 0 ^ p)
    (F₁ : Subfield F) (hF₁ : PerfectField F₁) (hdense : Dense (F₁ : Set F)) :
    PerfectField F :=
  perfectField_of_dense_powMulNorm_aux p htrans hpow F₁ hF₁ hdense

/-- Characteristic-zero dichotomy for the general weighted subfield-distance construction: given
any complete ultrametric algebraically closed normed field `C` of characteristic zero, any
monotone sequence of algebraically closed subfields `A n`, and any monotone weight sequence
`W : ℕ → ℝ` with `1 ≤ W n`, the subfield `{x : C | W n * dist(x, A n) → 0}` carries a complete
unital non-archimedean submultiplicative norm making it a topological field containing `⋃ n, A n`
densely and is always algebraically closed. -/
theorem weightedSubfield_isAlgClosed_of_charZero.{u}
    {C : Type u} [NormedField C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
    (hultra : ∀ u v : C, ‖u + v‖ ≤ max ‖u‖ ‖v‖)
    (A : ℕ → Subfield C) (hA_mono : Monotone A) (hA_alg : ∀ n, IsAlgClosed (A n))
    (W : ℕ → ℝ) (hW_one : ∀ n, 1 ≤ W n) (hW_mono : Monotone W) :
    ∃ (F : Type u) (_ : Field F) (_ : MetricSpace F) (_ : CompleteSpace F)
      (_ : IsTopologicalDivisionRing F) (ι : F →+* C) (F₁ : Subfield F),
      Function.Injective ι ∧
      (∀ x : C, x ∈ ι.fieldRange ↔
        Filter.Tendsto (fun n => W n * sInf (Set.range (fun a : A n => ‖x - (a : C)‖)))
          Filter.atTop (nhds 0)) ∧
      (∀ x y z : F, dist (x + z) (y + z) = dist x y) ∧
      (∀ x y : F, dist (x + y) 0 ≤ max (dist x 0) (dist y 0)) ∧
      (∀ x y : F, dist (x * y) 0 ≤ dist x 0 * dist y 0) ∧
      dist (1 : F) 0 = 1 ∧
      IsAlgClosed F₁ ∧ Dense (F₁ : Set F) ∧ IsAlgClosed F := by
  let D : WData C := ⟨hultra, A, hA_mono, W, hW_one, hW_mono⟩
  have hsep : IsSepClosed (WField D) := wField_isSepClosed D hA_alg
  have hchar : CharZero (WField D) :=
    (RingHom.charZero_iff (ϕ := wFieldValHom D)
      (fun _ _ h => wField_ext h)).mpr inferInstance
  have halg : IsAlgClosed (WField D) := by
    refine @IsAlgClosed.of_exists_root (WField D) _ (fun P _ hPirr => ?_)
    have : PerfectField (WField D) := PerfectField.ofCharZero
    have hsp : P.Splits := @IsSepClosed.splits_of_separable (WField D) _ hsep P hPirr.separable
    exact Polynomial.Splits.exists_eval_eq_zero hsp (ne_of_gt hPirr.degree_pos)
  refine ⟨WField D, inferInstance, inferInstance, inferInstance, inferInstance,
    wFieldValHom D, wDenseSubfield D, fun _ _ => wField_ext, fun x => ?_,
    fun x y z => dist_add_right x y z,
    fun x y => by simpa only [dist_zero_right] using wField_ultrametric D x y,
    fun x y => by simpa only [dist_zero_right] using norm_mul_le x y,
    by simpa only [dist_zero_right] using wField_norm_one D,
    wDenseSubfield_isAlgClosed D hA_alg, wDenseSubfield_dense D, halg⟩
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.prop, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

end Mathoverflow389220

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389220.main) :=
  Mathoverflow389220.not_mathoverflow_389220
