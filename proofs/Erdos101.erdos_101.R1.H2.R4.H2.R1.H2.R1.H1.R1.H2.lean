import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial

private noncomputable abbrev degSub (n : ℕ) : Submodule ℝ (MvPolynomial (Fin 2) ℝ) :=
  restrictTotalDegree (Fin 2) ℝ n

private lemma mem_degSub (n : ℕ) (P : MvPolynomial (Fin 2) ℝ) :
    P ∈ degSub n ↔ P.totalDegree ≤ n :=
  mem_restrictTotalDegree (Fin 2) n P

private lemma tri_sum (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), (s + 1) = (n + 1) * (n + 2) / 2 := by
  have h2 : 2 * ∑ s ∈ Finset.range (n + 1), (s + 1) = (n + 1) * (n + 2) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [← h2, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma finrank_degSub (n : ℕ) :
    Module.finrank ℝ (degSub n) = (n + 1) * (n + 2) / 2 := by
  classical
  let S : Finset ((s : ℕ) × ℕ) :=
    (Finset.range (n + 1)).sigma fun s => Finset.range (s + 1)
  let e : { f : Fin 2 →₀ ℕ | (f.sum fun _ c => c) ≤ n } ≃ ↥S :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨⟨f 0 + f 1, f 0⟩, by
          have hsum : (f.sum fun _ c => c) = f 0 + f 1 := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
          change (f.sum fun _ c => c) ≤ n at hf
          rw [hsum] at hf
          simp only [S, Finset.mem_sigma, Finset.mem_range]
          exact ⟨by omega, by omega⟩⟩
      invFun := fun ⟨⟨s, a⟩, hs⟩ =>
        ⟨Finsupp.single 0 a + Finsupp.single 1 (s - a), by
          simp only [S, Finset.mem_sigma, Finset.mem_range] at hs
          change ((Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) (s - a)).sum fun _ c => c) ≤ n
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
          have h01 : (Finsupp.single (1 : Fin 2) (s - a)) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
          have h10 : (Finsupp.single (0 : Fin 2) a) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
          rw [h01, h10]
          omega⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext i
        fin_cases i <;> simp
      right_inv := fun ⟨⟨s, a⟩, hs⟩ => by
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hs
        have h01 : (Finsupp.single (1 : Fin 2) (s - a)) 0 = 0 := Finsupp.single_eq_of_ne (by decide)
        have h10 : (Finsupp.single (0 : Fin 2) a) 1 = 0 := Finsupp.single_eq_of_ne (by decide)
        apply Subtype.ext
        ext
        · simp [h01, h10]
          omega
        · simp [h01] }
  let b : Module.Basis ↥S ℝ (degSub n) := (basisRestrictSupport ℝ _).reindex e
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe, Finset.card_sigma]
  simp only [Finset.card_range, tri_sum]

private noncomputable def combMap (A B : MvPolynomial (Fin 2) ℝ) (k : ℕ)
    (hkA : A.totalDegree ≤ k) (hkB : B.totalDegree ≤ k) :
    (degSub (k - A.totalDegree) × degSub (k - B.totalDegree)) →ₗ[ℝ] degSub k where
  toFun pq := ⟨pq.1.1 * A + pq.2.1 * B, by
    rw [mem_degSub]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := (mem_degSub _ _).mp pq.1.2
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have h2 := (mem_degSub _ _).mp pq.2.2
      omega⟩
  map_add' x y := by
    ext1
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c x := by
    ext1
    simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    change (c • x.1.1) * A + (c • x.2.1) * B = c • (x.1.1 * A + x.2.1 * B)
    rw [smul_mul_assoc, smul_mul_assoc, smul_add]

private lemma finrank_ker_combMap (A B : MvPolynomial (Fin 2) ℝ)
    (hB0 : B ≠ 0) (hrel : IsRelPrime A B) (k : ℕ)
    (hk : A.totalDegree + B.totalDegree ≤ k) :
    Module.finrank ℝ (LinearMap.ker (combMap A B k (by omega) (by omega))) =
      Module.finrank ℝ (degSub (k - A.totalDegree - B.totalDegree)) := by
  let ψ : degSub (k - A.totalDegree - B.totalDegree) →ₗ[ℝ]
      LinearMap.ker (combMap A B k (by omega) (by omega)) :=
    { toFun := fun R =>
        ⟨(⟨R.1 * B, by
            rw [mem_degSub]
            refine (totalDegree_mul _ _).trans ?_
            have hR := (mem_degSub _ _).mp R.2
            omega⟩,
          ⟨-(R.1 * A), by
            rw [mem_degSub, totalDegree_neg]
            refine (totalDegree_mul _ _).trans ?_
            have hR := (mem_degSub _ _).mp R.2
            omega⟩),
          by
            rw [LinearMap.mem_ker]
            ext1
            change R.1 * B * A + (-(R.1 * A)) * B = 0
            ring⟩
      map_add' x y := by
        apply Subtype.ext
        apply Prod.ext
        · exact Subtype.ext (by simp [add_mul])
        · exact Subtype.ext (by simp [add_mul]; ring)
      map_smul' c x := by
        apply Subtype.ext
        apply Prod.ext
        · exact Subtype.ext (by simp)
        · exact Subtype.ext (by simp [smul_neg]) }
  have hinj : Function.Injective ψ := by
    intro R₁ R₂ hR
    have hfst : R₁.1 * B = R₂.1 * B := congrArg (fun z => z.1.1.1) hR
    exact Subtype.ext (mul_right_cancel₀ hB0 hfst)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨⟨P, Q⟩, hPQ⟩
    rw [LinearMap.mem_ker] at hPQ
    have heq0 : P.1 * A + Q.1 * B = 0 := congrArg Subtype.val hPQ
    have hdvd : B ∣ P.1 * A := ⟨-Q.1, by
      have : P.1 * A = -(Q.1 * B) := eq_neg_of_add_eq_zero_left heq0
      rw [this]; ring⟩
    obtain ⟨R, hR⟩ := hrel.symm.dvd_of_dvd_mul_right hdvd
    have hRmem : R ∈ degSub (k - A.totalDegree - B.totalDegree) := by
      rw [mem_degSub]
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hdeg := totalDegree_mul_of_isDomain hB0 hR0
        rw [← hR] at hdeg
        have hP := (mem_degSub _ _).mp P.2
        omega
    refine ⟨⟨R, hRmem⟩, ?_⟩
    have hQeq : Q.1 = -(R * A) := by
      have hmul : (R * A + Q.1) * B = 0 := by
        calc (R * A + Q.1) * B = (B * R) * A + Q.1 * B := by ring
          _ = P.1 * A + Q.1 * B := by rw [← hR]
          _ = 0 := heq0
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_right hB0)
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (by change R * B = P.1; rw [mul_comm, ← hR])
    · exact Subtype.ext hQeq.symm
  exact (LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩).symm.finrank_eq

private noncomputable def linPoly (p q : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  if p 0 = q 0 then C (1 / (p 1 - q 1)) * (X 1 - C (q 1))
  else C (1 / (p 0 - q 0)) * (X 0 - C (q 0))

private lemma lin_totalDegree (p q : ℝ²) :
    (linPoly p q).totalDegree ≤ 1 := by
  unfold linPoly
  split_ifs
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; exact Nat.zero_le 1
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
    · rw [totalDegree_C]; exact Nat.zero_le 1

private lemma eval_lin_self {p q : ℝ²} (hne : q ≠ p) :
    eval (fun i => p i) (linPoly p q) = 1 := by
  unfold linPoly
  split_ifs with h0
  · have h1 : p 1 ≠ q 1 := by
      intro h1
      apply hne
      ext i
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    simp only [map_mul, eval_C, map_sub, eval_X]
    exact one_div_mul_cancel (sub_ne_zero.mpr h1)
  · simp only [map_mul, eval_C, map_sub, eval_X]
    exact one_div_mul_cancel (sub_ne_zero.mpr h0)

private lemma eval_lin_other (p q : ℝ²) :
    eval (fun i => q i) (linPoly p q) = 0 := by
  unfold linPoly
  split_ifs <;> simp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro A B hrel U hU
  by_cases hU0 : U = ∅
  · simp [hU0]
  have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU0
  by_cases hA0 : A = 0
  · subst hA0
    have hBunit : IsUnit B := hrel (dvd_zero B) dvd_rfl
    obtain ⟨B', hB'⟩ := isUnit_iff_exists_inv.mp hBunit
    obtain ⟨p, hp⟩ := hUne
    have hz := (hU p hp).2
    have h1 := congrArg (eval (fun i => p i)) hB'
    simp only [map_mul, map_one, hz, zero_mul] at h1
    exact absurd h1 zero_ne_one
  by_cases hB0 : B = 0
  · subst hB0
    have hAunit : IsUnit A := hrel.symm (dvd_zero A) dvd_rfl
    obtain ⟨A', hA'⟩ := isUnit_iff_exists_inv.mp hAunit
    obtain ⟨p, hp⟩ := hUne
    have hz := (hU p hp).1
    have h1 := congrArg (eval (fun i => p i)) hA'
    simp only [map_mul, map_one, hz, zero_mul] at h1
    exact absurd h1 zero_ne_one
  set d := A.totalDegree
  set e := B.totalDegree
  set k := U.card + d + e
  have hkA : d ≤ k := by omega
  have hkB : e ≤ k := by omega
  have hkAB : d + e ≤ k := by omega
  let φ := combMap A B k hkA hkB
  let ev : degSub k →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun P p => eval (fun i => (p : ℝ²) i) P.1
      map_add' := fun P Q => by ext p; simp
      map_smul' := fun c P => by ext p; simp }
  have hle_ker : LinearMap.range φ ≤ LinearMap.ker ev := by
    rintro _ ⟨⟨P, Q⟩, rfl⟩
    rw [LinearMap.mem_ker]
    ext p
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    change eval (fun i => (p : ℝ²) i) (P.1 * A + Q.1 * B) = 0
    simp only [map_add, map_mul, (hU p.1 p.2).1, (hU p.1 p.2).2, mul_zero, add_zero]
  have hev_surj : Function.Surjective ev := by
    intro f
    let L (p : ℝ²) : MvPolynomial (Fin 2) ℝ := ∏ q ∈ U.erase p, linPoly p q
    have hL_deg : ∀ p, L p ∈ degSub k := by
      intro p
      rw [mem_degSub]
      have hprod : (∏ q ∈ U.erase p, linPoly p q).totalDegree ≤
          ∑ q ∈ U.erase p, (linPoly p q).totalDegree := by
        induction (U.erase p) using Finset.induction with
        | empty => simp
        | @insert q s hqs ih =>
          rw [Finset.prod_insert hqs, Finset.sum_insert hqs]
          exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
      refine hprod.trans ?_
      have hsum : ∑ q ∈ U.erase p, (linPoly p q).totalDegree ≤ ∑ _ ∈ U.erase p, 1 :=
        Finset.sum_le_sum (fun q _ => lin_totalDegree p q)
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
      exact hsum.trans (Finset.card_erase_le.trans (by omega))
    let Ppoly : MvPolynomial (Fin 2) ℝ := ∑ p : U, f p • L p.1
    have hPmem : Ppoly ∈ degSub k := by
      refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hL_deg p.1)
    refine ⟨⟨Ppoly, hPmem⟩, ?_⟩
    ext r
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Ppoly]
    change eval (fun i => r.1 i) (∑ p : U, f p • L p.1) = f r
    simp only [map_sum, Algebra.smul_def, algebraMap_eq, map_mul, eval_C]
    rw [Finset.sum_eq_single r]
    · have hLself : eval (fun i => r.1 i) (L r.1) = 1 := by
        simp only [L, map_prod]
        refine Finset.prod_eq_one fun q hq => ?_
        exact eval_lin_self (Finset.ne_of_mem_erase hq)
      rw [hLself, mul_one]
    · intro p _ hpr
      have hLzero : eval (fun i => r.1 i) (L p.1) = 0 := by
        simp only [L, map_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hpr (Subtype.ext h.symm), r.2⟩) ?_
        exact eval_lin_other p.1 r.1
      rw [hLzero, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hrank_ev := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_pi_fintype] at hrank_ev
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, mul_one] at hrank_ev
  have hker_mono : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (LinearMap.ker ev) :=
    Submodule.finrank_mono hle_ker
  have hrank_phi := LinearMap.finrank_range_add_finrank_ker φ
  rw [Module.finrank_prod, finrank_ker_combMap A B hB0 hrel k hkAB] at hrank_phi
  rw [finrank_degSub] at hrank_ev
  rw [finrank_degSub, finrank_degSub, finrank_degSub] at hrank_phi
  have hkd : k - A.totalDegree = U.card + e := by omega
  have hke : k - B.totalDegree = U.card + d := by omega
  have hkde : k - A.totalDegree - B.totalDegree = U.card := by omega
  have hrank_phi' : Module.finrank ℝ (LinearMap.range φ) + (U.card + 1) * (U.card + 2) / 2 =
      (U.card + e + 1) * (U.card + e + 2) / 2 + (U.card + d + 1) * (U.card + d + 2) / 2 := by
    rw [← hkd, ← hke, ← hkde]
    exact hrank_phi
  have hU_le : U.card + ((U.card + e + 1) * (U.card + e + 2) / 2 +
      (U.card + d + 1) * (U.card + d + 2) / 2) ≤
      (k + 1) * (k + 2) / 2 + (U.card + 1) * (U.card + 2) / 2 := by
    omega
  have hdiv2 : ∀ m : ℕ, 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := by
    intro m
    refine Nat.mul_div_cancel' ?_
    rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (m + 2), by rw [ht]; ring⟩
    · have hm : m + 2 = 2 * (t + 1) := by omega
      exact ⟨(m + 1) * (t + 1), by rw [hm]; ring⟩
  have ha0 := hdiv2 k
  have ha1 := hdiv2 (U.card + e)
  have ha2 := hdiv2 (U.card + d)
  have ha3 := hdiv2 U.card
  have h2U : 2 * U.card + ((U.card + e + 1) * (U.card + e + 2) +
      (U.card + d + 1) * (U.card + d + 2)) ≤
      (k + 1) * (k + 2) + (U.card + 1) * (U.card + 2) := by
    omega
  have hk_def : k = U.card + d + e := rfl
  rw [hk_def] at h2U
  nlinarith
