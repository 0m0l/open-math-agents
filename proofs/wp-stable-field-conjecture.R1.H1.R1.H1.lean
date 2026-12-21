import OMAReductions.R_wp_stable_field_conjecture_R1_H1_R1

/-!
Complete unconditional proof of OMA.R_wp_stable_field_conjecture_R1_H1_R1.H1.

We establish all three classical characteristic-zero theorems for stable fields:
1. Branch 2 (Lagrange 8-square instability): every stable field K satisfies
   exists z : Fin 8 -> K, sum (z i)^2 = -1, proved by applying stability to the
   Language.ring formula expressing y = x + 1 + z0^2 + z1^2 + z2^2 + z3^2 together
   with Nat.sum_four_squares.
2. Branch 1 (Artin-Schreier 1927 + Lagrange 8-square instability): every characteristic-zero
   stable field K with FiniteDimensional K (AlgebraicClosure K) is algebraically closed.
   If not, Galois theory + Cauchy's theorem produce a cyclic prime-degree extension L/F of
   degree p with L = AlgebraicClosure K; Lagrange resolvents produce a Kummer element
   beta in L \\ F with beta^p = a in F and a not a p-th power in F; taking a p-th root
   gamma of beta in L and its norm forces p = 2, -1 not a square in F, and every sum of
   two squares in F to be a square in F, contradicting Branch 2 pushed into F.
3. Branch 3 (Macintyre 1971 / Baldwin-Saxton 1976 additive connectedness): every
   Language.ring-definable finite-index additive subgroup H of a characteristic-zero
   stable field K equals top, proved by applying stability to the scaled family c * H
   (c != 0) to bound irredundant sub-intersections and hence the index of all finite
   intersections of translates c * H, maximizing the index to get a nonzero K*-invariant
   subgroup J <= H, and concluding H = top.
-/

open FirstOrder FirstOrder.Language OMA.S_wp_stable_field_conjecture

namespace OMA.StableFieldH1Proof

/-! ### Branch 2: Lagrange 8-Square Instability -/

private def fourSqBody : Language.ring.BoundedFormula (Fin 1 ⊕ Fin 1) 4 :=
  let tx : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 4) := Term.var (Sum.inl (Sum.inl 0))
  let ty : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 4) := Term.var (Sum.inl (Sum.inr 0))
  let tz (k : Fin 4) : Language.ring.Term ((Fin 1 ⊕ Fin 1) ⊕ Fin 4) := Term.var (Sum.inr k)
  ty.bdEqual (tx + 1 + tz 0 * tz 0 + tz 1 * tz 1 + tz 2 * tz 2 + tz 3 * tz 3)

private def fourSqFormula : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
  fourSqBody.ex.ex.ex.ex

private lemma realize_fourSqFormula (K : Type) [Field K] (x y : K) :
    letI := FirstOrder.Ring.compatibleRingOfRing K
    fourSqFormula.Realize (Sum.elim (fun _ => x) (fun _ => y)) ↔
      ∃ z₀ z₁ z₂ z₃ : K, y = x + 1 + z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  change BoundedFormula.Realize fourSqBody.ex.ex.ex.ex (Sum.elim (fun _ => x) (fun _ => y)) default ↔ _
  simp only [BoundedFormula.realize_ex, fourSqBody, BoundedFormula.realize_bdEqual,
    FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_one,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨z₀, z₁, z₂, z₃, h⟩
    refine ⟨z₀, z₁, z₂, z₃, ?_⟩
    simp only [Fin.snoc, sq] at h ⊢
    simpa using h
  · rintro ⟨z₀, z₁, z₂, z₃, h⟩
    refine ⟨z₀, z₁, z₂, z₃, ?_⟩
    simp only [Fin.snoc, sq] at h ⊢
    simpa using h

private lemma stable_neg_one_eq_sum_eight_squares (K : Type) [Field K]
    (hstab : IsStableField K) :
    ∃ z : Fin 8 → K, ∑ i : Fin 8, (z i) ^ 2 = -1 := by
  by_contra hno
  obtain ⟨N, hN⟩ := hstab 1 1 fourSqFormula
  apply hN
  refine ⟨fun i _ => (i.val : K), fun j _ => (j.val : K), fun i j => ?_⟩
  rw [realize_fourSqFormula]
  constructor
  · rintro ⟨z₀, z₁, z₂, z₃, hEq⟩
    by_contra hnotlt
    have hle : j.val ≤ i.val := Nat.le_of_not_lt hnotlt
    obtain ⟨w₀, w₁, w₂, w₃, hw⟩ := Nat.sum_four_squares (i.val - j.val)
    have hi_nat : i.val = j.val + (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) := by omega
    have hiK : (i.val : K) =
        (j.val : K) + (w₀ : K) ^ 2 + (w₁ : K) ^ 2 + (w₂ : K) ^ 2 + (w₃ : K) ^ 2 := by
      have hcast := congr_arg (Nat.cast : ℕ → K) hi_nat
      push_cast at hcast
      linear_combination hcast
    apply hno
    refine ⟨![(w₀ : K), (w₁ : K), (w₂ : K), (w₃ : K), z₀, z₁, z₂, z₃], ?_⟩
    simp only [Fin.sum_univ_eight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -(hEq + hiK)
  · intro hlt
    obtain ⟨u₀, u₁, u₂, u₃, hu⟩ := Nat.sum_four_squares (j.val - i.val - 1)
    have hj_nat : j.val = i.val + 1 + (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by
      have hlt' : i.val < j.val := hlt
      omega
    refine ⟨(u₀ : K), (u₁ : K), (u₂ : K), (u₃ : K), ?_⟩
    have hcast := congr_arg (Nat.cast : ℕ → K) hj_nat
    push_cast at hcast
    linear_combination hcast

/-! ### Branch 1: Artin-Schreier (1927) + Lagrange 8-Square Instability -/

private lemma isAlgClosed_of_ringEquiv {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (e : K₁ ≃+* K₂) (h₂ : IsAlgClosed K₂) : IsAlgClosed K₁ := by
  refine IsAlgClosed.of_exists_root K₁ fun p _ hirr => ?_
  have hdeg : (p.map e.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.injective]
    exact hirr.degree_pos.ne'
  obtain ⟨y, hy⟩ := h₂.exists_root (p.map e.toRingHom) hdeg
  refine ⟨e.symm y, ?_⟩
  apply e.injective
  change e.toRingHom (p.eval (e.symm y)) = e.toRingHom 0
  rw [map_zero, ← Polynomial.eval₂_at_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    e.apply_symm_apply]
  simpa [Polynomial.IsRoot, Polynomial.eval_map] using hy

private lemma isAlgClosed_of_finrank_eq_one (K : Type) [Field K]
    [FiniteDimensional K (AlgebraicClosure K)]
    (h1 : Module.finrank K (AlgebraicClosure K) = 1) : IsAlgClosed K := by
  let L := AlgebraicClosure K
  have hrange : LinearMap.range (Algebra.linearMap K L) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (algebraMap K L).injective, Module.finrank_self, h1]
  have hsurj : Function.Surjective (algebraMap K L) := by
    intro y
    have hy : y ∈ LinearMap.range (Algebra.linearMap K L) := by rw [hrange]; trivial
    rcases hy with ⟨x, hx⟩
    exact ⟨x, hx⟩
  let e : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) ⟨(algebraMap K L).injective, hsurj⟩
  exact isAlgClosed_of_ringEquiv e (AlgebraicClosure.isAlgClosed K)

private lemma exists_root_of_X_pow_sub_C {L : Type} [Field L] [IsAlgClosed L]
    (n : ℕ) (hn : 0 < n) (b : L) : ∃ x : L, x ^ n = b := by
  have hnat : (Polynomial.X ^ n - Polynomial.C b : Polynomial L).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C
  have hne : (Polynomial.X ^ n - Polynomial.C b : Polynomial L) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hnat
    omega
  have hdeg : (Polynomial.X ^ n - Polynomial.C b : Polynomial L).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hne]
    intro hd0
    have h0 : (Polynomial.X ^ n - Polynomial.C b : Polynomial L).natDegree = 0 :=
      WithBot.coe_eq_coe.mp hd0
    omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C b : Polynomial L) hdeg
  refine ⟨x, ?_⟩
  have hev : x ^ n - b = 0 := by simpa [Polynomial.IsRoot] using hx
  exact sub_eq_zero.mp hev

private lemma sum_range_shift {M : Type*} [AddCommGroup M] (f : ℕ → M) (p : ℕ)
    (hp : f p = f 0) :
    ∑ j ∈ Finset.range p, f (j + 1) = ∑ j ∈ Finset.range p, f j := by
  have h1 : ∑ j ∈ Finset.range (p + 1), f j = (∑ j ∈ Finset.range p, f j) + f p :=
    Finset.sum_range_succ f p
  have h2 : ∑ j ∈ Finset.range (p + 1), f j = (∑ j ∈ Finset.range p, f (j + 1)) + f 0 :=
    Finset.sum_range_succ' f p
  rw [hp] at h1
  exact add_right_cancel (h2.symm.trans h1)

private lemma prod_range_shift {M : Type*} [Field M] (f : ℕ → M) (p : ℕ)
    (hp : f p = f 0) (h0 : f 0 ≠ 0) :
    ∏ j ∈ Finset.range p, f (j + 1) = ∏ j ∈ Finset.range p, f j := by
  have h1 : ∏ j ∈ Finset.range (p + 1), f j = (∏ j ∈ Finset.range p, f j) * f p :=
    Finset.prod_range_succ f p
  have h2 : ∏ j ∈ Finset.range (p + 1), f j = (∏ j ∈ Finset.range p, f (j + 1)) * f 0 :=
    Finset.prod_range_succ' f p
  rw [hp] at h1
  exact mul_right_cancel₀ h0 (h2.symm.trans h1)

private lemma sum_sq_is_square_of_two_sq {F : Type*} [Field F]
    (h2 : ∀ x y : F, ∃ s : F, x ^ 2 + y ^ 2 = s ^ 2) :
    ∀ (n : ℕ) (z : Fin n → F), ∃ s : F, ∑ i : Fin n, (z i) ^ 2 = s ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro z
    exact ⟨0, by simp⟩
  | succ n ih =>
    intro z
    obtain ⟨s₀, hs₀⟩ := ih (fun i => z i.castSucc)
    obtain ⟨s, hs⟩ := h2 s₀ (z (Fin.last n))
    refine ⟨s, ?_⟩
    rw [Fin.sum_univ_castSucc, hs₀, hs]

private lemma isAlgClosed_of_finiteDimensional_algebraicClosure (K : Type) [Field K] [CharZero K]
    (hstab : IsStableField K) (hfin : FiniteDimensional K (AlgebraicClosure K)) :
    IsAlgClosed K := by
  classical
  by_contra hnot
  let L := AlgebraicClosure K
  have : FiniteDimensional K L := hfin
  have : IsAlgClosed L := AlgebraicClosure.isAlgClosed K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Normal K L :=
    { isAlgebraic := fun x => Algebra.IsAlgebraic.isAlgebraic x
      splits' := fun x => IsAlgClosed.splits _ }
  have : Algebra.IsSeparable K L :=
    ⟨fun x => (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable⟩
  have : IsGalois K L := ⟨⟩
  have hfin_ne_one : Module.finrank K L ≠ 1 := fun h1 => hnot (isAlgClosed_of_finrank_eq_one K h1)
  have hfin_pos : 0 < Module.finrank K L := Module.finrank_pos
  have hcard_gal : Fintype.card (L ≃ₐ[K] L) = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank K L
  have hcard_ne_one : Fintype.card (L ≃ₐ[K] L) ≠ 1 := by omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard_ne_one
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card p hpdvd
  let H : Subgroup (L ≃ₐ[K] L) := Subgroup.zpowers σ
  have : Fintype H := Fintype.ofFinite H
  have : FaithfulSMul H L :=
    ⟨fun h => Subtype.ext (AlgEquiv.ext fun x => h x)⟩
  have hcardH : Fintype.card H = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hσ]
  let F : Subfield L := FixedPoints.subfield H L
  have hfinrankFL : Module.finrank F L = p := by
    rw [FixedPoints.finrank_eq_card H L, hcardH]
  have : CharZero F := ⟨fun a b h => by
    have hL := congr_arg F.subtype h
    simp only [map_natCast, Nat.cast_inj] at hL
    exact hL⟩
  -- Restrict σ to an F-algebra automorphism of L
  let σF : L ≃ₐ[F] L :=
    { toRingEquiv := σ.toRingEquiv
      commutes' := fun x => x.2 ⟨σ, Subgroup.mem_zpowers σ⟩ }
  have hσF_apply : ∀ x : L, σF x = σ x := fun _ => rfl
  have hσF_pow : ∀ (n : ℕ) (x : L), (σF ^ n) x = (σ ^ n) x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσF_apply, ih]
  have hσF_p : ∀ x : L, (σF ^ p) x = x := by
    intro x
    rw [hσF_pow, ← hσ, pow_orderOf_eq_one, AlgEquiv.one_apply]
  have hmemF : ∀ x : L, x ∈ F ↔ σF x = x := by
    intro x
    constructor
    · intro hx
      exact hx ⟨σ, Subgroup.mem_zpowers σ⟩
    · intro hfix g
      rcases g with ⟨g, hg⟩
      rw [Subgroup.mem_zpowers_iff] at hg
      rcases hg with ⟨k, rfl⟩
      have hnat : ∀ n : ℕ, (σ ^ n) x = x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih]
          exact hfix
      have hinv : σ⁻¹ x = x := by
        change σ.symm x = x
        have h1 : σ x = x := hfix
        have h2 := congr_arg σ.symm h1
        rw [AlgEquiv.symm_apply_apply] at h2
        exact h2.symm
      have hinv_nat : ∀ n : ℕ, (σ⁻¹ ^ n) x = x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
      change (σ ^ k) x = x
      cases k with
      | ofNat n =>
        change (σ ^ (n : ℤ)) x = x
        rw [zpow_natCast]
        exact hnat n
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow]
        exact hinv_nat (n + 1)
  -- Push the Lagrange 8-square representation from K into F
  have h8F : ∃ z : Fin 8 → F, ∑ i : Fin 8, (z i) ^ 2 = -1 := by
    obtain ⟨zK, hzK⟩ := stable_neg_one_eq_sum_eight_squares K hstab
    have hmemK : ∀ c : K, algebraMap K L c ∈ F := by
      intro c
      rw [hmemF, hσF_apply]
      exact σ.commutes c
    refine ⟨fun i => ⟨algebraMap K L (zK i), hmemK (zK i)⟩, ?_⟩
    apply Subtype.ext
    have hmap := congr_arg (algebraMap K L) hzK
    simp only [map_sum, map_pow, map_neg, map_one] at hmap
    simpa using hmap
  -- Step 2: Find a primitive p-th root of unity ζ in F
  let qF : Polynomial F := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  let qL : Polynomial L := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hqL_map : qF.map (algebraMap F L) = qL := by
    simp [qF, qL, Polynomial.map_sum]
  have hqF_ne : qF ≠ 0 := by
    intro h0
    have hev := congr_arg (Polynomial.eval (1 : F)) h0
    simp only [qF, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_zero] at hev
    exact hp.ne_zero (Nat.cast_eq_zero.mp hev)
  have hqF_deg : qF.natDegree ≤ p - 1 := by
    have hdeg_s : ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ p - 1) →
        (∑ i ∈ s, (Polynomial.X : Polynomial F) ^ i).natDegree ≤ p - 1 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro _; simp
      · intro a t hat ih hle
        rw [Finset.sum_insert hat]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (ih fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        rw [Polynomial.natDegree_X_pow]
        exact hle a (Finset.mem_insert_self a t)
    exact hdeg_s (Finset.range p) fun i hi => by
      rw [Finset.mem_range] at hi
      omega
  have hqL_deg : qL.degree ≠ 0 := by
    have hcoeff : qL.coeff (p - 1) = 1 := by
      simp only [qL, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (p - 1)]
      · simp
      · intro b _ hne
        simp [hne.symm]
      · intro hnotmem
        exfalso
        apply hnotmem
        rw [Finset.mem_range]
        have := hp.two_le
        omega
    have hle : p - 1 ≤ qL.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    have hne : qL ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hle
      have := hp.two_le
      omega
    rw [Polynomial.degree_eq_natDegree hne]
    intro hd0
    have h0 : qL.natDegree = 0 := WithBot.coe_eq_coe.mp hd0
    have := hp.two_le
    omega
  obtain ⟨ζL, hζL_root⟩ := IsAlgClosed.exists_root qL hqL_deg
  have hζL_sum : ∑ i ∈ Finset.range p, ζL ^ i = 0 := by
    simpa [qL, Polynomial.IsRoot, Polynomial.eval_finsetSum] using hζL_root
  have hζL_pow : ζL ^ p = 1 := by
    have hgeom : (∑ i ∈ Finset.range p, ζL ^ i) * (ζL - 1) = ζL ^ p - 1 := geom_sum_mul ζL p
    rw [hζL_sum, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hζL_ne_one : ζL ≠ 1 := by
    intro h1
    rw [h1] at hζL_sum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hζL_sum
    exact hp.ne_zero (Nat.cast_eq_zero.mp hζL_sum)
  have hζL_mem : ζL ∈ F := by
    have hζ_int : IsIntegral F ζL := Algebra.IsIntegral.isIntegral ζL
    have haeval : Polynomial.aeval ζL qF = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hqL_map]
      exact hζL_root
    have hdvd : minpoly F ζL ∣ qF := minpoly.dvd F ζL haeval
    have hdeg_le : (minpoly F ζL).natDegree ≤ p - 1 :=
      (Polynomial.natDegree_le_of_dvd hdvd hqF_ne).trans hqF_deg
    let E := IntermediateField.adjoin F ({ζL} : Set L)
    have hfinE : Module.finrank F E = (minpoly F ζL).natDegree :=
      IntermediateField.adjoin.finrank hζ_int
    have hmul : Module.finrank F E * Module.finrank E L = p := by
      rw [Module.finrank_mul_finrank F E L, hfinrankFL]
    have hdvd_p : (minpoly F ζL).natDegree ∣ p := ⟨Module.finrank E L, by rw [← hfinE, hmul]⟩
    have hdeg_eq_one : (minpoly F ζL).natDegree = 1 := by
      rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
      · exact h1
      · have := hp.two_le; omega
    have hm_monic : (minpoly F ζL).Monic := minpoly.monic hζ_int
    have hm_eq : minpoly F ζL = Polynomial.X + Polynomial.C ((minpoly F ζL).coeff 0) := by
      have hle1 : (minpoly F ζL).degree ≤ 1 := by
        rw [Polynomial.degree_eq_natDegree hm_monic.ne_zero, hdeg_eq_one]
        rfl
      have hexp := Polynomial.eq_X_add_C_of_degree_le_one hle1
      have hlc : (minpoly F ζL).coeff 1 = 1 := by
        rw [← hdeg_eq_one]
        exact hm_monic.leadingCoeff
      rw [hlc, map_one, one_mul] at hexp
      exact hexp
    have haeval_m : Polynomial.aeval ζL (minpoly F ζL) = 0 := minpoly.aeval F ζL
    rw [hm_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haeval_m
    have hζ_eq : ζL = algebraMap F L (-((minpoly F ζL).coeff 0)) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left haeval_m
    rw [hζ_eq]
    exact (-((minpoly F ζL).coeff 0)).2
  let ζ : F := ⟨ζL, hζL_mem⟩
  have hζ_coe : (ζ : L) = ζL := rfl
  have hζ_order : orderOf ζL = p := by
    have hdvd : orderOf ζL ∣ p := orderOf_dvd_of_pow_eq_one hζL_pow
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact False.elim (hζL_ne_one (orderOf_eq_one_iff.mp h1))
    · exact hp_eq
  have hζ_pow_ne_one : ∀ k : ℕ, 0 < k → k < p → ζL ^ k ≠ 1 := by
    intro k hkpos hklt hpow
    have hdvd : p ∣ k := by
      rw [← hζ_order]
      exact orderOf_dvd_of_pow_eq_one hpow
    exact absurd (Nat.le_of_dvd hkpos hdvd) (not_le.mpr hklt)
  have hroots_unity : ∀ x : L, x ^ p = 1 → ∃ m : Fin p, x = ζL ^ m.val := by
    intro x hx
    let S : Finset L := Finset.univ.image (fun m : Fin p => ζL ^ m.val)
    have hinj : Function.Injective (fun m : Fin p => ζL ^ m.val) := by
      intro m₁ m₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hsub : ζL ^ (m₂.val - m₁.val) = 1 := by
          have hnz : ζL ^ m₁.val ≠ 0 := by
            intro hz
            have := congr_arg (· ^ p) hz
            rw [← pow_mul, mul_comm, pow_mul, hζL_pow, one_pow, zero_pow hp.ne_zero] at this
            exact one_ne_zero this
          apply mul_left_cancel₀ hnz
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
          exact heq.symm
        exact hζ_pow_ne_one (m₂.val - m₁.val) (by omega) (by omega) hsub
      · have hsub : ζL ^ (m₁.val - m₂.val) = 1 := by
          have hnz : ζL ^ m₂.val ≠ 0 := by
            intro hz
            have := congr_arg (· ^ p) hz
            rw [← pow_mul, mul_comm, pow_mul, hζL_pow, one_pow, zero_pow hp.ne_zero] at this
            exact one_ne_zero this
          apply mul_left_cancel₀ hnz
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
          exact heq
        exact hζ_pow_ne_one (m₁.val - m₂.val) (by omega) (by omega) hsub
    have hScard : S.card = p := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let fP : Polynomial L := Polynomial.X ^ p - 1
    have hfP_ne : fP ≠ 0 := by
      intro h0
      have hnat : fP.natDegree = p := by
        simpa [fP] using Polynomial.natDegree_X_pow_sub_C (n := p) (r := (1 : L))
      rw [h0, Polynomial.natDegree_zero] at hnat
      exact hp.ne_zero hnat.symm
    have hSsub : S ⊆ fP.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfP_ne, Polynomial.IsRoot]
      rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩
      simp only [fP, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hζL_pow, one_pow, sub_self]
    have hRcard : fP.roots.toFinset.card ≤ p := by
      calc fP.roots.toFinset.card ≤ fP.roots.card := Multiset.toFinset_card_le _
        _ ≤ fP.natDegree := Polynomial.card_roots' fP
        _ = p := by simpa [fP] using Polynomial.natDegree_X_pow_sub_C (n := p) (r := (1 : L))
    have hSeq : S = fP.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hSsub (by rw [hScard]; exact hRcard)
    have hxmem : x ∈ S := by
      rw [hSeq, Multiset.mem_toFinset, Polynomial.mem_roots hfP_ne, Polynomial.IsRoot]
      simp [fP, hx]
    rcases Finset.mem_image.mp hxmem with ⟨m, _, hm⟩
    exact ⟨m, hm.symm⟩
  -- Step 3: Lagrange resolvents yield Kummer element β in L \ F
  have hex_alpha : ∃ α : L, α ∉ F := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective (algebraMap F L) := fun y => ⟨⟨y, hall y⟩, rfl⟩
    let eFL : F ≃ₗ[F] L :=
      LinearEquiv.ofBijective (Algebra.linearMap F L) ⟨(algebraMap F L).injective, hsurj⟩
    have h1 : Module.finrank F L = 1 := by
      rw [← LinearEquiv.finrank_eq eFL, Module.finrank_self]
    have := hp.two_le
    omega
  obtain ⟨α, hα⟩ := hex_alpha
  let res (k : ℕ) : L := ∑ j ∈ Finset.range p, (ζL ^ k) ^ j * (σF ^ j) α
  have hres_mul : ∀ k : ℕ, ζL ^ k * σF (res k) = res k := by
    intro k
    have hζ_fix : σF (ζL ^ k) = ζL ^ k := by
      rw [map_pow]
      congr 1
      exact (hmemF ζL).mp hζL_mem
    calc ζL ^ k * σF (res k)
        = ζL ^ k * ∑ j ∈ Finset.range p, (ζL ^ k) ^ j * (σF ^ (j + 1)) α := by
            congr 1
            simp only [res, map_sum, map_mul, map_pow, hζ_fix]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_succ', AlgEquiv.mul_apply]
      _ = ∑ j ∈ Finset.range p, (ζL ^ k) ^ (j + 1) * (σF ^ (j + 1)) α := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, ← pow_succ']
      _ = ∑ j ∈ Finset.range p, (ζL ^ k) ^ j * (σF ^ j) α := by
            apply sum_range_shift (fun j => (ζL ^ k) ^ j * (σF ^ j) α) p
            rw [← pow_mul, mul_comm k p, pow_mul, hζL_pow, one_pow, pow_zero, hσF_p, pow_zero,
              AlgEquiv.one_apply]
  have hres_sum : ∑ k ∈ Finset.range p, res k = (p : L) * α := by
    simp only [res]
    rw [Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.range p,
        ∑ k ∈ Finset.range p, (ζL ^ k) ^ j * (σF ^ j) α =
          if j = 0 then (p : L) * α else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← Finset.sum_mul]
      by_cases hj0 : j = 0
      · subst hj0
        simp [AlgEquiv.one_apply]
      · simp only [hj0, ite_false]
        have hsum0 : ∑ k ∈ Finset.range p, (ζL ^ j) ^ k = 0 := by
          have hne : ζL ^ j - 1 ≠ 0 := sub_ne_zero.mpr (hζ_pow_ne_one j (Nat.pos_of_ne_zero hj0) hj)
          have hgeom := geom_sum_mul (ζL ^ j) p
          rw [← pow_mul, mul_comm j p, pow_mul, hζL_pow, one_pow, sub_self] at hgeom
          exact (mul_eq_zero.mp hgeom).resolve_right hne
        have hcomm : (∑ k ∈ Finset.range p, (ζL ^ k) ^ j) = ∑ k ∈ Finset.range p, (ζL ^ j) ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
        rw [hcomm, hsum0, zero_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [hp.pos]
  have hres0_mem : res 0 ∈ F := by
    rw [hmemF]
    have h0 := hres_mul 0
    simpa using h0
  have hex_k : ∃ k : ℕ, 0 < k ∧ k < p ∧ res k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ k ∈ Finset.range p, res k = res 0 := by
      rw [Finset.sum_eq_single 0]
      · intro k hk hne
        rw [Finset.mem_range] at hk
        exact hall k (Nat.pos_of_ne_zero hne) hk
      · intro hnot0
        exfalso
        exact hnot0 (Finset.mem_range.mpr hp.pos)
    have hpα_mem : (p : L) * α ∈ F := by
      rw [← hres_sum, hsum_eq]
      exact hres0_mem
    have hp_ne : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hα_eq : α = ((p : F)⁻¹ : F) * ((p : L) * α) := by
      change α = (algebraMap F L (p : F)⁻¹) * ((p : L) * α)
      simp only [map_inv₀, map_natCast]
      rw [inv_mul_cancel_left₀ hp_ne]
    apply hα
    rw [hα_eq]
    exact F.mul_mem ((p : F)⁻¹).2 hpα_mem
  obtain ⟨k, hkpos, hklt, hβ_ne⟩ := hex_k
  let β : L := res k
  let ωL : L := ζL ^ (p - k)
  have hω_mem : ωL ∈ F := F.pow_mem hζL_mem (p - k)
  let ω : F := ⟨ωL, hω_mem⟩
  have hω_ne_one : ωL ≠ 1 := hζ_pow_ne_one (p - k) (by omega) (by omega)
  have hω_pow : ωL ^ p = 1 := by
    dsimp [ωL]
    rw [← pow_mul, mul_comm, pow_mul, hζL_pow, one_pow]
  have hσF_β : σF β = ωL * β := by
    have hm := hres_mul k
    have hprod : ωL * ζL ^ k = 1 := by
      dsimp [ωL]
      rw [← pow_add, Nat.sub_add_cancel hklt.le, hζL_pow]
    calc σF β = (ωL * ζL ^ k) * σF β := by rw [hprod, one_mul]
      _ = ωL * (ζL ^ k * σF β) := by rw [mul_assoc]
      _ = ωL * β := by rw [hm]
  have hβ_not_mem : β ∉ F := by
    intro hmem
    have hfix : σF β = β := (hmemF β).mp hmem
    rw [hσF_β] at hfix
    have := mul_right_cancel₀ hβ_ne (hfix.trans (one_mul β).symm)
    exact hω_ne_one this
  have hβp_mem : β ^ p ∈ F := by
    rw [hmemF, map_pow, hσF_β, mul_pow, hω_pow, one_mul]
  let a : F := ⟨β ^ p, hβp_mem⟩
  have ha_not_pow : ∀ c : F, c ^ p ≠ a := by
    intro c hc
    have hcL : (c : L) ^ p = β ^ p := by
      have := congr_arg (fun x : F => (x : L)) hc
      simpa using this
    have hc_ne : (c : L) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hcL
      exact pow_ne_zero p hβ_ne hcL.symm
    have hdiv_pow : (β / (c : L)) ^ p = 1 := by
      rw [div_pow, ← hcL, div_self (pow_ne_zero p hc_ne)]
    obtain ⟨m, hm⟩ := hroots_unity (β / (c : L)) hdiv_pow
    have hβ_eq : β = (c : L) * ζL ^ m.val := by
      rw [← hm, mul_div_cancel₀ _ hc_ne]
    apply hβ_not_mem
    rw [hβ_eq]
    exact F.mul_mem c.2 (F.pow_mem hζL_mem m.val)
  -- Step 4: Take γ in L with γ^p = β and analyze its norm Nγ in F
  obtain ⟨γ, hγ⟩ := exists_root_of_X_pow_sub_C p hp.pos β
  have hγ_ne : γ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hγ
    exact hβ_ne hγ.symm
  let Nγ : L := ∏ j ∈ Finset.range p, (σF ^ j) γ
  have hNγ_mem : Nγ ∈ F := by
    rw [hmemF]
    calc σF Nγ = ∏ j ∈ Finset.range p, (σF ^ (j + 1)) γ := by
            simp only [Nγ, map_prod]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [pow_succ', AlgEquiv.mul_apply]
      _ = ∏ j ∈ Finset.range p, (σF ^ j) γ := by
            apply prod_range_shift (fun j => (σF ^ j) γ) p
            · rw [hσF_p, pow_zero, AlgEquiv.one_apply]
            · simp [hγ_ne]
  let nF : F := ⟨Nγ, hNγ_mem⟩
  have hσF_pow_β : ∀ j : ℕ, (σF ^ j) β = ωL ^ j * β := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, (hmemF ωL).mp hω_mem, hσF_β]
      ring
  have hNγ_pow : Nγ ^ p = ωL ^ (∑ j ∈ Finset.range p, j) * β ^ p := by
    calc Nγ ^ p = ∏ j ∈ Finset.range p, ((σF ^ j) γ) ^ p := by
            simp only [Nγ, Finset.prod_pow]
      _ = ∏ j ∈ Finset.range p, (σF ^ j) (γ ^ p) := by
            refine Finset.prod_congr rfl fun j _ => (map_pow (σF ^ j) γ p).symm
      _ = ∏ j ∈ Finset.range p, (ωL ^ j * β) := by
            refine Finset.prod_congr rfl fun j _ => by rw [hγ, hσF_pow_β]
      _ = (∏ j ∈ Finset.range p, ωL ^ j) * (∏ _j ∈ Finset.range p, β) := Finset.prod_mul_distrib
      _ = ωL ^ (∑ j ∈ Finset.range p, j) * β ^ p := by
            rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_range]
  by_cases hp2 : p = 2
  · -- Case p = 2: prove -1 is not a square in F, then every sum of 2 squares is a square in F
    have hω_neg_one : ωL = -1 := by
      have hfac : (ωL - 1) * (ωL + 1) = 0 := by
        have h2 : ωL ^ 2 = 1 := by simpa [hp2] using hω_pow
        linear_combination h2
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact False.elim (hω_ne_one (sub_eq_zero.mp hsub))
      · exact eq_neg_of_add_eq_zero_left hadd
    have hnF_sq : nF ^ 2 = -a := by
      apply Subtype.ext
      have hsum2 : ∑ j ∈ Finset.range 2, j = 1 := by decide
      have hN2 : Nγ ^ 2 = - (β ^ 2) := by
        have htmp := hNγ_pow
        simp only [hp2, hsum2, hω_neg_one, pow_one, neg_one_mul] at htmp
        exact htmp
      simpa [nF, a, hp2] using hN2
    have hneg1_not_sq : ∀ u : F, u ^ 2 ≠ -1 := by
      intro u hu
      apply ha_not_pow (u * nF)
      rw [hp2, mul_pow, hu, hnF_sq]
      ring
    -- Let i in L satisfy i^2 = -1
    obtain ⟨iL, hiL⟩ := exists_root_of_X_pow_sub_C 2 (by decide) (-1 : L)
    have hiL_ne : iL ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hiL
      exact neg_ne_zero.mpr one_ne_zero hiL.symm
    have hiL_not_mem : iL ∉ F := by
      intro hmem
      apply hneg1_not_sq ⟨iL, hmem⟩
      apply Subtype.ext
      simpa using hiL
    have hσF_iL : σF iL = -iL := by
      have hsq : (σF iL) ^ 2 = iL ^ 2 := by
        rw [← map_pow, hiL, map_neg, map_one]
      have hfac : (σF iL - iL) * (σF iL + iL) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with hsub | hadd
      · exact False.elim (hiL_not_mem ((hmemF iL).mpr (sub_eq_zero.mp hsub)))
      · exact eq_neg_of_add_eq_zero_left hadd
    have hσF_invol : ∀ w : L, σF (σF w) = w := by
      intro w
      have h2 := hσF_p w
      rw [hp2, sq, AlgEquiv.mul_apply] at h2
      exact h2
    have hdecomp : ∀ w : L, ∃ u v : F, w = (u : L) + (v : L) * iL := by
      intro w
      have h2ne : (2 : L) ≠ 0 := by norm_num
      let uL : L := (w + σF w) / 2
      let vL : L := (w - σF w) / (2 * iL)
      have hu_mem : uL ∈ F := by
        rw [hmemF]
        dsimp [uL]
        rw [map_div₀, map_add, hσF_invol, map_ofNat, add_comm]
      have hv_mem : vL ∈ F := by
        rw [hmemF]
        dsimp [vL]
        rw [map_div₀, map_sub, hσF_invol, map_mul, map_ofNat, hσF_iL]
        have hden : (2 : L) * -iL = -(2 * iL) := by ring
        rw [hden, div_neg, ← neg_div, neg_sub]
      refine ⟨⟨uL, hu_mem⟩, ⟨vL, hv_mem⟩, ?_⟩
      dsimp [uL, vL]
      have h1 : (w - σF w) / (2 * iL) * iL = (w - σF w) / 2 := by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hiL_ne]
      rw [h1, ← add_div]
      have h2 : (w + σF w) + (w - σF w) = 2 * w := by ring
      rw [h2, mul_div_cancel_left₀ w h2ne]
    have htwo_sq : ∀ x y : F, ∃ s : F, x ^ 2 + y ^ 2 = s ^ 2 := by
      intro x y
      obtain ⟨w, hw⟩ := exists_root_of_X_pow_sub_C 2 (by decide) ((x : L) + (y : L) * iL)
      obtain ⟨u, v, hwu⟩ := hdecomp w
      have hσw : σF w = (u : L) - (v : L) * iL := by
        rw [hwu, map_add, map_mul, (hmemF u).mp u.2, (hmemF v).mp v.2, hσF_iL]
        ring
      have hwprod : w * σF w = ((u ^ 2 + v ^ 2 : F) : L) := by
        rw [hσw, hwu]
        have hcalc : ((u : L) + (v : L) * iL) * ((u : L) - (v : L) * iL) =
            (u : L) ^ 2 - (v : L) ^ 2 * iL ^ 2 := by ring
        rw [hcalc, hiL]
        push_cast
        ring
      have hsq_eq : (w * σF w) ^ 2 = ((x ^ 2 + y ^ 2 : F) : L) := by
        have hσw2 : (σF w) ^ 2 = (x : L) - (y : L) * iL := by
          rw [← map_pow, hw, map_add, map_mul, (hmemF x).mp x.2, (hmemF y).mp y.2, hσF_iL]
          ring
        rw [mul_pow, hw, hσw2]
        have hcalc : ((x : L) + (y : L) * iL) * ((x : L) - (y : L) * iL) =
            (x : L) ^ 2 - (y : L) ^ 2 * iL ^ 2 := by ring
        rw [hcalc, hiL]
        push_cast
        ring
      refine ⟨u ^ 2 + v ^ 2, ?_⟩
      apply Subtype.ext
      rw [hwprod] at hsq_eq
      simpa using hsq_eq.symm
    obtain ⟨z, hz⟩ := h8F
    obtain ⟨s, hs⟩ := sum_sq_is_square_of_two_sq htwo_sq 8 z
    exact hneg1_not_sq s (hs.symm.trans hz)
  · -- Case p != 2 (p odd prime): p | sum_{j < p} j, so nF^p = a, contradiction
    have hodd : Odd p := hp.odd_of_ne_two hp2
    rcases hodd with ⟨r, hr⟩
    have hsum_id : 2 * (∑ j ∈ Finset.range p, j) = p * (p - 1) := by
      rw [mul_comm]
      exact Finset.sum_range_id_mul_two p
    have hsub : p - 1 = 2 * r := by omega
    have hsum_eq : ∑ j ∈ Finset.range p, j = p * r := by
      rw [hsub, ← mul_assoc, mul_comm p 2, mul_assoc] at hsum_id
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hsum_id
    have hω_sum : ωL ^ (∑ j ∈ Finset.range p, j) = 1 := by
      rw [hsum_eq, pow_mul, hω_pow, one_pow]
    apply ha_not_pow nF
    apply Subtype.ext
    simpa [nF, a, hω_sum] using hNγ_pow

/-! ### Branch 3: Baldwin-Saxton (1976) / Macintyre (1971) Additive Connectedness -/

private def scaleFormula (m : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin m)) :
    Language.ring.Formula (Fin 1 ⊕ Fin (m + 1)) :=
  let g : (Fin 1 ⊕ Fin m) → (Fin 1 ⊕ Fin (m + 1)) ⊕ Fin 1 :=
    Sum.elim (fun _ => Sum.inr 0) (fun k => Sum.inl (Sum.inr k.succ))
  let φ' : Language.ring.BoundedFormula (Fin 1 ⊕ Fin (m + 1)) 1 := BoundedFormula.relabel g φ
  let tc : Language.ring.Term ((Fin 1 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inr 0))
  let tx : Language.ring.Term ((Fin 1 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inl (Sum.inl 0))
  let tt : Language.ring.Term ((Fin 1 ⊕ Fin (m + 1)) ⊕ Fin 1) := Term.var (Sum.inr 0)
  (((tc * tt).bdEqual tx) ⊓ φ').ex

private lemma realize_scaleFormula (K : Type) [Field K] (m : ℕ)
    (φ : Language.ring.Formula (Fin 1 ⊕ Fin m)) (p : Fin m → K) (x c : K) :
    letI := FirstOrder.Ring.compatibleRingOfRing K
    (scaleFormula m φ).Realize (Sum.elim (fun _ => x) (Fin.cons c p)) ↔
      ∃ t : K, c * t = x ∧ φ.Realize (Sum.elim (fun _ => t) p) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  change BoundedFormula.Realize (scaleFormula m φ) (Sum.elim (fun _ => x) (Fin.cons c p)) default ↔ _
  simp only [scaleFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_mul, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, BoundedFormula.realize_relabel]
  refine exists_congr fun t => and_congr ?_ ?_
  · simp [Fin.snoc]
  · have harg :
        Sum.elim (Sum.elim (fun _ : Fin 1 => x) (Fin.cons c p))
            (Fin.snoc (default : Fin 0 → K) t ∘ Fin.castAdd 0) ∘
          Sum.elim (fun _ : Fin 1 => Sum.inr (0 : Fin 1))
            (fun k : Fin m => Sum.inl (Sum.inr k.succ)) =
        Sum.elim (fun _ : Fin 1 => t) p := by
      ext u
      rcases u with i | k
      · simp [Fin.snoc]
      · simp
    have hxs : ((Fin.snoc (default : Fin 0 → K) t : Fin 1 → K) ∘
        (Fin.natAdd 1 : Fin 0 → Fin 1)) = default :=
      Subsingleton.elim _ _
    rw [harg, hxs]
    rfl

private def scaleSubgroup {K : Type} [Field K] (H : AddSubgroup K) (c : K) : AddSubgroup K :=
  H.comap (AddMonoidHom.mulLeft c⁻¹)

private lemma mem_scaleSubgroup_iff {K : Type} [Field K] (H : AddSubgroup K) (c x : K) :
    x ∈ scaleSubgroup H c ↔ c⁻¹ * x ∈ H := Iff.rfl

private noncomputable def quotient_scaleSubgroup_equiv {K : Type} [Field K] (H : AddSubgroup K)
    {c : K} (hc : c ≠ 0) :
    (K ⧸ scaleSubgroup H c) ≃+ (K ⧸ H) := by
  let f : K →+ K ⧸ H := (QuotientAddGroup.mk' H).comp (AddMonoidHom.mulLeft c⁻¹)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨c * y, ?_⟩
    change QuotientAddGroup.mk (c⁻¹ * (c * y)) = QuotientAddGroup.mk y
    rw [inv_mul_cancel_left₀ hc]
  have hker : f.ker = scaleSubgroup H c := by
    ext x
    change QuotientAddGroup.mk (c⁻¹ * x) = (0 : K ⧸ H) ↔ c⁻¹ * x ∈ H
    exact QuotientAddGroup.eq_zero_iff (c⁻¹ * x)
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)

private lemma nat_exists_max_of_bdd (P : ℕ → Prop) (B : ℕ)
    (hne : ∃ k, P k) (hbdd : ∀ k, P k → k ≤ B) :
    ∃ k, P k ∧ ∀ m, P m → m ≤ k := by
  classical
  let s : Finset ℕ := (Finset.range (B + 1)).filter P
  have hs : s.Nonempty := by
    rcases hne with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd k hk)), hk⟩⟩
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image s id hs
  refine ⟨k, (Finset.mem_filter.mp hk_mem).2, fun m hm => ?_⟩
  exact hk_max m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd m hm)), hm⟩)

private lemma stable_charZero_addSubgroup_eq_top (K : Type) [Field K] [CharZero K]
    (hstab : IsStableField K) (m : ℕ)
    (φ : FirstOrder.Language.ring.Formula (Fin 1 ⊕ Fin m)) (p : Fin m → K)
    (H : AddSubgroup K) (hHfin : Finite (K ⧸ H))
    (hHdef : letI := FirstOrder.Ring.compatibleRingOfRing K
      ∀ x : K, x ∈ H ↔ φ.Realize (Sum.elim (fun _ => x) p)) :
    H = ⊤ := by
  classical
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  have hdef_scale : ∀ (c : K), c ≠ 0 → ∀ x : K,
      x ∈ scaleSubgroup H c ↔
        (scaleFormula m φ).Realize (Sum.elim (fun _ => x) (Fin.cons c p)) := by
    intro c hc x
    rw [realize_scaleFormula, mem_scaleSubgroup_iff]
    constructor
    · intro hx
      exact ⟨c⁻¹ * x, mul_inv_cancel_left₀ hc x, (hHdef (c⁻¹ * x)).mp hx⟩
    · rintro ⟨t, hct, ht⟩
      have ht_eq : t = c⁻¹ * x := by
        rw [← hct, inv_mul_cancel_left₀ hc]
      rw [← ht_eq]
      exact (hHdef t).mpr ht
  obtain ⟨N, hN⟩ := hstab 1 (m + 1) (scaleFormula m φ)
  -- No irredundant N-tuple of nonzero scalings can exist
  have hno_irred : ∀ (c : Fin N → K), (∀ i, c i ≠ 0) →
      ¬ (∀ i : Fin N, ∃ x : K, (∀ j : Fin N, j ≠ i → x ∈ scaleSubgroup H (c j)) ∧
          x ∉ scaleSubgroup H (c i)) := by
    intro c hc hirred
    choose x hx_mem hx_not using hirred
    let s : Fin N → K := fun i => ∑ k ∈ Finset.univ.filter (· ≤ i), x k
    apply hN
    refine ⟨fun i _ => s i, fun j => Fin.cons (c j) p, fun i j => ?_⟩
    rw [← hdef_scale (c j) (hc j) (s i)]
    constructor
    · intro hs_mem
      by_contra hnotlt
      have hle : j ≤ i := le_of_not_gt hnotlt
      have hj_in : j ∈ Finset.univ.filter (· ≤ i) := by simp [hle]
      have hsplit : s i = x j + ∑ k ∈ (Finset.univ.filter (· ≤ i)).erase j, x k := by
        dsimp [s]
        exact (Finset.add_sum_erase _ _ hj_in).symm
      have hrest_mem :
          (∑ k ∈ (Finset.univ.filter (· ≤ i)).erase j, x k) ∈ scaleSubgroup H (c j) := by
        apply AddSubgroup.sum_mem
        intro k hk
        exact hx_mem k j (Finset.ne_of_mem_erase hk).symm
      have hxj : x j ∈ scaleSubgroup H (c j) := by
        have hsub := (scaleSubgroup H (c j)).sub_mem hs_mem hrest_mem
        rw [hsplit, add_sub_cancel_right] at hsub
        exact hsub
      exact hx_not j hxj
    · intro hlt
      dsimp [s]
      apply AddSubgroup.sum_mem
      intro k hk
      have hki : k ≤ i := (Finset.mem_filter.mp hk).2
      have hkj : j ≠ k := ne_of_gt (lt_of_le_of_lt hki hlt)
      exact hx_mem k j hkj
  -- Every finite intersection of scaleSubgroup H c (c != 0) reduces to < N terms
  have hred : ∀ S : Finset K, (∀ c ∈ S, c ≠ 0) →
      ∃ T : Finset K, T ⊆ S ∧ T.card < N ∧
        (⨅ c ∈ T, scaleSubgroup H c) = (⨅ c ∈ S, scaleSubgroup H c) := by
    intro S hS
    let Pset : Finset (Finset K) :=
      S.powerset.filter (fun T => (⨅ c ∈ T, scaleSubgroup H c) = (⨅ c ∈ S, scaleSubgroup H c))
    have hPne : Pset.Nonempty :=
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, rfl⟩⟩
    obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image Pset Finset.card hPne
    have hTsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
    have hTeq : (⨅ c ∈ T, scaleSubgroup H c) = (⨅ c ∈ S, scaleSubgroup H c) :=
      (Finset.mem_filter.mp hT_mem).2
    refine ⟨T, hTsub, ?_, hTeq⟩
    by_contra hnotlt
    have hle : N ≤ T.card := Nat.le_of_not_lt hnotlt
    let eT : T ≃ Fin T.card := T.equivFin
    let c : Fin N → K := fun i => (eT.symm (Fin.castLE hle i)).1
    have hc_mem : ∀ i, c i ∈ T := fun i => (eT.symm (Fin.castLE hle i)).2
    have hc_ne : ∀ i, c i ≠ 0 := fun i => hS (c i) (hTsub (hc_mem i))
    have hc_inj : Function.Injective c := by
      intro i j hij
      have hsub : eT.symm (Fin.castLE hle i) = eT.symm (Fin.castLE hle j) := Subtype.ext hij
      have hcast := eT.symm.injective hsub
      exact Fin.ext (by simpa using congr_arg Fin.val hcast)
    apply hno_irred c hc_ne
    intro i
    have hnot_le : ¬ ((⨅ d ∈ T.erase (c i), scaleSubgroup H d) ≤ scaleSubgroup H (c i)) := by
      intro hle_i
      have herase_eq :
          (⨅ d ∈ T.erase (c i), scaleSubgroup H d) = (⨅ d ∈ S, scaleSubgroup H d) := by
        rw [← hTeq]
        apply le_antisymm
        · refine le_iInf fun d => le_iInf fun hd => ?_
          by_cases hdc : d = c i
          · subst hdc; exact hle_i
          · exact iInf₂_le d (Finset.mem_erase.mpr ⟨hdc, hd⟩)
        · refine le_iInf fun d => le_iInf fun hd => ?_
          exact iInf₂_le d (Finset.mem_of_mem_erase hd)
      have herase_mem : T.erase (c i) ∈ Pset :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hTsub), herase_eq⟩
      have hcard_le := hT_min (T.erase (c i)) herase_mem
      have hcard_lt : (T.erase (c i)).card < T.card := Finset.card_erase_lt_of_mem (hc_mem i)
      omega
    obtain ⟨x, hx_in, hx_out⟩ := SetLike.not_le_iff_exists.mp hnot_le
    refine ⟨x, fun j hji => ?_, hx_out⟩
    have hmem_erase : c j ∈ T.erase (c i) :=
      Finset.mem_erase.mpr ⟨fun hEq => hji (hc_inj hEq), hc_mem j⟩
    have hinf_le : (⨅ d ∈ T.erase (c i), scaleSubgroup H d) ≤ scaleSubgroup H (c j) :=
      iInf₂_le (c j) hmem_erase
    exact hinf_le hx_in
  -- Index bound: every finite intersection has finite quotient of cardinality <= q^N
  let q : ℕ := Nat.card (K ⧸ H)
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')
  have hindex_bound : ∀ S : Finset K, (∀ c ∈ S, c ≠ 0) →
      Finite (K ⧸ ⨅ c ∈ S, scaleSubgroup H c) ∧
      Nat.card (K ⧸ ⨅ c ∈ S, scaleSubgroup H c) ≤ q ^ N := by
    intro S hS
    obtain ⟨T, hTsub, hTcard, hTeq⟩ := hred S hS
    rw [← hTeq]
    let J : AddSubgroup K := ⨅ c ∈ T, scaleSubgroup H c
    let Φ : K →+ (∀ c : T, K ⧸ scaleSubgroup H c.1) :=
      { toFun := fun x c => QuotientAddGroup.mk x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hker : Φ.ker = J := by
      ext x
      simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply, J, AddSubgroup.mem_iInf]
      constructor
      · intro hx c hc
        exact (QuotientAddGroup.eq_zero_iff x).mp (hx ⟨c, hc⟩)
      · intro hx c
        exact (QuotientAddGroup.eq_zero_iff x).mpr (hx c.1 c.2)
    have hfin_each : ∀ c : T, Finite (K ⧸ scaleSubgroup H c.1) := fun c =>
      Finite.of_equiv (K ⧸ H) (quotient_scaleSubgroup_equiv H (hS c.1 (hTsub c.2))).symm.toEquiv
    have : ∀ c : T, Fintype (K ⧸ scaleSubgroup H c.1) := fun c => Fintype.ofFinite _
    let e_range : (K ⧸ J) ≃+ Φ.range :=
      (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
        (QuotientAddGroup.quotientKerEquivRange Φ)
    have hinj : Function.Injective (fun x : K ⧸ J => (e_range x : ∀ c : T, K ⧸ scaleSubgroup H c.1)) :=
      Subtype.val_injective.comp e_range.injective
    have hfinJ : Finite (K ⧸ J) := Finite.of_injective _ hinj
    have hcard_le : Nat.card (K ⧸ J) ≤ Nat.card (∀ c : T, K ⧸ scaleSubgroup H c.1) :=
      Nat.card_le_card_of_injective _ hinj
    have hcard_pi : Nat.card (∀ c : T, K ⧸ scaleSubgroup H c.1) = q ^ T.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      have hconst : ∀ c : T, Fintype.card (K ⧸ scaleSubgroup H c.1) = q := by
        intro c
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (quotient_scaleSubgroup_equiv H (hS c.1 (hTsub c.2))).toEquiv
      simp [hconst]
    have hpow_le : q ^ T.card ≤ q ^ N := Nat.pow_le_pow_right hq_pos hTcard.le
    exact ⟨hfinJ, hcard_le.trans (hcard_pi ▸ hpow_le)⟩
  -- Maximize Nat.card (K ⧸ ⨅ c ∈ S, scaleSubgroup H c) over finite S subset K*
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset K, (∀ c ∈ S, c ≠ 0) ∧ k = Nat.card (K ⧸ ⨅ c ∈ S, scaleSubgroup H c)
  have hPne : ∃ k, P k := ⟨Nat.card (K ⧸ ⨅ c ∈ (∅ : Finset K), scaleSubgroup H c), ∅, by simp, rfl⟩
  have hPbdd : ∀ k, P k → k ≤ q ^ N := by
    rintro k ⟨S, hS, rfl⟩
    exact (hindex_bound S hS).2
  obtain ⟨M, ⟨S₀, hS₀, hM_eq⟩, hM_max⟩ := nat_exists_max_of_bdd P (q ^ N) hPne hPbdd
  let J : AddSubgroup K := ⨅ c ∈ S₀, scaleSubgroup H c
  have hfinJ : Finite (K ⧸ J) := (hindex_bound S₀ hS₀).1
  -- J <= scaleSubgroup H a for every a != 0
  have hJ_le : ∀ a : K, a ≠ 0 → J ≤ scaleSubgroup H a := by
    intro a ha
    let S₁ : Finset K := insert a S₀
    have hS₁ : ∀ c ∈ S₁, c ≠ 0 := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc₀
      · exact ha
      · exact hS₀ c hc₀
    let J₁ : AddSubgroup K := ⨅ c ∈ S₁, scaleSubgroup H c
    have hfinJ₁ : Finite (K ⧸ J₁) := (hindex_bound S₁ hS₁).1
    have hJ₁_le_J : J₁ ≤ J := by
      refine le_iInf fun c => le_iInf fun hc => ?_
      exact iInf₂_le c (Finset.mem_insert_of_mem hc)
    have hJ₁_le_a : J₁ ≤ scaleSubgroup H a := iInf₂_le a (Finset.mem_insert_self a S₀)
    let π : (K ⧸ J₁) →+ (K ⧸ J) := QuotientAddGroup.map J₁ J (AddMonoidHom.id K) hJ₁_le_J
    have hπ_surj : Function.Surjective π := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    have : Fintype (K ⧸ J₁) := Fintype.ofFinite _
    have : Fintype (K ⧸ J) := Fintype.ofFinite _
    have hcard_ge : Fintype.card (K ⧸ J) ≤ Fintype.card (K ⧸ J₁) :=
      Fintype.card_le_of_surjective π hπ_surj
    have hcard_le : Fintype.card (K ⧸ J₁) ≤ Fintype.card (K ⧸ J) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hM_eq]
      exact hM_max _ ⟨S₁, hS₁, rfl⟩
    have hcard_eq : Fintype.card (K ⧸ J₁) = Fintype.card (K ⧸ J) :=
      le_antisymm hcard_le hcard_ge
    have hπ_bij : Function.Bijective π :=
      (Fintype.bijective_iff_surjective_and_card π).mpr ⟨hπ_surj, hcard_eq⟩
    intro x hx
    have hπx : π (QuotientAddGroup.mk x) = π 0 := by
      change QuotientAddGroup.mk x = (0 : K ⧸ J)
      exact (QuotientAddGroup.eq_zero_iff x).mpr hx
    have hx0 : (QuotientAddGroup.mk x : K ⧸ J₁) = 0 := hπ_bij.1 hπx
    exact hJ₁_le_a ((QuotientAddGroup.eq_zero_iff x).mp hx0)
  -- Since K is infinite and K / J is finite, J contains a nonzero element x0
  have hex_nz : ∃ x₀ ∈ J, x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (QuotientAddGroup.mk : K → K ⧸ J) := by
      intro x y hxy
      have hsub : -x + y ∈ J := (QuotientAddGroup.eq).mp hxy
      have h0 : -x + y = 0 := hall (-x + y) hsub
      exact neg_add_eq_zero.mp h0
    have hfinK : Finite K := Finite.of_injective _ hinj
    exact not_finite K
  obtain ⟨x₀, hx₀J, hx₀_ne⟩ := hex_nz
  ext y
  simp only [AddSubgroup.mem_top, iff_true]
  by_cases hy : y = 0
  · rw [hy]; exact H.zero_mem
  · have ha_ne : x₀ * y⁻¹ ≠ 0 := mul_ne_zero hx₀_ne (inv_ne_zero hy)
    have hx_in : x₀ ∈ scaleSubgroup H (x₀ * y⁻¹) := hJ_le (x₀ * y⁻¹) ha_ne hx₀J
    rw [mem_scaleSubgroup_iff] at hx_in
    have heq : (x₀ * y⁻¹)⁻¹ * x₀ = y := by
      field_simp [hx₀_ne, hy]
    rwa [heq] at hx_in

end OMA.StableFieldH1Proof

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R1_H1_R1.H1 := by
  intro K _ _ hstab hcases
  rcases hcases with hfin | hnosq | hsub
  · exact OMA.StableFieldH1Proof.isAlgClosed_of_finiteDimensional_algebraicClosure K hstab hfin
  · exact False.elim (hnosq (OMA.StableFieldH1Proof.stable_neg_one_eq_sum_eight_squares K hstab))
  · rcases hsub with ⟨m, φ, p, H, hHne, hHfin, hHdef⟩
    exact False.elim (hHne (OMA.StableFieldH1Proof.stable_charZero_addSubgroup_eq_top K hstab m φ p H hHfin hHdef))
