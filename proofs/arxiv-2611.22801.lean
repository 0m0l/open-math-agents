import OMAStatements.S_arxiv_2611_22801

-- Proof of arxiv-2611.22801 (Proposition `prop:reduced-discriminant`).
-- Credit: @laurilehtinen

namespace OMA.Arx261122801Proof

open OMA.S_arxiv_2611_22801

section
variable {k : ℕ} {m : Fin k → ℕ}

private abbrev M (k : ℕ) (m : Fin k → ℕ) := MvPolynomial (Coord k m) ℂ

private lemma prodVars_ne_zero (k : ℕ) (m : Fin k → ℕ) : prodVars k m ≠ 0 := by
  unfold prodVars
  exact Finset.prod_ne_zero_iff.mpr fun x _ => MvPolynomial.X_ne_zero x

private lemma algebraMap_injective (k : ℕ) (m : Fin k → ℕ) :
    Function.Injective (algebraMap (M k m) (LaurentRing k m)) :=
  IsLocalization.injective (LaurentRing k m)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (prodVars_ne_zero k m)))

private lemma laurent_isDomain (k : ℕ) (m : Fin k → ℕ) :
    IsDomain (LaurentRing k m) :=
  IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (prodVars_ne_zero k m)))

private lemma weylHom_algebraMap (σ : WeylGrp k m) (P : M k m) :
    weylHom σ (algebraMap (M k m) (LaurentRing k m) P) =
      algebraMap (M k m) (LaurentRing k m) (MvPolynomial.rename (wAct σ) P) := by
  simp [weylHom, IsLocalization.Away.liftAlgHom_apply]

private lemma evalTorus_algebraMap (z : Torus k m) (P : M k m) :
    evalTorus k m z (algebraMap (M k m) (LaurentRing k m) P) =
      MvPolynomial.eval (fun x => (z x : ℂ)) P := by
  simp [evalTorus, IsLocalization.Away.liftAlgHom_apply]

private lemma rename_prodVars (σ : WeylGrp k m) :
    MvPolynomial.rename (wAct σ) (prodVars k m) = prodVars k m := by
  simp only [prodVars, map_prod, MvPolynomial.rename_X]
  exact Equiv.prod_comp (wAct σ) (fun x : Coord k m => MvPolynomial.X x)

private lemma eval_eq_zero_of_ne_zero {S : Type*} [Fintype S] (P : MvPolynomial S ℂ)
    (h : ∀ z : S → ℂ, (∀ s, z s ≠ 0) → MvPolynomial.eval z P = 0) : P = 0 := by
  have hprod : P * ∏ s : S, MvPolynomial.X s = 0 := by
    apply MvPolynomial.funext
    intro z
    by_cases hz : ∀ s, z s ≠ 0
    · simp [map_mul, h z hz]
    · push Not at hz
      obtain ⟨s, hs⟩ := hz
      have hp : MvPolynomial.eval z (∏ t : S, MvPolynomial.X t) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs])
      simp [map_mul, hp]
  have hpne : (∏ s : S, (MvPolynomial.X s : MvPolynomial S ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ => MvPolynomial.X_ne_zero s
  exact (mul_eq_zero.mp hprod).resolve_right hpne

private noncomputable def splitVar (x : Coord k m) :
    M k m ≃ₐ[ℂ] Polynomial (MvPolynomial {w : Coord k m // w ≠ x} ℂ) := by
  classical
  refine AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun w =>
      if h : w = x then Polynomial.X else Polynomial.C (MvPolynomial.X ⟨w, h⟩))
    (Polynomial.aevalTower
      (MvPolynomial.rename (Subtype.val : {w : Coord k m // w ≠ x} → Coord k m))
      (MvPolynomial.X x))
    ?_ ?_
  · apply Polynomial.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro w
      simp [w.property]
    · simp
  · apply MvPolynomial.algHom_ext
    intro w
    by_cases h : w = x
    · simp [h]
    · simp [h]

private lemma eval_splitVar_eval (x y : Coord k m) (hyx : y ≠ x)
    (P : M k m) (z : {w : Coord k m // w ≠ x} → ℂ) :
    MvPolynomial.eval z
      ((splitVar x P).eval (MvPolynomial.X ⟨y, hyx⟩)) =
      MvPolynomial.eval (fun w => if h : w = x then z ⟨y, hyx⟩ else z ⟨w, h⟩) P := by
  classical
  let lhs : M k m →ₐ[ℂ] ℂ :=
    (MvPolynomial.aeval z).comp
      ((Polynomial.aevalTower (AlgHom.id ℂ (MvPolynomial {w : Coord k m // w ≠ x} ℂ))
        (MvPolynomial.X ⟨y, hyx⟩ : MvPolynomial {w : Coord k m // w ≠ x} ℂ)).comp
        (splitVar x).toAlgHom)
  let rhs : M k m →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (fun w => if h : w = x then z ⟨y, hyx⟩ else z ⟨w, h⟩)
  have heq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro w
    by_cases h : w = x
    · simp [lhs, rhs, splitVar, h]
    · simp [lhs, rhs, splitVar, h]
  have := congrArg (fun f : M k m →ₐ[ℂ] ℂ => f P) heq
  have htw : ∀ q : Polynomial (MvPolynomial {w : Coord k m // w ≠ x} ℂ),
      Polynomial.aevalTower (AlgHom.id ℂ _) (MvPolynomial.X ⟨y, hyx⟩) q =
        q.eval (MvPolynomial.X ⟨y, hyx⟩) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n r => simp [← Polynomial.C_mul_X_pow_eq_monomial]
  simpa [lhs, rhs, MvPolynomial.aeval_eq_eval, htw] using this

private lemma splitVar_sub (x y : Coord k m) (hyx : y ≠ x) :
    splitVar x (MvPolynomial.X x - MvPolynomial.X y) =
      Polynomial.X - Polynomial.C (MvPolynomial.X ⟨y, hyx⟩) := by
  classical
  simp [splitVar, hyx]

private lemma dvd_of_eval_eq_zero (x y : Coord k m) (hyx : y ≠ x) (P : M k m)
    (h : ∀ z : Coord k m → ℂ, (∀ w, z w ≠ 0) → z x = z y → MvPolynomial.eval z P = 0) :
    (MvPolynomial.X x - MvPolynomial.X y) ∣ P := by
  classical
  have hev : (splitVar x P).eval (MvPolynomial.X ⟨y, hyx⟩) = 0 := by
    apply eval_eq_zero_of_ne_zero
    intro z hz
    rw [eval_splitVar_eval x y hyx P z]
    apply h
    · intro w
      by_cases hw : w = x
      · simp [hw, hz ⟨y, hyx⟩]
      · simp [hw, hz ⟨w, hw⟩]
    · simp [hyx]
  have hdvd : (Polynomial.X - Polynomial.C (MvPolynomial.X ⟨y, hyx⟩)) ∣ splitVar x P :=
    Polynomial.dvd_iff_isRoot.mpr hev
  rw [← splitVar_sub x y hyx] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨(splitVar x).symm Q, ?_⟩
  have := congrArg (splitVar x).symm hQ
  simpa [map_mul] using this

private lemma prime_sub (x y : Coord k m) (hyx : y ≠ x) :
    Prime ((MvPolynomial.X x - MvPolynomial.X y : M k m)) := by
  classical
  let R := MvPolynomial {w : Coord k m // w ≠ x} ℂ
  let c : R := MvPolynomial.X ⟨y, hyx⟩
  have hq : Prime (Polynomial.X - Polynomial.C c : Polynomial R) := by
    rw [← Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero c)]
    let φ : Polynomial R →ₐ[R] R := Polynomial.aeval c
    have hsurj : Function.Surjective φ := fun r => ⟨Polynomial.C r, by simp [φ]⟩
    have hker : RingHom.ker φ.toRingHom = Ideal.span {Polynomial.X - Polynomial.C c} := by
      ext f
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot]
      change Polynomial.eval c f = 0 ↔ Polynomial.eval c f = 0
      rfl
    have : IsDomain (Polynomial R ⧸ Ideal.span {Polynomial.X - Polynomial.C c}) := by
      rw [← hker]
      exact MulEquiv.isDomain R (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv
    exact (Ideal.Quotient.isDomain_iff_prime _).mp this
  have h1 : (splitVar x).symm (Polynomial.X - Polynomial.C c) =
      MvPolynomial.X x - MvPolynomial.X y := by
    rw [← splitVar_sub x y hyx]
    simp
  rw [← h1]
  exact (MulEquiv.prime_iff (splitVar x).symm.toMulEquiv).mpr hq

private def swapWeyl (a : Fin k) (i j : Fin (m a)) : WeylGrp k m :=
  fun b => if h : b = a then h ▸ Equiv.swap i j else Equiv.refl _

private lemma wAct_swap_self_left (a : Fin k) (i j : Fin (m a)) :
    wAct (swapWeyl a i j) ⟨a, i⟩ = ⟨a, j⟩ := by
  simp [wAct, swapWeyl]

private lemma wAct_swap_self_right (a : Fin k) (i j : Fin (m a)) :
    wAct (swapWeyl a i j) ⟨a, j⟩ = ⟨a, i⟩ := by
  simp [wAct, swapWeyl]

private lemma coord_ne_of_snd_ne {a : Fin k} {i j : Fin (m a)} (h : i ≠ j) :
    (⟨a, i⟩ : Coord k m) ≠ ⟨a, j⟩ := fun heq => h (eq_of_heq (Sigma.mk.inj heq).2)

private lemma snd_eq_of_coord_eq {a : Fin k} {i j : Fin (m a)}
    (heq : (⟨a, i⟩ : Coord k m) = ⟨a, j⟩) : i = j := eq_of_heq (Sigma.mk.inj heq).2

private lemma sq_dvd_of_fixed (a : Fin k) (i j : Fin (m a)) (hij : i ≠ j) (P : M k m)
    (hfix : MvPolynomial.rename (wAct (swapWeyl a i j)) P = P)
    (hdvd : (MvPolynomial.X ⟨a, i⟩ - MvPolynomial.X ⟨a, j⟩) ∣ P) :
    (MvPolynomial.X ⟨a, i⟩ - MvPolynomial.X ⟨a, j⟩) ^ 2 ∣ P := by
  obtain ⟨Q, hQ⟩ := hdvd
  let σ := swapWeyl a i j
  have hp_ne : (MvPolynomial.X ⟨a, i⟩ - MvPolynomial.X ⟨a, j⟩ : M k m) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun w => if w = ⟨a, i⟩ then (1 : ℂ) else 0)) h0
    simp [coord_ne_of_snd_ne hij.symm] at this
  have h1 : MvPolynomial.rename (wAct σ) P =
      -(MvPolynomial.X ⟨a, i⟩ - MvPolynomial.X ⟨a, j⟩) * MvPolynomial.rename (wAct σ) Q := by
    rw [hQ, map_mul, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_X,
      wAct_swap_self_left, wAct_swap_self_right]
    ring
  have h2 : (MvPolynomial.X ⟨a, i⟩ - MvPolynomial.X ⟨a, j⟩) * Q =
      (MvPolynomial.X ⟨a, i⟩ - MvPolynomial.X ⟨a, j⟩) * (-MvPolynomial.rename (wAct σ) Q) := by
    rw [← hQ, ← hfix, h1]; ring
  have hQneg : MvPolynomial.rename (wAct σ) Q = -Q := by
    have := mul_left_cancel₀ hp_ne h2
    linear_combination this
  have hQev : ∀ z : Coord k m → ℂ, (∀ w, z w ≠ 0) → z ⟨a, i⟩ = z ⟨a, j⟩ →
      MvPolynomial.eval z Q = 0 := by
    intro z _ heq
    have hz : z ∘ wAct σ = z := by
      funext ⟨b, t⟩
      by_cases hb : b = a
      · subst hb
        by_cases h1 : t = i
        · subst h1; simpa [wAct, σ, swapWeyl] using heq.symm
        · by_cases h2 : t = j
          · subst h2; simpa [wAct, σ, swapWeyl] using heq
          · simp [wAct, σ, swapWeyl, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp [wAct, σ, swapWeyl, hb]
    have hL : MvPolynomial.eval z (MvPolynomial.rename (wAct σ) Q) = MvPolynomial.eval z Q := by
      rw [MvPolynomial.eval_rename, hz]
    rw [hQneg, map_neg] at hL
    linear_combination -hL / 2
  obtain ⟨R, hR⟩ := dvd_of_eval_eq_zero ⟨a, i⟩ ⟨a, j⟩ (coord_ne_of_snd_ne hij.symm) Q hQev
  refine ⟨R, ?_⟩
  rw [hQ, hR]
  ring

private abbrev PairIdx (k : ℕ) (m : Fin k → ℕ) :=
  { t : Σ a : Fin k, Fin (m a) × Fin (m a) // t.2.1 < t.2.2 }

private noncomputable def pLin (t : PairIdx k m) : M k m :=
  MvPolynomial.X ⟨t.1.1, t.1.2.1⟩ - MvPolynomial.X ⟨t.1.1, t.1.2.2⟩

private lemma pLin_not_dvd_of_ne {t s : PairIdx k m} (hne : t ≠ s) :
    ¬ (pLin t ∣ pLin s) := by
  classical
  rintro ⟨Q, hQ⟩
  let x₁ : Coord k m := ⟨t.1.1, t.1.2.1⟩
  let y₁ : Coord k m := ⟨t.1.1, t.1.2.2⟩
  let x₂ : Coord k m := ⟨s.1.1, s.1.2.1⟩
  let y₂ : Coord k m := ⟨s.1.1, s.1.2.2⟩
  have hxy₁ : x₁ ≠ y₁ := coord_ne_of_snd_ne (ne_of_lt t.2)
  have hxy₂ : x₂ ≠ y₂ := coord_ne_of_snd_ne (ne_of_lt s.2)
  have hpick : ∃ z : Coord k m → ℂ, z x₁ = z y₁ ∧ z x₂ ≠ z y₂ := by
    by_cases h1 : x₂ ≠ x₁ ∧ x₂ ≠ y₁
    · exact ⟨fun w => if w = x₂ then 1 else 0, by simp [h1.1.symm, h1.2.symm], by simp [hxy₂.symm]⟩
    · by_cases h2 : y₂ ≠ x₁ ∧ y₂ ≠ y₁
      · exact ⟨fun w => if w = y₂ then 1 else 0, by simp [h2.1.symm, h2.2.symm], by simp [hxy₂]⟩
      · exfalso
        push Not at h1 h2
        apply hne
        have hx2 : x₂ = x₁ ∨ x₂ = y₁ := by
          by_cases he : x₂ = x₁
          · exact Or.inl he
          · exact Or.inr (h1 he)
        have hy2 : y₂ = x₁ ∨ y₂ = y₁ := by
          by_cases he : y₂ = x₁
          · exact Or.inl he
          · exact Or.inr (h2 he)
        cases t with | mk ta ht =>
        cases s with | mk sa hs =>
        cases ta with | mk a₁ p₁ =>
        cases sa with | mk a₂ p₂ =>
        rcases hx2 with hx2 | hx2 <;> rcases hy2 with hy2 | hy2
        · exact absurd (hx2.trans hy2.symm) hxy₂
        · have ha : a₂ = a₁ := (Sigma.mk.inj hx2).1
          subst ha
          have hi : p₂.1 = p₁.1 := snd_eq_of_coord_eq hx2
          have hj : p₂.2 = p₁.2 := snd_eq_of_coord_eq hy2
          exact Subtype.ext (congrArg (Sigma.mk a₂) (Prod.ext hi.symm hj.symm))
        · have ha : a₂ = a₁ := (Sigma.mk.inj hx2).1
          subst ha
          have hi : p₂.1 = p₁.2 := snd_eq_of_coord_eq hx2
          have hj : p₂.2 = p₁.1 := snd_eq_of_coord_eq hy2
          have hlt1 : p₁.1 < p₁.2 := ht
          have hlt2 : p₂.1 < p₂.2 := hs
          exact absurd (hi ▸ hj ▸ hlt2) (not_lt.mpr hlt1.le)
        · exact absurd (hx2.trans hy2.symm) hxy₂
  obtain ⟨z, hz1, hz2⟩ := hpick
  have hev := congrArg (MvPolynomial.eval z) hQ
  simp only [pLin, map_mul, map_sub, MvPolynomial.eval_X] at hev
  change z x₂ - z y₂ = (z x₁ - z y₁) * MvPolynomial.eval z Q at hev
  rw [hz1, sub_self, zero_mul] at hev
  exact hz2 (sub_eq_zero.mp hev)

private lemma prime_pLin (t : PairIdx k m) : Prime (pLin t) :=
  prime_sub ⟨t.1.1, t.1.2.1⟩ ⟨t.1.1, t.1.2.2⟩ (coord_ne_of_snd_ne (ne_of_lt t.2).symm)

private lemma prod_sq_dvd_of_forall_sq_dvd (T : Finset (PairIdx k m)) (P : M k m)
    (h : ∀ t ∈ T, pLin t ^ 2 ∣ P) :
    (∏ t ∈ T, pLin t ^ 2) ∣ P := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t T ht ih =>
    obtain ⟨Q, hQ⟩ := ih fun s hs => h s (Finset.mem_insert_of_mem hs)
    have hpt : Prime (pLin t) := prime_pLin t
    have hndvd : ¬ pLin t ∣ ∏ s ∈ T, pLin s ^ 2 := by
      intro hd
      obtain ⟨s, hs, hds⟩ := (hpt.dvd_finsetProd_iff _).mp hd
      have hds' : pLin t ∣ pLin s := hpt.dvd_of_dvd_pow hds
      exact pLin_not_dvd_of_ne (t := t) (s := s) (fun heq => ht (heq ▸ hs)) hds'
    have hsq : pLin t ^ 2 ∣ (∏ s ∈ T, pLin s ^ 2) * Q := hQ ▸ h t (Finset.mem_insert_self t T)
    have hd1 : pLin t ∣ (∏ s ∈ T, pLin s ^ 2) * Q :=
      dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) hsq
    obtain ⟨Q₁, hQ₁⟩ := (hpt.dvd_or_dvd hd1).resolve_left hndvd
    have hpt_ne : pLin t ≠ 0 := hpt.ne_zero
    have hsq' : pLin t ∣ (∏ s ∈ T, pLin s ^ 2) * Q₁ := by
      obtain ⟨R, hR⟩ := hsq
      refine ⟨R, mul_left_cancel₀ hpt_ne ?_⟩
      calc
        pLin t * ((∏ s ∈ T, pLin s ^ 2) * Q₁) = (∏ s ∈ T, pLin s ^ 2) * (pLin t * Q₁) := by ring
        _ = (∏ s ∈ T, pLin s ^ 2) * Q := by rw [← hQ₁]
        _ = pLin t ^ 2 * R := hR
        _ = pLin t * (pLin t * R) := by ring
    obtain ⟨Q₂, hQ₂⟩ := (hpt.dvd_or_dvd hsq').resolve_left hndvd
    refine ⟨Q₂, ?_⟩
    rw [Finset.prod_insert ht, hQ, hQ₁, hQ₂]
    ring

private lemma prod_pLin_sq_ne_zero (k : ℕ) (m : Fin k → ℕ) :
    (∏ t : PairIdx k m, pLin t ^ 2) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero 2 (prime_pLin t).ne_zero

private lemma deltaRaw_eq_unit_mul (k : ℕ) (m : Fin k → ℕ) :
    ∃ u : (LaurentRing k m)ˣ,
      deltaRaw k m = (u : LaurentRing k m) *
        algebraMap (M k m) (LaurentRing k m) (∏ t : PairIdx k m, pLin t ^ 2) := by
  classical
  let term (a : Fin k) (i j : Fin (m a)) : LaurentRing k m :=
    1 - (varUnit (k := k) (m := m) ⟨a, i⟩ : LaurentRing k m) *
      ((varUnit (k := k) (m := m) ⟨a, j⟩)⁻¹ : (LaurentRing k m)ˣ)
  let uterm (a : Fin k) (i j : Fin (m a)) : (LaurentRing k m)ˣ :=
    -((varUnit (k := k) (m := m) ⟨a, i⟩)⁻¹ * (varUnit (k := k) (m := m) ⟨a, j⟩)⁻¹)
  have hpair : ∀ (a : Fin k) (i j : Fin (m a)),
      term a i j * term a j i =
        (uterm a i j : LaurentRing k m) *
          algebraMap (M k m) (LaurentRing k m)
            ((MvPolynomial.X ⟨a, i⟩ - MvPolynomial.X ⟨a, j⟩) ^ 2) := by
    intro a i j
    have hvi : (varUnit (k := k) (m := m) ⟨a, i⟩ : LaurentRing k m) =
        algebraMap (M k m) (LaurentRing k m) (MvPolynomial.X ⟨a, i⟩) := rfl
    have hvj : (varUnit (k := k) (m := m) ⟨a, j⟩ : LaurentRing k m) =
        algebraMap (M k m) (LaurentRing k m) (MvPolynomial.X ⟨a, j⟩) := rfl
    have hmi : (varUnit (k := k) (m := m) ⟨a, i⟩ : LaurentRing k m) *
        (((varUnit (k := k) (m := m) ⟨a, i⟩)⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) = 1 :=
      Units.mul_inv _
    have hmj : (varUnit (k := k) (m := m) ⟨a, j⟩ : LaurentRing k m) *
        (((varUnit (k := k) (m := m) ⟨a, j⟩)⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) = 1 :=
      Units.mul_inv _
    simp only [term, uterm, Units.val_neg, Units.val_mul, map_pow, map_sub, ← hvi, ← hvj]
    set xi : LaurentRing k m := (varUnit (k := k) (m := m) ⟨a, i⟩ : LaurentRing k m)
    set xj : LaurentRing k m := (varUnit (k := k) (m := m) ⟨a, j⟩ : LaurentRing k m)
    set yi : LaurentRing k m := (((varUnit (k := k) (m := m) ⟨a, i⟩)⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m)
    set yj : LaurentRing k m := (((varUnit (k := k) (m := m) ⟨a, j⟩)⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m)
    have h1 : 1 - xi * yj = (xj - xi) * yj := by
      calc 1 - xi * yj = xj * yj - xi * yj := by rw [hmj]
      _ = (xj - xi) * yj := by ring
    have h2 : 1 - xj * yi = (xi - xj) * yi := by
      calc 1 - xj * yi = xi * yi - xj * yi := by rw [hmi]
      _ = (xi - xj) * yi := by ring
    rw [h1, h2]
    ring
  have hblock : ∀ a : Fin k,
      ∏ p ∈ (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 ≠ p.2),
        term a p.1 p.2 =
      ∏ p ∈ (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 < p.2),
        (term a p.1 p.2 * term a p.2 p.1) := by
    intro a
    have hsplit : (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 ≠ p.2) =
        ((Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 < p.2)) ∪
        ((Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.2 < p.1)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 < p.2))
        ((Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro ⟨i, j⟩ _ h1 h2
      exact lt_asymm h1 h2
    rw [hsplit, Finset.prod_union hdisj]
    have hswap : ∏ p ∈ (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.2 < p.1),
          term a p.1 p.2 =
        ∏ p ∈ (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 < p.2),
          term a p.2 p.1 := by
      refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; cases h; rfl
      · intro ⟨a1, b1⟩ h; exact ⟨(b1, a1), by simpa using h, rfl⟩
      · intro p _; rfl
    rw [hswap, ← Finset.prod_mul_distrib]
  refine ⟨∏ t : PairIdx k m, uterm t.1.1 t.1.2.1 t.1.2.2, ?_⟩
  change (∏ a : Fin k,
    ∏ p ∈ (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 ≠ p.2),
      term a p.1 p.2) = _
  simp_rw [hblock, hpair]
  have hreidx :
      (∏ a : Fin k,
        ∏ p ∈ (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 < p.2),
          (uterm a p.1 p.2 : LaurentRing k m) *
            algebraMap (M k m) (LaurentRing k m)
              ((MvPolynomial.X ⟨a, p.1⟩ - MvPolynomial.X ⟨a, p.2⟩) ^ 2)) =
      ∏ t : PairIdx k m,
        ((uterm t.1.1 t.1.2.1 t.1.2.2 : LaurentRing k m) *
          algebraMap (M k m) (LaurentRing k m) (pLin t ^ 2)) := by
    let F (p : Σ a : Fin k, Fin (m a) × Fin (m a)) : LaurentRing k m :=
      (uterm p.1 p.2.1 p.2.2 : LaurentRing k m) *
        algebraMap (M k m) (LaurentRing k m)
          ((MvPolynomial.X ⟨p.1, p.2.1⟩ - MvPolynomial.X ⟨p.1, p.2.2⟩) ^ 2)
    change (∏ a : Fin k,
      ∏ p ∈ (Finset.univ : Finset (Fin (m a) × Fin (m a))).filter (fun p => p.1 < p.2),
        F ⟨a, p⟩) = ∏ t : PairIdx k m, F t.1
    rw [← Finset.prod_sigma]
    refine Finset.prod_bij (fun p hp => ⟨p, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact hp⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro ⟨p, hp⟩ _
      exact ⟨p, by simp [hp], rfl⟩
    · intro _ _; rfl
  rw [hreidx, Finset.prod_mul_distrib, map_prod, Units.coe_prod]

end

theorem main :
    ∀ (k : ℕ) (m : Fin k → ℕ) (f : invSubalg k m),
      (∀ z : Torus k m, IsCollision k m z → evalTorus k m z f.1 = 0) ↔
      f ∈ Ideal.span ({delta k m} : Set (invSubalg k m)) := by
  intro k m f
  have : IsDomain (LaurentRing k m) := laurent_isDomain k m
  constructor
  · intro hvan
    obtain ⟨⟨P, ⟨s, hs⟩⟩, hP⟩ :=
      IsLocalization.surj (Submonoid.powers (prodVars k m)) f.1
    obtain ⟨N, rfl⟩ := hs
    change f.1 * algebraMap (M k m) (LaurentRing k m) ((prodVars k m) ^ N) =
      algebraMap (M k m) (LaurentRing k m) P at hP
    have hPfix : ∀ σ : WeylGrp k m, MvPolynomial.rename (wAct σ) P = P := by
      intro σ
      apply algebraMap_injective k m
      rw [← weylHom_algebraMap, ← hP, map_mul, f.2 σ, map_pow, map_pow, weylHom_algebraMap,
        rename_prodVars]
    have hPvan : ∀ (a : Fin k) (i j : Fin (m a)), i ≠ j →
        ∀ z : Coord k m → ℂ, (∀ w, z w ≠ 0) → z ⟨a, i⟩ = z ⟨a, j⟩ →
        MvPolynomial.eval z P = 0 := by
      intro a i j hij z hz heq
      let z' : Torus k m := fun w => Units.mk0 (z w) (hz w)
      have hcoll : IsCollision k m z' := ⟨a, i, j, hij, Units.ext heq⟩
      have h1 := congrArg (evalTorus k m z') hP
      simp only [map_mul, hvan z' hcoll, zero_mul, evalTorus_algebraMap] at h1
      exact h1.symm
    have hsq : ∀ t : PairIdx k m, pLin t ^ 2 ∣ P := by
      intro t
      have hij : t.1.2.1 ≠ t.1.2.2 := ne_of_lt t.2
      have hyx : (⟨t.1.1, t.1.2.2⟩ : Coord k m) ≠ ⟨t.1.1, t.1.2.1⟩ :=
        coord_ne_of_snd_ne hij.symm
      have hd1 : pLin t ∣ P :=
        dvd_of_eval_eq_zero ⟨t.1.1, t.1.2.1⟩ ⟨t.1.1, t.1.2.2⟩ hyx P (hPvan t.1.1 t.1.2.1 t.1.2.2 hij)
      exact sq_dvd_of_fixed t.1.1 t.1.2.1 t.1.2.2 hij P (hPfix (swapWeyl t.1.1 t.1.2.1 t.1.2.2)) hd1
    obtain ⟨Q, hQ⟩ := prod_sq_dvd_of_forall_sq_dvd Finset.univ P fun t _ => hsq t
    obtain ⟨u, hdu⟩ := deltaRaw_eq_unit_mul k m
    have hpv_unit : IsUnit (algebraMap (M k m) (LaurentRing k m) ((prodVars k m) ^ N)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (prodVars k m)).pow N
    obtain ⟨v, hv⟩ := hpv_unit
    let g : LaurentRing k m :=
      ((u⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) *
        ((v⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) *
        algebraMap (M k m) (LaurentRing k m) Q
    have hfg : f.1 = deltaRaw k m * g := by
      have hv_mul : algebraMap (M k m) (LaurentRing k m) ((prodVars k m) ^ N) *
          ((v⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) = 1 := by
        rw [← hv]; exact Units.mul_inv v
      have hu_mul : (u : LaurentRing k m) * ((u⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) = 1 :=
        Units.mul_inv u
      calc
        f.1 = f.1 * 1 := by ring
        _ = f.1 * (algebraMap (M k m) (LaurentRing k m) ((prodVars k m) ^ N) *
              ((v⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m)) := by rw [hv_mul]
        _ = (f.1 * algebraMap (M k m) (LaurentRing k m) ((prodVars k m) ^ N)) *
              ((v⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) := by ring
        _ = algebraMap (M k m) (LaurentRing k m) P *
              ((v⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) := by rw [hP]
        _ = algebraMap (M k m) (LaurentRing k m) (∏ t : PairIdx k m, pLin t ^ 2) *
              algebraMap (M k m) (LaurentRing k m) Q *
              ((v⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) := by rw [hQ, map_mul]
        _ = ((u : LaurentRing k m) * ((u⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m)) *
              algebraMap (M k m) (LaurentRing k m) (∏ t : PairIdx k m, pLin t ^ 2) *
              ((v⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) *
              algebraMap (M k m) (LaurentRing k m) Q := by rw [hu_mul]; ring
        _ = deltaRaw k m * g := by rw [hdu]; dsimp [g]; ring
    have hd_ne : deltaRaw k m ≠ 0 := by
      rw [hdu]
      refine mul_ne_zero u.ne_zero ?_
      intro h0
      exact prod_pLin_sq_ne_zero k m (algebraMap_injective k m (by rwa [map_zero]))
    have hg_inv : ∀ σ : WeylGrp k m, weylHom σ g = g := by
      intro σ
      apply mul_left_cancel₀ hd_ne
      calc
        deltaRaw k m * weylHom σ g = weylHom σ (delta k m).1 * weylHom σ g := by
          rw [(delta k m).2 σ]; rfl
        _ = weylHom σ (deltaRaw k m * g) := (map_mul (weylHom σ) (deltaRaw k m) g).symm
        _ = weylHom σ f.1 := by rw [← hfg]
        _ = f.1 := f.2 σ
        _ = deltaRaw k m * g := hfg
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨g, hg_inv⟩, ?_⟩
    exact Subtype.ext hfg
  · rintro hmem z ⟨a, i, j, hij, heq⟩
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hf : f.1 = deltaRaw k m * g.1 := congrArg Subtype.val hg
    rw [hf, map_mul]
    have hdz : evalTorus k m z (deltaRaw k m) = 0 := by
      simp only [deltaRaw, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩) ?_
      simp only [map_sub, map_one, map_mul]
      have hvi : evalTorus k m z (varUnit (k := k) (m := m) ⟨a, i⟩ : LaurentRing k m) =
          (z ⟨a, i⟩ : ℂ) := by
        change evalTorus k m z (algebraMap (M k m) (LaurentRing k m) (MvPolynomial.X ⟨a, i⟩)) = _
        simp [evalTorus_algebraMap]
      have hvj : evalTorus k m z (varUnit (k := k) (m := m) ⟨a, j⟩ : LaurentRing k m) =
          (z ⟨a, j⟩ : ℂ) := by
        change evalTorus k m z (algebraMap (M k m) (LaurentRing k m) (MvPolynomial.X ⟨a, j⟩)) = _
        simp [evalTorus_algebraMap]
      have hinv : evalTorus k m z
          (((varUnit (k := k) (m := m) ⟨a, j⟩)⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) =
          ((z ⟨a, j⟩)⁻¹ : ℂˣ) := by
        have h1 : (varUnit (k := k) (m := m) ⟨a, j⟩ : LaurentRing k m) *
            (((varUnit (k := k) (m := m) ⟨a, j⟩)⁻¹ : (LaurentRing k m)ˣ) : LaurentRing k m) = 1 :=
          Units.mul_inv _
        have h2 := congrArg (evalTorus k m z) h1
        rw [map_mul, map_one, hvj] at h2
        have h3 := congrArg (fun c : ℂ => (((z ⟨a, j⟩)⁻¹ : ℂˣ) : ℂ) * c) h2
        simpa [← mul_assoc] using h3
      rw [hvi, hinv, heq]
      simp
    rw [hdz, zero_mul]

end OMA.Arx261122801Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22801.main :=
  OMA.Arx261122801Proof.main
