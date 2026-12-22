import OMAStatements.S_mo_227342

open OMA.S_mo_227342

lemma mo227342_hom_aeval {p : ℕ} [Fact p.Prime] {n : ℕ} {R : Type*} [CommRing R]
    (φ : ℤ_[p] →+* R) (u : Fin n → ℤ_[p]) (f : MvPolynomial (Fin n) ℤ) :
    φ (MvPolynomial.aeval u f) =
      MvPolynomial.eval (fun i => φ (u i)) (MvPolynomial.map (Int.castRingHom R) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq => simp [hq]

noncomputable def mo227342_Fz {p : ℕ} [Fact p.Prime] {n : ℕ} (z : Fin n → ℤ_[p]) (j : Fin n)
    (f : MvPolynomial (Fin n) ℤ) : Polynomial ℤ_[p] :=
  MvPolynomial.aeval (fun i => if i = j then Polynomial.X else Polynomial.C (z i)) f

lemma mo227342_Fz_eval {p : ℕ} [Fact p.Prime] {n : ℕ} (z : Fin n → ℤ_[p]) (j : Fin n)
    (f : MvPolynomial (Fin n) ℤ) (y : ℤ_[p]) :
    (mo227342_Fz z j f).eval y = MvPolynomial.aeval (Function.update z j y) f ∧
    (Polynomial.derivative (mo227342_Fz z j f)).eval y =
      MvPolynomial.aeval (Function.update z j y) (MvPolynomial.pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [mo227342_Fz]
  | add q r hq hr =>
    refine ⟨?_, ?_⟩
    · simp only [mo227342_Fz, map_add, Polynomial.eval_add] at hq hr ⊢
      rw [hq.1, hr.1]
    · simp only [mo227342_Fz, map_add, Polynomial.eval_add] at hq hr ⊢
      rw [hq.2, hr.2]
  | mul_X q i hq =>
    have e1 : mo227342_Fz z j (q * MvPolynomial.X i) =
        mo227342_Fz z j q * (if i = j then Polynomial.X else Polynomial.C (z i)) := by
      simp [mo227342_Fz]
    rw [e1]
    by_cases hij : i = j
    · subst hij
      refine ⟨?_, ?_⟩
      · simp [hq.1]
      · simp [Polynomial.derivative_mul, hq.1, hq.2, Derivation.leibniz]
        ring
    · refine ⟨?_, ?_⟩
      · simp [hq.1, hij]
      · simp [Polynomial.derivative_mul, hq.2, Derivation.leibniz, hij]
        ring

lemma mo227342_cong {p : ℕ} [Fact p.Prime] {n : ℕ} (m : ℕ) (u v : Fin n → ℤ_[p])
    (h : ∀ i, u i - v i ∈ (Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p]))
    (g : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval u g - MvPolynomial.aeval v g ∈
      (Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p]) := by
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    mo227342_hom_aeval, mo227342_hom_aeval, sub_eq_zero]
  have hfun : (fun i => PadicInt.toZModPow m (u i)) = fun i => PadicInt.toZModPow m (v i) := by
    funext i
    have := h i
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at this
    exact this
  rw [hfun]

lemma mo227342_unit {p : ℕ} [Fact p.Prime] {a w : ℤ_[p]} (ha : IsUnit a) (h : ‖w - a‖ < 1) :
    IsUnit w := by
  rw [PadicInt.isUnit_iff] at ha ⊢
  have hne : ‖a‖ ≠ ‖w - a‖ := by rw [ha]; exact h.ne'
  have h2 : ‖a + (w - a)‖ = 1 := by
    rw [PadicInt.norm_add_eq_max_of_ne hne, ha]
    exact max_eq_left h.le
  simpa using h2

lemma mo227342_norm_lt_one {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 1 ≤ m) {x : ℤ_[p]}
    (hx : x ∈ (Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p])) : ‖x‖ < 1 := by
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at hx
  refine lt_of_le_of_lt hx ?_
  rw [zpow_neg, zpow_natCast]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp (by omega))

lemma mo227342_key {p : ℕ} [Fact p.Prime] {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    (a : Fin n → ℤ_[p]) (hf : MvPolynomial.aeval a f = 0) (j : Fin n)
    (hd : MvPolynomial.aeval a (MvPolynomial.pderiv j f) ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ w0 : Fin n → ℤ_[p],
      (∀ i, w0 i - a i ∈ (Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p])) →
      ∃ r : ℤ_[p], MvPolynomial.aeval (Function.update w0 j r) f = 0 ∧ ‖r - a j‖ < 1 := by
  set d := MvPolynomial.aeval a (MvPolynomial.pderiv j f) with hd_def
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hd1 : ‖d‖ ≤ 1 := PadicInt.norm_le_one d
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpinv : ((p : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one (pow_pos hdpos 2) hpinv
  refine ⟨m0 + 1, by omega, ?_⟩
  have hε : ((p : ℝ)) ^ (-((m0 + 1 : ℕ) : ℤ)) < ‖d‖ ^ 2 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ]
    calc ((p : ℝ)⁻¹) ^ m0 * (p : ℝ)⁻¹ ≤ ((p : ℝ)⁻¹) ^ m0 * 1 :=
          mul_le_mul_of_nonneg_left hpinv.le (by positivity)
      _ = ((p : ℝ)⁻¹) ^ m0 := mul_one _
      _ < ‖d‖ ^ 2 := hm0
  have hd2 : ‖d‖ ^ 2 ≤ ‖d‖ := by nlinarith
  intro w0 hw0
  set m := m0 + 1 with hm
  set w1 := Function.update w0 j (a j) with hw1
  have hw1a : ∀ i, w1 i - a i ∈ (Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p]) := by
    intro i
    by_cases hij : i = j
    · subst hij; simp [hw1]
    · simp only [hw1, Function.update_of_ne hij]; exact hw0 i
  set F := mo227342_Fz w0 j f with hF
  have hFa : F.aeval (a j) = MvPolynomial.aeval w1 f := by
    rw [Polynomial.coe_aeval_eq_eval, hF, (mo227342_Fz_eval w0 j f (a j)).1]
  have hFd : (Polynomial.derivative F).aeval (a j) =
      MvPolynomial.aeval w1 (MvPolynomial.pderiv j f) := by
    rw [Polynomial.coe_aeval_eq_eval, hF, (mo227342_Fz_eval w0 j f (a j)).2]
  have h1 : ‖F.aeval (a j)‖ ≤ ((p : ℝ)) ^ (-(m : ℤ)) := by
    rw [hFa, PadicInt.norm_le_pow_iff_mem_span_pow]
    have := mo227342_cong m w1 a hw1a f
    rwa [hf, sub_zero] at this
  have h2 : ‖(Polynomial.derivative F).aeval (a j) - d‖ ≤ ((p : ℝ)) ^ (-(m : ℤ)) := by
    rw [hFd, PadicInt.norm_le_pow_iff_mem_span_pow]
    exact mo227342_cong m w1 a hw1a _
  have h3 : ‖(Polynomial.derivative F).aeval (a j)‖ = ‖d‖ := by
    have hlt : ‖(Polynomial.derivative F).aeval (a j) - d‖ < ‖d‖ := by
      calc _ ≤ ((p : ℝ)) ^ (-(m : ℤ)) := h2
        _ < ‖d‖ ^ 2 := hε
        _ ≤ ‖d‖ := hd2
    have hne : ‖d‖ ≠ ‖(Polynomial.derivative F).aeval (a j) - d‖ := hlt.ne'
    have := PadicInt.norm_add_eq_max_of_ne hne
    rw [add_sub_cancel] at this
    rw [this, max_eq_left hlt.le]
  have hnorm : ‖F.aeval (a j)‖ < ‖(Polynomial.derivative F).aeval (a j)‖ ^ 2 := by
    rw [h3]; exact lt_of_le_of_lt h1 hε
  obtain ⟨r, hr0, hrlt, -, -⟩ := hensels_lemma (F := F) (a := a j) hnorm
  refine ⟨r, ?_, ?_⟩
  · rw [Polynomial.coe_aeval_eq_eval, hF, (mo227342_Fz_eval w0 j f r).1] at hr0
    exact hr0
  · rw [h3] at hrlt
    exact lt_of_lt_of_le hrlt hd1

lemma mo227342_fiber {p : ℕ} [Fact p.Prime] {m t : ℕ} (h : m ≤ t) (c : ZMod (p ^ m)) :
    (Finset.univ.filter (fun v : ZMod (p ^ t) =>
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) v = c)).card = p ^ (t - m) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set ψ := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) with hψ
  have hsurj : Function.Surjective ψ := ZMod.castHom_surjective _
  have hsum := Finset.card_eq_sum_card_fiberwise (f := ψ)
    (s := (Finset.univ : Finset (ZMod (p ^ t)))) (t := (Finset.univ : Finset (ZMod (p ^ m))))
    (fun _ _ => Finset.mem_univ _)
  have hconst : ∀ b ∈ (Finset.univ : Finset (ZMod (p ^ m))),
      (Finset.univ.filter (fun v => ψ v = b)).card = (Finset.univ.filter (fun v => ψ v = c)).card := by
    intro b _
    exact AddMonoidHom.card_fiber_eq_of_mem_range ψ (hsurj b) (hsurj c)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    ZMod.card, ZMod.card, smul_eq_mul] at hsum
  have h2 : p ^ t = p ^ m * p ^ (t - m) := by
    rw [← pow_add]; congr 1; omega
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) (hsum.symm.trans h2))

lemma mo227342_lower {p : ℕ} [Fact p.Prime] {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    (a : Fin n → ℤ_[p]) (hu : ∀ i, IsUnit (a i)) (hf : MvPolynomial.aeval a f = 0) (j : Fin n)
    (hd : MvPolynomial.aeval a (MvPolynomial.pderiv j f) ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ t, m ≤ t → p ^ ((t - m) * (n - 1)) ≤ nu p t f := by
  obtain ⟨m, hm1, hkey⟩ := mo227342_key f a hf j hd
  refine ⟨m, hm1, fun t hmt => ?_⟩
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set ψ := ZMod.castHom (pow_dvd_pow p hmt) (ZMod (p ^ m)) with hψ
  let S : Finset (Fin n → ZMod (p ^ t)) := Finset.univ.filter (fun y =>
    (∀ i, IsUnit (y i)) ∧
      MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom (ZMod (p ^ t))) f) = 0)
  have hnu : nu p t f = S.card := by
    unfold nu
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let B : Finset (Fin n → ZMod (p ^ t)) := Fintype.piFinset (fun i =>
    if i = j then {0} else
      Finset.univ.filter (fun v => ψ v = PadicInt.toZModPow m (a i)))
  have hB : B.card = p ^ ((t - m) * (n - 1)) := by
    rw [Fintype.card_piFinset]
    have hc : ∀ i, (if i = j then ({0} : Finset (ZMod (p ^ t))) else
        Finset.univ.filter (fun v => ψ v = PadicInt.toZModPow m (a i))).card =
        if i = j then 1 else p ^ (t - m) := by
      intro i
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, if_false]
        exact mo227342_fiber hmt _
    rw [Finset.prod_congr rfl (fun i _ => hc i), Finset.prod_ite]
    simp [Finset.filter_ne', Finset.card_erase_of_mem, pow_mul]
  have hsub : B ⊆ S.image (fun y => Function.update y j 0) := by
    intro x' hx'
    rw [Fintype.mem_piFinset] at hx'
    have hxj : x' j = 0 := by simpa using hx' j
    have hxi : ∀ i, i ≠ j → ψ (x' i) = PadicInt.toZModPow m (a i) := by
      intro i hi
      have := hx' i
      simpa [hi] using this
    let z : Fin n → ℤ_[p] := fun i => ((x' i).val : ℤ_[p])
    have hz : ∀ i, PadicInt.toZModPow t (z i) = x' i := by
      intro i; simp [z]
    let w0 : Fin n → ℤ_[p] := Function.update z j (a j)
    have hw0 : ∀ i, w0 i - a i ∈ (Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p]) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [w0]
      · simp only [w0, Function.update_of_ne hij]
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
        have h1 : PadicInt.toZModPow m (z i) = ψ (PadicInt.toZModPow t (z i)) := by
          rw [hψ, ← PadicInt.zmod_cast_comp_toZModPow m t hmt]; rfl
        rw [h1, hz, hxi i hij]
    obtain ⟨r, hr0, hr1⟩ := hkey w0 hw0
    have hr0' : MvPolynomial.aeval (Function.update z j r) f = 0 := by
      have := hr0
      simp only [w0, Function.update_idem] at this
      exact this
    refine Finset.mem_image.2 ⟨fun i => PadicInt.toZModPow t (Function.update z j r i), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self]
          exact (mo227342_unit (hu i) hr1).map _
        · simp only [Function.update_of_ne hij]
          have h1 : IsUnit (z i) := by
            apply mo227342_unit (hu i) (mo227342_norm_lt_one hm1 _)
            have := hw0 i
            simpa [w0, Function.update_of_ne hij] using this
          exact h1.map _
      · rw [← mo227342_hom_aeval (PadicInt.toZModPow t) (Function.update z j r) f, hr0', map_zero]
    · funext i
      by_cases hij : i = j
      · subst hij; simp [hxj]
      · simp [Function.update_of_ne hij, hz]
  calc p ^ ((t - m) * (n - 1)) = B.card := hB.symm
    _ ≤ (S.image (fun y => Function.update y j 0)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = nu p t f := hnu.symm

lemma mo227342_arith (p m s n' : ℕ) (hp : 0 < p) :
    ((p : ℝ) ^ (m * n'))⁻¹ * ((p : ℝ) ^ (m + s)) ^ (n' + 1) =
      (p : ℝ) ^ (m + s) * (p : ℝ) ^ (s * n') := by
  have hpR : (p : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_227342.main := by
  intro n p _ f h
  obtain ⟨a, hu, hf, j, hd⟩ := h
  obtain ⟨m, hm1, hlow⟩ := mo227342_lower f a hu hf j hd
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := j.pos; omega⟩
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set c : ℝ := ((p : ℝ) ^ (m * n'))⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hev : ∀ᶠ t : ℕ in Filter.atTop, c ≤ density p t f := by
    refine Filter.eventually_atTop.2 ⟨m, fun t hmt => ?_⟩
    have hν := hlow t hmt
    have hνR : (p : ℝ) ^ ((t - m) * n') ≤ (nu p t f : ℝ) := by
      simp only [Nat.add_sub_cancel] at hν
      exact_mod_cast hν
    have hφpos : (0 : ℝ) < (Nat.totient (p ^ t) : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 (pow_pos (Fact.out : p.Prime).pos t)
    have hφle : (Nat.totient (p ^ t) : ℝ) ≤ (p : ℝ) ^ t := by
      exact_mod_cast Nat.totient_le (p ^ t)
    unfold density
    rw [le_div_iff₀ (pow_pos hφpos _)]
    have h1 : c * (Nat.totient (p ^ t) : ℝ) ^ (n' + 1) ≤ c * ((p : ℝ) ^ t) ^ (n' + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hφpos.le hφle _) hcpos.le
    have h2 : c * ((p : ℝ) ^ t) ^ (n' + 1) = (p : ℝ) ^ t * (p : ℝ) ^ ((t - m) * n') := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hmt
      rw [Nat.add_sub_cancel_left]
      exact mo227342_arith p m s n' (Fact.out : p.Prime).pos
    calc c * (Nat.totient (p ^ t) : ℝ) ^ (n' + 1) ≤ c * ((p : ℝ) ^ t) ^ (n' + 1) := h1
      _ = (p : ℝ) ^ t * (p : ℝ) ^ ((t - m) * n') := h2
      _ ≤ (p : ℝ) ^ t * (nu p t f : ℝ) := mul_le_mul_of_nonneg_left hνR (by positivity)
  exact ⟨⟨c, hcpos, hev⟩, fun L hL => lt_of_lt_of_le hcpos (ge_of_tendsto hL hev)⟩
