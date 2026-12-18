import OMAStatements.S_mo_401301

open OMA.S_mo_401301

namespace OMA.P_mo_401301

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

private lemma exists_orbit_reps_of_free {K S : Type*} [Group K] [Fintype K] [Fintype S]
    [MulAction K S] (hfree : ∀ (x : S) (k : K), k • x = x → k = 1) :
    ∃ rep : Fin (Fintype.card S / Fintype.card K) → S,
      ∀ y : S, ∃ (idx : Fin (Fintype.card S / Fintype.card K)) (k : K), y = k • rep idx := by
  classical
  let Q := MulAction.orbitRel.Quotient K S
  letI : Fintype Q := Quotient.fintype (MulAction.orbitRel K S)
  have hfiber : ∀ ω : Q, Fintype.card {y : S // Quotient.mk'' y = ω} = Fintype.card K := by
    intro ω
    let x : S := Quotient.out ω
    have hx : Quotient.mk'' x = ω := Quotient.out_eq ω
    refine Fintype.card_eq.mpr ⟨(Equiv.ofBijective (fun k : K => (⟨k • x, by
      rw [← hx]
      exact Quotient.sound ⟨k, rfl⟩⟩ : {y : S // Quotient.mk'' y = ω})) ?_).symm⟩
    refine ⟨?_, ?_⟩
    · intro k₁ k₂ h
      have h1 : k₁ • x = k₂ • x := congrArg Subtype.val h
      have h2 : (k₂⁻¹ * k₁) • x = x := by rw [mul_smul, h1, inv_smul_smul]
      have h3 := hfree x (k₂⁻¹ * k₁) h2
      exact (eq_of_inv_mul_eq_one h3).symm
    · rintro ⟨y, hy⟩
      rw [← hx] at hy
      obtain ⟨k, hk⟩ := Quotient.exact hy
      exact ⟨k, Subtype.ext hk⟩
  have hcard : Fintype.card S = Fintype.card Q * Fintype.card K := by
    rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (fun y : S => (Quotient.mk'' y : Q))).symm,
      Fintype.card_sigma]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
  have hQcard : Fintype.card Q = Fintype.card S / Fintype.card K := by
    rw [hcard, Nat.mul_div_cancel _ Fintype.card_pos]
  let e : Fin (Fintype.card S / Fintype.card K) ≃ Q :=
    (Fintype.equivFinOfCardEq hQcard).symm
  refine ⟨fun idx => Quotient.out (e idx), fun y => ?_⟩
  let idx := e.symm (Quotient.mk'' y)
  have hmk : Quotient.mk'' (Quotient.out (e idx)) = Quotient.mk'' y :=
    (Quotient.out_eq (e idx)).trans (e.apply_symm_apply _)
  obtain ⟨k, hk⟩ := Quotient.exact hmk.symm
  exact ⟨idx, k, hk.symm⟩

section ZPow

variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [Field E]

private def zpowZMod (ζ : E) (a : ZMod p) : E := ζ ^ a.val

private lemma zpowZMod_zero (ζ : E) : zpowZMod (p := p) ζ 0 = 1 := by
  simp [zpowZMod]

private lemma zpowZMod_add {ζ : E} (hζ : IsPrimitiveRoot ζ p) (a b : ZMod p) :
    zpowZMod ζ (a + b) = zpowZMod ζ a * zpowZMod ζ b := by
  unfold zpowZMod
  rw [← pow_add, ZMod.val_add]
  have hmod := Nat.div_add_mod (a.val + b.val) p
  conv_rhs => rw [← hmod, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

private lemma zpowZMod_natCast_mul {ζ : E} (hζ : IsPrimitiveRoot ζ p) (n : ℕ) (a : ZMod p) :
    zpowZMod ζ ((n : ZMod p) * a) = (zpowZMod ζ a) ^ n := by
  induction n with
  | zero => simp [zpowZMod_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, zpowZMod_add hζ, ih, pow_succ]

private lemma zpowZMod_sum {ι : Type*} {ζ : E} (hζ : IsPrimitiveRoot ζ p)
    (s : Finset ι) (f : ι → ZMod p) :
    zpowZMod ζ (∑ i ∈ s, f i) = ∏ i ∈ s, zpowZMod ζ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zpowZMod_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpowZMod_add hζ, ih]

private lemma sum_zpowZMod_mul {ζ : E} (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    ∑ k : ZMod p, zpowZMod ζ (k * a) = if a = 0 then (p : E) else 0 := by
  split_ifs with ha
  · subst ha
    simp [zpowZMod_zero, ZMod.card]
  · have hbij : Function.Bijective (fun k : ZMod p => k * a) :=
      (Equiv.mulRight₀ a ha).bijective
    rw [Fintype.sum_bijective (fun k : ZMod p => k * a) hbij _ _ (fun _ => rfl)]
    have hsum : ∑ k : ZMod p, zpowZMod ζ k = ∑ i ∈ Finset.range p, ζ ^ i := by
      haveI : NeZero p := ⟨hp.out.ne_zero⟩
      rw [Fintype.sum_equiv (finEquivZMod p).symm _ (fun i : Fin p => ζ ^ i.val)]
      · rw [Fin.sum_univ_eq_sum_range]
      · intro k
        simp [zpowZMod, finEquivZMod]
    rw [hsum]
    exact hζ.geom_sum_eq_zero hp.out.one_lt

end ZPow

section Reps

variable {p : ℕ} [hp : Fact p.Prime] {E : Type*} [Field E]

private def charMonoidHom (ζ : E) (hζ : IsPrimitiveRoot ζ p) (ac : ZMod p × ZMod p) :
    WreathCyclic p →* E where
  toFun g := zpowZMod ζ (ac.1 * (∑ i : ZMod p, g.base i) + ac.2 * g.top)
  map_one' := by
    have : (1 : WreathCyclic p) = ⟨0, 0⟩ := rfl
    rw [this]
    simp [zpowZMod_zero]
  map_mul' g h := by
    have hsum : ∑ i : ZMod p, (g.base i + h.base (i - g.top)) =
        (∑ i : ZMod p, g.base i) + (∑ i : ZMod p, h.base i) := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Equiv.sum_comp (Equiv.subRight g.top) h.base
    change zpowZMod ζ (ac.1 * (∑ i : ZMod p, (g.base i + h.base (i - g.top))) +
        ac.2 * (g.top + h.top)) = _
    rw [hsum, mul_add, mul_add]
    have : ac.1 * (∑ i, g.base i) + ac.1 * (∑ i, h.base i) + (ac.2 * g.top + ac.2 * h.top) =
        (ac.1 * (∑ i, g.base i) + ac.2 * g.top) + (ac.1 * (∑ i, h.base i) + ac.2 * h.top) := by
      ring
    rw [this, zpowZMod_add hζ]

private def repMatMonoidHom (ζ : E) (hζ : IsPrimitiveRoot ζ p) (v : ZMod p → ZMod p) :
    WreathCyclic p →* Matrix (Fin p) (Fin p) E where
  toFun g := Matrix.of fun i j =>
    if finEquivZMod p i = finEquivZMod p j + g.top then
      zpowZMod ζ (∑ k : ZMod p, v (k - finEquivZMod p i) * g.base k)
    else 0
  map_one' := by
    ext i j
    change (if finEquivZMod p i = finEquivZMod p j + 0 then
      zpowZMod ζ (∑ k : ZMod p, v (k - finEquivZMod p i) * 0) else 0) =
      (1 : Matrix (Fin p) (Fin p) E) i j
    simp only [add_zero, mul_zero, Finset.sum_const_zero, zpowZMod_zero,
      Equiv.apply_eq_iff_eq, Matrix.one_apply]
  map_mul' g h := by
    ext i l
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let j₀ : Fin p := (finEquivZMod p).symm (finEquivZMod p i - g.top)
    rw [Finset.sum_eq_single j₀]
    · have hj₀ : finEquivZMod p j₀ = finEquivZMod p i - g.top :=
        (finEquivZMod p).apply_symm_apply _
      have hcond1 : finEquivZMod p i = finEquivZMod p j₀ + g.top := by
        rw [hj₀, sub_add_cancel]
      rw [if_pos hcond1]
      have hcond2 : (finEquivZMod p j₀ = finEquivZMod p l + h.top) ↔
          (finEquivZMod p i = finEquivZMod p l + (g.top + h.top)) := by
        rw [hj₀, sub_eq_iff_eq_add, add_assoc, add_comm h.top g.top]
      change (if finEquivZMod p i = finEquivZMod p l + (g.top + h.top) then
        zpowZMod ζ (∑ k : ZMod p, v (k - finEquivZMod p i) * (g.base k + h.base (k - g.top)))
        else 0) = _
      by_cases h1 : finEquivZMod p i = finEquivZMod p l + (g.top + h.top)
      · rw [if_pos h1, if_pos (hcond2.mpr h1), ← zpowZMod_add hζ]
        congr 1
        have hreindex : ∑ m : ZMod p, v (m - finEquivZMod p j₀) * h.base m =
            ∑ k : ZMod p, v (k - finEquivZMod p i) * h.base (k - g.top) := by
          rw [← Equiv.sum_comp (Equiv.subRight g.top)]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Equiv.subRight_apply, hj₀]
          have hk : k - g.top - (finEquivZMod p i - g.top) = k - finEquivZMod p i := by ring
          rw [hk]
        rw [hreindex, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      · rw [if_neg h1, if_neg (mt hcond2.mp h1), mul_zero]
    · intro j _ hj
      have hne : finEquivZMod p i ≠ finEquivZMod p j + g.top := by
        intro heq
        apply hj
        apply (finEquivZMod p).injective
        rw [(finEquivZMod p).apply_symm_apply, heq, add_sub_cancel_right]
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem

end Reps

private lemma exists_reps_one (p : ℕ) [hp : Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q) :
    let d := orderOf ((q : ℕ) : ZMod p)
    ∃ rep : Fin ((p ^ 2 - 1) / d) → ZMod p × ZMod p,
      ∀ ac : ZMod p × ZMod p, ac ≠ 0 →
        ∃ (idx : Fin ((p ^ 2 - 1) / d)) (n : ℕ),
          ac = ((q : ZMod p) ^ n * (rep idx).1, (q : ZMod p) ^ n * (rep idx).2) := by
  classical
  intro d
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop.symm
  have hu_val : (u : ZMod p) = (q : ZMod p) := ZMod.coe_unitOfCoprime q hcop.symm
  have hd_eq : orderOf u = d := by
    dsimp only [d]
    rw [← hu_val, orderOf_units]
  let H := Subgroup.zpowers u
  have hH_card : Fintype.card H = d := by
    rw [Fintype.card_zpowers, hd_eq]
  let S := {ac : ZMod p × ZMod p // ac ≠ 0}
  letI : MulAction H S :=
    { smul := fun h x => ⟨((h.1 : ZMod p) * x.1.1, (h.1 : ZMod p) * x.1.2), by
        intro hzero
        apply x.2
        have h1 : (h.1 : ZMod p) * x.1.1 = 0 := congrArg Prod.fst hzero
        have h2 : (h.1 : ZMod p) * x.1.2 = 0 := congrArg Prod.snd hzero
        have hne : (h.1 : ZMod p) ≠ 0 := Units.ne_zero h.1
        ext
        · exact (mul_eq_zero.mp h1).resolve_left hne
        · exact (mul_eq_zero.mp h2).resolve_left hne⟩
      one_smul := fun x => Subtype.ext (Prod.ext (one_mul x.1.1) (one_mul x.1.2))
      mul_smul := fun h₁ h₂ x => Subtype.ext (Prod.ext
        (by change ((h₁.1 * h₂.1 : (ZMod p)ˣ) : ZMod p) * x.1.1 = _; rw [Units.val_mul, mul_assoc]; rfl)
        (by change ((h₁.1 * h₂.1 : (ZMod p)ˣ) : ZMod p) * x.1.2 = _; rw [Units.val_mul, mul_assoc]; rfl)) }
  have hfree : ∀ (x : S) (h : H), h • x = x → h = 1 := by
    intro x h hx
    have h1 : (h.1 : ZMod p) * x.1.1 = x.1.1 := congrArg (fun s : S => s.1.1) hx
    have h2 : (h.1 : ZMod p) * x.1.2 = x.1.2 := congrArg (fun s : S => s.1.2) hx
    have hval : (h.1 : ZMod p) = 1 := by
      by_cases hx1 : x.1.1 = 0
      · have hx2 : x.1.2 ≠ 0 := by
          intro hx2
          exact x.2 (Prod.ext hx1 hx2)
        exact mul_right_cancel₀ hx2 (by simpa using h2)
      · exact mul_right_cancel₀ hx1 (by simpa using h1)
    exact Subtype.ext (Units.ext hval)
  obtain ⟨repS, hrepS⟩ := exists_orbit_reps_of_free (K := H) (S := S) hfree
  have hScard : Fintype.card S = p ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, ZMod.card, ← sq,
      Fintype.card_unique]
  have hdiv : Fintype.card S / Fintype.card H = (p ^ 2 - 1) / d := by
    rw [hScard, hH_card]
  refine ⟨fun idx => (repS (idx.cast hdiv.symm)).1, fun ac hac => ?_⟩
  obtain ⟨idx, h, heq⟩ := hrepS ⟨ac, hac⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
  have hd_pos : 0 < orderOf u := orderOf_pos u
  have hpow : u ^ k = u ^ (k % (orderOf u : ℤ)).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hd_pos.ne')),
      zpow_mod_orderOf]
  let n : ℕ := (k % (orderOf u : ℤ)).toNat
  have hval : (h.1 : ZMod p) = (q : ZMod p) ^ n := by
    rw [← hk, hpow, Units.val_pow_eq_pow_val, hu_val]
  refine ⟨idx.cast hdiv, n, ?_⟩
  have hfst : ac.1 = (h.1 : ZMod p) * (repS idx).1.1 := congrArg (fun s : S => s.1.1) heq
  have hsnd : ac.2 = (h.1 : ZMod p) * (repS idx).1.2 := congrArg (fun s : S => s.1.2) heq
  rw [hval] at hfst hsnd
  exact Prod.ext hfst hsnd

private lemma exists_reps_two (p : ℕ) [hp : Fact p.Prime] (q : ℕ) (hcop : Nat.Coprime p q) :
    let d := orderOf ((q : ℕ) : ZMod p)
    ∃ rep : Fin ((p ^ (p - 1) - 1) / d) → (ZMod p → ZMod p),
      ∀ v : ZMod p → ZMod p, (∃ i j, v i ≠ v j) →
        ∃ (idx : Fin ((p ^ (p - 1) - 1) / d)) (sh : ZMod p) (n : ℕ),
          ∀ k : ZMod p, v k = (q : ZMod p) ^ n * rep idx (k + sh) := by
  classical
  intro d
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop.symm
  have hu_val : (u : ZMod p) = (q : ZMod p) := ZMod.coe_unitOfCoprime q hcop.symm
  have hd_eq : orderOf u = d := by
    dsimp only [d]
    rw [← hu_val, orderOf_units]
  let H := Subgroup.zpowers u
  have hH_card : Fintype.card H = d := by
    rw [Fintype.card_zpowers, hd_eq]
  let K := Multiplicative (ZMod p) × H
  have hK_card : Fintype.card K = p * d := by
    rw [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, ZMod.card, hH_card]
  let NonConst := {v : ZMod p → ZMod p // ∃ i j, v i ≠ v j}
  letI : MulAction K NonConst :=
    { smul := fun kh v => ⟨fun k => (kh.2.1 : ZMod p) * v.1 (k + Multiplicative.toAdd kh.1), by
        obtain ⟨i, j, hij⟩ := v.2
        refine ⟨i - Multiplicative.toAdd kh.1, j - Multiplicative.toAdd kh.1, ?_⟩
        simp only [sub_add_cancel]
        intro heq
        exact hij (mul_left_cancel₀ (Units.ne_zero kh.2.1) heq)⟩
      one_smul := fun v => by
        ext k
        change (1 : ZMod p) * v.1 (k + 0) = v.1 k
        simp
      mul_smul := fun kh₁ kh₂ v => by
        ext k
        change ((kh₁.2.1 * kh₂.2.1 : (ZMod p)ˣ) : ZMod p) *
            v.1 (k + (Multiplicative.toAdd kh₁.1 + Multiplicative.toAdd kh₂.1)) =
          (kh₁.2.1 : ZMod p) * ((kh₂.2.1 : ZMod p) *
            v.1 ((k + Multiplicative.toAdd kh₁.1) + Multiplicative.toAdd kh₂.1))
        rw [Units.val_mul, mul_assoc, add_assoc] }
  have hfree : ∀ (v : NonConst) (kh : K), kh • v = v → kh = 1 := by
    intro v kh hkv
    have hstep : ∀ k : ZMod p, (kh.2.1 : ZMod p) * v.1 (k + Multiplicative.toAdd kh.1) = v.1 k :=
      fun k => congrFun (congrArg Subtype.val hkv) k
    have hiter : ∀ (m : ℕ) (k : ZMod p),
        (kh.2.1 : ZMod p) ^ m * v.1 (k + (m : ZMod p) * Multiplicative.toAdd kh.1) = v.1 k := by
      intro m
      induction m with
      | zero => intro k; simp
      | succ m ih =>
        intro k
        rw [pow_succ, mul_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc, hstep, ih k]
    have hh1 : (kh.2.1 : ZMod p) = 1 := by
      obtain ⟨i, j, hij⟩ := v.2
      have hne0 : ∃ k : ZMod p, v.1 k ≠ 0 := by
        by_cases hi : v.1 i = 0
        · exact ⟨j, fun hj => hij (hi.trans hj.symm)⟩
        · exact ⟨i, hi⟩
      obtain ⟨k, hk⟩ := hne0
      have hp_iter := hiter p k
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.pow_card] at hp_iter
      exact mul_right_cancel₀ hk (by simpa using hp_iter)
    have hs0 : Multiplicative.toAdd kh.1 = 0 := by
      by_contra hsne
      obtain ⟨i, j, hij⟩ := v.2
      let m : ℕ := ((j - i) * (Multiplicative.toAdd kh.1)⁻¹).val
      have hm : (m : ZMod p) * Multiplicative.toAdd kh.1 = j - i := by
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hsne, mul_one]
      have hmi := hiter m i
      rw [hh1, one_pow, one_mul, hm, add_sub_cancel] at hmi
      exact hij hmi.symm
    exact Prod.ext (Multiplicative.toAdd.injective (by simpa using hs0))
      (Subtype.ext (Units.ext hh1))
  obtain ⟨repS, hrepS⟩ := exists_orbit_reps_of_free (K := K) (S := NonConst) hfree
  have hConstCard : Fintype.card {v : ZMod p → ZMod p // ¬ ∃ i j, v i ≠ v j} = p := by
    have e : {v : ZMod p → ZMod p // ¬ ∃ i j, v i ≠ v j} ≃ ZMod p :=
      { toFun := fun v => v.1 0
        invFun := fun c => ⟨fun _ => c, by simp⟩
        left_inv := fun v => by
          ext i
          have h := v.2
          push Not at h
          exact h 0 i
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, ZMod.card]
  have hScard : Fintype.card NonConst = p * (p ^ (p - 1) - 1) := by
    have h1 : Fintype.card NonConst = Fintype.card (ZMod p → ZMod p) - p := by
      have h2 := Fintype.card_subtype_compl (fun v : ZMod p → ZMod p => ∃ i j, v i ≠ v j)
      have h3 := Fintype.card_subtype_le (fun v : ZMod p → ZMod p => ∃ i j, v i ≠ v j)
      change Fintype.card {v : ZMod p → ZMod p // ¬ ∃ i j, v i ≠ v j} =
        Fintype.card (ZMod p → ZMod p) - Fintype.card NonConst at h2
      change Fintype.card NonConst ≤ Fintype.card (ZMod p → ZMod p) at h3
      rw [hConstCard] at h2
      omega
    rw [h1, Fintype.card_fun, ZMod.card]
    have hp1 : 1 ≤ p := hp.out.one_le
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel hp1]
  have hdiv : Fintype.card NonConst / Fintype.card K = (p ^ (p - 1) - 1) / d := by
    rw [hScard, hK_card, Nat.mul_div_mul_left _ _ hp.out.pos]
  refine ⟨fun idx => (repS (idx.cast hdiv.symm)).1, fun v hv => ?_⟩
  obtain ⟨idx, kh, heq⟩ := hrepS ⟨v, hv⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp kh.2.2
  have hd_pos : 0 < orderOf u := orderOf_pos u
  have hpow : u ^ k = u ^ (k % (orderOf u : ℤ)).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hd_pos.ne')),
      zpow_mod_orderOf]
  let n : ℕ := (k % (orderOf u : ℤ)).toNat
  have hval : (kh.2.1 : ZMod p) = (q : ZMod p) ^ n := by
    rw [← hk, hpow, Units.val_pow_eq_pow_val, hu_val]
  refine ⟨idx.cast hdiv, Multiplicative.toAdd kh.1, n, fun i => ?_⟩
  have hi := congrFun (congrArg Subtype.val heq) i
  change v i = (kh.2.1 : ZMod p) * (repS idx).1 (i + Multiplicative.toAdd kh.1) at hi
  rwa [hval] at hi

end OMA.P_mo_401301

theorem OMA.solution : type_of% @OMA.S_mo_401301.main := by
  classical
  intro p hp F _ _ hcop
  let q := Fintype.card F
  let d := orderOf ((q : ℕ) : ZMod p)
  have hu_cop : IsUnit ((q : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop.symm
  have hu_val : (u : ZMod p) = (q : ZMod p) := ZMod.coe_unitOfCoprime q hcop.symm
  have hd_eq : orderOf u = d := by
    dsimp only [d]
    rw [← hu_val, orderOf_units]
  have hd_pos : 0 < d := by rw [← hd_eq]; exact orderOf_pos u
  have hd_dvd_pm1 : d ∣ p - 1 := by
    rw [← hd_eq]
    have h1 := orderOf_dvd_card (x := u)
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at h1
    exact h1
  -- Construct the field extension E / F of cardinality q ^ d
  obtain ⟨r, hcharF⟩ := CharP.exists F
  obtain ⟨m, hr, hFcard⟩ := FiniteField.card F r
  haveI : Fact r.Prime := ⟨hr⟩
  letI : Algebra (ZMod r) F := ZMod.algebra F r
  have hfinrankF : Module.finrank (ZMod r) F = m := by
    have h1 := FiniteField.pow_finrank_eq_card r F
    rw [hFcard] at h1
    exact Nat.pow_right_injective hr.one_lt h1
  let E : Type := GaloisField r ((m : ℕ) * d)
  have hmd_ne : (m : ℕ) * d ≠ 0 := mul_ne_zero m.ne_zero hd_pos.ne'
  have hfinrankE : Module.finrank (ZMod r) E = (m : ℕ) * d := GaloisField.finrank r hmd_ne
  have hdvd_finrank : Module.finrank (ZMod r) F ∣ Module.finrank (ZMod r) E := by
    rw [hfinrankF, hfinrankE]
    exact dvd_mul_right _ _
  obtain ⟨embFE⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_finrank
  letI : Algebra F E := embFE.toRingHom.toAlgebra
  letI : Fintype E := Fintype.ofFinite E
  have hEcard : Fintype.card E = q ^ d := by
    rw [Fintype.card_eq_nat_card, GaloisField.card r ((m : ℕ) * d) hmd_ne, pow_mul]
    dsimp only [q]
    rw [hFcard]
  refine ⟨E, inferInstance, inferInstance, inferInstance, hEcard, ?_⟩
  -- Primitive p-th root of unity in E
  have hq_gt_one : 1 < q := Fintype.one_lt_card
  have hqd_pos : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
  have hp_dvd_qd_sub : p ∣ q ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hqd_pos, Nat.cast_pow, Nat.cast_one]
    have : ((q : ℕ) : ZMod p) ^ d = 1 := pow_orderOf_eq_one _
    rw [this, sub_self]
  have hp_dvd_units : p ∣ Fintype.card Eˣ := by
    rw [Fintype.card_units, hEcard]
    exact hp_dvd_qd_sub
  obtain ⟨ζu, hζu⟩ := exists_prime_orderOf_dvd_card p hp_dvd_units
  let ζ : E := ζu.val
  have hζ : IsPrimitiveRoot ζ p := by
    rw [IsPrimitiveRoot.iff_orderOf]
    rwa [← orderOf_units] at hζu
  -- Characteristic and Frobenius on E
  have hp_ne_zero_E : ((p : ℕ) : E) ≠ 0 := by
    intro h0
    have hr_dvd_p : r ∣ p := (CharP.cast_eq_zero_iff E r p).mp h0
    have hr_eq_p : r = p := (Nat.prime_dvd_prime_iff_eq hr hp.out).mp hr_dvd_p
    have hr_dvd_q : r ∣ q := by
      dsimp only [q]
      rw [hFcard]
      exact dvd_pow_self r m.ne_zero
    rw [hr_eq_p] at hr_dvd_q
    have := Nat.dvd_gcd (dvd_refl p) hr_dvd_q
    rw [hcop.gcd_eq_one] at this
    exact hp.out.ne_one (Nat.dvd_one.mp this)
  let Frob : E →+* E :=
    { toFun := fun y => y ^ q
      map_one' := one_pow q
      map_mul' := fun a b => mul_pow a b q
      map_zero' := zero_pow (by omega)
      map_add' := fun a b => by
        dsimp only [q]
        rw [hFcard]
        exact add_pow_char_pow a b r (m : ℕ) }
  have hFrob_alg : ∀ c : F, Frob (algebraMap F E c) = algebraMap F E c := by
    intro c
    change (algebraMap F E c) ^ q = algebraMap F E c
    rw [← map_pow, FiniteField.pow_card]
  have hFrob_iter_alg : ∀ (n : ℕ) (c : F), (Frob^[n]) (algebraMap F E c) = algebraMap F E c := by
    intro n c
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hFrob_alg]
  have hFrob_iter_zpow : ∀ (n : ℕ) (a : ZMod p),
      (Frob^[n]) (OMA.P_mo_401301.zpowZMod ζ a) =
        OMA.P_mo_401301.zpowZMod ζ (((q : ZMod p) ^ n) * a) := by
    intro n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change (OMA.P_mo_401301.zpowZMod ζ (((q : ZMod p) ^ n) * a)) ^ q = _
      rw [← OMA.P_mo_401301.zpowZMod_natCast_mul hζ, ← mul_assoc, ← pow_succ']
  have hFrob_iter_hom : ∀ (n : ℕ), ∃ φ : E →+* E, ∀ y : E, φ y = (Frob^[n]) y := by
    intro n
    induction n with
    | zero => exact ⟨RingHom.id E, fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨φ, hφ⟩ := ih
      exact ⟨Frob.comp φ, fun y => by rw [RingHom.comp_apply, hφ, Function.iterate_succ_apply']⟩
  -- Orbit representatives
  obtain ⟨rep₁, hrep₁⟩ := OMA.P_mo_401301.exists_reps_one p q hcop
  obtain ⟨rep₂, hrep₂⟩ := OMA.P_mo_401301.exists_reps_two p q hcop
  -- Build the F-algebra homomorphism Φ
  let Φ₀ : MonoidAlgebra F (WreathCyclic p) →ₐ[F] F :=
    MonoidAlgebra.lift F F (WreathCyclic p) (1 : WreathCyclic p →* F)
  let χAlg : (ZMod p × ZMod p) → (MonoidAlgebra F (WreathCyclic p) →ₐ[F] E) :=
    fun ac => MonoidAlgebra.lift F E (WreathCyclic p) (OMA.P_mo_401301.charMonoidHom ζ hζ ac)
  let Φ₁ : MonoidAlgebra F (WreathCyclic p) →ₐ[F] (Fin ((p ^ 2 - 1) / d) → E) :=
    { toFun := fun x idx => χAlg (rep₁ idx) x
      map_one' := by ext idx; exact map_one _
      map_mul' := fun x y => by ext idx; exact map_mul _ x y
      map_zero' := by ext idx; exact map_zero _
      map_add' := fun x y => by ext idx; exact map_add _ x y
      commutes' := fun c => by ext idx; exact (χAlg (rep₁ idx)).commutes c }
  let ρAlg : (ZMod p → ZMod p) → (MonoidAlgebra F (WreathCyclic p) →ₐ[F] Matrix (Fin p) (Fin p) E) :=
    fun v => MonoidAlgebra.lift F (Matrix (Fin p) (Fin p) E) (WreathCyclic p)
      (OMA.P_mo_401301.repMatMonoidHom ζ hζ v)
  let Φ₂ : MonoidAlgebra F (WreathCyclic p) →ₐ[F]
      (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E) :=
    { toFun := fun x idx => ρAlg (rep₂ idx) x
      map_one' := by ext idx i j; exact congrFun (congrFun (map_one (ρAlg (rep₂ idx))) i) j
      map_mul' := fun x y => by ext idx i j; exact congrFun (congrFun (map_mul (ρAlg (rep₂ idx)) x y) i) j
      map_zero' := by ext idx i j; exact congrFun (congrFun (map_zero (ρAlg (rep₂ idx))) i) j
      map_add' := fun x y => by ext idx i j; exact congrFun (congrFun (map_add (ρAlg (rep₂ idx)) x y) i) j
      commutes' := fun c => by ext idx i j; exact congrFun (congrFun ((ρAlg (rep₂ idx)).commutes c) i) j }
  let Φ := Φ₀.prod (Φ₁.prod Φ₂)
  -- Helper formulas for χAlg and ρAlg as Fintype sums
  have hχ_eval : ∀ (ac : ZMod p × ZMod p) (x : MonoidAlgebra F (WreathCyclic p)),
      χAlg ac x = ∑ g : WreathCyclic p,
        algebraMap F E (x.coeff g) *
          OMA.P_mo_401301.zpowZMod ζ (ac.1 * (∑ i : ZMod p, g.base i) + ac.2 * g.top) := by
    intro ac x
    dsimp only [χAlg]
    rw [MonoidAlgebra.lift_apply']
    exact Finsupp.sum_fintype _ _ (fun g => by simp)
  have hρ_eval : ∀ (v : ZMod p → ZMod p) (x : MonoidAlgebra F (WreathCyclic p)) (i j : Fin p),
      (ρAlg v x) i j = ∑ g : WreathCyclic p,
        algebraMap F E (x.coeff g) *
          (if OMA.P_mo_401301.finEquivZMod p i = OMA.P_mo_401301.finEquivZMod p j + g.top then
            OMA.P_mo_401301.zpowZMod ζ
              (∑ k : ZMod p, v (k - OMA.P_mo_401301.finEquivZMod p i) * g.base k)
          else 0) := by
    intro v x i j
    dsimp only [ρAlg]
    rw [MonoidAlgebra.lift_apply', Finsupp.sum_fintype _ _ (fun g => by simp)]
    simp only [Matrix.sum_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_mul, Pi.algebraMap_apply, OMA.P_mo_401301.repMatMonoidHom, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.of_apply]
  -- Prove Φ is injective
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : Φ₀ x = 0 := congrArg Prod.fst hx
    have h1 : Φ₁ x = 0 := congrArg (fun z => z.2.1) hx
    have h2 : Φ₂ x = 0 := congrArg (fun z => z.2.2) hx
    -- Step 1: χAlg ac x = 0 for all ac
    have hχ_all : ∀ ac : ZMod p × ZMod p, χAlg ac x = 0 := by
      intro ac
      by_cases hac : ac = 0
      · subst hac
        rw [hχ_eval]
        have h0' : ∑ g : WreathCyclic p, x.coeff g = 0 := by
          dsimp only [Φ₀] at h0
          rw [MonoidAlgebra.lift_apply', Finsupp.sum_fintype _ _ (fun g => by simp)] at h0
          simpa using h0
        simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero,
          OMA.P_mo_401301.zpowZMod_zero, mul_one, ← map_sum, h0', map_zero]
      · obtain ⟨idx, n, heq⟩ := hrep₁ ac hac
        have hrep_zero : χAlg (rep₁ idx) x = 0 := congrFun h1 idx
        obtain ⟨φ, hφ⟩ := hFrob_iter_hom n
        have hφ0 : φ (χAlg (rep₁ idx) x) = 0 := by rw [hrep_zero, map_zero]
        rw [hχ_eval, map_sum] at hφ0
        rw [hχ_eval, ← hφ0]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_mul, hφ, hφ, hFrob_iter_alg, hFrob_iter_zpow, heq]
        congr 2
        dsimp only
        ring
    -- Step 2: Fourier transform vanishes for all non-constant v and all t
    have hFT_nonconst : ∀ (v : ZMod p → ZMod p) (_ : ∃ i j, v i ≠ v j) (t : ZMod p),
        ∑ b : ZMod p → ZMod p,
          algebraMap F E (x.coeff ⟨b, t⟩) *
            OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * b k) = 0 := by
      intro v hv t
      obtain ⟨idx, sh, n, hv_eq⟩ := hrep₂ v hv
      have hrep_zero : ρAlg (rep₂ idx) x = 0 := congrFun h2 idx
      let i : Fin p := (OMA.P_mo_401301.finEquivZMod p).symm 0
      let j : Fin p := (OMA.P_mo_401301.finEquivZMod p).symm (-t)
      let i' : Fin p := (OMA.P_mo_401301.finEquivZMod p).symm (0 - sh)
      let j' : Fin p := (OMA.P_mo_401301.finEquivZMod p).symm (-t - sh)
      have h_entry : (ρAlg (rep₂ idx) x) i' j' = 0 := by rw [hrep_zero]; rfl
      obtain ⟨φ, hφ⟩ := hFrob_iter_hom n
      have hφ0 : φ ((ρAlg (rep₂ idx) x) i' j') = 0 := by rw [h_entry, map_zero]
      rw [hρ_eval, map_sum] at hφ0
      have hρ_v : (ρAlg v x) i j = 0 := by
        rw [← hφ0, hρ_eval]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_mul, hφ, hFrob_iter_alg]
        congr 1
        have hi : OMA.P_mo_401301.finEquivZMod p i = 0 := (OMA.P_mo_401301.finEquivZMod p).apply_symm_apply _
        have hj : OMA.P_mo_401301.finEquivZMod p j = -t := (OMA.P_mo_401301.finEquivZMod p).apply_symm_apply _
        have hi' : OMA.P_mo_401301.finEquivZMod p i' = 0 - sh := (OMA.P_mo_401301.finEquivZMod p).apply_symm_apply _
        have hj' : OMA.P_mo_401301.finEquivZMod p j' = -t - sh := (OMA.P_mo_401301.finEquivZMod p).apply_symm_apply _
        rw [hi, hj, hi', hj']
        have hiff : (0 : ZMod p) = -t + g.top ↔ 0 - sh = -t - sh + g.top := by
          constructor <;> intro h <;> linear_combination h
        by_cases h1' : (0 : ZMod p) = -t + g.top
        · rw [if_pos h1', if_pos (hiff.mp h1'), hφ, hFrob_iter_zpow]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sub_zero, hv_eq k, mul_assoc]
          have hk : k + sh = k - (0 - sh) := by ring
          rw [hk]
        · rw [if_neg h1', if_neg (mt hiff.mpr h1'), map_zero]
      rw [hρ_eval] at hρ_v
      have hi : OMA.P_mo_401301.finEquivZMod p i = 0 := (OMA.P_mo_401301.finEquivZMod p).apply_symm_apply _
      have hj : OMA.P_mo_401301.finEquivZMod p j = -t := (OMA.P_mo_401301.finEquivZMod p).apply_symm_apply _
      rw [hi, hj] at hρ_v
      -- Rewrite sum over WreathCyclic p as double sum over (b, t')
      let eW : WreathCyclic p ≃ (ZMod p → ZMod p) × ZMod p :=
        { toFun := fun g => (g.base, g.top)
          invFun := fun bt => ⟨bt.1, bt.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type] at hρ_v
      rw [← hρ_v]
      refine Finset.sum_congr rfl fun b _ => ?_
      symm
      rw [Finset.sum_eq_single t]
      · simp [eW]
      · intro t' _ ht'
        have hne : (0 : ZMod p) ≠ -t + t' := by
          intro h
          apply ht'
          linear_combination -h
        dsimp only [eW, Equiv.coe_fn_symm_mk]
        rw [if_neg hne, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ t) hmem
    -- Step 3: Fourier transform vanishes for constant v = fun _ => a and all t
    have hFT_const : ∀ (a t₀ : ZMod p),
        ∑ b : ZMod p → ZMod p,
          algebraMap F E (x.coeff ⟨b, t₀⟩) *
            OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, a * b k) = 0 := by
      intro a t₀
      let S_a : ZMod p → E := fun t =>
        ∑ b : ZMod p → ZMod p,
          algebraMap F E (x.coeff ⟨b, t⟩) *
            OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, a * b k)
      have hsum_c : ∀ c : ZMod p, ∑ t : ZMod p, S_a t * OMA.P_mo_401301.zpowZMod ζ (c * t) = 0 := by
        intro c
        have hc := hχ_all (a, c)
        rw [hχ_eval] at hc
        let eW : WreathCyclic p ≃ (ZMod p → ZMod p) × ZMod p :=
          { toFun := fun g => (g.base, g.top)
            invFun := fun bt => ⟨bt.1, bt.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type_right] at hc
        rw [← hc]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [S_a]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [eW, Equiv.coe_fn_symm_mk]
        rw [mul_assoc, ← OMA.P_mo_401301.zpowZMod_add hζ, Finset.mul_sum]
      have hinv : ∑ c : ZMod p, ∑ t : ZMod p,
          S_a t * OMA.P_mo_401301.zpowZMod ζ (c * t) *
            OMA.P_mo_401301.zpowZMod ζ (c * (-t₀)) = 0 := by
        have h0' : ∑ c : ZMod p,
            (∑ t : ZMod p, S_a t * OMA.P_mo_401301.zpowZMod ζ (c * t)) *
              OMA.P_mo_401301.zpowZMod ζ (c * (-t₀)) = 0 := by
          simp [hsum_c]
        rw [← h0']
        refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      rw [Finset.sum_comm] at hinv
      have hcollapse : ∀ t : ZMod p,
          ∑ c : ZMod p, S_a t * OMA.P_mo_401301.zpowZMod ζ (c * t) *
            OMA.P_mo_401301.zpowZMod ζ (c * (-t₀)) =
          S_a t * (if t - t₀ = 0 then (p : E) else 0) := by
        intro t
        have : ∀ c : ZMod p,
            S_a t * OMA.P_mo_401301.zpowZMod ζ (c * t) *
              OMA.P_mo_401301.zpowZMod ζ (c * (-t₀)) =
            S_a t * OMA.P_mo_401301.zpowZMod ζ (c * (t - t₀)) := by
          intro c
          rw [mul_assoc, ← OMA.P_mo_401301.zpowZMod_add hζ]
          congr 2
          ring
        simp_rw [this, ← Finset.mul_sum, OMA.P_mo_401301.sum_zpowZMod_mul hζ]
      simp_rw [hcollapse] at hinv
      rw [Finset.sum_eq_single t₀] at hinv
      · simp only [sub_self, ↓reduceIte] at hinv
        exact (mul_eq_zero.mp hinv).resolve_right hp_ne_zero_E
      · intro t _ ht
        have : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
        simp [this]
      · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
    -- Step 4: Fourier transform vanishes for ALL v and ALL t
    have hFT_all : ∀ (v : ZMod p → ZMod p) (t : ZMod p),
        ∑ b : ZMod p → ZMod p,
          algebraMap F E (x.coeff ⟨b, t⟩) *
            OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * b k) = 0 := by
      intro v t
      by_cases hv : ∃ i j, v i ≠ v j
      · exact hFT_nonconst v hv t
      · push_neg at hv
        have hv' : v = fun _ => v 0 := funext fun k => hv k 0
        rw [hv']
        exact hFT_const (v 0) t
    -- Step 5: Fourier inversion on (ZMod p → ZMod p) shows x.coeff ⟨b₀, t⟩ = 0
    have hx_zero : ∀ g : WreathCyclic p, x.coeff g = 0 := by
      rintro ⟨b₀, t⟩
      have hinv : ∑ v : ZMod p → ZMod p, ∑ b : ZMod p → ZMod p,
          algebraMap F E (x.coeff ⟨b, t⟩) *
            OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * b k) *
            OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * (-b₀ k)) = 0 := by
        have h0' : ∑ v : ZMod p → ZMod p,
            (∑ b : ZMod p → ZMod p,
              algebraMap F E (x.coeff ⟨b, t⟩) *
                OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * b k)) *
              OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * (-b₀ k)) = 0 := by
          simp [hFT_all]
        rw [← h0']
        refine Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
      rw [Finset.sum_comm] at hinv
      have hinner : ∀ b : ZMod p → ZMod p,
          ∑ v : ZMod p → ZMod p,
            algebraMap F E (x.coeff ⟨b, t⟩) *
              OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * b k) *
              OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * (-b₀ k)) =
          algebraMap F E (x.coeff ⟨b, t⟩) *
            (if b = b₀ then ((p : E) ^ p) else 0) := by
        intro b
        have hterm : ∀ v : ZMod p → ZMod p,
            algebraMap F E (x.coeff ⟨b, t⟩) *
              OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * b k) *
              OMA.P_mo_401301.zpowZMod ζ (∑ k : ZMod p, v k * (-b₀ k)) =
            algebraMap F E (x.coeff ⟨b, t⟩) *
              ∏ k : ZMod p, OMA.P_mo_401301.zpowZMod ζ (v k * (b k - b₀ k)) := by
          intro v
          rw [mul_assoc, ← OMA.P_mo_401301.zpowZMod_add hζ, ← Finset.sum_add_distrib,
            ← OMA.P_mo_401301.zpowZMod_sum hζ]
          congr 2
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        rw [← Fintype.prod_sum (fun (k : ZMod p) (c : ZMod p) =>
          OMA.P_mo_401301.zpowZMod ζ (c * (b k - b₀ k)))]
        simp_rw [OMA.P_mo_401301.sum_zpowZMod_mul hζ]
        split_ifs with hb
        · subst hb
          simp [ZMod.card]
        · have hex : ∃ k : ZMod p, b k - b₀ k ≠ 0 := by
            by_contra hall
            push_neg at hall
            exact hb (funext fun k => sub_eq_zero.mp (hall k))
          obtain ⟨k, hk⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
      simp_rw [hinner] at hinv
      rw [Finset.sum_eq_single b₀] at hinv
      · simp only [↓reduceIte] at hinv
        have h0' := (mul_eq_zero.mp hinv).resolve_right (pow_ne_zero p hp_ne_zero_E)
        exact (algebraMap F E).injective (by rwa [map_zero])
      · intro b _ hb
        simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ b₀) hmem
    ext g
    exact hx_zero g
  -- Prove source and target have the same cardinality
  have hcard_eq : Nat.card (MonoidAlgebra F (WreathCyclic p)) =
      Nat.card (F × (Fin ((p ^ 2 - 1) / d) → E) ×
        (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E)) := by
    have hcard_G : Fintype.card (WreathCyclic p) = p ^ (p + 1) := by
      let eW : WreathCyclic p ≃ (ZMod p → ZMod p) × ZMod p :=
        { toFun := fun g => (g.base, g.top)
          invFun := fun bt => ⟨bt.1, bt.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr eW, Fintype.card_prod, Fintype.card_fun, ZMod.card, pow_succ]
    let eMA : MonoidAlgebra F (WreathCyclic p) ≃ (WreathCyclic p → F) :=
      { toFun := fun x g => x.coeff g
        invFun := fun f => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)
        left_inv := fun x => by cases x; simp
        right_inv := fun f => by ext g; simp }
    have hcard_lhs : Nat.card (MonoidAlgebra F (WreathCyclic p)) = q ^ (p ^ (p + 1)) := by
      rw [Nat.card_congr eMA, Nat.card_eq_fintype_card, Fintype.card_fun, hcard_G]
    have hcard_mat : Fintype.card (Matrix (Fin p) (Fin p) E) = Fintype.card E ^ (p * p) := by
      let eM : Matrix (Fin p) (Fin p) E ≃ (Fin p → Fin p → E) := Matrix.of.symm
      rw [Fintype.card_congr eM, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
    have hcard_rhs : Nat.card (F × (Fin ((p ^ 2 - 1) / d) → E) ×
        (Fin ((p ^ (p - 1) - 1) / d) → Matrix (Fin p) (Fin p) E)) =
        q ^ (1 + d * ((p ^ 2 - 1) / d) + d * (p * p) * ((p ^ (p - 1) - 1) / d)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        hcard_mat, hEcard]
      dsimp only [q]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
      congr 1
      ring
    have hd_dvd_p2 : d ∣ p ^ 2 - 1 := by
      have : p - 1 ∣ p ^ 2 - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow p 1 2
      exact hd_dvd_pm1.trans this
    have hd_dvd_pp : d ∣ p ^ (p - 1) - 1 := by
      have : p - 1 ∣ p ^ (p - 1) - 1 := by
        simpa using Nat.sub_dvd_pow_sub_pow p 1 (p - 1)
      exact hd_dvd_pm1.trans this
    have hexp : 1 + d * ((p ^ 2 - 1) / d) + d * (p * p) * ((p ^ (p - 1) - 1) / d) =
        p ^ (p + 1) := by
      rw [Nat.mul_div_cancel' hd_dvd_p2]
      have hterm : d * (p * p) * ((p ^ (p - 1) - 1) / d) = p ^ 2 * (p ^ (p - 1) - 1) := by
        calc d * (p * p) * ((p ^ (p - 1) - 1) / d)
            = p ^ 2 * (d * ((p ^ (p - 1) - 1) / d)) := by ring
          _ = p ^ 2 * (p ^ (p - 1) - 1) := by rw [Nat.mul_div_cancel' hd_dvd_pp]
      rw [hterm]
      have hp1 : 1 ≤ p := hp.out.one_le
      have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (by omega)
      have hpp1 : 1 ≤ p ^ (p - 1) := Nat.one_le_pow (p - 1) p (by omega)
      have hmul : p ^ 2 * (p ^ (p - 1) - 1) = p ^ (p + 1) - p ^ 2 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
        have hadd : 2 + (p - 1) = p + 1 := by omega
        rw [hadd]
      rw [hmul]
      have hle : p ^ 2 ≤ p ^ (p + 1) :=
        Nat.pow_le_pow_right hp.out.pos (by omega)
      omega
    rw [hcard_lhs, hcard_rhs, hexp]
  -- Conclude bijectivity and AlgEquiv
  let eMA : MonoidAlgebra F (WreathCyclic p) ≃ (WreathCyclic p → F) :=
    { toFun := fun x g => x.coeff g
      invFun := fun f => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)
      left_inv := fun x => by cases x; simp
      right_inv := fun f => by ext g; simp }
  letI : Fintype (MonoidAlgebra F (WreathCyclic p)) := Fintype.ofEquiv _ eMA.symm
  have hΦ_bij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, ?_⟩
    rwa [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  exact ⟨AlgEquiv.ofBijective Φ hΦ_bij⟩
