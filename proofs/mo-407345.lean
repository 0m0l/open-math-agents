import OMAStatements.S_mo_407345
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_407345

namespace X322C

noncomputable instance (priority := 10000) qbarRatAlgX : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ

noncomputable instance (priority := 10000) interRatAlgX (L : IntermediateField ℚ Qbar) : Algebra ℚ L :=
  L.algebra'

instance qbarAlgX : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
instance qbarClosX : IsAlgClosure ℚ Qbar := by exact AlgebraicClosure.instIsAlgClosure ℚ
instance qbarNormX : Normal ℚ Qbar := IsAlgClosure.normal ℚ Qbar
instance qbarGalX : IsGalois ℚ Qbar := IsGalois.mk

lemma rat_int (q : ℚ) (h : IsIntegral ℤ (algebraMap ℚ Qbar q)) : ∃ n : ℤ, (n : ℚ) = q := by
  have hinj : Function.Injective ((Algebra.ofId ℚ Qbar).restrictScalars ℤ) :=
    (algebraMap ℚ Qbar).injective
  have h' : IsIntegral ℤ q := (isIntegral_algHom_iff _ hinj).1 h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact ⟨y, by rw [← hy]; simp⟩

lemma fixed_rat (x : Qbar) (h : ∀ σ : GQ, σ x = x) : ∃ q : ℚ, algebraMap ℚ Qbar q = x :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h

lemma item1 (x : OQbar) : x ∈ H0O ↔ ∃ n : ℤ, (n : OQbar) = x := by
  constructor
  · intro hx
    have hfix : ∀ σ : GQ, σ x.1 = x.1 := fun σ => congrArg Subtype.val (hx σ)
    obtain ⟨q, hq⟩ := fixed_rat x.1 hfix
    have hint : IsIntegral ℤ (algebraMap ℚ Qbar q) := by rw [hq]; exact x.2
    obtain ⟨n, hn⟩ := rat_int q hint
    refine ⟨n, Subtype.ext ?_⟩
    rw [← hq, ← hn]
    simp
  · rintro ⟨n, rfl⟩ σ
    apply Subtype.ext
    show σ ((n : OQbar) : Qbar) = ((n : OQbar) : Qbar)
    simp

lemma h90 (c : GQ → Qbar) (hc : ∀ σ τ : GQ, c (σ * τ) = c σ + σ (c τ))
    (S : Set Qbar) (hS : S.Finite) (hloc : ∀ σ τ : GQ, (∀ a ∈ S, σ a = τ a) → c σ = c τ) :
    ∃ b : Qbar, ∀ σ : GQ, c σ = σ b - b := by
  classical
  have : Finite S := hS.to_subtype
  let φ : GQ → (S → Qbar) := fun σ a => σ a.1
  have hfin : (Set.range φ).Finite := by
    have hsub : Set.range φ ⊆ Set.pi Set.univ (fun a : S => ((minpoly ℚ a.1).rootSet Qbar)) := by
      rintro _ ⟨σ, rfl⟩ a _
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a.1), ?_⟩
      show Polynomial.aeval (σ a.1) (minpoly ℚ a.1) = 0
      rw [← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hpi : (Set.pi Set.univ (fun a : S => ((minpoly ℚ a.1).rootSet Qbar))).Finite :=
      Set.Finite.pi (fun a => Polynomial.rootSet_finite _ _)
    exact hpi.subset hsub
  set V := hfin.toFinset with hV
  have hmemV : ∀ σ, φ σ ∈ V := fun σ => hfin.mem_toFinset.2 ⟨σ, rfl⟩
  have rep : ∀ v ∈ V, ∃ σ, φ σ = v := fun v hv => hfin.mem_toFinset.1 hv
  choose! ρ hρ using rep
  have hloc' : ∀ σ τ, φ σ = φ τ → c σ = c τ :=
    fun σ τ h => hloc σ τ (fun a ha => congrFun h ⟨a, ha⟩)
  have hφ : ∀ σ τ : GQ, ∀ a : S, φ (σ * τ) a = σ (φ τ a) := fun _ _ _ => rfl
  have hshift : ∀ σ : GQ, ∑ v ∈ V, c (σ * ρ v) = ∑ v ∈ V, c (ρ v) := by
    intro σ
    apply Finset.sum_bij' (fun v _ => φ (σ * ρ v)) (fun w _ => φ (σ⁻¹ * ρ w))
    · intro v _; exact hmemV _
    · intro w _; exact hmemV _
    · intro v hv
      funext a
      have h1 := congrFun (hρ _ (hmemV (σ * ρ v))) a
      rw [hφ, h1, hφ, hρ v hv]
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · intro w hw
      funext a
      have h1 := congrFun (hρ _ (hmemV (σ⁻¹ * ρ w))) a
      rw [hφ, h1, hφ, hρ w hw]
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    · intro v _
      exact hloc' _ _ (hρ _ (hmemV _)).symm
  set T := ∑ v ∈ V, c (ρ v) with hT
  have hn : (V.card : Qbar) ≠ 0 := by
    have : 0 < V.card := Finset.card_pos.2 ⟨_, hmemV 1⟩
    exact_mod_cast this.ne'
  have key : ∀ σ : GQ, σ T = T - V.card * c σ := by
    intro σ
    rw [hT, map_sum]
    have : ∀ v ∈ V, σ (c (ρ v)) = c (σ * ρ v) - c σ := fun v _ => by rw [hc]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hshift, Finset.sum_const, nsmul_eq_mul]
  refine ⟨-(T / V.card), fun σ => ?_⟩
  rw [map_neg, map_div₀, map_natCast, key]
  field_simp
  ring

lemma item2 : Subsingleton H1ContQbar := by
  constructor
  suffices h : ∀ x : H1ContQbar, x = 0 by intro a b; rw [h a, h b]
  intro x
  refine QuotientAddGroup.induction_on x (fun c => ?_)
  rw [QuotientAddGroup.eq_zero_iff]
  obtain ⟨hc, S, hS, hloc⟩ := c.2
  obtain ⟨b, hb⟩ := h90 c.1 hc S hS hloc
  exact ⟨b, hb⟩

lemma cocO (c : Z1ContO) : ∃ b : Qbar, ∀ σ : GQ, (c.1 σ).1 = σ b - b := by
  obtain ⟨hc, S, hS, hloc⟩ := c.2
  exact h90 (fun σ => (c.1 σ).1) (fun σ τ => by have := congrArg Subtype.val (hc σ τ); exact this)
    S hS (fun σ τ h => congrArg Subtype.val (hloc σ τ h))

lemma item3a : Function.Surjective connectingHom := by
  intro y
  refine QuotientAddGroup.induction_on y (fun c => ?_)
  obtain ⟨b, hb⟩ := cocO c
  have hmem : b ∈ invModO := fun σ => by rw [← hb σ]; exact (c.1 σ).2
  refine ⟨⟨b, hmem⟩, ?_⟩
  show (QuotientAddGroup.mk _ : H1ContO) = QuotientAddGroup.mk c
  congr 1
  apply Subtype.ext
  funext σ
  apply Subtype.ext
  exact (hb σ).symm

lemma conn_zero_iff (x : invModO) :
    connectingHom x = 0 ↔ ∃ b : OQbar, ∀ σ : GQ, σ x.1 - x.1 = σ b.1 - b.1 := by
  show (QuotientAddGroup.mk _ : H1ContO) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, fun σ => congrArg Subtype.val (hb σ)⟩
  · rintro ⟨b, hb⟩; exact ⟨b, fun σ => Subtype.ext (hb σ)⟩

lemma item3b (x : invModO) : connectingHom x = 0 ↔
    ∃ (q : ℚ) (b : OQbar), x.1 = algebraMap ℚ Qbar q + b.1 := by
  rw [conn_zero_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨q, hq⟩ := fixed_rat (x.1 - b.1) (fun σ => by rw [map_sub]; linear_combination hb σ)
    exact ⟨q, b, by rw [hq]; ring⟩
  · rintro ⟨q, b, hx⟩
    exact ⟨b, fun σ => by rw [hx, map_add]; simp only [eq_ratCast, map_ratCast]; ring⟩

lemma item4 (c : H1ContO) : ∃ d : ℕ, 0 < d ∧ d • c = 0 := by
  refine QuotientAddGroup.induction_on c (fun c => ?_)
  obtain ⟨β, hβ⟩ := cocO c
  have halg : IsAlgebraic ℤ β :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic β)
  obtain ⟨y, hy0, hyint⟩ := halg.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hint : IsIntegral ℤ ((y.natAbs : Qbar) * β) := by
    rcases Int.natAbs_eq y with h | h
    · have e : (y.natAbs : Qbar) = (y : Qbar) := by
        conv_rhs => rw [h]
        exact (Int.cast_natCast _).symm
      rw [e, ← zsmul_eq_mul]; exact hyint
    · have e : (y.natAbs : Qbar) = -(y : Qbar) := by
        conv_rhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, neg_neg]
      rw [e, neg_mul, ← zsmul_eq_mul]; exact hyint.neg
  refine ⟨⟨_, hint⟩, fun σ => ?_⟩
  apply Subtype.ext
  show (((y.natAbs • c : Z1ContO) : GQ → OQbar) σ : Qbar) =
    σ ((y.natAbs : Qbar) * β) - (y.natAbs : Qbar) * β
  simp only [AddSubgroup.coe_nsmul, Pi.smul_apply]
  have e : ((y.natAbs • (c : GQ → OQbar) σ : OQbar) : Qbar) = y.natAbs • (((c : GQ → OQbar) σ : OQbar) : Qbar) := by
    exact AddSubmonoidClass.coe_nsmul _ _
  rw [e, hβ, nsmul_eq_mul, map_mul, map_natCast]
  ring

lemma item5 (L : IntermediateField ℚ Qbar) [Normal ℚ L] [FiniteDimensional ℚ L]
    (c : (L ≃ₐ[ℚ] L) → integralClosure ℤ L)
    (hc : ∀ σ τ : L ≃ₐ[ℚ] L, c (σ * τ) = c σ +
      ⟨σ (c τ).1, IsIntegral.map (σ.toAlgHom.restrictScalars ℤ) (c τ).2⟩) :
    inflateCocycle L c hc ∈ B1O ↔
      ∃ b : integralClosure ℤ L, ∀ τ : L ≃ₐ[ℚ] L,
        c τ = ⟨τ b.1, IsIntegral.map (τ.toAlgHom.restrictScalars ℤ) b.2⟩ - b := by
  constructor
  · rintro ⟨B, hB⟩
    have hB' : ∀ σ : GQ, (((c (σ.restrictNormal L)).1 : L) : Qbar) = σ B.1 - B.1 :=
      fun σ => congrArg Subtype.val (hB σ)
    have hc1 : ((c 1).1 : L) = 0 := by
      have hv : ((c 1).1 : L) = (c 1).1 + (c 1).1 := by
        have := congrArg Subtype.val (hc 1 1)
        rw [mul_one] at this
        exact this
      linear_combination -hv
    have hfixL : ∀ σ ∈ L.fixingSubgroup, σ B.1 = B.1 := by
      intro σ hσ
      have hres : σ.restrictNormal L = 1 := by
        apply AlgEquiv.ext
        intro x
        apply Subtype.ext
        have h1 := AlgEquiv.restrictNormal_commutes σ L x
        have h2 : σ (x : Qbar) = x := by
          exact (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ x.1 x.2
        show algebraMap L Qbar (σ.restrictNormal L x) = algebraMap L Qbar x
        rw [h1]
        exact h2
      have := hB' σ
      rw [hres, hc1] at this
      simp only [ZeroMemClass.coe_zero] at this
      linear_combination -this
    have hmemL : B.1 ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact hfixL σ hσ
    let b0 : L := ⟨B.1, hmemL⟩
    have hb0 : IsIntegral ℤ b0 :=
      (isIntegral_algHom_iff (L.val.restrictScalars ℤ) Subtype.val_injective).1 B.2
    refine ⟨⟨b0, hb0⟩, fun τ => ?_⟩
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := L) Qbar τ
    have hσ' : σ.restrictNormal L = τ := hσ
    apply Subtype.ext
    apply Subtype.ext
    have h1 := hB' σ
    rw [hσ'] at h1
    rw [h1]
    show σ B.1 - B.1 = ((τ b0 - b0 : L) : Qbar)
    rw [AddSubgroupClass.coe_sub, ← hσ']
    have h2 := AlgEquiv.restrictNormal_commutes σ L b0
    show σ B.1 - B.1 = algebraMap L Qbar (σ.restrictNormal L b0) - B.1
    rw [h2]
    rfl
  · rintro ⟨b, hb⟩
    refine ⟨⟨((b.1 : L) : Qbar), IsIntegral.map (L.val.restrictScalars ℤ) b.2⟩, fun σ => ?_⟩
    apply Subtype.ext
    show (((c (σ.restrictNormal L)).1 : L) : Qbar) = σ ((b.1 : L) : Qbar) - ((b.1 : L) : Qbar)
    rw [hb]
    show (((σ.restrictNormal L) b.1 - b.1 : L) : Qbar) = _
    rw [AddSubgroupClass.coe_sub]
    have h2 := AlgEquiv.restrictNormal_commutes σ L b.1
    exact congrArg (· - ((b.1 : L) : Qbar)) h2

lemma nonint (z : Qbar) (hz : IsIntegral ℤ z) (a b : ℤ) (hb : ¬ (b ∣ a)) (h : z * b = a) :
    False := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, mul_zero] at h
    have : a = 0 := by exact_mod_cast h.symm
    rw [this] at hb
    exact hb (dvd_refl 0)
  have hbq : (b : Qbar) ≠ 0 := by exact_mod_cast hb0
  have hzq : z = algebraMap ℚ Qbar ((a : ℚ) / b) := by
    rw [eq_ratCast]; push_cast; rw [← h]; field_simp
  obtain ⟨n, hn⟩ := rat_int _ (hzq ▸ hz)
  apply hb
  refine ⟨n, ?_⟩
  have hbq' : (b : ℚ) ≠ 0 := by exact_mod_cast hb0
  rw [eq_div_iff hbq'] at hn
  have : ((a : ℤ) : ℚ) = ((b * n : ℤ) : ℚ) := by push_cast; rw [← hn]; ring
  exact_mod_cast this

lemma intCast_integral (t : ℤ) : IsIntegral ℤ (t : Qbar) := by
  rw [← eq_intCast (algebraMap ℤ Qbar) t]; exact isIntegral_algebraMap

lemma int_sq (z : Qbar) (D : ℤ) (h : z ^ 2 = D) : IsIntegral ℤ z :=
  IsIntegral.of_pow (n := 2) (by norm_num) (by rw [h]; exact intCast_integral D)

lemma red (c : Qbar) (hc : IsIntegral ℤ c) (q : ℚ) (b : OQbar)
    (h : c / 2 = algebraMap ℚ Qbar q + b.1) :
    IsIntegral ℤ (c / 2) ∨ IsIntegral ℤ ((c - 1) / 2) := by
  have hb : IsIntegral ℤ b.1 := b.2
  have h2q : algebraMap ℚ Qbar (2 * q) = c - (b.1 + b.1) := by
    rw [map_mul, map_ofNat]; linear_combination -2 * h
  obtain ⟨n, hn⟩ := rat_int (2 * q) (by rw [h2q]; exact hc.sub (hb.add hb))
  have hq : algebraMap ℚ Qbar q = (q : Qbar) := eq_ratCast _ q
  rcases Int.even_or_odd' n with ⟨t, ht | ht⟩
  · left
    have : (q : Qbar) = (t : Qbar) := by
      have : q = t := by
        have := hn; rw [ht] at this; push_cast at this; linarith
      rw [this]; push_cast; rfl
    rw [h, hq, this]
    exact (intCast_integral t).add hb
  · right
    have : (q : Qbar) = (t : Qbar) + 1 / 2 := by
      have : q = t + 1 / 2 := by
        have := hn; rw [ht] at this; push_cast at this; linarith
      rw [this]; push_cast; ring
    have e : (c - 1) / 2 = (t : Qbar) + b.1 := by linear_combination h + (hq.trans this)
    rw [e]
    exact (intCast_integral t).add hb

lemma half_mem (z : Qbar) (D : ℤ) (h : z ^ 2 = D) : z / 2 ∈ invModO := by
  intro σ
  have hσ : (σ z) ^ 2 = z ^ 2 := by rw [← map_pow, h, map_intCast]
  have hz := int_sq z D h
  have h2 : σ (z / 2) = σ z / 2 := by rw [map_div₀, map_ofNat]
  rw [h2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hσ with h3 | h3
  · rw [h3, sub_self]; exact zero_mem _
  · rw [h3]
    have : -z / 2 - z / 2 = -z := by ring
    rw [this]; exact hz.neg

lemma conn_ne (c : Qbar) (hc : IsIntegral ℤ c) (h1 : ¬ IsIntegral ℤ (c / 2))
    (h2 : ¬ IsIntegral ℤ ((c - 1) / 2)) (w : invModO) (hw : w.1 = c / 2) :
    connectingHom w ≠ 0 := by
  intro h0
  obtain ⟨q, b, hq⟩ := (item3b w).1 h0
  rw [hw] at hq
  rcases red c hc q b hq with h | h
  · exact h1 h
  · exact h2 h

lemma item6 : ∃ x y : H1ContO, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ 2 • x = 0 ∧ 2 • y = 0 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) (n := 2) (by norm_num)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qbar) (n := 2) (by norm_num)
  have hi' : i ^ 2 = ((-1 : ℤ) : Qbar) := by rw [hi]; push_cast; ring
  have hs' : s ^ 2 = ((2 : ℤ) : Qbar) := by rw [hs]; push_cast; ring
  have hiI := int_sq i (-1) hi'
  have hsI := int_sq s 2 hs'
  let w1 : invModO := ⟨i / 2, half_mem i (-1) hi'⟩
  let w2 : invModO := ⟨s / 2, half_mem s 2 hs'⟩
  have two_zero : ∀ (z : Qbar) (hz : IsIntegral ℤ z) (w : invModO), w.1 = z / 2 →
      2 • connectingHom w = 0 := by
    intro z hz w hw
    rw [← map_nsmul, item3b]
    refine ⟨0, ⟨z, hz⟩, ?_⟩
    rw [AddSubmonoidClass.coe_nsmul, hw, map_zero, zero_add, nsmul_eq_mul]
    push_cast; ring
  refine ⟨connectingHom w1, connectingHom w2, ?_, ?_, ?_, two_zero i hiI w1 rfl,
    two_zero s hsI w2 rfl⟩
  · apply conn_ne i hiI _ _ w1 rfl
    · intro h
      exact nonint _ (h.pow 2) (-1) 4 (by decide) (by push_cast; linear_combination hi)
    · intro h
      exact nonint _ (h.pow 4) (-1) 4 (by decide)
        (by push_cast; linear_combination (i ^ 2 - 4 * i + 5) / 4 * hi)
  · apply conn_ne s hsI _ _ w2 rfl
    · intro h
      exact nonint _ (h.pow 2) 1 2 (by decide) (by push_cast; linear_combination hs / 2)
    · intro h
      exact nonint _ ((h.pow 2).add h) 1 4 (by decide) (by push_cast; linear_combination hs)
  · intro hxy
    have h0 : connectingHom (w1 - w2) = 0 := by rw [map_sub, hxy, sub_self]
    revert h0
    apply conn_ne (i - s) (hiI.sub hsI)
    · intro h
      have hz : IsIntegral ℤ (((i - s) / 2) ^ 2 + ((i - s) / 2) ^ 2 + i * s) :=
        ((h.pow 2).add (h.pow 2)).add (hiI.mul hsI)
      exact nonint _ hz 1 2 (by decide) (by push_cast; linear_combination hi + hs)
    · intro h
      have hw : ((i - s - 1) / 2) ^ 2 + (i - s - 1) / 2 = -(i * s) / 2 := by
        linear_combination (hi + hs) / 4
      have hz : IsIntegral ℤ ((((i - s - 1) / 2) ^ 2 + (i - s - 1) / 2) ^ 2) :=
        ((h.pow 2).add h).pow 2
      rw [hw] at hz
      exact nonint _ hz (-1) 2 (by decide)
        (by push_cast; linear_combination (s ^ 2 * hi - hs) / 2)
    · show i / 2 - s / 2 = (i - s) / 2
      ring

lemma gauss_tate : Nonempty (tateH0 (ℤ × ℤ) gaussConj
    (fun p => by ext <;> simp [gaussConj]) ≃+ ZMod 2) := by
  let F : fixedSubgroup (ℤ × ℤ) gaussConj →+ ZMod 2 :=
    { toFun := fun m => ((m.1.1 : ℤ) : ZMod 2)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hF : Function.Surjective F := by
    intro z
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨(a, 0), by show gaussConj (a, 0) = (a, 0); ext <;> simp [gaussConj]⟩, rfl⟩
  have hker : AddMonoidHom.range (normIntoFixed (ℤ × ℤ) gaussConj
      (fun p => by ext <;> simp [gaussConj])) = F.ker := by
    ext m
    have hm : gaussConj m.1 = m.1 := m.2
    have hb : m.1.2 = 0 := by
      have := congrArg Prod.snd hm
      simp only [gaussConj, AddEquiv.coe_mk, Equiv.coe_fn_mk] at this
      omega
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨p, hp⟩
      have : p.1 + p.1 = m.1.1 := congrArg (fun m => m.1.1) hp
      show ((m.1.1 : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨p.1, by push_cast; omega⟩
    · intro h
      have h' : ((m.1.1 : ℤ) : ZMod 2) = 0 := h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
      obtain ⟨u, hu⟩ := h'
      refine ⟨(u, 0), ?_⟩
      apply Subtype.ext
      ext
      · show u + u = m.1.1; push_cast at hu; omega
      · show (0 : ℤ) + -0 = m.1.2; rw [hb]; simp
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F hF)⟩

lemma gauss_h1 : Nonempty (groupH1 (ℤ × ℤ) gaussConj
    (fun p => by ext <;> simp [gaussConj]) ≃+ ZMod 2) := by
  let F : kerNormSubgroup (ℤ × ℤ) gaussConj →+ ZMod 2 :=
    { toFun := fun m => ((m.1.2 : ℤ) : ZMod 2)
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hF : Function.Surjective F := by
    intro z
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨(0, a), by show (0, a) + gaussConj (0, a) = 0; ext <;> simp [gaussConj]⟩, rfl⟩
  have hker : AddMonoidHom.range (coboundaryIntoKer (ℤ × ℤ) gaussConj
      (fun p => by ext <;> simp [gaussConj])) = F.ker := by
    ext m
    have hm : m.1 + gaussConj m.1 = 0 := m.2
    have ha : m.1.1 = 0 := by
      have := congrArg Prod.fst hm
      simp only [gaussConj, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.fst_add, Prod.fst_zero] at this
      omega
    rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨p, hp⟩
      have : -p.2 - p.2 = m.1.2 := congrArg (fun m => m.1.2) hp
      show ((m.1.2 : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨-p.2, by push_cast; omega⟩
    · intro h
      have h' : ((m.1.2 : ℤ) : ZMod 2) = 0 := h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
      obtain ⟨u, hu⟩ := h'
      refine ⟨(0, -u), ?_⟩
      apply Subtype.ext
      ext
      · show (0 : ℤ) - 0 = m.1.1; rw [ha]; simp
      · show -(-u) - (-u) = m.1.2; push_cast at hu; omega
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F hF)⟩

lemma golden_tate : Subsingleton (tateH0 (ℤ × ℤ) goldenConj
    (fun p => by ext <;> dsimp [goldenConj] <;> omega)) := by
  constructor
  suffices h : ∀ x : tateH0 (ℤ × ℤ) goldenConj (fun p => by ext <;> dsimp [goldenConj] <;> omega),
      x = 0 by intro a b; rw [h a, h b]
  intro x
  refine QuotientAddGroup.induction_on x (fun m => ?_)
  rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  have hm : goldenConj m.1 = m.1 := m.2
  have hb : m.1.2 = 0 := by
    have := congrArg Prod.snd hm
    simp only [goldenConj, AddEquiv.coe_mk, Equiv.coe_fn_mk] at this
    omega
  refine ⟨(0, m.1.1), ?_⟩
  apply Subtype.ext
  ext
  · show (0 : ℤ) + (0 + m.1.1) = m.1.1; ring
  · show m.1.1 + -m.1.1 = m.1.2; rw [hb]; ring

lemma golden_h1 : Subsingleton (groupH1 (ℤ × ℤ) goldenConj
    (fun p => by ext <;> dsimp [goldenConj] <;> omega)) := by
  constructor
  suffices h : ∀ x : groupH1 (ℤ × ℤ) goldenConj (fun p => by ext <;> dsimp [goldenConj] <;> omega),
      x = 0 by intro a b; rw [h a, h b]
  intro x
  refine QuotientAddGroup.induction_on x (fun m => ?_)
  rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  have hm : m.1 + goldenConj m.1 = 0 := m.2
  have hb : m.1.2 = -2 * m.1.1 := by
    have := congrArg Prod.fst hm
    simp only [goldenConj, AddEquiv.coe_mk, Equiv.coe_fn_mk, Prod.fst_add, Prod.fst_zero] at this
    omega
  refine ⟨(0, m.1.1), ?_⟩
  apply Subtype.ext
  ext
  · show (0 : ℤ) + m.1.1 - 0 = m.1.1; ring
  · show -m.1.1 - m.1.1 = m.1.2; rw [hb]; ring

end X322C

theorem OMA.solution : type_of% @OMA.S_mo_407345.main :=
  ⟨X322C.item1, X322C.item2, ⟨X322C.item3a, X322C.item3b⟩, X322C.item4,
    fun L _ _ c hc => X322C.item5 L c hc, X322C.item6, ⟨X322C.gauss_tate, X322C.gauss_h1⟩,
    ⟨X322C.golden_tate, X322C.golden_h1⟩⟩
