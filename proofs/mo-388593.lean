import OMAStatements.S_mo_388593
import Mathlib

open NumberField Polynomial

namespace OMA.Aux388593

lemma exTheta (N : Type) [Field N] [NumberField N] :
    ∃ θ : 𝓞 N, θ ≠ 0 ∧ ∀ g : N ≃ₐ[ℚ] N, g ≠ 1 → g (θ : N) ≠ θ := by
  classical
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ N
  have hgen : ∀ g : N ≃ₐ[ℚ] N, g pb.gen = pb.gen → g = 1 := by
    intro g hg
    have : (g : N →ₐ[ℚ] N) = AlgHom.id ℚ N := pb.algHom_ext (by simpa using hg)
    ext x
    exact DFunLike.congr_fun this x
  have halg : IsAlgebraic ℤ pb.gen :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ N).2 (Algebra.IsAlgebraic.isAlgebraic pb.gen)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  by_cases h0 : pb.gen = 0
  · refine ⟨1, one_ne_zero, fun g hg _ => hg (hgen g ?_)⟩
    rw [h0, map_zero]
  · refine ⟨⟨y • pb.gen, hint⟩, ?_, ?_⟩
    · intro h
      have : y • pb.gen = 0 := congrArg Subtype.val h
      rcases smul_eq_zero.1 this with h | h
      · exact hy h
      · exact h0 h
    · intro g hg h
      apply hg
      apply hgen
      change g (y • pb.gen) = y • pb.gen at h
      rw [map_zsmul] at h
      exact smul_right_injective N hy h

lemma exNonunit (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] (c : 𝓞 N) (hc : c ≠ 0) :
    ∃ k : ℕ, ¬ IsUnit (1 + (k : 𝓞 N) * c) := by
  classical
  by_contra hcon
  push Not at hcon
  have hcN : (c : N) ≠ 0 := by
    intro h; exact hc (RingOfIntegers.ext (by simpa using h))
  let q : N[X] := ∏ g : N ≃ₐ[ℚ] N, (C (g (c : N)) * X + C 1)
  have hgc : ∀ g : N ≃ₐ[ℚ] N, g (c : N) ≠ 0 := fun g => by simpa using hcN
  have hev : ∀ k : ℕ, (q ^ 2 - 1).eval (k : N) = 0 := by
    intro k
    have h1 := (NumberField.isUnit_iff_norm).1 (hcon k)
    rw [RingOfIntegers.coe_norm] at h1
    have h2 : (Algebra.norm ℚ ((1 + (k : 𝓞 N) * c : 𝓞 N) : N)) ^ 2 = 1 := by
      rw [← sq_abs, h1]; norm_num
    have h3 := Algebra.norm_eq_prod_automorphisms ℚ ((1 + (k : 𝓞 N) * c : 𝓞 N) : N)
    have h4 : q.eval (k : N) = algebraMap ℚ N (Algebra.norm ℚ ((1 + (k : 𝓞 N) * c : 𝓞 N) : N)) := by
      rw [h3]
      simp only [q, eval_prod]
      refine Finset.prod_congr rfl fun g _ => ?_
      simp
      ring
    rw [eval_sub, eval_pow, h4, ← map_pow, h2]
    simp
  have hz : q ^ 2 - 1 = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono (s := Set.range (fun k : ℕ => (k : N))) ?_ ?_
    · rintro _ ⟨k, rfl⟩; exact hev k
    · exact Set.infinite_range_of_injective Nat.cast_injective
  have hq : q ^ 2 = 1 := sub_eq_zero.1 hz
  have hu : IsUnit q := IsUnit.of_mul_eq_one q (by rw [← sq]; exact hq)
  have hd : C ((1 : N ≃ₐ[ℚ] N) (c : N)) * X + C 1 ∣ q :=
    Finset.dvd_prod_of_mem (fun g : N ≃ₐ[ℚ] N => (C (g (c : N)) * X + C 1 : N[X])) (Finset.mem_univ 1)
  have hu2 := isUnit_of_dvd_unit hd hu
  have := natDegree_eq_zero_of_isUnit hu2
  rw [natDegree_linear (hgc 1)] at this
  exact one_ne_zero this

noncomputable abbrev act {N : Type} [Field N] [NumberField N] (g : N ≃ₐ[ℚ] N) : 𝓞 N ≃+* 𝓞 N :=
  RingOfIntegers.mapRingEquiv g.toRingEquiv

lemma exPrime (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] :
    ∃ P : Ideal (𝓞 N), P.IsMaximal ∧ P ≠ ⊥ ∧
      ∀ g : N ≃ₐ[ℚ] N, g ≠ 1 → ∃ z ∈ P, act g z ∉ P := by
  classical
  obtain ⟨θ, hθ0, hθ⟩ := exTheta N
  let Δ : 𝓞 N := ∏ g ∈ (Finset.univ : Finset (N ≃ₐ[ℚ] N)).erase 1, (act g θ - θ)
  have hΔ : Δ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun g hg h => ?_
    exact hθ g (Finset.ne_of_mem_erase hg) (congrArg (fun z : 𝓞 N => (z : N)) (sub_eq_zero.1 h))
  let D : ℕ := Ideal.absNorm (Ideal.span {Δ})
  have hD0 : D ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot] at h
    exact hΔ h
  have hDd : Δ ∣ (D : 𝓞 N) := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)
  have hD0' : (D : 𝓞 N) ≠ 0 := by exact_mod_cast hD0
  obtain ⟨k, hk⟩ := exNonunit N ((D : 𝓞 N) * θ) (mul_ne_zero hD0' hθ0)
  obtain ⟨P, hP, hmem⟩ := exists_max_ideal_of_mem_nonunits hk
  have hkD : (k : 𝓞 N) * D ∉ P := by
    intro h
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have := P.sub_mem hmem (P.mul_mem_right θ h)
    have e : (1 + (k : 𝓞 N) * ((D : 𝓞 N) * θ)) - (k : 𝓞 N) * (D : 𝓞 N) * θ = 1 := by ring
    rwa [e] at this
  refine ⟨P, hP, ?_, ?_⟩
  · rintro rfl
    have : IsField (𝓞 N) := Ring.isField_iff_maximal_bot.2 hP
    exact RingOfIntegers.not_isField N this
  · intro g hg
    refine ⟨_, hmem, fun h => ?_⟩
    have h2 := P.sub_mem h hmem
    have e : act g (1 + (k : 𝓞 N) * ((D : 𝓞 N) * θ)) - (1 + (k : 𝓞 N) * ((D : 𝓞 N) * θ)) = (k : 𝓞 N) * (D : 𝓞 N) * (act g θ - θ) := by
      simp only [map_add, map_mul, map_natCast, map_one]; ring
    rw [e] at h2
    have hpr := hP.isPrime
    rcases hpr.mem_or_mem h2 with h3 | h3
    · exact hkD h3
    · apply hkD
      refine P.mul_mem_left _ ?_
      have hd : (act g θ - θ) ∣ Δ :=
        Finset.dvd_prod_of_mem (fun g : N ≃ₐ[ℚ] N => (act g θ - θ)) (Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩)
      exact P.mem_of_dvd (hd.trans hDd) h3

lemma exAlpha (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] :
    ∃ α : N, ∀ S : Finset (N ≃ₐ[ℚ] N), S.Nonempty → ¬ IsSquare (∏ g ∈ S, g α) := by
  classical
  obtain ⟨P, hP, hP0, hst⟩ := exPrime N
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 N) := ⟨P, hP.isPrime, hP0⟩
  let Q : (N ≃ₐ[ℚ] N) → Ideal (𝓞 N) := fun g => P.comap (act g : 𝓞 N →+* 𝓞 N)
  have hcop : IsCoprime (P ^ 2) (∏ g ∈ (Finset.univ : Finset (N ≃ₐ[ℚ] N)).erase 1, Q g) := by
    refine IsCoprime.prod_right fun g hg => ?_
    refine IsCoprime.pow_left ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    have hne := Finset.ne_of_mem_erase hg
    obtain ⟨z, hz, hz'⟩ := hst g hne
    have hQm : (Q g).IsMaximal := Ideal.comap_isMaximal_of_surjective _ (act g).surjective
    refine hP.1.2 _ (lt_of_le_of_ne le_sup_left fun h => ?_)
    have hle : Q g ≤ P := by rw [h]; exact le_sup_right
    have heq : Q g = P := hQm.eq_of_le hP.ne_top hle
    apply hz'
    have : z ∈ Q g := by rw [heq]; exact hz
    exact this
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.1 hcop
  obtain ⟨π, hπ, hπ2⟩ : ∃ π ∈ P, π ∉ P ^ 2 := by
    have : ¬ P ≤ P ^ 2 := by
      intro h
      have := Ideal.pow_right_strictAnti P hP0 hP.ne_top (show 1 < 2 by norm_num)
      change P ^ 2 < P ^ 1 at this
      rw [pow_one] at this
      exact absurd h (not_le_of_gt this)
    exact Set.not_subset.1 this
  let a : 𝓞 N := π * j + i
  have hi1 : i ∈ P := Ideal.pow_le_self two_ne_zero hi
  have ha1 : a ∈ P := P.add_mem (P.mul_mem_right _ hπ) hi1
  have ha2 : a ∉ P ^ 2 := by
    intro h
    apply hπ2
    have e : π = a - (1 - π) * i := by
      have : j = 1 - i := by rw [← hij]; ring
      simp only [a, this]; ring
    rw [e]
    exact (P ^ 2).sub_mem h ((P ^ 2).mul_mem_left _ hi)
  have hag : ∀ g : N ≃ₐ[ℚ] N, g ≠ 1 → act g a ∉ P := by
    intro g hg h
    have hjQ : j ∈ Q g := by
      have := Ideal.prod_le_inf (hj)
      exact (Finset.inf_le (f := Q) (Finset.mem_erase.2 ⟨hg, Finset.mem_univ g⟩)) this
    have hjP : act g j ∈ P := hjQ
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have e : (1 : 𝓞 N) = act g a - (act g π - 1) * act g j := by
      have : i = 1 - j := by rw [← hij]; ring
      simp only [a, this, map_add, map_mul, map_sub, map_one]; ring
    rw [e]
    exact P.sub_mem h (P.mul_mem_left _ hjP)
  let w := v.valuation N
  have hw1 : w (a : N) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    change v.valuation N (algebraMap (𝓞 N) N a) ≤ _
    rw [v.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem, pow_one]
    exact ha1
  have hw2 : ¬ w (a : N) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    change ¬ v.valuation N (algebraMap (𝓞 N) N a) ≤ _
    rw [v.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]
    exact ha2
  have hwg : ∀ g : N ≃ₐ[ℚ] N, g ≠ 1 → w (g (a : N)) = 1 := by
    intro g hg
    change v.valuation N (algebraMap (𝓞 N) N (act g a)) = 1
    rw [v.valuation_eq_one_iff_notMem]
    exact hag g hg
  refine ⟨a, fun S ⟨h, hS⟩ ⟨β, hβ⟩ => ?_⟩
  have h1 := congrArg (fun z => w (h⁻¹ z)) hβ
  simp only [map_prod, map_mul] at h1
  rw [Finset.prod_eq_single_of_mem h hS] at h1
  · have e : h⁻¹ (h (a : N)) = a := by
      rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
    rw [e] at h1
    rw [h1] at hw1 hw2
    generalize w (h⁻¹ β) = y at hw1 hw2
    induction y using WithZero.expRecOn with
    | zero => simp at hw2
    | exp m =>
      rw [← WithZero.exp_add, WithZero.exp_le_exp] at hw1 hw2
      omega
  · intro g _ hg
    rw [← AlgEquiv.mul_apply]
    apply hwg
    intro h2
    exact hg (inv_mul_eq_one.1 h2).symm

noncomputable abbrev Om : Type := AlgebraicClosure ℚ
instance iA : Algebra.IsAlgebraic ℚ Om := by
  convert (AlgebraicClosure.isAlgebraic ℚ) <;> rfl
instance iC : IsAlgClosure ℚ Om := ⟨inferInstance, inferInstance⟩

noncomputable def sg (a : ZMod 2) : Om := if a = 0 then 1 else -1

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  have h : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp [sg, h, h10]

lemma sg_zero : sg 0 = 1 := by simp [sg]
lemma sg_one : sg 1 = -1 := by simp [sg]

lemma sg_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) : sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sg]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sg_add, ih]

lemma exists_sg {a b : Om} (h : a ^ 2 = b ^ 2) : ∃ e : ZMod 2, a = sg e * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact ⟨0, by rw [h, sg_zero, one_mul]⟩
  · exact ⟨1, by rw [h, sg_one, neg_one_mul]⟩

lemma alg_sg {R : Type} [CommSemiring R] [Algebra R Om] (y : Om ≃ₐ[R] Om) (e : ZMod 2) : y (sg e) = sg e := by
  unfold sg; split_ifs <;> simp

lemma signs (F : IntermediateField ℚ Om) {ι : Type} [Fintype ι] (r : ι → Om)
    (h2 : ∀ i, r i ^ 2 ∈ F) (h0 : ∀ i, r i ≠ 0)
    (hS : ∀ S : Finset ι, S.Nonempty → ∏ i ∈ S, r i ∉ F) (ε : ι → ZMod 2) :
    ∃ y : Om ≃ₐ[F] Om, ∀ i, y (r i) = sg (ε i) * r i := by
  classical
  let W : Submodule (ZMod 2) (ι → ZMod 2) :=
    { carrier := {w | ∃ y : Om ≃ₐ[F] Om, ∀ i, y (r i) = sg (w i) * r i}
      add_mem' := by
        rintro a b ⟨y, hy⟩ ⟨z, hz⟩
        refine ⟨y * z, fun i => ?_⟩
        rw [AlgEquiv.mul_apply, hz, map_mul, hy, alg_sg, Pi.add_apply, sg_add]; ring
      zero_mem' := ⟨1, fun i => by simp [sg]⟩
      smul_mem' := by
        rintro c w ⟨y, hy⟩
        rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
        · exact ⟨1, fun i => by simp [sg]⟩
        · exact ⟨y, fun i => by simpa using hy i⟩ }
  by_contra hcon
  have hlt : W < ⊤ := lt_top_iff_ne_top.2 fun h => hcon (by
    have : ε ∈ W := by rw [h]; trivial
    exact this)
  obtain ⟨f, hf0, hf⟩ := W.exists_le_ker_of_lt_top hlt
  let S : Finset ι := Finset.univ.filter fun i => f (Pi.single i 1) ≠ 0
  have hfw : ∀ w, f w = ∑ i ∈ S, w i := by
    intro w
    have e : w = ∑ i, w i • (Pi.single i (1 : ZMod 2) : ι → ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    by_cases h : f (Pi.single i 1) = 0
    · simp [h]
    · have h1 : f (Pi.single i 1) = 1 := by
        revert h; generalize f (Pi.single i 1) = c; revert c; decide
      simp [h1]
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hf0
    apply LinearMap.ext
    intro w
    rw [hfw, h]
    simp
  apply hS S hne
  have : ∏ i ∈ S, r i ∈ Set.range (algebraMap F Om) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro y
    have hw : ∀ i, ∃ e, y (r i) = sg e * r i := by
      intro i
      apply exists_sg
      rw [← map_pow]
      exact y.commutes ⟨_, h2 i⟩
    choose w hw using hw
    have hwW : w ∈ W := ⟨y, hw⟩
    have h3 : f w = 0 := hf hwW
    rw [map_prod, Finset.prod_congr rfl (fun i _ => hw i), Finset.prod_mul_distrib, ← sg_sum, ← hfw, h3,
      sg_zero, one_mul]
  obtain ⟨c, hc⟩ := this
  rw [← hc]; exact c.2

abbrev GQ : Type := Om ≃ₐ[ℚ] Om

lemma pow_fix {G : Type} [Group G] [MulAction G Om] (x : G) (a : Om) (n : ℕ) (h : x ^ n • a = a) (m : ℕ) :
    x ^ (n * m) • a = a := by
  rw [pow_mul]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_smul, h, ih]

lemma nrm (F : IntermediateField ℚ Om) [h : Normal ℚ F] : @Normal ℚ F _ _ (IntermediateField.algebra' F) := h
lemma nrm' (F : IntermediateField ℚ Om) [h : @Normal ℚ F _ _ (IntermediateField.algebra' F)] : Normal ℚ F := h

lemma mem_of_normal (F : IntermediateField ℚ Om) [Normal ℚ F] (x : GQ) {a : Om} (h : a ∈ F) : x a ∈ F := by
  haveI := nrm F
  have := AlgEquiv.restrictNormalHom_apply F x ⟨a, h⟩
  rw [← show _ = x a from this]
  exact Subtype.property _

lemma pow_agree (F : IntermediateField ℚ Om) [Normal ℚ F] (x y : GQ) (h : ∀ a ∈ F, x a = y a) (n : ℕ) :
    ∀ a ∈ F, (x ^ n) a = (y ^ n) a := by
  haveI := nrm F
  induction n with
  | zero => simp
  | succ n ih =>
    intro a ha
    rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h a ha]
    exact ih _ (mem_of_normal F y ha)

lemma step (F : IntermediateField ℚ Om) [FiniteDimensional ℚ F] [Normal ℚ F] (x : GQ)
    (hx : ∃ k, ∀ a ∈ F, (x ^ 2 ^ k) a = a) (b : Om) :
    ∃ F' : IntermediateField ℚ Om, FiniteDimensional ℚ F' ∧ Normal ℚ F' ∧ F ≤ F' ∧ b ∈ F' ∧
      ∃ x' : GQ, (∀ a ∈ F, x' a = x a) ∧ (∃ k, ∀ a ∈ F', (x' ^ 2 ^ k) a = a) ∧
        (∀ s : GQ, (∀ a ∈ F', s (x' a) = x' (s a)) → ∃ n : ℕ, ∀ a ∈ F, s a = (x' ^ n) a) ∧
        (∀ j, (∀ a ∈ F', (x' ^ 2 ^ j) a = a) → ∃ j' < j, ∀ a ∈ F, (x' ^ 2 ^ j') a = a) := by
  classical
  haveI : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  haveI : IsGalois ℚ F := ⟨⟩
  haveI := nrm F
  obtain ⟨α, hα⟩ := exAlpha F
  let G := F ≃ₐ[ℚ] F
  let xF : G := AlgEquiv.restrictNormalHom F x
  have hres : ∀ (s : GQ) (a : F), ((AlgEquiv.restrictNormalHom F s a : F) : Om) = s a := fun s a =>
    AlgEquiv.restrictNormalHom_apply F s a
  -- orders
  obtain ⟨k0, hk0⟩ := hx
  have hxk0 : xF ^ 2 ^ k0 = 1 := by
    rw [← map_pow]
    ext a
    rw [hres]; exact hk0 a a.2
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hxk0)
  -- roots
  have hr : ∀ h : G, ∃ r : Om, r ^ 2 = ((h α : F) : Om) := fun h => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose r hr using hr
  have hr0 : ∀ h, r h ≠ 0 := by
    intro h h0
    have := hr h
    rw [h0] at this
    apply hα {h} (Finset.singleton_nonempty h)
    have h1 : h α = 0 := by
      apply Subtype.val_injective
      rw [← this]; simp
    rw [Finset.prod_singleton, h1]
    exact ⟨0, by simp⟩
  have hsr : ∀ (s : GQ) (h : G), ∃ e, s (r h) = sg e * r (AlgEquiv.restrictNormalHom F s * h) := by
    intro s h
    apply exists_sg
    rw [← map_pow, hr, hr, AlgEquiv.mul_apply, hres]
  choose δ hδ using hsr x
  let c : G → ZMod 2 := fun h => if h = 1 then 1 else 0
  obtain ⟨y, hy⟩ := signs F r (fun i => by rw [hr]; exact Subtype.property _) hr0
    (fun S hS hmem => hα S hS ⟨⟨_, hmem⟩, by
      apply Subtype.val_injective
      rw [← sq]
      change (_ : Om) = (∏ i ∈ S, r i) ^ 2
      rw [← Finset.prod_pow]
      simp only [hr]
      push_cast
      rfl⟩) (fun h => δ h + c h)
  let x1 : GQ := x * (y.restrictScalars ℚ)
  have hx1F : ∀ a ∈ F, x1 a = x a := by
    intro a ha
    change x (y a) = x a
    congr 1
    exact y.commutes ⟨a, ha⟩
  have hx1r : ∀ h, x1 (r h) = sg (c h) * r (xF * h) := by
    intro h
    change x (y (r h)) = _
    rw [hy, map_mul, alg_sg, hδ, ← mul_assoc, ← sg_add]
    congr 2
    have : δ h + δ h = 0 := CharTwo.add_self_eq_zero _
    rw [add_right_comm, this, zero_add]
  -- general power formula
  have hpow : ∀ z : GQ, (∀ h, z (r h) = sg (c h) * r (xF * h)) → ∀ (n : ℕ) h,
      (z ^ n) (r h) = sg (∑ i ∈ Finset.range n, c (xF ^ i * h)) * r (xF ^ n * h) := by
    intro z hz n
    induction n with
    | zero => intro h; simp [sg_zero]
    | succ n ih =>
      intro h
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, alg_sg, hz, Finset.sum_range_succ, sg_add, pow_succ' xF,
        mul_assoc xF, mul_assoc]
  let M := 2 ^ k
  have hM : xF ^ M = 1 := by simp only [M]; rw [← hk]; exact pow_orderOf_eq_one xF
  have hMr : ∀ z : GQ, (∀ h, z (r h) = sg (c h) * r (xF * h)) → ∀ h, 
      (z ^ M) (r h) = sg (∑ i ∈ Finset.range M, c (xF ^ i * h)) * r h := by
    intro z hz h
    rw [hpow z hz, hM, one_mul]
  have hM1 : ∀ z : GQ, (∀ h, z (r h) = sg (c h) * r (xF * h)) → (z ^ M) (r 1) = - r 1 := by
    intro z hz
    rw [hMr z hz, Finset.sum_eq_single 0]
    · simp [c, sg_one]
    · intro i hi hi0
      have : xF ^ i ≠ 1 := pow_ne_one_of_lt_orderOf hi0 (by rw [hk]; exact Finset.mem_range.1 hi)
      simp [c, this]
    · intro h; exact absurd (Finset.mem_range.2 (by positivity)) h
  have hMF : ∀ z : GQ, (∀ a ∈ F, z a = x a) → ∀ a ∈ F, (z ^ M) a = a := by
    intro z hz a ha
    rw [pow_agree F z x hz M a ha]
    have := hres (x ^ M) ⟨a, ha⟩
    rw [map_pow] at this
    rw [← this]
    change ((xF ^ M) ⟨a, ha⟩ : Om) = a
    rw [hM]; rfl
  -- big field
  let T : Set Om := Set.range r ∪ {b}
  haveI : Finite T := (Set.toFinite T)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ T) :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral a
  let E : IntermediateField ℚ Om := F ⊔ IntermediateField.adjoin ℚ T
  let F' : IntermediateField ℚ Om := IntermediateField.normalClosure ℚ E Om
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  haveI hfd : FiniteDimensional ℚ F' := normalClosure.is_finiteDimensional ℚ E Om
  haveI hnm0 := normalClosure.normal ℚ E Om
  haveI hnm : Normal ℚ F' := nrm' F'
  have hEF : E ≤ F' := E.le_normalClosure
  have hFF : F ≤ F' := le_sup_left.trans hEF
  have hTF : T ⊆ F' := fun a ha => hEF ((le_sup_right : IntermediateField.adjoin ℚ T ≤ E) (IntermediateField.subset_adjoin ℚ T ha))
  have hrF : ∀ h, r h ∈ F' := fun h => hTF (Or.inl ⟨h, rfl⟩)
  -- make it a 2-element
  let p : F' ≃ₐ[ℚ] F' := AlgEquiv.restrictNormalHom F' x1
  haveI : Finite (F' ≃ₐ[ℚ] F') := inferInstance
  obtain ⟨e, o, ho, heo⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos p).ne'
  obtain ⟨m, hm1, hm0⟩ := Nat.chineseRemainder (n := 2 ^ (k + 1)) (m := o)
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 ho)) 1 0
  let x2 : GQ := x1 ^ m
  have hm1le : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm1
      have : (2 ^ (k+1)) ∣ 1 := (Nat.modEq_zero_iff_dvd.1 hm1.symm)
      have h2 : 2 ∣ 1 := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans this
      omega
    · exact h
  obtain ⟨t, ht⟩ : 2 ^ (k + 1) ∣ m - 1 := (Nat.modEq_iff_dvd' hm1le).1 hm1.symm
  have hmt : m = 2 ^ (k + 1) * t + 1 := by omega
  have hper : ∀ a, (x1 ^ 2 ^ (k + 1)) a = a → x2 a = x1 a → True := fun _ _ _ => trivial
  have hx2 : ∀ a, (x1 ^ 2 ^ (k + 1)) a = a → x2 a = x1 a := by
    intro a ha
    change (x1 ^ m) a = x1 a
    rw [hmt, pow_succ', AlgEquiv.mul_apply]
    congr 1
    exact pow_fix x1 a _ ha t
  have hk1 : ∀ z : GQ, z ^ 2 ^ (k + 1) = z ^ M * z ^ M := by
    intro z; rw [← pow_add]; congr 1; simp only [M]; ring
  have hx2F : ∀ a ∈ F, x2 a = x a := by
    intro a ha
    rw [hx2, hx1F a ha]
    rw [hk1, AlgEquiv.mul_apply, hMF x1 hx1F a ha, hMF x1 hx1F a ha]
  have hx2r : ∀ h, x2 (r h) = sg (c h) * r (xF * h) := by
    intro h
    rw [hx2, hx1r]
    rw [hk1, AlgEquiv.mul_apply, hMr x1 hx1r, map_mul, alg_sg, hMr x1 hx1r, ← mul_assoc, ← sg_add,
      CharTwo.add_self_eq_zero, sg_zero, one_mul]
  have hx2F' : ∀ a ∈ F', (x2 ^ 2 ^ e) a = a := by
    intro a ha
    have h1 : p ^ (m * 2 ^ e) = 1 := by
      obtain ⟨q, hq⟩ := Nat.modEq_zero_iff_dvd.1 hm0
      rw [← orderOf_dvd_iff_pow_eq_one, heo, hq]
      exact ⟨q, by ring⟩
    have h2 := AlgEquiv.restrictNormalHom_apply F' (x1 ^ (m * 2 ^ e)) ⟨a, ha⟩
    rw [map_pow] at h2
    change (x1 ^ m) ^ 2 ^ e • a = a
    rw [← pow_mul]
    refine h2.symm.trans ?_
    change ((p ^ (m * 2 ^ e)) ⟨a, ha⟩ : Om) = a
    rw [h1]; rfl
  refine ⟨F', hfd, hnm, hFF, hTF (Or.inr rfl), x2, hx2F, ⟨e, hx2F'⟩, ?_, ?_⟩
  · intro s hs
    have hsn : ∀ n : ℕ, ∀ a ∈ F', s ((x2 ^ n) a) = (x2 ^ n) (s a) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro a ha
        rw [pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih _ (mem_of_normal F' x2 ha), hs a ha]
    obtain ⟨d, hd⟩ := hsr s 1
    rw [mul_one] at hd
    let sF : G := AlgEquiv.restrictNormalHom F s
    have h1 := hsn M (r 1) (hrF 1)
    rw [hM1 x2 hx2r, map_neg, hd, map_mul, alg_sg, hMr x2 hx2r] at h1
    have hsum : ∑ i ∈ Finset.range M, c (xF ^ i * sF) ≠ 0 := by
      intro h0
      change -(sg d * r sF) = sg d * (sg (∑ i ∈ Finset.range M, c (xF ^ i * sF)) * r sF) at h1
      rw [h0, sg_zero, one_mul, neg_eq_iff_add_eq_zero, ← two_mul] at h1
      have hsd : sg d ≠ 0 := by unfold sg; split_ifs <;> simp
      exact (mul_ne_zero two_ne_zero (mul_ne_zero hsd (hr0 sF))) h1
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hi1 : xF ^ i * sF = 1 := by
      by_contra h; simp [c, h] at hi
    have hsF : sF = xF ^ (i * (M - 1)) := by
      have : xF ^ i * xF ^ (i * (M - 1)) = 1 := by
        rw [← pow_add]
        have hMp : 1 ≤ M := Nat.one_le_two_pow
        have e : i + i * (M - 1) = M * i := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hMp
          rw [hq, Nat.add_sub_cancel_left]; ring
        rw [e, pow_mul, hM, one_pow]
      exact mul_left_cancel (hi1.trans this.symm)
    refine ⟨i * (M - 1), fun a ha => ?_⟩
    rw [pow_agree F x2 x hx2F _ a ha]
    have h3 := hres s ⟨a, ha⟩
    have h4 := hres (x ^ (i * (M - 1))) ⟨a, ha⟩
    rw [map_pow] at h4
    refine h3.symm.trans (Eq.trans ?_ h4)
    exact congrArg (fun g : G => ((g ⟨a, ha⟩ : F) : Om)) hsF
  · intro j hj
    have h1 : xF ^ 2 ^ j = 1 := by
      rw [← map_pow]
      ext a
      rw [hres, ← pow_agree F x2 x hx2F _ a a.2]
      exact hj a (hFF a.2)
    have h2 : k ≤ j := by
      have := orderOf_dvd_of_pow_eq_one h1
      rw [hk] at this
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
    refine ⟨k, lt_of_le_of_ne h2 ?_, hMF x2 hx2F⟩
    rintro rfl
    have h3 := hj (r 1) (hrF 1)
    have h4 : (x2 ^ 2 ^ k) (r 1) = - r 1 := hM1 x2 hx2r
    rw [h3] at h4
    exact hr0 1 (self_eq_neg.1 h4)
structure St where
  F : IntermediateField ℚ Om
  fd : FiniteDimensional ℚ F
  nm : Normal ℚ F
  x : GQ
  hx : ∃ k, ∀ a ∈ F, (x ^ 2 ^ k) a = a

lemma step' (S : St) (b : Om) : ∃ T : St, S.F ≤ T.F ∧ b ∈ T.F ∧ (∀ a ∈ S.F, T.x a = S.x a) ∧
    (∀ s : GQ, (∀ a ∈ T.F, s (T.x a) = T.x (s a)) → ∃ n : ℕ, ∀ a ∈ S.F, s a = (T.x ^ n) a) ∧
    (∀ j, (∀ a ∈ T.F, (T.x ^ 2 ^ j) a = a) → ∃ j' < j, ∀ a ∈ S.F, (T.x ^ 2 ^ j') a = a) := by
  haveI := S.fd; haveI := S.nm
  obtain ⟨F', h1, h2, h3, h4, x', h5, h6, h7, h8⟩ := step S.F S.x S.hx b
  exact ⟨⟨F', h1, h2, x', h6⟩, h3, h4, h5, h7, h8⟩

noncomputable def nxt (S : St) (b : Om) : St := Classical.choose (step' S b)
lemma nxt_spec (S : St) (b : Om) : S.F ≤ (nxt S b).F ∧ b ∈ (nxt S b).F ∧ (∀ a ∈ S.F, (nxt S b).x a = S.x a) ∧
    (∀ s : GQ, (∀ a ∈ (nxt S b).F, s ((nxt S b).x a) = (nxt S b).x (s a)) →
      ∃ n : ℕ, ∀ a ∈ S.F, s a = ((nxt S b).x ^ n) a) ∧
    (∀ j, (∀ a ∈ (nxt S b).F, ((nxt S b).x ^ 2 ^ j) a = a) →
      ∃ j' < j, ∀ a ∈ S.F, ((nxt S b).x ^ 2 ^ j') a = a) := Classical.choose_spec (step' S b)

noncomputable def st0 : St :=
  ⟨⊥, inferInstance, @nrm' ⊥ inferInstance, 1, ⟨0, fun a _ => by simp⟩⟩

instance : Countable Om := by
  have := Algebraic.countable ℚ Om
  have h : {x : Om | IsAlgebraic ℚ x} = Set.univ := Set.eq_univ_of_forall fun x => Algebra.IsAlgebraic.isAlgebraic x
  rw [h] at this
  exact Set.countable_univ_iff.1 this

lemma alg_pow_fix (y : GQ) (a : Om) (h : y a = a) (n : ℕ) : (y ^ n) a = a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

lemma limit : ∃ X : GQ, (∀ a, ∃ k, ∀ t : GQ, (∀ b, t (X b) = X (t b)) → (t ^ 2 ^ k) a = a) ∧
    (∀ j, X ^ 2 ^ j ≠ 1) := by
  classical
  obtain ⟨en, hen⟩ := exists_surjective_nat Om
  let seq : ℕ → St := fun n => Nat.rec st0 (fun i S => nxt S (en i)) n
  have hs : ∀ i, seq (i + 1) = nxt (seq i) (en i) := fun i => rfl
  have hsp := fun i => nxt_spec (seq i) (en i)
  have hmono : ∀ i j, i ≤ j → (seq i).F ≤ (seq j).F ∧ ∀ a ∈ (seq i).F, (seq j).x a = (seq i).x a := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨le_rfl, fun _ _ => rfl⟩
    | succ j hij ih =>
      obtain ⟨h1, -, h3, -⟩ := hsp j
      rw [hs]
      exact ⟨ih.1.trans h1, fun a ha => (h3 a (ih.1 ha)).trans (ih.2 a ha)⟩
  have hen' : ∀ a, a ∈ (seq (Function.surjInv hen a + 1)).F := by
    intro a
    obtain ⟨-, h2, -⟩ := hsp (Function.surjInv hen a)
    rw [hs, ← Function.surjInv_eq hen a] at *
    rw [Function.surjInv_eq hen a] at h2 ⊢
    simpa [Function.surjInv_eq hen a] using h2
  let N : Om → ℕ := fun a => Function.surjInv hen a + 1
  let Xf : Om → Om := fun a => (seq (N a)).x a
  have hX : ∀ i a, a ∈ (seq i).F → Xf a = (seq i).x a := by
    intro i a ha
    have h1 := (hmono (N a) (max i (N a)) (le_max_right _ _)).2 a (hen' a)
    have h2 := (hmono i (max i (N a)) (le_max_left _ _)).2 a ha
    exact h1.symm.trans h2
  have hbig : ∀ a b : Om, ∃ i, a ∈ (seq i).F ∧ b ∈ (seq i).F := by
    intro a b
    refine ⟨max (N a) (N b), (hmono _ _ (le_max_left _ _)).1 (hen' a), (hmono _ _ (le_max_right _ _)).1 (hen' b)⟩
  let Xh : Om →ₐ[ℚ] Om :=
    { toFun := Xf
      map_one' := by rw [hX 0 1 (one_mem _), map_one]
      map_mul' := by
        intro a b
        obtain ⟨i, ha, hb⟩ := hbig a b
        rw [hX i _ (mul_mem ha hb), hX i a ha, hX i b hb, map_mul]
      map_zero' := by rw [hX 0 0 (zero_mem _), map_zero]
      map_add' := by
        intro a b
        obtain ⟨i, ha, hb⟩ := hbig a b
        rw [hX i _ (add_mem ha hb), hX i a ha, hX i b hb, map_add]
      commutes' := by
        intro r
        rw [hX 0 _ (IntermediateField.algebraMap_mem _ r), AlgEquiv.commutes] }
  let X : GQ := AlgEquiv.ofBijective Xh (Algebra.IsAlgebraic.algHom_bijective Xh)
  have hXi : ∀ i, ∀ a ∈ (seq i).F, X a = (seq i).x a := fun i a ha => hX i a ha
  have hXp : ∀ i n, ∀ a ∈ (seq i).F, (X ^ n) a = ((seq i).x ^ n) a := by
    intro i n
    haveI := (seq i).nm
    exact pow_agree (seq i).F X (seq i).x (hXi i) n
  refine ⟨X, fun a => ?_, ?_⟩
  · let i := N a
    obtain ⟨k, hk⟩ := (seq i).hx
    refine ⟨k, fun t ht => ?_⟩
    obtain ⟨-, -, -, h4, -⟩ := hsp i
    rw [show nxt (seq i) (en i) = seq (i+1) from rfl] at h4
    haveI := (seq (i + 1)).nm
    obtain ⟨n, hn⟩ := h4 t (fun b hb => by
      rw [← hXi (i + 1) b hb, ht, hXi (i + 1) _ (mem_of_normal _ t hb)])
    have hn' : ∀ b ∈ (seq i).F, t b = (X ^ n) b := by
      intro b hb
      rw [hn b hb, hXp (i + 1) n b ((hmono i (i + 1) (Nat.le_succ i)).1 hb)]
    haveI := (seq i).nm
    rw [pow_agree (seq i).F t (X ^ n) hn' _ a (hen' a), ← pow_mul, mul_comm, pow_mul]
    apply alg_pow_fix
    rw [hXp i _ a (hen' a)]
    exact hk a (hen' a)
  · have key : ∀ i j, (∀ a ∈ (seq i).F, (X ^ 2 ^ j) a = a) → i ≤ j := by
      intro i
      induction i with
      | zero => intro j _; exact Nat.zero_le j
      | succ i ih =>
        intro j hj
        obtain ⟨-, -, -, -, h5⟩ := hsp i
        rw [show nxt (seq i) (en i) = seq (i+1) from rfl] at h5
        obtain ⟨j', hj', h6⟩ := h5 j (fun a ha => by rw [← hXp (i + 1) _ a ha]; exact hj a ha)
        have := ih j' (fun a ha => by
          rw [hXp (i + 1) _ a ((hmono i (i+1) (Nat.le_succ i)).1 ha)]
          exact h6 a ha)
        omega
    intro j hj
    have := key (j + 1) j (fun a _ => by rw [hj]; rfl)
    omega
lemma red (X : GQ) (a : Om) (k : ℕ) (h : (X ^ 2 ^ k) a = a) (n : ℕ) :
    (X ^ n) a = (X ^ (n % 2 ^ k)) a := by
  conv_lhs => rw [← Nat.mod_add_div n (2 ^ k), pow_add, AlgEquiv.mul_apply, pow_mul, alg_pow_fix _ a h]

lemma E1 (X : GQ) (a : Om) (k : ℕ) (h : (X ^ 2 ^ k) a = a) (n m : ℕ) (hnm : (n : ZMod (2 ^ k)) = m) :
    (X ^ n) a = (X ^ m) a := by
  rw [red X a k h n, red X a k h m, (ZMod.natCast_eq_natCast_iff' n m (2 ^ k)).1 hnm]

lemma E3 (z : ℤ_[2]) (k m : ℕ) (h : k ≤ m) :
    ((z.appr m : ℕ) : ZMod (2 ^ k)) = PadicInt.toZModPow k z := by
  rw [← PadicInt.cast_toZModPow k m h z]
  change _ = ZMod.cast ((z.appr m : ℕ) : ZMod (2 ^ m))
  rw [ZMod.cast_natCast (pow_dvd_pow 2 h)]

lemma hper (X : GQ) (a : Om) (k m : ℕ) (h : k ≤ m) (hk : (X ^ 2 ^ k) a = a) : (X ^ 2 ^ m) a = a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul]
  exact alg_pow_fix _ a hk _

lemma comm_pow (X : GQ) (n m : ℕ) (a : Om) : (X ^ n) ((X ^ m) a) = (X ^ m) ((X ^ n) a) := by
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_add, ← pow_add, add_comm]

lemma phiex (X : GQ) (hX : ∀ a, ∃ k, (X ^ 2 ^ k) a = a) :
    ∃ φ : Multiplicative ℤ_[2] →* GQ, ∀ (z : ℤ_[2]) a k (n : ℕ), (X ^ 2 ^ k) a = a →
      (n : ZMod (2 ^ k)) = PadicInt.toZModPow k z → φ (Multiplicative.ofAdd z) a = (X ^ n) a := by
  choose K hK using hX
  let f : ℤ_[2] → Om → Om := fun z a => (X ^ (z.appr (K a))) a
  have spec : ∀ z a k (n : ℕ), (X ^ 2 ^ k) a = a → (n : ZMod (2 ^ k)) = PadicInt.toZModPow k z →
      f z a = (X ^ n) a := by
    intro z a k n hk hn
    let m := max k (K a)
    change (X ^ (z.appr (K a))) a = _
    rw [E1 X a (K a) (hK a) (z.appr (K a)) (z.appr m)
      (by rw [E3 z _ _ le_rfl, E3 z _ _ (le_max_right _ _)]),
      E1 X a k hk n (z.appr m) (by rw [hn, E3 z _ _ (le_max_left _ _)])]
  have hprod : ∀ a b, ∃ k, (X ^ 2 ^ k) a = a ∧ (X ^ 2 ^ k) b = b := fun a b =>
    ⟨max (K a) (K b), hper X a _ _ (le_max_left _ _) (hK a), hper X b _ _ (le_max_right _ _) (hK b)⟩
  have happr : ∀ z k, ((z.appr k : ℕ) : ZMod (2 ^ k)) = PadicInt.toZModPow k z := fun z k => E3 z k k le_rfl
  have hsub : ∀ z : ZMod (2 ^ 0), ∀ w : ZMod (2 ^ 0), z = w := fun z w => by
    have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  let g : ℤ_[2] → (Om →ₐ[ℚ] Om) := fun z =>
    { toFun := f z
      map_one' := by rw [spec z 1 0 0 (by simp) (hsub _ _), map_one]
      map_mul' := by
        intro a b
        obtain ⟨k, ha, hb⟩ := hprod a b
        have hab : (X ^ 2 ^ k) (a * b) = a * b := by rw [map_mul, ha, hb]
        rw [spec z _ k _ hab (happr z k), spec z a k _ ha (happr z k), spec z b k _ hb (happr z k), map_mul]
      map_zero' := by rw [spec z 0 0 0 (by simp) (hsub _ _), map_zero]
      map_add' := by
        intro a b
        obtain ⟨k, ha, hb⟩ := hprod a b
        have hab : (X ^ 2 ^ k) (a + b) = a + b := by rw [map_add, ha, hb]
        rw [spec z _ k _ hab (happr z k), spec z a k _ ha (happr z k), spec z b k _ hb (happr z k), map_add]
      commutes' := by
        intro r
        rw [spec z _ 0 0 (by simp only [AlgEquiv.commutes]) (hsub _ _), AlgEquiv.commutes] }
  let G : ℤ_[2] → GQ := fun z => AlgEquiv.ofBijective (g z) (Algebra.IsAlgebraic.algHom_bijective _)
  have hG : ∀ z a, G z a = f z a := fun _ _ => rfl
  refine ⟨{ toFun := fun m => G (Multiplicative.toAdd m), map_one' := ?_, map_mul' := ?_ },
    fun z a k n hk hn => spec z a k n hk hn⟩
  · ext a
    change f 0 a = a
    rw [spec 0 a (K a) 0 (hK a) (by simp)]
    simp
  · intro z w
    ext a
    change f (Multiplicative.toAdd z + Multiplicative.toAdd w) a = f (Multiplicative.toAdd z) (f (Multiplicative.toAdd w) a)
    let k := K a
    have hw := spec (Multiplicative.toAdd w) a k _ (hK a) (happr _ k)
    have hp : (X ^ 2 ^ k) ((X ^ ((Multiplicative.toAdd w).appr k)) a) = (X ^ ((Multiplicative.toAdd w).appr k)) a := by
      rw [comm_pow, hK a]
    rw [hw, spec (Multiplicative.toAdd z) _ k _ hp (happr _ k), ← AlgEquiv.mul_apply, ← pow_add]
    refine spec (Multiplicative.toAdd z + Multiplicative.toAdd w) a k _ (hK a) ?_
    push_cast
    rw [happr, happr, map_add]

lemma cont_hom {K E : Type} [Field K] [Field E] [Algebra K E] (ψ : Multiplicative ℤ_[2] →* (E ≃ₐ[K] E))
    (h : ∀ a, ∃ k, ∀ z, PadicInt.toZModPow k z = 0 → ψ (Multiplicative.ofAdd z) a = a) : Continuous ψ := by
  classical
  refine continuous_of_continuousAt_one ψ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E0, hfin, hsub⟩ := (krullTopology_mem_nhds_one_iff K E s).1 hs
  have hfg : E0.FG := E0.fg_of_fg_toSubalgebra
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 hfin))
  obtain ⟨t, ht⟩ := hfg
  choose k hk using h
  let k0 := t.sup k
  have hU : {z : ℤ_[2] | PadicInt.toZModPow k0 z = 0} ∈ nhds (0 : ℤ_[2]) := by
    have : Metric.closedBall (0 : ℤ_[2]) ((2 : ℝ) ^ (-(k0 : ℤ))) ∈ nhds (0 : ℤ_[2]) :=
      Metric.closedBall_mem_nhds _ (by positivity)
    refine Filter.mem_of_superset this fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [← h2, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow] at hz
    exact hz
  have hU' : {m : Multiplicative ℤ_[2] | PadicInt.toZModPow k0 (Multiplicative.toAdd m) = 0} ∈
      nhds (1 : Multiplicative ℤ_[2]) := hU
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hU' fun m hm => hsub ?_
  change ψ m ∈ E0.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff, ← ht]
  intro x hx
  have := (IntermediateField.forall_mem_adjoin_smul_eq_self_iff (F := K) (S := (t : Set E)) (ψ m)).2
    (fun y hy => by
      change ψ (Multiplicative.ofAdd (Multiplicative.toAdd m)) y = y
      apply hk y
      have hle : k y ≤ k0 := Finset.le_sup hy
      rw [← PadicInt.cast_toZModPow _ _ hle]
      change ZMod.cast (PadicInt.toZModPow k0 (Multiplicative.toAdd m)) = _
      have hm' : PadicInt.toZModPow k0 (Multiplicative.toAdd m) = 0 := hm
      rw [hm']; simp)
  exact this x hx
lemma ratify_pow {K : Type} [Field K] [Algebra K Om] (T : Om ≃ₐ[K] Om) (n : ℕ) (b : Om) :
    (T.toRingEquiv.toRatAlgEquiv ^ n) b = (T ^ n) b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl

end OMA.Aux388593

open OMA.Aux388593 in
set_option synthInstance.maxHeartbeats 200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388593.main) := by
  intro hmain
  obtain ⟨X, hX1, hX2⟩ := limit
  have hXp : ∀ a, ∃ k, (X ^ 2 ^ k) a = a := fun a => by
    obtain ⟨k, hk⟩ := hX1 a
    exact ⟨k, hk X (fun b => rfl)⟩
  choose KK hKK using hXp
  obtain ⟨φ, hφ⟩ := phiex X (fun a => ⟨KK a, hKK a⟩)
  have happr : ∀ z k, ((z.appr k : ℕ) : ZMod (2 ^ k)) = PadicInt.toZModPow k z := fun z k => E3 z k k le_rfl
  have hφ1 : φ (Multiplicative.ofAdd 1) = X := by
    ext a
    rw [hφ 1 a (KK a) 1 (hKK a) (by simp), pow_one]
  have hφ0 : ∀ z a, PadicInt.toZModPow (KK a) z = 0 → φ (Multiplicative.ofAdd z) a = a := by
    intro z a hz
    rw [hφ z a (KK a) 0 (hKK a) (by rw [hz]; simp), pow_zero]; rfl
  have hcont : Continuous φ := cont_hom φ (fun a => ⟨KK a, fun z hz => hφ0 z a hz⟩)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro m hm
    by_contra hne
    let z := Multiplicative.toAdd m
    have hz : z ≠ 0 := hne
    have hmul : ∀ c : ℤ_[2], φ (Multiplicative.ofAdd (c * z)) = 1 := by
      intro c
      ext a
      let k := KK a
      rw [hφ (c * z) a k (c.appr k * z.appr k) (hKK a) (by push_cast; rw [happr, happr, map_mul]),
        mul_comm, pow_mul]
      have h1 : (X ^ z.appr k) a = a := by
        rw [← hφ z a k _ (hKK a) (happr z k)]
        change φ m a = a
        rw [hm]; rfl
      exact alg_pow_fix _ a h1 _
    have hu := PadicInt.unitCoeff_spec hz
    have h2 := hmul ((PadicInt.unitCoeff hz)⁻¹ : (ℤ_[2])ˣ)
    have e : ((PadicInt.unitCoeff hz)⁻¹ : (ℤ_[2])ˣ) * z = (2 : ℤ_[2]) ^ z.valuation := by
      have := congrArg (fun t => (((PadicInt.unitCoeff hz)⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * t) hu
      rw [this, ← mul_assoc, Units.inv_mul, one_mul]; norm_num
    rw [e] at h2
    apply hX2 z.valuation
    ext a
    rw [← hφ (2 ^ z.valuation : ℤ_[2]) a (KK a) (2 ^ z.valuation) (hKK a)
      (by rw [map_pow, map_ofNat]; push_cast; rfl), h2]
  let H : ClosedSubgroup GQ := ⟨φ.range, by
    have := (isCompact_range hcont).isClosed
    rwa [← MonoidHom.coe_range] at this⟩
  let L : IntermediateField ℚ Om := IntermediateField.fixedField H.toSubgroup
  have hfix : L.fixingSubgroup = φ.range := InfiniteGalois.fixingSubgroup_fixedField H
  have hmemL : ∀ z, φ z ∈ L.fixingSubgroup := fun z => by rw [hfix]; exact ⟨z, rfl⟩
  let ψ0 : Multiplicative ℤ_[2] →* (Om ≃ₐ[L] Om) :=
    (IntermediateField.fixingSubgroupEquiv L).toMonoidHom.comp (φ.codRestrict L.fixingSubgroup hmemL)
  haveI : Algebra.IsAlgebraic L Om := Algebra.IsAlgebraic.tower_top (K := ℚ) L
  haveI : IsAlgClosure L Om := ⟨inferInstance, inferInstance⟩
  let e : Om ≃ₐ[L] AlgebraicClosure L := IsAlgClosure.equiv L Om (AlgebraicClosure L)
  let ψ : Multiplicative ℤ_[2] →* (AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) := (AlgEquiv.autCongr e).toMonoidHom.comp ψ0
  have hψapp : ∀ z b, ψ z b = e (φ z (e.symm b)) := fun z b => rfl
  have hψc : Continuous ψ := by
    refine cont_hom (K := L) (E := AlgebraicClosure L) ψ (fun b => ⟨KK (e.symm b), fun z hz => ?_⟩)
    rw [hψapp, hφ0 z _ hz, AlgEquiv.apply_symm_apply]
  have hψb : Function.Bijective ψ := by
    constructor
    · intro z w hzw
      apply hinj
      have h1 : ψ0 z = ψ0 w := (AlgEquiv.autCongr e).injective hzw
      have h2 := (IntermediateField.fixingSubgroupEquiv L).injective h1
      exact congrArg Subtype.val h2
    · intro σ
      obtain ⟨τ, hτ⟩ := (AlgEquiv.autCongr e).surjective σ
      obtain ⟨ρ, hρ⟩ := (IntermediateField.fixingSubgroupEquiv L).surjective τ
      have hρ' : (ρ : GQ) ∈ φ.range := hfix ▸ ρ.2
      obtain ⟨z, hz⟩ := hρ'
      refine ⟨z, ?_⟩
      change AlgEquiv.autCongr e (IntermediateField.fixingSubgroupEquiv L ⟨φ z, hmemL z⟩) = σ
      have : (⟨φ z, hmemL z⟩ : L.fixingSubgroup) = ρ := Subtype.ext hz
      rw [this, hρ, hτ]
  haveI : T2Space (Field.absoluteGaloisGroup L) := krullTopology_t2 (K := L) (L := AlgebraicClosure L)
  let hom := hψc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψb)
  let Φ : Field.absoluteGaloisGroup L ≃ₜ* Multiplicative (PadicInt 2) :=
    ({ MulEquiv.ofBijective ψ hψb with
      continuous_toFun := hψc
      continuous_invFun := hom.continuous_invFun } : Multiplicative (PadicInt 2) ≃ₜ* _).symm
  obtain ⟨K, halg, ⟨Ψ0⟩⟩ := hmain L 2 ⟨Φ⟩
  letI : Algebra K Om := ((algebraMap L Om).comp (algebraMap K L)).toAlgebra
  haveI hT : @IsScalarTower K L Om Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsAlgebraic K Om := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := L) x).restrictScalars K⟩
  haveI : IsAlgClosure K Om := ⟨inferInstance, inferInstance⟩
  let e2 : AlgebraicClosure K ≃ₐ[K] Om := IsAlgClosure.equiv K _ _
  let Ψ : Multiplicative OMA.S_mo_388593.ZHat ≃* (Om ≃ₐ[K] Om) :=
    Ψ0.toMulEquiv.symm.trans (AlgEquiv.autCongr e2)
  have hXmem : X ∈ L.fixingSubgroup := hφ1 ▸ hmemL _
  let XK : Om ≃ₐ[K] Om := (IntermediateField.fixingSubgroupEquiv L ⟨X, hXmem⟩).restrictScalars K
  have hcomm : ∀ T : Om ≃ₐ[K] Om, ∀ c, T (X c) = X (T c) := by
    intro T c
    have h1 : T * XK = XK * T := by
      apply Ψ.symm.injective
      rw [map_mul, map_mul, mul_comm]
    exact congrArg (fun g : Om ≃ₐ[K] Om => g c) h1
  have h3 : IsUnit (2 : ℤ_[3]) := by
    rw [PadicInt.isUnit_iff]
    have := (PadicInt.norm_natCast_eq_one_iff (p := 3) (n := 2)).2 (by norm_num)
    exact_mod_cast this
  let q3 : {p : ℕ // Nat.Prime p} := ⟨3, Nat.prime_three⟩
  let w : OMA.S_mo_388593.ZHat := Pi.single q3 1
  let wk : ℕ → OMA.S_mo_388593.ZHat := fun k => Pi.single q3 ((h3.unit⁻¹ ^ k : (ℤ_[3])ˣ) : ℤ_[3])
  have hwk : ∀ k, (2 ^ k) • wk k = w := by
    intro k
    funext q
    by_cases hq : q = q3
    · subst hq
      simp only [wk, w, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul]
      push_cast
      rw [← mul_pow, IsUnit.mul_val_inv, one_pow]
    · simp [wk, w, Pi.single_eq_of_ne hq]
  have hS : Ψ (Multiplicative.ofAdd w) = 1 := by
    ext b
    obtain ⟨k, hk⟩ := hX1 b
    let T := Ψ (Multiplicative.ofAdd (wk k))
    have h4 := hk T.toRingEquiv.toRatAlgEquiv (fun c => hcomm T c)
    rw [ratify_pow] at h4
    rw [← hwk k, ofAdd_nsmul, map_pow]
    exact h4
  have hw0 : w = 0 := by
    have := Ψ.injective (hS.trans (map_one Ψ).symm)
    exact this
  have := congrFun hw0 q3
  simp [w] at this
