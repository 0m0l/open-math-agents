import OMAStatements.S_mo_78396

/-! Disproof. Counterexample idea (real places break the claim; cf. user19475,
https://mathoverflow.net/a/78577): K = ℚ, M = ZMod 2 (trivial action), i = 2,
c = χ ∪ χ with χ the character of ℚ(i). It is not a coboundary on ⟨complex conjugation⟩,
but at every odd prime it is a coboundary on the decomposition group, via an explicit
Z/4-lift built from a root of -1 + b·i where a² + b² + 1 ≡ 0 (mod p). -/

open NumberField Pointwise OMA.S_mo_78396

namespace OMA.Disproof

abbrev Ω := AlgebraicClosure ℚ
abbrev G := AbsGal ℚ

instance trivAct : DistribMulAction G (ZMod 2) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem smul_triv (σ : G) (m : ZMod 2) : σ • m = m := rfl

theorem locconst_eval (x : Ω) : IsLocallyConstant (fun σ : G => σ x) := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro σ0
  have : Algebra.IsIntegral ℚ Ω := Algebra.isAlgebraic_iff_isIntegral.1 (AlgebraicClosure.isAlgebraic ℚ)
  have hs := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Ω) x
  have : (fun σ : G => σ x) ⁻¹' {σ0 x} =
      (fun σ => σ0⁻¹ * σ) ⁻¹' (MulAction.stabilizer G x : Set G) := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, AlgEquiv.mul_apply]
    constructor
    · intro h; rw [h]; exact σ0.symm_apply_apply x
    · intro h
      have := congrArg σ0 h
      simpa using this
  rw [this]
  exact hs.preimage (continuous_const.mul continuous_id)

noncomputable def ii : Ω := Classical.choose (IsAlgClosed.exists_eq_mul_self (-1 : Ω))

theorem ii_sq : ii * ii = -1 := (Classical.choose_spec (IsAlgClosed.exists_eq_mul_self (-1 : Ω))).symm

theorem ii_ne_neg : ii ≠ -ii := by
  intro h
  have h2 : (2 : Ω) * ii = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact two_ne_zero h3
  · have := ii_sq; rw [h3] at this; simp at this

theorem sq_cases {x y : Ω} (h : x * x = y * y) : x = y ∨ x = -y := by
  have : (x - y) * (x + y) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

theorem ii_cases (σ : G) : σ ii = ii ∨ σ ii = -ii := by
  apply sq_cases
  rw [← map_mul, ii_sq, map_neg, map_one]

open Classical in
noncomputable def χ (σ : G) : ZMod 2 := if σ ii = ii then 0 else 1

theorem χ_mul (σ τ : G) : χ (σ * τ) = χ σ + χ τ := by
  have hn : ∀ ρ : G, ρ (-ii) = - ρ ii := fun ρ => map_neg ρ ii
  unfold χ
  rw [AlgEquiv.mul_apply]
  rcases ii_cases τ with h | h <;> rcases ii_cases σ with h' | h' <;>
    simp [h, h', hn, ii_ne_neg.symm] <;> decide

theorem χ_locconst : IsLocallyConstant χ := by
  classical
  have : χ = (fun y : Ω => if y = ii then (0 : ZMod 2) else 1) ∘ (fun σ : G => σ ii) := rfl
  rw [this]
  exact (locconst_eval ii).comp _

noncomputable def cc (x : Fin 2 → G) : ZMod 2 := χ (x 0) * χ (x 1)

theorem cc_cocycle : IsCocycle 2 cc := by
  refine ⟨?_, ?_⟩
  · have h0 : IsLocallyConstant (fun x : Fin 2 → G => χ (x 0)) :=
      χ_locconst.comp_continuous (by fun_prop)
    have h1 : IsLocallyConstant (fun x : Fin 2 → G => χ (x 1)) :=
      χ_locconst.comp_continuous (by fun_prop)
    exact h0.mul h1
  · funext g
    simp only [cochainD, cc, merge, Fin.sum_univ_two, smul_triv, Pi.zero_apply]
    simp [χ_mul]
    ring_nf
    simp [show (2:ZMod 2) = 0 from rfl]


theorem Ω_int (x : Ω) : IsIntegral ℚ x :=
  ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral

instance Ω_normal : Normal ℚ Ω := normal_iff.2 fun x => ⟨Ω_int x, IsAlgClosed.splits _⟩

theorem smul_triv_sub (H : Subgroup G) (a : H) (m : ZMod 2) : a • m = m := rfl

noncomputable def φ : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift

noncomputable def τ : G := by
  letI : Algebra Ω ℂ := φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ Ω ℂ := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  exact (Complex.conjAe.restrictScalars ℚ).restrictNormal Ω

theorem τ_spec (x : Ω) : φ (τ x) = starRingEnd ℂ (φ x) := by
  let _ : Algebra Ω ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower ℚ Ω ℂ := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  exact AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Ω x

theorem τ_sq : τ * τ = 1 := by
  ext x
  apply φ.toRingHom.injective
  change φ (τ (τ x)) = φ x
  rw [τ_spec, τ_spec]
  simp

theorem τ_ii : τ ii ≠ ii := by
  intro h
  have h1 : starRingEnd ℂ (φ ii) = φ ii := by rw [← τ_spec, h]
  rw [Complex.conj_eq_iff_re] at h1
  have h2 : φ ii * φ ii = -1 := by rw [← map_mul, ii_sq]; simp
  rw [← h1] at h2
  have h3 : (φ ii).re * (φ ii).re = -1 := by exact_mod_cast h2
  nlinarith [mul_self_nonneg (φ ii).re]

theorem χ_one : χ 1 = 0 := by simp [χ]

theorem χ_τ : χ τ = 1 := by simp [χ, τ_ii]

theorem lhs_fails : ¬ IsCoboundary (Γ := (Subgroup.zpowers τ).topologicalClosure) 2
    (fun x => cc (fun j => ((x j : (Subgroup.zpowers τ).topologicalClosure) : G))) := by
  rintro ⟨h, -, hh⟩
  have key : ∀ a : (Subgroup.zpowers τ).topologicalClosure,
      h (fun _ => a) + h (fun _ => a * a) + h (fun _ => a) = χ (a : G) * χ (a : G) := by
    intro a
    have := congrFun hh ![a, a]
    have e1 : (fun i : Fin 1 => ![a, a] i.succ) = fun _ => a := by
      funext i; fin_cases i; rfl
    have e2 : merge ![a, a] 0 = fun _ => a * a := by
      funext i; fin_cases i; simp [merge]
    have e3 : (fun i : Fin 1 => ![a, a] i.castSucc) = fun _ => a := by
      funext i; fin_cases i; rfl
    simp only [cochainD, cc, Fin.sum_univ_one, e1, e2, e3, smul_triv_sub] at this
    simpa using this
  have t_mem : τ ∈ (Subgroup.zpowers τ).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers τ)
  have k1 := key 1
  have kt := key ⟨τ, t_mem⟩
  have htt : (⟨τ, t_mem⟩ : (Subgroup.zpowers τ).topologicalClosure) * ⟨τ, t_mem⟩ = 1 :=
    Subtype.ext τ_sq
  rw [htt] at kt
  rw [mul_one] at k1
  simp only [OneMemClass.coe_one, χ_one, χ_τ] at k1 kt
  revert k1 kt
  generalize h (fun _ => 1) = u
  generalize h (fun _ => ⟨τ, t_mem⟩) = v
  revert u v
  decide

noncomputable abbrev O := integralClosure (𝓞 ℚ) Ω

noncomputable abbrev Dec (P : Ideal O) : Subgroup G :=
  MulAction.stabilizer G ((fun x : O => (x : Ω)) '' (P : Set O))

theorem coe_two : ((2 : O) : Ω) = 2 := by first | rfl | simp | norm_cast

theorem mem_D {P : Ideal O} {σ : G} (hσ : σ ∈ Dec P) (x : O) (hx : x ∈ P) :
    ∃ y ∈ P, (y : Ω) = σ x := by
  have h1 : σ • (x : Ω) ∈ σ • ((fun x : O => (x : Ω)) '' (P : Set O)) :=
    Set.smul_mem_smul_set ⟨x, hx, rfl⟩
  rw [MulAction.mem_stabilizer_iff.1 hσ] at h1
  obtain ⟨y, hy, hy'⟩ := h1
  exact ⟨y, hy, hy'⟩

theorem int_of_sq (x : Ω) (n : ℤ) (h : x * x = n) : IsIntegral (𝓞 ℚ) x := by
  have : IsIntegral ℤ x := IsIntegral.of_pow two_pos (by rw [sq, h]; exact isIntegral_intCast n)
  exact this.tower_top

theorem fix_of_sq (P : Ideal O) [P.IsPrime] (h2 : (2 : O) ∉ P) (x : O) (n a : ℤ)
    (hx : (x : Ω) * x = n) (hna : ((n - a * a : ℤ) : O) ∈ P) (hn : ((n : ℤ) : O) ∉ P)
    (σ : G) (hσ : σ ∈ Dec P) : σ x = x := by
  rcases sq_cases (x := σ x) (y := x) (by rw [← map_mul, hx, map_intCast]) with h | h
  · exact h
  exfalso
  have hfac : ((x - a) * (x + a) : O) = ((n - a * a : ℤ) : O) := by
    apply Subtype.ext
    push_cast
    linear_combination hx
  have h2x : ∀ y ∈ P, (2 * x : O) ∈ P → False := by
    intro _ _ hy
    have : (2 * x * x : O) ∈ P := P.mul_mem_right x hy
    have e : (2 * x * x : O) = 2 * ((n : ℤ) : O) := by
      apply Subtype.ext; push_cast; rw [coe_two]; linear_combination 2 * hx
    rw [e] at this
    rcases Ideal.IsPrime.mem_or_mem ‹_› this with h' | h'
    · exact h2 h'
    · exact hn h'
  rw [← hfac] at hna
  rcases Ideal.IsPrime.mem_or_mem ‹_› hna with h' | h'
  · obtain ⟨y, hy, hy'⟩ := mem_D hσ _ h'
    have : (x - a : O) - y ∈ P := P.sub_mem h' hy
    have e : (x - a : O) - y = 2 * x := by
      apply Subtype.ext; push_cast; rw [hy']; push_cast
      rw [map_sub, h, map_intCast]; ring_nf; norm_num; left; rfl
    rw [e] at this
    exact h2x _ hy this
  · obtain ⟨y, hy, hy'⟩ := mem_D hσ _ h'
    have : (x + a : O) - y ∈ P := P.sub_mem h' hy
    have e : (x + a : O) - y = 2 * x := by
      apply Subtype.ext; push_cast; rw [hy']; push_cast
      rw [map_add, h, map_intCast]; ring_nf; norm_num; left; rfl
    rw [e] at this
    exact h2x _ hy this

theorem exists_ab (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (P : Ideal O) [P.IsPrime]
    (hP : P.comap (algebraMap (𝓞 ℚ) O) = p.asIdeal) :
    ∃ a b : ℤ, ((a * a + b * b + 1 : ℤ) : O) ∈ P := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.ne_bot
  set m : ℤ := Rat.ringOfIntegersEquiv z
  have hzm : z = (m : 𝓞 ℚ) := by
    rw [show z = Rat.ringOfIntegersEquiv.symm m from (Rat.ringOfIntegersEquiv.symm_apply_apply z).symm]
    exact eq_intCast (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) m
  have hm0 : m ≠ 0 := by
    intro h; apply hz0; rw [hzm, h]; simp
  have hmP : ((m : ℤ) : O) ∈ P := by
    rw [← hP] at hz
    rw [hzm, Ideal.mem_comap, map_intCast] at hz
    exact hz
  set R := O ⧸ P
  have hmR : ((m : ℤ) : R) = 0 := by
    rw [← map_intCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hmP
  set q := ringChar R
  have hq0 : q ≠ 0 := by
    intro h0
    rw [CharP.intCast_eq_zero_iff R q, h0] at hmR
    simp at hmR
    exact hm0 hmR
  have : NeZero q := ⟨hq0⟩
  have : Fact q.Prime := CharP.char_is_prime_of_pos R q
  obtain ⟨α, β, hαβ⟩ := ZMod.sq_add_sq q (-1)
  refine ⟨(α.val : ℤ), (β.val : ℤ), ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff R q,
    ← CharP.intCast_eq_zero_iff (ZMod q) q]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]
  linear_combination hαβ

theorem cob_zero (P : Ideal O) (hfix : ∀ σ ∈ Dec P, σ ii = ii) :
    IsCoboundary (Γ := Dec P) 2 (fun x => cc (fun j => ((x j : Dec P) : G))) := by
  refine ⟨fun _ => 0, IsLocallyConstant.const _, ?_⟩
  funext g
  simp [cochainD, cc, χ, hfix _ (g _).2]

open Classical in
noncomputable def HH (β β' : Ω) (σ : G) : ZMod 2 := if σ β = -β ∨ σ β = -β' then 1 else 0

def hFun : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
def chiFun : Fin 4 → ZMod 2 := ![0, 1, 0, 1]

theorem key4 : ∀ k l : Fin 4, hFun l + -hFun (l + k) + hFun k = chiFun k * chiFun l := by
  decide

theorem cob_B (P : Ideal O) (b : ℤ) (c β β' : Ω) (hb : (b : Ω) ≠ 0) (hc0 : c ≠ 0)
    (hc : c * c = -1 - b * b) (hβ0 : β ≠ 0)
    (hβ : β * β = -1 + b * ii) (hββ' : β * β' = ii * c)
    (hfix : ∀ σ ∈ Dec P, σ c = c) :
    IsCoboundary (Γ := Dec P) 2 (fun x => cc (fun j => ((x j : Dec P) : G))) := by
  have hii0 : ii ≠ 0 := by intro h; have := ii_sq; rw [h] at this; simp at this
  have hβ'0 : β' ≠ 0 := by
    intro h; rw [h, mul_zero] at hββ'; exact mul_ne_zero hii0 hc0 hββ'.symm
  have hβ' : β' * β' = -1 - b * ii := by
    have e1 : (β * β) * (β' * β' - (-1 - b * ii)) = 0 := by
      have : (β * β') * (β * β') = (ii * ii) * (c * c) := by rw [hββ']; ring
      linear_combination this + (1 + b * ii) * hβ + (c * c + b * b) * ii_sq - hc
    rcases mul_eq_zero.1 e1 with h | h
    · exact absurd h (mul_ne_zero hβ0 hβ0)
    · linear_combination h
  have two0 : (2 : Ω) ≠ 0 := two_ne_zero
  have d1 : β ≠ -β := by
    intro h; apply hβ0; have : (2 : Ω) * β = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left two0
  have d2 : β' ≠ -β' := by
    intro h; apply hβ'0; have : (2 : Ω) * β' = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left two0
  have dsq : β * β ≠ β' * β' := by
    intro h; rw [hβ, hβ'] at h
    have : (2 : Ω) * (b * ii) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact two0 h
    · exact mul_ne_zero hb hii0 h
  have d3 : β ≠ -β' := by intro h; apply dsq; rw [h]; ring
  have d4 : β' ≠ -β := by intro h; apply dsq; rw [h]; ring
  let v : Fin 4 → Ω := ![β, β', -β, -β']
  have v_add2 : ∀ j : Fin 4, v (j + 2) = - v j := by
    intro j; fin_cases j <;> simp [v]
  have states : ∀ σ ∈ Dec P, ∃ k : Fin 4, σ β = v k ∧ σ β' = v (k + 1) ∧ χ σ = chiFun k := by
    intro σ hσ
    have hσc := hfix σ hσ
    have e1 : σ β * σ β = -1 + b * σ ii := by
      rw [← map_mul, hβ]; simp
    have e2 : σ β * σ β' = σ ii * c := by
      rw [← map_mul, hββ', map_mul, hσc]
    rcases ii_cases σ with h | h
    · have hχ : χ σ = 0 := by simp [χ, h]
      rw [h, ← hβ] at e1
      rcases sq_cases e1 with h1 | h1
      · refine ⟨0, h1, ?_, hχ⟩
        rw [h1, h, ← hββ'] at e2
        exact mul_left_cancel₀ hβ0 e2
      · refine ⟨2, h1, ?_, hχ⟩
        rw [h1, h, ← hββ'] at e2
        have : β * (- σ β') = β * β' := by linear_combination e2
        have := mul_left_cancel₀ hβ0 this
        show σ β' = -β'
        linear_combination -this
    · have hχ : χ σ = 1 := by simp [χ, h, ii_ne_neg.symm]
      have e1' : σ β * σ β = β' * β' := by rw [e1, h, hβ']; ring
      have hiic : ii * c = β' * β := by rw [← hββ']; ring
      rcases sq_cases e1' with h1 | h1
      · refine ⟨1, h1, ?_, hχ⟩
        rw [h1, h] at e2
        have : β' * σ β' = β' * (-β) := by linear_combination e2 - hiic
        exact mul_left_cancel₀ hβ'0 this
      · refine ⟨3, h1, ?_, hχ⟩
        rw [h1, h] at e2
        have : β' * σ β' = β' * β := by linear_combination -e2 + hiic
        exact mul_left_cancel₀ hβ'0 this
  have act : ∀ σ : G, ∀ k : Fin 4, σ β = v k → σ β' = v (k + 1) → ∀ j, σ (v j) = v (j + k) := by
    intro σ k h0 h1 j
    fin_cases j
    · simpa [v] using h0
    · simp only [v, Fin.mk_one]
      rw [show (1 : Fin 4) + k = k + 1 by abel]; exact h1
    · show σ (-β) = v (2 + k)
      rw [map_neg, h0, add_comm, v_add2]
    · show σ (-β') = v (3 + k)
      rw [map_neg, h1, show (3 : Fin 4) + k = (k + 1) + 2 by rw [add_assoc, add_comm]; rfl, v_add2]
  have Hval : ∀ σ : G, ∀ k : Fin 4, σ β = v k → HH β β' σ = hFun k := by
    intro σ k h0
    fin_cases k <;> simp [HH, hFun, v, h0, d1, d2, d3, d4]
  refine ⟨fun x => HH β β' (x 0 : G), ?_, ?_⟩
  · classical
    have : (fun x : Fin 1 → Dec P => HH β β' (x 0 : G)) =
        ((fun y : Ω => if y = -β ∨ y = -β' then (1 : ZMod 2) else 0) ∘ (fun σ : G => σ β)) ∘
          (fun x : Fin 1 → Dec P => ((x 0 : Dec P) : G)) := by
      funext x; simp [HH]
    rw [this]
    exact ((locconst_eval β).comp _).comp_continuous (by fun_prop)
  · funext g
    obtain ⟨k, hk0, hk1, hkχ⟩ := states (g 0) (g 0).2
    obtain ⟨l, hl0, hl1, hlχ⟩ := states (g 1) (g 1).2
    have hkl : ((g 0 : G) * (g 1 : G)) β = v (l + k) := by
      rw [AlgEquiv.mul_apply, hl0, act _ k hk0 hk1]
    simp only [cochainD, cc, merge, Fin.sum_univ_one, smul_triv_sub]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.val_zero,
      lt_self_iff_false, if_false, if_true, Subgroup.coe_mul]
    rw [Hval _ _ hk0, Hval _ _ hl0, Hval _ _ hkl, hkχ, hlχ]
    have := key4 k l
    simp only [pow_one, Nat.reduceAdd, zero_add, neg_smul, one_smul, even_two, Even.neg_pow, one_pow]
    exact this

theorem iiO_mem : ii ∈ O := (mem_integralClosure_iff (𝓞 ℚ) Ω).2 (int_of_sq ii (-1) (by rw [ii_sq]; simp))

theorem neg_one_not_mem (P : Ideal O) [hP : P.IsPrime] : (((-1 : ℤ)) : O) ∉ P := by
  intro h
  push_cast at h
  exact hP.ne_top (P.eq_top_of_isUnit_mem h isUnit_one.neg)

theorem rhs_P (P : Ideal O) [hPp : P.IsPrime] (h2 : (2 : O) ∉ P)
    (hab : ∃ a b : ℤ, ((a * a + b * b + 1 : ℤ) : O) ∈ P) :
    IsCoboundary (Γ := Dec P) 2 (fun x => cc (fun j => ((x j : Dec P) : G))) := by
  by_cases hA : ∃ a : ℤ, ((-1 - a * a : ℤ) : O) ∈ P
  · obtain ⟨a, ha⟩ := hA
    apply cob_zero
    intro σ hσ
    exact fix_of_sq P h2 ⟨ii, iiO_mem⟩ (-1) a (by simp [ii_sq]) ha (neg_one_not_mem P) σ hσ
  · simp only [not_exists] at hA
    obtain ⟨a, b, hab⟩ := hab
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self (((-1 - b * b : ℤ)) : Ω)
    have hcO : c ∈ O := (mem_integralClosure_iff (𝓞 ℚ) Ω).2 (int_of_sq c (-1 - b * b) hc.symm)
    have hfix : ∀ σ ∈ Dec P, σ c = c := fun σ hσ =>
      fix_of_sq P h2 ⟨c, hcO⟩ (-1 - b * b) a hc.symm
        (by have := P.neg_mem hab; convert this using 1; push_cast; ring) (hA b) σ hσ
    have hb : (b : Ω) ≠ 0 := by
      intro hb0
      have hb0' : b = 0 := by exact_mod_cast hb0
      apply hA a
      have := P.neg_mem hab
      convert this using 1; subst hb0'; push_cast; ring
    have hc0 : c ≠ 0 := by
      intro h0
      apply hA b
      have : ((-1 - b * b : ℤ) : Ω) = 0 := by rw [hc, h0, mul_zero]
      have : (-1 - b * b : ℤ) = 0 := by exact_mod_cast this
      rw [this]; simp
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_eq_mul_self (-1 + (b : Ω) * ii)
    have hβ0 : β ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hβ
      have h1 : ((b : Ω) * ii) * ((b : Ω) * ii) = 1 := by
        rw [show (b : Ω) * ii = 1 by linear_combination hβ]; ring
      have e : ((b * b : ℤ) : Ω) = ((-1 : ℤ) : Ω) := by
        push_cast; linear_combination -h1 + ((b : Ω) * b) * ii_sq
      have e' : b * b = -1 := by exact_mod_cast e
      nlinarith [mul_self_nonneg b]
    have hββ' : β * (ii * c / β) = ii * c := by field_simp
    exact cob_B P b c β (ii * c / β) hb hc0 (by rw [← hc]; push_cast; ring) hβ0 hβ.symm hββ' hfix

end OMA.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78396.main) := by
  intro hmain
  have hopen : ∀ m : ZMod 2, IsOpen ((MulAction.stabilizer OMA.Disproof.G m :
      Subgroup OMA.Disproof.G) : Set OMA.Disproof.G) := by
    intro m
    have : ((MulAction.stabilizer OMA.Disproof.G m : Subgroup OMA.Disproof.G) :
        Set OMA.Disproof.G) = Set.univ := by
      ext σ; simp [MulAction.mem_stabilizer_iff, OMA.Disproof.smul_triv]
    rw [this]; exact isOpen_univ
  have := hmain ℚ (ZMod 2) hopen 2 OMA.Disproof.cc OMA.Disproof.cc_cocycle
  apply OMA.Disproof.lhs_fails
  refine (this.2 ?_) OMA.Disproof.τ
  have hfin : {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | (2 : 𝓞 ℚ) ∈ p.asIdeal}.Finite := by
    have h0 : (Ideal.span {(2 : 𝓞 ℚ)}) ≠ 0 := by
      rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero
    refine (Ideal.finite_factors h0).subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hp
  refine Filter.eventually_cofinite.2 (hfin.subset ?_)
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp ⊢
  by_contra h2
  apply hp
  intro P hP hPp
  have h2O : (2 : OMA.Disproof.O) ∉ P := by
    intro h
    apply h2
    rw [← hPp, Ideal.mem_comap, map_ofNat]
    exact h
  exact @OMA.Disproof.rhs_P P hP h2O (@OMA.Disproof.exists_ab p P hP hPp)
