import OMAStatements.S_mo_421973
import Mathlib

open OMA.S_mo_421973

namespace OMA.P_mo_421973

open scoped Polynomial

lemma summable_comp {α β : Type*} (φ : α → β) (c h : β → ℝ) (hc : ∀ b, 0 ≤ c b)
    (hh : ∀ b, 0 ≤ h b)
    (hfib : ∀ b (t : Finset α), (∀ a ∈ t, φ a = b) → (t.card : ℝ) ≤ c b)
    (hs : Summable (fun b => c b * h b)) : Summable (fun a => h (φ a)) := by
  classical
  refine summable_of_sum_le (fun a => hh _) (c := ∑' b, c b * h b) (fun u => ?_)
  calc ∑ a ∈ u, h (φ a) = ∑ b ∈ u.image φ, ∑ a ∈ u with φ a = b, h (φ a) :=
        (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem φ ha) _).symm
    _ ≤ ∑ b ∈ u.image φ, c b * h b := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        have h0 : ∀ a ∈ u.filter (fun a => φ a = b), h (φ a) = h b := fun a ha => by
          rw [(Finset.mem_filter.1 ha).2]
        rw [Finset.sum_congr rfl h0, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (hfib b _ (fun a ha => (Finset.mem_filter.1 ha).2)) (hh b)
    _ ≤ ∑' b, c b * h b :=
        hs.sum_le_tsum _ (fun b _ => mul_nonneg (hc b) (hh b))

lemma card_degreeLT (p : ℕ) [Fact p.Prime] (d : ℕ) :
    Nat.card (Polynomial.degreeLT (ZMod p) d) = p ^ d := by
  rw [Nat.card_congr (Polynomial.degreeLTEquiv (ZMod p) d).toEquiv]
  simp

lemma finite_degreeLT (p : ℕ) [Fact p.Prime] (d : ℕ) :
    Finite (Polynomial.degreeLT (ZMod p) d) :=
  Finite.of_equiv _ (Polynomial.degreeLTEquiv (ZMod p) d).toEquiv.symm

lemma card_natDegree_le (p : ℕ) [Fact p.Prime] (d : ℕ) (t : Finset (ZMod p)[X])
    (ht : ∀ a ∈ t, a.natDegree = d) : t.card ≤ p ^ (d + 1) := by
  classical
  have hmem : ∀ a : t, a.1 ∈ Polynomial.degreeLT (ZMod p) (d + 1) := fun a =>
    Polynomial.mem_degreeLT.2 (lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by rw [ht a.1 a.2]; exact_mod_cast Nat.lt_succ_self d))
  have hinj : Function.Injective
      (fun a : t => (⟨a.1, hmem a⟩ : Polynomial.degreeLT (ZMod p) (d + 1))) :=
    fun a b hab => Subtype.ext (by simpa using hab)
  haveI := finite_degreeLT p (d + 1)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [card_degreeLT] at h1
  simpa using h1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p)[X] K]
  [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p)[X] (RatFunc (ZMod p)) K]
  [FunctionField (ZMod p) K]

noncomputable def gen (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) : (ZMod p)[X] :=
  Submodule.IsPrincipal.generator (Ideal.comap (algebraMap (ZMod p)[X] S) P.asIdeal)

lemma gen_spec (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) :
    Ideal.comap (algebraMap (ZMod p)[X] S) P.asIdeal = Ideal.span {gen S P} :=
  (Ideal.span_singleton_generator _).symm

lemma fiber_card (S : Subalgebra (ZMod p)[X] K) (g : (ZMod p)[X])
    (t : Finset (MaximalSpectrum S)) (ht : ∀ P ∈ t, gen S P = g) :
    t.card ≤ Module.finrank (RatFunc (ZMod p)) K := by
  classical
  have hcomap : ∀ P ∈ t,
      Ideal.comap (algebraMap (ZMod p)[X] S) P.asIdeal = Ideal.span {g} := fun P hP => by
    rw [← ht P hP]; exact gen_spec S P
  have hx : ∀ P Q : MaximalSpectrum S, P ≠ Q → ∃ x : S, x ∈ Q.asIdeal ∧ x ∉ P.asIdeal := by
    intro P Q hPQ
    by_contra hcon
    push_neg at hcon
    have hQP : Q.asIdeal = P.asIdeal :=
      Q.isMaximal.eq_of_le P.isMaximal.ne_top (fun x hx => hcon x hx)
    exact hPQ (MaximalSpectrum.ext hQP).symm
  choose! x hxQ hxP using hx
  obtain ⟨e, he⟩ : ∃ e : MaximalSpectrum S → S, ∀ P, e P = ∏ Q ∈ t.erase P, x P Q :=
    ⟨_, fun _ => rfl⟩
  have he1 : ∀ P, e P ∉ P.asIdeal := by
    intro P hmem
    haveI := P.isMaximal.isPrime
    rw [he P] at hmem
    obtain ⟨Q, hQ, hQm⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hxP P Q (Finset.ne_of_mem_erase hQ).symm hQm
  have he2 : ∀ P Q, Q ∈ t → Q ≠ P → e P ∈ Q.asIdeal := by
    intro P Q hQ hQP
    obtain ⟨y, hy⟩ := Finset.dvd_prod_of_mem (fun Q => x P Q) (Finset.mem_erase.2 ⟨hQP, hQ⟩)
    rw [he P, hy]
    exact Ideal.mul_mem_right _ _ (hxQ P Q hQP.symm)
  have hS : ∀ c : t → (ZMod p)[X], ∑ P : t, c P • e P.1 = 0 → ∀ j : t, g ∣ c j := by
    intro c hc j
    haveI := j.1.isMaximal.isPrime
    have h1 : c j • e j.1 + ∑ P ∈ Finset.univ.erase j, c P • e P.1 = 0 := by
      exact (Finset.add_sum_erase Finset.univ (fun P : t => c P • e P.1)
        (Finset.mem_univ j)).trans hc
    have h2 : ∑ P ∈ Finset.univ.erase j, c P • e P.1 ∈ j.1.asIdeal :=
      Ideal.sum_mem _ (fun P hP => by
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (he2 P.1 j.1 j.2
          (fun h => (Finset.ne_of_mem_erase hP) (Subtype.ext h.symm))))
    have h3 : c j • e j.1 ∈ j.1.asIdeal :=
      (Ideal.add_mem_iff_left _ h2).1 (by rw [h1]; exact zero_mem _)
    rw [Algebra.smul_def] at h3
    rcases Ideal.IsPrime.mem_or_mem inferInstance h3 with h4 | h4
    · have h5 : c j ∈ Ideal.comap (algebraMap (ZMod p)[X] S) j.1.asIdeal := h4
      rw [hcomap j.1 j.2] at h5
      exact Ideal.mem_span_singleton.1 h5
    · exact absurd h4 (he1 j.1)
  have hinjK : Function.Injective (algebraMap (ZMod p)[X] K) := by
    rw [IsScalarTower.algebraMap_eq (ZMod p)[X] (RatFunc (ZMod p)) K]
    exact (algebraMap (RatFunc (ZMod p)) K).injective.comp (IsFractionRing.injective _ _)
  have hli : LinearIndependent (ZMod p)[X] (fun P : t => e P.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_cases hg0 : g = 0
    · have h := hS c hc j
      rw [hg0] at h
      exact zero_dvd_iff.1 h
    · have hgS : algebraMap (ZMod p)[X] S g ≠ 0 := by
        intro h0
        apply hg0
        apply hinjK
        rw [map_zero]
        exact congrArg Subtype.val h0
      have hdesc : ∀ N : ℕ, ∀ c : t → (ZMod p)[X], ∑ P : t, c P • e P.1 = 0 →
          ∀ j : t, g ^ N ∣ c j := by
        intro N
        induction N with
        | zero => intro c _ j; simp
        | succ N ih =>
          intro c hc j
          choose c' hc' using hS c hc
          have hc'0 : ∑ P : t, c' P • e P.1 = 0 := by
            have h7 : g • ∑ P : t, c' P • e P.1 = 0 := by
              rw [Finset.smul_sum, ← hc]
              refine Finset.sum_congr rfl (fun P _ => ?_)
              rw [hc' P, mul_smul]
            rw [Algebra.smul_def] at h7
            exact (mul_eq_zero.1 h7).resolve_left hgS
          obtain ⟨q, hq⟩ := ih c' hc'0 j
          exact ⟨q, by rw [hc' j, hq, pow_succ]; ring⟩
      have hnu : ¬ IsUnit g := by
        intro hu
        have h1 : Ideal.comap (algebraMap (ZMod p)[X] S) j.1.asIdeal = ⊤ := by
          rw [hcomap j.1 j.2]; exact Ideal.span_singleton_eq_top.2 hu
        exact j.1.isMaximal.ne_top (Ideal.comap_eq_top_iff.1 h1)
      by_contra hcj
      obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hnu hcj
      exact hn (hdesc (n + 1) c hc j)
  have hliK : LinearIndependent (ZMod p)[X] (fun P : t => (e P.1 : K)) :=
    hli.map' S.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  rw [LinearIndependent.iff_fractionRing (ZMod p)[X] (RatFunc (ZMod p))] at hliK
  simpa using hliK.fintype_card_le_finrank

lemma card_ge (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S)
    (hfin : Finite (S ⧸ P.asIdeal)) :
    p ^ (gen S P).natDegree ≤ Nat.card (S ⧸ P.asIdeal) := by
  classical
  have hinj : Function.Injective
      (fun q : Polynomial.degreeLT (ZMod p) (gen S P).natDegree =>
        Ideal.Quotient.mk P.asIdeal (algebraMap (ZMod p)[X] S q.1)) := by
    intro q1 q2 h
    have h1 : algebraMap (ZMod p)[X] S (q1.1 - q2.1) ∈ P.asIdeal := by
      rw [map_sub]; exact Ideal.Quotient.eq.1 h
    have h2 : q1.1 - q2.1 ∈ Ideal.comap (algebraMap (ZMod p)[X] S) P.asIdeal := h1
    rw [gen_spec S P, Ideal.mem_span_singleton] at h2
    have h3 : (q1.1 - q2.1) ∈ Polynomial.degreeLT (ZMod p) (gen S P).natDegree :=
      Submodule.sub_mem _ q1.2 q2.2
    rw [Polynomial.mem_degreeLT] at h3
    have h4 : q1.1 - q2.1 = 0 := by
      by_contra hne
      exact hne (Polynomial.eq_zero_of_dvd_of_natDegree_lt h2
        ((Polynomial.natDegree_lt_iff_degree_lt hne).2 h3))
    exact Subtype.ext (sub_eq_zero.1 h4)
  have h5 := Nat.card_le_card_of_injective _ hinj
  rwa [card_degreeLT] at h5

noncomputable def u (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) : ℝ :=
  ((p : ℝ) ^ (2 * (gen S P).natDegree))⁻¹

lemma summable_u (S : Subalgebra (ZMod p)[X] K) : Summable (u S) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 : Summable (fun g : (ZMod p)[X] => (((p : ℝ) ^ (2 * g.natDegree))⁻¹)) := by
    refine summable_comp (fun g : (ZMod p)[X] => g.natDegree) (fun d => (p : ℝ) ^ (d + 1))
      (fun d => ((p : ℝ) ^ (2 * d))⁻¹) (fun d => by positivity) (fun d => by positivity) ?_ ?_
    · intro d t ht
      exact_mod_cast card_natDegree_le p d t ht
    · have hgeo : Summable (fun d : ℕ => ((p : ℝ)⁻¹) ^ d) :=
        summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
      refine (hgeo.mul_left (p : ℝ)).congr (fun d => ?_)
      have hp1 : (p : ℝ) ≠ 0 := hp0.ne'
      have hy : (p : ℝ) ^ d ≠ 0 := pow_ne_zero _ hp1
      rw [inv_pow, pow_succ, pow_mul']
      generalize (p : ℝ) ^ d = y at hy ⊢
      first | (field_simp; done) | (field_simp; ring)
  exact summable_comp (gen S) (fun _ => (Module.finrank (RatFunc (ZMod p)) K : ℝ))
    (fun g => ((p : ℝ) ^ (2 * g.natDegree))⁻¹) (fun _ => by positivity)
    (fun _ => by positivity) (fun g t ht => by exact_mod_cast fiber_card S g t ht)
    (h1.mul_left _)

lemma norm_x_le (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) (s : ℂ)
    (hs : 3 < s.re) :
    ‖(Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)‖ ≤ u S P ∧
      ‖(Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)‖ < 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hu : 0 ≤ u S P := by unfold u; positivity
  rcases Nat.eq_zero_or_pos (Nat.card (S ⧸ P.asIdeal)) with h0 | hpos
  · have hs0 : -s ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      simp at h1
      linarith
    rw [h0, Nat.cast_zero, Complex.zero_cpow hs0, norm_zero]
    exact ⟨hu, one_pos⟩
  · haveI : Finite (S ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero hpos.ne'
    haveI := P.isMaximal
    letI := Ideal.Quotient.field P.asIdeal
    have h2 : 1 < Nat.card (S ⧸ P.asIdeal) := Finite.one_lt_card_iff_nontrivial.2 inferInstance
    have hge := card_ge S P inferInstance
    have hN1 : (1 : ℝ) < (Nat.card (S ⧸ P.asIdeal) : ℝ) := by exact_mod_cast h2
    have hpd : (0 : ℝ) < (p : ℝ) ^ (gen S P).natDegree := pow_pos hp0 _
    rw [Complex.norm_natCast_cpow_of_pos hpos]
    simp only [Complex.neg_re]
    constructor
    · calc (Nat.card (S ⧸ P.asIdeal) : ℝ) ^ (-s.re)
          ≤ (Nat.card (S ⧸ P.asIdeal) : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
        _ = ((Nat.card (S ⧸ P.asIdeal) : ℝ) ^ 2)⁻¹ := by
            rw [Real.rpow_neg (by linarith), Real.rpow_two]
        _ ≤ (((p : ℝ) ^ (gen S P).natDegree) ^ 2)⁻¹ := by
            apply inv_anti₀ (pow_pos hpd 2)
            apply pow_le_pow_left₀ hpd.le
            exact_mod_cast hge
        _ = u S P := by unfold u; rw [← pow_mul, mul_comm]
    · exact Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)

lemma re_period (p : ℕ) : (period p).re = 0 := by
  unfold period
  have h : (2 * (Real.pi : ℂ) * Complex.I / (Real.log p : ℂ)) =
      ((2 * Real.pi / Real.log p : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

lemma cpow_periodic (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) (s : ℂ)
    (hs : 3 < s.re) :
    (Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-(s + period p)) =
      (Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s) := by
  rcases Nat.eq_zero_or_pos (Nat.card (S ⧸ P.asIdeal)) with h0 | hpos
  · have hs0 : -s ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      simp at h1
      linarith
    have hs1 : -(s + period p) ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      simp [re_period] at h1
      linarith
    rw [h0, Nat.cast_zero, Complex.zero_cpow hs0, Complex.zero_cpow hs1]
  · haveI : Finite (S ⧸ P.asIdeal) := Nat.finite_of_card_ne_zero hpos.ne'
    haveI := P.isMaximal
    letI := Ideal.Quotient.field P.asIdeal
    letI := Fintype.ofFinite (S ⧸ P.asIdeal)
    haveI hchar : CharP (S ⧸ P.asIdeal) p := by
      rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
      have h1 : ((p : (ZMod p)[X])) = 0 := CharP.cast_eq_zero _ p
      have h2 : (Ideal.Quotient.mk P.asIdeal)
          (algebraMap (ZMod p)[X] S ((p : ℕ) : (ZMod p)[X])) = 0 := by
        rw [h1, map_zero, map_zero]
      rwa [map_natCast, map_natCast] at h2
    obtain ⟨k, -, hk⟩ := FiniteField.card (S ⧸ P.asIdeal) p
    have hN : Nat.card (S ⧸ P.asIdeal) = p ^ (k : ℕ) := by
      rw [Nat.card_eq_fintype_card]; exact hk
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hlog : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
    have hlogC : (Real.log p : ℂ) ≠ 0 := by exact_mod_cast hlog
    have hNne : ((Nat.card (S ⧸ P.asIdeal) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hl : Complex.log ((Nat.card (S ⧸ P.asIdeal) : ℕ) : ℂ) =
        ((k : ℕ) : ℂ) * (Real.log p : ℂ) := by
      rw [← Complex.natCast_log, hN, Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have h1 : ((Nat.card (S ⧸ P.asIdeal) : ℕ) : ℂ) ^ (-period p) = 1 := by
      rw [Complex.cpow_def_of_ne_zero hNne, Complex.exp_eq_one_iff]
      refine ⟨-((k : ℕ) : ℤ), ?_⟩
      rw [hl]
      unfold period
      rw [Int.cast_neg, Int.cast_natCast]
      first | (field_simp; done) | (field_simp; ring)
    rw [neg_add, Complex.cpow_add _ _ hNne, h1, mul_one]

lemma factor_periodic (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) (s : ℂ)
    (hs : 3 < s.re) : factor (s + period p) P = factor s P := by
  unfold factor
  rw [cpow_periodic S P s hs]

lemma summable_norm_x (S : Subalgebra (ZMod p)[X] K) (s : ℂ) (hs : 3 < s.re) :
    Summable (fun P : MaximalSpectrum S => ‖-((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s))‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun P => by rw [norm_neg]; exact (norm_x_le S P s hs).1) (summable_u S)

lemma one_sub_ne (S : Subalgebra (ZMod p)[X] K) (P : MaximalSpectrum S) (s : ℂ)
    (hs : 3 < s.re) : 1 + -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)) ≠ 0 := by
  intro h
  have h1 : ((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)) = 1 := by linear_combination -h
  have h2 := (norm_x_le S P s hs).2
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

noncomputable def G (S : Subalgebra (ZMod p)[X] K) (s : ℂ) : ℂ :=
  ∏' P : MaximalSpectrum S, (1 + -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)))

lemma G_ne (S : Subalgebra (ZMod p)[X] K) (s : ℂ) (hs : 3 < s.re) : G S s ≠ 0 :=
  tprod_one_add_ne_zero_of_summable (fun P => one_sub_ne S P s hs) (summable_norm_x S s hs)

lemma hasProd_factor (S : Subalgebra (ZMod p)[X] K) (s : ℂ) (hs : 3 < s.re) :
    HasProd (factor (R := S) s) (G S s)⁻¹ := by
  have hm : Multipliable
      (fun P : MaximalSpectrum S => 1 + -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s))) :=
    multipliable_one_add_of_summable (summable_norm_x S s hs)
  have h1 := hm.hasProd.inv₀ (G_ne S s hs)
  have hfun : factor (R := S) s =
      fun P : MaximalSpectrum S => (1 + -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)))⁻¹ := by
    funext P
    unfold factor
    rw [sub_eq_add_neg]
  rw [hfun]
  exact h1

lemma zeta_eq (S : Subalgebra (ZMod p)[X] K) (s : ℂ) (hs : 3 < s.re) :
    zeta S s = (G S s)⁻¹ :=
  (hasProd_factor S s hs).tprod_eq

lemma diffOn_G (S : Subalgebra (ZMod p)[X] K) :
    DifferentiableOn ℂ (G S) {s : ℂ | 3 < s.re} := by
  have hU : IsOpen {s : ℂ | 3 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdx : ∀ P : MaximalSpectrum S, DifferentiableOn ℂ
      (fun s : ℂ => -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s))) {s : ℂ | 3 < s.re} := by
    intro P
    rcases Nat.eq_zero_or_pos (Nat.card (S ⧸ P.asIdeal)) with h0 | hpos
    · refine (differentiableOn_const (0 : ℂ)).congr (fun s hs => ?_)
      have hs' : 3 < s.re := hs
      have hs0 : -s ≠ 0 := by
        intro h
        have h1 := congrArg Complex.re h
        simp at h1
        linarith
      show -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)) = 0
      rw [h0, Nat.cast_zero, Complex.zero_cpow hs0, neg_zero]
    · have hne : ((Nat.card (S ⧸ P.asIdeal) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact ((differentiable_id.neg.const_cpow (Or.inl hne)).neg).differentiableOn
  have hloc := Summable.hasProdLocallyUniformlyOn_one_add
    (f := fun (P : MaximalSpectrum S) (s : ℂ) => -((Nat.card (S ⧸ P.asIdeal) : ℂ) ^ (-s)))
    hU (summable_u S)
    (Filter.Eventually.of_forall
      (fun P s hs => by rw [norm_neg]; exact (norm_x_le S P s hs).1))
    (fun P => (hdx P).continuousOn)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
  exact hloc.differentiableOn (Filter.Eventually.of_forall (fun t =>
    DifferentiableOn.fun_finsetProd (fun P _ => (differentiableOn_const 1).add (hdx P)))) hU

lemma diffOn_zeta (S : Subalgebra (ZMod p)[X] K) :
    DifferentiableOn ℂ (zeta S) {s : ℂ | 3 < s.re} :=
  ((diffOn_G S).inv (fun w hw => G_ne S w hw)).congr (fun w hw => zeta_eq S w hw)

lemma taylor_zero (S : Subalgebra (ZMod p)[X] K) (s : ℂ) (hs : 3 + ‖period p‖ < s.re) :
    HasSum (fun n : ℕ => ((n + 1).factorial : ℂ)⁻¹ * (period p ^ (n + 1) *
      iteratedDeriv (n + 1) (zeta S) s)) 0 := by
  have hs3 : 3 < s.re := by linarith [norm_nonneg (period p)]
  have hsub : Metric.ball s (s.re - 3) ⊆ {w : ℂ | 3 < w.re} := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s).re| ≤ ‖w - s‖ := Complex.abs_re_le_norm _
    have h2 := abs_le.1 h1
    simp only [Complex.sub_re] at h2
    show 3 < w.re
    linarith [h2.1]
  have hmem : s + period p ∈ Metric.ball s (s.re - 3) := by
    rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left]; linarith
  have hT := Complex.hasSum_taylorSeries_on_ball ((diffOn_zeta S).mono hsub) hmem
  have hper : zeta S (s + period p) = zeta S s := by
    unfold zeta
    exact tprod_congr (fun P => factor_periodic S P s hs3)
  rw [hper] at hT
  have hT2 := (hasSum_nat_add_iff' 1).2 hT
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul, iteratedDeriv_zero, add_sub_cancel_left, smul_eq_mul, one_mul,
    sub_self] at hT2
  exact hT2

end OMA.P_mo_421973

open OMA.P_mo_421973 in
theorem OMA.solution : type_of% @OMA.S_mo_421973.main := by
  intro p _ K _ _ _ _ _ R
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlog : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
  have hlogC : (Real.log p : ℂ) ≠ 0 := by exact_mod_cast hlog
  refine ⟨?_, ?_, ?_⟩
  · unfold period
    have hlogC' : Complex.log (p : ℂ) ≠ 0 := by rw [← Complex.natCast_log]; exact hlogC
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hlogC, hlogC']
  · intro s hs
    have h := hasProd_factor R s hs
    have hz : zeta R s = (G R s)⁻¹ := zeta_eq R s hs
    refine ⟨?_, ?_⟩
    · rw [hz]; exact h
    · rw [hz]; exact inv_ne_zero (G_ne R s hs)
  · intro s hs
    exact taylor_zero R s hs
