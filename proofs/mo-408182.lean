import OMAStatements.S_mo_408182
import Mathlib
-- Credit: @pankajarm
-- Part 1 via minimal primes, prime avoidance and Nakayama; Part 2 via explicit normal forms
-- (standard monomials not divisible by xy, xz, yz, z^2) giving free bases over k[t].

open MvPolynomial

namespace OMA.X321C

open scoped nonZeroDivisors

theorem part1 (R A : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra R A] [Module.Flat R A]
    (π : R) (hπ : Irreducible π) (hπm : algebraMap R A π ∈ IsLocalRing.maximalIdeal A)
    (hred : IsReduced (A ⧸ Ideal.span {algebraMap R A π}))
    (hq : ∃ q : Ideal A, q.IsPrime ∧ Ideal.span {algebraMap R A π} ≤ q ∧
      q < IsLocalRing.maximalIdeal A) :
    ¬ ∃ p ∈ minimalPrimes A, (p ⊔ Ideal.span {algebraMap R A π}).radical =
      IsLocalRing.maximalIdeal A := by
  rintro ⟨p, hp, hrad⟩
  obtain ⟨q, hqp, hπq, hqm⟩ := hq
  set π' := algebraMap R A π with hπ'
  -- π' is a nonzerodivisor
  have hreg : ∀ a : A, π' * a = 0 → a = 0 := by
    intro a ha
    have hr : π ∈ R⁰ := mem_nonZeroDivisors_of_ne_zero hπ.ne_zero
    have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) hr
    apply this
    simp only [smul_zero]
    rw [Algebra.smul_def]
    exact ha
  have hπ'min : ∀ p' ∈ minimalPrimes A, π' ∉ p' := by
    intro p' hp' hmem
    have hnz : π' ∈ A⁰ := by
      rw [mem_nonZeroDivisors_iff]
      constructor
      · intro a ha; exact hreg a ha
      · intro a ha; rw [mul_comm] at ha; exact hreg a ha
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp') hmem hnz
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  classical
  let S : Finset (Ideal A) := hfin.toFinset.erase p
  by_cases hS : S = ∅
  · -- p is the only minimal prime
    obtain ⟨p', hp', hp'q⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := q) bot_le
    have : p' = p := by
      by_contra hne
      have : p' ∈ S := Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hp'⟩
      rw [hS] at this
      simp at this
    subst this
    have : IsLocalRing.maximalIdeal A ≤ q := by
      rw [← hrad]
      exact (Ideal.radical_mono (sup_le hp'q hπq)).trans (le_of_eq hqp.radical)
    exact absurd this (not_le_of_gt hqm)
  · let q' : Ideal A := S.inf id
    have hq'm : q' ≤ IsLocalRing.maximalIdeal A := by
      obtain ⟨p', hp'⟩ := Finset.nonempty_iff_ne_empty.2 hS
      have hm := hfin.mem_toFinset.1 (Finset.mem_erase.1 hp').2
      exact (Finset.inf_le hp').trans (IsLocalRing.le_maximalIdeal hm.1.1.ne_top)
    -- q' ⊆ (π')
    have hq'π : q' ≤ Ideal.span {π'} := by
      intro a ha
      have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {π'}) a) := by
        rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
        intro P hP
        have hPp : Ideal.IsPrime P := hP
        let P' : Ideal A := Ideal.comap (Ideal.Quotient.mk (Ideal.span {π'})) P
        have hP'p : P'.IsPrime := Ideal.comap_isPrime _ _
        have hπP : Ideal.span {π'} ≤ P' := by
          intro x hx
          change Ideal.Quotient.mk (Ideal.span {π'}) x ∈ P
          rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
          exact P.zero_mem
        change a ∈ P'
        by_cases hpP : p ≤ P'
        · have : IsLocalRing.maximalIdeal A ≤ P' := by
            rw [← hrad]
            exact (Ideal.radical_mono (sup_le hpP hπP)).trans (le_of_eq hP'p.radical)
          exact this (hq'm ha)
        · obtain ⟨p'', hp'', hp''P⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := P') bot_le
          have hne : p'' ≠ p := by rintro rfl; exact hpP hp''P
          have hS' : p'' ∈ S := Finset.mem_erase.2 ⟨hne, hfin.mem_toFinset.2 hp''⟩
          exact hp''P ((Finset.inf_le hS' : q' ≤ p'') ha)
      have := hred.eq_zero _ hnil
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    have hle : q' ≤ Ideal.span {π'} * q' := by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 (hq'π ha)
      have hb : b ∈ q' := by
        have : Ideal.span {b} ≤ q' := by
          apply Finset.le_inf
          intro p' hp'
          rw [Ideal.span_singleton_le_iff_mem]
          have h1 : b * π' ∈ p' := (Finset.inf_le hp' : q' ≤ p') ha
          have hm := hfin.mem_toFinset.1 (Finset.mem_erase.1 hp').2
          rcases hm.1.1.mem_or_mem h1 with h | h
          · exact h
          · exact absurd h (hπ'min p' hm)
        exact this (Ideal.mem_span_singleton_self b)
      rw [mul_comm b]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb
    have hbot : q' = ⊥ := by
      have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {π'}) q'
        (IsNoetherian.noetherian q') hle (by
          rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
          exact (Ideal.span_singleton_le_iff_mem _).2 hπm)
      exact this
    have hpprime : p.IsPrime := hp.1.1
    have : q' ≤ p := by rw [hbot]; exact bot_le
    obtain ⟨p', hp'S, hp'p⟩ := (hpprime.inf_le').1 this
    have hp'm := hfin.mem_toFinset.1 (Finset.mem_erase.1 hp'S).2
    have hne := (Finset.mem_erase.1 hp'S).1
    exact hne (le_antisymm hp'p (hp.2 ⟨hp'm.1.1, bot_le⟩ hp'p))


section Frame

variable {R : Type*} [CommRing R]

/-- standard exponent -/
def IsStd (m : Fin 4 →₀ ℕ) : Prop :=
  (m 2 = 0 ∧ (m 0 = 0 ∨ m 1 = 0)) ∨ (m 2 = 1 ∧ m 0 = 0 ∧ m 1 = 0)

/-- standard exponents -/
def Std : Set (Fin 4 →₀ ℕ) := {m | IsStd m}

/-- standard exponents of degree d -/
def StdD (d : ℕ) : Set (Fin 4 →₀ ℕ) := {m | IsStd m ∧ m.degree = d}

lemma StdD_sub (d : ℕ) : StdD d ⊆ Std := fun _ h => h.1

/-- normal form data -/
structure NFData (R : Type*) [CommRing R] (J : Ideal (MvPolynomial (Fin 4) R)) where
  NF : MvPolynomial (Fin 4) R →ₗ[R] MvPolynomial (Fin 4) R
  kill : ∀ f ∈ J, NF f = 0
  diff : ∀ f, f - NF f ∈ J
  fix : ∀ m, IsStd m → NF (monomial m 1) = monomial m 1
  deg : ∀ m, NF (monomial m 1) ∈ restrictSupport R (StdD m.degree)

variable {J : Ideal (MvPolynomial (Fin 4) R)}

lemma wdeg (m : Fin 4 →₀ ℕ) : Finsupp.weight 1 m = m.degree := by
  rw [Finsupp.degree_eq_weight_one]; rfl

lemma NFData.NF_monomial (D : NFData R J) (m : Fin 4 →₀ ℕ) (r : R) :
    D.NF (monomial m r) = r • D.NF (monomial m 1) := by
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

lemma NFData.fixV (D : NFData R J) (s : Set (Fin 4 →₀ ℕ)) (hs : s ⊆ Std) (v : MvPolynomial (Fin 4) R)
    (hv : v ∈ restrictSupport R s) : D.NF v = v := by
  conv_rhs => rw [v.as_sum]
  conv_lhs => rw [v.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [D.NF_monomial, D.fix m (hs (hv hm)), smul_monomial, smul_eq_mul, mul_one]

lemma NFData.homog (D : NFData R J) (d : ℕ) (f : MvPolynomial (Fin 4) R) (hf : f.IsHomogeneous d) :
    D.NF f ∈ restrictSupport R (StdD d) := by
  rw [f.as_sum, map_sum]
  apply Submodule.sum_mem
  intro m hm
  rw [D.NF_monomial]
  apply Submodule.smul_mem
  have hdeg : m.degree = d := by
    have := hf (mem_support_iff.1 hm)
    rwa [wdeg] at this
  rw [← hdeg]
  exact D.deg m

lemma NFData.allV (D : NFData R J) (f : MvPolynomial (Fin 4) R) : D.NF f ∈ restrictSupport R Std := by
  rw [f.as_sum, map_sum]
  apply Submodule.sum_mem
  intro m hm
  rw [D.NF_monomial]
  apply Submodule.smul_mem
  exact restrictSupport_mono R (StdD_sub _) (D.deg m)

lemma NFData.inj (D : NFData R J) (s : Set (Fin 4 →₀ ℕ)) (hs : s ⊆ Std) (v : MvPolynomial (Fin 4) R)
    (hv : v ∈ restrictSupport R s) (hJ : v ∈ J) : v = 0 := by
  rw [← D.fixV s hs v hv]
  exact D.kill v hJ

lemma NFData.flat (D : NFData R J) : Module.Flat R (MvPolynomial (Fin 4) R ⧸ J) := by
  let Φ : restrictSupport R Std →ₗ[R] MvPolynomial (Fin 4) R ⧸ J :=
    (Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ (restrictSupport R Std).subtype
  have hb : Function.Bijective Φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply Subtype.ext
      apply D.inj Std subset_rfl v.1 v.2
      exact Ideal.Quotient.eq_zero_iff_mem.1 hv
    · intro y
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective R J y
      refine ⟨⟨D.NF f, D.allV f⟩, ?_⟩
      change Ideal.Quotient.mkₐ R J (D.NF f) = Ideal.Quotient.mkₐ R J f
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      have := J.neg_mem (D.diff f)
      simpa using this
  have : Module.Free R (restrictSupport R Std) := Module.Free.of_basis (basisRestrictSupport R Std)
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective Φ hb).symm

lemma homog_of_V (d : ℕ) (v : MvPolynomial (Fin 4) R) (hv : v ∈ restrictSupport R (StdD d)) :
    v.IsHomogeneous d := by
  intro m hm
  have : m ∈ StdD d := hv (mem_support_iff.2 hm)
  rw [wdeg]
  exact this.2

/-- slice iso -/
noncomputable def NFData.sliceEquiv (D : NFData R J) (d : ℕ) :
    restrictSupport R (StdD d) ≃ₗ[R] OMA.S_mo_408182.homSlice J d := by
  let Φ : restrictSupport R (StdD d) →ₗ[R] OMA.S_mo_408182.homSlice J d :=
    LinearMap.codRestrict (OMA.S_mo_408182.homSlice J d)
      ((Ideal.Quotient.mkₐ R J).toLinearMap ∘ₗ (restrictSupport R (StdD d)).subtype)
      (fun v => ⟨v.1, homog_of_V d v.1 v.2, rfl⟩)
  refine LinearEquiv.ofBijective Φ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    apply D.inj (StdD d) (StdD_sub d) v.1 v.2
    have := congrArg Subtype.val hv
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · rintro ⟨y, f, hf, rfl⟩
    refine ⟨⟨D.NF f, D.homog d f hf⟩, ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mkₐ R J (D.NF f) = Ideal.Quotient.mkₐ R J f
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
    have := J.neg_mem (D.diff f)
    simpa using this

end Frame


section Expo

variable {R : Type*} [CommRing R]

/-- exponent vector -/
noncomputable def ex (a b c e : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 e

@[simp] lemma ex0 (a b c e : ℕ) : ex a b c e 0 = a := by simp [ex]
@[simp] lemma ex1 (a b c e : ℕ) : ex a b c e 1 = b := by simp [ex]
@[simp] lemma ex2 (a b c e : ℕ) : ex a b c e 2 = c := by simp [ex]
@[simp] lemma ex3 (a b c e : ℕ) : ex a b c e 3 = e := by simp [ex]

lemma ex_eta (m : Fin 4 →₀ ℕ) : ex (m 0) (m 1) (m 2) (m 3) = m := by
  ext i; fin_cases i <;> simp

lemma ex_degree (a b c e : ℕ) : (ex a b c e).degree = a + b + c + e := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]; simp

lemma mon_eq (a b c e : ℕ) (r : R) :
    monomial (ex a b c e) r = C r * X 0 ^ a * X 1 ^ b * X 2 ^ c * X 3 ^ e := by
  simp only [X_pow_eq_monomial, C_mul_monomial, monomial_mul, ex, mul_one]

lemma mem_V_of (m : Fin 4 →₀ ℕ) (r : R) (d : ℕ) (hm : IsStd m) (hd : m.degree = d) :
    monomial m r ∈ restrictSupport R (StdD d) := by
  rw [mem_restrictSupport_iff]
  intro u hu
  have := support_monomial_subset hu
  rw [Finset.mem_singleton] at this
  subst this
  exact ⟨hm, hd⟩

lemma Lz (t : R) (J : Ideal (MvPolynomial (Fin 4) R))
    (hg : X 2 ^ 2 - C t * (X 2 * X 3) ∈ J) (c : ℕ) : ∀ e : ℕ,
    monomial (ex 0 0 (c + 1) e) (1 : R) - monomial (ex 0 0 1 (e + c)) (t ^ c) ∈ J := by
  induction c with
  | zero => intro e; simp
  | succ c ih =>
    intro e
    have h1 := ih (e + 1)
    have : monomial (ex 0 0 (c + 1 + 1) e) (1 : R) - monomial (ex 0 0 1 (e + (c + 1))) (t ^ (c + 1))
        = monomial (ex 0 0 c e) 1 * (X 2 ^ 2 - C t * (X 2 * X 3)) +
          C t * (monomial (ex 0 0 (c + 1) (e + 1)) (1 : R) -
            monomial (ex 0 0 1 (e + 1 + c)) (t ^ c)) := by
      simp only [mon_eq, map_pow, map_one]
      ring
    rw [this]
    exact J.add_mem (J.mul_mem_left _ hg) (J.mul_mem_left _ h1)

lemma Lx (t : R) (J : Ideal (MvPolynomial (Fin 4) R))
    (hg : X 0 * X 2 - C t * (X 0 * X 3) ∈ J) (a c : ℕ) : ∀ e : ℕ,
    monomial (ex (a + 1) 0 c e) (1 : R) - monomial (ex (a + 1) 0 0 (e + c)) (t ^ c) ∈ J := by
  induction c with
  | zero => intro e; simp
  | succ c ih =>
    intro e
    have h1 := ih (e + 1)
    have : monomial (ex (a + 1) 0 (c + 1) e) (1 : R) -
        monomial (ex (a + 1) 0 0 (e + (c + 1))) (t ^ (c + 1))
        = monomial (ex a 0 c e) 1 * (X 0 * X 2 - C t * (X 0 * X 3)) +
          C t * (monomial (ex (a + 1) 0 c (e + 1)) (1 : R) -
            monomial (ex (a + 1) 0 0 (e + 1 + c)) (t ^ c)) := by
      simp only [mon_eq, map_pow, map_one]
      ring
    rw [this]
    exact J.add_mem (J.mul_mem_left _ hg) (J.mul_mem_left _ h1)

/-- generic killing lemma -/
lemma kill_of_gen (NF : MvPolynomial (Fin 4) R →ₗ[R] MvPolynomial (Fin 4) R)
    (S : Set (MvPolynomial (Fin 4) R))
    (hS : ∀ g ∈ S, ∀ m : Fin 4 →₀ ℕ, NF (monomial m 1 * g) = 0) :
    ∀ f ∈ Ideal.span S, NF f = 0 := by
  have core : ∀ g ∈ S, ∀ p, NF (p * g) = 0 := by
    intro g hg p
    induction p using MvPolynomial.induction_on' with
    | monomial u r =>
      have : monomial u r * g = r • (monomial u 1 * g) := by
        rw [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this, map_smul, hS g hg u, smul_zero]
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
  have : ∀ f ∈ Ideal.span S, ∀ p, NF (p * f) = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact core x hx
    | zero => intro p; simp
    | add x y _ _ hx hy => intro p; rw [mul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro p; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  intro f hf
  simpa using this f hf 1

/-- generic difference lemma -/
lemma diff_of_mon (NF : MvPolynomial (Fin 4) R →ₗ[R] MvPolynomial (Fin 4) R)
    (J : Ideal (MvPolynomial (Fin 4) R))
    (h : ∀ m : Fin 4 →₀ ℕ, monomial m 1 - NF (monomial m 1) ∈ J) :
    ∀ f, f - NF f ∈ J := by
  intro f
  induction f using MvPolynomial.induction_on' with
  | monomial u r =>
    have e1 : monomial u r = r • monomial u (1 : R) := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e1, map_smul, ← smul_sub, smul_eq_C_mul]
    exact J.mul_mem_left _ (h u)
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact J.add_mem hp hq

end Expo


section Fam1

variable {R : Type*} [CommRing R]

/-- normal form of a monomial for family 1 -/
noncomputable def nf1 (t : R) (a b c e : ℕ) : MvPolynomial (Fin 4) R :=
  if 0 < b ∧ (0 < a ∨ 0 < c) then 0
  else if 0 < a ∧ 0 < c then monomial (ex a 0 0 (e + c)) (t ^ c)
  else if 2 ≤ c then monomial (ex 0 0 1 (e + c - 1)) (t ^ (c - 1))
  else monomial (ex a b c e) 1

/-- normal form map for family 1 -/
noncomputable def NF1 (t : R) : MvPolynomial (Fin 4) R →ₗ[R] MvPolynomial (Fin 4) R :=
  (basisMonomials (Fin 4) R).constr R (fun m => nf1 t (m 0) (m 1) (m 2) (m 3))

lemma NF1_mon (t : R) (m : Fin 4 →₀ ℕ) :
    NF1 t (monomial m 1) = nf1 t (m 0) (m 1) (m 2) (m 3) := by
  have : monomial m (1 : R) = basisMonomials (Fin 4) R m := by simp
  rw [this, NF1, Module.Basis.constr_basis]

lemma NF1_ex (t : R) (a b c e : ℕ) : NF1 t (monomial (ex a b c e) 1) = nf1 t a b c e := by
  rw [NF1_mon]; simp

lemma nf1_g2 (t : R) (a b c e : ℕ) :
    nf1 t (a + 1) b (c + 1) e - t • nf1 t (a + 1) b c (e + 1) = 0 := by
  unfold nf1
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      simp [smul_monomial]
    · simp only [lt_irrefl, false_and, if_false, Nat.succ_pos, true_and, and_self, if_true, hc,
        true_or, smul_monomial, smul_eq_mul]
      rw [sub_eq_zero, pow_succ, mul_comm, show e + (c + 1) = e + 1 + c by omega]
  · simp [hb]

lemma nf1_g4 (t : R) (a b c e : ℕ) :
    nf1 t a b (c + 2) e - t • nf1 t a b (c + 1) (e + 1) = 0 := by
  unfold nf1
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc
        simp [smul_monomial]
      · have h2 : 2 ≤ c + 1 := by omega
        simp only [lt_irrefl, false_and, if_false, false_or, h2, if_true, smul_monomial,
          smul_eq_mul, le_add_iff_nonneg_left, zero_le, Nat.reduceLeDiff]
        rw [sub_eq_zero, show e + (c + 2) - 1 = e + 1 + (c + 1) - 1 by omega,
          show c + 2 - 1 = c + 1 by omega, show c + 1 - 1 = c by omega, pow_succ, mul_comm]
    · simp only [lt_irrefl, false_and, if_false, ha, true_and, Nat.succ_pos, if_true,
        smul_monomial, smul_eq_mul]
      rw [sub_eq_zero, show e + (c + 2) = e + 1 + (c + 1) by omega, pow_succ t (c + 1), mul_comm]
  · simp [hb]


lemma NF1_kill (t : R) : ∀ f ∈ OMA.S_mo_408182.familyIdeal₁ t, NF1 t f = 0 := by
  intro f hf
  refine kill_of_gen (NF1 t) _ ?_ f hf
  intro g hg m
  rw [← ex_eta m]
  generalize m 0 = a, m 1 = b, m 2 = c, m 3 = e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · have : monomial (ex a b c e) (1 : R) * (X 0 * X 1) = monomial (ex (a + 1) (b + 1) c e) 1 := by
      simp only [mon_eq, map_one]; ring
    rw [this, NF1_ex]; simp [nf1]
  · have : monomial (ex a b c e) (1 : R) * (X 0 * X 2 - C t * (X 0 * X 3)) =
        monomial (ex (a + 1) b (c + 1) e) 1 - t • monomial (ex (a + 1) b c (e + 1)) 1 := by
      simp only [mon_eq, map_one, smul_eq_C_mul]; ring
    rw [this, map_sub, map_smul, NF1_ex, NF1_ex, nf1_g2]
  · have : monomial (ex a b c e) (1 : R) * (X 1 * X 2) = monomial (ex a (b + 1) (c + 1) e) 1 := by
      simp only [mon_eq, map_one]; ring
    rw [this, NF1_ex]; simp [nf1]
  · have : monomial (ex a b c e) (1 : R) * (X 2 ^ 2 - C t * (X 2 * X 3)) =
        monomial (ex a b (c + 2) e) 1 - t • monomial (ex a b (c + 1) (e + 1)) 1 := by
      simp only [mon_eq, map_one, smul_eq_C_mul]; ring
    rw [this, map_sub, map_smul, NF1_ex, NF1_ex, nf1_g4]

lemma NF1_diff (t : R) : ∀ f, f - NF1 t f ∈ OMA.S_mo_408182.familyIdeal₁ t := by
  apply diff_of_mon
  intro m
  rw [← ex_eta m]
  generalize m 0 = a, m 1 = b, m 2 = c, m 3 = e
  rw [NF1_ex]
  set J := OMA.S_mo_408182.familyIdeal₁ t
  have g1 : X 0 * X 1 ∈ J := Ideal.subset_span (by simp)
  have g2 : X 0 * X 2 - C t * (X 0 * X 3) ∈ J := Ideal.subset_span (by simp)
  have g3 : X 1 * X 2 ∈ J := Ideal.subset_span (by simp)
  have g4 : X 2 ^ 2 - C t * (X 2 * X 3) ∈ J := Ideal.subset_span (by simp)
  unfold nf1
  split_ifs with h1 h2 h3
  · rw [sub_zero]
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_lt h1.1
    rcases h1.2 with ha | hc
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_lt ha
      have : monomial (ex (0 + a' + 1) (0 + b' + 1) c e) (1 : R) =
          monomial (ex a' b' c e) 1 * (X 0 * X 1) := by
        simp only [mon_eq, map_one]; ring
      rw [this]; exact J.mul_mem_left _ g1
    · obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_lt hc
      have : monomial (ex a (0 + b' + 1) (0 + c' + 1) e) (1 : R) =
          monomial (ex a b' c' e) 1 * (X 1 * X 2) := by
        simp only [mon_eq, map_one]; ring
      rw [this]; exact J.mul_mem_left _ g3
  · have hb : b = 0 := by
      by_contra hb; exact h1 ⟨Nat.pos_of_ne_zero hb, Or.inl h2.1⟩
    subst hb
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_lt h2.1
    simpa using Lx t J g2 a' c e
  · have hb : b = 0 := by
      by_contra hb; exact h1 ⟨Nat.pos_of_ne_zero hb, Or.inr (by omega)⟩
    have ha : a = 0 := by
      by_contra ha; exact h2 ⟨Nat.pos_of_ne_zero ha, by omega⟩
    subst hb ha
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have := Lz t J g4 c' e
    simpa [show e + (c' + 1) - 1 = e + c' by omega] using this
  · simp

lemma NF1_fix (t : R) (m : Fin 4 →₀ ℕ) (hm : IsStd m) : NF1 t (monomial m 1) = monomial m 1 := by
  rw [NF1_mon]
  unfold IsStd at hm
  unfold nf1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), ex_eta]

lemma NF1_deg (t : R) (m : Fin 4 →₀ ℕ) :
    NF1 t (monomial m 1) ∈ restrictSupport R (StdD m.degree) := by
  obtain ⟨a, b, c, e, rfl⟩ : ∃ a b c e, m = ex a b c e := ⟨m 0, m 1, m 2, m 3, (ex_eta m).symm⟩
  rw [NF1_ex, ex_degree]
  unfold nf1
  split_ifs with h1 h2 h3
  · exact Submodule.zero_mem _
  · apply mem_V_of
    · unfold IsStd; simp
    · rw [ex_degree]; omega
  · apply mem_V_of
    · unfold IsStd; simp
    · rw [ex_degree]; omega
  · apply mem_V_of
    · unfold IsStd; simp; omega
    · rw [ex_degree]

/-- normal form data for family 1 -/
noncomputable def D1 (t : R) : NFData R (OMA.S_mo_408182.familyIdeal₁ t) where
  NF := NF1 t
  kill := NF1_kill t
  diff := NF1_diff t
  fix := NF1_fix t
  deg := NF1_deg t

end Fam1


section Fam2

variable {R : Type*} [CommRing R]

/-- normal form of a monomial for family 2 -/
noncomputable def nf2 (t : R) (a b c e : ℕ) : MvPolynomial (Fin 4) R :=
  if (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c) then 0
  else if 2 ≤ c then monomial (ex 0 0 1 (e + c - 1)) (t ^ (c - 1))
  else monomial (ex a b c e) 1

/-- normal form map for family 2 -/
noncomputable def NF2 (t : R) : MvPolynomial (Fin 4) R →ₗ[R] MvPolynomial (Fin 4) R :=
  (basisMonomials (Fin 4) R).constr R (fun m => nf2 t (m 0) (m 1) (m 2) (m 3))

lemma NF2_mon (t : R) (m : Fin 4 →₀ ℕ) :
    NF2 t (monomial m 1) = nf2 t (m 0) (m 1) (m 2) (m 3) := by
  have : monomial m (1 : R) = basisMonomials (Fin 4) R m := by simp
  rw [this, NF2, Module.Basis.constr_basis]

lemma NF2_ex (t : R) (a b c e : ℕ) : NF2 t (monomial (ex a b c e) 1) = nf2 t a b c e := by
  rw [NF2_mon]; simp

lemma nf2_g4 (t : R) (a b c e : ℕ) :
    nf2 t a b (c + 2) e - t • nf2 t a b (c + 1) (e + 1) = 0 := by
  unfold nf2
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc
        simp [smul_monomial]
      · have h2 : 2 ≤ c + 1 := by omega
        simp only [lt_irrefl, false_and, if_false, false_or, h2, if_true, smul_monomial,
          smul_eq_mul, le_add_iff_nonneg_left, zero_le]
        rw [sub_eq_zero, show e + (c + 2) - 1 = e + 1 + (c + 1) - 1 by omega,
          show c + 2 - 1 = c + 1 by omega, show c + 1 - 1 = c by omega, pow_succ, mul_comm]
    · simp [hb]
  · simp [ha]

lemma NF2_kill (t : R) : ∀ f ∈ OMA.S_mo_408182.familyIdeal₂ t, NF2 t f = 0 := by
  intro f hf
  refine kill_of_gen (NF2 t) _ ?_ f hf
  intro g hg m
  rw [← ex_eta m]
  generalize m 0 = a, m 1 = b, m 2 = c, m 3 = e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · have : monomial (ex a b c e) (1 : R) * (X 0 * X 1) = monomial (ex (a + 1) (b + 1) c e) 1 := by
      simp only [mon_eq, map_one]; ring
    rw [this, NF2_ex]; simp [nf2]
  · have : monomial (ex a b c e) (1 : R) * (X 0 * X 2) = monomial (ex (a + 1) b (c + 1) e) 1 := by
      simp only [mon_eq, map_one]; ring
    rw [this, NF2_ex]; simp [nf2]
  · have : monomial (ex a b c e) (1 : R) * (X 1 * X 2) = monomial (ex a (b + 1) (c + 1) e) 1 := by
      simp only [mon_eq, map_one]; ring
    rw [this, NF2_ex]; simp [nf2]
  · have : monomial (ex a b c e) (1 : R) * (X 2 ^ 2 - C t * (X 2 * X 3)) =
        monomial (ex a b (c + 2) e) 1 - t • monomial (ex a b (c + 1) (e + 1)) 1 := by
      simp only [mon_eq, map_one, smul_eq_C_mul]; ring
    rw [this, map_sub, map_smul, NF2_ex, NF2_ex, nf2_g4]

lemma NF2_diff (t : R) : ∀ f, f - NF2 t f ∈ OMA.S_mo_408182.familyIdeal₂ t := by
  apply diff_of_mon
  intro m
  rw [← ex_eta m]
  generalize m 0 = a, m 1 = b, m 2 = c, m 3 = e
  rw [NF2_ex]
  set J := OMA.S_mo_408182.familyIdeal₂ t
  have g1 : X 0 * X 1 ∈ J := Ideal.subset_span (by simp)
  have g2 : X 0 * X 2 ∈ J := Ideal.subset_span (by simp)
  have g3 : X 1 * X 2 ∈ J := Ideal.subset_span (by simp)
  have g4 : X 2 ^ 2 - C t * (X 2 * X 3) ∈ J := Ideal.subset_span (by simp)
  unfold nf2
  split_ifs with h1 h3
  · rw [sub_zero]
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_lt ha
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_lt hb
      have : monomial (ex (0 + a' + 1) (0 + b' + 1) c e) (1 : R) =
          monomial (ex a' b' c e) 1 * (X 0 * X 1) := by
        simp only [mon_eq, map_one]; ring
      rw [this]; exact J.mul_mem_left _ g1
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_lt ha
      obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_lt hc
      have : monomial (ex (0 + a' + 1) b (0 + c' + 1) e) (1 : R) =
          monomial (ex a' b c' e) 1 * (X 0 * X 2) := by
        simp only [mon_eq, map_one]; ring
      rw [this]; exact J.mul_mem_left _ g2
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_lt hb
      obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_lt hc
      have : monomial (ex a (0 + b' + 1) (0 + c' + 1) e) (1 : R) =
          monomial (ex a b' c' e) 1 * (X 1 * X 2) := by
        simp only [mon_eq, map_one]; ring
      rw [this]; exact J.mul_mem_left _ g3
  · have hb : b = 0 := by
      by_contra hb; exact h1 (Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hb, by omega⟩))
    have ha : a = 0 := by
      by_contra ha; exact h1 (Or.inr (Or.inl ⟨Nat.pos_of_ne_zero ha, by omega⟩))
    subst hb ha
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have := Lz t J g4 c' e
    simpa [show e + (c' + 1) - 1 = e + c' by omega] using this
  · simp

lemma NF2_fix (t : R) (m : Fin 4 →₀ ℕ) (hm : IsStd m) : NF2 t (monomial m 1) = monomial m 1 := by
  rw [NF2_mon]
  unfold IsStd at hm
  unfold nf2
  rw [if_neg (by omega), if_neg (by omega), ex_eta]

lemma NF2_deg (t : R) (m : Fin 4 →₀ ℕ) :
    NF2 t (monomial m 1) ∈ restrictSupport R (StdD m.degree) := by
  obtain ⟨a, b, c, e, rfl⟩ : ∃ a b c e, m = ex a b c e := ⟨m 0, m 1, m 2, m 3, (ex_eta m).symm⟩
  rw [NF2_ex, ex_degree]
  unfold nf2
  split_ifs with h1 h3
  · exact Submodule.zero_mem _
  · apply mem_V_of
    · unfold IsStd; simp
    · rw [ex_degree]; omega
  · apply mem_V_of
    · unfold IsStd; simp; omega
    · rw [ex_degree]

/-- normal form data for family 2 -/
noncomputable def D2 (t : R) : NFData R (OMA.S_mo_408182.familyIdeal₂ t) where
  NF := NF2 t
  kill := NF2_kill t
  diff := NF2_diff t
  fix := NF2_fix t
  deg := NF2_deg t

end Fam2


section Count

/-- enumeration of standard monomials -/
noncomputable def eF (d : ℕ) : Fin (d + 1) ⊕ (Fin d ⊕ Unit) → (Fin 4 →₀ ℕ)
  | Sum.inl i => ex 0 i 0 (d - i)
  | Sum.inr (Sum.inl j) => ex (j + 1) 0 0 (d - 1 - j)
  | Sum.inr (Sum.inr _) => ex 0 0 1 (d - 1)

lemma eF_inj (d : ℕ) : Function.Injective (eF d) := by
  intro u v h
  have h0 := congrArg (fun m => m 0) h
  have h1 := congrArg (fun m => m 1) h
  have h2 := congrArg (fun m => m 2) h
  rcases u with i | j | u <;> rcases v with i' | j' | v <;>
    simp only [eF, ex0, ex1, ex2] at h0 h1 h2 <;> first | omega | skip
  · rw [Fin.val_inj.1 h1]
  · have : j = j' := Fin.ext (by omega)
    rw [this]
  · rfl

lemma eF_range (d : ℕ) (hd : 1 ≤ d) : Set.range (eF d) = StdD d := by
  ext m
  constructor
  · rintro ⟨u, rfl⟩
    rcases u with i | j | u
    · refine ⟨?_, ?_⟩
      · unfold IsStd; simp [eF]
      · simp only [eF, ex_degree]; have := i.2; omega
    · refine ⟨?_, ?_⟩
      · unfold IsStd; simp [eF]
      · simp only [eF, ex_degree]; have := j.2; omega
    · refine ⟨?_, ?_⟩
      · unfold IsStd; simp [eF]
      · simp only [eF, ex_degree]; omega
  · rintro ⟨hs, hdeg⟩
    obtain ⟨a, b, c, e, rfl⟩ : ∃ a b c e, m = ex a b c e := ⟨m 0, m 1, m 2, m 3, (ex_eta m).symm⟩
    rw [ex_degree] at hdeg
    unfold IsStd at hs
    simp only [ex0, ex1, ex2] at hs
    rcases hs with ⟨hc, ha | hb⟩ | ⟨hc, ha, hb⟩
    · subst hc ha
      refine ⟨Sum.inl ⟨b, by omega⟩, ?_⟩
      simp only [eF]
      congr 1; omega
    · subst hc hb
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        refine ⟨Sum.inl ⟨0, by omega⟩, ?_⟩
        simp only [eF]
        congr 1; omega
      · refine ⟨Sum.inr (Sum.inl ⟨a - 1, by omega⟩), ?_⟩
        simp only [eF]
        congr 1 <;> omega
    · subst hc ha hb
      refine ⟨Sum.inr (Sum.inr ()), ?_⟩
      simp only [eF]
      congr 1; omega

/-- standard monomials of degree d are counted by Fin (2d+2) -/
noncomputable def stdEquiv (d : ℕ) (hd : 1 ≤ d) : StdD d ≃ Fin (2 * d + 2) :=
  ((Equiv.ofInjective _ (eF_inj d)).trans (Equiv.setCongr (eF_range d hd))).symm.trans
    (Fintype.equivFinOfCardEq (by simp; omega))

end Count

/-- slice equivalence -/
noncomputable def sliceFin {R : Type*} [CommRing R] {J : Ideal (MvPolynomial (Fin 4) R)}
    (D : NFData R J) (d : ℕ) (hd : 1 ≤ d) :
    OMA.S_mo_408182.homSlice J d ≃ₗ[R] (Fin (2 * d + 2) → R) :=
  (D.sliceEquiv d).symm ≪≫ₗ (basisRestrictSupport R (StdD d)).repr ≪≫ₗ
    Finsupp.domLCongr (stdEquiv d hd) ≪≫ₗ Finsupp.linearEquivFunOnFinite R R (Fin (2 * d + 2))


section Primes

variable {k : Type} [Field k]

lemma ker_eq_of_section {n : ℕ} (I : Ideal (MvPolynomial (Fin 4) k))
    (φ : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin n) k)
    (ψ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin 4) k)
    (hI : I ≤ RingHom.ker φ) (hX : ∀ i, X i - ψ (φ (X i)) ∈ I) : RingHom.ker φ = I := by
  apply le_antisymm _ hI
  intro f hf
  have key : (Ideal.Quotient.mkₐ k I).comp (ψ.comp φ) = Ideal.Quotient.mkₐ k I := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq]
    have := I.neg_mem (hX i)
    simpa using this
  have h2 := congrArg (fun F => F f) key
  simp only [AlgHom.comp_apply] at h2
  rw [RingHom.mem_ker.1 hf, map_zero, map_zero] at h2
  rw [Ideal.Quotient.mkₐ_eq_mk] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2.symm

lemma dim_prime_of_section {n : ℕ} (I : Ideal (MvPolynomial (Fin 4) k))
    (φ : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin n) k)
    (ψ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin 4) k)
    (hI : I ≤ RingHom.ker φ) (hX : ∀ i, X i - ψ (φ (X i)) ∈ I)
    (hs : ∀ i, φ (ψ (X i)) = X i) :
    ringKrullDim (MvPolynomial (Fin 4) k ⧸ I) = n ∧ I.IsPrime := by
  have hker := ker_eq_of_section I φ ψ hI hX
  have hcomp : φ.comp ψ = AlgHom.id k _ := MvPolynomial.algHom_ext (fun i => by simp [hs i])
  have hsurj : Function.Surjective φ := fun y => ⟨ψ y, by
    have := congrArg (fun F => F y) hcomp
    simpa using this⟩
  constructor
  · let e : (MvPolynomial (Fin 4) k ⧸ I) ≃+* MvPolynomial (Fin n) k :=
      (Ideal.quotEquivOfEq hker.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    simp
  · rw [← hker]
    exact RingHom.ker_isPrime _

/-- the plane x = z = 0 -/
noncomputable def P1 : Ideal (MvPolynomial (Fin 4) k) := Ideal.span {X 0, X 2}
/-- the plane y = 0, z = w -/
noncomputable def P2 : Ideal (MvPolynomial (Fin 4) k) := Ideal.span {X 1, X 2 - X 3}
/-- the line x = y = 0, z = w -/
noncomputable def P3 : Ideal (MvPolynomial (Fin 4) k) := Ideal.span {X 0, X 1, X 2 - X 3}

/-- projection for P1 -/
noncomputable def φ1 : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval (![0, X 0, 0, X 1] : Fin 4 → MvPolynomial (Fin 2) k)
/-- projection for P2 -/
noncomputable def φ2 : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 2) k :=
  aeval (![X 0, 0, X 1, X 1] : Fin 4 → MvPolynomial (Fin 2) k)
/-- projection for P3 -/
noncomputable def φ3 : MvPolynomial (Fin 4) k →ₐ[k] MvPolynomial (Fin 1) k :=
  aeval (![0, 0, X 0, X 0] : Fin 4 → MvPolynomial (Fin 1) k)

lemma P1_ker : RingHom.ker (φ1 (k := k)) = P1 := by
  apply ker_eq_of_section P1 φ1 (aeval ![X 1, X 3])
  · rw [P1, Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> simp [φ1]
  · intro i
    fin_cases i <;> simp [φ1, P1]
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)

lemma P1_dp : ringKrullDim (MvPolynomial (Fin 4) k ⧸ P1) = 2 ∧ (P1 (k := k)).IsPrime := by
  have := dim_prime_of_section (k := k) P1 φ1 (aeval ![X 1, X 3])
    (by rw [← P1_ker])
    (by
      intro i
      fin_cases i <;> simp [φ1, P1]
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp))
    (by intro i; fin_cases i <;> simp [φ1])
  simpa using this

lemma P2_ker : RingHom.ker (φ2 (k := k)) = P2 := by
  apply ker_eq_of_section P2 φ2 (aeval ![X 0, X 3])
  · rw [P2, Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> simp [φ2]
  · intro i
    fin_cases i <;> simp [φ2, P2]
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)

lemma P2_dp : ringKrullDim (MvPolynomial (Fin 4) k ⧸ P2) = 2 ∧ (P2 (k := k)).IsPrime := by
  have := dim_prime_of_section (k := k) P2 φ2 (aeval ![X 0, X 3])
    (by rw [← P2_ker])
    (by
      intro i
      fin_cases i <;> simp [φ2, P2]
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp))
    (by intro i; fin_cases i <;> simp [φ2])
  simpa using this

lemma P3_ker : RingHom.ker (φ3 (k := k)) = P3 := by
  apply ker_eq_of_section P3 φ3 (aeval ![X 3])
  · rw [P3, Ideal.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl <;> simp [φ3]
  · intro i
    fin_cases i <;> simp [φ3, P3]
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)

lemma P3_dp : ringKrullDim (MvPolynomial (Fin 4) k ⧸ P3) = 1 ∧ (P3 (k := k)).IsPrime := by
  have := dim_prime_of_section (k := k) P3 φ3 (aeval ![X 3])
    (by rw [← P3_ker])
    (by
      intro i
      fin_cases i <;> simp [φ3, P3]
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp))
    (by intro i; fin_cases i <;> simp [φ3])
  simpa using this

end Primes


section Final

variable {k : Type} [Field k]

lemma J1_le_P1 : OMA.S_mo_408182.familyIdeal₁ (1 : k) ≤ P1 := by
  rw [OMA.S_mo_408182.familyIdeal₁, Ideal.span_le]
  have hx : (X 0 : MvPolynomial (Fin 4) k) ∈ P1 := Ideal.subset_span (by simp)
  have hz : (X 2 : MvPolynomial (Fin 4) k) ∈ P1 := Ideal.subset_span (by simp)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact Ideal.mul_mem_right _ _ hx
  · rw [map_one, one_mul, ← mul_sub]; exact Ideal.mul_mem_right _ _ hx
  · exact Ideal.mul_mem_left _ _ hz
  · rw [map_one, one_mul, sq, ← mul_sub]; exact Ideal.mul_mem_right _ _ hz

lemma J1_le_P2 : OMA.S_mo_408182.familyIdeal₁ (1 : k) ≤ P2 := by
  rw [OMA.S_mo_408182.familyIdeal₁, Ideal.span_le]
  have hy : (X 1 : MvPolynomial (Fin 4) k) ∈ P2 := Ideal.subset_span (by simp)
  have hzw : (X 2 - X 3 : MvPolynomial (Fin 4) k) ∈ P2 := Ideal.subset_span (by simp)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact Ideal.mul_mem_left _ _ hy
  · rw [map_one, one_mul, ← mul_sub]; exact Ideal.mul_mem_left _ _ hzw
  · exact Ideal.mul_mem_right _ _ hy
  · rw [map_one, one_mul, sq, ← mul_sub]; exact Ideal.mul_mem_left _ _ hzw

lemma J2_le_P1 : OMA.S_mo_408182.familyIdeal₂ (1 : k) ≤ P1 := by
  rw [OMA.S_mo_408182.familyIdeal₂, Ideal.span_le]
  have hx : (X 0 : MvPolynomial (Fin 4) k) ∈ P1 := Ideal.subset_span (by simp)
  have hz : (X 2 : MvPolynomial (Fin 4) k) ∈ P1 := Ideal.subset_span (by simp)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact Ideal.mul_mem_right _ _ hx
  · exact Ideal.mul_mem_right _ _ hx
  · exact Ideal.mul_mem_left _ _ hz
  · rw [map_one, one_mul, sq, ← mul_sub]; exact Ideal.mul_mem_right _ _ hz

lemma J2_le_P3 : OMA.S_mo_408182.familyIdeal₂ (1 : k) ≤ P3 := by
  rw [OMA.S_mo_408182.familyIdeal₂, Ideal.span_le]
  have hx : (X 0 : MvPolynomial (Fin 4) k) ∈ P3 := Ideal.subset_span (by simp)
  have hy : (X 1 : MvPolynomial (Fin 4) k) ∈ P3 := Ideal.subset_span (by simp)
  have hzw : (X 2 - X 3 : MvPolynomial (Fin 4) k) ∈ P3 := Ideal.subset_span (by simp)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact Ideal.mul_mem_right _ _ hx
  · exact Ideal.mul_mem_right _ _ hx
  · exact Ideal.mul_mem_right _ _ hy
  · rw [map_one, one_mul, sq, ← mul_sub]; exact Ideal.mul_mem_left _ _ hzw

lemma gens1 (p : Ideal (MvPolynomial (Fin 4) k)) (h : OMA.S_mo_408182.familyIdeal₁ (1 : k) ≤ p) :
    X 0 * X 1 ∈ p ∧ X 0 * (X 2 - X 3) ∈ p ∧ X 1 * X 2 ∈ p ∧ X 2 * (X 2 - X 3) ∈ p := by
  refine ⟨h (Ideal.subset_span (by simp)), ?_, h (Ideal.subset_span (by simp)), ?_⟩
  · have := h (Ideal.subset_span (show X 0 * X 2 - C 1 * (X 0 * X 3) ∈ _ by simp))
    rwa [map_one, one_mul, ← mul_sub] at this
  · have := h (Ideal.subset_span (show X 2 ^ 2 - C 1 * (X 2 * X 3) ∈ _ by simp))
    rwa [map_one, one_mul, sq, ← mul_sub] at this

lemma gens2 (p : Ideal (MvPolynomial (Fin 4) k)) (h : OMA.S_mo_408182.familyIdeal₂ (1 : k) ≤ p) :
    X 0 * X 1 ∈ p ∧ X 0 * X 2 ∈ p ∧ X 1 * X 2 ∈ p ∧ X 2 * (X 2 - X 3) ∈ p := by
  refine ⟨h (Ideal.subset_span (by simp)), h (Ideal.subset_span (by simp)),
    h (Ideal.subset_span (by simp)), ?_⟩
  have := h (Ideal.subset_span (show X 2 ^ 2 - C 1 * (X 2 * X 3) ∈ _ by simp))
  rwa [map_one, one_mul, sq, ← mul_sub] at this

lemma P1_le (p : Ideal (MvPolynomial (Fin 4) k)) (hx : X 0 ∈ p) (hz : X 2 ∈ p) : P1 ≤ p := by
  rw [P1, Ideal.span_le]; intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl <;> assumption

lemma P2_le (p : Ideal (MvPolynomial (Fin 4) k)) (hy : X 1 ∈ p) (hz : X 2 - X 3 ∈ p) :
    P2 ≤ p := by
  rw [P2, Ideal.span_le]; intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl <;> assumption

lemma P3_le (p : Ideal (MvPolynomial (Fin 4) k)) (hx : X 0 ∈ p) (hy : X 1 ∈ p)
    (hz : X 2 - X 3 ∈ p) : P3 ≤ p := by
  rw [P3, Ideal.span_le]; intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl <;> assumption

lemma min1 : ∀ p ∈ (OMA.S_mo_408182.familyIdeal₁ (1 : k)).minimalPrimes,
    ringKrullDim (MvPolynomial (Fin 4) k ⧸ p) = 2 := by
  intro p hp
  have hpp : p.IsPrime := hp.1.1
  obtain ⟨h1, h2, h3, h4⟩ := gens1 p hp.1.2
  have hcase : P1 ≤ p ∨ P2 ≤ p := by
    rcases hpp.mem_or_mem h1 with hx | hy
    · rcases hpp.mem_or_mem h4 with hz | hzw
      · exact Or.inl (P1_le p hx hz)
      · rcases hpp.mem_or_mem h3 with hy | hz
        · exact Or.inr (P2_le p hy hzw)
        · exact Or.inl (P1_le p hx hz)
    · rcases hpp.mem_or_mem h2 with hx | hzw
      · rcases hpp.mem_or_mem h4 with hz | hzw
        · exact Or.inl (P1_le p hx hz)
        · exact Or.inr (P2_le p hy hzw)
      · exact Or.inr (P2_le p hy hzw)
  rcases hcase with h | h
  · have : p = P1 := le_antisymm (hp.2 ⟨P1_dp.2, J1_le_P1⟩ h) h
    rw [this]; exact P1_dp.1
  · have : p = P2 := le_antisymm (hp.2 ⟨P2_dp.2, J1_le_P2⟩ h) h
    rw [this]; exact P2_dp.1

lemma min2 : ∃ p₁ ∈ (OMA.S_mo_408182.familyIdeal₂ (1 : k)).minimalPrimes,
    ∃ p₂ ∈ (OMA.S_mo_408182.familyIdeal₂ (1 : k)).minimalPrimes,
      ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₁) = 2 ∧
      ringKrullDim (MvPolynomial (Fin 4) k ⧸ p₂) = 1 := by
  refine ⟨P1, ⟨⟨P1_dp.2, J2_le_P1⟩, ?_⟩, P3, ⟨⟨P3_dp.2, J2_le_P3⟩, ?_⟩, P1_dp.1, P3_dp.1⟩
  · rintro q ⟨hq, hJq⟩ hle
    obtain ⟨h1, h2, h3, h4⟩ := gens2 q hJq
    have hy : (X 1 : MvPolynomial (Fin 4) k) ∉ P1 := by
      rw [← P1_ker, RingHom.mem_ker]; simp [φ1]
    have hzw : (X 2 - X 3 : MvPolynomial (Fin 4) k) ∉ P1 := by
      rw [← P1_ker, RingHom.mem_ker]; simp [φ1]
    have hx : X 0 ∈ q := (hq.mem_or_mem h1).resolve_right (fun h => hy (hle h))
    have hz : X 2 ∈ q := (hq.mem_or_mem h4).resolve_right (fun h => hzw (hle h))
    exact P1_le q hx hz
  · rintro q ⟨hq, hJq⟩ hle
    obtain ⟨h1, h2, h3, h4⟩ := gens2 q hJq
    have hz : (X 2 : MvPolynomial (Fin 4) k) ∉ P3 := by
      rw [← P3_ker, RingHom.mem_ker]; simp [φ3]
    have hx : X 0 ∈ q := (hq.mem_or_mem h2).resolve_right (fun h => hz (hle h))
    have hy : X 1 ∈ q := (hq.mem_or_mem h3).resolve_right (fun h => hz (hle h))
    have hzw : X 2 - X 3 ∈ q := (hq.mem_or_mem h4).resolve_left (fun h => hz (hle h))
    exact P3_le q hx hy hzw

lemma t0eq : OMA.S_mo_408182.familyIdeal₁ (0 : k) = OMA.S_mo_408182.familyIdeal₂ (0 : k) := by
  simp [OMA.S_mo_408182.familyIdeal₁, OMA.S_mo_408182.familyIdeal₂]

lemma nonred0 : ¬ IsReduced (MvPolynomial (Fin 4) k ⧸ OMA.S_mo_408182.familyIdeal₁ (0 : k)) := by
  intro h
  have hz2 : (X 2 ^ 2 : MvPolynomial (Fin 4) k) ∈ OMA.S_mo_408182.familyIdeal₁ (0 : k) := by
    have : (X 2 ^ 2 - C 0 * (X 2 * X 3) : MvPolynomial (Fin 4) k) ∈
        OMA.S_mo_408182.familyIdeal₁ (0 : k) := Ideal.subset_span (by simp)
    simpa using this
  have hnil : IsNilpotent (Ideal.Quotient.mk (OMA.S_mo_408182.familyIdeal₁ (0 : k)) (X 2)) :=
    ⟨2, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hz2⟩
  have h0 := h.eq_zero _ hnil
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  have hV : (X 2 : MvPolynomial (Fin 4) k) ∈ restrictSupport k Std := by
    have : (X 2 : MvPolynomial (Fin 4) k) = monomial (ex 0 0 1 0) 1 := by
      rw [mon_eq]; simp
    rw [this]
    exact restrictSupport_mono k (StdD_sub _) (mem_V_of _ _ _ (by unfold IsStd; simp) rfl)
  exact X_ne_zero (R := k) 2 ((D1 (0 : k)).inj Std subset_rfl _ hV h0)


lemma fin2_eq (u v u' v' : ℕ) :
    (Finsupp.single 0 u + Finsupp.single 1 v : Fin 2 →₀ ℕ) = Finsupp.single 0 u' + Finsupp.single 1 v'
      ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma phi1_X0 : φ1 (X 0 : MvPolynomial (Fin 4) k) = 0 := by simp [φ1]
lemma phi1_X1 : φ1 (X 1 : MvPolynomial (Fin 4) k) = X 0 := by simp [φ1]
lemma phi1_X2 : φ1 (X 2 : MvPolynomial (Fin 4) k) = 0 := by simp [φ1]
lemma phi1_X3 : φ1 (X 3 : MvPolynomial (Fin 4) k) = X 1 := by simp [φ1]
lemma phi2_X0 : φ2 (X 0 : MvPolynomial (Fin 4) k) = X 0 := by simp [φ2]
lemma phi2_X1 : φ2 (X 1 : MvPolynomial (Fin 4) k) = 0 := by simp [φ2]
lemma phi2_X2 : φ2 (X 2 : MvPolynomial (Fin 4) k) = X 1 := by simp [φ2]
lemma phi2_X3 : φ2 (X 3 : MvPolynomial (Fin 4) k) = X 1 := by simp [φ2]

lemma phi1_mon (a b c e : ℕ) : φ1 (monomial (ex a b c e) (1 : k)) =
    if a = 0 ∧ c = 0 then monomial (Finsupp.single 0 b + Finsupp.single 1 e) 1 else 0 := by
  rw [mon_eq]
  simp only [map_mul, map_pow, map_one, one_mul, phi1_X0, phi1_X1, phi1_X2, phi1_X3]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp only [pow_zero, one_mul, mul_one, X_pow_eq_monomial, monomial_mul]
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · have hc : c ≠ 0 := fun hc => h ⟨ha, hc⟩
      simp [zero_pow hc]
    · simp [zero_pow ha.ne']

lemma phi2_mon (a b c e : ℕ) : φ2 (monomial (ex a b c e) (1 : k)) =
    if b = 0 then monomial (Finsupp.single 0 a + Finsupp.single 1 (c + e)) 1 else 0 := by
  rw [mon_eq]
  simp only [map_mul, map_pow, map_one, one_mul, phi2_X0, phi2_X1, phi2_X2, phi2_X3]
  split_ifs with h
  · subst h
    simp only [pow_zero, mul_one, X_pow_eq_monomial, monomial_mul]
    congr 1
    rw [Finsupp.single_add]
    abel
  · simp [zero_pow h]

lemma L_eval (L : MvPolynomial (Fin 4) k →ₗ[k] k) (g : MvPolynomial (Fin 4) k) :
    L g = ∑ m ∈ g.support, coeff m g * L (monomial m 1) := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [show monomial m (coeff m g) = coeff m g • monomial m (1 : k) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

lemma red_core (g : MvPolynomial (Fin 4) k) (hg : g ∈ restrictSupport k Std)
    (h1 : φ1 g = 0) (h2 : φ2 g = 0) : g = 0 := by
  have hstd : ∀ m ∈ g.support, IsStd m := fun m hm => hg hm
  -- step A
  have hA : ∀ b e, coeff (ex 0 b 0 e) g = 0 := by
    intro b e
    let L := (lcoeff k (Finsupp.single 0 b + Finsupp.single 1 e)) ∘ₗ φ1.toLinearMap
    have hL : L g = 0 := by simp [L, h1]
    rw [L_eval, Finset.sum_eq_single (ex 0 b 0 e)] at hL
    · simpa [L, phi1_mon] using hL
    · intro m hm hne
      have hs := hstd m hm
      rw [← ex_eta m] at hne ⊢
      simp only [L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, phi1_mon]
      split_ifs with hh
      · rw [lcoeff_apply, coeff_monomial, if_neg, mul_zero]
        rw [fin2_eq]
        rintro ⟨h1', h2'⟩
        apply hne
        rw [hh.1, hh.2, h1', h2']
      · simp
    · intro hm
      rw [notMem_support_iff.1 hm, zero_mul]
  -- step B
  have hB : ∀ a e, coeff (ex (a + 1) 0 0 e) g = 0 := by
    intro a e
    let L := (lcoeff k (Finsupp.single 0 (a + 1) + Finsupp.single 1 e)) ∘ₗ φ2.toLinearMap
    have hL : L g = 0 := by simp [L, h2]
    rw [L_eval, Finset.sum_eq_single (ex (a + 1) 0 0 e)] at hL
    · simpa [L, phi2_mon] using hL
    · intro m hm hne
      have hs := hstd m hm
      unfold IsStd at hs
      rw [← ex_eta m] at hne ⊢
      simp only [L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, phi2_mon]
      split_ifs with hh
      · rw [lcoeff_apply, coeff_monomial, if_neg, mul_zero]
        rw [fin2_eq]
        rintro ⟨h1', h2'⟩
        apply hne
        have hc : m 2 = 0 := by omega
        rw [hh, h1', hc]
        congr 1; omega
      · simp
    · intro hm
      rw [notMem_support_iff.1 hm, zero_mul]
  -- step C
  have hC : ∀ e, coeff (ex 0 0 1 e) g = 0 := by
    intro e
    let L := (lcoeff k (Finsupp.single 0 0 + Finsupp.single 1 (e + 1))) ∘ₗ φ2.toLinearMap
    have hL : L g = 0 := by simp [L, h2]
    rw [L_eval, Finset.sum_eq_add (ex 0 0 1 e) (ex 0 0 0 (e + 1))] at hL
    · have hA' := hA 0 (e + 1)
      simp only [L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, phi2_mon] at hL
      simp [hA'] at hL
      exact hL (add_comm _ _)
    · intro h
      have := DFunLike.congr_fun h 2
      simp at this
    · intro m hm hne
      have hs := hstd m hm
      unfold IsStd at hs
      rw [← ex_eta m] at hne ⊢
      simp only [L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, phi2_mon]
      split_ifs with hh
      · rw [lcoeff_apply, coeff_monomial, if_neg, mul_zero]
        rw [fin2_eq]
        rintro ⟨h1', h2'⟩
        rcases Nat.eq_zero_or_pos (m 2) with hc | hc
        · apply hne.2
          rw [hh, ← h1', hc]
          congr 1 <;> omega
        · apply hne.1
          have hc1 : m 2 = 1 := by omega
          rw [hh, ← h1', hc1]
          congr 1 <;> omega
      · simp
    · intro hm
      rw [notMem_support_iff.1 hm, zero_mul]
    · intro hm
      rw [notMem_support_iff.1 hm, zero_mul]
  ext m
  rw [coeff_zero]
  by_contra hne
  have hs := hstd m (mem_support_iff.2 hne)
  unfold IsStd at hs
  apply hne
  rw [← ex_eta m]
  rcases hs with ⟨hc, ha | hb⟩ | ⟨hc, ha, hb⟩
  · rw [hc, ha]; exact hA _ _
  · rcases Nat.eq_zero_or_pos (m 0) with ha | ha
    · rw [hc, ha]; exact hA _ _
    · obtain ⟨a', ha'⟩ : ∃ a', m 0 = a' + 1 := ⟨m 0 - 1, by omega⟩
      rw [hc, hb, ha']; exact hB _ _
  · rw [hc, ha, hb]; exact hC _

lemma red1 : IsReduced (MvPolynomial (Fin 4) k ⧸ OMA.S_mo_408182.familyIdeal₁ (1 : k)) := by
  have heq : OMA.S_mo_408182.familyIdeal₁ (1 : k) = P1 ⊓ P2 := by
    apply le_antisymm (le_inf J1_le_P1 J1_le_P2)
    intro f hf
    have hd := (D1 (1 : k)).diff f
    set g := (D1 (1 : k)).NF f
    have hg1 : g ∈ P1 := by
      have := P1.sub_mem hf.1 (J1_le_P1 hd); simpa using this
    have hg2 : g ∈ P2 := by
      have := P2.sub_mem hf.2 (J1_le_P2 hd); simpa using this
    have hg0 : g = 0 := red_core g ((D1 (1 : k)).allV f)
      (by rw [← RingHom.mem_ker, P1_ker]; exact hg1)
      (by rw [← RingHom.mem_ker, P2_ker]; exact hg2)
    rw [hg0, sub_zero] at hd
    exact hd
  rw [← Ideal.isRadical_iff_quotient_reduced, heq]
  exact P1_dp.2.isRadical.inf P2_dp.2.isRadical

end Final

end OMA.X321C

theorem OMA.solution : type_of% @OMA.S_mo_408182.main := by
  refine ⟨fun R A _ _ _ _ _ _ _ _ π hπ hm hred hq =>
    OMA.X321C.part1 R A π hπ hm hred hq, ?_⟩
  intro k _
  refine ⟨(OMA.X321C.D1 (Polynomial.X : Polynomial k)).flat,
    (OMA.X321C.D2 (Polynomial.X : Polynomial k)).flat,
    fun d hd => ⟨⟨OMA.X321C.sliceFin (OMA.X321C.D1 (Polynomial.X : Polynomial k)) d hd⟩,
      ⟨OMA.X321C.sliceFin (OMA.X321C.D2 (Polynomial.X : Polynomial k)) d hd⟩⟩,
    OMA.X321C.t0eq, OMA.X321C.nonred0, OMA.X321C.red1, OMA.X321C.min1, OMA.X321C.min2⟩
