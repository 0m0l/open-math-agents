import OMAStatements.S_mo_180069
import Mathlib

/-! W107: (F1) the maximal ideal of Z_p[[T]] (finitely many variables) is described coefficientwise:
m^N = {h | coeff α h ∈ (p)^(N - |α|)}; hence Z_p[[T]] is m-adically complete. -/

namespace OMA.W107

open MvPowerSeries IsLocalRing Finsupp

variable {p : ℕ} [Fact p.Prime] {σ : Type*}

/-- coefficientwise ideal. -/
noncomputable def S (p : ℕ) [Fact p.Prime] (σ : Type*) (N : ℕ) : Ideal (MvPowerSeries σ ℤ_[p]) where
  carrier := {h | ∀ α : σ →₀ ℕ, coeff α h ∈ (maximalIdeal ℤ_[p]) ^ (N - degree α)}
  add_mem' := fun ha hb α => by rw [map_add]; exact add_mem (ha α) (hb α)
  zero_mem' := fun α => by simp
  smul_mem' := fun c h hh α => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : degree x.2 ≤ degree α := by rw [← hx, map_add]; lia
    exact Ideal.pow_le_pow_right (by lia) (hh x.2)

theorem mem_S {N : ℕ} {h : MvPowerSeries σ ℤ_[p]} :
    h ∈ S p σ N ↔ ∀ α : σ →₀ ℕ, coeff α h ∈ (maximalIdeal ℤ_[p]) ^ (N - degree α) := Iff.rfl

theorem S_zero : S p σ 0 = ⊤ := by
  ext h; simp [mem_S]

theorem S_mul (a b : ℕ) : S p σ a * S p σ b ≤ S p σ (a + b) := by
  classical
  rw [Ideal.mul_le]
  intro x hx y hy α
  rw [coeff_mul]
  refine Ideal.sum_mem _ fun z hz => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  have hd : degree z.1 + degree z.2 = degree α := by rw [← hz, map_add]
  have := Ideal.mul_mem_mul (hx z.1) (hy z.2)
  rw [← pow_add] at this
  exact Ideal.pow_le_pow_right (by lia) this

theorem mem_maximalIdeal_iff [Finite σ] {h : MvPowerSeries σ ℤ_[p]} :
    h ∈ maximalIdeal (MvPowerSeries σ ℤ_[p]) ↔ constantCoeff h ∈ maximalIdeal ℤ_[p] := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]

theorem maximalIdeal_le_S [Finite σ] : maximalIdeal (MvPowerSeries σ ℤ_[p]) ≤ S p σ 1 := by
  intro h hh α
  by_cases hα : α = 0
  · subst hα; simpa [coeff_zero_eq_constantCoeff_apply] using mem_maximalIdeal_iff.mp hh
  · have : degree α ≠ 0 := by rwa [Ne, degree_eq_zero_iff]
    rw [show 1 - degree α = 0 by lia, pow_zero, Ideal.one_eq_top]; trivial

theorem pow_le_S [Finite σ] (N : ℕ) : maximalIdeal (MvPowerSeries σ ℤ_[p]) ^ N ≤ S p σ N := by
  induction N with
  | zero => simp [S_zero]
  | succ n ih => rw [pow_succ]; exact (Ideal.mul_mono ih maximalIdeal_le_S).trans (S_mul n 1)


theorem p_mem [Finite σ] : (MvPowerSeries.C (p : ℤ_[p]) : MvPowerSeries σ ℤ_[p]) ∈
    maximalIdeal (MvPowerSeries σ ℤ_[p]) := by
  rw [mem_maximalIdeal_iff, constantCoeff_C, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

theorem X_mem [Finite σ] (i : σ) : (X i : MvPowerSeries σ ℤ_[p]) ∈
    maximalIdeal (MvPowerSeries σ ℤ_[p]) := by
  rw [mem_maximalIdeal_iff, constantCoeff_X]; exact Ideal.zero_mem _

theorem monomial_one_mem [Finite σ] (α : σ →₀ ℕ) :
    (monomial α (1 : ℤ_[p]) : MvPowerSeries σ ℤ_[p]) ∈
      maximalIdeal (MvPowerSeries σ ℤ_[p]) ^ degree α := by
  induction α using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [← mul_one (1 : ℤ_[p]), ← monomial_mul_monomial, ← X_pow_eq, map_add, degree_single,
      pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (X_mem a) b) ih

theorem monomial_mem [Finite σ] (N : ℕ) (α : σ →₀ ℕ) (c : ℤ_[p])
    (hc : c ∈ maximalIdeal ℤ_[p] ^ (N - degree α)) :
    (monomial α c : MvPowerSeries σ ℤ_[p]) ∈ maximalIdeal (MvPowerSeries σ ℤ_[p]) ^ N := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc
  obtain ⟨c', rfl⟩ := hc
  have : (monomial α ((p : ℤ_[p]) ^ (N - degree α) * c') : MvPowerSeries σ ℤ_[p]) =
      (MvPowerSeries.C (p : ℤ_[p])) ^ (N - degree α) * (MvPowerSeries.C c' * monomial α 1) := by
    rw [← map_pow, ← mul_assoc, ← map_mul, ← monomial_zero_eq_C_apply, monomial_mul_monomial,
      zero_add, mul_one]
  rw [this]
  refine Ideal.pow_le_pow_right (show N ≤ N - degree α + degree α by lia) ?_
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow p_mem _) (Ideal.mul_mem_left _ _ (monomial_one_mem α))

theorem tail_mem [Finite σ] (N : ℕ) (t : MvPowerSeries σ ℤ_[p])
    (ht : ∀ α, degree α < N → coeff α t = 0) :
    t ∈ maximalIdeal (MvPowerSeries σ ℤ_[p]) ^ N := by
  classical
  set P := MvPolynomial σ ℤ_[p]
  set I := MvPolynomial.idealOfVars σ ℤ_[p]
  set e := toAdicCompletionAlgEquiv σ ℤ_[p]
  have h0 : truncTotal N t = 0 := by
    ext α
    rw [coeff_truncTotal_eq_ite]
    split_ifs with h
    · simp [ht α h]
    · simp
  have h1 : e t ∈ (I ^ N • ⊤ : Submodule P (AdicCompletion I P)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg σ ℤ_[p]),
      LinearMap.mem_ker, AdicCompletion.eval_apply, toAdicCompletionAlgEquiv_apply]
    show ((toAdicCompletion σ ℤ_[p]) t).val N = 0
    rw [toAdicCompletion_apply_eq_mk_truncTotal, h0]; rfl
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at h1
  have h2 := Ideal.mem_map_of_mem (e.symm : AdicCompletion I P →+* MvPowerSeries σ ℤ_[p]) h1
  rw [Ideal.map_map] at h2
  have h3 : ((e.symm : AdicCompletion I P →+* MvPowerSeries σ ℤ_[p])).comp
      (algebraMap P (AdicCompletion I P)) = algebraMap P (MvPowerSeries σ ℤ_[p]) := by
    exact RingHom.ext fun x => e.symm.commutes x
  rw [show (e.symm : AdicCompletion I P →+* MvPowerSeries σ ℤ_[p]) (e t) = t from e.symm_apply_apply t,
    h3, Ideal.map_pow] at h2
  refine Ideal.pow_right_mono ?_ N h2
  rw [Ideal.map_le_iff_le_comap]; unfold I MvPolynomial.idealOfVars; rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_comap]
  have hX : algebraMap P (MvPowerSeries σ ℤ_[p]) (MvPolynomial.X i) = X i := by
    rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id]
    exact MvPolynomial.coe_X i
  rw [hX]; exact X_mem (p := p) i

theorem S_le_pow [Finite σ] (N : ℕ) : S p σ N ≤ maximalIdeal (MvPowerSeries σ ℤ_[p]) ^ N := by
  classical
  intro h hh
  set q := truncTotal N h
  have hsplit : h = (q : MvPowerSeries σ ℤ_[p]) + (h - q) := by ring
  rw [hsplit]
  refine add_mem ?_ (tail_mem N _ fun α hα => ?_)
  · have hs := map_sum (MvPolynomial.coeToMvPowerSeries.ringHom :
        MvPolynomial σ ℤ_[p] →+* MvPowerSeries σ ℤ_[p])
      (fun α => MvPolynomial.monomial α (q.coeff α)) q.support
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← q.as_sum] at hs
    rw [hs]
    refine Ideal.sum_mem _ fun α _ => ?_
    rw [MvPolynomial.coe_monomial]
    apply monomial_mem
    rw [coeff_truncTotal_eq_ite]
    split_ifs
    · exact hh α
    · exact Ideal.zero_mem _
  · rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hα, sub_self]

theorem S_eq_pow [Finite σ] (N : ℕ) : S p σ N = maximalIdeal (MvPowerSeries σ ℤ_[p]) ^ N :=
  le_antisymm (S_le_pow N) (pow_le_S N)


theorem smod_iff [Finite σ] (x y : MvPowerSeries σ ℤ_[p]) (n : ℕ) :
    x ≡ y [SMOD (maximalIdeal (MvPowerSeries σ ℤ_[p]) ^ n • ⊤ :
      Submodule (MvPowerSeries σ ℤ_[p]) (MvPowerSeries σ ℤ_[p]))] ↔ x - y ∈ S p σ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← S_eq_pow]

/-- (F1) Z_p[[T]] is complete for its maximal ideal. -/
instance isAdicComplete [Finite σ] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ ℤ_[p])) (MvPowerSeries σ ℤ_[p]) where
  toIsHausdorff := inferInstance
  prec' := fun f hf => by
    have key : ∀ α : σ →₀ ℕ, ∃ L : ℤ_[p],
        ∀ k, coeff α (f (k + degree α)) - L ∈ maximalIdeal ℤ_[p] ^ k := by
      intro α
      obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal ℤ_[p]) (M := ℤ_[p]) inferInstance
        (f := fun k => coeff α (f (k + degree α))) (fun {a b} hab => by
          rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
          have := (smod_iff _ _ _).mp (hf (show a + degree α ≤ b + degree α by lia)) α
          simpa using this)
      exact ⟨L, fun k => by have := hL k; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this⟩
    choose L hL using key
    obtain ⟨L', hL'⟩ : ∃ L' : MvPowerSeries σ ℤ_[p], ∀ α, coeff α L' = L α := ⟨L, fun _ => rfl⟩
    refine ⟨L', fun n => (smod_iff _ _ _).mpr fun α => ?_⟩
    rw [map_sub, hL']
    by_cases h : degree α ≤ n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + degree α := ⟨n - degree α, by lia⟩
      simpa using hL α k
    · rw [show n - degree α = 0 by lia, pow_zero, Ideal.one_eq_top]; trivial

example (d : ℕ) : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin d) ℤ_[p]))
    (MvPowerSeries (Fin d) ℤ_[p]) := inferInstance

end OMA.W107

/-! W107 (Uc): over a complete local UFD `A`, an irreducible power series whose reduction
mod the maximal ideal is nonzero is prime in `A⟦X⟧` (Weierstrass preparation + Gauss). -/

namespace OMA.W107

open IsLocalRing Polynomial

variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [IsLocalRing A]

/-- a factor of a distinguished polynomial whose constant coefficient is a unit is a unit. -/
theorem isUnit_of_dvd_distinguished {f a b : A[X]} (hf : f.IsDistinguishedAt (maximalIdeal A))
    (hab : f = a * b) (ha : IsUnit (a.coeff 0)) : IsUnit a := by
  set m := maximalIdeal A
  have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hab]; exact hf.monic
  have hlu : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one _ hlead
  have hmap := hf.map_eq_X_pow
  have hdvd : a.map (Ideal.Quotient.mk m) ∣ X ^ f.natDegree :=
    ⟨b.map (Ideal.Quotient.mk m), by rw [← hmap, hab, Polynomial.map_mul]⟩
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow (Polynomial.prime_X) _).mp hdvd
  have h0 : (a.map (Ideal.Quotient.mk m)).coeff 0 ≠ 0 := by
    rw [coeff_map, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun h => (mem_maximalIdeal _).mp h ha
  have hi0 : i = 0 := by
    by_contra hne
    obtain ⟨u, hu⟩ := hi
    apply h0
    have : a.map (Ideal.Quotient.mk m) = X ^ i * ((u⁻¹ : (A ⧸ m)[X]ˣ) : (A ⧸ m)[X]) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this, coeff_X_pow_mul', if_neg (by omega)]
  subst hi0
  have hdeg0 : (a.map (Ideal.Quotient.mk m)).natDegree = 0 := by
    obtain ⟨u, hu⟩ := hi
    have : a.map (Ideal.Quotient.mk m) = ((u⁻¹ : (A ⧸ m)[X]ˣ) : (A ⧸ m)[X]) := by
      rw [← mul_one (a.map (Ideal.Quotient.mk m)), ← Units.mul_inv u, ← mul_assoc, hu, pow_zero,
        one_mul]
    rw [this]; exact natDegree_eq_zero_of_isUnit (Units.isUnit _)
  have hlm : Ideal.Quotient.mk m a.leadingCoeff ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact fun h => (mem_maximalIdeal _).mp h hlu
  rw [natDegree_map_of_leadingCoeff_ne_zero _ hlm] at hdeg0
  rw [eq_C_of_natDegree_eq_zero hdeg0]
  exact ha.map C

theorem prime_of_map_residue_ne_zero [IsAdicComplete (maximalIdeal A) A] {g : PowerSeries A}
    (hg : Irreducible g) (hres : g.map (residue A) ≠ 0) : Prime g := by
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hres
  have hassoc : Associated (f : PowerSeries A) g := ⟨H.isUnit.unit, H.eq_mul.symm⟩
  have hfirr : Irreducible (f : PowerSeries A) := hassoc.symm.irreducible hg
  have hfirr' : Irreducible f := by
    refine ⟨fun hu => hfirr.not_isUnit (hu.map (Polynomial.coeToPowerSeries.ringHom)), ?_⟩
    intro a b hab
    have hab' : (f : PowerSeries A) = (a : PowerSeries A) * b := by
      rw [hab, Polynomial.coe_mul]
    rcases hfirr.isUnit_or_isUnit hab' with ha | hb
    · left
      refine isUnit_of_dvd_distinguished H.isDistinguishedAt hab ?_
      have := (PowerSeries.isUnit_iff_constantCoeff).mp ha
      simpa [Polynomial.constantCoeff_coe] using this
    · right
      refine isUnit_of_dvd_distinguished H.isDistinguishedAt (by rw [hab, mul_comm]) ?_
      have := (PowerSeries.isUnit_iff_constantCoeff).mp hb
      simpa [Polynomial.constantCoeff_coe] using this
  have hfp : Prime f := hfirr'.prime
  have hspan : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hfp.ne_zero).mpr hfp
  have e := H.algEquivQuotient
  have : IsDomain (A[X] ⧸ Ideal.span {f}) := Ideal.Quotient.isDomain _
  have : IsDomain (PowerSeries A ⧸ Ideal.span {g}) :=
    MulEquiv.isDomain (A[X] ⧸ Ideal.span {f}) e.symm.toMulEquiv
  have hg0 : g ≠ 0 := hg.ne_zero
  exact (Ideal.span_singleton_prime hg0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp inferInstance)

end OMA.W107

/-! W107 (Ue, part 1): a nonzero power series G in k+1 variables has
G(t, t^(B+1), t^((B+1)^2), ...) ≠ 0 for a suitable B (reverse-lex-minimal support monomial). -/

namespace OMA.W107

open MvPowerSeries

/-- weight Σ a_i (B+1)^i. -/
def wt (B : ℕ) {m : ℕ} (a : Fin m → ℕ) : ℕ := ∑ i, a i * (B + 1) ^ (i : ℕ)

theorem wt_succ (B : ℕ) {m : ℕ} (a : Fin (m + 1) → ℕ) :
    wt B a = wt B (Fin.init a) + a (Fin.last m) * (B + 1) ^ m := by
  simp [wt, Fin.sum_univ_castSucc, Fin.init]

theorem wt_lt (B : ℕ) : ∀ {m : ℕ} (b : Fin m → ℕ), (∀ i, b i ≤ B) → wt B b < (B + 1) ^ m
  | 0, b, _ => by simp [wt]
  | m + 1, b, hb => by
    rw [wt_succ]
    have h1 := wt_lt B (Fin.init b) (fun i => hb _)
    have h2 : b (Fin.last m) * (B + 1) ^ m ≤ B * (B + 1) ^ m :=
      Nat.mul_le_mul_right _ (hb _)
    rw [pow_succ]
    nlinarith

theorem core : ∀ (m : ℕ) (S : Set (Fin m → ℕ)), S.Nonempty →
    ∃ b ∈ S, ∀ B, (∀ i, b i ≤ B) → ∀ a ∈ S, a ≠ b → wt B b < wt B a
  | 0, S, ⟨b, hb⟩ => ⟨b, hb, fun B _ a _ hab => absurd (funext fun i => i.elim0) hab⟩
  | m + 1, S, hS => by
    classical
    have hex : ∃ c, ∃ a ∈ S, a (Fin.last m) = c := by
      obtain ⟨a, ha⟩ := hS; exact ⟨_, a, ha, rfl⟩
    set c := Nat.find hex with hc
    obtain ⟨a0, ha0, ha0c⟩ := Nat.find_spec hex
    rw [← hc] at ha0c
    set S' : Set (Fin m → ℕ) := {a' | Fin.snoc a' c ∈ S} with hS'
    have hS'ne : S'.Nonempty := ⟨Fin.init a0, by
      show Fin.snoc (Fin.init a0) c ∈ S
      rw [← ha0c, Fin.snoc_init_self]; exact ha0⟩
    obtain ⟨b', hb'S, hb'⟩ := core m S' hS'ne
    refine ⟨Fin.snoc b' c, hb'S, fun B hB a haS hab => ?_⟩
    have hBb' : ∀ i, b' i ≤ B := fun i => by
      have := hB (Fin.castSucc i); simpa using this
    have hcB : c ≤ B := by have := hB (Fin.last m); simpa using this
    rw [wt_succ, wt_succ]
    simp only [Fin.init_snoc, Fin.snoc_last]
    by_cases hac : a (Fin.last m) = c
    · have hinit : Fin.init a ∈ S' := by
        show Fin.snoc (Fin.init a) c ∈ S
        rw [← hac, Fin.snoc_init_self]; exact haS
      have hne : Fin.init a ≠ b' := by
        intro h; apply hab; rw [← h, ← hac, Fin.snoc_init_self]
      have := hb' B hBb' _ hinit hne
      rw [hac]; omega
    · have hge : c ≤ a (Fin.last m) := Nat.find_min' hex ⟨a, haS, rfl⟩
      have hgt : c + 1 ≤ a (Fin.last m) := by omega
      have h1 := wt_lt B b' hBb'
      have h2 : (c + 1) * (B + 1) ^ m ≤ a (Fin.last m) * (B + 1) ^ m :=
        Nat.mul_le_mul_right _ hgt
      nlinarith


theorem coeff_subst_pow {F : Type*} [CommRing F] {n : ℕ} (W : Fin n → ℕ) (hW : ∀ s, 0 < W s)
    (G : MvPowerSeries (Fin n) F) (N : ℕ) :
    coeff (Finsupp.single () N) (subst (fun s => (X () : MvPowerSeries Unit F) ^ W s) G) =
      finsum (fun d : Fin n →₀ ℕ => coeff d G •
        (if N = d.sum (fun s e => e * W s) then (1 : F) else 0)) := by
  have ha : HasSubst (fun s => (X () : MvPowerSeries Unit F) ^ W s) :=
    hasSubst_of_constantCoeff_zero fun s => by
      rw [map_pow, constantCoeff_X, zero_pow (hW s).ne']
  rw [coeff_subst ha]
  congr 1; funext d; congr 1
  have : (d.prod fun s e => ((X () : MvPowerSeries Unit F) ^ W s) ^ e) =
      X () ^ (d.sum fun s e => e * W s) := by
    unfold Finsupp.prod Finsupp.sum
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    simp_rw [mul_comm]
  rw [this, coeff_X_pow]
  simp only [(Finsupp.single_injective ()).eq_iff]

theorem sum_eq_wt {n : ℕ} (B : ℕ) (d : Fin n →₀ ℕ) :
    d.sum (fun s e => e * (B + 1) ^ (s : ℕ)) = wt B (⇑d) := by
  rw [Finsupp.sum_fintype _ _ (fun i => zero_mul _)]; rfl

/-- some coefficient of G(t^(B+1)^0, t^(B+1)^1, ...) is nonzero. -/
theorem exists_coeff_subst_ne_zero {F : Type*} [CommRing F] {n : ℕ}
    (G : MvPowerSeries (Fin n) F) (hG : G ≠ 0) :
    ∃ B N : ℕ, coeff (Finsupp.single () N)
      (subst (fun s : Fin n => (X () : MvPowerSeries Unit F) ^ ((B + 1) ^ (s : ℕ))) G) ≠ 0 := by
  classical
  set S : Set (Fin n → ℕ) := {a | coeff (Finsupp.equivFunOnFinite.symm a) G ≠ 0}
  have hSne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at h
    apply hG; ext d
    have := h (⇑d)
    simp only [S, Set.mem_ofPred_eq, not_not] at this
    simpa using this
  obtain ⟨b, hbS, hb⟩ := core n S hSne
  set B := ∑ i, b i
  have hBb : ∀ i, b i ≤ B := fun i => Finset.single_le_sum (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)
  refine ⟨B, wt B b, ?_⟩
  rw [coeff_subst_pow _ (fun s => pow_pos (Nat.succ_pos _) _)]
  set db := Finsupp.equivFunOnFinite.symm b
  rw [finsum_eq_single _ db]
  · rw [sum_eq_wt, show (⇑db : Fin n → ℕ) = b from Finsupp.equivFunOnFinite.apply_symm_apply b,
      if_pos rfl, smul_eq_mul, mul_one]
    exact hbS
  · intro d hd
    by_cases hc : coeff d G = 0
    · rw [hc, zero_smul]
    · have hdS : (⇑d : Fin n → ℕ) ∈ S := by
        simp only [S, Set.mem_ofPred_eq]; simpa using hc
      have hne : (⇑d : Fin n → ℕ) ≠ b := by
        intro h; apply hd; simp only [db, ← h]; exact (Finsupp.equivFunOnFinite.symm_apply_apply d).symm
      have := hb B hBb _ hdS hne
      rw [sum_eq_wt, if_neg (by omega), smul_zero]


section Auto
variable {R : Type*} [CommRing R] {k : ℕ}

noncomputable def aF (R : Type*) [CommRing R] (k B : ℕ) : Fin (k + 1) → MvPowerSeries (Fin (k + 1)) R :=
  fun s => if s = 0 then X 0 else X s + X 0 ^ ((B + 1) ^ (s : ℕ))

noncomputable def bF (R : Type*) [CommRing R] (k B : ℕ) : Fin (k + 1) → MvPowerSeries (Fin (k + 1)) R :=
  fun s => if s = 0 then X 0 else X s - X 0 ^ ((B + 1) ^ (s : ℕ))

theorem hasSubst_aF (B : ℕ) : HasSubst (aF R k B) :=
  hasSubst_of_constantCoeff_zero fun s => by
    unfold aF; split_ifs <;> simp [zero_pow (pow_pos (Nat.succ_pos B) _).ne']

theorem hasSubst_bF (B : ℕ) : HasSubst (bF R k B) :=
  hasSubst_of_constantCoeff_zero fun s => by
    unfold bF; split_ifs <;> simp [zero_pow (pow_pos (Nat.succ_pos B) _).ne']

theorem subst_bF_aF (B : ℕ) (f : MvPowerSeries (Fin (k + 1)) R) :
    subst (bF R k B) (subst (aF R k B) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_aF B) (hasSubst_bF B)]
  have : (fun s => subst (bF R k B) (aF R k B s)) = X := by
    funext s
    rw [← coe_substAlgHom (hasSubst_bF B)]
    unfold aF
    split_ifs with h
    · rw [substAlgHom_X, bF, if_pos rfl, h]
    · rw [map_add, map_pow, substAlgHom_X, substAlgHom_X, bF, bF, if_neg h, if_pos rfl]; ring
  rw [this, subst_self]; rfl

theorem subst_aF_bF (B : ℕ) (f : MvPowerSeries (Fin (k + 1)) R) :
    subst (aF R k B) (subst (bF R k B) f) = f := by
  rw [subst_comp_subst_apply (hasSubst_bF B) (hasSubst_aF B)]
  have : (fun s => subst (aF R k B) (bF R k B s)) = X := by
    funext s
    rw [← coe_substAlgHom (hasSubst_aF B)]
    unfold bF
    split_ifs with h
    · rw [substAlgHom_X, aF, if_pos rfl, h]
    · rw [map_sub, map_pow, substAlgHom_X, substAlgHom_X, aF, aF, if_neg h, if_pos rfl]; ring
  rw [this, subst_self]; rfl

/-- the change of variables T_s ↦ T_s + T_0^((B+1)^s). -/
noncomputable def phiEquiv (R : Type*) [CommRing R] (k B : ℕ) :
    MvPowerSeries (Fin (k + 1)) R ≃* MvPowerSeries (Fin (k + 1)) R where
  toFun := subst (aF R k B)
  invFun := subst (bF R k B)
  left_inv := subst_bF_aF B
  right_inv := subst_aF_bF B
  map_mul' := subst_mul (hasSubst_aF B)

/-- specialisation T_0 ↦ t, T_s ↦ 0. -/
noncomputable def eF (R : Type*) [CommRing R] (k : ℕ) : Fin (k + 1) → MvPowerSeries Unit R :=
  fun s => if s = 0 then X () else 0

theorem hasSubst_eF : HasSubst (eF R k) :=
  hasSubst_of_constantCoeff_zero fun s => by unfold eF; split_ifs <;> simp

theorem coeff_subst_eF (P : MvPowerSeries (Fin (k + 1)) R) (N : ℕ) :
    coeff (Finsupp.single () N) (subst (eF R k) P) = coeff (Finsupp.single 0 N) P := by
  classical
  rw [coeff_subst hasSubst_eF, finsum_eq_single _ (Finsupp.single 0 N)]
  · rw [Finsupp.prod_single_index (by simp), eF, if_pos rfl, coeff_X_pow, if_pos rfl, smul_eq_mul,
      mul_one]
  · intro d hd
    have hprod : coeff (Finsupp.single () N) (d.prod fun s e => eF R k s ^ e) = 0 := by
      by_cases hs : ∃ s ∈ d.support, s ≠ 0
      · obtain ⟨s, hs, hs0⟩ := hs
        rw [Finsupp.prod, Finset.prod_eq_zero hs (by
          rw [eF, if_neg hs0, zero_pow (Finsupp.mem_support_iff.mp hs)]), map_zero]
      · push Not at hs
        have hd0 : d = Finsupp.single 0 (d 0) := by
          ext s
          by_cases h : s = 0
          · subst h; simp
          · rw [Finsupp.single_apply, if_neg (fun h' => h h'.symm)]
            by_contra hne
            exact h (hs s (Finsupp.mem_support_iff.mpr hne))
        rw [hd0, Finsupp.prod_single_index (by simp), eF, if_pos rfl, coeff_X_pow,
          if_neg]
        intro h
        apply hd
        rw [hd0, (Finsupp.single_injective ()).eq_iff.mp h]
    rw [hprod, smul_zero]

theorem subst_eF_aF (B : ℕ) (P : MvPowerSeries (Fin (k + 1)) R) :
    subst (eF R k) (subst (aF R k B) P) =
      subst (fun s : Fin (k + 1) => (X () : MvPowerSeries Unit R) ^ ((B + 1) ^ (s : ℕ))) P := by
  rw [subst_comp_subst_apply (hasSubst_aF B) hasSubst_eF]
  congr 1
  funext s
  rw [← coe_substAlgHom hasSubst_eF]
  unfold aF
  split_ifs with h
  · rw [substAlgHom_X, eF, if_pos rfl, h]; simp
  · rw [map_add, map_pow, substAlgHom_X, substAlgHom_X, eF, eF, if_neg h, if_pos rfl, zero_add]

theorem map_aF {S : Type*} [CommRing S] (φ : R →+* S) (B : ℕ) (s : Fin (k + 1)) :
    MvPowerSeries.map φ (aF R k B s) = aF S k B s := by
  unfold aF; split_ifs <;> simp

end Auto

end OMA.W107

namespace OMA.W107
open MvPowerSeries IsLocalRing

variable {p : ℕ} [Fact p.Prime]

/-- (Ue) if g is not divisible by p, some change of variables makes it regular in T_0 in the
sense required by Weierstrass preparation over A = Z_p[[T_1..T_k]]. -/
theorem exists_auto_residue {k : ℕ} (g : MvPowerSeries (Fin (k + 1)) ℤ_[p])
    (hg : MvPowerSeries.map (PadicInt.toZMod (p := p)) g ≠ 0) :
    ∃ φ : MvPowerSeries (Fin (k + 1)) ℤ_[p] ≃* MvPowerSeries (Fin (k + 1)) ℤ_[p],
      (finSuccEquiv ℤ_[p] k (φ g)).map (residue (MvPowerSeries (Fin k) ℤ_[p])) ≠ 0 := by
  obtain ⟨B, N, hN⟩ := exists_coeff_subst_ne_zero _ hg
  refine ⟨phiEquiv ℤ_[p] k B, fun h0 => hN ?_⟩
  have := congrArg (PowerSeries.coeff N) h0
  rw [PowerSeries.coeff_map, map_zero, residue_eq_zero_iff, mem_maximalIdeal_iff,
    ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_finSuccEquiv,
    Finsupp.cons_zero_eq_single_zero, ← PadicInt.ker_toZMod, RingHom.mem_ker] at this
  rw [← subst_eF_aF, coeff_subst_eF]
  have hmap : MvPowerSeries.map (PadicInt.toZMod (p := p)) (subst (aF ℤ_[p] k B) g) =
      subst (aF (ZMod p) k B) (MvPowerSeries.map (PadicInt.toZMod (p := p)) g) := by
    rw [map_subst (hasSubst_aF B)]
    congr 1; funext s; exact map_aF _ B s
  rw [← hmap, coeff_map]
  exact this

end OMA.W107

namespace OMA.W107
open MvPowerSeries IsLocalRing

variable {p : ℕ} [Fact p.Prime]

instance isDomain_mvps (σ : Type*) : IsDomain (MvPowerSeries σ ℤ_[p]) :=
  NoZeroDivisors.to_isDomain _

theorem C_p_dvd_iff {σ : Type*} (h : MvPowerSeries σ ℤ_[p]) :
    (MvPowerSeries.C (p : ℤ_[p])) ∣ h ↔ MvPowerSeries.map (PadicInt.toZMod (p := p)) h = 0 := by
  constructor
  · rintro ⟨h', rfl⟩
    rw [map_mul, map_C, map_natCast, ZMod.natCast_self, map_zero, zero_mul]
  · intro h0
    have hc : ∀ α, ∃ c : ℤ_[p], coeff α h = (p : ℤ_[p]) * c := by
      intro α
      have := congrArg (coeff α) h0
      rw [coeff_map, map_zero, ← RingHom.mem_ker, PadicInt.ker_toZMod,
        PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
      exact this
    choose c hc using hc
    obtain ⟨h', hh'⟩ : ∃ h' : MvPowerSeries σ ℤ_[p], ∀ α, coeff α h' = c α := ⟨c, fun _ => rfl⟩
    refine ⟨h', ?_⟩
    ext α
    rw [coeff_C_mul, hh', hc]

theorem prime_C_p {σ : Type*} [Finite σ] : Prime (MvPowerSeries.C (p : ℤ_[p]) : MvPowerSeries σ ℤ_[p]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg constantCoeff h
    rw [constantCoeff_C, map_zero] at this
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
  · intro h
    exact (mem_maximalIdeal _).mp p_mem h
  · intro a b hab
    rw [C_p_dvd_iff, map_mul] at hab
    rw [C_p_dvd_iff, C_p_dvd_iff]
    exact mul_eq_zero.mp hab

/-- (U0) Z_p[[T_1..T_k]] : every irreducible is prime. -/
theorem prime_of_irreducible : ∀ (k : ℕ) (g : MvPowerSeries (Fin k) ℤ_[p]), Irreducible g → Prime g
  | 0, g, hg => by
    let e := (isEmptyEquiv (σ := Fin 0) (R := ℤ_[p]))
    rw [← MulEquiv.prime_iff e]
    rw [← MulEquiv.irreducible_iff e] at hg
    exact hg.prime
  | k + 1, g, hg => by
    have IH := prime_of_irreducible k
    have : UniqueFactorizationMonoid (MvPowerSeries (Fin k) ℤ_[p]) :=
      { irreducible_iff_prime := fun {a} => ⟨IH a, Prime.irreducible⟩ }
    by_cases hp : MvPowerSeries.map (PadicInt.toZMod (p := p)) g = 0
    · obtain ⟨h, rfl⟩ := (C_p_dvd_iff g).mpr hp
      have hpr : Prime (MvPowerSeries.C (p : ℤ_[p]) : MvPowerSeries (Fin (k + 1)) ℤ_[p]) := prime_C_p
      rcases hg.isUnit_or_isUnit rfl with hu | hu
      · exact absurd hu hpr.not_isUnit
      · exact Associated.prime ⟨hu.unit, rfl⟩ hpr
    · obtain ⟨φ, hφ⟩ := exists_auto_residue g hp
      have h1 : Irreducible (finSuccEquiv ℤ_[p] k (φ g)) := by
        rw [MulEquiv.irreducible_iff, MulEquiv.irreducible_iff]; exact hg
      have h2 := prime_of_map_residue_ne_zero h1 hφ
      rwa [MulEquiv.prime_iff, MulEquiv.prime_iff] at h2

end OMA.W107


/-! W107 (NZ): X^e + Q (Q with coefficients in q ⊆ Jacobson) is a nonzerodivisor modulo J'⟦X⟧. -/

namespace OMA.W107

open PowerSeries

variable {A : Type*} [CommRing A]

theorem coeff_mem_of_mul [IsNoetherianRing A] (q J : Ideal A) (hq : q ≤ Ideal.jacobson ⊥)
    (e : ℕ) (Q : PowerSeries A) (hQ : ∀ n, coeff n Q ∈ q) (f : PowerSeries A)
    (hf : ∀ n, coeff n ((X ^ e + Q) * f) ∈ J) : ∀ n, coeff n f ∈ J := by
  have step : ∀ N n, coeff n f ∈ J ⊔ q ^ N := by
    intro N
    induction N with
    | zero => intro n; simp
    | succ N ih =>
      intro n
      have h1 := hf (n + e)
      rw [add_mul, map_add, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel] at h1
      have h2 : coeff (n + e) (Q * f) ∈ J ⊔ q ^ (N + 1) := by
        rw [coeff_mul]
        refine Ideal.sum_mem _ fun ab _ => ?_
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (ih ab.2)
        rw [← huv, mul_add]
        refine add_mem (le_sup_left (a := J) (Ideal.mul_mem_left _ _ hu))
          (le_sup_right (a := J) ?_)
        rw [pow_succ']
        exact Ideal.mul_mem_mul (hQ ab.1) hv
      have : coeff n f = (coeff n f + coeff (n + e) (Q * f)) - coeff (n + e) (Q * f) := by ring
      rw [this]
      exact sub_mem (le_sup_left (a := J) h1) h2
  intro n
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := A ⧸ J) q hq
  have hmem : (Ideal.Quotient.mk J (coeff n f) : A ⧸ J) ∈
      (⨅ i : ℕ, q ^ i • ⊤ : Submodule A (A ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (step i n)
    rw [← huv, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]
    have : (Ideal.Quotient.mk J v : A ⧸ J) = v • (1 : A ⧸ J) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hv Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

/-- for a finitely generated ideal, `J.map C` = series with all coefficients in J. -/
theorem mem_map_C_iff_of_fg (J : Ideal A) (hJ : J.FG) (f : PowerSeries A) :
    f ∈ J.map (C (R := A)) ↔ ∀ n, coeff n f ∈ J := by
  classical
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨a, ha, rfl⟩ n
      rw [coeff_C]; split_ifs
      · exact ha
      · exact J.zero_mem
    · intro n; simp
    · intro u v _ _ hu hv n; rw [map_add]; exact add_mem (hu n) (hv n)
    · intro a u _ hu n
      rw [smul_eq_mul, coeff_mul]
      exact Ideal.sum_mem _ fun ab _ => Ideal.mul_mem_left _ _ (hu ab.2)
  · intro hf
    obtain ⟨s, rfl⟩ := hJ
    have hc : ∀ n, ∃ c : A → A, ∑ g ∈ s, c g * g = coeff n f := by
      intro n
      obtain ⟨c, hc⟩ := (Submodule.mem_span_finset).mp (hf n)
      exact ⟨c, by simpa [smul_eq_mul] using hc.2⟩
    choose c hc using hc
    have : f = ∑ g ∈ s, C g * PowerSeries.mk (fun n => c n g) := by
      ext n
      rw [map_sum, ← hc n]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [coeff_C_mul, coeff_mk, mul_comm]
    rw [this]
    refine Ideal.sum_mem _ fun g hg => Ideal.mul_mem_right _ _ ?_
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span hg)

end OMA.W107

namespace OMA.W107
open MvPowerSeries IsLocalRing

variable {p : ℕ} [Fact p.Prime]

/-- `f` does not involve the variable `i`. -/
def Free {σ R : Type*} [CommRing R] (i : σ) (f : MvPowerSeries σ R) : Prop :=
  ∀ α : σ →₀ ℕ, α i ≠ 0 → coeff α f = 0

/-- distinguished polynomial over Z_p. -/
def Dist (P : Polynomial ℤ_[p]) : Prop :=
  P.Monic ∧ ∀ n < P.natDegree, P.coeff n ∈ maximalIdeal ℤ_[p]

theorem embDomain_swap_swap {k : ℕ} (i : Fin (k + 1)) (γ : Fin (k + 1) →₀ ℕ) :
    Finsupp.embDomain (Equiv.swap 0 i).toEmbedding
      (Finsupp.embDomain (Equiv.swap 0 i).toEmbedding γ) = γ := by
  ext j
  have : j = (Equiv.swap 0 i) ((Equiv.swap 0 i) j) := by simp
  conv_lhs => rw [this]
  rw [show (Equiv.swap 0 i) ((Equiv.swap 0 i) j) = (Equiv.swap 0 i).toEmbedding
    ((Equiv.swap 0 i).toEmbedding j) from rfl, Finsupp.embDomain_apply_self,
    Finsupp.embDomain_apply_self]

/-- (NZ) a distinguished polynomial in T_i is a nonzerodivisor modulo an ideal generated by
series not involving T_i. -/
theorem nz_mv {k : ℕ} (i : Fin (k + 1)) (S : Finset (MvPowerSeries (Fin (k + 1)) ℤ_[p]))
    (hS : ∀ s ∈ S, Free i s) (P : Polynomial ℤ_[p]) (hP : Dist P)
    (f : MvPowerSeries (Fin (k + 1)) ℤ_[p])
    (hf : P.eval₂ MvPowerSeries.C (X i) * f ∈ Ideal.span (S : Set _)) :
    f ∈ Ideal.span (S : Set (MvPowerSeries (Fin (k + 1)) ℤ_[p])) := by
  classical
  set σ := Equiv.swap (0 : Fin (k + 1)) i
  set e : MvPowerSeries (Fin (k + 1)) ℤ_[p] ≃+* PowerSeries (MvPowerSeries (Fin k) ℤ_[p]) :=
    ((renameEquiv ℤ_[p] σ).trans (finSuccEquiv ℤ_[p] k)).toRingEquiv
  have he : ∀ q, e q = finSuccEquiv ℤ_[p] k (rename σ q) := fun q => rfl
  -- free elements become constants
  have hfree : ∀ s, Free i s → e s = PowerSeries.C (PowerSeries.coeff 0 (e s)) := by
    intro s hs
    ext n x
    rw [PowerSeries.coeff_C]
    split_ifs with hn
    · subst hn; rfl
    · rw [he, coeff_coeff_finSuccEquiv, map_zero]
      rw [← embDomain_swap_swap i (Finsupp.cons n x)]
      rw [show (rename σ : MvPowerSeries (Fin (k + 1)) ℤ_[p] → _) = rename σ.toEmbedding from rfl,
        coeff_embDomain_rename]
      apply hs
      have h := Finsupp.embDomain_apply_self σ.toEmbedding (Finsupp.cons n x) 0
      have hσ0 : σ.toEmbedding 0 = i := Equiv.swap_apply_left 0 i
      rw [hσ0] at h
      rw [h, Finsupp.cons_zero]
      exact hn
  set S' : Finset (MvPowerSeries (Fin k) ℤ_[p]) := S.image fun s => PowerSeries.coeff 0 (e s)
  set J' := Ideal.span (S' : Set (MvPowerSeries (Fin k) ℤ_[p]))
  have hJ'fg : J'.FG := ⟨S', rfl⟩
  have hmap : (Ideal.span (S : Set (MvPowerSeries (Fin (k + 1)) ℤ_[p]))).map (e : _ →+* _) =
      J'.map (PowerSeries.C) := by
    rw [Ideal.map_span, Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, Finset.mem_coe, S', Finset.coe_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, (hfree s (hS s hs)).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, hfree s (hS s hs)⟩
  have hmem : ∀ g, g ∈ Ideal.span (S : Set (MvPowerSeries (Fin (k + 1)) ℤ_[p])) ↔
      e g ∈ J'.map (PowerSeries.C) := by
    intro g
    rw [← hmap, Ideal.map_comap_of_equiv, Ideal.mem_comap]
    simp
  -- the image of the distinguished polynomial
  have hx : e (P.eval₂ MvPowerSeries.C (X i)) =
      ((P.map (MvPowerSeries.C (σ := Fin k) (R := ℤ_[p])) : Polynomial _) : PowerSeries _) := by
    rw [show e (P.eval₂ MvPowerSeries.C (X i)) = (e : _ →+* _) (P.eval₂ MvPowerSeries.C (X i))
      from rfl, Polynomial.hom_eval₂, ← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_map]
    congr 1
    · ext r
      simp [he]
    · show e (X i) = PowerSeries.X
      rw [he, rename_X, show σ i = 0 from Equiv.swap_apply_right 0 i, finSuccEquiv_X_zero]
  set q : Ideal (MvPowerSeries (Fin k) ℤ_[p]) := maximalIdeal _
  have hq : q ≤ Ideal.jacobson ⊥ := maximalIdeal_le_jacobson _
  set Q : PowerSeries (MvPowerSeries (Fin k) ℤ_[p]) :=
    ((P.map (MvPowerSeries.C (σ := Fin k) (R := ℤ_[p])) : Polynomial _) : PowerSeries _) -
      PowerSeries.X ^ P.natDegree
  have hQ : ∀ n, PowerSeries.coeff n Q ∈ q := by
    intro n
    rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_map, PowerSeries.coeff_X_pow]
    rw [mem_maximalIdeal_iff, map_sub, constantCoeff_C]
    split_ifs with hn
    · subst hn
      rw [hP.1.coeff_natDegree, map_one, sub_self]; exact Ideal.zero_mem _
    · rw [map_zero, sub_zero]
      rcases lt_or_gt_of_ne hn with h | h
      · exact hP.2 n h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact Ideal.zero_mem _
  have hxQ : e (P.eval₂ MvPowerSeries.C (X i)) = PowerSeries.X ^ P.natDegree + Q := by
    rw [hx]; ring
  rw [hmem] at hf ⊢
  rw [map_mul, hxQ, mem_map_C_iff_of_fg J' hJ'fg] at hf
  rw [mem_map_C_iff_of_fg J' hJ'fg]
  exact coeff_mem_of_mul q J' hq _ Q hQ (e f) hf

end OMA.W107

/-! W107 (G): counting lower bound |R/(J + I^j + y)| ≥ |R/(J + I + y)|^S(j) for a good
sequence x (colon conditions + torsion-freeness at the end). Pure commutative algebra. -/

namespace OMA.W107

open Ideal

variable {R : Type*} [CommRing R]

/-- goodness of a sequence x modulo J. -/
def Good : (k : ℕ) → Ideal R → (Fin k → R) → Prop
  | 0, J, _ => ∀ c : ℕ, c ≠ 0 → ∀ b : R, (c : R) * b ∈ J → b ∈ J
  | k + 1, J, x => (∀ (j : ℕ) (b : R), x 0 * b ∈ J ⊔ span (Set.range x) ^ (j + 1) →
        b ∈ J ⊔ span (Set.range x) ^ j) ∧
      Good k (J ⊔ span {x 0}) (fun i => x i.succ)

/-- number of monomials of degree < j in k variables. -/
def Sm (k j : ℕ) : ℕ := ∑ i ∈ Finset.range j, Nat.multichoose k i

theorem Sm_succ_eq (k j : ℕ) : Sm k (j + 1) = Nat.multichoose (k + 1) j := by
  induction j with
  | zero => simp [Sm]
  | succ j ih =>
    rw [Sm, Finset.sum_range_succ, ← Sm, ih, add_comm, ← Nat.multichoose_succ_succ]

theorem Sm_succ_succ (k j : ℕ) : Sm (k + 1) (j + 1) = Sm (k + 1) j + Sm k (j + 1) := by
  rw [Sm, Finset.sum_range_succ, ← Sm, Sm_succ_eq]

theorem Sm_zero_succ (j : ℕ) : Sm 0 (j + 1) = 1 := by
  rw [Sm_succ_eq]; simp

theorem sup_pow_le (A B : Ideal R) (n : ℕ) : (A ⊔ B) ^ n ≤ A ⊔ B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.mul_le]
    intro u hu v hv
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.mem_sup.mp hv
    have e : (u1 + u2) * (v1 + v2) = (u1 * (v1 + v2) + u2 * v1) + u2 * v2 := by ring
    rw [e]
    refine add_mem (le_sup_left (a := A) (add_mem (Ideal.mul_mem_right _ _ hu1)
      (Ideal.mul_mem_left _ u2 hv1)))
      (le_sup_right (a := A) (Ideal.mul_mem_mul hu2 hv2))

theorem span_range_fin_succ {k : ℕ} (x : Fin (k + 1) → R) :
    span (Set.range x) = span {x 0} ⊔ span (Set.range fun i : Fin k => x i.succ) := by
  rw [← Ideal.span_union]
  congr 1
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => left; rfl
    | succ i => right; exact ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

theorem card_quot_top : Nat.card (R ⧸ (⊤ : Ideal R)) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

theorem mul_mem_sup_pow {J I : Ideal R} {a c : R} (ha : a ∈ I) (j : ℕ) (hc : c ∈ J ⊔ I ^ j) :
    a * c ∈ J ⊔ I ^ (j + 1) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hc
  rw [mul_add]
  refine add_mem (Ideal.mul_mem_left _ _ (le_sup_left (a := J) hu)) ?_
  apply le_sup_right (a := J)
  rw [pow_succ']
  exact Ideal.mul_mem_mul ha hv

theorem main_G : ∀ (k : ℕ) (J : Ideal R) (x : Fin k → R), Good k J x → ∀ y : R,
    Finite (R ⧸ (J ⊔ span (Set.range x) ⊔ span {y})) → ∀ j : ℕ,
    (∀ b, y * b ∈ J ⊔ span (Set.range x) ^ j → b ∈ J ⊔ span (Set.range x) ^ j) ∧
    Nat.card (R ⧸ (J ⊔ span (Set.range x) ⊔ span {y})) ^ Sm k j ≤
      Nat.card (R ⧸ (J ⊔ span (Set.range x) ^ j ⊔ span {y}))
  | 0, J, x, hG, y, hfin, j => by
    have hx : span (Set.range x) = ⊥ := by
      rw [Set.range_eq_empty, Ideal.span_empty]
    rw [hx] at hfin ⊢
    cases j with
    | zero => simp [Sm]
    | succ j =>
      rw [Sm_zero_succ, pow_one, Ideal.bot_pow (Nat.succ_ne_zero j)]
      refine ⟨fun b hb => ?_, le_rfl⟩
      set c := Nat.card (R ⧸ (J ⊔ ⊥ ⊔ span {y}))
      have hc0 : c ≠ 0 := Nat.card_pos.ne'
      have hcmem : (c : R) ∈ J ⊔ ⊥ ⊔ span {y} := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
        exact card_nsmul_eq_zero'
      rw [sup_bot_eq] at hcmem hb ⊢
      obtain ⟨t, ht, s, hs, hts⟩ := Submodule.mem_sup.mp hcmem
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hs
      apply hG c hc0 b
      have e : (c : R) * b = t * b + z * (y * b) := by rw [← hts]; ring
      rw [e]
      exact add_mem (Ideal.mul_mem_right _ _ ht) (Ideal.mul_mem_left _ _ hb)
  | k + 1, J, x, hG, y, hfin, j => by
    obtain ⟨hcol, hG'⟩ := hG
    set a := x 0
    set x' : Fin k → R := fun i => x i.succ
    set I := span (Set.range x)
    set I' := span (Set.range x')
    set J' := J ⊔ span {a}
    have hI : I = span {a} ⊔ I' := span_range_fin_succ x
    have haI : a ∈ I := Ideal.subset_span ⟨0, rfl⟩
    have hkey : ∀ n, J ⊔ I ^ n ⊔ span {a} = J' ⊔ I' ^ n := by
      intro n
      have h1 : I ^ n ≤ span {a} ⊔ I' ^ n := hI ▸ sup_pow_le _ _ n
      have h2 : I' ^ n ≤ I ^ n := Ideal.pow_right_mono (hI ▸ le_sup_right) n
      apply le_antisymm
      · refine sup_le (sup_le ?_ ?_) ?_
        · exact le_sup_left.trans le_sup_left
        · refine h1.trans (sup_le ?_ le_sup_right)
          exact le_sup_right.trans le_sup_left
        · exact le_sup_right.trans le_sup_left
      · refine sup_le (sup_le ?_ ?_) ?_
        · exact le_sup_left.trans le_sup_left
        · exact le_sup_right
        · exact h2.trans (le_sup_right.trans le_sup_left)
    have hJI : J' ⊔ I' = J ⊔ I := by
      rw [hI, ← sup_assoc]
    have hfin' : Finite (R ⧸ (J' ⊔ I' ⊔ span {y})) := by rwa [hJI]
    have IHk := main_G k J' x' hG' y hfin'
    rw [hJI] at IHk
    induction j with
    | zero => simp [Sm]
    | succ j ihj =>
      obtain ⟨inj_j, card_j⟩ := ihj
      obtain ⟨injk, cardk⟩ := IHk (j + 1)
      have inj : ∀ b, y * b ∈ J ⊔ I ^ (j + 1) → b ∈ J ⊔ I ^ (j + 1) := by
        intro b hb
        have hb' : y * b ∈ J' ⊔ I' ^ (j + 1) := by
          rw [← hkey]; exact le_sup_left (a := J ⊔ I ^ (j + 1)) hb
        have := injk b hb'
        rw [← hkey] at this
        obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp this
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hs
        have h1 : a * (y * c) ∈ J ⊔ I ^ (j + 1) := by
          have : a * (y * c) = y * (t + c * a) - y * t := by ring
          rw [this]
          exact sub_mem hb (Ideal.mul_mem_left _ _ ht)
        have h2 := inj_j c (hcol j _ h1)
        refine add_mem ht ?_
        rw [mul_comm]
        exact mul_mem_sup_pow haI j h2
      refine ⟨inj, ?_⟩
      set 𝔞 := J ⊔ I ^ (j + 1) ⊔ span {y}
      set 𝔟 := J ⊔ I ^ j ⊔ span {y}
      set 𝔠 := J' ⊔ I' ^ (j + 1) ⊔ span {y}
      have h𝔠 : 𝔠 = 𝔞 ⊔ span {a} := by
        simp only [𝔠, 𝔞, ← hkey]
        rw [sup_right_comm]
      have hle : 𝔞 ≤ 𝔠 := h𝔠 ▸ le_sup_left
      -- multiplication by a : R/𝔟 → R/𝔞
      have hmul : ∀ b ∈ 𝔟, a * b ∈ 𝔞 := by
        intro b hb
        obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp hb
        rw [mul_add]
        refine add_mem (le_sup_left (a := J ⊔ I ^ (j + 1)) (mul_mem_sup_pow haI j ht)) ?_
        exact Ideal.mul_mem_left _ _ (le_sup_right (a := J ⊔ I ^ (j + 1)) hs)
      let φ : R ⧸ 𝔟 →+ R ⧸ 𝔞 :=
        QuotientAddGroup.lift 𝔟.toAddSubgroup
          ((Ideal.Quotient.mk 𝔞).toAddMonoidHom.comp (AddMonoidHom.mulLeft a))
          (fun b hb => by
            simp only [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
              AddMonoidHom.coe_mulLeft, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmul b hb))
      have hφ : ∀ b : R, φ (Ideal.Quotient.mk 𝔟 b) = Ideal.Quotient.mk 𝔞 (a * b) := fun b => rfl
      have φinj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
        rw [hφ, Ideal.Quotient.eq_zero_iff_mem] at hu
        rw [Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨t, ht, s, hs, hts⟩ := Submodule.mem_sup.mp hu
        obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hs
        have hz : y * z ∈ J' ⊔ I' ^ (j + 1) := by
          rw [← hkey]
          have : y * z = a * b - t := by rw [← hts]; ring
          rw [this]
          refine sub_mem ?_ (le_sup_left (a := J ⊔ I ^ (j + 1)) ht)
          exact le_sup_right (a := J ⊔ I ^ (j + 1)) (Ideal.mul_mem_right _ _
            (Ideal.mem_span_singleton_self a))
        have hz2 := injk z hz
        rw [← hkey] at hz2
        obtain ⟨u, hu', v, hv, rfl⟩ := Submodule.mem_sup.mp hz2
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hv
        have h3 : a * (b - y * w) ∈ J ⊔ I ^ (j + 1) := by
          have : a * (b - y * w) = t + y * u := by
            linear_combination -hts
          rw [this]
          exact add_mem ht (Ideal.mul_mem_left _ _ hu')
        have h4 := hcol j _ h3
        have : b = (b - y * w) + w * y := by ring
        rw [this]
        refine add_mem (le_sup_left (a := J ⊔ I ^ j) h4) ?_
        exact le_sup_right (a := J ⊔ I ^ j) (Ideal.mul_mem_left _ _
          (Ideal.mem_span_singleton_self y))
      -- the projection R/𝔞 → R/𝔠
      let ψ : R ⧸ 𝔞 →+* R ⧸ 𝔠 := Ideal.Quotient.factor hle
      have ψsurj : Function.Surjective ψ := Ideal.Quotient.factor_surjective hle
      have hker : ψ.toAddMonoidHom.ker = φ.range := by
        ext u
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
        simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
        constructor
        · intro h
          have h' : r ∈ 𝔠 := by
            rw [← Ideal.Quotient.eq_zero_iff_mem]
            exact h
          rw [h𝔠] at h'
          obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp h'
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hs
          refine ⟨Ideal.Quotient.mk 𝔟 c, ?_⟩
          rw [hφ, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
          have : a * c - (t + c * a) = -t := by ring
          rw [this]; exact neg_mem ht
        · rintro ⟨v, hv⟩
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
          rw [hφ] at hv
          rw [← hv]
          show ψ (Ideal.Quotient.mk 𝔞 (a * b)) = 0
          rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, h𝔠]
          exact le_sup_right (a := 𝔞) (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a))
      have hcard : Nat.card (R ⧸ 𝔞) = Nat.card (R ⧸ 𝔠) * Nat.card (R ⧸ 𝔟) := by
        have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.toAddMonoidHom.ker
        have e2 : Nat.card ((R ⧸ 𝔞) ⧸ ψ.toAddMonoidHom.ker) = Nat.card (R ⧸ 𝔠) :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ.toAddMonoidHom
            ψsurj).toEquiv
        have e3 : Nat.card ψ.toAddMonoidHom.ker = Nat.card (R ⧸ 𝔟) := by
          rw [hker]; exact Nat.card_range_of_injective φinj
        rw [e1, e2, e3]
      rw [hcard, Sm_succ_succ, pow_add, mul_comm]
      exact Nat.mul_le_mul cardk card_j

end OMA.W107

namespace OMA.W107
open MvPowerSeries IsLocalRing
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

/-- the subring of series not involving T_i. -/
def freeSubring {d : ℕ} (i : Fin d) : Subring (MvPowerSeries (Fin d) ℤ_[p]) where
  carrier := {f | Free i f}
  mul_mem' := by
    classical
    intro f g hf hg α hα
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun βγ hβγ => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hβγ
    by_cases h : βγ.1 i = 0
    · rw [hg βγ.2 (by rw [← hβγ] at hα; simpa [h] using hα), mul_zero]
    · rw [hf βγ.1 h, zero_mul]
  one_mem' := fun α hα => by
    rw [coeff_one, if_neg]; rintro rfl; exact hα rfl
  add_mem' := fun hf hg α hα => by rw [map_add, hf α hα, hg α hα, add_zero]
  zero_mem' := fun α _ => by simp
  neg_mem' := fun hf α hα => by rw [map_neg, hf α hα, neg_zero]

theorem free_C {d : ℕ} (i : Fin d) (r : ℤ_[p]) : Free i (MvPowerSeries.C r : MvPowerSeries (Fin d) ℤ_[p]) := by
  intro α hα
  rw [coeff_C, if_neg]; rintro rfl; exact hα rfl

theorem free_X {d : ℕ} {i t : Fin d} (h : t ≠ i) : Free i (X t : MvPowerSeries (Fin d) ℤ_[p]) := by
  intro α hα
  rw [coeff_X, if_neg]; rintro rfl; exact hα (by simp [h])

theorem free_eval {d : ℕ} {i t : Fin d} (h : t ≠ i) (P : Polynomial ℤ_[p]) :
    Free i (P.eval₂ MvPowerSeries.C (X t) : MvPowerSeries (Fin d) ℤ_[p]) := by
  show _ ∈ freeSubring (p := p) i
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subring.sum_mem _ fun n _ => Subring.mul_mem _ (free_C i _) (Subring.pow_mem _ (free_X h) _)

theorem nz_gen {d : ℕ} (i : Fin d) (S : Set (MvPowerSeries (Fin d) ℤ_[p])) (hSf : S.Finite)
    (hS : ∀ s ∈ S, Free i s) (P : Polynomial ℤ_[p]) (hP : Dist P)
    (f : MvPowerSeries (Fin d) ℤ_[p])
    (hf : P.eval₂ MvPowerSeries.C (X i) * f ∈ Ideal.span S) : f ∈ Ideal.span S := by
  cases d with
  | zero => exact i.elim0
  | succ k =>
    rw [← hSf.coe_toFinset] at hf ⊢
    exact nz_mv i hSf.toFinset (fun s hs => hS s (hSf.mem_toFinset.mp hs)) P hP f hf

theorem sup_pow_succ_le {R : Type*} [CommRing R] (A B : Ideal R) (n : ℕ) :
    (A ⊔ B) ^ (n + 1) ≤ A * (A ⊔ B) ^ n ⊔ B ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (A ⊔ B) (n + 1)]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.mul_le]
    intro u hu v hv
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := Submodule.mem_sup.mp hv
    have e : (u1 + u2) * (v1 + v2) = (u1 * (v1 + v2) + v1 * u2) + u2 * v2 := by ring
    rw [e]
    refine add_mem (add_mem ?_ ?_) ?_
    · apply le_sup_left (a := A * (A ⊔ B) ^ (n + 1))
      rw [pow_succ, ← mul_assoc]
      exact Ideal.mul_mem_mul hu1 hv
    · apply le_sup_left (a := A * (A ⊔ B) ^ (n + 1))
      exact Ideal.mul_mem_mul hv1 (Ideal.pow_right_mono le_sup_right _ hu2)
    · apply le_sup_right (a := A * (A ⊔ B) ^ (n + 1))
      rw [pow_succ B (n + 1)]
      exact Ideal.mul_mem_mul hu2 hv2

theorem free_of_mem_pow {d : ℕ} (i : Fin d) (T : Set (MvPowerSeries (Fin d) ℤ_[p]))
    (hT : ∀ s ∈ T, Free i s) (n : ℕ) : ∀ s ∈ T ^ n, Free i s := by
  induction n with
  | zero => intro s hs; rw [pow_zero, Set.mem_one] at hs; subst hs; exact (freeSubring i).one_mem
  | succ n ih =>
    intro s hs
    rw [pow_succ] at hs
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    exact (freeSubring (p := p) i).mul_mem (ih a ha) (hT b hb)


theorem range_fin_succ {α : Type*} {k : ℕ} (x : Fin (k + 1) → α) :
    Set.range x = {x 0} ∪ Set.range (fun i : Fin k => x i.succ) := by
  ext z
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => left; rfl
    | succ i => right; exact ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

theorem finite_pow {M : Type*} [Monoid M] {T : Set M} (hT : T.Finite) (n : ℕ) :
    (T ^ n).Finite := by
  induction n with
  | zero => rw [pow_zero]; exact Set.finite_one
  | succ n ih => rw [pow_succ]; exact ih.mul hT

theorem torsion_p {d : ℕ} : ∀ (m : ℕ) (x : Fin m → MvPowerSeries (Fin d) ℤ_[p]) (v : Fin m → Fin d)
    (Pt : Fin m → Polynomial ℤ_[p]), Function.Injective v → (∀ t, Dist (Pt t)) →
    (∀ t, x t = (Pt t).eval₂ MvPowerSeries.C (X (v t))) →
    ∀ b, MvPowerSeries.C (p : ℤ_[p]) * b ∈ Ideal.span (Set.range x) → b ∈ Ideal.span (Set.range x)
  | 0, x, v, Pt, _, _, _, b, hb => by
    rw [Set.range_eq_empty, Ideal.span_empty, Ideal.mem_bot] at hb ⊢
    rcases mul_eq_zero.mp hb with h | h
    · exfalso
      have := congrArg (coeff 0) h
      rw [coeff_C, if_pos rfl, map_zero] at this
      exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
    · exact h
  | m + 1, x, v, Pt, hv, hP, hx, b, hb => by
    have IH := torsion_p m (fun t => x t.succ) (fun t => v t.succ) (fun t => Pt t.succ)
      (hv.comp (Fin.succ_injective _)) (fun t => hP _) (fun t => hx _)
    set K := Ideal.span (Set.range fun t : Fin m => x t.succ)
    rw [span_range_fin_succ] at hb ⊢
    obtain ⟨s, hs, κ, hκ, hsκ⟩ := Submodule.mem_sup.mp hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    have hS : (Set.range (fun t : Fin m => x t.succ) ∪ {MvPowerSeries.C (p : ℤ_[p])}).Finite :=
      (Set.finite_range _).union (Set.finite_singleton _)
    have hfree : ∀ s ∈ Set.range (fun t : Fin m => x t.succ) ∪ {MvPowerSeries.C (p : ℤ_[p])},
        Free (v 0) s := by
      rintro s (⟨t, rfl⟩ | hs)
      · show Free (v 0) (x t.succ)
        rw [hx]
        exact free_eval (fun h => Fin.succ_ne_zero t (hv h)) _
      · rw [Set.mem_singleton_iff] at hs; subst hs; exact free_C _ _
    have h1 : (Pt 0).eval₂ MvPowerSeries.C (X (v 0)) * c ∈
        Ideal.span (Set.range (fun t : Fin m => x t.succ) ∪ {MvPowerSeries.C (p : ℤ_[p])}) := by
      rw [← hx, Ideal.span_union]
      have : x 0 * c = MvPowerSeries.C (p : ℤ_[p]) * b - κ := by rw [← hsκ]; ring
      rw [this]
      exact sub_mem (le_sup_right (a := K) (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (le_sup_left (a := K) hκ)
    have h2 := nz_gen (v 0) _ hS hfree (Pt 0) (hP 0) c h1
    rw [Ideal.span_union] at h2
    obtain ⟨κ', hκ', s', hs', hκs'⟩ := Submodule.mem_sup.mp h2
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp hs'
    have h3 : MvPowerSeries.C (p : ℤ_[p]) * (b - c' * x 0) ∈ K := by
      have : MvPowerSeries.C (p : ℤ_[p]) * (b - c' * x 0) = κ' * x 0 + κ := by
        linear_combination -hsκ - (x 0) * hκs'
      rw [this]
      exact add_mem (Ideal.mul_mem_right _ _ hκ') hκ
    have h4 := IH _ h3
    have : b = c' * x 0 + (b - c' * x 0) := by ring
    rw [this]
    exact add_mem (le_sup_left (a := Ideal.span {x 0})
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))) (le_sup_right (a := Ideal.span {x 0}) h4)

theorem torsion_nat {d m : ℕ} (x : Fin m → MvPowerSeries (Fin d) ℤ_[p]) (v : Fin m → Fin d)
    (Pt : Fin m → Polynomial ℤ_[p]) (hv : Function.Injective v) (hP : ∀ t, Dist (Pt t))
    (hx : ∀ t, x t = (Pt t).eval₂ MvPowerSeries.C (X (v t))) (c : ℕ) (hc : c ≠ 0) (b : _)
    (hb : (c : MvPowerSeries (Fin d) ℤ_[p]) * b ∈ Ideal.span (Set.range x)) :
    b ∈ Ideal.span (Set.range x) := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc p (Fact.out : p.Prime).ne_one
  have hunit : IsUnit (u : ℤ_[p]) := by
    by_contra h
    have hm : (u : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := (mem_maximalIdeal _).mpr h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at hm
    exact hu hm
  have hpow : ∀ a : ℕ, ∀ y, MvPowerSeries.C (p : ℤ_[p]) ^ a * y ∈ Ideal.span (Set.range x) →
      y ∈ Ideal.span (Set.range x) := by
    intro a
    induction a with
    | zero => intro y hy; simpa using hy
    | succ a ih =>
      intro y hy
      rw [pow_succ, mul_assoc] at hy
      exact torsion_p m x v Pt hv hP hx _ (ih _ hy)
  have e : ((p ^ a * u : ℕ) : MvPowerSeries (Fin d) ℤ_[p]) * b =
      MvPowerSeries.C (p : ℤ_[p]) ^ a * (MvPowerSeries.C (u : ℤ_[p]) * b) := by
    rw [← map_natCast (MvPowerSeries.C (σ := Fin d) (R := ℤ_[p])), Nat.cast_mul, Nat.cast_pow,
      map_mul, map_pow]; ring
  rw [e] at hb
  have h1 := hpow a _ hb
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  have : b = MvPowerSeries.C w * (MvPowerSeries.C (u : ℤ_[p]) * b) := by
    rw [← mul_assoc, ← map_mul, hw, map_one, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ h1

theorem good_of {d : ℕ} : ∀ (k : ℕ) (S0 : Set (MvPowerSeries (Fin d) ℤ_[p]))
    (x : Fin k → MvPowerSeries (Fin d) ℤ_[p]) (v : Fin k → Fin d) (Pt : Fin k → Polynomial ℤ_[p]),
    S0.Finite → Function.Injective v → (∀ t, Dist (Pt t)) →
    (∀ t, x t = (Pt t).eval₂ MvPowerSeries.C (X (v t))) →
    (∀ s ∈ S0, ∀ t, Free (v t) s) →
    (∀ c : ℕ, c ≠ 0 → ∀ b, (c : MvPowerSeries (Fin d) ℤ_[p]) * b ∈ Ideal.span (S0 ∪ Set.range x) →
      b ∈ Ideal.span (S0 ∪ Set.range x)) →
    Good k (Ideal.span S0) x
  | 0, S0, x, v, Pt, _, _, _, _, _, htor => by
    intro c hc b hb
    have := htor c hc b
    rw [Set.range_eq_empty, Set.union_empty] at this
    exact this hb
  | k + 1, S0, x, v, Pt, hS0, hv, hP, hx, hfr, htor => by
    refine ⟨?_, ?_⟩
    · intro j b hb
      set I' := Ideal.span (Set.range fun t : Fin k => x t.succ)
      have hI : Ideal.span (Set.range x) = Ideal.span {x 0} ⊔ I' := span_range_fin_succ x
      rw [hI] at hb ⊢
      have hle := sup_pow_succ_le (Ideal.span {x 0}) I' j
      obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.mp hb
      obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Submodule.mem_sup.mp (hle hw)
      obtain ⟨c, hc, hcw⟩ := Ideal.mem_span_singleton_mul.mp hw1
      set T := S0 ∪ (Set.range fun t : Fin k => x t.succ) ^ (j + 1)
      have hTf : T.Finite := hS0.union (finite_pow (Set.toFinite (Set.range fun t : Fin k => x t.succ)) _)
      have hTfree : ∀ s ∈ T, Free (v 0) s := by
        rintro s (hs | hs)
        · exact hfr s hs 0
        · refine free_of_mem_pow (v 0) _ ?_ (j + 1) s hs
          rintro _ ⟨t, rfl⟩
          show Free (v 0) (x t.succ)
          rw [hx]
          exact free_eval (fun h => Fin.succ_ne_zero t (hv h)) _
      have hT : Ideal.span T = Ideal.span S0 ⊔ I' ^ (j + 1) := by
        rw [Ideal.span_union, Submodule.span_pow]
      have h1 : (Pt 0).eval₂ MvPowerSeries.C (X (v 0)) * (b - c) ∈ Ideal.span T := by
        rw [← hx, hT]
        have : x 0 * (b - c) = s + w2 := by linear_combination -hsw - hw12 - hcw
        rw [this]
        exact add_mem (le_sup_left (a := Ideal.span S0) hs) (le_sup_right (a := Ideal.span S0) hw2)
      have h2 := nz_gen (v 0) T hTf hTfree (Pt 0) (hP 0) (b - c) h1
      rw [hT] at h2
      have hle2 : Ideal.span S0 ⊔ I' ^ (j + 1) ≤ Ideal.span S0 ⊔ (Ideal.span {x 0} ⊔ I') ^ j :=
        sup_le_sup_left ((Ideal.pow_le_pow_right (Nat.le_succ j)).trans
          (Ideal.pow_right_mono le_sup_right j)) _
      have : b = (b - c) + c := by ring
      rw [this]
      exact add_mem (hle2 h2) (le_sup_right (a := Ideal.span S0) hc)
    · rw [← Ideal.span_union]
      refine good_of k (S0 ∪ {x 0}) _ (fun t => v t.succ) (fun t => Pt t.succ)
        (hS0.union (Set.finite_singleton _)) (hv.comp (Fin.succ_injective _)) (fun t => hP _)
        (fun t => hx _) ?_ ?_
      · rintro s (hs | hs) t
        · exact hfr s hs _
        · rw [Set.mem_singleton_iff] at hs; subst hs
          rw [hx]
          exact free_eval (fun h => Fin.succ_ne_zero t (hv h).symm) _
      · rw [Set.union_assoc, ← range_fin_succ x]
        exact htor

end OMA.W107

namespace OMA.W107
open MvPowerSeries IsLocalRing

variable {p : ℕ} [Fact p.Prime]

theorem eval_eq_toMv {d : ℕ} (F : Polynomial ℤ_[p]) (i : Fin d) :
    F.eval₂ MvPowerSeries.C (X i) =
      PowerSeries.toMvPowerSeries i (F : PowerSeries ℤ_[p]) := by
  rw [← Polynomial.eval₂_C_X_eq_coe]
  rw [show PowerSeries.toMvPowerSeries i (Polynomial.eval₂ PowerSeries.C PowerSeries.X F) =
    ((PowerSeries.toMvPowerSeries (σ := Fin d) i : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] _) :
      PowerSeries ℤ_[p] →+* _) (Polynomial.eval₂ PowerSeries.C PowerSeries.X F) from rfl,
    Polynomial.hom_eval₂]
  congr 1
  · ext r; simp
  · simp

theorem exists_dist {d : ℕ} (f : Polynomial ℤ_[p]) (hf : f.Monic) (i : Fin d) :
    ∃ P : Polynomial ℤ_[p], Dist P ∧ ∃ u : MvPowerSeries (Fin d) ℤ_[p], IsUnit u ∧
      f.eval₂ MvPowerSeries.C (X i) = P.eval₂ MvPowerSeries.C (X i) * u := by
  have hres : (f : PowerSeries ℤ_[p]).map (residue ℤ_[p]) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff f.natDegree) h
    rw [PowerSeries.coeff_map, Polynomial.coeff_coe, hf.coeff_natDegree, map_one, map_zero] at this
    exact one_ne_zero this
  obtain ⟨P, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hres
  refine ⟨P, ⟨H.isDistinguishedAt.monic, fun n hn => H.isDistinguishedAt.mem hn⟩,
    PowerSeries.toMvPowerSeries i h, H.isUnit.map _, ?_⟩
  rw [eval_eq_toMv, eval_eq_toMv, H.eq_mul, map_mul]

theorem Q_final (d : ℕ) (g : MvPowerSeries (Fin d) ℤ_[p]) (n : ℕ)
    (f : Fin d → Polynomial (PadicInt p)) (hmonic : ∀ i, (f i).Monic)
    (hfin : Finite ((MvPowerSeries (Fin d) ℤ_[p] ⧸ Ideal.span {g ^ n}) ⧸
      Ideal.span (Set.range fun i : Fin d =>
      Ideal.Quotient.mk (Ideal.span {g ^ n}) ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i))))) :
    ∀ j : ℕ, Nat.card ((MvPowerSeries (Fin d) ℤ_[p] ⧸ Ideal.span {g ^ n}) ⧸
      Ideal.span (Set.range fun i : Fin d =>
      Ideal.Quotient.mk (Ideal.span {g ^ n}) ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i)))) ^
        (∑ i ∈ Finset.range j, Nat.multichoose d i) ≤
      Nat.card ((MvPowerSeries (Fin d) ℤ_[p] ⧸ Ideal.span {g ^ n}) ⧸
      (Ideal.span (Set.range fun i : Fin d =>
      Ideal.Quotient.mk (Ideal.span {g ^ n}) ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i)))) ^ j) := by
  intro j
  set K : Ideal (MvPowerSeries (Fin d) ℤ_[p]) := Ideal.span {g ^ n}
  set π := Ideal.Quotient.mk K
  choose P hP u hu hfu using fun i => exists_dist (f i) (hmonic i) i
  set xf : Fin d → MvPowerSeries (Fin d) ℤ_[p] := fun i => (f i).eval₂ MvPowerSeries.C (X i)
  set xP : Fin d → MvPowerSeries (Fin d) ℤ_[p] := fun i => (P i).eval₂ MvPowerSeries.C (X i)
  have hspan : Ideal.span (Set.range xf) = Ideal.span (Set.range xP) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show xf i ∈ _
      rw [show xf i = xP i * u i from hfu i]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨w, hw⟩ := (hu i).exists_right_inv
      have : xP i = xf i * w := by
        rw [show xf i = xP i * u i from hfu i, mul_assoc, hw, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hIE : Ideal.span (Set.range fun i : Fin d => π (xf i)) =
      (Ideal.span (Set.range xP)).map π := by
    rw [← hspan, Ideal.map_span, ← Set.range_comp]; rfl
  have hcard : ∀ 𝔞 : Ideal (MvPowerSeries (Fin d) ℤ_[p]), Nat.card ((MvPowerSeries (Fin d) ℤ_[p] ⧸ K) ⧸ 𝔞.map π) = Nat.card (MvPowerSeries (Fin d) ℤ_[p] ⧸ (⊥ ⊔ 𝔞 ⊔ K)) := by
    intro 𝔞
    rw [Nat.card_congr (DoubleQuot.quotQuotEquivQuotSup K 𝔞).toEquiv, bot_sup_eq, sup_comm]
  show Nat.card ((MvPowerSeries (Fin d) ℤ_[p] ⧸ K) ⧸ Ideal.span (Set.range fun i : Fin d => π (xf i))) ^ _ ≤
    Nat.card ((MvPowerSeries (Fin d) ℤ_[p] ⧸ K) ⧸ (Ideal.span (Set.range fun i : Fin d => π (xf i))) ^ j)
  rw [hIE, ← Ideal.map_pow, hcard, hcard]
  have hgood : Good d (Ideal.span (∅ : Set (MvPowerSeries (Fin d) ℤ_[p]))) xP :=
    good_of d ∅ xP id P Set.finite_empty Function.injective_id hP (fun t => rfl)
      (fun s hs => hs.elim) (by
        intro c hc b hb
        rw [Set.empty_union] at hb ⊢
        exact torsion_nat xP id P Function.injective_id hP (fun t => rfl) c hc b hb)
  rw [Ideal.span_empty] at hgood
  have hfin' : Finite (MvPowerSeries (Fin d) ℤ_[p] ⧸ (⊥ ⊔ Ideal.span (Set.range xP) ⊔ K)) := by
    have := hfin
    rw [show (Set.range fun i : Fin d => Ideal.Quotient.mk (Ideal.span {g ^ n})
      ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i))) = Set.range fun i => π (xf i) from rfl,
      hIE] at this
    have h2 := Finite.of_equiv _ (DoubleQuot.quotQuotEquivQuotSup K (Ideal.span (Set.range xP))).toEquiv
    rwa [show ⊥ ⊔ Ideal.span (Set.range xP) ⊔ K = K ⊔ Ideal.span (Set.range xP) by
      rw [bot_sup_eq, sup_comm]]
  exact (main_G d ⊥ xP hgood (g ^ n) hfin' j).2

end OMA.W107

namespace OMA.Aux180069

/-- if N/IN is finite and I is finitely generated then N/I^k N is finite. -/
theorem finite_quot_pow {E : Type*} [CommRing E] [IsNoetherianRing E] (I : Ideal E)
    (N : Type*) [AddCommGroup N] [Module E N]
    (h1 : Finite (N ⧸ (I • (⊤ : Submodule E N)))) (k : ℕ) :
    Finite (N ⧸ ((I ^ k) • (⊤ : Submodule E N))) := by
  induction k with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    infer_instance
  | succ k ih =>
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (I ^ k) : (I ^ k).FG)
    set P := (I ^ k) • (⊤ : Submodule E N)
    set Q := (I ^ (k+1)) • (⊤ : Submodule E N)
    have hQP : Q ≤ P := Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ k)) le_rfl
    -- map (s → N/IN) → P/(Q ⊓ P)
    let F : (s → N ⧸ (I • (⊤ : Submodule E N))) → (P ⧸ Q.comap P.subtype) := fun v =>
      Submodule.Quotient.mk ⟨∑ j : s, (j : E) • Quotient.out (v j),
        Submodule.sum_mem _ (fun j _ => Submodule.smul_mem_smul (by
          rw [← hs]; exact Submodule.subset_span j.2) Submodule.mem_top)⟩
    have hF : Function.Surjective F := by
      intro z
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hrep : ∀ y ∈ P, ∃ w : s → N, y = ∑ j : s, (j : E) • w j := by
        intro y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro r hr n _
          rw [← hs, Submodule.mem_span_finset] at hr
          obtain ⟨c, -, hc⟩ := hr
          refine ⟨fun j => c j • n, ?_⟩
          rw [← hc, Finset.sum_smul, ← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [smul_smul, smul_eq_mul, mul_comm]
        · rintro a b ⟨wa, rfl⟩ ⟨wb, rfl⟩
          exact ⟨wa + wb, by simp [smul_add, Finset.sum_add_distrib]⟩
      obtain ⟨w, hw⟩ := hrep x hx
      refine ⟨fun j => Submodule.Quotient.mk (w j), ?_⟩
      simp only [F]
      rw [Submodule.Quotient.eq]
      simp only [Submodule.mem_comap, Submodule.subtype_apply, AddSubgroupClass.coe_sub, hw]
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      rw [← smul_sub]
      have hj : (j : E) ∈ I ^ k := by rw [← hs]; exact Submodule.subset_span j.2
      have hd : Quotient.out (Submodule.Quotient.mk (p := I • (⊤ : Submodule E N)) (w j)) - w j
          ∈ I • (⊤ : Submodule E N) := by
        rw [← Submodule.Quotient.eq]; simp
      have := Submodule.smul_mem_smul (M := N) hj hd
      rw [← Submodule.mul_smul, ← pow_succ] at this
      exact this
    have hfin : Finite (P ⧸ Q.comap P.subtype) := Finite.of_surjective F hF
    have e1 : Q.toAddSubgroup.index = (Q.toAddSubgroup.relIndex P.toAddSubgroup) *
        P.toAddSubgroup.index :=
      (AddSubgroup.relIndex_mul_index (H := Q.toAddSubgroup) (K := P.toAddSubgroup) hQP).symm
    have h2 : P.toAddSubgroup.index ≠ 0 := by
      have : Finite (N ⧸ P.toAddSubgroup) := ih
      exact AddSubgroup.index_ne_zero_of_finite
    have h3 : Q.toAddSubgroup.relIndex P.toAddSubgroup ≠ 0 := by
      have : Finite (P.toAddSubgroup ⧸ (Q.toAddSubgroup.addSubgroupOf P.toAddSubgroup)) := hfin
      exact AddSubgroup.index_ne_zero_of_finite
    have h4 : Q.toAddSubgroup.index ≠ 0 := by rw [e1]; exact mul_ne_zero h3 h2
    have : Q.toAddSubgroup.FiniteIndex := ⟨h4⟩
    have : Finite (N ⧸ Q.toAddSubgroup) := AddSubgroup.finite_quotient_of_finiteIndex
    exact this


theorem card_step_aux {E : Type*} [CommRing E] [IsNoetherianRing E] (I : Ideal E)
    (N : Type*) [AddCommGroup N] [Module E N]
    (h1 : Finite (N ⧸ (I • (⊤ : Submodule E N)))) (k : ℕ) (s : Finset E)
    (hs : Submodule.span E (s : Set E) = I ^ k) :
    Nat.card (↥((I ^ k) • (⊤ : Submodule E N)) ⧸
      ((I ^ (k+1)) • (⊤ : Submodule E N)).comap ((I ^ k) • (⊤ : Submodule E N)).subtype)
      ≤ Nat.card (N ⧸ (I • (⊤ : Submodule E N))) ^ s.card := by
    have ih : True := trivial
    set P := (I ^ k) • (⊤ : Submodule E N)
    set Q := (I ^ (k+1)) • (⊤ : Submodule E N)
    have hQP : Q ≤ P := Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ k)) le_rfl
    -- map (s → N/IN) → P/(Q ⊓ P)
    let F : (s → N ⧸ (I • (⊤ : Submodule E N))) → (P ⧸ Q.comap P.subtype) := fun v =>
      Submodule.Quotient.mk ⟨∑ j : s, (j : E) • Quotient.out (v j),
        Submodule.sum_mem _ (fun j _ => Submodule.smul_mem_smul (by
          rw [← hs]; exact Submodule.subset_span j.2) Submodule.mem_top)⟩
    have hF : Function.Surjective F := by
      intro z
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hrep : ∀ y ∈ P, ∃ w : s → N, y = ∑ j : s, (j : E) • w j := by
        intro y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro r hr n _
          rw [← hs, Submodule.mem_span_finset] at hr
          obtain ⟨c, -, hc⟩ := hr
          refine ⟨fun j => c j • n, ?_⟩
          rw [← hc, Finset.sum_smul, ← Finset.sum_coe_sort s]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [smul_smul, smul_eq_mul, mul_comm]
        · rintro a b ⟨wa, rfl⟩ ⟨wb, rfl⟩
          exact ⟨wa + wb, by simp [smul_add, Finset.sum_add_distrib]⟩
      obtain ⟨w, hw⟩ := hrep x hx
      refine ⟨fun j => Submodule.Quotient.mk (w j), ?_⟩
      simp only [F]
      rw [Submodule.Quotient.eq]
      simp only [Submodule.mem_comap, Submodule.subtype_apply, AddSubgroupClass.coe_sub, hw]
      rw [← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      rw [← smul_sub]
      have hj : (j : E) ∈ I ^ k := by rw [← hs]; exact Submodule.subset_span j.2
      have hd : Quotient.out (Submodule.Quotient.mk (p := I • (⊤ : Submodule E N)) (w j)) - w j
          ∈ I • (⊤ : Submodule E N) := by
        rw [← Submodule.Quotient.eq]; simp
      have := Submodule.smul_mem_smul (M := N) hj hd
      rw [← Submodule.mul_smul, ← pow_succ] at this
      exact this
    have := Nat.card_le_card_of_surjective F hF
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := s), Fintype.card_coe] at this
    exact this

/-- hard half of the iff, given a nonzerodivisor c in A (Artin-Rees). -/
theorem finite_of_finite_quot {E : Type*} [CommRing E] [IsNoetherianRing E] (I A : Ideal E)
    (c : E) (hcA : c ∈ A) (hc : ∀ e : E, c * e = 0 → e = 0)
    (hfin : Finite (A ⧸ (I • (⊤ : Submodule E A)))) : Finite (E ⧸ I) := by
  let L : Submodule E A :=
    { carrier := {y | ∃ e : E, (y : E) = c * e}
      add_mem' := by
        rintro a b ⟨e, he⟩ ⟨e', he'⟩
        exact ⟨e + e', by simp [he, he', mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r a ⟨e, he⟩
        exact ⟨r * e, by simp [he]; ring⟩ }
  obtain ⟨k0, hk0⟩ := Ideal.exists_pow_inf_eq_pow_smul I L
  have hAR := hk0 (k0 + 1) (Nat.le_succ k0)
  rw [Nat.add_sub_cancel_left, pow_one] at hAR
  have hIL : ∀ y ∈ I • L, ∃ i ∈ I, (y : E) = c * i := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · rintro r hr n ⟨e, he⟩
      exact ⟨r * e, I.mul_mem_right e hr, by simp [he]; ring⟩
    · rintro a b ⟨i, hi, ha⟩ ⟨j, hj, hb⟩
      exact ⟨i + j, I.add_mem hi hj, by simp [ha, hb, mul_add]⟩
  have hfk := finite_quot_pow I A hfin (k0 + 1)
  let ψ : E → A ⧸ ((I ^ (k0 + 1)) • (⊤ : Submodule E A)) := fun e =>
    Submodule.Quotient.mk ⟨c * e, A.mul_mem_right e hcA⟩
  let f : E ⧸ I → A ⧸ ((I ^ (k0 + 1)) • (⊤ : Submodule E A)) := fun x => ψ (Quotient.out x)
  apply Finite.of_injective f
  intro x y hxy
  simp only [f, ψ] at hxy
  rw [Submodule.Quotient.eq] at hxy
  have hmem : (⟨c * Quotient.out x, A.mul_mem_right _ hcA⟩ - ⟨c * Quotient.out y, A.mul_mem_right _ hcA⟩ : A)
      ∈ (I ^ (k0 + 1)) • (⊤ : Submodule E A) ⊓ L :=
    ⟨hxy, ⟨Quotient.out x - Quotient.out y, by simp [mul_sub]⟩⟩
  rw [hAR] at hmem
  have hsub : (I ^ k0 • (⊤ : Submodule E A) ⊓ L) ≤ L := inf_le_right
  obtain ⟨i, hi, hci⟩ := hIL _ (Submodule.smul_mono le_rfl hsub hmem)
  have : Quotient.out x - Quotient.out y - i = 0 := by
    apply hc
    have hci' : c * Quotient.out x - c * Quotient.out y = c * i := hci
    rw [mul_sub, mul_sub, hci']; ring
  rw [← Ideal.Quotient.mk_out x, ← Ideal.Quotient.mk_out y, Ideal.Quotient.eq]
  have : Quotient.out x - Quotient.out y = i := by linear_combination this
  rw [this]; exact hi


/-- (a) filtration bound: [N : x^k N] divides [N : x N]^k, for any endomorphism. -/
theorem index_range_pow_dvd {N : Type*} [AddCommGroup N] (φ : AddMonoid.End N) (k : ℕ) :
    (AddMonoidHom.range (φ ^ k)).index ∣ (AddMonoidHom.range φ).index ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have : AddMonoidHom.range (1 : AddMonoid.End N) = ⊤ := by
      ext y; exact ⟨fun _ => trivial, fun _ => ⟨y, rfl⟩⟩
    rw [this, AddSubgroup.index_top]
  | succ k ih =>
    have hle : AddMonoidHom.range (φ ^ (k+1)) ≤ AddMonoidHom.range (φ ^ k) := by
      rintro _ ⟨y, rfl⟩
      exact ⟨φ y, by rw [pow_succ]; rfl⟩
    rw [← AddSubgroup.relIndex_mul_index hle, pow_succ (AddMonoidHom.range φ).index,
      mul_comm ((AddMonoidHom.range φ).index ^ k)]
    refine mul_dvd_mul ?_ ih
    have hc := AddSubgroup.index_comap (AddMonoidHom.range (φ ^ (k+1))) (show N →+ N from φ ^ k)
    refine (Eq.dvd hc.symm).trans ?_
    apply AddSubgroup.index_dvd_of_le
    rintro _ ⟨y, rfl⟩
    show (φ ^ k) (φ y) ∈ AddMonoidHom.range (φ ^ (k+1))
    exact ⟨y, by rw [pow_succ]; rfl⟩


/-- easy direction: if E/I is finite and A is a finitely generated E-module, A/IA is finite. -/
theorem finite_quot_of_finite {E : Type*} [CommRing E] (I : Ideal E) (A : Type*) [AddCommGroup A]
    [Module E A] [Module.Finite E A] [Finite (E ⧸ I)] :
    Finite (A ⧸ (I • (⊤ : Submodule E A))) := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule E A).FG)
  let F : (s → E ⧸ I) → A ⧸ (I • (⊤ : Submodule E A)) := fun v =>
    Submodule.Quotient.mk (∑ j : s, (Quotient.out (v j)) • (j : A))
  apply Finite.of_surjective F
  intro z
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have ha : a ∈ Submodule.span E (s : Set A) := by rw [hs]; trivial
  rw [Submodule.mem_span_finset] at ha
  obtain ⟨c, -, hc⟩ := ha
  refine ⟨fun j => Ideal.Quotient.mk I (c j), ?_⟩
  simp only [F]
  rw [Submodule.Quotient.eq, ← hc, ← Finset.sum_coe_sort s, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rw [← sub_smul]
  refine Submodule.smul_mem_smul ?_ (Submodule.mem_top)
  rw [← Ideal.Quotient.eq]
  simp


/-- counting step: if Φ^(a j) ≤ Ψ^(b j) with b j / a j → 1 then Φ ≤ Ψ. -/
theorem le_of_pow_le (Φ Ψ : ℕ) (a b : ℕ → ℕ) (hΨ : 1 ≤ Ψ)
    (hab : Filter.Tendsto (fun j => ((b j : ℝ) / a j)) Filter.atTop (nhds 1))
    (ha : ∀ j, 0 < a j)
    (h : ∀ j, Φ ^ a j ≤ Ψ ^ b j) : Φ ≤ Ψ := by
  by_contra hlt
  push Not at hlt
  have hΨr : (0:ℝ) < Ψ := by exact_mod_cast hΨ
  have hΦr : (Ψ:ℝ) < Φ := by exact_mod_cast hlt
  have hlog : Real.log Ψ < Real.log Φ := Real.log_lt_log hΨr hΦr
  have hlogΨ : 0 ≤ Real.log Ψ := Real.log_nonneg (by exact_mod_cast hΨ)
  -- for all j: a j * log Φ ≤ b j * log Ψ
  have key : ∀ j, Real.log Φ ≤ ((b j : ℝ) / a j) * Real.log Ψ := by
    intro j
    have h1 : ((Φ:ℝ)) ^ a j ≤ (Ψ:ℝ) ^ b j := by exact_mod_cast h j
    have h2 := Real.log_le_log (pow_pos (hΨr.trans hΦr) _) h1
    rw [Real.log_pow, Real.log_pow] at h2
    have haj : (0:ℝ) < a j := by exact_mod_cast ha j
    rw [div_mul_eq_mul_div, le_div_iff₀ haj]
    linarith
  have hlim : Filter.Tendsto (fun j => ((b j : ℝ) / a j) * Real.log Ψ) Filter.atTop
      (nhds (1 * Real.log Ψ)) := hab.mul_const _
  rw [one_mul] at hlim
  have := ge_of_tendsto' hlim key
  linarith


/-- Artin-Rees comparison: |E/I^j| ≤ |A/I^(j+k0) A| for a nonzerodivisor c ∈ A. -/
theorem card_le_card_shift {E : Type*} [CommRing E] [IsNoetherianRing E] (I A : Ideal E)
    (c : E) (hcA : c ∈ A) (hc : ∀ e : E, c * e = 0 → e = 0) :
    ∃ k0 : ℕ, ∀ j : ℕ, Finite (A ⧸ ((I ^ (j + k0)) • (⊤ : Submodule E A))) →
      Nat.card (E ⧸ I ^ j) ≤ Nat.card (A ⧸ ((I ^ (j + k0)) • (⊤ : Submodule E A))) := by
  let L : Submodule E A :=
    { carrier := {y | ∃ e : E, (y : E) = c * e}
      add_mem' := by
        rintro a b ⟨e, he⟩ ⟨e', he'⟩
        exact ⟨e + e', by simp [he, he', mul_add]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r a ⟨e, he⟩
        exact ⟨r * e, by simp [he]; ring⟩ }
  obtain ⟨k0, hk0⟩ := Ideal.exists_pow_inf_eq_pow_smul I L
  refine ⟨k0, fun j hfin => ?_⟩
  have hAR := hk0 (j + k0) (Nat.le_add_left k0 j)
  rw [Nat.add_sub_cancel] at hAR
  have hIL : ∀ y ∈ (I ^ j) • L, ∃ i ∈ I ^ j, (y : E) = c * i := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · rintro r hr n ⟨e, he⟩
      exact ⟨r * e, (I ^ j).mul_mem_right e hr, by simp [he]; ring⟩
    · rintro a b ⟨i, hi, ha⟩ ⟨i', hi', hb⟩
      exact ⟨i + i', (I ^ j).add_mem hi hi', by simp [ha, hb, mul_add]⟩
  let f : E ⧸ I ^ j → A ⧸ ((I ^ (j + k0)) • (⊤ : Submodule E A)) := fun x =>
    Submodule.Quotient.mk ⟨c * Quotient.out x, A.mul_mem_right _ hcA⟩
  apply Nat.card_le_card_of_injective f
  intro x y hxy
  simp only [f] at hxy
  rw [Submodule.Quotient.eq] at hxy
  have hmem : (⟨c * Quotient.out x, A.mul_mem_right _ hcA⟩ - ⟨c * Quotient.out y, A.mul_mem_right _ hcA⟩ : A)
      ∈ (I ^ (j + k0)) • (⊤ : Submodule E A) ⊓ L :=
    ⟨hxy, ⟨Quotient.out x - Quotient.out y, by simp [mul_sub]⟩⟩
  rw [hAR] at hmem
  have hsub : (I ^ k0 • (⊤ : Submodule E A) ⊓ L) ≤ L := inf_le_right
  obtain ⟨i, hi, hci⟩ := hIL _ (Submodule.smul_mono le_rfl hsub hmem)
  have h0 : Quotient.out x - Quotient.out y - i = 0 := by
    apply hc
    have hci' : c * Quotient.out x - c * Quotient.out y = c * i := hci
    rw [mul_sub, mul_sub, hci']; ring
  rw [← Ideal.Quotient.mk_out x, ← Ideal.Quotient.mk_out y, Ideal.Quotient.eq]
  have : Quotient.out x - Quotient.out y = i := by linear_combination h0
  rw [this]; exact hi


/-- I^i is spanned by the monomials of degree i in d generators, indexed by Sym (Fin d) i. -/
theorem span_pow_sym {E : Type*} [CommRing E] {d : ℕ} (x : Fin d → E) (i : ℕ) :
    Ideal.span (Set.range x) ^ i =
      Ideal.span (Set.range (fun m : Sym (Fin d) i => ((m : Multiset (Fin d)).map x).prod)) := by
  induction i with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top]
    symm; rw [Ideal.eq_top_iff_one]
    apply Ideal.subset_span
    exact ⟨Sym.nil, by simp⟩
  | succ i ih =>
    rw [pow_succ, ih, Ideal.span_mul_span']
    congr 1
    ext y
    constructor
    · rintro ⟨a, ⟨m, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
      refine ⟨Sym.cons j m, ?_⟩
      simp [Sym.cons, Multiset.map_cons, Multiset.prod_cons, mul_comm]
    · rintro ⟨m, rfl⟩
      obtain ⟨j, m', rfl⟩ : ∃ j m', m = Sym.cons j m' := by
        obtain ⟨j, hj⟩ := Multiset.card_pos_iff_exists_mem.mp
          (by rw [m.2]; exact Nat.succ_pos i)
        exact ⟨j, m.erase j hj, (Sym.cons_erase hj).symm⟩
      refine ⟨_, ⟨m', rfl⟩, x j, ⟨j, rfl⟩, ?_⟩
      simp [Sym.cons, Multiset.map_cons, Multiset.prod_cons, mul_comm]


theorem card_quot_pow_le {E : Type*} [CommRing E] [IsNoetherianRing E] {d : ℕ} (x : Fin d → E)
    (N : Type*) [AddCommGroup N] [Module E N]
    (h1 : Finite (N ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule E N)))) (K : ℕ) :
    Nat.card (N ⧸ ((Ideal.span (Set.range x) ^ K) • (⊤ : Submodule E N))) ≤
      Nat.card (N ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule E N))) ^
        (∑ i ∈ Finset.range K, Nat.multichoose d i) := by
  set I := Ideal.span (Set.range x)
  induction K with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top, Submodule.top_smul, Finset.range_zero, Finset.sum_empty]
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
  | succ K ih =>
    classical
    let s : Finset E := Finset.univ.image
      (fun m : Sym (Fin d) K => ((m : Multiset (Fin d)).map x).prod)
    have hs : Submodule.span E (s : Set E) = I ^ K := by
      rw [span_pow_sym x K]
      simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hscard : s.card ≤ Nat.multichoose d K := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin]
    have hstep := card_step_aux I N h1 K s hs
    set P := (I ^ K) • (⊤ : Submodule E N)
    set Q := (I ^ (K+1)) • (⊤ : Submodule E N)
    have hQP : Q ≤ P := Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_succ K)) le_rfl
    have e1 : Q.toAddSubgroup.index = (Q.toAddSubgroup.relIndex P.toAddSubgroup) *
        P.toAddSubgroup.index :=
      (AddSubgroup.relIndex_mul_index (H := Q.toAddSubgroup) (K := P.toAddSubgroup) hQP).symm
    have eQ : Nat.card (N ⧸ Q) = Q.toAddSubgroup.index := rfl
    have eP : Nat.card (N ⧸ P) = P.toAddSubgroup.index := rfl
    have eR : Nat.card (P ⧸ Q.comap P.subtype) = Q.toAddSubgroup.relIndex P.toAddSubgroup := rfl
    rw [eQ, e1, ← eR, Finset.sum_range_succ, pow_add, mul_comm]
    have hb : 1 ≤ Nat.card (N ⧸ I • (⊤ : Submodule E N)) := Nat.one_le_iff_ne_zero.mpr
      (Nat.card_ne_zero.mpr ⟨inferInstance, h1⟩)
    exact Nat.mul_le_mul (eP ▸ ih) (hstep.trans (Nat.pow_le_pow_right hb hscard))


theorem sum_multichoose (d K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), Nat.multichoose d i = Nat.multichoose (d + 1) K := by
  induction K with
  | zero => simp [Nat.multichoose_zero_right]
  | succ K ih => rw [Finset.sum_range_succ, ih, Nat.multichoose_succ_succ, add_comm]

theorem multichoose_real (d j : ℕ) :
    (Nat.multichoose (d + 1) j : ℝ) = (∏ t ∈ Finset.range d, ((j : ℝ) + 1 + t)) / d.factorial := by
  have h1 : Nat.multichoose (d + 1) j = Nat.multichoose (j + 1) d := by
    rw [Nat.multichoose_eq, Nat.multichoose_eq, show d + 1 + j - 1 = d + j by omega,
      show j + 1 + d - 1 = d + j by omega, Nat.choose_symm_add]
  have h2 : (j + 1).ascFactorial d = d.factorial * Nat.multichoose (j + 1) d := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose', Nat.multichoose_eq]
  rw [h1, eq_div_iff (by positivity)]
  have h3 : ((j + 1).ascFactorial d : ℝ) = ∏ t ∈ Finset.range d, ((j : ℝ) + 1 + t) := by
    rw [Nat.ascFactorial_eq_prod_range]; push_cast; rfl
  rw [← h3, h2]; push_cast; ring

theorem ratio_tendsto (d k0 : ℕ) :
    Filter.Tendsto (fun j : ℕ => (Nat.multichoose (d + 1) (j + k0) : ℝ) / Nat.multichoose (d + 1) j)
      Filter.atTop (nhds 1) := by
  have key : ∀ j : ℕ, (Nat.multichoose (d + 1) (j + k0) : ℝ) / Nat.multichoose (d + 1) j =
      ∏ t ∈ Finset.range d, (((j : ℝ) + k0 + 1 + t) / ((j : ℝ) + 1 + t)) := by
    intro j
    rw [multichoose_real, multichoose_real, Finset.prod_div_distrib]
    push_cast
    have hp : (∏ t ∈ Finset.range d, ((j : ℝ) + 1 + t)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun t _ => by positivity)
    have hf : (d.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simp_rw [key]
  have hterm : ∀ t ∈ Finset.range d, Filter.Tendsto
      (fun j : ℕ => ((j : ℝ) + k0 + 1 + t) / ((j : ℝ) + 1 + t)) Filter.atTop (nhds 1) := by
    intro t _
    have h0 : Filter.Tendsto (fun j : ℕ => 1 + (k0 : ℝ) / ((j : ℝ) + 1 + t)) Filter.atTop
        (nhds (1 + 0)) := by
      apply Filter.Tendsto.const_add
      apply Filter.Tendsto.div_atTop tendsto_const_nhds
      apply Filter.tendsto_atTop_add_const_right
      apply Filter.tendsto_atTop_add_const_right
      exact tendsto_natCast_atTop_atTop
    rw [add_zero] at h0
    refine h0.congr (fun j => ?_)
    have : (j : ℝ) + 1 + t ≠ 0 := by positivity
    field_simp
    ring
  have := tendsto_finsetProd (Finset.range d) hterm
  simpa using this


/-- the inequality, modulo a nonzerodivisor c ∈ A and the lower bound (Q) for E. -/
theorem ineq_of_Q {E : Type*} [CommRing E] [IsNoetherianRing E] {d : ℕ} (x : Fin d → E)
    (A : Ideal E) (c : E) (hcA : c ∈ A) (hc : ∀ e : E, c * e = 0 → e = 0)
    (hfin : Finite (E ⧸ Ideal.span (Set.range x)))
    (hQ : ∀ j : ℕ, Nat.card (E ⧸ Ideal.span (Set.range x)) ^
        (∑ i ∈ Finset.range j, Nat.multichoose d i) ≤ Nat.card (E ⧸ Ideal.span (Set.range x) ^ j)) :
    Nat.card (E ⧸ Ideal.span (Set.range x)) ≤
      Nat.card (A ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule E A))) := by
  set I := Ideal.span (Set.range x)
  have hA : Finite (A ⧸ (I • (⊤ : Submodule E A))) := finite_quot_of_finite I A
  obtain ⟨k0, hk0⟩ := card_le_card_shift I A c hcA hc
  have hΨ : 1 ≤ Nat.card (A ⧸ (I • (⊤ : Submodule E A))) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, hA⟩)
  apply le_of_pow_le _ _ (fun j => Nat.multichoose (d + 1) j)
    (fun j => Nat.multichoose (d + 1) (j + k0)) hΨ (ratio_tendsto d k0)
  · intro j
    rw [Nat.multichoose_eq]; exact Nat.choose_pos (by omega)
  · intro j
    have h1 := hQ (j + 1)
    rw [sum_multichoose] at h1
    have h2 := hk0 (j + 1) (finite_quot_pow I A hA _)
    have h3 := card_quot_pow_le x A hA (j + 1 + k0)
    rw [show j + 1 + k0 = (j + k0) + 1 by omega, sum_multichoose] at h3
    rw [show j + 1 + k0 = (j + k0) + 1 by omega] at h2
    exact h1.trans (h2.trans h3)


end OMA.Aux180069

namespace OMA.Aux180069T
open OMA.S_mo_180069 OMA.Aux180069

/-- (U0) the missing UFD fact. -/
theorem U0_target (p d : ℕ) [Fact p.Prime] (g : Series p d) (hg : Irreducible g) : Prime g :=
  OMA.W107.prime_of_irreducible d g hg

theorem U_target (p d : ℕ) [Fact p.Prime] (g : Series p d) (hg : Irreducible g)
    (n : ℕ) (hn : 0 < n) (C : Ideal (Series p d)) (hpow : g ^ n ∈ C)
    (hcop : ∃ a ∈ C, ∃ b ∈ C, IsRelPrime a b) :
    ∃ c ∈ C, ∀ r : Series p d, c * r ∈ Ideal.span {g ^ n} → r ∈ Ideal.span {g ^ n} := by
  have hpr := U0_target p d g hg
  obtain ⟨a, ha, b, hb, hab⟩ := hcop
  have key : ∀ c : Series p d, ¬ g ∣ c → ∀ r, c * r ∈ Ideal.span {g ^ n} → r ∈ Ideal.span {g ^ n} := by
    intro c hc r hr
    rw [Ideal.mem_span_singleton] at hr ⊢
    clear hpow hn
    induction n generalizing r with
    | zero => simp
    | succ m ih =>
      have h1 : g ∣ c * r := (dvd_pow_self g (Nat.succ_ne_zero m)).trans hr
      have h2 : g ∣ r := (hpr.dvd_or_dvd h1).resolve_left hc
      obtain ⟨r', rfl⟩ := h2
      have h3 : g ^ m ∣ c * r' := by
        have : g * g ^ m ∣ g * (c * r') := by rw [← pow_succ']; rw [show g * (c * r') = c * (g * r') by ring]; exact hr
        exact (mul_dvd_mul_iff_left hpr.ne_zero).mp this
      rw [pow_succ']
      exact mul_dvd_mul_left g (ih r' h3)
  by_cases hga : g ∣ a
  · have hgb : ¬ g ∣ b := fun hgb => hpr.not_unit (hab hga hgb)
    exact ⟨b, hb, key b hgb⟩
  · exact ⟨a, ha, key a hga⟩

/-- (Q) target: quasi-regularity count for E = R/(g^n) and x_i = f_i(T_i). -/
theorem Q_target (p d : ℕ) [Fact p.Prime] (g : Series p d) (hg : Irreducible g)
    (n : ℕ) (hn : 0 < n) (f : Fin d → Polynomial (PadicInt p)) (hmonic : ∀ i, (f i).Monic)
    (hfin : Finite ((Series p d ⧸ Ideal.span {g ^ n}) ⧸ Ideal.span (Set.range fun i : Fin d =>
      Ideal.Quotient.mk (Ideal.span {g ^ n}) ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i))))) :
    ∀ j : ℕ, Nat.card ((Series p d ⧸ Ideal.span {g ^ n}) ⧸ Ideal.span (Set.range fun i : Fin d =>
      Ideal.Quotient.mk (Ideal.span {g ^ n}) ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i)))) ^
        (∑ i ∈ Finset.range j, Nat.multichoose d i) ≤
      Nat.card ((Series p d ⧸ Ideal.span {g ^ n}) ⧸ (Ideal.span (Set.range fun i : Fin d =>
      Ideal.Quotient.mk (Ideal.span {g ^ n}) ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i)))) ^ j) := by
  exact OMA.W107.Q_final d g n f hmonic hfin

end OMA.Aux180069T

open OMA.S_mo_180069 OMA.Aux180069 OMA.Aux180069T

theorem OMA.solution : type_of% @OMA.S_mo_180069.main := by
  intro p d _ g hg n hn C hpow hcop f hmonic
  intro K E π A I QA
  obtain ⟨c, hcC, hcreg⟩ := U_target p d g hg n hn C hpow hcop
  have hcA : π c ∈ A := Ideal.mem_map_of_mem _ hcC
  have hc : ∀ e : E, π c * e = 0 → e = 0 := by
    intro e he
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective e
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcreg r he)
  refine ⟨⟨fun h => finite_quot_of_finite I A, fun h => finite_of_finite_quot I A (π c) hcA hc h⟩,
    fun h => ineq_of_Q _ A (π c) hcA hc h (Q_target p d g hg n hn f hmonic h)⟩
