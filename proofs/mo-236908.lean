import OMAStatements.S_mo_236908
import Mathlib

open MonoidAlgebra

namespace OMA.P236908

section TraceBound

variable {R K G : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Group G] [Finite G]

/-- The regular trace of an element of an order is integral: `|G|` times the coefficient at `1`
lies in `R`. -/
theorem card_mul_coeff_one (Γ : Subalgebra R (MonoidAlgebra K G))
    (hfg : (Subalgebra.toSubmodule Γ).FG) (hG : ∀ g, of K G g ∈ Γ)
    (x : MonoidAlgebra K G) (hx : x ∈ Γ) :
    ∃ r : R, algebraMap R K r = (Nat.card G : K) * x.coeff 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Module.Finite R Γ := Module.Finite.iff_fg.mpr hfg
  have : Module.IsTorsionFree R K := inferInstance
  have : Module.IsTorsionFree R (MonoidAlgebra K G) := inferInstance
  have : Module.IsTorsionFree R Γ := inferInstance
  let b := Module.Free.chooseBasis R Γ
  let v : Module.Free.ChooseBasisIndex R Γ → MonoidAlgebra K G := fun i => (b i : MonoidAlgebra K G)
  have hli : LinearIndependent K v :=
    (LinearIndependent.iff_fractionRing R K).1
      (b.linearIndependent.map' (Subalgebra.toSubmodule Γ).subtype (Submodule.ker_subtype _))
  have hrepr : ∀ (y : MonoidAlgebra K G) (hy : y ∈ Γ),
      y = ∑ i, algebraMap R K (b.repr ⟨y, hy⟩ i) • v i := by
    intro y hy
    have h := congrArg (Subtype.val) (b.sum_repr ⟨y, hy⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [algebraMap_smul]
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro y _
    have hy := mem_span_support_coeff y
    refine Submodule.span_le.2 ?_ hy
    rintro _ ⟨g, _, rfl⟩
    rw [hrepr _ (hG g)]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' := Module.Basis.mk hli hspan
  have hb' : ∀ i, b' i = v i := fun i => by simp [b']
  have hrepr' : ∀ (y : MonoidAlgebra K G) (hy : y ∈ Γ) (j),
      b'.repr y j = algebraMap R K (b.repr ⟨y, hy⟩ j) := by
    intro y hy j
    conv_lhs => rw [hrepr y hy]
    simp only [← hb']
    rw [Module.Basis.repr_sum_self]
  have h1 := LinearMap.trace_eq_matrix_trace K b' (LinearMap.mulLeft K x)
  have h2 := LinearMap.trace_eq_matrix_trace K (MonoidAlgebra.basis G K) (LinearMap.mulLeft K x)
  refine ⟨∑ i, b.repr ⟨x * v i, Γ.mul_mem hx (b i).2⟩ i, ?_⟩
  have e1 : Matrix.trace (LinearMap.toMatrix b' b' (LinearMap.mulLeft K x)) =
      algebraMap R K (∑ i, b.repr ⟨x * v i, Γ.mul_mem hx (b i).2⟩ i) := by
    rw [map_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, hb',
      hrepr' _ (Γ.mul_mem hx (b i).2)]
  have e2 : Matrix.trace (LinearMap.toMatrix (MonoidAlgebra.basis G K) (MonoidAlgebra.basis G K)
      (LinearMap.mulLeft K x)) = (Nat.card G : K) * x.coeff 1 := by
    rw [Matrix.trace]
    have : ∀ g : G, Matrix.diag (LinearMap.toMatrix (MonoidAlgebra.basis G K)
        (MonoidAlgebra.basis G K) (LinearMap.mulLeft K x)) g = x.coeff 1 := by
      intro g
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, basis_apply]
      change (x * single g 1).coeff g = _
      rw [coeff_mul_single_apply]
      simp
    rw [Finset.sum_congr rfl fun g _ => this g]
    simp [Nat.card_eq_fintype_card]
  rw [← e1, ← h1, h2, e2]

/-- `|G|` times any coefficient of an element of an order lies in `R`. -/
theorem card_mul_coeff (Γ : Subalgebra R (MonoidAlgebra K G))
    (hfg : (Subalgebra.toSubmodule Γ).FG) (hG : ∀ g, of K G g ∈ Γ)
    (x : MonoidAlgebra K G) (hx : x ∈ Γ) (g : G) :
    ∃ r : R, algebraMap R K r = (Nat.card G : K) * x.coeff g := by
  obtain ⟨r, hr⟩ := card_mul_coeff_one Γ hfg hG (x * single g⁻¹ 1) (Γ.mul_mem hx (hG g⁻¹))
  refine ⟨r, ?_⟩
  rw [hr, coeff_mul_single_apply]
  simp

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Finite G] in
/-- An element all of whose coefficients are `R`-multiples of `c` lies in the `R`-span of the
elements `c g`. -/
theorem mem_span_single (c : K) (z : MonoidAlgebra K G)
    (hz : ∀ g, ∃ r : R, z.coeff g = algebraMap R K r * c) :
    z ∈ Submodule.span R (Set.range fun g : G => single g c) := by
  rw [← sum_coeff_single z, Finsupp.sum]
  refine Submodule.sum_mem _ fun g _ => ?_
  obtain ⟨r, hr⟩ := hz g
  have : single g (z.coeff g) = r • single g c := by
    rw [smul_single, hr, Algebra.smul_def]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] [Finite G] in
theorem isOrder_of (Γ : Subalgebra R (MonoidAlgebra K G))
    (hfg : (Subalgebra.toSubmodule Γ).FG) (hG : ∀ g, of K G g ∈ Γ) :
    OMA.S_mo_236908.IsOrder R K (MonoidAlgebra K G) Γ := by
  refine ⟨hfg, top_le_iff.1 fun y _ => ?_⟩
  refine Submodule.span_mono ?_ (mem_span_support_coeff y)
  rintro _ ⟨g, _, rfl⟩
  exact hG g

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] in
/-- The group ring `R[G]` as an order. -/
theorem exists_groupRing :
    ∃ Γ : Subalgebra R (MonoidAlgebra K G), (Subalgebra.toSubmodule Γ).FG ∧
      (∀ g, of K G g ∈ Γ) ∧
      Subalgebra.toSubmodule Γ = Submodule.span R (Set.range (of K G)) := by
  have h : Subalgebra.toSubmodule (Algebra.adjoin R (Set.range (of K G))) =
      Submodule.span R (Set.range (of K G)) := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
  refine ⟨Algebra.adjoin R (Set.range (of K G)), ?_, fun g => Algebra.subset_adjoin ⟨g, rfl⟩, h⟩
  rw [h]
  exact Submodule.fg_span (Set.finite_range _)

/-- A maximal order containing the group ring exists. -/
theorem exists_maximal (hcard : (Nat.card G : K) ≠ 0) :
    ∃ Γ : Subalgebra R (MonoidAlgebra K G), (Subalgebra.toSubmodule Γ).FG ∧
      (∀ g, of K G g ∈ Γ) ∧
      ∀ Γ' : Subalgebra R (MonoidAlgebra K G),
        OMA.S_mo_236908.IsOrder R K (MonoidAlgebra K G) Γ' → Γ ≤ Γ' → Γ' = Γ := by
  let N : Submodule R (MonoidAlgebra K G) :=
    Submodule.span R (Set.range fun g : G => single g ((Nat.card G : K)⁻¹))
  have hN : IsNoetherian R N :=
    isNoetherian_of_fg_of_noetherian N (Submodule.fg_span (Set.finite_range _))
  have hle : ∀ Γ : Subalgebra R (MonoidAlgebra K G), (Subalgebra.toSubmodule Γ).FG →
      (∀ g, of K G g ∈ Γ) → ∀ x ∈ Γ, x ∈ N := by
    intro Γ hfg hG x hx
    refine mem_span_single _ x fun g => ?_
    obtain ⟨r, hr⟩ := card_mul_coeff Γ hfg hG x hx g
    exact ⟨r, by rw [hr]; field_simp⟩
  let 𝒜 : Set (Submodule R N) := {T | ∃ Γ : Subalgebra R (MonoidAlgebra K G),
    (Subalgebra.toSubmodule Γ).FG ∧ (∀ g, of K G g ∈ Γ) ∧
    T = Submodule.comap N.subtype (Subalgebra.toSubmodule Γ)}
  have hne : 𝒜.Nonempty := by
    obtain ⟨Γ, h1, h2, -⟩ := exists_groupRing (R := R) (K := K) (G := G)
    exact ⟨_, Γ, h1, h2, rfl⟩
  obtain ⟨T, ⟨Γ, hfg, hG, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN 𝒜 hne
  refine ⟨Γ, hfg, hG, fun Γ' hΓ' hle' => ?_⟩
  have hG' : ∀ g, of K G g ∈ Γ' := fun g => hle' (hG g)
  have hcm : Submodule.comap N.subtype (Subalgebra.toSubmodule Γ) ≤
      Submodule.comap N.subtype (Subalgebra.toSubmodule Γ') := fun x hx => hle' hx
  have heq := eq_of_le_of_not_lt hcm (hmax _ ⟨Γ', hΓ'.1, hG', rfl⟩)
  refine le_antisymm (fun x hx => ?_) hle'
  have hxN := hle Γ' hΓ'.1 hG' x hx
  have : (⟨x, hxN⟩ : N) ∈ Submodule.comap N.subtype (Subalgebra.toSubmodule Γ) := by
    rw [heq]; exact hx
  exact this

end TraceBound

section Padic

/-- A rational number that is a `p`-adic integer for every prime `p` is an integer. -/
theorem rat_int_of_padic (q : ℚ) (h : ∀ (p : ℕ) [Fact p.Prime], ‖(q : ℚ_[p])‖ ≤ 1) :
    ∃ n : ℤ, (n : ℚ) = q := by
  by_cases hd : q.den = 1
  · exact ⟨q.num, Rat.coe_int_num_of_den_eq_one hd⟩
  · exfalso
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd
    have := Fact.mk hp
    have h1 : ((q.den : ℕ) : ℚ_[p]) * (q : ℚ_[p]) = ((q.num : ℤ) : ℚ_[p]) := by
      have := congrArg (fun r : ℚ => (r : ℚ_[p])) (Rat.den_mul_eq_num q)
      push_cast at this
      exact this
    have hden : ‖((q.den : ℕ) : ℚ_[p])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 hpd
    have h2 : ‖((q.num : ℤ) : ℚ_[p])‖ < 1 := by
      rw [← h1, norm_mul]
      calc ‖((q.den : ℕ) : ℚ_[p])‖ * ‖(q : ℚ_[p])‖ ≤ ‖((q.den : ℕ) : ℚ_[p])‖ * 1 :=
            mul_le_mul_of_nonneg_left (h p) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hden
    have h3 : (p : ℤ) ∣ q.num := Padic.norm_intCast_lt_one_iff.1 h2
    have h4 : p ∣ q.num.natAbs := Int.natCast_dvd.1 h3
    have h5 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h4 q.reduced) hpd
    exact hp.one_lt.ne' h5

/-- Approximation of a `p`-adic number by a rational with `p`-power denominator. -/
theorem approx (p : ℕ) [hp : Fact p.Prime] (a : ℚ_[p]) :
    ∃ r : ℚ, ‖(r : ℚ_[p]) - a‖ ≤ 1 ∧
      ∀ (q : ℕ) [Fact q.Prime], q ≠ p → ‖(r : ℚ_[q])‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖a‖ hp1
  have hpk : ‖(p : ℚ_[p]) ^ k‖ = ((p : ℝ) ^ k)⁻¹ := by
    rw [norm_pow, Padic.norm_p, inv_pow]
  have hz : ‖(p : ℚ_[p]) ^ k * a‖ ≤ 1 := by
    rw [norm_mul, hpk, inv_mul_le_iff₀ (pow_pos hp0 k), mul_one]
    exact hk.le
  let z : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * a, hz⟩
  have hn := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).2 (PadicInt.appr_spec k z)
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at hn
  have hne : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  refine ⟨(z.appr k : ℚ) / (p : ℚ) ^ k, ?_, ?_⟩
  · have e : (((z.appr k : ℚ) / (p : ℚ) ^ k : ℚ) : ℚ_[p]) - a =
        -(((p : ℚ_[p]) ^ k * a - (z.appr k : ℚ_[p])) / (p : ℚ_[p]) ^ k) := by
      push_cast
      field_simp
      ring
    rw [e, norm_neg, norm_div, hpk, div_le_one (inv_pos.2 (pow_pos hp0 k))]
    refine hn.trans (le_of_eq ?_)
    rw [zpow_neg, zpow_natCast]
  · intro q hq hqp
    have hcop : q.Coprime p := (Nat.coprime_primes hq.out hp.out).2 hqp
    have h1 : ‖((p : ℕ) : ℚ_[q])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 hcop
    have h2 : ‖((z.appr k : ℤ) : ℚ_[q])‖ ≤ 1 := Padic.norm_int_le_one _
    push_cast at h2 ⊢
    rw [norm_div, norm_pow, h1, one_pow, div_one]
    exact h2

end Padic

section Main

open OMA.S_mo_236908

theorem coeff_padicExtension (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    (x : MonoidAlgebra ℚ G) (g : G) :
    (padicExtension p G x).coeff g = (x.coeff g : ℚ_[p]) := by
  simp [padicExtension]

theorem mem_of_norm_le (p : ℕ) [Fact p.Prime] {G : Type} [Group G]
    (z : MonoidAlgebra ℚ_[p] G) (hz : ∀ g, ‖z.coeff g‖ ≤ 1) :
    z ∈ Submodule.span ℤ_[p] (Set.range (of ℚ_[p] G)) := by
  have := mem_span_single (R := ℤ_[p]) (1 : ℚ_[p]) z
    (fun g => ⟨⟨z.coeff g, hz g⟩, by rw [mul_one]; rfl⟩)
  exact this

theorem solution_aux (G : Type) [Group G] [Finite G] (S : Finset ℕ) :
    ∃ Λ : Subalgebra ℤ (MonoidAlgebra ℚ G),
      IsOrder ℤ ℚ (MonoidAlgebra ℚ G) Λ ∧
      (∀ g : G, MonoidAlgebra.of ℚ G g ∈ Λ) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        ∃ Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
          IsMaximalOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ ∧
          Subalgebra.toSubmodule Γ = padicCompletion p G Λ) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∉ S →
        padicCompletion p G Λ = padicIntegralGroupRing p G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hO : ∀ (p : ℕ) (hp : Fact p.Prime), ∃ O : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
      (Subalgebra.toSubmodule O).FG ∧ (∀ g, of ℚ_[p] G g ∈ O) ∧
      (p ∈ S → ∀ Γ' : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
        IsOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ' → O ≤ Γ' → Γ' = O) ∧
      (p ∉ S → Subalgebra.toSubmodule O = padicIntegralGroupRing p G) := by
    intro p hp
    by_cases hpS : p ∈ S
    · obtain ⟨Γ, h1, h2, h3⟩ := exists_maximal (R := ℤ_[p]) (K := ℚ_[p]) (G := G)
        (Nat.cast_ne_zero.2 Nat.card_pos.ne')
      exact ⟨Γ, h1, h2, fun _ => h3, fun h => absurd hpS h⟩
    · obtain ⟨Γ, h1, h2, h3⟩ := exists_groupRing (R := ℤ_[p]) (K := ℚ_[p]) (G := G)
      exact ⟨Γ, h1, h2, fun h => absurd h hpS, fun _ => h3⟩
  choose O hOfg hOG hOmax hOint using hO
  have hZG : ∀ (p : ℕ) (hp : Fact p.Prime) (z : MonoidAlgebra ℚ_[p] G),
      (∀ g, ‖z.coeff g‖ ≤ 1) → z ∈ O p hp := by
    intro p hp z hz
    have h := @mem_of_norm_le p hp G _ z hz
    change z ∈ Subalgebra.toSubmodule (O p hp)
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨g, rfl⟩
    exact hOG p hp g
  have hofG : ∀ (p : ℕ) (hp : Fact p.Prime) (g : G),
      @padicExtension p hp G _ (of ℚ G g) = of ℚ_[p] G g := by
    intro p hp g
    simp [padicExtension, of]
  let Λ : Subalgebra ℤ (MonoidAlgebra ℚ G) :=
    { carrier := {x | ∀ (p : ℕ) (hp : Fact p.Prime), @padicExtension p hp G _ x ∈ O p hp}
      mul_mem' := fun ha hb p hp => by
        rw [map_mul]; exact (O p hp).mul_mem (ha p hp) (hb p hp)
      add_mem' := fun ha hb p hp => by
        rw [map_add]; exact (O p hp).add_mem (ha p hp) (hb p hp)
      algebraMap_mem' := fun n p hp => by
        rw [eq_intCast, map_intCast]; exact intCast_mem _ n }
  have hΛG : ∀ g, of ℚ G g ∈ Λ := by
    intro g p hp
    rw [hofG]
    exact hOG p hp g
  have hc : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hcoef : ∀ x ∈ Λ, ∀ g, ∃ n : ℤ, x.coeff g = algebraMap ℤ ℚ n * (Nat.card G : ℚ)⁻¹ := by
    intro x hx g
    obtain ⟨n, hn⟩ := rat_int_of_padic ((Nat.card G : ℚ) * x.coeff g) (fun p hp => by
      obtain ⟨r, hr⟩ := card_mul_coeff (O p hp) (hOfg p hp) (hOG p hp) _ (hx p hp) g
      rw [coeff_padicExtension] at hr
      have e : (((Nat.card G : ℚ) * x.coeff g : ℚ) : ℚ_[p]) = (r : ℚ_[p]) := by
        push_cast; exact hr.symm
      rw [e]
      exact r.2)
    refine ⟨n, ?_⟩
    rw [eq_intCast, hn]
    field_simp
  have hΛfg : (Subalgebra.toSubmodule Λ).FG := by
    refine Submodule.FG.of_le (Submodule.fg_span
      (Set.finite_range fun g : G => single g ((Nat.card G : ℚ)⁻¹))) ?_
    intro x hx
    exact mem_span_single _ x (hcoef x hx)
  have key : ∀ (p : ℕ) (hp : Fact p.Prime),
      @padicCompletion p hp G _ Λ = Subalgebra.toSubmodule (O p hp) := by
    intro p hp
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx p hp
    · intro y hy
      have hy' : y ∈ O p hp := hy
      choose r hr1 hr2 using fun g => @approx p hp (y.coeff g)
      let x : MonoidAlgebra ℚ G := ∑ g, single g (r g)
      have hxc : ∀ g, x.coeff g = r g := by
        intro g
        simp [x, coeff_sum, coeff_single, Finsupp.single_apply]
      have hd : ∀ g, ‖(@padicExtension p hp G _ x - y).coeff g‖ ≤ 1 := by
        intro g
        rw [coeff_sub, Finsupp.sub_apply, coeff_padicExtension, hxc]
        exact hr1 g
      have hxΛ : x ∈ Λ := by
        intro q hq
        by_cases hqp : q = p
        · subst hqp
          have e : padicExtension q G x = y + (padicExtension q G x - y) := by abel
          rw [e]
          exact (O q hq).add_mem hy' (hZG q hq _ hd)
        · refine hZG q hq _ fun g => ?_
          rw [coeff_padicExtension, hxc]
          exact @hr2 g q hq hqp
      have e : y = padicExtension p G x - (padicExtension p G x - y) := by abel
      rw [e]
      refine Submodule.sub_mem _ (Submodule.subset_span ⟨x, hxΛ, rfl⟩) ?_
      refine Submodule.span_le.2 ?_ (mem_of_norm_le p _ hd)
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨of ℚ G g, hΛG g, hofG p hp g⟩
  refine ⟨Λ, isOrder_of Λ hΛfg hΛG, hΛG, ?_, ?_⟩
  · intro p hp hpS
    exact ⟨O p hp, ⟨isOrder_of _ (hOfg p hp) (hOG p hp), hOmax p hp hpS⟩, (key p hp).symm⟩
  · intro p hp hpS
    exact (key p hp).trans (hOint p hp hpS)

end Main

end OMA.P236908

theorem OMA.solution : type_of% @OMA.S_mo_236908.main :=
  fun G _ _ S _ => OMA.P236908.solution_aux G S
