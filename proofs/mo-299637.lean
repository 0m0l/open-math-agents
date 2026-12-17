import OMAStatements.S_mo_299637
import Mathlib

-- Problem: mo-299637
-- Upstream: https://mathoverflow.net/questions/299637
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_299637
open Polynomial OMA.S_mo_299637

variable {K : Type} [Field K] [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) ℤ}

omit [CharZero K] in
lemma bound (hf : f.IsHomogeneous 6) (γ : ParamCurve K d) :
    (pullbackSextic K f γ).natDegree ≤ 6 * d := by
  rw [pullbackSextic, MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  apply natDegree_mul_le.trans
  rw [RingHom.comp_apply, natDegree_C, zero_add, hf.degree_eq_sum_deg_support hs,
    Finset.sum_mul]
  apply (natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left _ (γ.deg_le i)

lemma square [Algebra K ℂ] (p : K[X]) (hp : p ≠ 0)
    (he : ∀ x, Even ((p.map (algebraMap K ℂ)).rootMultiplicity x))
    (r : K) (hr : p.leadingCoeff = r ^ 2) : ∃ g : K[X], g ^ 2 = p := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : p.natDegree = 0
    · refine ⟨C r, ?_⟩
      rw [← map_pow, ← hr, leadingCoeff, hz]
      exact (eq_C_of_natDegree_eq_zero hz).symm
    let a := algebraMap K ℂ
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map a)
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_map]; omega)))
    have hx' : aeval x p = 0 := by
      rwa [IsRoot.def, eval_map, ← aeval_def] at hx
    have hi : IsIntegral K x := IsAlgebraic.isIntegral ⟨p, hp, hx'⟩
    let m := minpoly K x
    have hm : m ≠ 0 := minpoly.ne_zero hi
    have hs : (m.map a).rootMultiplicity x = 1 := by
      have h₁ := rootMultiplicity_le_one_of_separable
        ((minpoly.irreducible hi).separable.map (f := a)) x
      have h₂ : 0 < (m.map a).rootMultiplicity x := by
        rw [rootMultiplicity_pos (Polynomial.map_ne_zero hm), IsRoot.def, eval_map]
        exact minpoly.aeval K x
      exact le_antisymm h₁ h₂
    obtain ⟨q, hq⟩ := minpoly.dvd K x hx'
    change p = m * q at hq
    subst p
    have hq0 := right_ne_zero_of_mul hp
    have hmul (y : ℂ) := rootMultiplicity_mul (x := y)
      (mul_ne_zero (Polynomial.map_ne_zero (f := a) hm) (Polynomial.map_ne_zero (f := a) hq0))
    change ∀ x, Even (((m * q).map a).rootMultiplicity x) at he
    simp only [Polynomial.map_mul, hmul] at he
    have hqx : aeval x q = 0 := by
      have hpos : 0 < (q.map a).rootMultiplicity x := by
        obtain ⟨k, hk⟩ := he x
        rw [hs] at hk
        omega
      rw [rootMultiplicity_pos (Polynomial.map_ne_zero hq0), IsRoot.def, eval_map] at hpos
      exact hpos
    obtain ⟨t, ht⟩ := minpoly.dvd K x hqx
    change q = m * t at ht
    subst q
    have ht0 := right_ne_zero_of_mul hq0
    have hlt : t.natDegree < n := by
      rw [natDegree_mul hm hq0, natDegree_mul hm ht0] at hn
      have : 0 < m.natDegree := minpoly.natDegree_pos hi
      omega
    have het (y : ℂ) : Even ((t.map a).rootMultiplicity y) := by
      obtain ⟨k, hk⟩ := he y
      rw [Polynomial.map_mul, rootMultiplicity_mul (mul_ne_zero
        (Polynomial.map_ne_zero hm) (Polynomial.map_ne_zero ht0))] at hk
      refine ⟨k - (m.map a).rootMultiplicity y, ?_⟩
      omega
    have hmon : m.leadingCoeff = 1 := minpoly.monic hi
    rw [leadingCoeff_mul, leadingCoeff_mul, hmon, one_mul, one_mul] at hr
    obtain ⟨g, hg⟩ := ih _ hlt t ht0 het hr rfl
    exact ⟨m * g, by rw [mul_pow, hg, sq, mul_assoc]⟩

lemma criterion [Algebra K ℂ] (hf : f.IsHomogeneous 6) (γ : ParamCurve K d)
    (hp : pullbackSextic K f γ ≠ 0) :
    (liftsOnK3 K f γ).Nonempty ↔
      (∀ x, Even (((pullbackSextic K f γ).map (algebraMap K ℂ)).rootMultiplicity x)) ∧
      ∃ r : K, (pullbackSextic K f γ).leadingCoeff = r ^ 2 := by
  constructor
  · rintro ⟨g, _, hg⟩
    rw [← hg] at hp ⊢
    refine ⟨fun x => ?_, g.leadingCoeff, leadingCoeff_pow _ _⟩
    rw [Polynomial.map_pow, sq, rootMultiplicity_mul]
    · exact ⟨_, rfl⟩
    · rw [← sq, ← Polynomial.map_pow]
      exact Polynomial.map_ne_zero hp
  · rintro ⟨he, r, hr⟩
    obtain ⟨g, hg⟩ := square _ hp he r hr
    have hb := bound hf γ
    rw [← hg, natDegree_pow] at hb
    exact ⟨g, by omega, hg⟩

lemma pair (γ : ParamCurve K d) (hp : pullbackSextic K f γ ≠ 0)
    (h : (liftsOnK3 K f γ).Nonempty) :
    ∃ g₁ g₂ : K[X], g₁ ≠ g₂ ∧ liftsOnK3 K f γ = {g₁, g₂} := by
  obtain ⟨g, hd, hg⟩ := h
  have hn : g ≠ 0 := by
    intro hz
    exact hp (by rw [← hg, hz]; simp)
  refine ⟨g, -g, (neg_ne_self.mpr hn).symm, ?_⟩
  ext t
  change (t.natDegree ≤ 3 * d ∧ t ^ 2 = pullbackSextic K f γ) ↔ t = g ∨ t = -g
  rw [← hg, sq_eq_sq_iff_eq_or_eq_neg]
  exact ⟨And.right, fun ht => ⟨by rcases ht with rfl | rfl <;> simpa using hd, ht⟩⟩

lemma base (γ : ParamCurve ℚ d) :
    (pullbackSextic ℚ f γ).map (algebraMap ℚ ℂ) = pullbackSextic ℂ f γ.baseChangeC := by
  unfold pullbackSextic
  change Polynomial.mapRingHom (algebraMap ℚ ℂ) _ = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

end OMA.Aux_mo_299637

open OMA.S_mo_299637 OMA.Aux_mo_299637 in
theorem OMA.solution : type_of% @OMA.S_mo_299637.main := by
  intro f hf d
  constructor
  · intro γ hp
    have hc := criterion hf γ hp
    rw [show algebraMap ℂ ℂ = RingHom.id ℂ from rfl, Polynomial.map_id] at hc
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
      (pullbackSextic ℂ f γ).leadingCoeff (show 0 < 2 by decide)
    have ht : (liftsOnK3 ℂ f γ).Nonempty ↔ IsTotallyTangent f γ :=
      hc.trans ⟨And.left, fun h => ⟨h, r, hr.symm⟩⟩
    exact ⟨ht, fun h => pair γ hp (ht.mpr h),
      fun h => Set.not_nonempty_iff_eq_empty.mp (mt ht.mp h)⟩
  · intro γ hp
    have hc := criterion hf γ hp
    rw [base] at hc
    exact ⟨hc, pair γ hp⟩
