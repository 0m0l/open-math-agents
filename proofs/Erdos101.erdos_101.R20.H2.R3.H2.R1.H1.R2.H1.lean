import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2.H1 states the same proposition as OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R1.H1,
-- solved in proofs/Erdos101.erdos_101.R20.H2.R3.H2.R1.H1.R1.H1.lean (LTS eb9aef3). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/eb9aef3e661c0d546be63dca87658b2c8d80e17a/proofs/Erdos101.erdos_101.R20.H2.R3.H2.R1.H1.R1.H1.lean (via LTS Wiki)

-- Credit: @longvvy

/-!
# Algebraic specialization over the reals

Extend specializations one polynomial variable at a time. A relation of least
degree with nonvanishing leading coefficient has a simple root. Nearby roots
persist by the intermediate value theorem, and cancellation of leading terms
recovers every other relation.
-/

open Filter Topology Polynomial
open scoped Classical

namespace Specialization

variable {R : Type} [CommRing R]

-- A nontrivial filter of specializations preserving each relation eventually.
def Approx (f : R →+* ℝ) : Prop :=
  ∃ L : Filter (R →+* ℝ), L.NeBot ∧
    (∀ᶠ g in L, ∀ r, IsAlgebraic ℚ (g r)) ∧
    (∀ r, Tendsto (fun g => g r) L (𝓝 (f r))) ∧
    ∀ r, f r = 0 → ∀ᶠ g in L, g r = 0

abbrev E (f : R →+* ℝ) (x : ℝ) := eval₂RingHom f x

lemma alg_eval (f : R →+* ℝ) (hf : ∀ r, IsAlgebraic ℚ (f r))
    (x : ℝ) (hx : IsAlgebraic ℚ x) (p : R[X]) : IsAlgebraic ℚ (E f x p) := by
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [map_add]; exact h.add k
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simpa [E] using (hf a).mul (hx.pow n)

lemma alg_root (f : R →+* ℝ) (hf : ∀ r, IsAlgebraic ℚ (f r))
    (x : ℝ) (p : R[X]) (hp : f p.leadingCoeff ≠ 0) (hx : E f x p = 0) :
    IsAlgebraic ℚ x := by
  let K := algebraicClosure ℚ ℝ
  let g : R →+* K := f.codRestrict K (fun r => mem_algebraicClosure_iff.mpr (hf r))
  have h : IsAlgebraic K x := by
    refine ⟨p.map g, fun e => hp ?_, ?_⟩
    · have t := congrArg (fun q : K[X] => q.coeff p.natDegree) e
      simp only [coeff_map, coeff_natDegree, coeff_zero] at t
      exact congrArg (fun z : K => (z : ℝ)) t
    · rw [aeval_def, eval₂_map]
      exact hx
  let _ : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℝ
  exact h.restrictScalars ℚ

lemma lim_eval {I : Type} {L : Filter I} (f : R →+* ℝ) (g : I → R →+* ℝ)
    (hg : ∀ r, Tendsto (fun i => g i r) L (𝓝 (f r)))
    (x : ℝ) (y : I → ℝ) (hy : Tendsto y L (𝓝 x)) (p : R[X]) :
    Tendsto (fun i => E (g i) (y i) p) L (𝓝 (E f x p)) := by
  induction p using Polynomial.induction_on' with
  | add p q h k => simp only [map_add]; exact h.add k
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simpa [E] using (hg a).mul (hy.pow n)

-- A simple root has opposite signs arbitrarily close on either side.
lemma bracket (p : ℝ[X]) (x : ℝ) (h : p.eval x = 0) (d : (derivative p).eval x ≠ 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∃ a b : ℝ, a ≤ b ∧ Set.Icc a b ⊆ U ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from h)
  simp [derivative_mul] at d
  have hq : ∀ᶠ z in 𝓝 x, 0 < q.eval z * q.eval x :=
    (q.continuous.continuousAt.tendsto.mul tendsto_const_nhds).eventually_const_lt
      (mul_self_pos.mpr d)
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hU hq)
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
  obtain ⟨l, hal, hl⟩ := exists_between ha
  obtain ⟨r, hr, hrb⟩ := exists_between hb
  have sub : Set.Icc l r ⊆ s := fun _ hz =>
    hab ⟨hal.trans_le hz.1, hz.2.trans_lt hrb⟩
  have pos : 0 < q.eval l * q.eval r := by
    have h₁ : 0 < q.eval l * q.eval x := (hs (sub ⟨le_rfl, (hl.trans hr).le⟩)).2
    have h₂ : 0 < q.eval r * q.eval x := (hs (sub ⟨(hl.trans hr).le, le_rfl⟩)).2
    apply pos_of_mul_pos_left _ (sq_nonneg (q.eval x))
    convert mul_pos h₁ h₂ using 1
    ring
  refine ⟨l, r, (hl.trans hr).le, fun _ hz => (hs (sub hz)).1, ?_⟩
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr hr)) pos

variable {f : R →+* ℝ} {x : ℝ} {L : Filter (R →+* ℝ)}

lemma relations (hz : ∀ r, f r = 0 → ∀ᶠ g in L, g r = 0)
    (D : (R →+* ℝ) × ℝ → Prop)
    (step : ∀ q : R[X], E f x q = 0 → f q.leadingCoeff ≠ 0 →
      (∀ r : R[X], r.natDegree < q.natDegree → E f x r = 0 →
        ∀ᶠ g in L, ∀ y, D (g,y) → E g y r = 0) →
      ∀ᶠ g in L, ∀ y, D (g,y) → E g y q = 0)
    (q : R[X]) (hq : E f x q = 0) : ∀ᶠ g in L, ∀ y, D (g,y) → E g y q = 0 := by
  induction q using (measure (fun q : R[X] => q.natDegree)).wf.induction with
  | h q ih =>
    by_cases hc : f q.leadingCoeff = 0
    · have he (g : R →+* ℝ) (y : ℝ) (hg : g q.leadingCoeff = 0) :
          E g y q.eraseLead = E g y q := by
        rw [← self_sub_C_mul_X_pow, map_sub, map_mul]
        simp [E, hg]
      have aux : ∀ᶠ g in L, ∀ y, D (g,y) → E g y q.eraseLead = 0 := by
        rcases q.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h|h
        · exact ih _ h ((he f x hc).trans hq)
        · simp [h]
      filter_upwards [aux, hz _ hc] with g hg hgc y hy
      exact (he g y hgc).symm.trans (hg y hy)
    · exact step q hq hc ih

lemma lift_relations [IsAddTorsionFree R] [L.NeBot]
    (ha : ∀ᶠ g in L, ∀ r, IsAlgebraic ℚ (g r))
    (ht : ∀ r, Tendsto (fun g => g r) L (𝓝 (f r)))
    (hz : ∀ r, f r = 0 → ∀ᶠ g in L, g r = 0) (x : ℝ) :
    ∃ D : (R →+* ℝ) × ℝ → Prop,
      (∃ᶠ z in L ×ˢ 𝓝 x, D z) ∧ (∀ z, D z → IsAlgebraic ℚ z.2) ∧
      ∀ q : R[X], E f x q = 0 → ∀ᶠ g in L, ∀ y, D (g,y) → E g y q = 0 := by
  by_cases ex : ∃ n, ∃ p : R[X], p.natDegree = n ∧ E f x p = 0 ∧ f p.leadingCoeff ≠ 0
  case neg =>
    refine ⟨fun z => IsAlgebraic ℚ z.2, ?_, fun _ h => h, relations (x := x) hz (fun z => IsAlgebraic ℚ z.2) ?_⟩
    · apply frequently_iff.mpr
      intro U hU
      obtain ⟨s, hs, t, ht', sub⟩ := mem_prod_iff.mp hU
      obtain ⟨g, hg⟩ := Filter.nonempty_of_mem hs
      obtain ⟨l, r, ⟨hl, hr⟩, b⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht'
      obtain ⟨q, hq⟩ := exists_rat_btwn (hl.trans hr)
      exact ⟨(g,q), sub ⟨hg, b hq⟩, isAlgebraic_ratCast ℚ q⟩
    · exact fun q h k => (ex ⟨_, q, rfl, h, k⟩).elim
  obtain ⟨p, hd, hp, hc⟩ := Nat.find_spec ex
  have minimal (q : R[X]) (h : E f x q = 0) (k : f q.leadingCoeff ≠ 0) :
      p.natDegree ≤ q.natDegree := hd.le.trans (Nat.find_min' ex ⟨q, rfl, h, k⟩)
  have dp : p.natDegree ≠ 0 := by
    intro e
    apply hc
    have eq : C p.leadingCoeff = p := by
      rw [leadingCoeff, e]; exact (eq_C_of_natDegree_eq_zero e).symm
    simpa [E] using (congrArg (E f x) eq).trans hp
  have der : (derivative (p.map f)).eval x ≠ 0 := by
    rw [derivative_map, eval_map]
    intro e
    apply (natDegree_derivative_lt dp).not_ge
    apply minimal _ e
    rw [leadingCoeff_derivative, map_mul, map_natCast]
    exact mul_ne_zero hc (Nat.cast_ne_zero.mpr dp)
  let D := fun z : (R →+* ℝ) × ℝ => IsAlgebraic ℚ z.2 ∧ E z.1 z.2 p = 0
  refine ⟨D, ?_, fun _ h => h.1, relations hz D ?_⟩
  · apply frequently_iff.mpr
    intro U hU
    obtain ⟨s, hs, t, ht', sub⟩ := mem_prod_iff.mp hU
    obtain ⟨a,b,hab,sub',sg⟩ := bracket (p.map f) x (by rw [eval_map]; exact hp) der ht'
    rw [eval_map, eval_map] at sg
    have lim (u : ℝ) := lim_eval f id ht u (fun _ => u) tendsto_const_nhds p
    have ev := ((lim a).mul (lim b)).eventually_lt_const (show E f a p * E f b p < 0 from sg)
    obtain ⟨g, hg, ag, cg, neg⟩ :=
      ((show ∀ᶠ g in L, g ∈ s from hs).and (ha.and (((ht _).eventually_ne hc).and ev))).exists
    have root : ∃ y ∈ Set.Icc a b, E g y p = 0 := by
      have cont : Continuous (fun y => E g y p) := p.continuous_eval₂ g
      rcases mul_neg_iff.mp neg with ⟨h,k⟩|⟨h,k⟩
      · exact intermediate_value_Icc' hab cont.continuousOn ⟨k.le,h.le⟩
      · exact intermediate_value_Icc hab cont.continuousOn ⟨h.le,k.le⟩
    obtain ⟨y, hy, ey⟩ := root
    exact ⟨(g,y), sub ⟨hg,sub' hy⟩, alg_root g ag y p cg ey, ey⟩
  · intro q hq cq ih
    have le := minimal q hq cq
    have lt := natDegree_cancelLeads_lt_of_natDegree_le_natDegree le
      ((Nat.pos_of_ne_zero dp).trans_le le)
    have e : E f x (p.cancelLeads q) = 0 := by simp only [cancelLeads, map_sub, map_mul, hp, hq, mul_zero, sub_zero]
    filter_upwards [ih _ lt e, (ht _).eventually_ne hc] with g hg cg y hy
    have eq := hg y hy
    simp only [cancelLeads, map_sub, map_mul, hy.2, mul_zero, sub_zero,
      Nat.sub_eq_zero_of_le le, pow_zero, mul_one] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by simpa [E] using cg)

lemma approx_poly [IsAddTorsionFree R] (h : Approx f) (x : ℝ) : Approx (E f x) := by
  obtain ⟨L, hL, ha, ht, hz⟩ := h
  obtain ⟨D, hd, ad, zd⟩ := lift_relations ha ht hz x
  let M := (L ×ˢ 𝓝 x) ⊓ 𝓟 {z | D z}
  have hm : M.NeBot := frequently_iff_neBot.mp hd
  have fst : Tendsto Prod.fst M L := tendsto_fst.mono_left inf_le_left
  have snd : Tendsto Prod.snd M (𝓝 x) := tendsto_snd.mono_left inf_le_left
  have ed : ∀ᶠ z in M, D z := eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  refine ⟨M.map (fun z => E z.1 z.2), inferInstance, ?_, ?_, ?_⟩
  · rw [eventually_map]
    filter_upwards [fst.eventually ha, ed] with z hg h
    exact alg_eval _ hg _ (ad z h)
  · intro p
    rw [tendsto_map'_iff]
    exact lim_eval f Prod.fst (fun r => (ht r).comp fst) x Prod.snd snd p
  · intro p hp
    rw [eventually_map]
    filter_upwards [fst.eventually (zd p hp), ed] with z hg h
    exact hg z.2 h

lemma pull {S : Type} [CommRing S] (h : Approx f) (u : S →+* R) : Approx (f.comp u) := by
  obtain ⟨L, hL, ha, ht, hz⟩ := h
  refine ⟨L.map (fun g => g.comp u), inferInstance, ?_, ?_, ?_⟩
  · rw [eventually_map]
    exact ha.mono fun g hg r => hg (u r)
  · intro r
    rw [tendsto_map'_iff]
    exact ht (u r)
  · intro r hr
    rw [eventually_map]
    exact hz (u r) hr

lemma transport {S : Type} [CommRing S] (e : R ≃+* S)
    (h : ∀ g : S →+* ℝ, Approx g) (f : R →+* ℝ) : Approx f := by
  have a := pull (h (f.comp e.symm.toRingHom)) e.toRingHom
  have eq : (f.comp e.symm.toRingHom).comp e.toRingHom = f := by ext r; simp
  exact eq ▸ a

lemma finite_approx (n : ℕ) : ∀ f : MvPolynomial (Fin n) ℚ →+* ℝ, Approx f := by
  induction n with
  | zero =>
    apply transport (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toRingEquiv
    intro f
    rw [RingHom.ext_rat f (algebraMap ℚ ℝ)]
    exact ⟨pure (algebraMap ℚ ℝ), inferInstance, eventually_pure.mpr (fun r => isAlgebraic_algebraMap r),
      fun _ => tendsto_pure_nhds _ _, fun _ h => eventually_pure.mpr h⟩
  | succ n ih =>
    apply transport (MvPolynomial.finSuccEquiv ℚ n).toRingEquiv
    intro g
    have eq : E (g.comp C) (g X) = g := by
      apply Polynomial.ringHom_ext <;> simp [E]
    exact eq ▸ approx_poly (ih (g.comp C)) (g X)

lemma specialize {ι : Type} [Fintype ι] (a : ι → ℝ) :
    ∃ L : Filter (ι → ℝ), L.NeBot ∧ (∀ᶠ b in L, ∀ i, IsAlgebraic ℚ (b i)) ∧
      (∀ p : MvPolynomial ι ℚ, Tendsto (fun b => MvPolynomial.aeval b p) L
        (𝓝 (MvPolynomial.aeval a p))) ∧
      ∀ p : MvPolynomial ι ℚ, MvPolynomial.aeval a p = 0 →
        ∀ᶠ b in L, MvPolynomial.aeval b p = 0 := by
  have aux := transport (MvPolynomial.renameEquiv ℚ (Fintype.equivFin ι)).toRingEquiv
    (finite_approx _) (MvPolynomial.aeval a).toRingHom
  obtain ⟨L, hL, ha, ht, hz⟩ := aux
  let v := fun (g : MvPolynomial ι ℚ →+* ℝ) i => g (MvPolynomial.X i)
  have eq (g : MvPolynomial ι ℚ →+* ℝ) (p : MvPolynomial ι ℚ) :
      MvPolynomial.aeval (v g) p = g p := by
    have e : (MvPolynomial.aeval (v g)).toRingHom = g := by
      apply MvPolynomial.ringHom_ext
      · exact DFunLike.congr_fun (RingHom.ext_rat
          ((MvPolynomial.aeval (v g)).toRingHom.comp MvPolynomial.C) (g.comp MvPolynomial.C))
      · intro i; exact MvPolynomial.aeval_X _ _
    exact DFunLike.congr_fun e p
  refine ⟨L.map v, inferInstance, ?_, ?_, ?_⟩
  · rw [eventually_map]
    exact ha.mono fun g hg i => hg _
  · intro p
    rw [tendsto_map'_iff]
    simp only [Function.comp_def, eq]
    exact ht p
  · intro p hp
    rw [eventually_map]
    simp only [eq]
    exact hz p hp

lemma signs {ι : Type} [Fintype ι] (a : ι → ℝ) :
    ∃ L : Filter (ι → ℝ), L.NeBot ∧ (∀ᶠ b in L, ∀ i, IsAlgebraic ℚ (b i)) ∧
      (∀ i, Tendsto (fun b => b i) L (𝓝 (a i))) ∧
      ∀ p : MvPolynomial ι ℚ, ∀ᶠ b in L,
        SignType.sign (MvPolynomial.aeval b p) = SignType.sign (MvPolynomial.aeval a p) := by
  obtain ⟨L, hL, ha, ht, hz⟩ := specialize a
  refine ⟨L, hL, ha, fun i => ?_, fun p => ?_⟩
  · simpa using ht (MvPolynomial.X i)
  rcases lt_trichotomy (MvPolynomial.aeval a p) 0 with h|h|h
  · exact ((ht p).eventually_lt_const h).mono fun _ k => (sign_neg k).trans (sign_neg h).symm
  · filter_upwards [hz p h] with b hb
    rw [hb, h]
  · exact ((ht p).eventually_const_lt h).mono fun _ k => (sign_pos k).trans (sign_pos h).symm

end Specialization

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1_H1_R2.H1 := by
  intro n P a ε hε
  obtain ⟨L,hL,ha,ht,hs⟩ := Specialization.signs a
  have close : ∀ᶠ b in L, ∀ i, |b i - a i| < ε := by
    apply eventually_all.mpr
    intro i
    simpa [Real.dist_eq] using (ht i).eventually (Metric.ball_mem_nhds (a i) hε)
  exact (ha.and (close.and (P.eventually_all.mpr fun p _ => hs p))).exists
