import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R1_H2_R1
import Mathlib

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

end Specialization

namespace Chart
open EuclideanGeometry Finset

noncomputable section

def area (x y : ℝ² → ℝ) (i j k : ℝ²) :=
  (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

abbrev det := area (fun p => p 0) (fun p => p 1)

lemma avoid (a b : ℝ) : ∀ᶠ n : ℕ in atTop, a + n * b = 0 → a = 0 ∧ b = 0 := by
  by_cases h : b = 0
  · simp [h]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (-a / b))] with n hn e
  exact (hn.ne ((div_eq_iff h).mpr (by linarith))).elim

lemma shear (S : Finset ℝ²) :
    ∃ x y : ℝ² → ℝ, Set.InjOn x S ∧ ∀ i j k, area x y i j k = det i j k := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ j ∈ S,
      i 0 + n * i 1 = j 0 + n * j 1 → i = j := by
    refine S.eventually_all.mpr fun i _ => S.eventually_all.mpr fun j _ => ?_
    filter_upwards [avoid (i 0 - j 0) (i 1 - j 1)] with n hn e
    obtain ⟨h₀,h₁⟩ := hn (by linarith)
    ext k
    fin_cases k
    · exact sub_eq_zero.mp h₀
    · exact sub_eq_zero.mp h₁
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨fun p => p 0 + n * p 1, fun p => p 1, fun i hi j hj => hn i hi j hj, ?_⟩
  intros
  unfold det area
  ring

lemma realize (S : Finset ℝ²) :
    ∃ x y : ℝ² → ℝ, (∀ i ∈ S, IsAlgebraic ℚ (x i) ∧ IsAlgebraic ℚ (y i)) ∧
      Set.InjOn x S ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
        area x y i j k = 0 ↔ det i j k = 0 := by
  obtain ⟨x,y,inj,eq⟩ := shear S
  let a : S × Bool → ℝ := fun z => if z.2 then x z.1 else y z.1
  obtain ⟨L,hL,ha,ht,hz⟩ := Specialization.specialize a
  have zero (p : MvPolynomial (S × Bool) ℚ) :
      ∀ᶠ b in L, MvPolynomial.aeval b p = 0 ↔ MvPolynomial.aeval a p = 0 := by
    by_cases e : MvPolynomial.aeval a p = 0
    · simpa [e] using hz p e
    · simpa [e] using (ht p).eventually_ne e
  let X := fun (i : S) => MvPolynomial.X (R := ℚ) (i,true)
  let Y := fun (i : S) => MvPolynomial.X (R := ℚ) (i,false)
  have ex : ∀ᶠ b in L, ∀ i j : S, b (i,true) = b (j,true) → i.val = j.val := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [zero (X i - X j)] with b h e
    apply inj i.property j.property
    simpa [X, a, sub_eq_zero] using h.mp (by simp [X, e])
  have ar : ∀ᶠ b in L, ∀ i j k : S,
      (b (j,true) - b (i,true)) * (b (k,false) - b (i,false)) -
      (b (j,false) - b (i,false)) * (b (k,true) - b (i,true)) = 0 ↔
      det i j k = 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    simp only [← eq]
    simpa [X, Y, a, area] using zero
      ((X j - X i) * (Y k - Y i) - (Y j - Y i) * (X k - X i))
  obtain ⟨b, hb, he, hd⟩ := (ha.and (ex.and ar)).exists
  let c := fun (u : Bool) (i : ℝ²) => if h : i ∈ S then b (⟨i,h⟩,u) else 0
  refine ⟨c true, c false, ?_, ?_, ?_⟩
  · intro i hi
    simp only [c, dif_pos hi]
    exact ⟨hb _, hb _⟩
  · intro i hi j hj e
    change i ∈ S at hi
    change j ∈ S at hj
    exact he ⟨i,hi⟩ ⟨j,hj⟩ (by simpa [c,hi,hj] using e)
  · intro i hi j hj k hk
    simpa [area,c,hi,hj,hk] using hd ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩

def value (a b : ℝ² → ℝ) (t : ℝ) (i : ℝ²) := a i * t + b i

def Unique (S : Finset ℝ²) (V : ℝ² → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, i ≠ j → k ≠ l →
    V i = V j → V k = V l → V i = V k

def Inc (S : Finset ℝ²) (V : ℝ² → ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → V i = V j → (V i = V k ↔ det i j k = 0)

-- The chart (x,y) ↦ (x,y)/(1+d*x) sends y=m*x+c to a collision at d*c-m.
set_option maxHeartbeats 1200000 in
lemma chart (S : Finset ℝ²) :
    ∃ a b : ℝ² → ℝ, (∀ i ∈ S, IsAlgebraic ℚ (a i) ∧ IsAlgebraic ℚ (b i)) ∧
      Set.InjOn a S ∧ ∀ t, Unique S (value a b t) ∧ Inc S (value a b t) := by
  obtain ⟨x,y,alg,ix,ar⟩ := realize S
  let m := fun i j => (y j - y i) / (x j - x i)
  let c := fun i j => y i - m i j * x i
  have den : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, 1 + (n : ℝ) * x i ≠ 0 := by
    refine S.eventually_all.mpr fun i _ => ?_
    filter_upwards [avoid 1 (x i)] with n h e
    exact one_ne_zero (h e).1
  have sep : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      (n : ℝ) * c i j - m i j = n * c k l - m k l → c i j = c k l := by
    refine S.eventually_all.mpr fun i _ => S.eventually_all.mpr fun j _ =>
      S.eventually_all.mpr fun k _ => S.eventually_all.mpr fun l _ => ?_
    filter_upwards [avoid (m k l - m i j) (c i j - c k l)] with n h e
    exact sub_eq_zero.mp (h (by linarith)).2
  obtain ⟨n,dn,sn⟩ := (den.and sep).exists
  let d := (n : ℝ)
  let a := fun i => x i / (1 + d * x i)
  let b := fun i => y i / (1 + d * x i)
  refine ⟨a,b,?_,?_,fun t => ?_⟩
  · intro i hi
    obtain ⟨ax,ay⟩ := alg i hi
    have ad : IsAlgebraic ℚ d := isAlgebraic_natCast n
    have ai := (isAlgebraic_one.add (ad.mul ax)).inv
    unfold a b
    simp only [div_eq_mul_inv]
    exact ⟨ax.mul ai, ay.mul ai⟩
  · intro i hi j hj e
    apply ix hi hj
    have h := (div_eq_div_iff (dn i hi) (dn j hj)).mp e
    linarith
  let V := value a b t
  have line (i) (hi : i ∈ S) (z : ℝ) : V i = z ↔ y i = (d*z-t)*x i + z := by
    change x i / (1 + d*x i) * t + y i / (1 + d*x i) = z ↔ _
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff (dn i hi)]
    constructor <;> intro e <;> linarith
  have pair (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) (e : V i = V j) :
      V i = c i j ∧ t = d * c i j - m i j := by
    have hi' := (line i hi (V i)).mp rfl
    have hj' := (line j hj (V i)).mp e.symm
    have hm : m i j = d * V i - t := by
      apply (div_eq_iff (sub_ne_zero.mpr (fun h => ne (ix hi hj h.symm)))).mpr
      linarith
    have hc : V i = c i j := by unfold c; rw [hm]; linarith
    exact ⟨hc, by rw [← hc, hm]; ring⟩
  constructor
  · intro i hi j hj k hk l hl ij kl e r
    obtain ⟨h₁,h₂⟩ := pair i hi j hj ij e
    obtain ⟨h₃,h₄⟩ := pair k hk l hl kl r
    exact h₁.trans ((sn i hi j hj k hk l hl (h₂.symm.trans h₄)).trans h₃.symm)
  · intro i hi j hj k hk ij e
    have hi' := (line i hi (V i)).mp rfl
    have hj' := (line j hj (V i)).mp e.symm
    have fact : area x y i j k = (x j - x i) * (y k - ((d*V i-t)*x k + V i)) := by
      unfold area
      rw [hi', hj']
      ring
    have ne : x j - x i ≠ 0 := sub_ne_zero.mpr (fun h => ij (ix hi hj h.symm))
    change V i = V k ↔ _
    rw [eq_comm, line k hk, ← ar i hi j hj k hk, fact, mul_eq_zero, or_iff_right ne, sub_eq_zero]

def Sparse (S : Finset ℝ²) : Prop :=
  ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
    ¬ (∀ i ∈ G, ∀ j ∈ G, ∀ k ∈ G, det i j k = 0)

def fiber (S : Finset ℝ²) (V : ℝ² → ℝ) (z : ℝ) := S.filter (fun i => V i = z)

variable {S : Finset ℝ²} {V : ℝ² → ℝ}

lemma small (sp : Sparse S) (inc : Inc S V) (z : ℝ) : (fiber S V z).card ≤ 4 := by
  by_contra! h
  obtain ⟨G, sub, card⟩ := exists_subset_card_eq (show 5 ≤ (fiber S V z).card from h)
  have mem (i) (hi : i ∈ G) : i ∈ S ∧ V i = z := mem_filter.mp (sub hi)
  apply sp G (fun i hi => (mem i hi).1) card
  intro i hi j hj k hk
  by_cases e : i = j
  · subst j; simp [det,area]
  obtain ⟨si,vi⟩ := mem i hi
  obtain ⟨sj,vj⟩ := mem j hj
  obtain ⟨sk,vk⟩ := mem k hk
  exact (inc i si j sj k sk e (vi.trans vj.symm)).mp (vi.trans vk.symm)

lemma count_image (un : Unique S V) {i j : ℝ²} (hi : i ∈ S) (hj : j ∈ S)
    (ne : i ≠ j) (e : V i = V j) :
    (S.image V).card + (fiber S V (V i)).card = S.card + 1 := by
  let B := S.filter fun k => ¬ V k = V i
  have inj : Set.InjOn V B := by
    intro k hk l hl h
    obtain ⟨sk,nk⟩ := mem_filter.mp hk
    obtain ⟨sl,_⟩ := mem_filter.mp hl
    by_contra kl
    exact nk (un k sk l sl i hi j hj kl ne h e)
  have out : V i ∉ B.image V := by
    intro h
    obtain ⟨k,hk,eq⟩ := mem_image.mp h
    exact (mem_filter.mp hk).2 eq
  have eq : S.image V = insert (V i) (B.image V) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      by_cases h : V k = V i
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (mem_image_of_mem _ (mem_filter.mpr ⟨hk,h⟩)))
    · intro hz
      rcases mem_insert.mp hz with rfl|h
      · exact mem_image_of_mem _ hi
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
        exact mem_image_of_mem _ (mem_filter.mp hk).1
  rw [eq, card_insert_of_notMem out, card_image_of_injOn inj]
  have size : (fiber S V (V i)).card + B.card = S.card :=
    card_filter_add_card_filter_not (s := S) (fun k => V k = V i)
  omega

lemma loss (sp : Sparse S) (un : Unique S V) (inc : Inc S V) :
    S.card ≤ (S.image V).card + 3 := by
  by_cases h : Set.InjOn V S
  · rw [card_image_of_injOn h]; omega
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨i,hi,j,hj,e,ne⟩ := h
  have := count_image un hi hj ne e
  have := small sp inc (V i)
  omega

def pairs (S : Finset ℝ²) (f : ℝ² →ₗ[ℝ] ℝ) (u v w : ℝ) :=
  (S ×ˢ S).filter fun p => f p.1 < u ∧ w < f p.2 ∧
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
      (1-s) • p.1 + s • p.2 ∈ S ∧ (1-t) • p.1 + t • p.2 ∈ S ∧
      u < f ((1-s) • p.1 + s • p.2) ∧ f ((1-s) • p.1 + s • p.2) < v ∧
      v < f ((1-t) • p.1 + t • p.2) ∧ f ((1-t) • p.1 + t • p.2) < w

lemma segment (i j : ℝ²) (s : ℝ) : det i j ((1-s) • i + s • j) = 0 := by
  simp only [det, area, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

variable {f : ℝ² →ₗ[ℝ] ℝ} {u v w : ℝ} {a b : ℝ² → ℝ}

def time (a b : ℝ² → ℝ) (p : ℝ² × ℝ²) := (b p.2 - b p.1) / (a p.1 - a p.2)

set_option maxHeartbeats 1000000 in
lemma hit (sp : Sparse S) (inj : Set.InjOn a S)
    (ch : ∀ t, Unique S (value a b t) ∧ Inc S (value a b t))
    (p : ℝ² × ℝ²) (hp : p ∈ pairs S f u v w) (t : ℝ) (et : time a b p = t) :
    p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ f p.1 < u ∧ w < f p.2 ∧
    value a b t p.1 = value a b t p.2 ∧ (S.image (value a b t)).card + 3 = S.card ∧
    ∀ k ∈ S, value a b t p.1 = value a b t k →
      (f k < u → k = p.1) ∧ (w < f k → k = p.2) := by
  rcases p with ⟨i,j⟩
  obtain ⟨hij,hiu,hwj,s,r,_,_,_,hk,hl,huk,hkv,hvl,hlw⟩ := mem_filter.mp hp
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  let k := (1-s) • i + s • j
  let l := (1-r) • i + r • j
  change f i < u at hiu
  change w < f j at hwj
  change u < f k at huk
  change f k < v at hkv
  change v < f l at hvl
  change f l < w at hlw
  have ik := hiu.trans huk
  have kl := hkv.trans hvl
  have lj := hlw.trans hwj
  have ne : i ≠ j := fun e => (ik.trans (kl.trans lj)).ne (congrArg f e)
  have nd : a i - a j ≠ 0 := sub_ne_zero.mpr (fun e => ne (inj hi hj e))
  let V := value a b t
  have e : V i = V j := by
    have eq : b j - b i = t * (a i - a j) := (div_eq_iff nd).mp et
    change a i * t + b i = a j * t + b j
    linarith
  obtain ⟨un,inc⟩ := ch t
  have ek : V i = V k := (inc i hi j hj k hk ne e).mpr (segment i j s)
  have el : V i = V l := (inc i hi j hj l hl ne e).mpr (segment i j r)
  have sub : ({i,k,l,j} : Finset ℝ²) ⊆ fiber S V (V i) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    apply mem_filter.mpr
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨hi,rfl⟩
    · exact ⟨hk,ek.symm⟩
    · exact ⟨hl,el.symm⟩
    · exact ⟨hj,e.symm⟩
  have notEq {p q : ℝ²} (h : f p < f q) : p ≠ q := fun r => h.ne (congrArg f r)
  have four : ({i,k,l,j} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    all_goals simp [notEq ik, notEq (ik.trans kl), ne, notEq kl, notEq (kl.trans lj), notEq lj]
  have full := eq_of_subset_of_card_le sub ((small sp inc (V i)).trans four.ge :
    (fiber S V (V i)).card ≤ ({i,k,l,j} : Finset ℝ²).card)
  refine ⟨hi,hj,ne,hiu,hwj,e,?_,?_⟩
  · have h := count_image un hi hj ne e
    change (S.image V).card + (fiber S V (V i)).card = S.card + 1 at h
    rw [← full, four] at h
    change (S.image V).card + 3 = S.card
    omega
  · intro z hz ez
    have h : z ∈ fiber S V (V i) := mem_filter.mpr ⟨hz,ez.symm⟩
    rw [← full] at h
    simp only [mem_insert,mem_singleton] at h
    change (f z < u → z = i) ∧ (w < f z → z = j)
    rcases h with rfl|rfl|rfl|rfl <;> constructor <;> intro h <;> first | rfl | exfalso; linarith

lemma distinct (sp : Sparse S) (inj : Set.InjOn a S)
    (ch : ∀ t, Unique S (value a b t) ∧ Inc S (value a b t)) :
    Set.InjOn (time a b) (pairs S f u v w) := by
  intro p hp q hq eq
  obtain ⟨hi,hj,ne,_,_,e,_,only⟩ := hit sp inj ch p hp _ eq
  obtain ⟨hk,hl,kl,hku,hwl,r,_,_⟩ := hit sp inj ch q hq _ rfl
  have c := (ch _).1 _ hi _ hj _ hk _ hl ne kl e r
  exact Prod.ext ((only _ hk c).1 hku).symm ((only _ hl (c.trans r)).2 hwl).symm

end
end Chart

open Chart EuclideanGeometry Finset

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1_H2_R1.H1 := by
  intro S sp f u v w
  obtain ⟨a,b,alg,inj,ch⟩ := chart S
  let e := S.equivFin.symm
  let p := fun i => (e i).val
  have h (i) : p i ∈ S := (e i).property
  have ip : Function.Injective p := fun _ _ eq => e.injective (Subtype.ext eq)
  have im (t : ℝ) : univ.image (fun i => a (p i) * t + b (p i)) = S.image (value a b t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ (h i)
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨e.symm ⟨i,hi⟩, mem_univ _, ?_⟩
      simp [p,value]
  let Q := pairs S f u v w
  refine ⟨a ∘ p,b ∘ p,Q.image (time a b),fun i => alg _ (h i),
    fun i j eq => ip (inj (h i) (h j) eq), ?_, ?_, ?_, ?_⟩
  · intro t
    simp only [Function.comp_apply, im]
    exact loss sp (ch t).1 (ch t).2
  · intro t ht
    obtain ⟨q,hq,eq⟩ := mem_image.mp ht
    simp only [Function.comp_apply, im]
    exact (hit sp inj ch q hq t eq).2.2.2.2.2.2.1
  · intro t i j k l ij kl
    exact (ch t).1 _ (h i) _ (h j) _ (h k) _ (h l) (ip.ne ij) (ip.ne kl)
  · change Q.card ≤ (Q.image (time a b)).card
    exact (card_image_of_injOn (show Set.InjOn (time a b) Q from distinct sp inj ch)).ge
