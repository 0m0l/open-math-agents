import OMAStatements.S_mo_160018

open Set MeasureTheory MvPolynomial Filter
open scoped Topology

namespace OMA

theorem mvEvalContinuous {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : (Fin n → ℝ) => MvPolynomial.eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const : Continuous (fun _ : (Fin n → ℝ) => a))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

theorem partialDeriv {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => eval (Function.update x i t) p) (eval x (pderiv i p)) (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa [pderiv_C] using hasDerivAt_const (x i) a
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simp
      rw [add_comm, mul_comm (x i)]
      have hh := hp.mul (hasDerivAt_id (x i))
      simp [Function.update_eq_self] at hh
      exact hh
    · simp [pderiv_X_of_ne h, Function.update_of_ne h]
      rw [mul_comm]
      have hh := hp.mul (hasDerivAt_const (x i) (x j))
      simp at hh
      exact hh

theorem weightEq {n : ℕ} (m : Fin n →₀ ℕ) : m.sum (fun _ e => e) = ∑ i, m i := by
  exact Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem partialDeg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  apply Finset.sup_le
  intro m hm
  have hp : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    intro hz
    exact hm (by simp [coeff_pderiv, hz])
  have h := le_totalDegree hp
  rw [weightEq] at h ⊢
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib] at h
  omega

theorem criticalAt {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ)
    (hp : IsLocalMax (fun y => eval y p) x) (i : Fin n) : eval x (pderiv i p) = 0 := by
  classical
  have hc : Continuous (Function.update x i : ℝ → (Fin n → ℝ)) := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simp only [Function.update_self]; exact continuous_id
    · simpa [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : ℝ => x j))
  have hl : IsLocalMax (fun t => eval (Function.update x i t) p) (x i) := by
    have ht := (hc.continuousAt (x := x i)).tendsto
    rw [Function.update_eq_self] at ht
    filter_upwards [ht.eventually hp] with t ht'
    simpa only [Function.update_eq_self] using ht'
  exact hl.hasDerivAt_eq_zero (partialDeriv p x i)

theorem evalPenalty {n : ℕ} (M : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    eval x (pderiv i (∑ j : Fin n, X j ^ (M+1))) = (↑(M+1) : ℝ) * x i ^ M := by
  classical
  simp only [map_sum, pderiv_pow, Nat.add_sub_cancel, map_mul, map_natCast, map_pow, eval_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [pderiv_X_of_ne hji]
  · simp

theorem interpMem {n : ℕ} {ι : Type} [Fintype ι] (x : ι → Fin n → ℝ)
    (hx : Function.Injective x) (U : Submodule ℝ (ι → ℝ))
    (hU : ∀ p : MvPolynomial (Fin n) ℝ, (fun a => eval (x a) p) ∈ U) : U = ⊤ := by
  classical
  have hsep : ∀ a b : ι, a ≠ b → ∃ i, x a i ≠ x b i := by
    intro a b h
    by_contra hn
    push Not at hn
    exact h (hx (funext hn))
  let factor (a b : ι) : MvPolynomial (Fin n) ℝ :=
    if h : a ≠ b then
      let i := (hsep a b h).choose
      C ((x a i - x b i)⁻¹) * (X i - C (x b i))
    else 1
  have hA (a b : ι) : eval (x a) (factor a b) = 1 := by
    by_cases h : a ≠ b
    · simp only [factor, dif_pos h, map_mul, map_sub, eval_X, eval_C]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hsep a b h).choose_spec)
    · simp [factor, not_ne_iff.mp h]
  have hB (a b : ι) (h : a ≠ b) : eval (x b) (factor a b) = 0 := by
    simp [factor, h]
  apply top_unique
  intro w _
  let e (a : ι) : MvPolynomial (Fin n) ℝ := ∏ b : ι, factor a b
  have he (a b : ι) : eval (x b) (e a) = if a = b then 1 else 0 := by
    by_cases h : a = b
    · subst b; simp [e, hA]
    · simp only [h, if_false, e, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (hB a b h)
  have hh := hU (∑ a : ι, C (w a) * e a)
  have hwe : (fun b => eval (x b) (∑ a : ι, C (w a) * e a)) = w := by
    funext b
    simp [map_sum, he, mul_ite]
  rwa [hwe] at hh

theorem boundZeros {n : ℕ} {ι : Type} [Fintype ι] (x : ι → Fin n → ℝ)
    (hx : Function.Injective x) (M : ℕ) (q : Fin n → MvPolynomial (Fin n) ℝ)
    (hq : ∀ i, (q i).totalDegree < M)
    (h : ∀ a i, x a i ^ M = eval (x a) (q i)) : Fintype.card ι ≤ M ^ n := by
  classical
  let v (m : Fin n →₀ ℕ) (a : ι) : ℝ := eval (x a) (monomial m 1)
  let lift (t : Fin n → Fin M) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (t i).val)
  let U := Submodule.span ℝ (Set.range (v ∘ lift))
  have vadd (m s : Fin n →₀ ℕ) (a : ι) : v (m+s) a = v m a * v s a := by
    simp only [v, ← map_mul, monomial_mul, mul_one]
  have vcoeff (m : Fin n →₀ ℕ) (r : ℝ) (a : ι) : eval (x a) (monomial m r) = r * v m a := by
    simp [v, eval_monomial]
  have vsingle (i : Fin n) (a : ι) : v (Finsupp.single i M) a = x a i ^ M := by
    simp only [v, eval_monomial, one_mul]
    rw [Finsupp.prod_single_index]
    exact pow_zero _
  have hv (m : Fin n →₀ ℕ) : v m ∈ U := by
    induction m using (measure (fun m : Fin n →₀ ℕ => ∑ i, m i)).wf.induction with
    | h m ih =>
      by_cases hm : ∀ i, m i < M
      · apply Submodule.subset_span
        let t : Fin n → Fin M := fun i => ⟨m i, hm i⟩
        exact ⟨t, congrArg v (by ext i; simp [lift, t])⟩
      · push Not at hm
        obtain ⟨i, hi⟩ := hm
        let s := m - Finsupp.single i M
        have hs : s + Finsupp.single i M = m := by
          ext j
          by_cases hj : j = i
          · subst j; simpa [s] using Nat.sub_add_cancel hi
          · simp [s, Finsupp.single_eq_of_ne hj]
        have hsum : (∑ j, s j) + M = ∑ j, m j := by
          rw [← hs]
          simp [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
        have he : v m = ∑ t ∈ (q i).support, (q i).coeff t • v (s+t) := by
          funext a
          rw [← hs, vadd, vsingle, h]
          nth_rw 1 [← MvPolynomial.support_sum_monomial_coeff (q i)]
          simp only [map_sum, Finset.mul_sum, vcoeff, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, vadd]
          apply Finset.sum_congr rfl
          intro t ht
          ring
        rw [he]
        apply Submodule.sum_mem
        intro t ht
        apply Submodule.smul_mem
        apply ih
        change (∑ j, (s+t) j) < ∑ j, m j
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        have hd := le_totalDegree ht
        rw [weightEq] at hd
        exact (Nat.add_lt_add_left (hd.trans_lt (hq i)) _).trans_le hsum.le
  have hU (p : MvPolynomial (Fin n) ℝ) : (fun a => eval (x a) p) ∈ U := by
    have he : (fun a => eval (x a) p) = ∑ t ∈ p.support, p.coeff t • v t := by
      funext a
      nth_rw 1 [← MvPolynomial.support_sum_monomial_coeff p]
      simp only [map_sum, vcoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (hv t))
  have hh := interpMem x hx U hU
  have hc := finrank_le_of_span_eq_top hh
  simpa [Fintype.card_fun, Module.finrank_pi] using hc

theorem closureRegion {n : ℕ} (s : Set (Fin n → ℝ)) (hs : IsOpen s)
    {x y : Fin n → ℝ} (hy : y ∈ s) (hc : y ∈ closure (connectedComponentIn s x)) :
    y ∈ connectedComponentIn s x := by
  obtain ⟨z, hz, hz'⟩ := (mem_closure_iff.mp hc) _ (hs.connectedComponentIn) (mem_connectedComponentIn hy)
  have he := (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  rw [← he]
  exact mem_connectedComponentIn hy

theorem sublevelCompact {n : ℕ} (R : ℝ) :
    IsCompact {x : Fin n → ℝ | (∑ i, x i ^ 2) ≤ R} := by
  classical
  have hc : Continuous (fun x : Fin n → ℝ => ∑ i, x i ^ 2) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin n => Set.Icc (-(|R|+1)) (|R|+1))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_le hc continuous_const) ?_
  intro x hx i _
  have hb : x i ^ 2 ≤ ∑ j, x j ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hd := hb.trans (show (∑ j, x j ^ 2) ≤ R from hx)
  have hR := le_abs_self R
  have hr0 := abs_nonneg R
  exact ⟨by nlinarith [sq_nonneg (x i + |R|), sq_nonneg |R|], by nlinarith [sq_nonneg (x i - |R|), sq_nonneg |R|]⟩

theorem makeCritical {n : ℕ} {ι : Type} [Fintype ι] (f : MvPolynomial (Fin n) ℝ)
    (x : ι → Fin n → ℝ) (hx : ∀ a, eval (x a) f ≠ 0) :
    ∃ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 2 + 2*f.totalDegree ∧
      ∀ a, ∃ y ∈ connectedComponentIn {z | eval z f ≠ 0} (x a),
        IsLocalMax (fun z => eval z (p - ∑ j : Fin n, X j ^ (2*f.totalDegree+3+1))) y := by
  classical
  let s := {z : Fin n → ℝ | eval z f ≠ 0}
  have hso : IsOpen s := isOpen_ne_fun (mvEvalContinuous f) continuous_const
  let N (z : Fin n → ℝ) := ∑ j, z j ^ 2
  obtain ⟨R₀, hR⟩ := (Set.finite_range (N ∘ x)).bddAbove
  let R := R₀ + 1
  have hRx (a : ι) : N (x a) < R := (hR ⟨a, rfl⟩).trans_lt (lt_add_one R₀)
  let M := 2*f.totalDegree+3
  let A : MvPolynomial (Fin n) ℝ := ∑ j : Fin n, X j ^ (M+1)
  let P := (C R - ∑ j : Fin n, (X j)^2) * f^2
  have hP (z : Fin n → ℝ) : eval z P = (R - N z) * (eval z f)^2 := by simp [P,N]
  have hA (z : Fin n → ℝ) : 0 ≤ eval z A := by
    simp only [A, map_sum, map_pow, eval_X]
    apply Finset.sum_nonneg
    intro i _
    have hm : M+1 = 2*(f.totalDegree+2) := by dsimp [M]; omega
    rw [hm, pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hPx (a : ι) : 0 < eval (x a) P := by
    rw [hP]; exact mul_pos (sub_pos.mpr (hRx a)) (sq_pos_of_ne_zero (hx a))
  let ratio (a : ι) := eval (x a) A / eval (x a) P
  obtain ⟨B₀, hB⟩ := ((Set.finite_range ratio).insert 0).bddAbove
  let B := B₀ + 1
  have hBlt (z : ℝ) (hz : z ∈ insert 0 (Set.range ratio)) : z < B := (hB hz).trans_lt (lt_add_one B₀)
  have hBp : 0 < B := hBlt _ (Set.mem_insert _ _)
  let p := C B * P
  let g := p - A
  refine ⟨p, ?_, ?_⟩
  · have hq : (∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ)^2).totalDegree ≤ 2 := by
      apply totalDegree_finsetSum_le; simp
    have hd : (C R - ∑ j : Fin n, (X j)^2).totalDegree ≤ 2 := by
      rw [sub_eq_add_neg]
      exact (totalDegree_add _ _).trans (by simpa using hq)
    have h := totalDegree_mul (C B) P
    simp only [totalDegree_C, zero_add] at h
    exact h.trans ((totalDegree_mul _ _).trans (Nat.add_le_add hd (totalDegree_pow _ _)))
  intro a
  let c := connectedComponentIn s (x a)
  let K := {z : Fin n → ℝ | N z ≤ R}
  have hk : IsCompact (K ∩ closure c) := (sublevelCompact R).inter_right isClosed_closure
  have hxa : x a ∈ K ∩ closure c := ⟨(hRx a).le, subset_closure (mem_connectedComponentIn (hx a))⟩
  obtain ⟨y, hy, hmax⟩ := hk.exists_isMaxOn ⟨x a, hxa⟩ (mvEvalContinuous g).continuousOn
  have hposx : 0 < eval (x a) g := by
    have h := hBlt (ratio a) (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    change eval (x a) A / eval (x a) P < B at h
    have h' := (div_lt_iff₀ (hPx a)).mp h
    simpa only [g, p, map_sub, map_mul, eval_C, sub_pos] using h'
  have hposy : 0 < eval y g := hposx.trans_le (hmax hxa)
  have heval : eval y g = B * ((R - N y) * (eval y f)^2) - eval y A := by simp [g,p,hP]
  rw [heval] at hposy
  have hyf : y ∈ s := by
    change eval y f ≠ 0
    intro hzero
    rw [hzero] at hposy
    nlinarith [hA y]
  have hyn : N y < R := by
    by_contra! hn
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos hBp.le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (sq_nonneg (eval y f)))
    linarith [hA y]
  have hyc : y ∈ c := closureRegion s hso hyf hy.2
  refine ⟨y, hyc, ?_⟩
  have hno : IsOpen {z : Fin n → ℝ | N z < R} :=
    isOpen_lt (continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)) continuous_const
  have hcopen : IsOpen c := hso.connectedComponentIn
  change IsLocalMax (fun z => eval z g) y
  filter_upwards [hno.mem_nhds hyn, hcopen.mem_nhds hyc] with z hz hz'
  exact hmax ⟨(show N z < R from hz).le, subset_closure hz'⟩

theorem countRegions {n : ℕ} {ι : Type} [Fintype ι] (f : MvPolynomial (Fin n) ℝ)
    (x : ι → Fin n → ℝ) (hx : ∀ a, eval (x a) f ≠ 0)
    (hi : Function.Injective (fun a => connectedComponentIn {z | eval z f ≠ 0} (x a))) :
    Fintype.card ι ≤ (2*f.totalDegree+3)^n := by
  classical
  let s := {z : Fin n → ℝ | eval z f ≠ 0}
  let M := 2*f.totalDegree+3
  obtain ⟨p, hp, hh⟩ := makeCritical f x hx
  choose y hy hmax using hh
  have hiy : Function.Injective y := by
    intro a b hab
    apply hi
    change connectedComponentIn s (x a) = connectedComponentIn s (x b)
    rw [connectedComponentIn_eq (hy a), connectedComponentIn_eq (hy b), hab]
  let D : ℝ := ((M+1 : ℕ) : ℝ)
  let q (i : Fin n) := C D⁻¹ * pderiv i p
  have hD : D ≠ 0 := by dsimp [D]; positivity
  apply boundZeros y hiy M q
  · intro i
    have h := totalDegree_mul (C (σ := Fin n) D⁻¹) (pderiv i p)
    simp only [totalDegree_C, zero_add] at h
    exact h.trans_lt ((partialDeg p i).trans_lt (hp.trans_lt (by dsimp [M]; omega)))
  · intro a i
    have he := criticalAt _ _ (hmax a) i
    change eval (y a) (pderiv i (p - ∑ j : Fin n, X j ^ (M+1))) = 0 at he
    simp only [map_sub, evalPenalty] at he
    change eval (y a) (pderiv i p) - D * y a i ^ M = 0 at he
    simp only [q, map_mul, eval_C, ← div_eq_inv_mul]
    apply (eq_div_iff hD).2
    linarith [he]

theorem componentsFinite {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    {c | ∃ x : Fin n → ℝ, eval x f ≠ 0 ∧ c = connectedComponentIn {z | eval z f ≠ 0} x}.Finite := by
  classical
  let s := {z : Fin n → ℝ | eval z f ≠ 0}
  let T := {c | ∃ x ∈ s, c = connectedComponentIn s x}
  change T.Finite
  by_contra! hn
  letI : Infinite T := hn.to_subtype
  let e := Infinite.natEmbedding T
  let K := (2*f.totalDegree+3)^n
  let c (a : Fin (K+1)) : T := e a.val
  have hc : Function.Injective c := fun a b h => Fin.ext (e.injective h)
  have hx (a : Fin (K+1)) : ∃ x ∈ s, (c a).val = connectedComponentIn s x := (c a).property
  choose x hx he using hx
  have hi : Function.Injective (fun a => connectedComponentIn s (x a)) := by
    intro a b hab
    apply hc
    apply Subtype.ext
    rw [he a, he b]
    exact hab
  have hh := countRegions f x hx hi
  simp only [Fintype.card_fin] at hh
  change K+1 ≤ K at hh
  omega

theorem transferComponents {n : ℕ} (s : Set (Fin n → ℝ))
    (hs : {c | ∃ x ∈ s, c = connectedComponentIn s x}.Finite) :
    {c | ∃ x ∈ (WithLp.equiv 2 (Fin n → ℝ)) ⁻¹' s,
      c = connectedComponentIn ((WithLp.equiv 2 (Fin n → ℝ)) ⁻¹' s) x}.Finite := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  change {c | ∃ x ∈ e ⁻¹' s, c = connectedComponentIn (e ⁻¹' s) x}.Finite
  apply (hs.image (fun c => e.symm '' c)).subset
  rintro c ⟨x, hx, rfl⟩
  refine ⟨connectedComponentIn s (e x), ⟨e x, hx, rfl⟩, ?_⟩
  have h₁ := e.symm.continuous.continuousOn.image_connectedComponentIn_subset (show e x ∈ s from hx)
  have h₂ := e.continuous.continuousOn.image_connectedComponentIn_subset hx
  have he : e.symm '' s = e ⁻¹' s := e.toEquiv.image_symm_eq_preimage _
  have he' : e '' (e ⁻¹' s) = s := e.surjective.image_preimage _
  rw [he, e.symm_apply_apply] at h₁
  rw [he'] at h₂
  refine Subset.antisymm h₁ ?_
  intro y hy
  exact ⟨e y, h₂ ⟨y, hy, rfl⟩, e.symm_apply_apply y⟩

theorem boundedPolyFinite (n d H : ℕ) :
    {p : MvPolynomial (Fin n) ℤ | p.totalDegree ≤ d ∧
      ∀ m, (p.coeff m).natAbs ≤ H}.Finite := by
  classical
  let ρ (a : Fin n → Fin (d+1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  let T := {p : MvPolynomial (Fin n) ℤ | p.totalDegree ≤ d ∧
      ∀ m, (p.coeff m).natAbs ≤ H}
  let U := Set.Icc (-(H : ℤ)) (H : ℤ)
  have hU : U.Finite := Set.finite_Icc _ _
  letI : Fintype U := hU.fintype
  let enc (p : T) (a : Fin n → Fin (d+1)) : U :=
    ⟨p.val.coeff (ρ a), by
      have h := p.property.2 (ρ a)
      change -(H : ℤ) ≤ _ ∧ _ ≤ (H : ℤ)
      omega⟩
  have aux (p : T) (m : Fin n →₀ ℕ) (hm : ¬ ∀ i, m i ≤ d) : p.val.coeff m = 0 := by
    by_contra h
    have hs : m ∈ p.val.support := MvPolynomial.mem_support_iff.mpr h
    push Not at hm
    obtain ⟨i, hi⟩ := hm
    have hi' : m i ≤ p.val.degreeOf i := MvPolynomial.le_degreeOf_of_mem_support i hs
    exact (not_lt_of_ge (hi'.trans ((degreeOf_le_totalDegree _ _).trans p.property.1))) hi
  have he : Function.Injective enc := by
    intro p q h
    apply Subtype.ext
    ext m
    by_cases hm : ∀ i, m i ≤ d
    · let a : Fin n → Fin (d+1) := fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
      have ha : ρ a = m := by ext i; simp [ρ, a]
      have hv := congrArg Subtype.val (congrFun h a)
      change p.val.coeff (ρ a) = q.val.coeff (ρ a) at hv
      simpa [ha] using hv
    · rw [aux p m hm, aux q m hm]
  letI : Finite T := Finite.of_injective enc he
  exact Set.toFinite T

theorem uniformRealPos {ι : Type*} [Finite ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ b : ℝ, 0 < b ∧ ∀ i, b ≤ v i := by
  classical
  letI := Fintype.ofFinite ι
  by_cases h : Nonempty ι
  · letI := h
    let t := Finset.univ.image v
    have ht : t.Nonempty := Finset.univ_nonempty.image _
    refine ⟨t.min' ht, ?_, fun i => Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (t.min'_mem ht)
    exact hi ▸ hv i
  · exact ⟨1, by norm_num, fun i => (h ⟨i⟩).elim⟩

theorem euclidPositive {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (hs : IsOpen s) (hf : {c | ∃ x ∈ s, c = connectedComponentIn s x}.Finite) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ s, ENNReal.ofReal b ≤ volume (connectedComponentIn s x) := by
  classical
  let T := {c | ∃ x ∈ s, c = connectedComponentIn s x}
  letI : Finite T := hf
  have hpos (c : T) : 0 < volume c.val := by
    obtain ⟨x, hx, he⟩ := c.property
    rw [he]
    exact (hs.connectedComponentIn).measure_pos _ ⟨x, mem_connectedComponentIn hx⟩
  have hw (c : T) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ volume c.val := by
    by_cases htop : volume c.val = ⊤
    · exact ⟨1, by norm_num, by simp [htop]⟩
    · exact ⟨(volume c.val).toReal, ENNReal.toReal_pos (hpos c).ne' htop,
        (ENNReal.ofReal_toReal htop).le⟩
  choose r hr hle using hw
  obtain ⟨b, hb, h⟩ := uniformRealPos r hr
  exact ⟨b, hb, fun x hx => (ENNReal.ofReal_le_ofReal (h ⟨_, x, hx, rfl⟩)).trans (hle ⟨_, x, hx, rfl⟩)⟩

theorem polyPositive {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    let s : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | eval₂ (Int.castRingHom ℝ) (fun i => x i) f ≠ 0}
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ s, ENNReal.ofReal b ≤ volume (connectedComponentIn s x) := by
  let p := MvPolynomial.map (Int.castRingHom ℝ) f
  let t := {z : Fin n → ℝ | eval z p ≠ 0}
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  have he : e ⁻¹' t = {x : EuclideanSpace ℝ (Fin n) | eval₂ (Int.castRingHom ℝ) (fun i => x i) f ≠ 0} := by
    ext x
    change (eval (fun i => x i) p ≠ 0) ↔ _
    simp only [p, MvPolynomial.eval_map, mem_setOf_eq]
  simp only [← he]
  apply euclidPositive
  · exact (isOpen_ne_fun (mvEvalContinuous p) continuous_const).preimage e.continuous
  · exact transferComponents t (componentsFinite p)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_160018.main := by
  classical
  intro n d H
  let T := {p : MvPolynomial (Fin n) ℤ | p.totalDegree ≤ d ∧
      ∀ m, (p.coeff m).natAbs ≤ H}
  letI : Finite T := OMA.boundedPolyFinite n d H
  have hp (p : T) := OMA.polyPositive p.val
  choose r hr hv using hp
  obtain ⟨b, hb, h⟩ := OMA.uniformRealPos r hr
  refine ⟨b, hb, ?_⟩
  intro p hp₁ hp₂ s x hx
  let q : T := ⟨p, hp₁, hp₂⟩
  exact (ENNReal.ofReal_le_ofReal (h q)).trans (hv q x hx)