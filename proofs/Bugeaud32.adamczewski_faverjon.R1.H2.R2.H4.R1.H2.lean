import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1
import Mathlib

-- Credit: @meishijin10086

open scoped BigOperators

private lemma monomial_linearIndependent {ι : Type*} {g : ι → ℝ}
    (hg : AlgebraicIndependent ℚ g) :
    LinearIndependent ℚ (fun d : ι →₀ ℕ => d.prod (fun i k => g i ^ k)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs d hd
  have hQ : MvPolynomial.aeval g (∑ e ∈ s, MvPolynomial.monomial e (c e)) = 0 := by
    rw [map_sum, ← hs]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.aeval_monomial, eq_ratCast, ← Rat.smul_def]
  have hzero : (∑ e ∈ s, MvPolynomial.monomial e (c e)) = 0 :=
    (algebraicIndependent_iff.mp hg) _ hQ
  have hc := congrArg (MvPolynomial.coeff d) hzero
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
  simp only [MvPolynomial.coeff_monomial] at hc
  rwa [Finset.sum_eq_single d (fun e _ hed => if_neg hed) (fun h => (h hd).elim), if_pos rfl] at hc

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H4_R1.H2 := by
  classical
  intro r q n v w hblk P hP
  let T := Set.range q
  let fib : Fin r → T := fun i => ⟨q i, ⟨i, rfl⟩⟩
  let g : Fin r → ℝ := fun i => ∑ u : Fin (n i), (w i u : ℝ) * v i u
  let sg : ∀ t : T, ℝ →ₐ[ℚ] PiTensorProduct ℚ (fun _ : T => ℝ) := fun t =>
    PiTensorProduct.singleAlgHom (R := ℚ) (A := fun _ : T => ℝ) t
  let Φ : MvPolynomial (Σ j : Fin r, Fin (n j)) ℚ →ₐ[ℚ] PiTensorProduct ℚ (fun _ : T => ℝ) :=
    MvPolynomial.aeval (fun p : Σ j : Fin r, Fin (n j) => sg (fib p.1) (v p.1 p.2))
  have hker : ∀ S', (∃ (t : T) (U : MvPolynomial (Σ i : {i : Fin r // q i = t.1}, Fin (n i.1)) ℚ),
      S' = MvPolynomial.rename
        (fun p : Σ i : {i : Fin r // q i = t.1}, Fin (n i.1) =>
          (⟨p.1.1, p.2⟩ : Σ j : Fin r, Fin (n j))) U ∧
      MvPolynomial.aeval (fun p => v p.1.1 p.2) U = 0) → Φ S' = 0 := by
    rintro _ ⟨t, U, rfl, hU⟩
    have h2 : sg t (MvPolynomial.aeval (fun p : Σ i : {i : Fin r // q i = t.1}, Fin (n i.1) =>
          v p.1.1 p.2) U) =
        MvPolynomial.aeval (fun p : Σ i : {i : Fin r // q i = t.1}, Fin (n i.1) =>
          sg t (v p.1.1 p.2)) U := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    change MvPolynomial.aeval _ (MvPolynomial.rename _ U) = 0
    rw [MvPolynomial.aeval_rename]
    have hfn : ((fun p : Σ j : Fin r, Fin (n j) => sg (fib p.1) (v p.1 p.2)) ∘
        (fun p : Σ i : {i : Fin r // q i = t.1}, Fin (n i.1) =>
          (⟨p.1.1, p.2⟩ : Σ j : Fin r, Fin (n j)))) =
        (fun p : Σ i : {i : Fin r // q i = t.1}, Fin (n i.1) => sg t (v p.1.1 p.2)) := by
      funext p
      have hft : fib p.1.1 = t := Subtype.ext p.1.2
      simp only [Function.comp_apply, hft]
    rw [hfn, ← h2, hU, map_zero]
  have h0 : Φ (MvPolynomial.bind₁
      (fun i : Fin r => ∑ u : Fin (n i), MvPolynomial.C (w i u) *
        MvPolynomial.X (⟨i, u⟩ : Σ j : Fin r, Fin (n j))) P) = 0 :=
    (RingHom.mem_ker).mp ((Ideal.span_le (I := RingHom.ker Φ)).mpr
      (fun S' hS' => (RingHom.mem_ker).mpr (hker S' hS')) hP)
  have hfun : (fun i : Fin r => Φ (∑ u : Fin (n i), MvPolynomial.C (w i u) *
        MvPolynomial.X (⟨i, u⟩ : Σ j : Fin r, Fin (n j)))) =
      fun i : Fin r => sg (fib i) (g i) := by
    funext i
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_mul]
    have hc : Φ (MvPolynomial.C (w i u)) = sg (fib i) ((w i u : ℝ)) := by
      rw [← eq_ratCast (algebraMap ℚ ℝ) (w i u), AlgHom.commutes,
        ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    rw [hc]
    congr 1
    exact MvPolynomial.aeval_X _ _
  have hΨ0 : MvPolynomial.aeval (fun i : Fin r => sg (fib i) (g i)) P = 0 := by
    rw [← hfun, ← MvPolynomial.aeval_bind₁]
    exact h0
  let mon : ∀ t : T, ({i : Fin r // q i = t.1} →₀ ℕ) → ℝ :=
    fun t d => d.prod (fun i k => (g i.1) ^ k)
  have hli : ∀ t : T, LinearIndependent ℚ (mon t) :=
    fun t => monomial_linearIndependent (hblk t)
  have hs : ∀ t : T, LinearIndepOn ℚ id (Set.range (mon t)) :=
    fun t => (linearIndepOn_id_range_iff (hli t).injective).mpr (hli t)
  let b : ∀ t : T, Module.Basis ((hs t).extend (Set.subset_univ _)) ℚ ℝ :=
    fun t => Module.Basis.extend (hs t)
  let BT := Basis.piTensorProduct b
  let slice : ∀ (e : Fin r →₀ ℕ) (t : T), {i : Fin r // q i = t.1} →₀ ℕ :=
    fun e t => Finsupp.equivFunOnFinite.symm (fun j => e j.1)
  let p : (Fin r →₀ ℕ) → (∀ t : T, (hs t).extend (Set.subset_univ _)) :=
    fun e t => ⟨mon t (slice e t), Module.Basis.subset_extend (hs t) ⟨slice e t, rfl⟩⟩
  have hp : Function.Injective p := by
    intro e e' h
    ext i
    have ht : mon (fib i) (slice e (fib i)) = mon (fib i) (slice e' (fib i)) :=
      congrArg (fun f => ((f (fib i) : ℝ))) h
    have hslice : slice e (fib i) = slice e' (fib i) := (hli (fib i)).injective ht
    simpa [slice] using congrArg (fun d => d ⟨i, rfl⟩) hslice
  have hmon : ∀ e, BT (p e) = PiTensorProduct.tprod ℚ (fun t : T => mon t (slice e t)) := by
    intro e
    rw [Basis.piTensorProduct_apply]
    congr 1
    funext t
    exact Module.Basis.extend_apply_self (hs t) _
  have hprod : ∀ e : Fin r →₀ ℕ, e.prod (fun i k => (sg (fib i) (g i)) ^ k) =
      PiTensorProduct.tprod ℚ (fun t : T => mon t (slice e t)) := by
    intro e
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    have hfib_prod : (∏ i : Fin r, (sg (fib i) (g i)) ^ e i) =
        ∏ t : T, sg t (mon t (slice e t)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fib) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun t _ => ?_
      simp_rw [← map_pow]
      rw [Finset.prod_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]), ← map_prod]
      congr 1
      dsimp only [mon, slice]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Finset.prod_bij (fun (i : Fin r) (hi : i ∈ Finset.univ.filter (fun x => fib x = t)) =>
          (⟨i, congrArg Subtype.val (Finset.mem_filter.mp hi).2⟩ : {i : Fin r // q i = t.1}))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext j.2⟩, Subtype.ext rfl⟩)
        (fun _ _ => by simp)
    rw [hfib_prod]
    simp only [sg, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
    rw [← PiTensorProduct.tprod_prod, Finset.univ_prod_mulSingle]
  have hΨ : MvPolynomial.aeval (fun i : Fin r => sg (fib i) (g i)) P =
      ∑ d ∈ P.support, MvPolynomial.coeff d P • (BT ∘ p) d := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, hprod d, Function.comp_apply, hmon d, ← Algebra.smul_def]
  by_contra hne
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.mp hne
  rw [hΨ] at hΨ0
  exact he (linearIndependent_iff'.mp (BT.linearIndependent.comp p hp) P.support
    (fun d => MvPolynomial.coeff d P) hΨ0 e (MvPolynomial.mem_support_iff.mpr he))
