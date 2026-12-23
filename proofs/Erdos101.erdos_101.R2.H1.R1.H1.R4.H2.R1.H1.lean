import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R1
import Mathlib

/-! References.
* O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: The Elekes-Szabo theorem revisited,
  Duke Math. J. 165 (2016), no. 18, 3517-3566, doi:10.1215/00127094-3674103, arXiv:1504.05012.
  The proper collinear triple bound used here is a self-contained proof of the qualitative real-sample form of that theorem. -/

/-!
The cubic regime of four-point-line sparsity.
Use the real projective Weierstrass chart on an absolutely irreducible cubic.
In the reducible case every proper line with three cubic points meets the real
trace of a linear factor, which has at most four points of the sample.
-/

/-
A double-grid incidence bound for short Weierstrass cubics.

Screen a linear number of degenerate center pairs, associate endpoint equations
to the remaining two-edge walks, then combine bounded fibers and grid incidences
with Cauchy–Schwarz.
-/

section
open EuclideanGeometry MvPolynomial
open scoped Classical
abbrev BiPoly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K
abbrev SampleLine := AffineSubspace ℝ ℝ²
abbrev NoFive (W : Finset ℝ²) := NonCollinearFor 5 (W : Set ℝ²)
abbrev Seeded (W : Finset ℝ²) (G : BiPoly ℝ) (L : SampleLine) : Prop :=
  L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
    (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3
end
namespace A5Algebra
open MvPolynomial
open scoped BigOperators
theorem p173 {σ τ K : Type*} [CommSemiring K]
    (F : MvPolynomial σ K) (v : σ → MvPolynomial τ K)
    (hv : ∀ i, (v i).totalDegree ≤ 1) :
    (aeval v F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum (g := m) fun i _ => ?_).trans ?_)
  · exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))
  · exact le_totalDegree hm
theorem p174 {σ K : Type*} [CommSemiring K]
    {F : MvPolynomial σ K} (i : σ) (h : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  classical
  have hstep (m : σ →₀ ℕ) (hm : m ∈ (pderiv i F).support) : m.degree + 1 ≤ F.totalDegree := by
    have hm' := mem_support_iff.mp hm
    rw [coeff_pderiv] at hm'
    have hbound := le_totalDegree (mem_support_iff.mpr
      (fun hz => hm' (by rw [hz, zero_mul])) : m + Finsupp.single i 1 ∈ F.support)
    change (m + Finsupp.single i 1).degree ≤ F.totalDegree at hbound
    simpa only [map_add, Finsupp.degree_single] using hbound
  obtain ⟨m, hm⟩ := support_nonempty.mpr h
  have hpos : 0 < F.totalDegree := by have := hstep m hm; omega
  exact Finset.sup_lt_iff hpos |>.mpr (fun d hd => hstep d hd)
end A5Algebra
section
namespace A5Split
open EuclideanGeometry MvPolynomial
open scoped Classical
abbrev turnCap : ℕ := 12 * 189 ^ 2
def H4 : Prop := by
  classical
  exact ∀ {α β γ : Type} [DecidableEq β] [DecidableEq γ] (V : Finset α) (adj : α → Finset α)
    (bad : Finset β) (inc : Finset γ) (exceptional : (Σ _ : α, α × α) → Prop)
    [DecidablePred exceptional]
    (badKey : (Σ _ : α, α × α) → β) (goodKey : (Σ _ : α, α × α) → γ),
    let walks := V.sigma (fun y => (adj y).product (adj y))
    let wb := walks.filter exceptional
    let wg := walks.filter (fun w => ¬ exceptional w)
    (∀ w ∈ wb, badKey w ∈ bad) →
    (∀ w ∈ wg, goodKey w ∈ inc) →
    (∀ b ∈ bad, (wb.filter (fun w => badKey w = b)).card ≤ 4) →
    (∀ i ∈ inc, (wg.filter (fun w => goodKey w = i)).card ≤ turnCap) →
    (∑ y ∈ V, (adj y).card) ^ 2 ≤ V.card * (4 * bad.card + turnCap * inc.card)
end A5Split
end
section
namespace Erdos101.Hypergraph
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
theorem p572 {f g : Polynomial (K[X])}
    (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) {x y : K}
    (hf : f.evalEval x y = 0) (hg : g.evalEval x y = 0) :
    (f.resultant g).eval x = 0 := by
  obtain ⟨u, v, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hdeg
  have h' := congrArg (evalEval x y) h
  simpa only [evalEval_add, evalEval_mul, hf, hg, zero_mul, add_zero, evalEval_C] using h'.symm
theorem p706 {f g : Polynomial (K[X])} {m n : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ m)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ n) :
    (f.resultant g m n).natDegree ≤ m * n := by
  let w (j : Fin (m + n)) : ℕ := if (j : ℕ) < m then n else 0
  have hentry (i j : Fin (m + n)) (hne : f.sylvester g m n i j ≠ 0) :
      (f.sylvester g m n i j).natDegree + (i : ℕ) ≤ (j : ℕ) + w j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      have hj : (j : ℕ) < m := j.isLt
      simp only [w, Fin.val_castAdd, if_pos hj]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hg ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      have hj : ¬ m + (j : ℕ) < m := by omega
      simp only [w, Fin.val_natAdd, if_neg hj, add_zero]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hf ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
  have hweight : (∑ j, w j) = m * n := by
    rw [Fin.sum_univ_add]
    have hw₁ (j : Fin m) : w (j.castAdd n) = n := by simp [w, j.isLt]
    have hw₂ (j : Fin n) : w (j.natAdd m) = 0 := by
      have h : ¬ m + (j : ℕ) < m := by omega
      simp [w, h]
    simp [hw₁, hw₂]
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let a (j : Fin (m + n)) : K[X] := f.sylvester g m n (σ j) j
  have hprod : (∏ j, a j).natDegree ≤ m * n := by
    by_cases hz : ∃ j, a j = 0
    · obtain ⟨j, h⟩ := hz
      rw [Finset.prod_eq_zero (mem_univ j) h, natDegree_zero]
      exact Nat.zero_le _
    · push Not at hz
      apply (natDegree_prod_le _ a).trans
      have hsum := sum_le_sum (s := (univ : Finset (Fin (m + n))))
        (fun j _ => hentry (σ j) j (hz j))
      simp only [sum_add_distrib, hweight, Equiv.sum_comp σ (fun j : Fin (m + n) => (j : ℕ))] at hsum
      exact Nat.le_of_add_le_add_right (hsum.trans_eq (Nat.add_comm _ _))
  obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa only [hs, one_smul, a] using hprod
  · simpa only [hs, Units.neg_smul, one_smul, natDegree_neg, a] using hprod
theorem p475 {f g : Polynomial (K[X])} {S : Finset (K × K)}
    (hf : f.Monic) (hfi : Irreducible f) (hfg : ¬ f ∣ g)
    (hfc : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ f.natDegree)
    (hgc : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ g.natDegree)
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0)
    (hinj : Set.InjOn Prod.fst (S : Set (K × K))) :
    S.card ≤ f.natDegree * g.natDegree := by
  have hn : f.natDegree ≠ 0 := fun h => hfi.not_isUnit (by simp [eq_one_of_monic_natDegree_zero hf h])
  let a := algebraMap K[X] (FractionRing K[X])
  have ha : Function.Injective a := IsFractionRing.injective K[X] (FractionRing K[X])
  have hi : Irreducible (f.map a) := hf.irreducible_iff_irreducible_map_fraction_map.mp hfi
  have hc : IsCoprime (f.map a) (g.map a) :=
    hi.coprime_iff_not_dvd.mpr (fun h => hfg (hf.isPrimitive.dvd_of_fraction_map_dvd_fraction_map h))
  have hR : f.resultant g ≠ 0 := by
    have hn := Polynomial.resultant_ne_zero _ _ hc
    rw [Polynomial.natDegree_map_eq_of_injective ha,
      Polynomial.natDegree_map_eq_of_injective ha, Polynomial.resultant_map_map] at hn
    exact fun h => hn (by simp [h])
  have hi : S.image Prod.fst ⊆ (f.resultant g).roots.toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hfz, hgz⟩ := hS p hp
    exact Multiset.mem_toFinset.mpr ((mem_roots hR).mpr
      (p572 (Or.inl hn) hfz hgz))
  calc
    S.card = (S.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ (f.resultant g).roots.toFinset.card := card_le_card hi
    _ ≤ (f.resultant g).natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ ≤ _ := p706 hfc hgc
end Erdos101.Hypergraph
end
section
namespace Erdos101.Hypergraph
open MvPolynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
private abbrev Plane (K : Type*) [Field K] := BiPoly K
private noncomputable def shearHom (t : K) : Plane K →ₐ[K] Plane K :=
  aeval ![X 0, X 1 + C t * X 0]
noncomputable def planeShear (t : K) : Plane K ≃ₐ[K] Plane K :=
  AlgEquiv.ofAlgHom (shearHom t) (shearHom (-t))
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
private theorem p408 (t : K) (p : Plane K) : planeShear t p = shearHom t p := rfl
theorem p569 (t u v : K) (p : Plane K) :
    eval ![v, u] (planeShear t p) = eval ![v, u + t * v] p := by
  have h : (aeval ![v, u]).comp (shearHom t) = (aeval ![v, u + t * v] :
      Plane K →ₐ[K] K) := by
    ext i
    fin_cases i <;> simp [shearHom]
  exact DFunLike.congr_fun h p
private theorem degree_two (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
theorem p280 (t : K) (p : Plane K) :
    (planeShear t p).totalDegree ≤ p.totalDegree := by
  rw [p408, shearHom]
  apply A5Algebra.p173
  intro i
  fin_cases i
  · simp
  · exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
noncomputable def p17 (K : Type*) [Field K] :
    Plane K ≃ₐ[K] Polynomial (Polynomial K) :=
  (finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))
@[simp] private theorem p823 :
    p17 K (X 0) = Polynomial.X := by
  simp [p17, finSuccEquiv_X_zero]
@[simp] private theorem p822 :
    p17 K (X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (finSuccEquiv K 1 (X ((0 : Fin 1).succ))) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  simp [uniqueAlgEquiv]
@[simp] private theorem p821 (c : K) :
    p17 K (C c) = Polynomial.C (Polynomial.C c) := by
  simpa only [MvPolynomial.algebraMap_eq, Polynomial.coe_algebraMap_eq_CC] using
    (p17 K).commutes c
private theorem p574 (u v : K) (p : Plane K) :
    (p17 K p).evalEval u v = eval ![v, u] p := by
  have h : (Polynomial.aevalAeval u v).comp (p17 K).toAlgHom =
      (aeval ![v, u] : Plane K →ₐ[K] K) := by
    ext i
    fin_cases i
    · change Polynomial.aevalAeval u v (p17 K (X 0)) = aeval ![v, u] (X 0)
      simp
    · change Polynomial.aevalAeval u v (p17 K (X 1)) = aeval ![v, u] (X 1)
      simp
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    aeval_eq_eval] using DFunLike.congr_fun h p
private theorem p707 (p : MvPolynomial (Fin 1) K) :
    (uniqueAlgEquiv K (Fin 1) p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  simpa using hi.not_ge (by simpa using h)
theorem p264 (p : Plane K) (i : ℕ)
    (hi : (p17 K p).coeff i ≠ 0) :
    ((p17 K p).coeff i).natDegree + i ≤ p.totalDegree := by
  have hc : (p17 K p).coeff i =
      uniqueAlgEquiv K (Fin 1) ((finSuccEquiv K 1 p).coeff i) := by
    simp [p17, Polynomial.coeff_map]
  have hn : (finSuccEquiv K 1 p).coeff i ≠ 0 := by
    intro hz
    apply hi
    simp [hc, hz]
  rw [hc]
  exact (Nat.add_le_add_right (p707 _) _).trans
    (totalDegree_coeff_finSuccEquiv_add_le p i hn)
theorem p575 (t u v : K) (p : Plane K) :
    (p17 K (planeShear t p)).evalEval (u - t * v) v = eval ![v, u] p := by
  rw [p574, p569]
  simp
private noncomputable def topSlope (p : Plane K) : Polynomial K :=
  ∑ m ∈ p.support with m.degree = p.totalDegree, Polynomial.monomial (m 1) (p.coeff m)
private theorem p434 {p : Plane K} (hp : p ≠ 0) : topSlope p ≠ 0 := by
  obtain ⟨m, hm, hdeg⟩ := exists_mem_eq_sup p.support (support_nonempty.mpr hp) Finsupp.degree
  change p.totalDegree = m.degree at hdeg
  have hm' : m ∈ p.support.filter (fun m => m.degree = p.totalDegree) := mem_filter.mpr ⟨hm, hdeg.symm⟩
  have hc : (topSlope p).coeff (m 1) = p.coeff m := by
    rw [topSlope, Polynomial.finsetSum_coeff, sum_eq_single m]
    · simp
    · intro q hq hne
      have hdiff : q 1 ≠ m 1 := by
        intro he
        have h := (mem_filter.mp hq).2.trans hdeg
        rw [degree_two, degree_two] at h
        apply hne
        ext i
        fin_cases i
        · change q 0 = m 0
          omega
        · exact he
      simp [Polynomial.coeff_monomial, hdiff]
    · exact fun h => (h hm').elim
  intro hz
  rw [hz, Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hm) hc.symm
private theorem p793 (t : K) (p : Plane K) :
    (p17 K (planeShear t p)).map (Polynomial.evalRingHom 0) =
      aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] p := by
  let φ := (Polynomial.mapAlgHom (Polynomial.aeval (0 : K))).comp (p17 K).toAlgHom
  have h : φ.comp (shearHom t) = (aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] :
      Plane K →ₐ[K] Polynomial K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change φ (shearHom t (X 0)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (0 : Fin 2))
      simp [φ, shearHom]
    · change φ (shearHom t (X 1)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (1 : Fin 2))
      simp [φ, shearHom]
  simpa [φ, p408, Polynomial.aeval_def] using DFunLike.congr_fun h p
private theorem p794 (t : K) (m : Fin 2 →₀ ℕ) (a : K) :
    aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (monomial m a) =
      Polynomial.monomial m.degree (a * t ^ m 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change Polynomial.C a * (Polynomial.X ^ m 0 * (Polynomial.C t * Polynomial.X) ^ m 1) = _
  rw [mul_pow, ← Polynomial.C_mul_X_pow_eq_monomial, degree_two, pow_add, Polynomial.C_mul,
    Polynomial.C_pow, mul_left_comm (Polynomial.X ^ m 0), mul_assoc]
private theorem p433 (t : K) (p : Plane K) :
    ((p17 K (planeShear t p)).coeff p.totalDegree).coeff 0 = (topSlope p).eval t := by
  have hc : ((p17 K (planeShear t p)).map (Polynomial.evalRingHom 0)).coeff p.totalDegree =
      ((p17 K (planeShear t p)).coeff p.totalDegree).coeff 0 := by
    rw [Polynomial.coeff_map]
    change Polynomial.eval (0 : K) _ = _
    exact (Polynomial.coeff_zero_eq_eval_zero _).symm
  rw [← hc, p793]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  simp only [p794, Polynomial.finsetSum_coeff, topSlope, Polynomial.eval_finsetSum,
    Finset.sum_filter, Polynomial.coeff_monomial]
  apply sum_congr rfl
  intro m _
  rw [p.support_sum_monomial_coeff]
  by_cases h : m.degree = p.totalDegree
  · simp only [h, if_true, Polynomial.eval_monomial]
  · simp only [h, if_false, Polynomial.eval_zero]
private theorem p761 {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    (p17 K (planeShear t p)).natDegree = p.totalDegree ∧
    (p17 K (planeShear t p)).leadingCoeff = Polynomial.C ((topSlope p).eval t) := by
  let q := p17 K (planeShear t p)
  have hc : q.coeff p.totalDegree ≠ 0 := fun hz => h (by simpa [q, hz] using (p433 t p).symm)
  have hq : q ≠ 0 := fun hz => hc (by simp [hz])
  have hd₁ := (p264 (planeShear t p) q.natDegree
    (by simpa [q] using Polynomial.leadingCoeff_ne_zero.mpr hq)).trans (p280 t p)
  have hd₂ := Polynomial.le_natDegree_of_ne_zero hc
  have hd : q.natDegree = p.totalDegree := by omega
  refine ⟨hd, ?_⟩
  have hconst : (q.coeff p.totalDegree).natDegree + p.totalDegree ≤ p.totalDegree :=
    (p264 (planeShear t p) p.totalDegree hc).trans
      (p280 t p)
  have hz : (q.coeff p.totalDegree).natDegree = 0 := by omega
  change q.leadingCoeff = _
  rw [Polynomial.leadingCoeff, hd, Polynomial.eq_C_of_natDegree_eq_zero hz, p433]
private theorem p602 [Infinite K] {f g : Plane K} (hf : f ≠ 0) (hg : g ≠ 0)
    (S : Finset (Fin 2 → K)) :
    ∃ t : K, (topSlope f).eval t ≠ 0 ∧ (topSlope g).eval t ≠ 0 ∧
      Set.InjOn (fun p => p 1 - t * p 0) (S : Set (Fin 2 → K)) := by
  let ratio (pair : (Fin 2 → K) × (Fin 2 → K)) : K :=
    (pair.1 1 - pair.2 1) / (pair.1 0 - pair.2 0)
  let bad := S.offDiag.image ratio
  let rootsF := (topSlope f).roots.toFinset
  let rootsG := (topSlope g).roots.toFinset
  obtain ⟨t, ht⟩ := (bad ∪ rootsF ∪ rootsG).exists_notMem
  rw [mem_union, mem_union, not_or, not_or] at ht
  refine ⟨t, ?_, ?_, ?_⟩
  · exact fun h => ht.1.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (p434 hf)).mpr h))
  · exact fun h => ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (p434 hg)).mpr h))
  intro p hp q hq he
  have he' : p 1 - q 1 = t * (p 0 - q 0) := by linear_combination he
  by_cases hpq : p 0 = q 0
  · have h : p 1 = q 1 := sub_eq_zero.mp (by simpa only [hpq, sub_self, mul_zero] using he')
    funext i
    fin_cases i
    · exact hpq
    · exact h
  · exfalso
    have hneq : p ≠ q := fun h => hpq (congrFun h 0)
    have hv : ratio (p, q) = t := (div_eq_iff (sub_ne_zero.mpr hpq)).mpr he'
    exact ht.1.1 (mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hneq⟩, hv⟩)
private theorem p398 {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    ∃ q : Polynomial (Polynomial K),
      Associated (p17 K (planeShear t p)) q ∧ q.Monic ∧ q.natDegree = p.totalDegree ∧
      (∀ i, q.coeff i ≠ 0 → (q.coeff i).natDegree + i ≤ q.natDegree) ∧
      ∀ u v, eval ![v, u] p = 0 → q.evalEval (u - t * v) v = 0 := by
  let r := p17 K (planeShear t p)
  let a := (topSlope p).eval t
  let q := Polynomial.C (Polynomial.C a⁻¹) * r
  obtain ⟨hdeg, hlead⟩ := p761 t h
  have ha : a⁻¹ ≠ 0 := inv_ne_zero h
  have hC : Polynomial.C a⁻¹ ≠ 0 := Polynomial.C_ne_zero.mpr ha
  have hdegq : q.natDegree = p.totalDegree := (Polynomial.natDegree_C_mul hC).trans hdeg
  have hm : q.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
    change Polynomial.C a⁻¹ * r.leadingCoeff = 1
    rw [hlead, ← Polynomial.C_mul, inv_mul_cancel₀ h, Polynomial.C_1])
  have hassoc : Associated r q :=
    (associated_unit_mul_left _ _ (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).map Polynomial.C)).symm
  refine ⟨q, hassoc, hm, hdegq, ?_, ?_⟩
  · intro i hi
    have hr : r.coeff i ≠ 0 := fun hz => hi (by simp [q, Polynomial.coeff_C_mul, hz])
    have hc : (q.coeff i).natDegree ≤ (r.coeff i).natDegree := by
      dsimp [q]
      rw [Polynomial.coeff_C_mul]
      exact Polynomial.natDegree_C_mul_le _ _
    rw [hdegq]
    exact (Nat.add_le_add_right hc i).trans
      ((p264 (planeShear t p) i hr).trans
        (p280 t p))
  · intro u v hz
    have hr : r.evalEval (u - t * v) v = 0 := (p575 t u v p).trans hz
    rw [show q = Polynomial.C (Polynomial.C a⁻¹) * r from rfl, Polynomial.evalEval_mul, hr, mul_zero]
theorem p212 [Infinite K] {f g : Plane K}
    (hf : Irreducible f) (hnd : ¬ f ∣ g)
    (S : Finset (Fin 2 → K)) (hS : ∀ z ∈ S, eval z f = 0 ∧ eval z g = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  obtain ⟨t, ht, ht', hinj⟩ := p602 hf.ne_zero (fun h : g = 0 => hnd (by simp [h])) S
  obtain ⟨F, hF, hFm, hFd, hFc, hFe⟩ := p398 t ht
  obtain ⟨G, hG, hGm, hGd, hGc, hGe⟩ := p398 t ht'
  let e := (planeShear t).trans (p17 K)
  have hFi : Irreducible F := hF.irreducible_iff.mp (hf.map e.toMulEquiv)
  have hFG : ¬ F ∣ G := by
    intro h
    have hd : e f ∣ e g := hF.dvd.trans (h.trans hG.symm.dvd)
    exact hnd (by simpa using map_dvd e.symm hd)
  let point (z : Fin 2 → K) : K × K := (z 1 - t * z 0, z 0)
  have hp : Set.InjOn point (S : Set (Fin 2 → K)) :=
    fun _ ha _ hb h => hinj ha hb (congrArg Prod.fst h)
  have hpi : Set.InjOn Prod.fst (S.image point : Set (K × K)) := by
    intro a ha b hb h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (show a ∈ S.image point from ha)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (show b ∈ S.image point from hb)
    exact congrArg point (hinj hx hy h)
  have hz : ∀ z ∈ S.image point, F.evalEval z.1 z.2 = 0 ∧ G.evalEval z.1 z.2 = 0 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have he : ![w 0, w 1] = w := by funext i; fin_cases i <;> rfl
    exact ⟨hFe _ _ (he ▸ (hS w hw).1), hGe _ _ (he ▸ (hS w hw).2)⟩
  simpa only [card_image_of_injOn hp, hFd, hGd] using
    p475 hFm hFi hFG hFc hGc hz hpi
theorem p213 [Infinite K] {f g : Plane K}
    (hf : Irreducible f) (hg : Irreducible g) (hne : ¬ Associated f g)
    (S : Finset (Fin 2 → K)) (hS : ∀ z ∈ S, eval z f = 0 ∧ eval z g = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  exact p212 hf
    (fun h => hne (hf.associated_of_dvd hg h)) S hS
end Erdos101.Hypergraph
end
section
namespace Erdos101Incidence
open Finset MvPolynomial
open scoped Classical
section Coordinates
variable {K : Type*} [Field K]
def p131 (p q r : Fin 2 → K) : K :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)
theorem p387 {p q r : Fin 2 → K} (hpq : p ≠ q) :
    r ∈ line[K, p, q] ↔ p131 p q r = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [p131, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro hz
    have he (t : K) (h0 : t * (q 0 - p 0) + p 0 = r 0)
        (h1 : t * (q 1 - p 1) + p 1 = r 1) :
        AffineMap.lineMap p q t = r := by
      funext i
      fin_cases i
      · simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using h0
      · simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using h1
    unfold p131 at hz
    by_cases h0 : q 0 = p 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h
        apply hpq
        funext i
        fin_cases i
        · exact h0.symm
        · exact (sub_eq_zero.mp h).symm
      have hr0 : r 0 - p 0 = 0 := by
        rw [h0, sub_self, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hz
        exact hz.resolve_left h1
      refine ⟨(r 1 - p 1) / (q 1 - p 1), he _ ?_ ?_⟩
      · simp [h0, sub_eq_zero.mp hr0]
      · field_simp
        ring
    · have h0' : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
      refine ⟨(r 0 - p 0) / (q 0 - p 0), he _ ?_ ?_⟩
      · field_simp
        ring
      · field_simp
        linear_combination -hz
end Coordinates
end Erdos101Incidence
end
section
namespace H3LineSection
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
private lemma exponent_sum (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
private lemma p318 {f : Fin 2 → BiPoly ℂ}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : BiPoly ℂ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := A5Algebra.p173 P f hf
private lemma p661 {G : BiPoly ℂ} (hG : Irreducible G)
    (hdeg2 : 2 ≤ G.totalDegree) {α β : ℂ} {T : Finset (Fin 2 → ℂ)}
    (hcard : G.totalDegree < T.card)
    (hT_line : ∀ p ∈ T, p 1 = α * p 0 + β)
    (hT_zero : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G = 0) : False := by
  let f : Fin 2 → BiPoly ℂ := ![X 0, X 1 + C α * X 0 + C β]
  let g : Fin 2 → BiPoly ℂ := ![X 0, X 1 - C α * X 0 - C β]
  let φ : BiPoly ℂ →ₐ[ℂ] BiPoly ℂ := MvPolynomial.aeval f
  let ψ : BiPoly ℂ →ₐ[ℂ] BiPoly ℂ := MvPolynomial.aeval g
  have hgf : ∀ P, ψ (φ P) = P := by
    intro P
    have hcomp : ψ.comp φ = AlgHom.id ℂ (BiPoly ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  have hfg : ∀ P, φ (ψ P) = P := by
    intro P
    have hcomp : φ.comp ψ = AlgHom.id ℂ (BiPoly ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  let e : BiPoly ℂ ≃ₐ[ℂ] BiPoly ℂ :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hfg) (AlgHom.ext hgf)
  let H : BiPoly ℂ := φ G
  have hH_irr : Irreducible H := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hG
  have hf_deg : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X 1 + C α * X 0 + C β : BiPoly ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [g]
    · change (X 1 - C α * X 0 - C β : BiPoly ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hH_deg : H.totalDegree = G.totalDegree := by
    apply le_antisymm (p318 hf_deg G)
    have h1 := p318 hg_deg H
    rwa [show ψ H = G from hgf G] at h1
  let h : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H
  have hh_deg : h.natDegree ≤ H.totalDegree := by
    change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).natDegree ≤ H.totalDegree
    conv_lhs => rw [H.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro d hd
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one, Polynomial.algebraMap_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have hle : d 0 + d 1 ≤ H.totalDegree := by
        simpa only [exponent_sum] using le_totalDegree hd
      omega
    · rw [zero_pow hd1, mul_zero, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hh_eval : ∀ x : ℂ, Polynomial.eval x h = MvPolynomial.eval ![x, α * x + β] G := by
    intro x
    have h1 : Polynomial.eval x h = MvPolynomial.eval ![x, 0] H := by
      have : (Polynomial.evalRingHom x).comp (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]).toRingHom =
          MvPolynomial.eval ![x, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun this H
    rw [h1]
    have h2 : (MvPolynomial.eval ![x, 0]).comp φ.toRingHom = MvPolynomial.eval ![x, α * x + β] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [φ, f]
    exact RingHom.congr_fun h2 G
  have hT_inj : Function.Injective (fun p : T => (p : (Fin 2 → ℂ)) 0) := by
    intro p q hpq
    dsimp only at hpq
    apply Subtype.ext
    ext i; fin_cases i
    · exact hpq
    · change (p : (Fin 2 → ℂ)) 1 = (q : (Fin 2 → ℂ)) 1
      rw [hT_line p.1 p.2, hT_line q.1 q.2, hpq]
  have hh_roots : ∀ p : T, Polynomial.eval ((p : (Fin 2 → ℂ)) 0) h = 0 := by
    intro p
    rw [hh_eval]
    have heq : ![(p : (Fin 2 → ℂ)) 0, α * (p : (Fin 2 → ℂ)) 0 + β] = (fun i => (p : (Fin 2 → ℂ)) i) := by
      ext i; fin_cases i
      · simp
      · change α * (p : (Fin 2 → ℂ)) 0 + β = (p : (Fin 2 → ℂ)) 1
        exact (hT_line p.1 p.2).symm
    rw [heq]
    exact hT_zero p.1 p.2
  have hh_zero : h = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hT_inj hh_roots
    rw [Fintype.card_coe]
    omega
  have hcoeff_zero : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → H.coeff d = 0 := by
    intro d hd1
    have hcoeff_h : h.coeff (d 0) = H.coeff d := by
      change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).coeff (d 0) = H.coeff d
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]) (monomial d (coeff d H))).coeff (d 0) =
          coeff d H := by
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp [hd1, Polynomial.algebraMap_eq]
      rw [Finset.sum_eq_single d]
      · exact hterm
      · intro e _ hed
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases he1 : e 1 = 0
        · rw [he1, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
          split_ifs with he0
          · exfalso; apply hed
            ext i; fin_cases i
            · exact (by omega : e 0 = d 0)
            · exact (by omega : e 1 = d 1)
          · rfl
        · simp [zero_pow he1]
      · intro hd_not
        rw [hterm]
        exact MvPolynomial.notMem_support_iff.mp hd_not
    rw [← hcoeff_h, hh_zero, Polynomial.coeff_zero]
  have hdvd : X (1 : Fin 2) ∣ H := by
    refine ⟨∑ d ∈ H.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (H.coeff d), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [H.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1_pos : 1 ≤ d 1 := by
      by_contra h0
      exact MvPolynomial.mem_support_iff.mp hd (hcoeff_zero d (by omega))
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hadd]
  have hX1_not_unit : ¬ IsUnit (X (1 : Fin 2) : BiPoly ℂ) := by
    intro hu
    have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    simp at this
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_unit : IsUnit Q := (hH_irr.isUnit_or_isUnit hQ).resolve_left hX1_not_unit
  have h1 : H.totalDegree = 1 := by
    rw [hQ, totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 1) hQ_unit.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hQ_unit).2, MvPolynomial.totalDegree_X, add_zero]
  omega
theorem prove_H2 :
  ∀ (G : BiPoly ℂ) (p q : Fin 2 → ℂ) (B : Finset (Fin 2 → ℂ)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ eval r G = 0) → B.card ≤ G.totalDegree := by
  intro G p q B hG hdeg hpq hB
  by_contra! hcard
  obtain ⟨σ, hdir⟩ : ∃ σ : Fin 2 ≃ Fin 2, q (σ 0) - p (σ 0) ≠ 0 := by
    by_cases h : q 0 = p 0
    · refine ⟨Equiv.swap 0 1, ?_⟩
      rw [Equiv.swap_apply_left, sub_ne_zero]
      intro he
      apply hpq
      ext i
      fin_cases i
      · exact h.symm
      · exact he.symm
    · exact ⟨Equiv.refl _, sub_ne_zero.mpr h⟩
  let flip (r : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => r (σ i)
  have hflip : Function.Injective flip := fun r s h => by
    funext i
    simpa [flip] using congrFun h (σ.symm i)
  let G' := MvPolynomial.renameEquiv ℂ σ.symm G
  have hG' : Irreducible G' := (MulEquiv.irreducible_iff
    (MvPolynomial.renameEquiv ℂ σ.symm).toMulEquiv).mpr hG
  have hdeg' : G'.totalDegree = G.totalDegree := MvPolynomial.totalDegree_renameEquiv _ _
  let α := (q (σ 1) - p (σ 1)) / (q (σ 0) - p (σ 0))
  let β := p (σ 1) - α * p (σ 0)
  apply p661 hG' (hdeg' ▸ hdeg) (α := α) (β := β)
    (T := B.image flip) (by simpa [hdeg', Finset.card_image_of_injective _ hflip])
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hB x hx).1
    have hx' (i) : x i = t * (q i - p i) + p i := by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using congrFun ht.symm i
    change x (σ 1) = α * x (σ 0) + β
    rw [hx' (σ 1), hx' (σ 0)]
    dsimp only [α, β]
    field_simp
    ring
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    change MvPolynomial.eval (flip x) (MvPolynomial.rename σ.symm G) = 0
    rw [MvPolynomial.eval_rename]
    simpa [flip, Function.comp_def] using (hB x hx).2
end H3LineSection
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial
open scoped Affine Classical ComplexConjugate
abbrev CPoly := BiPoly ℂ
abbrev RPoly := BiPoly ℝ
abbrev CPoint := Fin 2 → ℂ
abbrev RLine := SampleLine
def lift (p : ℝ²) : CPoint := fun i => (p i : ℂ)
def unlift (p : CPoint) : ℝ² := WithLp.toLp 2 (fun i => (p i).re)
@[simp] theorem p203 (p : ℝ²) : unlift (lift p) = p := by
  ext i
  exact Complex.ofReal_re _
theorem p39 : Function.Injective lift :=
  (show Function.LeftInverse unlift lift from p203).injective
theorem p101 (p : ℝ²) (g : RPoly) :
    eval (lift p) (MvPolynomial.map Complex.ofRealHom g) = (eval p g : ℂ) :=
  (MvPolynomial.map_eval Complex.ofRealHom p g).symm
theorem p66 (g : RPoly) :
    (MvPolynomial.map Complex.ofRealHom g).totalDegree = g.totalDegree := by
  simp only [MvPolynomial.totalDegree,
    support_map_of_injective _ (f := Complex.ofRealHom) Complex.ofReal_injective]
theorem p129 {g h : CPoly} (hgh : Associated g h) (p : CPoint) :
    eval p g = 0 ↔ eval p h = 0 := by
  obtain ⟨u, rfl⟩ := hgh
  rw [map_mul, mul_eq_zero]
  simp [(u.isUnit.map (eval p)).ne_zero]
theorem p79 {W : Finset ℝ²} {L : RLine} (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab
theorem p188 {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    lift r ∈ line[ℂ, lift p, lift q] := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(t : ℂ), ?_⟩
  funext i
  have hi := congrArg (fun z : ℝ² => z i) ht
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, lift] at hi ⊢
  exact_mod_cast hi
end A5Round2
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial
open scoped Affine Classical
noncomputable def onCurve (W : Finset ℝ²) (G : RPoly) : Finset ℝ² :=
  W.filter (fun p => eval p G = 0)
noncomputable def offCurve (W : Finset ℝ²) (G : RPoly) : Finset ℝ² :=
  W \ onCurve W G
private theorem p481 {W : Finset ℝ²} {L : RLine}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²)) : (W.filter (fun p => p ∈ L)).card = 4 := by
  rw [← Set.ncard_coe_finset]
  convert hL.2 using 2
  ext p
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, and_comm]
private theorem p716 {W : Finset ℝ²} {L : RLine} {G : RPoly} :
    (onCurve W G).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L ∧ eval p G = 0) := by
  ext p
  simp only [onCurve, mem_filter]
  tauto
theorem p357 {W : Finset ℝ²} {G : RPoly} {L : RLine}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (hG : (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3) :
    ∃! e, e ∈ offCurve W G ∧ e ∈ L := by
  let on := (onCurve W G).filter (fun p => p ∈ L)
  let all := W.filter (fun p => p ∈ L)
  have hs : on ⊆ all := by
    intro p hp
    obtain ⟨hpG, hpL⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hpG).1, hpL⟩
  have hon : on.card = 3 := by
    change ((onCurve W G).filter fun p => p ∈ L).card = 3
    rwa [p716]
  have hcard : (all \ on).card = 1 := by
    rw [card_sdiff_of_subset hs, p481 hL, hon]
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hm (p : ℝ²) : p ∈ all \ on ↔ p ∈ offCurve W G ∧ p ∈ L := by
    simp only [all, on, offCurve, mem_sdiff, mem_filter]
    tauto
  refine ⟨e, (hm e).mp (he ▸ mem_singleton_self e), ?_⟩
  intro p hp
  have hp' := (hm p).mpr hp
  rw [he] at hp'
  exact mem_singleton.mp hp'
theorem p482 {W : Finset ℝ²} {G : RPoly} {B : Finset RLine}
    (E : Finset ℝ²) (hB : ∀ L ∈ B, Seeded W G L) :
    B.card ≤ (offCurve W G \ E).card * W.card + (B.filter (fun L => ∃ e ∈ E, e ∈ L)).card := by
  let kept (L : RLine) := ∃ e ∈ E, e ∈ L
  let lost := B.filter (fun L => ¬ kept L)
  let deleted := offCurve W G \ E
  have hsubset : lost ⊆ (deleted ×ˢ W).image (fun ep => line[ℝ, ep.1, ep.2]) := by
    intro L hL
    obtain ⟨hLB, hnot⟩ := Finset.mem_filter.mp hL
    obtain ⟨hline, h3⟩ := hB L hLB
    obtain ⟨e, ⟨he, heL⟩, _⟩ := p357 hline h3
    obtain ⟨p, hp⟩ : (W.filter (fun p => p ∈ L ∧ eval p G = 0)).Nonempty :=
      Finset.card_pos.mp (by rw [h3]; decide)
    obtain ⟨hpW, hpL, hp0⟩ := Finset.mem_filter.mp hp
    have hep : e ≠ p := fun h => (Finset.mem_sdiff.mp he).2
      (h ▸ Finset.mem_filter.mpr ⟨hpW, hp0⟩)
    have heD : e ∈ deleted := Finset.mem_sdiff.mpr ⟨he, fun h => hnot ⟨e, h, heL⟩⟩
    exact Finset.mem_image.mpr ⟨(e, p), Finset.mem_product.mpr ⟨heD, hpW⟩, p79 hline heL hpL hep⟩
  have hcount := (Finset.card_le_card hsubset).trans Finset.card_image_le
  rw [Finset.card_product] at hcount
  change B.card ≤ deleted.card * W.card + (B.filter kept).card
  rw [← Finset.card_filter_add_card_filter_not (s := B) kept]
  exact (Nat.add_comm ..).le.trans (Nat.add_le_add_right hcount _)
end A5Round2
end
section
namespace A5Round2
open EuclideanGeometry MvPolynomial
open scoped Affine Classical
def p89 (g : CPoly) (x : CPoint) : Prop :=
  ∃ i, eval x (pderiv i g) ≠ 0
def ResidualAt (g : CPoly) (e x y : CPoint) : Prop :=
  y ∈ line[ℂ, x, e] ∧ eval x g = 0 ∧ eval y g = 0 ∧
    (x ≠ y ∨ ∑ i : Fin 2, (e i - x i) * eval x (pderiv i g) = 0)
end A5Round2
end
section
namespace Erdos101Incidence
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
theorem p385 {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f g : Polynomial A) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hdeg : m ≠ 0 ∨ n ≠ 0)
    {y : B} (hF : f.eval₂ φ y = 0) (hG : g.eval₂ φ y = 0) :
    φ (f.resultant g m n) = 0 := by
  obtain ⟨p, q, _, _, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg hdeg
  have he := congrArg (Polynomial.eval₂RingHom φ y) h
  simpa only [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    hF, hG, zero_mul, add_zero, eq_comm] using he
end Erdos101Incidence
end
section
namespace Erdos101Incidence
open Finset MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]
private abbrev Biv (K : Type*) [CommRing K] := Polynomial (Polynomial K)
noncomputable abbrev p30 :
    BiPoly K ≃ₐ[K] Biv K :=
  (Polynomial.Bivariate.equivMvPolynomial K).symm
noncomputable abbrev bivariate (F : BiPoly K) : Biv K :=
  p30 F
private lemma p209 (m : Fin 2 →₀ ℕ) (r : K) :
    bivariate (monomial m r) =
      Polynomial.monomial (m 1) (Polynomial.monomial (m 0) r) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero (X i)),
    Fin.prod_univ_two]
  simp [bivariate, p30, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
theorem eval_bivariate (F : BiPoly K) (x y : K) :
    (bivariate F).evalEval x y = eval ![x, y] F := by
  let e : BiPoly K ≃ₐ[K] Biv K := p30
  have h : (Polynomial.aevalAeval x y).comp e.toAlgHom =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [e, p30]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    MvPolynomial.aeval_eq_eval, e, bivariate] using DFunLike.congr_fun h F
theorem p169 {F : BiPoly K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 ≤ F.totalDegree := by
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using le_totalDegree hm
theorem p263 (F : BiPoly K) :
    (bivariate F).natDegree ≤ F.totalDegree := by
  have heq : bivariate F = ∑ m ∈ F.support, bivariate (monomial m (coeff m F)) :=
    (congrArg bivariate F.as_sum).trans (map_sum p30 _ _)
  rw [heq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [p209]
  exact Polynomial.natDegree_monomial_le _ |>.trans (by have := p169 hm; omega)
theorem p392 (F : BiPoly K) (i : ℕ) :
    ((bivariate F).coeff i).natDegree ≤ F.totalDegree := by
  have heq : bivariate F = ∑ m ∈ F.support, bivariate (monomial m (coeff m F)) :=
    (congrArg bivariate F.as_sum).trans (map_sum p30 _ _)
  rw [heq, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [p209, Polynomial.coeff_monomial]
  split
  · exact Polynomial.natDegree_monomial_le _ |>.trans (by have := p169 hm; omega)
  · simp
theorem p163 [Infinite K] {F G : BiPoly K}
    (hf : Irreducible F) (hfg : ¬ F ∣ G) (_hg : 0 < G.totalDegree)
    (S : Finset (Fin 2 → K)) (hz : ∀ p ∈ S, eval p F = 0 ∧ eval p G = 0) :
    S.card ≤ 2 * F.totalDegree * G.totalDegree := by
  exact (Erdos101.Hypergraph.p212 hf hfg S hz).trans (by
    rw [Nat.mul_assoc]
    omega)
end Erdos101Incidence
end
section
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
private def p62 (m : Fin 2 →₀ ℕ) : ℕ := m 0 + m 1
private theorem p244 (m : Fin 2 →₀ ℕ) :
    p62 m = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl),
    Fin.sum_univ_two]
  rfl
noncomputable def p3 {R : Type*} [CommRing R] (a v : R) : R[X] :=
  Polynomial.C a + Polynomial.C v * Polynomial.X
private theorem p127 {R : Type*} [CommRing R] (a v : R) :
    (p3 a v).natDegree ≤ 1 := by
  unfold p3
  exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
    ((Polynomial.natDegree_C_mul_le v Polynomial.X).trans Polynomial.natDegree_X_le)).trans
      (by simp)
private theorem p457 {R : Type*} [CommRing R] (a v : R) :
    (p3 a v).coeff 1 = v := by
  simp [p3]
noncomputable def p1 {R : Type*} [CommRing R]
    (f : BiPoly R) (a v : Fin 2 → R) : R[X] :=
  MvPolynomial.aeval (fun i => p3 (a i) (v i)) f
theorem p115 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : BiPoly R) (a v : Fin 2 → R) (t : S) :
    (p1 f a v).eval₂ φ t =
      MvPolynomial.eval₂ φ (fun i => φ (a i) + φ (v i) * t) f := by
  let e : BiPoly R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun i => p3 (a i) (v i))
  have he : (Polynomial.eval₂RingHom φ t).comp e.toRingHom =
      MvPolynomial.eval₂Hom φ (fun i => φ (a i) + φ (v i) * t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, Polynomial.algebraMap_eq]
    · intro i
      simp [e, p3]
  exact RingHom.congr_fun he f
private theorem p389 {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((p3 (a 0) (v 0)) ^ m 0 *
      (p3 (a 1) (v 1)) ^ m 1).natDegree ≤ p62 m := by
  apply Polynomial.natDegree_mul_le_of_le
  · simpa using Polynomial.natDegree_pow_le_of_le (m 0) (p127 (a 0) (v 0))
  · simpa using Polynomial.natDegree_pow_le_of_le (m 1) (p127 (a 1) (v 1))
private theorem p702 {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((p3 (a 0) (v 0)) ^ m 0 *
      (p3 (a 1) (v 1)) ^ m 1).coeff (p62 m) =
        v 0 ^ m 0 * v 1 ^ m 1 := by
  have h₀ : ((p3 (a 0) (v 0)) ^ m 0).natDegree ≤ m 0 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 0) (p127 (a 0) (v 0))
  have h₁ : ((p3 (a 1) (v 1)) ^ m 1).natDegree ≤ m 1 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 1) (p127 (a 1) (v 1))
  rw [p62, Polynomial.coeff_mul_add_eq_of_natDegree_le h₀ h₁]
  have h (i : Fin 2) : ((p3 (a i) (v i)) ^ m i).coeff (m i) = v i ^ m i := by
    simpa [p457] using
      (Polynomial.coeff_pow_of_natDegree_le (m := m i) (p127 (a i) (v i)))
  rw [h 0, h 1]
theorem p121 {R : Type*} [CommRing R]
    (f : BiPoly R) (a v : Fin 2 → R) :
    (p1 f a v).natDegree ≤ f.totalDegree := by
  unfold p1
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((p389 a v m).trans
    (by rw [p244]; exact MvPolynomial.le_totalDegree hm))
theorem p91 {R : Type*} [CommRing R]
    (f : BiPoly R) (a v : Fin 2 → R) :
    (p1 f a v).coeff f.totalDegree =
      ∑ m ∈ f.support.filter (fun m => p62 m = f.totalDegree),
        f.coeff m * (v 0 ^ m 0 * v 1 ^ m 1) := by
  have hsum : p1 f a v = ∑ m ∈ f.support,
      MvPolynomial.aeval (fun i => p3 (a i) (v i)) (monomial m (f.coeff m)) := by
    unfold p1
    conv_lhs => rw [f.as_sum, map_sum]
  rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  by_cases h : p62 m = f.totalDegree
  · rw [if_pos h, ← h, p702]
  · rw [if_neg h]
    have hle : p62 m ≤ f.totalDegree := by
      rw [p244]
      exact MvPolynomial.le_totalDegree hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((p389 a v m).trans_lt
      (lt_of_le_of_ne hle h)), mul_zero]
noncomputable def p5 {K : Type*} [Field K] (f : BiPoly K) : K[X] :=
  ∑ m ∈ f.support.filter (fun m => p62 m = f.totalDegree),
    Polynomial.monomial (m 0) (f.coeff m * (-1) ^ m 0)
theorem p239 {K : Type*} [Field K] (f : BiPoly K)
    (a : Fin 2 → K) (s : K) :
    (p5 f).eval s = (p1 f a ![-s, 1]).coeff f.totalDegree := by
  rw [p5, Polynomial.eval_finsetSum, p91]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [← neg_one_mul s, mul_pow, mul_assoc]
theorem p104 {K : Type*} [Field K]
    {f : BiPoly K} (hn : f ≠ 0) :
    p5 f ≠ 0 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support
    (MvPolynomial.support_nonempty.mpr hn) (fun d => d.sum (fun _ e => e))
  have hmax' : p62 m = f.totalDegree := by
    rw [p244, MvPolynomial.totalDegree]
    exact hmax.symm
  have hmem : m ∈ f.support.filter (fun j => p62 j = f.totalDegree) :=
    Finset.mem_filter.mpr ⟨hm, hmax'⟩
  have hcoeff : (p5 f).coeff (m 0) = f.coeff m * (-1) ^ m 0 := by
    rw [p5, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro j hj hne
      have hj0 : j 0 ≠ m 0 := by
        intro he
        have hjMax := (Finset.mem_filter.mp hj).2
        apply hne
        ext i
        fin_cases i
        · exact he
        · change j 1 = m 1
          dsimp only [p62] at hjMax hmax'
          omega
      simp [Polynomial.coeff_monomial, hj0]
    · exact fun h => False.elim (h hmem)
  intro h
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (pow_ne_zero _ (by simp))) hcoeff.symm
noncomputable def p53 {K : Type*} [Field K]
    (f : BiPoly K) (s : K) : K[X][Y] :=
  p1 (MvPolynomial.map Polynomial.C f) ![Polynomial.X, 0] ![Polynomial.C (-s), 1]
theorem p557 {K : Type*} [Field K]
    (f : BiPoly K) (s x y : K) :
    (p53 f s).evalEval x y = MvPolynomial.eval ![x - s * y, y] f := by
  rw [← Polynomial.eval₂_evalRingHom, p53, p115,
    MvPolynomial.eval₂_eq_eval_map, MvPolynomial.map_map]
  have hC : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K := by
    apply RingHom.ext
    intro c
    simp
  rw [hC, MvPolynomial.map_id]
  have hargs : (fun i : Fin 2 => (Polynomial.evalRingHom x) (![Polynomial.X, 0] i) +
      (Polynomial.evalRingHom x) (![Polynomial.C (-s), 1] i) * y) = ![x - s * y, y] := by
    funext i
    fin_cases i
    · simp [sub_eq_add_neg]
    · simp
  rw [hargs]
private theorem p437 {K : Type*} [Field K] (f : BiPoly K) :
    (MvPolynomial.map Polynomial.C f).totalDegree = f.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ Polynomial.C_injective]
theorem p510 {K : Type*} [Field K] (f : BiPoly K) (s : K) :
    (p53 f s).coeff f.totalDegree = Polynomial.C ((p5 f).eval s) := by
  unfold p53
  nth_rw 1 [← p437 f]
  rw [p91, p437,
    MvPolynomial.support_map_of_injective _ Polynomial.C_injective, p5,
    Polynomial.eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [MvPolynomial.coeff_map, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.eval_monomial, ← map_pow, ← map_mul]
  rw [← neg_one_mul s, mul_pow, mul_assoc]
private noncomputable def p47 {K : Type*} [Field K] (s : K) :
    BiPoly K →ₐ[K] BiPoly K :=
  MvPolynomial.aeval ![X 0 - C s * X 1, X 1]
private theorem p276 {K : Type*} [Field K] (s : K) :
    (p47 (-s)).comp (p47 s) = AlgHom.id K (BiPoly K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [p47]
  · simp [p47]
noncomputable def p149 {K : Type*} [Field K] (s : K) :
    BiPoly K ≃ₐ[K] BiPoly K :=
  AlgEquiv.ofAlgHom (p47 s) (p47 (-s))
    (by simpa only [neg_neg] using p276 (-s)) (p276 s)
private theorem p440 {K : Type*} [Field K]
    (s : K) (f : BiPoly K) :
    (p47 s f).totalDegree ≤ f.totalDegree := by
  unfold p47
  apply A5Algebra.p173
  intro i
  fin_cases i
  · exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  · simp
theorem p152 {K : Type*} [Field K] (s : K)
    (f : BiPoly K) : (p149 s f).totalDegree = f.totalDegree := by
  apply le_antisymm (p440 s f)
  have h := p440 (-s) (p47 s f)
  have e := AlgHom.congr_fun (p276 s) f
  change p47 (-s) (p47 s f) = f at e
  rwa [e] at h
theorem p332 {K : Type*} [Field K] (s x y : K) (f : BiPoly K) :
    MvPolynomial.eval ![x, y] (p149 s f) =
      MvPolynomial.eval ![x - s * y, y] f := by
  have h : (MvPolynomial.eval ![x, y]).comp (p47 s).toRingHom =
      MvPolynomial.eval ![x - s * y, y] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [p47]
    · intro i
      fin_cases i <;> simp [p47]
  exact RingHom.congr_fun h f
section
variable {K : Type*} [Field K]
private theorem p703 (g : BiPoly K) (j : ℕ)
    (hj : (Erdos101Incidence.bivariate g).coeff j ≠ 0) :
    ((Erdos101Incidence.bivariate g).coeff j).natDegree + j ≤ g.totalDegree := by
  have hjd := (Polynomial.le_natDegree_of_ne_zero hj).trans (Erdos101Incidence.p263 g)
  suffices ((Erdos101Incidence.bivariate g).coeff j).natDegree ≤ g.totalDegree - j by omega
  have heq : Erdos101Incidence.bivariate g = ∑ m ∈ g.support,
      Erdos101Incidence.bivariate (monomial m (coeff m g)) :=
    (congrArg Erdos101Incidence.bivariate g.as_sum).trans (map_sum Erdos101Incidence.p30 _ _)
  rw [heq, Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [Erdos101Incidence.p209, Polynomial.coeff_monomial]
  split_ifs with he
  · have hmd := Erdos101Incidence.p169 hm
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · simp
private theorem p425 [Infinite K] (g : BiPoly K) (s : K) :
    p53 g s = Erdos101Incidence.bivariate (p149 s g) := by
  apply Polynomial.ext
  intro j
  apply Polynomial.funext
  intro x
  have he : (p53 g s).map (Polynomial.evalRingHom x) =
      (Erdos101Incidence.bivariate (p149 s g)).map (Polynomial.evalRingHom x) := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, Polynomial.map_evalRingHom_eval,
      p557, Erdos101Incidence.eval_bivariate, p332]
  simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using congrArg (fun p => p.coeff j) he
noncomputable def p12 (g : BiPoly K) (s : K) : K[X][Y] :=
  Polynomial.C (Polynomial.C ((p5 g).eval s)⁻¹) * p53 g s
theorem p122 [Infinite K] (g : BiPoly K) (s : K)
    (hs : (p5 g).eval s ≠ 0) :
    (p12 g s).Monic ∧ (p12 g s).natDegree = g.totalDegree ∧
      ∀ j, (p12 g s).coeff j ≠ 0 →
        ((p12 g s).coeff j).natDegree + j ≤ g.totalDegree := by
  let a := (p5 g).eval s
  let F := p12 g s
  have hle : F.natDegree ≤ g.totalDegree := by
    unfold F p12
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    rw [p425, ← p152 s g]
    exact Erdos101Incidence.p263 _
  have hcoeff : F.coeff g.totalDegree = 1 := by
    dsimp only [F, p12]
    rw [Polynomial.coeff_C_mul, p510]
    change Polynomial.C a⁻¹ * Polynomial.C a = 1
    rw [← map_mul, inv_mul_cancel₀ hs, map_one]
  have hdeg := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; exact one_ne_zero)
  refine ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle hcoeff, hdeg, ?_⟩
  intro j hj
  rw [show F.coeff j = Polynomial.C a⁻¹ * (p53 g s).coeff j from Polynomial.coeff_C_mul ..]
  have hz : (p53 g s).coeff j ≠ 0 := fun hz =>
    hj (by simp [p12, Polynomial.coeff_C_mul, hz])
  have hw := Nat.add_le_add_right (Polynomial.natDegree_C_mul_le a⁻¹ ((p53 g s).coeff j)) j
  apply hw.trans
  rw [p425] at hz ⊢
  exact (p703 _ _ hz).trans (le_of_eq (p152 s g))
theorem p241 {L : Type*} [Field L] (φ : K →+* L)
    (g : BiPoly K) (s : K) (hs : (p5 g).eval s ≠ 0)
    (u a : L) :
    ((p12 g s).map (Polynomial.eval₂RingHom φ u)).eval a = 0 ↔
      eval₂ φ ![u - φ s * a, a] g = 0 := by
  let ψ := Polynomial.eval₂RingHom φ u
  have hC : ψ.comp Polynomial.C = φ := by apply RingHom.ext; intro c; simp [ψ]
  have hS : (p53 g s).eval₂ ψ a = eval₂ φ ![u - φ s * a, a] g := by
    unfold p53
    rw [p115, MvPolynomial.eval₂_map, hC]
    congr 1
    funext i
    fin_cases i <;> simp [ψ, sub_eq_add_neg]
  rw [Polynomial.eval_map]
  change (Polynomial.eval₂RingHom ψ a) (p12 g s) = 0 ↔ _
  rw [p12, map_mul]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, ψ] at *
  change φ (((p5 g).eval s)⁻¹) * (p53 g s).eval₂ ψ a = 0 ↔ _
  rw [hS, mul_eq_zero, or_iff_right]
  exact fun h => hs (inv_eq_zero.mp (φ.injective (h.trans φ.map_zero.symm)))
theorem p137 (g : BiPoly K) (s : K)
    (hs : (p5 g).eval s ≠ 0) (u a : K) :
    (p12 g s).evalEval u a = 0 ↔ eval ![u - s * a, a] g = 0 := by
  have he : Polynomial.eval₂RingHom (RingHom.id K) u = Polynomial.evalRingHom u := by
    apply RingHom.ext
    intro p
    rfl
  simpa [he, Polynomial.map_evalRingHom_eval] using p241 (RingHom.id K) g s hs u a
theorem p358 [Infinite K] (g : BiPoly K) (s : K)
    (hs : (p5 g).eval s ≠ 0) :
    ∃ F : K[X][Y], F.Monic ∧ F.natDegree = g.totalDegree ∧
      (∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ F.natDegree) ∧
      ∀ x y, F.evalEval x y = 0 ↔ eval ![x - s * y, y] g = 0 := by
  obtain ⟨hm, hd, hcoeff⟩ := p122 g s hs
  exact ⟨p12 g s, hm, hd, fun j hj => hd.symm ▸ hcoeff j hj,
    p137 g s hs⟩
theorem p353 {K : Type*} [Field K] [Infinite K] (f : BiPoly K)
    (s : K) (hs : (p5 f).eval s ≠ 0) :
    ∃ P : K[X][Y], P.Monic ∧ P.natDegree = f.totalDegree ∧
      (∀ j, (P.coeff j).natDegree ≤ f.totalDegree) ∧
      ∀ x y, P.evalEval x y = 0 ↔ MvPolynomial.eval ![x - s * y, y] f = 0 := by
  obtain ⟨P, hm, hd, hcoeff, he⟩ := p358 f s hs
  refine ⟨P, hm, hd, fun j => ?_, he⟩
  by_cases hj : P.coeff j = 0
  · simp [hj]
  exact (Nat.le_add_right ..).trans ((hcoeff j hj).trans_eq hd)
end
end H3ElekesSzabo
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial H3ElekesSzabo
open scoped Affine Classical Polynomial
noncomputable def polar (g : CPoly) (e : CPoint) : CPoly :=
  C 3 * g - ∑ i : Fin 2, (X i - C (e i)) * pderiv i g
private theorem p506 (g : CPoly) (m : Fin 2 →₀ ℕ) (i : Fin 2) :
    coeff m (X i * pderiv i g) = (m i : ℂ) * coeff m g := by
  rw [coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hm : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hm)
    rw [if_pos hi, coeff_pderiv, tsub_add_cancel_of_le hle, Finsupp.tsub_apply, Finsupp.single_eq_same]
    have he : ((m i - 1 : ℕ) : ℂ) + 1 = (m i : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)
    rw [he, mul_comm]
  · simp [hi, Finsupp.notMem_support_iff.mp hi]
private theorem exponent_sum (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
private theorem p733 {g : CPoly} (hg : g.totalDegree ≤ 3) (e : CPoint) :
    (polar g e).totalDegree ≤ 2 := by
  apply Finset.sup_le_iff.mpr
  intro m hm
  by_contra! hlarge
  rw [exponent_sum] at hlarge
  have hderiv (i : Fin 2) : coeff m (pderiv i g) = 0 := by
    rw [coeff_pderiv, coeff_eq_zero_of_totalDegree_lt, zero_mul]
    change g.totalDegree < (m + Finsupp.single i 1).sum (fun _ e => e)
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), exponent_sum]
    simp only [Finsupp.sum_single_index]
    omega
  have hcoeff := mem_support_iff.mp hm
  apply hcoeff
  simp only [polar, Fin.sum_univ_two, sub_mul, coeff_sub, coeff_add, coeff_C_mul,
    p506, hderiv, mul_zero, sub_zero, ← add_mul]
  by_cases he : m 0 + m 1 = 3
  · have he' : (m 0 : ℂ) + (m 1 : ℂ) = 3 := by exact_mod_cast he
    rw [he', sub_self]
  · have hz : g.coeff m = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change g.totalDegree < m.sum (fun _ e => e)
      rw [exponent_sum]
      omega
    simp [hz]
theorem eval_polar (g : CPoly) (e r : CPoint) :
    eval r (polar g e) = 3 * eval r g - ∑ i : Fin 2, (r i - e i) * eval r (pderiv i g) := by
  simp [polar]
private theorem p299 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    {e : CPoint} (hne : polar g e ≠ 0) (S : Finset CPoint)
    (hS : ∀ r ∈ S, eval r g = 0 ∧ eval r (polar g e) = 0) : S.card ≤ 12 := by
  have hsize := p733 hd.le e
  by_cases hp : 0 < (polar g e).totalDegree
  · have hndvd : ¬ g ∣ polar g e := fun h => by
      have hle := totalDegree_le_of_dvd_of_isDomain h hne
      omega
    have hb := Erdos101Incidence.p163 hg hndvd hp S hS
    rw [hd] at hb
    omega
  · have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hp)
    have hzero : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hz := (hS p hp).2
      rw [hc, eval_C] at hz
      exact hne (hc.trans (hz ▸ map_zero _))
    simp [hzero]
theorem p362 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    {e : CPoint} (he : polar g e ≠ 0) :
    ∃ S : Finset CPoint, S.card ≤ 12 ∧ ∀ r, r ∈ S ↔ eval r g = 0 ∧ eval r (polar g e) = 0 := by
  let T : Set CPoint := {r | eval r g = 0 ∧ eval r (polar g e) = 0}
  have hfin : T.Finite := by
    by_contra hn
    have : Infinite T := Set.infinite_coe_iff.mpr hn
    obtain ⟨A, hA⟩ := Finset.exists_card_eq (α := T) 13
    have hcap := p299 hg hd he (A.image Subtype.val) (by
      intro r hr
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hr
      exact p.property)
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hA] at hcap
    omega
  refine ⟨hfin.toFinset, p299 hg hd he _ (fun _ hp => hfin.mem_toFinset.mp hp), ?_⟩
  exact fun r => hfin.mem_toFinset
def p97 (g : CPoly) (e f : ℝ²) : Prop :=
  ∃ r : CPoint, r ∈ line[ℂ, lift e, lift f] ∧ eval r g = 0 ∧
    ∑ i : Fin 2, (lift f i - lift e i) * eval r (pderiv i g) = 0
private theorem p570 {g : CPoly} {e f : ℝ²} {r : CPoint}
    (hline : r ∈ line[ℂ, lift e, lift f]) (hg : eval r g = 0)
    (hd : ∑ i : Fin 2, (lift f i - lift e i) * eval r (pderiv i g) = 0) :
    eval r (polar g (lift e)) = 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
  have hcoord (i : Fin 2) : r i - lift e i = t * (lift f i - lift e i) := by
    have hh := congrFun ht i
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hh
    rw [← hh]
    ring
  simp only [eval_polar, hg, mul_zero, zero_sub, neg_eq_zero, hcoord, mul_assoc, ← Finset.mul_sum, hd]
theorem p444 {e f : ℝ²} {r : CPoint} (hr : r ∈ line[ℂ, lift e, lift f]) :
    unlift r ∈ line[ℝ, e, f] := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t.re, ?_⟩
  ext i
  simpa [unlift, lift, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.add_re,
    Complex.sub_re, Complex.sub_im, Complex.mul_re] using congrArg Complex.re (congrFun ht i)
theorem p162 {W : Finset ℝ²} (hW : NoFive W)
    (e f : ℝ²) : (W.filter (fun p => p ∈ line[ℝ, e, f])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hW (U : Set ℝ²)
    (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨e, f -ᵥ e, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hU hp)).2
  exact ⟨t, by simpa only [AffineMap.lineMap_apply] using ht.symm⟩
theorem p215 {α : Type*} (E : Finset α) (R : α → α → Prop) [DecidableRel R] (k : ℕ)
    (hrow : ∀ e ∈ E, (E.filter (R e)).card ≤ k) :
    ((E ×ˢ E).filter (fun p => R p.1 p.2)).card ≤ k * E.card := by
  let B := (E ×ˢ E).filter (fun p => R p.1 p.2)
  apply Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := E)
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro e he
    refine (Finset.card_le_card_of_injOn Prod.snd (t := E.filter (R e)) ?_ ?_).trans (hrow e he)
    · intro p hp
      obtain ⟨hpB, hp₁⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpE, hpd⟩ := Finset.mem_filter.mp hpB
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpE).2, hp₁ ▸ hpd⟩
    · intro p hp q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
private theorem p493 {W E : Finset ℝ²} (hW : NoFive W)
    (hE : E ⊆ W) (e : ℝ²) {r : CPoint} (hr : r ≠ lift e) :
    (E.filter (fun f => f ≠ e ∧ r ∈ line[ℂ, lift e, lift f])).card ≤ 4 := by
  let F := E.filter (fun f => f ≠ e ∧ r ∈ line[ℂ, lift e, lift f])
  by_cases hn : F.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hn
    have hr₀ := (Finset.mem_filter.mp hf₀).2.2
    have hjoin₀ := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℂ (lift e) (lift f₀)) hr₀ hr.symm
    have hs : F ⊆ W.filter (fun f => f ∈ line[ℝ, e, f₀]) := by
      intro f hf
      obtain ⟨hfE, _, hfL⟩ := Finset.mem_filter.mp hf
      have hjoin := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℂ (lift e) (lift f)) hfL hr.symm
      have hf' : lift f ∈ line[ℂ, lift e, lift f₀] := by
        rw [← hjoin₀, hjoin]
        exact right_mem_affineSpan_pair ℂ _ _
      exact Finset.mem_filter.mpr ⟨hE hfE, by simpa only [p203] using p444 hf'⟩
    exact (Finset.card_le_card hs).trans (p162 hW e f₀)
  · change F.card ≤ 4
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    decide
private theorem p471 {W E : Finset ℝ²} (hW : NoFive W) (hE : E ⊆ W)
    {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3) (e : ℝ²) (he : eval (lift e) g ≠ 0) :
    (E.filter (fun f => e = f ∨ p97 g e f)).card ≤ 49 := by
  have hne : polar g (lift e) ≠ 0 := by
    intro hz
    have heval := eval_polar g (lift e) (lift e)
    simp only [hz, map_zero, sub_self, zero_mul, Finset.sum_const_zero, sub_zero] at heval
    exact (mul_ne_zero (by norm_num) he) heval.symm
  obtain ⟨S, hcard, hS⟩ := p362 hg hd hne
  let through (r : CPoint) := E.filter (fun f => f ≠ e ∧ r ∈ line[ℂ, lift e, lift f])
  have hsub : E.filter (fun f => e = f ∨ p97 g e f) ⊆ insert e (S.biUnion through) := by
    intro f hf
    obtain ⟨hfE, hf'⟩ := Finset.mem_filter.mp hf
    by_cases h : f = e
    · simp [h]
    · obtain ⟨r, hrL, hrg, hrd⟩ := hf'.resolve_left (Ne.symm h)
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r,
        (hS r).mpr ⟨hrg, p570 hrL hrg hrd⟩, Finset.mem_filter.mpr ⟨hfE, h, hrL⟩⟩)
  calc
    _ ≤ (insert e (S.biUnion through)).card := Finset.card_le_card hsub
    _ ≤ (S.biUnion through).card + 1 := Finset.card_insert_le ..
    _ ≤ (∑ r ∈ S, (through r).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le _
    _ ≤ (∑ _r ∈ S, 4) + 1 := by
      apply Nat.add_le_add_right (Finset.sum_le_sum ?_)
      intro r hr
      apply p493 hW hE e
      exact fun h => he (h ▸ ((hS r).mp hr).1)
    _ = 4 * S.card + 1 := by simp [Nat.mul_comm]
    _ ≤ 49 := by omega
theorem p477 {W E : Finset ℝ²}
    (hW : NoFive W) (hE : E ⊆ W)
    {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    (he : ∀ e ∈ E, eval (lift e) g ≠ 0) :
    ((E ×ˢ E).filter (fun p => p.1 = p.2 ∨ p97 g p.1 p.2)).card ≤ 49 * W.card := by
  exact (p215 E (fun e f => e = f ∨ p97 g e f) 49
    (fun e heE => p471 hW hE hg hd e (he e heE))).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hE))
private theorem p509 (g : CPoly) (e v : CPoint) (c : ℂ) :
    (p1 g e (fun i => c * v i)).coeff g.totalDegree =
      c ^ g.totalDegree * (p1 g e v).coeff g.totalDegree := by
  rw [p91, p91, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg := (Finset.mem_filter.mp hm).2
  change m 0 + m 1 = g.totalDegree at hdeg
  rw [← hdeg, pow_add, mul_pow, mul_pow]
  ring
private theorem p762 (g : CPoly) :
    (p5 g).natDegree ≤ g.totalDegree := by
  unfold p5
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hdeg := (Finset.mem_filter.mp hm).2
  change m 0 + m 1 = g.totalDegree at hdeg
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)
private noncomputable def p255 (e : ℝ²) : Option ℝ → RLine
  | none => line[ℝ, e, WithLp.toLp 2 ![e 0 + 1, e 1]]
  | some s => line[ℝ, e, WithLp.toLp 2 ![e 0 - s, e 1 + 1]]
private theorem p696 {e f : ℝ²} (hy : f 1 = e 1) :
    f ∈ p255 e none := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨f 0 - e 0, ?_⟩
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hy]
private theorem p697 (e f : ℝ²) (hy : f 1 ≠ e 1) :
    f ∈ p255 e (some (-(f 0 - e 0) / (f 1 - e 1))) := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨f 1 - e 1, ?_⟩
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  · field_simp [sub_ne_zero.mpr hy]
    ring
theorem p476 {W E : Finset ℝ²}
    (hW : NoFive W) (hE : E ⊆ W)
    {g : CPoly} (hd : g.totalDegree = 3) :
    ((E ×ˢ E).filter (fun p =>
      (p1 g (lift p.1) (lift p.2 - lift p.1)).natDegree < 3)).card ≤ 16 * W.card := by
  have hg : g ≠ 0 := by rintro rfl; simp at hd
  let Z := (p5 g).roots.toFinset
  have hZ : Z.card ≤ 3 :=
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (p762 g))).trans hd.le
  let directions : Finset (Option ℝ) := insert none (Z.image (fun z => some z.re))
  have hD : directions.card ≤ 4 := by
    apply (Finset.card_insert_le ..).trans
    have h := (Finset.card_image_le (s := Z) (f := fun z => some z.re)).trans hZ
    omega
  let degreeDrops (e f : ℝ²) := (p1 g (lift e) (lift f - lift e)).natDegree < 3
  have hfiber (e : ℝ²) : (E.filter (degreeDrops e)).card ≤ 16 := by
    let byDirection (s : Option ℝ) := W.filter (fun f => f ∈ p255 e s)
    have hsub : E.filter (degreeDrops e) ⊆ directions.biUnion byDirection := by
      intro f hf
      obtain ⟨hfE, hdeg⟩ := Finset.mem_filter.mp hf
      by_cases hy : f 1 = e 1
      · exact Finset.mem_biUnion.mpr ⟨none, Finset.mem_insert_self _ _,
          Finset.mem_filter.mpr ⟨hE hfE, p696 hy⟩⟩
      · let t : ℝ := f 1 - e 1
        let s : ℝ := -(f 0 - e 0) / t
        have ht : t ≠ 0 := sub_ne_zero.mpr hy
        have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
        have hv : (lift f - lift e) = fun i => (t : ℂ) * (![-(s : ℂ), 1] : CPoint) i := by
          funext i
          fin_cases i
          · change ((f 0 : ℂ) - (e 0 : ℂ)) = (t : ℂ) * (-(s : ℂ))
            exact_mod_cast (show f 0 - e 0 = t * (-s) by dsimp [s]; field_simp [ht])
          · change ((f 1 : ℂ) - (e 1 : ℂ)) = (t : ℂ) * 1
            simp [t]
        have hz : (p1 g (lift e) (lift f - lift e)).coeff g.totalDegree = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le hd.ge)
        rw [hv, p509, ← p239] at hz
        have hroot := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ htC)
        have hsZ : (s : ℂ) ∈ Z := Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (p104 hg)).mpr hroot)
        refine Finset.mem_biUnion.mpr ⟨some s, Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(s : ℂ), hsZ, by simp⟩), Finset.mem_filter.mpr ⟨hE hfE, p697 e f hy⟩⟩
    calc
      _ ≤ (directions.biUnion byDirection).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ directions, (byDirection s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ directions, 4 := by
        apply Finset.sum_le_sum
        intro s _
        cases s <;> apply p162 hW
      _ = 4 * directions.card := by simp [Nat.mul_comm]
      _ ≤ 16 := by omega
  exact (p215 E
    (fun e f => (p1 g (lift e) (lift f - lift e)).natDegree < 3) 16 (fun e _ => hfiber e)).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hE))
end A5Round2
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial H3ElekesSzabo
open scoped Affine Classical Polynomial
def pointAt (x v : CPoint) (t : ℂ) : CPoint := fun i => x i + v i * t
@[simp] theorem p731 (x v : CPoint) : pointAt x v 0 = x := by
  funext i
  simp [pointAt]
theorem p63 (x e : CPoint) (t : ℂ) :
    pointAt x (e - x) t = AffineMap.lineMap x e t := by
  funext i
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, pointAt]
  ring
theorem p51 (g : CPoly) (x v : CPoint) (t : ℂ) :
    (p1 g x v).eval t = eval (pointAt x v t) g := by
  change (p1 g x v).eval t = eval (fun i => x i + v i * t) g
  simpa only [Polynomial.eval₂_id, RingHom.id_apply, MvPolynomial.eval₂_id] using
    p115 (RingHom.id ℂ) g x v t
theorem p110 (g : CPoly) (x v : CPoint) (t : ℂ) :
    (p1 g x v).derivative.eval t = ∑ i : Fin 2, v i * eval (pointAt x v t) (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [p1]
  | add a b ha hb =>
    have hab : p1 (a + b) x v = p1 a x v + p1 b x v := by
      simp [p1]
    rw [hab, Polynomial.derivative_add, Polynomial.eval_add, ha, hb]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X g j ih =>
    have hmul : p1 (g * X j) x v = p1 g x v * p3 (x j) (v j) := by
      simp [p1]
    have hD : (p3 (x j) (v j)).derivative = Polynomial.C (v j) := by
      simp [p3]
    have hE : (p3 (x j) (v j)).eval t = pointAt x v t j := by
      simp [p3, pointAt]
    rw [hmul, Polynomial.derivative_mul, hD, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, ih, hE, p51]
    simp only [pderiv_mul, map_add, map_mul, eval_X, Fin.sum_univ_two]
    fin_cases j <;> simp [pderiv_X] <;> ring
theorem p460 (g : CPoly) (e f : ℝ²) :
    p97 g e f ↔ ∃ t : ℂ,
      (p1 g (lift e) (lift f - lift e)).eval t = 0 ∧
      (p1 g (lift e) (lift f - lift e)).derivative.eval t = 0 := by
  have hparam (r : CPoint) : r ∈ line[ℂ, lift e, lift f] ↔
      ∃ t : ℂ, pointAt (lift e) (lift f - lift e) t = r := by
    simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, p63]
  constructor
  · rintro ⟨r, hr, hrg, hrd⟩
    obtain ⟨t, rfl⟩ := (hparam r).mp hr
    exact ⟨t, (p51 ..).trans hrg, (p110 ..).trans hrd⟩
  · rintro ⟨t, ht, hd⟩
    exact ⟨_, (hparam _).mpr ⟨t, rfl⟩, (p51 ..).symm.trans ht,
      (p110 ..).symm.trans hd⟩
noncomputable def p25 (g : CPoly) (e x : CPoint) : ℂ[X] :=
  (p1 g x (e - x)) /ₘ Polynomial.X
theorem p418 (g : CPoly) (e x : CPoint) (hg : g.totalDegree ≤ 3) :
    (p25 g e x).natDegree ≤ 2 := by
  have h := (p121 g x (e - x)).trans hg
  rw [p25, Polynomial.natDegree_divByMonic _ Polynomial.monic_X, Polynomial.natDegree_X]
  omega
theorem p197 {g : CPoly} {x : CPoint} (e : CPoint) (hx : eval x g = 0) :
    Polynomial.X * p25 g e x = p1 g x (e - x) := by
  have hroot : Polynomial.IsRoot (p1 g x (e - x)) 0 := by
    change (p1 g x (e - x)).eval 0 = 0
    rw [p51]
    simpa only [p731] using hx
  simpa [p25] using (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot)
private theorem p419 {g : CPoly} {x : CPoint} (e : CPoint) (hx : eval x g = 0) :
    (p25 g e x).eval 0 = ∑ i : Fin 2, (e i - x i) * eval x (pderiv i g) := by
  have h := p110 g x (e - x) 0
  rw [← p197 e hx] at h
  simpa [Polynomial.derivative_mul] using h
theorem p417 {g : CPoly} {e x y : CPoint} (hex : x ≠ e) (hx : eval x g = 0) :
    ResidualAt g e x y ↔ ∃ t : ℂ, pointAt x (e - x) t = y ∧ (p25 g e x).eval t = 0 := by
  have hparam : y ∈ line[ℂ, x, e] ↔ ∃ t : ℂ, pointAt x (e - x) t = y := by
    simp only [mem_affineSpan_pair_iff_exists_lineMap_eq, p63]
  have hroot (t : ℂ) : eval (pointAt x (e - x) t) g = t * (p25 g e x).eval t := by
    rw [← p51, ← p197 e hx, Polynomial.eval_mul, Polynomial.eval_X]
  have hne (t : ℂ) (ht : t ≠ 0) : x ≠ pointAt x (e - x) t := by
    intro h
    apply hex
    funext i
    have hi := congrFun h i
    change x i = x i + (e i - x i) * t at hi
    have hz : (e i - x i) * t = 0 := by linear_combination -hi
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right ht)).symm
  constructor
  · rintro ⟨hyL, _, hy0, hregular⟩
    obtain ⟨t, rfl⟩ := hparam.mp hyL
    refine ⟨t, rfl, ?_⟩
    by_cases ht : t = 0
    · subst t
      rw [p419 e hx]
      exact hregular.resolve_left (by simp)
    · rw [hroot, mul_eq_zero] at hy0
      exact hy0.resolve_left ht
  · rintro ⟨t, rfl, ht⟩
    refine ⟨hparam.mpr ⟨t, rfl⟩, hx, by rw [hroot, ht, mul_zero], ?_⟩
    by_cases h : t = 0
    · subst t
      exact Or.inr ((p419 e hx).symm.trans ht)
    · exact Or.inl (hne t h)
end A5Round2
end
section
namespace A5Round2
open scoped Polynomial
variable {K : Type*} [Field K]
theorem p713 [CharZero K] (a b : K)
    (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    ¬ IsSquare (algebraMap K (QuadraticAlgebra K a 0) b) := by
  rintro ⟨z, hz⟩
  have hr : b = z.re * z.re + a * z.im * z.im := by
    simpa only [QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_mul, mul_assoc] using
      congrArg QuadraticAlgebra.re hz
  have hi : 0 = z.re * z.im + z.im * z.re := by
    simpa using congrArg QuadraticAlgebra.im hz
  have hzero : 2 * (z.re * z.im) = 0 := by linear_combination -hi
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by norm_num)) with h | h
  · apply hab
    refine ⟨a * z.im, ?_⟩
    rw [hr, h]
    ring
  · exact hb ⟨z.re, by simp [hr, h]⟩
theorem p680 [CharZero K] (a b : K)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (hab : ¬ IsSquare (a * b)) :
    IsDomain (QuadraticAlgebra (QuadraticAlgebra K a 0)
      (algebraMap K (QuadraticAlgebra K a 0) b) 0) := by
  let L := QuadraticAlgebra K a 0
  let fa : Fact (∀ r : K, r ^ 2 ≠ a + 0 * r) := ⟨fun r hr => ha ⟨r, by simpa [pow_two] using hr.symm⟩⟩
  have hL := p713 a b hb hab
  let fb : Fact (∀ r : L, r ^ 2 ≠ (algebraMap K L b) + 0 * r) :=
    ⟨fun r hr => hL ⟨r, by simpa [pow_two] using hr.symm⟩⟩
  infer_instance
end A5Round2
end
section
namespace A5Round2
open QuadraticAlgebra
open scoped QuadraticAlgebra
variable {R S : Type*} [CommRing R] [CommRing S]
def mapSquare (f : R →+* S) {a : R} {b : S} (h : f a = b) :
    QuadraticAlgebra R a 0 →+* QuadraticAlgebra S b 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [h, map_add, map_mul]
theorem p384 (f : R →+* S) (hf : Function.Injective f) {a : R} {b : S} (h : f a = b) :
    Function.Injective (mapSquare f h) := by
  intro x y hxy
  exact QuadraticAlgebra.ext (hf (congrArg QuadraticAlgebra.re hxy)) (hf (congrArg QuadraticAlgebra.im hxy))
@[simp] theorem p691 (f : R →+* S) {a : R} {b : S} (h : f a = b) (r : R) :
    mapSquare f h (algebraMap R (QuadraticAlgebra R a 0) r) = algebraMap S (QuadraticAlgebra S b 0) (f r) := by
  ext <;> simp [mapSquare, QuadraticAlgebra.algebraMap_eq]
def evalSquare (f : R →+* S) {a : R} (u : S) (hu : u ^ 2 = f a) :
    QuadraticAlgebra R a 0 →+* S where
  toFun z := f z.re + f z.im * u
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul,
      add_zero, ← hu]
    ring
@[simp] theorem p178 (f : R →+* S) {a : R} (u : S) (hu : u ^ 2 = f a) (r : R) :
    evalSquare f u hu (algebraMap R (QuadraticAlgebra R a 0) r) = f r := by
  simp [evalSquare, QuadraticAlgebra.algebraMap_eq]
@[simp] theorem p558 (f : R →+* S) {a : R} (u : S) (hu : u ^ 2 = f a) :
    evalSquare f u hu ω = u := by
  simp [evalSquare]
def p94 (δ : R) (d : Rˣ) (b : R) : QuadraticAlgebra R δ 0 :=
  algebraMap R _ (↑d⁻¹) * (ω - algebraMap R _ b)
theorem p423 (δ : R) (d : Rˣ) (b : R) :
    algebraMap R _ (↑d) * p94 δ d b + algebraMap R _ b = ω := by
  unfold p94
  rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul, sub_add_cancel]
theorem p742 (a b c : R) (d : Rˣ) (hd : (d : R) = 2 * a) :
    let δ := b ^ 2 - 4 * a * c
    let x := p94 δ d b
    let C := algebraMap R (QuadraticAlgebra R δ 0)
    C a * x ^ 2 + C b * x + C c = 0 := by
  dsimp only
  let δ := b ^ 2 - 4 * a * c
  let C := algebraMap R (QuadraticAlgebra R δ 0)
  let x := p94 δ d b
  have he : C (d : R) * x + C b = ω := p423 δ d b
  have hω : (ω : QuadraticAlgebra R δ 0) ^ 2 = C δ := by
    rw [pow_two, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
  have hunit : IsUnit (C (d : R) ^ 2) := ((d.isUnit.map C)).pow 2
  apply hunit.mul_left_cancel
  rw [mul_zero]
  calc
    C (d : R) ^ 2 * (C a * x ^ 2 + C b * x + C c) =
        C a * ((C (d : R) * x + C b) ^ 2 - C δ) := by
      simp only [hd, δ, map_sub, map_pow, map_mul, map_ofNat]
      ring
    _ = 0 := by rw [he, hω, sub_self, mul_zero]
theorem p325 (f : R →+* S) {a : R} (u : S) (hu : u ^ 2 = f a)
    (d : Rˣ) (b : R) (x : S) (hx : f (d : R) * x + f b = u) :
    evalSquare f u hu (p94 a d b) = x := by
  have h := congrArg (evalSquare f u hu) (p423 a d b)
  simp only [map_add, map_mul, p178, p558] at h
  apply ((d.isUnit.map f)).mul_left_cancel
  exact add_right_cancel (h.trans hx.symm)
end A5Round2
end
section
namespace A5Round2
open scoped Polynomial
structure p14 (R : Type*) where
  a : R
  b : R
  c : R
namespace p14
variable {R S : Type*} [CommRing R] [CommRing S]
def map (p : p14 R) (f : R →+* S) : p14 S := ⟨f p.a, f p.b, f p.c⟩
def discr (p : p14 R) : R := p.b ^ 2 - 4 * p.a * p.c
def value (p : p14 R) (x : R) : R := p.a * x ^ 2 + p.b * x + p.c
@[simp] theorem map_a (p : p14 R) (f : R →+* S) : (p.map f).a = f p.a := rfl
@[simp] theorem map_b (p : p14 R) (f : R →+* S) : (p.map f).b = f p.b := rfl
@[simp] theorem map_c (p : p14 R) (f : R →+* S) : (p.map f).c = f p.c := rfl
@[simp] theorem map_discr (p : p14 R) (f : R →+* S) : (p.map f).discr = f p.discr := by
  simp [discr, map_ofNat]
@[simp] theorem map_value (p : p14 R) (f : R →+* S) (x : R) :
  (p.map f).value (f x) = f (p.value x) := by simp [value]
theorem p443 {p : p14 R} {x : R} (h : p.value x = 0) :
    (2 * p.a * x + p.b) ^ 2 = p.discr := by
  unfold value at h
  unfold discr
  linear_combination 4 * p.a * h
theorem value_of_generic_root (p : p14 R) (d : Rˣ) (h : (d : R) = 2 * p.a) :
    (p.map (algebraMap R (QuadraticAlgebra R p.discr 0))).value (p94 p.discr d p.b) = 0 :=
  p742 p.a p.b p.c d h
end p14
open p14
universe u v
set_option maxHeartbeats 1500000 in
theorem p611 {A : Type u} [CommRing A] [IsDomain A] [CharZero A]
    (p q : p14 A) (hp : p.a ≠ 0) (hq : q.a ≠ 0)
    (h₁ : ¬ IsSquare (algebraMap A (FractionRing A) p.discr))
    (h₂ : ¬ IsSquare (algebraMap A (FractionRing A) q.discr))
    (h₃ : ¬ IsSquare (algebraMap A (FractionRing A) p.discr *
      algebraMap A (FractionRing A) q.discr)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsDomain T) (ρ : A →+* T) (x y : T),
      (p.map ρ).value x = 0 ∧ (q.map ρ).value y = 0 ∧
      ∀ {L : Type v} [Field L] [CharZero L] (φ : A →+* L) (a b : L),
        φ p.a ≠ 0 → φ q.a ≠ 0 → (p.map φ).value a = 0 → (q.map φ).value b = 0 →
        ∃ ev : T →+* L, ev.comp ρ = φ ∧ ev x = a ∧ ev y = b := by
  classical
  let scaleP := 2 * p.a
  let scaleQ := 2 * q.a
  let D := scaleP * scaleQ
  let B := Localization.Away D
  let j := algebraMap A B
  let pB := p.map j
  let qB := q.map j
  let P := QuadraticAlgebra B pB.discr 0
  let jP := algebraMap B P
  let qP := qB.map jP
  let T := QuadraticAlgebra P qP.discr 0
  let jT := algebraMap P T
  let ρ := jT.comp (jP.comp j)
  have hpU : IsUnit (j scaleP) := IsLocalization.Away.isUnit_of_dvd D (dvd_mul_right _ _)
  have hqU : IsUnit (j scaleQ) := IsLocalization.Away.isUnit_of_dvd D (dvd_mul_left _ _)
  let dp := hpU.unit
  let dq := Units.map jP.toMonoidHom hqU.unit
  have dp_eq : (dp : B) = 2 * pB.a := by simp [dp, scaleP, pB, map_ofNat]
  have dq_eq : (dq : P) = 2 * qP.a := by simp [dq, scaleQ, qB, qP, map_ofNat]
  let xP := p94 pB.discr dp pB.b
  let x := jT xP
  let y := p94 qP.discr dq qP.b
  let F := FractionRing A
  let i := algebraMap A F
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp) (mul_ne_zero (by norm_num) hq)
  have hiD : IsUnit (i D) := isUnit_iff_ne_zero.mpr (fun h => hD
    ((IsFractionRing.injective A F) (h.trans (map_zero i).symm)))
  let ι : B →+* F := IsLocalization.Away.lift D hiD
  have hι (a : A) : ι (j a) = i a := IsLocalization.Away.lift_eq _ _ _
  have hinj : Function.Injective ι := by
    intro a b he
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj D (a - b)
    have hzero : r = 0 := by
      apply IsFractionRing.injective A F
      have hi := congrArg ι hr
      change ι ((a - b) * (j D) ^ n) = ι (j r) at hi
      simpa only [map_mul, map_sub, he, sub_self, map_pow, zero_mul, hι, map_zero] using hi.symm
    have hunit : IsUnit (j D ^ n) := (IsLocalization.Away.algebraMap_isUnit D : IsUnit (j D)).pow n
    apply sub_eq_zero.mp
    apply hunit.mul_right_cancel
    simpa [hzero] using hr
  let P' := QuadraticAlgebra F (i p.discr) 0
  let z := mapSquare ι (show ι pB.discr = i p.discr by simp [pB, hι])
  let T' := QuadraticAlgebra P' (algebraMap F P' (i q.discr)) 0
  have hmap : z qP.discr = algebraMap F P' (i q.discr) := by
    rw [show qP.discr = jP qB.discr from map_discr _ _]
    rw [show z (jP qB.discr) = algebraMap F P' (ι qB.discr) from p691 ..]
    rw [show qB.discr = j q.discr from map_discr _ _, hι]
  let w : T →+* T' := mapSquare z hmap
  have hw : Function.Injective w := p384 z (p384 ι hinj _) _
  have : IsDomain T' := p680 _ _ h₁ h₂ h₃
  have : IsDomain T := Function.Injective.isDomain w hw
  refine ⟨T, inferInstance, inferInstance, ρ, x, y, ?_, ?_, ?_⟩
  · have hx0 : (pB.map jP).value xP = 0 := pB.value_of_generic_root dp dp_eq
    change jT (jP (j p.a)) * (jT xP) ^ 2 + jT (jP (j p.b)) * jT xP + jT (jP (j p.c)) = 0
    simpa [p14.value, pB] using congrArg jT hx0
  · have hy0 : (qP.map jT).value y = 0 := qP.value_of_generic_root dq dq_eq
    simpa only [p14.value, map_a, map_b, map_c, ρ, qP, qB, RingHom.comp_apply] using hy0
  · intro L _ _ φ a b hpa hqa ha hb
    have hφD : IsUnit (φ D) := by
      apply isUnit_iff_ne_zero.mpr
      simp only [D, scaleP, scaleQ, map_mul, map_ofNat]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hpa) (mul_ne_zero (by norm_num) hqa)
    let evB : B →+* L := IsLocalization.Away.lift D hφD
    have hev (f : A) : evB (j f) = φ f := IsLocalization.Away.lift_eq _ _ _
    let u := 2 * φ p.a * a + φ p.b
    let v := 2 * φ q.a * b + φ q.b
    have hu : u ^ 2 = evB pB.discr := by
      simpa [u, pB, hev] using p443 ha
    let evP := evalSquare evB u hu
    have hevP (f : A) : evP (jP (j f)) = φ f :=
      (p178 evB u hu (j f)).trans (hev f)
    have hv : v ^ 2 = evP qP.discr := by
      simpa [v, qP, qB, hevP] using p443 hb
    let evT := evalSquare evP v hv
    refine ⟨evT, ?_, ?_, ?_⟩
    · apply RingHom.ext
      intro f
      exact (p178 evP v hv _).trans (hevP f)
    · change evT (jT xP) = a
      rw [show evT (jT xP) = evP xP from p178 evP v hv xP]
      apply p325 evB u hu dp pB.b a
      simp [dp_eq, pB, hev, u, map_ofNat]
    · apply p325 evP v hv dq qP.b b
      simp [dq_eq, qP, qB, hevP, v, map_ofNat]
variable {K : Type u} [Field K] [CharZero K]
end A5Round2
end
section
namespace A5Round2
open Finset MvPolynomial H3ElekesSzabo
open scoped Affine Classical Polynomial
noncomputable abbrev curveRing (g : CPoly) := CPoly ⧸ Ideal.span ({g} : Set CPoly)
private noncomputable def p224 (g : CPoly) : CPoly →+* curveRing g := Ideal.Quotient.mk _
private noncomputable def p108 (g : CPoly) : ℂ →+* curveRing g :=
  (p224 g).comp MvPolynomial.C
private noncomputable def p109 (g : CPoly) (i : Fin 2) : curveRing g := p224 g (X i)
private noncomputable def p245 (g : CPoly) (e : CPoint) (i : Fin 2) : curveRing g :=
  p108 g (e i)
private noncomputable def p148 {R : Type*} [CommRing R] (P : R[X]) : p14 R :=
  ⟨P.coeff 3, P.coeff 2, P.coeff 1⟩
noncomputable def p9 (g : CPoly) (e : CPoint) : p14 (curveRing g) :=
  p148 (p1 (MvPolynomial.map (p108 g) g) (p109 g)
    (p245 g e - p109 g))
noncomputable def p34 (g : CPoly) (y : CPoint) (hy : eval y g = 0) : curveRing g →+* ℂ :=
  Ideal.Quotient.lift _ (eval y) (by
    have hs : Ideal.span ({g} : Set CPoly) ≤ RingHom.ker (eval y) := by
      rw [Ideal.span_le]
      intro p hp
      obtain rfl := Set.mem_singleton_iff.mp hp
      exact hy
    exact fun _ hp => hs hp)
@[simp] private theorem p819 (g : CPoly) (y : CPoint) (hy : eval y g = 0) (P : CPoly) :
  p34 g y hy (p224 g P) = eval y P := rfl
private theorem p694 {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : BiPoly R) (a v : Fin 2 → R) :
    (p1 g a v).map f =
      p1 (MvPolynomial.map f g) (f ∘ a) (f ∘ v) := by
  let lhs : BiPoly R →+* S[X] := (Polynomial.mapRingHom f).comp
    (aeval (fun i => p3 (a i) (v i))).toRingHom
  let rhs : BiPoly R →+* S[X] :=
    (aeval (fun i => p3 (f (a i)) (f (v i)))).toRingHom.comp (MvPolynomial.map f)
  have hhom : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lhs, rhs, Polynomial.algebraMap_eq]
    · intro i
      simp [lhs, rhs, p3]
  exact RingHom.congr_fun hhom g
private theorem p692 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : R[X]) :
    (p148 P).map f = p148 (P.map f) := by
  simp [p148, p14.map, Polynomial.coeff_map]
theorem p200 (g : CPoly) (e y : CPoint) (hy : eval y g = 0) :
    (p9 g e).map (p34 g y hy) =
      p148 (p1 g y (e - y)) := by
  let f := p34 g y hy
  have h₀ : f.comp (p108 g) = RingHom.id ℂ := by
    apply RingHom.ext
    intro c
    simp [f, p108]
  have h₁ : f ∘ p109 g = y := by
    funext i
    simp [f, p109]
  have h₂ : f ∘ (p245 g e - p109 g) = e - y := by
    funext i
    simp [f, p245, p109, p108]
  unfold p9
  rw [p692, p694, MvPolynomial.map_map, h₀, MvPolynomial.map_id, h₁, h₂]
theorem p429 {g : CPoly} (hd : g.totalDegree ≤ 3) (e y : CPoint)
    (hy : eval y g = 0) (t : ℂ) :
    ((p9 g e).map (p34 g y hy)).value t = (p25 g e y).eval t := by
  rw [p200]
  let p := p1 g y (e - y)
  let q := p25 g e y
  have hcoeff (j : ℕ) : p.coeff (j + 1) = q.coeff j := by
    rw [show p = Polynomial.X * q from (p197 e hy).symm, Polynomial.coeff_X_mul]
  have hdeg : q.natDegree < 3 := (p418 g e y hd).trans_lt (by decide)
  change p.coeff 3 * t ^ 2 + p.coeff 2 * t + p.coeff 1 = q.eval t
  rw [hcoeff 2, hcoeff 1, hcoeff 0, Polynomial.eval_eq_sum_range' hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]
  ring
theorem p314 {g : CPoly} (hd : g.totalDegree ≤ 3) (e y : CPoint)
    (he : eval e g ≠ 0) (S : Finset CPoint) (h3 : 3 ≤ S.card)
    (hS : ∀ x ∈ S, x ∈ line[ℂ, y, e] ∧ eval x g = 0) :
    (p1 g y (e - y)).coeff 3 ≠ 0 := by
  let P := p1 g y (e - y)
  have hP : P ≠ 0 := by
    intro hz
    have hp : P.eval 1 = eval e g := by
      change (p1 g y (e - y)).eval 1 = eval e g
      rw [p51, p63]
      simp
    exact he (by simpa only [hz, Polynomial.eval_zero] using hp.symm)
  have hloc (x : S) : ∃ t, pointAt y (e - y) t = x.val := by
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hS x x.property).1
    exact ⟨t, (p63 _ _ _).trans ht⟩
  let θ (x : S) := (hloc x).choose
  have hθ (x : S) : pointAt y (e - y) (θ x) = x.val := (hloc x).choose_spec
  have hcard : S.attach.card ≤ P.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn θ
    · intro x _
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hP).mpr
      change (p1 g y (e - y)).eval (θ x) = 0
      rw [p51, hθ]
      exact (hS x x.property).2
    · intro x _ z _ heq
      apply Subtype.ext
      rw [← hθ x, ← hθ z, heq]
  rw [Finset.card_attach] at hcard
  have hPdeg := (p121 g y (e - y)).trans hd
  have h := h3.trans (hcard.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)))
  have hp3 : P.natDegree = 3 := le_antisymm hPdeg h
  change P.coeff 3 ≠ 0
  rw [← hp3, Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hP
set_option maxHeartbeats 1000000 in
theorem p598 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree ≤ 3)
    (e f : CPoint) (he : (p9 g e).a ≠ 0) (hf : (p9 g f).a ≠ 0)
    (h₁ : ¬ IsSquare (algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g e).discr))
    (h₂ : ¬ IsSquare (algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g f).discr))
    (h₃ : ¬ IsSquare (algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g e).discr *
      algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g f).discr)) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (ρ : curveRing g →+* T) (a b : T),
      ((p9 g e).map ρ).value a = 0 ∧ ((p9 g f).map ρ).value b = 0 ∧
      ∀ y : CPoint, ∀ hy : eval y g = 0, ∀ s t : ℂ,
        (p1 g y (e - y)).coeff 3 ≠ 0 →
        (p1 g y (f - y)).coeff 3 ≠ 0 →
        (p25 g e y).eval s = 0 → (p25 g f y).eval t = 0 →
        ∃ ev : T →+* ℂ, ev.comp ρ = p34 g y hy ∧ ev a = s ∧ ev b = t := by
  have inst : IsDomain (curveRing g) := (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime)
  have inst' : CharZero (curveRing g) := charZero_of_injective_ringHom (p108 g).injective
  obtain ⟨T, hT, hD, ρ, a, b, ha, hb, hs⟩ :=
    p611 (p9 g e) (p9 g f) he hf h₁ h₂ h₃
  refine ⟨T, hT, hD, ρ, a, b, ha, hb, ?_⟩
  intro y hy s t hle hlf hse htf
  apply hs (p34 g y hy) s t
  · change ((p9 g e).map (p34 g y hy)).a ≠ 0
    rwa [p200]
  · change ((p9 g f).map (p34 g y hy)).a ≠ 0
    rwa [p200]
  · rwa [p429 hd e y hy]
  · rwa [p429 hd f y hy]
end A5Round2
end
section
namespace A5Round3
open A5Round2 H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial
abbrev PlanePoint (R : Type*) := Fin 2 → R
def cross {R : Type*} [CommRing R] (u v : PlanePoint R) : R :=
  u 0 * v 1 - u 1 * v 0
def area {R : Type*} [CommRing R] (p q r : PlanePoint R) : R :=
  cross (q - p) (r - p)
def along {R : Type*} [CommRing R] (p e : PlanePoint R) (t : R) : PlanePoint R :=
  fun i => p i + (e i - p i) * t
noncomputable def pencil {R : Type*} [CommRing R] (g : BiPoly R)
    (e p : PlanePoint R) : R[X] :=
  p1 g p (e - p)
noncomputable def p19 {R : Type*} [CommRing R] (g : BiPoly R)
    (e p : PlanePoint R) (t : R) : R :=
  (pencil g e p).coeff 3 * t ^ 2 + (pencil g e p).coeff 2 * t + (pencil g e p).coeff 1
noncomputable def p22 {R : Type*} [CommRing R] (g : BiPoly R)
    (e f x z : PlanePoint R) : R :=
  let b := -area f z x
  let w := cross (z - f) (e - x)
  let p := pencil g e x
  p.coeff 3 * b ^ 2 + p.coeff 2 * b * w + p.coeff 1 * w ^ 2
theorem map_pencil {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : BiPoly R) (e x : PlanePoint R) :
    (pencil g e x).map φ = pencil (MvPolynomial.map φ g) (φ ∘ e) (φ ∘ x) := by
  unfold pencil p1
  let left : BiPoly R →+* S[X] :=
    (Polynomial.mapRingHom φ).comp (aeval (fun i => p3 (x i) ((e - x) i))).toRingHom
  let right : BiPoly R →+* S[X] :=
    (aeval (fun i => p3 ((φ ∘ x) i) ((φ ∘ e - φ ∘ x) i))).toRingHom.comp
      (MvPolynomial.map φ)
  have he : left = right := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [left, right, Polynomial.algebraMap_eq]
    · intro i
      simp [left, right, p3]
  exact RingHom.congr_fun he g
theorem p693 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : BiPoly R) (e f x z : PlanePoint R) :
    φ (p22 g e f x z) =
      p22 (MvPolynomial.map φ g) (φ ∘ e) (φ ∘ f) (φ ∘ x) (φ ∘ z) := by
  have h (n : ℕ) : φ ((pencil g e x).coeff n) =
      (pencil (MvPolynomial.map φ g) (φ ∘ e) (φ ∘ x)).coeff n := by
    rw [← map_pencil, Polynomial.coeff_map]
  simp [p22, h, area, cross]
theorem p80 {R : Type*} [CommRing R] (g : BiPoly R)
    (e x : PlanePoint R) (t : R) :
    (pencil g e x).eval t = eval (along x e t) g := by
  change (p1 g x (e - x)).eval t = eval (fun i => x i + (e - x) i * t) g
  simpa only [Polynomial.eval₂_id, RingHom.id_apply, MvPolynomial.eval₂_id] using
    p115 (RingHom.id R) g x (e - x) t
theorem p81 {R : Type*} [CommRing R] {g : BiPoly R}
    (hd : g.totalDegree ≤ 3) (e x : PlanePoint R) (t : R) :
    (pencil g e x).eval t = eval x g + t * p19 g e x t := by
  let p := pencil g e x
  have hdeg : p.natDegree < 4 := ((p121 g x (e - x)).trans hd).trans_lt (by decide)
  have h0 : p.coeff 0 = eval x g := by
    rw [Polynomial.coeff_zero_eq_eval_zero, show p = pencil g e x from rfl, p80]
    have he : along x e 0 = x := by funext i; simp [along]
    rw [he]
  change p.eval t = eval x g + t * (p.coeff 3 * t ^ 2 + p.coeff 2 * t + p.coeff 1)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one, h0]
  ring
theorem area_along {R : Type*} [CommRing R] (e f x z : PlanePoint R) (t : R) :
    area f z (along x e t) = area f z x + cross (z - f) (e - x) * t := by
  simp only [area, cross, along, Pi.sub_apply]
  ring
theorem p273 {R : Type*} [CommRing R] (g : BiPoly R)
    (e f x z : PlanePoint R) (t : R) (h : area f z (along x e t) = 0) :
    p22 g e f x z = cross (z - f) (e - x) ^ 2 * p19 g e x t := by
  have hh : -area f z x = cross (z - f) (e - x) * t := by
    rw [area_along] at h
    linear_combination -h
  simp only [p22, hh, p19]
  ring
theorem p293 (p q r : CPoint) :
    area p q r = Erdos101Incidence.p131 p q r := by
  simp only [area, cross, Pi.sub_apply, Erdos101Incidence.p131]
end A5Round3
end
section
namespace H3ElekesSzabo
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K]
theorem p755 [IsAlgClosed K] {f g : K[X]} {n : ℕ}
    (hf : f.natDegree ≠ 0) (hn : g.natDegree ≤ n) :
    f.resultant g f.natDegree n = 0 ↔ ∃ x : K, f.eval x = 0 ∧ g.eval x = 0 := by
  have hf₀ : f ≠ 0 := fun h => hf (by simp [h])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,
    Polynomial.coeff_natDegree, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf₀)),
    Polynomial.resultant_eq_zero_iff, and_iff_right (Or.inl hf₀),
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K f g]
  push Not
  simp [Polynomial.aeval_def]
theorem p190 [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) {f g : R[X]} {m n : ℕ}
    (hm : (f.map φ).natDegree = m) (hm₀ : m ≠ 0) (hn : g.natDegree ≤ n) :
    φ (f.resultant g m n) = 0 ↔
      ∃ x : K, (f.map φ).eval x = 0 ∧ (g.map φ).eval x = 0 := by
  rw [← Polynomial.resultant_map_map, ← hm]
  exact p755 (hm.trans_ne hm₀) (Polynomial.natDegree_map_le.trans hn)
end H3ElekesSzabo
end
section
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K]
private noncomputable def p86 {k : ℕ} (i : Fin k) :
    K[X] →+* MvPolynomial (Fin k) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (X i)
private theorem p560 {k : ℕ} (i : Fin k) (a : Fin k → K) :
    (MvPolynomial.eval a).comp (p86 i) = Polynomial.evalRingHom (a i) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [p86]
  · simp [p86]
noncomputable def p57 {k : ℕ}
    (F : K[X][Y]) (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) : MvPolynomial (Fin k) K :=
  (F.map (p86 i)).resultant (MvPolynomial.finSuccEquiv K k g) F.natDegree g.totalDegree
theorem p111 [IsAlgClosed K] {k : ℕ} {F : K[X][Y]}
    (hF : F.Monic) (hF₀ : F.natDegree ≠ 0)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) (a : Fin k → K) :
    MvPolynomial.eval a (p57 F g i) = 0 ↔
      ∃ t : K, F.evalEval (a i) t = 0 ∧ MvPolynomial.eval (Fin.cons t a) g = 0 := by
  have hm : ((F.map (p86 i)).map (MvPolynomial.eval a)).natDegree = F.natDegree := by
    rw [Polynomial.map_map]
    exact hF.natDegree_map _
  have hn : (MvPolynomial.finSuccEquiv K k g).natDegree ≤ g.totalDegree := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree _ _
  have h := p190 (MvPolynomial.eval a) hm hF₀ hn
  simpa only [p57, Polynomial.map_map, p560,
    Polynomial.map_evalRingHom_eval, ← MvPolynomial.eval_eq_eval_mv_eval'] using h
end H3ElekesSzabo
end
section
namespace A5Round2
open Finset MvPolynomial H3ElekesSzabo
open scoped Classical Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K]
theorem p788 {σ : Type*} {f g : (MvPolynomial σ K)[X]} {m n : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).totalDegree + i ≤ m)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).totalDegree + i ≤ n) :
    (f.resultant g m n).totalDegree ≤ m * n := by
  let w (j : Fin (m + n)) : ℕ := if j.val < m then n else 0
  have hentry (i j : Fin (m + n)) (hne : f.sylvester g m n i j ≠ 0) :
      (f.sylvester g m n i j).totalDegree + i.val ≤ j.val + w j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      simp only [w, Fin.val_castAdd, if_pos j.isLt]
      split_ifs at hne ⊢ with h
      · have hi : j.val ≤ i.val := h.1
        have hd := hg (i.val - j.val) hne
        omega
      · exact (hne rfl).elim
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      have hj : ¬ m + j.val < m := by omega
      simp only [w, Fin.val_natAdd, if_neg hj, add_zero]
      split_ifs at hne ⊢ with h
      · have hi : j.val ≤ i.val := h.1
        have hd := hf (i.val - j.val) hne
        omega
      · exact (hne rfl).elim
  have hweight : (∑ j, w j) = m * n := by
    rw [Fin.sum_univ_add]
    have hw₁ (j : Fin m) : w (j.castAdd n) = n := by simp [w, j.isLt]
    have hw₂ (j : Fin n) : w (j.natAdd m) = 0 := by
      have h : ¬ m + j.val < m := by omega
      simp [w, h]
    simp [hw₁, hw₂]
  rw [Polynomial.resultant, Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro τ _
  let a (j : Fin (m + n)) := f.sylvester g m n (τ j) j
  apply (totalDegree_smul_le _ _).trans
  change (∏ j, a j).totalDegree ≤ m * n
  by_cases hz : ∃ j, a j = 0
  · obtain ⟨j, hj⟩ := hz
    simp [Finset.prod_eq_zero (Finset.mem_univ j) hj]
  · push Not at hz
    apply (totalDegree_finsetProd _ _).trans
    have hsum := sum_le_sum (s := (univ : Finset (Fin (m + n))))
      (fun j _ => hentry (τ j) j (hz j))
    simp only [sum_add_distrib, hweight, Equiv.sum_comp τ (fun j : Fin (m + n) => j.val)] at hsum
    exact Nat.le_of_add_le_add_right (hsum.trans_eq (Nat.add_comm _ _))
private noncomputable def p69 {k : ℕ} (i : Fin k) : K[X] →+* MvPolynomial (Fin k) K :=
  Polynomial.eval₂RingHom C (X i)
private theorem p785 {k : ℕ} (i : Fin k) (p : K[X]) :
    (p69 i p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_support, map_sum]
  apply totalDegree_finsetSum_le
  intro j hj
  rw [show p69 i (Polynomial.monomial j (p.coeff j)) =
    C (p.coeff j) * X i ^ j by simp [p69, Polynomial.eval₂_monomial]]
  exact (totalDegree_mul _ _).trans (by
    simpa using (totalDegree_pow (X i : MvPolynomial (Fin k) K) j).trans
      (by simpa using Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)))
theorem p436 {k : ℕ} {F : K[X][Y]}
    (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ F.natDegree)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) :
    (p57 F g i).totalDegree ≤ F.natDegree * g.totalDegree := by
  let f := F.map (p69 i)
  change (f.resultant (finSuccEquiv K k g) F.natDegree g.totalDegree).totalDegree ≤ _
  refine p788 ?_ (totalDegree_coeff_finSuccEquiv_add_le g)
  intro j hj
  rw [show f.coeff j = p69 i (F.coeff j) from Polynomial.coeff_map ..] at hj ⊢
  have hn : F.coeff j ≠ 0 := fun hz => hj (by rw [hz, map_zero])
  exact (Nat.add_le_add_right (p785 i (F.coeff j)) j).trans (hF j hn)
end A5Round2
end
section
namespace A5Round3
open A5Round2 H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial
private theorem degree_add {σ : Type*} {p q : MvPolynomial σ ℂ}
  {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
  (p + q).totalDegree ≤ d := (totalDegree_add ..).trans (max_le hp hq)
private theorem degree_sub {σ : Type*} {p q : MvPolynomial σ ℂ}
  {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
  (p - q).totalDegree ≤ d := (totalDegree_sub ..).trans (max_le hp hq)
private theorem degree_mul {σ : Type*} {p q : MvPolynomial σ ℂ}
  {d e : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
  (p * q).totalDegree ≤ d + e := (totalDegree_mul ..).trans (Nat.add_le_add hp hq)
private theorem degree_pow {σ : Type*} {p : MvPolynomial σ ℂ} {d n : ℕ}
    (hp : p.totalDegree ≤ d) : (p ^ n).totalDegree ≤ n * d :=
  (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hp)
private theorem p303 {σ : Type*} {p q : (MvPolynomial σ ℂ)[X]} {d e : ℕ}
    (hp : ∀ j, (p.coeff j).totalDegree ≤ d) (hq : ∀ j, (q.coeff j).totalDegree ≤ e) :
    ∀ j, ((p * q).coeff j).totalDegree ≤ d + e := by
  intro j
  rw [Polynomial.coeff_mul]
  exact totalDegree_finsetSum_le (fun ij _ => degree_mul (hp ij.1) (hq ij.2))
private theorem p505 {σ : Type*} {p : (MvPolynomial σ ℂ)[X]}
    (hp : ∀ j, (p.coeff j).totalDegree ≤ 1) (n : ℕ) :
    ∀ j, ((p ^ n).coeff j).totalDegree ≤ n := by
  induction n with
  | zero => intro j; by_cases h : j = 0 <;> simp [Polynomial.coeff_one, h]
  | succ n ih => simpa only [pow_succ, Nat.succ_eq_add_one] using p303 ih hp
private theorem p504 {σ : Type*} {a v : MvPolynomial σ ℂ}
    (ha : a.totalDegree ≤ 1) (hv : v.totalDegree ≤ 1) (j : ℕ) :
    ((p3 a v).coeff j).totalDegree ≤ 1 := by
  cases j with
  | zero => simpa [p3] using ha
  | succ j =>
    cases j with
    | zero => simpa [p3] using hv
    | succ j => simp [p3]
theorem p304 {σ : Type*} (g : CPoly) (e : CPoint)
    (x : PlanePoint (MvPolynomial σ ℂ)) (hx : ∀ i, (x i).totalDegree ≤ 1) (j : ℕ) :
    ((pencil (MvPolynomial.map C g) (C ∘ e) x).coeff j).totalDegree ≤ g.totalDegree := by
  let a := fun i => p3 (x i) (C (e i) - x i)
  let f : CPoly →+* (MvPolynomial σ ℂ)[X] :=
    (aeval (R := MvPolynomial σ ℂ) a).toRingHom.comp (MvPolynomial.map C)
  change ((f g).coeff j).totalDegree ≤ _
  conv_lhs => rw [g.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply totalDegree_finsetSum_le
  intro m hm
  change (((aeval a) (MvPolynomial.map C (monomial m (g.coeff m)))).coeff j).totalDegree ≤ _
  rw [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  have hi (i : Fin 2) (n : ℕ) : ((a i ^ m i).coeff n).totalDegree ≤ m i :=
    p505 (p504 (hx i) (degree_sub (by simp) (hx i))) (m i) n
  have h := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  exact (degree_mul (d := 0) (by simp) (p303 (hi 0) (hi 1) j)).trans (by simpa using h)
noncomputable def p153 {σ : Type*} (g : CPoly) (e f : CPoint)
    (x z : PlanePoint (MvPolynomial σ ℂ)) : MvPolynomial σ ℂ :=
  p22 (MvPolynomial.map C g) (C ∘ e) (C ∘ f) x z
theorem p533 {σ : Type*} (g : CPoly) (e f : CPoint)
    (x z : PlanePoint (MvPolynomial σ ℂ)) (hx : ∀ i, (x i).totalDegree ≤ 1)
    (hz : ∀ i, (z i).totalDegree ≤ 1) (hd : g.totalDegree ≤ 3) :
    (p153 g e f x z).totalDegree ≤ 7 := by
  let b := -area (C ∘ f) z x
  let w := cross (z - C ∘ f) (C ∘ e - x)
  let p := pencil (MvPolynomial.map C g) (C ∘ e) x
  have hb : b.totalDegree ≤ 2 := by
    dsimp only [b, area, cross, Pi.sub_apply, Function.comp_apply]
    rw [totalDegree_neg]
    exact degree_sub
      (degree_mul (d := 1) (e := 1) (degree_sub (hz _) (by simp)) (degree_sub (hx _) (by simp)))
      (degree_mul (d := 1) (e := 1) (degree_sub (hz _) (by simp)) (degree_sub (hx _) (by simp)))
  have hw : w.totalDegree ≤ 2 := by
    dsimp only [w, cross, Pi.sub_apply, Function.comp_apply]
    exact degree_sub
      (degree_mul (d := 1) (e := 1) (degree_sub (hz _) (by simp)) (degree_sub (by simp) (hx _)))
      (degree_mul (d := 1) (e := 1) (degree_sub (hz _) (by simp)) (degree_sub (by simp) (hx _)))
  have hp (j : ℕ) : (p.coeff j).totalDegree ≤ 3 := (p304 g e x hx j).trans hd
  change (p.coeff 3 * b ^ 2 + p.coeff 2 * b * w + p.coeff 1 * w ^ 2).totalDegree ≤ 7
  exact degree_add (degree_add (degree_mul (hp 3) (degree_pow hb))
    (degree_mul (degree_mul (hp 2) hb) hw)) (degree_mul (hp 1) (degree_pow hw))
set_option maxHeartbeats 800000 in
theorem p338 {σ R : Type*} [CommRing R] (φ : ℂ →+* R)
    (a : σ → R) (g : CPoly) (e f : CPoint) (x z : PlanePoint (MvPolynomial σ ℂ)) :
    eval₂ φ a (p153 g e f x z) =
      p22 (MvPolynomial.map φ g) (φ ∘ e) (φ ∘ f) (eval₂ φ a ∘ x) (eval₂ φ a ∘ z) := by
  let h := eval₂Hom φ a
  have hc : h.comp C = φ := by ext c; simp [h]
  change h (p22 (MvPolynomial.map C g) (C ∘ e) (C ∘ f) x z) = _
  rw [p693 h, MvPolynomial.map_map, hc]
  change p22 (MvPolynomial.map φ g) ((h.comp C) ∘ e) ((h.comp C) ∘ f)
    (eval₂ φ a ∘ x) (eval₂ φ a ∘ z) = _
  rw [hc]
theorem p576 {σ : Type*} (a : σ → ℂ) (g : CPoly) (e f : CPoint)
    (x z : PlanePoint (MvPolynomial σ ℂ)) :
    eval a (p153 g e f x z) =
      p22 g e f (eval a ∘ x) (eval a ∘ z) := by
  have he : eval₂ (RingHom.id ℂ) a = eval a := by funext p; exact eval₂_id p
  have h := p338 (RingHom.id ℂ) a g e f x z
  rw [he, MvPolynomial.map_id] at h
  exact h
private theorem p756 {g : CPoly} (hd : g.totalDegree ≤ 3)
    {e f x : CPoint} (hef : e ≠ f) (he : eval e g ≠ 0) (hf : eval f g ≠ 0)
    (hx : eval x g = 0) :
    ∃ z, p22 g e f x z ≠ 0 := by
  have hex : x ≠ e := fun h => he (h ▸ hx)
  by_cases hline : x ∈ line[ℂ, e, f]
  · have hjoin : line[ℂ, x, e] = line[ℂ, e, f] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hline (left_mem_affineSpan_pair ..) hex
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (show f ∈ line[ℂ, x, e] by rw [hjoin]; exact right_mem_affineSpan_pair ..)
    have hparam : along x e t = f := (p63 ..).trans ht
    have ht0 : p19 g e x t ≠ 0 := by
      intro hz
      apply hf
      rw [← hparam, ← p80, p81 hd, hx, hz]
      ring
    have hz : ∃ z : CPoint, cross (z - f) (e - x) ≠ 0 := by
      by_contra! h
      apply hex
      have hsub (i : Fin 2) : (e - x) i = 0 := by
        fin_cases i
        · have hh := h (f + ![0, 1])
          change (f 0 + 0 - f 0) * (e 1 - x 1) - (f 1 + 1 - f 1) * (e 0 - x 0) = 0 at hh
          change e 0 - x 0 = 0
          linear_combination -hh
        · have hh := h (f + ![1, 0])
          change (f 0 + 1 - f 0) * (e 1 - x 1) - (f 1 + 0 - f 1) * (e 0 - x 0) = 0 at hh
          change e 1 - x 1 = 0
          linear_combination hh
      funext i
      exact (sub_eq_zero.mp (hsub i)).symm
    obtain ⟨z, hz⟩ := hz
    have hc : area f z (along x e t) = 0 := by rw [hparam]; simp [area, cross, Pi.sub_apply]
    exact ⟨z, by rw [p273 _ _ _ _ _ _ hc]; exact mul_ne_zero (pow_ne_zero _ hz) ht0⟩
  · have hh : area e f x ≠ 0 := fun hz => hline
      ((Erdos101Incidence.p387 hef).mpr ((p293 ..).symm.trans hz))
    have ht : p19 g e x 1 ≠ 0 := by
      have h1 : along x e 1 = e := by funext i; simp [along]
      intro hz
      apply he
      rw [← h1, ← p80, p81 hd, hx, hz]
      ring
    have hc : area f e (along x e 1) = 0 := by
      have h1 : along x e 1 = e := by funext i; simp [along]
      rw [h1]
      simp only [area, cross, Pi.sub_apply]
      ring
    refine ⟨e, ?_⟩
    rw [p273 _ _ _ _ _ _ hc]
    have hcross : cross (e - f) (e - x) = area e f x := by
      simp only [area, cross, Pi.sub_apply]
      ring
    exact mul_ne_zero (pow_ne_zero _ (hcross.symm ▸ hh)) ht
theorem p650 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    {e f x : CPoint} (hef : e ≠ f) (he : eval e g ≠ 0) (hf : eval f g ≠ 0)
    (hx : eval x g = 0) :
    {z : CPoint | eval z g = 0 ∧ p22 g e f x z = 0}.Finite := by
  let P : CPoly := p153 g e f (C ∘ x) X
  have hP (z : CPoint) : eval z P = p22 g e f x z := by
    rw [p576]
    congr 1
    · funext i; simp
    · funext i; simp
  have hPn : P ≠ 0 := by
    obtain ⟨z, hz⟩ := p756 hd.le hef he hf hx
    intro hPz
    exact hz (by rw [← hP, hPz, map_zero])
  have hdeg : P.totalDegree ≤ 2 := by
    let b : CPoly := -area (C ∘ f) X (C ∘ x)
    let w : CPoly := cross (X - C ∘ f) (C ∘ e - C ∘ x)
    have hcoeff (n : ℕ) : (pencil (MvPolynomial.map (C : ℂ →+* CPoly) g) (C ∘ e) (C ∘ x)).coeff n =
        C ((pencil g e x).coeff n) := by
      rw [← map_pencil, Polynomial.coeff_map]
    have hb : b.totalDegree ≤ 1 := by
      dsimp only [b, area, cross, Pi.sub_apply, Function.comp_apply]
      rw [totalDegree_neg]
      exact degree_sub
        (degree_mul (d := 1) (e := 0) (degree_sub (by simp) (by simp)) (degree_sub (by simp) (by simp)))
        (degree_mul (d := 1) (e := 0) (degree_sub (by simp) (by simp)) (degree_sub (by simp) (by simp)))
    have hw : w.totalDegree ≤ 1 := by
      dsimp only [w, cross, Pi.sub_apply, Function.comp_apply]
      exact degree_sub
        (degree_mul (d := 1) (e := 0) (degree_sub (by simp) (by simp)) (degree_sub (by simp) (by simp)))
        (degree_mul (d := 1) (e := 0) (degree_sub (by simp) (by simp)) (degree_sub (by simp) (by simp)))
    change (((pencil _ _ _).coeff 3) * b ^ 2 +
      ((pencil _ _ _).coeff 2) * b * w + ((pencil _ _ _).coeff 1) * w ^ 2).totalDegree ≤ 2
    rw [hcoeff, hcoeff, hcoeff]
    exact degree_add (degree_add
      (degree_mul (d := 0) (by simp) (degree_pow hb))
      (degree_mul (degree_mul (d := 0) (by simp) hb) hw))
      (degree_mul (d := 0) (by simp) (degree_pow hw))
  let S : Set CPoint := {z | eval z g = 0 ∧ eval z P = 0}
  suffices S.Finite by simpa only [S, hP] using this
  by_cases hp : 0 < P.totalDegree
  · have hnd : ¬ g ∣ P := by
      intro h
      have hd' := totalDegree_le_of_dvd_of_isDomain h hPn
      omega
    by_contra! hS
    have : Infinite S := Set.infinite_coe_iff.mpr hS
    obtain ⟨A, hA⟩ := Finset.exists_card_eq (α := S) 13
    have hc := Erdos101Incidence.p163 hg hnd hp (A.image Subtype.val) (by
      intro z hz
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
      exact r.property)
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hA] at hc
    rw [hd] at hc
    omega
  · have hconst := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hp)
    have hS : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hzP := hz.2
      rw [hconst, eval_C] at hzP
      exact hPn (hconst.trans (hzP ▸ map_zero _))
    simp [hS]
end A5Round3
end
section
namespace A5Round3
open A5Round2 H3ElekesSzabo MvPolynomial
open scoped Classical Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K]
private theorem p581 {R : Type*} [CommRing R] {k : ℕ}
    (φ : K →+* R) (a : Fin k → R) (i : Fin k) :
    (eval₂Hom φ a).comp (A5Round2.p69 i) = Polynomial.eval₂RingHom φ (a i) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [A5Round2.p69]
  · simp [A5Round2.p69]
private theorem p579 {R : Type*} [CommRing R] {k : ℕ}
    (φ : K →+* R) (a : Fin k → R) (t : R) (g : MvPolynomial (Fin (k + 1)) K) :
    (finSuccEquiv K k g).eval₂ (eval₂Hom φ a) t = eval₂ φ (Fin.cons t a) g := by
  let lhs : MvPolynomial (Fin (k + 1)) K →+* R :=
    (Polynomial.eval₂RingHom (eval₂Hom φ a) t).comp (finSuccEquiv K k).toRingHom
  have he : lhs = eval₂Hom φ (Fin.cons t a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lhs, finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [lhs, finSuccEquiv_X_zero]
      · simp [lhs, finSuccEquiv_X_succ]
  exact RingHom.congr_fun he g
theorem p336 {R : Type*} [CommRing R] {k : ℕ}
    (φ : K →+* R) (F : K[X][Y]) (hFd : F.natDegree ≠ 0)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) (a : Fin k → R) (t : R)
    (hF : (F.map (Polynomial.eval₂RingHom φ (a i))).eval t = 0)
    (hg : eval₂ φ (Fin.cons t a) g = 0) :
    eval₂ φ a (p57 F g i) = 0 := by
  let F' := F.map (A5Round2.p69 i)
  change (eval₂Hom φ a) (F'.resultant (finSuccEquiv K k g) F.natDegree g.totalDegree) = 0
  apply Erdos101Incidence.p385
  · exact Polynomial.natDegree_map_le
  · rw [MvPolynomial.natDegree_finSuccEquiv]
    exact degreeOf_le_totalDegree _ _
  · exact Or.inl hFd
  · have he : ((F'.map (eval₂Hom φ a)).eval t) = 0 := by
      rw [show F' = F.map (A5Round2.p69 i) from rfl, Polynomial.map_map, p581]
      exact hF
    simpa only [Polynomial.eval_map] using he
  · simpa only [p579] using hg
noncomputable def mixedNorm (F₀ F₁ : K[X][Y]) (g : MvPolynomial (Fin 4) K) :
    BiPoly K :=
  p57 F₁ (p57 F₀ g (1 : Fin 3)) (1 : Fin 2)
theorem p566 [IsAlgClosed K] {F₀ F₁ : K[X][Y]}
    (hm₀ : F₀.Monic) (hm₁ : F₁.Monic) (hd₀ : F₀.natDegree ≠ 0) (hd₁ : F₁.natDegree ≠ 0)
    (g : MvPolynomial (Fin 4) K) (s t : K) :
    eval ![s, t] (mixedNorm F₀ F₁ g) = 0 ↔
      ∃ a b : K, F₀.evalEval s a = 0 ∧ F₁.evalEval t b = 0 ∧ eval ![a, b, s, t] g = 0 := by
  unfold mixedNorm
  rw [p111 hm₁ hd₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨b, hb, hg⟩
    obtain ⟨a, ha, he⟩ := (p111 hm₀ hd₀ g (1 : Fin 3)
      ![b, s, t]).mp hg
    exact ⟨a, b, ha, hb, he⟩
  · rintro ⟨a, b, ha, hb, hg⟩
    exact ⟨b, hb, (p111 hm₀ hd₀ g (1 : Fin 3)
      ![b, s, t]).mpr ⟨a, ha, hg⟩⟩
theorem p529 {F₀ F₁ : K[X][Y]}
    (hF₀ : ∀ j, F₀.coeff j ≠ 0 → (F₀.coeff j).natDegree + j ≤ F₀.natDegree)
    (hF₁ : ∀ j, F₁.coeff j ≠ 0 → (F₁.coeff j).natDegree + j ≤ F₁.natDegree)
    (g : MvPolynomial (Fin 4) K) :
    (mixedNorm F₀ F₁ g).totalDegree ≤ F₁.natDegree * F₀.natDegree * g.totalDegree := by
  unfold mixedNorm
  calc
    _ ≤ F₁.natDegree * (p57 F₀ g (1 : Fin 3)).totalDegree :=
      p436 hF₁ _ _
    _ ≤ F₁.natDegree * (F₀.natDegree * g.totalDegree) :=
      Nat.mul_le_mul_left _ (p436 hF₀ _ _)
    _ = _ := by rw [Nat.mul_assoc]
theorem p580 {R : Type*} [CommRing R]
    (φ : K →+* R) {F₀ F₁ : K[X][Y]} (hd₀ : F₀.natDegree ≠ 0) (hd₁ : F₁.natDegree ≠ 0)
    (g : MvPolynomial (Fin 4) K) (s t a b : R)
    (ha : (F₀.map (Polynomial.eval₂RingHom φ s)).eval a = 0)
    (hb : (F₁.map (Polynomial.eval₂RingHom φ t)).eval b = 0)
    (hg : eval₂ φ ![a, b, s, t] g = 0) :
    eval₂ φ ![s, t] (mixedNorm F₀ F₁ g) = 0 := by
  apply p336 φ F₁ hd₁ _ _ _ b hb
  exact p336 φ F₀ hd₀ g (1 : Fin 3) ![b, s, t] a ha hg
end A5Round3
end
section
namespace A5Round3
open A5Round2 H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial Polynomial.Bivariate
def projectX (s : ℂ) (p : CPoint) : ℂ := p 0 + s * p 1
def fromChart (s u v : ℂ) : CPoint := ![u - s * v, v]
@[simp] theorem p269 (s u v : ℂ) : projectX s (fromChart s u v) = u := by
  simp [projectX, fromChart]
private theorem p246 (s : ℂ) (p : CPoint) : fromChart s (projectX s p) (p 1) = p := by
  funext i
  fin_cases i <;> simp [fromChart, projectX]
private theorem p647 (p q : CPoint) (hne : p ≠ q) :
    {s : ℝ | projectX s p = projectX s q}.Finite := by
  apply Set.Subsingleton.finite
  intro s hs t ht
  by_contra hst
  have hst' : (s : ℂ) ≠ (t : ℂ) := by exact_mod_cast hst
  have hs' : p 0 + (s : ℂ) * p 1 = q 0 + (s : ℂ) * q 1 := hs
  have ht' : p 0 + (t : ℂ) * p 1 = q 0 + (t : ℂ) * q 1 := ht
  have he : ((s : ℂ) - t) * (p 1 - q 1) = 0 := by linear_combination hs' - ht'
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hst'))
  have h₀ : p 0 = q 0 := by rwa [h₁, add_right_cancel_iff] at hs'
  apply hne
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
private theorem p619 {g : CPoly} (hg : g ≠ 0) (S : Finset CPoint)
    (T : CPoint → Set CPoint) (hT : ∀ x ∈ S, (T x).Finite) :
    ∃ s : ℝ, (p5 g).eval (s : ℂ) ≠ 0 ∧
      ∀ x ∈ S, ∀ z ∈ T x, projectX s z = projectX s x → z = x := by
  let bad : Set ℝ := {s : ℝ | (p5 g).eval (s : ℂ) = 0}
  have hbad : bad.Finite :=
    (Polynomial.finite_setOfPred_isRoot (p104 hg)).preimage
      Complex.ofReal_injective.injOn
  let collision : Set ℝ := ⋃ x ∈ (S : Set CPoint), ⋃ z ∈ T x \ {x}, {s : ℝ | projectX s z = projectX s x}
  have hcollision : collision.Finite := S.finite_toSet.biUnion fun x hx =>
    ((hT x hx).subset (Set.sdiff_subset : T x \ {x} ⊆ T x)).biUnion
      fun z hz => p647 z x hz.2
  obtain ⟨s, hs⟩ := (hbad.union hcollision).exists_notMem
  refine ⟨s, fun hz => hs (Or.inl hz), ?_⟩
  intro x hx z hz he
  by_contra hne
  have hm : s ∈ collision := by
    apply Set.mem_iUnion.mpr
    refine ⟨x, Set.mem_iUnion.mpr ⟨hx, Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨⟨hz, hne⟩, he⟩⟩⟩⟩
  exact hs (Or.inr hm)
def curveFiber (g : CPoly) (s u : ℂ) : Set CPoint :=
  {p | eval p g = 0 ∧ projectX s p = u}
theorem p648 {g : CPoly} {s : ℂ} (hs : (p5 g).eval s ≠ 0) (u : ℂ) :
    (curveFiber g s u).Finite := by
  obtain ⟨F, hm, _, _, hF⟩ := H3ElekesSzabo.p358 g s hs
  let R : Set ℂ := {v | F.evalEval u v = 0}
  have hR : R.Finite := by
    simpa only [R, Polynomial.IsRoot.def, Polynomial.map_evalRingHom_eval] using
      Polynomial.finite_setOfPred_isRoot (hm.map (Polynomial.evalRingHom u)).ne_zero
  apply (hR.image (fromChart s u)).subset
  intro p hp
  have he := p246 s p
  rw [hp.2] at he
  refine ⟨p 1, (hF u (p 1)).mpr ?_, he⟩
  change eval (fromChart s u (p 1)) g = 0
  rw [he]
  exact hp.1
end A5Round3
end
section
namespace A5Round3
open A5Round2 H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial Polynomial.Bivariate
private noncomputable def firstPoint (s : ℂ) : PlanePoint (MvPolynomial (Fin 4) ℂ) :=
  ![X 2 - C s * X 0, X 0]
private noncomputable def p199 (t : ℂ) : PlanePoint (MvPolynomial (Fin 4) ℂ) :=
  ![X 3 - C t * X 1, X 1]
noncomputable def p67 (g : CPoly) (e f : CPoint) (s : ℂ) :
    MvPolynomial (Fin 4) ℂ :=
  p153 g e f (firstPoint s) (p199 s)
theorem p532 {g : CPoly} (hd : g.totalDegree ≤ 3)
    (e f : CPoint) (s : ℂ) :
    (p67 g e f s).totalDegree ≤ 7 := by
  have hlin (a b : Fin 4) (c : ℂ) : (X a - C c * X b).totalDegree ≤ 1 := by
    apply (totalDegree_sub ..).trans
    refine max_le (by simp) ((totalDegree_mul ..).trans ?_)
    simp
  have hf (i : Fin 2) : ((firstPoint s) i).totalDegree ≤ 1 := by
    fin_cases i
    · exact hlin ..
    · change (X (1 - 1 : Fin 4) : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1
      simp
  have hs (i : Fin 2) : ((p199 s) i).totalDegree ≤ 1 := by
    fin_cases i
    · exact hlin ..
    · change (X (1 : Fin 4) : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1
      simp
  exact p533 _ _ _ _ _ hf hs hd
theorem p337 {R : Type*} [CommRing R] (φ : ℂ →+* R)
    (g : CPoly) (e f : CPoint) (s : ℂ) (a b u v : R) :
    eval₂ φ ![a, b, u, v] (p67 g e f s) =
      let x : PlanePoint R := ![u - φ s * a, a]
      let z : PlanePoint R := ![v - φ s * b, b]
      let h := MvPolynomial.map φ g
      p22 h (φ ∘ e) (φ ∘ f) x z := by
  have h₁ : eval₂ φ ![a, b, u, v] ∘ firstPoint s = ![u - φ s * a, a] := by
    funext i
    fin_cases i <;> simp [firstPoint]
  have h₂ : eval₂ φ ![a, b, u, v] ∘ p199 s = ![v - φ s * b, b] := by
    funext i
    fin_cases i <;> simp [p199]
  simp only [p67, p338, h₁, h₂]
theorem p573 (g : CPoly) (e f : CPoint) (s a b u v : ℂ) :
    eval ![a, b, u, v] (p67 g e f s) =
      p22 g e f (fromChart s u a) (fromChart s v b) := by
  simpa [fromChart, Function.comp_def, MvPolynomial.map_id] using
    p337 (RingHom.id ℂ) g e f s a b u v
end A5Round3
end
section
namespace A5Round3
open A5Round2 H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial Polynomial.Bivariate
def FullTurn (g : CPoly) (e f x z : CPoint) : Prop :=
  ∃ y : CPoint, ∃ a b : ℂ,
    eval y g = 0 ∧ (pencil g e y).coeff 3 ≠ 0 ∧ (pencil g f y).coeff 3 ≠ 0 ∧
    p19 g e y a = 0 ∧ p19 g f y b = 0 ∧
    x = along y e a ∧ z = along y f b
@[simp] private theorem along_zero {R : Type*} [CommRing R] (y e : PlanePoint R) :
  along y e 0 = y := by funext i; simp [along]
@[simp] private theorem along_one {R : Type*} [CommRing R] (y e : PlanePoint R) :
  along y e 1 = e := by funext i; simp [along]
theorem p420 {R : Type*} [Field R] {g : BiPoly R}
    (hd : g.totalDegree ≤ 3) {e y : PlanePoint R} (he : eval e g ≠ 0)
    (hy : eval y g = 0) {a : R} (ha : p19 g e y a = 0) :
    let x := along y e a
    eval x g = 0 ∧ ∃ t, along x e t = y ∧ p19 g e x t = 0 := by
  by_cases hzero : a = 0
  · subst a
    simp only [along_zero]
    exact ⟨hy, 0, along_zero y e, ha⟩
  let x : PlanePoint R := along y e a
  have hx : eval x g = 0 := by
    rw [show x = along y e a from rfl, ← p80, p81 hd, hy, ha, mul_zero, add_zero]
  have hne : a ≠ 1 := by
    intro h
    exact he (by simpa only [x, h, along_one] using hx)
  let t : R := a / (a - 1)
  have hden : a - 1 ≠ 0 := sub_ne_zero.mpr hne
  have ht : (a - 1) * t = a := mul_div_cancel₀ a hden
  have hparam : along x e t = y := by
    funext i
    change y i + (e i - y i) * a + (e i - (y i + (e i - y i) * a)) * t = y i
    linear_combination -(e i - y i) * ht
  have h := p80 g e x t
  rw [p81 hd, hx, hparam, hy, zero_add] at h
  exact ⟨hx, t, hparam, (mul_eq_zero.mp h).resolve_left (div_ne_zero hzero hden)⟩
private theorem p801 {R : Type*} [Field R] {g : BiPoly R}
    (hd : g.totalDegree ≤ 3) {e f y : PlanePoint R} (he : eval e g ≠ 0) (hf : eval f g ≠ 0)
    (hy : eval y g = 0) {a b : R} (ha : p19 g e y a = 0) (hb : p19 g f y b = 0) :
    let x := along y e a
    let z := along y f b
    eval x g = 0 ∧ eval z g = 0 ∧ p22 g e f x z = 0 := by
  dsimp only
  obtain ⟨hx, t, ht, ht0⟩ := p420 hd he hy ha
  obtain ⟨hz, _, _, _⟩ := p420 hd hf hy hb
  have hcol (c : PlanePoint R) (s : R) : area c (along y c s) y = 0 := by
    simp only [area, cross, along, Pi.sub_apply]
    ring
  exact ⟨hx, hz, by rw [p273 _ _ _ _ _ t (by rw [ht]; exact hcol f b), ht0, mul_zero]⟩
private theorem p359 {R : Type*} [CommRing R] [IsDomain R]
    (f : CPoly →+* R) (g : CPoly) (hg : g ≠ 0) (hz : f g = 0) :
    ∃ h : CPoly, Irreducible h ∧ h ∣ g ∧ f h = 0 := by
  have hu : ¬ IsUnit g := fun hu => (hu.map f).ne_zero hz
  obtain ⟨h, hh, a, he⟩ := WfDvdMonoid.exists_irreducible_factor hu hg
  have ha : a ≠ 0 := by intro h; exact hg (by simp [he, h])
  have hd : g.totalDegree = h.totalDegree + a.totalDegree := by
    rw [he, totalDegree_mul_of_isDomain hh.ne_zero ha]
  have hpos : 0 < h.totalDegree := by
    by_contra! h0
    have hhC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
    have hc : h.coeff 0 ≠ 0 := by
      intro hz'
      exact hh.ne_zero (by simpa [hz'] using hhC)
    exact hh.not_isUnit (hhC ▸ (isUnit_iff_ne_zero.mpr hc).map C)
  rw [he, map_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · exact ⟨h, hh, ⟨a, he⟩, hz⟩
  · obtain ⟨b, hi, hb, hb0⟩ := p359 f a ha hz
    exact ⟨b, hi, hb.trans ⟨h, by rw [he, mul_comm]⟩, hb0⟩
termination_by g.totalDegree
decreasing_by omega
private noncomputable abbrev p45 (g : CPoly) : CPoly →+* curveRing g :=
  Ideal.Quotient.mk _
private noncomputable def constants {T : Type*} [CommRing T] {g : CPoly} (ρ : curveRing g →+* T) : ℂ →+* T :=
  ρ.comp ((p45 g).comp C)
private noncomputable def coordinate {T : Type*} [CommRing T] {g : CPoly}
  (ρ : curveRing g →+* T) : PlanePoint T := fun i => ρ (p45 g (X i))
private theorem p578 {T : Type*} [CommRing T] {g : CPoly} (ρ : curveRing g →+* T) :
    eval₂ (constants ρ) (coordinate ρ) g = 0 := by
  have he : eval₂Hom (constants ρ) (coordinate ρ) = ρ.comp (p45 g) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [constants]
    · intro i; simp [coordinate]
  change eval₂Hom (constants ρ) (coordinate ρ) g = 0
  rw [he, RingHom.comp_apply, show p45 g g = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
private theorem p374 {T : Type*} [CommRing T] {g : CPoly} (ρ : curveRing g →+* T)
    (e : CPoint) (u : T) :
    ((p9 g e).map ρ).value u =
      p19 (MvPolynomial.map (constants ρ) g) (constants ρ ∘ e) (coordinate ρ) u := by
  let qC : ℂ →+* curveRing g := (p45 g).comp C
  let qX : PlanePoint (curveRing g) := fun i => p45 g (X i)
  let p := pencil (MvPolynomial.map qC g) (qC ∘ e) qX
  have hp : p.map ρ = pencil (MvPolynomial.map (constants ρ) g) (constants ρ ∘ e) (coordinate ρ) := by
    rw [show p = pencil (MvPolynomial.map qC g) (qC ∘ e) qX from rfl, map_pencil, MvPolynomial.map_map]
    rfl
  change ρ (p.coeff 3) * u ^ 2 + ρ (p.coeff 2) * u + ρ (p.coeff 1) = _
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Polynomial.coeff_map, hp]
  rfl
private def p18 {R : Type*} [CommRing R] (s : R) (p : PlanePoint R) : R := p 0 + s * p 1
private theorem chart_pair {R : Type*} [CommRing R] (s : R) (p : PlanePoint R) :
    ![p18 s p - s * p 1, p 1] = p := by
  funext i
  fin_cases i <;> simp [p18]
private theorem p564 {T : Type*} [CommRing T] [IsDomain T] {g : CPoly}
    (ρ : curveRing g →+* T) (hd : g.totalDegree = 3) (e f : CPoint)
    (he : eval e g ≠ 0) (hf : eval f g ≠ 0) (a b : T)
    (ha : ((p9 g e).map ρ).value a = 0)
    (hb : ((p9 g f).map ρ).value b = 0)
    (s : ℂ) (hs : (p5 g).eval s ≠ 0) :
    let φ := constants ρ
    let x := along (coordinate ρ) (φ ∘ e) a
    let z := along (coordinate ρ) (φ ∘ f) b
    eval₂ φ ![p18 (φ s) x, p18 (φ s) z]
      (mixedNorm (H3ElekesSzabo.p12 g s) (H3ElekesSzabo.p12 g s) (p67 g e f s)) = 0 := by
  dsimp only
  let ψ := algebraMap T (FractionRing T)
  let ρ' := ψ.comp ρ
  let φ := constants ρ'
  let y := coordinate ρ'
  let G := MvPolynomial.map φ g
  have hmap (r : ℂ) : φ r = ψ (constants ρ r) := rfl
  have hy : eval y G = 0 := by rw [eval_map]; exact p578 ρ'
  have hhe : eval (φ ∘ e) G ≠ 0 := by rw [eval_map, ← eval₂_comp]; exact (map_ne_zero φ).2 he
  have hhf : eval (φ ∘ f) G ≠ 0 := by rw [eval_map, ← eval₂_comp]; exact (map_ne_zero φ).2 hf
  have hha : p19 G (φ ∘ e) y (ψ a) = 0 := by
    rw [← p374 ρ']
    have h := congrArg ψ ha
    simpa [ρ', p14.map, p14.value] using h
  have hhb : p19 G (φ ∘ f) y (ψ b) = 0 := by
    rw [← p374 ρ']
    have h := congrArg ψ hb
    simpa [ρ', p14.map, p14.value] using h
  have hdeg : G.totalDegree ≤ 3 := by
    change (MvPolynomial.map φ g).totalDegree ≤ 3
    rw [totalDegree, support_map_of_injective _ φ.injective]
    exact hd.le
  obtain ⟨hx, hz, hleft⟩ := p801 hdeg hhe hhf hy hha hhb
  let x := along y (φ ∘ e) (ψ a)
  let z := along y (φ ∘ f) (ψ b)
  let u := p18 (φ s) x
  let v := p18 (φ s) z
  have h₀ := (H3ElekesSzabo.p241 φ g s hs u (x 1)).mpr (by
    rw [chart_pair]; rw [← eval_map]; exact hx)
  have h₁ := (H3ElekesSzabo.p241 φ g s hs v (z 1)).mpr (by
    rw [chart_pair]; rw [← eval_map]; exact hz)
  have hturn : eval₂ φ ![x 1, z 1, u, v] (p67 g e f s) = 0 := by
    rw [p337]
    change p22 G (φ ∘ e) (φ ∘ f) ![u - φ s * x 1, x 1] ![v - φ s * z 1, z 1] = 0
    rw [chart_pair, chart_pair, hleft]
  have hdn₀ : (H3ElekesSzabo.p12 g s).natDegree ≠ 0 := by simp [(H3ElekesSzabo.p122 g s hs).2.1, hd]
  have hzero := p580 φ hdn₀ hdn₀ _ u v (x 1) (z 1) h₀ h₁ hturn
  apply IsFractionRing.injective T (FractionRing T)
  rw [eval₂_comp_left, map_zero]
  change eval₂ φ _ _ = 0
  have hxy : (ψ ∘ ![
      p18 (constants ρ s) (along (coordinate ρ) (constants ρ ∘ e) a),
      p18 (constants ρ s) (along (coordinate ρ) (constants ρ ∘ f) b)]) = ![u, v] := by
    funext i
    fin_cases i
    · change ψ (p18 (constants ρ s) (along (coordinate ρ) (constants ρ ∘ e) a)) = u
      simp only [u, x, along, p18, y, coordinate, ρ', hmap, map_add, map_mul, map_sub,
        Function.comp_apply, RingHom.comp_apply]
    · change ψ (p18 (constants ρ s) (along (coordinate ρ) (constants ρ ∘ f) b)) = v
      simp only [v, z, along, p18, y, coordinate, ρ', hmap, map_add, map_mul, map_sub,
        Function.comp_apply, RingHom.comp_apply]
  rw [hxy]
  exact hzero
theorem p196 {g : CPoly} (hd : g.totalDegree ≤ 3) (e y : CPoint)
    (hy : eval y g = 0) (t : ℂ) :
    p19 g e y t = (p25 g e y).eval t := by
  let p := pencil g e y
  let q := p25 g e y
  have hcoeff (j : ℕ) : p.coeff (j + 1) = q.coeff j := by
    rw [show p = Polynomial.X * q from (p197 e hy).symm, Polynomial.coeff_X_mul]
  have hdeg : q.natDegree < 3 := (p418 g e y hd).trans_lt (by decide)
  change p.coeff 3 * t ^ 2 + p.coeff 2 * t + p.coeff 1 = q.eval t
  rw [hcoeff 2, hcoeff 1, hcoeff 0, Polynomial.eval_eq_sum_range' hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]
  ring
private theorem p779 {T : Type*} [CommRing T] {g : CPoly}
    (hd : g.totalDegree ≤ 3) (e f : CPoint) (s : ℂ) (ρ : curveRing g →+* T) (a b : T)
    (hspec : ∀ y : CPoint, ∀ hy : eval y g = 0, ∀ u v : ℂ,
      (pencil g e y).coeff 3 ≠ 0 → (pencil g f y).coeff 3 ≠ 0 →
      (p25 g e y).eval u = 0 → (p25 g f y).eval v = 0 →
      ∃ ev : T →+* ℂ, ev.comp ρ = p34 g y hy ∧ ev a = u ∧ ev b = v)
    (H : CPoly)
    (hHz : let φ := constants ρ
      let x := along (coordinate ρ) (φ ∘ e) a
      let z := along (coordinate ρ) (φ ∘ f) b
      eval₂Hom φ ![p18 (φ s) x, p18 (φ s) z] H = 0) :
    ∀ x z, FullTurn g e f x z → eval ![projectX s x, projectX s z] H = 0 := by
  let φ := constants ρ
  let x := along (coordinate ρ) (φ ∘ e) a
  let z := along (coordinate ρ) (φ ∘ f) b
  let θ := eval₂Hom φ ![p18 (φ s) x, p18 (φ s) z]
  change θ H = 0 at hHz
  rintro x₀ z₀ ⟨y, u, v, hy, hle, hlf, hu, hv, hx₀, hz₀⟩
  rw [hx₀, hz₀]
  have hu' : (p25 g e y).eval u = 0 := (p196 hd e y hy u).symm.trans hu
  have hv' : (p25 g f y).eval v = 0 := (p196 hd f y hy v).symm.trans hv
  obtain ⟨χ, hχ, hχa, hχb⟩ := hspec y hy u v hle hlf
    hu' hv'
  have hconst (r : ℂ) : χ (φ r) = r := by
    change (χ.comp ρ) (p45 g (C r)) = r
    rw [hχ]
    change eval y (C r) = r
    simp
  have hcoord (i : Fin 2) : χ (coordinate ρ i) = y i := by
    change (χ.comp ρ) (p45 g (X i)) = y i
    rw [hχ]
    change eval y (X i) = y i
    simp
  have hmap : χ.comp θ = eval ![projectX s (along y e u), projectX s (along y f v)] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [θ, RingHom.comp_apply, eval₂Hom_C, eval_C]
      exact hconst c
    · intro i
      simp only [θ, RingHom.comp_apply, eval₂Hom_X', eval_X]
      fin_cases i
      · change χ (p18 (φ s) x) = projectX s (along y e u)
        simp only [p18, projectX, x, along, map_add, map_mul, map_sub,
          Function.comp_apply, hcoord, hconst, hχa]
      · change χ (p18 (φ s) z) = projectX s (along y f v)
        simp only [p18, projectX, z, along, map_add, map_mul, map_sub,
          Function.comp_apply, hcoord, hconst, hχb]
  exact (RingHom.congr_fun hmap H).symm.trans (by rw [RingHom.comp_apply, hHz, map_zero])
private theorem p642 {T : Type*} [CommRing T] [IsDomain T] {g : CPoly}
    (hd : g.totalDegree = 3) (e f : CPoint) (he : eval e g ≠ 0) (hf : eval f g ≠ 0)
    (ρ : curveRing g →+* T) (a b : T)
    (har : ((p9 g e).map ρ).value a = 0)
    (hbr : ((p9 g f).map ρ).value b = 0)
    (hspec : ∀ y : CPoint, ∀ hy : eval y g = 0, ∀ u v : ℂ,
      (pencil g e y).coeff 3 ≠ 0 → (pencil g f y).coeff 3 ≠ 0 →
      (p25 g e y).eval u = 0 → (p25 g f y).eval v = 0 →
      ∃ ev : T →+* ℂ, ev.comp ρ = p34 g y hy ∧ ev a = u ∧ ev b = v)
    (s : ℂ) (hs : (p5 g).eval s ≠ 0)
    (N : CPoly) (hN : N = mixedNorm (H3ElekesSzabo.p12 g s) (H3ElekesSzabo.p12 g s) (p67 g e f s))
    (hNn : N ≠ 0) :
    ∃ H : CPoly, Irreducible H ∧ H ∣ N ∧
      ∀ x z, FullTurn g e f x z → eval ![projectX s x, projectX s z] H = 0 := by
  let φ := constants ρ
  let x := along (coordinate ρ) (φ ∘ e) a
  let z := along (coordinate ρ) (φ ∘ f) b
  let θ : CPoly →+* T := eval₂Hom φ ![p18 (φ s) x, p18 (φ s) z]
  have hzero := p564 ρ hd e f he hf a b har hbr s hs
  have hz : θ N = 0 := by
    change eval₂ φ ![p18 (φ s) x, p18 (φ s) z] N = 0
    rw [hN]
    exact hzero
  obtain ⟨H, hH, hdvd, hHz⟩ := p359 θ N hNn hz
  exact ⟨H, hH, hdvd, p779 hd.le e f s ρ a b hspec H hHz⟩
set_option maxHeartbeats 600000 in
theorem p597 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    (e f : CPoint) (he : eval e g ≠ 0) (hf : eval f g ≠ 0)
    (ha : (p9 g e).a ≠ 0) (hb : (p9 g f).a ≠ 0)
    (h₀ : ¬ IsSquare (algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g e).discr))
    (h₁ : ¬ IsSquare (algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g f).discr))
    (h₂ : ¬ IsSquare (algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g e).discr *
      algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g f).discr))
    (s : ℂ) (hs : (p5 g).eval s ≠ 0)
    (N : CPoly) (hN : N = mixedNorm (H3ElekesSzabo.p12 g s) (H3ElekesSzabo.p12 g s) (p67 g e f s))
    (hNn : N ≠ 0) :
    ∃ H : CPoly, Irreducible H ∧ H ∣ N ∧
      ∀ x z, FullTurn g e f x z → eval ![projectX s x, projectX s z] H = 0 := by
  obtain ⟨T, _, _, ρ, a, b, har, hbr, hspec⟩ :=
    p598 hg hd.le e f ha hb h₀ h₁ h₂
  exact p642 hd e f he hf ρ a b har hbr hspec s hs N hN hNn
end A5Round3
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial H3ElekesSzabo
open scoped Affine Classical Polynomial Polynomial.Bivariate
private theorem p610 {g : CPoly} (hg : g ≠ 0) (hd : g.totalDegree = 3) (p : CPoint) :
    ∃ q : CPoint, p ≠ q ∧ eval q g = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (p5 g).eval s ≠ 0 := by
    by_contra! h
    exact p104 hg (Polynomial.funext fun s => by simp [h s])
  obtain ⟨F, hFm, hFd, _, hF⟩ := p353 g s hs
  let u := p 0 + s * p 1 + 1
  let f := F.map (Polynomial.evalRingHom u)
  have hfd : f.natDegree = 3 := (hFm.natDegree_map _).trans (hFd.trans hd)
  have hf : f.degree ≠ 0 := by
    intro h
    have hdz : f.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h
    omega
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_root f hf
  have huv : F.evalEval u v = 0 := by
    change f.eval v = 0 at hv
    rwa [Polynomial.map_evalRingHom_eval] at hv
  let q : CPoint := ![u - s * v, v]
  refine ⟨q, ?_, (hF u v).mp huv⟩
  intro h
  have he : q 0 + s * q 1 = u := by simp [q]
  rw [← h] at he
  exact one_ne_zero (by dsimp [u] at he; linear_combination -he)
private theorem p730 {p q : CPoint} (hpq : p ≠ q) :
    Function.Injective (pointAt p (q - p)) := by
  intro t u htu
  by_contra h
  apply hpq
  funext i
  have hi := congrFun htu i
  change p i + (q i - p i) * t = p i + (q i - p i) * u at hi
  have hz : (q i - p i) * (t - u) = 0 := by linear_combination hi
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h))).symm
theorem p734 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3) (p : CPoint) :
    polar g p ≠ 0 := by
  intro hp
  obtain ⟨q, hpq, hq⟩ := p610 hg.ne_zero hd p
  let f := p1 g p (q - p)
  have heuler : Polynomial.C 3 * f - Polynomial.X * f.derivative = 0 := by
    apply Polynomial.funext
    intro t
    have he := eval_polar g p (pointAt p (q - p) t)
    rw [hp, map_zero, ← p51] at he
    have hprod (i : Fin 2) : pointAt p (q - p) t i - p i = t * (q - p) i := by
      unfold pointAt
      ring
    simp only [hprod, mul_assoc, ← Finset.mul_sum, ← p110] at he
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      f, Polynomial.eval_zero] using he.symm
  have hc (j : ℕ) : (3 - (j : ℂ)) * f.coeff j = 0 := by
    have he := congrArg (fun p : ℂ[X] => p.coeff j) heuler
    cases j with
    | zero => simpa only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_zero, sub_zero, Nat.cast_zero] using he
    | succ j =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_derivative, Polynomial.coeff_zero] at he
      rw [Nat.cast_succ, sub_mul]
      linear_combination he
  have hf : f = Polynomial.monomial 3 (f.coeff 3) := by
    apply Polynomial.ext
    intro j
    by_cases h : j = 3
    · subst j
      simp
    · have hrev : 3 ≠ j := Ne.symm h
      have hz : (3 : ℂ) - (j : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hrev)
      simp [Polynomial.coeff_monomial, hrev, (mul_eq_zero.mp (hc j)).resolve_left hz]
  have hf1 : f.eval 1 = 0 := by
    change (p1 g p (q - p)).eval 1 = 0
    rw [p51, p63]
    simpa using hq
  have hf0 : f = 0 := by
    have he : f.coeff 3 = 0 := by
      have hval := congrArg (Polynomial.eval 1) hf
      simpa only [hf1, Polynomial.eval_monomial, one_pow, mul_one] using hval.symm
    rw [hf, he, Polynomial.monomial_zero_right]
  let a (i : ℕ) := pointAt p (q - p) (i : ℂ)
  have hai : Function.Injective a := fun i j h => by
    have hn := p730 hpq h
    exact_mod_cast hn
  let S := (Finset.range 4).image a
  have hs := H3LineSection.prove_H2 g p q S hg (by omega) hpq (by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(i : ℂ), (p63 _ _ _).symm⟩, ?_⟩
    rw [show a i = pointAt p (q - p) (i : ℂ) from rfl, ← p51]
    change f.eval (i : ℂ) = 0
    simp [hf0])
  rw [show S = (Finset.range 4).image a from rfl, Finset.card_image_of_injective _ hai, Finset.card_range, hd] at hs
  omega
private theorem p216 {W : Finset ℝ²}
    (hW : NoFive W) (p q : CPoint) :
    (W.filter (fun x => lift x ∈ line[ℂ, p, q])).card ≤ 4 := by
  let R := W.filter (fun x => lift x ∈ line[ℂ, p, q])
  by_cases hR : R.card ≤ 1
  · exact hR.trans (by decide)
  · obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (lt_of_not_ge hR)
    have he := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2 (p39.ne hab)
    refine (Finset.card_le_card (t := W.filter (fun x => x ∈ line[ℝ, a, b])) ?_).trans (p162 hW a b)
    intro x hx
    obtain ⟨hxW, hxL⟩ := Finset.mem_filter.mp hx
    have hm := p444 (he ▸ hxL)
    exact Finset.mem_filter.mpr ⟨hxW, by simpa only [p203] using hm⟩
def p205 (g : CPoly) (marker : CPoint) (center : ℝ²) : Prop :=
  ∃ r : CPoint, r ≠ marker ∧ eval r g = 0 ∧ eval r (polar g marker) = 0 ∧
    lift center ∈ line[ℂ, marker, r]
theorem p473 {W E : Finset ℝ²} (hW : NoFive W)
    (hE : E ⊆ W) {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3) (marker : CPoint) :
    (E.filter (p205 g marker)).card ≤ 48 := by
  obtain ⟨S, hs, hmem⟩ := p362 hg hd (p734 hg hd marker)
  let onLine (r : CPoint) := W.filter (fun x => lift x ∈ line[ℂ, marker, r])
  have hincl : E.filter (p205 g marker) ⊆ S.biUnion onLine := by
    intro e he
    obtain ⟨heE, r, _, hr, hrp, heL⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr ⟨r, (hmem r).mpr ⟨hr, hrp⟩, Finset.mem_filter.mpr ⟨hE heE, heL⟩⟩
  calc
    _ ≤ (S.biUnion onLine).card := Finset.card_le_card hincl
    _ ≤ ∑ x ∈ S, (onLine x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, 4 := Finset.sum_le_sum fun x _ => p216 hW marker x
    _ = 4 * S.card := by simp [Nat.mul_comm]
    _ ≤ 48 := by omega
end A5Round2
end
section
namespace A5Round3
open A5Round2 H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial Polynomial.Bivariate
theorem p646 {g p : CPoly}
    (hg : Irreducible g) (hp : p ≠ 0) (hnd : ¬ g ∣ p) :
    {x : CPoint | eval x g = 0 ∧ eval x p = 0}.Finite := by
  let S : Set CPoint := {x | eval x g = 0 ∧ eval x p = 0}
  change S.Finite
  by_cases hd : 0 < p.totalDegree
  · by_contra hn
    have : Infinite S := Set.infinite_coe_iff.mpr hn
    obtain ⟨T, hT⟩ := Finset.exists_card_eq (α := S) (2 * g.totalDegree * p.totalDegree + 1)
    have h := Erdos101Incidence.p163 hg hnd hd (T.image Subtype.val) (by
      intro x hx
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
      exact q.property)
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hT] at h
    omega
  · have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hd)
    have he : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := hx.2
      rw [hc, eval_C] at h
      exact hp (hc.trans (h ▸ map_zero _))
    simp [he]
theorem p594 {g : CPoly} (hg : g ≠ 0) (hd : 0 < g.totalDegree)
    (S : Set CPoint) (hS : S.Finite) : ∃ x : CPoint, eval x g = 0 ∧ x ∉ S := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, (p5 g).eval s ≠ 0 := by
    by_contra! h
    exact p104 hg (Polynomial.funext fun s => by simp [h s])
  obtain ⟨u, hu⟩ := (hS.image (projectX s)).exists_notMem
  let F := H3ElekesSzabo.p12 g s
  obtain ⟨hm, hFd, _⟩ := H3ElekesSzabo.p122 g s hs
  have hp : (F.map (Polynomial.evalRingHom u)).degree ≠ 0 := by
    have h := (hm.natDegree_map (Polynomial.evalRingHom u)).trans hFd
    intro he
    have hzero : (F.map (Polynomial.evalRingHom u)).natDegree = 0 :=
      Polynomial.natDegree_eq_of_degree_eq_some he
    exact (Nat.ne_of_lt hd) (hzero.symm.trans h)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hp
  have ha' : F.evalEval u a = 0 := by
    change (F.map (Polynomial.evalRingHom u)).eval a = 0 at ha
    rwa [Polynomial.map_evalRingHom_eval] at ha
  refine ⟨fromChart s u a, (H3ElekesSzabo.p137 g s hs u a).mp ha', ?_⟩
  intro hp
  exact hu ⟨_, hp, p269 ..⟩
private noncomputable def p118 (g : CPoly) (e : CPoint) : CPoly :=
  (pencil (MvPolynomial.map C g) (C ∘ e) X).coeff 3
private theorem p237 (g : CPoly) (e y : CPoint) :
    eval y (p118 g e) = (pencil g e y).coeff 3 := by
  have hC : (eval y).comp C = RingHom.id ℂ := by ext r; simp
  have h := map_pencil (eval y) (MvPolynomial.map C g) (C ∘ e) X
  rw [MvPolynomial.map_map, hC, MvPolynomial.map_id] at h
  have he : (eval y) ∘ C ∘ e = e := by funext i; simp
  have hy : (eval y) ∘ X = y := by funext i; simp
  rw [he, hy] at h
  rw [p118, ← Polynomial.coeff_map, h]
private theorem p649 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    {e : CPoint} (he : eval e g ≠ 0) :
    {y : CPoint | eval y g = 0 ∧ (pencil g e y).coeff 3 = 0}.Finite := by
  let P := p118 g e
  have hdeg : P.totalDegree ≤ 3 := (p304 g e X (by intro i; simp) 3).trans hd.le
  have hPe : eval e P = 0 := by
    rw [show P = p118 g e from rfl, p237]
    unfold pencil
    have h := p115 (RingHom.id ℂ) g e (e - e)
    have heq : p1 g e (e - e) = Polynomial.C (eval e g) := by
      apply Polynomial.funext
      intro t
      rw [p51, Polynomial.eval_C]
      have hp : pointAt e (e - e) t = e := by funext i; simp [pointAt]
      rw [hp]
    rw [heq]
    simp
  have hn : P ≠ 0 := by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, (p5 g).eval s ≠ 0 := by
      by_contra! h
      exact p104 hg.ne_zero (Polynomial.funext fun s => by simp [h s])
    let y : CPoint := e - ![-s, 1]
    have hy : e - y = ![-s, 1] := by dsimp [y]; abel
    have hP : eval y P ≠ 0 := by
      rw [show P = p118 g e from rfl, p237, pencil, hy, ← hd,
        ← p239]
      exact hs
    exact fun hz => hP (by simp [hz])
  have hnd : ¬ g ∣ P := by
    rintro ⟨q, hq⟩
    have hqn : q ≠ 0 := fun h => hn (by simp [hq, h])
    have hqdeg := totalDegree_mul_of_isDomain hg.ne_zero hqn
    rw [← hq, hd] at hqdeg
    have hqdeg' : q.totalDegree = 0 := by omega
    have hc := totalDegree_eq_zero_iff_eq_C.mp hqdeg'
    have hc' : q.coeff 0 ≠ 0 := fun hz => hqn (hc.trans (hz ▸ map_zero _))
    have hqu : IsUnit q := isUnit_iff_totalDegree_of_isReduced.mpr ⟨isUnit_iff_ne_zero.mpr hc', hqdeg'⟩
    exact ((hqu.map (eval e)).ne_zero) ((mul_eq_zero.mp (by simpa [hq] using hPe)).resolve_left he)
  simpa only [show P = p118 g e from rfl, p237] using p646 hg hn hnd
theorem p373 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    {e : CPoint} (he : eval e g ≠ 0) : (p9 g e).a ≠ 0 := by
  obtain ⟨y, hy, hclear⟩ := p594 hg.ne_zero (by omega) _
    (p649 hg hd he)
  intro h
  have ha := congrArg (fun q : p14 ℂ => q.a) (p200 g e y hy)
  apply hclear
  refine ⟨hy, ?_⟩
  change p34 g y hy (p9 g e).a = (pencil g e y).coeff 3 at ha
  rw [h, map_zero] at ha
  exact ha.symm
end A5Round3
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
abbrev turnZero (p : ℝ²) (g : CPoly) : Prop := eval (lift p) g = 0
theorem p745 {g h : CPoly}
    (hg : Irreducible g)
    (hh : Irreducible h)
    (hne : ¬ Associated g h) :
    let S : Set ℝ² := {p | turnZero p g ∧ turnZero p h}
    S.Finite ∧ S.ncard ≤ g.totalDegree * h.totalDegree := by
  let S : Set ℝ² := {p | turnZero p g ∧ turnZero p h}
  have hb (T : Finset ℝ²) (hT : (T : Set ℝ²) ⊆ S) : T.card ≤ g.totalDegree * h.totalDegree := by
    rw [← Finset.card_image_of_injective T p39]
    apply Erdos101.Hypergraph.p213 hg hh hne
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hT (show q ∈ (T : Set ℝ²) from hq)
  have hS : S.Finite := by
    by_contra hn
    let inst : Infinite S := Set.infinite_coe_iff.mpr hn
    obtain ⟨T, hT⟩ := Finset.exists_card_eq (α := S) (g.totalDegree * h.totalDegree + 1)
    have hd := hb (T.image Subtype.val) (by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact q.property)
    rw [Finset.card_image_of_injective _ Subtype.val_injective, hT] at hd
    omega
  refine ⟨hS, ?_⟩
  change S.ncard ≤ g.totalDegree * h.totalDegree
  rw [← hS.coe_toFinset, Set.ncard_coe_finset]
  exact hb _ (by rw [hS.coe_toFinset])
theorem p613 {α : Type*} (V : Finset α) (H : V → CPoly) (D : ℕ)
    (hH : ∀ v, Irreducible (H v) ∧ (H v).totalDegree ≤ D) :
    ∃ (Γ : Finset CPoly) (curve : V → CPoly), Γ.card ≤ V.card ∧
      (∀ v, curve v ∈ Γ ∧ Associated (H v)
        (curve v)) ∧
      (∀ g ∈ Γ, g ≠ 0 ∧ g.totalDegree ≤ D) ∧
      ∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ h →
        let S : Set ℝ² := {p | turnZero p g ∧ turnZero p h}
        S.Finite ∧ S.ncard ≤ D ^ 2 := by
  let cls (v : V) := Associates.mk (H v)
  let C := V.attach.image cls
  have hrep : ∀ c : C, ∃ v : V, cls v = c.val := by
    intro c
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (show c.val ∈ C from c.property)
    exact ⟨v, hv⟩
  let rep (c : C) := (hrep c).choose
  have hrep_spec (c : C) : cls (rep c) = c.val := (hrep c).choose_spec
  let Γ := C.attach.image (fun c => H (rep c))
  let cl (v : V) : C := ⟨cls v, Finset.mem_image_of_mem _ (Finset.mem_attach _ v)⟩
  let curve (v : V) := H (rep (cl v))
  have hΓ (g : CPoly) (hg : g ∈ Γ) : ∃ c : C, g = H (rep c) := by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hg
    exact ⟨c, hc.symm⟩
  refine ⟨Γ, curve, ?_, ?_, ?_, ?_⟩
  · calc
      Γ.card ≤ C.attach.card := Finset.card_image_le
      _ = C.card := Finset.card_attach
      _ ≤ V.attach.card := Finset.card_image_le
      _ = V.card := Finset.card_attach
  · intro v
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ (cl v)), ?_⟩
    exact Associates.mk_eq_mk_iff_associated.mp (hrep_spec (cl v)).symm
  · intro g hg
    obtain ⟨c, rfl⟩ := hΓ g hg
    exact ⟨(hH (rep c)).1.ne_zero, (hH (rep c)).2⟩
  · intro g hg h hh hne
    obtain ⟨c, rfl⟩ := hΓ g hg
    obtain ⟨e, rfl⟩ := hΓ h hh
    have hn : ¬ Associated (H (rep c))
        (H (rep e)) := by
      intro he
      have heq : cls (rep c) = cls (rep e) := Associates.mk_eq_mk_iff_associated.mpr he
      rw [hrep_spec, hrep_spec] at heq
      exact hne (congrArg (fun f : C => H (rep f)) (Subtype.ext heq))
    obtain ⟨hf, hb⟩ := p745 (hH (rep c)).1 (hH (rep e)).1 hn
    exact ⟨hf, hb.trans (by rw [pow_two]; exact Nat.mul_le_mul (hH (rep c)).2 (hH (rep e)).2)⟩
end A5Round2
end
section
namespace A5Round3
open A5Round2 MvPolynomial
open scoped Affine Classical Polynomial
theorem p372 {g : CPoly} (hd : g.totalDegree ≤ 3)
    {e f x y z : CPoint}
    (he : eval e g ≠ 0) (hf : eval f g ≠ 0)
    (hx : eval x g = 0) (hy : eval y g = 0) (hz : eval z g = 0)
    (hxy : x ≠ y) (hzy : z ≠ y)
    (hxe : x ∈ line[ℂ, y, e]) (hzf : z ∈ line[ℂ, y, f])
    (S T : Finset CPoint) (hS : 3 ≤ S.card) (hT : 3 ≤ T.card)
    (hSe : ∀ r ∈ S, r ∈ line[ℂ, y, e] ∧ eval r g = 0)
    (hTf : ∀ r ∈ T, r ∈ line[ℂ, y, f] ∧ eval r g = 0) :
    FullTurn g e f x z := by
  have hyne : y ≠ e := fun h => he (h ▸ hy)
  have hynf : y ≠ f := fun h => hf (h ▸ hy)
  obtain ⟨a, ha, ha0⟩ := (p417 hyne hy).mp ⟨hxe, hy, hx, Or.inl hxy.symm⟩
  obtain ⟨b, hb, hb0⟩ := (p417 hynf hy).mp ⟨hzf, hy, hz, Or.inl hzy.symm⟩
  refine ⟨y, a, b, hy, p314 hd e y he S hS hSe,
    p314 hd f y hf T hT hTf, ?_, ?_, ha.symm, hb.symm⟩
  · rwa [p196 hd e y hy]
  · rwa [p196 hd f y hy]
end A5Round3
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial H3ElekesSzabo
open scoped Classical Polynomial Polynomial.Bivariate
def abscissa (s : ℝ) (p : ℝ²) : ℝ := p 0 + s * p 1
end A5Round2
end
section
namespace A5Round3
open A5Round2 EuclideanGeometry Finset H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial
noncomputable abbrev p103 (g : CPoly) (e : CPoint) : FractionRing (curveRing g) :=
  algebraMap (curveRing g) (FractionRing (curveRing g)) (p9 g e).discr
def p284 (g : CPoly) (e f : CPoint) : Prop :=
  ¬ IsSquare (p103 g e) ∧ ¬ IsSquare (p103 g f) ∧
    ¬ IsSquare (p103 g e * p103 g f)
def p192 (s t : ℝ) (p : ℝ² × ℝ²) : ℝ² :=
  WithLp.toLp 2 ![abscissa s p.1, abscissa t p.2]
private theorem p254 (s t : ℝ) (p : ℝ² × ℝ²) :
    lift (p192 s t p) = ![projectX s (lift p.1), projectX t (lift p.2)] := by
  funext i
  fin_cases i
  · change ((p.1 0 + s * p.1 1 : ℝ) : ℂ) = _
    push_cast
    rfl
  · change ((p.2 0 + t * p.2 1 : ℝ) : ℂ) = _
    push_cast
    rfl
open scoped Polynomial.Bivariate
private noncomputable def p134 (H : CPoly) : ℂ[X] :=
  p1 H 0 ![1, 1]
private theorem p327 (H : CPoly) (u : ℂ) :
    (p134 H).eval u = eval ![u, u] H := by
  have he : pointAt (0 : CPoint) ![1, 1] u = ![u, u] := by
    funext i
    fin_cases i <;> simp [pointAt]
  rw [p134, p51, he]
private theorem p535 {H : CPoly} (hH : Irreducible H)
    {u v : ℂ} (huv : u ≠ v) (hz : eval ![u, v] H = 0) : p134 H ≠ 0 := by
  intro hdiag
  let P := Erdos101Incidence.bivariate H
  have hPi : Irreducible P := hH.map Erdos101Incidence.p30.toMulEquiv
  have hP : P.eval Polynomial.X = 0 := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_zero]
    calc
      (P.eval Polynomial.X).eval x = P.evalEval x x := by
        change Polynomial.evalRingHom x (P.eval Polynomial.X) = _
        rw [← Polynomial.eval₂_id (p := P), Polynomial.hom_eval₂]
        simp [Polynomial.eval₂_eq_eval_map, Polynomial.map_evalRingHom_eval]
      _ = eval ![x, x] H := Erdos101Incidence.eval_bivariate H x x
      _ = 0 := by simp only [← p327, hdiag, Polynomial.eval_zero]
  obtain ⟨Q, hQ⟩ := (Polynomial.dvd_iff_isRoot).mpr hP
  obtain hunit | hunit := hPi.isUnit_or_isUnit hQ
  · exact Polynomial.not_isUnit_X_sub_C _ hunit
  have hPQ : P.evalEval u v = 0 := (Erdos101Incidence.eval_bivariate H u v).trans hz
  rw [hQ, Polynomial.evalEval_mul] at hPQ
  have hn : Q.evalEval u v ≠ 0 := (hunit.map (Polynomial.evalEvalRingHom u v)).ne_zero
  have hl := (mul_eq_zero.mp hPQ).resolve_right hn
  rw [Polynomial.evalEval_sub, Polynomial.evalEval_X, Polynomial.evalEval_C, Polynomial.eval_X] at hl
  exact huv (sub_eq_zero.mp hl).symm
private theorem p536 {g H : CPoly} (hd : g.totalDegree = 3)
    (hH : H.totalDegree ≤ 63) (hne : p134 H ≠ 0)
    (s : ℂ) (hs : (p5 g).eval s ≠ 0) :
    ∃ P : Finset CPoint, P.card ≤ 189 ∧
      ∀ x, eval x g = 0 → eval ![projectX s x, projectX s x] H = 0 → x ∈ P := by
  let R := (p134 H).roots.toFinset
  let F := H3ElekesSzabo.p12 g s
  let fibre (u : ℂ) := ((F.map (Polynomial.evalRingHom u)).roots.toFinset).image (fromChart s u)
  obtain ⟨hm, hF, _⟩ := H3ElekesSzabo.p122 g s hs
  have hfib (u : ℂ) : (fibre u).card ≤ 3 :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans_eq (hF.trans hd))))
  have hR : R.card ≤ 63 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((p121 H _ _).trans hH))
  refine ⟨R.biUnion fibre, ?_, ?_⟩
  · apply Finset.card_biUnion_le.trans
    have hsum := Finset.sum_le_sum (s := R) (fun u _ => hfib u)
    exact hsum.trans (by simpa [Finset.sum_const, smul_eq_mul] using Nat.mul_le_mul_right 3 hR)
  intro x hx hz
  let u := projectX s x
  refine Finset.mem_biUnion.mpr ⟨u, ?_, Finset.mem_image.mpr ⟨x 1, ?_, p246 s x⟩⟩
  · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ((p327 H u).trans hz))
  · apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots ((hm.map (Polynomial.evalRingHom u)).ne_zero)).mpr
    rw [Polynomial.IsRoot, Polynomial.map_evalRingHom_eval]
    exact (H3ElekesSzabo.p137 g s hs u (x 1)).mpr (by
      change eval (fromChart s u (x 1)) g = 0
      rwa [p246])
private theorem p791 {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    {e f : CPoint} (hef : e ≠ f) (he : eval e g ≠ 0) (hf : eval f g ≠ 0)
    (s : ℂ) (hs : (p5 g).eval s ≠ 0) :
    mixedNorm (H3ElekesSzabo.p12 g s) (H3ElekesSzabo.p12 g s) (p67 g e f s) ≠ 0 := by
  let T := ⋃ x ∈ curveFiber g s 0, {z : CPoint | eval z g = 0 ∧ p22 g e f x z = 0}
  have ht : T.Finite := (p648 hs 0).biUnion fun x hx =>
    p650 hg hd hef he hf hx.1
  obtain ⟨u, hu⟩ := (ht.image (projectX s)).exists_notMem
  intro hn
  obtain ⟨hm, hdeg, _⟩ := H3ElekesSzabo.p122 g s hs
  have hdeg' : (H3ElekesSzabo.p12 g s).natDegree ≠ 0 := by simp [hdeg, hd]
  obtain ⟨a, b, ha, hb, hz⟩ :=
    (p566 hm hm hdeg' hdeg' _ 0 u).mp (by rw [hn, map_zero])
  rw [p573] at hz
  apply hu
  let x := fromChart s 0 a
  let z := fromChart s u b
  have hx : x ∈ curveFiber g s 0 :=
    ⟨(H3ElekesSzabo.p137 g s hs _ _).mp ha, p269 ..⟩
  have hzc : eval z g = 0 := (H3ElekesSzabo.p137 g s hs _ _).mp hb
  refine ⟨z, ?_, p269 ..⟩
  simp only [T, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨x, hx, hzc, hz⟩
private theorem p656 {g : CPoly} (hd : g.totalDegree ≤ 3) {e f x z : CPoint}
    (he : eval e g ≠ 0) (hf : eval f g ≠ 0) (S : Finset CPoint) (hS : 3 ≤ S.card)
    (hgeo : ∀ r ∈ S, r ∈ line[ℂ, e, f] ∧ eval r g = 0)
    (hx : x ∈ S) (hz : z ∈ S) : FullTurn g e f x z := by
  have hxcard : 2 ≤ (S.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  have hcard : 0 < ((S.erase x).erase z).card := by
    by_cases h : z ∈ S.erase x
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
  obtain ⟨hynz, hyx⟩ := Finset.mem_erase.mp hy
  obtain ⟨hynx, hyS⟩ := Finset.mem_erase.mp hyx
  obtain ⟨hyL, hyC⟩ := hgeo y hyS
  have hje : line[ℂ, y, e] = line[ℂ, e, f] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hyL (left_mem_affineSpan_pair ..) (fun h => he (h ▸ hyC))
  have hjf : line[ℂ, y, f] = line[ℂ, e, f] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hyL (right_mem_affineSpan_pair ..) (fun h => hf (h ▸ hyC))
  exact p372 hd he hf (hgeo x hx).2 hyC (hgeo z hz).2
    hynx.symm hynz.symm (hje ▸ (hgeo x hx).1) (hjf ▸ (hgeo z hz).1) S S hS hS
    (fun r hr => ⟨hje ▸ (hgeo r hr).1, (hgeo r hr).2⟩)
    (fun r hr => ⟨hjf ▸ (hgeo r hr).1, (hgeo r hr).2⟩)
private theorem p484 {V : Finset (ℝ² × ℝ²)} {W : Finset ℝ²}
    (hW : NoFive W) (hV : V ⊆ W ×ˢ W)
    (hVne : ∀ v ∈ V, v.1 ≠ v.2) (P : Finset CPoint)
    (hjoin : ∀ v ∈ V, ∃ x ∈ P, ∃ z ∈ P,
      line[ℂ, lift v.1, lift v.2] = line[ℂ, x, z]) :
    V.card ≤ 12 * P.card ^ 2 := by
  let join (v : ℝ² × ℝ²) := line[ℂ, lift v.1, lift v.2]
  let R := (P ×ˢ P).image (fun x => line[ℂ, x.1, x.2])
  have hmap (v : ℝ² × ℝ²) (hv : v ∈ V) : join v ∈ R := by
    obtain ⟨x, hx, z, hz, he⟩ := hjoin v hv
    exact Finset.mem_image.mpr ⟨(x,z), Finset.mem_product.mpr ⟨hx,hz⟩, he.symm⟩
  have hcap (L : AffineSubspace ℂ CPoint) (hL : L ∈ R) : (V.filter (fun v => join v = L)).card ≤ 12 := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hL
    let S := W.filter (fun p => lift p ∈ line[ℂ, q.1, q.2])
    have hS : S.card ≤ 4 := p216 hW q.1 q.2
    refine (Finset.card_le_card (t := S.offDiag) ?_).trans ?_
    · intro v hv
      obtain ⟨hvv, hj⟩ := Finset.mem_filter.mp hv
      obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp (hV hvv)
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨h₁, hj ▸ left_mem_affineSpan_pair ..⟩,
        Finset.mem_filter.mpr ⟨h₂, hj ▸ right_mem_affineSpan_pair ..⟩, hVne v hvv⟩
    · rw [Finset.offDiag_card]
      generalize S.card = k at hS ⊢
      interval_cases k <;> decide
  have hR : R.card ≤ P.card ^ 2 := Finset.card_image_le.trans_eq (by rw [Finset.card_product, pow_two])
  exact (Finset.card_le_mul_card_image_of_maps_to hmap 12 hcap).trans (Nat.mul_le_mul_left _ hR)
set_option maxHeartbeats 1400000 in
theorem p614 (G : RPoly) (hd : G.totalDegree = 3)
    (hg : Irreducible (MvPolynomial.map Complex.ofRealHom G))
    (A : Finset ℝ²)
    (V : Finset (ℝ² × ℝ²)) {W : Finset ℝ²} (hW : NoFive W)
    (hVW : V ⊆ W ×ˢ W)
    (hV : ∀ v ∈ V, v.1 ≠ v.2 ∧ eval v.1 G ≠ 0 ∧ eval v.2 G ≠ 0 ∧
      p284 (MvPolynomial.map Complex.ofRealHom G) (lift v.1) (lift v.2))
    (hdiag : ∀ v ∈ V, ∃ T : Finset CPoint, T.card = 3 ∧ ∀ x ∈ T,
      x ∈ line[ℂ, lift v.1, lift v.2] ∧ eval x (MvPolynomial.map Complex.ofRealHom G) = 0 ∧
      p89 (MvPolynomial.map Complex.ofRealHom G) x) :
    ∃ (s : ℝ) (Γ : Finset CPoly) (curve : ℝ² × ℝ² → CPoly),
      (((A ×ˢ A : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²))).InjOn (p192 s s) ∧
      Γ.card ≤ V.card ∧
      (∀ v ∈ V, curve v ∈ Γ) ∧
      (∀ F, (V.filter (fun v => curve v = F)).card ≤ A5Split.turnCap) ∧
      (∀ F ∈ Γ, F ≠ 0 ∧ F.totalDegree ≤ 63) ∧
      (∀ F ∈ Γ, ∀ P ∈ Γ, F ≠ P →
        let U : Set ℝ² := {p | turnZero p F ∧ turnZero p P}
        U.Finite ∧ U.ncard ≤ 63 ^ 2) ∧
      ∀ v ∈ V, ∀ p : ℝ² × ℝ²,
        FullTurn (MvPolynomial.map Complex.ofRealHom G) (lift v.1) (lift v.2) (lift p.1) (lift p.2) →
        turnZero (p192 s s p) (curve v) := by
  classical
  let g := MvPolynomial.map Complex.ofRealHom G
  have hgd : g.totalDegree = 3 := (p66 G).trans hd
  have hext (v : V) : lift v.val.1 ≠ lift v.val.2 ∧
      eval (lift v.val.1) g ≠ 0 ∧ eval (lift v.val.2) g ≠ 0 := by
    obtain ⟨hn, he, hf, _⟩ := hV v v.property
    simp only [g, p101, ne_eq, Complex.ofReal_eq_zero]
    exact ⟨p39.ne hn, he, hf⟩
  let D (v : V) := (hdiag v v.property).choose
  have hD (v : V) := (hdiag v v.property).choose_spec
  let S := A.image lift ∪ V.attach.biUnion D
  have hDsub (v : V) : D v ⊆ S := fun x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_attach _ _, hx⟩)
  have hAsub {x : ℝ²} (hx : x ∈ A) : lift x ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨s, hs, hinj⟩ := p619 hg.ne_zero S (fun _ => (S : Set CPoint))
    (fun _ _ => S.finite_toSet)
  have hsep : Set.InjOn (projectX (s : ℂ)) S := fun x hx z hz h =>
    (hinj x hx z hz h.symm).symm
  have hturn (v : V) {x z : CPoint} (hx : x ∈ D v) (hz : z ∈ D v) :
      FullTurn g (lift v.val.1) (lift v.val.2) x z :=
    p656 hgd.le (hext v).2.1 (hext v).2.2 (D v) (hD v).1.ge
      (fun r hr => ⟨((hD v).2 r hr).1, ((hD v).2 r hr).2.1⟩) hx hz
  have exists_support (v : V) : ∃ F : CPoly, Irreducible F ∧ F.totalDegree ≤ 63 ∧
      ∀ x z, FullTurn g (lift v.val.1) (lift v.val.2) x z →
        eval ![projectX s x, projectX s z] F = 0 := by
    let e := lift v.val.1
    let f := lift v.val.2
    let N := mixedNorm (H3ElekesSzabo.p12 g s) (H3ElekesSzabo.p12 g s) (p67 g e f s)
    have hn : N ≠ 0 := p791 hg hgd (hext v).1 (hext v).2.1 (hext v).2.2 s hs
    obtain ⟨h₀, h₁, h₂⟩ := (hV v v.property).2.2.2
    obtain ⟨H, hH, hdiv, hspec⟩ := p597 hg hgd e f
      (hext v).2.1 (hext v).2.2 (p373 hg hgd (hext v).2.1)
      (p373 hg hgd (hext v).2.2) h₀ h₁ h₂ s hs N rfl hn
    obtain ⟨_, hFd, hw⟩ := H3ElekesSzabo.p122 g s hs
    have hm := p529 (fun j hj => (hw j hj).trans_eq hFd.symm)
      (fun j hj => (hw j hj).trans_eq hFd.symm) (p67 g e f s)
    rw [hFd, hgd] at hm
    exact ⟨H, hH, (totalDegree_le_of_dvd_of_isDomain hdiv hn).trans
      (hm.trans (Nat.mul_le_mul_left 9 (p532 hgd.le ..))), hspec⟩
  choose F hF hdeg hzero using exists_support
  obtain ⟨Γ, rep, hΓ, hrep, hpol, hpairs⟩ := p613 V F 63 (fun v => ⟨hF v, hdeg v⟩)
  let curve (v : ℝ² × ℝ²) := if hv : v ∈ V then rep ⟨v, hv⟩ else 0
  have hcurve (v : V) : curve v.val = rep v := dif_pos v.property
  refine ⟨s, Γ, curve, ?_, hΓ, ?_, ?_, hpol, hpairs, ?_⟩
  · intro p hp q hq he
    obtain ⟨hp₀, hp₁⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₀, hq₁⟩ := Finset.mem_product.mp hq
    have h := congrArg lift he
    rw [p254, p254] at h
    exact Prod.ext
      (p39 (hsep (hAsub hp₀) (hAsub hq₀) (congrFun h 0)))
      (p39 (hsep (hAsub hp₁) (hAsub hq₁) (congrFun h 1)))
  · intro v hv
    let p : V := ⟨v, hv⟩
    rw [show curve v = rep p from hcurve p]
    exact (hrep p).1
  · intro H
    let U := V.filter (fun v => curve v = H)
    by_cases hu : U.Nonempty
    · obtain ⟨u, hu⟩ := hu
      obtain ⟨huV, huH⟩ := Finset.mem_filter.mp hu
      let p : V := ⟨u, huV⟩
      have htwo (v : V) : 1 < (D v).card := by rw [(hD v).1]; decide
      obtain ⟨x, z, hx, hz, hne⟩ := Finset.one_lt_card_iff.mp (htwo p)
      have hdiagNe := p535 (hF p)
        (fun h => hne (hsep (hDsub p hx) (hDsub p hz) h)) (hzero p x z (hturn p hx hz))
      obtain ⟨P, hP, htest⟩ := p536 hgd (hdeg p) hdiagNe s hs
      have hcount := p484 hW
        ((Finset.filter_subset .. : U ⊆ V).trans hVW)
        (fun v hv => (hV v (Finset.mem_filter.mp hv).1).1) P (by
          intro v hv
          obtain ⟨hvV, hvH⟩ := Finset.mem_filter.mp hv
          let q : V := ⟨v, hvV⟩
          have hre : rep q = rep p := (hcurve q).symm.trans (hvH.trans (huH.symm.trans (hcurve p)))
          have hassoc := (hrep q).2.trans (hre ▸ (hrep p).2.symm)
          have htest' (a : CPoint) (ha : a ∈ D q) : a ∈ P :=
            htest a ((hD q).2 a ha).2.1
              ((p129 hassoc _).mp (hzero q a a (hturn q ha ha)))
          obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (htwo q)
          exact ⟨a, htest' a ha, b, htest' b hb,
            (affineSpan_pair_eq_of_mem_of_mem_of_ne ((hD q).2 a ha).1 ((hD q).2 b hb).1 hab).symm⟩)
      exact hcount.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _))
    · simp [U, Finset.not_nonempty_iff_eq_empty.mp hu]
  · intro v hv p hturn'
    let q : V := ⟨v, hv⟩
    have hz := (p129 (hrep q).2 _).mp (hzero q _ _ hturn')
    rw [← p254] at hz
    rw [show curve v = rep q from hcurve q]
    exact hz
end A5Round3
end
section
namespace A5Round3
open A5Round2 EuclideanGeometry Finset MvPolynomial
open scoped Affine Classical
private theorem p715 {W : Finset ℝ²} {L : RLine} {G : RPoly} :
    (onCurve W G).filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L ∧ eval p G = 0) := by
  ext p
  simp only [onCurve, mem_filter]
  tauto
theorem p626 (W : Finset ℝ²) (G : RPoly) (B : Finset RLine) (E : Finset ℝ²)
    (hE : E ⊆ offCurve W G)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3 ∧
      ∃ e ∈ E, e ∈ L) :
    ∃ (adj : ℝ² → Finset ℝ²) (tag : ℝ² → ℝ² → ℝ²),
      let A := onCurve W G
      A ⊆ W ∧ E ⊆ W ∧ Disjoint A E ∧ B.card ≤ ∑ y ∈ A, (adj y).card ∧
      (∀ y ∈ A, adj y ⊆ A) ∧
      ∀ y ∈ A, ∀ x ∈ adj y, tag y x ∈ E ∧ x ≠ y ∧ y ∈ line[ℝ, x, tag y x] ∧
        (∀ f ∈ E, f ∈ line[ℝ, x, tag y x] → f = tag y x) ∧ line[ℝ, x, tag y x] ∈ B := by
  classical
  let A := onCurve W G
  let adj (y : ℝ²) := A.filter (fun x => x ≠ y ∧ ∃ L ∈ B, x ∈ L ∧ y ∈ L)
  let tag (y x : ℝ²) := if h : ∃ e ∈ E, e ∈ line[ℝ, x, y] then h.choose else 0
  have hA : A ⊆ W := filter_subset ..
  have hEW : E ⊆ W := hE.trans (sdiff_subset ..)
  have hdisj : Disjoint A E := Finset.disjoint_left.mpr (fun _ hp hq => (mem_sdiff.mp (hE hq)).2 hp)
  refine ⟨adj, tag, hA, hEW, hdisj, ?_, fun _ _ => filter_subset .., ?_⟩
  · let edgeJoin (w : Σ _ : ℝ², ℝ²) := line[ℝ, w.2, w.1]
    have hsub : B ⊆ (A.sigma adj).image edgeJoin := by
      intro L hLB
      obtain ⟨hL, h3, _⟩ := hB L hLB
      rw [← p715] at h3
      obtain ⟨x, y, _, hxy, _, _, hxyz⟩ := Finset.card_eq_three.mp h3
      have hx : x ∈ A.filter (fun p => p ∈ L) := by rw [hxyz]; simp
      have hy : y ∈ A.filter (fun p => p ∈ L) := by rw [hxyz]; simp
      obtain ⟨hxA, hxL⟩ := mem_filter.mp hx
      obtain ⟨hyA, hyL⟩ := mem_filter.mp hy
      refine mem_image.mpr ⟨⟨y, x⟩, mem_sigma.mpr ⟨hyA, mem_filter.mpr ⟨hxA, ?_⟩⟩, ?_⟩
      · exact ⟨hxy, L, hLB, hxL, hyL⟩
      · exact p79 hL hxL hyL hxy
    calc
      _ ≤ ((A.sigma adj).image edgeJoin).card := card_le_card hsub
      _ ≤ (A.sigma adj).card := card_image_le
      _ = _ := card_sigma _ _
  · intro y _ x hxy
    obtain ⟨hxA, hne, L, hLB, hxL, hyL⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hL, h3, e, he, heL⟩ := hB L hLB
    have hjoin := p79 hL hxL hyL hne
    have ht : ∃ e ∈ E, e ∈ line[ℝ, x, y] := ⟨e, he, hjoin ▸ heL⟩
    have htagE : tag y x ∈ E := by simpa only [tag, dif_pos ht] using ht.choose_spec.1
    have htagL : tag y x ∈ L := by simpa only [tag, dif_pos ht, hjoin] using ht.choose_spec.2
    have hne' : x ≠ tag y x := fun h => Finset.disjoint_left.mp hdisj hxA (h ▸ htagE)
    have hjoin' := p79 hL hxL htagL hne'
    refine ⟨htagE, hne, hjoin' ▸ hyL, ?_, hjoin' ▸ hLB⟩
    intro f hf hfL
    obtain ⟨u, _, hu⟩ := p357 hL h3
    exact (hu f ⟨hE hf, hjoin' ▸ hfL⟩).trans (hu (tag y x) ⟨hE htagE, htagL⟩).symm
end A5Round3
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial H3ElekesSzabo
open scoped Affine Classical Polynomial
theorem p635 {W E : Finset ℝ²}
    (hW : NoFive W) (hE : E ⊆ W)
    {g : CPoly} (hg : Irreducible g) (hd : g.totalDegree = 3)
    (he : ∀ e ∈ E, eval (lift e) g ≠ 0) :
    ∃ bad : Finset (ℝ² × ℝ²), bad ⊆ E ×ˢ E ∧ bad.card ≤ 65 * W.card ∧
      (∀ e ∈ E, (e, e) ∈ bad) ∧
      ∀ p ∈ E ×ˢ E, p ∉ bad → p.1 ≠ p.2 ∧
        ∃ S : Finset CPoint, S.card = 3 ∧ ∀ r ∈ S,
          r ∈ line[ℂ, lift p.1, lift p.2] ∧ eval r g = 0 ∧ p89 g r := by
  let joinPolynomial (p : ℝ² × ℝ²) := p1 g (lift p.1) (lift p.2 - lift p.1)
  let bad₁ := (E ×ˢ E).filter (fun p => p.1 = p.2 ∨ p97 g p.1 p.2)
  let bad₂ := (E ×ˢ E).filter (fun p => (joinPolynomial p).natDegree < 3)
  let bad := bad₁ ∪ bad₂
  have hb₁ := p477 hW hE hg hd he
  have hb₂ := p476 hW hE hd
  have hcard : bad.card ≤ 65 * W.card := by
    calc
      _ ≤ bad₁.card + bad₂.card := Finset.card_union_le ..
      _ ≤ 49 * W.card + 16 * W.card := Nat.add_le_add hb₁ hb₂
      _ = _ := by ring
  refine ⟨bad, Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..), hcard, ?_, ?_⟩
  · intro e heE
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heE, heE⟩, Or.inl rfl⟩)
  · intro p hp hpb
    have h₁ : ¬ (p.1 = p.2 ∨ p97 g p.1 p.2) := fun h =>
      hpb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩))
    have hne := fun h => h₁ (Or.inl h)
    have hlin : lift p.1 ≠ lift p.2 := p39.ne hne
    let P := joinPolynomial p
    have hPn : P.natDegree = 3 := by
      apply le_antisymm ((p121 ..).trans hd.le)
      exact le_of_not_gt (fun h => hpb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)))
    have hP₀ : P ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hPn
      omega
    have hsimple (t : ℂ) : P.IsRoot t → P.derivative.eval t ≠ 0 := by
      intro ht hd
      exact h₁ (Or.inr ((p460 g p.1 p.2).mpr ⟨t, ht, hd⟩))
    have hnodup : P.roots.Nodup := by
      apply Multiset.nodup_iff_count_le_one.mpr
      intro t
      by_contra! ht
      rw [P.count_roots] at ht
      have hz := (Polynomial.one_lt_rootMultiplicity_iff_isRoot_gcd hP₀).mp ht
      have hp₀ := hz.dvd (gcd_dvd_left P P.derivative)
      have hd₀ := hz.dvd (gcd_dvd_right P P.derivative)
      exact hsimple t hp₀ hd₀
    let pt := pointAt (lift p.1) (lift p.2 - lift p.1)
    have htinj : Function.Injective pt := by
      intro t u htu
      by_contra h
      apply hlin
      funext i
      have hi := congrFun htu i
      change lift p.1 i + (lift p.2 i - lift p.1 i) * t =
        lift p.1 i + (lift p.2 i - lift p.1 i) * u at hi
      have he' : (lift p.2 i - lift p.1 i) * (t - u) = 0 := by linear_combination hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (sub_ne_zero.mpr h))).symm
    refine ⟨hne, P.roots.toFinset.image pt, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ htinj, Multiset.toFinset_card_of_nodup hnodup,
        IsAlgClosed.card_roots_eq_natDegree, hPn]
    · intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      have hroot := (Polynomial.mem_roots hP₀).mp (Multiset.mem_toFinset.mp ht)
      refine ⟨mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, (p63 _ _ _).symm⟩,
        (p51 ..).symm.trans hroot, ?_⟩
      by_contra! h
      apply hsimple t hroot
      rw [show P = p1 g (lift p.1) (lift p.2 - lift p.1) from rfl,
        p110]
      simp only [pt, p89, not_exists, not_not] at h
      simp [h]
end A5Round2
end
section
namespace OMA.Erdos101A8
open MvPolynomial Finset
open scoped Classical
def H3 : Prop :=
  ∀ D b : ℕ, 1 ≤ D → 1 ≤ b →
    ∀ (S : Finset ℝ) (κ : ℝ → Fin b), MonotoneOn κ (S : Set ℝ) →
    ∀ H : BiPoly ℝ, H ≠ 0 → H.totalDegree ≤ D →
      (((S ×ˢ S).filter (fun p => eval ![p.1, p.2] H = 0)).image
        (fun p => (κ p.1, κ p.2))).card ≤ 30*D^2*b
end OMA.Erdos101A8
end
section
namespace H3Campaign
noncomputable section
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators
abbrev PlanePoly := BiPoly ℂ
abbrev Pair := ℝ × ℝ
def eval2 (F : PlanePoly) (p : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2] F
def p2 (p : Pair) : ℂ × ℂ :=
  (p.1, p.2)
end
end H3Campaign
end
section
namespace Erdos101Incidence
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
theorem p502 (P : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;>
        simp [Polynomial.coeff_monomial, hi, hj]
end Erdos101Incidence
end
section
namespace Erdos101Incidence
open Filter Set
open scoped Topology Classical
private lemma p607 {a x : ℝ} (ha : a < x) {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 x, P t) : ∃ t ∈ Ioo a x, P t := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hP
  let η := min δ (x - a) / 2
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hl := min_le_right δ (x - a)
  have hr := min_le_left δ (x - a)
  refine ⟨x - η, ⟨?_, by linarith⟩, h ?_⟩
  · change a < x - min δ (x - a) / 2
    linarith
  · rw [Real.dist_eq, abs_lt]
    dsimp [η] at hη ⊢
    constructor <;> linarith
private lemma p605 {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a x y₀ y₁ : ℝ} (ha : a < x) (hy : y₀ ≤ y₁)
    (h₀ : f (x, y₀) < 0) (h₁ : 0 < f (x, y₁)) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Icc y₀ y₁, f (u, v) = 0 := by
  have hc (y : ℝ) : Continuous (fun t : ℝ => f (t, y)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have h₀' := (hc y₀).continuousAt.eventually (eventually_lt_nhds h₀)
  have h₁' := (hc y₁).continuousAt.eventually (eventually_gt_nhds h₁)
  obtain ⟨u, hu, hu₀, hu₁⟩ := p607 ha (h₀'.and h₁')
  have hh : Continuous (fun t : ℝ => f (u, t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hy hh.continuousOn
    (show (0 : ℝ) ∈ Icc (f (u, y₀)) (f (u, y₁)) from ⟨hu₀.le, hu₁.le⟩)
  exact ⟨u, hu, v, hv, hv0⟩
private lemma p606 {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {a x c y d : ℝ}
    (ha : a < x) (hyc : c < y) (hyd : y < d)
    (hfac : ∀ t, f (x, t) = (t - y) * g t) (hgn : g y ≠ 0) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Ioo c d, f (u, v) = 0 := by
  have hpos : 0 < g y * g y := mul_self_pos.mpr hgn
  have hcont : Continuous (fun t : ℝ => g y * g t) := continuous_const.mul hg
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (eventually_gt_nhds hpos))
  let η := min δ (min (y - c) (d - y)) / 2
  have he : 0 < η := by
    dsimp [η]
    positivity
  have hc := (min_le_right δ (min (y - c) (d - y))).trans (min_le_left _ _)
  have hd := (min_le_right δ (min (y - c) (d - y))).trans (min_le_right _ _)
  have hδ' := min_le_left δ (min (y - c) (d - y))
  have hminus : g y * g (y - η) > 0 := H (by
    rw [Real.dist_eq, abs_lt]
    dsimp [η] at he ⊢
    constructor <;> linarith)
  have hplus : g y * g (y + η) > 0 := H (by
    rw [Real.dist_eq, abs_lt]
    dsimp [η] at he ⊢
    constructor <;> linarith)
  have h₀ : g y * f (x, y - η) < 0 := by
    rw [hfac, mul_left_comm]
    exact mul_neg_of_neg_of_pos (by linarith) hminus
  have h₁ : 0 < g y * f (x, y + η) := by
    rw [hfac, mul_left_comm]
    exact mul_pos (by linarith) hplus
  obtain ⟨u, hu, v, hv, hz⟩ := p605 (continuous_const.mul hf)
    ha (show y - η ≤ y + η by linarith) h₀ h₁
  refine ⟨u, hu, v, ⟨?_, ?_⟩, (mul_eq_zero.mp hz).resolve_left hgn⟩
  · dsimp [η] at he hv
    linarith [hv.1]
  · dsimp [η] at he hv
    linarith [hv.2]
private abbrev RealBiv := Polynomial (Polynomial ℝ)
private lemma p309 (F : RealBiv) :
    Continuous (fun p : ℝ × ℝ => F.evalEval p.1 p.2) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : Continuous (fun r : ℝ × ℝ => p.evalEval r.1 r.2 + q.evalEval r.1 r.2) :=
      hp.add hq
    simpa only [Polynomial.evalEval_add] using h
  | monomial n p =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.evalEval_mul,
      Polynomial.evalEval_C, Polynomial.evalEval_pow, Polynomial.evalEval_X]
    exact (p.continuous.comp continuous_fst).mul (continuous_snd.pow _)
theorem p749 (F : RealBiv) {a b c d : ℝ}
    (h : ∃ p ∈ Icc a b ×ˢ Icc c d, F.evalEval p.1 p.2 = 0) :
    ∃ p ∈ Icc a b ×ˢ Icc c d, F.evalEval p.1 p.2 = 0 ∧
      (p ∉ Ioo a b ×ˢ Ioo c d ∨ F.derivative.evalEval p.1 p.2 = 0) := by
  let Z := (Icc a b ×ˢ Icc c d) ∩ {p : ℝ × ℝ | F.evalEval p.1 p.2 = 0}
  have hcompact : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (p309 F) continuous_const)
  have hnonempty : Z.Nonempty := by
    obtain ⟨p, hp, hz⟩ := h
    exact ⟨p, hp, hz⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hnonempty continuous_fst.continuousOn
  refine ⟨p, hp.1, hp.2, ?_⟩
  by_cases hinside : p ∈ Ioo a b ×ˢ Ioo c d
  · right
    by_contra! hderiv
    let q := F.map (Polynomial.evalRingHom p.1)
    have hq : q.eval p.2 = 0 := by
      simpa only [q, Polynomial.eval_map, Polynomial.eval₂_evalRingHom, Set.mem_ofPred_eq] using hp.2
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq
    have hrne : r.eval p.2 ≠ 0 := by
      have he : q.derivative.eval p.2 = r.eval p.2 := by
        rw [hr, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
        simp
      rw [← he]
      simpa only [q, Polynomial.derivative_map, Polynomial.eval_map,
        Polynomial.eval₂_evalRingHom] using hderiv
    have hfactor (t : ℝ) : F.evalEval p.1 t = (t - p.2) * r.eval t := by
      calc
        _ = q.eval t := by rw [Polynomial.eval_map, Polynomial.eval₂_evalRingHom]
        _ = _ := by rw [hr]; simp
    obtain ⟨u, hu, v, hv, hz⟩ := p606
      (p309 F) r.continuous hinside.1.1 hinside.2.1 hinside.2.2 hfactor hrne
    have hmem : (u, v) ∈ Z :=
      ⟨⟨⟨hu.1.le, (hu.2.trans hinside.1.2).le⟩, ⟨hv.1.le, hv.2.le⟩⟩, hz⟩
    exact (not_lt_of_ge (hmin hmem)) hu.2
  · exact Or.inl hinside
def p61 (lower upper : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Icc lower.1 upper.1 ×ˢ Icc lower.2 upper.2
def p52 (lower upper : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Ioo lower.1 upper.1 ×ˢ Ioo lower.2 upper.2
private lemma p466 {l u p : ℝ × ℝ}
    (h₁ : p ∈ p61 l u) (h₂ : p ∉ p52 l u) :
    p.1 = l.1 ∨ p.1 = u.1 ∨ p.2 = l.2 ∨ p.2 = u.2 := by
  by_contra! h
  exact h₂ ⟨⟨lt_of_le_of_ne h₁.1.1 h.1.symm, lt_of_le_of_ne h₁.1.2 h.2.1⟩,
    ⟨lt_of_le_of_ne h₁.2.1 h.2.2.1.symm, lt_of_le_of_ne h₁.2.2 h.2.2.2⟩⟩
private lemma p316 (f : Polynomial ℝ) (d : ℕ) (h : f.natDegree ≤ d)
    {α : Type*} [DecidableEq α] (p : ℝ → α) : (f.roots.toFinset.image p).card ≤ d :=
  Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans h))
theorem p348 (F : RealBiv) (hF : F ≠ 0) :
    ∃ B : Finset ℝ, ∀ x ∉ B, F.map (Polynomial.evalRingHom x) ≠ 0 := by
  classical
  refine ⟨F.leadingCoeff.roots.toFinset, fun x hx hzero => ?_⟩
  apply hx
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mpr hF)).mpr
  have h := congrArg (fun q : Polynomial ℝ => q.coeff F.natDegree) hzero
  simpa [Polynomial.coeff_map, Polynomial.coeff_natDegree] using h
theorem p489 {ι : Type*} [Fintype ι]
    (F : RealBiv) (d k : ℕ)
    (hFx : F.natDegree ≤ d) (hFy : (Polynomial.Bivariate.swap F).natDegree ≤ d)
    (cutsX cutsY : Finset ℝ) (lower upper : ι → ℝ × ℝ)
    (hX : ∀ x ∈ cutsX, F.map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ y ∈ cutsY, (Polynomial.Bivariate.swap F).map (Polynomial.evalRingHom y) ≠ 0)
    (hcuts : ∀ i, (lower i).1 ∈ cutsX ∧ (upper i).1 ∈ cutsX ∧
      (lower i).2 ∈ cutsY ∧ (upper i).2 ∈ cutsY)
    (hclosed : ∀ p, ((Finset.univ : Finset ι).filter
      (fun i => p ∈ p61 (lower i) (upper i))).card ≤ 4)
    (hopen : ∀ {p i j}, p ∈ p52 (lower i) (upper i) →
      p ∈ p52 (lower j) (upper j) → i = j)
    (hcrit : ∀ A : Finset (ℝ × ℝ), (∀ p ∈ A, F.evalEval p.1 p.2 = 0 ∧
      F.derivative.evalEval p.1 p.2 = 0) → A.card ≤ k)
    (hhit : ∀ i, ∃ p ∈ p61 (lower i) (upper i), F.evalEval p.1 p.2 = 0) :
    Fintype.card ι ≤ 4 * d * (cutsX.card + cutsY.card) + k := by
  classical
  let V (x : ℝ) := ((F.map (Polynomial.evalRingHom x)).roots.toFinset).image (fun y => (x, y))
  let H (y : ℝ) := (((Polynomial.Bivariate.swap F).map (Polynomial.evalRingHom y)).roots.toFinset).image
    (fun x => (x, y))
  let B := (cutsX.biUnion V) ∪ (cutsY.biUnion H)
  have hv (x : ℝ) : (V x).card ≤ d :=
    p316 _ _ (Polynomial.natDegree_map_le.trans hFx) _
  have hh (y : ℝ) : (H y).card ≤ d :=
    p316 _ _ (Polynomial.natDegree_map_le.trans hFy) _
  have hbnd : B.card ≤ d * (cutsX.card + cutsY.card) := by
    calc
      _ ≤ (cutsX.biUnion V).card + (cutsY.biUnion H).card := Finset.card_union_le _ _
      _ ≤ (∑ x ∈ cutsX, (V x).card) + ∑ y ∈ cutsY, (H y).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ (∑ _x ∈ cutsX, d) + ∑ _y ∈ cutsY, d :=
        Nat.add_le_add (Finset.sum_le_sum (fun x _ => hv x)) (Finset.sum_le_sum (fun y _ => hh y))
      _ = _ := by simp [Nat.mul_add, Nat.mul_comm]
  have memV (p : ℝ × ℝ) (hp : p.1 ∈ cutsX) (hz : F.evalEval p.1 p.2 = 0) : p ∈ B := by
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, hp, ?_⟩)
    refine Finset.mem_image.mpr ⟨p.2, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hX _ hp)).mpr ?_), rfl⟩
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom] using hz
  have memH (p : ℝ × ℝ) (hp : p.2 ∈ cutsY) (hz : F.evalEval p.1 p.2 = 0) : p ∈ B := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.2, hp, ?_⟩)
    refine Finset.mem_image.mpr ⟨p.1, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hY _ hp)).mpr ?_), rfl⟩
    have he := Polynomial.Bivariate.aevalAeval_swap (R := ℝ) p.2 p.1 F
    rw [Polynomial.coe_aevalAeval_eq_evalEval, Polynomial.coe_aevalAeval_eq_evalEval] at he
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom, he] using hz
  have hw (i : ι) : ∃ p ∈ p61 (lower i) (upper i), F.evalEval p.1 p.2 = 0 ∧
      (p ∉ p52 (lower i) (upper i) ∨ F.derivative.evalEval p.1 p.2 = 0) :=
    p749 F (hhit i)
  choose z hzclosed hzF hzclass using hw
  let inside (i : ι) := z i ∈ p52 (lower i) (upper i)
  let A := (Finset.univ : Finset ι).filter inside
  let D := (Finset.univ : Finset ι).filter (fun i => ¬ inside i)
  have hzB (i) (hi : i ∈ D) : z i ∈ B := by
    have h := (Finset.mem_filter.mp hi).2
    obtain ⟨lx, ux, ly, uy⟩ := hcuts i
    rcases p466 (hzclosed i) h with h | h | h | h
    · exact memV _ (h.symm ▸ lx) (hzF i)
    · exact memV _ (h.symm ▸ ux) (hzF i)
    · exact memH _ (h.symm ▸ ly) (hzF i)
    · exact memH _ (h.symm ▸ uy) (hzF i)
  have hD : D.card ≤ 4 * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise hzB]
    refine (Finset.sum_le_sum (g := fun _ => 4) (fun p _ => ?_)).trans (by simp [Nat.mul_comm])
    refine (Finset.card_le_card (t := Finset.univ.filter
      (fun i => p ∈ p61 (lower i) (upper i))) ?_).trans (hclosed p)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 ▸ hzclosed i⟩
  have hinj : Set.InjOn z (A : Set ι) := by
    intro i hi j hj he
    exact hopen (Finset.mem_filter.mp hi).2
      (he.symm ▸ (Finset.mem_filter.mp hj).2)
  have hA : A.card ≤ k := by
    rw [← Finset.card_image_of_injOn hinj]
    refine hcrit _ (fun p hp => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hzF i, (hzclass i).resolve_left (not_not.mpr (Finset.mem_filter.mp hi).2)⟩
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (p := inside)]
  calc
    A.card + D.card ≤ k + 4 * B.card := Nat.add_le_add hA hD
    _ ≤ _ := by
      calc
        _ ≤ k + 4 * (d * (cutsX.card + cutsY.card)) := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hbnd) k
        _ = _ := by ring
private lemma p786 {K : Type*} [Field K]
    {F : BiPoly K} (i : Fin 2) (h : MvPolynomial.pderiv i F ≠ 0) :
    (MvPolynomial.pderiv i F).totalDegree < F.totalDegree := A5Algebra.p174 i h
theorem p488 (F : BiPoly ℝ)
    (hF : Irreducible F) (hD : MvPolynomial.pderiv 1 F ≠ 0)
    (A : Finset (ℝ × ℝ))
    (hA : ∀ p ∈ A, (bivariate F).evalEval p.1 p.2 = 0 ∧
      (bivariate F).derivative.evalEval p.1 p.2 = 0) :
    A.card ≤ 2 * F.totalDegree ^ 2 := by
  let D := MvPolynomial.pderiv 1 F
  have hd := p786 1 hD
  have hndvd : ¬ F ∣ D := fun h =>
    (not_le_of_gt hd) (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hD)
  have he : D = p30.symm (bivariate F).derivative := by
    simpa [D, bivariate, p30] using
      Polynomial.Bivariate.pderiv_one_equivMvPolynomial (bivariate F)
  have hbiv : bivariate D = (bivariate F).derivative := by
    rw [he]
    exact AlgEquiv.apply_symm_apply _ _
  let φ (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]
  have hi : Function.Injective φ := by
    intro p q hpq
    exact Prod.ext (congrFun hpq 0) (congrFun hpq 1)
  have hz (p) (hp : p ∈ A) : MvPolynomial.eval (φ p) F = 0 ∧ MvPolynomial.eval (φ p) D = 0 := by
    change MvPolynomial.eval ![p.1, p.2] F = 0 ∧ MvPolynomial.eval ![p.1, p.2] D = 0
    simp only [← eval_bivariate, hbiv]
    exact hA p hp
  by_cases hpos : 0 < D.totalDegree
  · have h := p163 hF hndvd hpos (A.image φ) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact hz q hq)
    rw [Finset.card_image_of_injective _ hi] at h
    exact h.trans (by simpa only [pow_two, Nat.mul_assoc] using
      Nat.mul_le_mul_left (2 * F.totalDegree) hd.le)
  · have hconst : D = MvPolynomial.C (D.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hpos)
    have hzero : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := (hz p hp).2
      nth_rewrite 1 [hconst] at h
      rw [MvPolynomial.eval_C] at h
      exact hD (hconst.trans (by simp [h]))
    simp [hzero]
theorem p490 {ι : Type*} [Fintype ι]
    (F : BiPoly ℝ) (hf : Irreducible F) (hD : MvPolynomial.pderiv 1 F ≠ 0)
    (cutsX cutsY : Finset ℝ) (lower upper : ι → ℝ × ℝ)
    (hX : ∀ x ∈ cutsX, (bivariate F).map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ y ∈ cutsY, (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom y) ≠ 0)
    (hcuts : ∀ i, (lower i).1 ∈ cutsX ∧ (upper i).1 ∈ cutsX ∧
      (lower i).2 ∈ cutsY ∧ (upper i).2 ∈ cutsY)
    (hclosed : ∀ p, ((Finset.univ : Finset ι).filter
      (fun i => p ∈ p61 (lower i) (upper i))).card ≤ 4)
    (hopen : ∀ {p i j}, p ∈ p52 (lower i) (upper i) →
      p ∈ p52 (lower j) (upper j) → i = j)
    (hhit : ∀ i, ∃ p ∈ p61 (lower i) (upper i), (bivariate F).evalEval p.1 p.2 = 0) :
    Fintype.card ι ≤ 4 * F.totalDegree * (cutsX.card + cutsY.card) + 2 * F.totalDegree ^ 2 := by
  have hy : (Polynomial.Bivariate.swap (bivariate F)).natDegree ≤ F.totalDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [p502, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((p392 F i).trans_lt hj)
  exact p489 _ _ _ (p263 F) hy
    cutsX cutsY lower upper hX hY hcuts hclosed hopen
    (p488 F hf hD) hhit
end Erdos101Incidence
end
section
namespace H3Campaign.T08
noncomputable section
open Finset MvPolynomial Erdos101Incidence
open scoped Classical BigOperators
abbrev RealPoly := BiPoly ℝ
def realEval (F : RealPoly) (p : Pair) : ℝ := eval ![p.1, p.2] F
def coeffPart (f : ℂ →+ ℝ) (P : PlanePoly) : RealPoly :=
  AddMonoidAlgebra.map f P
lemma p302 (f : ℂ →+ ℝ) (P : PlanePoly) :
    (coeffPart f P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_mono
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro hz
  exact hm (by simp [coeffPart, hz])
lemma p501 (P : PlanePoly) :
    P = MvPolynomial.map Complex.ofRealHom (coeffPart Complex.reAddGroupHom P) +
      C Complex.I * MvPolynomial.map Complex.ofRealHom (coeffPart Complex.imAddGroupHom P) := by
  ext m
  apply Complex.ext <;>
    simp [coeffPart, coeff_map, Complex.mul_re, Complex.mul_im]
lemma p331 (F : RealPoly) (p : Pair) :
    eval2 (MvPolynomial.map Complex.ofRealHom F) (p2 p) =
      (realEval F p : ℂ) := by
  unfold eval2 realEval
  change _ = Complex.ofRealHom (eval ![p.1, p.2] F)
  rw [map_eval]
  have hv : ![(p2 p).1, (p2 p).2] =
      Complex.ofRealHom ∘ ![p.1, p.2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
lemma p355 (P : PlanePoly) (hP : P ≠ 0) :
    ∃ F : RealPoly, F ≠ 0 ∧ F.totalDegree ≤ P.totalDegree ∧
      ∀ p : Pair, eval2 P (p2 p) = 0 → realEval F p = 0 := by
  let R := coeffPart Complex.reAddGroupHom P
  let J := coeffPart Complex.imAddGroupHom P
  have he : P = MvPolynomial.map Complex.ofRealHom R +
      C Complex.I * MvPolynomial.map Complex.ofRealHom J := p501 P
  have hz (p : Pair) (hp : eval2 P (p2 p) = 0) :
      realEval R p = 0 ∧ realEval J p = 0 := by
    rw [he] at hp
    simp only [eval2, map_add, map_mul, eval_C] at hp
    change eval2 (MvPolynomial.map Complex.ofRealHom R) (p2 p) +
      Complex.I * eval2 (MvPolynomial.map Complex.ofRealHom J) (p2 p) = 0 at hp
    rw [p331, p331] at hp
    exact ⟨by simpa using congrArg Complex.re hp, by simpa using congrArg Complex.im hp⟩
  by_cases hR : R = 0
  · have hJ : J ≠ 0 := by
      intro hJ
      exact hP (by rw [he, hR, hJ]; simp)
    exact ⟨J, hJ, p302 _ _, fun p hp => (hz p hp).2⟩
  · exact ⟨R, hR, p302 _ _, fun p hp => (hz p hp).1⟩
lemma p347 (F : RealPoly) (hF : F ≠ 0) :
    ∃ factors : Finset RealPoly, (∀ G ∈ factors, Irreducible G) ∧
      (∑ G ∈ factors, G.totalDegree) ≤ F.totalDegree ∧
      ∀ p : Pair, realEval F p = 0 → ∃ G ∈ factors, realEval G p = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hF rfl).elim
  | unit F hu =>
    refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
    exact ((hu.map (eval ![p.1, p.2])).ne_zero hp).elim
  | mul F G hF' hG ih =>
    obtain ⟨factors, hirr, hdeg, hcover⟩ := ih hF'
    refine ⟨insert G factors, ?_, ?_, ?_⟩
    · intro P hP
      rcases mem_insert.mp hP with rfl | hP
      · exact hG
      · exact hirr _ hP
    · rw [totalDegree_mul_of_isDomain hG.ne_zero hF']
      by_cases hmem : G ∈ factors
      · rw [insert_eq_of_mem hmem]
        omega
      · rw [sum_insert hmem]
        omega
    · intro p hp
      change eval ![p.1, p.2] (G * F) = 0 at hp
      rw [map_mul, mul_eq_zero] at hp
      rcases hp with h | h
      · exact ⟨G, mem_insert_self _ _, h⟩
      · obtain ⟨P, hP, hp⟩ := hcover p h
        exact ⟨P, mem_insert_of_mem hP, hp⟩
lemma p210 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) {x : ℝ} {i j : Fin r}
    (hi : x ∈ Set.Ioo (cut i.castSucc) (cut i.succ))
    (hj : x ∈ Set.Ioo (cut j.castSucc) (cut j.succ)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact h
    exact (not_lt_of_ge (hcut.monotone hle)) (hj.1.trans hi.2) |>.elim
  · exact h
  · have hle : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact h
    exact (not_lt_of_ge (hcut.monotone hle)) (hi.1.trans hj.2) |>.elim
abbrev Cell (r : ℕ) := Fin r × Fin r
def gridLower {r : ℕ} (cut : Fin (r + 1) → ℝ) (i : Cell r) : Pair :=
  (cut i.1.castSucc, cut i.2.castSucc)
def gridUpper {r : ℕ} (cut : Fin (r + 1) → ℝ) (i : Cell r) : Pair :=
  (cut i.1.succ, cut i.2.succ)
def gridCuts {r : ℕ} (cut : Fin (r + 1) → ℝ) : Finset ℝ := univ.image cut
lemma p378 {r : ℕ} {cut : Fin (r + 1) → ℝ} (hcut : StrictMono cut)
    {p : Pair} {i j : Cell r}
    (hi : p ∈ p52 (gridLower cut i) (gridUpper cut i))
    (hj : p ∈ p52 (gridLower cut j) (gridUpper cut j)) : i = j :=
  Prod.ext (p210 hcut hi.1 hj.1)
    (p210 hcut hi.2 hj.2)
lemma p301 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (x : ℝ) :
    (univ.filter fun i : Fin r => x ∈ Set.Icc (cut i.castSucc) (cut i.succ)).card ≤ 2 := by
  let S := univ.filter fun i : Fin r => x ∈ Set.Icc (cut i.castSucc) (cut i.succ)
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with he | hS
  · simp [he]
  let first := S.min' hS
  have hfirst := (mem_filter.mp (S.min'_mem hS)).2
  have hj (j : Fin r) (h : j ∈ S) : first.val ≤ j.val ∧ j.val ≤ first.val + 1 := by
    refine ⟨S.min'_le j h, ?_⟩
    by_contra! hn
    have hs : first.succ < j.castSucc := hn
    exact (not_lt_of_ge ((mem_filter.mp h).2.1.trans hfirst.2)) (hcut hs)
  calc
    S.card ≤ (range 2).card := by
      apply card_le_card_of_injOn (fun j => j.val - first.val)
      · intro j h
        have hle := (hj j h).2
        apply mem_range.mpr
        change j.val - first.val < 2
        omega
      · intro i hi j hmem e
        have h₁ := (hj i hi).1
        have h₂ := (hj j hmem).1
        change i.val - first.val = j.val - first.val at e
        apply Fin.ext
        omega
    _ = 2 := card_range _
lemma p662 {r : ℕ} {cut : Fin (r + 1) → ℝ} (hcut : StrictMono cut) (p : Pair) :
    (univ.filter fun i : Cell r => p ∈ p61 (gridLower cut i) (gridUpper cut i)).card ≤ 4 := by
  have he :
      (univ.filter fun i : Cell r => p ∈ p61 (gridLower cut i) (gridUpper cut i)) =
      (univ.filter fun i : Fin r => p.1 ∈ Set.Icc (cut i.castSucc) (cut i.succ)) ×ˢ
      (univ.filter fun i : Fin r => p.2 ∈ Set.Icc (cut i.castSucc) (cut i.succ)) := by
    ext i
    simp only [mem_filter, mem_product, mem_univ, true_and, p61,
      Set.mem_prod, Set.mem_Icc, gridLower, gridUpper]
  rw [he, card_product]
  exact Nat.mul_le_mul (p301 hcut p.1) (p301 hcut p.2)
lemma p663 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (S : Finset (Cell r)) (p : Pair) :
    (univ.filter fun i : S => p ∈
      p61 (gridLower cut i.val) (gridUpper cut i.val)).card ≤ 4 := by
  refine (card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ e => Subtype.ext e)).trans
    (p662 hcut p)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
def gridHits {r : ℕ} (cut : Fin (r + 1) → ℝ) (F : RealPoly) : Finset (Cell r) :=
  univ.filter fun i => ∃ p ∈ p52 (gridLower cut i) (gridUpper cut i), realEval F p = 0
lemma p343 (factors : Finset RealPoly) (hirr : ∀ F ∈ factors, Irreducible F) :
    ∃ bad : Finset ℝ, ∀ F ∈ factors, ∀ x ∉ bad,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0 := by
  have h (F : RealPoly) : ∃ bad : Finset ℝ, F ∉ factors ∨ (∀ x ∉ bad,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) := by
    by_cases hm : F ∈ factors
    · have hb : bivariate F ≠ 0 := fun hzero =>
        (hirr F hm).ne_zero (p30.injective (hzero.trans (map_zero _).symm))
      have hswap : Polynomial.Bivariate.swap (bivariate F) ≠ 0 := fun hzero =>
        hb (Polynomial.Bivariate.swap.injective (hzero.trans (map_zero _).symm))
      obtain ⟨V, hV⟩ := p348 _ hb
      obtain ⟨H, hH⟩ := p348 _ hswap
      exact ⟨V ∪ H, Or.inr (fun x hx => ⟨hV x (fun hv => hx (mem_union_left _ hv)),
        hH x (fun hh => hx (mem_union_right _ hh))⟩)⟩
    · exact ⟨∅, Or.inl hm⟩
  choose B hB using h
  exact ⟨factors.biUnion B, fun F hF x hx => (hB F).resolve_left (fun hn => hn hF) x
    (fun h => hx (mem_biUnion.mpr ⟨F, hF, h⟩))⟩
lemma p665 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (F : RealPoly) (hF : F ≠ 0) (hD : pderiv 1 F = 0) :
    (gridHits cut F).card ≤ F.totalDegree * r := by
  have hderiv : (bivariate F).derivative = 0 := by
    have he := Polynomial.Bivariate.pderiv_one_equivMvPolynomial (bivariate F)
    change pderiv 1 (p30.symm (bivariate F)) =
      p30.symm (bivariate F).derivative at he
    rw [p30.symm_apply_apply, hD] at he
    exact p30.symm.injective (he.symm.trans (map_zero _).symm)
  let f := (bivariate F).coeff 0
  have he : bivariate F = Polynomial.C f := Polynomial.eq_C_of_derivative_eq_zero hderiv
  have hf : f ≠ 0 := by
    intro h
    have hz : bivariate F = 0 := by simpa [h] using he
    exact hF (p30.injective (hz.trans (map_zero _).symm))
  have hhit (i : Cell r) (hi : i ∈ gridHits cut F) :
      ∃ p ∈ p52 (gridLower cut i) (gridUpper cut i), f.IsRoot p.1 := by
    obtain ⟨p, hp, hz⟩ := (mem_filter.mp hi).2
    refine ⟨p, hp, ?_⟩
    change f.eval p.1 = 0
    rw [← Polynomial.evalEval_C _ p.2, ← he, eval_bivariate]
    exact hz
  choose p hp hz using hhit
  let witness (i : gridHits cut F) : ℝ × Fin r := ((p i.val i.property).1, i.val.2)
  have hw : (gridHits cut F).card ≤ (f.roots.toFinset ×ˢ (univ : Finset (Fin r))).card := by
    rw [← Fintype.card_coe, ← card_univ]
    apply card_le_card_of_injOn witness
    · intro i _
      exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr
        (hz i.val i.property)), mem_univ _⟩
    · intro i _ j _ hij
      have hx := congrArg Prod.fst hij
      have hy := congrArg Prod.snd hij
      apply Subtype.ext
      exact Prod.ext (p210 hcut (hp i.val i.property).1
        (hx.symm ▸ (hp j.val j.property).1)) hy
  rw [card_product, card_fin] at hw
  exact hw.trans (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (p392 F 0))))
lemma p664 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (F : RealPoly) (hF : Irreducible F) (hD : pderiv 1 F ≠ 0)
    (hX : ∀ x ∈ gridCuts cut, (bivariate F).map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ x ∈ gridCuts cut,
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (gridHits cut F).card ≤ 4 * F.totalDegree * (2 * (r + 1)) + 2 * F.totalDegree ^ 2 := by
  have h := p490 (ι := gridHits cut F)
    F hF hD (gridCuts cut) (gridCuts cut)
    (fun i => gridLower cut i.val) (fun i => gridUpper cut i.val) hX hY
    (fun i => ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩)
    (p663 hcut _)
    (fun hi hj => Subtype.ext (p378 hcut hi hj))
    (fun i => by
      obtain ⟨p, hp, hz⟩ := (mem_filter.mp i.property).2
      refine ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩, ?_⟩
      exact (eval_bivariate F _ _).trans hz)
  rw [Fintype.card_coe] at h
  have hc : (gridCuts cut).card ≤ r + 1 := card_image_le.trans (by simp)
  exact h.trans (by gcongr; omega)
lemma p377 {r s K : ℕ} {cut : Fin (r + 1) → ℝ}
    (hs : 1 ≤ s) (hrs : r ≤ s) (hcut : StrictMono cut)
    (factors : Finset RealPoly) (hirr : ∀ F ∈ factors, Irreducible F)
    (hdeg : ∑ F ∈ factors, F.totalDegree ≤ K)
    (hgood : ∀ F ∈ factors, ∀ x ∈ gridCuts cut,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (factors.biUnion (gridHits cut)).card ≤ (16 + 2 * K) * K * s := by
  have hfactor (F : RealPoly) (hF : F ∈ factors) :
      (gridHits cut F).card ≤ (16 + 2 * K) * F.totalDegree * s := by
    let d := F.totalDegree
    have hd : d ≤ K := (single_le_sum (f := totalDegree) (fun _ _ => Nat.zero_le _) hF).trans hdeg
    by_cases hD : pderiv 1 F = 0
    · calc
        _ ≤ d * r := p665 hcut F (hirr F hF).ne_zero hD
        _ ≤ d * s := Nat.mul_le_mul_left _ hrs
        _ ≤ _ := by
          have h := Nat.mul_le_mul_right (d * s) (show 1 ≤ 16 + 2 * K by omega)
          simpa only [one_mul, Nat.mul_assoc] using h
    · have hhit := p664 hcut F (hirr F hF) hD
        (fun x hx => (hgood F hF x hx).1) (fun x hx => (hgood F hF x hx).2)
      have hcuts : 2 * (r + 1) ≤ 4 * s := by omega
      have hsq : d ^ 2 ≤ K * d := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hd
      calc
        _ ≤ 4 * d * (2 * (r + 1)) + 2 * d ^ 2 := hhit
        _ ≤ 4 * d * (4 * s) + 2 * (K * d) := by gcongr
        _ ≤ 4 * d * (4 * s) + 2 * (K * d) * s := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hs) _
        _ = _ := by ring
  calc
    _ ≤ ∑ F ∈ factors, (gridHits cut F).card := card_biUnion_le
    _ ≤ ∑ F ∈ factors, (16 + 2 * K) * F.totalDegree * s := sum_le_sum hfactor
    _ = (16 + 2 * K) * (∑ F ∈ factors, F.totalDegree) * s := by rw [mul_sum, sum_mul]
    _ ≤ _ := by gcongr
end
end H3Campaign.T08
end
section
namespace OMA.Erdos101A8
open Finset MvPolynomial Erdos101Incidence H3Campaign.T08
open scoped Classical
private theorem p586 (S bad : Finset ℝ) (P : ℝ → Prop)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, P x → ¬ P y → x < y) :
    ∃ c ∉ bad, (∀ x ∈ S, P x → x < c) ∧ (∀ y ∈ S, ¬ P y → c < y) := by
  let left := S.filter P
  let right := S.filter (fun x => ¬ P x)
  by_cases hl : left.Nonempty <;> by_cases hr : right.Nonempty
  · let l := left.max' hl
    let r := right.min' hr
    obtain ⟨hlS, hlP⟩ := mem_filter.mp (left.max'_mem hl)
    obtain ⟨hrS, hrP⟩ := mem_filter.mp (right.min'_mem hr)
    obtain ⟨c, hc, hbad⟩ := (Set.Ioo_infinite (hsep l hlS r hrS hlP hrP)).exists_notMem_finset bad
    exact ⟨c, hbad,
      fun x hx hp => (left.le_max' x (mem_filter.mpr ⟨hx, hp⟩)).trans_lt hc.1,
      fun x hx hp => hc.2.trans_le (right.min'_le x (mem_filter.mpr ⟨hx, hp⟩))⟩
  · let l := left.max' hl
    obtain ⟨c, hc, hbad⟩ := (Set.Ioo_infinite (lt_add_one l)).exists_notMem_finset bad
    exact ⟨c, hbad,
      fun x hx hp => (left.le_max' x (mem_filter.mpr ⟨hx, hp⟩)).trans_lt hc.1,
      fun x hx hp => (hr ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩).elim⟩
  · let r := right.min' hr
    obtain ⟨c, hc, hbad⟩ := (Set.Ioo_infinite (sub_lt_self r zero_lt_one)).exists_notMem_finset bad
    exact ⟨c, hbad, fun x hx hp => (hl ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩).elim,
      fun x hx hp => hc.2.trans_le (right.min'_le x (mem_filter.mpr ⟨hx, hp⟩))⟩
  · obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
    exact ⟨c, hc, fun x hx hp => (hl ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩).elim,
      fun x hx hp => (hr ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩).elim⟩
private theorem p595 {b : ℕ} (S bad : Finset ℝ)
    (κ : ℝ → Fin b) (hκ : MonotoneOn κ (S : Set ℝ)) :
    ∃ (r : ℕ) (label : Fin r ↪o Fin b) (cut : Fin (r + 1) → ℝ),
      r ≤ b ∧ StrictMono cut ∧ (∀ i, cut i ∉ bad) ∧
      ∀ x ∈ S, ∃ j, label j = κ x ∧ x ∈ Set.Ioo (cut j.castSucc) (cut j.succ) := by
  let labels := S.image κ
  let r := labels.card
  let label := labels.orderEmbOfFin rfl
  have hlabel (x : ℝ) (hx : x ∈ S) : ∃ j, label j = κ x := by
    let y : labels := ⟨κ x, mem_image_of_mem κ hx⟩
    exact ⟨(labels.orderIsoOfFin rfl).symm y,
      congrArg Subtype.val ((labels.orderIsoOfFin rfl).apply_symm_apply y)⟩
  let before (i : Fin (r + 1)) (x : ℝ) :=
    ∃ j : Fin r, label j = κ x ∧ j.castSucc < i
  have hbefore (i : Fin (r + 1)) {x : ℝ} {j : Fin r} (hj : label j = κ x) :
      before i x ↔ j.castSucc < i := by
    constructor
    · rintro ⟨k, hk, hki⟩
      rwa [label.injective (hk.trans hj.symm)] at hki
    · exact fun h => ⟨j, hj, h⟩
  have hsep (i : Fin (r + 1)) :
      ∀ x ∈ S, ∀ y ∈ S, before i x → ¬ before i y → x < y := by
    intro x hx y hy hxi hyi
    obtain ⟨j, hj, hji⟩ := hxi
    obtain ⟨k, hk⟩ := hlabel y hy
    have hi : i ≤ k.castSucc := le_of_not_gt (fun h => hyi ⟨k, hk, h⟩)
    have hjk : j < k := hji.trans_le hi
    have hxy : κ x < κ y := hj ▸ hk ▸ label.strictMono hjk
    exact lt_of_not_ge (fun h => (not_lt_of_ge (hκ hy hx h)) hxy)
  choose cut hbad hleft hright using
    fun i : Fin (r + 1) => p586 S bad (before i) (hsep i)
  have hr : r ≤ b := (Finset.card_le_univ _).trans_eq (Fintype.card_fin b)
  refine ⟨r, label, cut, hr, ?_, hbad, ?_⟩
  · intro i k hik
    let j : Fin r := ⟨i.val, by have := k.isLt; change i.val < k.val at hik; omega⟩
    obtain ⟨x, hx, he⟩ := mem_image.mp (labels.orderEmbOfFin_mem rfl j)
    have hj : label j = κ x := he.symm
    have hni : ¬ before i x := fun h => (lt_irrefl i.val) ((hbefore i hj).mp h)
    have hnk : before k x := ⟨j, hj, hik⟩
    exact (hright i x hx hni).trans (hleft k x hx hnk)
  · intro x hx
    obtain ⟨j, hj⟩ := hlabel x hx
    refine ⟨j, hj, hright _ x hx ?_, hleft _ x hx ⟨j, hj, Nat.lt_succ_self _⟩⟩
    exact fun h => (lt_irrefl _) ((hbefore _ hj).mp h)
theorem H3_proved : H3 := by
  intro D b hD hb S κ hκ H hH hdeg
  obtain ⟨factors, hirr, hsum, hcover⟩ := p347 H hH
  obtain ⟨bad, hbad⟩ := p343 factors hirr
  obtain ⟨r, label, cut, hr, hcut, havoid, hloc⟩ :=
    p595 S bad κ hκ
  let C := factors.biUnion (gridHits cut)
  have hC : C.card ≤ (16 + 2 * D) * D * b := by
    apply p377 hb hr hcut factors hirr (hsum.trans hdeg)
    intro F hF x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hbad F hF _ (havoid i)
  let f : Cell r → Fin b × Fin b := fun i => (label i.1, label i.2)
  have hsub :
      ((S ×ˢ S).filter (fun p => eval ![p.1, p.2] H = 0)).image
        (fun p => (κ p.1, κ p.2)) ⊆ C.image f := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    obtain ⟨hpx, hpy⟩ := mem_product.mp hp
    obtain ⟨j, hj, hjp⟩ := hloc p.1 hpx
    obtain ⟨k, hk, hkp⟩ := hloc p.2 hpy
    obtain ⟨F, hF, hpF⟩ := hcover p hz
    exact mem_image.mpr ⟨(j, k), mem_biUnion.mpr
      ⟨F, hF, mem_filter.mpr ⟨mem_univ _, p, ⟨hjp, hkp⟩, hpF⟩⟩, Prod.ext hj hk⟩
  have hconst : 16 + 2 * D ≤ 30 * D := by omega
  calc
    _ ≤ (C.image f).card := card_le_card hsub
    _ ≤ C.card := card_image_le
    _ ≤ (16 + 2 * D) * D * b := hC
    _ ≤ 30 * D ^ 2 * b := by
      rw [pow_two, ← mul_assoc 30 D D]
      exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right D hconst)
end OMA.Erdos101A8
end
section
namespace A5Round2
open Finset
open scoped Classical
theorem p480 {α β κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Finset α) (Γ : Finset β) (cell : α → κ) (inc : α → β → Prop) (k m M L : ℕ)
    (hbucket : ∀ i, (P.filter (fun p => cell p = i)).card ≤ M)
    (hoccupied : ∀ g ∈ Γ, ((P.filter (fun p => inc p g)).image cell).card ≤ L)
    (hcommon : ∀ S ⊆ P, k < S.card → (Γ.filter (fun g => ∀ p ∈ S, inc p g)).card ≤ m) :
    ((P ×ˢ Γ).filter (fun t => inc t.1 t.2)).card ≤
      Γ.card * (k * L) + Fintype.card κ * (M * (m * 2 ^ M)) := by
  classical
  let bucket (i : κ) := P.filter (fun p => cell p = i)
  let hits (g : β) := P.filter (fun p => inc p g)
  let row (i : κ) (g : β) := (hits g).filter (fun p => cell p = i)
  have hrow (i : κ) (g : β) : (row i g).card ≤ M := by
    apply (Finset.card_le_card (s := row i g) (t := bucket i) ?_).trans (hbucket i)
    intro p hp
    obtain ⟨hpP, hpi⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpP).1, hpi⟩
  let heavy (i : κ) := Γ.filter fun g => k < (row i g).card
  have hheavy (i : κ) : (heavy i).card ≤ m * 2 ^ M := by
    have hfiber (S : Finset α) (hS : S ∈ (bucket i).powerset) :
        ((heavy i).filter (fun g => row i g = S)).card ≤ m := by
      by_cases hk : k < S.card
      · have hSP := (Finset.mem_powerset.mp hS).trans (Finset.filter_subset ..)
        apply (Finset.card_le_card ?_).trans (hcommon S hSP hk)
        intro g hg
        obtain ⟨hgH, he⟩ := Finset.mem_filter.mp hg
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgH).1, fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (he ▸ hp : p ∈ row i g)).1).2⟩
      · have he : (heavy i).filter (fun g => row i g = S) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro g hg
          obtain ⟨hgH, he⟩ := Finset.mem_filter.mp hg
          exact hk (he ▸ (Finset.mem_filter.mp hgH).2)
        simp [he]
    calc
      _ ≤ m * (bucket i).powerset.card := by
        apply Finset.card_le_mul_card_image_of_maps_to (f := row i) (t := (bucket i).powerset) ?_ m hfiber
        intro g _
        apply Finset.mem_powerset.mpr
        intro p hp
        obtain ⟨hpP, hpi⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpP).1, hpi⟩
      _ ≤ _ := by
        rw [Finset.card_powerset]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hbucket i))
  let active (g : β) := (hits g).image cell
  have hactive (g : β) (i : κ) : i ∈ active g ↔ (row i g).Nonempty := by
    simp only [active, row, Finset.mem_image, Finset.Nonempty, Finset.mem_filter]
  let lightCharge (g : β) (i : κ) := if i ∈ active g then k else 0
  let heavyCharge (i : κ) (g : β) := if g ∈ heavy i then M else 0
  have hcharge (g : β) (hg : g ∈ Γ) (i : κ) :
      (row i g).card ≤ lightCharge g i + heavyCharge i g := by
    by_cases hi : i ∈ active g
    · by_cases hh : k < (row i g).card
      · have hm : g ∈ heavy i := Finset.mem_filter.mpr ⟨hg, hh⟩
        simpa only [lightCharge, heavyCharge, if_pos hi, if_pos hm] using
          (hrow i g).trans (Nat.le_add_left M k)
      · exact (Nat.le_of_not_gt hh).trans (by simp [lightCharge, hi])
    · have hzero := Finset.not_nonempty_iff_eq_empty.mp (mt (hactive g i).mpr hi)
      simp [hzero]
  have hcount : ((P ×ˢ Γ).filter (fun t => inc t.1 t.2)).card =
      ∑ g ∈ Γ, ∑ i, (row i g).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Γ) (by
      intro t ht
      exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2)]
    apply Finset.sum_congr rfl
    intro g hg
    have he : ((P ×ˢ Γ).filter (fun t => inc t.1 t.2) |>.filter (fun t => t.2 = g)) =
        (hits g).map ⟨fun p => (p, g), fun _ _ h => congrArg Prod.fst h⟩ := by
      ext t
      rcases t with ⟨p, h⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, hits]
      constructor
      · rintro ⟨⟨⟨hp, _⟩, hinc⟩, rfl⟩
        exact ⟨p, ⟨hp, hinc⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hainc⟩, rfl, rfl⟩
        exact ⟨⟨⟨ha, hg⟩, hainc⟩, rfl⟩
    rw [he, Finset.card_map]
    exact Finset.card_eq_sum_card_fiberwise (f := cell) (t := Finset.univ) (by simp)
  have hlightSum (g : β) (hg : g ∈ Γ) : ∑ i, lightCharge g i ≤ k * L := by
    rw [show (∑ i, lightCharge g i) = ∑ _i ∈ active g, k by
      have he : (Finset.univ.filter fun i => i ∈ active g) = active g := by ext i; simp
      rw [← he, Finset.sum_filter]]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left k (hoccupied g hg)
  have hheavySum (i : κ) : ∑ g ∈ Γ, heavyCharge i g ≤ M * (m * 2 ^ M) := by
    rw [show (∑ g ∈ Γ, heavyCharge i g) = ∑ _g ∈ heavy i, M by
      have he : (Γ.filter fun g => g ∈ heavy i) = heavy i := by
        exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset ..))
      rw [← he, Finset.sum_filter]]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left M (hheavy i)
  calc
    _ = ∑ g ∈ Γ, ∑ i, (row i g).card := hcount
    _ ≤ ∑ g ∈ Γ, ∑ i, (lightCharge g i + heavyCharge i g) :=
      Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun i _ => hcharge g hg i
    _ = (∑ g ∈ Γ, ∑ i, lightCharge g i) + (∑ i, ∑ g ∈ Γ, heavyCharge i g) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Γ) (t := Finset.univ) (f := fun g i => heavyCharge i g)]
    _ ≤ _ := by
      apply Nat.add_le_add
      · simpa using Finset.sum_le_sum hlightSum
      · simpa using (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset κ)) => hheavySum i))
end A5Round2
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
def H3OnGrid : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (S : Finset ℝ) (P : Finset ℝ²) (Γ : Finset CPoly),
      S.card ≤ n → (∀ p ∈ P, p 0 ∈ S ∧ p 1 ∈ S) → P.card ≤ n ^ 2 → Γ.card ≤ n ^ 2 →
      (∀ g ∈ Γ, g ≠ 0 ∧ g.totalDegree ≤ 108) →
      (∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ h →
        let T : Set ℝ² := {p | A5Round2.turnZero p g ∧ A5Round2.turnZero p h}
        T.Finite ∧ T.ncard ≤ 11664) →
      (((P.product Γ).filter (fun pg => A5Round2.turnZero pg.1 pg.2)).card : ℝ) ≤ ε * (n : ℝ) ^ 3
private theorem p590 (S : Finset ℝ) {n t : ℕ} (hS : S.card ≤ n) (ht : 0 < t) :
    ∃ κ : ℝ → Fin (n / t + 1), MonotoneOn κ (S : Set ℝ) ∧
      ∀ i, (S.filter (fun x => κ x = i)).card ≤ t := by
  let rank (x : S) := (S.orderIsoOfFin rfl).symm x
  let κ (x : ℝ) : Fin (n / t + 1) := if hx : x ∈ S then
    ⟨(rank ⟨x, hx⟩).val / t,
      Nat.lt_succ_of_le (Nat.div_le_div_right ((rank ⟨x, hx⟩).isLt.le.trans hS))⟩ else 0
  have hκval {x : ℝ} (hx : x ∈ S) : (κ x).val = (rank ⟨x, hx⟩).val / t := by
    simp only [κ, dif_pos hx]
  refine ⟨κ, ?_, ?_⟩
  · intro x hx y hy hxy
    change (κ x).val ≤ (κ y).val
    rw [hκval hx, hκval hy]
    exact Nat.div_le_div_right ((S.orderIsoOfFin rfl).symm.monotone hxy)
  · intro i
    let remainder (x : ℝ) : Fin t := if hx : x ∈ S then
      ⟨(rank ⟨x, hx⟩).val % t, Nat.mod_lt _ ht⟩ else ⟨0, ht⟩
    have hval {x : ℝ} (hx : x ∈ S) : (remainder x).val = (rank ⟨x, hx⟩).val % t := by
      simp only [remainder, dif_pos hx]
    refine (Finset.card_le_card_of_injOn remainder (t := Finset.univ) (by simp) ?_).trans_eq (by simp)
    intro x hx y hy hxy
    obtain ⟨hxS, hxi⟩ := Finset.mem_filter.mp (show x ∈ S.filter (fun x => κ x = i) from hx)
    obtain ⟨hyS, hyi⟩ := Finset.mem_filter.mp (show y ∈ S.filter (fun x => κ x = i) from hy)
    have hdiv := congrArg Fin.val (hxi.trans hyi.symm)
    rw [hκval hxS, hκval hyS] at hdiv
    have hmod := congrArg Fin.val hxy
    rw [hval hxS, hval hyS] at hmod
    have hi : rank ⟨x, hxS⟩ = rank ⟨y, hyS⟩ := by
      apply Fin.ext
      rw [← Nat.mod_add_div (rank ⟨x, hxS⟩).val t, ← Nat.mod_add_div (rank ⟨y, hyS⟩).val t, hdiv, hmod]
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective hi)
private theorem p556 {α β : Type*} (n t D k m : ℕ) (ht : 0 < t) (hD : 1 ≤ D)
    (S : Finset ℝ) (P : Finset α) (Γ : Finset β) (xy : α → ℝ × ℝ) (R : α → β → Prop)
    (hS : S.card ≤ n) (hP : ∀ p ∈ P, (xy p).1 ∈ S ∧ (xy p).2 ∈ S)
    (hxy : Set.InjOn xy (P : Set α))
    (hsupport : ∀ g ∈ Γ, ∃ F : RPoly, F ≠ 0 ∧ F.totalDegree ≤ D ∧
      ∀ p ∈ P, R p g → eval ![(xy p).1, (xy p).2] F = 0)
    (hcommon : ∀ T ⊆ P, k < T.card → (Γ.filter (fun g => ∀ p ∈ T, R p g)).card ≤ m) :
    ((P ×ˢ Γ).filter (fun pg => R pg.1 pg.2)).card ≤
      Γ.card * (k * (30 * D ^ 2 * (n / t + 1))) + (n / t + 1) ^ 2 * (t ^ 2 * (m * 2 ^ (t ^ 2))) := by
  obtain ⟨κ, hκ, hcap⟩ := p590 S hS ht
  let b := n / t + 1
  let cell (p : α) := (κ (xy p).1, κ (xy p).2)
  have hbucket (i : Fin b × Fin b) : (P.filter (fun p => cell p = i)).card ≤ t ^ 2 := by
    refine (Finset.card_le_card_of_injOn xy (t := (S.filter (fun x => κ x = i.1)) ×ˢ
      (S.filter (fun y => κ y = i.2))) ?_ (hxy.mono (Finset.coe_subset.mpr (Finset.filter_subset ..)))).trans ?_
    · intro p hp
      obtain ⟨hpP, hpi⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hP _ hpP).1, congrArg Prod.fst hpi⟩,
        Finset.mem_filter.mpr ⟨(hP _ hpP).2, congrArg Prod.snd hpi⟩⟩
    · rw [Finset.card_product, pow_two]
      exact Nat.mul_le_mul (hcap i.1) (hcap i.2)
  have hoccupied (g : β) (hg : g ∈ Γ) :
      ((P.filter (fun p => R p g)).image cell).card ≤ 30 * D ^ 2 * b := by
    obtain ⟨F, hF, hFd, hcover⟩ := hsupport g hg
    have h := OMA.Erdos101A8.H3_proved D b hD (Nat.succ_pos _) S κ hκ F hF hFd
    apply (Finset.card_le_card ?_).trans h
    intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hpP, hp0⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨xy p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hP p hpP),
      hcover p hpP hp0⟩, rfl⟩
  have h := p480 P Γ cell R k m (t ^ 2) (30 * D ^ 2 * b) hbucket hoccupied hcommon
  simpa only [Fintype.card_prod, Fintype.card_fin, ← pow_two, b] using h
theorem p582 (D k m : ℕ) (hD : 1 ≤ D) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {α β : Type} (S : Finset ℝ) (P : Finset α) (Γ : Finset β)
      (xy : α → ℝ × ℝ) (R : α → β → Prop),
      S.card ≤ n → Γ.card ≤ n ^ 2 → (∀ p ∈ P, (xy p).1 ∈ S ∧ (xy p).2 ∈ S) →
      Set.InjOn xy (P : Set α) →
      (∀ g ∈ Γ, ∃ F : RPoly, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        ∀ p ∈ P, R p g → eval ![(xy p).1, (xy p).2] F = 0) →
      (∀ T ⊆ P, k < T.card → (Γ.filter (fun g => ∀ p ∈ T, R p g)).card ≤ m) →
      (((P ×ˢ Γ).filter (fun pg => R pg.1 pg.2)).card : ℝ) ≤ ε * (n : ℝ) ^ 3 := by
  classical
  let c : ℕ := k * (30 * D ^ 2)
  obtain ⟨t₀, ht₀⟩ := exists_nat_ge (2 * (c : ℝ) / ε)
  let t := max 2 t₀
  have ht : 0 < t := (by decide : 0 < 2).trans_le (le_max_left ..)
  let heavy : ℕ := t ^ 2 * (m * 2 ^ (t ^ 2))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * ((c : ℝ) + heavy) / ε)
  refine ⟨max 1 N₀, ?_⟩
  intro n hn α β S P Γ xy R hS hΓ hP hxy hsupport hcommon
  have hn1 : 1 ≤ n := (le_max_left ..).trans hn
  let b := n / t + 1
  have hb : b ≤ n := by
    have hh : n / t < n := Nat.div_lt_self (by omega) ((by decide : 1 < 2).trans_le (le_max_left ..))
    exact Nat.succ_le_of_lt hh
  have hb' : (b : ℝ) ≤ (n : ℝ) / t + 1 := by
    rw [show (b : ℝ) = (n / t : ℕ) + 1 by simp [b]]
    have hcast : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / t := Nat.cast_div_le
    gcongr
  have hcn : (c : ℝ) / t ≤ ε / 2 := by
    have hlt : (0 : ℝ) < t := by exact_mod_cast ht
    apply (div_le_iff₀ hlt).mpr
    have hl : (t₀ : ℝ) ≤ t := by exact_mod_cast le_max_right 2 t₀
    have hh := (div_le_iff₀ hε).mp (ht₀.trans hl)
    calc
      (c : ℝ) ≤ ((t : ℝ) * ε) / 2 := (le_div_iff₀ (by norm_num)).2 (by rwa [mul_comm _ (2 : ℝ)])
      _ = ε / 2 * t := by ring
  have hsmall : (c : ℝ) + heavy ≤ ε / 2 * n := by
    have hl : (N₀ : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N₀).trans hn
    have hh := (div_le_iff₀ hε).mp (hN₀.trans hl)
    calc
      (c : ℝ) + heavy ≤ ((n : ℝ) * ε) / 2 := (le_div_iff₀ (by norm_num)).2 (by rwa [mul_comm _ (2 : ℝ)])
      _ = ε / 2 * n := by ring
  have hi := p556 n t D k m ht hD S P Γ xy R hS hP hxy hsupport hcommon
  have hin : ((P ×ˢ Γ).filter (fun pg => R pg.1 pg.2)).card ≤
      n ^ 2 * (c * b) + n ^ 2 * heavy := by
    apply hi.trans
    simp only [c, b, heavy, mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hΓ) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2))
  calc
    _ ≤ (n : ℝ) ^ 2 * ((c : ℝ) * b) + (n : ℝ) ^ 2 * (heavy : ℝ) := by exact_mod_cast hin
    _ ≤ (n : ℝ) ^ 2 * ((c : ℝ) * ((n : ℝ) / t + 1)) + (n : ℝ) ^ 2 * (heavy : ℝ) := by
      gcongr
    _ = (c : ℝ) / t * (n : ℝ) ^ 3 + ((c : ℝ) + heavy) * (n : ℝ) ^ 2 := by ring
    _ ≤ (ε / 2) * (n : ℝ) ^ 3 + (ε / 2 * n) * (n : ℝ) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hcn (by positivity)) (mul_le_mul_of_nonneg_right hsmall (by positivity))
    _ = _ := by ring
theorem p452 : H3OnGrid := by
  intro ε hε
  obtain ⟨N, hN⟩ := p582 108 11664 1 (by decide) ε hε
  refine ⟨N, ?_⟩
  intro n hn S P Γ hS hP _ hΓ hgΓ hpair
  let xy (p : ℝ²) := (p 0, p 1)
  let R := turnZero
  refine hN n hn S P Γ xy R hS hΓ hP ?_ ?_ ?_
  · intro p _ q _ h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · intro g hg
    obtain ⟨F, hF, hd, hc⟩ := H3Campaign.T08.p355 g (hgΓ g hg).1
    refine ⟨F, hF, hd.trans (hgΓ g hg).2, fun p _ hp => hc (xy p) ?_⟩
    change eval ![((xy p).1 : ℂ), ((xy p).2 : ℂ)] g = 0
    have hcoords : ![(p 0 : ℂ), (p 1 : ℂ)] = lift p := by
      funext j
      fin_cases j <;> rfl
    simpa only [xy, hcoords] using hp
  · intro T _ ht
    by_contra! h
    obtain ⟨g, f, hg, hf, hgf⟩ := Finset.one_lt_card_iff.mp h
    obtain ⟨hgΓ, hgT⟩ := Finset.mem_filter.mp hg
    obtain ⟨hfΓ, hfT⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfin, hcard⟩ := hpair g hgΓ f hfΓ hgf
    have hsub : (T : Set ℝ²) ⊆ {p : ℝ² | turnZero p g ∧ turnZero p f} := by
      intro p hp
      exact ⟨hgT p hp, hfT p hp⟩
    have hbound : T.card ≤ 11664 := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub hfin).trans hcard
    omega
end A5Round2
end
section
namespace A5DoubleGridSplit
open EuclideanGeometry MvPolynomial
open scoped Classical
abbrev H3 : Prop := A5Round2.H3OnGrid
abbrev H4 : Prop := A5Split.H4
private theorem p758 {W : Finset ℝ²}
    (hW : NoFive W) (a b : ℝ²) :
    (W.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := A5Round2.p162 hW a b
theorem p729 {W X : Finset ℝ²} {y e : ℝ²}
    (hW : NoFive W) (hy : y ∈ W) (he : e ∈ W) (hye : y ≠ e)
    (hX : ∀ x ∈ X, x ∈ W ∧ x ≠ y ∧ x ≠ e ∧ y ∈ line[ℝ, x, e]) : X.card ≤ 2 := by
  have hnoty : y ∉ X := fun h => (hX y h).2.1 rfl
  have hnote : e ∉ X := fun h => (hX e h).2.2.1 rfl
  have hs : insert y (insert e X) ⊆ W.filter (fun x => x ∈ line[ℝ, y, e]) := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact Finset.mem_filter.mpr ⟨hy, left_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr ⟨he, right_mem_affineSpan_pair ℝ _ _⟩
    · obtain ⟨hxW, _, _, hline⟩ := hX x hx
      apply Finset.mem_filter.mpr
      refine ⟨hxW, ?_⟩
      rw [affineSpan_pair_eq_of_left_mem_of_ne hline hye]
      exact left_mem_affineSpan_pair ℝ x e
  have hcap := (Finset.card_le_card hs).trans (p758 hW y e)
  rw [Finset.card_insert_of_notMem (by simp [hye, hnoty]),
    Finset.card_insert_of_notMem hnote] at hcap
  omega
theorem p699 {A E : Finset ℝ²}
    {adj : ℝ² → Finset ℝ²} {tag : ℝ² → ℝ² → ℝ²}
    (hEdge : ∀ y ∈ A, ∀ x ∈ adj y, tag y x ∈ E ∧ x ≠ y ∧ y ∈ line[ℝ, x, tag y x] ∧
      ∀ f ∈ E, f ∈ line[ℝ, x, tag y x] → f = tag y x)
    {x y z u : ℝ²} (hy : y ∈ A) (hu : u ∈ A)
    (hxy : x ∈ adj y) (hzy : z ∈ adj y) (hxu : x ∈ adj u) (hzu : z ∈ adj u)
    (he : tag y x = tag u x) (hf : tag y z = tag u z)
    (hef : tag y x ≠ tag y z) : y = u := by
  by_contra hne
  have h₁ := (hEdge y hy x hxy).2.2.1
  have h₂ := (hEdge u hu x hxu).2.2.1
  have h₃ := (hEdge y hy z hzy).2.2.1
  have h₄ := (hEdge u hu z hzu).2.2.1
  rw [← he] at h₂
  rw [← hf] at h₄
  have hline := (affineSpan_pair_eq_of_mem_of_mem_of_ne h₁ h₂ hne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne h₃ h₄ hne)
  have ht : tag y z ∈ line[ℝ, x, tag y x] :=
    hline ▸ right_mem_affineSpan_pair ℝ z (tag y z)
  exact hef ((hEdge y hy x hxy).2.2.2 _ (hEdge y hy z hzy).1 ht).symm
theorem p795 {ε n K a b i D B : ℝ}
    (hε : 0 < ε) (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hi₀ : 0 ≤ i)
    (hAn : a ≤ n) (hbadR : b ≤ K * n) (hBedge : B ≤ K * n + D)
    (hcR : D ^ 2 ≤ a * (4 * (a * b) + (A5Split.turnCap : ℝ) * i))
    (hlarge : max (2 * K / ε) (32 * K / ε ^ 2) ≤ n)
    (hi : i ≤ ε ^ 2 / 3429216 * n ^ 3) : B ≤ ε * n ^ 2 := by
  have hloss : K ≤ ε / 2 * n := by
    have h := (div_le_iff₀ hε).mp ((le_max_left ..).trans hlarge)
    linarith only [h, mul_comm n ε]
  have hbadsmall : 4 * K ≤ ε ^ 2 / 8 * n := by
    have h := (div_le_iff₀ (pow_pos hε 2)).mp ((le_max_right ..).trans hlarge)
    linarith only [h, mul_comm n (ε ^ 2)]
  have hbadcount : a * b ≤ K * n ^ 2 := by
    calc
      _ ≤ n * (K * n) := mul_le_mul hAn hbadR hb hn
      _ = _ := by ring
  have hbadcount' : 4 * (a * b) ≤ ε ^ 2 / 8 * n ^ 3 := by
    calc
      _ ≤ 4 * (K * n ^ 2) := mul_le_mul_of_nonneg_left hbadcount (by norm_num)
      _ = (4 * K) * n ^ 2 := by ring
      _ ≤ (ε ^ 2 / 8 * n) * n ^ 2 := mul_le_mul_of_nonneg_right hbadsmall (sq_nonneg n)
      _ = _ := by ring
  have hinside : 4 * (a * b) + (A5Split.turnCap : ℝ) * i ≤ ε ^ 2 / 4 * n ^ 3 := by
    norm_num [A5Split.turnCap]
    linarith only [hbadcount', hi]
  have hDsq : D ^ 2 ≤ (ε / 2 * n ^ 2) ^ 2 := by
    calc
      _ ≤ a * (4 * (a * b) + (A5Split.turnCap : ℝ) * i) := hcR
      _ ≤ n * (ε ^ 2 / 4 * n ^ 3) := mul_le_mul hAn hinside (by positivity) hn
      _ = _ := by ring
  have hDle : D ≤ ε / 2 * n ^ 2 :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hDsq
  have hlin := mul_le_mul_of_nonneg_right hloss hn
  linarith only [hBedge, hDle, hlin, show (ε / 2 * n) * n = ε / 2 * n ^ 2 by ring]
def p207 (K : ℕ) (W : Finset ℝ²) (B : Finset A5Round2.RLine) : Prop :=
  ∃ (A E : Finset ℝ²) (adj : ℝ² → Finset ℝ²) (tag : ℝ² → ℝ² → ℝ²)
    (bad : Finset (ℝ² × ℝ²)) (Γ : Finset A5Round2.CPoly)
    (curve : ℝ² × ℝ² → A5Round2.CPoly) (π : ℝ² × ℝ² → ℝ²) (S : Finset ℝ),
    A ⊆ W ∧ E ⊆ W ∧ Disjoint A E ∧ bad.card ≤ K * W.card ∧
    B.card ≤ K * W.card + ∑ y ∈ A, (adj y).card ∧
    (∀ y ∈ A, adj y ⊆ A) ∧
    (∀ y ∈ A, ∀ x ∈ adj y, tag y x ∈ E ∧ x ≠ y ∧ y ∈ line[ℝ, x, tag y x] ∧
      ∀ f ∈ E, f ∈ line[ℝ, x, tag y x] → f = tag y x) ∧
    (∀ ef ∈ E.product E, ef ∉ bad → ef.1 ≠ ef.2 ∧ curve ef ∈ Γ) ∧
    (∀ F, ((E.product E).filter (fun ef => ef ∉ bad ∧ curve ef = F)).card ≤ A5Split.turnCap) ∧
    Γ.card ≤ W.card ^ 2 ∧
    (∀ g ∈ Γ, g ≠ 0 ∧ g.totalDegree ≤ 108) ∧
    (∀ g ∈ Γ, ∀ h ∈ Γ, g ≠ h →
      let S : Set ℝ² := {p | A5Round2.turnZero p g ∧ A5Round2.turnZero p h}
      S.Finite ∧ S.ncard ≤ 11664) ∧
    ((A.product A : Finset (ℝ² × ℝ²)) : Set (ℝ² × ℝ²)).InjOn π ∧
    S.card ≤ W.card ∧
    (∀ a ∈ A.product A, (π a) 0 ∈ S ∧ (π a) 1 ∈ S) ∧
    let walks := A.sigma (fun y => (adj y).product (adj y))
    let centers := fun w : Σ _ : ℝ², ℝ² × ℝ² => (tag w.1 w.2.1, tag w.1 w.2.2)
    ∀ w ∈ walks, centers w ∉ bad → A5Round2.turnZero (π w.2) (curve (centers w))
theorem p527 (K : ℕ) (h₃ : H3) (h₄ : H4)
    (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ,
    ∀ (W : Finset ℝ²), N ≤ W.card → NoFive W →
    ∀ (B : Finset A5Round2.RLine), p207 K W B →
      (B.card : ℝ) ≤ ε * (W.card : ℝ) ^ 2 := by
  classical
  obtain ⟨Ninc, hInc⟩ := h₃ (ε ^ 2 / 3429216) (by positivity)
  obtain ⟨Nloss, hNloss⟩ := exists_nat_ge (max (2 * K / ε : ℝ) (32 * K / ε ^ 2 : ℝ))
  refine ⟨max 1 (max Ninc Nloss), ?_⟩
  intro W hN hW B data
  have hNinc : Ninc ≤ W.card := le_trans (le_trans (le_max_left ..) (le_max_right ..)) hN
  have hNloss' : Nloss ≤ W.card := le_trans (le_trans (le_max_right ..) (le_max_right ..)) hN
  obtain ⟨A, E, adj, tag, bad, Γ, curve, π, S, hA, hE, hdisj, hbad, hedges, hadj, hedge, hgood, hcount,
    hΓ, hpoly, hpair, hπ, hS, hgrid, hvanish⟩ := data
  let P := (A.product A).image π
  let I := (P.product Γ).filter (fun pg => A5Round2.turnZero pg.1 pg.2)
  let walks := A.sigma (fun y => (adj y).product (adj y))
  let centers := fun w : Σ _ : ℝ², ℝ² × ℝ² => (tag w.1 w.2.1, tag w.1 w.2.2)
  let badKey := fun w : Σ _ : ℝ², ℝ² × ℝ² => (w.1, centers w)
  let goodKey := fun w : Σ _ : ℝ², ℝ² × ℝ² => (π w.2, curve (centers w))
  let wb := walks.filter (fun w => centers w ∈ bad)
  let wg := walks.filter (fun w => centers w ∉ bad)
  have hw (w : Σ _ : ℝ², ℝ² × ℝ²) (hw : w ∈ walks) :
      w.1 ∈ A ∧ w.2.1 ∈ adj w.1 ∧ w.2.2 ∈ adj w.1 := by
    obtain ⟨hy, hpair⟩ := Finset.mem_sigma.mp hw
    exact ⟨hy, Finset.mem_product.mp hpair⟩
  have hends (w : Σ _ : ℝ², ℝ² × ℝ²) (hm : w ∈ walks) : w.2 ∈ A.product A := by
    obtain ⟨hy, hx, hz⟩ := hw w hm
    exact Finset.mem_product.mpr ⟨hadj w.1 hy hx, hadj w.1 hy hz⟩
  have hcenters (w : Σ _ : ℝ², ℝ² × ℝ²) (hm : w ∈ walks) : centers w ∈ E.product E := by
    obtain ⟨hy, hx, hz⟩ := hw w hm
    exact Finset.mem_product.mpr ⟨(hedge w.1 hy _ hx).1, (hedge w.1 hy _ hz).1⟩
  have htag : ∀ y ∈ A, ∀ e ∈ E, ((adj y).filter (fun x => tag y x = e)).card ≤ 2 := by
    intro y hy e he
    have hne (a : ℝ²) (ha : a ∈ A) : a ≠ e :=
      fun h => Finset.disjoint_left.mp hdisj ha (h ▸ he)
    refine p729 hW (hA hy) (hE he) (hne y hy) ?_
    intro x hx
    obtain ⟨hxy, htag⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hne', hline, _⟩ := hedge y hy x hxy
    exact ⟨hA (hadj y hy hxy), hne', hne x (hadj y hy hxy), htag ▸ hline⟩
  have hbm : ∀ w ∈ wb, badKey w ∈ A.product bad := by
    intro w hmem
    obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hmem
    exact Finset.mem_product.mpr ⟨(hw w hm).1, hb⟩
  have hgm : ∀ w ∈ wg, goodKey w ∈ I := by
    intro w hmem
    obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hmem
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem π (hends w hm), (hgood _ (hcenters w hm) hb).2⟩, ?_⟩
    exact hvanish w hm hb
  have hbf : ∀ k ∈ A.product bad, (wb.filter (fun w => badKey w = k)).card ≤ 4 := by
    intro k hk
    let X := (adj k.1).filter (fun x => tag k.1 x = k.2.1)
    let Z := (adj k.1).filter (fun z => tag k.1 z = k.2.2)
    by_cases he : k.2 ∈ E.product E
    · have hinj : (wb.filter (fun w => badKey w = k)).card ≤ (X.product Z).card := by
        apply Finset.card_le_card_of_injOn (fun w => w.2)
        · intro w hmem
          obtain ⟨hwb, hkey⟩ := Finset.mem_filter.mp hmem
          obtain ⟨_, hx, hz⟩ := hw w (Finset.mem_filter.mp hwb).1
          have hm : w.1 = k.1 := congrArg Prod.fst hkey
          have hctr : centers w = k.2 := congrArg Prod.snd hkey
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨hm ▸ hx, hm ▸ congrArg Prod.fst hctr⟩, Finset.mem_filter.mpr
            ⟨hm ▸ hz, hm ▸ congrArg Prod.snd hctr⟩⟩
        · intro w hw' v hv' heq
          have hwk : w.1 = k.1 := congrArg Prod.fst (Finset.mem_filter.mp hw').2
          have hvk : v.1 = k.1 := congrArg Prod.fst (Finset.mem_filter.mp hv').2
          cases w
          cases v
          congr
          exact hwk.trans hvk.symm
      have hx := htag k.1 (Finset.mem_product.mp hk).1 k.2.1 (Finset.mem_product.mp he).1
      have hz := htag k.1 (Finset.mem_product.mp hk).1 k.2.2 (Finset.mem_product.mp he).2
      exact hinj.trans ((Finset.card_product X Z).trans_le (Nat.mul_le_mul hx hz))
    · have hempty : wb.filter (fun w => badKey w = k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hmem
        obtain ⟨hwb, hkey⟩ := Finset.mem_filter.mp hmem
        exact he (congrArg Prod.snd hkey ▸ hcenters w (Finset.mem_filter.mp hwb).1)
      simp [hempty]
  have hgf : ∀ i ∈ I, (wg.filter (fun w => goodKey w = i)).card ≤ A5Split.turnCap := by
    intro i _
    refine (Finset.card_le_card_of_injOn centers (t :=
      (E.product E).filter (fun ef => ef ∉ bad ∧ curve ef = i.2)) ?_ ?_).trans ?_
    · intro w hmem
      obtain ⟨hgoodmem, hkey⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hm, hnb⟩ := Finset.mem_filter.mp hgoodmem
      exact Finset.mem_filter.mpr ⟨hcenters w hm, hnb, congrArg Prod.snd hkey⟩
    · intro w hw' v hv' heq
      obtain ⟨hwm, hwk⟩ := Finset.mem_filter.mp hw'
      obtain ⟨hvm, hvk⟩ := Finset.mem_filter.mp hv'
      have hept := hπ (hends w (Finset.mem_filter.mp hwm).1)
        (hends v (Finset.mem_filter.mp hvm).1) (congrArg Prod.fst (hwk.trans hvk.symm))
      obtain ⟨hww, hgoodw⟩ := Finset.mem_filter.mp hwm
      obtain ⟨hvw, _⟩ := Finset.mem_filter.mp hvm
      obtain ⟨hy, hxy, hzy⟩ := hw w hww
      obtain ⟨hu, hxu, hzu⟩ := hw v hvw
      have hx : w.2.1 = v.2.1 := congrArg Prod.fst hept
      have hz : w.2.2 = v.2.2 := congrArg Prod.snd hept
      have he : tag w.1 w.2.1 = tag v.1 w.2.1 :=
        (congrArg Prod.fst heq).trans (congrArg (tag v.1) hx.symm)
      have hf : tag w.1 w.2.2 = tag v.1 w.2.2 :=
        (congrArg Prod.snd heq).trans (congrArg (tag v.1) hz.symm)
      have hyu : w.1 = v.1 := p699 hedge hy hu hxy hzy
        (hx ▸ hxu) (hz ▸ hzu) he hf (hgood _ (hcenters w hww) hgoodw).1
      cases w
      cases v
      congr
    · exact hcount i.2
  have hc := h₄ A adj (A.product bad) I (fun w => centers w ∈ bad) badKey goodKey hbm hgm hbf hgf
  have hAcard := Finset.card_le_card hA
  have hPcard : P.card ≤ W.card ^ 2 := by
    calc
      P.card ≤ (A.product A).card := Finset.card_image_le
      _ = A.card ^ 2 := (Finset.card_product A A).trans (pow_two _).symm
      _ ≤ W.card ^ 2 := Nat.pow_le_pow_left hAcard _
  have hi : (I.card : ℝ) ≤ ε ^ 2 / 3429216 * (W.card : ℝ) ^ 3 :=
    hInc W.card hNinc S P Γ hS (by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact hgrid a ha) hPcard hΓ hpoly hpair
  let n : ℝ := W.card
  let D : ℝ := ∑ y ∈ A, ((adj y).card : ℝ)
  have hAn : (A.card : ℝ) ≤ n := by
    dsimp only [n]
    exact_mod_cast hAcard
  have hbadR : (bad.card : ℝ) ≤ K * n := by
    dsimp only [n]
    exact_mod_cast hbad
  have hBedge : (B.card : ℝ) ≤ K * n + D := by
    dsimp only [n, D]
    exact_mod_cast hedges
  have hcR : D ^ 2 ≤ (A.card : ℝ) * (4 * ((A.card : ℝ) * bad.card) + (A5Split.turnCap : ℝ) * I.card) := by
    have hh : (A.product bad).card = A.card * bad.card := Finset.card_product A bad
    rw [hh] at hc
    dsimp only [D]
    exact_mod_cast hc
  have hlarge : max (2 * K / ε : ℝ) (32 * K / ε ^ 2 : ℝ) ≤ n := by
    apply hNloss.trans
    dsimp only [n]
    exact_mod_cast hNloss'
  exact p795 hε (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hAn hbadR hBedge hcR hlarge hi
end A5DoubleGridSplit
end
section
namespace A5Split
open scoped Classical
theorem proveH4 : H4 := by
  classical
  intro α β γ _ _ V adj bad inc exceptional _ badKey goodKey walks wb wg hb hg hbcap hgcap
  have hbc : wb.card ≤ 4 * bad.card :=
    Finset.card_le_mul_card_image_of_maps_to hb 4 hbcap
  have hgc : wg.card ≤ turnCap * inc.card :=
    Finset.card_le_mul_card_image_of_maps_to hg turnCap hgcap
  have hpartition : wb.card + wg.card = walks.card :=
    Finset.card_filter_add_card_filter_not ..
  have hwalkCount : walks.card = ∑ y ∈ V, (adj y).card ^ 2 := by
    simp [walks, Finset.card_sigma, pow_two]
  have hcs : (∑ y ∈ V, (adj y).card) ^ 2 ≤ V.card * walks.card := by
    simpa [hwalkCount] using
      (Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℕ)) (fun y => (adj y).card))
  exact hcs.trans (Nat.mul_le_mul_left V.card (hpartition ▸ Nat.add_le_add hbc hgc))
end A5Split
end
section
namespace A5Round3
open A5Round2 EuclideanGeometry Finset MvPolynomial
open scoped Affine Classical
def p289 (K : ℕ) (W : Finset ℝ²) (G : RPoly) : Prop :=
  ∃ (E : Finset ℝ²) (bad : Finset (ℝ² × ℝ²)),
    E ⊆ offCurve W G ∧ (offCurve W G \ E).card ≤ K ∧ bad.card ≤ K * W.card ∧
    ∀ v ∈ E ×ˢ E, v ∉ bad →
      p284 (MvPolynomial.map Complex.ofRealHom G) (lift v.1) (lift v.2)
private theorem p371 {W : Finset ℝ²} {G : RPoly} {x y e : ℝ²}
    (hye : y ≠ e) (hy : y ∈ line[ℝ, x, e])
    (h3 : (W.filter (fun p => p ∈ line[ℝ, x, e] ∧ eval p G = 0)).card = 3) :
    lift x ∈ line[ℂ, lift y, lift e] ∧
      ∃ S : Finset CPoint, 3 ≤ S.card ∧
        ∀ r ∈ S, r ∈ line[ℂ, lift y, lift e] ∧ eval r (MvPolynomial.map Complex.ofRealHom G) = 0 := by
  have hjoin : line[ℂ, lift y, lift e] = line[ℂ, lift x, lift e] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (p188 hy)
      (right_mem_affineSpan_pair ..) (p39.ne hye)
  let T := W.filter (fun p => p ∈ line[ℝ, x, e] ∧ eval p G = 0)
  refine ⟨hjoin.symm ▸ left_mem_affineSpan_pair .., T.image lift, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ p39, h3]
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, hline, hg⟩ := Finset.mem_filter.mp hp
    exact ⟨hjoin.symm ▸ p188 hline, by rw [p101, hg, Complex.ofReal_zero]⟩
set_option maxHeartbeats 1400000 in
theorem p753 {K : ℕ}
    (W : Finset ℝ²) (hW : NoFive W)
    (G : RPoly) (hGd : G.totalDegree = 3) (hGi : Irreducible (MvPolynomial.map Complex.ofRealHom G))
    (B : Finset RLine)
    (hB : ∀ L ∈ B, Seeded W G L)
    (screen : p289 K W G) : A5DoubleGridSplit.p207 (K + 65) W B := by
  classical
  let g := MvPolynomial.map Complex.ofRealHom G
  have hd : g.totalDegree = 3 := (p66 G).trans hGd
  obtain ⟨E, badC, hE, hdel, hbadC, hclass⟩ := screen
  let kept := B.filter (fun L => ∃ e ∈ E, e ∈ L)
  obtain ⟨adj, tag, hA, hEW, hdisj, hcount, hadj, hedge⟩ := p626 W G kept E hE (by
    intro L hL
    obtain ⟨hLB, hLe⟩ := Finset.mem_filter.mp hL
    exact ⟨(hB L hLB).1, (hB L hLB).2, hLe⟩)
  let A := onCurve W G
  have hon (x : ℝ²) (hx : x ∈ A) : eval x G = 0 := (Finset.mem_filter.mp hx).2
  have hext (e : ℝ²) (he : e ∈ E) : eval e G ≠ 0 := by
    obtain ⟨heW, heA⟩ := Finset.mem_sdiff.mp (hE he)
    intro hz
    exact heA (Finset.mem_filter.mpr ⟨heW, hz⟩)
  have hext' (e : ℝ²) (he : e ∈ E) : eval (lift e) g ≠ 0 := by
    rw [show g = MvPolynomial.map Complex.ofRealHom G from rfl, p101, ne_eq, Complex.ofReal_eq_zero]
    exact hext e he
  have hon' (x : ℝ²) (hx : x ∈ A) : eval (lift x) g = 0 := by
    rw [show g = MvPolynomial.map Complex.ofRealHom G from rfl, p101, hon x hx, Complex.ofReal_zero]
  obtain ⟨badT, _, hbadT, _, htrans⟩ := p635 hW hEW hGi hd hext'
  let bad := badC ∪ badT
  let V := (E ×ˢ E) \ bad
  have hbad : bad.card ≤ (K + 65) * W.card := by
    rw [Nat.add_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add hbadC hbadT)
  have hret (v : ℝ² × ℝ²) (hv : v ∈ V) := Finset.mem_sdiff.mp hv
  have hgood (v : ℝ² × ℝ²) (hv : v ∈ V) := htrans v (hret v hv).1
    (fun h => (hret v hv).2 (Finset.mem_union_right _ h))
  have hcenters (v : ℝ² × ℝ²) (hv : v ∈ V) := Finset.mem_product.mp (hret v hv).1
  obtain ⟨s, Γ, curve, hπ, hΓ, huv, hcap, hpoly, hpair, hvanishes⟩ :=
    p614 G hGd hGi A V hW
      ((Finset.sdiff_subset ..).trans (Finset.product_subset_product hEW hEW)) (by
      intro v hv
      exact ⟨(hgood v hv).1, hext _ (hcenters v hv).1, hext _ (hcenters v hv).2,
        hclass v (hret v hv).1 (fun h => (hret v hv).2 (Finset.mem_union_left _ h))⟩)
      (fun v hv => (hgood v hv).2)
  have hsize : Γ.card ≤ W.card ^ 2 := by
    refine hΓ.trans ((Finset.card_le_card (Finset.sdiff_subset ..)).trans ?_)
    rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul (Finset.card_le_card hEW) (Finset.card_le_card hEW)
  have hlineCount : B.card ≤ (K + 65) * W.card + ∑ y ∈ A, (adj y).card := by
    apply (p482 E hB).trans
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hdel.trans (Nat.le_add_right ..))) hcount
  let S := A.image (abscissa s)
  have hS : S.card ≤ W.card := Finset.card_image_le.trans (Finset.card_le_card hA)
  refine ⟨A, E, adj, tag, bad, Γ, curve, p192 s s, S, hA, hEW, hdisj, hbad,
    hlineCount, hadj, ?_, ?_, ?_, hsize, ?_, ?_, hπ, hS, ?_, ?_⟩
  · intro y hy x hx
    obtain ⟨he, hne, hyL, huniq, _⟩ := hedge y hy x hx
    exact ⟨he, hne, hyL, huniq⟩
  · intro v hv hb
    have hmem : v ∈ V := Finset.mem_sdiff.mpr ⟨hv, hb⟩
    exact ⟨(hgood v hmem).1, huv v hmem⟩
  · intro F
    refine (Finset.card_le_card ?_).trans (hcap F)
    intro v hv
    obtain ⟨he, hb, heq⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, hb⟩, heq⟩
  · intro F hF
    exact ⟨(hpoly F hF).1, (hpoly F hF).2.trans (by decide)⟩
  · intro F hF P hP hne
    obtain ⟨hfin, hcap⟩ := hpair F hF P hP hne
    exact ⟨hfin, hcap.trans (by decide)⟩
  · intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    exact ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
  · intro walks centers w hw hb
    obtain ⟨hy, hp⟩ := Finset.mem_sigma.mp hw
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp hp
    let x := w.2.1
    let y := w.1
    let z := w.2.2
    let e := tag y x
    let f := tag y z
    obtain ⟨he, hxy, hyL, _, hseedE⟩ := hedge y hy x hx
    obtain ⟨hf, hzy, hzL, _, hseedF⟩ := hedge y hy z hz
    have hno {c : ℝ²} (hc : c ∈ E) : y ≠ c := fun h =>
      Finset.disjoint_left.mp hdisj hy (h.symm ▸ hc : y ∈ E)
    obtain ⟨hxe, U, hU, hUe⟩ := p371 (G := G) (hno he) hyL
      (hB _ (Finset.mem_filter.mp hseedE).1).2
    obtain ⟨hzf, T, hT, hTf⟩ := p371 (G := G) (hno hf) hzL
      (hB _ (Finset.mem_filter.mp hseedF).1).2
    have hturn := p372 hd.le (hext' e he) (hext' f hf)
      (hon' x (hadj y hy hx)) (hon' y hy) (hon' z (hadj y hy hz))
      (p39.ne hxy) (p39.ne hzy) hxe hzf U T hU hT hUe hTf
    exact hvanishes (e, f) (Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨he, hf⟩, hb⟩) (x, z) hturn
end A5Round3
end
section
namespace A5Round3
open A5Round2 MvPolynomial
open scoped Classical
theorem p411 (p : CPoly) (y : CPoint) :
    ∃ a b : CPoly, p = C (eval y p) + (X 0 - C (y 0)) * a + (X 1 - C (y 1)) * b := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a₁, b₁, hp⟩ := hp
    obtain ⟨a₂, b₂, hq⟩ := hq
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    obtain ⟨a, b, hp⟩ := hp
    fin_cases i
    · refine ⟨a * X 0 + C (eval y p), b * X 0, ?_⟩
      change p * X 0 = C (eval y (p * X 0)) + (X 0 - C (y 0)) * (a * X 0 + C (eval y p)) +
        (X 1 - C (y 1)) * (b * X 0)
      simp only [map_mul, eval_X]
      linear_combination X 0 * hp
    · refine ⟨a * X 1, b * X 1 + C (eval y p), ?_⟩
      change p * X 1 = C (eval y (p * X 1)) + (X 0 - C (y 0)) * (a * X 1) +
        (X 1 - C (y 1)) * (b * X 1 + C (eval y p))
      simp only [map_mul, eval_X]
      linear_combination X 1 * hp
noncomputable abbrev p114 (g : CPoly) (y : CPoint) (hy : eval y g = 0) :
  Ideal (curveRing g) := RingHom.ker (p34 g y hy)
instance p810 (g : CPoly) (y : CPoint) (hy : eval y g = 0) :
  (p114 g y hy).IsPrime := RingHom.ker_isPrime (p34 g y hy)
noncomputable abbrev p272 (g : CPoly) (y : CPoint) (hy : eval y g = 0) :=
  Localization.AtPrime (p114 g y hy)
private noncomputable def p78 (g : CPoly) (y : CPoint) (i : Fin 2) : curveRing g :=
  p45 g (X i - C (y i))
private theorem p571 (g : CPoly) (y : CPoint) (hy : eval y g = 0) (p : CPoly) :
  p34 g y hy (p45 g p) = eval y p := rfl
private theorem p577 (g : CPoly) (y : CPoint) (hy : eval y g = 0) :
    p114 g y hy = Ideal.span ({p78 g y 0, p78 g y 1} :
      Set (curveRing g)) := by
  let a := p78 g y 0
  let b := p78 g y 1
  let Q := p45 g
  let J := Ideal.span ({a, b} : Set (curveRing g))
  change RingHom.ker (p34 g y hy) = J
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have he : eval y p = 0 := (RingHom.mem_ker.mp hx : p34 g y hy (Q p) = 0)
    obtain ⟨P, Q', hform⟩ := p411 p y
    have h : Q p = a * Q P + b * Q Q' := by
      have hh := congrArg Q hform
      simpa only [he, map_zero, map_add, map_mul, zero_add, a, b, p78] using hh
    rw [h]
    exact J.add_mem (J.mul_mem_right _ (Ideal.subset_span (by simp)))
      (J.mul_mem_right _ (Ideal.subset_span (by simp)))
  · apply Ideal.span_le.mpr
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;>
      simp [a, b, p78, RingHom.mem_ker, p571]
theorem p754 {g : CPoly} (y : CPoint) (hy : eval y g = 0)
    (i : Fin 2) (hi : eval y (pderiv i g) ≠ 0) :
    (IsLocalRing.maximalIdeal (p272 g y hy)).IsPrincipal := by
  let R := curveRing g
  let L := p272 g y hy
  let j := algebraMap R L
  let Q := p45 g
  let a := p78 g y 0
  let b := p78 g y 1
  obtain ⟨A, B, hform⟩ := p411 g y
  have hQ : Q g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hlin : j a * j (Q A) + j b * j (Q B) = 0 := by
    have h := congrArg (j.comp Q) hform
    simpa only [hQ, hy, map_zero, map_add, map_mul, zero_add, RingHom.comp_apply,
      a, b, p78] using h.symm
  have hmax : IsLocalRing.maximalIdeal L = Ideal.span ({j a, j b} : Set L) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    change Ideal.map j (p114 g y hy) = _
    rw [congrArg (Ideal.map j) (p577 g y hy), Ideal.map_span]
    rw [Set.image_pair]
  have hdA : eval y (pderiv 0 g) = eval y A := by
    conv_lhs => rw [hform]
    simp [pderiv_X]
  have hdB : eval y (pderiv 1 g) = eval y B := by
    conv_lhs => rw [hform]
    simp [pderiv_X]
  have hunit (P : CPoly) (hP : eval y P ≠ 0) : IsUnit (j (Q P)) := by
    apply IsLocalization.AtPrime.isUnit_to_map_iff L (p114 g y hy) _ |>.mpr
    exact fun h => hP (RingHom.mem_ker.mp h)
  have hrel {u v U V : L} (h : u * U + v * V = 0) (hV : IsUnit V) :
      v ∈ Ideal.span ({u} : Set L) := by
    let J := Ideal.span ({u} : Set L)
    have hmem : u ∈ J := Ideal.subset_span (by simp)
    have hu : Ideal.Quotient.mk J u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have hh := congrArg (Ideal.Quotient.mk J) h
    rw [map_add, map_mul, hu, zero_mul, zero_add, map_zero] at hh
    exact (J.mul_unit_mem_iff_mem hV).mp (Ideal.Quotient.eq_zero_iff_mem.mp hh)
  rw [hmax]
  fin_cases i
  · change eval y (pderiv 0 g) ≠ 0 at hi
    rw [hdA] at hi
    have hswap : j b * j (Q B) + j a * j (Q A) = 0 := by rwa [add_comm]
    have ha := hrel hswap (hunit A hi)
    refine ⟨j b, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))⟩
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact ha
    · exact Ideal.subset_span (by simp)
  · change eval y (pderiv 1 g) ≠ 0 at hi
    rw [hdB] at hi
    have hb := hrel hlin (hunit B hi)
    refine ⟨j a, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))⟩
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact hb
end A5Round3
end
section
namespace A5Round3
open TrivSqZeroExt
variable {A F k : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Field k]
omit [IsDomain A] in
private theorem p395 [IsIntegrallyClosed A] (ρ : A →+* DualNumber k)
    (d : A) (h₀ : (ρ d).fst = 0) (h₁ : (ρ d).snd ≠ 0) :
    ¬ IsSquare (algebraMap A F d) := by
  rintro ⟨r, hr⟩
  have hi : IsIntegral A (r ^ 2) := by rw [pow_two, ← hr]; exact isIntegral_algebraMap
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide) hi
  have he : d = u * u := (IsFractionRing.injective A F) (by rw [map_mul, hu, ← hr])
  have ht : (ρ u).fst = 0 := by
    rw [he, map_mul, fst_mul, mul_eq_zero] at h₀
    exact h₀.elim id id
  apply h₁
  simp [he, ht]
theorem p676 [IsNoetherianRing A] [IsLocalRing A]
    (hprincipal : (IsLocalRing.maximalIdeal A).IsPrincipal)
    (ρ : A →+* DualNumber k) (d e : A)
    (h₀ : (ρ d).fst = 0) (h₁ : (ρ d).snd ≠ 0) (h₂ : (ρ e).fst ≠ 0) :
    ¬ IsSquare (algebraMap A F d) ∧ ¬ IsSquare (algebraMap A F d * algebraMap A F e) := by
  let _ : IsPrincipalIdealRing A := by
    constructor
    intro I
    by_cases ht : I = ⊥
    · subst I; infer_instance
    obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal A hprincipal I ht
    obtain ⟨d, hd⟩ := hprincipal
    refine ⟨d ^ n, ?_⟩
    rw [hn, hd, Ideal.span_singleton_pow]
  refine ⟨p395 (F := F) ρ d h₀ h₁, ?_⟩
  rw [← map_mul]
  refine p395 (F := F) ρ (d * e) ?_ ?_
  · rw [map_mul, fst_mul, h₀, zero_mul]
  · rw [map_mul, DualNumber.snd_mul, h₀, zero_mul, zero_add]
    exact mul_ne_zero h₁ h₂
end A5Round3
end
section
namespace A5Round3
open A5Round2 MvPolynomial
open scoped Classical
def dualPoint (y v : CPoint) (i : Fin 2) : DualNumber ℂ := ⟨y i, v i⟩
@[simp] theorem p176 (y v : CPoint) (i : Fin 2) : (dualPoint y v i).fst = y i := rfl
@[simp] theorem p320 (y v : CPoint) (i : Fin 2) : (dualPoint y v i).snd = v i := rfl
noncomputable def dualEval (y v : CPoint) : CPoly →+* DualNumber ℂ :=
  eval₂Hom (TrivSqZeroExt.inlHom ℂ ℂ) (dualPoint y v)
@[simp] theorem dualEval_C (y v : CPoint) (c : ℂ) :
    dualEval y v (C c) = TrivSqZeroExt.inl c :=
  eval₂Hom_C (TrivSqZeroExt.inlHom ℂ ℂ) (dualPoint y v) c
@[simp] theorem dualEval_X (y v : CPoint) (i : Fin 2) :
    dualEval y v (X i) = dualPoint y v i :=
  eval₂Hom_X' (TrivSqZeroExt.inlHom ℂ ℂ) (dualPoint y v) i
theorem p102 (y v : CPoint) (p : CPoly) : (dualEval y v p).fst = eval y p := by
  let f := (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
  have he : f.comp (dualEval y v) = eval y := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro i
      rw [RingHom.comp_apply, dualEval_X, eval_X]
      exact p176 y v i
  exact RingHom.congr_fun he p
theorem p150 (y v : CPoint) (p : CPoly) :
    (dualEval y v p).snd = ∑ i : Fin 2, v i * eval y (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, TrivSqZeroExt.snd_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj := dualEval_X y v j
    rw [map_mul, DualNumber.snd_mul, p102, hp, hj]
    simp only [p176, p320, pderiv_mul, map_add, map_mul, eval_X, Fin.sum_univ_two]
    fin_cases j <;> simp [pderiv_X] <;> ring
theorem p396 {g : CPoly} (hg : Irreducible g)
    (y v : CPoint) (hy : eval y g = 0) (i : Fin 2) (hi : eval y (pderiv i g) ≠ 0)
    (htangent : ∑ j : Fin 2, v j * eval y (pderiv j g) = 0)
    (D F : CPoly) (hD : eval y D = 0)
    (hD' : ∑ j : Fin 2, v j * eval y (pderiv j D) ≠ 0) (hF : eval y F ≠ 0) :
    let R := curveRing g
    let φ := (algebraMap R (FractionRing R)).comp (p45 g)
    ¬ IsSquare (φ D) ∧ ¬ IsSquare (φ D * φ F) := by
  dsimp only
  let R := curveRing g
  let _ : IsDomain R := (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime)
  let L := p272 g y hy
  let Q := p45 g
  let j := algebraMap R L
  let d := dualEval y v
  have hdg : d g = 0 := by
    apply TrivSqZeroExt.ext
    · simpa only [d, p102, TrivSqZeroExt.fst_zero] using hy
    · simpa only [d, p150, TrivSqZeroExt.snd_zero] using htangent
  let d' : R →+* DualNumber ℂ := Ideal.Quotient.lift _ d (by
    have hh : Ideal.span ({g} : Set CPoly) ≤ RingHom.ker d :=
      Ideal.span_le.mpr (by intro x hx; obtain rfl := Set.mem_singleton_iff.mp hx; exact RingHom.mem_ker.mpr hdg)
    exact fun _ h => RingHom.mem_ker.mp (hh h))
  have hfst (p : R) : (d' p).fst = p34 g y hy p := by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    exact p102 y v P
  have hunits (p : (p114 g y hy).primeCompl) : IsUnit (d' p) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst, isUnit_iff_ne_zero]
    exact fun h => p.property (RingHom.mem_ker.mpr h)
  let dL : L →+* DualNumber ℂ := IsLocalization.lift hunits
  have hLj (p : CPoly) : dL (j (Q p)) = d p := IsLocalization.lift_eq hunits _
  have hDL₀ : (dL (j (Q D))).fst = 0 := by rw [hLj]; exact (p102 y v D).trans hD
  have hDL₁ : (dL (j (Q D))).snd ≠ 0 := by rw [hLj]; exact (p150 y v D).symm ▸ hD'
  have hFL : (dL (j (Q F))).fst ≠ 0 := by rw [hLj]; exact (p102 y v F).symm ▸ hF
  have hh := p676 (F := FractionRing R) (p754 y hy i hi)
    dL (j (Q D)) (j (Q F)) hDL₀ hDL₁ hFL
  have hmap (p : CPoly) : algebraMap L (FractionRing R) (j (Q p)) =
      algebraMap R (FractionRing R) (Q p) :=
    (IsScalarTower.algebraMap_apply R L (FractionRing R) (Q p)).symm
  simpa only [hmap, RingHom.comp_apply] using hh
end A5Round3
end
section
namespace A5Round3
open A5Round2 EuclideanGeometry H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial
theorem p165 {W : Finset ℝ²} (hW : NoFive W)
    (p q : CPoint) : (W.filter (fun x => lift x ∈ line[ℂ, p, q])).card ≤ 4 := A5Round2.p216 hW p q
private theorem p469 {W E : Finset ℝ²}
    (hW : NoFive W) (hE : E ⊆ W) {g : CPoly} (hd : g.totalDegree = 3)
    (q : CPoint) :
    (E.filter (fun f => (pencil g (lift f) q).coeff 3 = 0)).card ≤ 16 := by
  have hg : g ≠ 0 := by rintro rfl; simp at hd
  let P := p5 g
  have hP : P ≠ 0 := p104 hg
  have hPd : P.natDegree ≤ 3 := by
    unfold P p5
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    have hp := Erdos101Incidence.p169 (Finset.mem_filter.mp hm).1
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  let Z := P.roots.toFinset
  have hZ : Z.card ≤ 3 := (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hPd)
  let D : Finset (Option ℂ) := insert none (Z.image some)
  let δ : Option ℂ → CPoint
    | none => ![1, 0]
    | some s => ![-s, 1]
  let trace (s : Option ℂ) := W.filter (fun f => lift f ∈ line[ℂ, q, q + δ s])
  have hsub : E.filter (fun f => (pencil g (lift f) q).coeff 3 = 0) ⊆ D.biUnion trace := by
    intro f hf
    obtain ⟨hfE, hz⟩ := Finset.mem_filter.mp hf
    let v := lift f - q
    by_cases hv : v 1 = 0
    · refine Finset.mem_biUnion.mpr ⟨none, Finset.mem_insert_self _ _,
        Finset.mem_filter.mpr ⟨hE hfE, ?_⟩⟩
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨v 0, ?_⟩
      rw [← p63, add_sub_cancel_left]
      funext i
      fin_cases i
      · change q 0 + 1 * (v 0) = lift f 0
        simp [v, Pi.sub_apply]
      · change q 1 + 0 * (v 0) = lift f 1
        change lift f 1 - q 1 = 0 at hv
        simpa using (sub_eq_zero.mp hv).symm
    · let s : ℂ := -v 0 / v 1
      have hscale (i : Fin 2) : v i = v 1 * (δ (some s)) i := by
        fin_cases i
        · change v 0 = v 1 * -s
          dsimp [s]
          rw [neg_div, neg_neg, mul_div_cancel₀ _ hv]
        · simp [δ]
      have hval : (p1 g q v).coeff g.totalDegree =
          v 1 ^ g.totalDegree * (p1 g q (δ (some s))).coeff g.totalDegree := by
        rw [p91, p91, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hd' := (Finset.mem_filter.mp hm).2
        change m 0 + m 1 = g.totalDegree at hd'
        rw [hscale 0, hscale 1, ← hd', pow_add, mul_pow, mul_pow]
        simp only [show δ (some s) 1 = 1 from rfl, one_pow, mul_one]
        ring
      have hz' : (p1 g q v).coeff g.totalDegree = 0 := hd.symm ▸ hz
      rw [hval] at hz'
      have hs := (mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ hv)
      have hroot : P.eval s = 0 := (p239 g q s).trans hs
      have hD : some s ∈ D := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hroot)))
      refine Finset.mem_biUnion.mpr ⟨some s, hD, Finset.mem_filter.mpr ⟨hE hfE, ?_⟩⟩
      apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      refine ⟨v 1, ?_⟩
      funext i
      have hh := hscale i
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul] at *
      change v 1 * (q i + (δ (some s)) i - q i) + q i = lift f i
      change lift f i - q i = _ at hh
      linear_combination -hh
  calc
    _ ≤ (D.biUnion trace).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ D, (trace s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ D, 4 := Finset.sum_le_sum fun s _ => p165 hW q (q + δ s)
    _ = 4 * D.card := by simp [Nat.mul_comm]
    _ ≤ 16 := by
      have he := (Finset.card_image_le (s := Z) (f := some)).trans hZ
      have hb := Finset.card_insert_le none (Z.image some)
      dsimp [D]
      omega
noncomputable def p35 {R : Type*} [CommRing R]
    (g : BiPoly R) (e q : PlanePoint R) : R :=
  let p := pencil g e q
  p.coeff 2 ^ 2 - 4 * p.coeff 3 * p.coeff 1
private theorem p804 {g : CPoly} (hd : g.totalDegree ≤ 3)
    {e q : CPoint} (hq : eval q g = 0) (ha : (pencil g e q).coeff 3 ≠ 0)
    (hz : p35 g e q = 0) :
    ∃ u : ℂ, eval (along q e u) g = 0 ∧ (pencil g e q).derivative.eval u = 0 := by
  let P := pencil g e q
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let u := -b / (2 * a)
  have h2a : 2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  have hu : (2 * a) * u + b = 0 := by dsimp only [u]; rw [mul_div_cancel₀ _ h2a]; simp
  have hqz : a * u ^ 2 + b * u + c = 0 := by
    apply (mul_eq_zero.mp (show (4 * a) * (a * u ^ 2 + b * u + c) = 0 from ?_)).resolve_left
      (mul_ne_zero (by norm_num) ha)
    change b ^ 2 - 4 * a * c = 0 at hz
    linear_combination ((2 * a) * u + b) * hu - hz
  have hP : P = Polynomial.X *
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
    apply Polynomial.funext
    intro t
    rw [show P = pencil g e q from rfl, p81 hd, hq, zero_add]
    simp [a, b, c, P, p19]
  refine ⟨u, ?_, ?_⟩
  · rw [← p80, p81 hd, hq]
    change 0 + u * (a * u ^ 2 + b * u + c) = 0
    simp [hqz]
  · change P.derivative.eval u = 0
    rw [hP]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one, add_zero, zero_mul, zero_add]
    change a * u ^ 2 + b * u + c + u * (a * (2 * u) + b) = 0
    rw [hqz]
    linear_combination u * hu
private def p432 (g : CPoly) (q : CPoint) (e : ℝ²) : Prop :=
  ∑ i : Fin 2, (lift e i - q i) * eval q (pderiv i g) = 0
private theorem p492 {W E : Finset ℝ²}
    (hW : NoFive W) (hE : E ⊆ W) {g : CPoly} {q : CPoint}
    (hq : p89 g q) : (E.filter (p432 g q)).card ≤ 4 := by
  let gx := eval q (pderiv 0 g)
  let gy := eval q (pderiv 1 g)
  let p : CPoint := q + ![-gy, gx]
  have hne : q ≠ p := by
    intro h
    obtain ⟨i, hi⟩ := hq
    fin_cases i
    · change gx ≠ 0 at hi
      have he := congrFun h 1
      change q 1 = q 1 + gx at he
      exact hi (by linear_combination -he)
    · change gy ≠ 0 at hi
      have he := congrFun h 0
      change q 0 = q 0 + -gy at he
      exact hi (by linear_combination he)
  apply (Finset.card_le_card (t := W.filter (fun f => lift f ∈ line[ℂ, q, p])) ?_).trans
    (p165 hW q p)
  intro f hf
  obtain ⟨hfE, hfT⟩ := Finset.mem_filter.mp hf
  refine Finset.mem_filter.mpr ⟨hE hfE, (Erdos101Incidence.p387 hne).mpr ?_⟩
  change (∑ i : Fin 2, (lift f i - q i) * eval q (pderiv i g)) = 0 at hfT
  rw [Fin.sum_univ_two] at hfT
  rw [← p293]
  change (q 0 + -gy - q 0) * (lift f 1 - q 1) -
    (q 1 + gx - q 1) * (lift f 0 - q 0) = 0
  change (lift f 0 - q 0) * gx + (lift f 1 - q 1) * gy = 0 at hfT
  linear_combination -hfT
theorem p494 {W E : Finset ℝ²}
    (hW : NoFive W) (hE : E ⊆ W) {g : CPoly} (hg : Irreducible g)
    (hd : g.totalDegree = 3) {q : CPoint} (hq : eval q g = 0) (hr : p89 g q) :
    (E.filter (fun f => p35 g (lift f) q = 0)).card ≤ 68 := by
  let A := E.filter (fun f => (pencil g (lift f) q).coeff 3 = 0)
  let B := E.filter (p205 g q)
  let C := E.filter (p432 g q)
  have hsub : E.filter (fun f => p35 g (lift f) q = 0) ⊆ A ∪ B ∪ C := by
    intro f hf
    obtain ⟨hfE, hfz⟩ := Finset.mem_filter.mp hf
    by_cases ha : (pencil g (lift f) q).coeff 3 = 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hfE, ha⟩))
    obtain ⟨u, hru, hder⟩ := p804 hd.le hq ha hfz
    let r := along q (lift f) u
    have htan : ∑ i : Fin 2, (lift f i - q i) * eval r (pderiv i g) = 0 :=
      (p110 g q (lift f - q) u).symm.trans hder
    by_cases heq : r = q
    · rw [heq] at htan
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfE, htan⟩)
    have hloc : r ∈ line[ℂ, q, lift f] :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨u, (p63 ..).symm⟩
    have hjoin := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℂ q (lift f)) hloc (Ne.symm heq)
    have hpol : eval r (polar g q) = 0 := by
      have hc (i : Fin 2) : r i - q i = u * (lift f i - q i) := by
        change q i + (lift f i - q i) * u - q i = _
        ring
      rw [eval_polar, hru]
      simp only [hc, mul_assoc, ← Finset.mul_sum, htan, mul_zero, sub_zero]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hfE, r, heq, hru, hpol,
      hjoin.symm ▸ right_mem_affineSpan_pair ℂ q (lift f)⟩))
  calc
    _ ≤ (A ∪ B ∪ C).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card + C.card := (Finset.card_union_le ..).trans
      (Nat.add_le_add_right (Finset.card_union_le ..) _)
    _ ≤ 68 := Nat.add_le_add (Nat.add_le_add (p469 hW hE hd q)
      (p473 hW hE hg hd q)) (p492 hW hE hr)
end A5Round3
end
section
namespace A5Round3
open A5Round2 EuclideanGeometry MvPolynomial
open scoped Classical Polynomial
noncomputable def p49 (g : CPoly) (e : CPoint) : CPoly :=
  p35 (MvPolynomial.map C g) (C ∘ e) X
theorem p257 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : BiPoly R) (e y : PlanePoint R) :
    φ (p35 g e y) =
      p35 (MvPolynomial.map φ g) (φ ∘ e) (φ ∘ y) := by
  have he (n : ℕ) : φ ((pencil g e y).coeff n) =
      (pencil (MvPolynomial.map φ g) (φ ∘ e) (φ ∘ y)).coeff n := by
    rw [← map_pencil, Polynomial.coeff_map]
  simp [p35, he, map_ofNat]
theorem p234 (g : CPoly) (e q : CPoint) :
    eval q (p49 g e) = p35 g e q := by
  have hC : (eval q).comp C = RingHom.id ℂ := by ext r; simp
  have he : (eval q) ∘ C ∘ e = e := by funext i; simp
  have hx : (eval q) ∘ X = q := by funext i; simp
  rw [p49, p257, MvPolynomial.map_map, hC, MvPolynomial.map_id, he, hx]
private theorem p415 (g : CPoly) (e : CPoint) :
    p45 g (p49 g e) = (p9 g e).discr := by
  rw [p49, p257, MvPolynomial.map_map]
  rfl
def p76 (g : CPoly) (e q : CPoint) : Prop :=
  eval q g = 0 ∧ p89 g q ∧ p35 g e q = 0 ∧
    ∃ v : CPoint,
      (∑ i : Fin 2, v i * eval q (pderiv i g)) = 0 ∧
      (∑ i : Fin 2, v i * eval q (pderiv i (p49 g e))) ≠ 0
def p286 (K : ℕ) (W : Finset ℝ²) (G : RPoly) : Prop :=
  ∃ E : Finset ℝ², E ⊆ offCurve W G ∧ (offCurve W G \ E).card ≤ K ∧
    ∀ e ∈ E, ∃ q, p76 (MvPolynomial.map Complex.ofRealHom G) (lift e) q
private theorem p394 {g : CPoly} (hg : Irreducible g) {e q : CPoint}
    (h : p76 g e q) : ¬ IsSquare (p103 g e) := by
  obtain ⟨hq, ⟨i, hi⟩, hz, v, hv, hv'⟩ := h
  have hD : eval q (p49 g e) = 0 := (p234 ..).trans hz
  have hs := (p396 hg q v hq i hi hv
    (p49 g e) 1 hD hv' (by simp)).1
  simpa only [RingHom.comp_apply, p415] using hs
private theorem p711 {g : CPoly} (hg : Irreducible g) {e f q : CPoint}
    (h : p76 g e q) (hclear : p35 g f q ≠ 0) :
    ¬ IsSquare (p103 g e * p103 g f) := by
  obtain ⟨hq, ⟨i, hi⟩, hz, v, hv, hv'⟩ := h
  have hD : eval q (p49 g e) = 0 := (p234 ..).trans hz
  have hF : eval q (p49 g f) ≠ 0 :=
    fun h => hclear ((p234 ..).symm.trans h)
  have hs := (p396 hg q v hq i hi hv
    (p49 g e) (p49 g f) hD hv' hF).2
  simpa only [RingHom.comp_apply, p415] using hs
theorem p780 {K : ℕ}
    (W : Finset ℝ²) (hW : NoFive W) (G : RPoly)
    (hGd : G.totalDegree = 3) (hGi : Irreducible (MvPolynomial.map Complex.ofRealHom G))
    (h : p286 K W G) : p289 (max K 68) W G := by
  classical
  let g := MvPolynomial.map Complex.ofRealHom G
  have hgd : g.totalDegree = 3 := (p66 G).trans hGd
  obtain ⟨E, hE, hdel, hm⟩ := h
  have hEW := hE.trans (Finset.sdiff_subset ..)
  let q (e : ℝ²) : CPoint := if he : e ∈ E then (hm e he).choose else 0
  have hq (e : ℝ²) (he : e ∈ E) : p76 g (lift e) (q e) := by
    simpa only [q, dif_pos he] using (hm e he).choose_spec
  let bad := (E ×ˢ E).filter (fun p => p35 g (lift p.2) (q p.1) = 0)
  have hb : bad.card ≤ 68 * W.card := by
    apply (p215 E (fun e f => p35 g (lift f) (q e) = 0) 68 ?_).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card hEW))
    intro e he
    exact p494 hW hEW hGi hgd (hq e he).1 (hq e he).2.1
  refine ⟨E, bad, hE, hdel.trans (le_max_left ..), hb.trans (Nat.mul_le_mul_right _ (le_max_right ..)), ?_⟩
  intro p hp hpb
  obtain ⟨he, hf⟩ := Finset.mem_product.mp hp
  have hclear : p35 g (lift p.2) (q p.1) ≠ 0 :=
    fun h => hpb (Finset.mem_filter.mpr ⟨hp, h⟩)
  exact ⟨p394 hGi (hq _ he), p394 hGi (hq _ hf),
    p711 hGi (hq _ he) hclear⟩
end A5Round3
end
section
namespace A5Round3
open A5Round2 H3ElekesSzabo MvPolynomial
open scoped Affine Classical Polynomial
private noncomputable abbrev embedDual : ℂ →+* DualNumber ℂ := TrivSqZeroExt.inlHom ℂ ℂ
@[simp] private theorem p233 (c : ℂ) : (embedDual c).fst = c := rfl
@[simp] private theorem p322 (c : ℂ) : (embedDual c).snd = 0 := rfl
private theorem p542 {g : CPoly} (hd : g.totalDegree ≤ 3)
    {e q : CPoint} (hq : eval q g = 0) {u : ℂ} (hu : u ≠ 0)
    (hr : eval (along q e u) g = 0) (htan : (pencil g e q).derivative.eval u = 0) :
    let p := pencil g e q
    p.coeff 2 = -2 * p.coeff 3 * u ∧ p.coeff 1 = p.coeff 3 * u ^ 2 := by
  let p := pencil g e q
  let a := p.coeff 3
  let b := p.coeff 2
  let c := p.coeff 1
  have hQ : a * u ^ 2 + b * u + c = 0 := by
    have h := p80 g e q u
    rw [p81 hd, hq, zero_add, hr] at h
    exact (mul_eq_zero.mp h).resolve_left hu
  have hp : p = Polynomial.X *
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) := by
    apply Polynomial.funext
    intro t
    rw [show p = pencil g e q from rfl, p81 hd, hq, zero_add]
    simp [a, b, c, p, p19]
  have hderiv : 2 * a * u + b = 0 := by
    change p.derivative.eval u = 0 at htan
    rw [hp] at htan
    simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul, mul_one, add_zero, zero_mul, zero_add] at htan
    have he : u * (2 * a * u + b) = 0 := by linear_combination htan - hQ
    exact (mul_eq_zero.mp he).resolve_left hu
  refine ⟨?_, ?_⟩
  · change b = -2 * a * u
    linear_combination hderiv
  · change c = a * u ^ 2
    linear_combination hQ - u * hderiv
private theorem p545 (a b c : DualNumber ℂ) (u : ℂ)
    (hb : b.fst = -2 * a.fst * u) (hc : c.fst = a.fst * u ^ 2) :
    (b ^ 2 - 4 * a * c).snd = -4 * a.fst *
      (a * (embedDual u) ^ 2 + b * embedDual u + c).snd := by
  have h4 : (4 : DualNumber ℂ) = embedDual 4 := (map_ofNat embedDual 4).symm
  rw [h4, pow_two, pow_two]
  simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
    p233, p322, mul_zero, zero_mul, zero_add, add_zero]
  change b.fst * b.snd + b.snd * b.fst - ((4 * a.fst) * c.snd + (4 * a.snd) * c.fst) =
    -4 * a.fst * (a.snd * (u * u) + b.snd * u + c.snd)
  rw [hb, hc]
  ring
set_option maxHeartbeats 500000 in
theorem p766 {g : CPoly} (hd : g.totalDegree ≤ 3)
    {e q : CPoint} (hq : eval q g = 0) (hqreg : p89 g q) (v : CPoint)
    (hv : ∑ i : Fin 2, v i * eval q (pderiv i g) = 0) {u : ℂ}
    (hu : u ≠ 0) (hu₁ : u ≠ 1) (hr : eval (along q e u) g = 0)
    (hder : (pencil g e q).derivative.eval u = 0) (ha : (pencil g e q).coeff 3 ≠ 0)
    (htrans : ∑ i : Fin 2, v i * eval (along q e u) (pderiv i g) ≠ 0) :
    p76 g e q := by
  let p := pencil g e q
  obtain ⟨hb, hc⟩ := p542 hd hq hu hr hder
  change p.coeff 2 = -2 * p.coeff 3 * u at hb
  change p.coeff 1 = p.coeff 3 * u ^ 2 at hc
  have hδ : p35 g e q = 0 := by
    change p.coeff 2 ^ 2 - 4 * p.coeff 3 * p.coeff 1 = 0
    rw [hb, hc]; ring
  refine ⟨hq, hqreg, hδ, v, hv, ?_⟩
  let d := dualEval q v
  let P := pencil (MvPolynomial.map C g) (C ∘ e) X
  let Q : PlanePoint (DualNumber ℂ) := d ∘ X
  let E := embedDual ∘ e
  let F := MvPolynomial.map embedDual g
  let pD := pencil F E Q
  have hdC : d.comp C = embedDual := RingHom.ext (dualEval_C q v)
  have hDq : Q = dualPoint q v := funext (dualEval_X q v)
  have hE : d ∘ C ∘ e = E := by
    funext i
    change (d.comp C) (e i) = embedDual (e i)
    rw [hdC]
  have hmap : P.map d = pD := by
    change (pencil (MvPolynomial.map C g) (C ∘ e) X).map d = pencil F E Q
    rw [map_pencil, MvPolynomial.map_map, hdC, hE]
  have hfst (n : ℕ) : (pD.coeff n).fst = p.coeff n := by
    rw [← hmap, Polynomial.coeff_map, show (d (P.coeff n)).fst = eval q (P.coeff n) from p102 ..]
    have he := map_pencil (eval q) (MvPolynomial.map C g) (C ∘ e) X
    have heC : (eval q).comp C = RingHom.id ℂ := by ext c; simp
    have h0 : (eval q) ∘ C ∘ e = e := by funext i; simp
    have h1 : (eval q) ∘ X = q := by funext i; simp
    rw [MvPolynomial.map_map, heC, MvPolynomial.map_id, h0, h1] at he
    rw [← Polynomial.coeff_map, show P.map (eval q) = p from he]
  have hQ : eval Q F = 0 := by
    change eval Q (MvPolynomial.map embedDual g) = 0
    rw [hDq, MvPolynomial.eval_map]
    change d g = 0
    apply TrivSqZeroExt.ext
    · simpa only [d, p102, TrivSqZeroExt.fst_zero] using hq
    · simpa only [d, p150, TrivSqZeroExt.snd_zero] using hv
  let r := along q e u
  let vr : CPoint := fun i => (1 - u) * v i
  have hvisit : along Q E (embedDual u) = dualPoint r vr := by
    funext i
    rw [show along Q E (embedDual u) i = Q i + (E i - Q i) * embedDual u from rfl, hDq]
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
        show E i = embedDual (e i) from rfl, p233, p176]
      rfl
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_sub,
        DualNumber.snd_mul, show E i = embedDual (e i) from rfl, p322, p233,
        p176, p320, mul_zero, zero_add]
      dsimp only [vr]
      ring
  have hvisit' : (eval (along Q E (embedDual u)) F).snd ≠ 0 := by
    rw [hvisit]
    change (eval (dualPoint r vr) (MvPolynomial.map embedDual g)).snd ≠ 0
    rw [MvPolynomial.eval_map]
    change (dualEval r vr g).snd ≠ 0
    rw [p150]
    simp only [vr, mul_assoc, ← Finset.mul_sum]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu₁)) htrans
  have hF : F.totalDegree ≤ 3 := by
    change (MvPolynomial.map embedDual g).totalDegree ≤ 3
    have hI : Function.Injective embedDual := fun x y he =>
      congrArg TrivSqZeroExt.fst he
    rw [totalDegree, support_map_of_injective _ hI]
    exact hd
  have hR : (p19 F E Q (embedDual u)).snd ≠ 0 := by
    intro hz
    apply hvisit'
    rw [← p80, p81 hF, hQ, zero_add, DualNumber.snd_mul, hz]
    change u * 0 + 0 * (p19 F E Q (embedDual u)).fst = 0
    simp
  have hnd : (p35 F E Q).snd ≠ 0 := by
    have h := p545 (pD.coeff 3) (pD.coeff 2) (pD.coeff 1) u
      (by rw [hfst, hfst, hb]) (by rw [hfst, hfst, hc])
    change (pD.coeff 2 ^ 2 - 4 * pD.coeff 3 * pD.coeff 1).snd ≠ 0
    rw [h, hfst]
    change -4 * p.coeff 3 * (p19 F E Q (embedDual u)).snd ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hR
  have hpoly : d (p49 g e) = p35 F E Q := by
    rw [p49, p257, MvPolynomial.map_map, hdC, hE]
  rw [← p150]
  exact fun hz => hnd ((congrArg TrivSqZeroExt.snd hpoly).symm ▸ hz)
end A5Round3
end
section
namespace A5Round3
open Polynomial
open scoped Polynomial
def p24 {R : Type*} [CommRing R] (a b c d : R) : R :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d
theorem p539 {R : Type*} [CommRing R] (a x y z : R) :
    p24 a (-a * (x + y + z)) (a * (x * y + x * z + y * z)) (-a * x * y * z) =
      a ^ 4 * (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 := by
  unfold p24
  ring
variable {K : Type*} [Field K]
private theorem p421 {p : K[X]} (hp : p.eval 0 ≠ 0) (n : ℕ) :
    (X ^ n * p).rootMultiplicity 0 = n := by
  have hn : p ≠ 0 := fun h => hp (by rw [h, eval_zero])
  rw [mul_comm, ← sub_zero X, ← Polynomial.C_0, rootMultiplicity_mul_X_sub_C_pow hn,
    rootMultiplicity_eq_zero hp, zero_add]
variable [CharZero K]
omit [CharZero K] in
theorem p541 (a b c d : K[X])
    (hb : b.eval 0 ≠ 0) (hcone : (c.eval 0) ^ 2 - 4 * b.eval 0 * d.eval 0 ≠ 0) :
    (p24 a b (X * c) (X ^ 2 * d)).rootMultiplicity 0 = 2 := by
  let p := b ^ 2 * c ^ 2 - 4 * a * X * c ^ 3 - 4 * b ^ 3 * d -
    27 * a ^ 2 * X ^ 2 * d ^ 2 + 18 * a * b * X * c * d
  have he : p24 a b (X * c) (X ^ 2 * d) = X ^ 2 * p := by
    dsimp [p24, p]
    ring
  rw [he]
  apply p421
  have heval : p.eval 0 = (b.eval 0) ^ 2 * ((c.eval 0) ^ 2 - 4 * b.eval 0 * d.eval 0) := by
    simp [p]
    ring
  rw [heval]
  exact mul_ne_zero (pow_ne_zero _ hb) hcone
theorem p540 (a b c d : K[X])
    (hb : b.eval 0 ≠ 0) (hd : d.eval 0 ≠ 0) :
    (p24 a b (X ^ 2 * c) (X ^ 3 * d)).rootMultiplicity 0 = 3 := by
  let p := X * b ^ 2 * c ^ 2 - 4 * a * X ^ 3 * c ^ 3 - 4 * b ^ 3 * d -
    27 * a ^ 2 * X ^ 3 * d ^ 2 + 18 * a * b * X ^ 2 * c * d
  have he : p24 a b (X ^ 2 * c) (X ^ 3 * d) = X ^ 3 * p := by
    dsimp [p24, p]
    ring
  rw [he]
  apply p421
  simpa [p] using mul_ne_zero (mul_ne_zero (show (-(4 : K)) ≠ 0 by norm_num)
    (pow_ne_zero 3 hb)) hd
omit [CharZero K] in
theorem p430 [IsAlgClosed K] (P : K[X]) (hd : P.natDegree = 3)
    (hδ : p24 (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) = 0)
    (htriple : ∀ x : K, P ≠ C P.leadingCoeff * (X - C x) ^ 3) :
    ∃ r q : K, r ≠ q ∧ P = C P.leadingCoeff * (X - C r) ^ 2 * (X - C q) := by
  have hnonzero : P ≠ 0 := by rintro rfl; simp at hd
  have ha : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hnonzero
  have hcard : P.roots.card = 3 := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm.trans hd
  obtain ⟨x, y, z, hroots⟩ := Multiset.card_eq_three.mp hcard
  let a := P.leadingCoeff
  have hP : P = C a * (X - C x) * (X - C y) * (X - C z) := by
    nth_rewrite 1 [(IsAlgClosed.splits P).eq_prod_roots]
    rw [hroots]
    simp [a, mul_assoc]
  have hform : P = C a * X ^ 3 + C (-a * (x + y + z)) * X ^ 2 +
      C (a * (x * y + x * z + y * z)) * X + C (-a * x * y * z) := by
    rw [hP]
    simp only [map_mul, map_neg, map_add]
    ring
  have hcoeff (j : ℕ) :
      P.coeff j = a * (X ^ 3 : K[X]).coeff j +
        (-a * (x + y + z)) * (X ^ 2 : K[X]).coeff j +
        (a * (x * y + x * z + y * z)) * (X : K[X]).coeff j + (C (-a * x * y * z)).coeff j := by
    nth_rw 1 [hform]
    simp only [coeff_add, coeff_C_mul]
  have h₃ : P.coeff 3 = a := by rw [hcoeff]; norm_num [coeff_X_pow, coeff_X, coeff_C]
  have h₂ : P.coeff 2 = -a * (x + y + z) := by rw [hcoeff]; norm_num [coeff_X_pow, coeff_X, coeff_C]
  have h₁ : P.coeff 1 = a * (x * y + x * z + y * z) := by rw [hcoeff]; norm_num [coeff_X_pow, coeff_X, coeff_C]
  have h₀ : P.coeff 0 = -a * x * y * z := by rw [hcoeff]; norm_num [coeff_X_pow, coeff_X, coeff_C]
  rw [h₃, h₂, h₁, h₀, p539] at hδ
  have hex : x = y ∨ x = z ∨ y = z := by
    by_contra! h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha)
      (pow_ne_zero _ (sub_ne_zero.mpr h.1))) (pow_ne_zero _ (sub_ne_zero.mpr h.2.1)))
      (pow_ne_zero _ (sub_ne_zero.mpr h.2.2))) hδ
  have hnot : ¬ (x = y ∧ x = z) := by
    rintro ⟨rfl, rfl⟩
    apply htriple x
    exact hP.trans (by ring)
  rcases hex with hxy | hxz | hyz
  · subst y
    exact ⟨x, z, fun h => hnot ⟨rfl, h⟩, hP.trans (by ring)⟩
  · subst z
    exact ⟨x, y, fun h => hnot ⟨h, rfl⟩, hP.trans (by ring)⟩
  · subst z
    exact ⟨y, x, fun h => hnot ⟨h.symm, h.symm⟩, hP.trans (by ring)⟩
end A5Round3
end
section
namespace A5Round3
open Polynomial
open scoped Polynomial
variable {K : Type*} [Field K]
noncomputable def p48 (u v : K) : K[X] := C v - C u * X
noncomputable def p43 (A u v : K) : K[X] :=
  C A - 2 * X * p48 u v
noncomputable def p40 (B u v : K) : K[X] :=
  C B - p48 u v ^ 2
noncomputable def p54 (A B u v : K) : K[X] :=
  p24 1 (-X ^ 2) (p43 A u v) (p40 B u v)
private noncomputable def p70 (A B u v : K) : K[X] :=
  C (A ^ 2) - C (4 * A) * X * p48 u v + C (4 * B) * X ^ 2
private theorem p189 (A u v : K) : (p43 A u v).natDegree ≤ 2 := by
  unfold p43 p48
  compute_degree
private theorem p168 (B u v : K) : (p40 B u v).natDegree ≤ 2 := by
  unfold p40 p48
  compute_degree
private theorem p682 (A B u v : K) : (p70 A B u v).natDegree ≤ 2 := by
  unfold p70 p48
  compute_degree
private theorem p407 (A B u v : K) :
    p54 A B u v =
      X ^ 4 * p70 A B u v - C 4 * p43 A u v ^ 3 -
        C 27 * p40 B u v ^ 2 -
          C 18 * (X ^ 2 * (p43 A u v * p40 B u v)) := by
  simp only [p54, p24, p43,
    p40, p70, map_mul, map_pow, map_ofNat]
  ring
theorem p796 (A B u v : K) :
    (p54 A B u v).natDegree ≤ 6 := by
  rw [p407]
  have h₄ : ((X : K[X]) ^ 4).natDegree ≤ 4 := by simp
  have h₂ : ((X : K[X]) ^ 2).natDegree ≤ 2 := by simp
  have h₁ := natDegree_mul_le_of_le h₄ (p682 A B u v)
  have h₂' := (natDegree_C_mul_le (4 : K) _).trans
    (natDegree_pow_le_of_le 3 (p189 A u v))
  have h₃ := (natDegree_C_mul_le (27 : K) _).trans
    (natDegree_pow_le_of_le 2 (p168 B u v))
  have h₄' := (natDegree_C_mul_le (18 : K) _).trans
    (natDegree_mul_le_of_le h₂ (natDegree_mul_le_of_le
      (p189 A u v) (p168 B u v)))
  apply (natDegree_sub_le ..).trans (max_le ?_ (h₄'.trans (by decide)))
  apply (natDegree_sub_le ..).trans (max_le ?_ (h₃.trans (by decide)))
  exact (natDegree_sub_le ..).trans (max_le (h₁.trans (by decide)) (h₂'.trans (by decide)))
private theorem p508 (A u v : K) :
    (p43 A u v).coeff 2 = 2 * u := by
  have he : p43 A u v = C A - C (2 * v) * X + C (2 * u) * X ^ 2 := by
    simp only [p43, p48, map_mul, map_ofNat]
    ring
  rw [he]
  norm_num only [coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
    reduceCtorEq, if_false, if_true, mul_zero, mul_one, sub_zero, zero_add]
private theorem p503 (B u v : K) :
    (p40 B u v).coeff 2 = -(u ^ 2) := by
  have he : p40 B u v = C (B - v ^ 2) + C (2 * u * v) * X - C (u ^ 2) * X ^ 2 := by
    simp only [p40, p48, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [he]
  norm_num only [coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
    reduceCtorEq, if_false, if_true, mul_zero, mul_one, zero_add, zero_sub]
private theorem p507 (A B u v : K) :
    (p70 A B u v).coeff 2 = 4 * (A * u + B) := by
  have he : p70 A B u v = C (A ^ 2) - C (4 * A * v) * X + C (4 * (A * u + B)) * X ^ 2 := by
    simp only [p70, p48, map_add, map_mul, map_ofNat]
    ring
  rw [he]
  norm_num only [coeff_add, coeff_sub, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow,
    reduceCtorEq, if_false, if_true, mul_zero, mul_one, sub_zero, zero_add]
theorem p797 (A B u v : K) :
    (p54 A B u v).coeff 6 = 4 * (u ^ 3 + A * u + B) := by
  rw [p407, coeff_sub, coeff_sub, coeff_sub,
    coeff_C_mul, coeff_C_mul, coeff_C_mul]
  have hc := coeff_pow_of_natDegree_le (m := 3) (p189 A u v)
  have hprod := coeff_mul_add_eq_of_natDegree_le (p189 A u v) (p168 B u v)
  have hsq : (p40 B u v ^ 2).coeff 6 = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le_of_le 2 (p168 B u v)).trans_lt (by decide))
  have hL : (X ^ 4 * p70 A B u v).coeff 6 = (p70 A B u v).coeff 2 :=
    coeff_X_pow_mul (p70 A B u v) 4 2
  have hM : (X ^ 2 * (p43 A u v * p40 B u v)).coeff 6 =
      (p43 A u v * p40 B u v).coeff 4 :=
    coeff_X_pow_mul (p43 A u v * p40 B u v) 2 4
  rw [hL, hM, hprod, hc, hsq, p507, p508, p503]
  ring
theorem p446 [CharZero K] (A B u v : K)
    (hu : u ^ 3 + A * u + B ≠ 0) :
    (p54 A B u v).natDegree = 6 :=
  natDegree_eq_of_le_of_coeff_ne_zero (p796 A B u v) (by
    rw [p797]
    exact mul_ne_zero (by norm_num) hu)
theorem p798 (A B r y m : K)
    (hy : y ^ 2 = r ^ 3 + A * r + B) (h₁ : 3 * r ^ 2 + A = 2 * m * y)
    (h₂ : m ^ 2 = 3 * r) : 3 * r ^ 4 + 6 * A * r ^ 2 + 12 * B * r - A ^ 2 = 0 := by
  have hs := congrArg (fun t : K => t ^ 2) h₁
  rw [mul_pow, mul_pow, h₂, hy] at hs
  linear_combination -hs
noncomputable def p6 (A B u v s : K) : K[X] :=
  X ^ 3 + C (-(s ^ 2)) * X ^ 2 + C ((p43 A u v).eval s) * X +
    C ((p40 B u v).eval s)
theorem p183 (A B u v s x : K) :
    (p6 A B u v s).eval x =
      x ^ 3 + A * x + B - (v + s * (x - u)) ^ 2 := by
  simp [p6, p43, p40, p48]
  ring
theorem p282 (A B u v s : K) :
    (p6 A B u v s).natDegree = 3 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold p6
    compute_degree
  · dsimp only [p6]
    norm_num only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_X_pow, if_pos, if_neg,
      reduceCtorEq, mul_zero, add_zero]
    exact one_ne_zero
theorem p445 (A B u v s : K) : (p6 A B u v s).Monic := by
  rw [Monic, leadingCoeff, p282]
  dsimp only [p6]
  norm_num only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_X_pow, if_pos, if_neg,
    reduceCtorEq, mul_zero, add_zero]
theorem p335 (A B u v s : K) :
    (p54 A B u v).eval s =
      let p := p6 A B u v s
      p24 (p.coeff 3) (p.coeff 2) (p.coeff 1) (p.coeff 0) := by
  dsimp only [p54, p6, p24]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_neg, eval_ofNat,
    coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]
  norm_num only [reduceCtorEq, if_false, if_true, mul_zero, mul_one, add_zero, zero_add]
theorem p636 [IsAlgClosed K] [CharZero K] (A B u v : K)
    (hvert : u ^ 3 + A * u + B ≠ 0)
    (hntr : ∀ s x : K, p6 A B u v s ≠ (X - C x) ^ 3) :
    ∃ s r q : K, r ≠ q ∧ p6 A B u v s = (X - C r) ^ 2 * (X - C q) := by
  let D := p54 A B u v
  have hdeg := p446 A B u v hvert
  have hd : D.degree ≠ 0 := by
    intro he
    have hh : D.natDegree = 0 := natDegree_eq_of_degree_eq_some he
    exact (show (6 : ℕ) ≠ 0 by decide) (hdeg.symm.trans hh)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root D hd
  have hδ := (p335 A B u v s).symm.trans hs
  have hm := p445 A B u v s
  let P := p6 A B u v s
  have hn (x : K) : P ≠ C P.leadingCoeff * (X - C x) ^ 3 := by
    rw [hm.leadingCoeff, C_1, one_mul]
    exact hntr s x
  obtain ⟨r, q, hne, hP⟩ := p430 P (p282 A B u v s) hδ hn
  rw [hm.leadingCoeff, C_1, one_mul] at hP
  exact ⟨s, r, q, hne, hP⟩
end A5Round3
end
section
namespace A5Round3
open A5Round2 MvPolynomial
open scoped Classical Polynomial
noncomputable def p8 (A B : ℂ) : CPoly :=
  X 0 ^ 3 + C A * X 0 + C B - X 1 ^ 2
@[simp] theorem p240 (A B : ℂ) (p : CPoint) :
    eval p (p8 A B) = p 0 ^ 3 + A * p 0 + B - p 1 ^ 2 := by
  simp [p8]
theorem p319 (A B : ℂ) :
    (p8 A B).totalDegree ≤ 3 := by
  unfold p8
  apply (totalDegree_sub ..).trans
  refine max_le ?_ ((totalDegree_pow ..).trans (by simp))
  apply (totalDegree_add ..).trans
  refine max_le ?_ (by simp)
  apply (totalDegree_add ..).trans
  refine max_le ((totalDegree_pow ..).trans (by simp)) ((totalDegree_mul ..).trans (by simp))
private theorem partial₀ (A B : ℂ) (p : CPoint) :
    eval p (pderiv 0 (p8 A B)) = 3 * p 0 ^ 2 + A := by
  simp [p8, pow_succ, pderiv_X]
  ring
private theorem partial₁ (A B : ℂ) (p : CPoint) :
    eval p (pderiv 1 (p8 A B)) = -2 * p 1 := by
  simp [p8, pow_succ, pderiv_X]
  ring
def chordPoint (e : CPoint) (s x : ℂ) : CPoint :=
  ![x, e 1 + s * (x - e 0)]
private theorem chord_eval (A B : ℂ) (e : CPoint) (s x : ℂ) :
    (p6 A B (e 0) (e 1) s).eval x = eval (chordPoint e s x) (p8 A B) := by
  rw [p183, p240]
  rfl
theorem p166 (A B : ℂ) (e : CPoint) (s x : ℂ) :
    (p6 A B (e 0) (e 1) s).derivative.eval x = 3 * x ^ 2 + A - 2 * s * chordPoint e s x 1 := by
  let L := Polynomial.C (e 1 - s * e 0) + Polynomial.C s * Polynomial.X
  have hP : p6 A B (e 0) (e 1) s =
      Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B - L ^ 2 := by
    apply Polynomial.funext
    intro t
    rw [p183]
    simp [L]
    ring
  rw [hP]
  simp [L, Polynomial.derivative_mul, Polynomial.derivative_pow, chordPoint]
  ring
private theorem p292 (e : CPoint) (s x t : ℂ) :
    along (chordPoint e s x) e t = chordPoint e s (x + (e 0 - x) * t) := by
  funext i
  fin_cases i
  · rfl
  · change e 1 + s * (x - e 0) + (e 1 - (e 1 + s * (x - e 0))) * t =
      e 1 + s * (x + (e 0 - x) * t - e 0)
    ring
set_option maxHeartbeats 900000 in
theorem p386 (A B : ℂ) (e : CPoint)
    (he : eval e (p8 A B) ≠ 0)
    (s r₀ q₀ : ℂ) (hrq : r₀ ≠ q₀)
    (hP : p6 A B (e 0) (e 1) s = (Polynomial.X - Polynomial.C r₀) ^ 2 * (Polynomial.X - Polynomial.C q₀))
    (hry : chordPoint e s r₀ 1 ≠ 0) :
    ∃ q, p76 (p8 A B) e q := by
  let g := p8 A B
  have hd := p319 A B
  let P := p6 A B (e 0) (e 1) s
  let q := chordPoint e s q₀
  let r := chordPoint e s r₀
  have hPq : P.eval q₀ = 0 := by change (p6 A B (e 0) (e 1) s).eval q₀ = 0; rw [hP]; simp
  have hPr : P.eval r₀ = 0 := by change (p6 A B (e 0) (e 1) s).eval r₀ = 0; rw [hP]; simp
  have hq : eval q g = 0 := (chord_eval A B e s q₀).symm.trans hPq
  have hr : eval r g = 0 := (chord_eval A B e s r₀).symm.trans hPr
  have hDq : P.derivative.eval q₀ = (q₀ - r₀) ^ 2 := by
    change (p6 A B (e 0) (e 1) s).derivative.eval q₀ = _
    rw [hP]
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  have hDr : P.derivative.eval r₀ = 0 := by
    change (p6 A B (e 0) (e 1) s).derivative.eval r₀ = 0
    rw [hP]
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  have hQ := (p166 A B e s q₀).symm.trans hDq
  have hR := (p166 A B e s r₀).symm.trans hDr
  change 3 * q₀ ^ 2 + A - 2 * s * q 1 = (q₀ - r₀) ^ 2 at hQ
  change 3 * r₀ ^ 2 + A - 2 * s * r 1 = 0 at hR
  have hqreg : p89 g q := by
    by_contra hn
    have h₀ : eval q (pderiv 0 g) = 0 := by by_contra h; exact hn ⟨0, h⟩
    have h₁ : eval q (pderiv 1 g) = 0 := by by_contra h; exact hn ⟨1, h⟩
    change eval q (pderiv 0 (p8 A B)) = 0 at h₀
    change eval q (pderiv 1 (p8 A B)) = 0 at h₁
    rw [partial₀] at h₀
    rw [partial₁] at h₁
    apply pow_ne_zero 2 (sub_ne_zero.mpr hrq.symm)
    change 3 * q₀ ^ 2 + A = 0 at h₀
    linear_combination h₀ + s * h₁ - hQ
  let v : CPoint := ![2 * q 1, 3 * q₀ ^ 2 + A]
  have hv : ∑ i : Fin 2, v i * eval q (pderiv i g) = 0 := by
    rw [Fin.sum_univ_two, show g = p8 A B from rfl, partial₀, partial₁]
    change (2 * q 1) * (3 * q₀ ^ 2 + A) + (3 * q₀ ^ 2 + A) * (-2 * q 1) = 0
    ring
  have hvT : ∑ i : Fin 2, v i * eval r (pderiv i g) ≠ 0 := by
    rw [Fin.sum_univ_two, show g = p8 A B from rfl, partial₀, partial₁]
    change (2 * q 1) * (3 * r₀ ^ 2 + A) + (3 * q₀ ^ 2 + A) * (-2 * r 1) ≠ 0
    have hz : (2 * q 1) * (3 * r₀ ^ 2 + A) + (3 * q₀ ^ 2 + A) * (-2 * r 1) =
        (-2 * r 1) * (q₀ - r₀) ^ 2 := by
      linear_combination (2 * q 1) * hR + (-2 * r 1) * hQ
    rw [hz]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hry) (pow_ne_zero _ (sub_ne_zero.mpr hrq.symm))
  have hne {x : ℂ} (hx : eval (chordPoint e s x) g = 0) : x ≠ e 0 := by
    intro h
    apply he
    have heq : chordPoint e s x = e := by subst x; funext i; fin_cases i <;> simp [chordPoint]
    exact heq ▸ hx
  let Δ := e 0 - q₀
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr (hne hq).symm
  let t : ℂ := (r₀ - q₀) / Δ
  have ht : Δ * t = r₀ - q₀ := mul_div_cancel₀ _ hΔ
  have hparam : q₀ + Δ * t = r₀ := by rw [ht]; ring
  have ht₀ : t ≠ 0 := div_ne_zero (sub_ne_zero.mpr hrq) hΔ
  have ht₁ : t ≠ 1 := by
    intro heq
    apply hne hr
    rw [heq, mul_one] at ht
    dsimp [Δ] at ht
    linear_combination -ht
  have hr' : along q e t = r := by rw [show q = chordPoint e s q₀ from rfl, p292, hparam]
  let U := Polynomial.C q₀ + Polynomial.C Δ * Polynomial.X
  let L := U - Polynomial.C r₀
  let M := U - Polynomial.C q₀
  have hpencil : pencil g e q = L ^ 2 * M := by
    apply Polynomial.funext
    intro a
    rw [p80]
    change eval (along (chordPoint e s q₀) e a) g = _
    rw [p292, ← chord_eval, hP]
    simp [L, M, U, Δ]
  have hL : L.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le ..).trans (max_le
      ((Polynomial.natDegree_add_le ..).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans
        Polynomial.natDegree_X_le))) (by simp))
  have hM : M.natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le ..).trans (max_le
      ((Polynomial.natDegree_add_le ..).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans
        Polynomial.natDegree_X_le))) (by simp))
  have hcL : L.coeff 1 = Δ := by simp [L, U]
  have hcM : M.coeff 1 = Δ := by simp [M, U]
  have hlead : (pencil g e q).coeff 3 ≠ 0 := by
    rw [hpencil, show (3 : ℕ) = 2 + 1 by decide,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (Polynomial.natDegree_pow_le_of_le 2 hL) hM,
      Polynomial.coeff_pow_of_natDegree_le (m := 2) hL, hcL, hcM]
    exact mul_ne_zero (pow_ne_zero _ hΔ) hΔ
  have hder : (pencil g e q).derivative.eval t = 0 := by
    have hrt : L.eval t = 0 := by
      change ((Polynomial.C q₀ + Polynomial.C Δ * Polynomial.X) - Polynomial.C r₀).eval t = 0
      rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hparam, sub_self]
    rw [hpencil]
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow, hrt]
  exact ⟨q, p766 hd hq hqreg v hv ht₀ ht₁
    (hr' ▸ hr) hder hlead (hr' ▸ hvT)⟩
theorem p397 (A B : ℂ) (e : CPoint) (s r q : ℂ)
    (hP : p6 A B (e 0) (e 1) s = (Polynomial.X - Polynomial.C r) ^ 2 * (Polynomial.X - Polynomial.C q))
    (havoid : ∀ x : ℂ, x ^ 3 + A * x + B = 0 → 3 * x ^ 2 + A = 0 → chordPoint e s x 1 ≠ 0) :
    chordPoint e s r 1 ≠ 0 := by
  intro h
  have he : (p6 A B (e 0) (e 1) s).eval r = 0 := by rw [hP]; simp
  have hd : (p6 A B (e 0) (e 1) s).derivative.eval r = 0 := by
    rw [hP]
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  rw [chord_eval, p240, h, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  rw [p166, h, mul_zero, sub_zero] at hd
  exact havoid r he hd h
theorem p629 (A B : ℂ) (e : CPoint)
    (he : eval e (p8 A B) ≠ 0)
    (hvert : e 0 ^ 3 + A * e 0 + B ≠ 0)
    (hsmooth : ∀ x : ℂ, x ^ 3 + A * x + B = 0 → 3 * x ^ 2 + A ≠ 0)
    (hntr : ∀ s x : ℂ, p6 A B (e 0) (e 1) s ≠ (Polynomial.X - Polynomial.C x) ^ 3) :
    ∃ q, p76 (p8 A B) e q := by
  obtain ⟨s, r, q, hne, hP⟩ := p636 A B (e 0) (e 1) hvert hntr
  have hr := p397 A B e s r q hP (fun x hx hd => False.elim (hsmooth x hx hd))
  exact p386 A B e he s r q hne hP hr
end A5Round3
end
section
namespace A5Round3
open A5Round2 Polynomial
open scoped Polynomial Classical
private theorem p313 {R : Type*} [CommRing R] (a b c d k : R) :
    p24 a b c d = p24 a
      (b + 3 * a * k) (c + 2 * b * k + 3 * a * k ^ 2)
      (d + c * k + b * k ^ 2 + a * k ^ 3) := by
  unfold p24
  ring
private theorem p296 {A B r : ℂ}
    (hr : r ^ 3 + A * r + B = 0) (hd : 3 * r ^ 2 + A = 0) :
    A = -3 * r ^ 2 ∧ B = 2 * r ^ 3 := by
  refine ⟨?_, ?_⟩
  · linear_combination hd
  · linear_combination hr - r * hd
private theorem p464 {A B r z : ℂ}
    (hr : r ^ 3 + A * r + B = 0) (hd : 3 * r ^ 2 + A = 0)
    (hz : z ^ 3 + A * z + B = 0) (hdz : 3 * z ^ 2 + A = 0) : z = r := by
  have hs : (z - r) * (z + r) = 0 := by
    linear_combination (1 / 3 : ℂ) * hdz - (1 / 3 : ℂ) * hd
  rcases mul_eq_zero.mp hs with he | he
  · exact sub_eq_zero.mp he
  · have he' : z = -r := eq_neg_iff_add_eq_zero.mpr he
    obtain ⟨hA, hB⟩ := p296 hr hd
    rw [he', hA, hB] at hz
    have hx : (4 : ℂ) * r ^ 3 = 0 := by linear_combination hz
    have hzero : r = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
      ((mul_eq_zero.mp hx).resolve_left (by norm_num))
    simpa [hzero] using he'
set_option maxHeartbeats 700000 in
private theorem p770 {A B u v r : ℂ}
    (hr : r ^ 3 + A * r + B = 0) (hdr : 3 * r ^ 2 + A = 0)
    (hu : u ^ 3 + A * u + B ≠ 0)
    (hntr : ∀ s x : ℂ, p6 A B u v s ≠ (X - C x) ^ 3) :
    (p54 A B u v).rootMultiplicity (v / (u - r)) ≤ 3 := by
  obtain ⟨hA, hB⟩ := p296 hr hdr
  let d := u - r
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => hu (h.symm ▸ hr))
  let s := v / d
  have hv : s * d = v := div_mul_cancel₀ v hd
  have hn : 3 * r - s ^ 2 ≠ 0 := by
    intro h
    apply hntr s r
    apply Polynomial.funext
    intro x
    rw [p183]
    have hline : v + s * (x - u) = s * (x - r) := by dsimp only [d] at hv; linear_combination -hv
    rw [hline, hA, hB, mul_pow, ← sub_eq_zero.mp h]
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    ring
  let m : ℂ[X] := X + C s
  let b : ℂ[X] := C (3 * r) - m ^ 2
  let c : ℂ[X] := C (2 * d) * m
  let a₀ : ℂ[X] := C (-(d ^ 2))
  have hb : b.eval 0 ≠ 0 := by simpa [b, m] using hn
  have hnorm : (p54 A B u v).comp (X + C s) =
      p24 1 b (X * c) (X ^ 2 * a₀) := by
    apply Polynomial.funext
    intro t
    let w := t + s
    have hshift := p313 (1 : ℂ) (-(w ^ 2)) (A - 2 * w * (v - u * w))
      (B - (v - u * w) ^ 2) r
    have hb' : -(w ^ 2) + 3 * 1 * r = 3 * r - w ^ 2 := by ring
    have hc' : A - 2 * w * (v - u * w) + 2 * (-(w ^ 2)) * r + 3 * 1 * r ^ 2 =
        t * (2 * d * w) := by
      rw [hA, ← hv]
      dsimp only [w, d]
      ring
    have hd' : B - (v - u * w) ^ 2 + (A - 2 * w * (v - u * w)) * r +
        (-(w ^ 2)) * r ^ 2 + 1 * r ^ 3 = t ^ 2 * -(d ^ 2) := by
      rw [hA, hB, ← hv]
      dsimp only [w, d]
      ring
    rw [hb', hc', hd'] at hshift
    simp only [eval_comp, p54, p43, p40,
      p48, p24, eval_add, eval_sub, eval_mul, eval_neg, eval_pow,
      eval_one, eval_X, eval_C, eval_ofNat, b, c, a₀, m]
    simpa only [p24] using hshift
  change (p54 A B u v).rootMultiplicity s ≤ 3
  rw [rootMultiplicity_eq_rootMultiplicity, hnorm]
  by_cases hr₀ : r = 0
  · have hs : s ≠ 0 := by intro h; exact hn (by simp [h, hr₀])
    let k := d / s
    have hk : k ≠ 0 := div_ne_zero hd hs
    have hks : (C s : ℂ[X]) * C k = C d := by rw [← map_mul, mul_div_cancel₀ _ hs]
    let w : ℂ[X] := C k * X
    let b' := b + 3 * w
    let c' : ℂ[X] := C (3 * k ^ 2) - 2 * m * C k
    let d' : ℂ[X] := C (k ^ 3) - X * C (k ^ 2)
    have hshift := p313 (1 : ℂ[X]) b (X * c) (X ^ 2 * a₀) w
    have hb' : b' = b + 3 * 1 * w := by simp [b']
    have hc' : X * c + 2 * b * w + 3 * 1 * w ^ 2 = X ^ 2 * c' := by
      dsimp only [b, c, w, c', m]
      simp only [hr₀, mul_zero, map_zero, zero_sub, map_mul, map_pow, map_ofNat]
      rw [← hks]
      ring
    have hd' : X ^ 2 * a₀ + X * c * w + b * w ^ 2 + 1 * w ^ 3 = X ^ 3 * d' := by
      dsimp only [a₀, b, c, w, d', m]
      simp only [hr₀, mul_zero, map_zero, zero_sub, map_mul, map_pow, map_ofNat, map_neg]
      rw [← hks]
      ring
    rw [← hb', hc', hd'] at hshift
    have hb0 : b'.eval 0 ≠ 0 := by simpa [b', w] using hb
    have hd0 : d'.eval 0 ≠ 0 := by simpa [d'] using pow_ne_zero 3 hk
    rw [hshift, p540 _ _ _ _ hb0 hd0]
  · have hcone : (c.eval 0) ^ 2 - 4 * b.eval 0 * a₀.eval 0 ≠ 0 := by
      have hx : (c.eval 0) ^ 2 - 4 * b.eval 0 * a₀.eval 0 = 12 * r * d ^ 2 := by
        simp [b, c, a₀, m]
        ring
      rw [hx]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hr₀) (pow_ne_zero _ hd)
    rw [p541 _ _ _ _ hb hcone]
    decide
private theorem p622 {P : ℂ[X]} (hd : P.natDegree = 6) (s : ℂ)
    (hs : P.rootMultiplicity s ≤ 3) : ∃ t ≠ s, P.eval t = 0 := by
  classical
  have hn : P ≠ 0 := by rintro rfl; simp at hd
  by_contra! h
  have hx : P.roots.count s = P.roots.card := Multiset.count_eq_card.mpr (fun t ht => by
    by_contra he
    exact h t (Ne.symm he) ((mem_roots hn).mp ht))
  rw [count_roots, ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hd] at hx
  omega
theorem p630 (A B : ℂ) (e : CPoint)
    (he : MvPolynomial.eval e (p8 A B) ≠ 0)
    (hu : e 0 ^ 3 + A * e 0 + B ≠ 0)
    (hntr : ∀ s x : ℂ, p6 A B (e 0) (e 1) s ≠ (X - C x) ^ 3) :
    ∃ q, p76 (p8 A B) e q := by
  by_cases hsing : ∃ r : ℂ, r ^ 3 + A * r + B = 0 ∧ 3 * r ^ 2 + A = 0
  · obtain ⟨r, hr, hdr⟩ := hsing
    let v := e 1 / (e 0 - r)
    let D := p54 A B (e 0) (e 1)
    have hd : D.natDegree = 6 := p446 A B _ _ hu
    have hbound := p770 hr hdr hu hntr
    obtain ⟨s, hs, hs0⟩ := p622 hd v hbound
    let P := p6 A B (e 0) (e 1) s
    have hm := p445 A B (e 0) (e 1) s
    have hδ := (p335 A B (e 0) (e 1) s).symm.trans hs0
    have hn (x : ℂ) : P ≠ C P.leadingCoeff * (X - C x) ^ 3 := by
      change p6 A B (e 0) (e 1) s ≠ _
      rw [show P.leadingCoeff = 1 from hm.leadingCoeff, C_1, one_mul]
      exact hntr s x
    obtain ⟨x, q, hne, hP⟩ := p430 P (p282 ..) hδ hn
    rw [show P.leadingCoeff = 1 from hm.leadingCoeff, C_1, one_mul] at hP
    have hxr := p397 A B e s x q hP (by
      intro z hz hdz h0
      have heq := p464 hr hdr hz hdz
      subst z
      apply hs
      change s = e 1 / (e 0 - r)
      have hne' : e 0 - r ≠ 0 := sub_ne_zero.mpr (by
        intro he'
        apply hu
        rw [he']
        exact hr)
      apply (eq_div_iff hne').mpr
      change e 1 + s * (r - e 0) = 0 at h0
      linear_combination -h0)
    exact p386 A B e he s x q hne hP hxr
  · exact p629 A B e he hu
      (fun x hx hdx => hsing ⟨x, hx, hdx⟩) hntr
end A5Round3
end
section
namespace A5Round3
open A5Round2 EuclideanGeometry MvPolynomial
open scoped Affine Classical Polynomial
noncomputable def p90 (A B : ℂ) : ℂ[X] :=
  Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B
private noncomputable def p140 (A B : ℂ) : ℂ[X] :=
  Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C (6 * A) * Polynomial.X ^ 2 +
    Polynomial.C (12 * B) * Polynomial.X - Polynomial.C (A ^ 2)
theorem p161 (A B : ℂ) : (p90 A B).natDegree = 3 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold p90
    compute_degree
  · unfold p90
    norm_num [Polynomial.coeff_C_mul]
private theorem p368 (A B : ℂ) : (p140 A B).natDegree = 4 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · unfold p140
    compute_degree
  · unfold p140
    norm_num only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, if_pos, if_neg, reduceCtorEq, mul_one, mul_zero,
      add_zero, sub_zero]
private theorem p201 (w : ℂ) : ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C w).natDegree = 2 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree
  · norm_num [Polynomial.coeff_X_pow]
private theorem root_card (p : ℂ[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
private theorem root_mem {p : ℂ[X]} (h : 0 < p.natDegree) {x : ℂ} (hx : p.eval x = 0) :
    x ∈ p.roots.toFinset := by
  have hn : p ≠ 0 := fun h0 => by simp [h0] at h
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hx)
private theorem p790 (A B : ℂ) (e : CPoint) (s x : ℂ)
    (h : p6 A B (e 0) (e 1) s = (Polynomial.X - Polynomial.C x) ^ 3) :
    let y := chordPoint e s x 1
    y ^ 2 = x ^ 3 + A * x + B ∧
      3 * x ^ 2 + A = 2 * s * y ∧ s ^ 2 = 3 * x := by
  have hv : (p6 A B (e 0) (e 1) s).eval x = 0 := by rw [h]; simp
  have hd : (p6 A B (e 0) (e 1) s).derivative.eval x = 0 := by
    rw [h]
    simp [Polynomial.derivative_pow]
  rw [p183] at hv
  rw [p166] at hd
  refine ⟨(sub_eq_zero.mp hv).symm, sub_eq_zero.mp hd, ?_⟩
  have hl : (p6 A B (e 0) (e 1) s).coeff 2 = -(s ^ 2) := by
    dsimp only [p6]
    norm_num only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, if_pos, if_neg, reduceCtorEq, mul_zero, mul_one, add_zero, zero_add]
  have hp : (Polynomial.X - Polynomial.C x) ^ 3 =
      Polynomial.X ^ 3 + Polynomial.C (-3 * x) * Polynomial.X ^ 2 +
        Polynomial.C (3 * x ^ 2) * Polynomial.X - Polynomial.C (x ^ 3) := by
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    ring
  rw [h, hp] at hl
  norm_num only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, if_pos, if_neg, reduceCtorEq,
    mul_zero, mul_one, add_zero, zero_add, sub_zero] at hl
  linear_combination hl
private def axisStart (r : ℂ) : CPoint := ![r, 0]
private def axisEnd (r : ℂ) : CPoint := ![r, 1]
private def flexStart (r y : ℂ) : CPoint := ![r, y]
private def flexEnd (r y s : ℂ) : CPoint := ![r + 1, y + s]
private theorem p684 (e : ℝ²) : lift e ∈ line[ℂ, axisStart (lift e 0), axisEnd (lift e 0)] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨lift e 1, ?_⟩
  funext i
  fin_cases i <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, axisStart, axisEnd]
private theorem p685 (e : ℝ²) (r s : ℂ) :
    let y := chordPoint (lift e) s r 1
    lift e ∈ line[ℂ, flexStart r y, flexEnd r y s] := by
  dsimp only
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨lift e 0 - r, ?_⟩
  funext i
  fin_cases i
  · change (lift e 0 - r) * (r + 1 - r) + r = lift e 0
    ring
  · change (lift e 0 - r) * ((lift e 1 + s * (r - lift e 0) + s) -
      (lift e 1 + s * (r - lift e 0))) + (lift e 1 + s * (r - lift e 0)) = lift e 1
    ring
set_option maxHeartbeats 1000000 in
theorem p628 (W : Finset ℝ²) (hW : NoFive W)
    (A B : ℂ) :
    ∃ E : Finset ℝ², E ⊆ W ∧ (W \ E).card ≤ 76 ∧
      ∀ e ∈ E, eval (lift e) (p8 A B) ≠ 0 →
        ∃ q, p76 (p8 A B) (lift e) q := by
  let U := (p90 A B).roots.toFinset
  let R := (p140 A B).roots.toFinset
  let axes : Finset ℝ² := U.biUnion (fun r => W.filter (fun e => lift e ∈ line[ℂ, axisStart r, axisEnd r]))
  let Y (r : ℂ) := ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C (r ^ 3 + A * r + B)).roots.toFinset
  let M (r : ℂ) := ((Polynomial.X : ℂ[X]) ^ 2 - Polynomial.C (3 * r)).roots.toFinset
  let rows := R.sigma (fun r => (Y r).product (M r))
  let trace (a : Σ _ : ℂ, ℂ × ℂ) :=
    W.filter (fun e => lift e ∈ line[ℂ, flexStart a.1 a.2.1, flexEnd a.1 a.2.1 a.2.2])
  let flex := rows.biUnion trace
  have hU : U.card ≤ 3 := (root_card _).trans (p161 A B).le
  have hR : R.card ≤ 4 := (root_card _).trans (p368 A B).le
  have hY (r : ℂ) : (Y r).card ≤ 2 := (root_card _).trans (p201 _).le
  have hM (r : ℂ) : (M r).card ≤ 2 := (root_card _).trans (p201 _).le
  have haxes : axes.card ≤ 12 := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _r ∈ U, 4 := Finset.sum_le_sum fun r _ => p165 hW (axisStart r) (axisEnd r)
      _ = 4 * U.card := by simp [Nat.mul_comm]
      _ ≤ 12 := by omega
  have hrows : rows.card ≤ 16 := by
    rw [show rows = R.sigma (fun r => (Y r).product (M r)) from rfl, Finset.card_sigma]
    calc
      _ ≤ ∑ _r ∈ R, 4 := Finset.sum_le_sum fun r _ => by
        change ((Y r) ×ˢ (M r)).card ≤ 4
        rw [Finset.card_product]
        exact Nat.mul_le_mul (hY r) (hM r)
      _ = 4 * R.card := by simp [Nat.mul_comm]
      _ ≤ 16 := by omega
  have hflex : flex.card ≤ 64 := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _r ∈ rows, 4 := Finset.sum_le_sum fun a _ => p165 hW _ _
      _ = 4 * rows.card := by simp [Nat.mul_comm]
      _ ≤ 64 := by omega
  let E := W \ (axes ∪ flex)
  refine ⟨E, Finset.sdiff_subset .., ?_, ?_⟩
  · have hsub : W \ E ⊆ axes ∪ flex := by
      intro p hp
      obtain ⟨hpW, hpE⟩ := Finset.mem_sdiff.mp hp
      by_contra hn
      exact hpE (Finset.mem_sdiff.mpr ⟨hpW, hn⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add haxes hflex))
  · intro e he hext
    obtain ⟨heW, heNot⟩ := Finset.mem_sdiff.mp he
    apply p630 A B (lift e) hext ?_ ?_
    · intro hz
      apply heNot
      apply Finset.mem_union_left
      have hm : lift e 0 ∈ U := root_mem (by rw [p161]; decide) (by
        simpa [p90] using hz)
      exact Finset.mem_biUnion.mpr ⟨_, hm, Finset.mem_filter.mpr ⟨heW, p684 e⟩⟩
    · intro s x h
      let y := chordPoint (lift e) s x 1
      obtain ⟨hy, ht, hm⟩ := p790 A B (lift e) s x h
      have hx := p798 A B x y s hy ht hm
      have hx' : x ∈ R := root_mem (by rw [p368]; decide) (by simpa [p140] using hx)
      have hy' : y ∈ Y x := root_mem (by rw [p201]; decide) (by
        simpa using (sub_eq_zero.mpr hy))
      have hm' : s ∈ M x := root_mem (by rw [p201]; decide) (by
        simpa using (sub_eq_zero.mpr hm))
      apply heNot
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨⟨x, y, s⟩, Finset.mem_sigma.mpr ⟨hx', Finset.mem_product.mpr ⟨hy', hm'⟩⟩,
        Finset.mem_filter.mpr ⟨heW, p685 e x s⟩⟩
end A5Round3
end
section
namespace A5Round3
open A5Round2 EuclideanGeometry MvPolynomial
open scoped Affine Classical Polynomial Polynomial.Bivariate
private theorem p679 {R : Type*} [CommRing R] [IsDomain R]
    (d : R) (hd : ¬ IsSquare d) : Irreducible ((Polynomial.X : R[X]) ^ 2 - Polynomial.C d) := by
  let P : R[X] := Polynomial.X ^ 2 - Polynomial.C d
  have hdeg : P.natDegree = 2 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact (Polynomial.natDegree_sub_le ..).trans
          (max_le (Polynomial.natDegree_X_pow_le 2) (by simp))
    · simp [P, Polynomial.coeff_X_pow]
  have hm : P.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]; simp [P, Polynomial.coeff_X_pow]
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨fun h => by rw [h, Polynomial.natDegree_one] at hdeg; omega, ?_⟩
  intro f g hf hg hprod
  by_contra! h
  have hd' := hf.natDegree_mul hg
  rw [hprod, hdeg] at hd'
  have hdf : f.natDegree = 1 := by omega
  have hdg : g.natDegree = 1 := by omega
  let a := f.coeff 0
  let b := g.coeff 0
  rw [hf.eq_X_add_C hdf, hg.eq_X_add_C hdg] at hprod
  have h1 := congrArg (fun p : R[X] => p.coeff 1) hprod
  have h0 := congrArg (fun p : R[X] => p.eval 0) hprod
  have hab : a + b = 0 := by
    have he : ((Polynomial.X : R[X]) + Polynomial.C a) * (Polynomial.X + Polynomial.C b) =
        Polynomial.X ^ 2 + Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
      simp only [map_add, map_mul]
      ring
    change (((Polynomial.X : R[X]) + Polynomial.C a) * (Polynomial.X + Polynomial.C b)).coeff 1 = P.coeff 1 at h1
    rw [he] at h1
    norm_num only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      if_true, if_false, reduceCtorEq, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h1
    exact h1
  have hd0 : a * b = -d := by
    change (((Polynomial.X : R[X]) + Polynomial.C a) * (Polynomial.X + Polynomial.C b)).eval 0 = P.eval 0 at h0
    simpa [P] using h0
  have hbn : b = -a := eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hab)
  apply hd
  refine ⟨a, ?_⟩
  rw [hbn, mul_neg, neg_inj] at hd0
  exact hd0.symm
theorem p765 (A B : ℂ) : Irreducible (p8 A B) := by
  let d := p90 A B
  have hd : ¬ IsSquare d := by
    rintro ⟨q, he⟩
    have hn : q ≠ 0 := fun h => by
      have hdeg := p161 A B
      rw [show p90 A B = d from rfl, he, h, zero_mul, Polynomial.natDegree_zero] at hdeg
      omega
    have hdeg := Polynomial.natDegree_mul hn hn
    rw [← he, show d.natDegree = 3 from p161 A B] at hdeg
    omega
  have hi : Irreducible ((Polynomial.X : ℂ[X][Y]) ^ 2 - Polynomial.C d) :=
    p679 d hd
  have hpoly : Erdos101Incidence.bivariate (p8 A B) =
      -((Polynomial.X : ℂ[X][Y]) ^ 2 - Polynomial.C d) := by
    apply Polynomial.ext
    intro j
    apply Polynomial.funext
    intro x
    have h : (Erdos101Incidence.bivariate (p8 A B)).map (Polynomial.evalRingHom x) =
        (-((Polynomial.X : ℂ[X][Y]) ^ 2 - Polynomial.C d)).map (Polynomial.evalRingHom x) := by
      apply Polynomial.funext
      intro y
      rw [Polynomial.map_evalRingHom_eval, Polynomial.map_evalRingHom_eval,
        Erdos101Incidence.eval_bivariate, p240]
      simp [d, p90, Polynomial.evalEval_C]
    simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using
      congrArg (fun P : ℂ[X] => P.coeff j) h
  apply (MulEquiv.irreducible_iff (Erdos101Incidence.p30 (K := ℂ)).toMulEquiv).mp
  change Irreducible (Erdos101Incidence.bivariate (p8 A B))
  rw [hpoly]
  have ha : Associated ((Polynomial.X : ℂ[X][Y]) ^ 2 - Polynomial.C d)
      (-((Polynomial.X : ℂ[X][Y]) ^ 2 - Polynomial.C d)) := ⟨-1, by simp⟩
  exact ha.irreducible hi
theorem p764 (A B : ℂ) : (p8 A B).totalDegree = 3 := by
  apply le_antisymm (p319 A B)
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 3
  have hm : (p8 A B).coeff m = 1 := by
    simp only [p8, MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
    have h₂ : (Finsupp.single 0 3 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
      intro he; have h := DFunLike.congr_fun he 0; simp at h
    have h₃ : (Finsupp.single 0 3 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := by
      intro he; have h := DFunLike.congr_fun he 0; simp at h
    have h₀ : (Finsupp.single 0 3 : Fin 2 →₀ ℕ) ≠ 0 := by simp
    simp [m, Ne.symm h₀, Ne.symm h₂, Ne.symm h₃]
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hm ▸ one_ne_zero))
  simpa [m, Finsupp.sum_single_index] using hle
noncomputable def p65 (A B : ℝ) : RPoly :=
  X 0 ^ 3 + C A * X 0 + C B - X 1 ^ 2
private theorem p695 (A B : ℝ) :
    MvPolynomial.map Complex.ofRealHom (p65 A B) = p8 A B := by
  simp [p65, p8]
theorem p450 (W : Finset ℝ²) (hW : NoFive W)
    (A B : ℝ) (L : Finset RLine)
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (W.filter (fun p => p ∈ l ∧ eval p (p65 A B) = 0)).card = 3) :
    A5DoubleGridSplit.p207 141 W L := by
  let G := p65 A B
  have hmap : MvPolynomial.map Complex.ofRealHom G = p8 A B := p695 A B
  have hGi : Irreducible (MvPolynomial.map Complex.ofRealHom G) := hmap.symm ▸ p765 A B
  have hGd : G.totalDegree = 3 := (p66 G).symm.trans
    ((congrArg totalDegree hmap).trans (p764 A B))
  obtain ⟨S, _, hS, hmarkers⟩ := p628 W hW (A : ℂ) (B : ℂ)
  let E := offCurve W G ∩ S
  have hE : E ⊆ offCurve W G := Finset.inter_subset_left
  have hdel : (offCurve W G \ E).card ≤ 76 := by
    apply (Finset.card_le_card (t := W \ S) ?_).trans hS
    intro e he
    obtain ⟨heW, hn⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp heW).1, fun hs => hn (Finset.mem_inter.mpr ⟨heW, hs⟩)⟩
  have hlocal : p286 76 W G := by
    refine ⟨E, hE, hdel, ?_⟩
    intro e he
    obtain ⟨heOff, heS⟩ := Finset.mem_inter.mp he
    rw [hmap]
    apply hmarkers e heS
    rw [← hmap, p101, ne_eq, Complex.ofReal_eq_zero]
    intro hz
    obtain ⟨heW, heNot⟩ := Finset.mem_sdiff.mp heOff
    exact heNot (Finset.mem_filter.mpr ⟨heW, hz⟩)
  exact p753 W hW G hGd hGi L hL
    (p780 W hW G hGd hGi hlocal)
end A5Round3
end

section
open EuclideanGeometry MvPolynomial
open scoped Classical
private theorem short_seeded_density (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ W : Finset ℝ², N ≤ W.card → NoFive W →
    ∀ (a b : ℝ) (B : Finset SampleLine),
      (∀ L ∈ B, Seeded W (A5Round3.p65 a b) L) →
      (B.card : ℝ) ≤ ε * (W.card : ℝ)^2 := by
  obtain ⟨N, hN⟩ :=
    A5DoubleGridSplit.p527 141 A5Round2.p452 A5Split.proveH4 ε hε
  exact ⟨N, fun W hn hw a b B hb => hN W hn hw B (A5Round3.p450 W hw a b B hb)⟩
end

namespace ScanFlex
/-
Real projective Weierstrass form for absolutely irreducible cubics.

A real flex gives a projective frame for the homogeneous cubic. Completing the
square and translating and scaling the affine coordinates gives the short form.
-/

section
open EuclideanGeometry MvPolynomial
open scoped Classical
abbrev BiPoly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K
end
section
namespace A5Round2
open EuclideanGeometry Finset MvPolynomial
open scoped Affine Classical ComplexConjugate
abbrev RPoly := BiPoly ℝ
theorem p66 (g : RPoly) :
    (MvPolynomial.map Complex.ofRealHom g).totalDegree = g.totalDegree := by
  simp only [MvPolynomial.totalDegree,
    support_map_of_injective _ (f := Complex.ofRealHom) Complex.ofReal_injective]
end A5Round2
end
section
namespace A5Round3
open _root_.ScanFlex.A5Round2 EuclideanGeometry MvPolynomial
open scoped Affine Classical Polynomial Polynomial.Bivariate
noncomputable def p65 (A B : ℝ) : RPoly :=
  X 0 ^ 3 + C A * X 0 + C B - X 1 ^ 2
end A5Round3
end
section
namespace A5Round3
open _root_.ScanFlex.A5Round2 EuclideanGeometry Finset MvPolynomial
open scoped Affine Classical
def p208 : Prop :=
  ∀ (G : RPoly), G.totalDegree = 3 → Irreducible (MvPolynomial.map Complex.ofRealHom G) →
    ∃ (A B : ℝ) (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)),
      ∀ x : ℝ², (φ (1, x)).1 ≠ 0 → (eval x G = 0 ↔
        eval (((φ (1, x)).1)⁻¹ • (φ (1, x)).2) (p65 A B) = 0)
end A5Round3
end
section
namespace A5Round3
open _root_.ScanFlex.A5Round2 EuclideanGeometry MvPolynomial
open scoped Classical
private noncomputable def p431 (s t m n : ℝ) (hs : s ≠ 0) :
    (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²) where
  toFun p := (p.1, WithLp.toLp 2 ![s * p.2 0 + t * p.1,
    s * (p.2 1 + m * p.2 0 + n * p.1)])
  invFun p := (p.1, WithLp.toLp 2 ![(p.2 0 - t * p.1) / s,
    p.2 1 / s - m * ((p.2 0 - t * p.1) / s) - n * p.1])
  left_inv p := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i
      · simp
        field_simp
      · simp
        field_simp
        ring
  right_inv p := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> simp <;> field_simp <;> ring
  map_add' p q := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' c p := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring
def p184 (a b c d e f g x y : ℝ) : ℝ :=
  a * x ^ 3 + (b * x + c) * y + d * y ^ 2 + e * x ^ 2 + f * x + g
theorem p592 (a b c d e f g : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    ∃ (A B : ℝ) (η : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)),
      (∀ p, (η p).1 = p.1) ∧
      ∀ x : ℝ², p184 a b c d e f g (x 0) (x 1) = 0 ↔
        eval (η (1, x)).2 (p65 A B) = 0 := by
  let m := b / (2 * d)
  let n := c / (2 * d)
  let s := -a / d
  let u := m ^ 2 - e / d
  let v := 2 * m * n - f / d
  let w := n ^ 2 - g / d
  have hs : s ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hd
  refine ⟨s * v - u ^ 2 / 3, 2 * u ^ 3 / 27 - s * v * u / 3 + s ^ 2 * w,
    p431 s (u / 3) m n hs, fun _ => rfl, ?_⟩
  intro x
  have hcomplete :
      eval (p431 s (u / 3) m n hs (1, x)).2
        (p65 (s * v - u ^ 2 / 3) (2 * u ^ 3 / 27 - s * v * u / 3 + s ^ 2 * w)) =
      -(s ^ 2 / d) * p184 a b c d e f g (x 0) (x 1) := by
    change eval (WithLp.toLp 2 ![s * x 0 + u / 3 * 1, s * (x 1 + m * x 0 + n * 1)] : ℝ²)
      (p65 _ _) = _
    simp [p65, p184, u, v, w, s, m, n]
    field_simp
    ring
  rw [hcomplete, mul_eq_zero]
  simp [hs, hd]
def p290 : Prop :=
  ∀ (G : RPoly), G.totalDegree = 3 → Irreducible (MvPolynomial.map Complex.ofRealHom G) →
    ∃ (a b c d e f g : ℝ) (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)), a ≠ 0 ∧ d ≠ 0 ∧
      ∀ x : ℝ², (φ (1, x)).1 ≠ 0 → (eval x G = 0 ↔
        let y : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
        p184 a b c d e f g (y 0) (y 1) = 0)
theorem p763 (flexCharts : p290) :
    p208 := by
  intro G hd hg
  obtain ⟨a, b, c, d, e, f, g, φ, ha, hd', hφ⟩ := flexCharts G hd hg
  obtain ⟨A, B, η, hη, hcomplete⟩ := p592 a b c d e f g ha hd'
  refine ⟨A, B, φ.trans η, ?_⟩
  intro x hx
  change (η (φ (1, x))).1 ≠ 0 at hx
  rw [hη] at hx
  have hnorm : (η (1, ((φ (1, x)).1)⁻¹ • (φ (1, x)).2)).2 =
      ((η (φ (1, x))).1)⁻¹ • (η (φ (1, x))).2 := by
    have h : ((1 : ℝ), ((φ (1, x)).1)⁻¹ • (φ (1, x)).2) =
        ((φ (1, x)).1)⁻¹ • φ (1, x) := by
      apply Prod.ext
      · simp [inv_mul_cancel₀ hx]
      · rfl
    rw [h, map_smul, hη]
    rfl
  change eval x G = 0 ↔ eval (((η (φ (1, x))).1)⁻¹ • (η (φ (1, x))).2) (p65 A B) = 0
  rw [← hnorm]
  exact (hφ x hx).trans (hcomplete _)
end A5Round3
end
section
namespace A5Round4
private def hemisphere (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2, max (1 - |p.1| - |p.2|) 0)
private theorem p673 (p : ℝ × ℝ) : hemisphere p ≠ 0 := by
  rintro h
  have hx := congrArg Prod.fst h
  have hy := congrArg (Prod.fst ∘ Prod.snd) h
  change p.1 = 0 at hx
  change p.2 = 0 at hy
  have hz := congrArg (Prod.snd ∘ Prod.snd) h
  change max (1 - |p.1| - |p.2|) 0 = 0 at hz
  norm_num [hx, hy] at hz
private def p23 (t : ℝ) : ℝ × ℝ :=
  (1 - 2 * t, 1 - |1 - 2 * t|)
private theorem p672 {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    hemisphere (-p23 t) = -hemisphere (p23 t) := by
  have hc : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hz : (hemisphere (p23 t)).2.2 = 0 := by
    change max (1 - abs (1 - 2 * t) - abs (1 - abs (1 - 2 * t))) 0 = 0
    rw [abs_of_nonneg (sub_nonneg.mpr hc), sub_self, max_self]
  have hzn : (hemisphere (-p23 t)).2.2 = 0 := by
    change max (1 - abs (-(1 - 2 * t)) - abs (-(1 - abs (1 - 2 * t)))) 0 = 0
    rw [abs_neg, abs_neg]
    exact hz
  exact Prod.ext rfl (Prod.ext rfl (by simpa only [Prod.snd_neg, hz, neg_zero] using hzn))
theorem p714 (f g : ℝ × ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfo : ∀ p, f (-p) = -f p) (hgo : ∀ p, g (-p) = -g p) :
    ∃ p ≠ 0, f p = 0 ∧ g p = 0 := by
  by_contra! h
  let z (p : ℝ × ℝ) : ℂ := ⟨f (hemisphere p), g (hemisphere p)⟩
  have hz (p) : z p ≠ 0 := by
    intro e
    exact h _ (p673 p) (congrArg Complex.re e) (congrArg Complex.im e)
  have hc : Continuous hemisphere := by unfold hemisphere; fun_prop
  have hz_eq (p) : z p = (f (hemisphere p) : ℂ) + (g (hemisphere p) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z]
  have hzcont : Continuous z := by
    simp only [show z = fun p => (f (hemisphere p) : ℂ) + (g (hemisphere p) : ℂ) * Complex.I from
      funext hz_eq]
    exact (Complex.continuous_ofReal.comp (hf.comp hc)).add
      ((Complex.continuous_ofReal.comp (hg.comp hc)).mul continuous_const)
  have hmem (p : ℝ × ℝ) : z p / (‖z p‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    change z p / (‖z p‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (hz p))
  let F : C(ℝ × ℝ, Circle) :=
    ⟨fun p => ⟨z p / (‖z p‖ : ℂ), hmem p⟩,
      Continuous.subtype_mk (hzcont.div (Complex.continuous_ofReal.comp hzcont.norm)
        (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz p)))) hmem⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F 0)
  obtain ⟨A, ⟨_, hA⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 a ha
  have hA' (p) : Circle.exp (A p) = F p := congrFun hA p
  let d (t : ℝ) := A (-p23 t) - A (p23 t)
  have hpath : Continuous p23 := by unfold p23; fun_prop
  have hd : Continuous d := (A.continuous.comp hpath.neg).sub (A.continuous.comp hpath)
  have hvalue {t : ℝ} (ht : t ∈ Set.Icc 0 1) : Circle.exp (d t) = -1 := by
    have hn : z (-p23 t) = -z (p23 t) := by
      change (⟨f (hemisphere (-p23 t)), g (hemisphere (-p23 t))⟩ : ℂ) = _
      rw [p672 ht, hfo, hgo]
      rfl
    apply Circle.coe_injective
    dsimp only [d]
    rw [Circle.exp_sub, hA', hA', Circle.coe_div, Circle.coe_neg, Circle.coe_one]
    change (z (-p23 t) / (‖z (-p23 t)‖ : ℂ)) /
      (z (p23 t) / (‖z (p23 t)‖ : ℂ)) = -1
    rw [hn, norm_neg, neg_div, neg_div, div_self
      (div_ne_zero (hz _) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz _))))]
  have hends : p23 1 = -p23 0 := by norm_num [p23]
  have hdends : d 1 = -d 0 := by simp [d, hends]
  have hm : (0 : ℝ) ≤ 1 := zero_le_one
  have hr : ∃ t ∈ Set.Icc (0 : ℝ) 1, d t = 0 := by
    rcases le_total (d 0) 0 with hle | hge
    · have hge' : 0 ≤ d 1 := by linarith
      obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hm hd.continuousOn ⟨hle, hge'⟩
      exact ⟨t, ht, hz⟩
    · have hle' : d 1 ≤ 0 := by linarith
      obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hm hd.continuousOn ⟨hle', hge⟩
      exact ⟨t, ht, hz⟩
  obtain ⟨t, ht, ht0⟩ := hr
  have he := hvalue ht
  rw [ht0, Circle.exp_zero] at he
  have he' := congrArg (fun c : Circle => (c : ℂ)) he
  norm_num [Circle.coe_neg, Circle.coe_one] at he'
end A5Round4
namespace A5Round4
open scoped Matrix BigOperators
abbrev Space := Fin 3 → ℝ
structure Cubic where
  polar : Space →ₗ[ℝ] Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ
  swap₁₂ : ∀ x y z, polar x y z = polar y x z
  swap₂₃ : ∀ x y z, polar x y z = polar x z y
namespace Cubic
variable (F : Cubic)
def value (p : Space) : ℝ := F.polar p p p
def gradient (p : Space) : Space →ₗ[ℝ] ℝ := F.polar p p
def Regular (p : Space) : Prop := F.gradient p ≠ 0
def NoLine : Prop :=
  ∀ u v : Space, LinearIndependent ℝ ![u, v] → ∃ s t : ℝ, F.value (s • u + t • v) ≠ 0
def IsFlex (p : Space) : Prop :=
  F.value p = 0 ∧ F.Regular p ∧ ∃ u, LinearIndependent ℝ ![u, p] ∧
    F.polar p p u = 0 ∧ F.polar p u u = 0
theorem swap₁₃ (x y z : Space) : F.polar x y z = F.polar z y x := by
  rw [F.swap₁₂ x y z, F.swap₂₃ y x z, F.swap₁₂ y z x]
private theorem polar_add₁ (p q u v : Space) :
  F.polar (p + q) u v = F.polar p u v + F.polar q u v := by simp
private theorem polar_add₂ (p q u v : Space) :
  F.polar u (p + q) v = F.polar u p v + F.polar u q v := by simp
private theorem polar_add₃ (p q u v : Space) :
  F.polar u v (p + q) = F.polar u v p + F.polar u v q := by simp
private theorem p735 (c : ℝ) (p u v : Space) :
  F.polar (c • p) u v = c * F.polar p u v := by simp [smul_eq_mul]
private theorem p736 (c : ℝ) (p u v : Space) :
  F.polar u (c • p) v = c * F.polar u p v := by simp [smul_eq_mul]
private theorem polar_smul₃ (c : ℝ) (p u v : Space) :
  F.polar u v (c • p) = c * F.polar u v p := by simp [smul_eq_mul]
theorem frame_expansion (u p w : Space) (x y z : ℝ) :
    F.value (x • u + y • p + z • w) =
      F.value u * x ^ 3 + F.value p * y ^ 3 + F.value w * z ^ 3 +
      3 * F.polar u u p * x ^ 2 * y + 3 * F.polar u u w * x ^ 2 * z +
      3 * F.polar p p u * y ^ 2 * x + 3 * F.polar p p w * y ^ 2 * z +
      3 * F.polar w w u * z ^ 2 * x + 3 * F.polar w w p * z ^ 2 * y +
      6 * F.polar u p w * x * y * z := by
  simp only [value, polar_add₁, polar_add₂, polar_add₃, p735, p736, polar_smul₃]
  rw [F.swap₁₂ u p u, F.swap₂₃ p u u, F.swap₁₂ w u u, F.swap₂₃ u w u,
    F.swap₁₂ p u p, F.swap₂₃ u p p, F.swap₁₂ w p p, F.swap₂₃ p w p,
    F.swap₁₂ u w w, F.swap₂₃ w u w, F.swap₁₂ p w w, F.swap₂₃ w p w,
    F.swap₂₃ u w p, F.swap₁₂ p u w, F.swap₁₃ w p u, F.swap₁₂ w u p, F.swap₁₃ p w u]
  simp only [F.swap₂₃ u w p, F.swap₁₃ u p p, F.swap₁₃ p u u]
  ring
theorem value_neg (p : Space) : F.value (-p) = -F.value p := by
  simp [value]
theorem value_continuous : Continuous F.value := by
  let b := Pi.basisFun ℝ (Fin 3)
  have h (p : Space) : p = p 0 • b 0 + p 1 • b 1 + p 2 • b 2 := by
    have h := b.sum_equivFun p
    simpa [b, Fin.sum_univ_three] using h.symm
  have h' : F.value = fun p => F.value (p 0 • b 0 + p 1 • b 1 + p 2 • b 2) :=
    funext (fun p => congrArg F.value (h p))
  rw [h']
  simp only [F.frame_expansion]
  fun_prop
noncomputable def hessian (b : Module.Basis (Fin 3) ℝ Space) (p : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => F.polar p (b i) (b j)
theorem hessian_det_neg (b : Module.Basis (Fin 3) ℝ Space) (p : Space) :
    (F.hessian b (-p)).det = -(F.hessian b p).det := by
  simp only [Matrix.det_fin_three, hessian, map_neg, LinearMap.neg_apply]
  ring
theorem hessian_det_continuous (b : Module.Basis (Fin 3) ℝ Space) :
    Continuous (fun p => (F.hessian b p).det) := by
  apply Continuous.matrix_det
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  exact (((LinearMap.applyₗ (R := ℝ) (b j)).comp (LinearMap.applyₗ (R := ℝ) (b i))).comp
    F.polar).continuous_of_finiteDimensional
private theorem exists_hessian_null (b : Module.Basis (Fin 3) ℝ Space) (p : Space)
    (hp : (F.hessian b p).det = 0) :
    ∃ u ≠ 0, ∀ v, F.polar p v u = 0 := by
  let L := Matrix.toLin' (F.hessian b p)
  have hL : LinearMap.det L = 0 := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3))]
    change (LinearMap.toMatrix' L).det = 0
    rw [LinearMap.toMatrix'_toLin']
    exact hp
  obtain ⟨c, hc, hcn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hL)
  let u := b.equivFun.symm c
  have hu : u ≠ 0 := fun e => hcn (b.equivFun.symm.injective (e.trans (map_zero _).symm))
  refine ⟨u, hu, fun v => ?_⟩
  have hu' (i) : F.polar p (b i) u = 0 := by
    have hi := congrFun (LinearMap.mem_ker.mp hc) i
    change (L c) i = 0 at hi
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at hi
    rw [show u = ∑ j, c j • b j from b.equivFun_symm_apply c, map_sum]
    simpa [hessian, smul_eq_mul, mul_comm] using hi
  calc
    F.polar p v u = F.polar p (∑ i, b.repr v i • b i) u :=
      congrArg (fun w => F.polar p w u) (b.sum_repr v).symm
    _ = 0 := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
        hu', smul_zero, Finset.sum_const_zero]
theorem isFlex_of_hessian_det (b : Module.Basis (Fin 3) ℝ Space) {p : Space}
    (hp : F.value p = 0) (hr : F.Regular p) (hh : (F.hessian b p).det = 0) :
    F.IsFlex p := by
  obtain ⟨u, hu, hker⟩ := F.exists_hessian_null b p hh
  have hpn : p ≠ 0 := by
    rintro rfl
    exact hr (by simp [gradient])
  have h₁ : F.polar p p u = 0 := hker p
  have h₂ : F.polar p u u = 0 := hker u
  refine ⟨hp, hr, u, linearIndependent_fin2.mpr ⟨hpn, ?_⟩, h₁, h₂⟩
  intro a ha
  change a • p = u at ha
  have ha0 : a ≠ 0 := by
    intro haz
    exact hu (by simpa [haz] using ha.symm)
  apply hr
  apply LinearMap.ext
  intro v
  specialize hker v
  rw [← ha, F.polar_smul₃, F.swap₂₃ p v p] at hker
  exact (mul_eq_zero.mp hker).resolve_left ha0
theorem exists_basis_of_flex (hn : F.NoLine) {p : Space} (hp : F.IsFlex p) :
    ∃ b : Module.Basis (Fin 3) ℝ Space,
      F.value (b 0) ≠ 0 ∧ F.polar (b 1) (b 1) (b 2) ≠ 0 ∧ F.value (b 1) = 0 ∧
        F.polar (b 1) (b 1) (b 0) = 0 ∧ F.polar (b 0) (b 0) (b 1) = 0 := by
  obtain ⟨hp, hr, u, hi, h₁, h₂⟩ := hp
  have h₂' : F.polar u u p = 0 := (F.swap₁₃ u u p).trans h₂
  obtain ⟨w, hw⟩ : ∃ w, F.gradient p w ≠ 0 := by
    by_contra! h
    exact hr (LinearMap.ext fun x => h x)
  have hpp : F.polar p p p = 0 := hp
  have hi' : LinearIndependent ℝ ![u, p, w] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at ha
    have he := congrArg (F.gradient p) ha
    simp [gradient, h₁, hpp, smul_eq_mul] at he
    have hz : a 2 = 0 := he.resolve_right hw
    have hred : a 0 • u + a 1 • p = 0 := by simpa [hz] using ha
    have hh := Fintype.linearIndependent_iff.mp hi ![a 0, a 1]
      (by simpa [Fin.sum_univ_two] using hred)
    fin_cases i
    · exact hh 0
    · exact hh 1
    · exact hz
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Space := by simp [Space]
  let b := basisOfLinearIndependentOfCardEqFinrank hi' hcard
  have hb : (b : Fin 3 → Space) = ![u, p, w] :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b, ?_⟩
  rw [hb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨?_, hw, hp, h₁, h₂'⟩
  obtain ⟨s, t, hs⟩ := hn u p hi
  intro hu
  apply hs
  simpa only [zero_smul, add_zero, hu, hp, h₁, h₂', zero_mul, mul_zero, zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 2 ≠ 0)] using F.frame_expansion u p 0 s t 0
end Cubic
end A5Round4
namespace A5Round4
open scoped Matrix BigOperators
theorem p344 {u v : Space} (huv : LinearIndependent ℝ ![u, v]) :
    ∃ b : Module.Basis (Fin 3) ℝ Space, b 0 = u ∧ b 1 = v := by
  let S := Submodule.span ℝ (Set.range ![u, v])
  have hdim : Module.finrank ℝ ↥S < Module.finrank ℝ Space := by
    rw [finrank_span_eq_card huv]
    simp [Space]
  obtain ⟨w, hw⟩ := S.exists_of_finrank_lt hdim
  have hin (t : Fin 2) : (![u, v] : Fin 2 → Space) t ∈ S :=
    Submodule.subset_span (Set.mem_range_self t)
  have hu : u ∈ S := hin 0
  have hv : v ∈ S := hin 1
  have h : LinearIndependent ℝ ![u, v, w] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at ha
    have hz : a 2 = 0 := by
      by_contra hn
      apply hw _ hn
      have hw' : a 2 • w = -(a 0 • u + a 1 • v) := eq_neg_of_add_eq_zero_right ha
      rw [hw']
      exact S.neg_mem (S.add_mem (S.smul_mem _ hu) (S.smul_mem _ hv))
    have hab : a 0 • u + a 1 • v = 0 := by simpa [hz] using ha
    have hpair := Fintype.linearIndependent_iff.mp huv ![a 0, a 1]
      (by simpa [Fin.sum_univ_two] using hab)
    fin_cases i
    · exact hpair 0
    · exact hpair 1
    · exact hz
  have hc : Fintype.card (Fin 3) = Module.finrank ℝ Space := by simp [Space]
  let b := basisOfLinearIndependentOfCardEqFinrank h hc
  have hb : (b : Fin 3 → Space) = ![u, v, w] :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  exact ⟨b, congrFun hb 0, congrFun hb 1⟩
theorem p370 (b : Module.Basis (Fin 3) ℝ Space) (v : Space) :
    b.equivFun v 0 • b 0 + b.equivFun v 1 • b 1 + b.equivFun v 2 • b 2 = v := by
  simpa only [Fin.sum_univ_three, add_assoc] using b.sum_equivFun v
namespace Cubic
private noncomputable def p390 (i j k : Fin 3) :
    Space →ₗ[ℝ] Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y =>
      ((x i * y j + x j * y i) / 6) • LinearMap.proj k +
      ((x i * y k + x k * y i) / 6) • LinearMap.proj j +
      ((x j * y k + x k * y j) / 6) • LinearMap.proj i)
    (by intro x y z; apply LinearMap.ext; intro w; simp [smul_eq_mul]; ring)
    (by intro c x y; apply LinearMap.ext; intro w; simp [smul_eq_mul]; ring)
    (by intro x y z; apply LinearMap.ext; intro w; simp [smul_eq_mul]; ring)
    (by intro c x y; apply LinearMap.ext; intro w; simp [smul_eq_mul]; ring)
private theorem p260 (i j k : Fin 3) (x y z : Space) :
    p390 i j k x y z =
      ((x i * y j + x j * y i) / 6) * z k +
      ((x i * y k + x k * y i) / 6) * z j +
      ((x j * y k + x k * y j) / 6) * z i := rfl
noncomputable def monomial (i j k : Fin 3) : Cubic where
  polar := p390 i j k
  swap₁₂ := by intro x y z; simp only [p260]; ring
  swap₂₃ := by intro x y z; simp only [p260]; ring
instance : Add Cubic where
  add F G := ⟨F.polar + G.polar,
    fun x y z => by simp only [LinearMap.add_apply, F.swap₁₂ x y z, G.swap₁₂ x y z],
    fun x y z => by simp only [LinearMap.add_apply, F.swap₂₃ x y z, G.swap₂₃ x y z]⟩
instance : SMul ℝ Cubic where
  smul a F := ⟨a • F.polar,
    fun x y z => by simp only [LinearMap.smul_apply, F.swap₁₂ x y z],
    fun x y z => by simp only [LinearMap.smul_apply, F.swap₂₃ x y z]⟩
@[simp] theorem add_polar (F G : Cubic) (u v w : Space) :
  (F + G).polar u v w = F.polar u v w + G.polar u v w := rfl
@[simp] theorem smul_polar (c : ℝ) (F : Cubic) (u v w : Space) :
  (c • F).polar u v w = c * F.polar u v w := rfl
theorem p261 (i j k : Fin 3) (x y z : Space) :
    (monomial i j k).polar x y z =
      ((x i * y j + x j * y i) / 6) * z k +
      ((x i * y k + x k * y i) / 6) * z j +
      ((x j * y k + x k * y j) / 6) * z i :=
  p260 i j k x y z
@[simp] theorem add_value (F G : Cubic) (x : Space) :
  (F + G).value x = F.value x + G.value x := rfl
@[simp] theorem smul_value (c : ℝ) (F : Cubic) (x : Space) :
  (c • F).value x = c * F.value x := rfl
@[simp] theorem p391 (i j k : Fin 3) (x : Space) :
    (monomial i j k).value x = x i * x j * x k := by
  rw [value, p261]
  ring
def pullback (F : Cubic) (L : Space →ₗ[ℝ] Space) : Cubic where
  polar := LinearMap.mk₂ ℝ (fun x y => (F.polar (L x) (L y)).comp L)
    (by intro x y z; apply LinearMap.ext; intro v; simp)
    (by intro c x y; apply LinearMap.ext; intro v; simp)
    (by intro x y z; apply LinearMap.ext; intro v; simp)
    (by intro c x y; apply LinearMap.ext; intro v; simp)
  swap₁₂ := fun x y z => F.swap₁₂ (L x) (L y) (L z)
  swap₂₃ := fun x y z => F.swap₂₃ (L x) (L y) (L z)
@[simp] theorem p414 (F : Cubic) (L : Space →ₗ[ℝ] Space) (x : Space) :
  (F.pullback L).value x = F.value (L x) := rfl
theorem polar_from_value (F : Cubic) (x y z : Space) :
    6 * F.polar x y z =
      F.value (x + y + z) - F.value (x + y) - F.value (x + z) - F.value (y + z) +
        F.value x + F.value y + F.value z := by
  have ha := F.frame_expansion x y z 1 1 1
  have hb := F.frame_expansion x y z 1 1 0
  have hc := F.frame_expansion x y z 1 0 1
  have hd := F.frame_expansion x y z 0 1 1
  norm_num at ha hb hc hd
  linarith
theorem ext_value {F G : Cubic} (h : ∀ x, F.value x = G.value x) : F = G := by
  have hp : F.polar = G.polar := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    have hp := F.polar_from_value x y z
    simp only [h] at hp
    linarith [G.polar_from_value x y z]
  cases F
  cases G
  cases hp
  rfl
theorem p653 {F : Cubic} (L : Space ≃ₗ[ℝ] Space) {p : Space}
    (hp : (F.pullback L.toLinearMap).IsFlex p) : F.IsFlex (L p) := by
  obtain ⟨hval, hreg, u, hind, hlin, hquad⟩ := hp
  refine ⟨hval, ?_, L u, ?_, hlin, hquad⟩
  · intro h
    apply hreg
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun h (L x)
  · obtain ⟨hn, hh⟩ := linearIndependent_fin2.mp hind
    refine linearIndependent_fin2.mpr ⟨fun h => hn (L.map_eq_zero_iff.mp h), fun a ha => hh a ?_⟩
    change a • L p = L u at ha
    change a • p = u
    apply L.injective
    simpa only [map_smul] using ha
end Cubic
end A5Round4
namespace A5Round3
open Polynomial
open scoped Polynomial
private theorem p617 (P : ℝ[X]) (hodd : Odd P.natDegree) :
    ∃ t : ℝ, P.IsRoot t := by
  by_contra hn
  have hodd' : Odd (P.natDegree : ℤ) := by exact_mod_cast hodd
  have hlt (y : ℝ) (hy : P.IsRoot y) : y < 0 := (hn ⟨y, hy⟩).elim
  have hgt (y : ℝ) (hy : P.IsRoot y) : 0 < y := (hn ⟨y, hy⟩).elim
  rcases le_total 0 P.leadingCoeff with hp | hp
  · have h₁ := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hlt hp
    have h₂ := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hgt hp
    rw [Int.negOnePow_odd _ hodd'] at h₂
    norm_num at h₂
    linarith
  · have h₁ := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hlt hp
    have h₂ := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos hgt hp
    rw [Int.negOnePow_odd _ hodd'] at h₂
    norm_num at h₂
    linarith
private noncomputable def p82 (a b q : ℝ) : ℝ[X] :=
  C (2 * a) * X ^ 3 + C (6 * b) * X ^ 2 - C (6 * a * q) * X - C (2 * b * q)
private theorem p771 (a b q t : ℝ) :
    (p82 a b q).eval t =
      -2 * a * (t ^ 2 + q) * (2 * t) -
        (a * t + b) * (t ^ 2 + q) * 2 + 2 * (a * t + b) * (2 * t) ^ 2 := by
  simp [p82]
  ring
theorem p631 (a b q : ℝ)
    (hcoprime : ∀ x : ℝ, x ^ 2 + q = 0 → a * x + b ≠ 0) :
    ∃ s t : ℝ, s ^ 2 + q * t ^ 2 ≠ 0 ∧
      2 * a * s ^ 3 + 6 * b * s ^ 2 * t - 6 * a * q * s * t ^ 2 - 2 * b * q * t ^ 3 = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, by norm_num, by simp [ha]⟩
  by_cases hq : q = 0
  · have hb : b ≠ 0 := by simpa [hq] using hcoprime 0 (by simp [hq])
    let x : ℝ := -(3 * b) / a
    have hx : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hb)) ha
    refine ⟨x, 1, by simpa [hq] using pow_ne_zero 2 hx, ?_⟩
    simp only [hq, mul_zero, sub_zero, one_pow, mul_one, x]
    field_simp
    ring
  have hcoeff : (p82 a b q).coeff 3 = 2 * a := by
    unfold p82
    rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, C_mul_X_eq_monomial]
    norm_num [coeff_sub, coeff_add, coeff_monomial, coeff_C]
  have hd : (p82 a b q).natDegree = 3 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · unfold p82
      compute_degree
    · rw [hcoeff]
      exact mul_ne_zero (by norm_num) ha
  obtain ⟨x, hx⟩ := p617 (p82 a b q) (by rw [hd]; decide)
  have hx' : (p82 a b q).eval x = 0 := hx
  refine ⟨x, 1, ?_, ?_⟩
  · intro hz
    simp only [one_pow, mul_one] at hz
    have h1 : a * x + b ≠ 0 := hcoprime x hz
    have h2 : x ≠ 0 := by
      rintro rfl
      exact hq (by simpa using hz)
    rw [p771, hz] at hx'
    simp [h1, h2] at hx'
  · simpa [p82] using hx'
end A5Round3
namespace A5Round4
open scoped Matrix BigOperators
private def p105 (p : ℝ × ℝ × ℝ) : Space :=
  ![p.1, p.2.1, p.2.2]
theorem p400 (f g : Space → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfo : ∀ p, f (-p) = -f p) (hgo : ∀ p, g (-p) = -g p) :
    ∃ p ≠ 0, f p = 0 ∧ g p = 0 := by
  have hc : Continuous p105 := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [p105] <;> fun_prop
  have hn (p) : p105 (-p) = -p105 p := by
    funext i; fin_cases i <;> rfl
  obtain ⟨p, hpn, hp, hq⟩ := p714 (f ∘ p105) (g ∘ p105)
    (hf.comp hc) (hg.comp hc) (fun p => by simp [Function.comp_apply, hn, hfo])
    (fun p => by simp [Function.comp_apply, hn, hgo])
  refine ⟨p105 p, ?_, hp, hq⟩
  intro h
  apply hpn
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
namespace Cubic
variable (F : Cubic)
private theorem p675 (L : Space ≃ₗ[ℝ] Space) {u v : Space}
    (h : LinearIndependent ℝ ![u, v]) : LinearIndependent ℝ ![L u, L v] := by
  obtain ⟨hn, hh⟩ := linearIndependent_fin2.mp h
  refine linearIndependent_fin2.mpr ⟨fun h => hn (L.map_eq_zero_iff.mp h), fun a ha => hh a ?_⟩
  change a • v = u
  change a • L v = L u at ha
  apply L.injective
  simpa only [map_smul] using ha
private theorem noLine_pullback (hn : F.NoLine) (L : Space ≃ₗ[ℝ] Space) :
    (F.pullback L.toLinearMap).NoLine := by
  intro u v h
  obtain ⟨s, t, hh⟩ := hn (L u) (L v) (p675 L h)
  exact ⟨s, t, by simpa only [p414, LinearEquiv.coe_coe, map_add, map_smul] using hh⟩
private noncomputable def p73 (a b q : ℝ) : Cubic :=
  monomial 0 0 2 + q • monomial 1 1 2 + a • monomial 0 1 1 + b • monomial 1 1 1
private theorem p277 (a b q : ℝ) (v : Space) :
    (p73 a b q).value v =
      v 2 * (v 0 ^ 2 + q * v 1 ^ 2) + (a * v 0 + b * v 1) * v 1 ^ 2 := by
  simp only [p73, add_value, smul_value, p391]
  ring
private theorem p767 (a b q : ℝ) (v : Space) :
    (p73 a b q).gradient v ![0, 0, 1] = (v 0 ^ 2 + q * v 1 ^ 2) / 3 := by
  simp [gradient, p73, p261]
  ring
set_option maxRecDepth 2000 in
private theorem p769 (a b q : ℝ) (v : Space) :
    ((p73 a b q).hessian (Pi.basisFun ℝ (Fin 3)) v).det =
      -(q * v 2 * (v 0 ^ 2 + q * v 1 ^ 2) + a * v 0 ^ 3 +
        3 * b * v 0 ^ 2 * v 1 - 2 * a * q * v 0 * v 1 ^ 2) / 27 := by
  norm_num [Matrix.det_fin_three, hessian, p73, p261,
    Pi.basisFun_apply, Pi.single_apply,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring
private theorem p768 (a b q : ℝ) (hn : (p73 a b q).NoLine) :
    ∃ p, (p73 a b q).IsFlex p := by
  have hcp (x : ℝ) (hx : x ^ 2 + q = 0) : a * x + b ≠ 0 := by
    intro hab
    let u : Space := ![x, 1, 0]
    let v : Space := ![0, 0, 1]
    have h : LinearIndependent ℝ ![u, v] := linearIndependent_fin2.mpr
      ⟨fun hh => one_ne_zero (congrFun hh 2), fun c hh => by
        have he := congrFun hh 1
        change c * 0 = 1 at he
        simp at he⟩
    obtain ⟨s, t, hst⟩ := hn u v h
    apply hst
    rw [p277]
    simp [u, v, Pi.add_apply, smul_eq_mul]
    have hQ : (s * x) ^ 2 + q * s ^ 2 = 0 := by linear_combination s ^ 2 * hx
    have hR : a * (s * x) + b * s = 0 := by linear_combination s * hab
    simp [hQ, hR]
  obtain ⟨s, t, hQ, hM⟩ := A5Round3.p631 a b q hcp
  let Q := s ^ 2 + q * t ^ 2
  let z := -((a * s + b * t) * t ^ 2) / Q
  have hz : z * Q = -((a * s + b * t) * t ^ 2) := div_mul_cancel₀ _ hQ
  let p : Space := ![s, t, z]
  refine ⟨p, (p73 a b q).isFlex_of_hessian_det (Pi.basisFun ℝ (Fin 3)) ?_ ?_ ?_⟩
  · rw [p277]
    change z * Q + (a * s + b * t) * t ^ 2 = 0
    linarith
  · intro h
    have he := DFunLike.congr_fun h (![0, 0, 1] : Space)
    rw [p767] at he
    change Q / 3 = 0 at he
    exact hQ (by linarith)
  · rw [p769]
    change -(q * z * Q + a * s ^ 3 + 3 * b * s ^ 2 * t - 2 * a * q * s * t ^ 2) / 27 = 0
    dsimp [Q] at hz
    linear_combination -(1 / 54 : ℝ) * hM - (q / 27) * hz
private theorem exists_nonzero_tangent_coefficient {p : Space} (hp : p ≠ 0)
    (hs : ∀ x, F.polar p p x = 0) (hn : F.NoLine) :
    ∃ u, F.polar p u u ≠ 0 := by
  by_contra! h
  have hpolar (u v : Space) : F.polar p u v = 0 := by
    have hh := h (u + v)
    simp only [map_add, LinearMap.add_apply, h u, h v, zero_add, add_zero, F.swap₂₃ p v u] at hh
    linarith
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hi
    exact hp (funext hi)
  obtain ⟨u, hun, hu, hui⟩ := p400 F.value (fun u => u i)
    F.value_continuous (continuous_apply i) F.value_neg (fun _ => rfl)
  have huv : LinearIndependent ℝ ![u, p] := by
    refine linearIndependent_fin2.mpr ⟨hp, fun c hc => hun ?_⟩
    change c • p = u at hc
    have hc' : c * p i = 0 := (congrFun hc i).trans hui
    have h0 : c = 0 := (mul_eq_zero.mp hc').resolve_right hi
    simpa only [h0, zero_smul] using hc.symm
  obtain ⟨a, b, hab⟩ := hn u p huv
  apply hab
  have hpp : F.value p = 0 := hs p
  have hup : F.polar u u p = 0 := (F.swap₁₃ u u p).trans (hpolar u u)
  simpa only [zero_smul, add_zero, hu, hpp, hup, hs u, zero_mul, mul_zero,
    zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0)] using F.frame_expansion u p 0 a b 0
theorem exists_flex_of_singular (hn : F.NoLine) {p : Space} (hp : p ≠ 0)
    (hs : ∀ x, F.polar p p x = 0) : ∃ v, F.IsFlex v := by
  obtain ⟨u, hu⟩ := F.exists_nonzero_tangent_coefficient hp hs hn
  have hi : LinearIndependent ℝ ![u, p] := by
    refine linearIndependent_fin2.mpr ⟨hp, ?_⟩
    intro c hc
    apply hu
    change c • p = u at hc
    simp [← hc, hs]
  obtain ⟨b, hb₀, hb₁⟩ := p344 hi
  let k := F.polar p u u
  let c := F.polar p u (b 2) / k
  let w := b 2 - c • u
  have hk : k ≠ 0 := hu
  have huw : F.polar p u w = 0 := by
    simp [w, c, k, smul_eq_mul]
    field_simp; ring
  let q := F.polar p w w / k
  let d := F.value u
  let e := 3 * F.polar u u w
  let a := 3 * F.polar w w u - q * d
  let m := F.value w - q * e
  let Ψ (v : Space) : ℝ := (v 2 - d * v 0 - e * v 1) / (3 * k)
  let T : Space →ₗ[ℝ] Space :=
    { toFun := fun v => v 0 • u + v 1 • w + Ψ v • p
      map_add' := by intro x y; funext i; simp [Ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by intro x v; funext i; simp [Ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring }
  have hker : ∀ v, T v = 0 → v = 0 := by
    intro v hv
    have hb : T v = (v 0 - c * v 1) • b 0 + Ψ v • b 1 + v 1 • b 2 := by
      funext i
      simp [T, w, hb₀, hb₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hh := Fintype.linearIndependent_iff.mp b.linearIndependent ![v 0 - c * v 1, Ψ v, v 1]
      (by
        rw [Fin.sum_univ_three]
        change (v 0 - c * v 1) • b 0 + Ψ v • b 1 + v 1 • b 2 = 0
        exact hb.symm.trans hv)
    have hv₁ : v 1 = 0 := hh 2
    have hv₀ : v 0 = 0 := by simpa [hv₁] using hh 0
    have hv₂ : v 2 = 0 := by
      have hh₁ : Ψ v = 0 := hh 1
      simpa [Ψ, hv₀, hv₁, hk] using hh₁
    funext i
    fin_cases i <;> assumption
  have hTin : Function.Injective T := fun x y hxy =>
    sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  let L := LinearEquiv.ofBijective T ⟨hTin, LinearMap.surjective_of_injective hTin⟩
  have hL : ∀ v, L v = T v := fun _ => rfl
  have hEq : F.pullback L.toLinearMap = p73 a m q := by
    apply ext_value
    intro v
    rw [p414, LinearEquiv.coe_coe, hL, p277]
    change F.value (v 0 • u + v 1 • w + Ψ v • p) = _
    rw [F.frame_expansion, show F.value p = 0 from hs p, hs u, hs w,
      F.swap₁₃ u w p, F.swap₂₃ p w u, huw, F.swap₁₃ u u p, F.swap₁₃ w w p]
    dsimp [Ψ, a, m, q, d, e, k]
    field_simp; ring
  have hN := F.noLine_pullback hn L
  rw [hEq] at hN
  obtain ⟨v, hv⟩ := p768 a m q hN
  rw [← hEq] at hv
  exact ⟨L v, p653 L hv⟩
theorem exists_real_flex (hn : F.NoLine) : ∃ v, F.IsFlex v := by
  by_cases h : ∃ p ≠ 0, ¬F.Regular p
  · obtain ⟨p, hp, hsing⟩ := h
    have hzero : F.gradient p = 0 := not_ne_iff.mp hsing
    exact F.exists_flex_of_singular hn hp (fun x => DFunLike.congr_fun hzero x)
  · let b := Pi.basisFun ℝ (Fin 3)
    obtain ⟨p, hp, hval, hh⟩ := p400 F.value
      (fun v => (F.hessian b v).det) F.value_continuous (F.hessian_det_continuous b)
      F.value_neg (F.hessian_det_neg b)
    exact ⟨p, F.isFlex_of_hessian_det b hval (by by_contra! hh; exact h ⟨p, hp, hh⟩) hh⟩
end Cubic
end A5Round4
namespace A5Round4
open MvPolynomial
open scoped Matrix
abbrev p88 := BiPoly ℝ
private noncomputable def exponent (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
@[simp] private theorem p639 (i j : ℕ) : exponent i j 0 = i := by
  simp [exponent]
@[simp] private theorem p638 (i j : ℕ) : exponent i j 1 = j := by
  simp [exponent]
@[simp] private theorem p812 (i j k l : ℕ) :
    exponent i j = exponent k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl
private noncomputable abbrev p21 (G : p88) (i j : ℕ) :=
  G.coeff (exponent i j)
private noncomputable def p144 (G : p88) : Cubic :=
  p21 G 3 0 • Cubic.monomial 0 0 0 + p21 G 2 1 • Cubic.monomial 0 0 1 +
  p21 G 1 2 • Cubic.monomial 0 1 1 + p21 G 0 3 • Cubic.monomial 1 1 1 +
  p21 G 2 0 • Cubic.monomial 0 0 2 + p21 G 1 1 • Cubic.monomial 0 1 2 +
  p21 G 0 2 • Cubic.monomial 1 1 2 + p21 G 1 0 • Cubic.monomial 0 2 2 +
  p21 G 0 1 • Cubic.monomial 1 2 2 + p21 G 0 0 • Cubic.monomial 2 2 2
private theorem p459 (G : p88) (hd : G.totalDegree ≤ 3) :
    G =
      monomial (exponent 3 0) (p21 G 3 0) + monomial (exponent 2 1) (p21 G 2 1) +
      monomial (exponent 1 2) (p21 G 1 2) + monomial (exponent 0 3) (p21 G 0 3) +
      monomial (exponent 2 0) (p21 G 2 0) + monomial (exponent 1 1) (p21 G 1 1) +
      monomial (exponent 0 2) (p21 G 0 2) + monomial (exponent 1 0) (p21 G 1 0) +
      monomial (exponent 0 1) (p21 G 0 1) + monomial (exponent 0 0) (p21 G 0 0) := by
  classical
  apply MvPolynomial.ext
  intro m
  by_cases hm : m 0 + m 1 ≤ 3
  · have hm₀ : m 0 ≤ 3 := by omega
    have hm₁ : m 1 ≤ 3 := by omega
    have he : m = exponent (m 0) (m 1) := by
      ext i
      fin_cases i <;> simp
    have hcases : m = exponent 3 0 ∨ m = exponent 2 1 ∨ m = exponent 1 2 ∨
        m = exponent 0 3 ∨ m = exponent 2 0 ∨ m = exponent 1 1 ∨ m = exponent 0 2 ∨
        m = exponent 1 0 ∨ m = exponent 0 1 ∨ m = exponent 0 0 := by
      rw [he]
      interval_cases h0 : m 0 <;> interval_cases h1 : m 1 <;> first | omega | norm_num
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [coeff_add, coeff_monomial]
  · have hno : m ∉ G.support := by
      intro h
      have hle := (le_totalDegree h).trans hd
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      exact hm hle
    have hne (i j : ℕ) (hij : i + j ≤ 3) : exponent i j ≠ m := by
      rintro rfl
      exact hm (by simpa using hij)
    rw [notMem_support_iff.mp hno]
    simp [coeff_add, coeff_monomial, hne, show 1 + 1 ≤ 3 by decide]
private theorem p291 (G : p88) (hd : G.totalDegree ≤ 3)
    (x : Fin 2 → ℝ) : (p144 G).value ![x 0, x 1, 1] = eval x G := by
  conv_rhs => rw [p459 G hd]
  simp only [p144, Cubic.add_value, Cubic.smul_value, Cubic.p391,
    map_add, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (x i)), Fin.prod_univ_two,
    p639, p638]
  have hvec : (![x 0, x 1, (1 : ℝ)] : Space) 2 = 1 := rfl
  simp only [hvec, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
private noncomputable def p128 (f : Space →ₗ[ℝ] ℝ) : p88 :=
  C (f ![0, 0, 1]) + C (f ![1, 0, 0]) * X 0 + C (f ![0, 1, 0]) * X 1
private theorem p559 (f : Space →ₗ[ℝ] ℝ) (x : Fin 2 → ℝ) :
    eval x (p128 f) = f ![x 0, x 1, 1] := by
  have h : (![x 0, x 1, 1] : Space) = x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + ![0, 0, 1] := by
    funext i
    fin_cases i <;> simp [Pi.add_apply, smul_eq_mul]
  calc
    eval x (p128 f) = f (x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + ![0, 0, 1]) := by
      simp only [p128, map_add, map_mul, eval_C, eval_X, map_smul, smul_eq_mul]
      ring
    _ = _ := congrArg f h.symm
private theorem p528 (f : Space →ₗ[ℝ] ℝ) : (p128 f).totalDegree ≤ 1 := by
  have h (a : ℝ) (i : Fin 2) : (C a * X i).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    exact max_le (by simp) (h _ _)
  · exact h _ _
private theorem p530 (a : ℝ) {l m : p88} (hl : l.totalDegree ≤ 1)
    (hm : m.totalDegree ≤ 1) : (C a * (l * m)).totalDegree ≤ 2 := by
  apply (totalDegree_mul _ _).trans
  simpa using (totalDegree_mul l m).trans (Nat.add_le_add hl hm)
private theorem p709 (G : p88) (hd : G.totalDegree = 3)
    (hi : Irreducible (map Complex.ofRealHom G)) : (p144 G).NoLine := by
  let F := p144 G
  intro u v huv
  by_contra! h
  obtain ⟨b, hb₀, hb₁⟩ := p344 huv
  have hu : F.value u = 0 := by simpa using h 1 0
  have hv : F.value v = 0 := by simpa using h 0 1
  have hvv : F.polar u u v = 0 ∧ F.polar v v u = 0 := by
    have h₁ := F.frame_expansion u v 0 1 1 0
    have h₂ := F.frame_expansion u v 0 1 (-1) 0
    have ha : F.value (u + v) = 0 := by simpa using h 1 1
    have hb : F.value (u + -v) = 0 := by simpa using h 1 (-1)
    norm_num [ha, hb, hu, hv] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  obtain ⟨huv₁, huv₂⟩ := hvv
  let coord (i : Fin 3) : Space →ₗ[ℝ] ℝ := (LinearMap.proj i).comp b.equivFun.toLinearMap
  let l (i : Fin 3) := p128 (coord i)
  let w := b 2
  let Q := C (F.value w) * (l 2 * l 2) + C (3 * F.polar u u w) * (l 0 * l 0) +
    C (3 * F.polar v v w) * (l 1 * l 1) + C (3 * F.polar w w u) * (l 2 * l 0) +
    C (3 * F.polar w w v) * (l 2 * l 1) + C (6 * F.polar u v w) * (l 0 * l 1)
  have heq : G = l 2 * Q := by
    apply MvPolynomial.funext
    intro x
    let p : Space := ![x 0, x 1, 1]
    have hcoords (i : Fin 3) : eval x (l i) = b.equivFun p i :=
      p559 (coord i) x
    rw [← p291 G hd.le x]
    change F.value p = _
    simp only [Q, map_add, map_mul, eval_C, hcoords]
    nth_rewrite 1 [← p370 b p]
    rw [F.frame_expansion, hb₀, hb₁, hu, hv, huv₁, huv₂]
    dsimp only [w]
    ring
  have hdL (i : Fin 3) : (l i).totalDegree ≤ 1 := p528 _
  have hdQ : Q.totalDegree ≤ 2 := by
    dsimp only [Q]
    repeat' first
      | apply (totalDegree_add _ _).trans; apply max_le
      | exact p530 _ (hdL _) (hdL _)
  have hmap : map Complex.ofRealHom G = map Complex.ofRealHom (l 2) * map Complex.ofRealHom Q := by
    conv_lhs => rw [heq, map_mul]
  have hLn : map Complex.ofRealHom (l 2) ≠ 0 := by
    intro hL
    exact hi.ne_zero (by simpa [hL] using hmap)
  have hQn : map Complex.ofRealHom Q ≠ 0 := by
    intro hQ
    exact hi.ne_zero (by simpa [hQ] using hmap)
  have hsum : (l 2).totalDegree + Q.totalDegree = 3 := by
    rw [← A5Round2.p66 (l 2), ← A5Round2.p66 Q, ← totalDegree_mul_of_isDomain hLn hQn,
      ← hmap, A5Round2.p66, hd]
  rcases hi.isUnit_or_isUnit hmap with hL | hQ
  · have hL' := (isUnit_iff_totalDegree_of_isReduced.mp hL).2
    rw [A5Round2.p66] at hL'
    omega
  · have hQ' := (isUnit_iff_totalDegree_of_isReduced.mp hQ).2
    rw [A5Round2.p66] at hQ'
    have := hdL 2
    omega
abbrev Plane := EuclideanSpace ℝ (Fin 2)
private def p270 : (ℝ × Plane) ≃ₗ[ℝ] Space where
  toFun p := ![p.2 0, p.2 1, p.1]
  invFun p := (p 2, WithLp.toLp 2 ![p 0, p 1])
  left_inv p := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> rfl
  right_inv p := by
    funext i
    fin_cases i <;> rfl
  map_add' p q := by
    funext i
    fin_cases i <;> rfl
  map_smul' c p := by
    funext i
    fin_cases i <;> rfl
theorem p458 (G : p88) (hd : G.totalDegree = 3)
    (hi : Irreducible (map Complex.ofRealHom G)) :
    ∃ (a b c d e f g : ℝ) (φ : (ℝ × Plane) ≃ₗ[ℝ] (ℝ × Plane)), a ≠ 0 ∧ d ≠ 0 ∧
      ∀ x : Plane, (φ (1, x)).1 ≠ 0 → (eval x G = 0 ↔
        let y : Plane := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
        a * y 0 ^ 3 + (b * y 0 + c) * y 1 + d * y 1 ^ 2 + e * y 0 ^ 2 + f * y 0 + g = 0) := by
  let F := p144 G
  have hn : F.NoLine := p709 G hd hi
  obtain ⟨p, hp⟩ := F.exists_real_flex hn
  obtain ⟨B, ha, hh, hp₀, hp₁, hp₂⟩ := F.exists_basis_of_flex hn hp
  let u := B 0
  let v := B 1
  let w := B 2
  let φ := p270.trans (B.equivFun.trans p270.symm)
  refine ⟨F.value u, 6 * F.polar u v w, 3 * F.polar w w v, 3 * F.polar v v w,
    3 * F.polar u u w, 3 * F.polar w w u, F.value w, φ, ha, mul_ne_zero (by norm_num) hh, ?_⟩
  intro x hx
  let p := p270 (1, x)
  let q := B.equivFun p
  change q 2 ≠ 0 at hx
  have hs : (q 2)⁻¹ ≠ 0 := inv_ne_zero hx
  have he : F.value p = eval x G := p291 G hd.le _
  have hcoords := p370 B ((q 2)⁻¹ • p)
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← show q = B.equivFun p from rfl,
    inv_mul_cancel₀ hx, one_smul] at hcoords
  have hscale : F.value ((q 2)⁻¹ • p) = (q 2)⁻¹ ^ 3 * F.value p := by
    simp only [Cubic.value, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hzero : eval x G = 0 ↔ F.value ((q 2)⁻¹ • p) = 0 := by
    rw [hscale, he, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]
  refine hzero.trans ?_
  let y : Plane := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
  have hy₀ : y 0 = (q 2)⁻¹ * q 0 := rfl
  have hy₁ : y 1 = (q 2)⁻¹ * q 1 := rfl
  change _ ↔ F.value u * y 0 ^ 3 + (6 * F.polar u v w * y 0 + 3 * F.polar w w v) * y 1 +
    3 * F.polar v v w * y 1 ^ 2 + 3 * F.polar u u w * y 0 ^ 2 +
    3 * F.polar w w u * y 0 + F.value w = 0
  rw [hy₀, hy₁, ← hcoords]
  rw [show B 2 = (1 : ℝ) • B 2 from (one_smul _ _).symm, F.frame_expansion, hp₀, hp₁, hp₂]
  dsimp only [u, v, w]
  constructor <;> intro h <;> linear_combination h
end A5Round4
end
end ScanFlex

namespace A5LineSplit
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
private lemma p514 {F : BiPoly ℂ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℂ, F = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u, v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1, hu.symm, huv.symm]
  by_cases h2 : w = v
  · simp [h2, hv.symm, huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0
    ext i
    fin_cases i <;> simp [h]
  · apply h1
    ext i
    fin_cases i <;> simp [u, h]
  · apply h2
    ext i
    fin_cases i <;> simp [v, h]
private lemma p416 (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Collinear ℝ {p : ℝ² | c + a * p 0 + b * p 1 = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by simpa using hne
      exact ⟨0, 0, fun p hp => False.elim (hc (by simpa using hp))⟩
    refine ⟨!₂[0, -c/b], !₂[1, 0], ?_⟩
    intro p hp
    have h : c + b * p 1 = 0 := by simpa using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      exact (eq_div_iff hb).mpr (by linarith)
  · refine ⟨!₂[-c/a, 0], !₂[-b/a, 1], ?_⟩
    intro p hp
    have h : c + a * p 0 + b * p 1 = 0 := hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linarith
    · simp
private lemma p687 {G : BiPoly ℂ} (hG : G ≠ 0)
    (hd : G.totalDegree ≤ 1) :
    Collinear ℝ {p : ℝ² | eval (fun i => (p i : ℂ)) G = 0} := by
  obtain ⟨a, b, c, rfl⟩ := p514 hd
  have he (p : ℝ²) (hp : eval (fun i => (p i : ℂ)) (C c + C a * X 0 + C b * X 1) = 0) :
      c + a * (p 0 : ℂ) + b * (p 1 : ℂ) = 0 := by simpa using hp
  by_cases hre : a.re ≠ 0 ∨ b.re ≠ 0 ∨ c.re ≠ 0
  · apply (p416 a.re b.re c.re hre).subset
    intro p hp
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (he p hp)
  · have him : a.im ≠ 0 ∨ b.im ≠ 0 ∨ c.im ≠ 0 := by
      by_contra him
      push Not at hre him
      obtain ⟨ha, hb, hc⟩ := hre
      obtain ⟨ha', hb', hc'⟩ := him
      have hzero (z : ℂ) (h₁ : z.re = 0) (h₂ : z.im = 0) : z = 0 := by
        apply Complex.ext <;> assumption
      exact hG (by simp [hzero a ha ha', hzero b hb hb', hzero c hc hc'])
    apply (p416 a.im b.im c.im him).subset
    intro p hp
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im (he p hp)
private lemma p686 {G : BiPoly ℂ} (hG : G ≠ 0)
    (hd : G.totalDegree ≤ 1) (T : Finset ℝ²) (hcap : NoFive T) :
    (T.filter (fun p => eval (fun i => (p i : ℂ)) G = 0)).card ≤ 4 := by
  by_contra! h
  obtain ⟨B, hB, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (B : Set ℝ²) (Finset.coe_subset.mpr (hB.trans (Finset.filter_subset ..)))
    B.finite_toSet (by simpa using hcard)
  exact (p687 hG hd).subset (fun p hp => (Finset.mem_filter.mp (hB hp)).2)
end A5LineSplit

namespace Round7Cubic
open EuclideanGeometry Finset MvPolynomial
open scoped Affine Classical

private lemma mem_line_iff_exists_comb {p q r : ℝ²} :
    r ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, r = (1 - t) • p + t • q := by
  constructor
  · intro hr
    have hv : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
      AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan, vectorSpan_pair] at hv
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨-s, ?_⟩
    simp only [vsub_eq_sub] at hs
    have h1 : r = p + s • (p - q) := by
      have : r - p = s • (p - q) := hs.symm
      rw [← this]; abel
    rw [h1]
    module
  · rintro ⟨t, rfl⟩
    have hlm : (1 - t) • p + t • q = AffineMap.lineMap p q t :=
      (AffineMap.lineMap_apply_module p q t).symm
    rw [hlm]
    exact AffineMap.lineMap_mem_affineSpan_pair t p q

/-- Any non-vanishing linear automorphism `φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)` induces an
injective collinearity-preserving projective transformation on `W`. -/
private lemma projective_map_inj_and_collinear {W : Finset ℝ²} (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²))
    (hw : ∀ x ∈ W, (φ (1, x)).1 ≠ 0) :
    let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
    Set.InjOn ψ (W : Set ℝ²) ∧
    ∀ p ∈ W, ∀ q ∈ W, ∀ r ∈ W, r ∈ line[ℝ, p, q] → ψ r ∈ line[ℝ, ψ p, ψ q] := by
  intro ψ
  have hhom : ∀ x ∈ W, (φ (1, x)).1 • ((1 : ℝ), ψ x) = φ (1, x) := by
    intro x hx
    have hne := hw x hx
    apply Prod.ext
    · simp [mul_one]
    · simp [ψ, smul_smul, mul_inv_cancel₀ hne]
  constructor
  · intro p hp q hq hpsi
    set wp : ℝ := (φ (1, p)).1
    set wq : ℝ := (φ (1, q)).1
    have hwq : wq ≠ 0 := hw q hq
    have h1 : φ (1, p) = (wp / wq) • φ (1, q) := by
      rw [← hhom p hp, ← hhom q hq, hpsi, smul_smul, div_mul_cancel₀ _ hwq]
    have h2 : φ (1, p) = φ ((wp / wq) • ((1 : ℝ), q)) := by
      rw [map_smul, ← h1]
    have h3 := φ.injective h2
    have hfst : (1 : ℝ) = wp / wq := by
      simpa using congrArg Prod.fst h3
    have hsnd : p = (wp / wq) • q := by
      simpa using congrArg Prod.snd h3
    rw [hsnd, ← hfst, one_smul]
  · intro p hp q hq r hr hmem
    obtain ⟨t, ht⟩ := mem_line_iff_exists_comb.mp hmem
    have hcomb : ((1 : ℝ), r) = (1 - t) • ((1 : ℝ), p) + t • ((1 : ℝ), q) := by
      apply Prod.ext
      · simp
      · simpa using ht
    have hmap := congrArg φ hcomb
    rw [map_add, map_smul, map_smul, ← hhom r hr, ← hhom p hp, ← hhom q hq] at hmap
    have hwr : (φ (1, r)).1 ≠ 0 := hw r hr
    have hfst : (φ (1, r)).1 = (1 - t) * (φ (1, p)).1 + t * (φ (1, q)).1 := by
      simpa using congrArg Prod.fst hmap
    have hsnd : (φ (1, r)).1 • ψ r =
        ((1 - t) * (φ (1, p)).1) • ψ p + (t * (φ (1, q)).1) • ψ q := by
      simpa [smul_smul] using congrArg Prod.snd hmap
    let u : ℝ := (t * (φ (1, q)).1) / (φ (1, r)).1
    have h1mu : 1 - u = ((1 - t) * (φ (1, p)).1) / (φ (1, r)).1 := by
      dsimp only [u]
      field_simp [hwr]
      linarith [hfst]
    refine mem_line_iff_exists_comb.mpr ⟨u, ?_⟩
    rw [h1mu]
    dsimp only [u]
    apply smul_right_injective ℝ² hwr
    dsimp only
    have hmul : (φ (1, r)).1 • (((1 - t) * (φ (1, p)).1 / (φ (1, r)).1) • ψ p +
        (t * (φ (1, q)).1 / (φ (1, r)).1) • ψ q) =
        ((1 - t) * (φ (1, p)).1) • ψ p + (t * (φ (1, q)).1) • ψ q := by
      rw [smul_add]
      congr 1
      · rw [← mul_smul, mul_div_cancel₀ _ hwr]
      · rw [← mul_smul, mul_div_cancel₀ _ hwr]
    exact hsnd.trans hmul.symm

private theorem line_eq_join {W : Finset ℝ²} {L : (AffineSubspace ℝ ℝ²)} (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

private theorem erase_boundary_lines (W D : Finset ℝ²) (G : (MvPolynomial (Fin 2) ℝ)) (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, (L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3)) :
    let W₀ := W \ D
    let B₀ := B.filter (fun L => ∀ p ∈ D, p ∉ L)
    B.card ≤ D.card * W.card + B₀.card ∧
      ∀ L ∈ B₀, (L ∈ linesWithPointsFor 4 (W₀ : Set ℝ²) ∧
      (W₀.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3) := by
  intro W₀ B₀
  let kept (L : (AffineSubspace ℝ ℝ²)) := ∀ p ∈ D, p ∉ L
  let lost := B.filter (fun L => ¬ kept L)
  have hsub : lost ⊆ (D ×ˢ W).image (fun p => line[ℝ, p.1, p.2]) := by
    intro L hl
    obtain ⟨hlB, hd⟩ := Finset.mem_filter.mp hl
    obtain ⟨hL, _⟩ := hB L hlB
    obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∈ L := by
      simpa [kept, not_forall, Classical.not_imp, not_not] using hd
    let U := W.filter (fun y => y ∈ L)
    have hU : U.card = 4 := by
      rw [← Set.ncard_coe_finset]
      convert hL.2 using 2
      ext y
      simp only [U, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, and_comm]
    obtain ⟨y, hy, hneq⟩ : ∃ y ∈ U, y ≠ x := by
      have hcard : 0 < (U.erase x).card := by
        by_cases hxU : x ∈ U
        · rw [Finset.card_erase_of_mem hxU, hU]; decide
        · rw [Finset.erase_eq_of_notMem hxU, hU]; decide
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
      exact ⟨y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1⟩
    obtain ⟨hyW, hyL⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxD, hyW⟩,
      line_eq_join hL hx hyL hneq.symm⟩
  have hlost : lost.card ≤ D.card * W.card := by
    simpa only [Finset.card_product] using (Finset.card_le_card hsub).trans Finset.card_image_le
  refine ⟨?_, ?_⟩
  · change B.card ≤ D.card * W.card + (B.filter kept).card
    rw [← Finset.card_filter_add_card_filter_not (s := B) kept]
    exact (Nat.add_comm ..).le.trans (Nat.add_le_add_right hlost _)
  · intro L hL₀
    obtain ⟨hLB, hsafe⟩ := Finset.mem_filter.mp hL₀
    obtain ⟨hL, hseed⟩ := hB L hLB
    have hr : (L : Set ℝ²) ∩ (W₀ : Set ℝ²) = (L : Set ℝ²) ∩ (W : Set ℝ²) := by
      ext p
      simp only [W₀, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hd => hsafe p hd h.1⟩⟩
    have hcount : W₀.filter (fun p => p ∈ L ∧ eval p G = 0) =
        W.filter (fun p => p ∈ L ∧ eval p G = 0) := by
      ext p
      simp only [W₀, Finset.mem_filter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hd => hsafe p hd h.2.1⟩, h.2⟩⟩
    refine ⟨⟨?_, hr ▸ hL.2⟩, hcount ▸ hseed⟩
    obtain ⟨p, hp, q, hq, hne, he⟩ := hL.1
    have hpL := he ▸ left_mem_affineSpan_pair ℝ p q
    have hqL := he ▸ right_mem_affineSpan_pair ℝ p q
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, fun hd => hsafe p hd hpL⟩, q,
      Finset.mem_sdiff.mpr ⟨hq, fun hd => hsafe q hd hqL⟩, hne, he⟩

private theorem projective_chart_incidence {W : Finset ℝ²}
    (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) (hφ : ∀ x ∈ W, (φ (1, x)).1 ≠ 0) :
    let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
    Set.InjOn ψ (W : Set ℝ²) ∧
      ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
        c ∈ line[ℝ, a, b] ↔ ψ c ∈ line[ℝ, ψ a, ψ b] := by
  intro ψ
  obtain ⟨hinj, hforward⟩ :=
    projective_map_inj_and_collinear φ hφ
  let W' := W.image ψ
  let χ (x : ℝ²) : ℝ² := ((φ.symm (1, x)).1)⁻¹ • (φ.symm (1, x)).2
  have hlift (x : ℝ²) (hx : x ∈ W) :
      φ.symm (1, ψ x) = ((φ (1, x)).1)⁻¹ • ((1 : ℝ), x) := by
    have h : ((1 : ℝ), ψ x) = ((φ (1, x)).1)⁻¹ • φ (1, x) := by
      apply Prod.ext
      · simp [inv_mul_cancel₀ (hφ x hx)]
      · rfl
    rw [h, map_smul, LinearEquiv.symm_apply_apply]
  have hχ (x : ℝ²) (hx : x ∈ W) : χ (ψ x) = x := by
    change ((φ.symm (1, ψ x)).1)⁻¹ • (φ.symm (1, ψ x)).2 = x
    rw [hlift x hx]
    simp [smul_smul, mul_inv_cancel₀ (hφ x hx)]
  have hvalid (x : ℝ²) (hx : x ∈ W') : (φ.symm (1, x)).1 ≠ 0 := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [hlift y hy]
    simp [hφ y hy]
  obtain ⟨_, hback⟩ :=
    projective_map_inj_and_collinear φ.symm hvalid
  refine ⟨hinj, ?_⟩
  intro a ha b hb c hc
  refine ⟨hforward a ha b hb c hc, ?_⟩
  intro h
  have hmem : χ (ψ c) ∈ line[ℝ, χ (ψ a), χ (ψ b)] :=
    hback _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      _ (Finset.mem_image_of_mem _ hc) h
  rwa [hχ a ha, hχ b hb, hχ c hc] at hmem

private theorem projective_chart_no_five {W : Finset ℝ²} {ψ : ℝ² → ℝ²}
    (hW : NonCollinearFor 5 (W : Set ℝ²)) (hinj : Set.InjOn ψ (W : Set ℝ²))
    (hline : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
      c ∈ line[ℝ, a, b] ↔ ψ c ∈ line[ℝ, ψ a, ψ b]) :
    NonCollinearFor 5 (W.image ψ : Set ℝ²) := by
  intro U hU hfin hcard hcol
  let V : Set ℝ² := (W : Set ℝ²) ∩ ψ ⁻¹' U
  have hVW : V ⊆ (W : Set ℝ²) := Set.inter_subset_left
  have hVfin := W.finite_toSet.subset hVW
  have himage : ψ '' V = U := by
    ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      exact hq.2
    · intro hp
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp (hU hp)
      refine ⟨q, ⟨hq, ?_⟩, he⟩
      change ψ q ∈ U
      rwa [he]
  have hVc : V.ncard = 5 := (hinj.mono hVW).ncard_image.symm.trans
    ((congrArg Set.ncard himage).trans hcard)
  obtain ⟨a, b, ha, hb, hne⟩ := (Set.one_lt_ncard_iff hVfin).mp (by rw [hVc]; decide)
  apply hW V hVW hVfin hVc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun c hc => ?_⟩
  have hcL := (hline a ha.1 b hb.1 c hc.1).mpr
    (hcol.mem_affineSpan_of_mem_of_ne ha.2 hb.2 hc.2 (fun h => hne (hinj ha.1 hb.1 h)))
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hcL
  exact ⟨t, by simpa only [AffineMap.lineMap_apply] using ht.symm⟩
set_option maxHeartbeats 1000000 in
private theorem transport_seeded_lines {W : Finset ℝ²} {ψ : ℝ² → ℝ²}
    (hinj : Set.InjOn ψ (W : Set ℝ²))
    (hline : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
      c ∈ line[ℝ, a, b] ↔ ψ c ∈ line[ℝ, ψ a, ψ b])
    (G H : (MvPolynomial (Fin 2) ℝ)) (hz : ∀ x ∈ W, eval x G = 0 ↔ eval (ψ x) H = 0)
    (B : Finset (AffineSubspace ℝ ℝ²))
    (hB : ∀ L ∈ B, (L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3)) :
    ∃ B' : Finset (AffineSubspace ℝ ℝ²), B.card = B'.card ∧
      ∀ L ∈ B', L ∈ linesWithPointsFor 4 (W.image ψ : Set ℝ²) ∧
        ((W.image ψ).filter (fun p => p ∈ L ∧ eval p H = 0)).card = 3 := by
  classical
  have endpoints (L : (AffineSubspace ℝ ℝ²)) (h : L ∈ B) :
      ∃ ab : ℝ² × ℝ², ab.1 ∈ W ∧ ab.2 ∈ W ∧ ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] = L := by
    obtain ⟨a, ha, b, hb, hne, he⟩ := (hB L h).1.1
    exact ⟨(a, b), ha, hb, hne, he⟩
  let ab (L : (AffineSubspace ℝ ℝ²)) : ℝ² × ℝ² := if h : L ∈ B then (endpoints L h).choose else 0
  have hab (L : (AffineSubspace ℝ ℝ²)) (h : L ∈ B) :
      (ab L).1 ∈ W ∧ (ab L).2 ∈ W ∧ (ab L).1 ≠ (ab L).2 ∧
        line[ℝ, (ab L).1, (ab L).2] = L := by
    simpa only [ab, dif_pos h] using (endpoints L h).choose_spec
  let imageLine (L : (AffineSubspace ℝ ℝ²)) := line[ℝ, ψ (ab L).1, ψ (ab L).2]
  have hmem (L : (AffineSubspace ℝ ℝ²)) (hL : L ∈ B) (p : ℝ²) (hp : p ∈ W) :
      p ∈ L ↔ ψ p ∈ imageLine L := by
    obtain ⟨ha, hb, _, he⟩ := hab L hL
    simpa only [he, imageLine] using hline _ ha _ hb p hp
  have hI : Set.InjOn imageLine (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro K hK L hL he
    obtain ⟨ha, hb, hne, hjoin⟩ := hab K hK
    have hinL (p : ℝ²) (hp : p ∈ W) (h : p ∈ K) : p ∈ L :=
      (hmem L hL p hp).mpr (he ▸ (hmem K hK p hp).mp h)
    have hleft : (ab K).1 ∈ line[ℝ, (ab K).1, (ab K).2] := left_mem_affineSpan_pair ..
    have hright : (ab K).2 ∈ line[ℝ, (ab K).1, (ab K).2] := right_mem_affineSpan_pair ..
    rw [hjoin] at hleft hright
    exact hjoin.symm.trans (line_eq_join (hB L hL).1
      (hinL _ ha hleft) (hinL _ hb hright) hne)
  refine ⟨B.image imageLine, (Finset.card_image_of_injOn hI).symm, ?_⟩
  intro L hL
  obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨ha, hb, hne, _⟩ := hab K hK
  have hcount (P Q : ℝ² → Prop) [DecidablePred P] [DecidablePred Q]
      (h : ∀ x ∈ W, P x ↔ Q (ψ x)) :
      ((W.image ψ).filter Q).card = (W.filter P).card := by
    have him : (W.image ψ).filter Q = (W.filter P).image ψ := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyW, hyQ⟩ := Finset.mem_filter.mp hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyW
        exact Finset.mem_image_of_mem ψ (Finset.mem_filter.mpr ⟨hx, (h x hx).mpr hyQ⟩)
      · intro hy
        obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hx, hxP⟩ := Finset.mem_filter.mp hxP
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ψ hx, (h x hx).mp hxP⟩
    rw [him]
    exact Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset P W)))
  refine ⟨⟨⟨_, Finset.mem_image_of_mem ψ ha, _, Finset.mem_image_of_mem ψ hb,
    fun h => hne (hinj ha hb h), rfl⟩, ?_⟩, ?_⟩
  · have hc := hcount (fun p => p ∈ K) (fun p => p ∈ imageLine K) (hmem K hK)
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset] at hc
    have hset (M : (AffineSubspace ℝ ℝ²)) (T : Finset ℝ²) :
        ((T.filter (fun p => p ∈ M) : Finset ℝ²) : Set ℝ²) = (M : Set ℝ²) ∩ T := by
      ext p
      simp [and_comm]
    rw [hset, hset] at hc
    exact hc.trans (hB K hK).1.2
  · exact (hcount (fun p => p ∈ K ∧ eval p G = 0)
      (fun p => p ∈ imageLine K ∧ eval p H = 0)
      (fun x hx => and_congr (hmem K hK x hx) (hz x hx))).trans (hB K hK).2
private theorem chart_boundary_card_le_four {W : Finset ℝ²} (hW : NonCollinearFor 5 (W : Set ℝ²))
    (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)) :
    (W.filter (fun p => (φ (1, p)).1 = 0)).card ≤ 4 := by
  let f : ℝ² →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ²).comp
    (φ.toLinearMap.comp (LinearMap.inr ℝ ℝ ℝ²))
  let D := W.filter (fun p => (φ (1, p)).1 = 0)
  by_contra! hD
  obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq (show 5 ≤ D.card from hD)
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  have hzero (p : ℝ²) (hp : p ∈ U) : (φ (1, p)).1 = 0 := (Finset.mem_filter.mp (hU hp)).2
  have hfun (p q : ℝ²) : f (p - q) = (φ (1, p)).1 - (φ (1, q)).1 := by
    change (φ (0, p - q)).1 = _
    rw [show ((0 : ℝ), p - q) = (1, p) - (1, q) by simp, map_sub]
    rfl
  have hf : ∃ v, f v ≠ 0 := by
    let q := φ.symm ((1 : ℝ), 0)
    refine ⟨q.2 - q.1 • p₀, ?_⟩
    change (φ (0, q.2 - q.1 • p₀)).1 ≠ 0
    have hq : ((0 : ℝ), q.2 - q.1 • p₀) = q - q.1 • ((1 : ℝ), p₀) := by
      apply Prod.ext <;> simp
    rw [hq, map_sub, map_smul]
    change (φ q).1 - q.1 * (φ (1, p₀)).1 ≠ 0
    rw [hzero p₀ hp₀]
    simp [q]
  obtain ⟨v, hv⟩ := hf
  have hs : Function.Surjective f := by
    intro y
    refine ⟨(y / f v) • v, ?_⟩
    simpa only [map_smul, smul_eq_mul] using div_mul_cancel₀ y hv
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hr
  apply hW (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hc)
  apply collinear_iff_finrank_le_one.mpr
  have hspan : vectorSpan ℝ (U : Set ℝ²) ≤ f.ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨p, hp, q, hq, rfl⟩
    change (p -ᵥ q) ∈ f.ker
    rw [LinearMap.mem_ker, vsub_eq_sub, hfun, hzero p hp, hzero q hq, sub_zero]
  exact (Submodule.finrank_mono hspan).trans (by omega)

private theorem cubic_sparse (charts : ScanFlex.A5Round3.p208) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (W : Finset ℝ²), N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      ∀ (G : MvPolynomial (Fin 2) ℝ), G.totalDegree = 3 →
        Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
            (W.filter (fun p => p ∈ L ∧ eval p G = 0)).card = 3) →
          (B.card : ℝ) ≤ ε * (W.card : ℝ) ^ 2 := by
  classical
  intro ε hε
  obtain ⟨M, hM⟩ := short_seeded_density (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (8 / ε)
  refine ⟨max (M + 4) N, ?_⟩
  intro W hsize hW G hdeg hirr L hL
  obtain ⟨A, B, φ, hφ⟩ := charts G hdeg hirr
  let D := W.filter (fun p => (φ (1, p)).1 = 0)
  let W₀ := W \ D
  let L₀ := L.filter (fun l => ∀ x ∈ D, x ∉ l)
  let ψ (x : ℝ²) := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
  have hD (p : ℝ²) (hp : p ∈ W₀) : (φ (1, p)).1 ≠ 0 := by
    obtain ⟨hpW, hpD⟩ := Finset.mem_sdiff.mp hp
    exact fun hz => hpD (Finset.mem_filter.mpr ⟨hpW, hz⟩)
  have hc : D.card ≤ 4 := chart_boundary_card_le_four hW φ
  have hsub : W₀ ⊆ W := Finset.sdiff_subset
  obtain ⟨hcost, hseed⟩ := erase_boundary_lines W D G L hL
  obtain ⟨hinj, hline⟩ := projective_chart_incidence (W := W₀) φ hD
  have hcap := projective_chart_no_five
    (NonCollinearFor.subset (Finset.coe_subset.mpr hsub) hW) hinj hline
  let G' : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 + C A * X 0 + C B - X 1 ^ 2
  obtain ⟨L', hL', hseed'⟩ := transport_seeded_lines hinj hline G G'
    (fun p hp => hφ p (hD p hp)) L₀ hseed
  have hsum : W₀.card + D.card = W.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  have hsize₀ : M ≤ (W₀.image ψ).card := by
    rw [Finset.card_image_of_injOn hinj]
    have hbound := (le_max_left (M + 4) N).trans hsize
    omega
  have hbound := hM (W₀.image ψ) hsize₀ hcap A B L' hseed'
  have himage : ((W₀.image ψ).card : ℝ) ≤ W.card := by
    exact_mod_cast (Finset.card_image_le.trans (Finset.card_le_card hsub) :
      (W₀.image ψ).card ≤ W.card)
  have h4 : (4 : ℝ) ≤ ε / 2 * W.card := by
    have hn : (N : ℝ) ≤ W.card := by exact_mod_cast (le_max_right (M + 4) N).trans hsize
    nlinarith [(div_le_iff₀ hε).mp (hN.trans hn)]
  calc
    (L.card : ℝ) ≤ (D.card : ℝ) * W.card + L₀.card := by exact_mod_cast hcost
    _ ≤ 4 * (W.card : ℝ) + ε / 2 * (W.card : ℝ)^2 := by
      apply add_le_add
      · gcongr
        exact_mod_cast hc
      · rw [hL']
        exact hbound.trans (by gcongr)
    _ ≤ ε * (W.card : ℝ)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ W.card by positivity)]

end Round7Cubic

namespace Round7Cubic

open EuclideanGeometry Finset MvPolynomial A5Round2
open scoped Affine Classical

private theorem linear_quadratic_factor {P : BiPoly ℂ} (hP : P ≠ 0)
    (hdeg : P.totalDegree = 3) (hI : ¬ Irreducible P) :
    ∃ g q : BiPoly ℂ, g ≠ 0 ∧ g.totalDegree ≤ 1 ∧ q.totalDegree ≤ 2 ∧ P = g * q := by
  have hu : ¬ IsUnit P := fun h => by
    have := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    omega
  have hsplit : ∃ a b : BiPoly ℂ, P = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra h
    apply hI
    refine ⟨hu, fun a b hab => ?_⟩
    by_contra! hb
    exact h ⟨a, b, hab, hb.1, hb.2⟩
  obtain ⟨a, b, he, ha, hb⟩ := hsplit
  have ha0 : a ≠ 0 := by rintro rfl; exact hP (by simpa using he)
  have hb0 : b ≠ 0 := by rintro rfl; exact hP (by simpa using he)
  have hdegpos {f : BiPoly ℂ} (hf : f ≠ 0) (hn : ¬ IsUnit f) : 0 < f.totalDegree := by
    by_contra! h
    have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have hcoeff : f.coeff 0 ≠ 0 := fun hz => hf (by simpa [hz] using heq)
    exact hn (heq ▸ (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C)
  have ha' := hdegpos ha0 ha
  have hb' := hdegpos hb0 hb
  have ht : a.totalDegree + b.totalDegree = 3 := by
    rw [← totalDegree_mul_of_isDomain ha0 hb0, ← he, hdeg]
  by_cases h : a.totalDegree ≤ 1
  · exact ⟨a, b, ha0, h, by omega, he⟩
  · exact ⟨b, a, hb0, by omega, by omega, by rw [mul_comm, ← he]⟩

private theorem reducible_seeded_bound (W : Finset ℝ²) (hW : NoFive W)
    (F : BiPoly ℝ) (hF : F ≠ 0) (hdeg : F.totalDegree = 3)
    (hI : ¬ Irreducible (MvPolynomial.map Complex.ofRealHom F))
    (B : Finset SampleLine)
    (hB : ∀ L ∈ B, Seeded W F L ∧ ∃ x ∈ L, eval x F ≠ 0) :
    B.card ≤ 4 * W.card := by
  let P := MvPolynomial.map Complex.ofRealHom F
  have hP : P ≠ 0 := fun h => hF
    (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective (by simpa using h))
  obtain ⟨g, q, hg, hgd, hqd, he⟩ :=
    linear_quadratic_factor hP ((p66 F).trans hdeg) hI
  let D := W.filter (fun p => eval (lift p) g = 0)
  have hD : D.card ≤ 4 := A5LineSplit.p686 hg hgd W hW
  let B₀ := B.filter (fun L => ∀ p ∈ D, p ∉ L)
  obtain ⟨hcount, _⟩ := erase_boundary_lines W D F B (fun L hL => (hB L hL).1)
  have hEmpty : B₀ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro L hL
    obtain ⟨hLB, havoid⟩ := Finset.mem_filter.mp hL
    obtain ⟨hline, hthree⟩ := (hB L hLB).1
    obtain ⟨x, _, y, _, _, hjoin⟩ := hline.1
    let S := W.filter (fun p => p ∈ L ∧ eval p F = 0)
    have hz (p : S) : eval (lift p.val) q = 0 := by
      obtain ⟨hpW, hpL, hpF⟩ := Finset.mem_filter.mp p.property
      have hzP : eval (lift p.val) P = 0 := by rw [p101, hpF, Complex.ofReal_zero]
      rw [he, map_mul, mul_eq_zero] at hzP
      exact hzP.resolve_left (fun hz => havoid p.val (Finset.mem_filter.mpr ⟨hpW, hz⟩) hpL)
    have hp (p : S) : ∃ t : ℂ, AffineMap.lineMap (lift x) (lift y) t = lift p.val := by
      have hpL := (Finset.mem_filter.mp p.property).2.1
      rw [← hjoin] at hpL
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (p188 hpL)
      exact ⟨t, ht⟩
    let t (p : S) : ℂ := (hp p).choose
    have ht (p : S) : AffineMap.lineMap (lift x) (lift y) (t p) = lift p.val :=
      (hp p).choose_spec
    have htinj : Function.Injective t := by
      intro a b hab
      apply Subtype.ext
      exact p39 ((ht a).symm.trans (by rw [hab]; exact ht b))
    let Q := H3ElekesSzabo.p1 q (lift x) (lift y - lift x)
    have hQdeg : Q.natDegree ≤ 2 := (H3ElekesSzabo.p121 _ _ _).trans hqd
    have hval (z : ℂ) : Q.eval z = eval (AffineMap.lineMap (lift x) (lift y) z) q := by
      rw [show Q = H3ElekesSzabo.p1 q (lift x) (lift y - lift x) from rfl, p51, p63]
    have hQ : Q = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q htinj
        (fun p => by rw [hval, ht p]; exact hz p)
      rw [Fintype.card_coe, hthree]
      omega
    obtain ⟨z, hzL, hzF⟩ := (hB L hLB).2
    rw [← hjoin] at hzL
    obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (p188 hzL)
    have hzq : eval (lift z) q = 0 := by
      rw [← hu, ← hval, hQ, Polynomial.eval_zero]
    have hzP : eval (lift z) P = 0 := by rw [he, map_mul, hzq, mul_zero]
    exact hzF (Complex.ofReal_eq_zero.mp ((p101 z F).symm ▸ hzP))
  change B.card ≤ D.card * W.card + B₀.card at hcount
  rw [hEmpty, Finset.card_empty, add_zero] at hcount
  exact hcount.trans (Nat.mul_le_mul_right _ hD)

end Round7Cubic

open EuclideanGeometry MvPolynomial
open scoped Affine Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H2_R1.H1 := by
  classical
  intro η hη
  obtain ⟨M, hM⟩ := Round7Cubic.cubic_sparse
    (ScanFlex.A5Round3.p763 ScanFlex.A5Round4.p458) (η / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (8 / η)
  refine ⟨1, zero_lt_one, max 1 (max M N), ?_⟩
  intro W hW hw F hF hd B hbig hb
  have hc : 0 < W.card := (le_max_left ..).trans hW
  have hs : max M N ≤ W.card := (le_max_right ..).trans hW
  have hseed (L) (hL : L ∈ B) : Seeded W F L ∧ ∃ x ∈ L, eval x F ≠ 0 := by
    obtain ⟨hline, hproper, hthree, _⟩ := hb L hL
    exact ⟨⟨hline, hthree⟩, hproper⟩
  have hsmall : (B.card : ℝ) ≤ η / 2 * (W.card : ℝ)^2 := by
    by_cases hI : Irreducible (MvPolynomial.map Complex.ofRealHom F)
    · exact hM W ((le_max_left ..).trans hs) hw F hd hI B (fun L hL => (hseed L hL).1)
    · have hlinN := Round7Cubic.reducible_seeded_bound W hw F hF hd hI B hseed
      have hlin : (B.card : ℝ) ≤ 4 * (W.card : ℝ) := by exact_mod_cast hlinN
      have hsize : (N : ℝ) ≤ W.card := by exact_mod_cast (le_max_right M N).trans hs
      have hηW := (div_le_iff₀ hη).mp (hN.trans hsize)
      have hfour : (4 : ℝ) ≤ η / 2 * W.card := by linarith
      exact hlin.trans (by
        nlinarith [mul_le_mul_of_nonneg_right hfour (show (0 : ℝ) ≤ W.card by positivity)])
  have hpos : 0 < η / 2 * (W.card : ℝ)^2 := by positivity
  exfalso
  linarith
