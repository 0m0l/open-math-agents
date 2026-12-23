import OMAReductions.R_erdos_558_R1
import Mathlib

-- Step erdos-558.R1.H4: assembled from merged reduction erdos-558.R2 and its accepted proofs R2.H1 and R2.H4.
-- All credit for the mathematics goes to the original authors.

-- Credit: @dogaozden

section

open Finset Filter Asymptotics OMA.S_erdos_558 MvPolynomial Pointwise

lemma few_common {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k) (hno : ¬ HasMonoKst c s t)
    (i : Fin k) (T : Finset (Fin m)) (hT : T.card = t) :
    (univ.filter fun v : Fin m => T ⊆ (univ.erase v).filter fun u => c s(v, u) = i).card
      ≤ s - 1 := by
  by_contra! h
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (Nat.le_of_pred_lt h)
  have H v (hv : v ∈ S) u (hu : u ∈ T) := mem_filter.1 ((mem_filter.1 (hS hv)).2 hu)
  exact hno ⟨i, S, T, disjoint_left.2 fun v hv hu => ne_of_mem_erase (H v hv v hu).1 rfl, hcard,
    hT, fun v hv u hu => (H v hv u hu).2⟩

lemma upper {m k s t : ℕ} (c : Sym2 (Fin m) → Fin k) (hno : ¬ HasMonoKst c s t) :
    ∑ v : Fin m, ∑ i : Fin k, (((univ.erase v).filter fun u => c s(v, u) = i).card).choose t
      ≤ k * (m.choose t * (s - 1)) := by
  have h1 (v : Fin m) (i : Fin k) : (((univ.erase v).filter fun u => c s(v, u) = i).card).choose t
      = ∑ T ∈ powersetCard t univ,
        if T ⊆ (univ.erase v).filter (fun u => c s(v, u) = i) then 1 else 0 := by
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  simp_rw [h1]
  rw [sum_comm]
  calc _ ≤ ∑ i : Fin k, ∑ T ∈ powersetCard t (univ : Finset (Fin m)), (s - 1) := by
        gcongr with i
        rw [sum_comm]
        gcongr with T hT
        rw [← card_filter]
        exact few_common c hno i T (mem_powersetCard.1 hT).2
    _ = _ := by simp

lemma degsum {m k : ℕ} (c : Sym2 (Fin m) → Fin k) (v : Fin m) :
    ∑ i : Fin k, ((univ.erase v).filter fun u => c s(v, u) = i).card = m - 1 := by
  rw [← card_eq_sum_card_fiberwise (f := fun u => c s(v, u)) fun _ _ => mem_univ _,
    card_erase_of_mem (mem_univ v), card_fin]

lemma forces_of (k s n m : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hm : 2 * k * (n + 1) + 2 ^ (n + 1) * k ^ (n + 1) * s ≤ m) :
    Forces k s (n + 1) m := by
  intro c
  by_contra hno
  set d : Fin m → Fin k → ℕ := fun v i => ((univ.erase v).filter fun u => c s(v, u) = i).card
  set X := ∑ v : Fin m, ∑ i : Fin k, (d v i - n)
  have hXlow : m * (m - 1) ≤ X + m * (k * n) := by
    calc m * (m - 1) = ∑ v : Fin m, ∑ i, d v i := by simp [d, degsum]
      _ ≤ ∑ v : Fin m, ∑ i : Fin k, (d v i - n + n) := by gcongr; omega
      _ = X + m * (k * n) := by simp only [sum_add_distrib, sum_const, card_fin, smul_eq_mul, X]
  have hXup : X ^ (n + 1) ≤ (m * k) ^ n * (k * (m ^ (n + 1) * (s - 1))) := by
    have h := pow_sum_le_card_mul_sum_pow (s := (univ : Finset (Fin m × Fin k)))
      (f := fun p => d p.1 p.2 - n) (fun _ _ => Nat.zero_le _) n
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    simp only [← univ_product_univ, sum_product] at h
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    calc _ ≤ ∑ v : Fin m, ∑ i : Fin k, (n + 1).factorial * (d v i).choose (n + 1) := by
          gcongr with v hv i hi
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          simpa using Nat.pow_sub_le_descFactorial (d v i) (n + 1)
      _ = (n + 1).factorial * ∑ v : Fin m, ∑ i : Fin k, (d v i).choose (n + 1) := by
          simp only [mul_sum]
      _ ≤ (n + 1).factorial * (k * (m.choose (n + 1) * (s - 1))) :=
          Nat.mul_le_mul_left _ (upper c hno)
      _ = k * ((n + 1).factorial * m.choose (n + 1) * (s - 1)) := by ring
      _ ≤ _ := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow m (n + 1)))
  have hm2 : 2 * k * (n + 1) ≤ m := by omega
  have hmpos : 0 < m := (show 0 < 2 * k * (n + 1) by positivity).trans_le hm2
  have h2X : m * m ≤ 2 * X := by
    obtain ⟨q, hq⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    rw [hq, show q + 1 - 1 = q by omega] at hXlow
    rw [hq] at hm2 ⊢
    nlinarith
  have hbig : m * (m ^ n * m ^ (n + 1)) ≤ (2 ^ (n + 1) * k ^ (n + 1) * (s - 1)) * (m ^ n * m ^ (n + 1)) := by
    calc m * (m ^ n * m ^ (n + 1)) = (m * m) ^ (n + 1) := by ring
      _ ≤ (2 * X) ^ (n + 1) := Nat.pow_le_pow_left h2X _
      _ = 2 ^ (n + 1) * X ^ (n + 1) := by ring
      _ ≤ 2 ^ (n + 1) * ((m * k) ^ n * (k * (m ^ (n + 1) * (s - 1)))) :=
          Nat.mul_le_mul_left _ hXup
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right hbig (by positivity)
  have := Nat.mul_lt_mul_of_pos_left (show s - 1 < s by omega)
    (show 0 < 2 ^ (n + 1) * k ^ (n + 1) by positivity)
  omega

lemma forces_bound (k s t : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Forces k s t (2 * k * t + 2 ^ t * k ^ t * s) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  exact forces_of k s n _ hk hs le_rfl

lemma R_le (k s t : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    R k s t ≤ (2 * t + 2 ^ t * s) * k ^ t :=
  (Nat.sInf_le (forces_bound k s t hk hs ht)).trans (by nlinarith [Nat.le_self_pow (by omega : t ≠ 0) k])

lemma mem_valuationSubring_of_products {F L : Type*} [Field F] [Field L]
    {n : ℕ} (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j))
    (c : F →+* L) (V : ValuationSubring L) (hc : ∀ v, c v ∈ V)
    (x : Fin n → L) (hx : ∀ i, (∏ j, (x j - c (a i j))) ∈ V) :
    ∀ j, x j ∈ V := by
  by_contra! h
  obtain ⟨j₀, hj₀⟩ := h
  have hlarge (i : Fin n) : 1 < V.valuation (x j₀ - c (a i j₀)) := lt_of_not_ge fun h =>
    hj₀ (by simpa using V.add_mem _ _ ((V.valuation_le_one_iff _).1 h) (hc (a i j₀)))
  have hsmall (i : Fin n) : ∃ j, (x j - c (a i j)) ∈ V.nonunits := by
    by_contra! h
    have hprod := prod_lt_prod (f := fun _ : Fin n => (1 : V.ValueGroup))
      (fun _ _ => zero_lt_one) (fun j _ => le_of_not_gt (h j)) ⟨j₀, mem_univ _, hlarge i⟩
    rw [prod_const_one, ← map_prod] at hprod
    exact hprod.not_ge ((V.valuation_le_one_iff _).mpr (hx i))
  choose j hj using hsmall
  have hinj : Function.Injective j := by
    intro i i' he
    by_contra hne
    have hcoeff : a i' (j i) - a i (j i) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne ((ha _ h).symm))
    have hm := V.nonunits.sub_mem (hj i) (show x (j i) - c (a i' (j i)) ∈ V.nonunits by
      rw [he]; exact hj i')
    have hmem : c (a i' (j i) - a i (j i)) ∈ V.nonunits := by
      rw [map_sub]
      rwa [sub_sub_sub_cancel_left] at hm
    rw [V.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀] at hmem
    exact hmem.elim hcoeff (fun h => h (hc _))
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.1 hinj j₀
  have hlt := V.mem_nonunits_iff.1 (hj i)
  rw [hi] at hlt
  exact hlt.not_ge (hlarge i).le

noncomputable def rowPolynomial {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (i : Fin n) : MvPolynomial (Fin n) F :=
  ∏ j, (X j - C (a i j))

/-- The subalgebra generated by the row polynomials makes every variable integral. -/
lemma rowIntegral {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    Algebra.IsIntegral (Algebra.adjoin F (Set.range (rowPolynomial a))) (MvPolynomial (Fin n) F) := by
  let A := MvPolynomial (Fin n) F
  let B := Algebra.adjoin F (Set.range (rowPolynomial a))
  let L := FractionRing A
  let m := algebraMap A L
  let c : F →+* L := m.comp C
  have hX (j : Fin n) : IsIntegral B (X j : A) := by
    apply RingHom.IsIntegralElem.of_map (g := m) (IsFractionRing.injective A L)
    rw [← IsScalarTower.algebraMap_eq B A L]
    change m (X j) ∈ (integralClosure B L).toSubring
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure B L).toSubring),
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hB (r : B) : algebraMap B L r ∈ V :=
      hV (show algebraMap B L r ∈ (integralClosure B L).toSubring from isIntegral_algebraMap)
    refine mem_valuationSubring_of_products a ha c V (fun r => ?_) (fun j => m (X j))
      (fun i => ?_) j
    · exact hB (algebraMap F B r)
    · have h := hB ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
      rw [IsScalarTower.algebraMap_apply B A L] at h
      change m (rowPolynomial a i) ∈ V at h
      simpa only [c, rowPolynomial, map_prod, map_sub, RingHom.comp_apply] using h
  refine ⟨fun p => ?_⟩
  change p ∈ integralClosure B A
  induction p using MvPolynomial.induction_on with
  | C r => exact isIntegral_algebraMap (R := B) (A := A) (x := algebraMap F B r)
  | add p q hp hq => exact (integralClosure B A).add_mem hp hq
  | mul_X p j hp => exact (integralClosure B A).mul_mem hp (hX j)

lemma eval_sub_mul_mem {F : Type*} [Field F] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) F)} (g : MvPolynomial (Fin n) F)
    (z : Fin n → F) (hx : ∀ j, (X j - C (z j)) * g ∈ I)
    (p : MvPolynomial (Fin n) F) : (p - C (eval z p)) * g ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    convert I.add_mem hp hq using 1
    simp only [map_add]
    ring
  | mul_X p j hp =>
    convert I.add_mem (I.mul_mem_left (X j) hp) (I.mul_mem_left (C (eval z p)) (hx j)) using 1
    simp only [map_mul, eval_X]
    ring

/-- The zero fiber is spanned by the products obtained by omitting one factor in
each row according to a permutation. -/
lemma rowSpans {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → Fin n → F) (ha : ∀ j, Function.Injective (fun i => a i j)) :
    let A := MvPolynomial (Fin n) F
    let B := Algebra.adjoin F (Set.range (rowPolynomial a))
    let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    ∃ g : Equiv.Perm (Fin n) → A,
      (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔
        Ideal.span (Set.range f) • (⊤ : Submodule B A) := by
  dsimp only
  let A := MvPolynomial (Fin n) F
  let B := Algebra.adjoin F (Set.range (rowPolynomial a))
  let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let l (i j : Fin n) : A := X j - C (a i j)
  let g (σ : Equiv.Perm (Fin n)) : A :=
    ∏ i, ∏ j ∈ univ.erase (σ i), l i j
  refine ⟨g, ?_⟩
  change (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔ Ideal.span (Set.range f) • ⊤
  rw [Ideal.smul_top_eq_map, Ideal.map_span, ← Set.range_comp]
  change (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g) ⊔
    (Ideal.span (Set.range (rowPolynomial a))).restrictScalars B
  let I : Ideal A := Ideal.span (Set.range (rowPolynomial a))
  let N := Submodule.span B (Set.range g)
  have hspan : I ⊔ Ideal.span (Set.range g) = ⊤ := by
    by_contra ht
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ ht
    have : P.IsPrime := hP.isPrime
    have hrow (i : Fin n) : ∃ j, l i j ∈ P := by
      obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1
        (show ∏ j, l i j ∈ P from (le_sup_left.trans hle) (Ideal.subset_span ⟨i, rfl⟩))
      exact ⟨j, hj⟩
    have hcol {i i' j : Fin n} (hi : l i j ∈ P) (hi' : l i' j ∈ P) : i = i' := by
      by_contra hne
      have hm := P.sub_mem hi hi'
      have hu : IsUnit (C (a i' j - a i j) : A) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (ha j h).symm))).map C
      have hm' : C (a i' j - a i j) ∈ P := by
        simpa only [l, sub_sub_sub_cancel_left, map_sub] using hm
      exact hP.ne_top (P.eq_top_of_isUnit_mem hm' hu)
    choose σ hσ using hrow
    have hσi : Function.Injective σ := fun i i' he => hcol (hσ i) (he ▸ hσ i')
    let e := Equiv.ofBijective σ ⟨hσi, Finite.injective_iff_surjective.mp hσi⟩
    have hg : g e ∈ P := (le_sup_right.trans hle) (Ideal.subset_span ⟨e, rfl⟩)
    obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp (show
      (∏ i, ∏ j ∈ univ.erase (e i), l i j) ∈ P from hg)
    obtain ⟨j, hj, hjP⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    obtain ⟨i', rfl⟩ := e.surjective j
    exact (mem_erase.1 hj).1 (congrArg e (hcol hjP (hσ i')).symm)
  have hmul (σ : Equiv.Perm (Fin n)) (j : Fin n) :
      (X j - C (a (σ.symm j) j)) * g σ ∈ I := by
    apply I.mem_of_dvd _ (Ideal.subset_span ⟨σ.symm j, rfl⟩)
    have hd := dvd_prod_of_mem
      (fun i => ∏ l' ∈ univ.erase (σ i), l i l') (mem_univ (σ.symm j))
    have he : rowPolynomial a (σ.symm j) =
        l (σ.symm j) j * ∏ l' ∈ univ.erase (σ (σ.symm j)), l (σ.symm j) l' := by
      rw [σ.apply_symm_apply]
      exact (mul_prod_erase univ (l (σ.symm j)) (mem_univ j)).symm
    rw [he]
    exact mul_dvd_mul_left _ hd
  change (⊤ : Submodule B A) ≤ N ⊔ I.restrictScalars B
  intro p _
  have hp : p ∈ Ideal.span (Set.range (rowPolynomial a) ∪ Set.range g) := by
    rw [Ideal.span_union]
    change p ∈ I ⊔ Ideal.span (Set.range g)
    rw [hspan]
    trivial
  have hmem : ∀ q : A, q * p ∈ N ⊔ I.restrictScalars B := by
    refine Submodule.span_induction (R := A) (p := fun v _ => ∀ q : A,
      q * v ∈ N ⊔ I.restrictScalars B) ?_ ?_ ?_ ?_ hp
    · rintro _ (⟨i, rfl⟩ | ⟨σ, rfl⟩) q
      · have hi : q * rowPolynomial a i ∈ I.restrictScalars B :=
          I.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
        exact (le_sup_right : I.restrictScalars B ≤ N ⊔ I.restrictScalars B) hi
      · have hq := eval_sub_mul_mem (I := I) (g σ) (fun j => a (σ.symm j) j) (hmul σ) q
        let b : B := algebraMap F B (eval (fun j => a (σ.symm j) j) q)
        have hb : b • g σ ∈ N := N.smul_mem _ (Submodule.subset_span ⟨σ, rfl⟩)
        refine Submodule.mem_sup.mpr ⟨_, hb, _, hq, ?_⟩
        change C (eval (fun j => a (σ.symm j) j) q) * g σ +
          (q - C (eval (fun j => a (σ.symm j) j) q)) * g σ = q * g σ
        ring
    · simp
    · intro v w _ _ hv hw q
      rw [mul_add]
      exact Submodule.add_mem _ (hv q) (hw q)
    · intro d v _ hv q
      exact (mul_assoc q d v) ▸ hv (q * d)
  simpa using hmem 1

lemma degree_le_of_scaled_span {B A γ : Type*} [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] [CommRing A] [IsDomain A] [Algebra B A] [Module.IsTorsionFree B A]
    [Fintype γ] (g : γ → A) {x : A} (hx : IsIntegral B x) {r : B}
    (hr : algebraMap B A r ≠ 0)
    (hspan : r • (⊤ : Submodule B A) ≤ Submodule.span B (Set.range g)) :
    (minpoly B x).natDegree ≤ Fintype.card γ := by
  let J := Algebra.adjoin B ({x} : Set A)
  let pb : PowerBasis B J := Algebra.adjoin.powerBasis' hx
  let mult : A →ₗ[B] A := LinearMap.lsmul B A r
  let incl : J →ₗ[B] A := J.val.toLinearMap
  have hmult : Function.Injective mult := by
    intro a b hab
    simp only [mult, LinearMap.lsmul_apply, Algebra.smul_def] at hab
    exact mul_left_cancel₀ hr hab
  have hincl : Function.Injective incl := Subtype.val_injective
  have hli : LinearIndependent B (fun i : Fin pb.dim => mult (incl (pb.basis i))) :=
    pb.basis.linearIndependent.map' (mult.comp incl)
      (LinearMap.ker_eq_bot.mpr (hmult.comp hincl))
  have hle : Set.range (fun i => mult (incl (pb.basis i))) ≤
      Submodule.span B (Set.range g) := by
    rintro _ ⟨i, rfl⟩
    apply hspan
    exact Submodule.smul_mem_pointwise_smul _ r ⊤ Submodule.mem_top
  let : Fintype (Set.range g) := Fintype.ofFinite _
  have hcard := linearIndependent_le_span' _ hli (Set.range g) hle
  have hc : pb.dim ≤ Fintype.card (Set.range g) := by simpa using hcard
  exact hc.trans (Fintype.card_range_le g)

/-- Kollár, Rónyai and Szabó's product equations have at most factorially many
solutions with distinct values of a fixed coordinate. -/
lemma card_product_solutions {F : Type*} [Field F] {n : ℕ}
    {ι : Type*} [Fintype ι] (a : Fin n → Fin n → F) (b : Fin n → F)
    (ha : ∀ j, Function.Injective (fun i => a i j))
    (u : ι → Fin n → F) (j : Fin n) (hu : Function.Injective (fun i => u i j))
    (he : ∀ v i, ∏ l, (u v l - a i l) = b i) :
    Fintype.card ι ≤ n.factorial := by
  classical
  rcases isEmpty_or_nonempty ι with h | ⟨⟨v₀⟩⟩
  · simp
  let A := MvPolynomial (Fin n) F
  let B := Algebra.adjoin F (Set.range (rowPolynomial a))
  let f : Fin n → B := fun i => ⟨rowPolynomial a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hInt : Algebra.IsIntegral B A := rowIntegral a ha
  have hF : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType F B A
  have hFin : Module.Finite B A := Algebra.IsIntegral.finite
  have hind := (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite F
    (rowPolynomial a) (by simp)).1
  have hNormal : IsIntegrallyClosed B := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  obtain ⟨g, hg⟩ := rowSpans a ha
  let m : Ideal B := Ideal.span (Set.range f)
  obtain ⟨r, hr, hspan⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl (show (⊤ : Submodule B A) ≤
      Submodule.span B (Set.range g) ⊔ m • ⊤ from hg)
  let ev0 : B →+* F := (eval (fun i => a i i)).comp (algebraMap B A)
  have hm : m ≤ RingHom.ker ev0 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change eval (fun j => a j j) (rowPolynomial a i) = 0
    simp only [rowPolynomial, map_prod, map_sub, eval_X, eval_C]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  have hr0 : r ≠ 0 := by
    intro hz
    have he : ev0 (r - 1) = 0 := hm hr
    simp [hz] at he
  let x : A := X j
  have hx : IsIntegral B x := hInt.1 _
  have hdegree : (minpoly B x).natDegree ≤ n.factorial := by
    have hr' : algebraMap B A r ≠ 0 := fun h => hr0 (Subtype.ext h)
    simpa only [Fintype.card_perm, Fintype.card_fin] using degree_le_of_scaled_span g hx hr' hspan
  let d : B →+* F := (eval (u v₀)).comp (algebraMap B A)
  have hev (v : ι) : (eval (u v)).comp (algebraMap B A) = d := by
    apply RingHom.ext
    intro z
    change eval (u v) z.1 = eval (u v₀) z.1
    refine Algebra.adjoin_induction ?_ (by simp) (fun _ _ _ _ hp hq => by simp [hp, hq])
      (fun _ _ _ _ hp hq => by simp [hp, hq]) z.2
    rintro _ ⟨i, rfl⟩
    simpa only [rowPolynomial, map_prod, map_sub, eval_X, eval_C] using
      (he v i).trans (he v₀ i).symm
  let P := (minpoly B x).map d
  have hp : P.Monic := (minpoly.monic hx).map d
  have hroot (v : ι) : u v j ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp.ne_zero, Polynomial.IsRoot,
      Polynomial.eval_map]
    have hv := congrArg (eval (u v)) (minpoly.aeval B x)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, hev v] at hv
    simpa only [x, eval_X] using hv
  let v' (v : ι) : P.roots.toFinset := ⟨u v j, hroot v⟩
  calc
    Fintype.card ι ≤ P.roots.toFinset.card := by
      simpa using Fintype.card_le_of_injective v' (fun _ _ h => hu (congrArg Subtype.val h))
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ ≤ n.factorial := (Polynomial.natDegree_map_le).trans hdegree
lemma ramsey_lower {A B : Type*} [Fintype A] [Fintype B] {k s t : ℕ}
    (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hB : Fintype.card B ≤ k) (col : A → A → B)
    (hsymm : ∀ a b, col a b = col b a)
    (hfree : ∀ (u : Fin s ↪ A) (v : Fin t ↪ A) (i : B),
      (∀ a b, col (u a) (v b) = i) → False) :
    Fintype.card A < R k s t := by
  by_contra! h
  let e : Fin (R k s t) ↪ A :=
    (Fin.castLEEmb h).trans (Fintype.equivFin A).symm.toEmbedding
  let d : B ↪ Fin k :=
    (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb hB)
  let c : Sym2 (Fin (R k s t)) → Fin k :=
    Sym2.lift ⟨fun x y => d (col (e x) (e y)), fun x y => congrArg d (hsymm _ _)⟩
  obtain ⟨i, S, T, _, hS, hT, hc⟩ := Nat.sInf_mem (s := {m | Forces k s t m}) ⟨_, forces_bound k s t hk hs ht⟩ c
  let S' : Fin s ≃ S := S.equivFinOfCardEq hS |>.symm
  let T' : Fin t ≃ T := T.equivFinOfCardEq hT |>.symm
  let u := S'.toEmbedding.trans ((Function.Embedding.subtype _).trans e)
  let v := T'.toEmbedding.trans ((Function.Embedding.subtype _).trans e)
  exact hfree u v _ fun a b => d.injective ((hc _ (S' a).2 _ (T' b).2).trans
    (hc _ (S' ⟨0, hs⟩).2 _ (T' ⟨0, ht⟩).2).symm)

lemma star_lower {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) : k < R k s 1 := by
  simpa using (ramsey_lower (A := Fin k) (B := Fin k) (s := s) (t := 1) hk (by omega) (by omega)
    (by simp) (· + ·) add_comm (fun u v c h => by
      have h' := (h ⟨0, by omega⟩ 0).trans (h ⟨1, by omega⟩ 0).symm
      have he := u.injective (add_right_cancel h')
      exact zero_ne_one (congrArg Fin.val he)))

lemma norm_lower {p n k s : ℕ} [Fact p.Prime] (hn : 0 < n) (hk : 2 * p ≤ k)
    (hs : n.factorial + 1 ≤ s) :
    p ^ n * (p - 1) < R k s (n + 1) := by
  classical
  let F := ZMod p
  let L := GaloisField p n
  let : Fintype L := Fintype.ofFinite L
  let V := L × Fˣ
  let N := Algebra.norm F (S := L)
  let w (a : V) : F := a.2
  have hw (a : V) : w a ≠ 0 := Units.ne_zero _
  let col (a b : V) : F ⊕ F :=
    if a.1 + b.1 = 0 then Sum.inl (w a + w b) else Sum.inr (N (a.1 + b.1) / (w a * w b))
  have hL : Fintype.card L = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  have hcard : Fintype.card V = p ^ n * (p - 1) := by
    exact (Fintype.card_prod L Fˣ).trans (congrArg₂ (· * ·) hL (ZMod.card_units p))
  rw [← hcard]
  have hp := (Fact.out : p.Prime).two_le
  have hs₂ : 2 ≤ s := by have := Nat.factorial_pos n; omega
  refine ramsey_lower (by omega) (by omega) (by omega) ?_ col ?_ ?_
  · rw [Fintype.card_sum, ZMod.card]
    omega
  · intro a b
    simp only [col, add_comm, mul_comm]
  · intro u v d hc
    let i₀ : Fin s := ⟨0, by omega⟩
    let j₀ : Fin (n + 1) := 0
    cases d with
    | inl d =>
      have he (i : Fin s) : (u i).1 + (v j₀).1 = 0 ∧ w (u i) + w (v j₀) = d := by
        have h := hc i j₀
        simp only [col] at h
        split_ifs at h with hz
        exact ⟨hz, Sum.inl.inj h⟩
      exact zero_ne_one (congrArg Fin.val (u.injective (Prod.ext
        (add_right_cancel ((he i₀).1.trans (he ⟨1, by omega⟩).1.symm))
        (Units.ext (add_right_cancel ((he i₀).2.trans (he ⟨1, by omega⟩).2.symm))))))
    | inr d =>
      have he (i : Fin s) (j : Fin (n + 1)) :
          (u i).1 + (v j).1 ≠ 0 ∧ N ((u i).1 + (v j).1) = d * (w (u i) * w (v j)) := by
        have h := hc i j
        simp only [col] at h
        split_ifs at h with hz
        exact ⟨hz, (div_eq_iff (mul_ne_zero (hw _) (hw _))).1 (Sum.inr.inj h)⟩
      have hd : d ≠ 0 := fun hz => (he i₀ j₀).1
        (Algebra.norm_eq_zero_iff.1 ((he i₀ j₀).2.trans (by rw [hz, zero_mul])))
      have hu : Function.Injective (fun i => (u i).1) := fun i i' h => u.injective (Prod.ext h
        (Units.ext (mul_right_cancel₀ (hw _) (mul_left_cancel₀ hd ((he i j₀).2.symm.trans
          ((congrArg (fun x => N (x + (v j₀).1)) h).trans (he i' j₀).2))))))
      have hv : Function.Injective (fun j => (v j).1) := fun j j' h => v.injective (Prod.ext h
        (Units.ext (mul_left_cancel₀ (hw _) (mul_left_cancel₀ hd ((he i₀ j).2.symm.trans
          ((congrArg (fun x => N ((u i₀).1 + x)) h).trans (he i₀ j').2))))))
      let y (i : Fin s) : L := ((u i).1 + (v j₀).1)⁻¹
      let D (j : Fin n) : L := (v j.succ).1 - (v j₀).1
      let a (j : Fin n) : L := (D j)⁻¹
      let b (j : Fin n) : F := w (v j.succ) / (w (v j₀) * N (D j))
      have hD (j : Fin n) : D j ≠ 0 := sub_ne_zero.mpr fun h =>
        Fin.succ_ne_zero j (hv h)
      have hnorm (i : Fin s) (j : Fin n) : N (y i + a j) = b j := by
        have hcalc : (y i + a j) * ((u i).1 + (v j₀).1) * D j = (u i).1 + (v j.succ).1 := by
          let z : L := (u i).1 + (v j₀).1
          have hz : z ≠ 0 := (he i j₀).1
          calc
            (y i + a j) * z * D j = (z⁻¹ * z) * D j + ((D j)⁻¹ * D j) * z := by
              change (z⁻¹ + (D j)⁻¹) * z * D j = _
              ring
            _ = D j + z := by simp only [inv_mul_cancel₀ hz, inv_mul_cancel₀ (hD j), one_mul]
            _ = (u i).1 + (v j.succ).1 := by dsimp only [D, z]; ring
        have hcalc' := congrArg N hcalc
        simp only [map_mul, (he i j₀).2, (he i j.succ).2] at hcalc'
        dsimp only [b]
        rw [eq_div_iff (mul_ne_zero (hw _) (Algebra.norm_ne_zero_iff.2 (hD j)))]
        exact mul_left_cancel₀ (mul_ne_zero hd (hw (u i))) (by linear_combination hcalc')
      let φ (j : Fin n) : L →+* L := iterateFrobenius L p j.val
      have hN (z : L) : algebraMap F L (N z) = ∏ j : Fin n, φ j z := by
        change algebraMap (ZMod p) (GaloisField p n) (Algebra.norm (ZMod p) z) = _
        rw [FiniteField.algebraMap_norm_eq_prod_pow, GaloisField.finrank p hn.ne',
          Nat.card_zmod, prod_range]
        rfl
      let coeff (i j : Fin n) : L := -φ j (a i)
      let sol (i : Fin s) (j : Fin n) : L := φ j (y i)
      have hcoeff (j : Fin n) : Function.Injective (fun i => coeff i j) := fun i i' h =>
        Fin.succ_injective _ (hv (by simpa [D] using inv_injective ((φ j).injective (neg_inj.1 h))))
      let j' : Fin n := ⟨0, hn⟩
      have hsol : Function.Injective (fun i => sol i j') := fun i i' h =>
        hu (by simpa [y] using inv_injective ((φ j').injective h))
      have hsys (i : Fin s) (l : Fin n) :
          (∏ j, (sol i j - coeff l j)) = algebraMap F L (b l) := by
        rw [← hnorm i l, hN]
        simp [sol, coeff]
      have := card_product_solutions coeff _ hcoeff sol j' hsol hsys
      rw [Fintype.card_fin] at this
      omega

lemma theta {s t C D : ℕ} (h1 : ∀ᶠ k in atTop, R k s t ≤ C * k ^ t)
    (h2 : ∀ᶠ k in atTop, k ^ t ≤ D * R k s t) :
    (fun k : ℕ => (R k s t : ℝ)) =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ t) :=
  ⟨IsBigO.of_bound C (h1.mono fun k h => by simp; exact_mod_cast h),
    IsBigO.of_bound D (h2.mono fun k h => by simp; exact_mod_cast h)⟩

lemma low {s t : ℕ} (ht : 1 ≤ t) (hs : (t - 1).factorial + 1 ≤ s) :
    ∀ᶠ k in atTop, k ^ t ≤ 2 * 4 ^ t * R k s t := by
  filter_upwards [eventually_ge_atTop 4] with k hk
  match t, ht, hs with
  | 1, _, hs =>
    have := star_lower (k := k) (s := s) (by omega) hs
    simp
    omega
  | n + 2, _, hs =>
    obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 4) (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have hR := norm_lower (p := p) (n := n + 1) (k := k) (by omega) (by omega) hs
    have := hp.two_le
    calc k ^ (n + 2) ≤ (4 * p) ^ (n + 2) := Nat.pow_le_pow_left (by omega) _
      _ = 4 ^ (n + 2) * (p ^ (n + 1) * p) := by rw [mul_pow, pow_succ p]
      _ ≤ 4 ^ (n + 2) * (p ^ (n + 1) * (2 * (p - 1))) := by gcongr; omega
      _ = 2 * 4 ^ (n + 2) * (p ^ (n + 1) * (p - 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hR.le

theorem OMA.solution : OMA.R_erdos_558_R1.H4 :=
  fun s t ht hs => theta ((eventually_ge_atTop 1).mono fun k hk => R_le k s t hk (by omega) ht) (low ht hs)

end
