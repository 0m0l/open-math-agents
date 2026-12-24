import OMAStatements.S_mo_343952
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.PartitionOfUnity

open scoped ContDiff Manifold

universe u v

namespace OMA_mo_343952_Proof

open OMA.S_mo_343952

section ExteriorAlgebra

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def stdVec (n : ℕ) (b : Fin n) : Euc n :=
  EuclideanSpace.single b (1 : ℝ)

lemma stdVec_ofLp {n : ℕ} (b i : Fin n) :
    (stdVec n b).ofLp i = if i = b then (1 : ℝ) else 0 :=
  PiLp.single_apply 2 ℝ b (1 : ℝ) i

lemma euc_eq_sum_stdVec {n : ℕ} (w : Euc n) :
    w = ∑ b : Fin n, w.ofLp b • stdVec n b := by
  ext i; simp [stdVec_ofLp]

noncomputable def coordCLM (n : ℕ) (b : Fin n) : Euc n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj b)

lemma coordCLM_apply {n : ℕ} (b : Fin n) (w : Euc n) :
    coordCLM n b w = (w.ofLp b : ℂ) := rfl

noncomputable def basisAlt (n : ℕ) {k : ℕ} (m : Fin k → Fin n) :
    Euc n [⋀^Fin k]→L[ℝ] ℂ :=
  ContinuousMultilinearMap.alternatization
    (Complex.ofRealCLM.compContinuousMultilinearMap
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
        (fun i => EuclideanSpace.proj (m i))))

lemma basisAlt_apply {n k : ℕ} (m : Fin k → Fin n) (w : Fin k → Euc n) :
    basisAlt n m w =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin k, ((w (σ i)).ofLp (m i) : ℂ) := by
  let M0 : ContinuousMultilinearMap ℝ (fun _ : Fin k => Euc n) ℂ :=
    Complex.ofRealCLM.compContinuousMultilinearMap
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
        (fun i => EuclideanSpace.proj (m i)))
  rw [show basisAlt n m w = ContinuousMultilinearMap.alternatization M0 w from rfl,
    ContinuousMultilinearMap.alternatization_apply_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp [M0, Complex.ofReal_prod]

lemma strictMono_fin_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) :
    ∀ i : Fin k, f i = i := by
  have hge : ∀ r : ℕ, (hr : r < k) → r ≤ (f ⟨r, hr⟩).1 := by
    intro r; induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have h1 := ih (Nat.lt_of_succ_lt hr)
      have h2 : (f ⟨r, Nat.lt_of_succ_lt hr⟩).1 < (f ⟨r + 1, hr⟩).1 :=
        hf (Fin.lt_def.mpr (Nat.lt_succ_self r))
      omega
  have hle : ∀ d r : ℕ, d = k - 1 - r → (hr : r < k) → (f ⟨r, hr⟩).1 ≤ r := by
    intro d; induction d with
    | zero => intro r hd hr; have := (f ⟨r, hr⟩).2; omega
    | succ d ih =>
      intro r hd hr
      have hr1 : r + 1 < k := by omega
      have h1 := ih (r + 1) (by omega) hr1
      have h2 : (f ⟨r, hr⟩).1 < (f ⟨r + 1, hr1⟩).1 :=
        hf (Fin.lt_def.mpr (Nat.lt_succ_self r))
      omega
  exact fun i => Fin.ext (Nat.le_antisymm (hle (k - 1 - i.1) i.1 rfl i.2) (hge i.1 i.2))

lemma basisAlt_stdVec_strictMono {n k : ℕ} {m₁ m₂ : Fin k → Fin n}
    (h₁ : StrictMono m₁) (h₂ : StrictMono m₂) :
    basisAlt n m₁ (fun i => stdVec n (m₂ i)) = if m₁ = m₂ then 1 else 0 := by
  rw [basisAlt_apply]
  by_cases h : m₁ = m₂
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp [stdVec_ofLp]
    · intro σ _ hσ
      have hex : ∃ i : Fin k, σ i ≠ i := by
        by_contra hall
        exact hσ (Equiv.ext fun i => Classical.not_not.mp fun hni => hall ⟨i, hni⟩)
      rcases hex with ⟨i, hi⟩
      have hzero : ((stdVec n (m₁ (σ i))).ofLp (m₁ i) : ℂ) = 0 := by
        simp [stdVec_ofLp, h₁.injective.ne hi.symm]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zsmul_zero]
    · intro h1; exact (h1 (Finset.mem_univ _)).elim
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hex : ∃ i : Fin k, m₁ i ≠ m₂ (σ i) := by
      by_contra hall
      have heq : ∀ i, m₁ i = m₂ (σ i) := fun i =>
        Classical.not_not.mp fun hni => hall ⟨i, hni⟩
      have hσm : StrictMono σ := fun a b hab => by
        by_contra hle
        have hlt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hle) (σ.injective.ne hab.ne')
        have : m₁ a < m₁ b := h₁ hab
        rw [heq a, heq b] at this
        exact lt_asymm this (h₂ hlt)
      exact h (funext fun i => by rw [heq i, strictMono_fin_id hσm i])
    rcases hex with ⟨i, hi⟩
    have hzero : ((stdVec n (m₂ (σ i))).ofLp (m₁ i) : ℂ) = 0 := by simp [stdVec_ofLp, hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zsmul_zero]

lemma altMap_expand_stdVec {n k : ℕ} (S : Euc n [⋀^Fin k]→L[ℝ] ℂ) (w : Fin k → Euc n) :
    S w = ∑ m : Fin k → Fin n,
      (∏ i : Fin k, ((w i).ofLp (m i) : ℂ)) * S (fun i => stdVec n (m i)) := by
  have hw : w = fun i => ∑ b : Fin n, (w i).ofLp b • stdVec n b :=
    funext fun i => euc_eq_sum_stdVec (w i)
  have h1 : S w = S.toAlternatingMap.toMultilinearMap
      (fun i => ∑ b : Fin n, (w i).ofLp b • stdVec n b) := congrArg S hw
  rw [h1, MultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MultilinearMap.map_smul_univ, Complex.real_smul, Complex.ofReal_prod]
  rfl

lemma altMap_eq_sum_basisAlt {n k : ℕ} (T : Euc n [⋀^Fin k]→L[ℝ] ℂ) :
    T = ∑ m : {m : Fin k → Fin n // StrictMono m},
      T (fun i => stdVec n (m.1 i)) • basisAlt n m.1 := by
  let R := ∑ s : {s : Fin k → Fin n // StrictMono s},
    T (fun i => stdVec n (s.1 i)) • basisAlt n s.1
  have hstd : ∀ m : Fin k → Fin n,
      T (fun i => stdVec n (m i)) = R (fun i => stdVec n (m i)) := by
    intro m
    by_cases hinj : Function.Injective m
    · let e : Fin k ≃o Finset.image m Finset.univ :=
        (Finset.image m Finset.univ).orderIsoOfFin (by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin])
      let s0 : Fin k → Fin n := fun i => (e i).1
      have hs0 : StrictMono s0 := fun a b hab => e.strictMono hab
      have hsurj : ∀ i : Fin k, ∃ j : Fin k, s0 j = m i := fun i =>
        ⟨e.symm ⟨m i, Finset.mem_image_of_mem m (Finset.mem_univ i)⟩,
          congrArg Subtype.val (e.apply_symm_apply _)⟩
      choose f hf using hsurj
      have hfinj : Function.Injective f := fun a b hab => hinj (by rw [← hf a, ← hf b, hab])
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have hm : (fun i => stdVec n (m i)) = (fun i => stdVec n (s0 i)) ∘ σ :=
        funext fun i => congrArg (stdVec n) (hf i).symm
      have hT : T ((fun i => stdVec n (s0 i)) ∘ σ) =
          Equiv.Perm.sign σ • T (fun i => stdVec n (s0 i)) :=
        T.toAlternatingMap.map_perm (fun i => stdVec n (s0 i)) σ
      have hR : R ((fun i => stdVec n (s0 i)) ∘ σ) =
          Equiv.Perm.sign σ • R (fun i => stdVec n (s0 i)) :=
        R.toAlternatingMap.map_perm (fun i => stdVec n (s0 i)) σ
      rw [hm, hT, hR]
      congr 1
      simp only [R, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
      rw [Finset.sum_eq_single ⟨s0, hs0⟩]
      · rw [basisAlt_stdVec_strictMono hs0 hs0, if_pos rfl, smul_eq_mul, mul_one]
      · intro s _ hsne
        rw [basisAlt_stdVec_strictMono s.2 hs0,
          if_neg (fun heq => hsne (Subtype.ext heq)), smul_eq_mul, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hex : ∃ i j : Fin k, m i = m j ∧ i ≠ j := by
        by_contra hall
        exact hinj fun i j hij => Classical.not_not.mp fun hne => hall ⟨i, j, hij, hne⟩
      rcases hex with ⟨i, j, hmij, hij⟩
      rw [T.map_eq_zero_of_eq _ (by rw [hmij]) hij, R.map_eq_zero_of_eq _ (by rw [hmij]) hij]
  apply ContinuousAlternatingMap.ext; intro w
  rw [altMap_expand_stdVec T w, altMap_expand_stdVec R w]
  exact Finset.sum_congr rfl fun m _ => by rw [hstd m]

lemma altMap_eq_zero_of_gt {n k : ℕ} (hk : n < k) (T : Euc n [⋀^Fin k]→L[ℝ] ℂ) : T = 0 := by
  rw [altMap_eq_sum_basisAlt T]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hle : k ≤ n := by simpa using Fintype.card_le_of_injective m.1 m.2.injective
  omega

lemma fixedAltMap_eq_zero_of_gt {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M]
    (hk : n < k) (g : G) (x : fixedSet (M := M) g)
    (T : fixedTangent n g x [⋀^Fin k]→L[ℝ] ℂ) : T = 0 := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x.1) :=
    inferInstanceAs (FiniteDimensional ℝ (Euc n))
  have : FiniteDimensional ℝ (fixedTangent n g x) := inferInstance
  have : T2Space (TangentSpace (𝓡 n) x.1) := inferInstanceAs (T2Space (Euc n))
  have : T2Space (fixedTangent n g x) := inferInstance
  let m := Module.finrank ℝ (fixedTangent n g x)
  have hmk : m < k := by
    have h1 : m ≤ Module.finrank ℝ (Euc n) := Submodule.finrank_le _
    have h2 : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
    omega
  let eqv : fixedTangent n g x ≃L[ℝ] Euc m :=
    LinearEquiv.toContinuousLinearEquiv
      ((Module.finBasis ℝ (fixedTangent n g x)).equiv
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (Equiv.refl (Fin m)))
  let T' : Euc m [⋀^Fin k]→L[ℝ] ℂ := T.compContinuousLinearMap eqv.symm.toContinuousLinearMap
  have hT' : T' = 0 := altMap_eq_zero_of_gt hmk T'
  apply ContinuousAlternatingMap.ext; intro v
  have hv : T v = T' (fun i => eqv (v i)) := by
    change T v = T (fun i => eqv.symm (eqv (v i))); simp
  rw [hv, hT']; rfl

noncomputable def evalAltCLM (n k : ℕ) (w : Fin k → Euc n) :
    (Euc n [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
  ContinuousAlternatingMap.apply ℝ (Euc n) ℂ w

lemma contDiffOn_altMap_iff {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Euc n [⋀^Fin k]→L[ℝ] ℂ} {s : Set E} :
    ContDiffOn ℝ ∞ F s ↔
      ∀ m : Fin k → Fin n, ContDiffOn ℝ ∞ (fun u => F u (fun i => stdVec n (m i))) s := by
  constructor
  · exact fun hF m => (evalAltCLM n k (fun i => stdVec n (m i))).contDiff.comp_contDiffOn hF
  · intro hm
    rw [show F = fun u => ∑ m : {m : Fin k → Fin n // StrictMono m},
        F u (fun i => stdVec n (m.1 i)) • basisAlt n m.1 from
      funext fun u => altMap_eq_sum_basisAlt (F u)]
    exact ContDiffOn.sum fun m _ => (hm m.1).smul contDiffOn_const

lemma fderiv_altMap_apply {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Euc n [⋀^Fin k]→L[ℝ] ℂ} {u h : E} (hF : DifferentiableAt ℝ F u)
    (w : Fin k → Euc n) :
    (fderiv ℝ F u h) w = fderiv ℝ (fun z => F z w) u h := by
  have hcomp : HasFDerivAt (fun z => F z w) ((evalAltCLM n k w).comp (fderiv ℝ F u)) u :=
    (evalAltCLM n k w).hasFDerivAt.comp u hF.hasFDerivAt
  rw [hcomp.fderiv]; rfl

lemma fderiv_altMap_comp_clm {n k : ℕ}
    {F : Euc n → Euc n [⋀^Fin k]→L[ℝ] ℂ} {τ : Euc n → Euc n}
    {L : Euc n → Euc n →L[ℝ] Euc n} {u h : Euc n}
    (hF : DifferentiableAt ℝ F (τ u)) (hτ : DifferentiableAt ℝ τ u)
    (hL : DifferentiableAt ℝ L u) (w : Fin k → Euc n) :
    fderiv ℝ (fun y => F (τ y) (fun i => L y (w i))) u h =
      (fderiv ℝ F (τ u) (fderiv ℝ τ u h)) (fun i => L u (w i)) +
      ∑ i : Fin k, F (τ u) (Function.update (fun a => L u (w a)) i
        ((fderiv ℝ L u h) (w i))) := by
  have hexp : (fun y => F (τ y) (fun i => L y (w i))) =
      fun y => ∑ m : Fin k → Fin n,
        (∏ i : Fin k, ((L y (w i)).ofLp (m i) : ℂ)) *
          F (τ y) (fun i => stdVec n (m i)) :=
    funext fun y => altMap_expand_stdVec (F (τ y)) (fun i => L y (w i))
  let dCoord (i : Fin k) (b : Fin n) : Euc n →L[ℝ] ℂ :=
    (coordCLM n b).comp ((ContinuousLinearMap.apply ℝ (Euc n) (w i)).comp (fderiv ℝ L u))
  have hcoord : ∀ (i : Fin k) (b : Fin n),
      HasFDerivAt (fun y => ((L y (w i)).ofLp b : ℂ)) (dCoord i b) u := fun i b =>
    ((coordCLM n b).comp (ContinuousLinearMap.apply ℝ (Euc n) (w i))).hasFDerivAt.comp
      u hL.hasFDerivAt
  let dProd (m : Fin k → Fin n) : Euc n →L[ℝ] ℂ :=
    ∑ i : Fin k, (∏ a ∈ Finset.univ.erase i, ((L u (w a)).ofLp (m a) : ℂ)) • dCoord i (m i)
  have hprod : ∀ m : Fin k → Fin n,
      HasFDerivAt (fun y => ∏ i : Fin k, ((L y (w i)).ofLp (m i) : ℂ)) (dProd m) u :=
    fun m => HasFDerivAt.finsetProd fun i _ => hcoord i (m i)
  let dFm (m : Fin k → Fin n) : Euc n →L[ℝ] ℂ :=
    (evalAltCLM n k (fun i => stdVec n (m i))).comp ((fderiv ℝ F (τ u)).comp (fderiv ℝ τ u))
  have hFm : ∀ m : Fin k → Fin n,
      HasFDerivAt (fun y => F (τ y) (fun i => stdVec n (m i))) (dFm m) u := fun m =>
    (evalAltCLM n k (fun i => stdVec n (m i))).hasFDerivAt.comp u
      (hF.hasFDerivAt.comp u hτ.hasFDerivAt)
  have htot : HasFDerivAt
      (fun y => ∑ m : Fin k → Fin n,
        (∏ i : Fin k, (((L y (w i)).ofLp (m i)) : ℂ)) *
          F (τ y) (fun i => stdVec n (m i)))
      (∑ m : Fin k → Fin n,
        ((∏ i : Fin k, (((L u (w i)).ofLp (m i)) : ℂ)) • dFm m +
          (F (τ u) (fun i => stdVec n (m i))) • dProd m)) u := by
    simpa [Finset.sum_fn] using
      (HasFDerivAt.sum (u := Finset.univ) fun m (_ : m ∈ Finset.univ) =>
        (hprod m).mul (hFm m))
  rw [hexp, htot.fderiv]
  simp only [dProd, dCoord, dFm, sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, coordCLM_apply, evalAltCLM,
    ContinuousAlternatingMap.apply_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [altMap_expand_stdVec (fderiv ℝ F (τ u) (fderiv ℝ τ u h)) (fun i => L u (w i))]
  · simp_rw [mul_comm (F (τ u) _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    let vec : Fin k → Euc n := Function.update (fun a => L u (w a)) i ((fderiv ℝ L u h) (w i))
    rw [show Function.update (fun a => L u (w a)) i ((fderiv ℝ L u h) (w i)) = vec from rfl,
      altMap_expand_stdVec (F (τ u)) vec]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun a => ((vec a).ofLp (m a) : ℂ))
      (Finset.mem_univ i)]
    have hvi : ((vec i).ofLp (m i) : ℂ) = (((fderiv ℝ L u h) (w i)).ofLp (m i) : ℂ) := by
      simp [vec]
    have hvo : ∏ a ∈ Finset.univ.erase i, ((vec a).ofLp (m a) : ℂ) =
        ∏ a ∈ Finset.univ.erase i, ((L u (w a)).ofLp (m a) : ℂ) :=
      Finset.prod_congr rfl fun a ha => by simp [vec, Finset.ne_of_mem_erase ha]
    rw [hvi, hvo]; ring

def predAboveNe {k : ℕ} (a b : Fin (k + 1)) (h : a ≠ b) : Fin k :=
  if hlt : b < a then ⟨b.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ a.2)⟩
  else ⟨b.1 - 1, by
    have hgt : a.1 < b.1 := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne h)
    omega⟩

lemma predAboveNe_val_of_lt {k : ℕ} {a b : Fin (k + 1)} (hab : a < b) :
    (predAboveNe a b hab.ne).1 = b.1 - 1 := by
  rw [predAboveNe, dif_neg (not_lt.mpr hab.le)]

lemma predAboveNe_val_of_gt {k : ℕ} {a b : Fin (k + 1)} (hab : b < a) :
    (predAboveNe a b hab.ne').1 = b.1 := by
  rw [predAboveNe, dif_pos hab]

lemma succAbove_predAboveNe {k : ℕ} (a b : Fin (k + 1)) (h : a ≠ b) :
    a.succAbove (predAboveNe a b h) = b := by
  rcases lt_or_gt_of_ne h with hab | hba
  · have hv := predAboveNe_val_of_lt hab
    rw [Fin.succAbove_of_le_castSucc _ _
      (by rw [Fin.le_iff_val_le_val, Fin.val_castSucc, hv]; omega)]
    apply Fin.ext; simp only [Fin.val_succ, hv]; have : a.1 < b.1 := hab; omega
  · have hv := predAboveNe_val_of_gt hba
    rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc, hv]; exact hba)]
    apply Fin.ext; simp [hv]

lemma predAboveNe_succAbove {k : ℕ} (j : Fin (k + 1)) (i : Fin k) :
    predAboveNe j (j.succAbove i) (Fin.succAbove_ne j i).symm = i :=
  Fin.succAbove_right_injective (succAbove_predAboveNe j (j.succAbove i) _)

lemma alt_symm_double_sum_eq_zero {k : ℕ} {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E [⋀^Fin k]→L[ℝ] ℂ) (L : V → E) (B : V → V → E)
    (hB : ∀ x y, B x y = B y x) (z : Fin (k + 1) → V) :
    ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) *
      ∑ i : Fin k, T (Function.update (fun a => L (j.removeNth z a)) i
        (B (z j) (j.removeNth z i))) = 0 := by
  simp_rw [Finset.mul_sum]
  let term : Fin (k + 1) → Fin k → ℂ := fun j i =>
    (-1 : ℂ) ^ (j : ℕ) * T (Function.update (fun a => L (j.removeNth z a)) i
      (B (z j) (j.removeNth z i)))
  let S : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let g : Fin (k + 1) × Fin (k + 1) → ℂ := fun p =>
    if h : p.1 ≠ p.2 then term p.1 (predAboveNe p.1 p.2 h) else 0
  have hbij : (∑ j : Fin (k + 1), ∑ i : Fin k, term j i) = ∑ p ∈ S, g p := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => (p.1, p.1.succAbove p.2))
      (fun ⟨j, i⟩ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.succAbove_ne j i).symm⟩)
      (fun ⟨j1, i1⟩ _ ⟨j2, i2⟩ _ h => by
        have hj : j1 = j2 := (Prod.mk.inj h).1; subst hj
        exact Prod.ext rfl (Fin.succAbove_right_injective (Prod.mk.inj h).2))
      (fun ⟨a, b⟩ hp =>
        have hne : a ≠ b := (Finset.mem_filter.mp hp).2
        ⟨(a, predAboveNe a b hne), Finset.mem_univ _,
          Prod.ext rfl (succAbove_predAboveNe a b hne)⟩)
      (fun ⟨j, i⟩ _ => by
        dsimp only [g]
        rw [dif_pos (Fin.succAbove_ne j i).symm, predAboveNe_succAbove])
  change (∑ j : Fin (k + 1), ∑ i : Fin k, term j i) = 0
  rw [hbij]
  let Slt : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter (fun p => p.1 < p.2)
  let Sgt : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter (fun p => p.2 < p.1)
  have hS : S = Slt ∪ Sgt := by
    ext ⟨a, b⟩
    simp only [S, Slt, Sgt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 =>
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hS, Finset.sum_union hdisj]
  have hswap : ∑ p ∈ Sgt, g p = ∑ p ∈ Slt, g (p.2, p.1) :=
    Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun ⟨_, _⟩ hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl)
      (fun ⟨a, b⟩ hp => ⟨(b, a),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hp => ?_
  have hab : a < b := (Finset.mem_filter.mp hp).2
  dsimp only [g]
  rw [dif_pos hab.ne, dif_pos hab.ne']
  dsimp only [term]
  cases k with
  | zero => exact absurd (show a.1 < b.1 from hab) (by omega)
  | succ k' =>
    have ha_idx := predAboveNe_val_of_lt hab
    have hb_idx := predAboveNe_val_of_gt hab
    let i0 : Fin (k' + 1) := predAboveNe b a hab.ne'
    let i1 : Fin (k' + 1) := predAboveNe a b hab.ne
    have hab_nat : a.1 < b.1 := hab
    have hi0_val : i0.1 = a.1 := hb_idx
    have hi1_val : i1.1 = b.1 - 1 := ha_idx
    have hi01 : i0 ≤ i1 := Fin.le_iff_val_le_val.mpr (by omega)
    let uA : Fin (k' + 1) → E :=
      Function.update (fun t => L (a.removeNth z t)) i1 (B (z a) (z b))
    let uB : Fin (k' + 1) → E :=
      Function.update (fun t => L (b.removeNth z t)) i0 (B (z a) (z b))
    let σ : Equiv.Perm (Fin (k' + 1)) := Fin.cycleIcc i0 i1
    have hσ_app : ∀ t : Fin (k' + 1),
        (t = i1 → σ t = i0) ∧
        (i0.1 ≤ t.1 → t.1 < i1.1 → (σ t).1 = t.1 + 1) ∧
        ((t.1 < i0.1 ∨ i1.1 < t.1) → σ t = t) := by
      intro t
      have : NeZero (k' + 1 - i0.1) := ⟨by have := i0.2; omega⟩
      let emb := Fin.natAdd_castLEEmb (Nat.sub_le (k' + 1) i0.1)
      let top : Fin (k' + 1 - i0.1) := (i1 - i0).castLT (Fin.sub_val_lt_sub hi01)
      have hemb_val : ∀ q : Fin (k' + 1 - i0.1), (emb q).1 = i0.1 + q.1 := fun q => by
        simp [emb, Fin.natAdd_castLEEmb]; omega
      have htop_val : top.1 = i1.1 - i0.1 := by
        simp [top, Fin.sub_val_of_le hi01]
      refine ⟨fun ht => ?_, fun h1 h2 => ?_, fun h => ?_⟩
      · subst ht
        have hemb_top : emb top = i1 := Fin.ext (by
          rw [hemb_val, htop_val]; have : i0.1 ≤ i1.1 := hi01; omega)
        have hstep : σ i1 = emb (top.cycleRange top) := by
          simp only [σ, Fin.cycleIcc, dif_pos hi01]
          exact (congrArg (top.cycleRange.extendDomain emb.toEquivRange) hemb_top.symm).trans
            (Equiv.Perm.extendDomain_apply_image top.cycleRange emb.toEquivRange top)
        rw [hstep]; apply Fin.ext
        rw [hemb_val, Fin.cycleRange_self, Fin.val_zero, add_zero]
      · let d : Fin (k' + 1 - i0.1) := ⟨t.1 - i0.1, by omega⟩
        have hemb_d : emb d = t := Fin.ext (by rw [hemb_val]; dsimp [d]; omega)
        have hstep : σ t = emb (top.cycleRange d) := by
          simp only [σ, Fin.cycleIcc, dif_pos hi01]
          exact (congrArg (top.cycleRange.extendDomain emb.toEquivRange) hemb_d.symm).trans
            (Equiv.Perm.extendDomain_apply_image top.cycleRange emb.toEquivRange d)
        change (σ t).1 = t.1 + 1
        rw [hstep, hemb_val,
          Fin.coe_cycleRange_of_lt (Fin.lt_def.mpr (by rw [htop_val]; dsimp [d]; omega))]
        dsimp [d]; omega
      · simp only [σ, Fin.cycleIcc, dif_pos hi01]
        rcases h with hl | hr
        · have hn : t ∉ Set.range emb := by rintro ⟨q, rfl⟩; rw [hemb_val] at hl; omega
          exact Equiv.Perm.extendDomain_apply_not_subtype _ emb.toEquivRange hn
        · let d : Fin (k' + 1 - i0.1) := ⟨t.1 - i0.1, by omega⟩
          have hemb_d : emb d = t := Fin.ext (by rw [hemb_val]; dsimp [d]; omega)
          refine ((congrArg (top.cycleRange.extendDomain emb.toEquivRange) hemb_d.symm).trans
            (Equiv.Perm.extendDomain_apply_image top.cycleRange emb.toEquivRange d)).trans ?_
          change emb (top.cycleRange d) = t
          rw [Fin.cycleRange_of_gt (Fin.lt_def.mpr (by rw [htop_val]; dsimp [d]; omega)), hemb_d]
    have huAB : uA = uB ∘ σ := by
      funext t
      rcases hσ_app t with ⟨h_eq, h_mid, h_out⟩
      by_cases h1 : t = i1
      · rw [Function.comp_apply, h_eq h1, h1]; simp [uA, uB]
      · have h1v : t.1 ≠ i1.1 := Fin.val_ne_of_ne h1
        by_cases h2 : i0.1 ≤ t.1 ∧ t.1 < i1.1
        · have hsv := h_mid h2.1 h2.2
          have hsne : σ t ≠ i0 := fun he => by have := congrArg Fin.val he; omega
          change uA t = uB (σ t)
          dsimp only [uA, uB]
          rw [Function.update_of_ne h1, Function.update_of_ne hsne]
          dsimp only [Fin.removeNth]
          congr 2
          rw [Fin.succAbove_of_le_castSucc _ _
              (by rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; omega),
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc]; omega)]
          exact Fin.ext (by simp [hsv])
        · have hout : t.1 < i0.1 ∨ i1.1 < t.1 := by omega
          have hst := h_out hout
          have hsne : t ≠ i0 := fun he => by have := congrArg Fin.val he; omega
          change uA t = uB (σ t)
          rw [hst]
          dsimp only [uA, uB]
          rw [Function.update_of_ne h1, Function.update_of_ne hsne]
          dsimp only [Fin.removeNth]
          congr 2
          rcases hout with hl | hr
          · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc]; omega),
              Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def, Fin.val_castSucc]; omega)]
          · rw [Fin.succAbove_of_le_castSucc _ _
                (by rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; omega),
              Fin.succAbove_of_le_castSucc _ _
                (by rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; omega)]
    have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) = (-1 : ℂ) ^ (b.1 - 1 - a.1) := by
      have hs2 : Equiv.Perm.sign σ = (-1) ^ (i1.1 - i0.1) := Fin.sign_cycleIcc_of_le hi01
      rw [hs2, hi1_val, hi0_val]; push_cast; rfl
    have hTU : T uA = (-1 : ℂ) ^ (b.1 - 1 - a.1) * T uB := by
      have hp : T (uB ∘ σ) = Equiv.Perm.sign σ • T uB := T.toAlternatingMap.map_perm uB σ
      rw [huAB, hp, Units.smul_def, zsmul_eq_mul, hsign]
    have hremA : a.removeNth z i1 = z b := succAbove_predAboveNe a b hab.ne ▸ rfl
    have hremB : b.removeNth z i0 = z a := succAbove_predAboveNe b a hab.ne' ▸ rfl
    change (-1 : ℂ) ^ a.1 *
        T (Function.update (fun t => L (a.removeNth z t)) i1 (B (z a) (a.removeNth z i1))) +
      (-1 : ℂ) ^ b.1 *
        T (Function.update (fun t => L (b.removeNth z t)) i0 (B (z b) (b.removeNth z i0))) = 0
    rw [hremA, hremB, hB (z b) (z a)]
    change (-1 : ℂ) ^ a.1 * T uA + (-1 : ℂ) ^ b.1 * T uB = 0
    rw [hTU, ← mul_assoc, ← pow_add, show a.1 + (b.1 - 1 - a.1) = b.1 - 1 by omega]
    conv in (-1 : ℂ) ^ b.1 => rw [show b.1 = (b.1 - 1) + 1 by omega, pow_succ]
    ring

noncomputable def pullRepr (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {k : ℕ}
    (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : Euc n → M) (u : Euc n) : Euc n [⋀^Fin k]→L[ℝ] ℂ :=
  (α (ψ u)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 n) ψ u)

lemma mfderiv_chart_symm_comp {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (x₀ x : M) (hx : x ∈ (chartAt (Euc n) x₀).source) :
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x₀).symm (chartAt (Euc n) x₀ x)).comp
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x₀) x) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x) := by
  let e := chartAt (Euc n) x₀
  rw [← mfderiv_comp x (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x₀) (e.map_source hx))
    (mdifferentiableAt_atlas (chart_mem_atlas _ x₀) hx)]
  have heq : (e.symm ∘ e) =ᶠ[nhds x] id :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun y hy => e.left_inv hy
  rw [heq.mfderiv_eq, mfderiv_id]

lemma pullRepr_eq_chartRepr_comp {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ)
    (ψ : Euc n → M) (x₀ : M) {u : Euc n}
    (hψ : MDifferentiableAt (𝓡 n) (𝓡 n) ψ u)
    (hu : ψ u ∈ (chartAt (Euc n) x₀).source) :
    pullRepr n α ψ u =
      (chartRepr n α x₀ (chartAt (Euc n) x₀ (ψ u))).compContinuousLinearMap
        (fderiv ℝ (chartAt (Euc n) x₀ ∘ ψ) u) := by
  let e := chartAt (Euc n) x₀
  have he : MDifferentiableAt (𝓡 n) (𝓡 n) e (ψ u) :=
    mdifferentiableAt_atlas (chart_mem_atlas _ x₀) hu
  rw [← mfderiv_eq_fderiv, mfderiv_comp u he hψ]
  apply ContinuousAlternatingMap.ext; intro w
  change α (ψ u) (fun i => mfderiv (𝓡 n) (𝓡 n) ψ u (w i)) =
    α (e.symm (e (ψ u))) (fun i => mfderiv (𝓡 n) (𝓡 n) e.symm (e (ψ u))
      ((mfderiv (𝓡 n) (𝓡 n) e (ψ u)).comp (mfderiv (𝓡 n) (𝓡 n) ψ u) (w i)))
  have hmem : e.symm (e (ψ u)) = ψ u := e.left_inv hu
  have hinv := mfderiv_chart_symm_comp x₀ (ψ u) hu
  generalize e.symm (e (ψ u)) = q at hmem hinv ⊢
  subst hmem
  congr 1; funext i
  exact (DFunLike.congr_fun hinv (mfderiv (𝓡 n) (𝓡 n) ψ u (w i))).symm

lemma contDiffOn_pullRepr {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {U : Set M} (hU : IsOpen U)
    {α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsSmoothFormOn n U α) {ψ : Euc n → M} {V : Set (Euc n)}
    (hV : IsOpen V) (hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ V) (hψU : Set.MapsTo ψ V U) :
    ContDiffOn ℝ ∞ (pullRepr n α ψ) V := by
  intro u₀ hu₀
  let x₀ := ψ u₀
  have hx₀U : x₀ ∈ U := hψU hu₀
  let e := chartAt (Euc n) x₀
  let W : Set (Euc n) := V ∩ ψ ⁻¹' (e.source ∩ U)
  have hWopen : IsOpen W :=
    hψ.continuousOn.isOpen_inter_preimage hV (e.open_source.inter hU)
  have hu₀W : u₀ ∈ W := ⟨hu₀, mem_chart_source _ x₀, hx₀U⟩
  let τ : Euc n → Euc n := e ∘ ψ
  have hτ : ContDiffOn ℝ ∞ τ W :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chart (x := x₀)).comp (hψ.mono Set.inter_subset_left) fun _ hy => hy.2.1)
  have hdτ : ContDiffOn ℝ ∞ (fderiv ℝ τ) W :=
    hτ.fderiv_of_isOpen hWopen (by simp)
  have hmap : Set.MapsTo τ W (e.target ∩ e.symm ⁻¹' U) := fun y hy =>
    ⟨e.map_source hy.2.1, by change e.symm (e (ψ y)) ∈ U; rw [e.left_inv hy.2.1]; exact hy.2.2⟩
  have hατ : ContDiffOn ℝ ∞ (fun y => chartRepr n α x₀ (τ y)) W :=
    (hα x₀ hx₀U).comp hτ hmap
  have hcongr : Set.EqOn (pullRepr n α ψ)
      (fun y => (chartRepr n α x₀ (τ y)).compContinuousLinearMap (fderiv ℝ τ y)) W :=
    fun y hy => pullRepr_eq_chartRepr_comp α ψ x₀
      (((hψ y hy.1).contMDiffAt (hV.mem_nhds hy.1)).mdifferentiableAt (by simp)) hy.2.1
  have hsmoothW : ContDiffOn ℝ ∞
      (fun y => (chartRepr n α x₀ (τ y)).compContinuousLinearMap (fderiv ℝ τ y)) W := by
    rw [contDiffOn_altMap_iff]
    intro m
    have hfn : (fun y => (chartRepr n α x₀ (τ y)).compContinuousLinearMap (fderiv ℝ τ y)
        (fun i => stdVec n (m i))) =
        fun y => ∑ s : Fin k → Fin n,
          (∏ i : Fin k, ((fderiv ℝ τ y (stdVec n (m i))).ofLp (s i) : ℂ)) *
            chartRepr n α x₀ (τ y) (fun i => stdVec n (s i)) :=
      funext fun y => altMap_expand_stdVec (chartRepr n α x₀ (τ y))
        (fun i => fderiv ℝ τ y (stdVec n (m i)))
    rw [hfn]
    refine ContDiffOn.sum fun s _ => ContDiffOn.mul ?_ ((contDiffOn_altMap_iff.mp hατ) s)
    have hprod_cd : ∀ I : Finset (Fin k),
        ContDiffOn ℝ ∞ (fun y => ∏ i ∈ I, ((fderiv ℝ τ y (stdVec n (m i))).ofLp (s i) : ℂ)) W := by
      intro I; refine Finset.induction_on I (by simpa using (contDiffOn_const (c := (1 : ℂ)))) ?_
      intro i J hi ih; simp_rw [Finset.prod_insert hi]
      exact (((coordCLM n (s i)).comp
        (ContinuousLinearMap.apply ℝ (Euc n) (stdVec n (m i)))).contDiff.comp_contDiffOn hdτ).mul ih
    exact hprod_cd Finset.univ
  exact ((hsmoothW.congr hcongr).contDiffAt (hWopen.mem_nhds hu₀W)).contDiffWithinAt

lemma extDerivVal_pullRepr {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {U : Set M} (hU : IsOpen U)
    {α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ}
    (hα : IsSmoothFormOn n U α) {ψ : Euc n → M} {V : Set (Euc n)}
    (hV : IsOpen V) (hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ V) (hψU : Set.MapsTo ψ V U)
    {u : Euc n} (hu : u ∈ V) (z : Fin (k + 1) → Euc n) :
    extDerivVal n α (ψ u) (fun i => mfderiv (𝓡 n) (𝓡 n) ψ u (z i)) =
      ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) *
        (fderiv ℝ (pullRepr n α ψ) u (z j)) (j.removeNth z) := by
  let x := ψ u
  have hxU : x ∈ U := hψU hu
  let e := chartAt (Euc n) x
  let W : Set (Euc n) := V ∩ ψ ⁻¹' (e.source ∩ U)
  have hWopen : IsOpen W :=
    hψ.continuousOn.isOpen_inter_preimage hV (e.open_source.inter hU)
  have huW : u ∈ W := ⟨hu, mem_chart_source _ x, hxU⟩
  let τ : Euc n → Euc n := e ∘ ψ
  have hτW : ContDiffOn ℝ ∞ τ W :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_chart (x := x)).comp (hψ.mono Set.inter_subset_left) fun _ hy => hy.2.1)
  have hτAt : ContDiffAt ℝ ∞ τ u := hτW.contDiffAt (hWopen.mem_nhds huW)
  have h2top : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hdτAt : DifferentiableAt ℝ (fderiv ℝ τ) u :=
    ((hτAt.of_le h2top).fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt
      (by norm_num)
  have hFopen : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hexF : e x ∈ e.target ∩ e.symm ⁻¹' U :=
    ⟨e.map_source (mem_chart_source _ x), by
      change e.symm (e x) ∈ U; rw [e.left_inv (mem_chart_source _ x)]; exact hxU⟩
  have hFAt : DifferentiableAt ℝ (chartRepr n α x) (τ u) :=
    ((hα x hxU).contDiffAt (hFopen.mem_nhds hexF)).differentiableAt (by simp)
  have hpullDiff : DifferentiableAt ℝ (pullRepr n α ψ) u :=
    ((contDiffOn_pullRepr hU hα hV hψ hψU).contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)
  have hEq : pullRepr n α ψ =ᶠ[nhds u]
      fun y => (chartRepr n α x (τ y)).compContinuousLinearMap (fderiv ℝ τ y) :=
    Filter.eventually_of_mem (hWopen.mem_nhds huW) fun y hy =>
      pullRepr_eq_chartRepr_comp α ψ x
        (((hψ y hy.1).contMDiffAt (hV.mem_nhds hy.1)).mdifferentiableAt (by simp)) hy.2.1
  have hterm : ∀ j : Fin (k + 1),
      (fderiv ℝ (pullRepr n α ψ) u (z j)) (j.removeNth z) =
        (fderiv ℝ (chartRepr n α x) (e x) (fderiv ℝ τ u (z j)))
          (fun i => fderiv ℝ τ u (j.removeNth z i)) +
        ∑ i : Fin k, chartRepr n α x (e x)
          (Function.update (fun a => fderiv ℝ τ u (j.removeNth z a)) i
            ((fderiv ℝ (fderiv ℝ τ) u (z j)) (j.removeNth z i))) := by
    intro j
    rw [fderiv_altMap_apply hpullDiff (j.removeNth z)]
    have hev : (fun y => pullRepr n α ψ y (j.removeNth z)) =ᶠ[nhds u]
        fun y => chartRepr n α x (τ y) (fun i => fderiv ℝ τ y (j.removeNth z i)) :=
      Filter.Eventually.mono hEq fun y hy => congrArg (fun S => S (j.removeNth z)) hy
    rw [hev.fderiv_eq]
    exact fderiv_altMap_comp_clm hFAt (hτAt.differentiableAt (by simp)) hdτAt (j.removeNth z)
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hsymm : ∀ a b : Euc n,
      (fderiv ℝ (fderiv ℝ τ) u a) b = (fderiv ℝ (fderiv ℝ τ) u b) a :=
    fun a b => (hτAt.of_le h2top).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField]) a b
  rw [alt_symm_double_sum_eq_zero (chartRepr n α x (e x)) (fderiv ℝ τ u)
    (fun a b => (fderiv ℝ (fderiv ℝ τ) u a) b) hsymm z, add_zero]
  have hdτ_eq : ∀ v : Euc n,
      mfderiv (𝓡 n) (𝓡 n) e x (mfderiv (𝓡 n) (𝓡 n) ψ u v) = fderiv ℝ τ u v := by
    intro v
    have he_md : MDifferentiableAt (𝓡 n) (𝓡 n) e x :=
      mdifferentiableAt_atlas (chart_mem_atlas _ x) (mem_chart_source _ x)
    have hψ_md : MDifferentiableAt (𝓡 n) (𝓡 n) ψ u :=
      ((hψ u hu).contMDiffAt (hV.mem_nhds hu)).mdifferentiableAt (by simp)
    have hc := DFunLike.congr_fun (mfderiv_comp u he_md hψ_md) v
    rw [mfderiv_eq_fderiv] at hc
    exact hc.symm
  dsimp only [extDerivVal]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrem : (fun i => fderiv ℝ τ u (j.removeNth z i)) =
      j.removeNth (fun i => mfderiv (𝓡 n) (𝓡 n) e x (mfderiv (𝓡 n) (𝓡 n) ψ u (z i))) := by
    funext i; simp [Fin.removeNth, hdτ_eq]
  rw [hdτ_eq (z j), hrem]; rfl

noncomputable def extDerivAlt (n : ℕ) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {k : ℕ}
    (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ) (x : M) :
    TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℂ :=
  (ContinuousAlternatingMap.alternatizeUncurryFin
    (fderiv ℝ (chartRepr n α x) (chartAt (Euc n) x x))).compContinuousLinearMap
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x) x)

lemma extDerivAlt_apply {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M]
    (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ) (x : M)
    (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    extDerivAlt n α x v = extDerivVal n α x v := by
  change (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (chartRepr n α x) (chartAt (Euc n) x x)))
      (fun i => mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x) x (v i)) = _
  have happ := ContinuousAlternatingMap.alternatizeUncurryFin_apply
    (fderiv ℝ (chartRepr n α x) (chartAt (Euc n) x x))
    (fun i => mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x) x (v i))
  rw [happ]; dsimp only [extDerivVal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma isSmoothFormOn_univ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α : DiffForm n M k) :
    IsSmoothFormOn n Set.univ α.toFun := fun x₀ _ => by simpa using α.smooth x₀

lemma chartRepr_extDerivAlt {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (α : DiffForm n M k) (x₀ : M) {u : Euc n} (hu : u ∈ (chartAt (Euc n) x₀).target) :
    chartRepr n (extDerivAlt n α.toFun) x₀ u =
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (chartRepr n α.toFun x₀) u) := by
  apply ContinuousAlternatingMap.ext; intro z
  change extDerivAlt n α.toFun ((chartAt (Euc n) x₀).symm u)
      (fun i => mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x₀).symm u (z i)) = _
  rw [extDerivAlt_apply, extDerivVal_pullRepr isOpen_univ (isSmoothFormOn_univ α)
    (chartAt (Euc n) x₀).open_target (contMDiffOn_chart_symm (x := x₀))
    (Set.mapsTo_univ _ _) hu z, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; rfl

noncomputable def extDeriv {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (α : DiffForm n M k) : DiffForm n M (k + 1) where
  toFun := extDerivAlt n α.toFun
  smooth x₀ :=
    (((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc n) ℂ).contDiff.comp_contDiffOn
      ((α.smooth x₀).fderiv_of_isOpen (chartAt (Euc n) x₀).open_target
        (WithTop.coe_le_coe.mpr le_top)))).congr
      fun _ hu => by
        change chartRepr n (extDerivAlt n α.toFun) x₀ _ =
          ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (chartRepr n α.toFun x₀) _)
        exact chartRepr_extDerivAlt α x₀ hu

lemma extDeriv_apply {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (α : DiffForm n M k) (x : M) (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv α).toFun x v = extDerivVal n α.toFun x v :=
  extDerivAlt_apply α.toFun x v

lemma extDeriv_extDeriv {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (α : DiffForm n M k) (x : M) (v : Fin (k + 2) → TangentSpace (𝓡 n) x) :
    (extDeriv (extDeriv α)).toFun x v = 0 := by
  let e := chartAt (Euc n) x
  have hex : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hF : ContDiffAt ℝ ∞ (chartRepr n α.toFun x) (e x) :=
    (α.smooth x).contDiffAt (e.open_target.mem_nhds hex)
  have h2top : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hdF : DifferentiableAt ℝ (fderiv ℝ (chartRepr n α.toFun x)) (e x) :=
    ((hF.of_le h2top).fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt
      (by norm_num)
  let Aclm := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc n) ℂ (n := k)
  have hev : chartRepr n (extDeriv α).toFun x =ᶠ[nhds (e x)]
      fun u => Aclm (fderiv ℝ (chartRepr n α.toFun x) u) :=
    Filter.eventually_of_mem (e.open_target.mem_nhds hex) fun _ hu => chartRepr_extDerivAlt α x hu
  have hfd : fderiv ℝ (chartRepr n (extDeriv α).toFun x) (e x) =
      Aclm.comp (fderiv ℝ (fderiv ℝ (chartRepr n α.toFun x)) (e x)) := by
    rw [Filter.EventuallyEq.fderiv_eq hev]
    change fderiv ℝ (⇑Aclm ∘ fderiv ℝ (chartRepr n α.toFun x)) (e x) = _
    rw [fderiv_comp (e x) Aclm.differentiableAt hdF, Aclm.fderiv]
  have hsymm : ∀ a b : Euc n,
      (fderiv ℝ (fderiv ℝ (chartRepr n α.toFun x)) (e x) a) b =
        (fderiv ℝ (fderiv ℝ (chartRepr n α.toFun x)) (e x) b) a :=
    fun a b => (hF.of_le h2top).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField]) a b
  have hzero : ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (chartRepr n (extDeriv α).toFun x) (e x)) = 0 := by
    rw [hfd]
    exact ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      hsymm
  change (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (chartRepr n (extDeriv α).toFun x) (e x)))
      (fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)) = 0
  rw [hzero]; rfl

/-! ### Linear operations, pullback, smooth functions, and wedge product on `DiffForm` -/

private noncomputable instance instZeroDiffForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] : Zero (DiffForm n M k) :=
  ⟨⟨fun _ => 0, fun _ => contDiffOn_const (c := 0)⟩⟩

private noncomputable instance instAddDiffForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] : Add (DiffForm n M k) :=
  ⟨fun α β => ⟨fun x => α.toFun x + β.toFun x, fun x₀ => (α.smooth x₀).add (β.smooth x₀)⟩⟩

private noncomputable instance instSubDiffForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] : Sub (DiffForm n M k) :=
  ⟨fun α β => ⟨fun x => α.toFun x - β.toFun x, fun x₀ => (α.smooth x₀).sub (β.smooth x₀)⟩⟩

private noncomputable instance instNegDiffForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] : Neg (DiffForm n M k) :=
  ⟨fun α => ⟨fun x => -α.toFun x, fun x₀ => (α.smooth x₀).neg⟩⟩

private noncomputable instance instSMulDiffForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] : SMul ℂ (DiffForm n M k) :=
  ⟨fun c α => ⟨fun x => c • α.toFun x, fun x₀ => (α.smooth x₀).const_smul c⟩⟩

lemma diffForm_ext {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    {α β : DiffForm n M k} (h : ∀ x v, α.toFun x v = β.toFun x v) : α = β := by
  cases α; cases β; congr; funext x; exact ContinuousAlternatingMap.ext (h x)

private noncomputable instance instAddCommGroupDiffForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] : AddCommGroup (DiffForm n M k) where
  add_assoc _ _ _ := diffForm_ext fun _ _ => add_assoc _ _ _
  zero_add _ := diffForm_ext fun _ _ => zero_add _
  add_zero _ := diffForm_ext fun _ _ => add_zero _
  neg_add_cancel _ := diffForm_ext fun _ _ => neg_add_cancel _
  add_comm _ _ := diffForm_ext fun _ _ => add_comm _ _
  sub_eq_add_neg _ _ := diffForm_ext fun _ _ => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma sum_toFun_apply {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    {ι : Type*} (s : Finset ι) (f : ι → DiffForm n M k) (x : M)
    (v : Fin k → TangentSpace (𝓡 n) x) :
    (∑ i ∈ s, f i).toFun x v = ∑ i ∈ s, (f i).toFun x v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).toFun x v + ·) ih

lemma extDeriv_zero {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (x : M) (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv (0 : DiffForm n M k)).toFun x v = 0 := by
  rw [extDeriv_apply]; dsimp only [extDerivVal]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : fderiv ℝ (chartRepr n (0 : DiffForm n M k).toFun x) (chartAt (Euc n) x x) = 0 :=
    (hasFDerivAt_const (0 : Euc n [⋀^Fin k]→L[ℝ] ℂ) (chartAt (Euc n) x x)).fderiv
  have hz : (fderiv ℝ (chartRepr n (0 : DiffForm n M k).toFun x) (chartAt (Euc n) x x)
      (mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x) x (v j)))
      (j.removeNth fun i => mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x) x (v i)) = 0 := by
    rw [h0]; rfl
  exact mul_eq_zero_of_right _ hz

lemma extDeriv_add {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (α β : DiffForm n M k) (x : M)
    (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv (α + β)).toFun x v = (extDeriv α).toFun x v + (extDeriv β).toFun x v := by
  simp only [extDeriv_apply, extDerivVal, ← Finset.sum_add_distrib]
  let e := chartAt (Euc n) x
  have hex : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hα : DifferentiableAt ℝ (chartRepr n α.toFun x) (e x) :=
    ((α.smooth x).contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  have hβ : DifferentiableAt ℝ (chartRepr n β.toFun x) (e x) :=
    ((β.smooth x).contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  have hfd : fderiv ℝ (chartRepr n (α + β).toFun x) (e x) =
      fderiv ℝ (chartRepr n α.toFun x) (e x) + fderiv ℝ (chartRepr n β.toFun x) (e x) :=
    (hα.hasFDerivAt.add hβ.hasFDerivAt).fderiv
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : (fderiv ℝ (chartRepr n (α + β).toFun x) (e x) (mfderiv (𝓡 n) (𝓡 n) e x (v j)))
      (j.removeNth fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)) =
      (fderiv ℝ (chartRepr n α.toFun x) (e x) (mfderiv (𝓡 n) (𝓡 n) e x (v j)))
        (j.removeNth fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)) +
      (fderiv ℝ (chartRepr n β.toFun x) (e x) (mfderiv (𝓡 n) (𝓡 n) e x (v j)))
        (j.removeNth fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)) := by
    rw [hfd]; rfl
  exact (congrArg _ hz).trans (mul_add _ _ _)

lemma extDeriv_sub {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (α β : DiffForm n M k) (x : M)
    (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv (α - β)).toFun x v = (extDeriv α).toFun x v - (extDeriv β).toFun x v := by
  have := extDeriv_add (α - β) β x v
  rw [sub_add_cancel] at this
  linear_combination -this

lemma extDeriv_smul {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (c : ℂ) (α : DiffForm n M k) (x : M)
    (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv (c • α)).toFun x v = c * (extDeriv α).toFun x v := by
  simp only [extDeriv_apply, extDerivVal, Finset.mul_sum]
  let e := chartAt (Euc n) x
  have hex : e x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hα : DifferentiableAt ℝ (chartRepr n α.toFun x) (e x) :=
    ((α.smooth x).contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  have hfd : fderiv ℝ (chartRepr n (c • α).toFun x) (e x) =
      c • fderiv ℝ (chartRepr n α.toFun x) (e x) :=
    (hα.hasFDerivAt.const_smul c).fderiv
  refine Finset.sum_congr rfl fun j _ => ?_
  have hz : (fderiv ℝ (chartRepr n (c • α).toFun x) (e x) (mfderiv (𝓡 n) (𝓡 n) e x (v j)))
      (j.removeNth fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)) =
      c * (fderiv ℝ (chartRepr n α.toFun x) (e x) (mfderiv (𝓡 n) (𝓡 n) e x (v j)))
        (j.removeNth fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)) := by
    rw [hfd]; rfl
  exact (congrArg _ hz).trans (mul_left_comm _ _ _)

lemma extDeriv_sum {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] {ι : Type*} (s : Finset ι) (f : ι → DiffForm n M k) (x : M)
    (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv (∑ i ∈ s, f i)).toFun x v = ∑ i ∈ s, (extDeriv (f i)).toFun x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extDeriv_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, extDeriv_add, ih]

noncomputable def pullbackForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (h : M → M) (hh : ContMDiff (𝓡 n) (𝓡 n) ∞ h) (α : DiffForm n M k) : DiffForm n M k where
  toFun x := (α.toFun (h x)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 n) h x)
  smooth x₀ := by
    let e := chartAt (Euc n) x₀
    have hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (h ∘ e.symm) e.target :=
      hh.comp_contMDiffOn contMDiffOn_chart_symm
    refine (contDiffOn_pullRepr isOpen_univ (isSmoothFormOn_univ α)
      e.open_target hψ (Set.mapsTo_univ _ _)).congr fun u hu => ?_
    apply ContinuousAlternatingMap.ext; intro z
    change α.toFun (h (e.symm u))
        (fun i => mfderiv (𝓡 n) (𝓡 n) h (e.symm u) (mfderiv (𝓡 n) (𝓡 n) e.symm u (z i))) =
      α.toFun (h (e.symm u)) (fun i => mfderiv (𝓡 n) (𝓡 n) (h ∘ e.symm) u (z i))
    congr 1; funext i
    exact (DFunLike.congr_fun (mfderiv_comp u ((hh (e.symm u)).mdifferentiableAt (by simp))
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x₀) hu)) (z i)).symm

lemma extDeriv_pullbackForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (h : M → M) (hh : ContMDiff (𝓡 n) (𝓡 n) ∞ h) (α : DiffForm n M k) (x : M)
    (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv (pullbackForm h hh α)).toFun x v =
      (pullbackForm h hh (extDeriv α)).toFun x v := by
  rw [extDeriv_apply]
  let e := chartAt (Euc n) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hex : e x ∈ e.target := e.map_source hx
  have hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (h ∘ e.symm) e.target :=
    hh.comp_contMDiffOn contMDiffOn_chart_symm
  let w : Fin (k + 1) → Euc n := fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)
  have hcongr : Set.EqOn (chartRepr n (pullbackForm h hh α).toFun x)
      (pullRepr n α.toFun (h ∘ e.symm)) e.target := fun u hu => by
    apply ContinuousAlternatingMap.ext; intro z
    change α.toFun (h (e.symm u))
        (fun i => mfderiv (𝓡 n) (𝓡 n) h (e.symm u) (mfderiv (𝓡 n) (𝓡 n) e.symm u (z i))) =
      α.toFun (h (e.symm u)) (fun i => mfderiv (𝓡 n) (𝓡 n) (h ∘ e.symm) u (z i))
    congr 1; funext i
    exact (DFunLike.congr_fun (mfderiv_comp u ((hh (e.symm u)).mdifferentiableAt (by simp))
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) hu)) (z i)).symm
  have hfdeq : fderiv ℝ (chartRepr n (pullbackForm h hh α).toFun x) (e x) =
      fderiv ℝ (pullRepr n α.toFun (h ∘ e.symm)) (e x) :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (e.open_target.mem_nhds hex) hcongr)
  have hrhs := extDerivVal_pullRepr isOpen_univ (isSmoothFormOn_univ α) e.open_target hψ
    (Set.mapsTo_univ _ _) hex w
  have hlhs_eq : extDerivVal n (pullbackForm h hh α).toFun x v =
      ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) *
        (fderiv ℝ (pullRepr n α.toFun (h ∘ e.symm)) (e x) (w j)) (j.removeNth w) :=
    Finset.sum_congr rfl fun j _ => congrArg ((-1 : ℂ) ^ (j : ℕ) * ·)
      (congrArg (fun D => (D (w j)) (j.removeNth w)) hfdeq)
  change extDerivVal n (pullbackForm h hh α).toFun x v = _
  refine hlhs_eq.trans (hrhs.symm.trans ?_)
  have hcomp_mf : mfderiv (𝓡 n) (𝓡 n) ((h ∘ e.symm) ∘ e) x =
      (mfderiv (𝓡 n) (𝓡 n) (h ∘ e.symm) (e x)).comp (mfderiv (𝓡 n) (𝓡 n) e x) :=
    mfderiv_comp x (((hh (e.symm (e x))).mdifferentiableAt (by simp)).comp (e x)
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) hex))
      (mdifferentiableAt_atlas (chart_mem_atlas _ x) hx)
  have heq : (h ∘ e.symm) ∘ e =ᶠ[nhds x] h :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun y hy => congrArg h (e.left_inv hy)
  have hmf_eq : mfderiv (𝓡 n) (𝓡 n) ((h ∘ e.symm) ∘ e) x = mfderiv (𝓡 n) (𝓡 n) h x :=
    Filter.EventuallyEq.mfderiv_eq heq
  have hxeq : e.symm (e x) = x := e.left_inv hx
  change extDerivVal n α.toFun ((h ∘ e.symm) (e x))
      (fun i => (mfderiv (𝓡 n) (𝓡 n) (h ∘ e.symm) (e x)).comp (mfderiv (𝓡 n) (𝓡 n) e x) (v i)) =
    (extDeriv α).toFun (h x) (fun i => mfderiv (𝓡 n) (𝓡 n) h x (v i))
  rw [← hcomp_mf, extDeriv_apply]
  change extDerivVal n α.toFun (h (e.symm (e x)))
      (fun i => mfderiv (𝓡 n) (𝓡 n) ((h ∘ e.symm) ∘ e) x (v i)) =
    extDerivVal n α.toFun (h x) (fun i => mfderiv (𝓡 n) (𝓡 n) h x (v i))
  revert hmf_eq
  generalize mfderiv (𝓡 n) (𝓡 n) ((h ∘ e.symm) ∘ e) x = L1
  generalize e.symm (e x) = q at hxeq L1
  subst hxeq; intro hL; rw [hL]; rfl

noncomputable def funcToForm {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (f : M → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) :
    DiffForm n M 0 where
  toFun x := ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) x) (Fin 0) (f x)
  smooth _ := contDiffOn_altMap_iff.mpr fun _ =>
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm)

noncomputable def dFunc {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (f : M → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) : DiffForm n M 1 :=
  extDeriv (funcToForm f hf)

lemma dFunc_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (f : M → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) (x : M) (v : Fin 1 → TangentSpace (𝓡 n) x) :
    (dFunc f hf).toFun x v = mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f x (v 0) := by
  rw [dFunc, extDeriv_apply]
  let e := chartAt (Euc n) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hex : e x ∈ e.target := e.map_source hx
  have hdiff : DifferentiableAt ℝ (chartRepr n (funcToForm f hf).toFun x) (e x) :=
    (((funcToForm f hf).smooth x).contDiffAt
      (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  change ∑ j : Fin 1, (-1 : ℂ) ^ (j : ℕ) *
    (fderiv ℝ (chartRepr n (funcToForm f hf).toFun x) (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x (v j))) (j.removeNth fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)) = _
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul]
  refine (fderiv_altMap_apply (F := chartRepr n (funcToForm f hf).toFun x)
    (u := e x) (h := mfderiv (𝓡 n) (𝓡 n) e x (v 0)) hdiff
    ((0 : Fin 1).removeNth fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i))).trans ?_
  change fderiv ℝ (f ∘ e.symm) (e x) (mfderiv (𝓡 n) (𝓡 n) e x (v 0)) = _
  rw [← mfderiv_eq_fderiv]
  have h1 : MDifferentiableAt (𝓡 n) (𝓡 n) e x := mdifferentiableAt_atlas (chart_mem_atlas _ x) hx
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm (e x) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) hex
  have h3 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (f ∘ e.symm) (e x) :=
    ((hf (e.symm (e x))).mdifferentiableAt (by simp)).comp (e x) h2
  have heq : (f ∘ e.symm) ∘ e =ᶠ[nhds x] f :=
    Filter.eventually_of_mem (e.open_source.mem_nhds hx) fun y hy => congrArg f (e.left_inv hy)
  have hmc : mfderiv (𝓡 n) 𝓘(ℝ, ℂ) ((f ∘ e.symm) ∘ e) x =
      (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (f ∘ e.symm) (e x)).comp (mfderiv (𝓡 n) (𝓡 n) e x) :=
    mfderiv_comp x h3 h1
  have hme : mfderiv (𝓡 n) 𝓘(ℝ, ℂ) ((f ∘ e.symm) ∘ e) x = mfderiv (𝓡 n) 𝓘(ℝ, ℂ) f x :=
    Filter.EventuallyEq.mfderiv_eq heq
  exact (DFunLike.congr_fun hmc (v 0)).symm.trans (DFunLike.congr_fun hme (v 0))

lemma pullback_dFunc {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (h : M → M) (hh : ContMDiff (𝓡 n) (𝓡 n) ∞ h)
    (f : M → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) (x : M) (v : Fin 1 → TangentSpace (𝓡 n) x) :
    (pullbackForm h hh (dFunc f hf)).toFun x v = (dFunc (f ∘ h) (hf.comp hh)).toFun x v := by
  change (dFunc f hf).toFun (h x) (fun i => mfderiv (𝓡 n) (𝓡 n) h x (v i)) = _
  rw [dFunc_apply, dFunc_apply]
  exact (DFunLike.congr_fun (mfderiv_comp x ((hf (h x)).mdifferentiableAt (by simp))
    ((hh x).mdifferentiableAt (by simp))) (v 0)).symm

noncomputable def funcSmulForm {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (f : M → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (α : DiffForm n M k) : DiffForm n M k where
  toFun x := f x • α.toFun x
  smooth x₀ := contDiffOn_altMap_iff.mpr fun m =>
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm)).mul
      ((contDiffOn_altMap_iff.mp (α.smooth x₀)) m)

noncomputable def scalarWedgeVal {k l : ℕ} {V : Type*}
    (P : (Fin k → V) → ℂ) (Q : (Fin l → V) → ℂ) (v : Fin (k + l) → V) : ℂ :=
  (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin (k + l)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (P (fun i => v (σ (Fin.castAdd l i))) * Q (fun j => v (σ (Fin.natAdd k j))))

noncomputable def altWedgeProd {k l : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : E [⋀^Fin k]→L[ℝ] ℂ) (Q : E [⋀^Fin l]→L[ℝ] ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (k + l) => E) ℂ where
  toFun v := P (fun i => v (Fin.castAdd l i)) * Q (fun j => v (Fin.natAdd k j))
  map_update_add' v idx x y := by
    classical
    refine Fin.addCases (m := k) (n := l)
      (motive := fun idx =>
        P (fun i => Function.update v idx (x + y) (Fin.castAdd l i)) *
          Q (fun j => Function.update v idx (x + y) (Fin.natAdd k j)) =
        P (fun i => Function.update v idx x (Fin.castAdd l i)) *
          Q (fun j => Function.update v idx x (Fin.natAdd k j)) +
        P (fun i => Function.update v idx y (Fin.castAdd l i)) *
          Q (fun j => Function.update v idx y (Fin.natAdd k j)))
      (fun h => ?_) (fun h => ?_) idx
    · have h1 : ∀ z, (fun i => Function.update v (Fin.castAdd l h) z (Fin.castAdd l i)) =
          Function.update (fun i => v (Fin.castAdd l i)) h z := fun z =>
        Function.update_comp_eq_of_injective v (Fin.castAdd_injective k l) h z
      have h2 : ∀ z, (fun j => Function.update v (Fin.castAdd l h) z (Fin.natAdd k j)) =
          fun j => v (Fin.natAdd k j) := fun z =>
        funext fun j => Function.update_of_ne
          (fun he => by have := congrArg Fin.val he; simp at this; omega) z v
      rw [h1, h1, h1, h2, h2, h2, P.map_update_add, add_mul]
    · have h1 : ∀ z, (fun i => Function.update v (Fin.natAdd k h) z (Fin.castAdd l i)) =
          fun i => v (Fin.castAdd l i) := fun z =>
        funext fun i => Function.update_of_ne
          (fun he => by have := congrArg Fin.val he; simp at this; omega) z v
      have h2 : ∀ z, (fun j => Function.update v (Fin.natAdd k h) z (Fin.natAdd k j)) =
          Function.update (fun j => v (Fin.natAdd k j)) h z := fun z =>
        Function.update_comp_eq_of_injective v (Fin.natAdd_injective l k) h z
      rw [h1, h1, h1, h2, h2, h2, Q.map_update_add, mul_add]
  map_update_smul' v idx c x := by
    classical
    refine Fin.addCases (m := k) (n := l)
      (motive := fun idx =>
        P (fun i => Function.update v idx (c • x) (Fin.castAdd l i)) *
          Q (fun j => Function.update v idx (c • x) (Fin.natAdd k j)) =
        c • (P (fun i => Function.update v idx x (Fin.castAdd l i)) *
          Q (fun j => Function.update v idx x (Fin.natAdd k j))))
      (fun h => ?_) (fun h => ?_) idx
    · have h1 : ∀ z, (fun i => Function.update v (Fin.castAdd l h) z (Fin.castAdd l i)) =
          Function.update (fun i => v (Fin.castAdd l i)) h z := fun z =>
        Function.update_comp_eq_of_injective v (Fin.castAdd_injective k l) h z
      have h2 : ∀ z, (fun j => Function.update v (Fin.castAdd l h) z (Fin.natAdd k j)) =
          fun j => v (Fin.natAdd k j) := fun z =>
        funext fun j => Function.update_of_ne
          (fun he => by have := congrArg Fin.val he; simp at this; omega) z v
      rw [h1, h1, h2, h2, P.map_update_smul, smul_mul_assoc]
    · have h1 : ∀ z, (fun i => Function.update v (Fin.natAdd k h) z (Fin.castAdd l i)) =
          fun i => v (Fin.castAdd l i) := fun z =>
        funext fun i => Function.update_of_ne
          (fun he => by have := congrArg Fin.val he; simp at this; omega) z v
      have h2 : ∀ z, (fun j => Function.update v (Fin.natAdd k h) z (Fin.natAdd k j)) =
          Function.update (fun j => v (Fin.natAdd k j)) h z := fun z =>
        Function.update_comp_eq_of_injective v (Fin.natAdd_injective l k) h z
      rw [h1, h1, h2, h2, Q.map_update_smul, mul_smul_comm]
  cont := (P.cont.comp (continuous_pi fun i => continuous_apply (Fin.castAdd l i))).mul
    (Q.cont.comp (continuous_pi fun j => continuous_apply (Fin.natAdd k j)))

noncomputable def altWedge {k l : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : E [⋀^Fin k]→L[ℝ] ℂ) (Q : E [⋀^Fin l]→L[ℝ] ℂ) : E [⋀^Fin (k + l)]→L[ℝ] ℂ :=
  (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) •
    ContinuousMultilinearMap.alternatization (altWedgeProd P Q)

lemma altWedge_apply {k l : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : E [⋀^Fin k]→L[ℝ] ℂ) (Q : E [⋀^Fin l]→L[ℝ] ℂ) (v : Fin (k + l) → E) :
    altWedge P Q v = scalarWedgeVal P Q v := by
  simp only [altWedge, ContinuousAlternatingMap.smul_apply,
    ContinuousMultilinearMap.alternatization_apply_apply, scalarWedgeVal, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]; rfl

noncomputable def formWedge {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α : DiffForm n M k) (β : DiffForm n M l) :
    DiffForm n M (k + l) where
  toFun x := altWedge (α.toFun x) (β.toFun x)
  smooth x₀ := contDiffOn_altMap_iff.mpr fun m => by
    have hfn : (fun u => chartRepr n (fun x => altWedge (α.toFun x) (β.toFun x)) x₀ u
        (fun i => stdVec n (m i))) =
        fun u => (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) *
          ∑ σ : Equiv.Perm (Fin (k + l)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (chartRepr n α.toFun x₀ u (fun i => stdVec n (m (σ (Fin.castAdd l i)))) *
              chartRepr n β.toFun x₀ u (fun j => stdVec n (m (σ (Fin.natAdd k j))))) :=
      funext fun u => by
        change altWedge (α.toFun _) (β.toFun _)
          (fun i => mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) x₀).symm u (stdVec n (m i))) = _
        rw [altWedge_apply]; rfl
    rw [hfn]
    exact contDiffOn_const.mul (ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (((contDiffOn_altMap_iff.mp (α.smooth x₀)) _).mul
        ((contDiffOn_altMap_iff.mp (β.smooth x₀)) _)))

lemma formWedge_apply {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α : DiffForm n M k) (β : DiffForm n M l)
    (x : M) (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge α β).toFun x v = scalarWedgeVal (α.toFun x) (β.toFun x) v :=
  altWedge_apply _ _ v

lemma formWedge_1_1 {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α β : DiffForm n M 1) (x : M)
    (v : Fin 2 → TangentSpace (𝓡 n) x) :
    (formWedge α β).toFun x v =
      α.toFun x (fun _ => v 0) * β.toFun x (fun _ => v 1) -
        α.toFun x (fun _ => v 1) * β.toFun x (fun _ => v 0) := by
  rw [formWedge_apply]; dsimp only [scalarWedgeVal]
  have h1 : (((1 : ℕ).factorial * (1 : ℕ).factorial : ℕ) : ℂ)⁻¹ = 1 := by norm_num
  rw [h1, one_mul]
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h =>
    Fin.zero_ne_one (Equiv.congr_fun h 0)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left; ext i; fin_cases i
      · exact congrArg Fin.val h0
      · have h1 : (σ 1).1 ≠ 0 := fun he =>
          σ.injective.ne Fin.zero_ne_one.symm (Fin.ext (he.trans (congrArg Fin.val h0).symm))
        have := (σ 1).2; change (σ 1).1 = 1; omega
    · right
      have h01 : (σ 0).1 = 1 := by have := (σ 0).2; have := Fin.val_ne_of_ne h0; omega
      ext i; fin_cases i
      · exact h01
      · have h1 : (σ 1).1 ≠ 1 := fun he =>
          σ.injective.ne Fin.zero_ne_one.symm (Fin.ext (he.trans h01.symm))
        have := (σ 1).2; change (σ 1).1 = 0; omega
  rw [huniv, Finset.sum_pair hne, Equiv.Perm.sign_one,
    Equiv.Perm.sign_swap Fin.zero_ne_one]
  simp only [Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
    Units.val_neg, Int.cast_neg, neg_one_mul, ← sub_eq_add_neg]
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg (α.toFun x) (funext fun i => congrArg v (Fin.ext (Nat.lt_one_iff.mp i.2)))
  · exact congrArg (β.toFun x) (funext fun j => congrArg v (Fin.ext (by
      change 1 + j.1 = 1; rw [Nat.lt_one_iff.mp j.2, add_zero])))
  · refine congrArg (α.toFun x) (funext fun i => congrArg v ?_)
    rw [show Fin.castAdd 1 i = (0 : Fin 2) from Fin.ext (Nat.lt_one_iff.mp i.2)]; rfl
  · refine congrArg (β.toFun x) (funext fun j => congrArg v ?_)
    rw [show Fin.natAdd 1 j = (1 : Fin 2) from Fin.ext (by
      change 1 + j.1 = 1; rw [Nat.lt_one_iff.mp j.2, add_zero])]; rfl

lemma formWedge_self_one {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (θ : DiffForm n M 1) (x : M)
    (v : Fin 2 → TangentSpace (𝓡 n) x) :
    (formWedge θ θ).toFun x v = 0 := by rw [formWedge_1_1]; ring

lemma formWedge_zero_left {n l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α : DiffForm n M 0) (β : DiffForm n M l) (x : M)
    (v : Fin (0 + l) → TangentSpace (𝓡 n) x) :
    (formWedge α β).toFun x v =
      α.toFun x Fin.elim0 * β.toFun x (fun j => v (Fin.natAdd 0 j)) := by
  rw [formWedge_apply, scalarWedgeVal]
  have hterm : ∀ σ : Equiv.Perm (Fin (0 + l)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (α.toFun x (fun i => v (σ (Fin.castAdd l i))) *
          β.toFun x (fun j => v (σ (Fin.natAdd 0 j)))) =
      α.toFun x Fin.elim0 * β.toFun x (fun j => v (Fin.natAdd 0 j)) := by
    intro σ
    have hα : α.toFun x (fun i => v (σ (Fin.castAdd l i))) = α.toFun x Fin.elim0 :=
      congrArg (α.toFun x) (funext fun i => Fin.elim0 i)
    let ec : Fin l ≃ Fin (0 + l) := finCongr (Nat.zero_add l).symm
    let σ' : Equiv.Perm (Fin l) := Equiv.permCongr ec.symm σ
    have hβ : β.toFun x (fun j => v (σ (Fin.natAdd 0 j))) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * β.toFun x (fun j => v (Fin.natAdd 0 j)) := by
      have hfn : (fun j => v (σ (Fin.natAdd 0 j))) = (fun j => v (Fin.natAdd 0 j)) ∘ σ' := by
        funext j; congr 1; apply Fin.ext
        simp [σ', ec, Equiv.permCongr_apply]
      have hmp : β.toFun x ((fun j => v (Fin.natAdd 0 j)) ∘ σ') =
          Equiv.Perm.sign σ' • β.toFun x (fun j => v (Fin.natAdd 0 j)) :=
        (β.toFun x).toAlternatingMap.map_perm (fun j => v (Fin.natAdd 0 j)) σ'
      rw [hfn, hmp, Units.smul_def, zsmul_eq_mul, Equiv.Perm.sign_permCongr]
    rw [hα, hβ]
    have hs2 : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    calc ((Equiv.Perm.sign σ : ℤ) : ℂ) * (α.toFun x Fin.elim0 *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * β.toFun x (fun j => v (Fin.natAdd 0 j))))
        = (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
            (α.toFun x Fin.elim0 * β.toFun x (fun j => v (Fin.natAdd 0 j))) := by ring
      _ = _ := by rw [hs2, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.zero_add, Nat.factorial_zero, one_mul, nsmul_eq_mul, ← mul_assoc]
  have hlf : ((l.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [inv_mul_cancel₀ hlf, one_mul]

noncomputable def blockPermLeft {a b : ℕ} (ρ : Equiv.Perm (Fin a)) :
    Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr ρ (Equiv.refl (Fin b)))

noncomputable def blockPermRight {a b : ℕ} (ρ : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr (Equiv.refl (Fin a)) ρ)

lemma sign_blockPermLeft {a b : ℕ} (ρ : Equiv.Perm (Fin a)) :
    Equiv.Perm.sign (blockPermLeft (b := b) ρ) = Equiv.Perm.sign ρ := by simp [blockPermLeft]

lemma sign_blockPermRight {a b : ℕ} (ρ : Equiv.Perm (Fin b)) :
    Equiv.Perm.sign (blockPermRight (a := a) ρ) = Equiv.Perm.sign ρ := by simp [blockPermRight]

lemma blockPermLeft_castAdd {a b : ℕ} (ρ : Equiv.Perm (Fin a)) (i : Fin a) :
    blockPermLeft (b := b) ρ (Fin.castAdd b i) = Fin.castAdd b (ρ i) := by
  simp [blockPermLeft, Equiv.permCongr_apply]

lemma blockPermLeft_natAdd {a b : ℕ} (ρ : Equiv.Perm (Fin a)) (j : Fin b) :
    blockPermLeft (b := b) ρ (Fin.natAdd a j) = Fin.natAdd a j := by
  simp [blockPermLeft, Equiv.permCongr_apply]

lemma blockPermRight_castAdd {a b : ℕ} (ρ : Equiv.Perm (Fin b)) (i : Fin a) :
    blockPermRight (a := a) ρ (Fin.castAdd b i) = Fin.castAdd b i := by
  simp [blockPermRight, Equiv.permCongr_apply]

lemma blockPermRight_natAdd {a b : ℕ} (ρ : Equiv.Perm (Fin b)) (j : Fin b) :
    blockPermRight (a := a) ρ (Fin.natAdd a j) = Fin.natAdd a (ρ j) := by
  simp [blockPermRight, Equiv.permCongr_apply]

def castMatForm {r k₁ k₂ : ℕ} {V : Type u} (h : k₁ = k₂)
    (P : (Fin k₁ → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin k₂ → V) :
    Matrix (Fin r) (Fin r) ℂ :=
  P (fun i => v (Fin.cast h i))

lemma zsmul_mat_eq {r : ℕ} (z : ℤ) (A : Matrix (Fin r) (Fin r) ℂ) :
    z • A = (z : ℂ) • A := (Int.cast_smul_eq_zsmul ℂ z A).symm

lemma matFormWedge_assoc {r k l m : ℕ} {V : Type u}
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ)
    (R : (Fin m → V) → Matrix (Fin r) (Fin r) ℂ)
    (v : Fin (k + l + m) → V) :
    matFormWedge (matFormWedge P Q) R v =
      castMatForm (Nat.add_assoc k l m).symm (matFormWedge P (matFormWedge Q R)) v := by
  have hfac_ne : ∀ t : ℕ, ((t.factorial : ℕ) : ℂ) ≠ 0 :=
    fun t => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  let tripleSum : Matrix (Fin r) (Fin r) ℂ :=
    (((k.factorial * l.factorial * m.factorial : ℕ) : ℂ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (k + l + m)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          (P (fun i => v (σ (Fin.castAdd m (Fin.castAdd l i)))) *
            Q (fun j => v (σ (Fin.castAdd m (Fin.natAdd k j)))) *
            R (fun t => v (σ (Fin.natAdd (k + l) t))))
  have hlhs : matFormWedge (matFormWedge P Q) R v = tripleSum := by
    simp only [matFormWedge, zsmul_mat_eq, Matrix.smul_mul, Finset.sum_mul, Finset.smul_sum]
    have hpull : ∀ (τ : Equiv.Perm (Fin (k + l + m))) (ρ : Equiv.Perm (Fin (k + l))),
        (((k + l).factorial * m.factorial : ℕ) : ℂ)⁻¹ •
          (((Equiv.Perm.sign τ : ℤ) : ℂ) •
            ((((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) •
              (((Equiv.Perm.sign ρ : ℤ) : ℂ) •
                (P (fun i => v (τ (Fin.castAdd m (ρ (Fin.castAdd l i))))) *
                  Q (fun j => v (τ (Fin.castAdd m (ρ (Fin.natAdd k j))))) *
                  R (fun t => v (τ (Fin.natAdd (k + l) t))))))) =
        ((((k + l).factorial * m.factorial : ℕ) : ℂ)⁻¹ *
          (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹)) •
          (((Equiv.Perm.sign (τ * blockPermLeft (b := m) ρ) : ℤ) : ℂ) •
            (P (fun i => v ((τ * blockPermLeft (b := m) ρ) (Fin.castAdd m (Fin.castAdd l i)))) *
              Q (fun j => v ((τ * blockPermLeft (b := m) ρ) (Fin.castAdd m (Fin.natAdd k j)))) *
              R (fun t => v ((τ * blockPermLeft (b := m) ρ) (Fin.natAdd (k + l) t))))) := by
      intro τ ρ
      simp only [Equiv.Perm.mul_apply, blockPermLeft_castAdd, blockPermLeft_natAdd,
        map_mul, sign_blockPermLeft, Units.val_mul, Int.cast_mul, smul_smul]
      congr 1; ring
    simp_rw [hpull, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ ρ : Equiv.Perm (Fin (k + l)),
        (∑ τ : Equiv.Perm (Fin (k + l + m)),
          ((Equiv.Perm.sign (τ * blockPermLeft (b := m) ρ) : ℤ) : ℂ) •
            (P (fun i => v ((τ * blockPermLeft (b := m) ρ) (Fin.castAdd m (Fin.castAdd l i)))) *
              Q (fun j => v ((τ * blockPermLeft (b := m) ρ) (Fin.castAdd m (Fin.natAdd k j)))) *
              R (fun t => v ((τ * blockPermLeft (b := m) ρ) (Fin.natAdd (k + l) t))))) =
        ∑ σ : Equiv.Perm (Fin (k + l + m)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            (P (fun i => v (σ (Fin.castAdd m (Fin.castAdd l i)))) *
              Q (fun j => v (σ (Fin.castAdd m (Fin.natAdd k j)))) *
              R (fun t => v (σ (Fin.natAdd (k + l) t)))) := fun ρ =>
      Fintype.sum_equiv (Equiv.mulRight (blockPermLeft (b := m) ρ)) _ _ fun _ => rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    dsimp only [tripleSum]; congr 1; push_cast
    have := hfac_ne (k + l); field_simp
  have hrhs : castMatForm (Nat.add_assoc k l m).symm (matFormWedge P (matFormWedge Q R)) v =
      tripleSum := by
    let v' : Fin (k + (l + m)) → V := fun i => v (Fin.cast (Nat.add_assoc k l m).symm i)
    change matFormWedge P (matFormWedge Q R) v' = tripleSum
    simp only [matFormWedge, zsmul_mat_eq, Matrix.mul_smul, Matrix.mul_sum, Finset.smul_sum]
    have hpull : ∀ (τ : Equiv.Perm (Fin (k + (l + m)))) (ρ : Equiv.Perm (Fin (l + m))),
        (((k.factorial * (l + m).factorial : ℕ) : ℂ)⁻¹) •
          (((Equiv.Perm.sign τ : ℤ) : ℂ) •
            ((((l.factorial * m.factorial : ℕ) : ℂ)⁻¹) •
              (((Equiv.Perm.sign ρ : ℤ) : ℂ) •
                (P (fun i => v' (τ (Fin.castAdd (l + m) i))) *
                  (Q (fun j => v' (τ (Fin.natAdd k (ρ (Fin.castAdd m j))))) *
                    R (fun t => v' (τ (Fin.natAdd k (ρ (Fin.natAdd l t)))))))))) =
        ((((k.factorial * (l + m).factorial : ℕ) : ℂ)⁻¹) *
          (((l.factorial * m.factorial : ℕ) : ℂ)⁻¹)) •
          (((Equiv.Perm.sign (τ * blockPermRight (a := k) ρ) : ℤ) : ℂ) •
            (P (fun i => v' ((τ * blockPermRight (a := k) ρ) (Fin.castAdd (l + m) i))) *
              Q (fun j => v' ((τ * blockPermRight (a := k) ρ) (Fin.natAdd k (Fin.castAdd m j)))) *
              R (fun t => v' ((τ * blockPermRight (a := k) ρ)
                (Fin.natAdd k (Fin.natAdd l t)))))) := by
      intro τ ρ
      simp only [Equiv.Perm.mul_apply, blockPermRight_castAdd, blockPermRight_natAdd,
        map_mul, sign_blockPermRight, Units.val_mul, Int.cast_mul, smul_smul, Matrix.mul_assoc]
      congr 1; ring
    simp_rw [hpull, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    let ec : Fin (k + (l + m)) ≃ Fin (k + l + m) := finCongr (Nat.add_assoc k l m).symm
    have hinner : ∀ ρ : Equiv.Perm (Fin (l + m)),
        (∑ τ : Equiv.Perm (Fin (k + (l + m))),
          ((Equiv.Perm.sign (τ * blockPermRight (a := k) ρ) : ℤ) : ℂ) •
            (P (fun i => v' ((τ * blockPermRight (a := k) ρ) (Fin.castAdd (l + m) i))) *
              Q (fun j => v' ((τ * blockPermRight (a := k) ρ) (Fin.natAdd k (Fin.castAdd m j)))) *
              R (fun t => v' ((τ * blockPermRight (a := k) ρ) (Fin.natAdd k (Fin.natAdd l t)))))) =
        ∑ σ : Equiv.Perm (Fin (k + l + m)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) •
            (P (fun i => v (σ (Fin.castAdd m (Fin.castAdd l i)))) *
              Q (fun j => v (σ (Fin.castAdd m (Fin.natAdd k j)))) *
              R (fun t => v (σ (Fin.natAdd (k + l) t)))) := fun ρ =>
      Fintype.sum_equiv
        ((Equiv.mulRight (blockPermRight (a := k) ρ)).trans (Equiv.permCongr ec)) _ _ fun τ => by
        simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.Perm.sign_permCongr]
        congr 1
        have h1 : P (fun i => v' ((τ * blockPermRight (a := k) ρ) (Fin.castAdd (l + m) i))) =
            P (fun i => v ((ec.permCongr (τ * blockPermRight (a := k) ρ))
              (Fin.castAdd m (Fin.castAdd l i)))) := by
          rfl
        have h2 : Q (fun j => v' ((τ * blockPermRight (a := k) ρ)
            (Fin.natAdd k (Fin.castAdd m j)))) =
            Q (fun j => v ((ec.permCongr (τ * blockPermRight (a := k) ρ))
              (Fin.castAdd m (Fin.natAdd k j)))) := by
          rfl
        have h3 : R (fun t => v' ((τ * blockPermRight (a := k) ρ)
            (Fin.natAdd k (Fin.natAdd l t)))) =
            R (fun t => v ((ec.permCongr (τ * blockPermRight (a := k) ρ))
              (Fin.natAdd (k + l) t))) := by
          congr 1; funext t
          change v (ec ((τ * _) _)) = v (ec ((τ * _) (ec.symm _)))
          congr 3; exact Fin.ext (by simp [ec]; omega)
        rw [h1, h2, h3]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    dsimp only [tripleSum]; congr 1; push_cast
    have := hfac_ne (l + m); field_simp
  rw [hlhs, hrhs]

lemma finRotate_pow_apply {N : ℕ} (r : ℕ) (t : Fin N) :
    ((finRotate N ^ r) t).1 = (t.1 + r) % N := by
  have hN : 0 < N := Fin.pos t
  induction r with
  | zero => simp [Nat.mod_eq_of_lt t.2]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    let u := (finRotate N ^ r) t
    change (finRotate N u).1 = (t.1 + (r + 1)) % N
    have hu : u.1 = (t.1 + r) % N := ih
    cases N with
    | zero => exact absurd hN (Nat.not_lt_zero 0)
    | succ m =>
      rw [coe_finRotate]
      by_cases hlast : u = Fin.last m
      · rw [if_pos hlast]
        have hm1 : (t.1 + r) % (m + 1) = m := by
          have : u.1 = m := congrArg Fin.val hlast; omega
        have hm2 : ((t.1 + r) + 1) % (m + 1) = 0 := by
          rw [← Nat.mod_add_mod, hm1, Nat.mod_self]
        simpa [Nat.add_assoc] using hm2.symm
      · rw [if_neg hlast]
        have hlt : u.1 < m := lt_of_le_of_ne (Nat.le_of_lt_succ u.2)
          (fun he => hlast (Fin.ext he))
        rw [hu] at hlt ⊢
        have h1 : ((t.1 + r) % (m + 1) + 1) % (m + 1) = (t.1 + r) % (m + 1) + 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [← h1, Nat.mod_add_mod, Nat.add_assoc]

lemma sign_finRotate_pow (k l : ℕ) :
    ((Equiv.Perm.sign (finRotate (k + l) ^ k) : ℤ) : ℂ) = (-1 : ℂ) ^ (k * l) := by
  by_cases hkl : k + l = 0
  · have hk : k = 0 := by omega
    subst hk; simp
  · rw [map_pow, sign_finRotate]
    push_cast
    rw [← pow_mul]
    by_cases hk : k = 0
    · subst hk; simp
    · have heven : Even ((k + l - 1) * k + k * l) := by
        rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · refine ⟨(a + a + l - 1) * a + a * l, ?_⟩; ring
        · have : 2 * a + 1 + l - 1 = 2 * a + l := by omega
          rw [this]
          refine ⟨a * (2 * a + 1) + l * (2 * a + 1), ?_⟩; ring
      rcases heven with ⟨m, hm⟩
      have h1 : (-1 : ℂ) ^ ((k + l - 1) * k) * (-1 : ℂ) ^ (k * l) = 1 := by
        rw [← pow_add, hm, ← two_mul, pow_mul]; norm_num
      have h2 : (-1 : ℂ) ^ (k * l) * (-1 : ℂ) ^ (k * l) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℂ) ^ ((k + l - 1) * k)
          = (-1 : ℂ) ^ ((k + l - 1) * k) * ((-1 : ℂ) ^ (k * l) * (-1 : ℂ) ^ (k * l)) := by
              rw [h2, mul_one]
        _ = ((-1 : ℂ) ^ ((k + l - 1) * k) * (-1 : ℂ) ^ (k * l)) * (-1 : ℂ) ^ (k * l) := by ring
        _ = (-1 : ℂ) ^ (k * l) := by rw [h1, one_mul]

lemma matFormWedge_trace_comm {r k l : ℕ} {V : Type u}
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ)
    (v : Fin (k + l) → V) :
    (matFormWedge P Q v).trace =
      (-1 : ℂ) ^ (k * l) *
        (castMatForm (Nat.add_comm l k) (matFormWedge Q P) v).trace := by
  simp only [matFormWedge, castMatForm, zsmul_mat_eq, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul]
  rw [← mul_assoc, mul_comm ((-1 : ℂ) ^ (k * l)), mul_assoc, Nat.mul_comm l.factorial k.factorial]
  congr 1
  rw [Finset.mul_sum]
  let τ : Equiv.Perm (Fin (k + l)) := finRotate (k + l) ^ k
  let ec : Fin (l + k) ≃ Fin (k + l) := finCongr (Nat.add_comm l k)
  refine Fintype.sum_equiv
    ((Equiv.mulRight τ).trans (Equiv.permCongr ec.symm)) _ _ fun σ => ?_
  have hsgn : ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      (-1 : ℂ) ^ (k * l) *
        ((Equiv.Perm.sign (Equiv.permCongr ec.symm (σ * τ)) : ℤ) : ℂ) := by
    rw [Equiv.Perm.sign_permCongr, map_mul, Units.val_mul, Int.cast_mul, sign_finRotate_pow]
    have h2 : (-1 : ℂ) ^ (k * l) * (-1 : ℂ) ^ (k * l) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc ((Equiv.Perm.sign σ : ℤ) : ℂ)
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((-1 : ℂ) ^ (k * l) * (-1 : ℂ) ^ (k * l)) := by
            rw [h2, mul_one]
      _ = _ := by ring
  simp only [Equiv.trans_apply, Equiv.coe_mulRight]
  rw [hsgn, mul_assoc]
  congr 2
  rw [Matrix.trace_mul_comm]
  have hQ : Q (fun j => v (σ (Fin.natAdd k j))) =
      Q (fun i => v (Fin.cast (Nat.add_comm l k)
        ((ec.symm.permCongr (σ * τ)) (Fin.castAdd k i)))) := by
    congr 1; funext j; congr 1; apply Fin.ext
    change (σ (Fin.natAdd k j)).1 = (σ (τ ⟨j.1, by omega⟩)).1
    congr 2; apply Fin.ext
    rw [Fin.val_natAdd, finRotate_pow_apply]
    have hjlt : j.1 + k < k + l := by have := j.2; omega
    rw [Nat.mod_eq_of_lt hjlt, Nat.add_comm]
  have hP : P (fun i => v (σ (Fin.castAdd l i))) =
      P (fun j => v (Fin.cast (Nat.add_comm l k)
        ((ec.symm.permCongr (σ * τ)) (Fin.natAdd l j)))) := by
    congr 1; funext i; congr 1; apply Fin.ext
    change (σ (Fin.castAdd l i)).1 = (σ (τ ⟨l + i.1, by omega⟩)).1
    congr 2; apply Fin.ext
    rw [Fin.val_castAdd, finRotate_pow_apply]
    have : l + i.1 + k = (k + l) + i.1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hQ, hP]

lemma formWedge_comm {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α : DiffForm n M k) (β : DiffForm n M l)
    (x : M) (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge α β).toFun x v =
      (-1 : ℂ) ^ (k * l) *
        (formWedge β α).toFun x (fun i => v (Fin.cast (Nat.add_comm l k) i)) := by
  let P : (Fin k → TangentSpace (𝓡 n) x) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun w => Matrix.of fun _ _ => α.toFun x w
  let Q : (Fin l → TangentSpace (𝓡 n) x) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun w => Matrix.of fun _ _ => β.toFun x w
  have htr := matFormWedge_trace_comm P Q v
  have h11 : ∀ (a b : ℂ),
      ((Matrix.of fun _ _ : Fin 1 => a) * (Matrix.of fun _ _ : Fin 1 => b)).trace = a * b := by
    intro a b; simp [Matrix.trace, Matrix.mul_apply]
  simp only [matFormWedge, castMatForm, zsmul_mat_eq, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul, P, Q, h11] at htr
  simpa only [formWedge_apply, scalarWedgeVal] using htr

lemma formWedge_assoc {n k l m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α : DiffForm n M k) (β : DiffForm n M l) (γ : DiffForm n M m)
    (x : M) (v : Fin (k + l + m) → TangentSpace (𝓡 n) x) :
    (formWedge (formWedge α β) γ).toFun x v =
      (formWedge α (formWedge β γ)).toFun x
        (fun i => v (Fin.cast (Nat.add_assoc k l m).symm i)) := by
  let P : (Fin k → TangentSpace (𝓡 n) x) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun w => Matrix.of fun _ _ => α.toFun x w
  let Q : (Fin l → TangentSpace (𝓡 n) x) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun w => Matrix.of fun _ _ => β.toFun x w
  let R : (Fin m → TangentSpace (𝓡 n) x) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun w => Matrix.of fun _ _ => γ.toFun x w
  have h00 := congrArg (fun M0 : Matrix (Fin 1) (Fin 1) ℂ => M0 0 0) (matFormWedge_assoc P Q R v)
  have hm1 : ∀ (A B : Matrix (Fin 1) (Fin 1) ℂ), (A * B) 0 0 = A 0 0 * B 0 0 := fun A B => by
    simp [Matrix.mul_apply]
  simp only [matFormWedge, castMatForm, zsmul_mat_eq, Matrix.smul_apply, Matrix.sum_apply,
    hm1, smul_eq_mul, P, Q, R, Matrix.of_apply] at h00
  simpa only [formWedge_apply, scalarWedgeVal] using h00

/-- Permutation `cycleInsert j` on `Fin (m + 1)` sending `0` to `j` and `i.succ` to `j.succAbove i`,
with sign `(-1)^j`. It is simply `(Fin.cycleRange j).symm`! -/
def cycleInsert {m : ℕ} (j : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  (Fin.cycleRange j).symm

lemma cycleInsert_zero {m : ℕ} (j : Fin (m + 1)) : cycleInsert j 0 = j :=
  Fin.cycleRange_symm_zero j

lemma cycleInsert_succ {m : ℕ} (j : Fin (m + 1)) (i : Fin m) :
    cycleInsert j i.succ = j.succAbove i :=
  Fin.cycleRange_symm_succ j i

lemma sign_cycleInsert {m : ℕ} (j : Fin (m + 1)) :
    ((Equiv.Perm.sign (cycleInsert j) : ℤ) : ℂ) = (-1 : ℂ) ^ (j : ℕ) := by
  change ((Equiv.Perm.sign (Fin.cycleRange j)⁻¹ : ℤ) : ℂ) = _
  rw [Equiv.Perm.sign_inv, Fin.sign_cycleRange]; push_cast; rfl

lemma sum_perm_succ_split {m : ℕ} (G0 : Equiv.Perm (Fin (m + 1)) → ℂ) :
    (∑ σ : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) * G0 σ) =
      ∑ j : Fin (m + 1), (-1 : ℂ) ^ (j : ℕ) *
        ∑ τ : Equiv.Perm (Fin m), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          G0 (cycleInsert j * Equiv.Perm.decomposeFin.symm (0, τ)) := by
  let eqv : Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun ⟨j, τ⟩ => cycleInsert j * Equiv.Perm.decomposeFin.symm (0, τ)
      invFun := fun σ =>
        (σ 0, (Equiv.Perm.decomposeFin ((cycleInsert (σ 0)).symm * σ)).2)
      left_inv := fun ⟨j, τ⟩ => by
        have h0 : (cycleInsert j * Equiv.Perm.decomposeFin.symm (0, τ)) 0 = j := by
          simp [cycleInsert_zero]
        refine Prod.ext h0 ?_
        dsimp only
        rw [h0]
        have hmul : (cycleInsert j).symm *
            (cycleInsert j * Equiv.Perm.decomposeFin.symm (0, τ)) =
            Equiv.Perm.decomposeFin.symm (0, τ) := by
          ext a; simp [Equiv.Perm.mul_apply]
        rw [hmul, Equiv.apply_symm_apply]
      right_inv := fun σ => by
        have h0 : (Equiv.Perm.decomposeFin ((cycleInsert (σ 0)).symm * σ)).1 = 0 := by
          dsimp only [Equiv.Perm.decomposeFin, Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
          simp [cycleInsert, Fin.cycleRange_self]
        have hdec : Equiv.Perm.decomposeFin ((cycleInsert (σ 0)).symm * σ) =
            (0, (Equiv.Perm.decomposeFin ((cycleInsert (σ 0)).symm * σ)).2) :=
          Prod.ext h0 rfl
        calc cycleInsert (σ 0) *
              Equiv.Perm.decomposeFin.symm
                (0, (Equiv.Perm.decomposeFin ((cycleInsert (σ 0)).symm * σ)).2)
            = cycleInsert (σ 0) * ((cycleInsert (σ 0)).symm * σ) := by
                rw [← hdec, Equiv.symm_apply_apply]
          _ = σ := by ext a; simp [Equiv.Perm.mul_apply] }
  rw [← Fintype.sum_equiv eqv _
    (fun σ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * G0 σ) (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [eqv, Equiv.coe_fn_mk, map_mul, Units.val_mul, Int.cast_mul, sign_cycleInsert,
    Equiv.Perm.decomposeFin.symm_sign, ite_true, one_mul]
  ring

/-- Graded Leibniz rule for exterior derivative of a wedge product. -/
lemma extDeriv_formWedge {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (α : DiffForm n M k) (β : DiffForm n M l) (x : M)
    (v : Fin (k + l + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv (formWedge α β)).toFun x v =
      (formWedge (extDeriv α) β).toFun x
        (fun i => v (Fin.cast (show k + 1 + l = k + l + 1 by omega) i)) +
      (-1 : ℂ) ^ k * (formWedge α (extDeriv β)).toFun x v := by
  rw [extDeriv_apply]
  let e := chartAt (Euc n) x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hex : e x ∈ e.target := e.map_source hx
  let w : Fin (k + l + 1) → Euc n := fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)
  let Fα := chartRepr n α.toFun x
  let Fβ := chartRepr n β.toFun x
  have hFα : DifferentiableAt ℝ Fα (e x) :=
    ((α.smooth x).contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  have hFβ : DifferentiableAt ℝ Fβ (e x) :=
    ((β.smooth x).contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  have hFW : DifferentiableAt ℝ (chartRepr n (formWedge α β).toFun x) (e x) :=
    (((formWedge α β).smooth x).contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  have hterm : ∀ j : Fin (k + l + 1),
      (fderiv ℝ (chartRepr n (formWedge α β).toFun x) (e x) (w j)) (j.removeNth w) =
      (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) *
        ∑ τ : Equiv.Perm (Fin (k + l)), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ((fderiv ℝ Fα (e x) (w j)) (fun i => (j.removeNth w) (τ (Fin.castAdd l i))) *
              Fβ (e x) (fun t => (j.removeNth w) (τ (Fin.natAdd k t))) +
            Fα (e x) (fun i => (j.removeNth w) (τ (Fin.castAdd l i))) *
              (fderiv ℝ Fβ (e x) (w j)) (fun t => (j.removeNth w) (τ (Fin.natAdd k t)))) := by
    intro j
    rw [fderiv_altMap_apply hFW (j.removeNth w)]
    have hfn : (fun u => chartRepr n (formWedge α β).toFun x u (j.removeNth w)) =
        fun u => (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) *
          ∑ τ : Equiv.Perm (Fin (k + l)), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (Fα u (fun i => (j.removeNth w) (τ (Fin.castAdd l i))) *
              Fβ u (fun t => (j.removeNth w) (τ (Fin.natAdd k t)))) :=
      funext fun u => by
        change altWedge (α.toFun _) (β.toFun _)
          (fun i => mfderiv (𝓡 n) (𝓡 n) e.symm u ((j.removeNth w) i)) = _
        rw [altWedge_apply]; rfl
    rw [hfn]
    have hd1 := fun (τ : Equiv.Perm (Fin (k + l))) =>
      (((evalAltCLM n k (fun i => (j.removeNth w) (τ (Fin.castAdd l i)))).hasFDerivAt.comp
          (e x) hFα.hasFDerivAt).mul
        ((evalAltCLM n l (fun t => (j.removeNth w) (τ (Fin.natAdd k t)))).hasFDerivAt.comp
          (e x) hFβ.hasFDerivAt)).const_mul ((Equiv.Perm.sign τ : ℤ) : ℂ)
    have hsum' := (HasFDerivAt.fun_sum (u := Finset.univ) fun τ _ => hd1 τ).const_mul
      (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹)
    exact DFunLike.congr_fun hsum'.fderiv (w j) ▸ by
      simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
        evalAltCLM, ContinuousAlternatingMap.apply_apply, smul_eq_mul, Function.comp_apply]
      congr 1; refine Finset.sum_congr rfl fun τ _ => by ring
  have hevalα : ∀ u' : Fin k → TangentSpace (𝓡 n) x,
      α.toFun x u' = Fα (e x) (fun i => mfderiv (𝓡 n) (𝓡 n) e x (u' i)) := fun u' => by
    change α.toFun x u' = α.toFun (e.symm (e x))
      (fun i => mfderiv (𝓡 n) (𝓡 n) e.symm (e x) (mfderiv (𝓡 n) (𝓡 n) e x (u' i)))
    have hmem : e.symm (e x) = x := e.left_inv hx
    have hinv := mfderiv_chart_symm_comp x x hx
    generalize e.symm (e x) = q at hmem hinv ⊢; subst hmem
    congr 1; funext i
    exact (DFunLike.congr_fun hinv (u' i)).symm
  have hevalβ : ∀ u' : Fin l → TangentSpace (𝓡 n) x,
      β.toFun x u' = Fβ (e x) (fun i => mfderiv (𝓡 n) (𝓡 n) e x (u' i)) := fun u' => by
    change β.toFun x u' = β.toFun (e.symm (e x))
      (fun i => mfderiv (𝓡 n) (𝓡 n) e.symm (e x) (mfderiv (𝓡 n) (𝓡 n) e x (u' i)))
    have hmem : e.symm (e x) = x := e.left_inv hx
    have hinv := mfderiv_chart_symm_comp x x hx
    generalize e.symm (e x) = q at hmem hinv ⊢; subst hmem
    congr 1; funext i
    exact (DFunLike.congr_fun hinv (u' i)).symm
  change ∑ j : Fin (k + l + 1), (-1 : ℂ) ^ (j : ℕ) *
    (fderiv ℝ (chartRepr n (formWedge α β).toFun x) (e x) (w j)) (j.removeNth w) = _
  simp_rw [hterm, ← mul_assoc, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hlf : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  congr 1
  · let hcast : k + 1 + l = k + l + 1 := by omega
    rw [formWedge_apply, scalarWedgeVal]
    simp_rw [extDeriv_apply, hevalβ, extDerivVal, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    let ec : Fin (k + 1 + l) ≃ Fin (k + l + 1) := finCongr hcast
    have ha_eq : ∀ a : Fin (k + 1),
        (∑ σ : Equiv.Perm (Fin (k + 1 + l)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((-1 : ℂ) ^ (a : ℕ) *
              ((fderiv ℝ Fα (e x) (w (Fin.cast hcast (σ (Fin.castAdd l a)))))
                (a.removeNth fun i => w (Fin.cast hcast (σ (Fin.castAdd l i)))) *
              Fβ (e x) (fun t => w (Fin.cast hcast (σ (Fin.natAdd (k + 1) t))))))) =
        ∑ σ : Equiv.Perm (Fin (k + l + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((fderiv ℝ Fα (e x) (w (σ 0)))
              (fun i : Fin k => w (σ (Fin.castAdd l i).succ)) *
              Fβ (e x) (fun t : Fin l => w (σ (Fin.natAdd k t).succ))) := fun a =>
      Fintype.sum_equiv
        ((Equiv.mulRight (blockPermLeft (b := l) (cycleInsert a))).trans (Equiv.permCongr ec))
        _ _ fun σ => by
        simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.Perm.sign_permCongr,
          map_mul, sign_blockPermLeft, Units.val_mul, Int.cast_mul, sign_cycleInsert]
        have hA1 : w (Fin.cast hcast (σ (Fin.castAdd l a))) =
            w (((ec.permCongr (σ * blockPermLeft (b := l) (cycleInsert a)))) 0) :=
          congrArg (fun z => w (Fin.cast hcast (σ z))) (by
            have h0c : Fin.cast hcast.symm (0 : Fin (k + l + 1)) =
                Fin.castAdd l (0 : Fin (k + 1)) :=
              Fin.ext rfl
            change Fin.castAdd l a = blockPermLeft (b := l) (cycleInsert a) (Fin.cast hcast.symm 0)
            rw [h0c, blockPermLeft_castAdd, cycleInsert_zero])
        have hA2 : (a.removeNth fun i => w (Fin.cast hcast (σ (Fin.castAdd l i)))) =
            fun i : Fin k => w (((ec.permCongr (σ * blockPermLeft (b := l) (cycleInsert a))))
              (Fin.castAdd l i).succ) := funext fun i =>
          congrArg (fun z => w (Fin.cast hcast (σ z))) (by
            have hic : Fin.cast hcast.symm (Fin.castAdd l i).succ = Fin.castAdd l i.succ :=
              Fin.ext (by simp)
            change Fin.castAdd l (a.succAbove i) =
              blockPermLeft (b := l) (cycleInsert a) (Fin.cast hcast.symm (Fin.castAdd l i).succ)
            rw [hic, blockPermLeft_castAdd, cycleInsert_succ])
        have hB1 : (fun t => w (Fin.cast hcast (σ (Fin.natAdd (k + 1) t)))) =
            fun t : Fin l => w (((ec.permCongr (σ * blockPermLeft (b := l) (cycleInsert a))))
              (Fin.natAdd k t).succ) := funext fun t =>
          congrArg (fun z => w (Fin.cast hcast (σ z))) (by
            have htc : Fin.cast hcast.symm (Fin.natAdd k t).succ = Fin.natAdd (k + 1) t :=
              Fin.ext (by simp; omega)
            change Fin.natAdd (k + 1) t =
              blockPermLeft (b := l) (cycleInsert a) (Fin.cast hcast.symm (Fin.natAdd k t).succ)
            rw [htc, blockPermLeft_natAdd])
        rw [hA1, hA2, hB1]; ring
    have hpull : (∑ a : Fin (k + 1), ∑ σ : Equiv.Perm (Fin (k + 1 + l)),
        (((k + 1).factorial * l.factorial : ℕ) : ℂ)⁻¹ *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((-1 : ℂ) ^ (a : ℕ) *
              ((fderiv ℝ Fα (e x) (w (Fin.cast hcast (σ (Fin.castAdd l a)))))
                (a.removeNth fun i => w (Fin.cast hcast (σ (Fin.castAdd l i)))) *
              Fβ (e x) (fun t => w (Fin.cast hcast (σ (Fin.natAdd (k + 1) t)))))))) =
        ((((k + 1).factorial * l.factorial : ℕ) : ℂ)⁻¹ * ((k + 1 : ℕ) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin (k + l + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ((fderiv ℝ Fα (e x) (w (σ 0)))
                (fun i : Fin k => w (σ (Fin.castAdd l i).succ)) *
                Fβ (e x) (fun t : Fin l => w (σ (Fin.natAdd k t).succ))) := by
      simp_rw [← Finset.mul_sum, ha_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
    have hpull' : (∑ a : Fin (k + 1), ∑ σ : Equiv.Perm (Fin (k + 1 + l)),
        (((k + 1).factorial * l.factorial : ℕ) : ℂ)⁻¹ *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((-1 : ℂ) ^ (a : ℕ) *
              (fderiv ℝ Fα (e x) (w (Fin.cast hcast (σ (Fin.castAdd l a)))))
                (a.removeNth fun i => w (Fin.cast hcast (σ (Fin.castAdd l i)))) *
              Fβ (e x) (fun t => w (Fin.cast hcast (σ (Fin.natAdd (k + 1) t))))))) =
        ((((k + 1).factorial * l.factorial : ℕ) : ℂ)⁻¹ * ((k + 1 : ℕ) : ℂ)) *
          ∑ σ : Equiv.Perm (Fin (k + l + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ((fderiv ℝ Fα (e x) (w (σ 0)))
                (fun i : Fin k => w (σ (Fin.castAdd l i).succ)) *
                Fβ (e x) (fun t : Fin l => w (σ (Fin.natAdd k t).succ))) := by
      rw [← hpull]; refine Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun σ _ => by ring
    refine Eq.symm (Finset.sum_comm.trans (hpull'.trans ?_))
    symm; rw [sum_perm_succ_split]
    have hcoeff : ((((k + 1).factorial * l.factorial : ℕ) : ℂ)⁻¹ * ((k + 1 : ℕ) : ℂ)) =
        (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) := by
      rw [Nat.factorial_succ]; push_cast
      have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      field_simp [hkf, hlf, hk1]
    rw [hcoeff, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      cycleInsert_zero, cycleInsert_succ, Fin.removeNth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by ring
  · rw [formWedge_apply, scalarWedgeVal]
    simp_rw [extDeriv_apply, hevalα, extDerivVal, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hb_eq : ∀ b : Fin (l + 1),
        (∑ σ : Equiv.Perm (Fin (k + (l + 1))),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (Fα (e x) (fun i => w (σ (Fin.castAdd (l + 1) i))) *
              ((-1 : ℂ) ^ (b : ℕ) *
                (fderiv ℝ Fβ (e x) (w (σ (Fin.natAdd k b))))
                  (b.removeNth fun t => w (σ (Fin.natAdd k t)))))) =
        (-1 : ℂ) ^ k * ∑ σ : Equiv.Perm (Fin (k + l + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (Fα (e x) (fun i : Fin k => w (σ (Fin.castAdd l i).succ)) *
              (fderiv ℝ Fβ (e x) (w (σ 0)))
                (fun t : Fin l => w (σ (Fin.natAdd k t).succ))) := by
      intro b
      let shiftK : Equiv.Perm (Fin (k + (l + 1))) :=
        cycleInsert ⟨k, Nat.lt_add_of_pos_right (Nat.succ_pos l)⟩
      let η : Equiv.Perm (Fin (k + (l + 1))) :=
        blockPermRight (a := k) (cycleInsert b) * shiftK
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight η) _ _ fun σ => ?_
      have hη0 : η 0 = Fin.natAdd k b := by
        simp only [η, shiftK, Equiv.Perm.mul_apply, cycleInsert_zero]
        rw [show (⟨k, by omega⟩ : Fin (k + (l + 1))) = Fin.natAdd k 0 from Fin.ext (by simp),
          blockPermRight_natAdd, cycleInsert_zero]
      have hηL : ∀ i : Fin k, η (Fin.castAdd l i).succ = Fin.castAdd (l + 1) i := fun i => by
        simp only [η, shiftK, Equiv.Perm.mul_apply, cycleInsert_succ]
        have hi : (⟨k, by omega⟩ : Fin (k + (l + 1))).succAbove (Fin.castAdd l i) =
            Fin.castAdd (l + 1) i := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]; rfl
        rw [hi, blockPermRight_castAdd]
      have hηR : ∀ t : Fin l, η (Fin.natAdd k t).succ = Fin.natAdd k (b.succAbove t) := fun t => by
        simp only [η, shiftK, Equiv.Perm.mul_apply, cycleInsert_succ]
        have ht : (⟨k, by omega⟩ : Fin (k + (l + 1))).succAbove (Fin.natAdd k t) =
            Fin.natAdd k t.succ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_iff_val_le_val])]
          exact Fin.ext (by simp; omega)
        rw [ht, blockPermRight_natAdd, cycleInsert_succ]
      have hsgn : ((Equiv.Perm.sign (σ * η) : ℤ) : ℂ) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (b : ℕ) * (-1 : ℂ) ^ k := by
        simp only [η, shiftK, map_mul, sign_blockPermRight, Units.val_mul, Int.cast_mul,
          sign_cycleInsert]
        ring
      have hk2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, hsgn, hη0, hηL, hηR]
      calc ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (Fα (e x) (fun i => w (σ (Fin.castAdd (l + 1) i))) *
              ((-1 : ℂ) ^ (b : ℕ) *
                (fderiv ℝ Fβ (e x) (w (σ (Fin.natAdd k b))))
                  (fun t => w (σ (Fin.natAdd k (b.succAbove t))))))
          = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ (b : ℕ) *
              (Fα (e x) (fun i => w (σ (Fin.castAdd (l + 1) i))) *
                (fderiv ℝ Fβ (e x) (w (σ (Fin.natAdd k b))))
                  (fun t => w (σ (Fin.natAdd k (b.succAbove t)))))) := by
              rw [hk2, one_mul]; ring
        _ = _ := by ring
    have hpullB : (∑ b : Fin (l + 1), ∑ σ : Equiv.Perm (Fin (k + (l + 1))),
        (((k.factorial * (l + 1).factorial : ℕ) : ℂ)⁻¹) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (Fα (e x) (fun i => w (σ (Fin.castAdd (l + 1) i))) *
              ((-1 : ℂ) ^ (b : ℕ) *
                (fderiv ℝ Fβ (e x) (w (σ (Fin.natAdd k b))))
                  (b.removeNth fun t => w (σ (Fin.natAdd k t))))))) =
        ((((k.factorial * (l + 1).factorial : ℕ) : ℂ)⁻¹) * ((l + 1 : ℕ) : ℂ)) *
          ((-1 : ℂ) ^ k * ∑ σ : Equiv.Perm (Fin (k + l + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (Fα (e x) (fun i : Fin k => w (σ (Fin.castAdd l i).succ)) *
                (fderiv ℝ Fβ (e x) (w (σ 0)))
                  (fun t : Fin l => w (σ (Fin.natAdd k t).succ)))) := by
      simp_rw [← Finset.mul_sum, hb_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
    have hrhs_pull : (∑ σ : Equiv.Perm (Fin (k + (l + 1))), ∑ b : Fin (l + 1),
        (-1 : ℂ) ^ k * ((((k.factorial * (l + 1).factorial : ℕ) : ℂ)⁻¹) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (Fα (e x) (fun i => w (σ (Fin.castAdd (l + 1) i))) *
              ((-1 : ℂ) ^ (b : ℕ) *
                (fderiv ℝ Fβ (e x) (w (σ (Fin.natAdd k b))))
                  (b.removeNth fun t => w (σ (Fin.natAdd k t)))))))) =
        (-1 : ℂ) ^ k * ((((k.factorial * (l + 1).factorial : ℕ) : ℂ)⁻¹ * ((l + 1 : ℕ) : ℂ)) *
          ((-1 : ℂ) ^ k * ∑ σ : Equiv.Perm (Fin (k + l + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              (Fα (e x) (fun i : Fin k => w (σ (Fin.castAdd l i).succ)) *
                (fderiv ℝ Fβ (e x) (w (σ 0)))
                  (fun t : Fin l => w (σ (Fin.natAdd k t).succ))))) := by
      rw [← hpullB, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
    refine Eq.symm (hrhs_pull.trans ?_); symm
    rw [sum_perm_succ_split]
    have hcoeff : (((k.factorial * (l + 1).factorial : ℕ) : ℂ)⁻¹ * ((l + 1 : ℕ) : ℂ)) =
        (((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) := by
      rw [Nat.factorial_succ]; push_cast
      have hl1 : (l : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
      field_simp [hkf, hlf, hl1]
    have hk2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hcoeff, show ∀ z : ℂ,
        (-1 : ℂ) ^ k * ((((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) * ((-1 : ℂ) ^ k * z)) =
          ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((((k.factorial * l.factorial : ℕ) : ℂ)⁻¹) * z) from
        fun _ => by ring,
      hk2, one_mul, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      cycleInsert_zero, cycleInsert_succ, Fin.removeNth, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring

lemma extDeriv_funcSmul_dFunc {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (f g : M → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ g)
    (x : M) (v : Fin 2 → TangentSpace (𝓡 n) x) :
    (extDeriv (funcSmulForm f hf (dFunc g hg))).toFun x v =
      (formWedge (dFunc f hf) (dFunc g hg)).toFun x v := by
  have hleib := extDeriv_formWedge (funcToForm f hf) (dFunc g hg) x
    (fun i => v (Fin.cast (Nat.zero_add 2) i))
  have hdd : (formWedge (funcToForm f hf) (extDeriv (dFunc g hg))).toFun x
      (fun i => v (Fin.cast (Nat.zero_add 2) i)) = 0 := by
    rw [formWedge_zero_left, dFunc, extDeriv_extDeriv, mul_zero]
  rw [hdd, mul_zero, add_zero] at hleib
  have h01 : ∀ (k₁ k₂ : ℕ) (h : k₁ = k₂) (η₁ : DiffForm n M k₁) (η₂ : DiffForm n M k₂),
      (∀ y (u : Fin k₂ → TangentSpace (𝓡 n) y),
        η₁.toFun y (fun i => u (Fin.cast h i)) = η₂.toFun y u) →
      ∀ y (u : Fin (k₂ + 1) → TangentSpace (𝓡 n) y),
        (extDeriv η₁).toFun y (fun i => u (Fin.cast (congrArg (· + 1) h) i)) =
          (extDeriv η₂).toFun y u := by
    intro k₁ k₂ h η₁ η₂ he y u; subst h
    have : η₁ = η₂ := diffForm_ext fun z w => he z w
    rw [this]; rfl
  have hlhs := h01 (0 + 1) 1 (Nat.zero_add 1) (formWedge (funcToForm f hf) (dFunc g hg))
    (funcSmulForm f hf (dFunc g hg))
    (fun y u => by
      rw [formWedge_zero_left]
      change f y * (dFunc g hg).toFun y (fun j => u (Fin.cast (Nat.zero_add 1) (Fin.natAdd 0 j))) =
        f y * (dFunc g hg).toFun y u
      congr 2; funext j; congr 1; ext; simp) x v
  rw [← hlhs, hleib]
  congr 1

end ExteriorAlgebra

/-! ## Section 2: Matrix forms, equivariant Chern-Simons transgression, and direct sums -/

section ChernSimonsAndDirectSum

open OMA.S_mo_343952

noncomputable def castForm {n k₁ k₂ : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (h : k₁ = k₂) (α : DiffForm n M k₁) : DiffForm n M k₂ :=
  h ▸ α

lemma castForm_apply {n k₁ k₂ : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (h : k₁ = k₂) (α : DiffForm n M k₁) (x : M)
    (v : Fin k₂ → TangentSpace (𝓡 n) x) :
    (castForm h α).toFun x v = α.toFun x (fun i => v (Fin.cast h i)) := by
  subst h; rfl

lemma extDeriv_castForm {n k₁ k₂ : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (h : k₁ = k₂) (α : DiffForm n M k₁) (x : M)
    (v : Fin (k₂ + 1) → TangentSpace (𝓡 n) x) :
    (extDeriv (castForm h α)).toFun x v =
      (extDeriv α).toFun x (fun i => v (Fin.cast (congrArg (· + 1) h) i)) := by
  subst h; rfl

lemma formWedge_congr {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {α₁ α₂ : DiffForm n M k} {β₁ β₂ : DiffForm n M l} {x : M}
    (hα : ∀ u, α₁.toFun x u = α₂.toFun x u) (hβ : ∀ u, β₁.toFun x u = β₂.toFun x u)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge α₁ β₁).toFun x v = (formWedge α₂ β₂).toFun x v := by
  simp only [formWedge_apply, scalarWedgeVal]
  congr 1; refine Finset.sum_congr rfl fun _ _ => by rw [hα, hβ]

lemma formWedge_add_left {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α₁ α₂ : DiffForm n M k) (β : DiffForm n M l) (x : M)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge (α₁ + α₂) β).toFun x v =
      (formWedge α₁ β).toFun x v + (formWedge α₂ β).toFun x v := by
  simp only [formWedge_apply, scalarWedgeVal, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun _ _ => by
    change _ * ((α₁.toFun x _ + α₂.toFun x _) * _) = _; ring

lemma formWedge_add_right {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α : DiffForm n M k) (β₁ β₂ : DiffForm n M l) (x : M)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge α (β₁ + β₂)).toFun x v =
      (formWedge α β₁).toFun x v + (formWedge α β₂).toFun x v := by
  simp only [formWedge_apply, scalarWedgeVal, ← mul_add, ← Finset.sum_add_distrib]
  rfl

lemma formWedge_smul_left {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (c : ℂ) (α : DiffForm n M k) (β : DiffForm n M l) (x : M)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge (c • α) β).toFun x v = c * (formWedge α β).toFun x v := by
  simp only [formWedge_apply, scalarWedgeVal]
  rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
  have hc : (c • α).toFun x (fun i => v (σ (Fin.castAdd l i))) =
      c * α.toFun x (fun i => v (σ (Fin.castAdd l i))) := rfl
  rw [hc]; ring

lemma formWedge_smul_right {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (c : ℂ) (α : DiffForm n M k) (β : DiffForm n M l) (x : M)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge α (c • β)).toFun x v = c * (formWedge α β).toFun x v := by
  simp only [formWedge_apply, scalarWedgeVal]
  rw [← mul_assoc, mul_comm c, mul_assoc]; congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
  have hc : (c • β).toFun x (fun j => v (σ (Fin.natAdd k j))) =
      c * β.toFun x (fun j => v (σ (Fin.natAdd k j))) := rfl
  rw [hc]; ring

lemma formWedge_zero_form_left {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (β : DiffForm n M l) (x : M)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge (0 : DiffForm n M k) β).toFun x v = 0 := by
  rw [formWedge_apply]; dsimp only [scalarWedgeVal]
  have hz : (∑ σ : Equiv.Perm (Fin (k + l)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((0 : DiffForm n M k).toFun x (fun i => v (σ (Fin.castAdd l i))) *
        β.toFun x (fun j => v (σ (Fin.natAdd k j))))) = 0 :=
    Finset.sum_eq_zero fun σ _ => by
      have h0 : (0 : DiffForm n M k).toFun x (fun i => v (σ (Fin.castAdd l i))) = 0 := rfl
      rw [h0, zero_mul, mul_zero]
  rw [hz, mul_zero]

lemma formWedge_zero_form_right {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (α : DiffForm n M k) (x : M)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge α (0 : DiffForm n M l)).toFun x v = 0 := by
  rw [formWedge_apply]; dsimp only [scalarWedgeVal]
  have hz : (∑ σ : Equiv.Perm (Fin (k + l)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (α.toFun x (fun i => v (σ (Fin.castAdd l i))) *
        (0 : DiffForm n M l).toFun x (fun j => v (σ (Fin.natAdd k j))))) = 0 :=
    Finset.sum_eq_zero fun σ _ => by
      have h0 : (0 : DiffForm n M l).toFun x (fun j => v (σ (Fin.natAdd k j))) = 0 := rfl
      rw [h0, mul_zero, mul_zero]
  rw [hz, mul_zero]

lemma formWedge_sum_left {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {ι : Type*} (s : Finset ι) (f : ι → DiffForm n M k)
    (β : DiffForm n M l) (x : M) (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge (∑ i ∈ s, f i) β).toFun x v =
      ∑ i ∈ s, (formWedge (f i) β).toFun x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formWedge_zero_form_left]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, formWedge_add_left, ih]

lemma formWedge_sum_right {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {ι : Type*} (s : Finset ι) (α : DiffForm n M k)
    (f : ι → DiffForm n M l) (x : M) (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge α (∑ i ∈ s, f i)).toFun x v =
      ∑ i ∈ s, (formWedge α (f i)).toFun x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [formWedge_zero_form_right]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, formWedge_add_right, ih]

abbrev MatForm (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] (r k : ℕ) :=
  Matrix (Fin r) (Fin r) (DiffForm n M k)

noncomputable def evalMatForm {n r k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (P : MatForm n M r k) (x : M)
    (v : Fin k → TangentSpace (𝓡 n) x) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b => (P a b).toFun x v

noncomputable def matExtDeriv {n r k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (P : MatForm n M r k) : MatForm n M r (k + 1) :=
  Matrix.of fun a b => extDeriv (P a b)

noncomputable def matWedge {n r k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (P : MatForm n M r k) (Q : MatForm n M r l) :
    MatForm n M r (k + l) :=
  Matrix.of fun a b => ∑ c : Fin r, formWedge (P a c) (Q c b)

noncomputable def matScale {n r k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (c : ℂ) (P : MatForm n M r k) : MatForm n M r k :=
  Matrix.of fun a b => c • P a b

lemma evalMatForm_matWedge {n r k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (P : MatForm n M r k) (Q : MatForm n M r l) (x : M)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    evalMatForm (matWedge P Q) x v =
      matFormWedge (evalMatForm P x) (evalMatForm Q x) v := by
  ext a b
  simp only [evalMatForm, matWedge, Matrix.of_apply, sum_toFun_apply, formWedge_apply,
    scalarWedgeVal, matFormWedge, zsmul_mat_eq, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

lemma evalMatForm_matWedge_1_1 {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (A B : MatForm n M r 1) (x : M)
    (v : Fin 2 → TangentSpace (𝓡 n) x) :
    evalMatForm (matWedge A B) x v =
      evalConnForm n A x (v 0) * evalConnForm n B x (v 1) -
        evalConnForm n A x (v 1) * evalConnForm n B x (v 0) := by
  ext a b
  simp only [evalMatForm, matWedge, Matrix.of_apply, sum_toFun_apply, formWedge_1_1,
    Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, evalConnForm]

noncomputable def curvForm {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) : MatForm n M r 2 :=
  matExtDeriv A + matWedge A A

lemma evalMatForm_curvForm {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) (x : M) (v : Fin 2 → TangentSpace (𝓡 n) x) :
    evalMatForm (curvForm A) x v = curvatureVal n A x v := by
  have h1 : evalMatForm (curvForm A) x v =
      evalMatForm (matExtDeriv A) x v + evalMatForm (matWedge A A) x v := by ext a b; rfl
  rw [h1, evalMatForm_matWedge_1_1]; dsimp only [curvatureVal]
  congr 1; ext a b; exact extDeriv_apply (A a b) x v

lemma matFormWedge_congr {r k l : ℕ} {V : Type u}
    {P₁ P₂ : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ}
    {Q₁ Q₂ : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ}
    (hP : ∀ u, P₁ u = P₂ u) (hQ : ∀ u, Q₁ u = Q₂ u) (v : Fin (k + l) → V) :
    matFormWedge P₁ Q₁ v = matFormWedge P₂ Q₂ v := by
  simp only [matFormWedge, hP, hQ]

lemma matFormWedge_add_left {r k l : ℕ} {V : Type u}
    (P₁ P₂ : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    matFormWedge (fun u => P₁ u + P₂ u) Q v =
      matFormWedge P₁ Q v + matFormWedge P₂ Q v := by
  simp only [matFormWedge, Matrix.add_mul, smul_add, Finset.sum_add_distrib]

lemma matFormWedge_add_right {r k l : ℕ} {V : Type u}
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q₁ Q₂ : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    matFormWedge P (fun u => Q₁ u + Q₂ u) v =
      matFormWedge P Q₁ v + matFormWedge P Q₂ v := by
  simp only [matFormWedge, Matrix.mul_add, smul_add, Finset.sum_add_distrib]

lemma matFormWedge_sub_left {r k l : ℕ} {V : Type u}
    (P₁ P₂ : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    matFormWedge (fun u => P₁ u - P₂ u) Q v =
      matFormWedge P₁ Q v - matFormWedge P₂ Q v := by
  simp only [matFormWedge, Matrix.sub_mul, smul_sub, Finset.sum_sub_distrib]

lemma matFormWedge_sub_right {r k l : ℕ} {V : Type u}
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q₁ Q₂ : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    matFormWedge P (fun u => Q₁ u - Q₂ u) v =
      matFormWedge P Q₁ v - matFormWedge P Q₂ v := by
  simp only [matFormWedge, Matrix.mul_sub, smul_sub, Finset.sum_sub_distrib]

lemma matFormWedge_smul_left {r k l : ℕ} {V : Type u} (c : ℂ)
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    matFormWedge (fun u => c • P u) Q v = c • matFormWedge P Q v := by
  simp only [matFormWedge, zsmul_mat_eq, Matrix.smul_mul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => by congr 1; ring

lemma matFormWedge_smul_right {r k l : ℕ} {V : Type u} (c : ℂ)
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    matFormWedge P (fun u => c • Q u) v = c • matFormWedge P Q v := by
  simp only [matFormWedge, zsmul_mat_eq, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => by congr 1; ring

lemma matFormWedge_zero_left {r k l : ℕ} {V : Type u}
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    matFormWedge (fun _ : Fin k → V => (0 : Matrix (Fin r) (Fin r) ℂ)) Q v = 0 := by
  simp [matFormWedge]

lemma matFormWedge_cast_left {r k₁ k₂ l : ℕ} {V : Type u} (hk : k₁ = k₂)
    (R : (Fin k₁ → V) → Matrix (Fin r) (Fin r) ℂ)
    (S : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (w : Fin (k₂ + l) → V) :
    matFormWedge (fun u => R (fun i => u (Fin.cast hk i))) S w =
      matFormWedge R S (fun i => w (Fin.cast (congrArg (· + l) hk) i)) := by
  subst hk; rfl

lemma matFormWedge_cast_right {r k l₁ l₂ : ℕ} {V : Type u} (hl : l₁ = l₂)
    (R : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (S : (Fin l₁ → V) → Matrix (Fin r) (Fin r) ℂ) (w : Fin (k + l₂) → V) :
    matFormWedge R (fun u => S (fun i => u (Fin.cast hl i))) w =
      matFormWedge R S (fun i => w (Fin.cast (congrArg (k + ·) hl) i)) := by
  subst hl; rfl

lemma matFormWedge_conj {r k l : ℕ} {V : Type u}
    (U Uinv : Matrix (Fin r) (Fin r) ℂ) (hUU : Uinv * U = 1)
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    matFormWedge (fun u => U * P u * Uinv) (fun u => U * Q u * Uinv) v =
      U * matFormWedge P Q v * Uinv := by
  simp only [matFormWedge, zsmul_mat_eq, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun _ _ => ?_
  congr 1
  have hmul : ∀ X Y : Matrix (Fin r) (Fin r) ℂ,
      U * X * Uinv * (U * Y * Uinv) = U * (X * Y) * Uinv := fun X Y => by
    calc U * X * Uinv * (U * Y * Uinv)
        = U * X * (Uinv * U) * Y * Uinv := by simp only [Matrix.mul_assoc]
      _ = U * (X * Y) * Uinv := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  exact hmul _ _

lemma matFormWedge_mul_left {r k l : ℕ} {V : Type u}
    (C : Matrix (Fin r) (Fin r) ℂ)
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ) (v : Fin (k + l) → V) :
    C * matFormWedge P Q v = matFormWedge (fun u => C * P u) Q v := by
  simp only [matFormWedge, zsmul_mat_eq, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_assoc]

lemma matFormWedge_one_left {r l : ℕ} {V : Type u}
    (Q : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ)
    (hQ : ∀ (u : Fin l → V) (σ : Equiv.Perm (Fin l)),
      Q (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • Q u)
    (v : Fin (0 + l) → V) :
    matFormWedge (fun _ : Fin 0 → V => (1 : Matrix (Fin r) (Fin r) ℂ)) Q v =
      Q (fun j => v (Fin.natAdd 0 j)) := by
  simp only [matFormWedge, zsmul_mat_eq, Matrix.one_mul]
  let ec : Fin l ≃ Fin (0 + l) := finCongr (Nat.zero_add l).symm
  have hterm : ∀ σ : Equiv.Perm (Fin (0 + l)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • Q (fun j => v (σ (Fin.natAdd 0 j))) =
        Q (fun j => v (Fin.natAdd 0 j)) := fun σ => by
    let σ' : Equiv.Perm (Fin l) := ec.symm.permCongr σ
    have hfn : (fun j => v (σ (Fin.natAdd 0 j))) = (fun j => v (Fin.natAdd 0 j)) ∘ σ' := by
      funext j; congr 1; apply Fin.ext; simp [σ', ec, Equiv.permCongr_apply]
    rw [hfn, hQ _ σ', Equiv.Perm.sign_permCongr, smul_smul]
    have hs2 : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs2, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.zero_add, Nat.factorial_zero, one_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hlf : ((l.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [inv_mul_cancel₀ hlf, one_smul]

lemma matFormWedge_one_right {r k : ℕ} {V : Type u}
    (P : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (hP : ∀ (u : Fin k → V) (σ : Equiv.Perm (Fin k)),
      P (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • P u)
    (v : Fin (k + 0) → V) :
    matFormWedge P (fun _ : Fin 0 → V => (1 : Matrix (Fin r) (Fin r) ℂ)) v =
      P (fun i => v (Fin.castAdd 0 i)) := by
  simp only [matFormWedge, zsmul_mat_eq, Matrix.mul_one]
  have hterm : ∀ σ : Equiv.Perm (Fin (k + 0)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • P (fun i => v (σ (Fin.castAdd 0 i))) =
        P (fun i => v (Fin.castAdd 0 i)) := fun σ => by
    rw [show (fun i => v (σ (Fin.castAdd 0 i))) = (fun i => v (Fin.castAdd 0 i)) ∘ σ from rfl,
      hP _ σ, smul_smul]
    have hs2 : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs2, one_smul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_zero, mul_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hkf : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [Nat.add_zero, inv_mul_cancel₀ hkf, one_smul]

lemma evalMatForm_perm {n r k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (P : MatForm n M r k) (x : M)
    (u : Fin k → TangentSpace (𝓡 n) x) (σ : Equiv.Perm (Fin k)) :
    evalMatForm P x (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) • evalMatForm P x u := by
  ext a b
  have hp : (P a b).toFun x (u ∘ σ) = Equiv.Perm.sign σ • (P a b).toFun x u :=
    ((P a b).toFun x).toAlternatingMap.map_perm u σ
  change (P a b).toFun x (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (P a b).toFun x u
  rw [hp, Units.smul_def, zsmul_eq_mul]

lemma evalMatForm_matExtDeriv_matWedge {n r k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (P : MatForm n M r k) (Q : MatForm n M r l) (x : M)
    (v : Fin (k + l + 1) → TangentSpace (𝓡 n) x) :
    evalMatForm (matExtDeriv (matWedge P Q)) x v =
      evalMatForm (matWedge (matExtDeriv P) Q) x
        (fun i => v (Fin.cast (show k + 1 + l = k + l + 1 by omega) i)) +
      (-1 : ℂ) ^ k • evalMatForm (matWedge P (matExtDeriv Q)) x
        (fun i => v (Fin.cast (Nat.add_assoc k l 1) i)) := by
  ext a b
  simp only [evalMatForm, matExtDeriv, matWedge, Matrix.of_apply, extDeriv_sum,
    extDeriv_formWedge, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.add_apply,
    Matrix.smul_apply, sum_toFun_apply, smul_eq_mul]; rfl

lemma bianchi_identity {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) (x : M) (v : Fin 3 → TangentSpace (𝓡 n) x) :
    evalMatForm (matExtDeriv (curvForm A)) x v =
      evalMatForm (matWedge (curvForm A) A) x v -
        evalMatForm (matWedge A (curvForm A)) x v := by
  have hdcurv : evalMatForm (matExtDeriv (curvForm A)) x v =
      evalMatForm (matExtDeriv (matWedge A A)) x v := by
    ext a b
    change (extDeriv (extDeriv (A a b) + (matWedge A A) a b)).toFun x v = _
    rw [extDeriv_add, extDeriv_extDeriv, zero_add]; rfl
  rw [hdcurv, evalMatForm_matExtDeriv_matWedge, pow_one, neg_one_smul, ← sub_eq_add_neg]
  have hsplit : evalMatForm (curvForm A) x =
      fun u => evalMatForm (matExtDeriv A) x u + evalMatForm (matWedge A A) x u := by
    funext u; ext a b; rfl
  have hL : evalMatForm (matWedge (curvForm A) A) x v =
      evalMatForm (matWedge (matExtDeriv A) A) x v +
        matFormWedge (matFormWedge (evalMatForm A x) (evalMatForm A x)) (evalMatForm A x) v := by
    have h1 := evalMatForm_matWedge (curvForm A) A x v
    have h2 := matFormWedge_congr (fun u => congrFun hsplit u)
      (Q₁ := evalMatForm A x) (fun _ => rfl) v
    have h3 := matFormWedge_add_left (evalMatForm (matExtDeriv A) x)
      (evalMatForm (matWedge A A) x) (evalMatForm A x) v
    have h4 := (evalMatForm_matWedge (matExtDeriv A) A x v).symm
    have h5 := matFormWedge_congr (fun u => evalMatForm_matWedge A A x u)
      (Q₁ := evalMatForm A x) (fun _ => rfl) v
    exact h1.trans (h2.trans (h3.trans (congrArg₂ (· + ·) h4 h5)))
  have hR : evalMatForm (matWedge A (curvForm A)) x v =
      evalMatForm (matWedge A (matExtDeriv A)) x v +
        matFormWedge (evalMatForm A x) (matFormWedge (evalMatForm A x) (evalMatForm A x)) v := by
    have h1 := evalMatForm_matWedge A (curvForm A) x v
    have h2 := matFormWedge_congr (P₁ := evalMatForm A x) (fun _ => rfl)
      (fun u => congrFun hsplit u) v
    have h3 := matFormWedge_add_right (evalMatForm A x)
      (evalMatForm (matExtDeriv A) x) (evalMatForm (matWedge A A) x) v
    have h4 := (evalMatForm_matWedge A (matExtDeriv A) x v).symm
    have h5 := matFormWedge_congr (P₁ := evalMatForm A x) (fun _ => rfl)
      (fun u => evalMatForm_matWedge A A x u) v
    exact h1.trans (h2.trans (h3.trans (congrArg₂ (· + ·) h4 h5)))
  have hassoc : matFormWedge (matFormWedge (evalMatForm A x) (evalMatForm A x))
      (evalMatForm A x) v =
      matFormWedge (evalMatForm A x) (matFormWedge (evalMatForm A x) (evalMatForm A x)) v :=
    matFormWedge_assoc (evalMatForm A x) (evalMatForm A x) (evalMatForm A x) v
  rw [hL, hR, hassoc]
  have hc1 : evalMatForm (matWedge (matExtDeriv A) A) x
      (fun i : Fin 3 => v (Fin.cast (show 1 + 1 + 1 = 1 + 1 + 1 by omega) i)) =
      evalMatForm (matWedge (matExtDeriv A) A) x v := rfl
  have hc2 : evalMatForm (matWedge A (matExtDeriv A)) x
      (fun i : Fin 3 => v (Fin.cast (Nat.add_assoc 1 1 1) i)) =
      evalMatForm (matWedge A (matExtDeriv A)) x v := rfl
  rw [hc1, hc2]; abel

noncomputable def matIdForm (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] (r : ℕ) : MatForm n M r 0 :=
  Matrix.of fun a b => if a = b then funcToForm (fun _ => 1) contMDiff_const else 0

lemma evalMatForm_matIdForm {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] (x : M)
    (v : Fin 0 → TangentSpace (𝓡 n) x) :
    evalMatForm (matIdForm n M r) x v = 1 := by
  ext a b; dsimp only [evalMatForm, matIdForm, Matrix.of_apply]
  by_cases h : a = b
  · simp only [Matrix.one_apply, if_pos h]; rfl
  · simp only [Matrix.one_apply, if_neg h]; rfl

noncomputable def curvPowForm {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] (A : MatForm n M r 1) :
    ∀ p : ℕ, MatForm n M r (2 * p)
  | 0 => matIdForm n M r
  | p + 1 => matWedge (curvPowForm A p) (curvForm A)

lemma evalMatForm_curvPowForm {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) (p : ℕ) (x : M) (v : Fin (2 * p) → TangentSpace (𝓡 n) x) :
    evalMatForm (curvPowForm A p) x v = curvatureWedgePow n A x p v := by
  induction p with
  | zero => exact evalMatForm_matIdForm x v
  | succ p ih =>
    rw [curvPowForm, evalMatForm_matWedge, curvatureWedgePow]
    exact matFormWedge_congr (fun u => ih u) (fun u => evalMatForm_curvForm A x u) v

lemma curvPowForm_split {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) (a : ℕ) :
    ∀ (b : ℕ) (x : M) (v : Fin (2 * a + 2 * b) → TangentSpace (𝓡 n) x),
      matFormWedge (evalMatForm (curvPowForm A a) x) (evalMatForm (curvPowForm A b) x) v =
        evalMatForm (curvPowForm A (a + b)) x
          (fun i => v (Fin.cast (Nat.mul_add 2 a b) i))
  | 0, x, v =>
    ((matFormWedge_congr (fun _ => rfl) (fun u => evalMatForm_matIdForm x u) v).trans
      (matFormWedge_one_right _ (evalMatForm_perm _ x) v)).trans
      (congrArg (evalMatForm (curvPowForm A a) x) (funext fun _ => rfl))
  | b + 1, x, v => by
    dsimp only [curvPowForm]
    rw [matFormWedge_congr (fun _ => rfl)
      (fun u => evalMatForm_matWedge (curvPowForm A b) (curvForm A) x u)]
    have h1 := (matFormWedge_assoc (evalMatForm (curvPowForm A a) x)
      (evalMatForm (curvPowForm A b) x) (evalMatForm (curvForm A) x)
      (fun i => v (Fin.cast (Nat.add_assoc (2 * a) (2 * b) 2) i))).symm
    have h0 : matFormWedge (evalMatForm (curvPowForm A a) x)
        (matFormWedge (evalMatForm (curvPowForm A b) x) (evalMatForm (curvForm A) x)) v =
        castMatForm (Nat.add_assoc (2 * a) (2 * b) 2).symm
          (matFormWedge (evalMatForm (curvPowForm A a) x)
            (matFormWedge (evalMatForm (curvPowForm A b) x) (evalMatForm (curvForm A) x)))
          (fun i => v (Fin.cast (Nat.add_assoc (2 * a) (2 * b) 2) i)) :=
      congrArg (matFormWedge _ _) (funext fun _ => rfl)
    rw [h0, h1, matFormWedge_congr (fun u => curvPowForm_split A a b x u) (fun _ => rfl),
      matFormWedge_cast_left]
    refine (congrArg (matFormWedge _ _) (funext fun _ => rfl)).trans ?_
    exact (evalMatForm_matWedge (curvPowForm A (a + b)) (curvForm A) x _).symm

lemma bianchi_pow {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) (m : ℕ) (x : M)
    (v : Fin (2 * m + 1) → TangentSpace (𝓡 n) x) :
    evalMatForm (matExtDeriv (curvPowForm A m)) x v =
      matFormWedge (evalMatForm (curvPowForm A m) x) (evalMatForm A x) v -
      matFormWedge (evalMatForm A x) (evalMatForm (curvPowForm A m) x)
        (fun i => v (Fin.cast (Nat.add_comm 1 (2 * m)) i)) := by
  induction m with
  | zero =>
    have hd0 : evalMatForm (matExtDeriv (curvPowForm A 0)) x v = 0 := by
      ext a b
      by_cases h : a = b
      · simp only [evalMatForm, matExtDeriv, curvPowForm, matIdForm, Matrix.of_apply, if_pos h]
        change (dFunc (fun _ : M => (1 : ℂ)) contMDiff_const).toFun x v = 0
        rw [dFunc_apply, mfderiv_const]; rfl
      · simp only [evalMatForm, matExtDeriv, curvPowForm, matIdForm, Matrix.of_apply, if_neg h,
          extDeriv_zero, Matrix.zero_apply]
    rw [hd0]; dsimp only [curvPowForm]
    rw [matFormWedge_congr (fun u => evalMatForm_matIdForm x u) (fun _ => rfl),
      matFormWedge_one_left _ (evalMatForm_perm A x),
      matFormWedge_congr (fun _ => rfl) (fun u => evalMatForm_matIdForm x u),
      matFormWedge_one_right _ (evalMatForm_perm A x),
      show (fun i : Fin 1 => v (Fin.cast (Nat.add_comm 1 0) (Fin.castAdd 0 i))) =
        (fun j : Fin 1 => v (Fin.natAdd 0 j)) from funext fun i =>
          congrArg v (Fin.ext (by simp)), sub_self]
  | succ m ih =>
    have hstep0 := evalMatForm_matExtDeriv_matWedge (curvPowForm A m) (curvForm A) x v
    have hpow : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_smul] at hstep0
    change evalMatForm (matExtDeriv (matWedge (curvPowForm A m) (curvForm A))) x v = _
    rw [hstep0]
    let Pm := evalMatForm (curvPowForm A m) x
    let Om := evalMatForm (curvForm A) x
    let Am := evalMatForm A x
    rw [evalMatForm_matWedge, evalMatForm_matWedge]
    rw [matFormWedge_congr (fun u => ih u) (fun _ => rfl), matFormWedge_sub_left,
      matFormWedge_congr (fun _ => rfl) (fun u => bianchi_identity A x u), matFormWedge_sub_right,
      matFormWedge_congr (fun _ => rfl) (fun u => evalMatForm_matWedge (curvForm A) A x u),
      matFormWedge_congr (fun _ => rfl) (fun u => evalMatForm_matWedge A (curvForm A) x u)]
    have hmid : matFormWedge (matFormWedge Pm Am) Om
        (fun i => v (Fin.cast (show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega) i)) =
        matFormWedge Pm (matFormWedge Am Om)
          (fun i => v (Fin.cast (Nat.add_assoc (2 * m) 2 1) i)) := by
      rw [matFormWedge_assoc]; rfl
    have htop : matFormWedge Pm (matFormWedge Om Am)
        (fun i => v (Fin.cast (Nat.add_assoc (2 * m) 2 1) i)) =
        matFormWedge (matFormWedge Pm Om) Am v :=
      (matFormWedge_assoc Pm Om Am v).symm
    have hbot : matFormWedge (fun u => matFormWedge Am Pm
        (fun i => u (Fin.cast (Nat.add_comm 1 (2 * m)) i))) Om
        (fun i => v (Fin.cast (show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega) i)) =
        matFormWedge Am (matFormWedge Pm Om)
          (fun i => v (Fin.cast (Nat.add_comm 1 (2 * (m + 1))) i)) := by
      rw [matFormWedge_cast_left, matFormWedge_assoc]; rfl
    rw [hmid, htop, hbot,
      matFormWedge_congr (fun u => (evalMatForm_matWedge _ _ x u).symm) (fun _ => rfl),
      matFormWedge_congr (fun _ => rfl) (fun u => (evalMatForm_matWedge _ _ x u).symm)]
    have hP1 : evalMatForm (curvPowForm A (m + 1)) x = matFormWedge Pm Om :=
      funext fun u => evalMatForm_matWedge (curvPowForm A m) (curvForm A) x u
    have hP1' : (fun u => evalMatForm (matWedge (curvPowForm A m) (curvForm A)) x u) =
        matFormWedge Pm Om := hP1
    rw [hP1, hP1']; dsimp only [Am]
    set X1 : Matrix (Fin r) (Fin r) ℂ := matFormWedge (matFormWedge Pm Om) (evalMatForm A x) v
    set X2 : Matrix (Fin r) (Fin r) ℂ :=
      matFormWedge (evalMatForm A x) (matFormWedge Pm Om)
        (fun i => v (Fin.cast (Nat.add_comm 1 (2 * (m + 1))) i))
    set X3 : Matrix (Fin r) (Fin r) ℂ :=
      matFormWedge Pm (fun u => evalMatForm (matWedge A (curvForm A)) x u)
        (fun i => v (Fin.cast (Nat.add_assoc (2 * m) 2 1) i))
    exact (sub_add_sub_cancel' X3 X2 X1).trans (by abel)

lemma extDeriv_csSlice {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (C : Matrix (Fin r) (Fin r) ℂ) (A : MatForm n M r 1) (t : ℂ) (m : ℕ) (x : M)
    (v : Fin (2 * (m + 1)) → TangentSpace (𝓡 n) x)
    (hCA : ∀ i, C * evalConnForm n A x (v i) = evalConnForm n A x (v i) * C) :
    (C * evalMatForm (matExtDeriv (matWedge A (curvPowForm (matScale t A) m))) x
      (fun i => v (Fin.cast (show 1 + 2 * m + 1 = 2 * (m + 1) by omega) i))).trace =
    (C * matFormWedge
      (fun u => evalMatForm (matExtDeriv A) x u + (2 * t) • evalMatForm (matWedge A A) x u)
      (evalMatForm (curvPowForm (matScale t A) m) x)
      (fun i => v (Fin.cast (show 2 + 2 * m = 2 * (m + 1) by omega) i))).trace := by
  let At := matScale t A
  let w : Fin (1 + 2 * m + 1) → TangentSpace (𝓡 n) x :=
    fun i => v (Fin.cast (show 1 + 2 * m + 1 = 2 * (m + 1) by omega) i)
  let w2 : Fin (2 + 2 * m) → TangentSpace (𝓡 n) x :=
    fun i => v (Fin.cast (show 2 + 2 * m = 2 * (m + 1) by omega) i)
  have hAt : ∀ u, evalMatForm At x u = t • evalMatForm A x u := fun _ => by ext a b; rfl
  rw [evalMatForm_matExtDeriv_matWedge]
  simp only [pow_one, neg_one_smul, ← sub_eq_add_neg, Matrix.mul_sub, Matrix.trace_sub,
    evalMatForm_matWedge]
  rw [matFormWedge_congr (fun _ => rfl) (fun u => bianchi_pow At m x u),
    matFormWedge_sub_right, Matrix.mul_sub, Matrix.trace_sub]
  have hterm3 : matFormWedge (evalMatForm A x)
      (fun u => matFormWedge (evalMatForm At x) (evalMatForm (curvPowForm At m) x)
        (fun i => u (Fin.cast (Nat.add_comm 1 (2 * m)) i)))
      (fun i => w (Fin.cast (Nat.add_assoc 1 (2 * m) 1) i)) =
      t • matFormWedge (evalMatForm (matWedge A A) x) (evalMatForm (curvPowForm At m) x) w2 := by
    rw [matFormWedge_cast_right]
    have hass := (matFormWedge_assoc (evalMatForm A x) (evalMatForm At x)
      (evalMatForm (curvPowForm At m) x) w2).symm
    refine (congrArg (matFormWedge _ _) (funext fun _ => rfl)).trans (hass.trans ?_)
    have hAA : ∀ u : Fin 2 → TangentSpace (𝓡 n) x,
        matFormWedge (evalMatForm A x) (evalMatForm At x) u =
          t • evalMatForm (matWedge A A) x u := fun u => by
      rw [matFormWedge_congr (fun _ => rfl) hAt, matFormWedge_smul_right, evalMatForm_matWedge]
    rw [matFormWedge_congr hAA (fun _ => rfl), matFormWedge_smul_left]
  have hterm2 : (C * matFormWedge (evalMatForm A x)
      (matFormWedge (evalMatForm (curvPowForm At m) x) (evalMatForm At x))
      (fun i => w (Fin.cast (Nat.add_assoc 1 (2 * m) 1) i))).trace =
      -(t * (C * matFormWedge (evalMatForm (matWedge A A) x)
        (evalMatForm (curvPowForm At m) x) w2).trace) := by
    have hass := (matFormWedge_assoc (evalMatForm A x) (evalMatForm (curvPowForm At m) x)
      (evalMatForm At x) w).symm
    refine (congrArg (fun M0 => (C * M0).trace)
      (congrArg (matFormWedge (evalMatForm A x)
        (matFormWedge (evalMatForm (curvPowForm At m) x) (evalMatForm At x)))
        (funext fun _ => rfl))).trans ?_
    dsimp only [castMatForm] at hass
    rw [hass,
      matFormWedge_congr (fun _ => rfl) hAt, matFormWedge_smul_right,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, matFormWedge_mul_left,
      matFormWedge_trace_comm]
    have hodd : (-1 : ℂ) ^ ((1 + 2 * m) * 1) = -1 := by
      rw [mul_one, pow_add, pow_one, pow_mul]; norm_num
    rw [hodd, neg_one_mul, mul_neg]; congr 2
    have hpullC : matFormWedge (evalMatForm A x)
        (fun u => C * matFormWedge (evalMatForm A x) (evalMatForm (curvPowForm At m) x) u)
        (fun i => w (Fin.cast (Nat.add_comm 1 (1 + 2 * m)) i)) =
        C * matFormWedge (evalMatForm A x)
          (matFormWedge (evalMatForm A x) (evalMatForm (curvPowForm At m) x))
          (fun i => w (Fin.cast (Nat.add_comm 1 (1 + 2 * m)) i)) := by
      rw [matFormWedge_mul_left]; simp only [matFormWedge]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      have heqA : evalMatForm A x (fun i => w (Fin.cast (Nat.add_comm 1 (1 + 2 * m))
          (σ (Fin.castAdd (1 + 2 * m) i)))) =
        evalConnForm n A x (w (Fin.cast (Nat.add_comm 1 (1 + 2 * m))
          (σ (Fin.castAdd (1 + 2 * m) 0)))) := by
        ext a b; change (A a b).toFun x _ = (A a b).toFun x _
        congr 1; funext i; rw [Subsingleton.elim i 0]
      rw [heqA, ← Matrix.mul_assoc, ← hCA _, Matrix.mul_assoc]
    dsimp only [castMatForm]; rw [hpullC]; congr 2
    refine (congrArg (matFormWedge _ _) (funext fun _ => rfl)).trans
      ((matFormWedge_assoc (evalMatForm A x) (evalMatForm A x)
        (evalMatForm (curvPowForm At m) x) w2).symm.trans
        (matFormWedge_congr (fun u => (evalMatForm_matWedge A A x u).symm) (fun _ => rfl) w2))
  rw [hterm2, hterm3, matFormWedge_add_left, matFormWedge_smul_left,
    Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    show matFormWedge (evalMatForm (matExtDeriv A) x) (evalMatForm (curvPowForm At m) x)
        (fun i => w (Fin.cast (show 1 + 1 + 2 * m = 1 + 2 * m + 1 by omega) i)) =
      matFormWedge (evalMatForm (matExtDeriv A) x) (evalMatForm (curvPowForm At m) x) w2 from rfl]
  rw [matFormWedge_congr (fun u => (evalMatForm_matWedge A A x u).symm) (fun _ => rfl),
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  dsimp only [At, w2]; ring

noncomputable def csWordForm {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] (A : MatForm n M r 1) :
    ∀ {m : ℕ}, (Fin m → Bool) → MatForm n M r (2 * m)
  | 0, _ => matIdForm n M r
  | m + 1, ε =>
    matWedge (csWordForm A (fun i : Fin m => ε i.castSucc))
      (if ε (Fin.last m) then matWedge A A else matExtDeriv A)

def csWordDeg {m : ℕ} (ε : Fin m → Bool) : ℕ :=
  m + (Finset.univ.filter (fun i : Fin m => ε i = true)).card

lemma evalMatForm_curvForm_scale {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) (t : ℂ) (x : M) (u : Fin 2 → TangentSpace (𝓡 n) x) :
    evalMatForm (curvForm (matScale t A)) x u =
      t • evalMatForm (matExtDeriv A) x u + (t ^ 2) • evalMatForm (matWedge A A) x u := by
  have h1 : evalMatForm (curvForm (matScale t A)) x u =
      evalMatForm (matExtDeriv (matScale t A)) x u +
        evalMatForm (matWedge (matScale t A) (matScale t A)) x u := by ext a b; rfl
  rw [h1]; congr 1
  · ext a b; exact extDeriv_smul t (A a b) x u
  · have hsc : ∀ w, evalMatForm (matScale t A) x w = t • evalMatForm A x w :=
      fun _ => by ext a b; rfl
    rw [evalMatForm_matWedge, evalMatForm_matWedge, matFormWedge_congr hsc hsc,
      matFormWedge_smul_left, matFormWedge_smul_right, smul_smul, sq]

lemma curvPowForm_expand {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) (t : ℂ) :
    ∀ (m : ℕ) (x : M) (v : Fin (2 * m) → TangentSpace (𝓡 n) x),
      evalMatForm (curvPowForm (matScale t A) m) x v =
        ∑ ε : Fin m → Bool, t ^ (csWordDeg ε) • evalMatForm (csWordForm A ε) x v
  | 0, x, v => by
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext ε; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim ε Fin.elim0
    rw [huniv, Finset.sum_singleton]; dsimp only [csWordDeg, curvPowForm, csWordForm]
    have h0 : (Finset.univ.filter fun i : Fin 0 => Fin.elim0 i = true).card = 0 := by simp
    rw [h0, add_zero, pow_zero, one_smul]
  | m + 1, x, v => by
    simp only [curvPowForm, evalMatForm_matWedge]
    rw [matFormWedge_congr (fun u => curvPowForm_expand A t m x u)
      (fun u => evalMatForm_curvForm_scale A t x u)]
    have hsumL : matFormWedge
        (fun u => ∑ ε : Fin m → Bool, t ^ (csWordDeg ε) • evalMatForm (csWordForm A ε) x u)
        (fun u => t • evalMatForm (matExtDeriv A) x u + (t ^ 2) • evalMatForm (matWedge A A) x u)
        v =
        ∑ ε : Fin m → Bool, matFormWedge
          (fun u => t ^ (csWordDeg ε) • evalMatForm (csWordForm A ε) x u)
          (fun u => t • evalMatForm (matExtDeriv A) x u + (t ^ 2) • evalMatForm (matWedge A A) x u)
          v := by
      simp only [matFormWedge, Matrix.sum_mul, Finset.smul_sum]; rw [Finset.sum_comm]
    rw [hsumL]
    let eqv : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun ⟨ε, b⟩ => Fin.snoc ε b
        invFun := fun η => (fun i => η i.castSucc, η (Fin.last m))
        left_inv := fun ⟨ε, b⟩ =>
          Prod.ext (funext fun i => by simp) (by simp)
        right_inv := fun η => funext fun i =>
          Fin.lastCases (by simp) (fun j => by simp) i }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Fintype.sum_bool, matFormWedge_add_right, matFormWedge_smul_left,
      matFormWedge_smul_left, matFormWedge_smul_right, matFormWedge_smul_right,
      smul_smul, smul_smul, add_comm]
    have hdeg_f : csWordDeg (Fin.snoc (α := fun _ : Fin (m + 1) => Bool) ε false) =
        csWordDeg ε + 1 := by
      have hsplit : Finset.univ.filter (fun i : Fin (m + 1) =>
          Fin.snoc (α := fun _ : Fin (m + 1) => Bool) ε false i = true) =
          (Finset.univ.filter (fun j : Fin m => ε j = true)).image Fin.castSucc := by
        ext i; refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun j => by simp) i
      have hci := Finset.card_image_of_injective
        (Finset.univ.filter fun j : Fin m => ε j = true) (Fin.castSucc_injective m)
      dsimp only [csWordDeg]; rw [hsplit, hci]; omega
    have hdeg_t : csWordDeg (Fin.snoc (α := fun _ : Fin (m + 1) => Bool) ε true) =
        csWordDeg ε + 2 := by
      have hsplit : Finset.univ.filter (fun i : Fin (m + 1) =>
          Fin.snoc (α := fun _ : Fin (m + 1) => Bool) ε true i = true) =
          insert (Fin.last m) ((Finset.univ.filter (fun j : Fin m => ε j = true)).image
            Fin.castSucc) := by
        ext i; refine Fin.lastCases (by simp) (fun j => by simp [Fin.castSucc_ne_last]) i
      have hnm : Fin.last m ∉ (Finset.univ.filter fun j : Fin m => ε j = true).image
          Fin.castSucc := by simp [Fin.castSucc_ne_last]
      have hci := Finset.card_image_of_injective
        (Finset.univ.filter fun j : Fin m => ε j = true) (Fin.castSucc_injective m)
      dsimp only [csWordDeg]; rw [hsplit, Finset.card_insert_of_notMem hnm, hci]; omega
    have hb_false : t ^ csWordDeg (eqv (ε, false)) •
        evalMatForm (csWordForm A (eqv (ε, false))) x v =
        (t ^ csWordDeg ε * t) •
          matFormWedge (evalMatForm (csWordForm A ε) x) (evalMatForm (matExtDeriv A) x) v := by
      dsimp only [eqv, Equiv.coe_fn_mk, csWordForm]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Bool.false_eq_true, ↓reduceIte, hdeg_f,
        evalMatForm_matWedge, pow_succ]
    have hb_true : t ^ csWordDeg (eqv (ε, true)) •
        evalMatForm (csWordForm A (eqv (ε, true))) x v =
        (t ^ csWordDeg ε * t ^ 2) •
          matFormWedge (evalMatForm (csWordForm A ε) x) (evalMatForm (matWedge A A) x) v := by
      dsimp only [eqv, Equiv.coe_fn_mk, csWordForm]
      simp only [Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte, hdeg_t, evalMatForm_matWedge,
        pow_add]
    rw [hb_false, hb_true, pow_two]

lemma hasDerivAt_matFormWedge {r k l : ℕ} {V : Type u}
    (P : ℂ → (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (P' : (Fin k → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q : ℂ → (Fin l → V) → Matrix (Fin r) (Fin r) ℂ)
    (Q' : (Fin l → V) → Matrix (Fin r) (Fin r) ℂ)
    (t : ℂ) (hP : ∀ u a b, HasDerivAt (fun s => P s u a b) (P' u a b) t)
    (hQ : ∀ u a b, HasDerivAt (fun s => Q s u a b) (Q' u a b) t)
    (v : Fin (k + l) → V) (a b : Fin r) :
    HasDerivAt (fun s => matFormWedge (P s) (Q s) v a b)
      ((matFormWedge P' (Q t) v + matFormWedge (P t) Q' v) a b) t := by
  simp only [matFormWedge, zsmul_mat_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.mul_apply, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
  refine (HasDerivAt.fun_sum fun σ _ => ?_).const_mul _
  exact (HasDerivAt.fun_sum fun c _ => (hP _ a c).mul (hQ _ c b)).const_mul _

noncomputable def curvPowDeriv {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (A : MatForm n M r 1) (t : ℂ) (x : M) :
    ∀ q : ℕ, (Fin (2 * q) → TangentSpace (𝓡 n) x) → Matrix (Fin r) (Fin r) ℂ
  | 0 => fun _ => 0
  | q + 1 => fun u =>
      matFormWedge (curvPowDeriv A t x q) (evalMatForm (curvForm (matScale t A)) x) u +
      matFormWedge (evalMatForm (curvPowForm (matScale t A) q) x)
        (fun w => evalMatForm (matExtDeriv A) x w + (2 * t) • evalMatForm (matWedge A A) x w) u

lemma hasDerivAt_trace_curvPow {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (C : Matrix (Fin r) (Fin r) ℂ) (A : MatForm n M r 1) (t : ℂ) (m : ℕ) (x : M)
    (v : Fin (2 * (m + 1)) → TangentSpace (𝓡 n) x)
    (hCOm : ∀ (u : Fin 2 → TangentSpace (𝓡 n) x), (∀ j, ∃ i, u j = v i) →
      C * evalMatForm (curvForm (matScale t A)) x u =
        evalMatForm (curvForm (matScale t A)) x u * C) :
    HasDerivAt (fun s : ℂ =>
        (C * evalMatForm (curvPowForm (matScale s A) (m + 1)) x v).trace)
      (((m + 1 : ℕ) : ℂ) * (C * matFormWedge
        (fun u => evalMatForm (matExtDeriv A) x u + (2 * t) • evalMatForm (matWedge A A) x u)
        (evalMatForm (curvPowForm (matScale t A) m) x)
        (fun i => v (Fin.cast (show 2 + 2 * m = 2 * (m + 1) by omega) i))).trace) t := by
  let Om' : (Fin 2 → TangentSpace (𝓡 n) x) → Matrix (Fin r) (Fin r) ℂ :=
    fun u => evalMatForm (matExtDeriv A) x u + (2 * t) • evalMatForm (matWedge A A) x u
  have hOm_d : ∀ u a b,
      HasDerivAt (fun s => evalMatForm (curvForm (matScale s A)) x u a b) (Om' u a b) t := by
    intro u a b
    have hfn : (fun s => evalMatForm (curvForm (matScale s A)) x u a b) =
        fun s => s * evalMatForm (matExtDeriv A) x u a b +
          s ^ 2 * evalMatForm (matWedge A A) x u a b :=
      funext fun s => by rw [evalMatForm_curvForm_scale]; rfl
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℂ => s * evalMatForm (matExtDeriv A) x u a b)
        (1 * evalMatForm (matExtDeriv A) x u a b) t :=
      (hasDerivAt_id t).mul_const _
    have h2 : HasDerivAt (fun s : ℂ => s ^ 2 * evalMatForm (matWedge A A) x u a b)
        (((2 : ℕ) : ℂ) * t ^ (2 - 1) * evalMatForm (matWedge A A) x u a b) t :=
      (hasDerivAt_pow 2 t).mul_const _
    have h12 := h1.add h2
    have hval : Om' u a b = 1 * evalMatForm (matExtDeriv A) x u a b +
        ((2 : ℕ) : ℂ) * t ^ (2 - 1) * evalMatForm (matWedge A A) x u a b := by
      change evalMatForm (matExtDeriv A) x u a b +
        (2 * t) * evalMatForm (matWedge A A) x u a b = _; norm_num
    rwa [← hval] at h12
  have hPow_d : ∀ (q : ℕ) (u : Fin (2 * q) → TangentSpace (𝓡 n) x) (a b : Fin r),
      HasDerivAt (fun s => evalMatForm (curvPowForm (matScale s A) q) x u a b)
        (curvPowDeriv A t x q u a b) t := by
    intro q; induction q with
    | zero =>
      intro u a b
      have hfn : (fun s : ℂ => evalMatForm (curvPowForm (matScale s A) 0) x u a b) =
          fun _ => (1 : Matrix (Fin r) (Fin r) ℂ) a b :=
        funext fun _ => congrArg (fun M0 => M0 a b) (evalMatForm_matIdForm x u)
      rw [hfn]; exact hasDerivAt_const t _
    | succ q ih =>
      intro u a b
      have hfn : (fun s => evalMatForm (curvPowForm (matScale s A) (q + 1)) x u a b) =
          fun s => matFormWedge (evalMatForm (curvPowForm (matScale s A) q) x)
            (evalMatForm (curvForm (matScale s A)) x) u a b :=
        funext fun s => congrArg (fun M0 => M0 a b) (evalMatForm_matWedge _ _ x u)
      rw [hfn]
      exact hasDerivAt_matFormWedge _ _ _ Om' t (fun w => ih w) hOm_d u a b
  have hCPow : ∀ (q : ℕ) (u : Fin (2 * q) → TangentSpace (𝓡 n) x),
      (∀ j, ∃ i, u j = v i) →
      C * evalMatForm (curvPowForm (matScale t A) q) x u =
        evalMatForm (curvPowForm (matScale t A) q) x u * C := by
    intro q; induction q with
    | zero =>
      intro u _
      rw [show evalMatForm (curvPowForm (matScale t A) 0) x u = 1 from evalMatForm_matIdForm x u,
        Matrix.mul_one, Matrix.one_mul]
    | succ q ih =>
      intro u hu
      simp only [curvPowForm, evalMatForm_matWedge, matFormWedge, zsmul_mat_eq,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      have hL1 := ih (fun i => u (σ (Fin.castAdd 2 i))) (fun _ => hu _)
      have hL2 := hCOm (fun j => u (σ (Fin.natAdd (2 * q) j))) (fun _ => hu _)
      calc C * (evalMatForm (curvPowForm (matScale t A) q) x (fun i => u (σ (Fin.castAdd 2 i))) *
              evalMatForm (curvForm (matScale t A)) x (fun j => u (σ (Fin.natAdd (2 * q) j))))
          = (C * evalMatForm (curvPowForm (matScale t A) q) x (fun i => u (σ (Fin.castAdd 2 i)))) *
              evalMatForm (curvForm (matScale t A)) x (fun j => u (σ (Fin.natAdd (2 * q) j))) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = evalMatForm (curvPowForm (matScale t A) q) x (fun i => u (σ (Fin.castAdd 2 i))) *
              (C * evalMatForm (curvForm (matScale t A)) x
                (fun j => u (σ (Fin.natAdd (2 * q) j)))) := by rw [hL1, Matrix.mul_assoc]
        _ = (evalMatForm (curvPowForm (matScale t A) q) x (fun i => u (σ (Fin.castAdd 2 i))) *
              evalMatForm (curvForm (matScale t A)) x
                (fun j => u (σ (Fin.natAdd (2 * q) j)))) * C := by
            rw [hL2, Matrix.mul_assoc]
  let P := fun q => evalMatForm (curvPowForm (matScale t A) q) x
  have htr : ∀ (q c : ℕ) (u : Fin (2 * (q + 1) + 2 * c) → TangentSpace (𝓡 n) x),
      (∀ j, ∃ i, u j = v i) →
      (C * matFormWedge (curvPowDeriv A t x (q + 1)) (P c) u).trace =
        (((q + 1 : ℕ) : ℂ)) * (C * matFormWedge Om' (P (q + c))
          (fun i =>
            u (Fin.cast (show 2 + 2 * (q + c) = 2 * (q + 1) + 2 * c by omega) i))).trace := by
    intro q; induction q with
    | zero =>
      intro c u _
      simp only [curvPowDeriv, matFormWedge_zero_left, zero_add]
      have h1L : ∀ u', matFormWedge (evalMatForm (curvPowForm (matScale t A) 0) x) Om' u' =
          Om' (fun j => u' (Fin.natAdd 0 j)) := fun u' => by
        dsimp only [curvPowForm]
        rw [matFormWedge_congr (fun w => evalMatForm_matIdForm x w) (fun _ => rfl),
          matFormWedge_one_left _ (fun w σ => by
            simp only [Om']; rw [evalMatForm_perm, evalMatForm_perm, smul_add, smul_comm])]
      rw [matFormWedge_congr h1L (fun _ => rfl)]
      have hfn :
          (fun u' : Fin (0 + 2) → TangentSpace (𝓡 n) x => Om' (fun j => u' (Fin.natAdd 0 j))) =
          fun u' => Om' (fun j => u' (Fin.cast (Nat.zero_add 2).symm j)) :=
        funext fun u' => congrArg Om' (funext fun j => congrArg u' (Fin.ext (by simp)))
      rw [hfn, matFormWedge_cast_left]
      have hPc : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (w₁ : Fin (2 + 2 * a₁) → TangentSpace (𝓡 n) x)
          (w₂ : Fin (2 + 2 * a₂) → TangentSpace (𝓡 n) x),
          (∀ i, w₁ i = w₂ (Fin.cast (by omega) i)) →
          matFormWedge Om' (P a₁) w₁ = matFormWedge Om' (P a₂) w₂ := by
        intro a₁ a₂ ha w₁ w₂ hw; subst ha; congr 1; funext i; exact hw i
      have heq0 := hPc c (0 + c) (Nat.zero_add c).symm
        (fun i => u (Fin.cast (show 2 + 2 * c = 0 + 2 + 2 * c by omega) i))
        (fun i => u (Fin.cast (show 2 + 2 * (0 + c) = 2 * 1 + 2 * c by omega) i))
        (fun _ => rfl)
      rw [heq0]; simp only [Nat.cast_one, one_mul]
    | succ q ih =>
      intro c u hu
      simp only [curvPowDeriv]
      rw [matFormWedge_add_left, Matrix.mul_add, Matrix.trace_add]
      have h1 : (C * matFormWedge
          (matFormWedge (curvPowDeriv A t x (q + 1)) (evalMatForm (curvForm (matScale t A)) x))
          (P c) u).trace =
          (((q + 1 : ℕ) : ℂ)) * (C * matFormWedge Om' (P (q + 1 + c))
            (fun i => u (Fin.cast
              (show 2 + 2 * (q + 1 + c) = 2 * (q + 2) + 2 * c by omega) i))).trace := by
        have hOmP : ∀ w : Fin (2 + 2 * c) → TangentSpace (𝓡 n) x,
            matFormWedge (evalMatForm (curvForm (matScale t A)) x) (P c) w =
              P (1 + c) (fun i => w (Fin.cast (show 2 * (1 + c) = 2 + 2 * c by omega) i)) := by
          intro w
          have hP1 : ∀ z : Fin 2 → TangentSpace (𝓡 n) x,
              evalMatForm (curvForm (matScale t A)) x z = P 1 z := fun z => by
            dsimp only [P, curvPowForm]; rw [evalMatForm_matWedge]
            rw [matFormWedge_congr (fun s => evalMatForm_matIdForm x s) (fun _ => rfl),
              matFormWedge_one_left _ (evalMatForm_perm _ x)]
            exact congrArg (evalMatForm (curvForm (matScale t A)) x) (funext fun i =>
              congrArg z (Fin.ext (by simp)))
          rw [matFormWedge_congr hP1 (fun _ => rfl)]
          exact (curvPowForm_split (matScale t A) 1 c x w).trans
            (congrArg (P (1 + c)) (funext fun _ => rfl))
        rw [matFormWedge_assoc]; dsimp only [castMatForm]
        rw [matFormWedge_congr (fun _ => rfl) hOmP, matFormWedge_cast_right,
          ih (1 + c) _ (fun _ => hu _)]
        congr 2
        have hPcast : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (w₁ : Fin (2 + 2 * a₁) → TangentSpace (𝓡 n) x)
            (w₂ : Fin (2 + 2 * a₂) → TangentSpace (𝓡 n) x),
            (∀ i, w₁ i = w₂ (Fin.cast (by omega) i)) →
            matFormWedge Om' (P a₁) w₁ = matFormWedge Om' (P a₂) w₂ := by
          intro a₁ a₂ ha w₁ w₂ hw; subst ha; congr 1; funext i; exact hw i
        exact congrArg (C * ·) (hPcast _ _ (by omega) _ _ fun _ => rfl)
      have h2 : (C * matFormWedge (matFormWedge (P (q + 1)) Om') (P c) u).trace =
          (C * matFormWedge Om' (P (q + 1 + c))
            (fun i => u (Fin.cast
              (show 2 + 2 * (q + 1 + c) = 2 * (q + 2) + 2 * c by omega) i))).trace := by
        rw [matFormWedge_assoc]; dsimp only [castMatForm]
        have hpull : C * matFormWedge (P (q + 1)) (matFormWedge Om' (P c))
            (fun i => u (Fin.cast (Nat.add_assoc (2 * (q + 1)) 2 (2 * c)).symm i)) =
            matFormWedge (P (q + 1)) (fun w => C * matFormWedge Om' (P c) w)
              (fun i => u (Fin.cast (Nat.add_assoc (2 * (q + 1)) 2 (2 * c)).symm i)) := by
          rw [matFormWedge_mul_left]; simp only [matFormWedge]
          congr 1; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [hCPow (q + 1) _ (fun _ => hu _), Matrix.mul_assoc]
        rw [hpull, matFormWedge_trace_comm]
        have hev : (-1 : ℂ) ^ (2 * (q + 1) * (2 + 2 * c)) = 1 := by
          rw [mul_assoc, pow_mul]; norm_num
        rw [hev, one_mul]; dsimp only [castMatForm]
        rw [← matFormWedge_mul_left]; congr 2
        rw [matFormWedge_assoc]; dsimp only [castMatForm]
        rw [matFormWedge_congr (fun _ => rfl)
          (fun w => curvPowForm_split (matScale t A) c (q + 1) x w), matFormWedge_cast_right]
        have hPcast : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (w₁ : Fin (2 + 2 * a₁) → TangentSpace (𝓡 n) x)
            (w₂ : Fin (2 + 2 * a₂) → TangentSpace (𝓡 n) x),
            (∀ i, w₁ i = w₂ (Fin.cast (by omega) i)) →
            matFormWedge Om' (P a₁) w₁ = matFormWedge Om' (P a₂) w₂ := by
          intro a₁ a₂ ha w₁ w₂ hw; subst ha; congr 1; funext i; exact hw i
        exact hPcast _ _ (by omega) _ _ fun _ => rfl
      refine (congrArg₂ (· + ·) h1 h2).trans (by push_cast; ring)
  have htr0 := htr m 0 (fun i => v (Fin.cast (Nat.add_zero _) i)) (fun _ => ⟨_, rfl⟩)
  have hD0 : matFormWedge (curvPowDeriv A t x (m + 1)) (P 0)
      (fun i => v (Fin.cast (Nat.add_zero _) i)) = curvPowDeriv A t x (m + 1) v := by
    have hM : ∀ {k l : ℕ}
        (R : (Fin k → TangentSpace (𝓡 n) x) → Matrix (Fin r) (Fin r) ℂ)
        (S : (Fin l → TangentSpace (𝓡 n) x) → Matrix (Fin r) (Fin r) ℂ)
        (z : Fin (k + l) → TangentSpace (𝓡 n) x) (τ : Equiv.Perm (Fin (k + l))),
        matFormWedge R S (z ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) • matFormWedge R S z := by
      intro k l R S z τ
      simp only [matFormWedge, zsmul_mat_eq]
      rw [smul_comm]; congr 1; rw [Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun ρ => ?_
      have hs2 : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, smul_smul,
        Function.comp_apply]
      congr 1; linear_combination ((Equiv.Perm.sign ρ : ℤ) : ℂ) * hs2.symm
    dsimp only [P, curvPowForm]
    rw [matFormWedge_congr (fun _ => rfl) (fun w => evalMatForm_matIdForm x w),
      matFormWedge_one_right _ (fun w σ => by simp only [curvPowDeriv, hM, smul_add])]
    exact congrArg (curvPowDeriv A t x (m + 1)) (funext fun _ => rfl)
  rw [hD0] at htr0
  have htr_d : HasDerivAt
      (fun s : ℂ => ∑ a : Fin r, ∑ b : Fin r,
        C a b * evalMatForm (curvPowForm (matScale s A) (m + 1)) x v b a)
      (∑ a : Fin r, ∑ b : Fin r, C a b * curvPowDeriv A t x (m + 1) v b a) t :=
    HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hPow_d (m + 1) v b a).const_mul (C a b)
  have hfin : (C * curvPowDeriv A t x (m + 1) v).trace =
      (((m + 1 : ℕ) : ℂ)) * (C * matFormWedge Om' (P m)
        (fun i => v (Fin.cast (show 2 + 2 * m = 2 * (m + 1) by omega) i))).trace := by
    exact htr0.trans (congrArg (fun M0 => (((m + 1 : ℕ) : ℂ)) * (C * M0).trace)
      (congrArg (matFormWedge Om' (P m)) (funext fun _ => rfl)))
  rw [← hfin]
  exact htr_d

noncomputable def csGlobalForm {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (C : Matrix (Fin r) (Fin r) ℂ) (A : MatForm n M r 1) (m : ℕ) :
    DiffForm n M (2 * m + 1) :=
  ((((m + 1).factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ (m + 1) *
    ((m + 1 : ℕ) : ℂ)) •
  ∑ ε : Fin m → Bool, (((csWordDeg ε + 1 : ℕ) : ℂ)⁻¹) •
    castForm (Nat.add_comm 1 (2 * m))
      (∑ a : Fin r, ∑ b : Fin r, C a b • (matWedge A (csWordForm A ε)) b a)

lemma fixedTangent_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M]
    (g : G) (x : fixedSet (M := M) g) (w : fixedTangent n g x) :
    Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) x.1 →L[ℝ] TangentSpace (𝓡 n) z)
      (mfderiv (𝓡 n) (𝓡 n) (fun y : M => g • y) x.1) x.2 w.1 = w.1 :=
  sub_eq_zero.mp w.2

lemma invConn_comm_on_fixed {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ} {A : MatForm n M r 1}
    (hA : IsInvariantConnection n ρ A) (g : G) (x : fixedSet (M := M) g)
    (w : fixedTangent n g x) :
    (ρ g).1 * evalConnForm n A x.1 w.1 = evalConnForm n A x.1 w.1 * (ρ g).1 := by
  have hinv := hA g x.1 w.1
  have hfx : g • x.1 = x.1 := x.2
  have hfw := fixedTangent_apply g x w
  have heq : evalConnForm n A (g • x.1) (mfderiv (𝓡 n) (𝓡 n) (fun y : M => g • y) x.1 w.1) =
      evalConnForm n A x.1 w.1 := by
    have hgen : ∀ (z : M) (hz : z = x.1) (L : TangentSpace (𝓡 n) x.1 →L[ℝ] TangentSpace (𝓡 n) z),
        Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) x.1 →L[ℝ] TangentSpace (𝓡 n) q)
          L hz w.1 = w.1 →
        evalConnForm n A z (L w.1) = evalConnForm n A x.1 w.1 := by
      intro z hz L hL; subst hz; exact congrArg (evalConnForm n A x.1) hL
    exact hgen (g • x.1) hfx _ hfw
  rw [heq] at hinv
  have hgg : (ρ g⁻¹).1 * (ρ g).1 = 1 := by
    rw [map_inv]; exact (ρ _).inv_val
  calc (ρ g).1 * evalConnForm n A x.1 w.1
      = (ρ g).1 * evalConnForm n A x.1 w.1 * ((ρ g⁻¹).1 * (ρ g).1) := by
          rw [hgg, Matrix.mul_one]
    _ = ((ρ g).1 * evalConnForm n A x.1 w.1 * (ρ g⁻¹).1) * (ρ g).1 := by
          simp only [Matrix.mul_assoc]
    _ = evalConnForm n A x.1 w.1 * (ρ g).1 := by rw [← hinv]

lemma invConn_pullback_matExtDeriv {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ} {A : MatForm n M r 1}
    (hA : IsInvariantConnection n ρ A) (h : G) (x : M)
    (u : Fin 2 → TangentSpace (𝓡 n) x) :
    evalMatForm (matExtDeriv A) (h • x) (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x (u i)) =
      (ρ h).1 * evalMatForm (matExtDeriv A) x u * (ρ h⁻¹).1 := by
  have hpb : ∀ a b : Fin r,
      pullbackForm (fun y => h • y) (hG h) (A a b) =
        ∑ c : Fin r, ∑ d : Fin r, ((ρ h).1 a c * (ρ h⁻¹).1 d b) • A c d := fun a b => by
    apply diffForm_ext; intro y w
    have := congrArg (fun M0 => M0 a b) (hA h y (w 0))
    simp only [evalConnForm, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul] at this
    have hw : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
    change (A a b).toFun (h • y) (fun i => mfderiv (𝓡 n) (𝓡 n) (fun z => h • z) y (w i)) = _
    have hwl : (fun i : Fin 1 => mfderiv (𝓡 n) (𝓡 n) (fun z => h • z) y (w i)) =
        fun _ => mfderiv (𝓡 n) (𝓡 n) (fun z => h • z) y (w 0) :=
      funext fun i => by rw [Subsingleton.elim i 0]
    rw [hwl, this]; simp only [sum_toFun_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    change _ = ((ρ h).1 a c * (ρ h⁻¹).1 d b) * (A c d).toFun y w
    rw [show (A c d).toFun y w = (A c d).toFun y (fun _ => w 0) from congrArg _ hw]; ring
  ext a b
  change (pullbackForm (fun y => h • y) (hG h) (extDeriv (A a b))).toFun x u = _
  rw [← extDeriv_pullbackForm, hpb a b, extDeriv_sum]
  simp only [extDeriv_sum, extDeriv_smul, evalMatForm, matExtDeriv, Matrix.of_apply,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

lemma invConn_pullback_matWedge_AA {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M]
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ} {A : MatForm n M r 1}
    (hA : IsInvariantConnection n ρ A) (h : G) (x : M)
    (u : Fin 2 → TangentSpace (𝓡 n) x) :
    evalMatForm (matWedge A A) (h • x) (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x (u i)) =
      (ρ h).1 * evalMatForm (matWedge A A) x u * (ρ h⁻¹).1 := by
  have hhh : (ρ h⁻¹).1 * (ρ h).1 = 1 := by
    rw [map_inv]; exact (ρ _).inv_val
  rw [evalMatForm_matWedge_1_1, evalMatForm_matWedge_1_1, hA h x (u 0), hA h x (u 1)]
  have hmul : ∀ X Y : Matrix (Fin r) (Fin r) ℂ,
      ((ρ h).1 * X * (ρ h⁻¹).1) * ((ρ h).1 * Y * (ρ h⁻¹).1) =
        (ρ h).1 * (X * Y) * (ρ h⁻¹).1 := fun X Y => by
    calc (ρ h).1 * X * (ρ h⁻¹).1 * ((ρ h).1 * Y * (ρ h⁻¹).1)
        = (ρ h).1 * X * (((ρ h⁻¹).1 * (ρ h).1) * (Y * (ρ h⁻¹).1)) := by
            simp only [Matrix.mul_assoc]
      _ = (ρ h).1 * (X * Y) * (ρ h⁻¹).1 := by
            rw [hhh, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [hmul, hmul, Matrix.mul_sub, Matrix.sub_mul]

lemma invConn_pullback_csWord {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ} {A : MatForm n M r 1}
    (hA : IsInvariantConnection n ρ A) (h : G) :
    ∀ {m : ℕ} (ε : Fin m → Bool) (x : M) (u : Fin (2 * m) → TangentSpace (𝓡 n) x),
      evalMatForm (csWordForm A ε) (h • x)
        (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x (u i)) =
      (ρ h).1 * evalMatForm (csWordForm A ε) x u * (ρ h⁻¹).1
  | 0, _, x, u => by
    rw [csWordForm, evalMatForm_matIdForm, evalMatForm_matIdForm, Matrix.mul_one,
      map_inv, Units.mul_inv]
  | m + 1, ε, x, u => by
    have hhh : (ρ h⁻¹).1 * (ρ h).1 = 1 := by
      rw [map_inv]; exact (ρ _).inv_val
    simp only [csWordForm, evalMatForm_matWedge]
    have hlast : ∀ w : Fin 2 → TangentSpace (𝓡 n) x,
        evalMatForm (if ε (Fin.last m) then matWedge A A else matExtDeriv A) (h • x)
          (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x (w i)) =
        (ρ h).1 * evalMatForm (if ε (Fin.last m) then matWedge A A else matExtDeriv A) x w *
          (ρ h⁻¹).1 := fun w => by
      cases ε (Fin.last m)
      · exact invConn_pullback_matExtDeriv hG hA h x w
      · exact invConn_pullback_matWedge_AA hA h x w
    exact (matFormWedge_congr
      (fun w => invConn_pullback_csWord hG hA h _ x w) hlast u).trans
      (matFormWedge_conj (ρ h).1 (ρ h⁻¹).1 hhh _ _ u)

lemma invConn_pullback_curvPow {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ} {A : MatForm n M r 1}
    (hA : IsInvariantConnection n ρ A) (h : G) :
    ∀ (p : ℕ) (x : M) (u : Fin (2 * p) → TangentSpace (𝓡 n) x),
      curvatureWedgePow n A (h • x)
        p (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x (u i)) =
      (ρ h).1 * curvatureWedgePow n A x p u * (ρ h⁻¹).1
  | 0, _, _ => by
    simp only [curvatureWedgePow, Matrix.mul_one,
      show (ρ h⁻¹).1 = (ρ h).inv by rw [map_inv]; rfl, (ρ h).val_inv]
  | p + 1, x, u => by
    have hhh : (ρ h⁻¹).1 * (ρ h).1 = 1 := by
      rw [map_inv]; exact (ρ _).inv_val
    have hcurv : ∀ w : Fin 2 → TangentSpace (𝓡 n) x,
        curvatureVal n A (h • x) (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x (w i)) =
          (ρ h).1 * curvatureVal n A x w * (ρ h⁻¹).1 := fun w => by
      rw [← evalMatForm_curvForm, ← evalMatForm_curvForm]
      have hd := invConn_pullback_matExtDeriv hG hA h x w
      have hw2 := invConn_pullback_matWedge_AA hA h x w
      have hsum : ∀ y z, evalMatForm (curvForm A) y z =
          evalMatForm (matExtDeriv A) y z + evalMatForm (matWedge A A) y z :=
        fun _ _ => by ext a b; rfl
      rw [hsum, hsum, hd, hw2, Matrix.mul_add, Matrix.add_mul]
    simp only [curvatureWedgePow]
    exact (matFormWedge_congr (fun w => invConn_pullback_curvPow hG hA h p x w) hcurv u).trans
      (matFormWedge_conj (ρ h).1 (ρ h⁻¹).1 hhh _ _ u)

lemma extDeriv_csGlobalForm_eq_chern {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ} {A : MatForm n M r 1}
    (hA : IsInvariantConnection n ρ A) (g : G) (m : ℕ)
    (x : fixedSet (M := M) g) (v : Fin (2 * (m + 1)) → fixedTangent n g x) :
    (extDeriv (csGlobalForm (ρ g).1 A m)).toFun x.1 (fun i => (v i).1) =
      equivariantChernCharVal n ρ A g (m + 1) x v := by
  let C := (ρ g).1
  let u : Fin (2 * (m + 1)) → TangentSpace (𝓡 n) x.1 := fun i => (v i).1
  have hCA : ∀ i, C * evalConnForm n A x.1 (u i) = evalConnForm n A x.1 (u i) * C :=
    fun i => invConn_comm_on_fixed hA g x (v i)
  have hdA_comm : ∀ (w : Fin 2 → TangentSpace (𝓡 n) x.1), (∀ j, ∃ i, w j = u i) →
      C * evalMatForm (matExtDeriv A) x.1 w = evalMatForm (matExtDeriv A) x.1 w * C := by
    intro w hw
    have hpb := invConn_pullback_matExtDeriv hG hA g x.1 w
    have hfx : g • x.1 = x.1 := x.2
    have hfw : ∀ j, Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) x.1 →L[ℝ] TangentSpace (𝓡 n) z)
        (mfderiv (𝓡 n) (𝓡 n) (fun y : M => g • y) x.1) hfx (w j) = w j := fun j => by
      rcases hw j with ⟨i, hi⟩; rw [hi]; exact fixedTangent_apply g x (v i)
    have hlhs : evalMatForm (matExtDeriv A) (g • x.1)
        (fun j => mfderiv (𝓡 n) (𝓡 n) (fun y => g • y) x.1 (w j)) =
        evalMatForm (matExtDeriv A) x.1 w := by
      have hgen : ∀ (z : M) (hz : z = x.1) (L : TangentSpace (𝓡 n) x.1 →L[ℝ] TangentSpace (𝓡 n) z),
          (∀ j, Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) x.1 →L[ℝ] TangentSpace (𝓡 n) q)
            L hz (w j) = w j) →
          evalMatForm (matExtDeriv A) z (fun j => L (w j)) = evalMatForm (matExtDeriv A) x.1 w := by
        intro z hz L hL; subst hz; exact congrArg (evalMatForm (matExtDeriv A) x.1) (funext hL)
      exact hgen (g • x.1) hfx _ hfw
    rw [hlhs] at hpb
    have hgg : (ρ g⁻¹).1 * C = 1 := by
      rw [map_inv]; exact (ρ _).inv_val
    calc C * evalMatForm (matExtDeriv A) x.1 w
        = C * evalMatForm (matExtDeriv A) x.1 w * ((ρ g⁻¹).1 * C) := by rw [hgg, Matrix.mul_one]
      _ = (C * evalMatForm (matExtDeriv A) x.1 w * (ρ g⁻¹).1) * C := by
            simp only [Matrix.mul_assoc]
      _ = evalMatForm (matExtDeriv A) x.1 w * C := by rw [← hpb]
  have hCOm : ∀ (t : ℂ) (w : Fin 2 → TangentSpace (𝓡 n) x.1), (∀ j, ∃ i, w j = u i) →
      C * evalMatForm (curvForm (matScale t A)) x.1 w =
        evalMatForm (curvForm (matScale t A)) x.1 w * C := by
    intro t w hw
    rw [evalMatForm_curvForm_scale, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hdA_comm w hw]
    congr 2
    rw [evalMatForm_matWedge_1_1, Matrix.mul_sub, Matrix.sub_mul]
    rcases hw 0 with ⟨i0, hi0⟩; rcases hw 1 with ⟨i1, hi1⟩
    have hcm : ∀ i j, C * (evalConnForm n A x.1 (u i) * evalConnForm n A x.1 (u j)) =
        evalConnForm n A x.1 (u i) * evalConnForm n A x.1 (u j) * C := fun i j => by
      rw [← Matrix.mul_assoc, hCA i, Matrix.mul_assoc, hCA j, ← Matrix.mul_assoc]
    rw [hi0, hi1, hcm i0 i1, hcm i1 i0]
  let dW : (Fin m → Bool) → ℂ := fun ε =>
    (C * evalMatForm (matExtDeriv (matWedge A (csWordForm A ε))) x.1
      (fun i => u (Fin.cast (show 1 + 2 * m + 1 = 2 * (m + 1) by omega) i))).trace
  let Pfn : ℂ → ℂ := fun s =>
    ∑ ε : Fin m → Bool, (((csWordDeg ε + 1 : ℕ) : ℂ)⁻¹) * s ^ (csWordDeg ε + 1) * dW ε
  let Qfn : ℂ → ℂ := fun s =>
    (((m + 1 : ℕ) : ℂ)⁻¹) * (C * evalMatForm (curvPowForm (matScale s A) (m + 1)) x.1 u).trace
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hP_d : ∀ t : ℂ, HasDerivAt Pfn (∑ ε : Fin m → Bool, t ^ (csWordDeg ε) * dW ε) t := by
    intro t; refine HasDerivAt.fun_sum fun ε _ => ?_
    have hd1 : ((csWordDeg ε + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hp := ((hasDerivAt_pow (csWordDeg ε + 1) t).const_mul
      (((csWordDeg ε + 1 : ℕ) : ℂ)⁻¹)).mul_const (dW ε)
    have hval : (((csWordDeg ε + 1 : ℕ) : ℂ)⁻¹) *
        (((csWordDeg ε + 1 : ℕ) : ℂ) * t ^ (csWordDeg ε + 1 - 1)) * dW ε =
        t ^ (csWordDeg ε) * dW ε := by
      rw [Nat.add_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hd1, one_mul]
    rwa [hval] at hp
  have hQ_d : ∀ t : ℂ, HasDerivAt Qfn (∑ ε : Fin m → Bool, t ^ (csWordDeg ε) * dW ε) t := by
    intro t
    have hq := (hasDerivAt_trace_curvPow C A t m x.1 u (hCOm t)).const_mul (((m + 1 : ℕ) : ℂ)⁻¹)
    rw [← mul_assoc, inv_mul_cancel₀ hm1, one_mul, ← extDeriv_csSlice C A t m x.1 u hCA] at hq
    have hexp : (C * evalMatForm (matExtDeriv (matWedge A (curvPowForm (matScale t A) m))) x.1
        (fun i => u (Fin.cast (show 1 + 2 * m + 1 = 2 * (m + 1) by omega) i))).trace =
        ∑ ε : Fin m → Bool, t ^ (csWordDeg ε) * dW ε := by
      have hmat : matWedge A (curvPowForm (matScale t A) m) =
          Matrix.of fun a b => ∑ ε : Fin m → Bool,
            t ^ (csWordDeg ε) • (matWedge A (csWordForm A ε)) a b := by
        ext a b; apply diffForm_ext; intro y z
        change (∑ c : Fin r, formWedge (A a c) (curvPowForm (matScale t A) m c b)).toFun y z = _
        simp only [sum_toFun_apply]
        have h2 : ∀ c : Fin r,
            (formWedge (A a c) (curvPowForm (matScale t A) m c b)).toFun y z =
              ∑ ε : Fin m → Bool, t ^ (csWordDeg ε) *
                (formWedge (A a c) (csWordForm A ε c b)).toFun y z := fun c => by
          have hc : curvPowForm (matScale t A) m c b =
              ∑ ε : Fin m → Bool, t ^ (csWordDeg ε) • csWordForm A ε c b := by
            apply diffForm_ext; intro y' z'
            have := congrArg (fun M0 => M0 c b) (curvPowForm_expand A t m y' z')
            simp only [evalMatForm, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
              smul_eq_mul] at this
            rw [this, sum_toFun_apply]; rfl
          rw [hc, formWedge_sum_right]
          exact Finset.sum_congr rfl fun ε _ => formWedge_smul_right _ _ _ y z
        refine (Finset.sum_congr rfl fun c _ => h2 c).trans (Finset.sum_comm.trans ?_)
        have hrhs := sum_toFun_apply (Finset.univ : Finset (Fin m → Bool))
          (fun ε => t ^ csWordDeg ε • matWedge A (csWordForm A ε) a b) y z
        change _ = (∑ ε : Fin m → Bool,
          t ^ csWordDeg ε • matWedge A (csWordForm A ε) a b).toFun y z
        rw [hrhs]; refine Finset.sum_congr rfl fun ε _ => ?_
        have hs' := sum_toFun_apply (Finset.univ : Finset (Fin r))
          (fun c => formWedge (A a c) (csWordForm A ε c b)) y z
        change _ = t ^ csWordDeg ε * (matWedge A (csWordForm A ε) a b).toFun y z
        change (∑ c : Fin r, t ^ csWordDeg ε *
            (formWedge (A a c) (csWordForm A ε c b)).toFun y z) =
          t ^ csWordDeg ε * (DiffForm.toFun (∑ c : Fin r,
            formWedge (A a c) (csWordForm A ε c b)) y z)
        rw [hs', Finset.mul_sum]
      have hL : (C * evalMatForm (matExtDeriv (matWedge A
          (curvPowForm (matScale t A) m))) x.1
            (fun i => u (Fin.cast (show 1 + 2 * m + 1 = 2 * (m + 1) by omega) i))).trace =
          ∑ a : Fin r, ∑ b : Fin r, ∑ ε : Fin m → Bool,
            C a b * (t ^ csWordDeg ε *
              (extDeriv (matWedge A (csWordForm A ε) b a)).toFun x.1
                (fun i => u (Fin.cast (show 1 + 2 * m + 1 = 2 * (m + 1) by omega) i))) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, evalMatForm, matExtDeriv,
          Matrix.of_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hba : matWedge A (curvPowForm (matScale t A) m) b a =
            ∑ ε : Fin m → Bool, t ^ csWordDeg ε • matWedge A (csWordForm A ε) b a :=
          congrArg (fun M0 => M0 b a) hmat
        rw [hba, extDeriv_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ε _ => by rw [extDeriv_smul]
      rw [hL]
      have hsw1 : (∑ a : Fin r, ∑ b : Fin r, ∑ ε : Fin m → Bool,
          C a b * (t ^ csWordDeg ε *
            (extDeriv (matWedge A (csWordForm A ε) b a)).toFun x.1
              (fun i => u (Fin.cast (show 1 + 2 * m + 1 = 2 * (m + 1) by omega) i)))) =
          ∑ ε : Fin m → Bool, ∑ a : Fin r, ∑ b : Fin r,
            C a b * (t ^ csWordDeg ε *
              (extDeriv (matWedge A (csWordForm A ε) b a)).toFun x.1
                (fun i => u (Fin.cast (show 1 + 2 * m + 1 = 2 * (m + 1) by omega) i))) := by
        refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
      rw [hsw1]
      refine Finset.sum_congr rfl fun ε _ => ?_
      simp only [dW, Matrix.trace, Matrix.diag, Matrix.mul_apply, evalMatForm, matExtDeriv,
        Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rwa [hexp] at hq
  have hdiff0 : ∀ t : ℂ, deriv (fun s => Pfn s - Qfn s) t = 0 := fun t => by
    have hd := ((hP_d t).sub (hQ_d t)).deriv; rwa [sub_self] at hd
  have hdiff_able : Differentiable ℂ (fun s => Pfn s - Qfn s) :=
    fun t => ((hP_d t).sub (hQ_d t)).differentiableAt
  have h10 : Pfn 1 - Qfn 1 = Pfn 0 - Qfn 0 :=
    is_const_of_deriv_eq_zero hdiff_able hdiff0 1 0
  have hP0 : Pfn 0 = 0 := Finset.sum_eq_zero fun _ _ => by
    rw [zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul]
  have hQ0 : Qfn 0 = 0 := by
    dsimp only [Qfn]
    rw [curvPowForm_expand A 0 (m + 1) x.1 u]
    have hz : (∑ ε : Fin (m + 1) → Bool,
        (0 : ℂ) ^ (csWordDeg ε) • evalMatForm (csWordForm A ε) x.1 u) = 0 :=
      Finset.sum_eq_zero fun ε _ => by
        rw [zero_pow (by simp only [csWordDeg]; omega), zero_smul]
    rw [hz, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
  have hP1 : Pfn 1 = Qfn 1 := sub_eq_zero.mp (by rw [h10, hP0, hQ0, sub_self])
  have hscale1 : matScale 1 A = A := by ext a b; apply diffForm_ext; intro y z; exact one_mul _
  simp only [Pfn, one_pow, mul_one, Qfn, hscale1, evalMatForm_curvPowForm] at hP1
  dsimp only [csGlobalForm, equivariantChernCharVal]
  rw [extDeriv_smul, extDeriv_sum]
  simp only [extDeriv_smul, extDeriv_castForm, extDeriv_sum]
  have hsum_eq : (∑ ε : Fin m → Bool, (((csWordDeg ε + 1 : ℕ) : ℂ)⁻¹) *
      ∑ a : Fin r, ∑ b : Fin r, C a b *
        (extDeriv ((matWedge A (csWordForm A ε)) b a)).toFun x.1
          (fun i => u (Fin.cast (congrArg (· + 1) (Nat.add_comm 1 (2 * m))) i))) =
      ∑ ε : Fin m → Bool, (((csWordDeg ε + 1 : ℕ) : ℂ)⁻¹) * dW ε := rfl
  rw [hsum_eq, hP1]; dsimp only [C, u]
  rw [mul_assoc _ ((m + 1 : ℕ) : ℂ), ← mul_assoc ((m + 1 : ℕ) : ℂ), mul_inv_cancel₀ hm1, one_mul]

noncomputable def restrictToFixed {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M]
    (g : G) (α : DiffForm n M k) : FixedDiffForm n M g k where
  toFun x := (α.toFun x.1).compContinuousLinearMap (fixedTangent n g x).subtypeL
  smooth x₀ := ⟨Set.univ, isOpen_univ, Set.mem_univ x₀.1, α.toFun, isSmoothFormOn_univ α,
    fun _ _ _ => rfl⟩

lemma csGlobalForm_delocInvariant {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ} {A : MatForm n M r 1}
    (hA : IsInvariantConnection n ρ A) (m : ℕ) :
    IsDelocalizedInvariant n (fun g => restrictToFixed g (csGlobalForm (ρ g).1 A m)) := by
  intro g h x hx' v w hw
  have hhh : (ρ h⁻¹).1 * (ρ h).1 = 1 := by
    rw [map_inv]; exact (ρ _).inv_val
  have hconj : (ρ (h * g * h⁻¹)).1 = (ρ h).1 * (ρ g).1 * (ρ h⁻¹).1 := by
    simp only [map_mul]; rfl
  have hterm : ∀ ε : Fin m → Bool,
      ((ρ (h * g * h⁻¹)).1 * evalMatForm (matWedge A (csWordForm A ε)) (h • x.1)
        (fun i => (w (Fin.cast (Nat.add_comm 1 (2 * m)) i)).1)).trace =
      ((ρ g).1 * evalMatForm (matWedge A (csWordForm A ε)) x.1
        (fun i => (v (Fin.cast (Nat.add_comm 1 (2 * m)) i)).1)).trace := fun ε => by
    have hweq : (fun i => (w (Fin.cast (Nat.add_comm 1 (2 * m)) i)).1) =
        fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x.1
          (v (Fin.cast (Nat.add_comm 1 (2 * m)) i)).1 := funext fun _ => hw _
    have hA_pb : ∀ z : Fin 1 → TangentSpace (𝓡 n) x.1,
        evalMatForm A (h • x.1) (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x.1 (z i)) =
          (ρ h).1 * evalMatForm A x.1 z * (ρ h⁻¹).1 := fun z => by
      have hz : ∀ (y : M) (q : Fin 1 → TangentSpace (𝓡 n) y),
          evalMatForm A y q = evalConnForm n A y (q 0) := fun y q => by
        ext a b; change (A a b).toFun y q = (A a b).toFun y (fun _ => q 0)
        congr 1; funext i; rw [Subsingleton.elim i 0]
      rw [hz, hz]; exact hA h x.1 (z 0)
    have hmw : evalMatForm (matWedge A (csWordForm A ε)) (h • x.1)
        (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x.1
          (v (Fin.cast (Nat.add_comm 1 (2 * m)) i)).1) =
        (ρ h).1 * evalMatForm (matWedge A (csWordForm A ε)) x.1
          (fun i => (v (Fin.cast (Nat.add_comm 1 (2 * m)) i)).1) * (ρ h⁻¹).1 := by
      let u0 : Fin (1 + 2 * m) → TangentSpace (𝓡 n) x.1 :=
        fun i => (v (Fin.cast (Nat.add_comm 1 (2 * m)) i)).1
      let u1 : Fin (1 + 2 * m) → TangentSpace (𝓡 n) (h • x.1) :=
        fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x.1 (u0 i)
      have h1 := evalMatForm_matWedge A (csWordForm A ε) (h • x.1) u1
      have h2 := matFormWedge_congr hA_pb
        (fun z => invConn_pullback_csWord hG hA h ε x.1 z) u0
      have h3 := matFormWedge_conj (ρ h).1 (ρ h⁻¹).1 hhh
        (evalMatForm A x.1) (evalMatForm (csWordForm A ε) x.1) u0
      have h4 := congrArg (fun M0 => (ρ h).1 * M0 * (ρ h⁻¹).1)
        (evalMatForm_matWedge A (csWordForm A ε) x.1 u0).symm
      exact h1.trans (h2.trans (h3.trans h4))
    rw [hweq, hmw, hconj]
    set X := evalMatForm (matWedge A (csWordForm A ε)) x.1
      (fun i => (v (Fin.cast (Nat.add_comm 1 (2 * m)) i)).1)
    calc ((ρ h).1 * (ρ g).1 * (ρ h⁻¹).1 * ((ρ h).1 * X * (ρ h⁻¹).1)).trace
        = ((ρ h).1 * ((ρ g).1 * (((ρ h⁻¹).1 * (ρ h).1) * X)) * (ρ h⁻¹).1).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((ρ h⁻¹).1 * ((ρ h).1 * ((ρ g).1 * X))).trace := by
            rw [hhh, Matrix.one_mul, Matrix.trace_mul_comm]
      _ = ((ρ g).1 * X).trace := by rw [← Matrix.mul_assoc, hhh, Matrix.one_mul]
  change (csGlobalForm (ρ (h * g * h⁻¹)).1 A m).toFun (h • x.1) (fun i => (w i).1) =
    (csGlobalForm (ρ g).1 A m).toFun x.1 (fun i => (v i).1)
  let c0 : ℂ := (((m + 1).factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ (m + 1) *
    ((m + 1 : ℕ) : ℂ)
  have heval : ∀ (C0 : Matrix (Fin r) (Fin r) ℂ) (y : M)
      (z : Fin (2 * m + 1) → TangentSpace (𝓡 n) y),
      (csGlobalForm C0 A m).toFun y z = c0 * ∑ ε : Fin m → Bool,
        (((csWordDeg ε + 1 : ℕ) : ℂ)⁻¹) *
          (C0 * evalMatForm (matWedge A (csWordForm A ε)) y
            (fun i => z (Fin.cast (Nat.add_comm 1 (2 * m)) i))).trace := fun C0 y z => by
    dsimp only [csGlobalForm]
    change c0 * (DiffForm.toFun (∑ ε : Fin m → Bool, _) y z) = _
    rw [sum_toFun_apply]; congr 1; refine Finset.sum_congr rfl fun ε _ => ?_
    change (((csWordDeg ε + 1 : ℕ) : ℂ)⁻¹) * (castForm _ _).toFun y z = _
    rw [castForm_apply, sum_toFun_apply]; congr 1
    simp only [sum_toFun_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, evalMatForm,
      Matrix.of_apply]; rfl
  rw [heval, heval]; congr 1; exact Finset.sum_congr rfl fun ε _ => by rw [hterm ε]

noncomputable def chernGlobalForm {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (C : Matrix (Fin r) (Fin r) ℂ) (A : MatForm n M r 1) (p : ℕ) :
    DiffForm n M (2 * p) :=
  (((p.factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ p) •
    ∑ a : Fin r, ∑ b : Fin r, C a b • (curvPowForm A p) b a

lemma chernGlobalForm_apply {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ) (A : MatForm n M r 1)
    (g : G) (p : ℕ) (x : fixedSet (M := M) g) (v : Fin (2 * p) → fixedTangent n g x) :
    (restrictToFixed g (chernGlobalForm (ρ g).1 A p)).toFun x v =
      equivariantChernCharVal n ρ A g p x v := by
  change (((p.factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ p) *
      (∑ a : Fin r, ∑ b : Fin r, (ρ g).1 a b • (curvPowForm A p) b a).toFun x.1
        (fun i => (v i).1) = _
  simp only [sum_toFun_apply, equivariantChernCharVal, ← evalMatForm_curvPowForm,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, evalMatForm, Matrix.of_apply]
  rfl

lemma chernGlobalForm_delocInvariant {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ} {A : MatForm n M r 1}
    (hA : IsInvariantConnection n ρ A) (p : ℕ) :
    IsDelocalizedInvariant n (fun g => restrictToFixed g (chernGlobalForm (ρ g).1 A p)) := by
  intro g h x hx' v w hw
  rw [chernGlobalForm_apply, chernGlobalForm_apply]
  dsimp only [equivariantChernCharVal]; congr 1
  have hhh : (ρ h⁻¹).1 * (ρ h).1 = 1 := by
    rw [map_inv]; exact (ρ _).inv_val
  have hweq : (fun i => (w i).1) = fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x.1 (v i).1 :=
    funext hw
  rw [hweq, invConn_pullback_curvPow hG hA h p x.1,
    show (ρ (h * g * h⁻¹)).1 = (ρ h).1 * (ρ g).1 * (ρ h⁻¹).1 by simp only [map_mul]; rfl]
  set X := curvatureWedgePow n A x.1 p (fun i => (v i).1)
  calc ((ρ h).1 * (ρ g).1 * (ρ h⁻¹).1 * ((ρ h).1 * X * (ρ h⁻¹).1)).trace
      = ((ρ h).1 * ((ρ g).1 * (((ρ h⁻¹).1 * (ρ h).1) * X)) * (ρ h⁻¹).1).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((ρ h⁻¹).1 * ((ρ h).1 * ((ρ g).1 * X))).trace := by
          rw [hhh, Matrix.one_mul, Matrix.trace_mul_comm]
    _ = ((ρ g).1 * X).trace := by rw [← Matrix.mul_assoc, hhh, Matrix.one_mul]

structure InvConnPkg (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (G : Type v) [Group G] [MulAction G M] where
  r : ℕ
  ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ
  A : MatForm n M r 1
  inv : IsInvariantConnection n ρ A

lemma chern_sub_trivial_zero {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ) (A : MatForm n M r 1)
    (g : G) (x : fixedSet (M := M) g) (v : Fin (2 * 0) → fixedTangent n g x) :
    equivariantChernCharVal n ρ A g 0 x v -
      equivariantChernCharVal n ρ (trivialConnForm n M r) g 0 x v = 0 := by
  simp [equivariantChernCharVal, curvatureWedgePow]

lemma chern_trivial_succ {n r : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin r) ℂ)
    (g : G) (p : ℕ) (x : fixedSet (M := M) g) (v : Fin (2 * (p + 1)) → fixedTangent n g x) :
    equivariantChernCharVal n ρ (trivialConnForm n M r) g (p + 1) x v = 0 := by
  have hcurv0 : ∀ u : Fin 2 → TangentSpace (𝓡 n) x.1,
      curvatureVal n (trivialConnForm n M r) x.1 u = 0 := fun u => by
    have hev : ∀ w, evalConnForm n (trivialConnForm n M r) x.1 w = 0 := fun _ => by ext a b; rfl
    have hd : (Matrix.of fun a b : Fin r =>
        extDerivVal n (trivialConnForm n M r a b).toFun x.1 u) = 0 := by
      ext a b
      have htf : (trivialConnForm n M r a b).toFun = (0 : DiffForm n M 1).toFun := rfl
      change extDerivVal n (trivialConnForm n M r a b).toFun x.1 u = 0
      rw [htf, ← extDeriv_apply]; exact extDeriv_zero (n := n) (M := M) (k := 1) x.1 u
    simp [curvatureVal, hd, hev]
  dsimp only [equivariantChernCharVal, curvatureWedgePow]
  rw [matFormWedge_congr (fun _ => rfl) hcurv0]
  simp [matFormWedge]

noncomputable def zeroConnPkg (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (G : Type v) [Group G] [MulAction G M] :
    InvConnPkg n M G where
  r := 0
  ρ := 1
  A := trivialConnForm n M 0
  inv _ _ _ := Matrix.ext fun a => Fin.elim0 a

lemma zeroConnPkg_chern {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M]
    (g : G) (p : ℕ) (x : fixedSet (M := M) g) (v : Fin (2 * p) → fixedTangent n g x) :
    equivariantChernCharVal n (zeroConnPkg n M G).ρ (zeroConnPkg n M G).A g p x v = 0 := by
  dsimp only [zeroConnPkg, equivariantChernCharVal, Matrix.trace, Matrix.diag]; simp

noncomputable def blockDiagMat {r₁ r₂ : ℕ} (X : Matrix (Fin r₁) (Fin r₁) ℂ)
    (Y : Matrix (Fin r₂) (Fin r₂) ℂ) : Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)

lemma blockDiagMat_one (r₁ r₂ : ℕ) :
    blockDiagMat (1 : Matrix (Fin r₁) (Fin r₁) ℂ) (1 : Matrix (Fin r₂) (Fin r₂) ℂ) = 1 := by
  ext a b
  simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.fromBlocks_one, Matrix.one_apply, Equiv.apply_eq_iff_eq]

lemma blockDiagMat_mul {r₁ r₂ : ℕ} (X₁ X₂ : Matrix (Fin r₁) (Fin r₁) ℂ)
    (Y₁ Y₂ : Matrix (Fin r₂) (Fin r₂) ℂ) :
    blockDiagMat X₁ Y₁ * blockDiagMat X₂ Y₂ = blockDiagMat (X₁ * X₂) (Y₁ * Y₂) := by
  ext a b
  simp only [blockDiagMat, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine (Fintype.sum_equiv finSumFinEquiv.symm _
    (fun s => Matrix.fromBlocks X₁ 0 0 Y₁ (finSumFinEquiv.symm a) s *
      Matrix.fromBlocks X₂ 0 0 Y₂ s (finSumFinEquiv.symm b)) (fun _ => rfl)).trans ?_
  change (Matrix.fromBlocks X₁ 0 0 Y₁ * Matrix.fromBlocks X₂ 0 0 Y₂)
    (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) = _
  rw [Matrix.fromBlocks_multiply]; simp

lemma blockDiagMat_add {r₁ r₂ : ℕ} (X₁ X₂ : Matrix (Fin r₁) (Fin r₁) ℂ)
    (Y₁ Y₂ : Matrix (Fin r₂) (Fin r₂) ℂ) :
    blockDiagMat X₁ Y₁ + blockDiagMat X₂ Y₂ = blockDiagMat (X₁ + X₂) (Y₁ + Y₂) := by
  ext a b
  dsimp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp [Matrix.fromBlocks]

lemma blockDiagMat_sub {r₁ r₂ : ℕ} (X₁ X₂ : Matrix (Fin r₁) (Fin r₁) ℂ)
    (Y₁ Y₂ : Matrix (Fin r₂) (Fin r₂) ℂ) :
    blockDiagMat X₁ Y₁ - blockDiagMat X₂ Y₂ = blockDiagMat (X₁ - X₂) (Y₁ - Y₂) := by
  ext a b
  dsimp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp [Matrix.fromBlocks]

lemma blockDiagMat_smul {r₁ r₂ : ℕ} (c : ℂ) (X : Matrix (Fin r₁) (Fin r₁) ℂ)
    (Y : Matrix (Fin r₂) (Fin r₂) ℂ) :
    c • blockDiagMat X Y = blockDiagMat (c • X) (c • Y) := by
  ext a b
  dsimp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> simp [Matrix.fromBlocks]

lemma blockDiagMat_sum {r₁ r₂ : ℕ} {ι : Type*} (s : Finset ι)
    (X : ι → Matrix (Fin r₁) (Fin r₁) ℂ) (Y : ι → Matrix (Fin r₂) (Fin r₂) ℂ) :
    (∑ i ∈ s, blockDiagMat (X i) (Y i)) = blockDiagMat (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext a b; cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;>
      simp [blockDiagMat]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih, blockDiagMat_add]

lemma blockDiagMat_trace {r₁ r₂ : ℕ} (X : Matrix (Fin r₁) (Fin r₁) ℂ)
    (Y : Matrix (Fin r₂) (Fin r₂) ℂ) :
    (blockDiagMat X Y).trace = X.trace + Y.trace := by
  simp only [Matrix.trace, Matrix.diag, blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  refine (Fintype.sum_equiv finSumFinEquiv.symm _
    (fun s => Matrix.fromBlocks X 0 0 Y s s) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sum_type]; rfl

noncomputable def directSumPkg {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M]
    (E₁ E₂ : InvConnPkg n M G) : InvConnPkg n M G where
  r := E₁.r + E₂.r
  ρ :=
    { toFun := fun g =>
        { val := blockDiagMat (E₁.ρ g).1 (E₂.ρ g).1
          inv := blockDiagMat (E₁.ρ g⁻¹).1 (E₂.ρ g⁻¹).1
          val_inv := by
            rw [blockDiagMat_mul, show (E₁.ρ g⁻¹).1 = (E₁.ρ g).inv by rw [map_inv]; rfl,
              show (E₂.ρ g⁻¹).1 = (E₂.ρ g).inv by rw [map_inv]; rfl,
              (E₁.ρ g).val_inv, (E₂.ρ g).val_inv, blockDiagMat_one]
          inv_val := by
            rw [blockDiagMat_mul, show (E₁.ρ g⁻¹).1 = (E₁.ρ g).inv by rw [map_inv]; rfl,
              show (E₂.ρ g⁻¹).1 = (E₂.ρ g).inv by rw [map_inv]; rfl,
              (E₁.ρ g).inv_val, (E₂.ρ g).inv_val, blockDiagMat_one] }
      map_one' :=
        Units.ext (by change blockDiagMat (E₁.ρ 1).1 (E₂.ρ 1).1 = 1; simp [blockDiagMat_one])
      map_mul' := fun g h => Units.ext (by
        change blockDiagMat (E₁.ρ (g * h)).1 (E₂.ρ (g * h)).1 =
          blockDiagMat (E₁.ρ g).1 (E₂.ρ g).1 * blockDiagMat (E₁.ρ h).1 (E₂.ρ h).1
        rw [blockDiagMat_mul, map_mul, map_mul]; rfl) }
  A := Matrix.of fun a b =>
    match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
    | Sum.inl i, Sum.inl j => E₁.A i j
    | Sum.inr i, Sum.inr j => E₂.A i j
    | _, _ => 0
  inv g x v := by
    have hev : ∀ (y : M) (w : TangentSpace (𝓡 n) y),
        evalConnForm n (Matrix.of fun a b : Fin (E₁.r + E₂.r) =>
          match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
          | Sum.inl i, Sum.inl j => E₁.A i j
          | Sum.inr i, Sum.inr j => E₂.A i j
          | _, _ => 0) y w =
        blockDiagMat (evalConnForm n E₁.A y w) (evalConnForm n E₂.A y w) := fun y w => by
      ext a b
      dsimp only [evalConnForm, blockDiagMat, Matrix.of_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply]
      cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> rfl
    rw [hev, hev, E₁.inv g x v, E₂.inv g x v]
    change _ = blockDiagMat (E₁.ρ g).1 (E₂.ρ g).1 * _ * blockDiagMat (E₁.ρ g⁻¹).1 (E₂.ρ g⁻¹).1
    rw [blockDiagMat_mul, blockDiagMat_mul]

lemma directSumPkg_chern {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M]
    (E₁ E₂ : InvConnPkg n M G) (g : G) (p : ℕ)
    (x : fixedSet (M := M) g) (v : Fin (2 * p) → fixedTangent n g x) :
    equivariantChernCharVal n (directSumPkg E₁ E₂).ρ (directSumPkg E₁ E₂).A g p x v =
      equivariantChernCharVal n E₁.ρ E₁.A g p x v +
        equivariantChernCharVal n E₂.ρ E₂.A g p x v := by
  have hev : ∀ w : TangentSpace (𝓡 n) x.1,
      evalConnForm n (directSumPkg E₁ E₂).A x.1 w =
        blockDiagMat (evalConnForm n E₁.A x.1 w) (evalConnForm n E₂.A x.1 w) := fun w => by
    ext a b
    change ((directSumPkg E₁ E₂).A a b).toFun x.1 (fun _ => w) =
      Matrix.fromBlocks (evalConnForm n E₁.A x.1 w) 0 0 (evalConnForm n E₂.A x.1 w)
        (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
    have hda : (directSumPkg E₁ E₂).A a b =
        match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
        | Sum.inl i, Sum.inl j => E₁.A i j
        | Sum.inr i, Sum.inr j => E₂.A i j
        | _, _ => 0 := rfl
    rw [hda]
    cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b <;> rfl
  have hcurv : ∀ u : Fin 2 → TangentSpace (𝓡 n) x.1,
      curvatureVal n (directSumPkg E₁ E₂).A x.1 u =
        blockDiagMat (curvatureVal n E₁.A x.1 u) (curvatureVal n E₂.A x.1 u) := fun u => by
    have hd : (Matrix.of fun a b => extDerivVal n ((directSumPkg E₁ E₂).A a b).toFun x.1 u) =
        blockDiagMat (Matrix.of fun a b => extDerivVal n (E₁.A a b).toFun x.1 u)
          (Matrix.of fun a b => extDerivVal n (E₂.A a b).toFun x.1 u) := by
      ext a b
      change extDerivVal n ((directSumPkg E₁ E₂).A a b).toFun x.1 u =
        Matrix.fromBlocks (Matrix.of fun a b => extDerivVal n (E₁.A a b).toFun x.1 u) 0 0
          (Matrix.of fun a b => extDerivVal n (E₂.A a b).toFun x.1 u)
          (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
      have hda : (directSumPkg E₁ E₂).A a b =
          match finSumFinEquiv.symm a, finSumFinEquiv.symm b with
          | Sum.inl i, Sum.inl j => E₁.A i j
          | Sum.inr i, Sum.inr j => E₂.A i j
          | _, _ => 0 := rfl
      rw [hda]
      cases finSumFinEquiv.symm a <;> cases finSumFinEquiv.symm b
      · rfl
      · exact (extDeriv_apply (0 : DiffForm n M 1) x.1 u).symm.trans (extDeriv_zero x.1 u)
      · exact (extDeriv_apply (0 : DiffForm n M 1) x.1 u).symm.trans (extDeriv_zero x.1 u)
      · rfl
    change (Matrix.of fun a b => extDerivVal n ((directSumPkg E₁ E₂).A a b).toFun x.1 u) +
        (evalConnForm n (directSumPkg E₁ E₂).A x.1 (u 0) *
          evalConnForm n (directSumPkg E₁ E₂).A x.1 (u 1) -
        evalConnForm n (directSumPkg E₁ E₂).A x.1 (u 1) *
          evalConnForm n (directSumPkg E₁ E₂).A x.1 (u 0)) = _
    rw [hd, hev (u 0), hev (u 1)]
    have hsub : blockDiagMat (evalConnForm n E₁.A x.1 (u 0)) (evalConnForm n E₂.A x.1 (u 0)) *
          blockDiagMat (evalConnForm n E₁.A x.1 (u 1)) (evalConnForm n E₂.A x.1 (u 1)) -
        blockDiagMat (evalConnForm n E₁.A x.1 (u 1)) (evalConnForm n E₂.A x.1 (u 1)) *
          blockDiagMat (evalConnForm n E₁.A x.1 (u 0)) (evalConnForm n E₂.A x.1 (u 0)) =
        blockDiagMat
          (evalConnForm n E₁.A x.1 (u 0) * evalConnForm n E₁.A x.1 (u 1) -
            evalConnForm n E₁.A x.1 (u 1) * evalConnForm n E₁.A x.1 (u 0))
          (evalConnForm n E₂.A x.1 (u 0) * evalConnForm n E₂.A x.1 (u 1) -
            evalConnForm n E₂.A x.1 (u 1) * evalConnForm n E₂.A x.1 (u 0)) :=
      (congrArg₂ (· - ·) (blockDiagMat_mul _ _ _ _) (blockDiagMat_mul _ _ _ _)).trans
        (blockDiagMat_sub _ _ _ _)
    exact (congrArg₂ (HAdd.hAdd (α := Matrix (Fin (E₁.r + E₂.r)) (Fin (E₁.r + E₂.r)) ℂ))
      rfl hsub).trans (blockDiagMat_add _ _ _ _)
  have hpow : ∀ (q : ℕ) (u : Fin (2 * q) → TangentSpace (𝓡 n) x.1),
      curvatureWedgePow n (directSumPkg E₁ E₂).A x.1 q u =
        blockDiagMat (curvatureWedgePow n E₁.A x.1 q u)
          (curvatureWedgePow n E₂.A x.1 q u) := by
    intro q; induction q with
    | zero => intro _; exact (blockDiagMat_one E₁.r E₂.r).symm
    | succ q ih =>
      intro u
      change matFormWedge (curvatureWedgePow n (directSumPkg E₁ E₂).A x.1 q)
        (curvatureVal n (directSumPkg E₁ E₂).A x.1) u = _
      dsimp only [matFormWedge]
      have hterm : ∀ σ : Equiv.Perm (Fin (2 * q + 2)),
          Equiv.Perm.sign σ •
            (curvatureWedgePow n (directSumPkg E₁ E₂).A x.1 q
                (fun i => u (σ (Fin.castAdd 2 i))) *
              curvatureVal n (directSumPkg E₁ E₂).A x.1
                (fun j => u (σ (Fin.natAdd (2 * q) j)))) =
          blockDiagMat
            (Equiv.Perm.sign σ •
              (curvatureWedgePow n E₁.A x.1 q (fun i => u (σ (Fin.castAdd 2 i))) *
                curvatureVal n E₁.A x.1 (fun j => u (σ (Fin.natAdd (2 * q) j)))))
            (Equiv.Perm.sign σ •
              (curvatureWedgePow n E₂.A x.1 q (fun i => u (σ (Fin.castAdd 2 i))) *
                curvatureVal n E₂.A x.1 (fun j => u (σ (Fin.natAdd (2 * q) j))))) := fun σ => by
        have hz1 := zsmul_mat_eq (Equiv.Perm.sign σ)
          (curvatureWedgePow n (directSumPkg E₁ E₂).A x.1 q (fun i => u (σ (Fin.castAdd 2 i))) *
            curvatureVal n (directSumPkg E₁ E₂).A x.1 (fun j => u (σ (Fin.natAdd (2 * q) j))))
        have hz2 := zsmul_mat_eq (Equiv.Perm.sign σ)
          (curvatureWedgePow n E₁.A x.1 q (fun i => u (σ (Fin.castAdd 2 i))) *
            curvatureVal n E₁.A x.1 (fun j => u (σ (Fin.natAdd (2 * q) j))))
        have hz3 := zsmul_mat_eq (Equiv.Perm.sign σ)
          (curvatureWedgePow n E₂.A x.1 q (fun i => u (σ (Fin.castAdd 2 i))) *
            curvatureVal n E₂.A x.1 (fun j => u (σ (Fin.natAdd (2 * q) j))))
        change ((Equiv.Perm.sign σ : ℤ) • _) = blockDiagMat ((Equiv.Perm.sign σ : ℤ) • _)
          ((Equiv.Perm.sign σ : ℤ) • _)
        refine hz1.trans ((?_
          : (((Equiv.Perm.sign σ : ℤ) : ℂ) • _) =
              blockDiagMat (((Equiv.Perm.sign σ : ℤ) : ℂ) • _)
                (((Equiv.Perm.sign σ : ℤ) : ℂ) • _)).trans
          (congrArg₂ blockDiagMat hz2.symm hz3.symm))
        rw [ih, hcurv]
        exact (congrArg (((Equiv.Perm.sign σ : ℤ) : ℂ) • ·) (blockDiagMat_mul _ _ _ _)).trans
          (blockDiagMat_smul _ _ _)
      have hsum_eq :=
        (Finset.sum_congr (rfl : (Finset.univ : Finset (Equiv.Perm (Fin (2 * q + 2)))) = _)
        fun σ _ => hterm σ).trans (blockDiagMat_sum _ _ _)
      exact (congrArg ((((2 * q).factorial * (2 : ℕ).factorial : ℕ) : ℂ)⁻¹ • ·) hsum_eq).trans
        (blockDiagMat_smul _ _ _)
  dsimp only [equivariantChernCharVal]; rw [hpow]
  change _ * (blockDiagMat (E₁.ρ g).1 (E₂.ρ g).1 * _).trace = _
  rw [blockDiagMat_mul, blockDiagMat_trace, mul_add]

lemma finsetSumPkg {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M]
    {ι : Type*} (s : Finset ι) (F : ι → InvConnPkg n M G) :
    ∃ E : InvConnPkg n M G, ∀ (g : G) (p : ℕ) (x : fixedSet (M := M) g)
      (v : Fin (2 * p) → fixedTangent n g x),
      equivariantChernCharVal n E.ρ E.A g p x v =
        ∑ i ∈ s, equivariantChernCharVal n (F i).ρ (F i).A g p x v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨zeroConnPkg n M G, fun g p x v => by simp [zeroConnPkg_chern]⟩
  | @insert a s ha ih =>
    rcases ih with ⟨Es, hEs⟩
    exact ⟨directSumPkg (F a) Es, fun g p x v => by
      rw [Finset.sum_insert ha, directSumPkg_chern, hEs]⟩

end ChernSimonsAndDirectSum

/-! ## Section 3: Exact `p x p` cyclic-shift connection identity -/

section CyclicShiftConnection

open OMA.S_mo_343952

structure PairTuple (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (p : ℕ) where
  F : Fin p → M → ℂ
  G : Fin p → M → ℂ
  hF : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (F j)
  hG : ∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (G j)

def PairTuple.IsInv {n p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    {G₀ : Type v} [Group G₀] [MulAction G₀ M] (H : Subgroup G₀) (T : PairTuple n M p) : Prop :=
  ∀ (c : H) (j : Fin p) (x : M), T.F j (c.1 • x) = T.F j x ∧ T.G j (c.1 • x) = T.G j x

noncomputable def PairTuple.alpha {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (T : PairTuple n M p) (j : Fin p) : DiffForm n M 1 :=
  funcSmulForm (T.F j) (T.hF j) (dFunc (T.G j) (T.hG j))

noncomputable def PairTuple.beta {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (T : PairTuple n M p) (j : Fin p) : DiffForm n M 2 :=
  formWedge (dFunc (T.F j) (T.hF j)) (dFunc (T.G j) (T.hG j))

noncomputable def PairTuple.scale {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (c : ℂ) (T : PairTuple n M p) : PairTuple n M p where
  F j x := if j.1 = 0 then c * T.F j x else T.F j x
  G := T.G
  hF j := by
    by_cases h : j.1 = 0
    · simp only [if_pos h]; exact ((ContinuousLinearMap.mul ℝ ℂ) c).contDiff.contMDiff.comp (T.hF j)
    · simp only [if_neg h]; exact T.hF j
  hG := T.hG

noncomputable def tupleWedge {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] :
    ∀ {q : ℕ}, (Fin q → DiffForm n M 2) → DiffForm n M (2 * q)
  | 0, _ => funcToForm (fun _ => 1) contMDiff_const
  | q + 1, β => formWedge (tupleWedge (fun j : Fin q => β j.castSucc)) (β (Fin.last q))

lemma tupleWedge_congr {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] :
    ∀ {q : ℕ} {β₁ β₂ : Fin q → DiffForm n M 2} {x : M},
      (∀ j u, (β₁ j).toFun x u = (β₂ j).toFun x u) →
      ∀ v : Fin (2 * q) → TangentSpace (𝓡 n) x,
        (tupleWedge β₁).toFun x v = (tupleWedge β₂).toFun x v
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, h, v =>
    formWedge_congr (tupleWedge_congr fun j => h j.castSucc) (h (Fin.last _)) v

lemma tupleWedge_perm {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] :
    ∀ {q : ℕ} (β : Fin q → DiffForm n M 2) (σ : Equiv.Perm (Fin q)) (x : M)
      (v : Fin (2 * q) → TangentSpace (𝓡 n) x),
      (tupleWedge (β ∘ σ)).toFun x v = (tupleWedge β).toFun x v
  | 0, _, _, _, _ => rfl
  | 1, β, σ, x, v =>
    tupleWedge_congr (fun j _ => by rw [Function.comp_apply, Subsingleton.elim (σ j) j]) v
  | q + 2, β, σ, x, v => by
    have hadj : ∀ (γ : Fin (q + 2) → DiffForm n M 2)
        (w : Fin (2 * (q + 2)) → TangentSpace (𝓡 n) x),
        (tupleWedge (γ ∘ Equiv.swap (Fin.last (q + 1)) (Fin.castSucc (Fin.last q)))).toFun x w =
          (tupleWedge γ).toFun x w := fun γ w => by
      let sw := Equiv.swap (Fin.last (q + 1)) (Fin.castSucc (Fin.last q))
      have hpre : ∀ j : Fin q, sw j.castSucc.castSucc = j.castSucc.castSucc := fun j =>
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)
          (fun h => (Fin.castSucc_ne_last j) (Fin.castSucc_inj.mp h))
      simp only [tupleWedge, Function.comp_apply]
      rw [show sw (Fin.last (q + 1)) = (Fin.last q).castSucc from Equiv.swap_apply_left _ _,
        show sw (Fin.last q).castSucc = Fin.last (q + 1) from Equiv.swap_apply_right _ _,
        formWedge_congr (fun u => formWedge_congr
          (tupleWedge_congr (β₁ := fun j : Fin q => γ (sw j.castSucc.castSucc))
            (β₂ := fun j : Fin q => γ j.castSucc.castSucc) (fun j _ => by rw [hpre j]))
          (fun _ => rfl) u) (fun _ => rfl),
        formWedge_assoc, formWedge_assoc]
      refine formWedge_congr (fun _ => rfl) (fun u => ?_) _
      rw [formWedge_comm]; norm_num
    let τ : Equiv.Perm (Fin (q + 2)) := Equiv.swap (σ (Fin.last (q + 1))) (Fin.last (q + 1))
    let ρ' : Equiv.Perm (Fin (q + 2)) := τ * σ
    have hρ_last : ρ' (Fin.last (q + 1)) = Fin.last (q + 1) := by
      simp [ρ', τ, Equiv.Perm.mul_apply]
    have hρ_lt : ∀ j : Fin (q + 1), ρ' j.castSucc ≠ Fin.last (q + 1) := fun j he =>
      Fin.castSucc_ne_last j (ρ'.injective (he.trans hρ_last.symm))
    let ρ₀_fn : Fin (q + 1) → Fin (q + 1) := fun j =>
      ⟨(ρ' j.castSucc).1, lt_of_le_of_ne (Nat.le_of_lt_succ (ρ' j.castSucc).2)
        (Fin.val_ne_of_ne (hρ_lt j))⟩
    have hρ₀_cast : ∀ j : Fin (q + 1), (ρ₀_fn j).castSucc = ρ' j.castSucc := fun _ => Fin.ext rfl
    have hρ₀_inj : Function.Injective ρ₀_fn := fun a b hab =>
      Fin.castSucc_inj.mp (ρ'.injective (by rw [← hρ₀_cast, ← hρ₀_cast, hab]))
    let ρ₀ : Equiv.Perm (Fin (q + 1)) :=
      Equiv.ofBijective ρ₀_fn (Finite.injective_iff_bijective.mp hρ₀_inj)
    have hfix : ∀ (γ : Fin (q + 2) → DiffForm n M 2)
        (w : Fin (2 * (q + 2)) → TangentSpace (𝓡 n) x),
        (tupleWedge (γ ∘ ρ')).toFun x w = (tupleWedge γ).toFun x w := fun γ w => by
      simp only [tupleWedge]
      have h1 : (fun j : Fin (q + 1) => (γ ∘ ρ') j.castSucc) =
          (fun j : Fin (q + 1) => γ j.castSucc) ∘ ρ₀ :=
        funext fun j => congrArg γ (hρ₀_cast j).symm
      have hinit' : ∀ u, (tupleWedge fun j : Fin (q + 1) => (γ ∘ ρ') j.castSucc).toFun x u =
          (tupleWedge fun j : Fin (q + 1) => γ j.castSucc).toFun x u := fun u =>
        (congrArg (fun f => (tupleWedge f).toFun x u) h1).trans (tupleWedge_perm _ ρ₀ x u)
      exact formWedge_congr hinit'
        (fun u => by change (γ (ρ' (Fin.last (q + 1)))).toFun x u = _; rw [hρ_last]) w
    have hswap_last : ∀ (a : Fin (q + 2)) (γ : Fin (q + 2) → DiffForm n M 2)
        (w : Fin (2 * (q + 2)) → TangentSpace (𝓡 n) x),
        (tupleWedge (γ ∘ Equiv.swap a (Fin.last (q + 1)))).toFun x w =
          (tupleWedge γ).toFun x w := fun a γ w => by
      by_cases ha : a = Fin.last (q + 1)
      · rw [ha, Equiv.swap_self]; rfl
      · by_cases ha2 : a = (Fin.last q).castSucc
        · rw [ha2, Equiv.swap_comm]; exact hadj γ w
        · let b : Fin (q + 2) := (Fin.last q).castSucc
          let a₀ : Fin (q + 1) :=
            ⟨a.1, lt_of_le_of_ne (Nat.le_of_lt_succ a.2) (Fin.val_ne_of_ne ha)⟩
          let s1 : Equiv.Perm (Fin (q + 1)) := Equiv.swap a₀ (Fin.last q)
          let s1' : Equiv.Perm (Fin (q + 2)) := Equiv.swap a b
          have hs1_fix : ∀ (δ : Fin (q + 2) → DiffForm n M 2)
              (u : Fin (2 * (q + 2)) → TangentSpace (𝓡 n) x),
              (tupleWedge (δ ∘ s1')).toFun x u = (tupleWedge δ).toFun x u := fun δ u => by
            simp only [tupleWedge]
            have hlast : (δ ∘ s1') (Fin.last (q + 1)) = δ (Fin.last (q + 1)) :=
              congrArg δ (Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Fin.castSucc_ne_last _).symm)
            have hinit : (fun j : Fin (q + 1) => (δ ∘ s1') j.castSucc) =
                (fun j : Fin (q + 1) => δ j.castSucc) ∘ s1 := funext fun j => by
              dsimp only [Function.comp_apply, s1, s1', b]; congr 1
              by_cases hj1 : j = a₀
              · rw [hj1, Equiv.swap_apply_left, show a₀.castSucc = a from Fin.ext rfl,
                  Equiv.swap_apply_left]
              · by_cases hj2 : j = Fin.last q
                · rw [hj2, Equiv.swap_apply_right, Equiv.swap_apply_right]; rfl
                · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, Equiv.swap_apply_of_ne_of_ne
                    (fun h => hj1 (Fin.ext (by have := congrArg Fin.val h; exact this)))
                    (fun h => hj2 (Fin.ext (by have := congrArg Fin.val h; exact this)))]
            exact formWedge_congr
              (fun z => (congrArg (fun f => (tupleWedge f).toFun x z) hinit).trans
                (tupleWedge_perm _ s1 x z))
              (fun z => congrArg (fun f => f.toFun x z) hlast) u
          have hdecomp : Equiv.swap a (Fin.last (q + 1)) =
              s1' * Equiv.swap (Fin.last (q + 1)) b * s1' := by
            ext i; dsimp only [Equiv.Perm.mul_apply, s1', b]
            by_cases h1 : i = a
            · subst h1
              rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Fin.castSucc_ne_last _).symm]
            · by_cases h2 : i = b
              · subst h2
                rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm ha2) (Fin.castSucc_ne_last _),
                  Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha ha2,
                  Equiv.swap_apply_left]
              · by_cases h3 : i = Fin.last (q + 1)
                · subst h3
                  rw [Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Fin.castSucc_ne_last _).symm,
                    Equiv.swap_apply_left, Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h1 h2,
                    Equiv.swap_apply_of_ne_of_ne h3 h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
          rw [hdecomp]
          have hcomp : ∀ (f g : Equiv.Perm (Fin (q + 2))) (δ : Fin (q + 2) → DiffForm n M 2),
              δ ∘ (f * g) = (δ ∘ f) ∘ g := fun _ _ _ => rfl
          rw [hcomp, hcomp]
          exact (hs1_fix _ w).trans ((hadj (γ ∘ s1') w).trans (hs1_fix γ w))
    have hβσ : β ∘ σ = (β ∘ τ) ∘ ρ' := funext fun i => by simp [ρ', τ]
    rw [hβσ, hfix (β ∘ τ) v, hswap_last _ β v]

lemma tupleWedge_scale {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (hp : 1 ≤ p) (c : ℂ) (T : PairTuple n M p) (x : M)
    (v : Fin (2 * p) → TangentSpace (𝓡 n) x) :
    (tupleWedge (T.scale c).beta).toFun x v = c * (tupleWedge T.beta).toFun x v := by
  have hbeta0 : ∀ (j : Fin p) (u : Fin 2 → TangentSpace (𝓡 n) x),
      ((T.scale c).beta j).toFun x u =
        (if j.1 = 0 then c else 1) * (T.beta j).toFun x u := fun j u => by
    by_cases hj : j.1 = 0
    · rw [if_pos hj]
      have hd : dFunc ((T.scale c).F j) ((T.scale c).hF j) = c • dFunc (T.F j) (T.hF j) := by
        apply diffForm_ext; intro y z
        have hf0 : funcToForm ((T.scale c).F j) ((T.scale c).hF j) =
            c • funcToForm (T.F j) (T.hF j) := by
          apply diffForm_ext; intro y' _; change (if j.1 = 0 then _ else _) = _
          rw [if_pos hj]; rfl
        change (extDeriv (funcToForm ((T.scale c).F j) _)).toFun y z = _
        rw [hf0, extDeriv_smul]; rfl
      have hGeq : dFunc ((T.scale c).G j) ((T.scale c).hG j) = dFunc (T.G j) (T.hG j) := rfl
      change (formWedge (dFunc ((T.scale c).F j) ((T.scale c).hF j))
        (dFunc ((T.scale c).G j) ((T.scale c).hG j))).toFun x u = _
      rw [hd, hGeq]
      exact formWedge_smul_left c (dFunc (T.F j) (T.hF j)) (dFunc (T.G j) (T.hG j)) x u
    · rw [if_neg hj, one_mul]
      have hf0 : funcToForm ((T.scale c).F j) ((T.scale c).hF j) =
          funcToForm (T.F j) (T.hF j) := by
        apply diffForm_ext; intro y' _; change (if j.1 = 0 then _ else _) = _
        rw [if_neg hj]; rfl
      dsimp only [PairTuple.beta, dFunc]; rw [hf0]; rfl
  have haux : ∀ {q : ℕ} (hq : 1 ≤ q) (β₁ β₂ : Fin q → DiffForm n M 2),
      (∀ j u, (β₁ j).toFun x u = (if j.1 = 0 then c else 1) * (β₂ j).toFun x u) →
      ∀ w : Fin (2 * q) → TangentSpace (𝓡 n) x,
        (tupleWedge β₁).toFun x w = c * (tupleWedge β₂).toFun x w := by
    intro q; induction q with
    | zero => intro hq; omega
    | succ q ih =>
      intro _ β₁ β₂ hβ w
      cases q with
      | zero =>
        dsimp only [tupleWedge]
        rw [formWedge_zero_left, formWedge_zero_left, hβ (Fin.last 0)]
        simp only [Fin.last, ↓reduceIte]; ring
      | succ q' =>
        change (formWedge (tupleWedge fun j : Fin (q' + 1) => β₁ j.castSucc)
            (β₁ (Fin.last (q' + 1)))).toFun x w =
          c * (formWedge (tupleWedge fun j : Fin (q' + 1) => β₂ j.castSucc)
            (β₂ (Fin.last (q' + 1)))).toFun x w
        have hlast : ∀ u, (β₁ (Fin.last (q' + 1))).toFun x u =
            (β₂ (Fin.last (q' + 1))).toFun x u := fun u => by rw [hβ]; simp [Fin.last]
        have hinit : ∀ u, (tupleWedge fun j : Fin (q' + 1) => β₁ j.castSucc).toFun x u =
            (c • tupleWedge fun j : Fin (q' + 1) => β₂ j.castSucc).toFun x u := fun u =>
          ih (Nat.succ_pos q') _ _ (fun j z => hβ j.castSucc z) u
        rw [formWedge_congr hinit hlast, formWedge_smul_left]
  exact haux hp _ _ hbeta0 v

def carries {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (θ : DiffForm n M 1) (γ : DiffForm n M k) : Prop :=
  ∃ (m : ℕ) (hk : 1 + m = k) (δ : DiffForm n M m),
    ∀ (x : M) (v : Fin k → TangentSpace (𝓡 n) x),
      γ.toFun x v = (formWedge θ δ).toFun x (fun i => v (Fin.cast hk i))

lemma carries_smul_one {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (f : M → ℂ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f) (θ : DiffForm n M 1) :
    carries θ (funcSmulForm f hf θ) := by
  refine ⟨0, rfl, funcToForm f hf, fun x v => ?_⟩
  rw [formWedge_comm, formWedge_zero_left]
  simp only [mul_zero, pow_zero, one_mul, funcSmulForm, funcToForm]
  exact congrArg (f x * ·) (congrArg (θ.toFun x) (funext fun i => congrArg v (Fin.ext (by simp))))

lemma carries_pairBeta {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (T : PairTuple n M p) (j : Fin p) :
    carries (dFunc (T.G j) (T.hG j)) (T.beta j) := by
  refine ⟨1, rfl, (-1 : ℂ) • dFunc (T.F j) (T.hF j), fun x v => ?_⟩
  dsimp only [PairTuple.beta]
  rw [formWedge_comm, formWedge_smul_right]; norm_num

lemma carries_wedge_left {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {θ : DiffForm n M 1} {γ₁ : DiffForm n M k}
    (h : carries θ γ₁) (γ₂ : DiffForm n M l) :
    carries θ (formWedge γ₁ γ₂) := by
  rcases h with ⟨m, hk, δ, hδ⟩; subst hk
  exact ⟨m + l, (Nat.add_assoc 1 m l).symm, formWedge δ γ₂, fun x v =>
    (formWedge_congr (hδ x) (fun _ => rfl) v).trans (formWedge_assoc θ δ γ₂ x v)⟩

lemma carries_wedge_right {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {θ : DiffForm n M 1} (γ₁ : DiffForm n M k)
    {γ₂ : DiffForm n M l} (h : carries θ γ₂) :
    carries θ (formWedge γ₁ γ₂) := by
  rcases carries_wedge_left h γ₁ with ⟨m, hk, δ, hδ⟩
  refine ⟨m, hk.trans (Nat.add_comm l k), ((-1 : ℂ) ^ (k * l)) • δ, fun x v => ?_⟩
  rw [formWedge_comm, hδ, formWedge_smul_right]; rfl

lemma formWedge_cast_right {n a b c : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (h : b = c) (α : DiffForm n M a) (β : DiffForm n M b)
    (x : M) (w : Fin (a + c) → TangentSpace (𝓡 n) x) :
    (formWedge α (castForm h β)).toFun x w =
      (formWedge α β).toFun x (fun i => w (Fin.cast (congrArg (a + ·) h) i)) := by
  subst h; rfl

lemma formWedge_eq_zero_of_carries {n k l : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {θ : DiffForm n M 1}
    {γ₁ : DiffForm n M k} {γ₂ : DiffForm n M l}
    (h₁ : carries θ γ₁) (h₂ : carries θ γ₂) (x : M)
    (v : Fin (k + l) → TangentSpace (𝓡 n) x) :
    (formWedge γ₁ γ₂).toFun x v = 0 := by
  rcases h₁ with ⟨m₁, hk, δ₁, hδ₁⟩
  rcases h₂ with ⟨m₂, hl, δ₂, hδ₂⟩
  subst hk; subst hl
  rw [formWedge_congr (hδ₁ x) (hδ₂ x), formWedge_comm, formWedge_assoc]
  have h1 : ∀ u, (formWedge θ (formWedge δ₂ (formWedge θ δ₁))).toFun x u =
      (-1 : ℂ) ^ ((1 + m₁) * m₂) *
        (formWedge θ (formWedge (formWedge θ δ₁) δ₂)).toFun x
          (fun i => u (Fin.cast (congrArg (1 + ·) (Nat.add_comm (1 + m₁) m₂)) i)) := fun u => by
    have heq : ∀ w, (formWedge δ₂ (formWedge θ δ₁)).toFun x w =
        ((-1 : ℂ) ^ ((1 + m₁) * m₂) •
          castForm (Nat.add_comm (1 + m₁) m₂) (formWedge (formWedge θ δ₁) δ₂)).toFun x w :=
      fun w => by
        change _ = (-1 : ℂ) ^ ((1 + m₁) * m₂) * (castForm _ _).toFun x w
        rw [formWedge_comm, castForm_apply, Nat.mul_comm]
    rw [formWedge_congr (fun _ => rfl) heq, formWedge_smul_right, formWedge_cast_right]
  have h2 : ∀ u, (formWedge θ (formWedge (formWedge θ δ₁) δ₂)).toFun x u = 0 := fun u => by
    have hsub : ∀ w, (formWedge (formWedge θ δ₁) δ₂).toFun x w =
        (castForm (Nat.add_assoc 1 m₁ m₂).symm (formWedge θ (formWedge δ₁ δ₂))).toFun x w :=
      fun w => by rw [castForm_apply]; exact formWedge_assoc θ δ₁ δ₂ x w
    rw [formWedge_congr (fun _ => rfl) hsub, formWedge_cast_right]
    let w0 := fun i => u (Fin.cast (congrArg (1 + ·) (Nat.add_assoc 1 m₁ m₂).symm) i)
    have hass := (formWedge_assoc θ θ (formWedge δ₁ δ₂) x
      (fun i => w0 (Fin.cast (Nat.add_assoc 1 1 (m₁ + m₂)) i))).symm
    have hself0 : ∀ z, (formWedge θ θ).toFun x z = (0 : DiffForm n M 2).toFun x z :=
      fun z => formWedge_self_one θ x z
    exact (congrArg ((formWedge θ (formWedge θ (formWedge δ₁ δ₂))).toFun x)
      (funext fun _ => rfl)).trans
      (hass.trans ((formWedge_congr hself0 (fun _ => rfl) _).trans
        (formWedge_zero_form_left _ x _)))
  rw [h1, h2, mul_zero, mul_zero]

lemma carries_tupleWedge {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] {θ : DiffForm n M 1} :
    ∀ {q : ℕ} (β : Fin q → DiffForm n M 2) (t : Fin q),
      carries θ (β t) → carries θ (tupleWedge β)
  | 0, _, t, _ => Fin.elim0 t
  | _ + 1, _, t, ht =>
    Fin.lastCases (fun h => carries_wedge_right _ h)
      (fun j h => carries_wedge_left (carries_tupleWedge _ j h) _) t ht

lemma tupleWedge_eq_zero_of_two_carries {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] {θ : DiffForm n M 1} :
    ∀ {q : ℕ} (β : Fin q → DiffForm n M 2) (t₁ t₂ : Fin q),
      t₁ ≠ t₂ → carries θ (β t₁) → carries θ (β t₂) →
      ∀ (x : M) (v : Fin (2 * q) → TangentSpace (𝓡 n) x), (tupleWedge β).toFun x v = 0
  | 0, _, t₁, _, _, _, _, _, _ => Fin.elim0 t₁
  | q + 1, β, t₁, t₂, hne, h₁, h₂, x, v => by
    by_cases ht2 : t₂ = Fin.last q
    · subst ht2
      let j₁ : Fin q := ⟨t₁.1, lt_of_le_of_ne (Nat.le_of_lt_succ t₁.2) (Fin.val_ne_of_ne hne)⟩
      exact formWedge_eq_zero_of_carries
        (carries_tupleWedge (fun j : Fin q => β j.castSucc) j₁ h₁) h₂ x v
    · by_cases ht1 : t₁ = Fin.last q
      · subst ht1
        let j₂ : Fin q :=
          ⟨t₂.1, lt_of_le_of_ne (Nat.le_of_lt_succ t₂.2) (Fin.val_ne_of_ne (Ne.symm hne))⟩
        exact formWedge_eq_zero_of_carries
          (carries_tupleWedge (fun j : Fin q => β j.castSucc) j₂ h₂) h₁ x v
      · let j₁ : Fin q := ⟨t₁.1, lt_of_le_of_ne (Nat.le_of_lt_succ t₁.2) (Fin.val_ne_of_ne ht1)⟩
        let j₂ : Fin q := ⟨t₂.1, lt_of_le_of_ne (Nat.le_of_lt_succ t₂.2) (Fin.val_ne_of_ne ht2)⟩
        have hjne : j₁ ≠ j₂ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this))
        simp only [tupleWedge]
        have hz0 : ∀ u, (tupleWedge fun j : Fin q => β j.castSucc).toFun x u =
            (0 : DiffForm n M (2 * q)).toFun x u := fun u =>
          tupleWedge_eq_zero_of_two_carries (fun j => β j.castSucc) j₁ j₂ hjne
            (by simpa [j₁] using h₁) (by simpa [j₂] using h₂) x u
        rw [formWedge_congr hz0 (fun _ => rfl), formWedge_zero_form_left]

noncomputable def cyclicConn {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (T : PairTuple n M p) : MatForm n M p 1 :=
  Matrix.of fun a b => if b.1 = (a.1 + 1) % p then T.alpha a else 0

lemma cyclicConn_pullback_inv {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G₀ : Type v} [Group G₀] [MulAction G₀ M] (hG : IsSmoothAction n M G₀)
    {H : Subgroup G₀} {T : PairTuple n M p} (hT : T.IsInv H)
    (c : H) (x : M) (v : TangentSpace (𝓡 n) x) :
    evalConnForm n (cyclicConn T) (c.1 • x)
      (mfderiv (𝓡 n) (𝓡 n) (fun y => c.1 • y) x v) =
      evalConnForm n (cyclicConn T) x v := by
  ext a b
  dsimp only [evalConnForm, cyclicConn, Matrix.of_apply]
  by_cases h : b.1 = (a.1 + 1) % p
  · simp only [if_pos h, PairTuple.alpha, funcSmulForm]
    change T.F a (c.1 • x) *
        (pullbackForm (fun y => c.1 • y) (hG c.1) (dFunc (T.G a) (T.hG a))).toFun x (fun _ => v) =
      T.F a x * (dFunc (T.G a) (T.hG a)).toFun x (fun _ => v)
    rw [(hT c a x).1, pullback_dFunc]
    have hGeq : T.G a ∘ (fun y => c.1 • y) = T.G a := funext fun y => (hT c a y).2
    congr 1; simp only [dFunc_apply, hGeq]; rfl
  · simp only [if_neg h]; rfl

lemma curvPowForm_walk_expand {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (B : MatForm n M p 1) :
    ∀ (q : ℕ) (a b : Fin p) (x : M) (v : Fin (2 * q) → TangentSpace (𝓡 n) x),
      curvatureWedgePow n B x q v a b =
        ∑ idx ∈ (Finset.univ : Finset (Fin (q + 1) → Fin p)).filter
            (fun idx => idx 0 = a ∧ idx (Fin.last q) = b),
          (tupleWedge fun t : Fin q => curvForm B (idx t.castSucc) (idx t.succ)).toFun x v
  | 0, a, b, x, v => by
    by_cases hab : a = b
    · subst hab
      have hflt : (Finset.univ : Finset (Fin 1 → Fin p)).filter
          (fun idx => idx 0 = a ∧ idx (Fin.last 0) = a) = {fun _ => a} := by
        ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.last_zero,
          and_self, Finset.mem_singleton]
        exact ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0, h], fun h => by rw [h]⟩
      rw [hflt, Finset.sum_singleton]; simp [curvatureWedgePow, tupleWedge, funcToForm]
    · have hflt : (Finset.univ : Finset (Fin 1 → Fin p)).filter
          (fun idx => idx 0 = a ∧ idx (Fin.last 0) = b) = ∅ := by
        ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.last_zero,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact hab h
      rw [hflt, Finset.sum_empty]; simp [curvatureWedgePow, hab]
  | q + 1, a, b, x, v => by
    rw [← evalMatForm_curvPowForm]
    change (∑ c : Fin p, formWedge (curvPowForm B q a c) (curvForm B c b)).toFun x v = _
    rw [sum_toFun_apply]
    have hstep : ∀ c : Fin p,
        (formWedge (curvPowForm B q a c) (curvForm B c b)).toFun x v =
          ∑ idx ∈ (Finset.univ : Finset (Fin (q + 1) → Fin p)).filter
              (fun idx => idx 0 = a ∧ idx (Fin.last q) = c),
            (formWedge (tupleWedge fun t : Fin q => curvForm B (idx t.castSucc) (idx t.succ))
              (curvForm B c b)).toFun x v := fun c => by
      have heq : ∀ u, (curvPowForm B q a c).toFun x u =
          (∑ idx ∈ (Finset.univ : Finset (Fin (q + 1) → Fin p)).filter
              (fun idx => idx 0 = a ∧ idx (Fin.last q) = c),
            tupleWedge fun t : Fin q => curvForm B (idx t.castSucc) (idx t.succ)).toFun x u :=
        fun u => by
          rw [sum_toFun_apply, ← curvPowForm_walk_expand B q a c x u, ← evalMatForm_curvPowForm]
          rfl
      rw [formWedge_congr heq (fun _ => rfl), formWedge_sum_left]
    refine (Finset.sum_congr rfl fun c _ => hstep c).trans ?_
    have hsig : (∑ c : Fin p,
        ∑ idx ∈ (Finset.univ : Finset (Fin (q + 1) → Fin p)).filter
          (fun idx => idx 0 = a ∧ idx (Fin.last q) = c),
          (formWedge (tupleWedge fun t : Fin q => curvForm B (idx t.castSucc) (idx t.succ))
            (curvForm B c b)).toFun x v) =
        ∑ sc ∈ (Finset.univ : Finset (Fin p)).sigma
          (fun c => (Finset.univ : Finset (Fin (q + 1) → Fin p)).filter
            (fun idx => idx 0 = a ∧ idx (Fin.last q) = c)),
          (formWedge (tupleWedge fun t : Fin q => curvForm B (sc.2 t.castSucc) (sc.2 t.succ))
            (curvForm B sc.1 b)).toFun x v :=
      (Finset.sum_sigma (Finset.univ : Finset (Fin p))
        (fun c => (Finset.univ : Finset (Fin (q + 1) → Fin p)).filter
          (fun idx => idx 0 = a ∧ idx (Fin.last q) = c))
        (fun sc => (formWedge (tupleWedge fun t : Fin q =>
          curvForm B (sc.2 t.castSucc) (sc.2 t.succ)) (curvForm B sc.1 b)).toFun x v)).symm
    refine hsig.trans ?_
    refine Finset.sum_bij (fun sc _ => Fin.snoc sc.2 b)
      (fun ⟨_, idx⟩ h => by
        have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp⟩
        rw [show (0 : Fin (q + 2)) = (0 : Fin (q + 1)).castSucc from rfl,
          Fin.snoc_castSucc, h1.1])
      (fun ⟨_, idx₁⟩ h₁ ⟨_, idx₂⟩ h₂ heq => by
        have hidx : idx₁ = idx₂ := funext fun i => by simpa using congrFun heq i.castSucc
        subst hidx
        have hc1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).2).2.2
        have hc2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).2).2.2
        exact Sigma.ext (hc1.symm.trans hc2) HEq.rfl)
      (fun idx h => by
        have h1 := (Finset.mem_filter.mp h).2
        let pre : Fin (q + 1) → Fin p := fun i => idx i.castSucc
        refine ⟨⟨pre (Fin.last q), pre⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, rfl⟩⟩, funext fun i => ?_⟩
        exact Fin.lastCases (by simp [h1.2]) (fun j => by simp [pre]) i)
      (fun ⟨c₀, idx⟩ h => by
        have hc : idx (Fin.last q) = c₀ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2.2
        simp only [tupleWedge]
        refine formWedge_congr (tupleWedge_congr fun t _ => ?_) (fun u => ?_) v
        · rw [show t.castSucc.castSucc = (t.castSucc : Fin (q + 1)).castSucc from rfl,
            show t.castSucc.succ = t.succ.castSucc from rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]
        · rw [Fin.snoc_castSucc, show (Fin.last q).succ = Fin.last (q + 1) from rfl,
            Fin.snoc_last]
          exact congrArg (fun z => (curvForm B z b).toFun x u) hc.symm)

lemma cyclicConn_curv_entry {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (hp : 2 ≤ p) (T : PairTuple n M p) (a b : Fin p) :
    (b.1 = (a.1 + 1) % p → ∀ x v,
      (curvForm (cyclicConn T) a b).toFun x v = (T.beta a).toFun x v) ∧
    (b.1 = (a.1 + 2) % p → ∀ x v, (curvForm (cyclicConn T) a b).toFun x v =
      (formWedge (T.alpha a) (T.alpha ⟨(a.1 + 1) % p, Nat.mod_lt _ (by omega)⟩)).toFun x v) ∧
    (b.1 ≠ (a.1 + 1) % p → b.1 ≠ (a.1 + 2) % p →
      ∀ x v, (curvForm (cyclicConn T) a b).toFun x v = 0) := by
  let a1 : Fin p := ⟨(a.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
  have ha12 : (a.1 + 1) % p ≠ (a.1 + 2) % p := by
    intro h
    have hmod : ((a.1 + 1) % p + 1) % p = (a.1 + 1) % p := by
      rw [Nat.mod_add_mod, Nat.add_assoc]; exact h.symm
    have hlt := Nat.mod_lt (a.1 + 1) (show 0 < p by omega)
    by_cases hc : (a.1 + 1) % p + 1 < p
    · rw [Nat.mod_eq_of_lt hc] at hmod; omega
    · rw [show (a.1 + 1) % p + 1 = p by omega, Nat.mod_self] at hmod; omega
  have ha1_next : (a1.1 + 1) % p = (a.1 + 2) % p := by
    dsimp only [a1]; rw [Nat.mod_add_mod, Nat.add_assoc]
  have hwedge : ∀ x v, ((matWedge (cyclicConn T) (cyclicConn T)) a b).toFun x v =
      if b.1 = (a.1 + 2) % p then (formWedge (T.alpha a) (T.alpha a1)).toFun x v else 0 := by
    intro x v
    change (∑ c : Fin p, formWedge (cyclicConn T a c) (cyclicConn T c b)).toFun x v = _
    rw [sum_toFun_apply, Finset.sum_eq_single a1]
    · dsimp only [cyclicConn, Matrix.of_apply]
      rw [if_pos (rfl : a1.1 = (a.1 + 1) % p), ha1_next]
      by_cases hb : b.1 = (a.1 + 2) % p
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb, formWedge_zero_form_right]
    · intro c _ hcne
      dsimp only [cyclicConn, Matrix.of_apply]
      rw [if_neg (fun h => hcne (Fin.ext h)), formWedge_zero_form_left]
    · intro hm; exact (hm (Finset.mem_univ a1)).elim
  have hdB : ∀ x v, ((matExtDeriv (cyclicConn T)) a b).toFun x v =
      if b.1 = (a.1 + 1) % p then (T.beta a).toFun x v else 0 := fun x v => by
    dsimp only [matExtDeriv, cyclicConn, Matrix.of_apply]
    by_cases hb : b.1 = (a.1 + 1) % p
    · rw [if_pos hb, if_pos hb]; exact extDeriv_funcSmul_dFunc _ _ _ _ x v
    · rw [if_neg hb, if_neg hb, extDeriv_zero]
  refine ⟨fun hb x v => ?_, fun hb x v => ?_, fun h1 h2 x v => ?_⟩
  · change ((matExtDeriv (cyclicConn T)) a b).toFun x v +
      ((matWedge (cyclicConn T) (cyclicConn T)) a b).toFun x v = _
    rw [hdB, hwedge, if_pos hb, if_neg (hb ▸ ha12), add_zero]
  · change ((matExtDeriv (cyclicConn T)) a b).toFun x v +
      ((matWedge (cyclicConn T) (cyclicConn T)) a b).toFun x v = _
    rw [hdB, hwedge, if_neg (hb ▸ ha12.symm), if_pos hb, zero_add]
  · change ((matExtDeriv (cyclicConn T)) a b).toFun x v +
      ((matWedge (cyclicConn T) (cyclicConn T)) a b).toFun x v = _
    rw [hdB, hwedge, if_neg h1, if_neg h2, add_zero]

lemma cyclicConn_walk_zero_of_sum_gt {n p q : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (hp2 : 2 ≤ p) (hq : 1 ≤ q) (T : PairTuple n M p) (a₀ : Fin p)
    (idx : Fin (q + 1) → Fin p) (h0 : idx 0 = a₀)
    (hvalid : ∀ t : Fin q,
      (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p ∨
      (idx t.succ).1 = ((idx t.castSucc).1 + 2) % p)
    (hgt : p < ∑ t : Fin q,
      if (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p then (1 : ℕ) else 2)
    (x : M) (v : Fin (2 * q) → TangentSpace (𝓡 n) x) :
    (tupleWedge fun t : Fin q => curvForm (cyclicConn T) (idx t.castSucc) (idx t.succ)).toFun
      x v = 0 := by
  let step : Fin q → ℕ := fun t =>
    if (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p then 1 else 2
  have hstep_mod : ∀ t : Fin q, (idx t.succ).1 = ((idx t.castSucc).1 + step t) % p := fun t => by
    dsimp only [step]; split_ifs with h; exact h; exact (hvalid t).resolve_left h
  have hstep_bnd : ∀ t : Fin q, 1 ≤ step t ∧ step t ≤ 2 := fun t => by
    dsimp only [step]; split_ifs <;> omega
  let S : ℕ → ℕ := fun k =>
    a₀.1 + ∑ t ∈ (Finset.univ : Finset (Fin q)).filter (fun t => t.1 < k), step t
  have hS0 : S 0 = a₀.1 := by simp [S]
  have hS_succ : ∀ t : Fin q, S (t.1 + 1) = S t.1 + step t := fun t => by
    have hflt : (Finset.univ : Finset (Fin q)).filter (fun r => r.1 < t.1 + 1) =
        insert t ((Finset.univ : Finset (Fin q)).filter (fun r => r.1 < t.1)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => if hr : r = t then Or.inl hr else Or.inr
        (by have := Fin.val_ne_of_ne hr; omega),
        fun h => by rcases h with rfl | h <;> omega⟩
    have hnm : t ∉ (Finset.univ : Finset (Fin q)).filter (fun r => r.1 < t.1) := by simp
    dsimp only [S]; rw [hflt, Finset.sum_insert hnm]; omega
  have hS_mod : ∀ k (hk : k ≤ q), S k % p = (idx ⟨k, Nat.lt_succ_of_le hk⟩).1 := by
    intro k; induction k with
    | zero => intro _; rw [hS0, show (⟨0, _⟩ : Fin (q + 1)) = 0 from rfl, h0,
        Nat.mod_eq_of_lt a₀.2]
    | succ k ih =>
      intro hk; rw [hS_succ ⟨k, hk⟩, ← Nat.mod_add_mod, ih (Nat.le_of_lt hk)]
      exact (hstep_mod ⟨k, hk⟩).symm
  have hSq_gt : a₀.1 + p < S q := by
    have hf : (Finset.univ : Finset (Fin q)).filter (fun t => t.1 < q) = Finset.univ := by
      ext t; simp
    dsimp only [S]; rw [hf]; exact Nat.add_lt_add_left hgt a₀.1
  have hex : ∃ t₂ : Fin q, S t₂.1 ≤ a₀.1 + p ∧ a₀.1 + p < S (t₂.1 + 1) := by
    have haux : ∀ k ≤ q, a₀.1 + p < S k →
        ∃ t₂ : Fin q, S t₂.1 ≤ a₀.1 + p ∧ a₀.1 + p < S (t₂.1 + 1) := by
      intro k; induction k with
      | zero => intro _ h; rw [hS0] at h; omega
      | succ k ih =>
        intro hk hlt
        by_cases hle : S k ≤ a₀.1 + p
        · exact ⟨⟨k, hk⟩, hle, hlt⟩
        · exact ih (Nat.le_of_lt hk) (by omega)
    exact haux q (le_refl q) hSq_gt
  rcases hex with ⟨t₂, hle2, hgt2⟩
  let t₀ : Fin q := ⟨0, hq⟩
  have hne02 : t₀ ≠ t₂ := fun he => by
    have ht20 : t₂.1 = 0 := (congrArg Fin.val he).symm
    have hs0 := hS_succ t₀; dsimp only [t₀] at hs0
    have hb0 : step t₀ ≤ 2 := (hstep_bnd t₀).2
    have hgt2' : a₀.1 + p < S 0 + step t₀ := by rw [← hs0, ← ht20]; exact hgt2
    rw [hS0] at hgt2'; omega
  have hcarry : ∀ t : Fin q,
      (idx t.castSucc = a₀ ∨ (step t = 2 ∧ ((idx t.castSucc).1 + 1) % p = a₀.1)) →
      carries (dFunc (T.G a₀) (T.hG a₀))
        (curvForm (cyclicConn T) (idx t.castSucc) (idx t.succ)) := fun t hcond => by
    have hce := cyclicConn_curv_entry hp2 T (idx t.castSucc) (idx t.succ)
    by_cases hs1 : step t = 1
    · have hb1 : (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p := by
        simpa [hs1] using hstep_mod t
      have ha : idx t.castSucc = a₀ := hcond.resolve_right (by omega)
      rcases carries_pairBeta T a₀ with ⟨m, hm, δ, hδ⟩
      exact ⟨m, hm, δ, fun y u => by rw [hce.1 hb1, ha, hδ]⟩
    · have hs2 : step t = 2 := by have := hstep_bnd t; omega
      have hb2 : (idx t.succ).1 = ((idx t.castSucc).1 + 2) % p := by
        simpa [hs2] using hstep_mod t
      let nxt : Fin p := ⟨((idx t.castSucc).1 + 1) % p, Nat.mod_lt _ (by omega)⟩
      have hc : carries (dFunc (T.G a₀) (T.hG a₀))
          (formWedge (T.alpha (idx t.castSucc)) (T.alpha nxt)) := by
        rcases hcond with ha | ⟨_, hnxt⟩
        · rw [ha]; exact carries_wedge_left (carries_smul_one _ _ _) _
        · rw [show nxt = a₀ from Fin.ext hnxt]
          exact carries_wedge_right _ (carries_smul_one _ _ _)
      rcases hc with ⟨m, hm, δ, hδ⟩
      exact ⟨m, hm, δ, fun y u => (hce.2.1 hb2 y u).trans (hδ y u)⟩
  have hcond2 : idx t₂.castSucc = a₀ ∨
      (step t₂ = 2 ∧ ((idx t₂.castSucc).1 + 1) % p = a₀.1) := by
    rw [hS_succ t₂] at hgt2; have := hstep_bnd t₂
    by_cases heq : S t₂.1 = a₀.1 + p
    · left; exact Fin.ext (by
        change (idx ⟨t₂.1, Nat.lt_succ_of_le (Nat.le_of_lt t₂.2)⟩).1 = a₀.1
        rw [← hS_mod t₂.1 (Nat.le_of_lt t₂.2), heq, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.2])
    · right; refine ⟨by omega, ?_⟩
      change ((idx ⟨t₂.1, Nat.lt_succ_of_le (Nat.le_of_lt t₂.2)⟩).1 + 1) % p = a₀.1
      rw [← hS_mod t₂.1 (Nat.le_of_lt t₂.2), Nat.mod_add_mod,
        show S t₂.1 + 1 = a₀.1 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.2]
  exact tupleWedge_eq_zero_of_two_carries _ t₀ t₂ hne02
    (hcarry t₀ (Or.inl h0)) (hcarry t₂ hcond2) x v

lemma tupleWedge_eq_zero_of_factor {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] {x : M} :
    ∀ {m : ℕ} (β : Fin m → DiffForm n M 2) (s : Fin m),
      (∀ u, (β s).toFun x u = 0) →
      ∀ w : Fin (2 * m) → TangentSpace (𝓡 n) x, (tupleWedge β).toFun x w = 0
  | 0, _, s, _, _ => Fin.elim0 s
  | _ + 1, _, s, hs, w =>
    Fin.lastCases
      (fun hs' => by
        simp only [tupleWedge]
        have hs0 : ∀ u, _ = (0 : DiffForm n M 2).toFun x u := hs'
        rw [formWedge_congr (fun _ => rfl) hs0, formWedge_zero_form_right])
      (fun j hs' => by
        simp only [tupleWedge]
        refine (formWedge_congr (α₂ := (0 : DiffForm n M _))
          (fun u => tupleWedge_eq_zero_of_factor _ j hs' u) (fun _ => rfl) _).trans
          (formWedge_zero_form_left _ x _)) s hs

theorem cyclicConn_trace_gt {n p q : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (hp : 1 ≤ p) (hpq : p < q) (T : PairTuple n M p) (x : M)
    (v : Fin (2 * q) → TangentSpace (𝓡 n) x) :
    (curvatureWedgePow n (cyclicConn T) x q v).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_eq_zero fun a₀ _ => ?_
  rw [curvPowForm_walk_expand]
  refine Finset.sum_eq_zero fun idx hidx => ?_
  have h0 := (Finset.mem_filter.mp hidx).2.1
  by_cases hp1 : p = 1
  · subst hp1
    have hcurv0 : ∀ (a b : Fin 1) (u : Fin 2 → TangentSpace (𝓡 n) x),
        (curvForm (cyclicConn T) a b).toFun x u = (T.beta 0).toFun x u := fun a b u => by
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      change (extDeriv (cyclicConn T 0 0)).toFun x u +
        (∑ c : Fin 1, formWedge (cyclicConn T 0 c) (cyclicConn T c 0)).toFun x u = _
      have hc00 : cyclicConn T 0 0 = T.alpha 0 := by simp [cyclicConn]
      rw [Fin.sum_univ_one, hc00]; dsimp only [PairTuple.alpha]
      rw [extDeriv_funcSmul_dFunc, formWedge_self_one, add_zero]; rfl
    rw [tupleWedge_congr (β₂ := fun _ : Fin q => T.beta 0) (fun _ u => hcurv0 _ _ u)]
    exact tupleWedge_eq_zero_of_two_carries (fun _ : Fin q => T.beta 0)
      ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (carries_pairBeta T 0) (carries_pairBeta T 0) x v
  · have hp2 : 2 ≤ p := by omega
    by_cases hvalid : ∀ t : Fin q,
        (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p ∨
        (idx t.succ).1 = ((idx t.castSucc).1 + 2) % p
    · refine cyclicConn_walk_zero_of_sum_gt hp2 (by omega) T a₀ idx h0 hvalid ?_ x v
      have hge : q ≤ ∑ t : Fin q,
          if (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p then (1 : ℕ) else 2 := by
        have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q)))
          (f := fun _ => (1 : ℕ)) (g := fun t => if (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p
            then 1 else 2) (fun t _ => by split_ifs <;> omega)
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] using this
      omega
    · have hex : ∃ t : Fin q,
          (idx t.succ).1 ≠ ((idx t.castSucc).1 + 1) % p ∧
          (idx t.succ).1 ≠ ((idx t.castSucc).1 + 2) % p := by
        by_contra hall
        exact hvalid fun t => Classical.byContradiction fun ht =>
          hall ⟨t, fun h1 => ht (Or.inl h1), fun h2 => ht (Or.inr h2)⟩
      rcases hex with ⟨t, h1, h2⟩
      exact tupleWedge_eq_zero_of_factor _ t
        ((cyclicConn_curv_entry hp2 T (idx t.castSucc) (idx t.succ)).2.2 h1 h2 x) v

theorem cyclicConn_trace_eq {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (hp : 1 ≤ p) (T : PairTuple n M p) (x : M)
    (v : Fin (2 * p) → TangentSpace (𝓡 n) x) :
    (curvatureWedgePow n (cyclicConn T) x p v).trace =
      (p : ℂ) * (tupleWedge T.beta).toFun x v := by
  by_cases hp1 : p = 1
  · subst hp1
    simp only [Nat.cast_one, one_mul, curvatureWedgePow, Matrix.trace, Matrix.diag,
      Fin.sum_univ_one]
    have hcurv : curvatureVal n (cyclicConn T) x v 0 0 = (T.beta 0).toFun x v := by
      rw [← evalMatForm_curvForm]
      change (extDeriv (cyclicConn T 0 0)).toFun x v +
        (∑ c : Fin 1, formWedge (cyclicConn T 0 c) (cyclicConn T c 0)).toFun x v = _
      have hc00 : cyclicConn T 0 0 = T.alpha 0 := by simp [cyclicConn]
      rw [Fin.sum_univ_one, hc00]; dsimp only [PairTuple.alpha]
      rw [extDeriv_funcSmul_dFunc, formWedge_self_one, add_zero]; rfl
    have hpow1 : matFormWedge
        (fun _ : Fin 0 → TangentSpace (𝓡 n) x => (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (curvatureVal n (cyclicConn T) x) v = curvatureVal n (cyclicConn T) x v := by
      rw [matFormWedge_one_left _ (fun u σ => by
        simp_rw [← evalMatForm_curvForm]; exact evalMatForm_perm _ x u σ)]
      exact congrArg (curvatureVal n (cyclicConn T) x)
        (funext fun i => congrArg v (Fin.ext (by simp)))
    rw [hpow1, hcurv]
    dsimp only [tupleWedge]; rw [formWedge_zero_left, Fin.last_zero]
    change (T.beta 0).toFun x v = (1 : ℂ) * (T.beta 0).toFun x (fun j => v (Fin.natAdd 0 j))
    rw [one_mul]
    exact congrArg ((T.beta 0).toFun x) (funext fun i => congrArg v (Fin.ext (by simp)))
  · have hp2 : 2 ≤ p := by omega
    simp only [Matrix.trace, Matrix.diag]
    have hdiag : ∀ a₀ : Fin p,
        curvatureWedgePow n (cyclicConn T) x p v a₀ a₀ = (tupleWedge T.beta).toFun x v := by
      intro a₀; rw [curvPowForm_walk_expand]
      let w₀ : Fin (p + 1) → Fin p := fun k => ⟨(a₀.1 + k.1) % p, Nat.mod_lt _ (by omega)⟩
      have hw₀_mem : w₀ ∈ (Finset.univ : Finset (Fin (p + 1) → Fin p)).filter
          (fun idx => idx 0 = a₀ ∧ idx (Fin.last p) = a₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.ext (by simp [w₀, Nat.mod_eq_of_lt a₀.2]),
          Fin.ext (by simp [w₀, Nat.add_mod_right, Nat.mod_eq_of_lt a₀.2])⟩
      rw [Finset.sum_eq_single w₀]
      · have hstep : ∀ t : Fin p, ∀ u,
            (curvForm (cyclicConn T) (w₀ t.castSucc) (w₀ t.succ)).toFun x u =
              (T.beta (w₀ t.castSucc)).toFun x u := fun t =>
          (cyclicConn_curv_entry hp2 T (w₀ t.castSucc) (w₀ t.succ)).1 (by
            dsimp only [w₀, Fin.val_succ, Fin.val_castSucc]
            rw [Nat.mod_add_mod, Nat.add_assoc]) x
        rw [tupleWedge_congr hstep]
        let rot_fn : Fin p → Fin p := fun t => w₀ t.castSucc
        have hrot_inj : Function.Injective rot_fn := fun t₁ t₂ h => by
          have hv : (a₀.1 + t₁.1) % p = (a₀.1 + t₂.1) % p := congrArg Fin.val h
          have hmod_case : ∀ k < p, (a₀.1 + k) % p =
              if a₀.1 + k < p then a₀.1 + k else a₀.1 + k - p := fun k hk => by
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · conv_lhs => rw [show a₀.1 + k = (a₀.1 + k - p) + p by omega]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_case t₁.1 t₁.2, hmod_case t₂.1 t₂.2] at hv
          split_ifs at hv <;> exact Fin.ext (by omega)
        exact tupleWedge_perm T.beta
          (Equiv.ofBijective rot_fn (Finite.injective_iff_bijective.mp hrot_inj)) x v
      · intro idx hidx hne
        have h0 := (Finset.mem_filter.mp hidx).2.1
        by_cases hvalid : ∀ t : Fin p,
            (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p ∨
            (idx t.succ).1 = ((idx t.castSucc).1 + 2) % p
        · refine cyclicConn_walk_zero_of_sum_gt hp2 hp T a₀ idx h0 hvalid ?_ x v
          have hex2 : ∃ t : Fin p, (idx t.succ).1 ≠ ((idx t.castSucc).1 + 1) % p := by
            by_contra hall
            have hs1 : ∀ t : Fin p, (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p :=
              fun t => Classical.not_not.mp fun h => hall ⟨t, h⟩
            apply hne; funext k
            have hk : ∀ m (hm : m ≤ p), (idx ⟨m, Nat.lt_succ_of_le hm⟩).1 = (a₀.1 + m) % p := by
              intro m; induction m with
              | zero => intro _; rw [show (⟨0, _⟩ : Fin (p + 1)) = 0 from rfl, h0, add_zero,
                  Nat.mod_eq_of_lt a₀.2]
              | succ m ih =>
                intro hm
                exact (hs1 ⟨m, hm⟩).trans (by
                  change ((idx ⟨m, _⟩).1 + 1) % p = _
                  rw [ih (Nat.le_of_lt hm), Nat.mod_add_mod, Nat.add_assoc])
            exact Fin.ext (hk k.1 (Nat.le_of_lt_succ k.2))
          rcases hex2 with ⟨t₂, ht₂⟩
          have hlt0 := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin p)))
            (f := fun _ => (1 : ℕ)) (g := fun t =>
              if (idx t.succ).1 = ((idx t.castSucc).1 + 1) % p then 1 else 2)
            (fun t _ => by split_ifs <;> omega) ⟨t₂, Finset.mem_univ _, by rw [if_neg ht₂]; omega⟩
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one] using hlt0
        · have hex : ∃ t : Fin p,
              (idx t.succ).1 ≠ ((idx t.castSucc).1 + 1) % p ∧
              (idx t.succ).1 ≠ ((idx t.castSucc).1 + 2) % p := by
            by_contra hall
            exact hvalid fun t => Classical.byContradiction fun ht =>
              hall ⟨t, fun h1 => ht (Or.inl h1), fun h2 => ht (Or.inr h2)⟩
          rcases hex with ⟨t, h1, h2⟩
          exact tupleWedge_eq_zero_of_factor _ t
            ((cyclicConn_curv_entry hp2 T (idx t.castSucc) (idx t.succ)).2.2 h1 h2 x) v
      · intro hm; exact (hm hw₀_mem).elim
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end CyclicShiftConnection

/-! ## Section 4: Cyclic-character Fourier induction `Ind_C^G` -/

section FourierInduction

open OMA.S_mo_343952

noncomputable def primRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))

lemma primRoot_pow_self {m : ℕ} (hm : 0 < m) : primRoot m ^ m = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [primRoot, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hm0, Complex.exp_two_pi_mul_I]

lemma primRoot_pow_eq_one_iff {m : ℕ} (hm : 0 < m) (k : ℕ) :
    primRoot m ^ k = 1 ↔ m ∣ k := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [primRoot, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    have h1 : ((k : ℂ) / (m : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) =
        (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by rw [← hz]; ring
    have h2 : (k : ℂ) = (z : ℂ) * (m : ℂ) := (div_eq_iff hm0).mp (mul_right_cancel₀ hpi h1)
    have h3 : (k : ℤ) = z * (m : ℤ) := by exact_mod_cast h2
    have hnn : 0 ≤ z := by
      have : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
      have : 0 ≤ z * (m : ℤ) := h3 ▸ Int.natCast_nonneg k
      exact nonneg_of_mul_nonneg_left this ‹0 < (m : ℤ)›
    lift z to ℕ using hnn
    exact ⟨z, by rw [mul_comm]; exact_mod_cast h3⟩
  · rintro ⟨q, rfl⟩
    refine ⟨(q : ℤ), ?_⟩; push_cast; field_simp [hm0]

lemma primRoot_pow_mod {m : ℕ} (hm : 0 < m) (k : ℕ) :
    primRoot m ^ (k % m) = primRoot m ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul,
    primRoot_pow_self hm, one_pow, one_mul]

lemma geom_sum_fin {m : ℕ} (z : ℂ) (hz : z ≠ 1) (hzm : z ^ m = 1) :
    ∑ s : Fin m, z ^ s.1 = 0 := by
  have htel : ∀ k : ℕ, (z - 1) * (∑ s : Fin k, z ^ s.1) = z ^ k - 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, pow_succ]; ring
  have h0 : (z - 1) * (∑ s : Fin m, z ^ s.1) = 0 := by rw [htel m, hzm, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hz)

lemma exists_zpowExp {G : Type v} [Group G] [Fintype G] (g₀ : G)
    (c : Subgroup.zpowers g₀) : ∃ k : Fin (orderOf g₀), g₀ ^ k.1 = c.1 := by
  have hm : 0 < orderOf g₀ := orderOf_pos g₀
  rcases Subgroup.mem_zpowers_iff.mp c.2 with ⟨z, hz⟩
  have hmZ : (0 : ℤ) < (orderOf g₀ : ℤ) := Nat.cast_pos.mpr hm
  let r : ℕ := (z % (orderOf g₀ : ℤ)).toNat
  have hr_eq : (r : ℤ) = z % (orderOf g₀ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z hmZ.ne')
  have hr_lt : r < orderOf g₀ := by have := Int.emod_lt_of_pos z hmZ; omega
  refine ⟨⟨r, hr_lt⟩, ?_⟩
  rw [← zpow_natCast, hr_eq, ← hz]
  conv_rhs => rw [← Int.mul_ediv_add_emod z (orderOf g₀ : ℤ), zpow_add, zpow_mul,
    zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

noncomputable def zpowExp {G : Type v} [Group G] [Fintype G] (g₀ : G)
    (c : Subgroup.zpowers g₀) : Fin (orderOf g₀) :=
  (exists_zpowExp g₀ c).choose

lemma zpowExp_spec {G : Type v} [Group G] [Fintype G] (g₀ : G)
    (c : Subgroup.zpowers g₀) : g₀ ^ (zpowExp g₀ c).1 = c.1 :=
  (exists_zpowExp g₀ c).choose_spec

lemma zpowExp_eq_mod {G : Type v} [Group G] [Fintype G] (g₀ : G)
    (c : Subgroup.zpowers g₀) (k : ℕ) (hk : g₀ ^ k = c.1) :
    (zpowExp g₀ c).1 = k % orderOf g₀ := by
  have hm : 0 < orderOf g₀ := orderOf_pos g₀
  have h1 : g₀ ^ (k % orderOf g₀) = g₀ ^ (zpowExp g₀ c).1 := by
    rw [zpowExp_spec, ← hk, pow_mod_orderOf]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : g₀ ^ (k % orderOf g₀ - (zpowExp g₀ c).1) = 1 :=
      mul_right_cancel (b := g₀ ^ (zpowExp g₀ c).1)
        (by rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, h1])
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
    have := Nat.mod_lt k hm; omega
  · have hpow : g₀ ^ ((zpowExp g₀ c).1 - k % orderOf g₀) = 1 :=
      mul_right_cancel (b := g₀ ^ (k % orderOf g₀))
        (by rw [← pow_add, Nat.sub_add_cancel hgt.le, one_mul, h1])
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
    have := (zpowExp g₀ c).2; omega

noncomputable def cycChar {G : Type v} [Group G] [Fintype G] (g₀ : G)
    (s : Fin (orderOf g₀)) (c : Subgroup.zpowers g₀) : ℂ :=
  primRoot (orderOf g₀) ^ (s.1 * (zpowExp g₀ c).1)

lemma cycChar_one {G : Type v} [Group G] [Fintype G] (g₀ : G) (s : Fin (orderOf g₀)) :
    cycChar g₀ s 1 = 1 := by
  simp [cycChar, zpowExp_eq_mod g₀ 1 0 (by simp)]

lemma cycChar_mul {G : Type v} [Group G] [Fintype G] (g₀ : G) (s : Fin (orderOf g₀))
    (c₁ c₂ : Subgroup.zpowers g₀) :
    cycChar g₀ s (c₁ * c₂) = cycChar g₀ s c₁ * cycChar g₀ s c₂ := by
  have hm : 0 < orderOf g₀ := orderOf_pos g₀
  have hm_mod := zpowExp_eq_mod g₀ (c₁ * c₂) ((zpowExp g₀ c₁).1 + (zpowExp g₀ c₂).1)
    (by rw [pow_add, zpowExp_spec, zpowExp_spec]; rfl)
  dsimp only [cycChar]; rw [hm_mod, ← pow_add, ← mul_add]
  rw [← primRoot_pow_mod hm (s.1 * ((zpowExp g₀ c₁).1 + (zpowExp g₀ c₂).1))]
  rw [← primRoot_pow_mod hm (s.1 * (((zpowExp g₀ c₁).1 + (zpowExp g₀ c₂).1) % orderOf g₀))]
  congr 1; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

lemma cycChar_orth {G : Type v} [Group G] [Fintype G] (g₀ : G)
    (c : Subgroup.zpowers g₀) :
    (∑ s : Fin (orderOf g₀),
      cycChar g₀ s c * (primRoot (orderOf g₀) ^ (orderOf g₀ - 1)) ^ s.1) =
    @ite ℂ (c.1 = g₀) (Classical.propDecidable _) (((orderOf g₀ : ℕ) : ℂ)) 0 := by
  set m := orderOf g₀
  have hm : 0 < m := orderOf_pos g₀
  let z : ℂ := primRoot m ^ ((zpowExp g₀ c).1 + (m - 1))
  have hterm : ∀ s : Fin m,
      cycChar g₀ s c * (primRoot m ^ (m - 1)) ^ s.1 = z ^ s.1 := fun s => by
    dsimp only [cycChar, z]; rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
  refine (Finset.sum_congr rfl fun s _ => hterm s).trans ?_
  have hdvd_iff : m ∣ (zpowExp g₀ c).1 + (m - 1) ↔ c.1 = g₀ := by
    have he_lt : (zpowExp g₀ c).1 < m := (zpowExp g₀ c).2
    have h1 : m ∣ (zpowExp g₀ c).1 + (m - 1) ↔ (zpowExp g₀ c).1 = 1 % m := by
      by_cases hm1 : m = 1
      · rw [hm1]; simp; omega
      · rw [Nat.mod_eq_of_lt (show 1 < m by omega)]
        constructor
        · rintro ⟨q, hq⟩
          have hq1 : q = 1 := by
            have : q ≠ 0 := by rintro rfl; omega
            have : q < 2 := by
              by_contra hge; have : m * 2 ≤ m * q := Nat.mul_le_mul_left m (by omega); omega
            omega
          subst hq1; omega
        · intro he; exact ⟨1, by omega⟩
    rw [h1]
    exact ⟨fun he => by rw [← zpowExp_spec g₀ c, he, pow_mod_orderOf, pow_one],
      fun hc => zpowExp_eq_mod g₀ c 1 (by rw [pow_one, hc])⟩
  by_cases hc : c.1 = g₀
  · rw [if_pos hc, show z = 1 from (primRoot_pow_eq_one_iff hm _).mpr (hdvd_iff.mpr hc)]; simp [m]
  · rw [if_neg hc]
    exact geom_sum_fin z (fun hz1 => hc (hdvd_iff.mp ((primRoot_pow_eq_one_iff hm _).mp hz1)))
      (by dsimp only [z]; rw [← pow_mul, mul_comm _ m, pow_mul, primRoot_pow_self hm, one_pow])

lemma induceTuplePkg {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [DecidableEq G] [MulAction G M]
    (hG : IsSmoothAction n M G)
    (hp : 1 ≤ p) (g₀ : G) (T : PairTuple n M p) (hT : T.IsInv (Subgroup.zpowers g₀)) :
    ∃ E : InvConnPkg n M G,
      (∀ (g : G) (q : ℕ), p < q → ∀ (x : fixedSet (M := M) g)
        (v : Fin (2 * q) → fixedTangent n g x),
        equivariantChernCharVal n E.ρ E.A g q x v = 0) ∧
      (∀ (g : G) (x : fixedSet (M := M) g) (v : Fin (2 * p) → fixedTangent n g x),
        equivariantChernCharVal n E.ρ E.A g p x v =
          (((orderOf g₀ : ℕ) : ℂ) /
            ((((Finset.univ : Finset G).filter (fun k : G => k⁻¹ * g₀ * k = g₀)).card : ℕ) : ℂ)) *
            ∑ q ∈ (Finset.univ : Finset (G ⧸ Subgroup.zpowers g₀)).filter
                (fun q => (Quotient.out q)⁻¹ * g * Quotient.out q = g₀),
              (tupleWedge T.beta).toFun ((Quotient.out q)⁻¹ • x.1)
                (fun i => mfderiv (𝓡 n) (𝓡 n)
                  (fun y : M => (Quotient.out q)⁻¹ • y) x.1 (v i).1)) := by
  classical
  let C : Subgroup G := Subgroup.zpowers g₀
  let m : ℕ := orderOf g₀
  let Q := G ⧸ C
  let σ : Q → G := Quotient.out
  have hσ : ∀ q : Q, (σ q : Q) = q := Quotient.out_eq
  have hcoc_mem : ∀ (h : G) (q : Q), (σ (h • q))⁻¹ * h * σ q ∈ C := fun h q => by
    have heq : ((σ (h • q) : G) : Q) = ((h * σ q : G) : Q) := by
      rw [hσ]; change h • q = h • ((σ q : G) : Q); rw [hσ]
    simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
  let coc : G → Q → C := fun h q => ⟨(σ (h • q))⁻¹ * h * σ q, hcoc_mem h q⟩
  have hcoc_one : ∀ q : Q, coc 1 q = 1 := fun q => Subtype.ext (by simp [coc])
  have hcoc_mul : ∀ (h₁ h₂ : G) (q : Q),
      coc (h₁ * h₂) q = coc h₁ (h₂ • q) * coc h₂ q := fun h₁ h₂ q =>
    Subtype.ext (by dsimp only [coc, Subgroup.coe_mul]; rw [mul_smul]; group)
  let Z : Finset G := Finset.univ.filter (fun k : G => k⁻¹ * g₀ * k = g₀)
  let κ : ℂ := (((p - 1).factorial : ℕ) : ℂ) *
    (-2 * (Real.pi : ℂ) * Complex.I) ^ p / ((Z.card : ℕ) : ℂ)
  let ζbar : ℂ := primRoot m ^ (m - 1)
  let Blk := Fin m × Q
  let Idx := Blk × Fin p
  let N : ℕ := Fintype.card Idx
  let eI : Idx ≃ Fin N := Fintype.equivFin Idx
  let Bblk : Blk → MatForm n M p 1 := fun ⟨s, q⟩ =>
    Matrix.of fun j₁ j₂ =>
      pullbackForm (fun y => (σ q)⁻¹ • y) (hG (σ q)⁻¹)
        (cyclicConn (T.scale (κ * ζbar ^ s.1)) j₁ j₂)
  have hT_scale : ∀ s : Fin m, (T.scale (κ * ζbar ^ s.1)).IsInv C := fun s c j x => by
    refine ⟨?_, (hT c j x).2⟩
    dsimp only [PairTuple.scale]; split_ifs <;> simp [(hT c j x).1]
  let ρMat : G → Matrix (Fin N) (Fin N) ℂ := fun h =>
    Matrix.of fun a b =>
      let ⟨⟨s₁, q₁⟩, j₁⟩ := eI.symm a
      let ⟨⟨s₂, q₂⟩, j₂⟩ := eI.symm b
      if s₁ = s₂ ∧ q₁ = h • q₂ ∧ j₁ = j₂ then cycChar g₀ s₂ (coc h q₂) else 0
  have hρ_one : ρMat 1 = 1 := by
    ext a b; dsimp only [ρMat, Matrix.of_apply]
    rcases ha : eI.symm a with ⟨⟨s₁, q₁⟩, j₁⟩
    rcases hb : eI.symm b with ⟨⟨s₂, q₂⟩, j₂⟩
    simp only [one_smul, hcoc_one, cycChar_one, Matrix.one_apply]
    by_cases h : s₁ = s₂ ∧ q₁ = q₂ ∧ j₁ = j₂
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl, rfl⟩, if_pos (eI.symm.injective (ha.trans hb.symm))]
    · rw [if_neg h, if_neg (fun hab => by
        subst hab; rw [ha] at hb; cases hb; exact h ⟨rfl, rfl, rfl⟩)]
  have hρ_mul : ∀ h₁ h₂ : G, ρMat (h₁ * h₂) = ρMat h₁ * ρMat h₂ := fun h₁ h₂ => by
    ext a b; simp only [ρMat, Matrix.mul_apply, Matrix.of_apply]
    rcases ha : eI.symm a with ⟨⟨s₁, q₁⟩, j₁⟩
    rcases hb : eI.symm b with ⟨⟨s₂, q₂⟩, j₂⟩
    let mid : Fin N := eI ((s₂, h₂ • q₂), j₂)
    rw [Finset.sum_eq_single mid]
    · simp only [mid, Equiv.symm_apply_apply, and_true]
      by_cases h : s₁ = s₂ ∧ q₁ = (h₁ * h₂) • q₂ ∧ j₁ = j₂
      · rcases h with ⟨rfl, hq, rfl⟩
        have hq1 : q₁ = h₁ • (h₂ • q₂) := by rw [← mul_smul]; exact hq
        rw [if_pos ⟨rfl, hq, rfl⟩, if_pos ⟨rfl, hq1, rfl⟩, if_pos trivial, hcoc_mul, cycChar_mul]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, by rw [mul_smul]; exact h'.2.1, h'.2.2⟩),
          zero_mul]
    · intro c _ hcne
      rcases hc : eI.symm c with ⟨⟨s₃, q₃⟩, j₃⟩
      dsimp only
      by_cases h2 : s₃ = s₂ ∧ q₃ = h₂ • q₂ ∧ j₃ = j₂
      · rcases h2 with ⟨rfl, rfl, rfl⟩
        exact (hcne (by dsimp only [mid]; rw [← hc, Equiv.apply_symm_apply])).elim
      · rw [if_neg h2, mul_zero]
    · intro hm'; exact (hm' (Finset.mem_univ mid)).elim
  let ρHom : G →* Matrix.GeneralLinearGroup (Fin N) ℂ :=
    { toFun := fun h =>
        { val := ρMat h
          inv := ρMat h⁻¹
          val_inv := by rw [← hρ_mul, mul_inv_cancel, hρ_one]
          inv_val := by rw [← hρ_mul, inv_mul_cancel, hρ_one] }
      map_one' := Units.ext hρ_one
      map_mul' := fun h₁ h₂ => Units.ext (hρ_mul h₁ h₂) }
  let AMat : MatForm n M N 1 := Matrix.of fun a b =>
    if (eI.symm a).1 = (eI.symm b).1 then Bblk (eI.symm a).1 (eI.symm a).2 (eI.symm b).2 else 0
  have hinv : IsInvariantConnection n ρHom AMat := by
    intro h x v; ext a b
    have hL : evalConnForm n AMat (h • x) (mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x v) a b =
        if (eI.symm a).1 = (eI.symm b).1 then
          evalConnForm n (Bblk (eI.symm a).1) (h • x)
            (mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x v) (eI.symm a).2 (eI.symm b).2
        else 0 := by
      by_cases hbk : (eI.symm a).1 = (eI.symm b).1
      · simp only [evalConnForm, AMat, Matrix.of_apply, if_pos hbk]
      · simp only [evalConnForm, AMat, Matrix.of_apply, if_neg hbk]; rfl
    have hR : ((ρHom h).1 * evalConnForm n AMat x v * (ρHom h⁻¹).1) a b =
        if (eI.symm a).1 = (eI.symm b).1 then
          cycChar g₀ (eI.symm a).1.1 (coc h (h⁻¹ • (eI.symm a).1.2)) *
            evalConnForm n (Bblk ((eI.symm a).1.1, h⁻¹ • (eI.symm a).1.2)) x v
              (eI.symm a).2 (eI.symm b).2 *
            cycChar g₀ (eI.symm a).1.1 (coc h⁻¹ (eI.symm a).1.2)
        else 0 := by
      rcases ha : eI.symm a with ⟨⟨s₁, q₁⟩, j₁⟩
      rcases hb : eI.symm b with ⟨⟨s₂, q₂⟩, j₂⟩
      change (ρMat h * evalConnForm n AMat x v * ρMat h⁻¹) a b = _
      simp only [Matrix.mul_apply]
      let c₁ : Fin N := eI ((s₁, h⁻¹ • q₁), j₁)
      let c₂ : Fin N := eI ((s₂, h⁻¹ • q₂), j₂)
      rw [Finset.sum_eq_single c₂]
      · rw [Finset.sum_eq_single c₁]
        · have hc1 : eI.symm c₁ = ((s₁, h⁻¹ • q₁), j₁) := Equiv.symm_apply_apply _ _
          have hc2 : eI.symm c₂ = ((s₂, h⁻¹ • q₂), j₂) := Equiv.symm_apply_apply _ _
          have hr1 : ρMat h a c₁ = cycChar g₀ s₁ (coc h (h⁻¹ • q₁)) := by simp [ρMat, ha, hc1]
          have hr2 : ρMat h⁻¹ c₂ b = cycChar g₀ s₂ (coc h⁻¹ q₂) := by simp [ρMat, hc2, hb]
          rw [hr1, hr2]
          by_cases hbk : (s₁, q₁) = (s₂, q₂)
          · rcases Prod.mk.inj hbk with ⟨rfl, rfl⟩
            simp only [evalConnForm, AMat, Matrix.of_apply, hc1, hc2, ↓reduceIte]
          · have hbk' : (s₁, h⁻¹ • q₁) ≠ (s₂, h⁻¹ • q₂) := fun he =>
              hbk (by rcases Prod.mk.inj he with ⟨rfl, hq⟩
                      exact Prod.ext rfl (by simpa using congrArg (h • ·) hq))
            simp only [evalConnForm, AMat, Matrix.of_apply, hc1, hc2, if_neg hbk, if_neg hbk']
            change _ * (0 : ℂ) * _ = 0; ring
        · intro d _ hdne
          rcases hd : eI.symm d with ⟨⟨sd, qd⟩, jd⟩
          have hn : ¬(s₁ = sd ∧ q₁ = h • qd ∧ j₁ = jd) := fun ⟨hs, hq, hj⟩ => by
            subst hs; subst hq; subst hj
            exact hdne (by dsimp only [c₁]; rw [inv_smul_smul, ← hd, Equiv.apply_symm_apply])
          simp [ρMat, ha, hd, hn]
        · intro hm'; exact (hm' (Finset.mem_univ c₁)).elim
      · intro d _ hdne
        rcases hd : eI.symm d with ⟨⟨sd, qd⟩, jd⟩
        have hn : ¬(sd = s₂ ∧ qd = h⁻¹ • q₂ ∧ jd = j₂) := fun ⟨hs, hq, hj⟩ => by
          subst hs; subst hq; subst hj
          exact hdne (by dsimp only [c₂]; rw [← hd, Equiv.apply_symm_apply])
        simp [ρMat, hd, hb, hn]
      · intro hm'; exact (hm' (Finset.mem_univ c₂)).elim
    rw [hL, hR]
    by_cases hbk : (eI.symm a).1 = (eI.symm b).1
    · rw [if_pos hbk, if_pos hbk]
      set s := (eI.symm a).1.1
      set q' := (eI.symm a).1.2
      have hchar_cancel : cycChar g₀ s (coc h (h⁻¹ • q')) * cycChar g₀ s (coc h⁻¹ q') = 1 := by
        rw [← cycChar_mul, ← hcoc_mul, mul_inv_cancel, hcoc_one, cycChar_one]
      have hcalc : cycChar g₀ s (coc h (h⁻¹ • q')) *
          evalConnForm n (Bblk (s, h⁻¹ • q')) x v (eI.symm a).2 (eI.symm b).2 *
          cycChar g₀ s (coc h⁻¹ q') =
          evalConnForm n (Bblk (s, h⁻¹ • q')) x v (eI.symm a).2 (eI.symm b).2 := by
        linear_combination
          evalConnForm n (Bblk (s, h⁻¹ • q')) x v (eI.symm a).2 (eI.symm b).2 * hchar_cancel
      rw [hcalc]
      let c₀ : C := coc h (h⁻¹ • q')
      have hgrp : (σ q')⁻¹ * h = c₀.1 * (σ (h⁻¹ • q'))⁻¹ := by
        dsimp only [c₀, coc]; rw [smul_inv_smul]; group
      let B₀ := cyclicConn (T.scale (κ * ζbar ^ s.1))
      have hact_eq : (fun y : M => (σ q')⁻¹ • (h • y)) =
          (fun y : M => c₀.1 • ((σ (h⁻¹ • q'))⁻¹ • y)) := funext fun y => by
        rw [← mul_smul, ← mul_smul, hgrp]
      have hcomp_eq : evalConnForm n B₀ ((σ q')⁻¹ • (h • x))
          (mfderiv (𝓡 n) (𝓡 n) (fun y => (σ q')⁻¹ • y) (h • x)
            (mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x v)) =
          evalConnForm n B₀ (c₀.1 • ((σ (h⁻¹ • q'))⁻¹ • x))
            (mfderiv (𝓡 n) (𝓡 n) (fun y => c₀.1 • y) ((σ (h⁻¹ • q'))⁻¹ • x)
              (mfderiv (𝓡 n) (𝓡 n) (fun y => (σ (h⁻¹ • q'))⁻¹ • y) x v)) := by
        have hc1 := DFunLike.congr_fun (mfderiv_comp x
          ((hG (σ q')⁻¹ (h • x)).mdifferentiableAt (by simp))
          ((hG h x).mdifferentiableAt (by simp))) v
        have hc2 := DFunLike.congr_fun (mfderiv_comp x
          ((hG c₀.1 _).mdifferentiableAt (by simp))
          ((hG (σ (h⁻¹ • q'))⁻¹ x).mdifferentiableAt (by simp))) v
        dsimp only [ContinuousLinearMap.comp_apply] at hc1 hc2
        rw [← hc1, ← hc2]
        exact congrArg (fun f : M → M => evalConnForm n B₀ (f x) (mfderiv (𝓡 n) (𝓡 n) f x v))
          hact_eq
      exact congrArg (fun M0 => M0 (eI.symm a).2 (eI.symm b).2)
        (hcomp_eq.trans (cyclicConn_pullback_inv hG (hT_scale s) c₀ ((σ (h⁻¹ • q'))⁻¹ • x)
          (mfderiv (𝓡 n) (𝓡 n) (fun y => (σ (h⁻¹ • q'))⁻¹ • y) x v)))
    · rw [if_neg hbk, if_neg hbk]
  have hcurv_blk : ∀ (x : M) (u : Fin 2 → TangentSpace (𝓡 n) x) (a b : Fin N),
      curvatureVal n AMat x u a b =
        if (eI.symm a).1 = (eI.symm b).1 then
          curvatureVal n (cyclicConn (T.scale (κ * ζbar ^ (eI.symm a).1.1.1)))
            ((σ (eI.symm a).1.2)⁻¹ • x)
            (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ (eI.symm a).1.2)⁻¹ • y) x (u i))
            (eI.symm a).2 (eI.symm b).2
        else 0 := by
    intro x u a b
    rcases ha : eI.symm a with ⟨⟨s₁, q₁⟩, j₁⟩
    rcases hb : eI.symm b with ⟨⟨s₂, q₂⟩, j₂⟩
    dsimp only
    by_cases hbk : (s₁, q₁) = (s₂, q₂)
    · obtain ⟨hs12, hq12⟩ := Prod.mk.inj hbk; subst hs12; subst hq12; rw [if_pos rfl]
      let B₀ := cyclicConn (T.scale (κ * ζbar ^ s₁.1))
      let f := fun y : M => (σ q₁)⁻¹ • y
      have hd : extDerivVal n (AMat a b).toFun x u =
          extDerivVal n (B₀ j₁ j₂).toFun (f x) (fun i => mfderiv (𝓡 n) (𝓡 n) f x (u i)) := by
        have hAab : AMat a b = pullbackForm f (hG (σ q₁)⁻¹) (B₀ j₁ j₂) := by
          simp [AMat, ha, hb, Bblk, B₀, f]
        rw [← extDeriv_apply, hAab, extDeriv_pullbackForm]
        exact extDeriv_apply (B₀ j₁ j₂) (f x) _
      have hmul : ∀ i₀ i₁ : Fin 2,
          (evalConnForm n AMat x (u i₀) * evalConnForm n AMat x (u i₁)) a b =
            (evalConnForm n B₀ (f x) (mfderiv (𝓡 n) (𝓡 n) f x (u i₀)) *
              evalConnForm n B₀ (f x) (mfderiv (𝓡 n) (𝓡 n) f x (u i₁))) j₁ j₂ := fun i₀ i₁ => by
        simp only [Matrix.mul_apply]; rw [← Equiv.sum_comp eI, Fintype.sum_prod_type,
          Finset.sum_eq_single (s₁, q₁)]
        · exact Finset.sum_congr rfl fun j _ => by
            simp only [evalConnForm, AMat, Matrix.of_apply, ha, hb, Equiv.symm_apply_apply,
              ↓reduceIte, Bblk, pullbackForm, B₀, f]; rfl
        · intro bk _ hne; refine Finset.sum_eq_zero fun j _ => ?_
          have hz : evalConnForm n AMat x (u i₀) a (eI (bk, j)) = 0 := by
            simp only [evalConnForm, AMat, Matrix.of_apply, ha, Equiv.symm_apply_apply,
              if_neg hne.symm]; rfl
          rw [hz, zero_mul]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      simp only [curvatureVal, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, hd, hmul]
      rfl
    · rw [if_neg hbk]
      have hA0 : AMat a b = 0 := by simp [AMat, ha, hb, hbk]
      have hd0 : extDerivVal n (AMat a b).toFun x u = 0 := by
        rw [← extDeriv_apply, hA0, extDeriv_zero]
      have hmul0 : ∀ i₀ i₁ : Fin 2,
          (evalConnForm n AMat x (u i₀) * evalConnForm n AMat x (u i₁)) a b = 0 := fun i₀ i₁ => by
        simp only [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
        by_cases h1 : (s₁, q₁) = (eI.symm c).1
        · have h2 : (eI.symm c).1 ≠ (s₂, q₂) := fun h2 => hbk (h1.trans h2)
          have hz : evalConnForm n AMat x (u i₁) c b = 0 := by
            simp only [evalConnForm, AMat, Matrix.of_apply, hb, if_neg h2]; rfl
          rw [hz, mul_zero]
        · have hz : evalConnForm n AMat x (u i₀) a c = 0 := by
            simp only [evalConnForm, AMat, Matrix.of_apply, ha, if_neg h1]; rfl
          rw [hz, zero_mul]
      simp [curvatureVal, hd0, hmul0]
  have hpow_blk : ∀ (q' : ℕ) (x : M) (u : Fin (2 * q') → TangentSpace (𝓡 n) x) (a b : Fin N),
      curvatureWedgePow n AMat x q' u a b =
        if (eI.symm a).1 = (eI.symm b).1 then
          curvatureWedgePow n (cyclicConn (T.scale (κ * ζbar ^ (eI.symm a).1.1.1)))
            ((σ (eI.symm a).1.2)⁻¹ • x) q'
            (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ (eI.symm a).1.2)⁻¹ • y) x (u i))
            (eI.symm a).2 (eI.symm b).2
        else 0 := by
    intro q'; induction q' with
    | zero =>
      intro x u a b; simp only [curvatureWedgePow, Matrix.one_apply]
      by_cases hbk : (eI.symm a).1 = (eI.symm b).1
      · rw [if_pos hbk]
        by_cases hj : (eI.symm a).2 = (eI.symm b).2
        · rw [if_pos (eI.symm.injective (Prod.ext hbk hj)), if_pos hj]
        · rw [if_neg (fun h => hj (by rw [h])), if_neg hj]
      · rw [if_neg hbk, if_neg (fun h => hbk (by rw [h]))]
    | succ q' ih =>
      intro x u a b
      simp only [curvatureWedgePow, matFormWedge, zsmul_mat_eq, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul]
      by_cases hbk : (eI.symm a).1 = (eI.symm b).1
      · rw [if_pos hbk]; congr 1; refine Finset.sum_congr rfl fun _ _ => ?_
        congr 1; rw [← Equiv.sum_comp eI, Fintype.sum_prod_type,
          Finset.sum_eq_single (eI.symm a).1]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hej : eI.symm (eI ((eI.symm a).1, j)) = ((eI.symm a).1, j) :=
            Equiv.symm_apply_apply _ _
          rw [ih, hcurv_blk, hej]; dsimp only
          rw [if_pos rfl, if_pos hbk]
          rcases h1 : (eI.symm a).1 with ⟨sa, qa⟩
          rcases h2 : (eI.symm b).1 with ⟨sb, qb⟩
          rcases Prod.mk.inj (h1.symm.trans (hbk.trans h2)) with ⟨rfl, rfl⟩; rfl
        · intro bk _ hne; refine Finset.sum_eq_zero fun j _ => ?_
          rw [ih, if_neg (by simpa using hne.symm), zero_mul]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      · rw [if_neg hbk]; apply mul_eq_zero_of_right
        refine Finset.sum_eq_zero fun _ _ => ?_; apply mul_eq_zero_of_right
        refine Finset.sum_eq_zero fun c _ => ?_
        rw [ih, hcurv_blk]
        by_cases h1 : (eI.symm a).1 = (eI.symm c).1
        · rw [if_neg (fun h2 => hbk (h1.trans h2)), mul_zero]
        · rw [if_neg h1, zero_mul]
  have htrace_formula : ∀ (g : G) (q' : ℕ) (x : M) (u : Fin (2 * q') → TangentSpace (𝓡 n) x),
      ((ρHom g).1 * curvatureWedgePow n AMat x q' u).trace =
        ∑ q ∈ (Finset.univ : Finset Q).filter (fun q : Q => g • q = q),
          ∑ s : Fin m, cycChar g₀ s (coc g q) *
            (curvatureWedgePow n (cyclicConn (T.scale (κ * ζbar ^ s.1)))
              ((σ q)⁻¹ • x) q'
              (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ q)⁻¹ • y) x (u i))).trace := by
    intro g q' x u
    change (ρMat g * curvatureWedgePow n AMat x q' u).trace = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [← Equiv.sum_comp eI]
    have hterm : ∀ idx : Idx,
        (∑ c : Fin N, ρMat g (eI idx) c * curvatureWedgePow n AMat x q' u c (eI idx)) =
          if g • idx.1.2 = idx.1.2 then
            cycChar g₀ idx.1.1 (coc g idx.1.2) *
              curvatureWedgePow n (cyclicConn (T.scale (κ * ζbar ^ idx.1.1.1)))
                ((σ idx.1.2)⁻¹ • x) q'
                (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ idx.1.2)⁻¹ • y) x (u i))
                idx.2 idx.2
          else 0 := fun ⟨⟨s, q⟩, j⟩ => by
      let c₀ : Fin N := eI ((s, g⁻¹ • q), j)
      rw [Finset.sum_eq_single c₀]
      · have hr : ρMat g (eI ((s, q), j)) c₀ = cycChar g₀ s (coc g (g⁻¹ • q)) := by
          simp [ρMat, c₀]
        have hc0e : eI.symm c₀ = ((s, g⁻¹ • q), j) := Equiv.symm_apply_apply _ _
        rw [hr, hpow_blk, hc0e, Equiv.symm_apply_apply]; dsimp only
        by_cases hq : g • q = q
        · have hq' : g⁻¹ • q = q := by conv_lhs => rw [← hq, inv_smul_smul]
          have hp' : (s, g⁻¹ • q) = (s, q) := Prod.ext rfl hq'
          have hif1 : (if (s, g⁻¹ • q) = (s, q) then
              curvatureWedgePow n (cyclicConn (T.scale (κ * ζbar ^ s.1))) ((σ (g⁻¹ • q))⁻¹ • x) q'
                (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ (g⁻¹ • q))⁻¹ • y) x (u i)) j j
              else 0) =
              curvatureWedgePow n (cyclicConn (T.scale (κ * ζbar ^ s.1))) ((σ q)⁻¹ • x) q'
                (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ q)⁻¹ • y) x (u i)) j j := by
            rw [if_pos hp', hq']
          rw [hif1, if_pos hq, hq']
        · have hq' : (s, g⁻¹ • q) ≠ (s, q) := fun he =>
            hq (by conv_lhs => rw [← (Prod.mk.inj he).2, smul_inv_smul])
          have hif0 : (if (s, g⁻¹ • q) = (s, q) then
              curvatureWedgePow n (cyclicConn (T.scale (κ * ζbar ^ s.1))) ((σ (g⁻¹ • q))⁻¹ • x) q'
                (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ (g⁻¹ • q))⁻¹ • y) x (u i)) j j
              else 0) = 0 := if_neg hq'
          rw [hif0, if_neg hq, mul_zero]
      · intro c _ hcne
        rcases hc : eI.symm c with ⟨⟨sc, qc⟩, jc⟩
        have hn : ¬(s = sc ∧ q = g • qc ∧ j = jc) := fun ⟨hs, hq, hj⟩ => by
          subst hs; subst hq; subst hj
          exact hcne (by dsimp only [c₀]; rw [inv_smul_smul, ← hc, Equiv.apply_symm_apply])
        simp [ρMat, hc, hn]
      · intro hm'; exact (hm' (Finset.mem_univ c₀)).elim
    simp_rw [hterm]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : g • q = q
    · simp only [if_pos hq, ← Finset.mul_sum]
    · simp [if_neg hq]
  refine ⟨⟨N, ρHom, AMat, hinv⟩, ?_, ?_⟩
  · intro g q hq x v
    simp only [equivariantChernCharVal, htrace_formula,
      cyclicConn_trace_gt hp hq, mul_zero, Finset.sum_const_zero]
  · intro g x v
    simp only [equivariantChernCharVal, htrace_formula, cyclicConn_trace_eq hp,
      tupleWedge_scale hp]
    have hinner : ∀ q : Q,
        (∑ s : Fin m, cycChar g₀ s (coc g q) *
          ((p : ℂ) * ((κ * ζbar ^ s.1) *
            (tupleWedge T.beta).toFun ((σ q)⁻¹ • x.1)
              (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ q)⁻¹ • y) x.1 (v i).1)))) =
        (if (coc g q).1 = g₀ then ((m : ℕ) : ℂ) else 0) * (p : ℂ) * κ *
          (tupleWedge T.beta).toFun ((σ q)⁻¹ • x.1)
            (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ q)⁻¹ • y) x.1 (v i).1) := fun q => by
      have horth : (if (coc g q).1 = g₀ then ((m : ℕ) : ℂ) else 0) =
          ∑ s : Fin m, cycChar g₀ s (coc g q) * (primRoot m ^ (m - 1)) ^ s.1 := by
        rw [cycChar_orth g₀ (coc g q)]; by_cases hc : (coc g q).1 = g₀ <;> simp [hc, m]
      rw [horth, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by dsimp only [ζbar]; ring
    simp_rw [hinner]
    have hiff : ∀ q : Q, (g • q = q ∧ (coc g q).1 = g₀) ↔ (σ q)⁻¹ * g * σ q = g₀ := by
      intro q; constructor
      · rintro ⟨hq, hc⟩; dsimp only [coc] at hc; rwa [hq] at hc
      · intro he
        have hq : g • q = q := by
          conv_lhs => rw [← hσ q]
          conv_rhs => rw [← hσ q]
          change ((g * σ q : G) : Q) = ((σ q : G) : Q)
          rw [QuotientGroup.eq]
          have h1 : g * σ q = σ q * g₀ := by
            calc g * σ q = σ q * ((σ q)⁻¹ * g * σ q) := by group
              _ = σ q * g₀ := by rw [he]
          rw [h1, show (σ q * g₀)⁻¹ * σ q = g₀⁻¹ by group]
          exact inv_mem (Subgroup.mem_zpowers g₀)
        exact ⟨hq, by dsimp only [coc]; rwa [hq]⟩
    have hflt_sum :
        (∑ q ∈ (Finset.univ : Finset Q).filter (fun q : Q => g • q = q),
          (if (coc g q).1 = g₀ then ((m : ℕ) : ℂ) else 0) * (p : ℂ) * κ *
            (tupleWedge T.beta).toFun ((σ q)⁻¹ • x.1)
              (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ q)⁻¹ • y) x.1 (v i).1)) =
        ((m : ℕ) : ℂ) * (p : ℂ) * κ *
          ∑ q ∈ (Finset.univ : Finset Q).filter (fun q : Q => (σ q)⁻¹ * g * σ q = g₀),
            (tupleWedge T.beta).toFun ((σ q)⁻¹ • x.1)
              (fun i => mfderiv (𝓡 n) (𝓡 n) (fun y => (σ q)⁻¹ • y) x.1 (v i).1) := by
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h1 : g • q = q
      · rw [if_pos h1]
        by_cases h2 : (coc g q).1 = g₀
        · rw [if_pos h2, if_pos ((hiff q).mp ⟨h1, h2⟩)]
        · rw [if_neg h2, if_neg (fun h => h2 ((hiff q).mpr h).2)]; ring
      · rw [if_neg h1, if_neg (fun h => h1 ((hiff q).mpr h).1)]
    rw [hflt_sum]
    have hconst : ((p.factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ p *
        (((m : ℕ) : ℂ) * (p : ℂ) * κ) =
        ((m : ℕ) : ℂ) / ((Z.card : ℕ) : ℂ) := by
      dsimp only [κ]
      have hpf : (p.factorial : ℂ) = (p : ℂ) * (((p - 1).factorial : ℕ) : ℂ) := by
        rcases Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega) with ⟨p', rfl⟩
        simp [Nat.factorial_succ]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpm0 : (((p - 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hprod_pow : (Complex.I / (2 * (Real.pi : ℂ))) ^ p *
          (-2 * (Real.pi : ℂ) * Complex.I) ^ p = 1 := by
        rw [← mul_pow]
        have h1 : Complex.I * (-2 * (Real.pi : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) := by
          calc Complex.I * (-2 * (Real.pi : ℂ) * Complex.I)
              = -(2 * (Real.pi : ℂ)) * (Complex.I * Complex.I) := by ring
            _ = 2 * (Real.pi : ℂ) := by rw [Complex.I_mul_I]; ring
        rw [div_mul_eq_mul_div, h1, div_self h2pi, one_pow]
      rw [hpf, mul_inv]
      calc ((p : ℂ)⁻¹ * (((p - 1).factorial : ℕ) : ℂ)⁻¹) *
            (Complex.I / (2 * (Real.pi : ℂ))) ^ p *
            (((m : ℕ) : ℂ) * (p : ℂ) *
              ((((p - 1).factorial : ℕ) : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I) ^ p /
                ((Z.card : ℕ) : ℂ)))
          = (((p : ℂ)⁻¹ * (p : ℂ)) *
              ((((p - 1).factorial : ℕ) : ℂ)⁻¹ * (((p - 1).factorial : ℕ) : ℂ)) *
              ((Complex.I / (2 * (Real.pi : ℂ))) ^ p *
                (-2 * (Real.pi : ℂ) * Complex.I) ^ p)) *
            (((m : ℕ) : ℂ) / ((Z.card : ℕ) : ℂ)) := by ring
        _ = ((m : ℕ) : ℂ) / ((Z.card : ℕ) : ℂ) := by
            rw [inv_mul_cancel₀ hp0, inv_mul_cancel₀ hpm0, hprod_pow, one_mul, one_mul, one_mul]
    rw [← mul_assoc, hconst]; rfl

lemma map_fixedTangent_mem {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G)
    (g h : G) (x : fixedSet (M := M) g)
    (hx' : h • x.1 ∈ fixedSet (M := M) (h * g * h⁻¹))
    (w : fixedTangent n g x) :
    mfderiv (𝓡 n) (𝓡 n) (fun y : M => h • y) x.1 w.1 ∈
      fixedTangent n (h * g * h⁻¹) ⟨h • x.1, hx'⟩ := by
  change Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) (h • x.1) →L[ℝ] TangentSpace (𝓡 n) z)
      (mfderiv (𝓡 n) (𝓡 n) (fun y : M => (h * g * h⁻¹) • y) (h • x.1)) hx'
      (mfderiv (𝓡 n) (𝓡 n) (fun y : M => h • y) x.1 w.1) -
    mfderiv (𝓡 n) (𝓡 n) (fun y : M => h • y) x.1 w.1 = 0
  apply sub_eq_zero.mpr
  have hact : (fun y : M => (h * g * h⁻¹) • (h • y)) = (fun y : M => h • (g • y)) :=
    funext fun y => by rw [← mul_smul, ← mul_smul]; congr 1; group
  have hc1 := mfderiv_comp x.1 ((hG (h * g * h⁻¹) (h • x.1)).mdifferentiableAt (by simp))
    ((hG h x.1).mdifferentiableAt (by simp))
  have hc2 := mfderiv_comp x.1 ((hG h (g • x.1)).mdifferentiableAt (by simp))
    ((hG g x.1).mdifferentiableAt (by simp))
  have hfw := fixedTangent_apply g x w
  have hfx : g • x.1 = x.1 := x.2
  have hrec0 : ∀ {a b : M} (p : b = a)
      (L' : TangentSpace (𝓡 n) a →L[ℝ] TangentSpace (𝓡 n) b) (u : TangentSpace (𝓡 n) a),
      (Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) a →L[ℝ] TangentSpace (𝓡 n) z) L' p) u =
        Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) z) (L' u) p := by
    rintro a _ rfl L' u; rfl
  have hrhs : Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) z)
      (mfderiv (𝓡 n) (𝓡 n) (fun y : M => h • y) (g • x.1)
        (mfderiv (𝓡 n) (𝓡 n) (fun y : M => g • y) x.1 w.1))
      (congrArg (h • ·) hfx) =
      mfderiv (𝓡 n) (𝓡 n) (fun y : M => h • y) x.1 w.1 := by
    have haux : ∀ (z : M) (hz : z = x.1) (v0 : TangentSpace (𝓡 n) z),
        Eq.rec (motive := fun y _ => TangentSpace (𝓡 n) y) v0 hz = w.1 →
        Eq.rec (motive := fun y _ => TangentSpace (𝓡 n) y)
          (mfderiv (𝓡 n) (𝓡 n) (fun y : M => h • y) z v0) (congrArg (h • ·) hz) =
          mfderiv (𝓡 n) (𝓡 n) (fun y : M => h • y) x.1 w.1 := by
      rintro _ rfl v0 hv0; exact congrArg _ hv0
    exact haux (g • x.1) hfx _ (by rwa [← hrec0 hfx])
  have hfn_congr : ∀ (f₁ f₂ : M → M) (hf : f₁ = f₂) (h1 : f₁ x.1 = h • x.1)
      (h2 : f₂ x.1 = h • x.1),
      Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) z)
        (mfderiv (𝓡 n) (𝓡 n) f₁ x.1 w.1) h1 =
      Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) z)
        (mfderiv (𝓡 n) (𝓡 n) f₂ x.1 w.1) h2 := by
    rintro f₁ _ rfl h1 h2; rfl
  have hcomp_eq : Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) z)
      (mfderiv (𝓡 n) (𝓡 n) (fun y => (h * g * h⁻¹) • y) (h • x.1)
        (mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x.1 w.1)) hx' =
      Eq.rec (motive := fun z _ => TangentSpace (𝓡 n) z)
        (mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) (g • x.1)
          (mfderiv (𝓡 n) (𝓡 n) (fun y => g • y) x.1 w.1))
        (congrArg (h • ·) hfx) := by
    have h1 := (DFunLike.congr_fun hc1 w.1).symm
    have h2 := (DFunLike.congr_fun hc2 w.1).symm
    dsimp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, h2]
    exact hfn_congr _ _ hact hx' (congrArg (h • ·) hfx)
  exact (hrec0 hx' _ _).trans (hcomp_eq.trans hrhs)

theorem realize_single_degree {n p : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G)
    (hp : 1 ≤ p) (φ : ∀ g : G, FixedDiffForm n M g (2 * p))
    (hφ_inv : IsDelocalizedInvariant n φ)
    (hloc : ∀ g₀ : G, ∃ (ι : Type) (_ : Fintype ι) (T : ι → PairTuple n M p),
      (∀ i, (T i).IsInv (Subgroup.zpowers g₀)) ∧
      ∀ (x : fixedSet (M := M) g₀) (v : Fin (2 * p) → fixedTangent n g₀ x),
        (∑ i : ι, (tupleWedge (T i).beta).toFun x.1 (fun a => (v a).1)) =
          (φ g₀).toFun x v) :
    ∃ E : InvConnPkg n M G,
      (∀ (g : G) (q : ℕ), p < q → ∀ (x : fixedSet (M := M) g)
        (v : Fin (2 * q) → fixedTangent n g x),
        equivariantChernCharVal n E.ρ E.A g q x v = 0) ∧
      (∀ (g : G) (x : fixedSet (M := M) g) (v : Fin (2 * p) → fixedTangent n g x),
        equivariantChernCharVal n E.ρ E.A g p x v = (φ g).toFun x v) := by
  classical
  have hclass : ∀ g₀ : G, ∃ E : InvConnPkg n M G,
      (∀ (g : G) (q : ℕ), p < q → ∀ (x : fixedSet (M := M) g)
        (v : Fin (2 * q) → fixedTangent n g x),
        equivariantChernCharVal n E.ρ E.A g q x v = 0) ∧
      (∀ (g : G) (x : fixedSet (M := M) g) (v : Fin (2 * p) → fixedTangent n g x),
        equivariantChernCharVal n E.ρ E.A g p x v =
          if ∃ k : G, k⁻¹ * g * k = g₀ then (φ g).toFun x v else 0) := fun g₀ => by
    rcases hloc g₀ with ⟨ι, hι, T, hTinv, hTsum⟩
    let _ := hι
    let Fpkg : ι → InvConnPkg n M G := fun i =>
      (induceTuplePkg hG hp g₀ (T i) (hTinv i)).choose
    have hF_gt : ∀ i g q, p < q → ∀ x v,
        equivariantChernCharVal n (Fpkg i).ρ (Fpkg i).A g q x v = 0 :=
      fun i => (induceTuplePkg hG hp g₀ (T i) (hTinv i)).choose_spec.1
    have hF_eq := fun i => (induceTuplePkg hG hp g₀ (T i) (hTinv i)).choose_spec.2
    rcases finsetSumPkg (Finset.univ : Finset ι) Fpkg with ⟨E, hE⟩
    refine ⟨E, fun g q hq x v => by simp [hE, hF_gt _ g q hq], fun g x v => ?_⟩
    rw [hE]
    let C := Subgroup.zpowers g₀
    let Z := (Finset.univ : Finset G).filter (fun k : G => k⁻¹ * g₀ * k = g₀)
    let Qg := (Finset.univ : Finset (G ⧸ C)).filter
      (fun q : G ⧸ C => (Quotient.out q)⁻¹ * g * Quotient.out q = g₀)
    have hsum1 : (∑ i : ι, equivariantChernCharVal n (Fpkg i).ρ (Fpkg i).A g p x v) =
        (((orderOf g₀ : ℂ) / (Z.card : ℂ))) * ∑ i : ι, ∑ q ∈ Qg,
          (tupleWedge (T i).beta).toFun ((Quotient.out q)⁻¹ • x.1)
            (fun a => mfderiv (𝓡 n) (𝓡 n)
              (fun y : M => (Quotient.out q)⁻¹ • y) x.1 (v a).1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hF_eq i g x v
    rw [hsum1, Finset.sum_comm]
    have hq_val : ∀ q ∈ Qg,
        (∑ i : ι, (tupleWedge (T i).beta).toFun ((Quotient.out q)⁻¹ • x.1)
          (fun a => mfderiv (𝓡 n) (𝓡 n)
            (fun y : M => (Quotient.out q)⁻¹ • y) x.1 (v a).1)) =
        (φ g).toFun x v := fun q hq => by
      have hconj : (Quotient.out q)⁻¹ * g * Quotient.out q = g₀ := (Finset.mem_filter.mp hq).2
      let h := (Quotient.out q)⁻¹
      have hconj' : h * g * h⁻¹ = g₀ := by simpa [h] using hconj
      have hx' : h • x.1 ∈ fixedSet (M := M) (h * g * h⁻¹) := by
        change (h * g * h⁻¹) • (h • x.1) = h • x.1
        rw [← mul_smul, show h * g * h⁻¹ * h = h * g by group, mul_smul, x.2]
      have hx0 : h • x.1 ∈ fixedSet (M := M) g₀ := hconj' ▸ hx'
      let w' : Fin (2 * p) → fixedTangent n (h * g * h⁻¹) ⟨h • x.1, hx'⟩ :=
        fun a => ⟨mfderiv (𝓡 n) (𝓡 n) (fun y => h • y) x.1 (v a).1,
          map_fixedTangent_mem hG g h x hx' (v a)⟩
      have hcast_phi : ∀ (g₁ g₂ : G) (hg : g₁ = g₂)
          (hx1 : h • x.1 ∈ fixedSet (M := M) g₁) (hx2 : h • x.1 ∈ fixedSet (M := M) g₂)
          (u1 : Fin (2 * p) → fixedTangent n g₁ ⟨h • x.1, hx1⟩)
          (u2 : Fin (2 * p) → fixedTangent n g₂ ⟨h • x.1, hx2⟩),
          (∀ a, (u1 a).1 = (u2 a).1) →
          (φ g₂).toFun ⟨h • x.1, hx2⟩ u2 = (φ g₁).toFun ⟨h • x.1, hx1⟩ u1 := by
        intro g₁ g₂ hg hx1 hx2 u1 u2 hu; subst hg
        congr 1; funext a; exact Subtype.ext (hu a).symm
      have hw0 : ∀ a : Fin (2 * p), (w' a).1 ∈ fixedTangent n g₀ ⟨h • x.1, hx0⟩ := fun a => by
        have haux : ∀ (g₁ g₂ : G) (hg : g₁ = g₂) (p1 : h • x.1 ∈ fixedSet g₁)
            (p2 : h • x.1 ∈ fixedSet g₂) (vec : TangentSpace (𝓡 n) (h • x.1)),
            vec ∈ fixedTangent n g₁ ⟨h • x.1, p1⟩ → vec ∈ fixedTangent n g₂ ⟨h • x.1, p2⟩ := by
          rintro g₁ _ rfl p1 p2 vec hv; exact hv
        exact haux _ _ hconj' hx' hx0 (w' a).1 (w' a).2
      exact (hTsum ⟨h • x.1, hx0⟩ (fun a => ⟨(w' a).1, hw0 a⟩)).trans
        ((hcast_phi _ _ hconj' hx' hx0 w' _ fun _ => rfl).trans
          (hφ_inv g h x hx' v w' fun _ => rfl))
    rw [Finset.sum_congr rfl hq_val, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    by_cases hex : ∃ k : G, k⁻¹ * g * k = g₀
    · rw [if_pos hex]
      rcases hex with ⟨k₀, hk₀⟩
      let Kg : Finset G := Finset.univ.filter (fun k : G => k⁻¹ * g * k = g₀)
      have hKZ : Kg.card = Z.card :=
        Finset.card_bij (fun k _ => k₀⁻¹ * k)
          (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 := (Finset.mem_filter.mp hk).2
            calc (k₀⁻¹ * k)⁻¹ * g₀ * (k₀⁻¹ * k) = k⁻¹ * (k₀ * g₀ * k₀⁻¹) * k := by group
              _ = k⁻¹ * g * k := by rw [← hk₀]; group
              _ = g₀ := h1⟩)
          (fun _ _ _ _ h => mul_left_cancel h)
          (fun z hz => ⟨k₀ * z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 := (Finset.mem_filter.mp hz).2
            calc (k₀ * z)⁻¹ * g * (k₀ * z) = z⁻¹ * (k₀⁻¹ * g * k₀) * z := by group
              _ = g₀ := by rw [hk₀, h1]⟩, by group⟩)
      have hc_comm : ∀ c : C, c.1⁻¹ * g₀ * c.1 = g₀ := fun c => by
        rcases Subgroup.mem_zpowers_iff.mp c.2 with ⟨z, hz⟩
        rw [← hz, ← zpow_neg,
          show g₀ ^ (-z) * g₀ * g₀ ^ z = g₀ ^ (-z) * g₀ ^ (1 : ℤ) * g₀ ^ z by simp,
          ← zpow_add, ← zpow_add]; simp
      have hQCK : Qg.card * orderOf g₀ = Kg.card := by
        rw [← Fintype.card_zpowers, ← Finset.card_univ, ← Finset.card_product]
        refine Finset.card_bij (fun qc _ => Quotient.out qc.1 * qc.2.1)
          (fun ⟨q, c⟩ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hq := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
            calc (Quotient.out q * c.1)⁻¹ * g * (Quotient.out q * c.1)
                = c.1⁻¹ * ((Quotient.out q)⁻¹ * g * Quotient.out q) * c.1 := by group
              _ = g₀ := by rw [hq, hc_comm c]⟩)
          (fun ⟨q₁, c₁⟩ _ ⟨q₂, c₂⟩ _ heq => by
            have hq : q₁ = q₂ := by
              have h1 : ((Quotient.out q₁ * c₁.1 : G) : G ⧸ C) =
                  ((Quotient.out q₂ * c₂.1 : G) : G ⧸ C) := congrArg _ heq
              have hqr : ∀ (q : G ⧸ C) (c : C), ((Quotient.out q * c.1 : G) : G ⧸ C) = q := by
                intro q c; conv_rhs => rw [← Quotient.out_eq q]
                rw [QuotientGroup.eq]
                have : (Quotient.out q * c.1)⁻¹ * Quotient.out q = c.1⁻¹ := by group
                rw [this]; exact inv_mem c.2
              rwa [hqr, hqr] at h1
            subst hq; exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq)))
          (fun k hk => by
            let q : G ⧸ C := (k : G ⧸ C)
            let c : C := ⟨(Quotient.out q)⁻¹ * k,
              QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q))⟩
            have hq_mem : q ∈ Qg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hk1 := (Finset.mem_filter.mp hk).2
              have h2 : c.1⁻¹ * ((Quotient.out q)⁻¹ * g * Quotient.out q) * c.1 = g₀ := by
                rw [← hk1, show k = Quotient.out q * c.1 by simp [c]]; group
              calc (Quotient.out q)⁻¹ * g * Quotient.out q
                  = c.1 * (c.1⁻¹ * ((Quotient.out q)⁻¹ * g * Quotient.out q) * c.1) * c.1⁻¹ := by
                      group
                _ = (c⁻¹).1⁻¹ * g₀ * (c⁻¹).1 := by rw [h2]; simp
                _ = g₀ := hc_comm c⁻¹⟩
            exact ⟨(q, c), Finset.mem_product.mpr ⟨hq_mem, Finset.mem_univ _⟩, by simp [c]⟩)
      have hZ_ne : ((Z.card : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨1, by simp [Z]⟩).ne'
      have hcard_eq : ((orderOf g₀ : ℕ) : ℂ) * (Qg.card : ℂ) = ((Z.card : ℕ) : ℂ) := by
        rw [mul_comm]; exact_mod_cast hQCK.trans hKZ
      rw [div_mul_eq_mul_div, hcard_eq, div_self hZ_ne, one_mul]
    · rw [if_neg hex]
      have hQ0 : Qg = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq =>
        hex ⟨Quotient.out q, (Finset.mem_filter.mp hq).2⟩
      simp [hQ0]
  let conjSetoid : Setoid G :=
    { r := fun a b => ∃ k : G, k⁻¹ * b * k = a
      iseqv :=
        { refl := fun a => ⟨1, by simp⟩
          symm := fun ⟨k, hk⟩ => ⟨k⁻¹, by rw [← hk]; group⟩
          trans := fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₂ * k₁, by rw [← h₁, ← h₂]; group⟩ } }
  let Cls := Quotient conjSetoid
  rcases finsetSumPkg (Finset.univ : Finset Cls)
    (fun cl : Cls => (hclass (Quotient.out cl)).choose) with ⟨Etot, hEtot⟩
  refine ⟨Etot, fun g q hq x v => ?_, fun g x v => ?_⟩
  · rw [hEtot]; exact Finset.sum_eq_zero fun cl _ =>
      (hclass (Quotient.out cl)).choose_spec.1 g q hq x v
  · rw [hEtot]
    let cl_g : Cls := Quotient.mk conjSetoid g
    rw [Finset.sum_eq_single cl_g]
    · rw [(hclass (Quotient.out cl_g)).choose_spec.2 g x v, if_pos]
      exact Quotient.exact (Quotient.out_eq cl_g)
    · intro cl _ hne
      rw [(hclass (Quotient.out cl)).choose_spec.2 g x v, if_neg]
      intro hrel; exact hne ((Quotient.out_eq cl).symm.trans (Quotient.sound hrel))
    · intro hm'; exact (hm' (Finset.mem_univ cl_g)).elim

end FourierInduction

/-! ## Section 5: Bochner linearization, Ostrand colored covers, and the main theorem -/

section BochnerLinearization

open OMA.S_mo_343952

structure BochnerChart (n : ℕ) {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    {G : Type v} [Group G] [MulAction G M] (g₀ : G) where
  U : Set M
  B : Set (Euc n)
  Φ : M → Euc n
  Ψ : Euc n → M
  L : Euc n →L[ℝ] Euc n
  P : Euc n →L[ℝ] Euc n
  hU_open : IsOpen U
  hB_open : IsOpen B
  hU_inv : ∀ (c : Subgroup.zpowers g₀) {y : M}, y ∈ U → c.1 • y ∈ U
  hΦ_smooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ U
  hΨ_smooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Ψ B
  hΦ_maps : Set.MapsTo Φ U B
  hΨ_maps : Set.MapsTo Ψ B U
  hleft : ∀ {y : M}, y ∈ U → Ψ (Φ y) = y
  hright : ∀ {u : Euc n}, u ∈ B → Φ (Ψ u) = u
  hΦ_eqv : ∀ {y : M}, y ∈ U → Φ (g₀ • y) = L (Φ y)
  hL_maps : Set.MapsTo L B B
  hP_maps : Set.MapsTo P B B
  hPL : P.comp L = P
  hLP : L.comp P = P
  hP_fix : ∀ {u : Euc n}, L u = u → P u = u

lemma contMDiffOn_self_iff_contDiffOn {n : ℕ} {f : Euc n → Euc n} {s : Set (Euc n)} :
    ContMDiffOn (𝓡 n) (𝓡 n) ∞ f s ↔ ContDiffOn ℝ ∞ f s :=
  contMDiffOn_iff_contDiffOn

lemma exists_bochnerChart {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G)
    (g₀ : G) (x₀ : fixedSet (M := M) g₀) {U_ext : Set M}
    (hUo : IsOpen U_ext) (hx₀ : x₀.1 ∈ U_ext) :
    ∃ bc : BochnerChart n (M := M) g₀,
      x₀.1 ∈ bc.U ∧ bc.U ⊆ U_ext ∧ bc.Φ x₀.1 = 0 := by
  let m := orderOf g₀
  have hm : 0 < m := orderOf_pos g₀
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hgm : g₀ ^ m = 1 := pow_orderOf_eq_one g₀
  let C := Subgroup.zpowers g₀
  have hpow_fix : ∀ k : ℕ, (g₀ ^ k) • x₀.1 = x₀.1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, x₀.2]
  have hpow_mod : ∀ (k : ℕ) (y : M), (g₀ ^ (k % m)) • y = (g₀ ^ k) • y := fun k y => by
    conv_rhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hgm, one_pow, one_mul]
  let e := chartAt (Euc n) x₀.1
  let a₀ : Euc n := e x₀.1
  have hx_src : x₀.1 ∈ e.source := mem_chart_source (Euc n) x₀.1
  have ha₀_tgt : a₀ ∈ e.target := e.map_source hx_src
  have he_sm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hesymm_sm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  let U₀ : Set M := ⋂ j : Fin m, (fun y : M => (g₀ ^ j.1) • y) ⁻¹' (e.source ∩ U_ext)
  have hU₀_open : IsOpen U₀ :=
    isOpen_iInter_of_finite fun j => (e.open_source.inter hUo).preimage (hG (g₀ ^ j.1)).continuous
  have hx₀_U₀ : x₀.1 ∈ U₀ := Set.mem_iInter.mpr fun j => by
    change (g₀ ^ j.1) • x₀.1 ∈ e.source ∩ U_ext; rw [hpow_fix j.1]; exact ⟨hx_src, hx₀⟩
  have hU₀_sub : U₀ ⊆ e.source ∩ U_ext := fun y hy => by
    have h0 : (g₀ ^ (0 : ℕ)) • y ∈ e.source ∩ U_ext := Set.mem_iInter.mp hy ⟨0, hm⟩
    rwa [pow_zero, one_smul] at h0
  have hU₀_g₀ : ∀ {y : M}, y ∈ U₀ → g₀ • y ∈ U₀ := fun {y} hy =>
    Set.mem_iInter.mpr fun j => by
      change (g₀ ^ j.1) • (g₀ • y) ∈ e.source ∩ U_ext
      rw [← mul_smul, ← pow_succ, ← hpow_mod (j.1 + 1)]
      exact Set.mem_iInter.mp hy ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩
  have hU₀_pow : ∀ (k : ℕ) {y : M}, y ∈ U₀ → (g₀ ^ k) • y ∈ U₀ := by
    intro k; induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', mul_smul]; exact hU₀_g₀ (ih hy)
  let φ₀ : M → Euc n := fun y => e y - a₀
  have hφ₀_x : φ₀ x₀.1 = 0 := sub_self a₀
  have hφ₀_sm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ₀ e.source := he_sm.sub contMDiffOn_const
  let conjPow : ℕ → Euc n → Euc n := fun k u => φ₀ ((g₀ ^ k) • e.symm (u + a₀))
  let V₀ : Set (Euc n) := {u : Euc n | u + a₀ ∈ e.target ∧ e.symm (u + a₀) ∈ U₀}
  have hV₀_open : IsOpen V₀ :=
    (e.symm.isOpen_inter_preimage hU₀_open).preimage (continuous_id.add continuous_const)
  have h0_V₀ : (0 : Euc n) ∈ V₀ := by
    change (0 : Euc n) + a₀ ∈ e.target ∩ e.symm ⁻¹' U₀
    rw [zero_add]
    exact ⟨ha₀_tgt, by change e.symm (e x₀.1) ∈ U₀; rw [e.left_inv hx_src]; exact hx₀_U₀⟩
  have hconj_sm : ∀ k : ℕ, ContDiffOn ℝ ∞ (conjPow k) V₀ := fun k => by
    rw [← contMDiffOn_self_iff_contDiffOn]
    have hsh : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun u : Euc n => u + a₀) V₀ :=
      contMDiffOn_id.add contMDiffOn_const
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun u : Euc n => e.symm (u + a₀)) V₀ :=
      hesymm_sm.comp hsh (fun _ hu => hu.1)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun u : Euc n => (g₀ ^ k) • e.symm (u + a₀)) V₀ :=
      (hG (g₀ ^ k)).comp_contMDiffOn h1
    exact hφ₀_sm.comp h2 (fun _ hu => (hU₀_sub (hU₀_pow k hu.2)).1)
  have hconj_zero : ∀ k : ℕ, conjPow k 0 = 0 := fun k => by
    dsimp only [conjPow]
    rw [zero_add, e.left_inv hx_src, hpow_fix k, hφ₀_x]
  let L : Euc n →L[ℝ] Euc n := fderiv ℝ (conjPow 1) 0
  have hL_fderiv : HasFDerivAt (conjPow 1) L 0 :=
    (((hconj_sm 1).contDiffAt (hV₀_open.mem_nhds h0_V₀)).differentiableAt
      (by simp)).hasFDerivAt
  have hconj_pow_fderiv : ∀ k : ℕ, HasFDerivAt (conjPow k) (L ^ k) 0 := by
    intro k; induction k with
    | zero =>
      have hev : conjPow 0 =ᶠ[nhds 0] (id : Euc n → Euc n) :=
        Filter.eventually_of_mem (hV₀_open.mem_nhds h0_V₀) fun u hu => by
          dsimp only [conjPow, φ₀, id]
          rw [pow_zero, one_smul, e.right_inv hu.1, add_sub_cancel_right]
      exact (hasFDerivAt_id (0 : Euc n)).congr_of_eventuallyEq hev
    | succ k ih =>
      have hev : conjPow (k + 1) =ᶠ[nhds 0] (conjPow 1 ∘ conjPow k) :=
        Filter.eventually_of_mem (hV₀_open.mem_nhds h0_V₀) fun u hu => by
          dsimp only [conjPow, φ₀, Function.comp_apply]
          have hyk : (g₀ ^ k) • e.symm (u + a₀) ∈ e.source := (hU₀_sub (hU₀_pow k hu.2)).1
          rw [sub_add_cancel, e.left_inv hyk, pow_one, ← mul_smul, ← pow_succ']
      have hcomp : HasFDerivAt (conjPow 1 ∘ conjPow k) (L.comp (L ^ k)) 0 :=
        (by rw [hconj_zero k]; exact hL_fderiv : HasFDerivAt (conjPow 1) L (conjPow k 0)).comp 0 ih
      rw [pow_succ']; exact hcomp.congr_of_eventuallyEq hev
  have hLm : L ^ m = 1 := by
    have heq : conjPow m = conjPow 0 := funext fun u => by dsimp only [conjPow]; rw [hgm, pow_zero]
    exact (hconj_pow_fderiv m).unique (heq ▸ hconj_pow_fderiv 0)
  have hLpow_mod : ∀ k : ℕ, L ^ (k % m) = L ^ k := fun k => by
    conv_rhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hLm, one_pow, one_mul]
  let Linv : Euc n →L[ℝ] Euc n := L ^ (m - 1)
  have hLLinv : L * Linv = 1 := by
    dsimp only [Linv]; rw [← pow_succ', show m - 1 + 1 = m by omega, hLm]
  have hLinvL : Linv * L = 1 := by
    dsimp only [Linv]; rw [← pow_succ, show m - 1 + 1 = m by omega, hLm]
  have hLinv_pow_L : ∀ k : ℕ, Linv ^ k * L ^ k = 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc Linv ^ (k + 1) * L ^ (k + 1)
          = Linv ^ k * (Linv * L) * L ^ k := by rw [pow_succ, pow_succ']; noncomm_ring
        _ = 1 := by rw [hLinvL, mul_one, ih]
  have hL_Linv_succ : ∀ k : ℕ, L * Linv ^ (k + 1) = Linv ^ k := fun k => by
    rw [pow_succ', ← mul_assoc, hLLinv, one_mul]
  have hLinv_last : Linv ^ (m - 1) = L := by
    have h1 : Linv ^ (m - 1) * Linv = 1 := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
      dsimp only [Linv]; rw [← pow_mul, mul_comm, pow_mul, hLm, one_pow]
    calc Linv ^ (m - 1) = (Linv ^ (m - 1) * Linv) * L := by rw [mul_assoc, hLinvL, mul_one]
      _ = L := by rw [h1, one_mul]
  let Φ : M → Euc n :=
    fun y => ((m : ℝ)⁻¹) • ∑ j : Fin m, (Linv ^ j.1) (φ₀ ((g₀ ^ j.1) • y))
  have hΦ_x₀ : Φ x₀.1 = 0 := by
    simp only [Φ, hpow_fix, hφ₀_x, map_zero, Finset.sum_const_zero, smul_zero]
  have hΦ_sm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ U₀ := by
    have hsum_sm : ContMDiffOn (𝓡 n) (𝓡 n) ∞
        (fun y => ∑ j : Fin m, (Linv ^ j.1) (φ₀ ((g₀ ^ j.1) • y))) U₀ :=
      fun y hy => ContMDiffWithinAt.sum fun j _ => by
        have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun z : M => φ₀ ((g₀ ^ j.1) • z)) U₀ :=
          hφ₀_sm.comp ((hG (g₀ ^ j.1)).comp_contMDiffOn contMDiffOn_id)
            (fun _ hz => (hU₀_sub (hU₀_pow j.1 hz)).1)
        exact ((Linv ^ j.1).contDiff.contMDiff.comp_contMDiffOn h1) y hy
    exact (((m : ℝ)⁻¹) • ContinuousLinearMap.id ℝ (Euc n)).contDiff.contMDiff.comp_contMDiffOn
      hsum_sm
  let rotEquiv : Fin m ≃ Fin m :=
    { toFun := fun j => ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun j => ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ hm⟩
      left_inv := fun j => Fin.ext (by
        dsimp only; rw [Nat.mod_add_mod, show j.1 + 1 + (m - 1) = j.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
      right_inv := fun j => Fin.ext (by
        dsimp only; rw [Nat.mod_add_mod, show j.1 + (m - 1) + 1 = j.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]) }
  have hΦ_eqv₀ : ∀ {y : M}, y ∈ U₀ → Φ (g₀ • y) = L (Φ y) := fun {y} _ => by
    dsimp only [Φ]
    rw [map_smul, map_sum]; congr 1
    refine (Fintype.sum_equiv rotEquiv _
      (fun k => L ((Linv ^ k.1) (φ₀ ((g₀ ^ k.1) • y)))) fun j => ?_)
    have hg_step : (g₀ ^ j.1) • (g₀ • y) = (g₀ ^ (rotEquiv j).1) • y := by
      dsimp only [rotEquiv, Equiv.coe_fn_mk]; rw [← mul_smul, ← pow_succ, hpow_mod]
    rw [hg_step]; dsimp only [rotEquiv, Equiv.coe_fn_mk]
    by_cases hlt : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt]
      change (Linv ^ j.1) _ = (L * Linv ^ (j.1 + 1)) _
      rw [hL_Linv_succ]
    · have hj : j.1 = m - 1 := by omega
      have hmod : (j.1 + 1) % m = 0 := by rw [show j.1 + 1 = m by omega, Nat.mod_self]
      rw [hmod, pow_zero, hj, hLinv_last]; rfl
  let P : Euc n →L[ℝ] Euc n := ((m : ℝ)⁻¹) • ∑ j : Fin m, L ^ j.1
  have hP_app : ∀ u : Euc n, P u = ((m : ℝ)⁻¹) • ∑ j : Fin m, (L ^ j.1) u := fun u => by
    dsimp only [P]; rw [smul_apply, FunLike.coe_sum, Finset.sum_apply]
  have hPL : P.comp L = P := ContinuousLinearMap.ext fun u => by
    rw [ContinuousLinearMap.comp_apply, hP_app, hP_app]; congr 1
    exact Fintype.sum_equiv rotEquiv (fun j : Fin m => (L ^ j.1) (L u))
      (fun k : Fin m => (L ^ k.1) u) fun j => by
        dsimp only [rotEquiv, Equiv.coe_fn_mk]; rw [hLpow_mod, pow_succ]; rfl
  have hLP : L.comp P = P := ContinuousLinearMap.ext fun u => by
    rw [ContinuousLinearMap.comp_apply, hP_app, map_smul, map_sum]; congr 1
    exact Fintype.sum_equiv rotEquiv (fun j : Fin m => L ((L ^ j.1) u))
      (fun k : Fin m => (L ^ k.1) u) fun j => by
        dsimp only [rotEquiv, Equiv.coe_fn_mk]; rw [hLpow_mod, pow_succ']; rfl
  have hP_fix : ∀ {u : Euc n}, L u = u → P u = u := fun {u} hLu => by
    have hpow_u : ∀ k : ℕ, (L ^ k) u = u := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ']; change L ((L ^ k) u) = u; rw [ih, hLu]
    dsimp only [P]
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
      hpow_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hm_ne, one_smul]
  have hLP_pow : ∀ (k : ℕ) (u : Euc n), (L ^ k) (P u) = P u := by
    intro k u; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']; change L ((L ^ k) (P u)) = P u; rw [ih]
      exact DFunLike.congr_fun hLP u
  let F : Euc n → Euc n := fun u => Φ (e.symm (u + a₀))
  have hF_zero : F 0 = 0 := by
    dsimp only [F]; rw [zero_add, e.left_inv hx_src, hΦ_x₀]
  have hF_sm : ContDiffOn ℝ ∞ F V₀ := by
    rw [← contMDiffOn_self_iff_contDiffOn]
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun u : Euc n => e.symm (u + a₀)) V₀ :=
      hesymm_sm.comp (contMDiffOn_id.add contMDiffOn_const) (fun _ hu => hu.1)
    exact hΦ_sm.comp h1 (fun _ hu => hu.2)
  have hF_at : ContDiffAt ℝ ∞ F 0 := hF_sm.contDiffAt (hV₀_open.mem_nhds h0_V₀)
  have hF_deriv : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ (Euc n) : Euc n →L[ℝ] Euc n) 0 := by
    have hsum_d : HasFDerivAt (fun u : Euc n => ∑ j : Fin m, (Linv ^ j.1) (conjPow j.1 u))
        (∑ j : Fin m, (Linv ^ j.1).comp (L ^ j.1)) 0 :=
      HasFDerivAt.fun_sum fun j _ => (Linv ^ j.1).hasFDerivAt.comp 0 (hconj_pow_fderiv j.1)
    have hsmul_d := hsum_d.const_smul ((m : ℝ)⁻¹)
    have hclm : ((m : ℝ)⁻¹) • (∑ j : Fin m, (Linv ^ j.1).comp (L ^ j.1)) =
        (ContinuousLinearEquiv.refl ℝ (Euc n) : Euc n →L[ℝ] Euc n) := by
      have hj : ∀ j : Fin m, (Linv ^ j.1).comp (L ^ j.1) = (1 : Euc n →L[ℝ] Euc n) :=
        fun j => hLinv_pow_L j.1
      simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]; rfl
    rw [hclm] at hsmul_d; exact hsmul_d
  have htop_ne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let p : OpenPartialHomeomorph (Euc n) (Euc n) :=
    hF_at.toOpenPartialHomeomorph F hF_deriv htop_ne
  have hp_coe : (p : Euc n → Euc n) = F := rfl
  have h0_psrc : (0 : Euc n) ∈ p.source :=
    hF_at.mem_toOpenPartialHomeomorph_source hF_deriv htop_ne
  have hF_c1 : ContDiffOn ℝ 1 F V₀ := hF_sm.of_le (by simp)
  have hfd_cont : ContinuousOn (fderiv ℝ F) V₀ :=
    hF_c1.continuousOn_fderiv_of_isOpen hV₀_open le_rfl
  let S₁ : Set (Euc n) :=
    (p.source ∩ V₀) ∩ (fderiv ℝ F) ⁻¹' {A : Euc n →L[ℝ] Euc n | ‖(1 : Euc n →L[ℝ] Euc n) - A‖ < 1}
  have hS₁_open : IsOpen S₁ :=
    (hfd_cont.mono Set.inter_subset_right).isOpen_inter_preimage
      (p.open_source.inter hV₀_open)
      (isOpen_lt (continuous_norm.comp (continuous_const.sub continuous_id)) continuous_const)
  have h0_S₁ : (0 : Euc n) ∈ S₁ := by
    refine ⟨⟨h0_psrc, h0_V₀⟩, ?_⟩
    change ‖(1 : Euc n →L[ℝ] Euc n) - fderiv ℝ F 0‖ < 1
    rw [hF_deriv.fderiv]
    have h0 : (1 : Euc n →L[ℝ] Euc n) - (ContinuousLinearEquiv.refl ℝ (Euc n) : Euc n →L[ℝ] Euc n)
        = 0 := sub_self 1
    rw [h0, norm_zero]; exact zero_lt_one
  let T₁ : Set (Euc n) := p.target ∩ p.symm ⁻¹' S₁
  have hT₁_open : IsOpen T₁ := p.symm.isOpen_inter_preimage hS₁_open
  have h0_T₁ : (0 : Euc n) ∈ T₁ := by
    refine ⟨?_, ?_⟩
    · rw [← hF_zero]; exact hF_at.image_mem_toOpenPartialHomeomorph_target hF_deriv htop_ne
    · change p.symm 0 ∈ S₁
      have : p.symm (p 0) = 0 := p.left_inv h0_psrc
      rw [hp_coe, hF_zero] at this; rw [this]; exact h0_S₁
  have hpsymm_sm : ContDiffOn ℝ ∞ p.symm T₁ := fun b hb => by
    have hu : p.symm b ∈ S₁ := hb.2
    set A : Euc n →L[ℝ] Euc n := fderiv ℝ F (p.symm b)
    let R : Euc n →L[ℝ] Euc n := 1 - A
    have hRlt : ‖R‖ < 1 := hu.2
    have hRpow : ∀ k : ℕ, ‖R ^ (k + 1)‖ ≤ ‖R‖ ^ (k + 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' R (k + 1), pow_succ' ‖R‖ (k + 1)]
        exact (ContinuousLinearMap.opNorm_comp_le R (R ^ (k + 1))).trans
          (mul_le_mul_of_nonneg_left ih (norm_nonneg R))
    have hRtail : Summable (fun k : ℕ => R ^ (k + 1)) :=
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (norm_nonneg R) hRlt).mul_right ‖R‖)
        (fun k => by rw [← pow_succ]; exact hRpow k)
    have hRsum : Summable (fun k : ℕ => R ^ k) := (summable_nat_add_iff 1).mp hRtail
    let Binv : Euc n →L[ℝ] Euc n := ∑' k : ℕ, R ^ k
    have hRB : R * Binv = ∑' k : ℕ, R ^ (k + 1) := by
      have := (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n) R).map_tsum hRsum
      simpa only [ContinuousLinearMap.compL_apply, ← ContinuousLinearMap.mul_def,
        ← pow_succ'] using this
    have hBR : Binv * R = ∑' k : ℕ, R ^ (k + 1) := by
      have := ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip R).map_tsum hRsum
      simpa only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
        ← ContinuousLinearMap.mul_def, ← pow_succ] using this
    have hBsplit : Binv = 1 + ∑' k : ℕ, R ^ (k + 1) := by
      simpa only [pow_zero] using hRsum.tsum_eq_zero_add
    have hAB : A * Binv = 1 := by
      have : A = 1 - R := by dsimp only [R]; abel
      rw [this, sub_mul, one_mul, hRB, hBsplit]; abel
    have hBA : Binv * A = 1 := by
      have : A = 1 - R := by dsimp only [R]; abel
      rw [this, mul_sub, mul_one, hBR, hBsplit]; abel
    let f'eq : Euc n ≃L[ℝ] Euc n :=
      { toLinearMap := A.toLinearMap
        invFun := Binv
        left_inv := fun v => by change (Binv * A) v = v; rw [hBA]; rfl
        right_inv := fun v => by change (A * Binv) v = v; rw [hAB]; rfl
        continuous_toFun := A.continuous
        continuous_invFun := Binv.continuous }
    have hf'_coe : (f'eq : Euc n →L[ℝ] Euc n) = fderiv ℝ F (p.symm b) := rfl
    have hFu : ContDiffAt ℝ ∞ F (p.symm b) := hF_sm.contDiffAt (hV₀_open.mem_nhds hu.1.2)
    have hdu : HasFDerivAt p (f'eq : Euc n →L[ℝ] Euc n) (p.symm b) := by
      rw [hp_coe, hf'_coe]; exact (hFu.differentiableAt (by simp)).hasFDerivAt
    exact (p.contDiffAt_symm hb.1 hdu (hp_coe ▸ hFu)).contDiffWithinAt
  let Ψ : Euc n → M := fun b => e.symm (p.symm b + a₀)
  have hΨ_sm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Ψ T₁ := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun b : Euc n => p.symm b + a₀) T₁ :=
      (contMDiffOn_self_iff_contDiffOn.mpr hpsymm_sm).add contMDiffOn_const
    exact hesymm_sm.comp h1 (fun _ hb => hb.2.1.2.1)
  let W₁ : Set M := e.source ∩ φ₀ ⁻¹' S₁
  have hW₁_open : IsOpen W₁ := hφ₀_sm.continuousOn.isOpen_inter_preimage e.open_source hS₁_open
  have hx₀_W₁ : x₀.1 ∈ W₁ := ⟨hx_src, by change φ₀ x₀.1 ∈ S₁; rw [hφ₀_x]; exact h0_S₁⟩
  have hW₁_U₀ : W₁ ⊆ U₀ := fun y hy => by
    have h := hy.2.1.2.2; dsimp only [φ₀] at h
    rw [sub_add_cancel, e.left_inv hy.1] at h; exact h
  have hleft₁ : ∀ {y : M}, y ∈ W₁ → Ψ (Φ y) = y := fun {y} hy => by
    have hFy : p (φ₀ y) = Φ y := by
      change Φ (e.symm (e y - a₀ + a₀)) = Φ y
      rw [sub_add_cancel, e.left_inv hy.1]
    dsimp only [Ψ]; rw [← hFy, p.left_inv hy.2.1.1]
    dsimp only [φ₀]; rw [sub_add_cancel, e.left_inv hy.1]
  have hright₁ : ∀ {b : Euc n}, b ∈ T₁ → Φ (Ψ b) = b := fun {b} hb => by
    change p (p.symm b) = b; exact p.right_inv hb.1
  have hΨ_W₁ : Set.MapsTo Ψ T₁ W₁ := fun b hb => by
    have htgt : p.symm b + a₀ ∈ e.target := hb.2.1.2.1
    refine ⟨e.map_target htgt, ?_⟩
    change e (e.symm (p.symm b + a₀)) - a₀ ∈ S₁
    rw [e.right_inv htgt, add_sub_cancel_right]; exact hb.2
  have hΦ_T₁ : Set.MapsTo Φ W₁ T₁ := fun y hy => by
    have hFy : p (φ₀ y) = Φ y := by
      change Φ (e.symm (e y - a₀ + a₀)) = Φ y
      rw [sub_add_cancel, e.left_inv hy.1]
    rw [← hFy]
    refine ⟨p.map_source hy.2.1.1, ?_⟩
    change p.symm (p (φ₀ y)) ∈ S₁
    rw [p.left_inv hy.2.1.1]; exact hy.2
  let W₂ : Set M := ⋂ j : Fin m, (fun y : M => (g₀ ^ j.1) • y) ⁻¹' W₁
  have hW₂_open : IsOpen W₂ :=
    isOpen_iInter_of_finite fun j => hW₁_open.preimage (hG (g₀ ^ j.1)).continuous
  have hx₀_W₂ : x₀.1 ∈ W₂ :=
    Set.mem_iInter.mpr fun j => by change (g₀ ^ j.1) • x₀.1 ∈ W₁; rw [hpow_fix]; exact hx₀_W₁
  have hW₂_W₁ : W₂ ⊆ W₁ := fun y hy => by
    have h0 : (g₀ ^ (0 : ℕ)) • y ∈ W₁ := Set.mem_iInter.mp hy ⟨0, hm⟩
    rwa [pow_zero, one_smul] at h0
  have hW₂_g₀ : ∀ {y : M}, y ∈ W₂ → g₀ • y ∈ W₂ := fun {y} hy =>
    Set.mem_iInter.mpr fun j => by
      change (g₀ ^ j.1) • (g₀ • y) ∈ W₁
      rw [← mul_smul, ← pow_succ, ← hpow_mod (j.1 + 1)]
      exact Set.mem_iInter.mp hy ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩
  let T₂ : Set (Euc n) := T₁ ∩ Ψ ⁻¹' W₂
  have hT₂_open : IsOpen T₂ := hΨ_sm.continuousOn.isOpen_inter_preimage hT₁_open hW₂_open
  have h0_T₂ : (0 : Euc n) ∈ T₂ := by
    refine ⟨h0_T₁, ?_⟩
    change Ψ 0 ∈ W₂; rw [← hΦ_x₀, hleft₁ hx₀_W₁]; exact hx₀_W₂
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hT₂_open 0 h0_T₂
  let B : Set (Euc n) := {u : Euc n | (∑ j : Fin m, ‖(L ^ j.1) u‖) < ε}
  have hB_open : IsOpen B :=
    isOpen_lt (continuous_finsetSum _ fun j _ => continuous_norm.comp (L ^ j.1).continuous)
      continuous_const
  have h0_B : (0 : Euc n) ∈ B := by
    change (∑ j : Fin m, ‖(L ^ j.1) 0‖) < ε; simpa using hε_pos
  have hB_T₂ : B ⊆ T₂ := fun u hu => hball (by
    rw [Metric.mem_ball, dist_zero_right]
    let j₀ : Fin m := ⟨0, hm⟩
    have hle : ‖(L ^ j₀.1) u‖ ≤ ∑ j : Fin m, ‖(L ^ j.1) u‖ :=
      Finset.single_le_sum (f := fun j : Fin m => ‖(L ^ j.1) u‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j₀)
    have hj₀ : ‖(L ^ j₀.1) u‖ = ‖u‖ := by
      change ‖(L ^ (0 : ℕ)) u‖ = ‖u‖; rw [pow_zero]; rfl
    rw [hj₀] at hle; exact lt_of_le_of_lt hle hu)
  have hL_maps : Set.MapsTo L B B := fun u hu => by
    change (∑ j : Fin m, ‖(L ^ j.1) (L u)‖) < ε
    have heq : (∑ j : Fin m, ‖(L ^ j.1) (L u)‖) = ∑ k : Fin m, ‖(L ^ k.1) u‖ :=
      Fintype.sum_equiv rotEquiv _ (fun k => ‖(L ^ k.1) u‖) fun j => by
        dsimp only [rotEquiv, Equiv.coe_fn_mk]; rw [hLpow_mod, pow_succ]; rfl
    rw [heq]; exact hu
  have hP_maps : Set.MapsTo P B B := fun u hu => by
    change (∑ j : Fin m, ‖(L ^ j.1) (P u)‖) < ε
    have hsumP : (∑ j : Fin m, ‖(L ^ j.1) (P u)‖) = (m : ℝ) * ‖P u‖ := by
      simp only [hLP_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnormP : ‖P u‖ ≤ ((m : ℝ)⁻¹) * ∑ j : Fin m, ‖(L ^ j.1) u‖ := by
      dsimp only [P]; rw [smul_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)),
        FunLike.coe_sum, Finset.sum_apply]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))
    have hle : (m : ℝ) * ‖P u‖ ≤ ∑ j : Fin m, ‖(L ^ j.1) u‖ := by
      calc (m : ℝ) * ‖P u‖
          ≤ (m : ℝ) * (((m : ℝ)⁻¹) * ∑ j : Fin m, ‖(L ^ j.1) u‖) :=
            mul_le_mul_of_nonneg_left hnormP (Nat.cast_nonneg m)
        _ = ∑ j : Fin m, ‖(L ^ j.1) u‖ := by rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
    rw [hsumP]; exact lt_of_le_of_lt hle hu
  let U : Set M := W₂ ∩ Φ ⁻¹' B
  have hU_open : IsOpen U :=
    (hΦ_sm.mono (hW₂_W₁.trans hW₁_U₀)).continuousOn.isOpen_inter_preimage hW₂_open hB_open
  have hx₀_U : x₀.1 ∈ U := ⟨hx₀_W₂, by change Φ x₀.1 ∈ B; rw [hΦ_x₀]; exact h0_B⟩
  have hU_g₀ : ∀ {y : M}, y ∈ U → g₀ • y ∈ U := fun {y} hy =>
    ⟨hW₂_g₀ hy.1, by
      change Φ (g₀ • y) ∈ B
      rw [hΦ_eqv₀ (hW₁_U₀ (hW₂_W₁ hy.1))]; exact hL_maps hy.2⟩
  have hU_pow : ∀ (k : ℕ) {y : M}, y ∈ U → (g₀ ^ k) • y ∈ U := by
    intro k; induction k with
    | zero => intro y hy; simpa using hy
    | succ k ih => intro y hy; rw [pow_succ', mul_smul]; exact hU_g₀ (ih hy)
  have hU_inv : ∀ (c : C) {y : M}, y ∈ U → c.1 • y ∈ U := fun c {y} hy => by
    rw [← zpowExp_spec g₀ c]; exact hU_pow (zpowExp g₀ c).1 hy
  have hU_U₀ : U ⊆ U₀ := fun y hy => hW₁_U₀ (hW₂_W₁ hy.1)
  refine ⟨{
    U := U, B := B, Φ := Φ, Ψ := Ψ, L := L, P := P
    hU_open := hU_open, hB_open := hB_open, hU_inv := hU_inv
    hΦ_smooth := hΦ_sm.mono hU_U₀
    hΨ_smooth := hΨ_sm.mono fun _ hu => (hB_T₂ hu).1
    hΦ_maps := fun _ hy => hy.2
    hΨ_maps := fun u hu => ⟨(hB_T₂ hu).2, by
      change Φ (Ψ u) ∈ B; rw [hright₁ (hB_T₂ hu).1]; exact hu⟩
    hleft := fun hy => hleft₁ (hW₂_W₁ hy.1)
    hright := fun hu => hright₁ (hB_T₂ hu).1
    hΦ_eqv := fun hy => hΦ_eqv₀ (hU_U₀ hy)
    hL_maps := hL_maps, hP_maps := hP_maps
    hPL := hPL, hLP := hLP, hP_fix := hP_fix },
    hx₀_U, fun y hy => (hU₀_sub (hU_U₀ hy)).2, hΦ_x₀⟩

lemma BochnerChart.proj_inv {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] {g₀ : G}
    (bc : BochnerChart n (M := M) g₀) (c : Subgroup.zpowers g₀) {y : M} (hy : y ∈ bc.U) :
    bc.P (bc.Φ (c.1 • y)) = bc.P (bc.Φ y) := by
  have hpow : ∀ (k : ℕ) {z : M}, z ∈ bc.U → bc.P (bc.Φ ((g₀ ^ k) • z)) = bc.P (bc.Φ z) := by
    intro k; induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have hkz : (g₀ ^ k) • z ∈ bc.U :=
        bc.hU_inv ⟨g₀ ^ k, ⟨(k : ℤ), zpow_natCast g₀ k⟩⟩ hz
      rw [pow_succ', mul_smul, bc.hΦ_eqv hkz]
      exact (DFunLike.congr_fun bc.hPL (bc.Φ ((g₀ ^ k) • z))).trans (ih hz)
  rw [← zpowExp_spec g₀ c]; exact hpow (zpowExp g₀ c).1 hy

lemma BochnerChart.proj_eq_self_of_fixed {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M] {g₀ : G}
    (bc : BochnerChart n (M := M) g₀) (y : fixedSet (M := M) g₀) (hy : y.1 ∈ bc.U) :
    bc.P (bc.Φ y.1) = bc.Φ y.1 :=
  bc.hP_fix (by rw [← bc.hΦ_eqv hy, y.2])

lemma BochnerChart.psi_mem_fixedSet {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M] {g₀ : G}
    (bc : BochnerChart n (M := M) g₀) {u : Euc n} (hu : u ∈ bc.B) (hPu : bc.P u = u) :
    bc.Ψ u ∈ fixedSet (M := M) g₀ := by
  change g₀ • bc.Ψ u = bc.Ψ u
  have hy : bc.Ψ u ∈ bc.U := bc.hΨ_maps hu
  have hgy : g₀ • bc.Ψ u ∈ bc.U := bc.hU_inv ⟨g₀, Subgroup.mem_zpowers g₀⟩ hy
  have hLu : bc.L u = u := by
    rw [← hPu]; exact DFunLike.congr_fun bc.hLP u
  rw [← bc.hleft hgy, bc.hΦ_eqv hy, bc.hright hu, hLu]

lemma BochnerChart.mfderiv_phi_fixed {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G) {g₀ : G}
    (bc : BochnerChart n (M := M) g₀) (y : fixedSet (M := M) g₀) (hy : y.1 ∈ bc.U)
    (w : fixedTangent n g₀ y) :
    bc.P (mfderiv (𝓡 n) (𝓡 n) bc.Φ y.1 w.1) = mfderiv (𝓡 n) (𝓡 n) bc.Φ y.1 w.1 := by
  apply bc.hP_fix
  have hΦ_at : MDifferentiableAt (𝓡 n) (𝓡 n) bc.Φ y.1 :=
    (bc.hΦ_smooth.contMDiffAt (bc.hU_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have hΦ_gat : MDifferentiableAt (𝓡 n) (𝓡 n) bc.Φ (g₀ • y.1) := by
    have hfx : g₀ • y.1 = y.1 := y.2; rwa [hfx]
  have hev : (bc.Φ ∘ fun z : M => g₀ • z) =ᶠ[nhds y.1] (bc.L ∘ bc.Φ) :=
    Filter.eventually_of_mem (bc.hU_open.mem_nhds hy) fun z hz => bc.hΦ_eqv hz
  have hd1 : mfderiv (𝓡 n) (𝓡 n) (bc.Φ ∘ fun z : M => g₀ • z) y.1 w.1 =
      mfderiv (𝓡 n) (𝓡 n) (bc.L ∘ bc.Φ) y.1 w.1 :=
    DFunLike.congr_fun hev.mfderiv_eq w.1
  have hcL := DFunLike.congr_fun
    (mfderiv_comp y.1 hΦ_gat ((hG g₀ y.1).mdifferentiableAt (by simp))) w.1
  have hcR := DFunLike.congr_fun
    (mfderiv_comp y.1 ((bc.L.contDiff : ContDiff ℝ ∞ bc.L).contMDiff.mdifferentiableAt
      (by simp)) hΦ_at) w.1
  have hLd : mfderiv (𝓡 n) (𝓡 n) bc.L (bc.Φ y.1) = bc.L := by
    rw [mfderiv_eq_fderiv, bc.L.fderiv]
  dsimp only [ContinuousLinearMap.comp_apply] at hcL hcR
  rw [hLd] at hcR
  have hfw := fixedTangent_apply g₀ y w
  have hrec : ∀ (z : M) (hz : z = y.1)
      (L' : TangentSpace (𝓡 n) y.1 →L[ℝ] TangentSpace (𝓡 n) z),
      (Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) y.1 →L[ℝ] TangentSpace (𝓡 n) q)
        L' hz) w.1 = w.1 →
      mfderiv (𝓡 n) (𝓡 n) bc.Φ z (L' w.1) = mfderiv (𝓡 n) (𝓡 n) bc.Φ y.1 w.1 := by
    rintro _ rfl L' hL'; exact congrArg _ hL'
  have hlhs : mfderiv (𝓡 n) (𝓡 n) (bc.Φ ∘ fun z : M => g₀ • z) y.1 w.1 =
      mfderiv (𝓡 n) (𝓡 n) bc.Φ y.1 w.1 :=
    hcL.trans (hrec (g₀ • y.1) y.2 _ hfw)
  exact (hcR.symm.trans (hd1.symm.trans hlhs))

lemma BochnerChart.mfderiv_psi_mem_fixedTangent {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (hG : IsSmoothAction n M G) {g₀ : G}
    (bc : BochnerChart n (M := M) g₀) {u : Euc n} (hu : u ∈ bc.B) (hPu : bc.P u = u)
    (z : Euc n) (hPz : bc.P z = z) :
    mfderiv (𝓡 n) (𝓡 n) bc.Ψ u z ∈
      fixedTangent n g₀ ⟨bc.Ψ u, bc.psi_mem_fixedSet hu hPu⟩ := by
  have hLu : bc.L u = u := by rw [← hPu]; exact DFunLike.congr_fun bc.hLP u
  have hLz : bc.L z = z := by rw [← hPz]; exact DFunLike.congr_fun bc.hLP z
  have hev : ((fun y : M => g₀ • y) ∘ bc.Ψ) =ᶠ[nhds u] (bc.Ψ ∘ bc.L) :=
    Filter.eventually_of_mem (bc.hB_open.mem_nhds hu) fun b hb => by
      dsimp only [Function.comp_apply]
      have hy : bc.Ψ b ∈ bc.U := bc.hΨ_maps hb
      have hgy : g₀ • bc.Ψ b ∈ bc.U := bc.hU_inv ⟨g₀, Subgroup.mem_zpowers g₀⟩ hy
      rw [← bc.hleft hgy, bc.hΦ_eqv hy, bc.hright hb]
  have hΨ_at : MDifferentiableAt (𝓡 n) (𝓡 n) bc.Ψ u :=
    (bc.hΨ_smooth.contMDiffAt (bc.hB_open.mem_nhds hu)).mdifferentiableAt (by simp)
  have hΨ_Lat : MDifferentiableAt (𝓡 n) (𝓡 n) bc.Ψ (bc.L u) := by rwa [hLu]
  have hcL := DFunLike.congr_fun
    (mfderiv_comp u ((hG g₀ (bc.Ψ u)).mdifferentiableAt (by simp)) hΨ_at) z
  have hcR := DFunLike.congr_fun
    (mfderiv_comp u hΨ_Lat ((bc.L.contDiff : ContDiff ℝ ∞ bc.L).contMDiff.mdifferentiableAt
      (by simp))) z
  have hLd : mfderiv (𝓡 n) (𝓡 n) bc.L u = bc.L := by
    rw [mfderiv_eq_fderiv, bc.L.fderiv]
  have hcR' : mfderiv (𝓡 n) (𝓡 n) (bc.Ψ ∘ bc.L) u z =
      mfderiv (𝓡 n) (𝓡 n) bc.Ψ (bc.L u) (bc.L z) :=
    hcR.trans (by
      change mfderiv (𝓡 n) (𝓡 n) bc.Ψ (bc.L u) (mfderiv (𝓡 n) (𝓡 n) bc.L u z) = _
      rw [hLd]; rfl)
  have heq1 : mfderiv (𝓡 n) (𝓡 n) (fun y : M => g₀ • y) (bc.Ψ u)
      (mfderiv (𝓡 n) (𝓡 n) bc.Ψ u z) =
      mfderiv (𝓡 n) (𝓡 n) bc.Ψ (bc.L u) (bc.L z) :=
    hcL.symm.trans ((DFunLike.congr_fun hev.mfderiv_eq z).trans hcR')
  have hrhs : mfderiv (𝓡 n) (𝓡 n) bc.Ψ (bc.L u) (bc.L z) =
      mfderiv (𝓡 n) (𝓡 n) bc.Ψ u z := by
    have : ∀ (u₁ : Euc n), u₁ = u →
        mfderiv (𝓡 n) (𝓡 n) bc.Ψ u₁ (bc.L z) = mfderiv (𝓡 n) (𝓡 n) bc.Ψ u z := by
      rintro _ rfl; rw [hLz]
    exact this (bc.L u) hLu
  have hfx : g₀ • bc.Ψ u = bc.Ψ u := bc.psi_mem_fixedSet hu hPu
  change (Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) (bc.Ψ u) →L[ℝ] TangentSpace (𝓡 n) q)
      (mfderiv (𝓡 n) (𝓡 n) (fun y : M => g₀ • y) (bc.Ψ u)) hfx)
      (mfderiv (𝓡 n) (𝓡 n) bc.Ψ u z) -
    mfderiv (𝓡 n) (𝓡 n) bc.Ψ u z = 0
  apply sub_eq_zero.mpr
  have hrec : ∀ {a b : M} (h : b = a) (L' : TangentSpace (𝓡 n) a →L[ℝ] TangentSpace (𝓡 n) b)
      (v0 : TangentSpace (𝓡 n) a) (w0 : TangentSpace (𝓡 n) a),
      L' v0 = w0 →
      (Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) a →L[ℝ] TangentSpace (𝓡 n) q) L' h) v0 =
        w0 := by
    rintro a _ rfl L' v0 w0 hw; exact hw
  exact hrec hfx _ _ _ (heq1.trans hrhs)

lemma BochnerChart.mfderiv_psi_phi {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] {g₀ : G}
    (bc : BochnerChart n (M := M) g₀) {y : M} (hy : y ∈ bc.U)
    (v : TangentSpace (𝓡 n) y) :
    mfderiv (𝓡 n) (𝓡 n) bc.Ψ (bc.Φ y) (mfderiv (𝓡 n) (𝓡 n) bc.Φ y v) = v := by
  have hev : (bc.Ψ ∘ bc.Φ) =ᶠ[nhds y] (id : M → M) :=
    Filter.eventually_of_mem (bc.hU_open.mem_nhds hy) fun z hz => bc.hleft hz
  have hΦ_at : MDifferentiableAt (𝓡 n) (𝓡 n) bc.Φ y :=
    (bc.hΦ_smooth.contMDiffAt (bc.hU_open.mem_nhds hy)).mdifferentiableAt (by simp)
  have hΨ_at : MDifferentiableAt (𝓡 n) (𝓡 n) bc.Ψ (bc.Φ y) :=
    (bc.hΨ_smooth.contMDiffAt (bc.hB_open.mem_nhds (bc.hΦ_maps hy))).mdifferentiableAt (by simp)
  have hc := DFunLike.congr_fun (mfderiv_comp y hΨ_at hΦ_at) v
  dsimp only [ContinuousLinearMap.comp_apply] at hc
  rw [← hc, hev.mfderiv_eq, mfderiv_id]; rfl

/-! ### Corollary 1: Extension-independence and linearity of fixed-set exterior derivative -/

theorem extDerivVal_fixed_congr {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G)
    (g₀ : G) {U_ext : Set M} (hUo : IsOpen U_ext)
    {α₁ α₂ : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ}
    (hα₁ : IsSmoothFormOn n U_ext α₁) (hα₂ : IsSmoothFormOn n U_ext α₂)
    (heq : ∀ (y : fixedSet (M := M) g₀), y.1 ∈ U_ext →
      ∀ w : Fin k → fixedTangent n g₀ y,
        α₁ y.1 (fun i => (w i).1) = α₂ y.1 (fun i => (w i).1))
    (x₀ : fixedSet (M := M) g₀) (hx₀ : x₀.1 ∈ U_ext)
    (v : Fin (k + 1) → fixedTangent n g₀ x₀) :
    extDerivVal n α₁ x₀.1 (fun i => (v i).1) =
      extDerivVal n α₂ x₀.1 (fun i => (v i).1) := by
  obtain ⟨bc, hxU, hUsub, hΦ0⟩ := exists_bochnerChart hG g₀ x₀ hUo hx₀
  have h0B : (0 : Euc n) ∈ bc.B := hΦ0 ▸ bc.hΦ_maps hxU
  have hΨ0 : bc.Ψ 0 = x₀.1 := by rw [← hΦ0, bc.hleft hxU]
  have hΨU : Set.MapsTo bc.Ψ bc.B U_ext := fun u hu => hUsub (bc.hΨ_maps hu)
  let z : Fin (k + 1) → Euc n := fun i => mfderiv (𝓡 n) (𝓡 n) bc.Φ x₀.1 (v i).1
  have hzP : ∀ i, bc.P (z i) = z i := fun i => bc.mfderiv_phi_fixed hG x₀ hxU (v i)
  have hpull_eq : ∀ (α : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℂ),
      extDerivVal n α (bc.Ψ 0) (fun i => mfderiv (𝓡 n) (𝓡 n) bc.Ψ 0 (z i)) =
        extDerivVal n α x₀.1 (fun i => (v i).1) := fun α => by
    have haux : ∀ (u₀ : Euc n) (hu₀ : u₀ = bc.Φ x₀.1),
        extDerivVal n α (bc.Ψ u₀) (fun i => mfderiv (𝓡 n) (𝓡 n) bc.Ψ u₀ (z i)) =
          extDerivVal n α x₀.1 (fun i => (v i).1) := by
      rintro _ rfl
      have h1 : ∀ (y₁ : M) (hy₁ : y₁ = x₀.1)
          (w₁ : Fin (k + 1) → TangentSpace (𝓡 n) y₁),
          (∀ i, Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) q) (w₁ i) hy₁ = (v i).1) →
          extDerivVal n α y₁ w₁ = extDerivVal n α x₀.1 (fun i => (v i).1) := by
        rintro _ rfl w₁ hw₁; congr 1; funext i; exact hw₁ i
      refine h1 (bc.Ψ (bc.Φ x₀.1)) (bc.hleft hxU) _ fun i => ?_
      have hrec2 : ∀ {a b : M} (h : a = b) (q0 : TangentSpace (𝓡 n) a) (q1 : TangentSpace (𝓡 n) b),
          q0 = q1 → Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) q) q0 h = q1 := by
        rintro a _ rfl q0 q1 hq; exact hq
      exact hrec2 (bc.hleft hxU) _ _ (bc.mfderiv_psi_phi hxU (v i).1)
    exact haux 0 hΦ0.symm
  rw [← hpull_eq α₁, ← hpull_eq α₂,
    extDerivVal_pullRepr hUo hα₁ bc.hB_open bc.hΨ_smooth hΨU h0B z,
    extDerivVal_pullRepr hUo hα₂ bc.hB_open bc.hΨ_smooth hΨU h0B z]
  refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
  have hd₁ : DifferentiableAt ℝ (pullRepr n α₁ bc.Ψ) 0 :=
    ((contDiffOn_pullRepr hUo hα₁ bc.hB_open bc.hΨ_smooth hΨU).contDiffAt
      (bc.hB_open.mem_nhds h0B)).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (pullRepr n α₂ bc.Ψ) 0 :=
    ((contDiffOn_pullRepr hUo hα₂ bc.hB_open bc.hΨ_smooth hΨU).contDiffAt
      (bc.hB_open.mem_nhds h0B)).differentiableAt (by simp)
  let wj : Fin k → Euc n := j.removeNth z
  have hwjP : ∀ r : Fin k, bc.P (wj r) = wj r := fun r => hzP _
  let γ : ℝ → Euc n := fun t => t • z j
  have hγ : HasDerivAt γ (z j) 0 := by
    have h0 := (hasDerivAt_id (0 : ℝ)).smul_const (z j)
    rwa [one_smul] at h0
  have hγ0 : γ 0 = 0 := zero_smul ℝ (z j)
  let ev : (Euc n [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    { toFun := fun T => T wj
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_eval_const wj }
  have hder₁ : HasDerivAt (fun t : ℝ => pullRepr n α₁ bc.Ψ (γ t) wj)
      ((fderiv ℝ (pullRepr n α₁ bc.Ψ) 0 (z j)) wj) 0 := by
    have h1 : HasFDerivAt (fun u : Euc n => ev (pullRepr n α₁ bc.Ψ u))
        (ev.comp (fderiv ℝ (pullRepr n α₁ bc.Ψ) 0)) (γ 0) := by
      rw [hγ0]; exact ev.hasFDerivAt.comp 0 hd₁.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγ
  have hder₂ : HasDerivAt (fun t : ℝ => pullRepr n α₂ bc.Ψ (γ t) wj)
      ((fderiv ℝ (pullRepr n α₂ bc.Ψ) 0 (z j)) wj) 0 := by
    have h1 : HasFDerivAt (fun u : Euc n => ev (pullRepr n α₂ bc.Ψ u))
        (ev.comp (fderiv ℝ (pullRepr n α₂ bc.Ψ) 0)) (γ 0) := by
      rw [hγ0]; exact ev.hasFDerivAt.comp 0 hd₂.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγ
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  have hev_t : (fun t : ℝ => pullRepr n α₁ bc.Ψ (γ t) wj) =ᶠ[nhds 0]
      (fun t : ℝ => pullRepr n α₂ bc.Ψ (γ t) wj) :=
    Filter.eventually_of_mem ((bc.hB_open.preimage hγ_cont).mem_nhds (by
        change γ 0 ∈ bc.B; rw [hγ0]; exact h0B)) fun t ht => by
      have hPt : bc.P (γ t) = γ t := by dsimp only [γ]; rw [map_smul, hzP j]
      let yt : fixedSet (M := M) g₀ := ⟨bc.Ψ (γ t), bc.psi_mem_fixedSet ht hPt⟩
      let wt : Fin k → fixedTangent n g₀ yt :=
        fun r => ⟨mfderiv (𝓡 n) (𝓡 n) bc.Ψ (γ t) (wj r),
          bc.mfderiv_psi_mem_fixedTangent hG ht hPt (wj r) (hwjP r)⟩
      exact heq yt (hΨU ht) wt
  exact hder₁.unique (hder₂.congr_of_eventuallyEq hev_t)

lemma isFixedExtDeriv_restrictToFixed {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G)
    (g : G) (β : DiffForm n M k) :
    IsFixedExtDeriv n (restrictToFixed g β) (restrictToFixed g (extDeriv β)) := by
  intro x U hUo hxU α hα hext v
  exact (extDeriv_apply β x.1 _).trans (extDerivVal_fixed_congr hG g hUo hα
    (fun y _ => (β.smooth y).mono Set.inter_subset_left)
    (fun y hy w => (hext y hy w).symm) x hxU v).symm

noncomputable def fixedDiffFormSub {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M] {g : G}
    (η₁ η₂ : FixedDiffForm n M g k) : FixedDiffForm n M g k where
  toFun := fun x => η₁.toFun x - η₂.toFun x
  smooth := fun x => by
    obtain ⟨U₁, hU₁, hx₁, α₁, hα₁, he₁⟩ := η₁.smooth x
    obtain ⟨U₂, hU₂, hx₂, α₂, hα₂, he₂⟩ := η₂.smooth x
    refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, fun y => α₁ y - α₂ y, ?_, ?_⟩
    · intro y hy
      exact ((hα₁ y hy.1).mono fun _ hu => ⟨hu.1, hu.2.1⟩).sub
        ((hα₂ y hy.2).mono fun _ hu => ⟨hu.1, hu.2.2⟩)
    · intro y hy v
      change η₁.toFun y v - η₂.toFun y v = α₁ y.1 _ - α₂ y.1 _
      rw [he₁ y hy.1 v, he₂ y hy.2 v]

lemma isDelocalizedInvariant_sub {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M]
    {φ₁ φ₂ : ∀ g : G, FixedDiffForm n M g k}
    (h₁ : IsDelocalizedInvariant n φ₁) (h₂ : IsDelocalizedInvariant n φ₂) :
    IsDelocalizedInvariant n (fun g => fixedDiffFormSub (φ₁ g) (φ₂ g)) := by
  intro g h x hx' v w hvw
  change (φ₁ (h * g * h⁻¹)).toFun ⟨h • x.1, hx'⟩ w -
      (φ₂ (h * g * h⁻¹)).toFun ⟨h • x.1, hx'⟩ w =
    (φ₁ g).toFun x v - (φ₂ g).toFun x v
  rw [h₁ g h x hx' v w hvw, h₂ g h x hx' v w hvw]

lemma extDerivVal_add_local {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {α₁ α₂ : ∀ y : M, TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℂ}
    (hα₁ : IsSmoothFormOn n U α₁) (hα₂ : IsSmoothFormOn n U α₂)
    (v : Fin (k + 1) → TangentSpace (𝓡 n) x) :
    extDerivVal n (fun y => α₁ y + α₂ y) x v =
      extDerivVal n α₁ x v + extDerivVal n α₂ x v := by
  let e := chartAt (Euc n) x
  have hxs : x ∈ e.source := mem_chart_source (Euc n) x
  have hxt : e x ∈ e.target := e.map_source hxs
  have hmem : e.target ∩ e.symm ⁻¹' U ∈ nhds (e x) :=
    (e.symm.isOpen_inter_preimage hU).mem_nhds
      ⟨hxt, by change e.symm (e x) ∈ U; rwa [e.left_inv hxs]⟩
  have hd₁ : DifferentiableAt ℝ (chartRepr n α₁ x) (e x) :=
    ((hα₁ x hx).contDiffAt hmem).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (chartRepr n α₂ x) (e x) :=
    ((hα₂ x hx).contDiffAt hmem).differentiableAt (by simp)
  have hadd : chartRepr n (fun y => α₁ y + α₂ y) x =
      chartRepr n α₁ x + chartRepr n α₂ x := by
    ext u w; rfl
  have hfd : fderiv ℝ (chartRepr n (fun y => α₁ y + α₂ y) x) (e x) =
      fderiv ℝ (chartRepr n α₁ x) (e x) + fderiv ℝ (chartRepr n α₂ x) (e x) := by
    rw [hadd]; exact fderiv_add hd₁ hd₂
  let w : Fin (k + 1) → Euc n := fun i => mfderiv (𝓡 n) (𝓡 n) e x (v i)
  have hterm : ∀ j : Fin (k + 1),
      (-1 : ℂ) ^ (j : ℕ) *
        (fderiv ℝ (chartRepr n (fun y => α₁ y + α₂ y) x) (e x) (w j)) (j.removeNth w) =
      (-1 : ℂ) ^ (j : ℕ) * (fderiv ℝ (chartRepr n α₁ x) (e x) (w j)) (j.removeNth w) +
      (-1 : ℂ) ^ (j : ℕ) * (fderiv ℝ (chartRepr n α₂ x) (e x) (w j)) (j.removeNth w) :=
    fun j => by rw [hfd, ← mul_add]; rfl
  exact (Finset.sum_congr rfl fun j _ => hterm j).trans Finset.sum_add_distrib

lemma isFixedExtDeriv_sub {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] {g : G}
    {η₁ η₂ : FixedDiffForm n M g k} {φ₁ φ₂ : FixedDiffForm n M g (k + 1)}
    (h₁ : IsFixedExtDeriv n η₁ φ₁) (h₂ : IsFixedExtDeriv n η₂ φ₂) :
    IsFixedExtDeriv n (fixedDiffFormSub η₁ η₂) (fixedDiffFormSub φ₁ φ₂) := by
  intro x U hU hxU α hα hext v
  obtain ⟨U₂, hU₂, hx₂, α₂, hα₂, he₂⟩ := η₂.smooth x
  have h1 := h₁ x (U ∩ U₂) (hU.inter hU₂) ⟨hxU, hx₂⟩ (fun y => α y + α₂ y)
    (fun y hy => ((hα y hy.1).mono fun _ hu => ⟨hu.1, hu.2.1⟩).add
      ((hα₂ y hy.2).mono fun _ hu => ⟨hu.1, hu.2.2⟩))
    (fun y hy w => by
      change η₁.toFun y w = α y.1 _ + α₂ y.1 _
      have hs : η₁.toFun y w - η₂.toFun y w = α y.1 (fun i => (w i).1) := hext y hy.1 w
      rw [← hs, ← he₂ y hy.2 w, sub_add_cancel]) v
  have h2 := h₂ x U₂ hU₂ hx₂ α₂ hα₂ he₂ v
  rw [extDerivVal_add_local (hU.inter hU₂) ⟨hxU, hx₂⟩
    (fun y hy => (hα y hy.1).mono fun _ hu => ⟨hu.1, hu.2.1⟩)
    (fun y hy => (hα₂ y hy.2).mono fun _ hu => ⟨hu.1, hu.2.2⟩)
    (fun i => (v i).1), ← h2] at h1
  change φ₁.toFun x v - φ₂.toFun x v = _
  rw [h1, add_sub_cancel_right]

/-! ### Corollary 2: Local invariant odd-form decomposition and odd-wedge transgression -/

abbrev StrictMonoIdx (k n : ℕ) : Type := {f : Fin k → Fin n // StrictMono f}

private noncomputable instance instFintypeStrictMonoIdx (k n : ℕ) : Fintype (StrictMonoIdx k n) :=
  @Subtype.fintype _ _ (fun f => Classical.propDecidable (StrictMono f)) inferInstance

noncomputable def oneFormTupleWedge {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] :
    ∀ {k : ℕ}, (Fin k → DiffForm n M 1) → DiffForm n M k
  | 0, _ => funcToForm (fun _ => 1) contMDiff_const
  | k + 1, θ =>
      formWedge (oneFormTupleWedge (fun i : Fin k => θ i.castSucc)) (θ (Fin.last k))

lemma oneFormTupleWedge_dFunc_apply {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] :
    ∀ {k : ℕ} (f : Fin k → M → ℂ) (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (f i))
      (x : M) (v : Fin k → TangentSpace (𝓡 n) x),
      (oneFormTupleWedge (fun i => dFunc (f i) (hf i))).toFun x v =
        ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin k, mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (f i) x (v (σ i))
  | 0, _, _, _, _ => by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim σ 1
    rw [huniv, Finset.sum_singleton]; simp [oneFormTupleWedge]; rfl
  | k + 1, f, hf, x, v => by
    simp only [oneFormTupleWedge, formWedge_apply, scalarWedgeVal, Nat.factorial_one, mul_one]
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    let liftPerm : Equiv.Perm (Fin k) → Equiv.Perm (Fin (k + 1)) := fun ρ =>
      { toFun := Fin.lastCases (Fin.last k) (fun i => (ρ i).castSucc)
        invFun := Fin.lastCases (Fin.last k) (fun i => (ρ.symm i).castSucc)
        left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
    have hlift_cast : ∀ (ρ : Equiv.Perm (Fin k)) (i : Fin k),
        liftPerm ρ i.castSucc = (ρ i).castSucc := fun _ _ => by simp [liftPerm]
    have hlift_last : ∀ ρ : Equiv.Perm (Fin k),
        liftPerm ρ (Fin.last k) = Fin.last k := fun _ => by simp [liftPerm]
    have hlift_sign : ∀ ρ : Equiv.Perm (Fin k),
        Equiv.Perm.sign (liftPerm ρ) = Equiv.Perm.sign ρ := fun ρ => by
      classical
      let emb : Fin k ≃ {j : Fin (k + 1) // j ≠ Fin.last k} :=
        Equiv.ofBijective (fun i : Fin k => ⟨i.castSucc, Fin.castSucc_ne_last i⟩)
          ⟨fun a b h => Fin.castSucc_inj.mp (congrArg Subtype.val h), fun ⟨j, hj⟩ =>
            ⟨⟨j.1, lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (Fin.val_ne_of_ne hj)⟩,
              Subtype.ext (Fin.ext rfl)⟩⟩
      have hext : liftPerm ρ = Equiv.Perm.extendDomain ρ emb := Equiv.ext fun i =>
        Fin.lastCases
          ((hlift_last ρ).trans
            (Equiv.Perm.extendDomain_apply_not_subtype ρ emb (not_not.mpr rfl)).symm)
          (fun j => (hlift_cast ρ j).trans
            (Equiv.Perm.extendDomain_apply_image ρ emb j).symm) i
      rw [hext, Equiv.Perm.sign_extendDomain]
    let S : ℂ := ∑ σ : Equiv.Perm (Fin (k + 1)),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin (k + 1), mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (f i) x (v (σ i))
    have hterm : ∀ τ : Equiv.Perm (Fin (k + 1)),
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ((oneFormTupleWedge (fun i : Fin k => dFunc (f i.castSucc) (hf i.castSucc))).toFun x
              (fun i => v (τ (Fin.castAdd 1 i))) *
            (dFunc (f (Fin.last k)) (hf (Fin.last k))).toFun x
              (fun j => v (τ (Fin.natAdd k j)))) =
        ∑ ρ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign (τ * liftPerm ρ) : ℤ) : ℂ) *
            ∏ i : Fin (k + 1), mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (f i) x (v ((τ * liftPerm ρ) i)) :=
      fun τ => by
        rw [oneFormTupleWedge_dFunc_apply, dFunc_apply]
        have hsm : ∀ (s : Finset (Equiv.Perm (Fin k))) (g : Equiv.Perm (Fin k) → ℂ) (a b : ℂ),
            a * ((∑ ρ ∈ s, g ρ) * b) = ∑ ρ ∈ s, a * (g ρ * b) := fun s g a b => by
          rw [Finset.sum_mul, Finset.mul_sum]
        let gσ : Equiv.Perm (Fin k) → ℂ := fun σ =>
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i : Fin k, (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (f i.castSucc) x
              (v (τ (Fin.castAdd 1 (σ i)))) : ℂ)
        let bτ : ℂ := mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (f (Fin.last k)) x (v (τ (Fin.natAdd k 0)))
        refine (hsm Finset.univ gσ ((Equiv.Perm.sign τ : ℤ) : ℂ) bτ).trans
          (Finset.sum_congr rfl fun ρ _ => ?_)
        dsimp only [gσ, bτ]
        let pfn : Fin (k + 1) → ℂ := fun i =>
          mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (f i) x (v ((τ * liftPerm ρ) i))
        have hpr : (∏ i : Fin (k + 1), pfn i) =
            (∏ i : Fin k, pfn i.castSucc) * pfn (Fin.last k) :=
          Fin.prod_univ_castSucc pfn
        dsimp only [pfn] at hpr
        rw [map_mul, Units.val_mul, Int.cast_mul, hlift_sign ρ, hpr]
        have hcast : ∀ i : Fin k, Fin.castAdd 1 (ρ i) = (ρ i).castSucc := fun _ => rfl
        have hnat : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (Nat.add_zero k)
        simp only [Equiv.Perm.mul_apply, hlift_cast, hlift_last, hcast, hnat]
        have hmul : ∀ z1 z2 z3 z4 : ℂ, z1 * ((z2 * z3) * z4) = z1 * z2 * (z3 * z4) :=
          fun _ _ _ _ => by ring
        exact hmul _ _ _ _
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hρ : ∀ ρ : Equiv.Perm (Fin k),
        (∑ τ : Equiv.Perm (Fin (k + 1)),
          ((Equiv.Perm.sign (τ * liftPerm ρ) : ℤ) : ℂ) *
            ∏ i : Fin (k + 1), mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (f i) x (v ((τ * liftPerm ρ) i))) = S :=
      fun ρ => Fintype.sum_equiv (Equiv.mulRight (liftPerm ρ)) _ _ fun _ => rfl
    simp only [hρ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul, S]

lemma extDeriv_oneFormTupleWedge_dFunc {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] :
    ∀ {k : ℕ} (f : Fin k → M → ℂ) (hf : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (f i))
      (x : M) (v : Fin (k + 1) → TangentSpace (𝓡 n) x),
      (extDeriv (oneFormTupleWedge (fun i => dFunc (f i) (hf i)))).toFun x v = 0
  | 0, _, _, x, v => by
    dsimp only [oneFormTupleWedge]
    change (dFunc (fun _ : M => (1 : ℂ)) contMDiff_const).toFun x v = 0
    rw [dFunc_apply, mfderiv_const]; rfl
  | k + 1, f, hf, x, v => by
    dsimp only [oneFormTupleWedge]
    rw [extDeriv_formWedge]
    have h1 : (formWedge (extDeriv (oneFormTupleWedge
        (fun i : Fin k => dFunc (f i.castSucc) (hf i.castSucc))))
        (dFunc (f (Fin.last k)) (hf (Fin.last k)))).toFun x
        (fun i => v (Fin.cast (Nat.add_right_comm k 1 1) i)) = 0 :=
      (formWedge_congr (α₂ := (0 : DiffForm n M (k + 1)))
        (fun u => extDeriv_oneFormTupleWedge_dFunc _ _ x u) (fun _ => rfl) _).trans
        (formWedge_zero_form_left _ x _)
    have h2 : (formWedge (oneFormTupleWedge
        (fun i : Fin k => dFunc (f i.castSucc) (hf i.castSucc)))
        (extDeriv (dFunc (f (Fin.last k)) (hf (Fin.last k))))).toFun x v = 0 :=
      (formWedge_congr (β₂ := (0 : DiffForm n M 2)) (fun _ => rfl)
        (fun u => extDeriv_extDeriv (funcToForm (f (Fin.last k)) (hf (Fin.last k))) x u) _).trans
        (formWedge_zero_form_right _ x _)
    rw [h1, h2, mul_zero, add_zero]

noncomputable def mkOddPairTuple {n m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] (F₀ : M → ℂ) (hF₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ F₀)
    (Gfn : Fin (2 * m + 1) → M → ℂ)
    (hGfn : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Gfn i)) : PairTuple n M (m + 1) where
  F := fun j => if h : j.1 = 0 then F₀ else Gfn ⟨2 * (j.1 - 1) + 1, by omega⟩
  G := fun j => if h : j.1 = 0 then Gfn ⟨0, by omega⟩ else Gfn ⟨2 * (j.1 - 1) + 2, by omega⟩
  hF := fun j => by by_cases h : j.1 = 0 <;> simp [h, hF₀, hGfn]
  hG := fun j => by by_cases h : j.1 = 0 <;> simp [h, hGfn]

lemma mkOddPairTuple_isInv {n m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {G : Type v} [Group G] [MulAction G M] (C : Subgroup G)
    (F₀ : M → ℂ) (hF₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ F₀)
    (Gfn : Fin (2 * m + 1) → M → ℂ) (hGfn : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Gfn i))
    (hFinv : ∀ (c : C) (x : M), F₀ (c.1 • x) = F₀ x)
    (hGinv : ∀ (c : C) (i : Fin (2 * m + 1)) (x : M), Gfn i (c.1 • x) = Gfn i x) :
    (mkOddPairTuple F₀ hF₀ Gfn hGfn).IsInv C := by
  intro c j x; dsimp only [mkOddPairTuple]
  by_cases hj : j.1 = 0
  · simp only [dif_pos hj]; exact ⟨hFinv c x, hGinv c _ x⟩
  · simp only [dif_neg hj]; exact ⟨hGinv c _ x, hGinv c _ x⟩

lemma extDeriv_funcSmul_oneFormTupleWedge {n m : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    (F₀ : M → ℂ) (hF₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ F₀)
    (Gfn : Fin (2 * m + 1) → M → ℂ) (hGfn : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Gfn i))
    (x : M) (v : Fin (2 * (m + 1)) → TangentSpace (𝓡 n) x) :
    (extDeriv (funcSmulForm F₀ hF₀
      (oneFormTupleWedge (fun i => dFunc (Gfn i) (hGfn i))))).toFun x
      (fun i => v (Fin.cast (show (2 * m + 1) + 1 = 2 * (m + 1) by omega) i)) =
    (tupleWedge (mkOddPairTuple F₀ hF₀ Gfn hGfn).beta).toFun x v := by
  let W := oneFormTupleWedge (fun i => dFunc (Gfn i) (hGfn i))
  have hsmul_eq : funcSmulForm F₀ hF₀ W =
      castForm (Nat.zero_add (2 * m + 1)) (formWedge (funcToForm F₀ hF₀) W) := by
    apply diffForm_ext; intro y u
    rw [castForm_apply, formWedge_zero_left]
    exact congrArg (F₀ y * ·)
      (congrArg (W.toFun y) (funext fun j => congrArg u (Fin.ext (by simp))))
  have hd : ∀ u : Fin (1 + (2 * m + 1)) → TangentSpace (𝓡 n) x,
      (extDeriv (funcSmulForm F₀ hF₀ W)).toFun x
        (fun i => u (Fin.cast (Nat.add_comm (2 * m + 1) 1) i)) =
      (formWedge (dFunc F₀ hF₀) W).toFun x u := fun u => by
    have h1 : (extDeriv (funcSmulForm F₀ hF₀ W)).toFun x
        (fun i => u (Fin.cast (Nat.add_comm (2 * m + 1) 1) i)) =
        (extDeriv (formWedge (funcToForm F₀ hF₀) W)).toFun x
          (fun i => u (Fin.cast (show 0 + (2 * m + 1) + 1 = 1 + (2 * m + 1) by omega) i)) := by
      rw [hsmul_eq]
      have haux : ∀ (a b : ℕ) (hab : a = b) (γ : DiffForm n M a)
          (w₁ : Fin (b + 1) → TangentSpace (𝓡 n) x) (w₂ : Fin (a + 1) → TangentSpace (𝓡 n) x),
          (∀ i, w₁ (Fin.cast (by omega) i) = w₂ i) →
          (extDeriv (castForm hab γ)).toFun x w₁ = (extDeriv γ).toFun x w₂ := by
        rintro a _ rfl γ w₁ w₂ hw; dsimp only [castForm]; congr 1; funext i; exact hw i
      exact haux _ _ (Nat.zero_add (2 * m + 1)) _ _ _ fun _ => rfl
    rw [h1, extDeriv_formWedge]
    have h2 : ∀ q0, (formWedge (funcToForm F₀ hF₀) (extDeriv W)).toFun x q0 = 0 := fun q0 =>
      (formWedge_congr (β₂ := (0 : DiffForm n M (2 * m + 2))) (fun _ => rfl)
        (fun z => extDeriv_oneFormTupleWedge_dFunc Gfn hGfn x z) q0).trans
        (formWedge_zero_form_right _ x q0)
    rw [h2, mul_zero, add_zero]
    exact congrArg ((formWedge (dFunc F₀ hF₀) W).toFun x) (funext fun _ => rfl)
  refine (congrArg ((extDeriv (funcSmulForm F₀ hF₀ W)).toFun x) (funext fun _ => rfl)).trans
    ((hd (fun i => v (Fin.cast (show 1 + (2 * m + 1) = 2 * (m + 1) by omega) i))).trans ?_)
  have hwedge : ∀ (q : ℕ) (G' : Fin (2 * q + 1) → M → ℂ)
      (hG' : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (G' i))
      (u : Fin (2 * (q + 1)) → TangentSpace (𝓡 n) x),
      (formWedge (dFunc F₀ hF₀)
        (oneFormTupleWedge (fun i => dFunc (G' i) (hG' i)))).toFun x
        (fun i => u (Fin.cast (show 1 + (2 * q + 1) = 2 * (q + 1) by omega) i)) =
      (tupleWedge (mkOddPairTuple F₀ hF₀ G' hG').beta).toFun x u := by
    intro q; induction q with
    | zero =>
      intro G' hG' u
      dsimp only [oneFormTupleWedge, tupleWedge]
      have hone : ∀ z : Fin (0 + 1) → TangentSpace (𝓡 n) x,
          (formWedge (funcToForm (fun _ : M => (1 : ℂ)) contMDiff_const)
            (dFunc (G' (Fin.last 0)) (hG' (Fin.last 0)))).toFun x z =
          (dFunc (G' (Fin.last 0)) (hG' (Fin.last 0))).toFun x z := fun z => by
        rw [formWedge_zero_left]
        change (1 : ℂ) * _ = _; rw [one_mul]
        exact congrArg ((dFunc _ _).toFun x) (funext fun j => congrArg z (Fin.ext (by simp)))
      rw [formWedge_zero_left, formWedge_congr (fun _ => rfl) hone]
      have h1m : ((funcToForm (n := n) (fun _ : M => (1 : ℂ)) contMDiff_const).toFun x
        Fin.elim0) = 1 := rfl
      rw [h1m, one_mul]
      dsimp only [PairTuple.beta, mkOddPairTuple, Fin.last]
      exact congrArg ((formWedge (dFunc F₀ hF₀) (dFunc (G' ⟨0, by omega⟩) _)).toFun x)
        (funext fun i => congrArg u (Fin.ext (by simp)))
    | succ q ih =>
      intro G' hG' u
      let Ginit : Fin (2 * q + 1) → M → ℂ := fun i => G' ⟨i.1, by omega⟩
      have hGinit : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Ginit i) := fun i => hG' _
      let θ₁ := dFunc (G' ⟨2 * q + 1, by omega⟩) (hG' ⟨2 * q + 1, by omega⟩)
      let θ₂ := dFunc (G' ⟨2 * q + 2, by omega⟩) (hG' ⟨2 * q + 2, by omega⟩)
      let Winit := oneFormTupleWedge (fun i => dFunc (Ginit i) (hGinit i))
      have hW_step : oneFormTupleWedge (fun i => dFunc (G' i) (hG' i)) =
          formWedge (formWedge Winit θ₁) θ₂ := rfl
      rw [hW_step]
      have ha1 := formWedge_assoc Winit θ₁ θ₂
      have ha2 := (formWedge_assoc (dFunc F₀ hF₀) Winit (formWedge θ₁ θ₂) x
        (fun i => u (Fin.cast (show 1 + (2 * q + 1) + (1 + 1) = 2 * (q + 2) by omega) i))).symm
      have hstep1 : (formWedge (dFunc F₀ hF₀) (formWedge (formWedge Winit θ₁) θ₂)).toFun x
          (fun i => u (Fin.cast (show 1 + (2 * (q + 1) + 1) = 2 * (q + 2) by omega) i)) =
          (formWedge (dFunc F₀ hF₀) (formWedge Winit (formWedge θ₁ θ₂))).toFun x
            (fun i => u (Fin.cast (show 1 + ((2 * q + 1) + (1 + 1)) = 2 * (q + 2) by omega) i)) :=
        (formWedge_congr (fun _ => rfl) (fun z => ha1 x z) _).trans
          (congrArg _ (funext fun _ => rfl))
      have hstep2 := (congrArg ((formWedge (dFunc F₀ hF₀)
          (formWedge Winit (formWedge θ₁ θ₂))).toFun x) (funext fun _ => rfl)).trans ha2
      refine hstep1.trans (hstep2.trans ?_)
      have hinit_beta : (fun j : Fin (q + 1) =>
          (mkOddPairTuple F₀ hF₀ G' hG').beta j.castSucc) =
          (mkOddPairTuple F₀ hF₀ Ginit hGinit).beta := by
        funext j; dsimp only [PairTuple.beta, mkOddPairTuple, Ginit, Fin.val_castSucc]
      have hlast_beta : (mkOddPairTuple F₀ hF₀ G' hG').beta (Fin.last (q + 1)) =
          formWedge θ₁ θ₂ := by
        have hF_eq :
            (mkOddPairTuple F₀ hF₀ G' hG').F (Fin.last (q + 1)) = G' ⟨2 * q + 1, by omega⟩ :=
          by simp [mkOddPairTuple, Fin.last]
        have hG_eq :
            (mkOddPairTuple F₀ hF₀ G' hG').G (Fin.last (q + 1)) = G' ⟨2 * q + 2, by omega⟩ :=
          by simp [mkOddPairTuple, Fin.last]
        dsimp only [PairTuple.beta, θ₁, θ₂]
        have hd1 : ∀ y z, (dFunc ((mkOddPairTuple F₀ hF₀ G' hG').F (Fin.last (q + 1)))
            ((mkOddPairTuple F₀ hF₀ G' hG').hF (Fin.last (q + 1)))).toFun y z =
            θ₁.toFun y z := fun y z => by simp only [dFunc, θ₁, hF_eq]
        have hd2 : ∀ y z, (dFunc ((mkOddPairTuple F₀ hF₀ G' hG').G (Fin.last (q + 1)))
            ((mkOddPairTuple F₀ hF₀ G' hG').hG (Fin.last (q + 1)))).toFun y z =
            θ₂.toFun y z := fun y z => by simp only [dFunc, θ₂, hG_eq]
        exact diffForm_ext fun y z => formWedge_congr (hd1 y) (hd2 y) z
      change _ = (formWedge (tupleWedge fun j : Fin (q + 1) =>
          (mkOddPairTuple F₀ hF₀ G' hG').beta j.castSucc)
          ((mkOddPairTuple F₀ hF₀ G' hG').beta (Fin.last (q + 1)))).toFun x u
      rw [hinit_beta, hlast_beta]
      have hih : ∀ z : Fin (2 * (q + 1)) → TangentSpace (𝓡 n) x,
          (formWedge (dFunc F₀ hF₀) Winit).toFun x
            (fun i => z (Fin.cast (show 1 + (2 * q + 1) = 2 * (q + 1) by omega) i)) =
          (tupleWedge (mkOddPairTuple F₀ hF₀ Ginit hGinit).beta).toFun x z :=
        ih Ginit hGinit
      have hfc : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (α₁ : DiffForm n M a₁) (α₂ : DiffForm n M a₂)
          (β : DiffForm n M 2),
          (∀ z : Fin a₂ → TangentSpace (𝓡 n) x,
            α₁.toFun x (fun i => z (Fin.cast ha i)) = α₂.toFun x z) →
          ∀ (w₁ : Fin (a₁ + 2) → TangentSpace (𝓡 n) x)
            (w₂ : Fin (a₂ + 2) → TangentSpace (𝓡 n) x),
            (∀ i, w₁ i = w₂ (Fin.cast (by omega) i)) →
            (formWedge α₁ β).toFun x w₁ = (formWedge α₂ β).toFun x w₂ := by
        rintro a₁ _ rfl α₁ α₂ β hα w₁ w₂ hw
        exact (congrArg ((formWedge α₁ β).toFun x) (funext hw)).trans
          (formWedge_congr hα (fun _ => rfl) w₂)
      exact hfc (1 + (2 * q + 1)) (2 * (q + 1)) (by omega) _ _ (formWedge θ₁ θ₂) hih _ u
        fun _ => rfl
  exact hwedge m Gfn hGfn v

theorem local_inv_form_decomp {n k : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G)
    (g₀ : G) (η : FixedDiffForm n M g₀ k) (x₀ : fixedSet (M := M) g₀) :
    ∃ (U : Set M) (coeff : StrictMonoIdx k n → M → ℂ) (yCoord : Fin n → M → ℂ),
      IsOpen U ∧ x₀.1 ∈ U ∧
      (∀ (c : Subgroup.zpowers g₀) {y : M}, y ∈ U → c.1 • y ∈ U) ∧
      (∀ I, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (coeff I) U) ∧
      (∀ I (c : Subgroup.zpowers g₀) {y : M}, y ∈ U → coeff I (c.1 • y) = coeff I y) ∧
      (∀ b, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (yCoord b) U) ∧
      (∀ b (c : Subgroup.zpowers g₀) {y : M}, y ∈ U → yCoord b (c.1 • y) = yCoord b y) ∧
      (∀ (y : fixedSet (M := M) g₀), y.1 ∈ U →
        ∀ (v : Fin k → fixedTangent n g₀ y)
          (Gfn : Fin n → M → ℂ) (hGfn : ∀ b, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Gfn b)),
          (∀ b, Gfn b =ᶠ[nhds y.1] yCoord b) →
          η.toFun y v = ∑ I : StrictMonoIdx k n,
            coeff I y.1 *
              (oneFormTupleWedge (fun i => dFunc (Gfn (I.1 i)) (hGfn (I.1 i)))).toFun y.1
                (fun i => (v i).1)) := by
  obtain ⟨U_ext, hUo, hx₀, α, hα, hext⟩ := η.smooth x₀
  obtain ⟨bc, hxU, hUsub, _⟩ := exists_bochnerChart hG g₀ x₀ hUo hx₀
  have hΨU : Set.MapsTo bc.Ψ bc.B U_ext := fun u hu => hUsub (bc.hΨ_maps hu)
  have hpull_sm : ContDiffOn ℝ ∞ (pullRepr n α bc.Ψ) bc.B :=
    contDiffOn_pullRepr hUo hα bc.hB_open bc.hΨ_smooth hΨU
  have hPΦ_sm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (fun z : M => bc.P (bc.Φ z)) bc.U :=
    bc.P.contDiff.contMDiff.comp_contMDiffOn bc.hΦ_smooth
  have hPΦ_maps : Set.MapsTo (fun z : M => bc.P (bc.Φ z)) bc.U bc.B :=
    fun _ hz => bc.hP_maps (bc.hΦ_maps hz)
  let coeff : StrictMonoIdx k n → M → ℂ := fun I z =>
    pullRepr n α bc.Ψ (bc.P (bc.Φ z)) (fun i => bc.P (stdVec n (I.1 i)))
  let yCoord : Fin n → M → ℂ := fun b z =>
    Complex.ofRealCLM ((EuclideanSpace.proj b : Euc n →L[ℝ] ℝ) (bc.P (bc.Φ z)))
  refine ⟨bc.U, coeff, yCoord, bc.hU_open, hxU, bc.hU_inv, ?_, ?_, ?_, ?_, ?_⟩
  · intro I
    let evI : (Euc n [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] ℂ :=
      { toFun := fun T => T (fun i => bc.P (stdVec n (I.1 i)))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_eval_const _ }
    have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞
        (fun u : Euc n => evI (pullRepr n α bc.Ψ u)) bc.B :=
      contMDiffOn_iff_contDiffOn.mpr (evI.contDiff.comp_contDiffOn hpull_sm)
    exact h1.comp hPΦ_sm hPΦ_maps
  · intro I c y hy; dsimp only [coeff]; rw [bc.proj_inv c hy]
  · intro b
    let lb : Euc n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj b : Euc n →L[ℝ] ℝ)
    exact lb.contDiff.contMDiff.comp_contMDiffOn hPΦ_sm
  · intro b c y hy; dsimp only [yCoord]; rw [bc.proj_inv c hy]
  · intro y hy v Gfn hGfn hGev
    rw [hext y (hUsub hy) v]
    let w : Fin k → Euc n := fun i => mfderiv (𝓡 n) (𝓡 n) bc.Φ y.1 (v i).1
    have hwP : ∀ i, bc.P (w i) = w i := fun i => bc.mfderiv_phi_fixed hG y hy (v i)
    have hyP : bc.P (bc.Φ y.1) = bc.Φ y.1 := bc.proj_eq_self_of_fixed y hy
    let TP : Euc n [⋀^Fin k]→L[ℝ] ℂ :=
      (pullRepr n α bc.Ψ (bc.Φ y.1)).compContinuousLinearMap bc.P
    have hTP_w : TP w = α y.1 (fun i => (v i).1) := by
      change α (bc.Ψ (bc.Φ y.1))
        (fun i => mfderiv (𝓡 n) (𝓡 n) bc.Ψ (bc.Φ y.1) (bc.P (w i))) = _
      simp only [hwP]
      have haux : ∀ (z : M) (hz : z = y.1) (u : Fin k → TangentSpace (𝓡 n) z),
          (∀ i, Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) q) (u i) hz = (v i).1) →
          α z u = α y.1 (fun i => (v i).1) := by
        rintro _ rfl u hu; congr 1; funext i; exact hu i
      refine haux (bc.Ψ (bc.Φ y.1)) (bc.hleft hy) _ fun i => ?_
      have hrec2 : ∀ {a b : M} (h : a = b) (q0 : TangentSpace (𝓡 n) a) (q1 : TangentSpace (𝓡 n) b),
          q0 = q1 → Eq.rec (motive := fun q _ => TangentSpace (𝓡 n) q) q0 h = q1 := by
        rintro a _ rfl q0 q1 hq; exact hq
      exact hrec2 (bc.hleft hy) _ _ (bc.mfderiv_psi_phi hy (v i).1)
    rw [← hTP_w]
    have hexp := congrArg (fun T : Euc n [⋀^Fin k]→L[ℝ] ℂ => T w) (altMap_eq_sum_basisAlt TP)
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] at hexp
    have hfin : ∀ (f₁ f₂ : Fintype (StrictMonoIdx k n)) (g : StrictMonoIdx k n → ℂ),
        @Finset.sum _ _ _ (@Finset.univ _ f₁) g = @Finset.sum _ _ _ (@Finset.univ _ f₂) g :=
      fun f₁ f₂ _ => by cases Subsingleton.elim f₁ f₂; rfl
    rw [hexp, hfin _ (instFintypeStrictMonoIdx k n)]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hcoeff : TP (fun i => stdVec n (I.1 i)) = coeff I y.1 := by
      dsimp only [TP, coeff]; rw [hyP]; rfl
    rw [hcoeff]; congr 1
    rw [oneFormTupleWedge_dFunc_apply]
    have hmf : ∀ (b : Fin n) (i : Fin k),
        mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (Gfn b) y.1 (v i).1 = ((w i).ofLp b : ℂ) := fun b i => by
      rw [(hGev b).mfderiv_eq]
      let lb : Euc n →L[ℝ] ℂ :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj b : Euc n →L[ℝ] ℝ)).comp bc.P
      have hyc : yCoord b = lb ∘ bc.Φ := rfl
      have hΦ_at : MDifferentiableAt (𝓡 n) (𝓡 n) bc.Φ y.1 :=
        (bc.hΦ_smooth.contMDiffAt (bc.hU_open.mem_nhds hy)).mdifferentiableAt (by simp)
      have hc := DFunLike.congr_fun
        (mfderiv_comp y.1 ((lb.contDiff : ContDiff ℝ ∞ lb).contMDiff.mdifferentiableAt
          (by simp)) hΦ_at) (v i).1
      have hld : mfderiv (𝓡 n) 𝓘(ℝ, ℂ) lb (bc.Φ y.1) = lb := by
        rw [mfderiv_eq_fderiv, lb.fderiv]
      rw [hyc]; refine hc.trans ?_
      change mfderiv (𝓡 n) 𝓘(ℝ, ℂ) lb (bc.Φ y.1) (mfderiv (𝓡 n) (𝓡 n) bc.Φ y.1 (v i).1) = _
      rw [hld]
      change Complex.ofRealCLM ((EuclideanSpace.proj b : Euc n →L[ℝ] ℝ) (bc.P (w i))) = _
      rw [hwP i]; rfl
    change (basisAlt n I.1) w = _
    simp only [basisAlt, ContinuousMultilinearMap.alternatization_apply_apply,
      Units.smul_def, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
    simp only [hmf, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, Function.comp_apply,
      Complex.ofRealCLM_apply, Complex.ofReal_prod]; rfl

end BochnerLinearization

/-! ### Section 5b: Ostrand colored covers, invariant partitions of unity, and main theorem -/

section OstrandAndMainTheorem

open OMA.S_mo_343952

noncomputable def ostrandRad (n : ℕ) (c : Fin (n + 1)) : ℝ :=
  (3 : ℝ) ^ c.1 / (8 * (3 : ℝ) ^ (n + 1))

lemma ostrandRad_pos (n : ℕ) (c : Fin (n + 1)) : 0 < ostrandRad n c := by
  dsimp only [ostrandRad]; positivity

lemma ostrandRad_two_lt_quarter (n : ℕ) (c : Fin (n + 1)) : 2 * ostrandRad n c < 1 / 4 := by
  dsimp only [ostrandRad]
  have hlt : (3 : ℝ) ^ c.1 < (3 : ℝ) ^ (n + 1) :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 3) c.2
  have hd : (0 : ℝ) < 8 * (3 : ℝ) ^ (n + 1) := by positivity
  rw [show 2 * ((3 : ℝ) ^ c.1 / (8 * (3 : ℝ) ^ (n + 1))) =
      (2 * (3 : ℝ) ^ c.1) / (8 * (3 : ℝ) ^ (n + 1)) by ring,
    div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 4)]
  linarith

lemma ostrandRad_step (n : ℕ) {c₁ c₂ : Fin (n + 1)} (hlt : c₁.1 < c₂.1) :
    2 * ostrandRad n c₁ < ostrandRad n c₂ := by
  dsimp only [ostrandRad]
  have hpow : (3 : ℝ) ^ (c₁.1 + 1) ≤ (3 : ℝ) ^ c₂.1 :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hlt
  have h1 : 2 * (3 : ℝ) ^ c₁.1 < (3 : ℝ) ^ c₂.1 := by
    have : (0 : ℝ) < (3 : ℝ) ^ c₁.1 := by positivity
    rw [pow_succ] at hpow; linarith
  have hd : (0 : ℝ) < 8 * (3 : ℝ) ^ (n + 1) := by positivity
  rw [show 2 * ((3 : ℝ) ^ c₁.1 / (8 * (3 : ℝ) ^ (n + 1))) =
      (2 * (3 : ℝ) ^ c₁.1) / (8 * (3 : ℝ) ^ (n + 1)) by ring]
  exact div_lt_div_of_pos_right h1 hd

def ostrandBrick (n : ℕ) (δ : ℝ) (c : Fin (n + 1))
    (idx : Finset (Fin n) × (Fin n → ℤ)) : Set (Euc n) :=
  {x : Euc n |
    (∀ i ∈ idx.1, |δ⁻¹ * x.ofLp i - (idx.2 i : ℝ)| < ostrandRad n c) ∧
    (∀ i ∉ idx.1, (idx.2 i : ℝ) + 2 * ostrandRad n c < δ⁻¹ * x.ofLp i ∧
      δ⁻¹ * x.ofLp i < (idx.2 i : ℝ) + 1 - 2 * ostrandRad n c)}

lemma ostrandBrick_isOpen (n : ℕ) (δ : ℝ) (c : Fin (n + 1))
    (idx : Finset (Fin n) × (Fin n → ℤ)) : IsOpen (ostrandBrick n δ c idx) := by
  have hcoord : ∀ i : Fin n, Continuous (fun x : Euc n => δ⁻¹ * x.ofLp i) :=
    fun i => continuous_const.mul (EuclideanSpace.proj i).continuous
  have h1 : IsOpen {x : Euc n |
      ∀ i ∈ idx.1, |δ⁻¹ * x.ofLp i - (idx.2 i : ℝ)| < ostrandRad n c} := by
    have : {x : Euc n | ∀ i ∈ idx.1, |δ⁻¹ * x.ofLp i - (idx.2 i : ℝ)| < ostrandRad n c} =
        ⋂ i : Fin n, if i ∈ idx.1 then
          {x : Euc n | |δ⁻¹ * x.ofLp i - (idx.2 i : ℝ)| < ostrandRad n c} else Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h i => ?_, fun h i hi => by have := h i; rwa [if_pos hi] at this⟩
      by_cases hi : i ∈ idx.1
      · rw [if_pos hi]; exact h i hi
      · rw [if_neg hi]; trivial
    rw [this]; refine isOpen_iInter_of_finite fun i => ?_
    split_ifs
    · exact isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
    · exact isOpen_univ
  have h2 : IsOpen {x : Euc n | ∀ i ∉ idx.1,
      (idx.2 i : ℝ) + 2 * ostrandRad n c < δ⁻¹ * x.ofLp i ∧
      δ⁻¹ * x.ofLp i < (idx.2 i : ℝ) + 1 - 2 * ostrandRad n c} := by
    have : {x : Euc n | ∀ i ∉ idx.1,
        (idx.2 i : ℝ) + 2 * ostrandRad n c < δ⁻¹ * x.ofLp i ∧
        δ⁻¹ * x.ofLp i < (idx.2 i : ℝ) + 1 - 2 * ostrandRad n c} =
        ⋂ i : Fin n, if i ∈ idx.1 then Set.univ else
          {x : Euc n | (idx.2 i : ℝ) + 2 * ostrandRad n c < δ⁻¹ * x.ofLp i} ∩
          {x : Euc n | δ⁻¹ * x.ofLp i < (idx.2 i : ℝ) + 1 - 2 * ostrandRad n c} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h i => ?_, fun h i hi => by have := h i; rwa [if_neg hi] at this⟩
      by_cases hi : i ∈ idx.1
      · rw [if_pos hi]; trivial
      · rw [if_neg hi]; exact h i hi
    rw [this]; refine isOpen_iInter_of_finite fun i => ?_
    split_ifs
    · exact isOpen_univ
    · exact (isOpen_lt continuous_const (hcoord i)).inter (isOpen_lt (hcoord i) continuous_const)
  exact h1.inter h2

lemma ostrandBrick_disjoint (n : ℕ) (δ : ℝ) (c : Fin (n + 1))
    {p q : Finset (Fin n) × (Fin n → ℤ)} (hne : p ≠ q) :
    Disjoint (ostrandBrick n δ c p) (ostrandBrick n δ c q) := by
  rw [Set.disjoint_left]; intro x hxp hxq
  have hr_pos := ostrandRad_pos n c
  have hr_q := ostrandRad_two_lt_quarter n c
  have hS : p.1 = q.1 := by
    ext i; constructor <;> intro hi
    · by_contra hni
      have h1 := hxp.1 i hi; have h2 := hxq.2 i hni
      rw [abs_lt] at h1
      have hlt1 : ((q.2 i - p.2 i : ℤ) : ℝ) < 0 := by push_cast; linarith
      have hgt1 : (-1 : ℝ) < ((q.2 i - p.2 i : ℤ) : ℝ) := by push_cast; linarith
      have hz1 : q.2 i - p.2 i < 0 := by exact_mod_cast hlt1
      have hz2 : (-1 : ℤ) < q.2 i - p.2 i := by exact_mod_cast hgt1
      omega
    · by_contra hni
      have h1 := hxq.1 i hi; have h2 := hxp.2 i hni
      rw [abs_lt] at h1
      have hlt1 : ((p.2 i - q.2 i : ℤ) : ℝ) < 0 := by push_cast; linarith
      have hgt1 : (-1 : ℝ) < ((p.2 i - q.2 i : ℤ) : ℝ) := by push_cast; linarith
      have hz1 : p.2 i - q.2 i < 0 := by exact_mod_cast hlt1
      have hz2 : (-1 : ℤ) < p.2 i - q.2 i := by exact_mod_cast hgt1
      omega
  have hz : p.2 = q.2 := by
    funext i
    by_cases hi : i ∈ p.1
    · have h1 := hxp.1 i hi; have h2 := hxq.1 i (hS ▸ hi)
      rw [abs_lt] at h1 h2
      have habs : |((p.2 i - q.2 i : ℤ) : ℝ)| < 1 := by
        rw [abs_lt]; push_cast; constructor <;> linarith
      have hlt1 : (p.2 i - q.2 i : ℤ) < 1 := by exact_mod_cast (abs_lt.mp habs).2
      have hgt1 : (-1 : ℤ) < p.2 i - q.2 i := by exact_mod_cast (abs_lt.mp habs).1
      omega
    · have h1 := hxp.2 i hi; have h2 := hxq.2 i (hS ▸ hi)
      have hlt1 : ((p.2 i - q.2 i : ℤ) : ℝ) < 1 := by push_cast; linarith
      have hgt1 : (-1 : ℝ) < ((p.2 i - q.2 i : ℤ) : ℝ) := by push_cast; linarith
      have hz1 : p.2 i - q.2 i < 1 := by exact_mod_cast hlt1
      have hz2 : (-1 : ℤ) < p.2 i - q.2 i := by exact_mod_cast hgt1
      omega
  exact hne (Prod.ext hS hz)

lemma ostrandBrick_cover (n : ℕ) (δ : ℝ) (x : Euc n) :
    ∃ (c : Fin (n + 1)) (idx : Finset (Fin n) × (Fin n → ℤ)),
      x ∈ ostrandBrick n δ c idx := by
  let t : Fin n → ℝ := fun i => δ⁻¹ * x.ofLp i
  let m : Fin n → ℤ := fun i => ⌊t i⌋
  let d : Fin n → ℝ := fun i => min (t i - (m i : ℝ)) ((m i : ℝ) + 1 - t i)
  have hex_c : ∃ c : Fin (n + 1), ∀ i : Fin n,
      ¬(ostrandRad n c ≤ d i ∧ d i ≤ 2 * ostrandRad n c) := by
    by_contra hall
    push Not at hall
    choose fn hfn using hall
    have hinj : Function.Injective fn := fun c₁ c₂ heq => by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have h1 := hfn c₁; have h2 := hfn c₂; rw [heq] at h1
        linarith [ostrandRad_step n hlt]
      · have h1 := hfn c₁; have h2 := hfn c₂; rw [heq] at h1
        linarith [ostrandRad_step n hlt]
    have hle := Fintype.card_le_of_injective fn hinj
    simp only [Fintype.card_fin] at hle; omega
  obtain ⟨c, hc⟩ := hex_c
  let S : Finset (Fin n) := Finset.univ.filter (fun i => d i < ostrandRad n c)
  let z : Fin n → ℤ := fun i =>
    if i ∈ S then (if t i - (m i : ℝ) < ostrandRad n c then m i else m i + 1) else m i
  refine ⟨c, (S, z), ?_, ?_⟩
  · intro i hi
    have hdi : d i < ostrandRad n c := (Finset.mem_filter.mp hi).2
    have hfl1 : (m i : ℝ) ≤ t i := Int.floor_le (t i)
    have hfl2 : t i < (m i : ℝ) + 1 := Int.lt_floor_add_one (t i)
    dsimp only [z]; rw [if_pos hi]
    split_ifs with hlt
    · rw [abs_lt]; constructor <;> linarith [ostrandRad_pos n c]
    · have h2 : (m i : ℝ) + 1 - t i < ostrandRad n c := by
        exact (min_lt_iff.mp hdi).resolve_left hlt
      push_cast; rw [abs_lt]; constructor <;> linarith [ostrandRad_pos n c]
  · intro i hi
    have hge : ¬(d i < ostrandRad n c) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    have hgt : 2 * ostrandRad n c < d i := by
      have hnc := hc i; by_contra hle; exact hnc ⟨le_of_not_gt hge, le_of_not_gt hle⟩
    have h1 : 2 * ostrandRad n c < t i - (m i : ℝ) := lt_of_lt_of_le hgt (min_le_left _ _)
    have h2 : 2 * ostrandRad n c < (m i : ℝ) + 1 - t i := lt_of_lt_of_le hgt (min_le_right _ _)
    dsimp only [z]; rw [if_neg hi]
    exact ⟨by linarith, by linarith⟩

lemma ostrandBrick_dist_lt (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (c : Fin (n + 1))
    (idx : Finset (Fin n) × (Fin n → ℤ)) {x y : Euc n}
    (hx : x ∈ ostrandBrick n δ c idx) (hy : y ∈ ostrandBrick n δ c idx) :
    dist x y < ((n + 1 : ℕ) : ℝ) * δ := by
  have hcoord : ∀ i : Fin n, |x.ofLp i - y.ofLp i| ≤ δ := fun i => by
    have hscaled : |(δ⁻¹ * x.ofLp i) - (δ⁻¹ * y.ofLp i)| ≤ 1 := by
      have hr_q := ostrandRad_two_lt_quarter n c
      have hr_p := ostrandRad_pos n c
      by_cases hi : i ∈ idx.1
      · have h1 := abs_lt.mp (hx.1 i hi); have h2 := abs_lt.mp (hy.1 i hi)
        rw [abs_le]; constructor <;> linarith
      · have h1 := hx.2 i hi; have h2 := hy.2 i hi
        rw [abs_le]; constructor <;> linarith
    have heq : x.ofLp i - y.ofLp i = δ * ((δ⁻¹ * x.ofLp i) - (δ⁻¹ * y.ofLp i)) := by
      field_simp [hδ.ne']
    rw [heq, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le hscaled
  rw [dist_eq_norm]
  have hsum : ‖x - y‖ ≤ ∑ i : Fin n, ‖(x - y).ofLp i‖ := by
    have hexp : x - y = ∑ i : Fin n, ((x - y).ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hexp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  have hle : (∑ i : Fin n, ‖(x - y).ofLp i‖) ≤ (n : ℝ) * δ := by
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => hcoord i)
    simpa only [PiLp.sub_apply, Real.norm_eq_abs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using this
  have hlt : (n : ℝ) * δ < ((n + 1 : ℕ) : ℝ) * δ := by push_cast; linarith
  exact lt_of_le_of_lt (hsum.trans hle) hlt

def HasColoredRefinement (d : ℕ) {M : Type u} [TopologicalSpace M] (K : Set M) : Prop :=
  ∀ {L : ℕ} (U : Fin L → Set M), (∀ l, IsOpen (U l)) → K ⊆ ⋃ l, U l →
    ∃ (k : ℕ) (V : Fin d → Fin k → Set M) (sel : Fin d → Fin k → Fin L),
      (∀ c j, IsOpen (V c j)) ∧
      (∀ c j, V c j ⊆ U (sel c j)) ∧
      (∀ c, Pairwise (fun j₁ j₂ => Disjoint (V c j₁) (V c j₂))) ∧
      K ⊆ ⋃ c, ⋃ j, V c j

lemma single_chart_coloredRefinement {n : ℕ} {M : Type u} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (Euc n)) {B₀ : Set (Euc n)}
    (hB₀_sub : B₀ ⊆ e.target) {K : Set M} (hK : IsCompact K)
    (hK_sub : K ⊆ e.symm '' B₀) :
    HasColoredRefinement (n + 1) K := by
  intro L U hUo hKU
  have hK_src : K ⊆ e.source := fun x hx => by
    rcases hK_sub hx with ⟨u, hu, rfl⟩; exact e.map_target (hB₀_sub hu)
  let K' : Set (Euc n) := e '' K
  have hK'_cpt : IsCompact K' :=
    hK.image_of_continuousOn (e.continuousOn.mono hK_src)
  have hK'_tgt : K' ⊆ e.target := fun _ ⟨x, hx, heq⟩ => heq ▸ e.map_source (hK_src hx)
  let U' : Fin L → Set (Euc n) := fun l => e.target ∩ e.symm ⁻¹' (U l)
  have hU'o : ∀ l, IsOpen (U' l) := fun l => e.symm.isOpen_inter_preimage (hUo l)
  have hK'U' : K' ⊆ ⋃ l, U' l := fun _ ⟨x, hx, heq⟩ => by
    subst heq
    rcases Set.mem_iUnion.mp (hKU hx) with ⟨l, hxl⟩
    exact Set.mem_iUnion.mpr ⟨l, e.map_source (hK_src hx),
      by change e.symm (e x) ∈ U l; rwa [e.left_inv (hK_src hx)]⟩
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric hK'_cpt hU'o hK'U'
  let δ : ℝ := ε / ((n + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := div_pos hε (Nat.cast_pos.mpr (Nat.succ_pos n))
  choose col idx hmem using fun u : K' => ostrandBrick_cover n δ u.1
  have hK'_cov : K' ⊆ ⋃ u : K', ostrandBrick n δ (col u) (idx u) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨F, hFcov⟩ := hK'_cpt.elim_finite_subcover
    (fun u : K' => ostrandBrick n δ (col u) (idx u))
    (fun u => ostrandBrick_isOpen n δ (col u) (idx u)) hK'_cov
  classical
  let idxSet : Fin (n + 1) → Finset (Finset (Fin n) × (Fin n → ℤ)) := fun c =>
    (F.filter (fun u => col u = c)).image idx
  have hbrick_sub : ∀ (c : Fin (n + 1)) (p : Finset (Fin n) × (Fin n → ℤ)),
      p ∈ idxSet c → ∃ l : Fin L, ostrandBrick n δ c p ⊆ U' l := fun c p hp => by
    rcases Finset.mem_image.mp hp with ⟨u, huF, rfl⟩
    have hcu : col u = c := (Finset.mem_filter.mp huF).2
    obtain ⟨l, hl⟩ := hleb u.1 u.2
    refine ⟨l, fun y hy => hl ?_⟩
    rw [Metric.mem_ball, dist_comm]
    have hlt := ostrandBrick_dist_lt n hδ c (idx u) (hcu ▸ hmem u) hy
    rwa [show ((n + 1 : ℕ) : ℝ) * δ = ε from mul_div_cancel₀ ε (by positivity)] at hlt
  let Pair := Σ c : Fin (n + 1), {p // p ∈ idxSet c}
  let k : ℕ := Fintype.card Pair
  let eP : Fin k ≃ Pair := (Fintype.equivFin Pair).symm
  by_cases hL0 : L = 0
  · subst hL0
    have hKe : K = ∅ := Set.subset_eq_empty (by simpa using hKU) rfl
    refine ⟨0, fun _ => Fin.elim0, fun _ => Fin.elim0,
      fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, by simp [hKe]⟩
  · let l₀ : Fin L := ⟨0, Nat.pos_of_ne_zero hL0⟩
    let sel : Fin (n + 1) → Fin k → Fin L := fun c j =>
      if h : (eP j).1 = c then (hbrick_sub c (h ▸ (eP j).2).1 (h ▸ (eP j).2).2).choose else l₀
    let V : Fin (n + 1) → Fin k → Set M := fun c j =>
      if h : (eP j).1 = c then
        e.source ∩ e ⁻¹' (ostrandBrick n δ c (h ▸ (eP j).2).1 ∩ U' (sel c j))
      else ∅
    refine ⟨k, V, sel, ?_, ?_, ?_, ?_⟩
    · intro c j; dsimp only [V]; split_ifs with h
      · exact e.isOpen_inter_preimage ((ostrandBrick_isOpen n δ c _).inter (hU'o _))
      · exact isOpen_empty
    · intro c j; dsimp only [V]; split_ifs with h
      · intro x ⟨hxs, _, hxU'⟩
        have := hxU'.2; change e.symm (e x) ∈ U (sel c j) at this
        rwa [e.left_inv hxs] at this
      · exact Set.empty_subset _
    · intro c j₁ j₂ hne
      dsimp only [V]
      split_ifs with h1 h2 h2
      · rw [Set.disjoint_left]; rintro x ⟨_, hxb1, _⟩ ⟨_, hxb2, _⟩
        have hpne : (h1 ▸ (eP j₁).2 : {p // p ∈ idxSet c}).1 ≠
            (h2 ▸ (eP j₂).2 : {p // p ∈ idxSet c}).1 := fun hpeq => by
          apply hne; apply eP.injective
          have haux : ∀ {c₁ c₂ : Fin (n + 1)} (p₁ : {p // p ∈ idxSet c₁})
              (p₂ : {p // p ∈ idxSet c₂}) (hs1 : c₁ = c) (hs2 : c₂ = c),
              (hs1 ▸ p₁ : {p // p ∈ idxSet c}).1 = (hs2 ▸ p₂ : {p // p ∈ idxSet c}).1 →
              (⟨c₁, p₁⟩ : Pair) = ⟨c₂, p₂⟩ := by
            rintro _ c₀ p₁ p₂ rfl rfl hp; exact congrArg (Sigma.mk c₀) (Subtype.ext hp)
          exact haux (eP j₁).2 (eP j₂).2 h1 h2 hpeq
        exact Set.disjoint_left.mp (ostrandBrick_disjoint n δ c hpne) hxb1 hxb2
      · exact Set.disjoint_empty _
      · exact Set.empty_disjoint _
      · exact Set.disjoint_empty _
    · intro x hx
      have hxs : x ∈ e.source := hK_src hx
      have hex : e x ∈ K' := ⟨x, hx, rfl⟩
      have hmemF := hFcov hex
      simp only [Set.mem_iUnion] at hmemF
      obtain ⟨u, huF, hxb⟩ := hmemF
      let c := col u
      have hp : idx u ∈ idxSet c :=
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huF, rfl⟩, rfl⟩
      let j : Fin k := eP.symm ⟨c, ⟨idx u, hp⟩⟩
      have hePj : eP j = ⟨c, ⟨idx u, hp⟩⟩ := eP.apply_symm_apply _
      have hjc : (eP j).1 = c := congrArg Sigma.fst hePj
      have hjp : (hjc ▸ (eP j).2 : {p // p ∈ idxSet c}) = ⟨idx u, hp⟩ := by
        have haux : ∀ (s : Pair) (p₂ : {p // p ∈ idxSet c}) (hs : s = ⟨c, p₂⟩) (hc : s.1 = c),
            (hc ▸ s.2 : {p // p ∈ idxSet c}) = p₂ := by
          rintro _ p₂ rfl hc; cases Subsingleton.elim hc rfl; rfl
        exact haux (eP j) ⟨idx u, hp⟩ hePj hjc
      refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
      dsimp only [V]; rw [dif_pos hjc]
      have hsel_sub : ostrandBrick n δ c (hjc ▸ (eP j).2).1 ⊆ U' (sel c j) := by
        dsimp only [sel]; rw [dif_pos hjc]
        exact (hbrick_sub c (hjc ▸ (eP j).2).1 (hjc ▸ (eP j).2).2).choose_spec
      have hxb' : e x ∈ ostrandBrick n δ c (hjc ▸ (eP j).2).1 := by rw [hjp]; exact hxb
      exact ⟨hxs, hxb', hsel_sub hxb'⟩

lemma order_to_coloredRefinement {d L : ℕ} {M : Type u} [TopologicalSpace M]
    [TopologicalSpace.MetrizableSpace M] {K : Set M} {U : Fin L → Set M}
    {ι : Type} [Fintype ι] (O : ι → Set M) (sel₀ : ι → Fin L)
    (hOo : ∀ i, IsOpen (O i)) (hOsub : ∀ i, O i ⊆ U (sel₀ i))
    (hcov : K ⊆ ⋃ i, O i)
    (hord : ∀ x ∈ K, ∀ S : Finset ι, (∀ i ∈ S, x ∈ O i) → S.card ≤ d) :
    ∃ (k : ℕ) (V : Fin d → Fin k → Set M) (sel : Fin d → Fin k → Fin L),
      (∀ c j, IsOpen (V c j)) ∧
      (∀ c j, V c j ⊆ U (sel c j)) ∧
      (∀ c, Pairwise (fun j₁ j₂ => Disjoint (V c j₁) (V c j₂))) ∧
      K ⊆ ⋃ c, ⋃ j, V c j := by
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  classical
  let h : ι → M → ℝ := fun i x =>
    if O i = Set.univ then 1 else Metric.infDist x (O i)ᶜ
  have hh_cont : ∀ i, Continuous (h i) := fun i => by
    dsimp only [h]; split_ifs
    · exact continuous_const
    · exact Metric.continuous_infDist_pt (O i)ᶜ
  have hh_pos_iff : ∀ (i : ι) (x : M), 0 < h i x ↔ x ∈ O i := fun i x => by
    dsimp only [h]; split_ifs with huniv
    · simp [huniv]
    · have hne : ((O i)ᶜ).Nonempty := Set.nonempty_compl.mpr huniv
      rw [← Metric.infDist_pos_iff_notMem_closure hne, (hOo i).isClosed_compl.closure_eq,
        Set.notMem_compl_iff]
  let Stype := {S : Finset ι // S.Nonempty}
  let k : ℕ := Fintype.card Stype
  let eS : Fin k ≃ Stype := (Fintype.equivFin Stype).symm
  let Wset : Finset ι → Set M := fun S =>
    {x : M | (∀ i ∈ S, 0 < h i x) ∧ (∀ i ∈ S, ∀ r ∉ S, h r x < h i x)}
  have hWo : ∀ S : Finset ι, IsOpen (Wset S) := fun S => by
    have h1 : IsOpen {x : M | ∀ i ∈ S, 0 < h i x} := by
      simpa only [Set.ofPred_forall] using
        isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (hh_cont i)
    have h2 : IsOpen {x : M | ∀ i ∈ S, ∀ r ∉ S, h r x < h i x} := by
      have : {x : M | ∀ i ∈ S, ∀ r ∉ S, h r x < h i x} =
          ⋂ i ∈ S, ⋂ r ∈ (Finset.univ \ S), {x : M | h r x < h i x} := by
        ext x; simp
      rw [this]
      exact isOpen_biInter_finset fun i _ =>
        isOpen_biInter_finset fun r _ => isOpen_lt (hh_cont r) (hh_cont i)
    exact h1.inter h2
  let sel : Fin d → Fin k → Fin L := fun _ j => sel₀ (eS j).2.choose
  let V : Fin d → Fin k → Set M := fun c j =>
    if (eS j).1.card = c.1 + 1 then Wset (eS j).1 else ∅
  refine ⟨k, V, sel, ?_, ?_, ?_, ?_⟩
  · intro c j; dsimp only [V]; split_ifs
    · exact hWo _
    · exact isOpen_empty
  · intro c j; dsimp only [V]; split_ifs
    · intro x hx
      have hi_mem : (eS j).2.choose ∈ (eS j).1 := (eS j).2.choose_spec
      exact hOsub _ ((hh_pos_iff _ x).mp (hx.1 _ hi_mem))
    · exact Set.empty_subset _
  · intro c j₁ j₂ hne
    dsimp only [V]; split_ifs with h1 h2 h2
    · rw [Set.disjoint_left]; intro x hx1 hx2
      let S₁ : Finset ι := (eS j₁).1; let S₂ : Finset ι := (eS j₂).1
      have hSne : S₁ ≠ S₂ := fun he => hne (eS.injective (Subtype.ext he))
      have hc12 : S₁.card = S₂.card := h1.trans h2.symm
      have hn1 : ¬(S₁ ⊆ S₂) := fun hsub =>
        hSne (Finset.eq_of_subset_of_card_le hsub hc12.symm.le)
      have hn2 : ¬(S₂ ⊆ S₁) := fun hsub =>
        hSne (Finset.eq_of_subset_of_card_le hsub hc12.le).symm
      obtain ⟨i₁, hi₁, hni₁⟩ := Finset.not_subset.mp hn1
      obtain ⟨i₂, hi₂, hni₂⟩ := Finset.not_subset.mp hn2
      linarith [hx1.2 i₁ hi₁ i₂ hni₂, hx2.2 i₂ hi₂ i₁ hni₁]
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.disjoint_empty _
  · intro x hx
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨i₀, hi₀⟩
    have hi₀_pos : 0 < h i₀ x := (hh_pos_iff i₀ x).mpr hi₀
    have huniv_ne : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨im, _, him_max⟩ := Finset.exists_max_image Finset.univ (fun i => h i x) huniv_ne
    have hμ_pos : 0 < h im x := lt_of_lt_of_le hi₀_pos (him_max i₀ (Finset.mem_univ i₀))
    let S : Finset ι := Finset.univ.filter (fun i => h i x = h im x)
    have hSne : S.Nonempty := ⟨im, Finset.mem_filter.mpr ⟨Finset.mem_univ im, rfl⟩⟩
    have hS_le : S.card ≤ d := hord x hx S fun i hi =>
      (hh_pos_iff i x).mp (by rw [(Finset.mem_filter.mp hi).2]; exact hμ_pos)
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    let c : Fin d := ⟨S.card - 1, by omega⟩
    let j : Fin k := eS.symm ⟨S, hSne⟩
    refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    have hc_eq : S.card = c.1 + 1 := by dsimp only [c]; omega
    dsimp only [V, j]; rw [eS.apply_symm_apply, if_pos hc_eq]
    refine ⟨fun i hi => by rw [(Finset.mem_filter.mp hi).2]; exact hμ_pos,
      fun i hi r hr => ?_⟩
    rw [(Finset.mem_filter.mp hi).2]
    have hne_r : h r x ≠ h im x := fun he => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, he⟩)
    exact lt_of_le_of_ne (him_max r (Finset.mem_univ r)) hne_r

lemma compact_shrink_cover {M : Type u} [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M] {ι : Type} [Fintype ι] {K : Set M} (hK : IsCompact K)
    (V : ι → Set M) (hVo : ∀ i, IsOpen (V i)) (hKV : K ⊆ ⋃ i, V i) :
    ∃ W : ι → Set M, (∀ i, IsOpen (W i)) ∧ (∀ i, closure (W i) ⊆ V i) ∧ K ⊆ ⋃ i, W i := by
  classical
  have hpt : ∀ x : K, ∃ (i : ι) (O : Set M), IsOpen O ∧ x.1 ∈ O ∧ closure O ⊆ V i :=
    fun ⟨x, hx⟩ => by
      rcases Set.mem_iUnion.mp (hKV hx) with ⟨i, hxi⟩
      obtain ⟨C, hCcpt, hCnhds, hCsub⟩ := exists_compact_subset (hVo i) hxi
      refine ⟨i, interior C, isOpen_interior, hCnhds,
        (hCcpt.isClosed.closure_subset_iff.mpr interior_subset).trans hCsub⟩
  choose idx O hOo hxO hOcl using hpt
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover O hOo
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩)
  let W : ι → Set M := fun i => ⋃ x ∈ F.filter (fun x => idx x = i), O x
  refine ⟨W, fun i => isOpen_biUnion fun x _ => hOo x, fun i => ?_, fun y hy => ?_⟩
  · have hcl : IsClosed (⋃ x ∈ F.filter (fun x => idx x = i), closure (O x)) :=
      (F.filter (fun x => idx x = i)).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
    have hsub_cl : W i ⊆ ⋃ x ∈ F.filter (fun x => idx x = i), closure (O x) :=
      Set.iUnion₂_subset fun x hx _ hy => Set.mem_biUnion hx (subset_closure hy)
    refine (closure_minimal hsub_cl hcl).trans
      (Set.iUnion₂_subset fun x hx => by rw [← (Finset.mem_filter.mp hx).2]; exact hOcl x)
  · have hm := hFcov hy; simp only [Set.mem_iUnion] at hm
    obtain ⟨x, hxF, hyO⟩ := hm
    exact Set.mem_iUnion.mpr ⟨idx x,
      Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxF, rfl⟩) hyO⟩

lemma hasColoredRefinement_union {d : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [LocallyCompactSpace M] [TopologicalSpace.MetrizableSpace M]
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁)
    (h₁ : HasColoredRefinement d K₁) (h₂ : HasColoredRefinement d K₂) :
    HasColoredRefinement d (K₁ ∪ K₂) := by
  intro L U hUo hKU
  obtain ⟨k₁, V₁, sel₁, hV₁o, hV₁sub, hV₁disj, hK₁V⟩ :=
    h₁ U hUo (Set.subset_union_left.trans hKU)
  let P₁ := Fin d × Fin k₁
  obtain ⟨W₁, hW₁o, hW₁cl, hK₁W⟩ := compact_shrink_cover hK₁
    (fun p : P₁ => V₁ p.1 p.2) (fun p => hV₁o p.1 p.2)
    (fun x hx => by
      rcases Set.mem_iUnion.mp (hK₁V hx) with ⟨c, hxc⟩
      rcases Set.mem_iUnion.mp hxc with ⟨j, hxj⟩
      exact Set.mem_iUnion.mpr ⟨(c, j), hxj⟩)
  let Wcl : Set M := ⋃ p : P₁, closure (W₁ p)
  have hWcl_closed : IsClosed Wcl := isClosed_iUnion_of_finite fun p => isClosed_closure
  let Gidx := Fin L ⊕ P₁
  let eG : Fin (Fintype.card Gidx) ≃ Gidx := (Fintype.equivFin Gidx).symm
  let G : Fin (Fintype.card Gidx) → Set M := fun r =>
    match eG r with
    | Sum.inl l => U l \ Wcl
    | Sum.inr p => V₁ p.1 p.2
  have hGo : ∀ r, IsOpen (G r) := fun r => by
    dsimp only [G]; cases eG r with
    | inl l => exact (hUo l).sdiff hWcl_closed
    | inr p => exact hV₁o p.1 p.2
  have hK₂G : K₂ ⊆ ⋃ r, G r := fun x hx => by
    by_cases hxW : x ∈ Wcl
    · rcases Set.mem_iUnion.mp hxW with ⟨p, hxp⟩
      refine Set.mem_iUnion.mpr ⟨eG.symm (Sum.inr p), ?_⟩
      dsimp only [G]; rw [eG.apply_symm_apply]; exact hW₁cl p hxp
    · rcases Set.mem_iUnion.mp (hKU (Or.inr hx)) with ⟨l, hxl⟩
      refine Set.mem_iUnion.mpr ⟨eG.symm (Sum.inl l), ?_⟩
      dsimp only [G]; rw [eG.apply_symm_apply]; exact ⟨hxl, hxW⟩
  obtain ⟨k₂, Z, sel₂, hZo, hZsub, hZdisj, hK₂Z⟩ := h₂ G hGo hK₂G
  classical
  let P₂ := Fin d × Fin k₂
  let tag : P₂ → Gidx := fun q => eG (sel₂ q.1 q.2)
  let Oidx := P₁ ⊕ {q : P₂ // ∃ l : Fin L, tag q = Sum.inl l}
  let O : Oidx → Set M := fun o =>
    match o with
    | Sum.inl p => W₁ p ∪ ⋃ q ∈ (Finset.univ : Finset P₂).filter
        (fun q => tag q = Sum.inr p), Z q.1 q.2
    | Sum.inr q => Z q.1.1 q.1.2
  let sel₀ : Oidx → Fin L := fun o =>
    match o with
    | Sum.inl p => sel₁ p.1 p.2
    | Sum.inr q => q.2.choose
  have hOo : ∀ o, IsOpen (O o) := fun o => by
    cases o with
    | inl p => exact (hW₁o p).union (isOpen_biUnion fun q _ => hZo q.1 q.2)
    | inr q => exact hZo q.1.1 q.1.2
  have hY_sub_V₁ : ∀ p : P₁, O (Sum.inl p) ⊆ V₁ p.1 p.2 := fun p x hx => by
    rcases hx with hxW | hxZ
    · exact hW₁cl p (subset_closure hxW)
    · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hxZ
      rcases hxZ with ⟨q, htag, hxq⟩
      have hsub := hZsub q.1 q.2 hxq; dsimp only [G] at hsub
      change x ∈ match tag q with | Sum.inl l => U l \ Wcl | Sum.inr p' => V₁ p'.1 p'.2 at hsub
      rwa [htag] at hsub
  have hOsub : ∀ o, O o ⊆ U (sel₀ o) := fun o => by
    cases o with
    | inl p => exact (hY_sub_V₁ p).trans (hV₁sub p.1 p.2)
    | inr q =>
      intro x hx
      have hsub := hZsub q.1.1 q.1.2 hx
      change x ∈ match tag q.1 with | Sum.inl l => U l \ Wcl | Sum.inr p' => V₁ p'.1 p'.2 at hsub
      rw [q.2.choose_spec] at hsub; exact hsub.1
  have hcov : K₁ ∪ K₂ ⊆ ⋃ o, O o := fun x hx => by
    rcases hx with hx1 | hx2
    · rcases Set.mem_iUnion.mp (hK₁W hx1) with ⟨p, hxp⟩
      exact Set.mem_iUnion.mpr ⟨Sum.inl p, Or.inl hxp⟩
    · rcases Set.mem_iUnion.mp (hK₂Z hx2) with ⟨c, hxc⟩
      rcases Set.mem_iUnion.mp hxc with ⟨r, hxr⟩
      cases htg : tag (c, r) with
      | inl l =>
        exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨(c, r), ⟨l, htg⟩⟩, hxr⟩
      | inr p =>
        refine Set.mem_iUnion.mpr ⟨Sum.inl p, Or.inr ?_⟩
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (c, r), htg⟩) hxr
  have hord : ∀ x ∈ K₁ ∪ K₂, ∀ Sx : Finset Oidx,
      (∀ o ∈ Sx, x ∈ O o) → Sx.card ≤ d := fun x _ Sx hSx_mem => by
    by_cases hxW : ∃ p : P₁, x ∈ W₁ p
    · rcases hxW with ⟨p₀, hxp₀⟩
      have hxWcl : x ∈ Wcl := Set.mem_iUnion.mpr ⟨p₀, subset_closure hxp₀⟩
      have hno_inr : ∀ q : {q : P₂ // ∃ l : Fin L, tag q = Sum.inl l}, x ∉ O (Sum.inr q) :=
        fun q hxq => by
          have hsub := hZsub q.1.1 q.1.2 hxq
          change x ∈ match tag q.1 with
            | Sum.inl l => U l \ Wcl | Sum.inr p' => V₁ p'.1 p'.2 at hsub
          rw [q.2.choose_spec] at hsub; exact hsub.2 hxWcl
      let fn : Sx → Fin d := fun o =>
        match o.1 with
        | Sum.inl p => p.1
        | Sum.inr q => q.1.1
      have hinj : Function.Injective fn := fun ⟨o₁, ho₁⟩ ⟨o₂, ho₂⟩ heq => by
        have hm₁ : x ∈ O o₁ := hSx_mem _ ho₁
        have hm₂ : x ∈ O o₂ := hSx_mem _ ho₂
        cases o₁ with
        | inr q => exact (hno_inr q hm₁).elim
        | inl p₁ =>
          cases o₂ with
          | inr q => exact (hno_inr q hm₂).elim
          | inl p₂ =>
            dsimp only [fn] at heq
            rcases p₁ with ⟨c₁, j₁⟩; rcases p₂ with ⟨c₂, j₂⟩
            dsimp only at heq; subst heq
            have hj : j₁ = j₂ := by
              by_contra hjne
              exact Set.disjoint_left.mp (hV₁disj c₁ hjne)
                (hY_sub_V₁ (c₁, j₁) hm₁) (hY_sub_V₁ (c₁, j₂) hm₂)
            subst hj; rfl
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective fn hinj
    · push Not at hxW
      have hex_q : ∀ o : Sx, ∃ q : P₂, x ∈ Z q.1 q.2 ∧
          (match o.1 with
            | Sum.inl p => tag q = Sum.inr p
            | Sum.inr qr => q = qr.1) := fun ⟨o, ho⟩ => by
        have hmo : x ∈ O o := hSx_mem o ho
        cases o with
        | inr qr => exact ⟨qr.1, hmo, rfl⟩
        | inl p =>
          rcases hmo with hW | hZ
          · exact (hxW p hW).elim
          · simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
            rcases hZ with ⟨q, htg, hxq⟩
            exact ⟨q, hxq, htg⟩
      choose qfn hqfn using hex_q
      let fn : Sx → Fin d := fun o => (qfn o).1
      have hinj : Function.Injective fn := fun o₁ o₂ heq => by
        have hq_eq : qfn o₁ = qfn o₂ := by
          rcases h1 : qfn o₁ with ⟨c₁, r₁⟩; rcases h2 : qfn o₂ with ⟨c₂, r₂⟩
          have hc : c₁ = c₂ := by
            change (qfn o₁).1 = (qfn o₂).1 at heq; rw [h1, h2] at heq; exact heq
          subst hc
          have hr : r₁ = r₂ := by
            by_contra hrne
            have hm1 : x ∈ Z c₁ r₁ := by have := (hqfn o₁).1; rwa [h1] at this
            have hm2 : x ∈ Z c₁ r₂ := by have := (hqfn o₂).1; rwa [h2] at this
            exact Set.disjoint_left.mp (hZdisj c₁ hrne) hm1 hm2
          subst hr; rfl
        apply Subtype.ext
        have ht1 := (hqfn o₁).2; have ht2 := (hqfn o₂).2
        rw [hq_eq] at ht1
        rcases o₁ with ⟨p₁ | qr₁, _⟩ <;> rcases o₂ with ⟨p₂ | qr₂, _⟩
        · exact congrArg Sum.inl (Sum.inr.inj (ht1.symm.trans ht2))
        · dsimp only at ht1 ht2; rw [ht2, qr₂.2.choose_spec] at ht1; cases ht1
        · dsimp only at ht1 ht2; rw [ht1, qr₁.2.choose_spec] at ht2; cases ht2
        · exact congrArg Sum.inr (Subtype.ext (ht1.symm.trans ht2))
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective fn hinj
  exact order_to_coloredRefinement O sel₀ hOo hOsub hcov hord

theorem compact_coloredRefinement {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (Euc n) M]
    {K : Set M} (hK : IsCompact K) :
    HasColoredRefinement (n + 1) K := by
  have : LocallyCompactSpace (Euc n) := inferInstance
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  have : SigmaCompactSpace M := inferInstance
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  have hball : ∀ x : K, ∃ (r : ℝ), 0 < r ∧
      Metric.closedBall (chartAt (Euc n) x.1 x.1) r ⊆ (chartAt (Euc n) x.1).target := fun x => by
    let e := chartAt (Euc n) x.1
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp e.open_target (e x.1)
      (e.map_source (mem_chart_source (Euc n) x.1))
    exact ⟨ε / 2, half_pos hε,
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hb⟩
  choose r hr_pos hr_sub using hball
  let O : K → Set M := fun x =>
    (chartAt (Euc n) x.1).source ∩
      (chartAt (Euc n) x.1) ⁻¹' Metric.ball (chartAt (Euc n) x.1 x.1) (r x)
  have hOo : ∀ x : K, IsOpen (O x) := fun x =>
    (chartAt (Euc n) x.1).isOpen_inter_preimage Metric.isOpen_ball
  let Cset : K → Set M := fun x =>
    (chartAt (Euc n) x.1).symm '' Metric.closedBall (chartAt (Euc n) x.1 x.1) (r x)
  have hO_sub_C : ∀ x : K, O x ⊆ Cset x := fun x y ⟨hys, hyb⟩ =>
    ⟨chartAt (Euc n) x.1 y, Metric.ball_subset_closedBall hyb,
      (chartAt (Euc n) x.1).left_inv hys⟩
  have hC_closed : ∀ x : K, IsClosed (Cset x) := fun x =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt (Euc n) x.1).continuousOn_symm.mono (hr_sub x))).isClosed
  have hKO : K ⊆ ⋃ x : K, O x := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_chart_source (Euc n) y,
      Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover O hOo hKO
  classical
  have hind : ∀ S : Finset K, HasColoredRefinement (n + 1) (K ∩ ⋃ x ∈ S, Cset x) := by
    intro S
    refine Finset.induction_on
      (motive := fun T => HasColoredRefinement (n + 1) (K ∩ ⋃ x ∈ T, Cset x)) S ?_ ?_
    · intro L _ _ _
      exact ⟨0, fun _ => Fin.elim0, fun _ => Fin.elim0,
        fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, fun _ j => Fin.elim0 j, by simp⟩
    · intro a S' _ ih
      have hsplit : (K ∩ ⋃ x ∈ insert a S', Cset x) =
          (K ∩ ⋃ x ∈ S', Cset x) ∪ (K ∩ Cset a) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert,
          Set.mem_union]
        exact ⟨fun ⟨hyK, x, hx, hyC⟩ => hx.elim (fun h => Or.inr ⟨hyK, h ▸ hyC⟩)
            (fun h => Or.inl ⟨hyK, x, h, hyC⟩),
          fun h => h.elim (fun ⟨hyK, x, hx, hyC⟩ => ⟨hyK, x, Or.inr hx, hyC⟩)
            (fun ⟨hyK, hyC⟩ => ⟨hyK, a, Or.inl rfl, hyC⟩)⟩
      rw [hsplit]
      have hcpt1 : IsCompact (K ∩ ⋃ x ∈ S', Cset x) := by
        refine hK.inter_right ?_
        exact S'.finite_toSet.isClosed_biUnion fun x _ => hC_closed x
      have hcpt2 : IsCompact (K ∩ Cset a) := hK.inter_right (hC_closed a)
      intro L U hUo hKU
      exact hasColoredRefinement_union hcpt1 ih
        (single_chart_coloredRefinement (chartAt (Euc n) a.1) (hr_sub a) hcpt2
          Set.inter_subset_right) U hUo hKU
  have hKeq : K ∩ (⋃ x ∈ F, Cset x) = K :=
    Set.inter_eq_left.mpr fun y hy => by
      have hm := hFcov hy; simp only [Set.mem_iUnion] at hm
      obtain ⟨x, hxF, hyO⟩ := hm
      exact Set.mem_biUnion hxF (hO_sub_C x hyO)
  intro L U hUo hKU; have hres := hind F U hUo (by rwa [hKeq]); rwa [hKeq] at hres

theorem equivariant_colored_cover {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (Euc n) M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M]
    (hG_cont : ∀ g : G, Continuous (fun y : M => g • y)) (g₀ : G)
    (U_loc : fixedSet (M := M) g₀ → Set M)
    (hUo : ∀ x, IsOpen (U_loc x)) (hxU : ∀ x, x.1 ∈ U_loc x)
    (_hUinv : ∀ x (c : Subgroup.zpowers g₀) {y : M}, y ∈ U_loc x → c.1 • y ∈ U_loc x) :
    ∃ (R : Fin 4 → Fin (n + 1) → Type)
      (V : ∀ a c, R a c → Set M) (pt : ∀ a c, R a c → fixedSet (M := M) g₀),
      (∀ a c r, IsOpen (V a c r)) ∧
      (∀ a c r (t : Subgroup.zpowers g₀) {y : M}, y ∈ V a c r → t.1 • y ∈ V a c r) ∧
      (∀ a c r, V a c r ⊆ U_loc (pt a c r)) ∧
      (∀ a c, Pairwise (fun r₁ r₂ => Disjoint (V a c r₁) (V a c r₂))) ∧
      (∀ a c, LocallyFinite (V a c)) ∧
      fixedSet (M := M) g₀ ⊆ ⋃ a, ⋃ c, ⋃ r, V a c r := by
  let C := Subgroup.zpowers g₀
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  let E : CompactExhaustion M := CompactExhaustion.choice M
  let Lset : ℕ → Set M := fun k =>
    match k with
    | 0 => ∅
    | k + 1 => ⋃ t : C, (fun y : M => t.1 • y) '' E k
  have hL_cpt : ∀ k, IsCompact (Lset k) := fun k => by
    cases k with
    | zero => exact isCompact_empty
    | succ k =>
      exact isCompact_iUnion fun t => (E.isCompact k).image (hG_cont t.1)
  have hL_inv : ∀ k (t : C) {y : M}, y ∈ Lset k → t.1 • y ∈ Lset k := fun k t {y} hy => by
    cases k with
    | zero => cases hy
    | succ k =>
      rcases Set.mem_iUnion.mp hy with ⟨t', z, hz, rfl⟩
      exact Set.mem_iUnion.mpr ⟨t * t', z, hz, by change (t.1 * t'.1) • z = _; rw [mul_smul]⟩
  have hL_int_inv : ∀ k (t : C) {y : M}, y ∈ interior (Lset k) → t.1 • y ∈ interior (Lset k) :=
    fun k t {y} hy => by
      have ho : IsOpen ((fun z : M => t⁻¹.1 • z) ⁻¹' interior (Lset k)) :=
        isOpen_interior.preimage (hG_cont t⁻¹.1)
      have hsub : (fun z : M => t⁻¹.1 • z) ⁻¹' interior (Lset k) ⊆ Lset k := fun z hz => by
        have := hL_inv k t (interior_subset hz)
        change t.1 • (t⁻¹.1 • z) ∈ Lset k at this
        rwa [← mul_smul,
          show t.1 * t⁻¹.1 = 1 by rw [Subgroup.coe_inv, mul_inv_cancel], one_smul] at this
      exact interior_maximal hsub ho (by
        change t⁻¹.1 • (t.1 • y) ∈ interior (Lset k)
        rwa [← mul_smul, show t⁻¹.1 * t.1 = 1 by rw [Subgroup.coe_inv, inv_mul_cancel], one_smul])
  have hL_step : ∀ k, Lset k ⊆ interior (Lset (k + 1)) := fun k => by
    cases k with
    | zero => exact Set.empty_subset _
    | succ k =>
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨t, z, hz, rfl⟩
      have hz' : z ∈ interior (E (k + 1)) := E.subset_interior_succ k hz
      have hsub : (fun w : M => t⁻¹.1 • w) ⁻¹' interior (E (k + 1)) ⊆ Lset (k + 2) :=
        fun w hw => Set.mem_iUnion.mpr ⟨t, t⁻¹.1 • w, interior_subset hw, by
          change t.1 • (t⁻¹.1 • w) = w
          rw [← mul_smul, Subgroup.coe_inv, mul_inv_cancel, one_smul]⟩
      exact interior_maximal hsub (isOpen_interior.preimage (hG_cont t⁻¹.1)) (by
        change t⁻¹.1 • (t.1 • z) ∈ interior (E (k + 1))
        rwa [← mul_smul, Subgroup.coe_inv, inv_mul_cancel, one_smul])
  have hL_mono : ∀ {a b : ℕ}, a ≤ b → Lset a ⊆ Lset b := by
    intro a b hab; induction hab with
    | refl => exact Set.Subset.rfl
    | @step b _ ih => exact ih.trans ((hL_step b).trans interior_subset)
  have hL_cov : ∀ y : M, ∃ k, y ∈ Lset k := fun y => by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (show y ∈ ⋃ k, E k by rw [E.iUnion_eq]; trivial)
    exact ⟨k + 1, Set.mem_iUnion.mpr ⟨1, y, hk, one_smul G y⟩⟩
  have hfix_closed : IsClosed (fixedSet (M := M) g₀) :=
    isClosed_eq (hG_cont g₀) continuous_id
  let K : ℕ → Set M := fun k =>
    (match k with
      | 0 => Lset 2
      | k + 1 => Lset (k + 3) \ interior (Lset (k + 2))) ∩ fixedSet (M := M) g₀
  let S : ℕ → Set M := fun k =>
    match k with
    | 0 => interior (Lset 3)
    | k + 1 => interior (Lset (k + 4)) \ Lset k
  have hK_cpt : ∀ k, IsCompact (K k) := fun k => by
    cases k with
    | zero => exact (hL_cpt 2).inter_right hfix_closed
    | succ k => exact ((hL_cpt (k + 3)).diff isOpen_interior).inter_right hfix_closed
  have hS_open : ∀ k, IsOpen (S k) := fun k => by
    cases k with
    | zero => exact isOpen_interior
    | succ k => exact isOpen_interior.sdiff (hL_cpt k).isClosed
  have hS_inv : ∀ k (t : C) {y : M}, y ∈ S k → t.1 • y ∈ S k := fun k t {y} hy => by
    cases k with
    | zero => exact hL_int_inv 3 t hy
    | succ k =>
      refine ⟨hL_int_inv (k + 4) t hy.1, fun hmem => hy.2 ?_⟩
      have := hL_inv k t⁻¹ hmem
      change t⁻¹.1 • (t.1 • y) ∈ Lset k at this
      rwa [← mul_smul, Subgroup.coe_inv, inv_mul_cancel, one_smul] at this
  have hK_sub_S : ∀ k, K k ⊆ S k := fun k y hy => by
    cases k with
    | zero => exact hL_step 2 hy.1
    | succ k =>
      refine ⟨hL_step (k + 3) hy.1.1, fun hk => hy.1.2 ?_⟩
      exact hL_step (k + 1) (hL_mono (Nat.le_succ k) hk)
  have hS_disj : ∀ (a : Fin 4) {q₁ q₂ : ℕ}, q₁ ≠ q₂ →
      Disjoint (S (4 * q₁ + a.1)) (S (4 * q₂ + a.1)) := by
    have hlt : ∀ {m₁ m₂ : ℕ}, m₁ + 4 ≤ m₂ → Disjoint (S m₁) (S m₂) := fun {m₁ m₂} hle => by
      obtain ⟨m₂', rfl⟩ : ∃ m₂', m₂ = m₂' + 1 := ⟨m₂ - 1, by omega⟩
      rw [Set.disjoint_left]; intro y hy1 hy2
      have hyL : y ∈ Lset (m₁ + 3) := by
        cases m₁ with
        | zero => exact interior_subset hy1
        | succ m₁' => exact interior_subset hy1.1
      exact hy2.2 (hL_mono (show m₁ + 3 ≤ m₂' by omega) hyL)
    intro a q₁ q₂ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt (by omega)
    · exact (hlt (by omega)).symm
  have hS_lf : ∀ y : M, ∃ O ∈ nhds y, ∃ N₀ : ℕ, ∀ k, N₀ ≤ k → Disjoint O (S k) := fun y => by
    obtain ⟨k₀, hk₀⟩ := hL_cov y
    refine ⟨interior (Lset (k₀ + 1)), isOpen_interior.mem_nhds (hL_step k₀ hk₀),
      k₀ + 2, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Set.disjoint_left]; intro z hz1 hz2
    exact hz2.2 (hL_mono (show k₀ + 1 ≤ k' by omega) (interior_subset hz1))
  have hK_cov : fixedSet (M := M) g₀ ⊆ ⋃ k, K k := fun y hy => by
    classical
    let kmin := Nat.find (hL_cov y)
    have hkmin : y ∈ Lset kmin := Nat.find_spec (hL_cov y)
    by_cases hle : kmin ≤ 2
    · exact Set.mem_iUnion.mpr ⟨0, hL_mono hle hkmin, hy⟩
    · have hprev : y ∉ Lset (kmin - 1) := Nat.find_min (hL_cov y) (by omega)
      refine Set.mem_iUnion.mpr ⟨kmin - 2, ?_⟩
      obtain ⟨j, hj⟩ : ∃ j, kmin - 2 = j + 1 := ⟨kmin - 3, by omega⟩
      rw [hj]
      refine ⟨⟨by rwa [show j + 3 = kmin by omega], fun hint => hprev ?_⟩, hy⟩
      rw [show kmin - 1 = j + 2 by omega]; exact interior_subset hint
  have hshell : ∀ k : ℕ, ∃ (m : ℕ) (Vk : Fin (n + 1) → Fin m → Set M)
      (ptk : Fin (n + 1) → Fin m → fixedSet (M := M) g₀),
      (∀ c j, IsOpen (Vk c j)) ∧
      (∀ c j (t : C) {y : M}, y ∈ Vk c j → t.1 • y ∈ Vk c j) ∧
      (∀ c j, Vk c j ⊆ U_loc (ptk c j) ∩ S k) ∧
      (∀ c, Pairwise (fun j₁ j₂ => Disjoint (Vk c j₁) (Vk c j₂))) ∧
      K k ⊆ ⋃ c, ⋃ j, Vk c j := fun k => by
    classical
    have hcov0 : K k ⊆ ⋃ x : fixedSet (M := M) g₀, (U_loc x ∩ S k) := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy.2⟩, hxU ⟨y, hy.2⟩, hK_sub_S k hy⟩
    obtain ⟨F, hFcov⟩ := (hK_cpt k).elim_finite_subcover
      (fun x => U_loc x ∩ S k) (fun x => (hUo x).inter (hS_open k)) hcov0
    let L := Fintype.card F
    let eF : Fin L ≃ F := (Fintype.equivFin F).symm
    let Ufin : Fin L → Set M := fun l => U_loc (eF l).1 ∩ S k
    have hKU : K k ⊆ ⋃ l, Ufin l := fun y hy => by
      have hm := hFcov hy; simp only [Set.mem_iUnion] at hm
      obtain ⟨x, hxF, hyx⟩ := hm
      refine Set.mem_iUnion.mpr ⟨eF.symm ⟨x, hxF⟩, ?_⟩
      dsimp only [Ufin]; rwa [eF.apply_symm_apply]
    obtain ⟨m, V₀, sel, hV₀o, hV₀sub, hV₀disj, hKV₀⟩ :=
      compact_coloredRefinement (n := n) (hK_cpt k) Ufin
        (fun l => (hUo (eF l).1).inter (hS_open k)) hKU
    let Vk : Fin (n + 1) → Fin m → Set M := fun c j =>
      ⋂ t : C, (fun y : M => t.1 • y) ⁻¹' V₀ c j
    have hVk_sub : ∀ c j, Vk c j ⊆ V₀ c j := fun c j y hy => by
      simpa using Set.mem_iInter.mp hy 1
    have hfix_pow : ∀ (t : C) {y : M}, y ∈ fixedSet (M := M) g₀ → t.1 • y = y := fun t {y} hy => by
      have hpf : ∀ r : ℕ, (g₀ ^ r) • y = y := by
        intro r; induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', mul_smul, ih]; exact hy
      rw [← zpowExp_spec g₀ t]; exact hpf _
    refine ⟨m, Vk, fun c j => (eF (sel c j)).1,
      fun c j => isOpen_iInter_of_finite fun t => (hV₀o c j).preimage (hG_cont t.1),
      fun c j t {y} hy => Set.mem_iInter.mpr fun t' => by
        change t'.1 • (t.1 • y) ∈ V₀ c j
        rw [← mul_smul]; exact Set.mem_iInter.mp hy (t' * t),
      fun c j => (hVk_sub c j).trans (hV₀sub c j),
      fun c j₁ j₂ hne => (hV₀disj c hne).mono (hVk_sub c j₁) (hVk_sub c j₂),
      fun y hy => ?_⟩
    rcases Set.mem_iUnion.mp (hKV₀ hy) with ⟨c, hxc⟩
    rcases Set.mem_iUnion.mp hxc with ⟨j, hxj⟩
    refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨j, Set.mem_iInter.mpr fun t => ?_⟩⟩
    change t.1 • y ∈ V₀ c j; rwa [hfix_pow t hy.2]
  choose mfn Vk ptk hVko hVkinv hVksub hVkdisj hKsub using hshell
  let R : Fin 4 → Fin (n + 1) → Type := fun a _ => Σ q : ℕ, Fin (mfn (4 * q + a.1))
  let V : ∀ a c, R a c → Set M := fun a c r => Vk (4 * r.1 + a.1) c r.2
  let pt : ∀ a c, R a c → fixedSet (M := M) g₀ := fun a c r => ptk (4 * r.1 + a.1) c r.2
  refine ⟨R, V, pt, fun a c r => hVko _ c r.2,
    fun a c r t {y} hy => hVkinv _ c r.2 t hy,
    fun a c r => (hVksub _ c r.2).trans Set.inter_subset_left, ?_, ?_, ?_⟩
  · intro a c ⟨q₁, j₁⟩ ⟨q₂, j₂⟩ hne
    by_cases hq : q₁ = q₂
    · subst hq
      exact hVkdisj (4 * q₁ + a.1) c (fun hj => hne (by subst hj; rfl))
    · exact (hS_disj a hq).mono
        ((hVksub _ c j₁).trans Set.inter_subset_right)
        ((hVksub _ c j₂).trans Set.inter_subset_right)
  · intro a c y
    obtain ⟨O, hOnhds, N₀, hOdisj⟩ := hS_lf y
    refine ⟨O, hOnhds, ?_⟩
    let Bset : Set (R a c) := {r | r.1 < N₀}
    have hBfin : Bset.Finite := by
      let fB : (Σ q : Fin N₀, Fin (mfn (4 * q.1 + a.1))) → R a c := fun s => ⟨s.1.1, s.2⟩
      refine (Set.finite_range fB).subset ?_
      rintro ⟨q, j⟩ (hq : q < N₀)
      exact ⟨⟨⟨q, hq⟩, j⟩, rfl⟩
    refine hBfin.subset fun ⟨q, j⟩ hne_inter => ?_
    change q < N₀; by_contra hge
    obtain ⟨z, hzV, hzO⟩ := hne_inter
    exact Set.disjoint_left.mp (hOdisj (4 * q + a.1) (by omega)) hzO (hVksub _ c j hzV).2
  · intro y hy
    rcases Set.mem_iUnion.mp (hK_cov hy) with ⟨k, hyk⟩
    rcases Set.mem_iUnion.mp (hKsub k hyk) with ⟨c, hyc⟩
    rcases Set.mem_iUnion.mp hyc with ⟨j, hyj⟩
    let a : Fin 4 := ⟨k % 4, Nat.mod_lt k (by omega)⟩
    let q : ℕ := k / 4
    have hkq : 4 * q + a.1 = k := Nat.div_add_mod k 4
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr
      ⟨⟨q, Fin.cast (congrArg mfn hkq.symm) j⟩, ?_⟩⟩⟩
    dsimp only [V]
    have haux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (j₁ : Fin (mfn k₁)),
        Vk k₂ c (Fin.cast (congrArg mfn hk) j₁) = Vk k₁ c j₁ := by
      rintro k₁ _ rfl j₁; rfl
    rw [haux k (4 * q + a.1) hkq.symm j]; exact hyj

/-! ### Section 5c: Invariant partitions of unity, plateau cutoffs, and global tuple realization -/

lemma avg_smooth_fn {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G)
    (C : Subgroup G) [Fintype C] (f : M → ℝ) (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f)
    {U : Set M} (hUinv : ∀ (t : C) {y : M}, y ∈ U → t.1 • y ∈ U)
    (hsupp : tsupport f ⊆ U) :
    let favg : M → ℝ := fun x => ((Fintype.card C : ℝ)⁻¹) * ∑ t : C, f (t.1 • x)
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ favg ∧
    (∀ (t : C) (x : M), favg (t.1 • x) = favg x) ∧
    tsupport favg ⊆ U := by
  intro favg
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ favg :=
    contMDiff_const.mul (ContMDiff.sum fun t _ => hf.comp (hG t.1))
  have hinv : ∀ (t : C) (x : M), favg (t.1 • x) = favg x := fun t x => by
    dsimp only [favg]; congr 1
    exact Fintype.sum_equiv (Equiv.mulRight t) _ (fun s => f (s.1 • x))
      fun s => by change f (s.1 • (t.1 • x)) = f ((s.1 * t.1) • x); rw [mul_smul]
  have hts : tsupport favg ⊆ U := by
    have hcl : IsClosed (⋃ t : C, (fun x : M => t.1 • x) ⁻¹' tsupport f) :=
      isClosed_iUnion_of_finite fun t => (isClosed_tsupport f).preimage (hG t.1).continuous
    have hsp : Function.support favg ⊆ ⋃ t : C, (fun x : M => t.1 • x) ⁻¹' tsupport f :=
      fun x hx => by
        by_contra hnot
        simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hnot
        have h0 : ∀ t : C, f (t.1 • x) = 0 := fun t =>
          image_eq_zero_of_notMem_tsupport (hnot t)
        exact hx (by simp [favg, h0])
    refine (closure_minimal hsp hcl).trans fun x hx => ?_
    rcases Set.mem_iUnion.mp hx with ⟨t, hxt⟩
    have hu : t.1 • x ∈ U := hsupp hxt
    have := hUinv t⁻¹ hu
    change t⁻¹.1 • (t.1 • x) ∈ U at this
    rwa [← mul_smul, Subgroup.coe_inv, inv_mul_cancel, one_smul] at this
  exact ⟨hsm, hinv, hts⟩

lemma exists_inv_plateau_cutoff {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G)
    (C : Subgroup G) [Fintype C] {K U : Set M}
    (hKc : IsClosed K) (hUo : IsOpen U) (hKU : K ⊆ U)
    (hKinv : ∀ (t : C) {y : M}, y ∈ K → t.1 • y ∈ K)
    (hUinv : ∀ (t : C) {y : M}, y ∈ U → t.1 • y ∈ U) :
    ∃ (χ : M → ℝ) (W : Set M),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ ∧
      (∀ (t : C) (x : M), χ (t.1 • x) = χ x) ∧
      tsupport χ ⊆ U ∧
      IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ (∀ x ∈ W, χ x = 1) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  have : SigmaCompactSpace M := inferInstance
  let cov : Bool → Set M := fun b => if b then U else Kᶜ
  have hcovo : ∀ b, IsOpen (cov b) := fun b => by
    cases b
    · exact hKc.isOpen_compl
    · exact hUo
  have hcovu : (Set.univ : Set M) ⊆ ⋃ b, cov b := fun x _ => by
    by_cases hx : x ∈ K
    · exact Set.mem_iUnion.mpr ⟨true, hKU hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  obtain ⟨pou, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    cov hcovo hcovu
  have htrue_sub : tsupport (pou true) ⊆ U := hsub true
  have hfalse_sub : tsupport (pou false) ⊆ Kᶜ := hsub false
  obtain ⟨hsm, hinv, hts⟩ := avg_smooth_fn hG C (pou true) (pou true).contMDiff hUinv htrue_sub
  let χ : M → ℝ := fun x => ((Fintype.card C : ℝ)⁻¹) * ∑ t : C, pou true (t.1 • x)
  let W : Set M := U ∩ ⋂ t : C, (fun x : M => t.1 • x) ⁻¹' (tsupport (pou false))ᶜ
  have hWo : IsOpen W := hUo.inter (isOpen_iInter_of_finite fun t =>
    (isClosed_tsupport _).isOpen_compl.preimage (hG t.1).continuous)
  have hKW : K ⊆ W := fun x hx => ⟨hKU hx, Set.mem_iInter.mpr fun t =>
    fun hmem => hfalse_sub hmem (hKinv t hx)⟩
  have hχ1 : ∀ x ∈ W, χ x = 1 := fun x hx => by
    have hcard : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hone : ∀ t : C, pou true (t.1 • x) = 1 := fun t => by
      have hf0 : pou false (t.1 • x) = 0 :=
        image_eq_zero_of_notMem_tsupport (Set.mem_iInter.mp hx.2 t)
      have hsum := pou.sum_eq_one (Set.mem_univ (t.1 • x))
      rw [finsum_eq_sum_of_fintype, Fintype.sum_bool, hf0, add_zero] at hsum
      exact hsum
    dsimp only [χ]; simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, inv_mul_cancel₀ hcard]
  exact ⟨χ, W, hsm, hinv, hts, hWo, hKW, Set.inter_subset_left, hχ1⟩

lemma glue_disjoint_inv_functions {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [MulAction G M] (C : Subgroup G)
    {R : Type} (V : R → Set M) (hVo : ∀ r, IsOpen (V r))
    (_hVinv : ∀ r (t : C) {y : M}, y ∈ V r → t.1 • y ∈ V r)
    (hVlf : LocallyFinite V)
    (w : R → M → ℝ) (hw : ∀ r, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (w r))
    (hwinv : ∀ r (t : C) (x : M), w r (t.1 • x) = w r x)
    (hwsupp : ∀ r, tsupport (w r) ⊆ V r)
    (f : R → M → ℂ) (hf : ∀ r, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (f r) (V r))
    (hfinv : ∀ r (t : C) {x : M}, x ∈ V r → f r (t.1 • x) = f r x) :
    let Fglob : M → ℂ := fun x => ∑ᶠ r, (w r x : ℂ) * f r x
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ Fglob ∧
    (∀ (t : C) (x : M), Fglob (t.1 • x) = Fglob x) := by
  intro Fglob
  let term : R → M → ℂ := fun r x => (w r x : ℂ) * f r x
  have hterm_sm : ∀ r, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (term r) := fun r x => by
    by_cases hx : x ∈ V r
    · have hwC : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun y => (w r y : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.contMDiff.comp (hw r)).contMDiffAt
      have hfC : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (f r) x :=
        (hf r).contMDiffAt ((hVo r).mem_nhds hx)
      exact ((contDiff_mul : ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2)).contMDiff.contMDiffAt).comp
        x (hwC.prodMk_space hfC)
    · have hxnot : x ∉ tsupport (w r) := fun hm => hx (hwsupp r hm)
      have hev : term r =ᶠ[nhds x] (fun _ => (0 : ℂ)) :=
        Filter.eventually_of_mem ((isClosed_tsupport (w r)).isOpen_compl.mem_nhds hxnot)
          fun y hy => by
            dsimp only [term]
            rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hterm_supp : ∀ r, Function.support (term r) ⊆ V r := fun r x hx =>
    hwsupp r (subset_tsupport _ fun hw0 => hx (by simp [term, hw0]))
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ Fglob := fun x => by
    obtain ⟨O, hOnhds, hOfin⟩ := hVlf x
    let S : Finset R := hOfin.toFinset
    have hev : Fglob =ᶠ[nhds x] (fun y => ∑ r ∈ S, term r y) :=
      Filter.eventually_of_mem hOnhds fun y hy => by
        dsimp only [Fglob]
        refine finsum_eq_sum_of_support_subset _ fun r hr => ?_
        exact hOfin.mem_toFinset.mpr ⟨y, hterm_supp r hr, hy⟩
    exact (ContMDiffAt.sum fun r _ => (hterm_sm r).contMDiffAt).congr_of_eventuallyEq hev
  have hinv : ∀ (t : C) (x : M), Fglob (t.1 • x) = Fglob x := fun t x => by
    have ht_eq : ∀ r, term r (t.1 • x) = term r x := fun r => by
      dsimp only [term]; rw [hwinv r t x]
      by_cases hx : x ∈ V r
      · rw [hfinv r t hx]
      · have hw0 : w r x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hm => hx (hwsupp r hm))
        simp [hw0]
    dsimp only [Fglob]; exact finsum_congr ht_eq
  exact ⟨hsm, hinv⟩

theorem global_exact_even_decomp {n m : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G)
    (g₀ : G) (η : FixedDiffForm n M g₀ (2 * m + 1))
    (φ : FixedDiffForm n M g₀ (2 * (m + 1)))
    (hd : IsFixedExtDeriv n η φ) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → PairTuple n M (m + 1)),
      (∀ i, (T i).IsInv (Subgroup.zpowers g₀)) ∧
      (∀ (x : fixedSet (M := M) g₀) (v : Fin (2 * (m + 1)) → fixedTangent n g₀ x),
        (∑ i : ι, (tupleWedge (T i).beta).toFun x.1 (fun a => (v a).1)) = φ.toFun x v) := by
  classical
  let C := Subgroup.zpowers g₀
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc n) M
  have : SigmaCompactSpace M := inferInstance
  choose U_loc coeff_loc y_loc hUo hxU hUinv hcoeff_sm hcoeff_inv hy_sm hy_inv hdecomp using
    fun x : fixedSet (M := M) g₀ => local_inv_form_decomp hG g₀ η x
  obtain ⟨R, V, pt, hVo, hVinv, hVsub, hVdisj, hVlf, hVcov⟩ :=
    equivariant_colored_cover (n := n) (fun g => (hG g).continuous) g₀ U_loc hUo hxU hUinv
  let AllIdx := Σ a : Fin 4, Σ c : Fin (n + 1), R a c
  let Vall : AllIdx → Set M := fun s => V s.1 s.2.1 s.2.2
  have hfix_closed : IsClosed (fixedSet (M := M) g₀) :=
    isClosed_eq (hG g₀).continuous continuous_id
  have hfix_cov : fixedSet (M := M) g₀ ⊆ ⋃ s : AllIdx, Vall s := fun y hy => by
    rcases Set.mem_iUnion.mp (hVcov hy) with ⟨a, h1⟩
    rcases Set.mem_iUnion.mp h1 with ⟨c, h2⟩
    rcases Set.mem_iUnion.mp h2 with ⟨r, h3⟩
    exact Set.mem_iUnion.mpr ⟨⟨a, c, r⟩, h3⟩
  obtain ⟨pou, hpou_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) hfix_closed
    Vall (fun s => hVo s.1 s.2.1 s.2.2) hfix_cov
  let ρ : ∀ a c, R a c → M → ℝ := fun a c r x =>
    ((Fintype.card C : ℝ)⁻¹) * ∑ t : C, pou ⟨a, c, r⟩ (t.1 • x)
  have hρ_props : ∀ a c (r : R a c),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (ρ a c r) ∧
      (∀ (t : C) (x : M), ρ a c r (t.1 • x) = ρ a c r x) ∧
      tsupport (ρ a c r) ⊆ V a c r := fun a c r =>
    avg_smooth_fn hG C (pou ⟨a, c, r⟩) (pou ⟨a, c, r⟩).contMDiff
      (fun t {y} hy => hVinv a c r t hy) (hpou_sub ⟨a, c, r⟩)
  have hρ_ts_inv : ∀ a c (r : R a c) (t : C) {y : M},
      y ∈ tsupport (ρ a c r) → t.1 • y ∈ tsupport (ρ a c r) := fun a c r t {y} hy => by
    have hsp : Function.support (ρ a c r) =
        (fun z : M => t.1 • z) ⁻¹' Function.support (ρ a c r) := by
      ext z; simp only [Set.mem_preimage, Function.mem_support, (hρ_props a c r).2.1 t z]
    have hmem : y ∈ (fun z : M => t.1 • z) ⁻¹' tsupport (ρ a c r) :=
      closure_minimal (hsp ▸ fun _ hz => Set.preimage_mono (subset_tsupport _) hz)
        ((isClosed_tsupport _).preimage (hG t.1).continuous) hy
    exact hmem
  have hplat : ∀ a c (r : R a c), ∃ (χ : M → ℝ) (W : Set M),
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ χ ∧
      (∀ (t : C) (x : M), χ (t.1 • x) = χ x) ∧
      tsupport χ ⊆ V a c r ∧
      IsOpen W ∧ tsupport (ρ a c r) ⊆ W ∧ W ⊆ V a c r ∧ (∀ x ∈ W, χ x = 1) :=
    fun a c r => exists_inv_plateau_cutoff hG C (isClosed_tsupport _) (hVo a c r)
      (hρ_props a c r).2.2 (hρ_ts_inv a c r) (fun t {y} hy => hVinv a c r t hy)
  choose χ W hχ_sm hχ_inv hχ_supp hWo hρW hWV hχ1 using hplat
  let k := 2 * m + 1
  let Fglob : Fin 4 → Fin (n + 1) → StrictMonoIdx k n → M → ℂ := fun a c I x =>
    ∑ᶠ r : R a c, (ρ a c r x : ℂ) * coeff_loc (pt a c r) I x
  have hF_props : ∀ a c I,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Fglob a c I) ∧
      (∀ (t : C) (x : M), Fglob a c I (t.1 • x) = Fglob a c I x) := fun a c I =>
    glue_disjoint_inv_functions C (V a c) (hVo a c)
      (fun r t {y} hy => hVinv a c r t hy) (hVlf a c)
      (ρ a c) (fun r => (hρ_props a c r).1) (fun r => (hρ_props a c r).2.1)
      (fun r => (hρ_props a c r).2.2)
      (fun r => coeff_loc (pt a c r) I)
      (fun r => (hcoeff_sm (pt a c r) I).mono (hVsub a c r))
      (fun r t {_} hx => hcoeff_inv (pt a c r) I t (hVsub a c r hx))
  let Gglob : Fin 4 → Fin (n + 1) → Fin n → M → ℂ := fun a c b x =>
    ∑ᶠ r : R a c, (χ a c r x : ℂ) * y_loc (pt a c r) b x
  have hG_props : ∀ a c b,
      ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Gglob a c b) ∧
      (∀ (t : C) (x : M), Gglob a c b (t.1 • x) = Gglob a c b x) := fun a c b =>
    glue_disjoint_inv_functions C (V a c) (hVo a c)
      (fun r t {y} hy => hVinv a c r t hy) (hVlf a c)
      (χ a c) (hχ_sm a c) (hχ_inv a c) (hχ_supp a c)
      (fun r => y_loc (pt a c r) b)
      (fun r => (hy_sm (pt a c r) b).mono (hVsub a c r))
      (fun r t {_} hx => hy_inv (pt a c r) b t (hVsub a c r hx))
  have hG_plateau : ∀ a c (r : R a c) (b : Fin n) {y : M},
      y ∈ tsupport (ρ a c r) → Gglob a c b =ᶠ[nhds y] y_loc (pt a c r) b :=
    fun a c r b {y} hy =>
      Filter.eventually_of_mem ((hWo a c r).mem_nhds (hρW a c r hy)) fun z hz => by
        dsimp only [Gglob]
        rw [finsum_eq_single _ r]
        · rw [hχ1 a c r z hz, Complex.ofReal_one, one_mul]
        · intro r' hne
          have hnot : z ∉ tsupport (χ a c r') := fun hm =>
            Set.disjoint_left.mp (hVdisj a c hne) (hχ_supp a c r' hm) (hWV a c r hz)
          rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
  let ι : Type := Fin 4 × Fin (n + 1) × StrictMonoIdx k n
  let Hterm : ι → DiffForm n M k := fun i =>
    funcSmulForm (Fglob i.1 i.2.1 i.2.2) (hF_props i.1 i.2.1 i.2.2).1
      (oneFormTupleWedge (fun j =>
        dFunc (Gglob i.1 i.2.1 (i.2.2.1 j)) (hG_props i.1 i.2.1 (i.2.2.1 j)).1))
  let H : DiffForm n M k := ∑ i : ι, Hterm i
  have hρ_sum_one : ∀ x : fixedSet (M := M) g₀,
      (∑ a : Fin 4, ∑ c : Fin (n + 1), ∑ᶠ r : R a c, ρ a c r x.1) = 1 := fun x => by
    have hfix_t : ∀ t : C, t.1 • x.1 = x.1 := fun t => by
      have hpf : ∀ q : ℕ, (g₀ ^ q) • x.1 = x.1 := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [pow_succ', mul_smul, ih, x.2]
      rw [← zpowExp_spec g₀ t]; exact hpf _
    have hcard : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hρ_eq : ∀ a c (r : R a c), ρ a c r x.1 = pou ⟨a, c, r⟩ x.1 := fun a c r => by
      dsimp only [ρ]; simp only [hfix_t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    simp_rw [hρ_eq]
    have htot := pou.sum_eq_one x.2
    obtain ⟨S, hS⟩ : ∃ S : Finset AllIdx,
        Function.support (fun s : AllIdx => pou s x.1) ⊆ (S : Set AllIdx) := by
      have hfin := pou.locallyFinite.point_finite x.1
      exact ⟨hfin.toFinset, fun s hs => hfin.mem_toFinset.mpr hs⟩
    rw [finsum_eq_sum_of_support_subset _ hS] at htot
    have hpart : ∀ a c, (∑ᶠ r : R a c, pou ⟨a, c, r⟩ x.1) =
        ∑ s ∈ S.filter (fun s => s.1 = a ∧ s.2.1 = c), pou s x.1 := fun a c => by
      obtain ⟨Sr, hSr⟩ : ∃ Sr : Finset (R a c),
          Function.support (fun r : R a c => pou ⟨a, c, r⟩ x.1) ⊆ (Sr : Set (R a c)) := by
        obtain ⟨O, hO, hOfin⟩ := hVlf a c x.1
        refine ⟨hOfin.toFinset, fun r hr => hOfin.mem_toFinset.mpr
          ⟨x.1, hpou_sub ⟨a, c, r⟩ (subset_tsupport _ hr), mem_of_mem_nhds hO⟩⟩
      rw [finsum_eq_sum_of_support_subset _ hSr]
      symm
      refine Finset.sum_bij_ne_zero (fun s hs _ => by
          have hac := (Finset.mem_filter.mp hs).2
          exact hac.1 ▸ hac.2 ▸ s.2.2)
        (fun s hs hne => by
          rcases s with ⟨a', c', r'⟩
          rcases (Finset.mem_filter.mp hs).2 with ⟨rfl, rfl⟩
          exact hSr hne)
        (fun s₁ hs₁ _ s₂ hs₂ _ heq => by
          have haux : ∀ (a₁ a₂ : Fin 4) (c₁ c₂ : Fin (n + 1))
              (r₁ : R a₁ c₁) (r₂ : R a₂ c₂)
              (ha₁ : a₁ = a) (hc₁ : c₁ = c) (ha₂ : a₂ = a) (hc₂ : c₂ = c),
              (ha₁ ▸ hc₁ ▸ r₁ : R a c) = (ha₂ ▸ hc₂ ▸ r₂ : R a c) →
              (⟨a₁, c₁, r₁⟩ : AllIdx) = ⟨a₂, c₂, r₂⟩ := by
            rintro _ a₀ _ c₀ r₁ r₂ rfl rfl rfl rfl rfl; rfl
          exact haux s₁.1 s₂.1 s₁.2.1 s₂.2.1 s₁.2.2 s₂.2.2
            (Finset.mem_filter.mp hs₁).2.1 (Finset.mem_filter.mp hs₁).2.2
            (Finset.mem_filter.mp hs₂).2.1 (Finset.mem_filter.mp hs₂).2.2 heq)
        (fun r _ hne => ⟨⟨a, c, r⟩,
          Finset.mem_filter.mpr ⟨hS hne, rfl, rfl⟩, hne, rfl⟩)
        (fun s hs _ => by
          rcases s with ⟨a', c', r'⟩
          rcases (Finset.mem_filter.mp hs).2 with ⟨rfl, rfl⟩; rfl)
    simp_rw [hpart]
    rw [← htot]
    have hsum_ac : (∑ a : Fin 4, ∑ c : Fin (n + 1),
        ∑ s ∈ S.filter (fun s => s.1 = a ∧ s.2.1 = c), pou s x.1) =
        ∑ p : Fin 4 × Fin (n + 1),
          ∑ s ∈ S.filter (fun s => (s.1, s.2.1) = p), pou s x.1 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr (by ext s; simp [Prod.ext_iff]) fun _ _ => rfl
    rw [hsum_ac, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  have hH_eq : ∀ (x : fixedSet (M := M) g₀) (v : Fin k → fixedTangent n g₀ x),
      H.toFun x.1 (fun j => (v j).1) = η.toFun x v := fun x v => by
    dsimp only [H]; rw [sum_toFun_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hac : ∀ (a : Fin 4) (c : Fin (n + 1)),
        (∑ I : StrictMonoIdx k n, (Hterm (a, c, I)).toFun x.1 (fun j => (v j).1)) =
        (((∑ᶠ r : R a c, ρ a c r x.1) : ℝ) : ℂ) * η.toFun x v := fun a c => by
      have hr_single : ∃ r₀ : Option (R a c),
          ∀ r : R a c, r₀ ≠ some r → ρ a c r x.1 = 0 := by
        by_cases hex : ∃ r : R a c, ρ a c r x.1 ≠ 0
        · rcases hex with ⟨r₀, hr₀⟩
          refine ⟨some r₀, fun r hne => ?_⟩
          have hrne : r₀ ≠ r := fun he => hne (congrArg some he)
          by_contra hnz
          exact Set.disjoint_left.mp (hVdisj a c hrne)
            ((hρ_props a c r₀).2.2 (subset_tsupport _ hr₀))
            ((hρ_props a c r).2.2 (subset_tsupport _ hnz))
        · push Not at hex; exact ⟨none, fun r _ => hex r⟩
      rcases hr_single with ⟨none | r₀, hr₀⟩
      · have h0 : ∀ r : R a c, ρ a c r x.1 = 0 := fun r => hr₀ r nofun
        have hF0 : ∀ I, Fglob a c I x.1 = 0 := fun I => by simp [Fglob, h0]
        have hterm0 : ∀ I, (Hterm (a, c, I)).toFun x.1 (fun j => (v j).1) = 0 := fun I => by
          change Fglob a c I x.1 * _ = 0; rw [hF0 I, zero_mul]
        simp [hterm0, h0]
      · have hother : ∀ r : R a c, r ≠ r₀ → ρ a c r x.1 = 0 :=
          fun r hne => hr₀ r (fun h => hne (Option.some.inj h).symm)
        have hF_r₀ : ∀ I, Fglob a c I x.1 =
            (ρ a c r₀ x.1 : ℂ) * coeff_loc (pt a c r₀) I x.1 := fun I =>
          finsum_eq_single _ r₀ fun r hne => by rw [hother r hne, Complex.ofReal_zero, zero_mul]
        have hρ_r₀ : (∑ᶠ r : R a c, ρ a c r x.1) = ρ a c r₀ x.1 :=
          finsum_eq_single _ r₀ hother
        rw [hρ_r₀]
        have hht : ∀ I, (Hterm (a, c, I)).toFun x.1 (fun j => (v j).1) =
            (ρ a c r₀ x.1 : ℂ) * (coeff_loc (pt a c r₀) I x.1 *
              (oneFormTupleWedge (fun j =>
                dFunc (Gglob a c (I.1 j)) (hG_props a c (I.1 j)).1)).toFun x.1
                (fun j => (v j).1)) := fun I => by
          change Fglob a c I x.1 * (oneFormTupleWedge (fun j =>
            dFunc (Gglob a c (I.1 j)) (hG_props a c (I.1 j)).1)).toFun x.1
            (fun j => (v j).1) = _
          rw [hF_r₀ I, mul_assoc]
        let gI : StrictMonoIdx k n → ℂ := fun I =>
          coeff_loc (pt a c r₀) I x.1 *
            (oneFormTupleWedge (fun j =>
              dFunc (Gglob a c (I.1 j)) (hG_props a c (I.1 j)).1)).toFun x.1
              (fun j => (v j).1)
        have hsum_ht : (∑ I : StrictMonoIdx k n,
            (Hterm (a, c, I)).toFun x.1 (fun j => (v j).1)) =
            (ρ a c r₀ x.1 : ℂ) * ∑ I : StrictMonoIdx k n, gI I :=
          (Finset.sum_congr rfl fun I _ => hht I).trans
            (Finset.mul_sum Finset.univ gI (ρ a c r₀ x.1 : ℂ)).symm
        refine hsum_ht.trans ?_
        by_cases hnz : ρ a c r₀ x.1 = 0
        · rw [hnz, Complex.ofReal_zero, zero_mul, zero_mul]
        · have hxts : x.1 ∈ tsupport (ρ a c r₀) := subset_tsupport _ hnz
          have hxUl : x.1 ∈ U_loc (pt a c r₀) := hVsub a c r₀ ((hρ_props a c r₀).2.2 hxts)
          exact congrArg ((ρ a c r₀ x.1 : ℂ) * ·)
            (hdecomp (pt a c r₀) x hxUl v (Gglob a c) (fun b => (hG_props a c b).1)
              (fun b => hG_plateau a c r₀ b hxts)).symm
    simp_rw [hac, ← Finset.sum_mul]
    have hcast : (∑ a : Fin 4, ∑ c : Fin (n + 1), (((∑ᶠ r : R a c, ρ a c r x.1) : ℝ) : ℂ)) =
        (((∑ a : Fin 4, ∑ c : Fin (n + 1), ∑ᶠ r : R a c, ρ a c r x.1) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hρ_sum_one x, Complex.ofReal_one, one_mul]
  let T : ι → PairTuple n M (m + 1) := fun i =>
    mkOddPairTuple (Fglob i.1 i.2.1 i.2.2) (hF_props i.1 i.2.1 i.2.2).1
      (fun j => Gglob i.1 i.2.1 (i.2.2.1 j)) (fun j => (hG_props i.1 i.2.1 (i.2.2.1 j)).1)
  refine ⟨ι, inferInstance, T, fun i => mkOddPairTuple_isInv C _ _ _ _
    (hF_props i.1 i.2.1 i.2.2).2 (fun t j x => (hG_props i.1 i.2.1 (i.2.2.1 j)).2 t x),
    fun x v => ?_⟩
  have hφH : φ.toFun x v = (extDeriv H).toFun x.1 (fun j => (v j).1) :=
    (hd x Set.univ isOpen_univ (Set.mem_univ x.1) H.toFun
      (fun y _ => (H.smooth y).mono Set.inter_subset_left)
      (fun y _ w => (hH_eq y w).symm) v).trans (extDeriv_apply H x.1 _).symm
  rw [hφH]
  dsimp only [H]; rw [extDeriv_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (extDeriv_funcSmul_oneFormTupleWedge (Fglob i.1 i.2.1 i.2.2) (hF_props i.1 i.2.1 i.2.2).1
      (fun j => Gglob i.1 i.2.1 (i.2.2.1 j))
      (fun j => (hG_props i.1 i.2.1 (i.2.2.1 j)).1) x.1 (fun a => (v a).1)).symm

/-! ### Section 5d: Downward degree induction and proof of the Equivariant Venice Lemma -/

theorem equivariant_venice_downward {n : ℕ} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    {G : Type v} [Group G] [Fintype G] [MulAction G M] (hG : IsSmoothAction n M G) :
    ∀ (P : ℕ) (φ : DelocEvenForm n M G),
      IsExactDelocEvenForm n φ →
      (∀ (g : G) (q : ℕ), P < q →
        ∀ (x : fixedSet (M := M) g) (v : Fin (2 * q) → fixedTangent n g x),
          (φ.comp g q).toFun x v = 0) →
      ∃ E : InvConnPkg n M G,
        ∀ (g : G) (p : ℕ) (x : fixedSet (M := M) g)
          (v : Fin (2 * p) → fixedTangent n g x),
          equivariantChernCharVal n E.ρ E.A g p x v -
            equivariantChernCharVal n E.ρ (trivialConnForm n M E.r) g p x v =
          (φ.comp g p).toFun x v
  | 0, φ, ⟨hφ0, _⟩, hhi => by
    refine ⟨zeroConnPkg n M G, fun g p x v => ?_⟩
    cases p with
    | zero =>
      rw [chern_sub_trivial_zero (zeroConnPkg n M G).ρ (zeroConnPkg n M G).A, hφ0 g x v]
    | succ m =>
      rw [zeroConnPkg_chern, chern_trivial_succ, sub_zero,
        hhi g (m + 1) (Nat.succ_pos m) x v]
  | P + 1, φ, ⟨hφ0, η, hηd⟩, hhi => by
    have hloc : ∀ g₀ : G, ∃ (ι : Type) (_ : Fintype ι) (T : ι → PairTuple n M (P + 1)),
        (∀ i, (T i).IsInv (Subgroup.zpowers g₀)) ∧
        (∀ (x : fixedSet (M := M) g₀) (v : Fin (2 * (P + 1)) → fixedTangent n g₀ x),
          (∑ i : ι, (tupleWedge (T i).beta).toFun x.1 (fun a => (v a).1)) =
            (φ.comp g₀ (P + 1)).toFun x v) :=
      fun g₀ => global_exact_even_decomp hG g₀ (η.comp g₀ P) (φ.comp g₀ (P + 1)) (hηd g₀ P)
    obtain ⟨E₁, hE₁_gt, hE₁_eq⟩ := realize_single_degree hG (Nat.succ_pos P)
      (fun g => φ.comp g (P + 1)) (φ.equivariant (P + 1)) hloc
    let chFix : ∀ (g : G) (p : ℕ), FixedDiffForm n M g (2 * p) := fun g p =>
      restrictToFixed g (chernGlobalForm (E₁.ρ g).1 E₁.A p)
    let csFix : ∀ (g : G) (m : ℕ), FixedDiffForm n M g (2 * m + 1) := fun g m =>
      restrictToFixed g (csGlobalForm (E₁.ρ g).1 E₁.A m)
    let φ' : DelocEvenForm n M G :=
      { comp := fun g p =>
          match p with
          | 0 => φ.comp g 0
          | m + 1 => fixedDiffFormSub (φ.comp g (m + 1)) (chFix g (m + 1))
        equivariant := fun p => by
          cases p with
          | zero => exact φ.equivariant 0
          | succ m =>
            exact isDelocalizedInvariant_sub (φ.equivariant (m + 1))
              (chernGlobalForm_delocInvariant hG E₁.inv (m + 1)) }
    let η' : DelocOddForm n M G :=
      { comp := fun g m => fixedDiffFormSub (η.comp g m) (csFix g m)
        equivariant := fun m =>
          isDelocalizedInvariant_sub (η.equivariant m)
            (csGlobalForm_delocInvariant hG E₁.inv m) }
    have hcs_d : ∀ (g : G) (m : ℕ), IsFixedExtDeriv n (csFix g m) (chFix g (m + 1)) :=
      fun g m => by
        intro x U hU hxU α hα hext v
        have h1 := isFixedExtDeriv_restrictToFixed hG g
          (csGlobalForm (E₁.ρ g).1 E₁.A m) x U hU hxU α hα hext v
        rw [← h1]
        exact (chernGlobalForm_apply E₁.ρ E₁.A g (m + 1) x v).trans
          (extDeriv_csGlobalForm_eq_chern hG E₁.inv g m x v).symm
    have hφ'_exact : IsExactDelocEvenForm n φ' :=
      ⟨hφ0, η', fun g m => isFixedExtDeriv_sub (hηd g m) (hcs_d g m)⟩
    have hφ'_hi : ∀ (g : G) (q : ℕ), P < q →
        ∀ (x : fixedSet (M := M) g) (v : Fin (2 * q) → fixedTangent n g x),
          (φ'.comp g q).toFun x v = 0 := fun g q hq x v => by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      change (φ.comp g (m + 1)).toFun x v - (chFix g (m + 1)).toFun x v = 0
      rw [chernGlobalForm_apply]
      by_cases heq : m = P
      · subst heq; rw [hE₁_eq g x v, sub_self]
      · have hgt : P + 1 < m + 1 := by omega
        rw [hhi g (m + 1) hgt x v, hE₁_gt g (m + 1) hgt x v, sub_zero]
    obtain ⟨E₂, hE₂⟩ := equivariant_venice_downward hG P φ' hφ'_exact hφ'_hi
    refine ⟨directSumPkg E₁ E₂, fun g p x v => ?_⟩
    cases p with
    | zero =>
      rw [chern_sub_trivial_zero (directSumPkg E₁ E₂).ρ (directSumPkg E₁ E₂).A, hφ0 g x v]
    | succ m =>
      rw [directSumPkg_chern, chern_trivial_succ, sub_zero]
      have h2 := hE₂ g (m + 1) x v
      rw [chern_trivial_succ, sub_zero] at h2
      change equivariantChernCharVal n E₂.ρ E₂.A g (m + 1) x v =
        (φ.comp g (m + 1)).toFun x v - (chFix g (m + 1)).toFun x v at h2
      rw [chernGlobalForm_apply] at h2
      rw [h2]; ring

end OstrandAndMainTheorem

end OMA_mo_343952_Proof

theorem OMA.solution : type_of% @OMA.S_mo_343952.main := by
  intro n M _ _ _ _ _ G _ _ _ hG φ hφ
  obtain ⟨E, hE⟩ := OMA_mo_343952_Proof.equivariant_venice_downward hG (n / 2) φ hφ
    (fun g q hq x v => by
      have h0 := OMA_mo_343952_Proof.fixedAltMap_eq_zero_of_gt
        (show n < 2 * q by omega) g x ((φ.comp g q).toFun x)
      rw [h0]; rfl)
  exact ⟨E.r, E.ρ, E.A, E.inv, hE⟩
