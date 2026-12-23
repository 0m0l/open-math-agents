import OMAStatements.S_mo_297880
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

open OMA.S_mo_297880 Polynomial

namespace PencilProof

variable {K : Type} {k n d : ℕ}

private lemma pluckerLinear (K : Type) [CommRing K] (k n : ℕ) (hk : 0 < k)
    (A : Fin (k + 1) × Fin n → K) (s t : K) :
    pluckerCoord k n A (s • frameV0 k n hk A + t • frameV1 k n A) =
      s • pluckerCoord0 k n hk A + t • pluckerCoord1 k n A := by
  funext I
  let l : Fin k := ⟨k - 1, by omega⟩
  let M := (flagPlaneMatrix k n A 0).submatrix id I
  have row (v : Fin n → K) : pluckerCoord k n A v I =
      (M.updateRow l (fun j => v (I j))).det := by
    unfold pluckerCoord
    congr 1
    ext i j
    rw [Matrix.updateRow_apply]
    by_cases h : i = l
    · subst i
      simp [flagPlaneMatrix, l]
    · have hi : i.val < k - 1 := by
        by_contra hn
        exact h (Fin.ext (by dsimp [l]; omega))
      simp [M, flagPlaneMatrix, h, hi]
  simp only [Pi.add_apply, Pi.smul_apply, pluckerCoord0, pluckerCoord1, row]
  change (M.updateRow l (s • (fun j => frameV0 k n hk A (I j)) +
    t • (fun j => frameV1 k n A (I j)))).det = _
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul] <;> rfl

section
variable [Field K] {σ : Type}

private lemma powerBounds (a b : K) (m : ℕ) :
    ((C a * X + C b) ^ m).natDegree ≤ m ∧ ((C a * X + C b) ^ m).coeff m = a ^ m := by
  have h : (C a * X + C b).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add ih.1 h), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le ih.1 h, ih.2]
    simp

private lemma prodBounds (x y : σ → K) (μ : σ →₀ ℕ) (s : Finset σ) :
    (∏ i ∈ s, (C (x i) * X + C (y i)) ^ μ i).natDegree ≤ ∑ i ∈ s, μ i ∧
    (∏ i ∈ s, (C (x i) * X + C (y i)) ^ μ i).coeff (∑ i ∈ s, μ i) =
      ∏ i ∈ s, x i ^ μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    obtain ⟨h, e⟩ := powerBounds (x a) (y a) (μ a)
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add h ih.1), by
      rw [coeff_mul_add_eq_of_natDegree_le h ih.1, e, ih.2]⟩

private lemma bounds {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) (x y : σ → K) :
    let P := MvPolynomial.aeval (fun i => C (x i) * X + C (y i)) F
    P.natDegree ≤ d ∧ P.coeff d = MvPolynomial.eval x F := by
  unfold MvPolynomial.IsHomogeneous at hF
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ih jh =>
    simp only [_root_.map_add, coeff_add]
    exact ⟨(natDegree_add_le _ _).trans (max_le ih.1 jh.1), congrArg₂ (· + ·) ih.2 jh.2⟩
  | monomial μ r h =>
    have e : ∑ i ∈ μ.support, μ i = d := by
      change Finsupp.degree μ = d
      rw [Finsupp.degree_eq_weight_one]
      exact h
    obtain ⟨hb, hc⟩ := prodBounds x y μ μ.support
    rw [e] at hb hc
    simp only [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod,
      Polynomial.algebraMap_apply, coeff_C_mul]
    exact ⟨(natDegree_C_mul_le _ _).trans hb, congrArg (r * ·) hc⟩

private lemma scale {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) (c : K) (x : σ → K) :
    MvPolynomial.eval (c • x) F = c ^ d * MvPolynomial.eval x F := by
  unfold MvPolynomial.IsHomogeneous at hF
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq ih jh => rw [_root_.map_add, _root_.map_add, ih, jh, mul_add]
  | monomial μ r h =>
    have e : ∑ i ∈ μ.support, μ i = d := by
      change Finsupp.degree μ = d
      rw [Finsupp.degree_eq_weight_one]
      exact h
    simp only [MvPolynomial.eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
    ring

private lemma criterion [IsAlgClosed K] [DecidableEq K] (p : K[X]) (h : p.natDegree ≤ d)
    (hc : p.coeff d ≠ 0) :
    p.resultant (derivative p) d d ≠ 0 ↔ p.roots.toFinset.card = d := by
  have he : p.natDegree = d := le_antisymm h (le_natDegree_of_ne_zero hc)
  have hp : p ≠ 0 := by
    intro hz
    simp [hz] at hc
  have hs := IsAlgClosed.splits p
  have hn : (derivative p).natDegree ≤ d :=
    (natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans h)
  have hr : p.resultant (derivative p) d d =
      p.coeff d ^ (d - (derivative p).natDegree) * p.resultant (derivative p) := by
    have e := resultant_add_right_deg p (derivative p) d (derivative p).natDegree
      (d - (derivative p).natDegree) le_rfl
    rw [Nat.add_sub_of_le hn] at e
    simpa only [he] using e
  have hcard : p.roots.card = d := hs.natDegree_eq_card_roots.symm.trans he
  rw [hr, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hc), ne_eq, resultant_eq_zero_iff,
    and_iff_right (Or.inl hp), not_not]
  rw [← hcard, Multiset.toFinset_card_eq_card_iff_nodup, nodup_roots_iff_of_splits hp hs] <;> rfl

variable (hk : 0 < k) (F : MvPolynomial (Fin k → Fin n) K)

private lemma evalPencil (A : Fin (k + 1) × Fin n → K) (s : K) :
    (pencilPoly k n hk F A).eval s =
      MvPolynomial.eval (s • pluckerCoord0 k n hk A + pluckerCoord1 k n A) F := by
  unfold pencilPoly
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm (pluckerCoord0 k n hk A i) s]

private noncomputable def universal :
    Polynomial (MvPolynomial (Fin (k + 1) × Fin n) K) :=
  pencilPoly k n hk (MvPolynomial.map MvPolynomial.C F) MvPolynomial.X

private lemma specialize (A : Fin (k + 1) × Fin n → K) :
    (universal hk F).map (MvPolynomial.eval A) = pencilPoly k n hk F A := by
  have ev (v : Fin n → Fin (k + 1) × Fin n) (I : Fin k → Fin n) :
      MvPolynomial.eval A (pluckerCoord k n MvPolynomial.X (fun j => MvPolynomial.X (v j)) I) =
        pluckerCoord k n A (fun j => A (v j)) I := by
    unfold pluckerCoord
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hi : i.val < k - 1 <;> simp [flagPlaneMatrix, hi]
  have e0 (I : Fin k → Fin n) :
      MvPolynomial.eval A (pluckerCoord0 k n hk MvPolynomial.X I) = pluckerCoord0 k n hk A I :=
    ev (fun j => (⟨k - 1, by omega⟩, j)) I
  have e1 (I : Fin k → Fin n) :
      MvPolynomial.eval A (pluckerCoord1 k n MvPolynomial.X I) = pluckerCoord1 k n A I :=
    ev (fun j => (⟨k, by omega⟩, j)) I
  unfold universal pencilPoly
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, e0, e1]

private lemma pencilBounds (hF : F.IsHomogeneous d) (A : Fin (k + 1) × Fin n → K) :
    (pencilPoly k n hk F A).natDegree ≤ d ∧
    (pencilPoly k n hk F A).coeff d = MvPolynomial.eval (pluckerCoord0 k n hk A) F :=
  bounds hF (pluckerCoord0 k n hk A) (pluckerCoord1 k n A)

private lemma reframe (A : Fin (k + 1) × Fin n → K) (s : K) :
    ∃ B : Fin (k + 1) × Fin n → K,
      pluckerCoord0 k n hk B = s • pluckerCoord0 k n hk A + pluckerCoord1 k n A ∧
      pluckerCoord1 k n B = pluckerCoord0 k n hk A := by
  let B : Fin (k + 1) × Fin n → K := fun p =>
    if p.1.val < k - 1 then A p else if p.1.val = k - 1 then
      (s • frameV0 k n hk A + frameV1 k n A) p.2 else frameV0 k n hk A p.2
  have e (v : Fin n → K) : pluckerCoord k n B v = pluckerCoord k n A v := by
    have eq : flagPlaneMatrix k n B v = flagPlaneMatrix k n A v := by
      ext i j
      by_cases h : i.val < k - 1 <;> simp [flagPlaneMatrix, B, h]
    unfold pluckerCoord
    rw [eq]
  have e0 : frameV0 k n hk B = s • frameV0 k n hk A + frameV1 k n A := by
    funext j
    simp [frameV0, B]
  have e1 : frameV1 k n B = frameV0 k n hk A := by
    funext j
    simp [frameV1, B, show k ≠ k - 1 by omega]
  refine ⟨B, ?_, ?_⟩
  · unfold pluckerCoord0
    rw [e, e0]
    simpa only [one_smul, pluckerCoord0] using pluckerLinear K k n hk A s 1
  · unfold pluckerCoord1
    rw [e, e1] <;> rfl

variable [DecidableEq K]

private lemma cardBound (p : K[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' _)

private lemma upper (hF : F.IsHomogeneous d) (A : Fin (k + 1) × Fin n → K)
    (hp : pencilPoly k n hk F A ≠ 0) : pencilInterCount k n hk F A ≤ d := by
  obtain ⟨h, e⟩ := pencilBounds hk F hF A
  have hc := cardBound (pencilPoly k n hk F A)
  unfold pencilInterCount
  split
  next hz =>
    have hn : (pencilPoly k n hk F A).natDegree ≠ d := by
      intro he
      apply hp
      rw [← leadingCoeff_eq_zero, leadingCoeff, he, e, hz]
    omega
  next => omega

private lemma finiteChart [IsAlgClosed K] (hF : F.IsHomogeneous d)
    (A : Fin (k + 1) × Fin n → K) (hp : pencilPoly k n hk F A ≠ 0)
    (hc : pencilInterCount k n hk F A = d) :
    ∃ B : Fin (k + 1) × Fin n → K, (pencilPoly k n hk F B).coeff d ≠ 0 ∧
      (pencilPoly k n hk F B).roots.toFinset.card = d := by
  unfold pencilInterCount at hc
  by_cases hz : MvPolynomial.eval (pluckerCoord0 k n hk A) F = 0
  case neg =>
    rw [if_neg hz, add_zero] at hc
    exact ⟨A, by rwa [(pencilBounds hk F hF A).2], hc⟩
  rw [if_pos hz] at hc
  let S := (pencilPoly k n hk F A).roots.toFinset
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset S
  obtain ⟨B, h0, h1⟩ := reframe hk A s
  have hb : (pencilPoly k n hk F B).coeff d ≠ 0 := by
    rw [(pencilBounds hk F hF B).2, h0, ← evalPencil]
    exact fun h => hs (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
  have hB : pencilPoly k n hk F B ≠ 0 := by
    intro h
    simp [h] at hb
  let T := (pencilPoly k n hk F B).roots.toFinset
  have ht (x : K) : x ∈ T ↔
      MvPolynomial.eval (x • (s • pluckerCoord0 k n hk A + pluckerCoord1 k n A) +
        pluckerCoord0 k n hk A) F = 0 := by
    dsimp [T]
    rw [Multiset.mem_toFinset, mem_roots hB, IsRoot, evalPencil, h0, h1]
  let g : K → K := fun r => (r - s)⁻¹
  have hg : Function.Injective g := fun _ _ h => sub_left_inj.mp (inv_injective h)
  have hn : 0 ∉ S.image g := by
    rintro h
    obtain ⟨r, hr, e⟩ := Finset.mem_image.mp h
    exact hs ((sub_eq_zero.mp (inv_eq_zero.mp e)) ▸ hr)
  have sub : insert 0 (S.image g) ⊆ T := by
    refine Finset.insert_subset_iff.mpr ⟨by rw [ht, zero_smul, zero_add, hz], ?_⟩
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    have hne : r - s ≠ 0 := sub_ne_zero.mpr (fun e => hs (e ▸ hr))
    have hr' : (pencilPoly k n hk F A).eval r = 0 :=
      (mem_roots hp).mp (Multiset.mem_toFinset.mp hr)
    have eq : g r • (s • pluckerCoord0 k n hk A + pluckerCoord1 k n A) +
        pluckerCoord0 k n hk A = g r • (r • pluckerCoord0 k n hk A + pluckerCoord1 k n A) := by
      funext i
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [ht, eq, scale hF, ← evalPencil, hr', mul_zero]
  have low := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hg] at low
  change S.card + 1 = d at hc
  rw [hc] at low
  exact ⟨B, hb, le_antisymm ((cardBound _).trans (pencilBounds hk F hF B).1) low⟩

private lemma openSet [IsAlgClosed K] (hF : F.IsHomogeneous d) :
    ∃ R : MvPolynomial (Fin (k + 1) × Fin n) K,
      (∀ A : Fin (k + 1) × Fin n → K, MvPolynomial.eval A R ≠ 0 →
        pencilPoly k n hk F A ≠ 0 ∧ pencilInterCount k n hk F A = d) ∧
      ((∃ A : Fin (k + 1) × Fin n → K, pencilPoly k n hk F A ≠ 0 ∧
        pencilInterCount k n hk F A = d) →
        ∃ A : Fin (k + 1) × Fin n → K, MvPolynomial.eval A R ≠ 0) := by
  let P := universal hk F
  let R := P.coeff d * P.resultant (derivative P) d d
  have test (A : Fin (k + 1) × Fin n → K) :
      MvPolynomial.eval A R ≠ 0 ↔ (pencilPoly k n hk F A).coeff d ≠ 0 ∧
        (pencilPoly k n hk F A).roots.toFinset.card = d := by
    dsimp only [R, P]
    rw [_root_.map_mul, ← coeff_map, ← resultant_map_map, ← derivative_map, specialize,
      mul_ne_zero_iff]
    exact and_congr_right (criterion _ (pencilBounds hk F hF A).1)
  refine ⟨R, fun A h => ?_, ?_⟩
  · obtain ⟨ha, he⟩ := (test A).mp h
    refine ⟨fun hz => ha (by rw [hz, coeff_zero]), ?_⟩
    rw [(pencilBounds hk F hF A).2] at ha
    simp [pencilInterCount, he, ha]
  · rintro ⟨A, hp, hc⟩
    obtain ⟨B, hb⟩ := finiteChart hk F hF A hp hc
    exact ⟨B, (test B).mpr hb⟩

private lemma degreeOne (hF : F.IsHomogeneous 1) (A : Fin (k + 1) × Fin n → K)
    (h : MvPolynomial.eval (pluckerCoord0 k n hk A) F ≠ 0) :
    pencilPoly k n hk F A ≠ 0 ∧ pencilInterCount k n hk F A = 1 := by
  obtain ⟨hb, he⟩ := pencilBounds hk F hF A
  have hc : (pencilPoly k n hk F A).coeff 1 ≠ 0 := by rwa [he]
  refine ⟨fun hz => hc (by rw [hz, coeff_zero]), ?_⟩
  rw [pencilInterCount, if_neg h, add_zero, eq_X_add_C_of_natDegree_le_one hb,
    roots_C_mul_X_add_C _ hc]
  simp

end

private lemma dims (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) :
    let g := k * (n - k)
    let z := g - 1
    let f := (k - 1) + (n - k - 1)
    let l := (k - 1) * (n - k + 1) + 2 * (n - k - 1)
    l = g + f - 1 ∧ z + (f - 1) < l ∧ (z - 1) + f < l := by
  have he : (k - 1) * (n - k + 1) + 2 * (n - k - 1) + 1 =
      k * (n - k) + ((k - 1) + (n - k - 1)) := by
    have e : (k - 1) * (n - k) + (n - k) = k * (n - k) := by
      rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
    rw [mul_add, mul_one]
    omega
  have hp : 2 ≤ k * (n - k) := by
    have h := Nat.mul_le_mul_right (n - k) (show 1 ≤ k by omega)
    have h' := Nat.mul_le_mul_left k (show 1 ≤ n - k by omega)
    rw [one_mul] at h
    rw [mul_one] at h'
    omega
  dsimp only
  omega

private lemma tangent (K : Type) [Field K] (k m : ℕ) :
    Submodule.span K
      (Set.range fun p : (Fin k → K) × (Fin m → K) => Matrix.vecMulVec p.1 p.2) = ⊤ ∧
    (∀ L : Matrix (Fin k) (Fin m) K →ₗ[K] K, L ≠ 0 →
      ∃ (u : Fin k → K) (w : Fin m → K), L (Matrix.vecMulVec u w) ≠ 0) := by
  have dec (M : Matrix (Fin k) (Fin m) K) :
      M = ∑ i : Fin k, Matrix.vecMulVec (Pi.single i (1 : K)) (M i) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply, ite_mul]
  constructor
  · apply top_unique
    intro M _
    rw [dec M]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.subset_span ⟨(Pi.single i 1, M i), rfl⟩)
  · intro L hL
    by_contra! h
    apply hL
    apply LinearMap.ext
    intro M
    rw [dec M, map_sum]
    simp [h]

end PencilProof

open PencilProof

theorem OMA.solution : type_of% @OMA.S_mo_297880.main := by
  refine ⟨pluckerLinear, ?_, ?_, ?_⟩
  · intro K _ _ _ k n d hk _ F hF
    exact ⟨upper hk F hF, openSet hk F hF⟩
  · intro K _ k n hn hk hkn
    exact ⟨dims hn hk hkn, tangent K k (n - k)⟩
  · intro K _ _ k n hk F hF
    exact degreeOne hk F hF
