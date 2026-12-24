import OMAStatements.S_mo_499644
import Mathlib
-- Credit: @pankajarm
/-!
Finitely many GL(n, R)-orbits on the k-th exterior power iff there is an open orbit.

Forward: Baire. Backward: a dimension count leaves k ≤ 2, k ≥ n - 2 and trivectors with n ≤ 8.
For trivectors with n ≤ 8 no classification is used. The Z-grading of the exceptional Lie algebras
(identities in the exterior algebra, part B) and a trace argument (part C) give at every point y a
one-parameter group that fixes y and expands a slice transversal to the orbit of y. A return map
on the slice and compactness of an annulus, by induction on the codimension of the orbit, show that
the orbits are locally finite (part A); scaling to a neighbourhood of 0 finishes the proof.
-/


open OMA.S_mo_499644 MeasureTheory

namespace OMA.X391W3

open Set.powersetCard

def toPC {n k : ℕ} : WedgeIndex n k ≃ Set.powersetCard (Fin n) k where
  toFun I := ⟨I.1, I.2⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def cmat {n : ℕ} (k : ℕ) (g : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℝ :=
  LinearMap.toMatrix ((Pi.basisFun ℝ (Fin n)).exteriorPower k)
    ((Pi.basisFun ℝ (Fin n)).exteriorPower k) (exteriorPower.map k (Matrix.toLin' g))

lemma indices_eq {n k : ℕ} (I : WedgeIndex n k) (i : Fin k) :
    indices I i = ofFinEmbEquiv.symm (toPC I) i := by
  simp [indices, ofFinEmbEquiv_symm_apply, toPC, Finset.coe_orderIsoOfFin_apply]

lemma cmat_apply {n k : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (I J : WedgeIndex n k) :
    cmat k g (toPC I) (toPC J) = (g.submatrix (indices I) (indices J)).det := by
  rw [cmat, LinearMap.toMatrix_apply, exteriorPower.coe_basis,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.basis_repr_apply]
  rw [exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply, indices_eq]

open Classical in
lemma cmat_mul {n k : ℕ} (g h : Matrix (Fin n) (Fin n) ℝ) :
    cmat k (g * h) = cmat k g * cmat k h := by
  rw [cmat, cmat, cmat, Matrix.toLin'_mul, exteriorPower.map_comp]
  exact LinearMap.toMatrix_comp ((Pi.basisFun ℝ (Fin n)).exteriorPower k)
    ((Pi.basisFun ℝ (Fin n)).exteriorPower k) ((Pi.basisFun ℝ (Fin n)).exteriorPower k) _ _

lemma cmat_one {n k : ℕ} : cmat k (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [cmat, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]

lemma act_eq {n k : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : WedgeIndex n k → ℝ)
    (I : WedgeIndex n k) :
    act g x I = ∑ J, cmat k (g : Matrix (Fin n) (Fin n) ℝ) (toPC I) (toPC J) * x J := by
  simp only [act, cmat_apply]

lemma act_mul' {n k : ℕ} (g h : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : WedgeIndex n k → ℝ) :
    act (g * h) x = act g (act h x) := by
  funext I
  simp only [act_eq, Units.val_mul, cmat_mul, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext K; rw [← Equiv.sum_comp toPC]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
  ring

lemma act_one' {n k : ℕ} (x : WedgeIndex n k → ℝ) : act 1 x = x := by
  funext I
  simp only [act_eq, Units.val_one, cmat_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    toPC.apply_eq_iff_eq]
  simp


lemma continuous_act {n k : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    Continuous (act (k := k) g) := by
  unfold act
  fun_prop

/-- The orbit map extended to all matrices. -/
noncomputable def F {n k : ℕ} (x : WedgeIndex n k → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    WedgeIndex n k → ℝ :=
  fun I => ∑ J, (M.submatrix (indices I) (indices J)).det * x J

lemma continuous_F {n k : ℕ} (x : WedgeIndex n k → ℝ) : Continuous (F x) := by
  unfold F
  refine continuous_pi fun I => continuous_finsetSum _ fun J _ => ?_
  exact ((Continuous.matrix_det (Continuous.matrix_submatrix continuous_id _ _))).mul
    continuous_const

/-- Compact pieces of `GL`. -/
def K (n : ℕ) (m : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M | (∀ i j, M i j ∈ Set.Icc (-(m : ℝ)) m)} ∩ {M | 1 / ((m : ℝ) + 1) ≤ |M.det|}

lemma isCompact_K (n m : ℕ) : IsCompact (K n m) := by
  refine IsCompact.inter_right ?_ ?_
  · have : {M : Matrix (Fin n) (Fin n) ℝ | ∀ i j, M i j ∈ Set.Icc (-(m : ℝ)) m} =
        Set.pi Set.univ (fun _ => Set.pi Set.univ fun _ => Set.Icc (-(m : ℝ)) m) := by
      ext M
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  · exact isClosed_le continuous_const (Continuous.matrix_det continuous_id).abs

lemma orbit_eq_iUnion {n k : ℕ} (x : WedgeIndex n k → ℝ) :
    orbit x = ⋃ m : ℕ, F x '' K n m := by
  ext y
  simp only [orbit, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨g, rfl⟩
    have hd : (g : Matrix (Fin n) (Fin n) ℝ).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
    obtain ⟨m1, hm1⟩ := exists_nat_gt (1 / |(g : Matrix (Fin n) (Fin n) ℝ).det|)
    obtain ⟨m2, hm2⟩ := exists_nat_ge (∑ i, ∑ j, |(g : Matrix (Fin n) (Fin n) ℝ) i j|)
    refine ⟨max m1 m2, (g : Matrix (Fin n) (Fin n) ℝ), ⟨fun i j => ?_, ?_⟩, rfl⟩
    · have h1 : |(g : Matrix (Fin n) (Fin n) ℝ) i j| ≤ ∑ j, |(g : Matrix (Fin n) (Fin n) ℝ) i j| :=
        Finset.single_le_sum (f := fun j => |(g : Matrix (Fin n) (Fin n) ℝ) i j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j, |(g : Matrix (Fin n) (Fin n) ℝ) i j| ≤
          ∑ i, ∑ j, |(g : Matrix (Fin n) (Fin n) ℝ) i j| :=
        Finset.single_le_sum (f := fun i => ∑ j, |(g : Matrix (Fin n) (Fin n) ℝ) i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h3 : ((m2 : ℕ) : ℝ) ≤ ((max m1 m2 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      exact abs_le.1 (by linarith)
    · have hpos : 0 < |(g : Matrix (Fin n) (Fin n) ℝ).det| := abs_pos.2 hd
      have h3 : ((m1 : ℕ) : ℝ) ≤ ((max m1 m2 : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      show 1 / ((((max m1 m2 : ℕ)) : ℝ) + 1) ≤ |(g : Matrix (Fin n) (Fin n) ℝ).det|
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hm1
      nlinarith
  · rintro ⟨m, M, ⟨-, hM⟩, rfl⟩
    have hd : M.det ≠ 0 := by
      intro h
      have hM' : 1 / ((m : ℝ) + 1) ≤ |M.det| := hM
      rw [h, abs_zero] at hM'
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hd, rfl⟩

lemma forward {n k : ℕ} (hfin : (Set.range (orbit (n := n) (k := k))).Finite) :
    ∃ x : WedgeIndex n k → ℝ, IsOpen (orbit x) := by
  have : Countable (Set.range (orbit (n := n) (k := k))) := hfin.countable.to_subtype
  have hcov : ⋃ p : Set.range (orbit (n := n) (k := k)) × ℕ,
      F (p.1.2.choose) '' K n p.2 = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have hy : y ∈ orbit y := ⟨1, (act_one' y).symm⟩
    have hmem : orbit y ∈ Set.range (orbit (n := n) (k := k)) := ⟨y, rfl⟩
    have hspec := hmem.choose_spec
    rw [← hspec, orbit_eq_iUnion, Set.mem_iUnion] at hy
    obtain ⟨m, hm⟩ := hy
    exact Set.mem_iUnion.2 ⟨(⟨orbit y, hmem⟩, m), hm⟩
  obtain ⟨p, hp⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun p : Set.range (orbit (n := n) (k := k)) × ℕ => F (p.1.2.choose) '' K n p.2)
    (fun p => ((isCompact_K n p.2).image (continuous_F _)).isClosed) hcov
  set x := p.1.2.choose
  refine ⟨x, ?_⟩
  obtain ⟨y, hy⟩ := hp
  have hsub : F x '' K n p.2 ⊆ orbit x := by
    rw [orbit_eq_iUnion]; exact Set.subset_iUnion (fun m => F x '' K n m) p.2
  have hyo : y ∈ interior (orbit x) := interior_mono hsub hy
  obtain ⟨g0, hg0⟩ := interior_subset hyo
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨g, rfl⟩
  let h := g * g0⁻¹
  have hhomeo : IsOpenMap (act (k := k) h) := by
    intro U hU
    have : act (k := k) h '' U = act h⁻¹ ⁻¹' U := by
      ext w; constructor
      · rintro ⟨u, hu, rfl⟩
        simpa [← act_mul', act_one'] using hu
      · intro hw
        exact ⟨act h⁻¹ w, hw, by rw [← act_mul', mul_inv_cancel, act_one']⟩
    rw [this]; exact hU.preimage (continuous_act _)
  refine ⟨act h '' interior (orbit x), ?_, hhomeo _ isOpen_interior, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨g', rfl⟩ := interior_subset hu
    exact ⟨h * g', by rw [show h = g * g0⁻¹ from rfl, act_mul', act_mul', act_mul']⟩
  · refine ⟨y, hyo, ?_⟩
    rw [hg0, ← act_mul']
    simp [h]



noncomputable def H {n k : ℕ} (x : WedgeIndex n k → ℝ) (w : Fin n × Fin n → ℝ) :
    WedgeIndex n k → ℝ :=
  fun I => ∑ J, ((Matrix.of fun a b => w (a, b)).submatrix (indices I) (indices J)).det * x J

lemma differentiable_H {n k : ℕ} (x : WedgeIndex n k → ℝ) : Differentiable ℝ (H x) := by
  unfold H
  simp only [Matrix.det_apply, Matrix.submatrix_apply, Matrix.of_apply]
  refine differentiable_pi.2 fun I => ?_
  refine Differentiable.fun_sum fun J _ => Differentiable.mul ?_ (differentiable_const _)
  refine Differentiable.fun_sum fun σ _ => Differentiable.const_smul ?_ _
  fun_prop

noncomputable def piL {n k : ℕ} (e : Fin n × Fin n ↪ WedgeIndex n k) :
    (WedgeIndex n k → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e p)

lemma no_open_orbit {n k : ℕ} (e : Fin n × Fin n ↪ WedgeIndex n k) (I0 : WedgeIndex n k)
    (hI0 : I0 ∉ Set.range e) (x : WedgeIndex n k → ℝ) : ¬ IsOpen (orbit x) := by
  intro hopen
  set G := H x ∘ piL e with hG
  have hd : ∀ v, HasFDerivWithinAt G ((fderiv ℝ (H x) (piL e v)).comp (piL e)) Set.univ v := by
    intro v
    exact ((differentiable_H x _).hasFDerivAt.comp v (piL e).hasFDerivAt).hasFDerivWithinAt
  have hdet : ∀ v ∈ (Set.univ : Set (WedgeIndex n k → ℝ)),
      ((fderiv ℝ (H x) (piL e v)).comp (piL e)).det = 0 := by
    intro v _
    by_contra hne
    have hu : IsUnit (((fderiv ℝ (H x) (piL e v)).comp (piL e)) :
        (WedgeIndex n k → ℝ) →ₗ[ℝ] (WedgeIndex n k → ℝ)) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (Ne.isUnit hne)
    have hinj := (Module.End.isUnit_iff _).1 hu |>.1
    have h0 : piL e (Pi.single I0 1) = 0 := by
      funext p
      simp only [piL, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.zero_apply]
      exact Pi.single_eq_of_ne (fun h => hI0 ⟨p, h⟩) _
    have := @hinj (Pi.single I0 1) 0 (by
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe,
        Function.comp_apply, h0, map_zero])
    have h1 := congrFun this I0
    simp at h1
  have hnull := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume) (fun v _ => hd v) hdet
  have hsub : orbit x ⊆ G '' Set.univ := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨v, hv⟩ := (e.injective.surjective_comp_right (γ := ℝ))
      (fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2)
    refine ⟨v, Set.mem_univ _, ?_⟩
    have hv' : piL e v = fun p : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℝ) p.1 p.2 := by
      rw [← hv]; rfl
    simp only [hG, Function.comp_apply, hv']
    rfl
  have hpos := hopen.measure_pos (volume : Measure (WedgeIndex n k → ℝ)) ⟨x, 1, (act_one' x).symm⟩
  exact (measure_mono_null hsub hnull ▸ hpos).ne' rfl


lemma card_wedge (n k : ℕ) : Fintype.card (WedgeIndex n k) = n.choose k := by
  simp [WedgeIndex, Fintype.card_finset_len]

lemma no_open_orbit_of_card {n k : ℕ} (h : n * n < n.choose k) (x : WedgeIndex n k → ℝ) :
    ¬ IsOpen (orbit x) := by
  have hc : Fintype.card (Fin n × Fin n) ≤ Fintype.card (WedgeIndex n k) := by
    rw [card_wedge]; simp; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have : ¬ Function.Surjective e := by
    intro hs
    have := Fintype.card_le_of_surjective e hs
    rw [card_wedge] at this; simp at this; omega
  obtain ⟨I0, hI0⟩ := not_forall.1 this
  push Not at hI0
  exact no_open_orbit e I0 (by rintro ⟨p, hp⟩; exact hI0 p hp) x

lemma choose3_le {n k : ℕ} (h3 : 3 ≤ k) (hk : k ≤ n / 2) : n.choose 3 ≤ n.choose k := by
  induction k, h3 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk3 ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose3_le' {n k : ℕ} (h3 : 3 ≤ k) (hk : k + 3 ≤ n) : n.choose 3 ≤ n.choose k := by
  rcases le_or_gt k (n / 2) with h | h
  · exact choose3_le h3 h
  · rw [← Nat.choose_symm (by omega : k ≤ n)]
    exact choose3_le (by omega) (by omega)

lemma sq_lt_choose3 (n : ℕ) (hn : 9 ≤ n) : n * n < n.choose 3 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  simp [Nat.descFactorial, Nat.factorial] at h
  nlinarith

lemma no_open_big {n k : ℕ} (h3 : 3 ≤ k) (hk : k + 3 ≤ n) (hn : 9 ≤ n)
    (x : WedgeIndex n k → ℝ) : ¬ IsOpen (orbit x) :=
  no_open_orbit_of_card ((sq_lt_choose3 n hn).trans_le (choose3_le' h3 hk)) x

lemma no_open_8_4 (x : WedgeIndex 8 4 → ℝ) : ¬ IsOpen (orbit x) :=
  no_open_orbit_of_card (by decide) x


/-- Reduction: the statement follows from finiteness in the remaining (small / extreme) cases. -/
theorem reduction
    (hrest : ∀ n k : ℕ, 1 ≤ k → k ≤ n → (k ≤ 2 ∨ n ≤ k + 2 ∨ n ≤ 8) → ¬ (n = 8 ∧ k = 4) →
      (Set.range (orbit (n := n) (k := k))).Finite) :
    type_of% @OMA.S_mo_499644.main := by
  intro n k h1 hk
  refine ⟨forward, fun ⟨x, hx⟩ => ?_⟩
  by_cases hc : k ≤ 2 ∨ n ≤ k + 2 ∨ n ≤ 8
  · by_cases h84 : n = 8 ∧ k = 4
    · obtain ⟨rfl, rfl⟩ := h84; exact absurd hx (no_open_8_4 x)
    · exact hrest n k h1 hk hc h84
  · push Not at hc
    exact absurd hx (no_open_big (by omega) (by omega) (by omega) x)

end OMA.X391W3

namespace OMA.X426W1

open OMA.X391W3 Module Set.powersetCard

lemma mem_orbit_self {n k : ℕ} (x : WedgeIndex n k → ℝ) : x ∈ orbit x := ⟨1, (act_one' x).symm⟩

lemma mem_orbit_trans {n k : ℕ} {x y z : WedgeIndex n k → ℝ} (h1 : y ∈ orbit x)
    (h2 : z ∈ orbit y) : z ∈ orbit x := by
  obtain ⟨g, rfl⟩ := h1
  obtain ⟨h, rfl⟩ := h2
  exact ⟨h * g, (act_mul' h g x).symm⟩

lemma mem_orbit_symm {n k : ℕ} {x y : WedgeIndex n k → ℝ} (h : y ∈ orbit x) : x ∈ orbit y := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g⁻¹, by rw [← act_mul', inv_mul_cancel, act_one']⟩

lemma orbit_eq_of_mem {n k : ℕ} {x y : WedgeIndex n k → ℝ} (h : y ∈ orbit x) :
    orbit y = orbit x := by
  ext z
  exact ⟨fun hz => mem_orbit_trans h hz, fun hz => mem_orbit_trans (mem_orbit_symm h) hz⟩

lemma finite_of_nf {n k : ℕ} {S : Set (WedgeIndex n k → ℝ)} (hS : S.Finite)
    (h : ∀ x, ∃ s ∈ S, x ∈ orbit s) : (Set.range (orbit (n := n) (k := k))).Finite := by
  refine (hS.image orbit).subset ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨s, hs, hx⟩ := h x
  exact ⟨s, hs, (orbit_eq_of_mem hx).symm⟩

lemma nf_of_finite {n k : ℕ} (hf : (Set.range (orbit (n := n) (k := k))).Finite) :
    ∃ S : Set (WedgeIndex n k → ℝ), S.Finite ∧ ∀ x, ∃ s ∈ S, x ∈ orbit s := by
  have : Finite (Set.range (orbit (n := n) (k := k))) := hf.to_subtype
  refine ⟨Set.range (fun O : Set.range (orbit (n := n) (k := k)) => O.2.choose),
    Set.finite_range _, fun x => ?_⟩
  have hO : orbit x ∈ Set.range (orbit (n := n) (k := k)) := ⟨x, rfl⟩
  refine ⟨_, ⟨⟨orbit x, hO⟩, rfl⟩, ?_⟩
  have h1 := hO.choose_spec
  have h2 : x ∈ orbit x := mem_orbit_self x
  rw [← h1] at h2
  exact h2

lemma act_smul {n k : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (c : ℝ)
    (x : WedgeIndex n k → ℝ) : act g (c • x) = c • act g x := by
  funext I
  simp only [act, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => by ring

lemma act_neg {n k : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : WedgeIndex n k → ℝ) : act g (-x) = -act g x := by
  have := act_smul g (-1) x
  simpa using this

/-! ### The exterior power model -/

noncomputable abbrev eB (n : ℕ) : Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)

noncomputable def om {n k : ℕ} (x : WedgeIndex n k → ℝ) : ⋀[ℝ]^k (Fin n → ℝ) :=
  ((eB n).exteriorPower k).equivFun.symm (fun s => x (toPC.symm s))

lemma om_injective {n k : ℕ} : Function.Injective (om (n := n) (k := k)) := by
  intro x y h
  have := ((eB n).exteriorPower k).equivFun.symm.injective h
  funext I
  have := congrFun this (toPC I)
  simpa using this

lemma om_eq_sum {n k : ℕ} (x : WedgeIndex n k → ℝ) :
    om x = ∑ I, x I • (eB n).exteriorPower k (toPC I) := by
  rw [om, Basis.equivFun_symm_apply]
  exact (Equiv.sum_comp toPC (fun s => x (toPC.symm s) • (eB n).exteriorPower k s)).symm.trans
    (by simp)

lemma map_basis {n k : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (J : WedgeIndex n k) :
    exteriorPower.map k (Matrix.toLin' g) ((eB n).exteriorPower k (toPC J)) =
      ∑ I, cmat k g (toPC I) (toPC J) • (eB n).exteriorPower k (toPC I) := by
  rw [← ((eB n).exteriorPower k).sum_repr
    (exteriorPower.map k (Matrix.toLin' g) ((eB n).exteriorPower k (toPC J)))]
  rw [← Equiv.sum_comp toPC]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [cmat, LinearMap.toMatrix_apply]

lemma om_act {n k : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : WedgeIndex n k → ℝ) :
    om (act g x) = exteriorPower.map k (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)) (om x) := by
  rw [om_eq_sum, om_eq_sum, map_sum]
  simp only [map_smul, map_basis, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [act_eq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => by ring_nf

/-- Orbit criterion: equal coefficient vectors in some basis. -/
lemma mem_orbit_of_basis {n k : ℕ} {x s : WedgeIndex n k → ℝ} (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (h : ∀ I, (b.exteriorPower k).repr (om x) (toPC I) = s I) : x ∈ orbit s := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := (eB n).toMatrix b
  have hM : M.det ≠ 0 := by
    have : Invertible M := (eB n).invertibleToMatrix b
    exact (Matrix.isUnit_det_of_invertible M).ne_zero
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero M hM
  have hg : ∀ j, Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ) (eB n j) = b j := by
    intro j
    funext i
    simp [g, M, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.toLin'_apply, Basis.toMatrix_apply]
  have hgf : (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)) ∘ (eB n) = b := funext hg
  refine ⟨g, om_injective ?_⟩
  rw [om_act, om_eq_sum s, map_sum]
  simp only [map_smul, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family]
  conv_lhs => rw [← (b.exteriorPower k).sum_repr (om x), ← Equiv.sum_comp toPC]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h I, hgf, exteriorPower.basis_apply]

/-! ### Scalars -/

noncomputable def sc (n : ℕ) (t : ℝ) (ht : t ≠ 0) : Matrix.GeneralLinearGroup (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (t • 1) (by simp [ht])

lemma act_sc {n k : ℕ} (t : ℝ) (ht : t ≠ 0) (x : WedgeIndex n k → ℝ) :
    act (sc n t ht) x = t ^ k • x := by
  apply om_injective
  have hlin : (Matrix.toLin' ((sc n t ht : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ)) = t • LinearMap.id := by
    ext v i
    simp [sc, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.toLin'_apply, Matrix.smul_mulVec]
  rw [om_act, om_eq_sum, om_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family, hlin,
    Pi.smul_apply, smul_eq_mul, mul_comm, ← smul_smul]
  congr 1
  rw [exteriorPower.ιMulti_family, exteriorPower.ιMulti_family]
  have h2 : ((t • LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ∘ (eB n) ∘
      (ofFinEmbEquiv.symm (toPC I))) = fun i => t • ((eB n) ∘ (ofFinEmbEquiv.symm (toPC I))) i := by
    funext i; simp
  rw [Function.comp_assoc, h2, AlternatingMap.map_smul_univ]
  simp [Finset.prod_const]

lemma smul_mem_orbit {n k : ℕ} (hk : k ≠ 0) (c : ℝ) (hc : c ≠ 0) (w : WedgeIndex n k → ℝ) :
    c • w ∈ orbit w ∨ c • w ∈ orbit (-w) := by
  set t := |c| ^ ((k : ℝ)⁻¹) with ht
  have htpos : 0 < t := Real.rpow_pos_of_pos (abs_pos.2 hc) _
  have htk : t ^ k = |c| := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c), inv_mul_cancel₀ (by exact_mod_cast hk),
      Real.rpow_one]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · right
    refine ⟨sc n t htpos.ne', ?_⟩
    rw [act_sc, htk, abs_of_neg hneg]
    simp
  · left
    refine ⟨sc n t htpos.ne', ?_⟩
    rw [act_sc, htk, abs_of_pos hpos]

end OMA.X426W1

namespace OMA.X426W1

open OMA.X391W3 Module Set.powersetCard

/-- Normal forms with coefficients in `{-1, 0, 1}`. -/
def nfSet (n k : ℕ) : Set (WedgeIndex n k → ℝ) := Set.univ.pi (fun _ => ({-1, 0, 1} : Set ℝ))

lemma nfSet_finite (n k : ℕ) : (nfSet n k).Finite :=
  Set.Finite.pi (fun _ => ((Set.finite_singleton (1 : ℝ)).insert 0).insert (-1))

lemma mem_nfSet {n k : ℕ} {s : WedgeIndex n k → ℝ} :
    s ∈ nfSet n k ↔ ∀ I, s I = -1 ∨ s I = 0 ∨ s I = 1 := by
  simp [nfSet, Set.mem_pi]

lemma finite_of_nfSet {n k : ℕ} (h : ∀ x : WedgeIndex n k → ℝ, ∃ s ∈ nfSet n k, x ∈ orbit s) :
    (Set.range (orbit (n := n) (k := k))).Finite :=
  finite_of_nf (nfSet_finite n k) h

lemma indices_mem {n k : ℕ} (I : WedgeIndex n k) (i : Fin k) : indices I i ∈ I.1 :=
  (I.1.orderIsoOfFin I.2 i).2

/-! ### `k = n` -/

lemma finite_top (n : ℕ) (hn : 1 ≤ n) : (Set.range (orbit (n := n) (k := n))).Finite := by
  refine finite_of_nfSet fun x => ?_
  let u : WedgeIndex n n := ⟨Finset.univ, by simp⟩
  have hu : ∀ I : WedgeIndex n n, I = u := fun I =>
    Subtype.ext (Finset.eq_univ_of_card _ (by simpa using I.2))
  have hx : x = x u • (fun _ => (1 : ℝ)) := by
    funext I; rw [hu I]; simp
  by_cases h0 : x u = 0
  · refine ⟨x, ?_, mem_orbit_self x⟩
    rw [mem_nfSet]; intro I; rw [hu I]; simp [h0]
  · rcases smul_mem_orbit (by omega) (x u) h0 (fun _ : WedgeIndex n n => (1 : ℝ)) with h | h
    · exact ⟨fun _ => 1, by rw [mem_nfSet]; simp, hx ▸ h⟩
    · exact ⟨-(fun _ => 1), by rw [mem_nfSet]; simp, hx ▸ h⟩

/-! ### `k = 1` -/

lemma single_val {n : ℕ} (I : WedgeIndex n 1) : I.1 = {indices I 0} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 I.2
  have := indices_mem I 0
  rw [ha, Finset.mem_singleton] at this
  rw [ha, this]

lemma finite_one (n : ℕ) : (Set.range (orbit (n := n) (k := 1))).Finite := by
  classical
  refine finite_of_nfSet fun x => ?_
  by_cases h0 : x = 0
  · exact ⟨x, by rw [mem_nfSet]; simp [h0], mem_orbit_self x⟩
  obtain ⟨I0, hI0⟩ : ∃ I0, x I0 ≠ 0 := by
    by_contra hc; push Not at hc; exact h0 (funext hc)
  set i0 := indices I0 0
  let v : Fin n → ℝ := fun i => x ⟨{i}, Finset.card_singleton i⟩
  have hvI : ∀ I : WedgeIndex n 1, v (indices I 0) = x I := by
    intro I
    simp only [v]
    congr 1
    exact Subtype.ext (single_val I).symm
  let M : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).updateCol i0 v
  have hM : M.det ≠ 0 := by
    have := Matrix.cramer_apply (1 : Matrix (Fin n) (Fin n) ℝ) v i0
    rw [Matrix.cramer_one, Module.End.one_apply] at this
    simp only [M, ← this]
    rw [hvI I0]; exact hI0
  refine ⟨Pi.single I0 1, ?_, Matrix.GeneralLinearGroup.mkOfDetNeZero M hM, ?_⟩
  · rw [mem_nfSet]; intro I
    by_cases h : I = I0
    · subst h; simp
    · simp [h]
  · funext I
    simp only [act, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    rw [Finset.sum_eq_single I0]
    · simp only [Pi.single_eq_same, mul_one, Matrix.det_fin_one, Matrix.submatrix_apply]
      show x I = M (indices I 0) i0
      simp only [M, Matrix.updateCol_self]
      exact (hvI I).symm
    · intro J _ hJ; simp [hJ]
    · simp

end OMA.X426W1

namespace OMA.X426W1

open OMA.X391W3 Module Set.powersetCard

/-! ### Duality `k ↔ n - k` via the wedge pairing -/

lemma card_wedge' (n k : ℕ) : Fintype.card (WedgeIndex n k) = n.choose k := by
  simp [WedgeIndex, Fintype.card_finset_len]

lemma coe_map_ext {n k : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (ω : ⋀[ℝ]^k (Fin n → ℝ)) :
    ((exteriorPower.map k f ω : ⋀[ℝ]^k (Fin n → ℝ)) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      ExteriorAlgebra.map f (ω : ExteriorAlgebra ℝ (Fin n → ℝ)) := by
  rw [← ((eB n).exteriorPower k).sum_repr ω]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.map_apply_ιMulti, Function.comp_assoc]

noncomputable def OM {n k : ℕ} (x : WedgeIndex n k → ℝ) : ExteriorAlgebra ℝ (Fin n → ℝ) :=
  (om x : ExteriorAlgebra ℝ (Fin n → ℝ))

lemma OM_eq_sum {n k : ℕ} (x : WedgeIndex n k → ℝ) :
    OM x = ∑ I, x I • ExteriorAlgebra.ιMulti_family ℝ k (eB n) (toPC I) := by
  rw [OM, om_eq_sum, Submodule.coe_sum]
  simp only [Submodule.coe_smul, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe]

lemma OM_act {n k : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : WedgeIndex n k → ℝ) :
    OM (act g x) = ExteriorAlgebra.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)) (OM x) := by
  rw [OM, om_act, coe_map_ext, OM]

/-- The (unique) top index. -/
def topI (N : ℕ) : WedgeIndex N N := ⟨Finset.univ, by simp⟩

lemma eq_topI {N : ℕ} (I : WedgeIndex N N) : I = topI N :=
  Subtype.ext (Finset.eq_univ_of_card _ (by simpa using I.2))

lemma eq_topPC {N : ℕ} (s : Set.powersetCard (Fin N) N) : s = toPC (topI N) := by
  have := eq_topI (toPC.symm s)
  rw [← this]; rfl

noncomputable def tau (N : ℕ) : ExteriorAlgebra ℝ (Fin N → ℝ) :=
  ExteriorAlgebra.ιMulti_family ℝ N (eB N) (toPC (topI N))

lemma tau_ne_zero (N : ℕ) : tau N ≠ 0 := by
  intro h
  have h1 : (((eB N).exteriorPower N (toPC (topI N)) : ⋀[ℝ]^N (Fin N → ℝ)) :
      ExteriorAlgebra ℝ (Fin N → ℝ)) = 0 := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe]; exact h
  exact ((eB N).exteriorPower N).ne_zero _ (Submodule.coe_eq_zero.1 h1)

lemma indices_bij {N : ℕ} : Function.Bijective (indices (topI N)) := by
  have hinj : Function.Injective (indices (topI N)) := by
    intro a b h
    exact ((topI N).1.orderIsoOfFin (topI N).2).injective (Subtype.ext h)
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

lemma map_tau {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℝ) :
    ExteriorAlgebra.map (Matrix.toLin' (g : Matrix (Fin N) (Fin N) ℝ)) (tau N) =
      (g : Matrix (Fin N) (Fin N) ℝ).det • tau N := by
  have h1 : tau N = OM (Pi.single (topI N) 1) := by
    rw [OM_eq_sum, Finset.sum_eq_single (topI N)]
    · simp [tau]
    · intro b _ hb; simp [hb]
    · simp
  rw [h1, ← OM_act, OM_eq_sum, OM_eq_sum,
    Finset.sum_eq_single (topI N) (fun b _ hb => absurd (eq_topI b) hb) (by simp),
    Finset.sum_eq_single (topI N) (fun b _ hb => absurd (eq_topI b) hb) (by simp),
    Pi.single_eq_same, one_smul]
  congr 1
  rw [act, Finset.sum_eq_single (topI N) (fun b _ hb => absurd (eq_topI b) hb) (by simp)]
  simp only [Pi.single_eq_same, mul_one]
  exact Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ indices_bij) _

/-- Sign coefficient of the wedge product of two basis elements. -/
noncomputable def cf {k m : ℕ} (I : WedgeIndex (k + m) k) (J : WedgeIndex (k + m) m) : ℝ :=
  if h : Disjoint (toPC I).val (toPC J).val then (((permOfDisjoint h).sign : ℤ) : ℝ) else 0

lemma basis_mul {k m : ℕ} (I : WedgeIndex (k + m) k) (J : WedgeIndex (k + m) m) :
    ExteriorAlgebra.ιMulti_family ℝ k (eB (k + m)) (toPC I) *
      ExteriorAlgebra.ιMulti_family ℝ m (eB (k + m)) (toPC J) = cf I J • tau (k + m) := by
  by_cases h : Disjoint (toPC I).val (toPC J).val
  · rw [ExteriorAlgebra.ιMulti_family_mul_of_disjoint _ _ _ _ h, cf, dif_pos h, tau,
      ← eq_topPC (disjUnion h), Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  · rw [ExteriorAlgebra.ιMulti_family_mul_of_not_disjoint _ _ _ _ h, cf, dif_neg h, zero_smul]

noncomputable def pairing {k m : ℕ} (x : WedgeIndex (k + m) k → ℝ) (y : WedgeIndex (k + m) m → ℝ) :
    ℝ := ∑ I, ∑ J, x I * y J * cf I J

lemma OM_mul {k m : ℕ} (x : WedgeIndex (k + m) k → ℝ) (y : WedgeIndex (k + m) m → ℝ) :
    OM x * OM y = pairing x y • tau (k + m) := by
  rw [OM_eq_sum, OM_eq_sum, Finset.sum_mul_sum, pairing, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [smul_mul_smul_comm, basis_mul, smul_smul]

lemma pairing_act {k m : ℕ} (g : Matrix.GeneralLinearGroup (Fin (k + m)) ℝ)
    (x : WedgeIndex (k + m) k → ℝ) (y : WedgeIndex (k + m) m → ℝ) :
    pairing (act g x) (act g y) = (g : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).det * pairing x y := by
  have h := OM_mul (act g x) (act g y)
  rw [OM_act, OM_act, ← map_mul, OM_mul, map_smul, map_tau, smul_smul] at h
  exact (smul_left_injective ℝ (tau_ne_zero (k + m)) h).symm.trans (by ring)

noncomputable def Phi {k m : ℕ} (y : WedgeIndex (k + m) m → ℝ) : WedgeIndex (k + m) k → ℝ :=
  fun I => ∑ J, y J * cf I J

lemma pairing_eq {k m : ℕ} (x : WedgeIndex (k + m) k → ℝ) (y : WedgeIndex (k + m) m → ℝ) :
    pairing x y = ∑ I, x I * Phi y I := by
  simp only [pairing, Phi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

lemma Phi_act {k m : ℕ} (g : Matrix.GeneralLinearGroup (Fin (k + m)) ℝ)
    (y : WedgeIndex (k + m) m → ℝ) (I0 : WedgeIndex (k + m) k) :
    Phi (act g y) I0 = (g : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).det *
      ∑ I, (((g⁻¹ : Matrix.GeneralLinearGroup (Fin (k + m)) ℝ) :
        Matrix (Fin (k + m)) (Fin (k + m)) ℝ).submatrix (indices I) (indices I0)).det * Phi y I := by
  classical
  have h1 : Phi (act g y) I0 = pairing (Pi.single I0 1) (act g y) := by
    rw [pairing_eq, Finset.sum_eq_single I0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have h2 : (Pi.single I0 1 : WedgeIndex (k + m) k → ℝ) = act g (act g⁻¹ (Pi.single I0 1)) := by
    rw [← act_mul', mul_inv_cancel, act_one']
  rw [h1, h2, pairing_act, pairing_eq]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [act, Finset.sum_eq_single I0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

noncomputable def PhiL (k m : ℕ) :
    (WedgeIndex (k + m) m → ℝ) →ₗ[ℝ] (WedgeIndex (k + m) k → ℝ) where
  toFun := Phi
  map_add' y z := by
    funext I; simp only [Phi, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c y := by
    funext I; simp only [Phi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => by ring

/-- Complement of an index set. -/
def complI {k m : ℕ} (J : WedgeIndex (k + m) m) : WedgeIndex (k + m) k :=
  ⟨J.1ᶜ, by rw [Finset.card_compl, J.2]; simp⟩

lemma cf_compl_ne {k m : ℕ} (J : WedgeIndex (k + m) m) : cf (complI J) J ≠ 0 := by
  have h : Disjoint (toPC (complI J)).val (toPC J).val := by
    show Disjoint J.1ᶜ J.1
    exact disjoint_compl_left
  rw [cf, dif_pos h]
  rcases Int.units_eq_one_or (permOfDisjoint h).sign with h1 | h1 <;> rw [h1] <;> norm_num

lemma cf_compl_eq_zero {k m : ℕ} (J J' : WedgeIndex (k + m) m) (hJ : J' ≠ J) :
    cf (complI J) J' = 0 := by
  have h : ¬ Disjoint (toPC (complI J)).val (toPC J').val := by
    show ¬ Disjoint J.1ᶜ J'.1
    intro hd
    apply hJ
    have hsub : J'.1 ⊆ J.1 := by
      intro a ha
      by_contra hna
      exact Finset.disjoint_left.1 hd (Finset.mem_compl.2 hna) ha
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [J.2, J'.2]))
  rw [cf, dif_neg h]

lemma Phi_injective (k m : ℕ) : Function.Injective (PhiL k m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  funext J
  have h := congrFun hy (complI J)
  change ∑ J', y J' * cf (complI J) J' = 0 at h
  rw [Finset.sum_eq_single J] at h
  · exact (mul_eq_zero.1 h).resolve_right (cf_compl_ne J)
  · intro b _ hb; rw [cf_compl_eq_zero J b hb, mul_zero]
  · simp

lemma Phi_surjective (k m : ℕ) : Function.Surjective (PhiL k m) := by
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact Phi_injective k m
  · rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, card_wedge',
      card_wedge', Nat.choose_symm_add]

lemma finite_dual (k m : ℕ) (hm : m ≠ 0)
    (hfin : (Set.range (orbit (n := k + m) (k := k))).Finite) :
    (Set.range (orbit (n := k + m) (k := m))).Finite := by
  obtain ⟨S, hS, hSx⟩ := nf_of_finite hfin
  choose pre hpre using Phi_surjective k m
  let F : (WedgeIndex (k + m) k → ℝ) × Bool → (WedgeIndex (k + m) m → ℝ) :=
    fun p => if p.2 then pre p.1 else -(pre p.1)
  refine finite_of_nf ((hS.prod (Set.finite_univ (α := Bool))).image F) fun y => ?_
  obtain ⟨s, hs, h, hh⟩ := hSx (Phi y)
  have hdt : (Matrix.transpose (h : Matrix (Fin (k + m)) (Fin (k + m)) ℝ)).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit |>.ne_zero
  set g := (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdt)⁻¹ with hg
  have hgi : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin (k + m)) ℝ) :
      Matrix (Fin (k + m)) (Fin (k + m)) ℝ) = Matrix.transpose (h : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) := by
    rw [hg, inv_inv]; rfl
  have hdet : (g : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  have key : act g (pre s) = (g : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).det • y := by
    apply Phi_injective k m
    change Phi (act g (pre s)) = Phi ((g : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).det • y)
    funext I0
    rw [Phi_act, hgi]
    have hp : Phi (pre s) = s := hpre s
    rw [hp]
    have := (PhiL k m).map_smul (g : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).det y
    change Phi _ = _ • Phi y at this
    rw [this, Pi.smul_apply, smul_eq_mul, hh]
    congr 1
    rw [act]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Matrix.det_transpose]
    rfl
  have hy : y = ((g : Matrix (Fin (k + m)) (Fin (k + m)) ℝ).det)⁻¹ • act g (pre s) := by
    rw [key, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  rcases smul_mem_orbit hm _ (inv_ne_zero hdet) (act g (pre s)) with h1 | h1
  · refine ⟨pre s, ⟨(s, true), ⟨hs, Set.mem_univ _⟩, rfl⟩, ?_⟩
    rw [hy]
    exact mem_orbit_trans ⟨g, rfl⟩ h1
  · refine ⟨-(pre s), ⟨(s, false), ⟨hs, Set.mem_univ _⟩, rfl⟩, ?_⟩
    rw [hy]
    rw [← act_neg] at h1
    exact mem_orbit_trans ⟨g, rfl⟩ h1

end OMA.X426W1

namespace OMA.X426W1

open OMA.X391W3 Module Set.powersetCard

/-! ### `k = 2`: alternating bilinear forms -/

lemma skew_of_alt {W : Type} [AddCommGroup W] [Module ℝ W] (β : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (halt : ∀ w, β w w = 0) (a b : W) : β a b = - β b a := by
  have := halt (a + b)
  simp only [map_add, LinearMap.add_apply, halt a, halt b] at this
  linarith

def T3 (r : ℝ) : Prop := r = -1 ∨ r = 0 ∨ r = 1

theorem alt_basis (d : ℕ) : ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ W = d → ∀ β : W →ₗ[ℝ] W →ₗ[ℝ] ℝ, (∀ w, β w w = 0) →
    ∃ (ι : Type) (_ : Fintype ι) (c : Basis ι ℝ W), ∀ i j, T3 (β (c i) (c j)) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro W _ _ _ hd β halt
  by_cases hz : ∀ u v, β u v = 0
  · exact ⟨_, inferInstance, Module.finBasis ℝ W, fun i j => Or.inr (Or.inl (hz _ _))⟩
  push Not at hz
  obtain ⟨u, v0, huv⟩ := hz
  set v := (β u v0)⁻¹ • v0 with hv
  have h1 : β u v = 1 := by rw [hv, map_smul, smul_eq_mul, inv_mul_cancel₀ huv]
  have h2 : β v u = -1 := by rw [skew_of_alt β halt, h1]
  have huu := halt u
  have hvv := halt v
  let P : W →ₗ[ℝ] ℝ × ℝ := LinearMap.prod (β u) (β v)
  let K := LinearMap.ker P
  have hmemK : ∀ w : W, w ∈ K ↔ β u w = 0 ∧ β v w = 0 := by
    intro w; simp [K, P, LinearMap.mem_ker]
  have hsurj : Function.Surjective P := by
    rintro ⟨a, b⟩
    refine ⟨a • v - b • u, ?_⟩
    simp [P, h1, h2, huu, hvv]
  have hrank : finrank ℝ K + 2 = d := by
    have := LinearMap.finrank_range_add_finrank_ker P
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_self] at this
    exact (by omega : finrank ℝ (LinearMap.ker P) + 2 = d)
  obtain ⟨ι, hι, cK, hcK⟩ := ih (finrank ℝ K) (by omega) K rfl (β.compl₁₂ K.subtype K.subtype)
    (fun w => halt w)
  have hkK : ∀ i, β u (cK i : W) = 0 ∧ β v (cK i : W) = 0 := fun i => (hmemK _).1 (cK i).2
  let f : Fin 2 ⊕ ι → W := Sum.elim ![u, v] (fun i => (cK i : W))
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hg
    simp only [f, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have e1 := congrArg (β u) hg
    have e2 := congrArg (β v) hg
    simp only [map_add, map_sum, map_smul, smul_eq_mul, h1, h2, huu, hvv, hkK, map_zero,
      mul_zero, mul_one, zero_add, add_zero, Finset.sum_const_zero] at e1 e2
    have g0 : g (Sum.inl 0) = 0 := by linarith
    have g1 : g (Sum.inl 1) = 0 := by linarith
    rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg
    have hrest : ∑ i, g (Sum.inr i) • cK i = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa using hg
    have := Fintype.linearIndependent_iff.1 cK.linearIndependent _ hrest
    rintro (a | i)
    · fin_cases a
      · exact g0
      · exact g1
    · exact this i
  have hcard : Fintype.card (Fin 2 ⊕ ι) = finrank ℝ W := by
    rw [Fintype.card_sum, Fintype.card_fin, ← Module.finrank_eq_card_basis cK]; omega
  refine ⟨Fin 2 ⊕ ι, inferInstance, basisOfLinearIndependentOfCardEqFinrank' f hli hcard, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rintro (a | i) (b | j)
  · fin_cases a <;> fin_cases b <;> simp [f, T3, h1, h2, huu, hvv]
  · fin_cases a <;> simp [f, T3, hkK]
  · have e1 := skew_of_alt β halt (cK i : W) u
    have e2 := skew_of_alt β halt (cK i : W) v
    fin_cases b <;> simp [f, T3, e1, e2, hkK]
  · simpa [f] using hcK i j

lemma upd0 {W : Type} (a b c : W) : Function.update ![a, b] 0 c = ![c, b] := by
  funext i; fin_cases i <;> simp

lemma upd1 {W : Type} (a b c : W) : Function.update ![a, b] 1 c = ![a, c] := by
  funext i; fin_cases i <;> simp

noncomputable def bil {W : Type} [AddCommGroup W] [Module ℝ W] (f : W [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => f ![a, b])
    (fun a a' b => by
      have := f.map_update_add ![a, b] 0 a a'
      simpa only [upd0] using this)
    (fun c a b => by
      have := f.map_update_smul ![a, b] 0 c a
      simpa only [upd0] using this)
    (fun a b b' => by
      have := f.map_update_add ![a, b] 1 b b'
      simpa only [upd1] using this)
    (fun c a b => by
      have := f.map_update_smul ![a, b] 1 c b
      simpa only [upd1] using this)

lemma finite_two (n : ℕ) : (Set.range (orbit (n := n) (k := 2))).Finite := by
  classical
  refine finite_of_nfSet fun x => ?_
  let L : ⋀[ℝ]^2 (Module.Dual ℝ (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    (exteriorPower.pairingDual ℝ (Fin n → ℝ) 2).flip (om x)
  let f := L.compAlternatingMap (exteriorPower.ιMulti ℝ 2)
  obtain ⟨ι, hι, c, hc⟩ := alt_basis _ (Module.Dual ℝ (Fin n → ℝ)) rfl (bil f) (fun w => by
    show f ![w, w] = 0
    exact f.map_eq_zero_of_eq ![w, w] (i := 0) (j := 1) rfl (by decide))
  have hcard : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis c, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  let c' := c.reindex (Fintype.equivFinOfCardEq hcard)
  have hc' : ∀ i j, T3 (bil f (c' i) (c' j)) := by
    intro i j; simp only [c', Basis.reindex_apply]; exact hc _ _
  let b : Basis (Fin n) ℝ (Fin n → ℝ) :=
    c'.dualBasis.map (Module.evalEquiv ℝ (Fin n → ℝ)).symm
  have hb : ∀ i, b.coord i = c' i := by
    intro i
    refine b.ext fun j => ?_
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    have : c' i (b j) = c'.dualBasis j (c' i) := by
      simp only [b, Basis.map_apply]
      conv_rhs => rw [← (Module.evalEquiv ℝ (Fin n → ℝ)).apply_symm_apply (c'.dualBasis j)]
      rfl
    rw [this, Basis.dualBasis_apply_self]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  refine ⟨fun I => (b.exteriorPower 2).repr (om x) (toPC I), mem_nfSet.2 fun I => ?_,
    mem_orbit_of_basis b fun I => rfl⟩
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual, exteriorPower.ιMulti_family]
  have hcomp : b.coord ∘ (ofFinEmbEquiv.symm (toPC I)) =
      ![c' (ofFinEmbEquiv.symm (toPC I) 0), c' (ofFinEmbEquiv.symm (toPC I) 1)] := by
    funext a; fin_cases a <;> simp [hb]
  rw [hcomp]
  exact hc' _ _

end OMA.X426W1

namespace OMA.X426W1

open OMA.X391W3

/-- Finiteness of orbits for `k ≤ 2` or `k ≥ n - 2`. -/
lemma finite_easy (n k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ n) (hc : k ≤ 2 ∨ n ≤ k + 2) :
    (Set.range (orbit (n := n) (k := k))).Finite := by
  rcases hc with hc | hc
  · interval_cases k
    · exact finite_one n
    · exact finite_two n
  · obtain h | h | h : n = k ∨ n = k + 1 ∨ n = k + 2 := by omega
    · subst h; exact finite_top n h1
    · obtain ⟨m, rfl, rfl⟩ : ∃ m, n = 1 + m ∧ k = m := ⟨k, by omega, rfl⟩
      exact finite_dual 1 _ (by omega) (finite_one _)
    · obtain ⟨m, rfl, rfl⟩ : ∃ m, n = 2 + m ∧ k = m := ⟨k, by omega, rfl⟩
      exact finite_dual 2 _ (by omega) (finite_two _)

/-- Reduction of the problem to finiteness of `GL`-orbits on real trivectors in dimensions
`6`, `7`, `8`. -/
theorem reduction_trivectors
    (h6 : (Set.range (orbit (n := 6) (k := 3))).Finite)
    (h7 : (Set.range (orbit (n := 7) (k := 3))).Finite)
    (h8 : (Set.range (orbit (n := 8) (k := 3))).Finite) :
    type_of% @OMA.S_mo_499644.main := by
  apply reduction
  intro n k h1 hk hc h84
  by_cases he : k ≤ 2 ∨ n ≤ k + 2
  · exact finite_easy n k h1 hk he
  push Not at he
  have hn : n ≤ 8 := by omega
  obtain h | h | h | h | h : (n = 6 ∧ k = 3) ∨ (n = 7 ∧ k = 3) ∨ (n = 7 ∧ k = 4) ∨
      (n = 8 ∧ k = 3) ∨ (n = 8 ∧ k = 5) := by omega
  · obtain ⟨rfl, rfl⟩ := h; exact h6
  · obtain ⟨rfl, rfl⟩ := h; exact h7
  · obtain ⟨rfl, rfl⟩ := h; exact finite_dual 3 4 (by omega) h7
  · obtain ⟨rfl, rfl⟩ := h; exact h8
  · obtain ⟨rfl, rfl⟩ := h; exact finite_dual 3 5 (by omega) h8

end OMA.X426W1

/-! shared definitions for X431 (all parts) -/
namespace OMA.X431
open OMA.S_mo_499644

noncomputable def dact {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ) :
    WedgeIndex n 3 → ℝ :=
  fun I => ∑ J, (∑ r : Fin 3, (((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I)
    (indices J)).updateRow r (fun c => A (indices I r) (indices J c))).det) * x J

noncomputable def mu0 {n : ℕ} (y f : WedgeIndex n 3 → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => dact (Matrix.single i j (1 : ℝ)) y ⬝ᵥ f

noncomputable def mu {n : ℕ} (y f : WedgeIndex n 3 → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  mu0 y f - ((1 / 3 : ℝ) * (y ⬝ᵥ f)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- contraction property of a slice at every point -/
def SliceProp (n : ℕ) : Prop :=
  ∀ y : WedgeIndex n 3 → ℝ, ∃ B : Matrix (Fin n) (Fin n) ℝ, dact B y = 0 ∧
    ∀ v : WedgeIndex n 3 → ℝ, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (let R : (WedgeIndex n 3 → ℝ) → (WedgeIndex n 3 → ℝ) := dact B
       let v1 := R v - (4 : ℝ) • v
       let v2 := R v1 - (3 : ℝ) • v1
       R v2 - (2 : ℝ) • v2) = dact A y

/-- statement of part B1 -/
def B1Prop (n : ℕ) : Prop :=
  ∀ y f : WedgeIndex n 3 → ℝ, dact (mu y f).transpose y = (2 : ℝ) • y →
    ∀ z : WedgeIndex n 3 → ℝ, (∀ A : Matrix (Fin n) (Fin n) ℝ, dact A y ⬝ᵥ z = 0) →
      (let D : (WedgeIndex n 3 → ℝ) → (WedgeIndex n 3 → ℝ) := dact (mu y f)
       let z1 := D z + (2 : ℝ) • z
       let z2 := D z1 + z1
       D z2) = 0

/-- statement of part B2 -/
def B2Prop (n : ℕ) : Prop :=
  ∀ y : WedgeIndex n 3 → ℝ, ∃ f : WedgeIndex n 3 → ℝ, dact (mu y f).transpose y = (2 : ℝ) • y

end OMA.X431

section
open Matrix OMA.S_mo_499644 OMA.X431

namespace OMA.X431A
open Filter Topology

section abstractPart

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma exists_pq (l : E →L[ℝ] V) : ∃ (p : V →L[ℝ] V) (q : V →L[ℝ] E),
    (∀ A, p (l A) = 0) ∧ (∀ u, l (q u) = u - p u) := by
  obtain ⟨h, hh⟩ := LinearMap.exists_rightInverse_of_surjective
    (l : E →ₗ[ℝ] V).rangeRestrict (LinearMap.range_rangeRestrict _)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.range (l : E →ₗ[ℝ] V)).subtype (Submodule.ker_subtype _)
  have hh' : ∀ x, l (h x) = x := by
    intro x
    have := congrArg Subtype.val (LinearMap.congr_fun hh x)
    simpa using this
  have hπ' : ∀ A, (π (l A) : V) = l A := by
    intro A
    have := congrArg Subtype.val (LinearMap.congr_fun hπ ⟨l A, ⟨A, rfl⟩⟩)
    simpa using this
  let q : V →L[ℝ] E := LinearMap.toContinuousLinearMap (h ∘ₗ π)
  have hq : ∀ u, l (q u) = π u := fun u => hh' _
  refine ⟨ContinuousLinearMap.id ℝ V - l.comp q, q, fun A => ?_, fun u => ?_⟩
  · simp [hq, hπ']
  · simp

lemma exp_eig (G R : V →L[ℝ] V) (j : ℝ) (h : ∀ v, G (R v) = j • G v) (t : ℝ) (v : V) :
    G (NormedSpace.exp (t • R) v) = Real.exp (j * t) • G v := by
  have hpow : ∀ k : ℕ, ∀ v, G ((R ^ k) v) = j ^ k • G v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ, mul_apply_eq_comp, ih, h, smul_smul, pow_succ]
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (t • R) ^ k)) (NormedSpace.exp (t • R)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • R)
  have h2 : HasSum (fun k : ℕ => G (((k.factorial : ℝ)⁻¹ • (t • R) ^ k) v))
      (G (NormedSpace.exp (t • R) v)) :=
    (h1.mapL ((ContinuousLinearMap.apply ℝ V v))).mapL G
  have h3 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (j * t) ^ k)) (NormedSpace.exp (j * t)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (j * t)
  have h4 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (j * t) ^ k) • G v)
      (NormedSpace.exp (j * t) • G v) := h3.smul_const _
  rw [Real.exp_eq_exp_ℝ]
  refine h2.unique ?_
  convert h4 using 2 with k
  simp only [smul_pow, _root_.smul_apply, map_smul, hpow, smul_smul, smul_eq_mul]
  congr 1
  rw [mul_pow]; ring

/-- expansion transverse to the orbit -/
lemma expansion (p R : V →L[ℝ] V) (hpR : ∀ v, p (R (p v)) = p (R v))
    (hc : ∀ v, p (R (R (R v)) - (9 : ℝ) • R (R v) + (26 : ℝ) • R v - (24 : ℝ) • v) = 0)
    (hpp : ∀ v, p (p v) = p v) :
    ∃ t : ℝ, ∀ s, p s = s → 3 * ‖s‖ ≤ ‖p (NormedSpace.exp (t • R) s)‖ := by
  let Q : ℝ → ℝ → V →L[ℝ] V := fun a b =>
    p.comp (R.comp R - a • R + b • ContinuousLinearMap.id ℝ V)
  have hQ : ∀ a b v, Q a b v = p (R (R v)) - a • p (R v) + b • p v := by
    intro a b v; simp [Q]
  have hQp : ∀ a b v, Q a b (p v) = Q a b v := by
    intro a b v
    rw [hQ, hQ, hpR v, hpp, ← hpR (R (p v)), hpR v, hpR (R v)]
  have hc' : ∀ v, p (R (R (R v))) = (9 : ℝ) • p (R (R v)) - (26 : ℝ) • p (R v) + (24 : ℝ) • p v := by
    intro v
    have := hc v
    simp only [map_sub, map_add, map_smul] at this
    rw [← sub_eq_zero, ← this]; abel
  have e2 := fun t v => exp_eig (Q 7 12) R 2 (fun v => by
    rw [hQ, hQ, hc' v]; module) t v
  have e3 := fun t v => exp_eig (Q 6 8) R 3 (fun v => by
    rw [hQ, hQ, hc' v]; module) t v
  have e4 := fun t v => exp_eig (Q 5 6) R 4 (fun v => by
    rw [hQ, hQ, hc' v]; module) t v
  set K := ‖Q 7 12‖ + ‖Q 6 8‖ + ‖Q 5 6‖ + 1 with hK
  have hKpos : 0 < K := by positivity
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ 3 * K ≤ Real.exp (2 * t) := by
    refine ⟨3 * K, by positivity, ?_⟩
    have := Real.add_one_le_exp (2 * (3 * K))
    nlinarith
  refine ⟨t, fun s hs => ?_⟩
  set w := NormedSpace.exp (t • R) s with hw
  have hdec : s = Real.exp (-(2 * t)) • ((1 / 2 : ℝ) • Q 7 12 (p w)) -
      Real.exp (-(3 * t)) • Q 6 8 (p w) + Real.exp (-(4 * t)) • ((1 / 2 : ℝ) • Q 5 6 (p w)) := by
    rw [hQp, hQp, hQp, hw, e2, e3, e4]
    simp only [smul_smul]
    have h2 : Real.exp (-(2 * t)) * (1 / 2 * Real.exp (2 * t)) = 1 / 2 := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    have h3 : Real.exp (-(3 * t)) * Real.exp (3 * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h4 : Real.exp (-(4 * t)) * (1 / 2 * Real.exp (4 * t)) = 1 / 2 := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    rw [h2, h3, h4, hQ, hQ, hQ, hs]
    module
  have b : ∀ a b : ℝ, ‖Q a b (p w)‖ ≤ ‖Q a b‖ * ‖p w‖ := fun a b => (Q a b).le_opNorm _
  have x2 : Real.exp (-(3 * t)) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.2 (by linarith)
  have x3 : Real.exp (-(4 * t)) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.2 (by linarith)
  have x1 : 0 < Real.exp (-(2 * t)) := Real.exp_pos _
  have hn : ‖s‖ ≤ Real.exp (-(2 * t)) * (K * ‖p w‖) := by
    have h1 : ‖s‖ ≤ Real.exp (-(2 * t)) * ((1 / 2 : ℝ) * ‖Q 7 12 (p w)‖) +
      Real.exp (-(3 * t)) * ‖Q 6 8 (p w)‖ + Real.exp (-(4 * t)) * ((1 / 2 : ℝ) * ‖Q 5 6 (p w)‖) := by
      conv_lhs => rw [hdec]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_smul, norm_smul]; simp
      · rw [norm_smul]; simp
      · rw [norm_smul, norm_smul]; simp
    have h2 : Real.exp (-(3 * t)) * ‖Q 6 8 (p w)‖ ≤ Real.exp (-(2 * t)) * ‖Q 6 8 (p w)‖ := by
      gcongr
    have h3 : Real.exp (-(4 * t)) * ((1 / 2 : ℝ) * ‖Q 5 6 (p w)‖) ≤
        Real.exp (-(2 * t)) * ((1 / 2 : ℝ) * ‖Q 5 6 (p w)‖) := by
      gcongr
    refine h1.trans ((add_le_add (add_le_add le_rfl h2) h3).trans ?_)
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ x1.le
    have b1 := b 7 12
    have b2 := b 6 8
    have b3 := b 5 6
    have n1 := norm_nonneg (Q 7 12 (p w))
    have n3 := norm_nonneg (Q 5 6 (p w))
    have n4 := norm_nonneg (p w)
    rw [hK]
    nlinarith
  have hfin : Real.exp (2 * t) * ‖s‖ ≤ K * ‖p w‖ := by
    calc Real.exp (2 * t) * ‖s‖ ≤ Real.exp (2 * t) * (Real.exp (-(2 * t)) * (K * ‖p w‖)) := by
          gcongr
      _ = K * ‖p w‖ := by
          rw [← mul_assoc, ← Real.exp_add]; simp
  have : 3 * K * ‖s‖ ≤ K * ‖p w‖ := (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans hfin
  nlinarith

end abstractPart

section abstractPart

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- local slice at `y` -/
lemma slice (r : V → V → Prop) (hr : Equivalence r) (Φ : E × V → V) (l : E →L[ℝ] V) (y : V)
    (h0 : Φ (0, y) = y)
    (hΦ : HasStrictFDerivAt Φ (l.coprod (ContinuousLinearMap.id ℝ V)) (0, y))
    (hΦr : ∀ᶠ A in 𝓝 (0 : E), ∀ v, r v (Φ (A, v)))
    (p : V →L[ℝ] V) (q : V →L[ℝ] E) (hq : ∀ u, l (q u) = u - p u) :
    ∃ g : V → V, g y = 0 ∧ HasFDerivAt g (ContinuousLinearMap.id ℝ V) y ∧
      ∀ᶠ v in 𝓝 y, r v (y + p (g v)) := by
  let ψ : V → V := fun u => Φ (q u, y + p u)
  have hin : HasStrictFDerivAt (fun u : V => (q u, y + p u)) (q.prod p) 0 :=
    q.hasStrictFDerivAt.prodMk (p.hasStrictFDerivAt.const_add y)
  have hψ : HasStrictFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) 0 := by
    have h1 : HasStrictFDerivAt Φ (l.coprod (ContinuousLinearMap.id ℝ V))
        ((fun u : V => (q u, y + p u)) 0) := by simpa using hΦ
    have h2 := h1.comp 0 hin
    convert h2 using 1
    ext u
    simp [hq]
  have hψ0 : ψ 0 = y := by simp [ψ, h0]
  refine ⟨hψ.localInverse ψ _ 0, ?_, ?_, ?_⟩
  · have := hψ.localInverse_apply_image
    rwa [hψ0] at this
  · have := hψ.to_localInverse.hasFDerivAt
    rw [hψ0] at this
    simpa using this
  · have h1 := hψ.eventually_right_inverse
    have h2 := hψ.localInverse_tendsto
    rw [hψ0] at h1 h2
    have h3 : Tendsto (fun v => q (hψ.localInverse ψ _ 0 v)) (𝓝 y) (𝓝 0) := by
      have := (q.continuous.tendsto 0).comp h2
      rw [map_zero] at this
      exact this
    filter_upwards [h1, h3.eventually hΦr] with v hv1 hv2
    have h4 := hv2 (y + p (hψ.localInverse ψ _ 0 v))
    have h5 : Φ (q (hψ.localInverse ψ _ 0 v), y + p (hψ.localInverse ψ _ 0 v)) = v := hv1
    rw [h5] at h4
    exact hr.symm h4

omit [FiniteDimensional ℝ V] in
/-- ranks go up transversally -/
lemma rank_up (L : E →L[ℝ] V →L[ℝ] V) (y : V) (p : V →L[ℝ] V) (q : V →L[ℝ] E)
    (hp : ∀ A, p (L A y) = 0) (hq : ∀ u, L (q u) y = u - p u)
    (R : V →L[ℝ] V) (hRy : R y = 0) (hRz : ∀ z, ∃ A, R z = L A z)
    (hpR : ∀ v, p (R (p v)) = p (R v))
    (hc : ∀ v, p (R (R (R v)) - (9 : ℝ) • R (R v) + (26 : ℝ) • R v - (24 : ℝ) • v) = 0) :
    ∃ ε > 0, ∀ s, p s = s → s ≠ 0 → ‖s‖ ≤ ε →
      Module.finrank ℝ (LinearMap.range ((L.flip y : E →L[ℝ] V) : E →ₗ[ℝ] V)) <
      Module.finrank ℝ (LinearMap.range ((L.flip (y + s) : E →L[ℝ] V) : E →ₗ[ℝ] V)) := by
  set K1 := ‖L‖ * ‖q‖ + 1 with hK1
  set K2 := ‖p.comp (R.comp R)‖ + 9 * ‖p.comp R‖ + 26 with hK2
  have hK1p : 0 < K1 := by positivity
  have hK2p : 0 < K2 := by positivity
  set K3 := K2 * (‖p‖ + 1) * K1 * (2 * (‖R‖ + 1)) with hK3
  have hK3p : 0 < K3 := by positivity
  have hLq : ∀ u s, ‖L (q u) s‖ ≤ K1 * ‖u‖ * ‖s‖ := by
    intro u s
    calc ‖L (q u) s‖ ≤ ‖L (q u)‖ * ‖s‖ := (L (q u)).le_opNorm s
      _ ≤ (‖L‖ * ‖q u‖) * ‖s‖ := by gcongr; exact L.le_opNorm _
      _ ≤ (‖L‖ * (‖q‖ * ‖u‖)) * ‖s‖ := by gcongr; exact q.le_opNorm _
      _ ≤ K1 * ‖u‖ * ‖s‖ := by
        rw [hK1, ← mul_assoc ‖L‖]; gcongr; linarith
  refine ⟨min (1 / (2 * K1)) (1 / K3), by positivity, fun s hps hs0 hs => ?_⟩
  have hs1 : K1 * ‖s‖ ≤ 1 / 2 := by
    have := hs.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hs2 : K3 * ‖s‖ ≤ 1 := by
    have := hs.trans (min_le_right _ _)
    rw [le_div_iff₀ hK3p] at this
    linarith
  set T := LinearMap.range ((L.flip y : E →L[ℝ] V) : E →ₗ[ℝ] V) with hT
  set T' := LinearMap.range ((L.flip (y + s) : E →L[ℝ] V) : E →ₗ[ℝ] V) with hT'
  have hpT : ∀ u ∈ T, p u = 0 := by
    rintro _ ⟨A, rfl⟩; exact hp A
  -- the comparison map
  let h : V →ₗ[ℝ] V := (((L.flip (y + s)).comp q : V →L[ℝ] V) : V →ₗ[ℝ] V)
  have hh : ∀ u, h u = L (q u) (y + s) := fun u => rfl
  have hhu : ∀ u, p u = 0 → h u = u + L (q u) s := by
    intro u hu; rw [hh, map_add, hq, hu, sub_zero]
  have hlow : ∀ u, p u = 0 → ‖u‖ ≤ 2 * ‖h u‖ := by
    intro u hu
    have h1 : u = h u - L (q u) s := by rw [hhu u hu]; abel
    have h2 : ‖u‖ ≤ ‖h u‖ + ‖L (q u) s‖ := by
      conv_lhs => rw [h1]
      exact norm_sub_le _ _
    have h3 := hLq u s
    have h4 : K1 * ‖u‖ * ‖s‖ ≤ 1 / 2 * ‖u‖ := by
      calc K1 * ‖u‖ * ‖s‖ = (K1 * ‖s‖) * ‖u‖ := by ring
        _ ≤ _ := by gcongr
    linarith
  have hinj : Function.Injective (h.domRestrict T) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, hu⟩ h0
    have h1 : h u = 0 := h0
    have h2 := hlow u (hpT u hu)
    rw [h1, norm_zero, mul_zero] at h2
    exact Subtype.ext (norm_le_zero_iff.1 h2)
  have hfr : Module.finrank ℝ (T.map h) = Module.finrank ℝ T := by
    rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict]
  have hle : T.map h ≤ T' := by
    rintro _ ⟨u, -, rfl⟩
    exact ⟨q u, rfl⟩
  have hle' := Submodule.finrank_mono hle
  rw [hfr] at hle'
  refine lt_of_le_of_ne hle' fun heq => ?_
  have hEq : T.map h = T' := Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, heq])
  obtain ⟨A, hA⟩ := hRz (y + s)
  have hmem : R s ∈ T.map h := by
    rw [hEq]
    refine ⟨A, ?_⟩
    have : R (y + s) = R s := by rw [map_add, hRy, zero_add]
    rw [← this, hA]; rfl
  obtain ⟨u, hu, hus⟩ := hmem
  have hu0 := hpT u hu
  have b1 : ‖u‖ ≤ 2 * (‖R‖ * ‖s‖) := by
    refine (hlow u hu0).trans ?_
    rw [hus]; gcongr; exact R.le_opNorm _
  have b2 : p (R s) = p (L (q u) s) := by
    rw [← hus, hhu u hu0, map_add, hu0, zero_add]
  have b3 : ‖p (R s)‖ ≤ ‖p‖ * (K1 * ‖u‖ * ‖s‖) := by
    rw [b2]; refine (p.le_opNorm _).trans ?_
    gcongr; exact hLq u s
  have b4 : (24 : ℝ) • s = (p.comp (R.comp R)) (p (R s)) - (9 : ℝ) • (p.comp R) (p (R s)) +
      (26 : ℝ) • p (R s) := by
    have := hc s
    simp only [map_sub, map_add, map_smul, hps] at this
    simp only [ContinuousLinearMap.comp_apply]
    have e1 : p (R (p (R s))) = p (R (R s)) := hpR (R s)
    have e2 : p (R (R (p (R s)))) = p (R (R (R s))) := by
      rw [← hpR (R (p (R s))), e1, hpR]
    rw [e1, e2, ← sub_eq_zero, ← neg_eq_zero, ← this]
    abel
  have b5 : 24 * ‖s‖ ≤ K2 * ‖p (R s)‖ := by
    have : ‖(24 : ℝ) • s‖ = 24 * ‖s‖ := by rw [norm_smul]; simp
    rw [← this, b4]
    refine (norm_add_le _ _).trans ?_
    have c1 := norm_sub_le ((p.comp (R.comp R)) (p (R s))) ((9 : ℝ) • (p.comp R) (p (R s)))
    have c2 := (p.comp (R.comp R)).le_opNorm (p (R s))
    have c3 := (p.comp R).le_opNorm (p (R s))
    have c4 : ‖(9 : ℝ) • (p.comp R) (p (R s))‖ = 9 * ‖(p.comp R) (p (R s))‖ := by
      rw [norm_smul]; simp
    have c5 : ‖(26 : ℝ) • p (R s)‖ = 26 * ‖p (R s)‖ := by rw [norm_smul]; simp
    rw [c4] at c1
    rw [c5, hK2]
    nlinarith
  have hsp : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have b6 : 24 * ‖s‖ ≤ (K3 * ‖s‖) * ‖s‖ := by
    calc 24 * ‖s‖ ≤ K2 * ‖p (R s)‖ := b5
      _ ≤ K2 * (‖p‖ * (K1 * (2 * (‖R‖ * ‖s‖)) * ‖s‖)) := by
        gcongr; exact b3.trans (by gcongr)
      _ ≤ K2 * ((‖p‖ + 1) * (K1 * (2 * ((‖R‖ + 1) * ‖s‖)) * ‖s‖)) := by
        gcongr <;> linarith
      _ = (K3 * ‖s‖) * ‖s‖ := by rw [hK3]; ring
  nlinarith

end abstractPart

section abstractPart

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma exp_fix (R : V →L[ℝ] V) (y : V) (h : R y = 0) (t : ℝ) :
    NormedSpace.exp (t • R) y = y := by
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (t • R) ^ k)) (NormedSpace.exp (t • R)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • R)
  have h2 : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (t • R) ^ k) y)
      (NormedSpace.exp (t • R) y) := h1.mapL ((ContinuousLinearMap.apply ℝ V y))
  refine h2.unique ?_
  have h3 := hasSum_single (f := fun k : ℕ => ((k.factorial : ℝ)⁻¹ • (t • R) ^ k) y) 0 (by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ, _root_.smul_apply, mul_apply_eq_comp, _root_.smul_apply, h, smul_zero, map_zero,
      smul_zero])
  simpa using h3

omit [FiniteDimensional ℝ V] in
/-- return map estimates -/
lemma return_map (r : V → V → Prop) (hr : Equivalence r) (y : V) (p P : V →L[ℝ] V) (g : V → V)
    (hpp : ∀ v, p (p v) = p v)
    (hg0 : g y = 0) (hg : HasFDerivAt g (ContinuousLinearMap.id ℝ V) y)
    (hgr : ∀ᶠ v in 𝓝 y, r v (y + p (g v))) (hPy : P y = y) (hPr : ∀ v, r v (P v))
    (hexp : ∀ s, p s = s → 3 * ‖s‖ ≤ ‖p (P s)‖) :
    ∃ C ≥ (1 : ℝ), ∃ ε > 0, ∀ s, p s = s → ‖s‖ ≤ ε →
      ∃ s', p s' = s' ∧ 2 * ‖s‖ ≤ ‖s'‖ ∧ ‖s'‖ ≤ C * ‖s‖ ∧ r (y + s) (y + s') := by
  let ρ : V → V := fun s => p (g (y + P s))
  have hd : HasFDerivAt ρ (p.comp P) 0 := by
    have h1 : HasFDerivAt (fun s => y + P s) P 0 := P.hasFDerivAt.const_add y
    have h2 : HasFDerivAt g (ContinuousLinearMap.id ℝ V) ((fun s => y + P s) 0) := by
      simpa using hg
    have h3 := p.hasFDerivAt.comp (0 : V) (h2.comp (0 : V) h1)
    have e : (p.comp ((ContinuousLinearMap.id ℝ V).comp P)) = p.comp P := by ext; simp
    rw [e] at h3
    exact h3
  have hρ0 : ρ 0 = 0 := by simp [ρ, hg0]
  have hlit := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).def (c := 1) one_pos
  have hcont : Tendsto (fun s => y + P s) (𝓝 0) (𝓝 y) := by
    have : Continuous (fun s => y + P s) := by fun_prop
    simpa using this.tendsto 0
  have hev := hlit.and (hcont.eventually hgr)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨‖p.comp P‖ + 1, by simp, ε / 2, by positivity, fun s hs hsε => ?_⟩
  obtain ⟨h1, h2⟩ := hball s (by rw [mem_ball_zero_iff]; linarith)
  simp only [zero_add, hρ0, sub_zero, one_mul] at h1
  refine ⟨ρ s, hpp _, ?_, ?_, ?_⟩
  · have h3 := hexp s hs
    have h4 : ‖p (P s)‖ ≤ ‖ρ s‖ + ‖ρ s - (p.comp P) s‖ := by
      have : p (P s) = ρ s - (ρ s - (p.comp P) s) := by simp
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith
  · have h4 : ‖ρ s‖ ≤ ‖(p.comp P) s‖ + ‖ρ s - (p.comp P) s‖ := by
      have : ρ s = (p.comp P) s + (ρ s - (p.comp P) s) := by simp
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have h5 := (p.comp P).le_opNorm s
    linarith
  · have h6 := hPr (y + s)
    rw [map_add, hPy] at h6
    exact hr.trans h6 h2

omit [FiniteDimensional ℝ V] in
/-- iteration of the return map ends in the annulus -/
lemma to_annulus (r : V → V → Prop) (hr : Equivalence r) (y : V) (p : V →L[ℝ] V)
    (C ε : ℝ) (hC : 1 ≤ C) (hε : 0 < ε)
    (h : ∀ s, p s = s → ‖s‖ ≤ ε →
      ∃ s', p s' = s' ∧ 2 * ‖s‖ ≤ ‖s'‖ ∧ ‖s'‖ ≤ C * ‖s‖ ∧ r (y + s) (y + s')) :
    ∀ k : ℕ, ∀ s, p s = s → ‖s‖ ≤ ε → ε / 2 ^ k ≤ ‖s‖ →
      ∃ a, p a = a ∧ ε / C ≤ ‖a‖ ∧ ‖a‖ ≤ ε ∧ r (y + s) (y + a) := by
  intro k
  induction k with
  | zero =>
    intro s hs h1 h2
    refine ⟨s, hs, ?_, h1, hr.refl _⟩
    rw [pow_zero, div_one] at h2
    exact (div_le_self hε.le hC).trans h2
  | succ k ih =>
    intro s hs h1 h2
    by_cases h3 : ε / C ≤ ‖s‖
    · exact ⟨s, hs, h3, h1, hr.refl _⟩
    · push Not at h3
      obtain ⟨s', a1, a2, a3, a4⟩ := h s hs h1
      rw [lt_div_iff₀ (by linarith)] at h3
      obtain ⟨a, b1, b2, b3, b4⟩ := ih s' a1 (by nlinarith) (by
        refine le_trans ?_ a2
        rw [pow_succ, ← div_div, div_le_iff₀ (by norm_num)] at h2
        linarith)
      exact ⟨a, b1, b2, b3, hr.trans a4 b4⟩

/-- the abstract finiteness lemma -/
theorem loc_all (r : V → V → Prop) (hr : Equivalence r) (L : E →L[ℝ] V →L[ℝ] V) (Φ : E × V → V)
    (h0 : ∀ y, Φ (0, y) = y)
    (hΦ : ∀ y, HasStrictFDerivAt Φ ((L.flip y).coprod (ContinuousLinearMap.id ℝ V)) (0, y))
    (hΦr : ∀ᶠ A in 𝓝 (0 : E), ∀ v, r v (Φ (A, v)))
    (hS : ∀ y, ∃ R : V →L[ℝ] V, R y = 0 ∧ (∀ A, ∃ A', R (L A y) = L A' y) ∧
      (∀ z, ∃ A, R z = L A z) ∧
      (∀ v, ∃ A, R (R (R v)) - (9 : ℝ) • R (R v) + (26 : ℝ) • R v - (24 : ℝ) • v = L A y) ∧
      ∀ (t : ℝ) v, r v (NormedSpace.exp (t • R) v)) :
    ∀ y, ∃ F : Set V, F.Finite ∧ ∀ᶠ v in 𝓝 y, ∃ w ∈ F, r w v := by
  suffices H : ∀ m : ℕ, ∀ y, Module.finrank ℝ V -
      Module.finrank ℝ (LinearMap.range ((L.flip y : E →L[ℝ] V) : E →ₗ[ℝ] V)) = m →
      ∃ F : Set V, F.Finite ∧ ∀ᶠ v in 𝓝 y, ∃ w ∈ F, r w v from fun y => H _ y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro y hy
  obtain ⟨R, hRy, hRT, hRz, hRc, hRr⟩ := hS y
  obtain ⟨p, q, hp, hq⟩ := exists_pq (L.flip y)
  simp only [ContinuousLinearMap.flip_apply] at hp hq
  have hpp : ∀ v, p (p v) = p v := by
    intro v
    have h1 := hp (q v)
    rw [hq, map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hpR : ∀ v, p (R (p v)) = p (R v) := by
    intro v
    obtain ⟨A', hA'⟩ := hRT (q v)
    rw [hq, map_sub] at hA'
    have h1 := hp A'
    rw [← hA', map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hc : ∀ v, p (R (R (R v)) - (9 : ℝ) • R (R v) + (26 : ℝ) • R v - (24 : ℝ) • v) = 0 := by
    intro v
    obtain ⟨A, hA⟩ := hRc v
    rw [hA, hp]
  obtain ⟨t, ht⟩ := expansion p R hpR hc hpp
  obtain ⟨g, hg0, hg, hgr⟩ := slice r hr Φ (L.flip y) y (h0 y) (hΦ y) hΦr p q hq
  have hPy : NormedSpace.exp (t • R) y = y := exp_fix R y hRy t
  obtain ⟨C, hC, ε1, hε1, hret⟩ := return_map r hr y p (NormedSpace.exp (t • R)) g hpp hg0 hg hgr
    hPy (hRr t) ht
  obtain ⟨ε2, hε2, hrank⟩ := rank_up L y p q hp hq R hRy hRz hpR hc
  set ε := min ε1 ε2 with hε
  have hεp : 0 < ε := lt_min hε1 hε2
  have hann := to_annulus r hr y p C ε hC hεp
    (fun s hs hs' => hret s hs (hs'.trans (min_le_left _ _)))
  -- the annulus is compact
  let An : Set V := {a | p a = a ∧ ε / C ≤ ‖a‖ ∧ ‖a‖ ≤ ε}
  have : ProperSpace V := FiniteDimensional.proper_real V
  have hAnc : IsCompact An := by
    refine (isCompact_closedBall (0 : V) ε).of_isClosed_subset ?_ ?_
    · exact (isClosed_eq p.continuous continuous_id).inter
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))
    · intro a ha; rw [mem_closedBall_zero_iff]; exact ha.2.2
  have hloc : ∀ a ∈ An, ∃ F : Set V, F.Finite ∧ ∀ᶠ v in 𝓝 a, ∃ w ∈ F, r w (y + v) := by
    intro a ha
    have hane : a ≠ 0 := by
      rintro rfl
      have := ha.2.1
      rw [norm_zero] at this
      have : 0 < ε / C := by positivity
      linarith
    have hlt := hrank a ha.1 hane (ha.2.2.trans (min_le_right _ _))
    have hle := Submodule.finrank_le
      (LinearMap.range ((L.flip (y + a) : E →L[ℝ] V) : E →ₗ[ℝ] V))
    obtain ⟨F, hF, hF'⟩ := ih _ (by omega) (y + a) rfl
    refine ⟨F, hF, ?_⟩
    have : Tendsto (fun v => y + v) (𝓝 a) (𝓝 (y + a)) := by
      exact (continuous_const.add continuous_id).tendsto a
    exact this.eventually hF'
  choose! FF hFF hFF' using hloc
  obtain ⟨S, hSA, hScov⟩ := hAnc.elim_nhds_subcover (fun a => {v | ∃ w ∈ FF a, r w (y + v)}) hFF'
  refine ⟨insert y (⋃ a ∈ S, FF a), ?_, ?_⟩
  · exact (S.finite_toSet.biUnion fun a ha => hFF a (hSA a ha)).insert y
  have hσ : Tendsto (fun v => p (g v)) (𝓝 y) (𝓝 0) := by
    have := (p.continuous.tendsto _).comp hg.continuousAt.tendsto
    rw [hg0, map_zero] at this
    exact this
  have hsm : ∀ᶠ v in 𝓝 y, ‖p (g v)‖ ≤ ε := by
    have := hσ.eventually (Metric.closedBall_mem_nhds (0 : V) hεp)
    simpa using this
  filter_upwards [hgr, hsm] with v hv1 hv2
  by_cases hs0 : p (g v) = 0
  · rw [hs0, add_zero] at hv1
    exact ⟨y, Set.mem_insert _ _, hr.symm hv1⟩
  · have hpos : 0 < ‖p (g v)‖ := norm_pos_iff.2 hs0
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ε / 2 ^ k ≤ ‖p (g v)‖ := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ε / ‖p (g v)‖) (one_lt_two (α := ℝ))
      refine ⟨k, ?_⟩
      rw [div_lt_iff₀ hpos] at hk
      rw [div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨a, a1, a2, a3, a4⟩ := hann k _ (hpp _) hv2 hk
    have ha : a ∈ An := ⟨a1, a2, a3⟩
    have hac := hScov ha
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hac
    obtain ⟨b, hb, w, hw, hrw⟩ := hac
    refine ⟨w, Set.mem_insert_of_mem _ (Set.mem_biUnion hb hw), ?_⟩
    exact hr.trans hrw (hr.symm (hr.trans hv1 a4))

end abstractPart

section concretePart

/-- the polynomial extension of the action to all matrices -/
noncomputable def actM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ) :
    WedgeIndex n 3 → ℝ :=
  fun I => ∑ J, (M.submatrix (indices I) (indices J)).det * x J

lemma actM_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ)
    (I : WedgeIndex n 3) :
    actM M x I = ∑ J, OMA.X391W3.cmat 3 M (OMA.X391W3.toPC I) (OMA.X391W3.toPC J) * x J := by
  simp only [actM, OMA.X391W3.cmat_apply]

lemma actM_mul {n : ℕ} (g h : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ) :
    actM (g * h) x = actM g (actM h x) := by
  funext I
  simp only [actM_eq, OMA.X391W3.cmat_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext K; rw [← Equiv.sum_comp OMA.X391W3.toPC]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
  ring

lemma actM_one {n : ℕ} (x : WedgeIndex n 3 → ℝ) : actM 1 x = x := by
  have := OMA.X391W3.act_one' x
  exact this

lemma mem_orbit_actM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (x : WedgeIndex n 3 → ℝ) : actM M x ∈ orbit x :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hM, rfl⟩

lemma det_one_sub {n : ℕ} (I J : WedgeIndex n 3) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I) (indices J)).det =
      if I = J then 1 else 0 := by
  rw [← OMA.X391W3.cmat_apply, OMA.X391W3.cmat_one, Matrix.one_apply]
  simp [OMA.X391W3.toPC.apply_eq_iff_eq]

/-! ### `dact` is bilinear -/

lemma dact_add_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ) :
    dact (A + B) x = dact A x + dact B x := by
  funext I
  simp only [dact, Pi.add_apply, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.det_updateRow_add]
  rfl

lemma dact_smul_left {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ) :
    dact (c • A) x = c • dact A x := by
  funext I
  simp only [dact, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Matrix.det_updateRow_smul]
  rfl

lemma dact_add_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : WedgeIndex n 3 → ℝ) :
    dact A (x + y) = dact A x + dact A y := by
  funext I
  simp only [dact, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]

lemma dact_smul_right {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ) :
    dact A (c • x) = c • dact A x := by
  funext I
  simp only [dact, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  ring

/-- `dact` as a continuous bilinear map -/
noncomputable def LL (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ]
    (WedgeIndex n 3 → ℝ) →L[ℝ] (WedgeIndex n 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := WedgeIndex n 3 → ℝ)
      (F' := WedgeIndex n 3 → ℝ)).toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun (A : Fin n → Fin n → ℝ) (x : WedgeIndex n 3 → ℝ) => dact (Matrix.of A) x)
      (fun _ _ x => dact_add_left _ _ x) (fun c _ x => dact_smul_left c _ x)
      (fun _ x y => dact_add_right _ x y) (fun c _ x => dact_smul_right c _ x))

lemma LL_apply {n : ℕ} (A : Fin n → Fin n → ℝ) (x : WedgeIndex n 3 → ℝ) :
    LL n A x = dact (Matrix.of A) x := rfl

/-! ### The derivative of the action -/

noncomputable def Phi (n : ℕ) (q : (Fin n → Fin n → ℝ) × (WedgeIndex n 3 → ℝ)) :
    WedgeIndex n 3 → ℝ := actM (1 + Matrix.of q.1) q.2

lemma contDiff_Phi (n : ℕ) : ContDiff ℝ 1 (Phi n) := by
  unfold Phi actM
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.add_apply, Matrix.of_apply]
  fun_prop

lemma det3_deriv (M N : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun t : ℝ => (M + t • N).det) (∑ r, (M.updateRow r (N r)).det) 0 := by
  have h : ∀ i j, HasDerivAt (fun t : ℝ => M i j + t * N i j) (N i j) 0 := by
    intro i j
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (N i j)).const_add (M i j)
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have k := (((((((h 0 0).mul (h 1 1)).mul (h 2 2)).sub (((h 0 0).mul (h 1 2)).mul (h 2 1))).sub
    (((h 0 1).mul (h 1 0)).mul (h 2 2))).add (((h 0 1).mul (h 1 2)).mul (h 2 0))).add
    (((h 0 2).mul (h 1 0)).mul (h 2 1))).sub (((h 0 2).mul (h 1 1)).mul (h 2 0))
  refine HasDerivAt.congr_deriv k ?_
  simp [Fin.sum_univ_three, Matrix.updateRow_apply]
  ring

lemma line_deriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y v : WedgeIndex n 3 → ℝ) :
    HasDerivAt (fun t : ℝ => actM (1 + t • A) (y + t • v)) (dact A y + v) 0 := by
  rw [hasDerivAt_pi]
  intro I
  have h1 : ∀ J : WedgeIndex n 3, HasDerivAt (fun t : ℝ =>
      ((1 + t • A).submatrix (indices I) (indices J)).det * (y J + t * v J))
      ((∑ r : Fin 3, (((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I)
        (indices J)).updateRow r (fun c => A (indices I r) (indices J c))).det) * y J +
        (if I = J then 1 else 0) * v J) 0 := by
    intro J
    have a := det3_deriv ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I) (indices J))
      (A.submatrix (indices I) (indices J))
    have b : HasDerivAt (fun t : ℝ => y J + t * v J) (v J) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v J)).const_add (y J)
    have c := a.mul b
    simp only [zero_smul, add_zero, zero_mul, det_one_sub] at c
    exact c
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun J _ => h1 J
  refine HasDerivAt.congr_deriv (f := fun t : ℝ => actM (1 + t • A) (y + t • v) I) h2 ?_
  rw [Finset.sum_add_distrib]
  simp [dact]

lemma hasStrict_Phi {n : ℕ} (y : WedgeIndex n 3 → ℝ) :
    HasStrictFDerivAt (Phi n) (((LL n).flip y).coprod
      (ContinuousLinearMap.id ℝ (WedgeIndex n 3 → ℝ))) (0, y) := by
  have h1 := (contDiff_Phi n).contDiffAt (x := (0, y)) |>.hasStrictFDerivAt one_ne_zero
  suffices H : (((LL n).flip y).coprod (ContinuousLinearMap.id ℝ (WedgeIndex n 3 → ℝ))) =
      fderiv ℝ (Phi n) (0, y) by rw [H]; exact h1
  refine ContinuousLinearMap.ext fun ⟨A, v⟩ => ?_
  have h2 : HasDerivAt (fun t : ℝ => ((0, y) : (Fin n → Fin n → ℝ) × (WedgeIndex n 3 → ℝ)) +
      t • (A, v)) (A, v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (A, v)).const_add (0, y)
  have h3 : HasFDerivAt (Phi n) (fderiv ℝ (Phi n) (0, y)) ((fun t : ℝ =>
      ((0, y) : (Fin n → Fin n → ℝ) × (WedgeIndex n 3 → ℝ)) + t • (A, v)) 0) := by
    simpa using h1.hasFDerivAt
  have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
  have h5 := line_deriv (Matrix.of A) y v
  have h6 : (Phi n ∘ fun t : ℝ => ((0, y) : (Fin n → Fin n → ℝ) × (WedgeIndex n 3 → ℝ)) +
      t • (A, v)) = fun t : ℝ => actM (1 + t • Matrix.of A) (y + t • v) := by
    funext t
    simp only [Function.comp, Phi, Prod.smul_mk, Prod.mk_add_mk, zero_add]
    rfl
  rw [h6] at h4
  exact h5.unique h4

end concretePart

section finalPart

open scoped Matrix.Norms.Operator in
lemma exp_entry {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B) i j) (B i j) 0 := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  let e : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact e.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1

lemma exp_add_smul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • B) = NormedSpace.exp (s • B) * NormedSpace.exp (t • B) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left s).smul_right t)

lemma exp_neg_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
  rw [← exp_add_smul]; simp [NormedSpace.exp_zero]

lemma det_exp_ne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (NormedSpace.exp (t • B)).det ≠ 0 := by
  have h := congrArg Matrix.det (exp_neg_mul B t)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

lemma flow_deriv0 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (w : WedgeIndex n 3 → ℝ) :
    HasDerivAt (fun t : ℝ => actM (NormedSpace.exp (t • B)) w) (dact B w) 0 := by
  let c : ℝ → (Fin n → Fin n → ℝ) := fun t i j => (NormedSpace.exp (t • B) - 1) i j
  have hc : HasDerivAt c (fun i j => B i j) 0 := by
    rw [hasDerivAt_pi]; intro i
    rw [hasDerivAt_pi]; intro j
    exact (exp_entry B i j).sub_const _
  have hc0 : c 0 = 0 := by
    funext i j
    simp [c, NormedSpace.exp_zero]
  have hc2 : HasDerivAt (fun t => (c t, w)) ((fun i j => B i j), (0 : WedgeIndex n 3 → ℝ)) 0 :=
    hc.prodMk (hasDerivAt_const (0 : ℝ) w)
  have h1 : HasFDerivAt (Phi n) (((LL n).flip w).coprod
      (ContinuousLinearMap.id ℝ (WedgeIndex n 3 → ℝ))) ((fun t => (c t, w)) 0) := by
    simp only [hc0]
    exact (hasStrict_Phi w).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hc2
  have h3 : (Phi n ∘ fun t => (c t, w)) = fun t : ℝ => actM (NormedSpace.exp (t • B)) w := by
    funext t
    simp only [Function.comp, Phi]
    congr 1
    ext i j
    simp [c]
  rw [h3] at h2
  refine h2.congr_deriv ?_
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.flip_apply, map_zero, add_zero]
  rfl

lemma flow_deriv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (w : WedgeIndex n 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => actM (NormedSpace.exp (t • B)) w)
      (dact B (actM (NormedSpace.exp (t • B)) w)) t := by
  have h1 := flow_deriv0 B (actM (NormedSpace.exp (t • B)) w)
  have h2 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h1' : HasDerivAt (fun t' : ℝ => actM (NormedSpace.exp (t' • B))
      (actM (NormedSpace.exp (t • B)) w)) (dact B (actM (NormedSpace.exp (t • B)) w))
      ((fun s : ℝ => s - t) t) := by simpa using h1
  have h3 := HasDerivAt.scomp (h := fun s : ℝ => s - t) t h1' h2
  rw [one_smul] at h3
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Function.comp]
  rw [← actM_mul, ← exp_add_smul, sub_add_cancel]

/-- the flow on trivectors is the exponential of `dact B` -/
lemma flow_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (w : WedgeIndex n 3 → ℝ) (t : ℝ) :
    NormedSpace.exp (t • LL n (fun i j => B i j)) w = actM (NormedSpace.exp (t • B)) w := by
  set R := LL n (fun i j => B i j) with hR
  have hRB : ∀ x, R x = dact B x := fun x => rfl
  have hd : ∀ s, HasDerivAt (fun s : ℝ => NormedSpace.exp ((t - s) • R)
      (actM (NormedSpace.exp (s • B)) w)) 0 s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) R (t - s)
    have h2 : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have h3 := HasDerivAt.scomp s h1 h2
    have h4 := h3.clm_apply (flow_deriv B w s)
    refine h4.congr_deriv ?_
    rw [← hRB]
    simp [mul_apply_eq_comp]
  have hc := is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 t
  simp only [sub_zero, zero_smul, NormedSpace.exp_zero, sub_self, actM_one] at hc
  exact hc

lemma actM_dact {n : ℕ} (g h A : Matrix (Fin n) (Fin n) ℝ) (hgh : h * g = 1)
    (y : WedgeIndex n 3 → ℝ) :
    actM g (dact A y) = dact (g * A * h) (actM g y) := by
  have hlin : ∃ G : (WedgeIndex n 3 → ℝ) →L[ℝ] (WedgeIndex n 3 → ℝ), ∀ x, G x = actM g x := by
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := actM g, map_add' := ?_, map_smul' := ?_ }, fun x => rfl⟩
    · intro x x'; funext I
      simp [actM, mul_add, Finset.sum_add_distrib]
    · intro c x; funext I
      simp only [actM, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
      exact Finset.sum_congr rfl fun J _ => by ring
  obtain ⟨G, hG⟩ := hlin
  have h1 := line_deriv A y 0
  have h2 := line_deriv (g * A * h) (actM g y) 0
  simp only [smul_zero, add_zero] at h1 h2
  have h3 := G.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  rw [hG] at h3
  refine h3.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp only [Function.comp]
  rw [hG, ← actM_mul, ← actM_mul]
  congr 1
  rw [mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc (g * A), hgh,
    mul_one]

/-- the tangent space of the orbit is stable -/
lemma tangent_stable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (y : WedgeIndex n 3 → ℝ)
    (hy : dact B y = 0) (A : Matrix (Fin n) (Fin n) ℝ) : ∃ A', dact B (dact A y) = dact A' y := by
  obtain ⟨p, q, hp, hq⟩ := exists_pq ((LL n).flip y)
  simp only [ContinuousLinearMap.flip_apply] at hp hq
  have hp' : ∀ M : Matrix (Fin n) (Fin n) ℝ, p (dact M y) = 0 := by
    intro M
    have h0 := hp (fun i j => M i j)
    rw [LL_apply] at h0
    exact h0
  have h1 : ∀ t : ℝ, p (actM (NormedSpace.exp (t • B)) (dact A y)) = 0 := by
    intro t
    have h2 := exp_neg_mul B t
    have h3 : actM (NormedSpace.exp (t • B)) y = y := by
      have hy' : LL n (fun i j => B i j) y = 0 := (LL_apply _ _).trans hy
      rw [← flow_eq]
      exact exp_fix (LL n (fun i j => B i j)) y hy' t
    rw [actM_dact _ _ A h2, h3]
    exact hp' _
  have h4 := p.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (flow_deriv0 B (dact A y))
  have h5 : (p ∘ fun t : ℝ => actM (NormedSpace.exp (t • B)) (dact A y)) = fun _ => 0 :=
    funext h1
  rw [h5] at h4
  have h6 : p (dact B (dact A y)) = 0 := h4.unique (hasDerivAt_const _ _)
  refine ⟨Matrix.of (q (dact B (dact A y))), ?_⟩
  have h7 := hq (dact B (dact A y))
  rw [h6, sub_zero] at h7
  exact h7.symm

theorem partA (n : ℕ) (h : OMA.X431.SliceProp n) :
    (Set.range (orbit (n := n) (k := 3))).Finite := by
  have hr : Equivalence (fun x v : WedgeIndex n 3 → ℝ => v ∈ orbit x) :=
    ⟨OMA.X426W1.mem_orbit_self, OMA.X426W1.mem_orbit_symm, OMA.X426W1.mem_orbit_trans⟩
  obtain ⟨F, hF, hF'⟩ := loc_all _ hr (LL n) (Phi n)
    (fun y => by
      have : (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (0 : Fin n → Fin n → ℝ) = 1 := by
        ext i j; simp
      simp only [Phi]
      rw [this, actM_one])
    hasStrict_Phi
    (by
      have hcont : Continuous fun A : Fin n → Fin n → ℝ =>
          ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of A).det :=
        Continuous.matrix_det (continuous_const.add continuous_id)
      have h0 : ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (0 : Fin n → Fin n → ℝ)).det ≠ 0 := by
        have : (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (0 : Fin n → Fin n → ℝ) = 1 := by
          ext i j; simp
        rw [this]; simp
      filter_upwards [hcont.continuousAt.eventually_ne h0] with A hA v
      exact mem_orbit_actM _ hA v)
    (by
      intro y
      obtain ⟨B, hB, hB'⟩ := h y
      refine ⟨LL n (fun i j => B i j), hB, fun A => ?_, fun z => ⟨fun i j => B i j, rfl⟩,
        fun v => ?_, fun t v => ?_⟩
      · obtain ⟨A', hA'⟩ := tangent_stable B y hB (Matrix.of A)
        exact ⟨fun i j => A' i j, hA'⟩
      · obtain ⟨A, hA⟩ := hB' v
        refine ⟨fun i j => A i j, ?_⟩
        refine Eq.trans ?_ hA
        have e : ∀ x, LL n (fun i j => B i j) x = dact B x := fun x => rfl
        simp only [← e, map_sub, map_smul]
        module
      · rw [flow_eq]
        exact mem_orbit_actM _ (det_exp_ne B t) v)
    0
  refine OMA.X426W1.finite_of_nf hF fun x => ?_
  have hlim : Tendsto (fun t : ℝ => t ^ 3 • x) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous (fun t : ℝ => t ^ 3 • x) := by fun_prop
    have h2 := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually hF').and self_mem_nhdsWithin).exists
  obtain ⟨w, hw, hwx⟩ := ht
  refine ⟨w, hw, OMA.X426W1.mem_orbit_trans hwx (OMA.X426W1.mem_orbit_symm ?_)⟩
  exact ⟨OMA.X426W1.sc n t ht0, (OMA.X426W1.act_sc t ht0 x).symm⟩

end finalPart

end OMA.X431A

end

section
open Matrix OMA.S_mo_499644 OMA.X431
namespace OMA.X431B

section
variable {n : ℕ} {E : Type*} [Ring E] [Algebra ℝ E]

/-- linear combination of generators -/
noncomputable def lc (g : Fin n → E) (u : Fin n → ℝ) : E := ∑ i, u i • g i

/-- cubic element with coordinates x -/
noncomputable def T3 (g : Fin n → E) (x : WedgeIndex n 3 → ℝ) : E :=
  ∑ I, x I • (g (indices I 0) * g (indices I 1) * g (indices I 2))

lemma eq_zero_of_eq_neg (a : E) (h : a = -a) : a = 0 := by
  have h1 : (2 : ℝ) • a = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel a
  have h2 := congrArg (fun t => (1 / 2 : ℝ) • t) h1
  simpa [smul_smul] using h2

noncomputable def lcL (g : Fin n → E) : (Fin n → ℝ) →ₗ[ℝ] E where
  toFun := lc g
  map_add' u v := by simp [lc, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [lc, Finset.smul_sum, smul_smul]

lemma lc_sq (g : Fin n → E) (hg : ∀ i j, g i * g j = -(g j * g i)) (u : Fin n → ℝ) :
    lc g u * lc g u = 0 := by
  apply eq_zero_of_eq_neg
  have h : lc g u * lc g u = ∑ i, ∑ j, (u i * u j) • (g i * g j) := by
    simp only [lc, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    exact Finset.sum_comm
  rw [h]
  nth_rewrite 1 [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg j i, smul_neg, mul_comm]

lemma lc_single (g : Fin n → E) (i : Fin n) : lc g (Pi.single i 1) = g i := by
  rw [lc, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

lemma lc_mul3 (g : Fin n → E) (hg : ∀ i j, g i * g j = -(g j * g i))
    (v : Fin 3 → Fin n → ℝ) :
    lc g (v 0) * lc g (v 1) * lc g (v 2) =
      T3 g (fun I => (Matrix.of fun r c : Fin 3 => v c (indices I r)).det) := by
  let φ := ExteriorAlgebra.lift ℝ ⟨lcL g, fun u => lc_sq g hg u⟩
  have hφ : ∀ u, φ (ExteriorAlgebra.ι ℝ u) = lc g u := fun u =>
    ExteriorAlgebra.lift_ι_apply ℝ (lcL g) (fun u => lc_sq g hg u) u
  let b := (Pi.basisFun ℝ (Fin n)).exteriorPower 3
  have h1 := b.sum_repr (exteriorPower.ιMulti ℝ 3 v)
  rw [← Equiv.sum_comp OMA.X391W3.toPC] at h1
  have h2 := congrArg (fun t : ⋀[ℝ]^3 (Fin n → ℝ) => φ (t : ExteriorAlgebra ℝ (Fin n → ℝ))) h1
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h2
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply] at h2
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_mul, hφ] at h2
  rw [mul_assoc]
  refine h2.symm.trans (Finset.sum_congr rfl fun I _ => ?_)
  have h3 : b.repr (exteriorPower.ιMulti ℝ 3 v) (OMA.X391W3.toPC I) =
      (Matrix.of fun r c : Fin 3 => v c (indices I r)).det := by
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
    congr 1
  have h4 : φ ((b (OMA.X391W3.toPC I) : ⋀[ℝ]^3 (Fin n → ℝ)) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      g (indices I 0) * g (indices I 1) * g (indices I 2) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_apply]
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, map_mul, hφ]
    simp [← OMA.X391W3.indices_eq, lc_single, mul_assoc]
  rw [h3, h4]

lemma indices_inj (I : WedgeIndex n 3) : Function.Injective (indices I) := by
  intro a b h
  exact (I.val.orderIsoOfFin I.property).injective (Subtype.ext h)

lemma T3_dact (g : Fin n → E) (hg : ∀ i j, g i * g j = -(g j * g i))
    (A : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ) :
    T3 g (dact A x) = ∑ J, x J •
      (lc g (fun i => A i (indices J 0)) * g (indices J 1) * g (indices J 2)
       + g (indices J 0) * lc g (fun i => A i (indices J 1)) * g (indices J 2)
       + g (indices J 0) * g (indices J 1) * lc g (fun i => A i (indices J 2))) := by
  have e : ∀ J : WedgeIndex n 3,
      lc g (fun i => A i (indices J 0)) * g (indices J 1) * g (indices J 2)
       + g (indices J 0) * lc g (fun i => A i (indices J 1)) * g (indices J 2)
       + g (indices J 0) * g (indices J 1) * lc g (fun i => A i (indices J 2)) =
      ∑ I, (∑ r : Fin 3, (((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I)
        (indices J)).updateRow r (fun c => A (indices I r) (indices J c))).det) •
        (g (indices I 0) * g (indices I 1) * g (indices I 2)) := by
    intro J
    have h0 := lc_mul3 g hg ![fun i => A i (indices J 0), Pi.single (indices J 1) 1,
      Pi.single (indices J 2) 1]
    have h1 := lc_mul3 g hg ![Pi.single (indices J 0) 1, fun i => A i (indices J 1),
      Pi.single (indices J 2) 1]
    have h2 := lc_mul3 g hg ![Pi.single (indices J 0) 1, Pi.single (indices J 1) 1,
      fun i => A i (indices J 2)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, lc_single] at h0 h1 h2
    rw [h0, h1, h2, T3, T3, T3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← add_smul, ← add_smul]
    congr 1
    simp only [Fin.sum_univ_three, Matrix.det_fin_three, Matrix.updateRow_apply, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.single_apply, Matrix.one_apply]
    simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
    ring
  simp only [e, T3, dact, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, mul_comm]

/-- canonical anticommutation relations -/
structure Car (w c : Fin n → E) : Prop where
  ww : ∀ i j, w i * w j = -(w j * w i)
  cc : ∀ i j, c i * c j = -(c j * c i)
  cw : ∀ i j, c i * w j = (if i = j then (1 : ℝ) else 0) • (1 : E) - w j * c i

noncomputable def der (w c : Fin n → E) (A : Matrix (Fin n) (Fin n) ℝ) : E :=
  ∑ i, ∑ j, A i j • (w i * c j)

lemma der_w {w c : Fin n → E} (h : Car w c) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    der w c A * w k = w k * der w c A + lc w (fun i => A i k) := by
  have : ∀ i j, w i * c j * w k = w k * (w i * c j) + (if j = k then (1 : ℝ) else 0) • w i := by
    intro i j
    rw [mul_assoc, h.cw, mul_sub, ← mul_assoc, h.ww i k, ← mul_assoc]
    simp [sub_eq_add_neg, add_comm]
  simp only [der, lc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, this,
    smul_add, Finset.sum_add_distrib, smul_smul]
  simp

lemma c_der {w c : Fin n → E} (h : Car w c) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    c k * der w c A = der w c A * c k + lc c (A k) := by
  have : ∀ i j, c k * (w i * c j) = w i * c j * c k + (if k = i then (1 : ℝ) else 0) • c j := by
    intro i j
    rw [← mul_assoc, h.cw, sub_mul, mul_assoc, h.cc k j, mul_neg, mul_assoc]
    simp [add_comm]
  simp only [der, lc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, this,
    smul_add, Finset.sum_add_distrib, smul_smul]
  simp

omit [Algebra ℝ E] in
lemma leib_l (D a b c a' b' c' : E) (ha : D * a = a * D + a') (hb : D * b = b * D + b')
    (hc : D * c = c * D + c') :
    D * (a * b * c) = a * b * c * D + (a' * b * c + a * b' * c + a * b * c') := by
  calc D * (a * b * c) = (D * a) * b * c := by noncomm_ring
    _ = a * (D * b) * c + a' * b * c := by rw [ha]; noncomm_ring
    _ = a * b * (D * c) + a * b' * c + a' * b * c := by rw [hb]; noncomm_ring
    _ = _ := by rw [hc]; noncomm_ring

omit [Algebra ℝ E] in
lemma leib_r (D a b c a' b' c' : E) (ha : a * D = D * a + a') (hb : b * D = D * b + b')
    (hc : c * D = D * c + c') :
    a * b * c * D = D * (a * b * c) + (a' * b * c + a * b' * c + a * b * c') := by
  calc a * b * c * D = a * b * (c * D) := by noncomm_ring
    _ = a * (b * D) * c + a * b * c' := by rw [hc]; noncomm_ring
    _ = (a * D) * b * c + a * b' * c + a * b * c' := by rw [hb]; noncomm_ring
    _ = _ := by rw [ha]; noncomm_ring

lemma der_T3 {w c : Fin n → E} (h : Car w c) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : WedgeIndex n 3 → ℝ) :
    der w c A * T3 w x = T3 w x * der w c A + T3 w (dact A x) := by
  rw [T3_dact w h.ww, T3, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 1
  exact leib_l _ _ _ _ _ _ _ (der_w h A _) (der_w h A _) (der_w h A _)

lemma T3_der {w c : Fin n → E} (h : Car w c) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : WedgeIndex n 3 → ℝ) :
    T3 c x * der w c A = der w c A * T3 c x + T3 c (dact Aᵀ x) := by
  rw [T3_dact c h.cc, T3, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 1
  exact leib_r _ _ _ _ _ _ _ (c_der h A _) (c_der h A _) (c_der h A _)

end

section
variable {n : ℕ} {E : Type*} [Ring E] [Algebra ℝ E]

noncomputable def dl (i j : Fin n) : ℝ := if i = j then 1 else 0

/-- iterated contractions of a three-form with basis covectors -/
noncomputable def sf (f : WedgeIndex n 3 → ℝ) (a b d : Fin n) : ℝ :=
  ∑ K, f K * (Matrix.of ![fun r => dl a (indices K r), fun r => dl b (indices K r),
    fun r => dl d (indices K r)]).det

noncomputable def F1 (c : Fin n → E) (F : E) (a : Fin n) : E := c a * F + F * c a
noncomputable def F2 (c : Fin n → E) (F : E) (b a : Fin n) : E := c b * F1 c F a - F1 c F a * c b

lemma Car.cw' {w c : Fin n → E} (h : Car w c) (i j : Fin n) :
    c i * w j = dl i j • (1 : E) - w j * c i := h.cw i j

lemma mono1 {w c : Fin n → E} (h : Car w c) (a p q r : Fin n) :
    F1 c (w p * w q * w r) a =
      dl a p • (w q * w r) - dl a q • (w p * w r) + dl a r • (w p * w q) := by
  have e1 : c a * (w p * w q * w r) = dl a p • (w q * w r) - w p * (c a * w q) * w r := by
    calc c a * (w p * w q * w r) = (c a * w p) * w q * w r := by noncomm_ring
      _ = _ := by rw [h.cw']; simp only [sub_mul, smul_mul_assoc, one_mul]; noncomm_ring
  have e2 : w p * (c a * w q) * w r = dl a q • (w p * w r) - w p * w q * (c a * w r) := by
    rw [h.cw']; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one]
    noncomm_ring
  have e3 : w p * w q * (c a * w r) = dl a r • (w p * w q) - w p * w q * w r * c a := by
    rw [h.cw']; simp only [mul_sub, mul_smul_comm, mul_one]
    noncomm_ring
  rw [F1, e1, e2, e3]; abel

lemma mono2 {w c : Fin n → E} (h : Car w c) (b q r : Fin n) :
    c b * (w q * w r) - (w q * w r) * c b = dl b q • w r - dl b r • w q := by
  have e1 : c b * (w q * w r) = dl b q • w r - w q * (c b * w r) := by
    rw [← mul_assoc, h.cw']; simp only [sub_mul, smul_mul_assoc, one_mul]; noncomm_ring
  have e3 : w q * (c b * w r) = dl b r • w q - w q * w r * c b := by
    rw [h.cw']; simp only [mul_sub, mul_smul_comm, mul_one]
    noncomm_ring
  rw [e1, e3]; abel

lemma lc_dl (w : Fin n → E) (p : Fin n) : ∑ i, dl i p • w i = w p := by
  simp [dl]

lemma F1_sum (c : Fin n → E) (w : Fin n → E) (f : WedgeIndex n 3 → ℝ) (a : Fin n) :
    F1 c (T3 w f) a = ∑ K, f K • F1 c (w (indices K 0) * w (indices K 1) * w (indices K 2)) a := by
  simp only [F1, T3, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_add,
    Finset.sum_add_distrib]

lemma F2_eq {w c : Fin n → E} (h : Car w c) (f : WedgeIndex n 3 → ℝ) (a b : Fin n) :
    F2 c (T3 w f) b a = lc w (sf f a b) := by
  have e : ∀ p q r : Fin n, c b * F1 c (w p * w q * w r) a - F1 c (w p * w q * w r) a * c b =
      ∑ i, (Matrix.of ![![dl a p, dl a q, dl a r], ![dl b p, dl b q, dl b r],
        ![dl i p, dl i q, dl i r]]).det • w i := by
    intro p q r
    have h1 : c b * F1 c (w p * w q * w r) a - F1 c (w p * w q * w r) a * c b =
      dl a p • (c b * (w q * w r) - (w q * w r) * c b)
      - dl a q • (c b * (w p * w r) - (w p * w r) * c b)
      + dl a r • (c b * (w p * w q) - (w p * w q) * c b) := by
      rw [mono1 h]
      simp only [mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub]
      abel
    rw [h1, mono2 h, mono2 h, mono2 h]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nth_rewrite 1 2 [← lc_dl w p]
    nth_rewrite 1 2 [← lc_dl w q]
    nth_rewrite 1 2 [← lc_dl w r]
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, smul_smul,
      ← sub_smul, ← add_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ring
  rw [F2, F1_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, e, lc, sf, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 3
  ext r s
  fin_cases r <;> fin_cases s <;> rfl

lemma c_lc {w c : Fin n → E} (h : Car w c) (d : Fin n) (u : Fin n → ℝ) :
    c d * lc w u = u d • (1 : E) - lc w u * c d := by
  simp only [lc, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h.cw, smul_sub,
    Finset.sum_sub_distrib]
  simp

lemma F3_eq {w c : Fin n → E} (h : Car w c) (f : WedgeIndex n 3 → ℝ) (a b d : Fin n) :
    c d * F2 c (T3 w f) b a = sf f a b d • (1 : E) - F2 c (T3 w f) b a * c d := by
  rw [F2_eq h, c_lc h]

lemma w_T3 {w : Fin n → E} (hw : ∀ i j, w i * w j = -(w j * w i)) (f : WedgeIndex n 3 → ℝ)
    (i : Fin n) : w i * T3 w f = - (T3 w f * w i) := by
  simp only [T3, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_neg_distrib, ← smul_neg]
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 1
  calc w i * (w (indices K 0) * w (indices K 1) * w (indices K 2))
      = (w i * w (indices K 0)) * w (indices K 1) * w (indices K 2) := by noncomm_ring
    _ = - (w (indices K 0) * (w i * w (indices K 1)) * w (indices K 2)) := by
      rw [hw i]; noncomm_ring
    _ = w (indices K 0) * w (indices K 1) * (w i * w (indices K 2)) := by
      rw [hw i]; noncomm_ring
    _ = _ := by rw [hw i]; noncomm_ring

lemma w_F1 {w c : Fin n → E} (h : Car w c) (f : WedgeIndex n 3 → ℝ) (i a : Fin n) :
    w i * F1 c (T3 w f) a = F1 c (T3 w f) a * w i := by
  have h1 : w i * c a = dl a i • (1 : E) - c a * w i := by rw [h.cw']; abel
  calc w i * F1 c (T3 w f) a = (w i * c a) * T3 w f + (w i * T3 w f) * c a := by
        rw [F1]; noncomm_ring
    _ = (dl a i • (1 : E) - c a * w i) * T3 w f + (-(T3 w f * w i)) * c a := by
        rw [h1, w_T3 h.ww]
    _ = dl a i • T3 w f - c a * (w i * T3 w f) - T3 w f * (w i * c a) := by
        simp only [sub_mul, smul_mul_assoc, one_mul]; noncomm_ring
    _ = dl a i • T3 w f - c a * (-(T3 w f * w i)) - T3 w f * (dl a i • (1 : E) - c a * w i) := by
        rw [h1, w_T3 h.ww]
    _ = _ := by
        rw [F1]; simp only [mul_sub, mul_smul_comm, mul_one]; noncomm_ring

lemma F2_F1 {w c : Fin n → E} (h : Car w c) (f z : WedgeIndex n 3 → ℝ) (i a b : Fin n) :
    F1 c (T3 w f) i * F2 c (T3 w z) b a = F2 c (T3 w z) b a * F1 c (T3 w f) i := by
  rw [F2_eq h, lc, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, w_F1 h]

lemma mono2' {w c : Fin n → E} (h : Car w c) (k p q r : Fin n) :
    w k * (c p * c q * c r) + c p * c q * c r * w k =
      dl k p • (c q * c r) - dl k q • (c p * c r) + dl k r • (c p * c q) := by
  have hs : ∀ a, c a * w k = dl k a • (1 : E) - w k * c a := by
    intro a; rw [h.cw']; simp [dl, eq_comm]
  have e1 : c p * c q * c r * w k = dl k r • (c p * c q) - c p * (c q * w k) * c r := by
    calc c p * c q * c r * w k = c p * c q * (c r * w k) := by noncomm_ring
      _ = _ := by rw [hs]; simp only [mul_sub, mul_smul_comm, mul_one]; noncomm_ring
  have e2 : c p * (c q * w k) * c r = dl k q • (c p * c r) - (c p * w k) * (c q * c r) := by
    rw [hs]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one]
    noncomm_ring
  have e3 : (c p * w k) * (c q * c r) = dl k p • (c q * c r) - w k * (c p * c q * c r) := by
    rw [hs]; simp only [sub_mul, smul_mul_assoc, one_mul]
    noncomm_ring
  rw [e1, e2, e3]; abel

/-- anticommutator of a generator with the contraction by y -/
noncomputable def ee (w c : Fin n → E) (y : WedgeIndex n 3 → ℝ) (k : Fin n) : E :=
  w k * T3 c y + T3 c y * w k

lemma T3_single (g : Fin n → E) (J : WedgeIndex n 3) :
    T3 g (Pi.single J 1) = g (indices J 0) * g (indices J 1) * g (indices J 2) := by
  rw [T3, Finset.sum_eq_single J]
  · simp
  · intro K _ hK; simp [Pi.single_eq_of_ne hK]
  · simp

lemma ee_single {w c : Fin n → E} (h : Car w c) (J : WedgeIndex n 3) (k : Fin n) :
    ee w c (Pi.single J 1) k = dl k (indices J 0) • (c (indices J 1) * c (indices J 2))
      - dl k (indices J 1) • (c (indices J 0) * c (indices J 2))
      + dl k (indices J 2) • (c (indices J 0) * c (indices J 1)) := by
  rw [ee, T3_single, mono2' h]

lemma mu0_single (f : WedgeIndex n 3 → ℝ) (J : WedgeIndex n 3) (i k : Fin n) :
    mu0 (Pi.single J 1) f i k = dl k (indices J 0) * sf f (indices J 1) (indices J 2) i
      + dl k (indices J 1) * sf f (indices J 2) (indices J 0) i
      + dl k (indices J 2) * sf f (indices J 0) (indices J 1) i := by
  simp only [mu0, Matrix.of_apply, dotProduct, sf, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  have : dact (Matrix.single i k (1 : ℝ)) (Pi.single J 1) K =
      ∑ r : Fin 3, (((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices K)
    (indices J)).updateRow r (fun c => Matrix.single i k (1 : ℝ) (indices K r) (indices J c))).det := by
    rw [dact, Finset.sum_eq_single J]
    · simp
    · intro K _ hK; simp [Pi.single_eq_of_ne hK]
    · simp
  rw [this]
  have h1 : ∀ a b : Fin n, Matrix.single i k (1 : ℝ) a b = dl i a * dl k b := by
    intro a b; simp only [Matrix.single_apply, dl]; split_ifs <;> simp_all
  have h2 : ∀ a b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b = dl b a := by
    intro a b; simp [Matrix.one_apply, dl, eq_comm]
  simp only [Fin.sum_univ_three, Matrix.det_fin_three, Matrix.updateRow_apply, Matrix.of_apply,
      Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
  ring

lemma sf_cyc (f : WedgeIndex n 3 → ℝ) (a b d : Fin n) : sf f a b d = sf f b d a := by
  simp only [sf]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  ring

lemma sf_swap (f : WedgeIndex n 3 → ℝ) (a b d : Fin n) : sf f a b d = - sf f b a d := by
  simp only [sf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  ring

lemma sf_indices (f : WedgeIndex n 3 → ℝ) (J : WedgeIndex n 3) :
    sf f (indices J 0) (indices J 1) (indices J 2) = f J := by
  have : ∀ K : WedgeIndex n 3, (Matrix.of ![fun r => dl (indices J 0) (indices K r),
      fun r => dl (indices J 1) (indices K r), fun r => dl (indices J 2) (indices K r)]).det
      = if J = K then 1 else 0 := by
    intro K
    have h1 := OMA.X391W3.cmat_apply (1 : Matrix (Fin n) (Fin n) ℝ) J K
    rw [OMA.X391W3.cmat_one, Matrix.one_apply] at h1
    simp only [EmbeddingLike.apply_eq_iff_eq] at h1
    rw [h1]
    congr 1
    ext r s
    fin_cases r <;> simp [dl, Matrix.one_apply]
  simp [sf, this]

end

section
variable {n : ℕ} {E : Type*} [Ring E] [Algebra ℝ E]

lemma pi_ind (P : (WedgeIndex n 3 → ℝ) → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsm : ∀ (r : ℝ) x, P x → P (r • x)) (hs : ∀ J, P (Pi.single J 1)) : ∀ y, P y := by
  intro y
  have : y = ∑ J, y J • (Pi.single J (1 : ℝ) : WedgeIndex n 3 → ℝ) := by
    funext K
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Finset.sum_induction _ P hadd h0 (fun J _ => hsm _ _ (hs J))

noncomputable def T3L (g : Fin n → E) : (WedgeIndex n 3 → ℝ) →ₗ[ℝ] E where
  toFun := T3 g
  map_add' u v := by simp [T3, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by simp [T3, Finset.smul_sum, smul_smul]

lemma T3_add (g : Fin n → E) (x y) : T3 g (x + y) = T3 g x + T3 g y := (T3L g).map_add x y
lemma T3_smul (g : Fin n → E) (r : ℝ) (x) : T3 g (r • x) = r • T3 g x := (T3L g).map_smul r x
lemma T3_zero (g : Fin n → E) : T3 g 0 = 0 := (T3L g).map_zero

lemma dact_add (A : Matrix (Fin n) (Fin n) ℝ) (x y : WedgeIndex n 3 → ℝ) :
    dact A (x + y) = dact A x + dact A y := by
  funext I; simp [dact, mul_add, Finset.sum_add_distrib]
lemma dact_smul (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (x : WedgeIndex n 3 → ℝ) :
    dact A (r • x) = r • dact A x := by
  funext I
  simp only [dact, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ => by ring

lemma mu0_add (x y f : WedgeIndex n 3 → ℝ) : mu0 (x + y) f = mu0 x f + mu0 y f := by
  ext i j; simp [mu0, dact_add, add_dotProduct]
lemma mu0_smul (r : ℝ) (x f : WedgeIndex n 3 → ℝ) : mu0 (r • x) f = r • mu0 x f := by
  ext i j; simp [mu0, dact_smul, smul_dotProduct]
lemma mu0_zero (f : WedgeIndex n 3 → ℝ) : mu0 0 f = 0 := by
  have := mu0_smul 0 0 f; simpa using this

lemma der_add (w c : Fin n → E) (A B : Matrix (Fin n) (Fin n) ℝ) :
    der w c (A + B) = der w c A + der w c B := by
  simp [der, add_smul, Finset.sum_add_distrib]
lemma der_smul (w c : Fin n → E) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    der w c (r • A) = r • der w c A := by
  simp [der, Finset.smul_sum, smul_smul]
lemma der_zero (w c : Fin n → E) : der w c 0 = 0 := by simp [der]

lemma ee_add (w c : Fin n → E) (x y k) : ee w c (x + y) k = ee w c x k + ee w c y k := by
  simp only [ee, T3_add, mul_add, add_mul]; abel
lemma ee_smul (w c : Fin n → E) (r : ℝ) (x k) : ee w c (r • x) k = r • ee w c x k := by
  simp only [ee, T3_smul, mul_smul_comm, smul_mul_assoc, smul_add]
lemma ee_zero (w c : Fin n → E) (k) : ee w c 0 k = 0 := by simp [ee, T3_zero]

lemma single_dot (J : WedgeIndex n 3) (f : WedgeIndex n 3 → ℝ) :
    (Pi.single J 1 : WedgeIndex n 3 → ℝ) ⬝ᵥ f = f J := by simp

lemma der_mu0_single {w c : Fin n → E} (h : Car w c) (f : WedgeIndex n 3 → ℝ)
    (J : WedgeIndex n 3) :
    der w c (mu0 (Pi.single J 1) f) =
      F2 c (T3 w f) (indices J 2) (indices J 1) * c (indices J 0)
      + F2 c (T3 w f) (indices J 0) (indices J 2) * c (indices J 1)
      + F2 c (T3 w f) (indices J 1) (indices J 0) * c (indices J 2) := by
  have e : ∀ (u : Fin n → ℝ) (p : Fin n), lc w u * c p =
      ∑ i, ∑ k, (dl k p * u i) • (w i * c k) := by
    intro u p
    rw [lc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [dl]
  rw [F2_eq h, F2_eq h, F2_eq h, e, e, e, der]
  simp only [← Finset.sum_add_distrib, ← add_smul, mu0_single]

lemma c_sq {w c : Fin n → E} (h : Car w c) (a : Fin n) : c a * c a = 0 :=
  eq_zero_of_eq_neg _ (h.cc a a)

omit [Algebra ℝ E] in
lemma alg1 (a b d F : E) (hba : b * a = -(a * b)) (hda : d * a = -(a * d)) (hdb : d * b = -(b * d))
    (_ha : a * a = 0) (_hb : b * b = 0) (_hd : d * d = 0) :
    b * d * (a * F + F * a) - a * d * (b * F + F * b) + a * b * (d * F + F * d) =
    a * b * d * F + F * (a * b * d)
      - 2 • (d * (b * (a * F + F * a) - (a * F + F * a) * b)
          + (b * (a * F + F * a) - (a * F + F * a) * b) * d)
      + ((d * (b * F + F * b) - (b * F + F * b) * d) * a
        + (a * (d * F + F * d) - (d * F + F * d) * a) * b
        + (b * (a * F + F * a) - (a * F + F * a) * b) * d) := by
  have hba' : ∀ x, b * (a * x) = -(a * (b * x)) := fun x => by rw [← mul_assoc, hba]; noncomm_ring
  have hda' : ∀ x, d * (a * x) = -(a * (d * x)) := fun x => by rw [← mul_assoc, hda]; noncomm_ring
  have hdb' : ∀ x, d * (b * x) = -(b * (d * x)) := fun x => by rw [← mul_assoc, hdb]; noncomm_ring
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hba, hda, hdb, hba', hda', hdb', mul_neg,
    neg_mul, neg_neg, two_smul]
  abel

omit [Algebra ℝ E] in
lemma alg2 (a b d F : E) (hba : b * a = -(a * b)) (hda : d * a = -(a * d)) (hdb : d * b = -(b * d)) :
    a * b * d * F = ((d * (b * F + F * b) - (b * F + F * b) * d) * a
        + (a * (d * F + F * d) - (d * F + F * d) * a) * b
        + (b * (a * F + F * a) - (a * F + F * a) * b) * d)
      - (d * (b * (a * F + F * a) - (a * F + F * a) * b)
          + (b * (a * F + F * a) - (a * F + F * a) * b) * d)
      + ((a * F + F * a) * (b * d) - (b * F + F * b) * (a * d) + (d * F + F * d) * (a * b))
      - F * (a * b * d) := by
  have hba' : ∀ x, b * (a * x) = -(a * (b * x)) := fun x => by rw [← mul_assoc, hba]; noncomm_ring
  have hda' : ∀ x, d * (a * x) = -(a * (d * x)) := fun x => by rw [← mul_assoc, hda]; noncomm_ring
  have hdb' : ∀ x, d * (b * x) = -(b * (d * x)) := fun x => by rw [← mul_assoc, hdb]; noncomm_ring
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hba, hda, hdb, hba', hda', hdb', mul_neg,
    neg_mul, neg_neg]
  abel

/-- s-scalar as an operator -/
lemma scal {w c : Fin n → E} (h : Car w c) (f : WedgeIndex n 3 → ℝ) (J : WedgeIndex n 3) :
    c (indices J 2) * F2 c (T3 w f) (indices J 1) (indices J 0)
      + F2 c (T3 w f) (indices J 1) (indices J 0) * c (indices J 2) = f J • (1 : E) := by
  rw [F3_eq h, sf_indices]; abel

lemma J1op_single {w c : Fin n → E} (h : Car w c) (f : WedgeIndex n 3 → ℝ) (J : WedgeIndex n 3) :
    ∑ i, ee w c (Pi.single J 1) i * F1 c (T3 w f) i =
      T3 c (Pi.single J 1) * T3 w f + T3 w f * T3 c (Pi.single J 1)
       - (2 * f J) • (1 : E) + der w c (mu0 (Pi.single J 1) f) := by
  have e : ∑ i, ee w c (Pi.single J 1) i * F1 c (T3 w f) i =
      c (indices J 1) * c (indices J 2) * F1 c (T3 w f) (indices J 0)
      - c (indices J 0) * c (indices J 2) * F1 c (T3 w f) (indices J 1)
      + c (indices J 0) * c (indices J 1) * F1 c (T3 w f) (indices J 2) := by
    simp only [ee_single h, sub_mul, add_mul, smul_mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    simp [dl]
  rw [e, der_mu0_single h, mul_smul, ← scal h, T3_single]
  have := alg1 (c (indices J 0)) (c (indices J 1)) (c (indices J 2)) (T3 w f) (h.cc _ _) (h.cc _ _)
    (h.cc _ _) (c_sq h _) (c_sq h _) (c_sq h _)
  simp only [F2, F1]
  rw [this]
  simp only [two_smul]

lemma YF_single {w c : Fin n → E} (h : Car w c) (f : WedgeIndex n 3 → ℝ) (J : WedgeIndex n 3) :
    T3 c (Pi.single J 1) * T3 w f = der w c (mu0 (Pi.single J 1) f) - f J • (1 : E)
      + (F1 c (T3 w f) (indices J 0) * (c (indices J 1) * c (indices J 2))
        - F1 c (T3 w f) (indices J 1) * (c (indices J 0) * c (indices J 2))
        + F1 c (T3 w f) (indices J 2) * (c (indices J 0) * c (indices J 1)))
      - T3 w f * T3 c (Pi.single J 1) := by
  rw [der_mu0_single h, ← scal h, T3_single]
  exact alg2 (c (indices J 0)) (c (indices J 1)) (c (indices J 2)) (T3 w f) (h.cc _ _) (h.cc _ _)
    (h.cc _ _)

lemma J1op {w c : Fin n → E} (h : Car w c) (f y : WedgeIndex n 3 → ℝ) :
    ∑ i, ee w c y i * F1 c (T3 w f) i =
      T3 c y * T3 w f + T3 w f * T3 c y - (2 * (y ⬝ᵥ f)) • (1 : E) + der w c (mu0 y f) := by
  revert y
  apply pi_ind
  · simp [ee_zero, T3_zero, mu0_zero, der_zero]
  · intro x y hx hy
    simp only [ee_add, T3_add, mu0_add, der_add, add_mul, mul_add, Finset.sum_add_distrib, hx, hy,
      add_dotProduct, add_smul]
    abel
  · intro r x hx
    simp only [ee_smul, T3_smul, mu0_smul, der_smul, smul_mul_assoc, mul_smul_comm,
      ← Finset.smul_sum, hx, smul_dotProduct, smul_eq_mul, smul_add, smul_sub, smul_smul]
    ring_nf
  · intro J
    rw [J1op_single h, single_dot]

end

section
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- a graded Fock space with nothing in degree at least 9 -/
structure Fock (w c : Fin n → Module.End ℝ M) (G : ℕ → Submodule ℝ M) (vac : M) : Prop where
  car : Car w c
  hw : ∀ k i x, x ∈ G k → w i x ∈ G (k + 1)
  hc : ∀ k i x, x ∈ G (k + 1) → c i x ∈ G k
  hN : ∀ k x, x ∈ G k → der w c 1 x = (k : ℝ) • x
  h9 : ∀ k x, 9 ≤ k → x ∈ G k → x = 0
  v0 : vac ∈ G 0
  vc : ∀ i, c i vac = 0
  vne : vac ≠ 0

variable {w c : Fin n → Module.End ℝ M} {G : ℕ → Submodule ℝ M} {vac : M}

lemma T3_app (g : Fin n → Module.End ℝ M) (x : WedgeIndex n 3 → ℝ) (m : M) :
    T3 g x m = ∑ I, x I • g (indices I 0) (g (indices I 1) (g (indices I 2) m)) := by
  simp [T3, LinearMap.sum_apply]

namespace Fock

lemma T3w (h : Fock w c G vac) (f) {k : ℕ} {x : M} (hx : x ∈ G k) : T3 w f x ∈ G (k + 3) := by
  rw [T3_app]
  exact Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _
    (h.hw _ _ _ (h.hw _ _ _ (h.hw _ _ _ hx)))

lemma T3c (h : Fock w c G vac) (f) {k : ℕ} {x : M} (hx : x ∈ G (k + 3)) : T3 c f x ∈ G k := by
  rw [T3_app]
  exact Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _
    (h.hc _ _ _ (h.hc _ _ _ (h.hc _ _ _ hx)))

lemma F1m (h : Fock w c G vac) (f a) {k : ℕ} {x : M} (hx : x ∈ G (k + 1)) :
    F1 c (T3 w f) a x ∈ G (k + 3) := by
  simp only [F1, LinearMap.add_apply, Module.End.mul_apply]
  exact Submodule.add_mem _ (h.hc _ _ _ (h.T3w f hx)) (h.T3w f (h.hc _ _ _ hx))

lemma F1_8 (h : Fock w c G vac) (f a) {x : M} (hx : x ∈ G 8) : F1 c (T3 w f) a x = 0 :=
  h.h9 10 _ (by norm_num) (h.F1m f a hx)

lemma F2_8 (h : Fock w c G vac) (f a b) {x : M} (hx : x ∈ G 8) : F2 c (T3 w f) b a x = 0 := by
  simp only [F2, LinearMap.sub_apply, Module.End.mul_apply]
  rw [h.F1_8 f a hx, map_zero, h.h9 9 _ le_rfl (h.F1m f a (h.hc 7 b x hx)), sub_zero]

lemma der_vac (h : Fock w c G vac) (A) : der w c A vac = 0 := by
  simp [der, LinearMap.sum_apply, h.vc]

/-- the pairing -/
lemma pair (h : Fock w c G vac) (y z : WedgeIndex n 3 → ℝ) :
    T3 c y (T3 w z vac) = -((y ⬝ᵥ z) • vac) := by
  revert y
  apply pi_ind
  · simp [T3_zero]
  · intro x y hx hy
    rw [T3_add, LinearMap.add_apply, hx, hy, add_dotProduct, add_smul, neg_add]
  · intro r x hx
    rw [T3_smul, LinearMap.smul_apply, hx, smul_dotProduct, smul_eq_mul, mul_smul, smul_neg]
  · intro J
    have := congrArg (fun t : Module.End ℝ M => t vac) (YF_single h.car z J)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, h.der_vac, h.vc, T3_single, map_zero] at this
    rw [T3_single, single_dot]
    simp only [Module.End.mul_apply]
    rw [this]; simp

lemma I1_eq (h : Fock w c G vac) (f z y : WedgeIndex n 3 → ℝ) :
    T3 c y (T3 w f (T3 w z vac)) = der w c (mu0 y f) (T3 w z vac) - (y ⬝ᵥ f) • T3 w z vac
      - der w c (mu0 y z) (T3 w f vac) + (y ⬝ᵥ z) • T3 w f vac := by
  revert y
  apply pi_ind
  · simp [T3_zero, mu0_zero, der_zero]
  · intro x y hx hy
    simp only [T3_add, LinearMap.add_apply, hx, hy, add_dotProduct, add_smul, mu0_add, der_add]
    abel
  · intro r x hx
    simp only [T3_smul, LinearMap.smul_apply, hx, smul_dotProduct, smul_eq_mul, mul_smul, mu0_smul,
      der_smul, smul_sub, smul_add]
  · intro J
    have h1 := congrArg (fun t : Module.End ℝ M => t (T3 w z vac)) (YF_single h.car f J)
    have hF : ∀ a, F1 c (T3 w f) a vac = c a (T3 w f vac) := by
      intro a; simp [F1, h.vc]
    have hF' : ∀ a, F1 c (T3 w z) a vac = c a (T3 w z vac) := by
      intro a; simp [F1, h.vc]
    have hcc : ∀ i a b, F1 c (T3 w f) i (c b (c a (T3 w z vac))) =
        F2 c (T3 w z) b a (c i (T3 w f vac)) := by
      intro i a b
      have h2 : c b (c a (T3 w z vac)) = F2 c (T3 w z) b a vac := by
        simp [F2, h.vc, hF']
      have h3 := congrArg (fun t : Module.End ℝ M => t vac) (F2_F1 h.car f z i a b)
      simp only [Module.End.mul_apply] at h3
      rw [h2, h3, hF]
    have hs : ∀ a b, F2 c (T3 w z) b a = - F2 c (T3 w z) a b := by
      intro a b
      rw [F2_eq h.car, F2_eq h.car, lc, lc, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sf_swap, neg_smul]
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, hcc, h.pair, map_neg, map_smul] at h1
    rw [h1, der_mu0_single h.car z J]
    simp only [LinearMap.add_apply, Module.End.mul_apply, single_dot]
    rw [hs (indices J 2) (indices J 1), hs (indices J 1) (indices J 0)]
    simp only [LinearMap.neg_apply]
    abel

lemma D8a (h : Fock w c G vac) (f y : WedgeIndex n 3 → ℝ) {x : M} (hx : x ∈ G 8) :
    der w c (mu0 y f) x = (3 * (y ⬝ᵥ f)) • x := by
  revert y
  apply pi_ind
  · simp [mu0_zero, der_zero]
  · intro x y hx hy
    simp only [LinearMap.add_apply, hx, hy, add_dotProduct, add_smul, mu0_add, der_add, mul_add]
  · intro r x hx
    simp only [LinearMap.smul_apply, hx, smul_dotProduct, smul_eq_mul, mu0_smul,
      der_smul, smul_smul]
    ring_nf
  · intro J
    have e : ∀ a b d, F2 c (T3 w f) b a (c d x) = sf f a b d • x := by
      intro a b d
      have := congrArg (fun t : Module.End ℝ M => t x) (F3_eq h.car f a b d)
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, h.F2_8 f a b hx, map_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    rw [der_mu0_single h.car]
    simp only [LinearMap.add_apply, Module.End.mul_apply, e, single_dot]
    rw [sf_cyc f (indices J 1), sf_cyc f (indices J 2), sf_indices,
      ← add_smul, ← add_smul]
    ring_nf

lemma D8b (h : Fock w c G vac) (f y : WedgeIndex n 3 → ℝ) (i k : Fin n) {x : M} (hx : x ∈ G 8) :
    F1 c (T3 w f) i (ee w c y k x) = -(mu0 y f i k • x) := by
  revert y
  apply pi_ind
  · simp [mu0_zero, ee_zero]
  · intro x y hx hy
    simp only [LinearMap.add_apply, hx, hy, map_add, ee_add, add_smul, mu0_add, Matrix.add_apply,
      neg_add]
  · intro r x hx
    simp only [LinearMap.smul_apply, hx, map_smul, ee_smul, mu0_smul, Matrix.smul_apply, smul_neg,
      smul_smul, smul_eq_mul]
  · intro J
    have e : ∀ a b, F1 c (T3 w f) i (c a (c b x)) = -(sf f i a b • x) := by
      intro a b
      have h1 := congrArg (fun t : Module.End ℝ M => t x) (F3_eq h.car f i a b)
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, h.F2_8 f i a hx, map_zero] at h1
      have h2 : F2 c (T3 w f) a i (c b x) =
        c a (F1 c (T3 w f) i (c b x)) - F1 c (T3 w f) i (c a (c b x)) := by
        simp [F2]
      have h3 : F1 c (T3 w f) i (c b x) = 0 := h.h9 9 _ le_rfl (h.F1m f i (h.hc 7 b x hx))
      rw [h3, map_zero, zero_sub] at h2
      rw [h2] at h1
      rw [sub_neg_eq_add] at h1
      exact eq_neg_of_add_eq_zero_right h1.symm
    rw [ee_single h.car, mu0_single]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.mul_apply, map_add, map_sub, map_smul, e]
    rw [sf_cyc f i (indices J 1), sf_cyc f i (indices J 0) (indices J 1), sf_cyc f i,
      sf_swap f (indices J 0) (indices J 2)]
    simp only [smul_smul, ← neg_smul, ← sub_smul, ← add_smul]
    congr 1; ring

end Fock

end

section
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
variable {w c : Fin n → Module.End ℝ M} {G : ℕ → Submodule ℝ M} {vac : M}

/-- the composite of the two hook maps -/
noncomputable def XX (w c : Fin n → Module.End ℝ M) (y f : WedgeIndex n 3 → ℝ) (x : M) : M :=
  ∑ i, w i (T3 c y (F1 c (T3 w f) i x))

namespace Fock

lemma der_mu (h : Fock w c G vac) (y f : WedgeIndex n 3 → ℝ) {k : ℕ} {x : M} (hx : x ∈ G k) :
    der w c (mu y f) x = der w c (mu0 y f) x - ((1 / 3 : ℝ) * (y ⬝ᵥ f) * k) • x := by
  rw [mu, sub_eq_add_neg, ← neg_smul, der_add, der_smul, LinearMap.add_apply, LinearMap.smul_apply,
    h.hN k x hx, smul_smul, neg_mul, neg_smul, sub_eq_add_neg]

lemma XX_mem (h : Fock w c G vac) (y f : WedgeIndex n 3 → ℝ) {x : M} (hx : x ∈ G 6) :
    XX w c y f x ∈ G 6 :=
  Submodule.sum_mem _ fun i _ => h.hw 5 i _ (h.T3c y (h.F1m f i hx))

lemma XX_eq (h : Fock w c G vac) (y f : WedgeIndex n 3 → ℝ) {x : M} (hx : x ∈ G 6) :
    XX w c y f x = T3 w f (T3 c y x) + der w c (mu y f) x := by
  have h1 := congrArg (fun t : Module.End ℝ M => t x) (J1op h.car f y)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, LinearMap.sum_apply, ee, h.h9 9 _ le_rfl (h.T3w f hx), map_zero] at h1
  have h2 : ∀ i, w i (F1 c (T3 w f) i x) = 0 := fun i =>
    h.h9 9 _ le_rfl (h.hw 8 i _ (h.F1m f i hx))
  simp only [h2, map_zero, add_zero] at h1
  rw [XX, h1, h.der_mu y f hx, zero_add, sub_add_eq_add_sub, add_sub_assoc]
  congr 3
  push_cast; ring

lemma XX_XX (h : Fock w c G vac) (y f : WedgeIndex n 3 → ℝ)
    (hf : dact (mu y f).transpose y = (2 : ℝ) • y) {x : M} (hx : x ∈ G 6) :
    XX w c y f (XX w c y f x) =
      -(der w c (mu y f) (XX w c y f x) + (2 : ℝ) • XX w c y f x) := by
  have hm : ∀ k, F1 c (T3 w f) k x ∈ G 8 := fun k => h.F1m f k hx
  have h2 : ∀ k, w k (F1 c (T3 w f) k x) = 0 := fun i =>
    h.h9 9 _ le_rfl (h.hw 8 i _ (hm i))
  have h3 : ∀ i, F1 c (T3 w f) i (XX w c y f x) = ∑ k, -(mu0 y f i k • F1 c (T3 w f) k x) := by
    intro i
    rw [XX, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h.D8b f y i k (hm k)]
    simp only [ee, LinearMap.add_apply, Module.End.mul_apply, h2, map_zero, add_zero]
  have h4 : XX w c y f (XX w c y f x) =
      -∑ k, ∑ i, mu0 y f i k • w i (T3 c y (F1 c (T3 w f) k x)) := by
    conv_lhs => rw [XX]
    simp only [h3, map_sum, map_neg, map_smul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  have h5 : ∀ k, der w c (mu y f) (w k (T3 c y (F1 c (T3 w f) k x))) =
      ∑ i, mu0 y f i k • w i (T3 c y (F1 c (T3 w f) k x))
        - (2 : ℝ) • w k (T3 c y (F1 c (T3 w f) k x)) := by
    intro k
    have e1 := congrArg (fun t : Module.End ℝ M => t (T3 c y (F1 c (T3 w f) k x)))
      (der_w h.car (mu y f) k)
    have e2 := congrArg (fun t : Module.End ℝ M => t (F1 c (T3 w f) k x))
      (T3_der h.car (mu y f) y)
    rw [hf, T3_smul] at e2
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] at e1 e2
    rw [h.der_mu y f (hm k), h.D8a f y (hm k)] at e2
    have e3 : der w c (mu y f) (T3 c y (F1 c (T3 w f) k x)) =
        ((1 / 3 : ℝ) * (y ⬝ᵥ f) - 2) • T3 c y (F1 c (T3 w f) k x) := by
      rw [← sub_eq_iff_eq_add] at e2
      rw [← e2, ← sub_smul, map_smul, ← sub_smul]
      congr 1; push_cast; ring
    have e4 : lc w (fun i => mu y f i k) (T3 c y (F1 c (T3 w f) k x)) =
        ∑ i, mu0 y f i k • w i (T3 c y (F1 c (T3 w f) k x))
        - ((1 / 3 : ℝ) * (y ⬝ᵥ f)) • w k (T3 c y (F1 c (T3 w f) k x)) := by
      simp only [lc, mu, Matrix.sub_apply,
        Matrix.smul_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, smul_eq_mul]
      simp
    rw [e1, e3, e4, map_smul, sub_smul]
    abel
  rw [h4]
  conv_rhs => rw [XX]
  rw [map_sum]
  simp only [h5, Finset.sum_sub_distrib, Finset.smul_sum]
  abel

lemma inj (h : Fock w c G vac) {x z : WedgeIndex n 3 → ℝ} (e : T3 w x vac = T3 w z vac) :
    x = z := by
  funext J
  have h1 := h.pair (Pi.single J 1) x
  rw [e, h.pair, single_dot, single_dot, neg_inj, ← sub_eq_zero, ← sub_smul] at h1
  rcases smul_eq_zero.1 h1 with h2 | h2
  · linarith
  · exact absurd h2 h.vne

lemma der_phi (h : Fock w c G vac) (A) (x : WedgeIndex n 3 → ℝ) :
    der w c A (T3 w x vac) = T3 w (dact A x) vac := by
  have := congrArg (fun t : Module.End ℝ M => t vac) (der_T3 h.car A x)
  simpa only [Module.End.mul_apply, LinearMap.add_apply, h.der_vac, map_zero, zero_add] using this

lemma adj (h : Fock w c G vac) (A) (x y : WedgeIndex n 3 → ℝ) :
    y ⬝ᵥ dact A x = dact Aᵀ y ⬝ᵥ x := by
  have := congrArg (fun t : Module.End ℝ M => t (T3 w x vac)) (T3_der h.car A y)
  simp only [Module.End.mul_apply, LinearMap.add_apply, h.der_phi, h.pair, map_neg, map_smul,
    h.der_vac, smul_zero, neg_zero, zero_add, neg_inj] at this
  rw [← sub_eq_zero, ← sub_smul] at this
  rcases smul_eq_zero.1 this with h2 | h2
  · linarith
  · exact absurd h2 h.vne

lemma der_comm {E : Type*} [Ring E] [Algebra ℝ E] {w c : Fin n → E}
    (h : Car w c) (A B : Matrix (Fin n) (Fin n) ℝ) :
    der w c A * der w c B + der w c (B * A) = der w c B * der w c A + der w c (A * B) := by
  have e1 : ∀ k l, der w c A * (w k * c l) + w k * lc c (A l) =
      w k * c l * der w c A + lc w (fun i => A i k) * c l := by
    intro k l
    rw [← mul_assoc, der_w h, add_mul, mul_assoc, mul_assoc, c_der h, mul_add]; abel
  have e2 : der w c (B * A) = ∑ k, ∑ l, B k l • (w k * lc c (A l)) := by
    simp only [der, lc, Matrix.mul_apply, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have e3 : der w c (A * B) = ∑ k, ∑ l, B k l • (lc w (fun i => A i k) * c l) := by
    simp only [der, lc, Matrix.mul_apply, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  rw [e2, e3]
  have e4 : der w c B = ∑ k, ∑ l, B k l • (w k * c l) := rfl
  rw [e4, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← smul_add, e1]

lemma dact_comm (h : Fock w c G vac) (A B) (x : WedgeIndex n 3 → ℝ) :
    dact A (dact B x) + dact (B * A) x = dact B (dact A x) + dact (A * B) x := by
  apply h.inj
  have := congrArg (fun t : Module.End ℝ M => t (T3 w x vac)) (der_comm h.car A B)
  simp only [Module.End.mul_apply, LinearMap.add_apply, h.der_phi] at this
  simpa only [T3_add, LinearMap.add_apply] using this

/-- the annihilator is stable -/
lemma ann (h : Fock w c G vac) (A) (y z : WedgeIndex n 3 → ℝ) (hy : dact Aᵀ y = (2 : ℝ) • y)
    (hz : ∀ A, dact A y ⬝ᵥ z = 0) (B) : dact B y ⬝ᵥ dact A z = 0 := by
  rw [h.adj]
  have := congrArg (fun t => t ⬝ᵥ z) (h.dact_comm Aᵀ B y)
  simp only [add_dotProduct, hz, hy, dact_smul, smul_dotProduct, smul_zero, add_zero] at this
  exact this

lemma step (h : Fock w c G vac) (y f z : WedgeIndex n 3 → ℝ) (hz : ∀ A, dact A y ⬝ᵥ z = 0) :
    T3 c y (T3 w f (T3 w z vac)) = der w c (mu y f) (T3 w z vac) := by
  have h0 : mu0 y z = 0 := by ext i j; simp [mu0, hz]
  have h1 : y ⬝ᵥ z = 0 := by
    have e : dact (1 : Matrix (Fin n) (Fin n) ℝ) y = (3 : ℝ) • y := by
      apply h.inj
      rw [← h.der_phi, h.hN 3 _ (h.T3w y h.v0), T3_smul]; norm_num
    have := hz 1
    rw [e, smul_dotProduct, smul_eq_mul] at this
    linarith
  rw [h.I1_eq, h0, h1, h.der_mu y f (h.T3w z h.v0), der_zero]
  simp only [zero_smul, add_zero, LinearMap.zero_apply, sub_zero]
  congr 2
  push_cast; ring

theorem final (h : Fock w c G vac) : B1Prop n := by
  intro y f hf z hz
  set m := mu y f with hm
  set φ : (WedgeIndex n 3 → ℝ) → M := fun x => T3 w x vac with hφ
  have φD : ∀ x, φ (dact m x) = der w c m (φ x) := fun x => (h.der_phi m x).symm
  have φa : ∀ x x', φ (x + x') = φ x + φ x' := fun x x' => by
    simp only [hφ, T3_add, LinearMap.add_apply]
  have φs : ∀ (r : ℝ) x, φ (r • x) = r • φ x := fun r x => by
    simp only [hφ, T3_smul, LinearMap.smul_apply]
  -- the operator identity from the hypothesis
  have EQ : ∀ x : M, T3 c y (der w c m x) = der w c m (T3 c y x) + (2 : ℝ) • T3 c y x := by
    intro x
    have := congrArg (fun t : Module.End ℝ M => t x) (T3_der h.car m y)
    rw [hf, T3_smul] at this
    simpa only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply] using this
  set u : M := T3 w f (φ z) with hu
  have hu6 : u ∈ G 6 := h.T3w f (h.T3w z h.v0)
  let z1 := dact m z
  have hz1 : ∀ A, dact A y ⬝ᵥ z1 = 0 := h.ann m y z hf hz
  let z2 := dact m z1 + z1
  have hz2 : ∀ A, dact A y ⬝ᵥ z2 = 0 := fun A => by
    rw [dotProduct_add, h.ann m y z1 hf hz1, hz1, add_zero]
  have f1 : φ z1 = T3 c y u := by rw [φD]; exact (h.step y f z hz).symm
  have FY : ∀ x ∈ G 6, T3 w f (T3 c y x) = XX w c y f x - der w c m x := fun x hx => by
    rw [h.XX_eq y f hx]; abel
  have f2 : (2 : ℝ) • φ z2 = T3 c y (XX w c y f u) := by
    have e1 : der w c m (φ z1) = T3 c y (T3 w f (φ z1)) := (h.step y f z1 hz1).symm
    rw [f1, FY u hu6, map_sub, EQ, ← f1] at e1
    have e2 : T3 c y (XX w c y f u) = der w c m (φ z1) + (der w c m (φ z1) + (2 : ℝ) • φ z1) := by
      nth_rewrite 1 [e1]; abel
    rw [e2, φa, φD, smul_add, two_smul ℝ (der w c m (φ z1))]; abel
  have hX6 := h.XX_mem y f hu6
  have f3 : (3 : ℝ) • der w c m (φ z2) = -((6 : ℝ) • φ z2) := by
    have e1 : der w c m (φ z2) = T3 c y (T3 w f (φ z2)) := (h.step y f z2 hz2).symm
    have e2 := congrArg (fun t => (2 : ℝ) • t) e1
    simp only [← map_smul] at e2
    rw [f2, FY _ hX6, h.XX_XX y f hf hu6, map_sub, map_neg, map_add, map_smul, EQ, ← f2,
      map_smul] at e2
    have e3 : (3 : ℝ) • der w c m (φ z2) =
      (1 / 2 : ℝ) • ((2 : ℝ) • der w c m (φ z2) + (4 : ℝ) • der w c m (φ z2)) := by module
    rw [e3]; nth_rewrite 1 [e2]; module
  have f4 : dact m z2 + (2 : ℝ) • z2 = 0 := by
    apply h.inj
    show φ _ = φ 0
    have e : φ 0 = 0 := by simp only [hφ, T3_zero, LinearMap.zero_apply]
    rw [e, φa, φD, φs]
    have : der w c m (φ z2) = (1 / 3 : ℝ) • ((3 : ℝ) • der w c m (φ z2)) := by module
    rw [this, f3]; module
  have hD0 : ∀ (r : ℝ) (x : WedgeIndex n 3 → ℝ), dact m (x + r • x) = dact m x + r • dact m x :=
    fun r x => by rw [dact_add, dact_smul]
  show dact m (dact m (dact m z + (2 : ℝ) • z) + (dact m z + (2 : ℝ) • z)) = 0
  rw [← f4]
  simp only [z2, z1, dact_add, dact_smul, smul_add]
  abel

end Fock

end

section
variable {n : ℕ}

noncomputable def wE (i : Fin n) : Module.End ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)) :=
  LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ) : Fin n → ℝ))

noncomputable def cE (i : Fin n) : Module.End ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)) :=
  CliffordAlgebra.contractLeft (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)

lemma wE_apply (i : Fin n) (x) : wE i x = ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ)) * x := rfl

lemma cE_mul (i : Fin n) (v : Fin n → ℝ) (x : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    cE i (ExteriorAlgebra.ι ℝ v * x) = v i • x - ExteriorAlgebra.ι ℝ v * cE i x :=
  CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℝ (Fin n → ℝ))) _ v x

lemma carE : Car (wE (n := n)) cE where
  ww i j := by
    apply LinearMap.ext; intro x
    simp only [Module.End.mul_apply, LinearMap.neg_apply, wE_apply, ← mul_assoc, ← neg_mul]
    congr 1
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ)
      (Pi.single i 1 : Fin n → ℝ) (Pi.single j 1))
  cc i j := by
    apply LinearMap.ext
    intro x
    exact CliffordAlgebra.contractLeft_comm (Q := (0 : QuadraticForm ℝ (Fin n → ℝ))) _ _ x
  cw i j := by
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      wE_apply, cE_mul, Pi.single_apply]

lemma iota_eq (v : Fin n → ℝ) :
    ExteriorAlgebra.ι ℝ v = ∑ i, v i • ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
  have : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
    funext K
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  simp only [map_sum, map_smul]

lemma der_one_mul (v : Fin n → ℝ) (x : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    der wE cE 1 (ExteriorAlgebra.ι ℝ v * x) =
      ExteriorAlgebra.ι ℝ v * der wE cE 1 x + ExteriorAlgebra.ι ℝ v * x := by
  have e : ∀ i : Fin n, der wE cE 1 (ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ) : Fin n → ℝ) * x) =
      ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ) : Fin n → ℝ) * der wE cE 1 x
        + ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ) : Fin n → ℝ) * x := by
    intro i
    have := congrArg (fun t : Module.End ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)) => t x)
      (der_w carE 1 i)
    have h2 : lc wE (fun k => (1 : Matrix (Fin n) (Fin n) ℝ) k i) = wE i := by
      simp [lc, Matrix.one_apply]
    rw [h2] at this
    simpa only [Module.End.mul_apply, LinearMap.add_apply, wE_apply] using this
  rw [iota_eq v]
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, e, smul_add, Finset.sum_add_distrib]

lemma memSucc {k : ℕ} {P : ExteriorAlgebra ℝ (Fin n → ℝ) → Prop}
    (h1 : ∀ v, ∀ x ∈ ⋀[ℝ]^k (Fin n → ℝ), P (ExteriorAlgebra.ι ℝ v * x))
    (h2 : ∀ x y, P x → P y → P (x + y)) :
    ∀ x ∈ ⋀[ℝ]^(k + 1) (Fin n → ℝ), P x := by
  intro x hx
  change x ∈ LinearMap.range (ExteriorAlgebra.ι ℝ (M := Fin n → ℝ)) ^ (k + 1) at hx
  rw [pow_succ'] at hx
  refine Submodule.mul_induction_on hx ?_ h2
  rintro _ ⟨v, rfl⟩ y hy
  exact h1 v y hy

lemma mul_memE {k : ℕ} (v) {x : ExteriorAlgebra ℝ (Fin n → ℝ)} (hx : x ∈ ⋀[ℝ]^k (Fin n → ℝ)) :
    ExteriorAlgebra.ι ℝ v * x ∈ ⋀[ℝ]^(k + 1) (Fin n → ℝ) := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι ℝ (M := Fin n → ℝ)) ^ (k + 1)
  rw [pow_succ']
  exact Submodule.mul_mem_mul ⟨v, rfl⟩ hx

lemma zeroE {P : ExteriorAlgebra ℝ (Fin n → ℝ) → Prop}
    (h : ∀ r, P (algebraMap ℝ _ r)) : ∀ x ∈ ⋀[ℝ]^0 (Fin n → ℝ), P x := by
  intro x hx
  change x ∈ LinearMap.range (ExteriorAlgebra.ι ℝ (M := Fin n → ℝ)) ^ 0 at hx
  rw [pow_zero, Submodule.mem_one] at hx
  obtain ⟨r, rfl⟩ := hx
  exact h r

lemma cE_zero (i : Fin n) : ∀ x ∈ ⋀[ℝ]^0 (Fin n → ℝ), cE i x = 0 :=
  zeroE fun r => CliffordAlgebra.contractLeft_algebraMap
    (0 : QuadraticForm ℝ (Fin n → ℝ)) _ r

lemma fockE (hn : n ≤ 8) :
    Fock (wE (n := n)) cE (fun k => ⋀[ℝ]^k (Fin n → ℝ)) (1 : ExteriorAlgebra ℝ (Fin n → ℝ)) where
  car := carE
  hw k i x hx := mul_memE _ hx
  hc k i := by
    induction k with
    | zero =>
      refine memSucc ?_ ?_
      · intro v x hx
        rw [cE_mul, cE_zero i x hx, mul_zero, sub_zero]
        exact Submodule.smul_mem _ _ hx
      · intro x y hx hy
        rw [map_add]; exact Submodule.add_mem _ hx hy
    | succ k ih =>
      refine memSucc ?_ ?_
      · intro v x hx
        rw [cE_mul]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) (mul_memE _ (ih x hx))
      · intro x y hx hy
        rw [map_add]; exact Submodule.add_mem _ hx hy
  hN k := by
    induction k with
    | zero =>
      intro x hx
      simp only [der, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
        cE_zero _ x hx, map_zero, smul_zero, Finset.sum_const_zero, Nat.cast_zero, zero_smul]
    | succ k ih =>
      refine memSucc ?_ ?_
      · intro v x hx
        rw [der_one_mul, ih x hx, mul_smul_comm, Nat.cast_succ, add_smul, one_smul]
      · intro x y hx hy
        rw [map_add, hx, hy, smul_add]
  h9 k x hk hx := by
    have h1 : Module.finrank ℝ (⋀[ℝ]^k (Fin n → ℝ)) = 0 := by
      rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
      exact Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Subsingleton (⋀[ℝ]^k (Fin n → ℝ)) := Module.finrank_zero_iff.1 h1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[ℝ]^k (Fin n → ℝ)) 0)
  v0 := by
    change (1 : ExteriorAlgebra ℝ (Fin n → ℝ)) ∈
      LinearMap.range (ExteriorAlgebra.ι ℝ (M := Fin n → ℝ)) ^ 0
    rw [pow_zero]; exact Submodule.one_le.1 le_rfl
  vc i := CliffordAlgebra.contractLeft_one (0 : QuadraticForm ℝ (Fin n → ℝ)) _
  vne := one_ne_zero

end

theorem partB1 (n : ℕ) (hn : n ≤ 8) : OMA.X431.B1Prop n := (fockE hn).final

end OMA.X431B

end

section
open Matrix OMA.S_mo_499644 OMA.X431

namespace OMA.X431C

/-- the coefficient matrix of the derivation action -/
noncomputable def dm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (I J : WedgeIndex n 3) : ℝ :=
  ∑ r : Fin 3, (((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I)
    (indices J)).updateRow r (fun c => A (indices I r) (indices J c))).det

lemma dact_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ)
    (I : WedgeIndex n 3) : dact A x I = ∑ J, dm A I J * x J := rfl

lemma dm_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (I J : WedgeIndex n 3) :
    dm Aᵀ J I = dm A I J := by
  have h1 : ∀ a b : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) a b = (1 : Matrix (Fin n) (Fin n) ℝ) b a := by
    intro a b
    simp [Matrix.one_apply, eq_comm]
  simp only [dm, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.updateRow_apply,
    Matrix.submatrix_apply, Matrix.transpose_apply, h1 (indices J _) (indices I _)]
  simp
  ring

lemma dm_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (I J : WedgeIndex n 3) :
    dm (A + B) I J = dm A I J + dm B I J := by
  simp only [dm, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.updateRow_apply,
    Matrix.submatrix_apply, Matrix.add_apply]
  simp
  ring

lemma dm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (I J : WedgeIndex n 3) :
    dm (c • A) I J = c * dm A I J := by
  simp only [dm, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.updateRow_apply,
    Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  simp
  ring

lemma one_minor {n : ℕ} (I J : WedgeIndex n 3) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I) (indices J)).det =
      if I = J then 1 else 0 := by
  rw [← OMA.X391W3.cmat_apply, OMA.X391W3.cmat_one, Matrix.one_apply]
  simp [OMA.X391W3.toPC.apply_eq_iff_eq]

lemma dm_one {n : ℕ} (I J : WedgeIndex n 3) :
    dm (1 : Matrix (Fin n) (Fin n) ℝ) I J = if I = J then 3 else 0 := by
  have h : ∀ r : Fin 3, (((1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I)
      (indices J)).updateRow r (fun c => (1 : Matrix (Fin n) (Fin n) ℝ) (indices I r) (indices J c)))
      = (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (indices I) (indices J) := by
    intro r
    ext i j
    by_cases hi : i = r
    · subst hi; simp
    · simp [Matrix.updateRow_ne hi]
  simp only [dm, h, one_minor]
  split_ifs <;> simp

/-- bilinear form of the derivation action -/
noncomputable def dL (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (WedgeIndex n 3 → ℝ) →ₗ[ℝ] (WedgeIndex n 3 → ℝ) :=
  LinearMap.mk₂ ℝ dact
    (by intro A B x; funext I; simp [dact_apply, dm_add, add_mul, Finset.sum_add_distrib])
    (by intro c A x; funext I; simp [dact_apply, dm_smul, mul_assoc, Finset.mul_sum])
    (by intro A x y; funext I; simp [dact_apply, mul_add, Finset.sum_add_distrib])
    (by intro c A x; funext I; simp [dact_apply, Finset.mul_sum, mul_left_comm])

lemma dL_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : WedgeIndex n 3 → ℝ) :
    dL n A x = dact A x := rfl

lemma dact_adj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x z : WedgeIndex n 3 → ℝ) :
    dact A x ⬝ᵥ z = x ⬝ᵥ dact Aᵀ z := by
  simp only [dotProduct, dact_apply, dm_transpose, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
  ring

lemma dact_one {n : ℕ} (x : WedgeIndex n 3 → ℝ) :
    dact (1 : Matrix (Fin n) (Fin n) ℝ) x = (3 : ℝ) • x := by
  funext I
  simp [dact_apply, dm_one]

lemma mem_of_perp {ι : Type} [Fintype ι] (W : Submodule ℝ (ι → ℝ)) (w : ι → ℝ)
    (h : ∀ z : ι → ℝ, (∀ x ∈ W, x ⬝ᵥ z = 0) → w ⬝ᵥ z = 0) : w ∈ W := by
  classical
  by_contra hw
  obtain ⟨f, hf, hfw⟩ := Submodule.exists_le_ker_of_notMem hw
  have key : ∀ x : ι → ℝ, x ⬝ᵥ (fun i => f (fun j => if i = j then 1 else 0)) = f x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    rfl
  exact hf (by rw [← key]; exact h _ fun x hx => by rw [key]; exact hfw hx)

theorem sliceProp_of_aux (n : ℕ) (h1 : OMA.X431.B1Prop n) (h2 : OMA.X431.B2Prop n) :
    OMA.X431.SliceProp n := by
  intro y
  obtain ⟨f, hf⟩ := h2 y
  have hB : ∀ x, dact ((2 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (mu y f)ᵀ) x
      = (2 : ℝ) • x - dact (mu y f)ᵀ x := by
    intro x
    rw [← dL_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, dL_apply,
      dL_apply, dact_one, smul_smul]
    norm_num
  refine ⟨(2 / 3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (mu y f)ᵀ, ?_, ?_⟩
  · rw [hB, hf, sub_self]
  · intro v
    simp only [hB]
    have hmem : ∀ w : WedgeIndex n 3 → ℝ, w ∈ LinearMap.range ((dL n).flip y) →
        ∃ A, w = dact A y := by
      rintro w ⟨A, hA⟩
      exact ⟨A, hA.symm⟩
    apply hmem
    apply mem_of_perp
    intro z hz
    have hz' : ∀ A : Matrix (Fin n) (Fin n) ℝ, dact A y ⬝ᵥ z = 0 := fun A => hz _ ⟨A, rfl⟩
    have h := h1 y f hf z hz'
    simp only at h
    simp only [← dL_apply, map_add, map_smul] at h
    simp only [← dL_apply, map_sub, map_smul]
    have adj : ∀ a b : WedgeIndex n 3 → ℝ, dL n (mu y f)ᵀ a ⬝ᵥ b = a ⬝ᵥ dL n (mu y f) b := by
      intro a b
      rw [dL_apply, dL_apply, dact_adj, transpose_transpose]
    simp only [sub_dotProduct, smul_dotProduct, adj]
    have h' := congrArg (fun q => v ⬝ᵥ q) h
    simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h' ⊢
    linarith

lemma dact_single_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y z : WedgeIndex n 3 → ℝ) :
    dact A y ⬝ᵥ z = ∑ i, ∑ j, A i j * mu0 y z i j := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  rw [← dL_apply]
  simp only [map_sum, LinearMap.sum_apply, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : Matrix.single i j (A i j) = (A i j) • Matrix.single i j (1 : ℝ) := by
    simp [Matrix.smul_single]
  rw [h, map_smul, LinearMap.smul_apply, smul_dotProduct, dL_apply, smul_eq_mul]
  rfl

lemma trace_mul_mu0 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y z : WedgeIndex n 3 → ℝ) :
    (A * mu0 y z).trace = dact Aᵀ y ⬝ᵥ z := by
  rw [dact_single_sum, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

lemma trace_mu0 {n : ℕ} (y z : WedgeIndex n 3 → ℝ) : (mu0 y z).trace = 3 * (y ⬝ᵥ z) := by
  have h := trace_mul_mu0 1 y z
  rw [one_mul, transpose_one, dact_one, smul_dotProduct, smul_eq_mul] at h
  exact h

lemma trace_mul_mu {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y z : WedgeIndex n 3 → ℝ) :
    (A * mu y z).trace = dact Aᵀ y ⬝ᵥ z - (1 / 3 : ℝ) * (y ⬝ᵥ z) * A.trace := by
  rw [mu, Matrix.mul_sub, Matrix.trace_sub, trace_mul_mu0, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]

lemma trace_mu {n : ℕ} (y z : WedgeIndex n 3 → ℝ) :
    (mu y z).trace = (9 - (n : ℝ)) / 3 * (y ⬝ᵥ z) := by
  rw [mu, Matrix.trace_sub, trace_mu0, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  simp
  ring

/-- the symmetric operator f ↦ dact (mu y f)ᵀ y -/
noncomputable def muL {n : ℕ} (y : WedgeIndex n 3 → ℝ) :
    (WedgeIndex n 3 → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun f := mu y f
  map_add' f g := by
    ext i j
    simp [mu, mu0, dotProduct_add]
    ring
  map_smul' c f := by
    ext i j
    simp [mu, mu0, dotProduct_smul]
    ring

noncomputable def phiL {n : ℕ} (y : WedgeIndex n 3 → ℝ) :
    (WedgeIndex n 3 → ℝ) →ₗ[ℝ] (WedgeIndex n 3 → ℝ) :=
  ((dL n).flip y) ∘ₗ (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap ∘ₗ (muL y)

lemma phiL_apply {n : ℕ} (y f : WedgeIndex n 3 → ℝ) : phiL y f = dact (mu y f)ᵀ y := rfl

lemma phiL_symm {n : ℕ} (y f z : WedgeIndex n 3 → ℝ) :
    phiL y f ⬝ᵥ z = f ⬝ᵥ phiL y z := by
  have h1 := trace_mul_mu (mu y f) y z
  have h2 := trace_mul_mu (mu y z) y f
  rw [Matrix.trace_mul_comm, h2, trace_mu, trace_mu] at h1
  rw [phiL_apply, phiL_apply, dotProduct_comm f]
  linarith

theorem partB2_of (n : ℕ)
    (htr : ∀ y w : WedgeIndex n 3 → ℝ, dact (mu y w)ᵀ y = 0 → y ⬝ᵥ w = 0) :
    OMA.X431.B2Prop n := by
  intro y
  have hy : y ∈ LinearMap.range (phiL y) := by
    apply mem_of_perp
    intro z hz
    apply htr
    rw [← phiL_apply]
    have h : ∀ f, f ⬝ᵥ phiL y z = 0 := fun f => by
      rw [← phiL_symm]; exact hz _ ⟨f, rfl⟩
    exact dotProduct_self_eq_zero.mp (h _)
  obtain ⟨f, hf⟩ := hy
  exact ⟨(2 : ℝ) • f, by rw [← phiL_apply, map_smul, hf]⟩

section abs
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- derivation of a trilinear form -/
def derT (T : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (N : Module.End ℂ V) (u v w : V) : ℂ :=
  T (N u) v w + T u (N v) w + T u v (N w)

lemma vanish (T : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (N : Module.End ℂ V)
    (hT : ∀ u v w, derT T N u v w = 0) (a b c : ℂ) (habc : a + b + c ≠ 0) :
    ∀ m p q r : ℕ, p + q + r = m → ∀ u v w : V,
      ((N - algebraMap ℂ (Module.End ℂ V) a) ^ p) u = 0 →
      ((N - algebraMap ℂ (Module.End ℂ V) b) ^ q) v = 0 →
      ((N - algebraMap ℂ (Module.End ℂ V) c) ^ r) w = 0 → T u v w = 0 := by
  intro m
  induction m with
  | zero =>
    intro p q r h u v w hu _ _
    obtain rfl : p = 0 := by omega
    have : u = 0 := by simpa using hu
    simp [this]
  | succ m ih =>
    intro p q r h u v w hu hv hw
    rcases p with _ | p
    · have : u = 0 := by simpa using hu
      simp [this]
    rcases q with _ | q
    · have : v = 0 := by simpa using hv
      simp [this]
    rcases r with _ | r
    · have : w = 0 := by simpa using hw
      simp [this]
    have e1 := ih p (q + 1) (r + 1) (by omega) ((N - algebraMap ℂ (Module.End ℂ V) a) u) v w
      (by rw [pow_succ] at hu; exact hu) hv hw
    have e2 := ih (p + 1) q (r + 1) (by omega) u ((N - algebraMap ℂ (Module.End ℂ V) b) v) w
      hu (by rw [pow_succ] at hv; exact hv) hw
    have e3 := ih (p + 1) (q + 1) r (by omega) u v ((N - algebraMap ℂ (Module.End ℂ V) c) w)
      hu hv (by rw [pow_succ] at hw; exact hw)
    have h0 := hT u v w
    simp only [derT] at h0
    simp only [LinearMap.sub_apply, Module.algebraMap_end_apply, map_sub, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at e1 e2 e3
    have : (a + b + c) * T u v w = 0 := by linear_combination h0 - e1 - e2 - e3
    exact (mul_eq_zero.mp this).resolve_left habc

lemma vanish' [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (N : Module.End ℂ V)
    (hT : ∀ u v w, derT T N u v w = 0) (a b c : ℂ) (habc : a + b + c ≠ 0) (u v w : V)
    (hu : u ∈ N.maxGenEigenspace a) (hv : v ∈ N.maxGenEigenspace b)
    (hw : w ∈ N.maxGenEigenspace c) : T u v w = 0 := by
  rw [Module.End.mem_maxGenEigenspace] at hu hv hw
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  obtain ⟨r, hr⟩ := hw
  refine vanish T N hT a b c habc _ p q r rfl u v w ?_ ?_ ?_
  · rw [Algebra.algebraMap_eq_smul_one]; exact hp
  · rw [Algebra.algebraMap_eq_smul_one]; exact hq
  · rw [Algebra.algebraMap_eq_smul_one]; exact hr

open Classical in
lemma exists_scalar [FiniteDimensional ℂ V] (N : Module.End ℂ V) (g : ℂ → ℂ) :
    ∃ A : Module.End ℂ V, ∀ a, ∀ x ∈ N.maxGenEigenspace a, A x = g a • x := by
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    N.independent_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top N)
  refine ⟨(DirectSum.toModule ℂ ℂ V (fun a => g a • (N.maxGenEigenspace a).subtype)) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun a => N.maxGenEigenspace a)
      hds).symm.toLinearMap, ?_⟩
  intro a x hx
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun a => N.maxGenEigenspace a)
      hds).symm x = DirectSum.lof ℂ ℂ (fun a => N.maxGenEigenspace a) a ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (fun a => N.maxGenEigenspace a) a ⟨x, hx⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.toModule_lof]
  simp

open Classical in
theorem abs_trace [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (N : Module.End ℂ V)
    (hT : ∀ u v w, derT T N u v w = 0) :
    ∃ A : Module.End ℂ V, (∀ u v w, derT T A u v w = 0) ∧
      0 ≤ (LinearMap.trace ℂ V (A ∘ₗ N)).re ∧
      (LinearMap.trace ℂ V A).re = (LinearMap.trace ℂ V N).re := by
  obtain ⟨A, hA⟩ := exists_scalar N (fun a => (a.re : ℂ))
  have htop := Module.End.iSup_maxGenEigenspace_eq_top N
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    N.independent_maxGenEigenspace htop
  have hfin : {μ | N.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep N.independent_maxGenEigenspace
  have hNm : ∀ a, Set.MapsTo N (N.maxGenEigenspace a) (N.maxGenEigenspace a) :=
    fun a => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl N) a
  have hAm : ∀ a, Set.MapsTo A (N.maxGenEigenspace a) (N.maxGenEigenspace a) := by
    intro a x hx
    rw [SetLike.mem_coe, hA a x hx]
    exact Submodule.smul_mem _ _ hx
  have hANm : ∀ a, Set.MapsTo (A ∘ₗ N) (N.maxGenEigenspace a) (N.maxGenEigenspace a) :=
    fun a x hx => hAm a (hNm a hx)
  have tN : ∀ a, LinearMap.trace ℂ _ (N.restrict (hNm a)) =
      a * (Module.finrank ℂ (N.maxGenEigenspace a) : ℂ) := by
    intro a
    have h := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent a
      (Commute.one_left (N.restrict (hNm a)))
      (N.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap a)
    have h1 : (1 : Module.End ℂ (N.maxGenEigenspace a)) ∘ₗ (N.restrict (hNm a)) =
      N.restrict (hNm a) := LinearMap.id_comp _
    rw [h1, LinearMap.trace_one] at h
    exact h
  have tA : ∀ a, LinearMap.trace ℂ _ (A.restrict (hAm a)) =
      (a.re : ℂ) * (Module.finrank ℂ (N.maxGenEigenspace a) : ℂ) := by
    intro a
    have h : A.restrict (hAm a) = (a.re : ℂ) • (1 : Module.End ℂ (N.maxGenEigenspace a)) := by
      ext x
      exact hA a x x.2
    rw [h, map_smul, LinearMap.trace_one, smul_eq_mul]
  have tAN : ∀ a, LinearMap.trace ℂ _ ((A ∘ₗ N).restrict (hANm a)) =
      (a.re : ℂ) * (a * (Module.finrank ℂ (N.maxGenEigenspace a) : ℂ)) := by
    intro a
    have h : (A ∘ₗ N).restrict (hANm a) = (a.re : ℂ) • N.restrict (hNm a) := by
      ext x
      exact hA a _ (hNm a x.2)
    rw [h, map_smul, tN, smul_eq_mul]
  refine ⟨A, ?_, ?_, ?_⟩
  · intro u v w
    have hu : u ∈ ⨆ a, N.maxGenEigenspace a := by rw [htop]; trivial
    have hv : v ∈ ⨆ a, N.maxGenEigenspace a := by rw [htop]; trivial
    have hw : w ∈ ⨆ a, N.maxGenEigenspace a := by rw [htop]; trivial
    induction hu using Submodule.iSup_induction' with
    | zero => simp [derT]
    | add x y _ _ hx hy =>
      simp only [derT, map_add, LinearMap.add_apply] at hx hy ⊢
      linear_combination hx + hy
    | mem a u hu =>
    induction hv using Submodule.iSup_induction' with
    | zero => simp [derT]
    | add x y _ _ hx hy =>
      simp only [derT, map_add, LinearMap.add_apply] at hx hy ⊢
      linear_combination hx + hy
    | mem b v hv =>
    induction hw using Submodule.iSup_induction' with
    | zero => simp [derT]
    | add x y _ _ hx hy =>
      simp only [derT, map_add] at hx hy ⊢
      linear_combination hx + hy
    | mem c w hw =>
    simp only [derT, hA a u hu, hA b v hv, hA c w hw, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases h : a + b + c = 0
    · have h' : ((a.re : ℂ) + b.re + c.re) = 0 := by
        have := congrArg Complex.re h
        simp only [Complex.add_re, Complex.zero_re] at this
        exact_mod_cast this
      linear_combination (T u v w) * h'
    · rw [vanish' T N hT a b c h u v w hu hv hw]
      ring
  · rw [LinearMap.trace_eq_sum_trace_restrict' hds hfin hANm, Complex.re_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    rw [tAN]
    have : ((a.re : ℂ) * (a * (Module.finrank ℂ (N.maxGenEigenspace a) : ℂ))).re =
        a.re * a.re * (Module.finrank ℂ (N.maxGenEigenspace a) : ℝ) := by
      simp [Complex.mul_re]
      ring
    rw [this]
    exact mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  · rw [LinearMap.trace_eq_sum_trace_restrict' hds hfin hNm,
      LinearMap.trace_eq_sum_trace_restrict' hds hfin hAm, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tA, tN]
    simp [Complex.mul_re]

end abs

/-- three by three minor of the rows u, v, w at the columns J -/
def det3 {n : ℕ} (u v w : Fin n → ℂ) (J : WedgeIndex n 3) : ℂ :=
  u (indices J 0) * v (indices J 1) * w (indices J 2)
    - u (indices J 0) * v (indices J 2) * w (indices J 1)
    - u (indices J 1) * v (indices J 0) * w (indices J 2)
    + u (indices J 1) * v (indices J 2) * w (indices J 0)
    + u (indices J 2) * v (indices J 0) * w (indices J 1)
    - u (indices J 2) * v (indices J 1) * w (indices J 0)

noncomputable def triF {n : ℕ} (y : WedgeIndex n 3 → ℝ) (u v w : Fin n → ℂ) : ℂ :=
  ∑ J, (y J : ℂ) * det3 u v w J

noncomputable def triL {n : ℕ} (y : WedgeIndex n 3 → ℝ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun u := LinearMap.mk₂ ℂ (triF y u)
    (by
      intro a b c
      simp only [triF, det3, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_congr rfl fun J _ => by ring)
    (by
      intro a b c
      simp only [triF, det3, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun J _ => by ring)
    (by
      intro a b c
      simp only [triF, det3, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_congr rfl fun J _ => by ring)
    (by
      intro a b c
      simp only [triF, det3, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun J _ => by ring)
  map_add' a b := by
    refine LinearMap.ext₂ fun c d => ?_
    simp only [LinearMap.add_apply, LinearMap.mk₂_apply, triF, det3, ← Finset.sum_add_distrib,
      Pi.add_apply]
    exact Finset.sum_congr rfl fun J _ => by ring
  map_smul' a b := by
    refine LinearMap.ext₂ fun c d => ?_
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, triF, det3, Finset.mul_sum,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact Finset.sum_congr rfl fun J _ => by ring

lemma triL_apply {n : ℕ} (y : WedgeIndex n 3 → ℝ) (u v w : Fin n → ℂ) :
    triL y u v w = ∑ J, (y J : ℂ) * det3 u v w J := rfl

lemma triL_swap12 {n : ℕ} (y : WedgeIndex n 3 → ℝ) (u v w : Fin n → ℂ) :
    triL y v u w = - triL y u v w := by
  simp only [triL_apply, det3, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun J _ => by ring

lemma triL_swap23 {n : ℕ} (y : WedgeIndex n 3 → ℝ) (u v w : Fin n → ℂ) :
    triL y u w v = - triL y u v w := by
  simp only [triL_apply, det3, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun J _ => by ring

/-- standard basis vector -/
noncomputable def ev {n : ℕ} (i : Fin n) : Fin n → ℂ := Pi.single i 1

lemma ev_apply {n : ℕ} (i j : Fin n) :
    ev i j = (((1 : Matrix (Fin n) (Fin n) ℝ) i j : ℝ) : ℂ) := by
  by_cases h : i = j
  · subst h; simp [ev]
  · rw [ev, Pi.single_eq_of_ne (Ne.symm h), Matrix.one_apply_ne h]; simp

lemma toLin_ev {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (Matrix.toLin' M) (ev i) j = M j i := by
  simp [ev, Matrix.toLin'_apply]

lemma derT_eq {n : ℕ} (y : WedgeIndex n 3 → ℝ) (M : Matrix (Fin n) (Fin n) ℂ)
    (I : WedgeIndex n 3) :
    derT (triL y) (Matrix.toLin' M) (ev (indices I 0)) (ev (indices I 1)) (ev (indices I 2)) =
      ((dact (M.map Complex.re)ᵀ y I : ℝ) : ℂ)
        + ((dact (M.map Complex.im)ᵀ y I : ℝ) : ℂ) * Complex.I := by
  simp only [derT, triL_apply, dact_apply, Complex.ofReal_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hM : ∀ i j, M i j = (((M i j).re : ℝ) : ℂ) + (((M i j).im : ℝ) : ℂ) * Complex.I :=
    fun i j => (Complex.re_add_im _).symm
  simp only [det3, toLin_ev, ev_apply, dm, Fin.sum_univ_three, Matrix.det_fin_three,
    Matrix.updateRow_apply, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.map_apply]
  rw [hM (indices J 0) (indices I 0), hM (indices J 1) (indices I 0), hM (indices J 2) (indices I 0),
    hM (indices J 0) (indices I 1), hM (indices J 1) (indices I 1), hM (indices J 2) (indices I 1),
    hM (indices J 0) (indices I 2), hM (indices J 1) (indices I 2), hM (indices J 2) (indices I 2)]
  simp [-Complex.re_add_im]
  ring

lemma derT_swap12 {n : ℕ} (y : WedgeIndex n 3 → ℝ) (N : Module.End ℂ (Fin n → ℂ))
    (u v w : Fin n → ℂ) : derT (triL y) N v u w = - derT (triL y) N u v w := by
  simp only [derT]
  rw [triL_swap12 y u (N v), triL_swap12 y (N u) v, triL_swap12 y u v]
  ring

lemma derT_swap23 {n : ℕ} (y : WedgeIndex n 3 → ℝ) (N : Module.End ℂ (Fin n → ℂ))
    (u v w : Fin n → ℂ) : derT (triL y) N u w v = - derT (triL y) N u v w := by
  simp only [derT]
  rw [triL_swap23 y (N u) v, triL_swap23 y u v (N w), triL_swap23 y u (N v) w]
  ring

lemma exists_index {n : ℕ} (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    ∃ I : WedgeIndex n 3, indices I 0 = i ∧ indices I 1 = j ∧ indices I 2 = k := by
  have hc : ({i, j, k} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨i, j, k, hij.ne, (hij.trans hjk).ne, hjk.ne, rfl⟩
  have hm : StrictMono (![i, j, k] : Fin 3 → Fin n) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    exact hij.trans hjk
  have h := Finset.orderEmbOfFin_unique hc (f := ![i, j, k])
    (by intro x; fin_cases x <;> simp) hm
  refine ⟨⟨{i, j, k}, hc⟩, ?_, ?_, ?_⟩
  · exact (congrFun h 0).symm
  · exact (congrFun h 1).symm
  · exact (congrFun h 2).symm

lemma alt_zero {n : ℕ} (f : Fin n → Fin n → Fin n → ℂ) (h12 : ∀ i j k, f j i k = - f i j k)
    (h23 : ∀ i j k, f i k j = - f i j k) (h : ∀ i j k, i < j → j < k → f i j k = 0) :
    ∀ i j k, f i j k = 0 := by
  have e12 : ∀ i k, f i i k = 0 := fun i k => self_eq_neg.mp (h12 i i k)
  have e23 : ∀ i j, f i j j = 0 := fun i j => self_eq_neg.mp (h23 i j j)
  intro i j k
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rcases lt_trichotomy j k with h2 | h2 | h2
    · exact h _ _ _ h1 h2
    · subst h2; exact e23 _ _
    · rcases lt_trichotomy i k with h3 | h3 | h3
      · rw [h23 i k j, h _ _ _ h3 h2, neg_zero]
      · subst h3; rw [h23 i i j, e12, neg_zero]
      · rw [h23 i k j, h12 k i j, h _ _ _ h3 h1, neg_zero, neg_zero]
  · subst h1; exact e12 _ _
  · rcases lt_trichotomy i k with h2 | h2 | h2
    · rw [h12 j i k, h _ _ _ h1 h2, neg_zero]
    · subst h2; rw [h12 j i i, e23, neg_zero]
    · rcases lt_trichotomy j k with h3 | h3 | h3
      · rw [h12 j i k, h23 j k i, h _ _ _ h3 h2, neg_zero, neg_zero]
      · subst h3; exact e23 _ _
      · rw [h12 j i k, h23 j k i, h12 k j i, h _ _ _ h3 h1, neg_zero, neg_zero, neg_zero]

lemma lin_zero {n : ℕ} (f : (Fin n → ℂ) →ₗ[ℂ] ℂ) (h : ∀ i, f (ev i) = 0) (u : Fin n → ℂ) :
    f u = 0 := by
  have : f = 0 := (Pi.basisFun ℂ (Fin n)).ext fun i => by
    simpa [ev, Pi.basisFun_apply] using h i
  rw [this, LinearMap.zero_apply]

lemma derT_zero {n : ℕ} (y : WedgeIndex n 3 → ℝ) (N : Module.End ℂ (Fin n → ℂ))
    (h : ∀ I : WedgeIndex n 3,
      derT (triL y) N (ev (indices I 0)) (ev (indices I 1)) (ev (indices I 2)) = 0) :
    ∀ u v w, derT (triL y) N u v w = 0 := by
  have h0 : ∀ i j k, derT (triL y) N (ev i) (ev j) (ev k) = 0 := by
    apply alt_zero (fun i j k => derT (triL y) N (ev i) (ev j) (ev k))
    · intro i j k; exact derT_swap12 _ _ _ _ _
    · intro i j k; exact derT_swap23 _ _ _ _ _
    · intro i j k hij hjk
      obtain ⟨I, rfl, rfl, rfl⟩ := exists_index i j k hij hjk
      exact h I
  intro u v w
  set T := triL y
  refine lin_zero (((T ∘ₗ N).flip v).flip w + (T.flip (N v)).flip w + (T.flip v).flip (N w))
    (fun i => ?_) u
  refine lin_zero ((T (N (ev i))).flip w + ((T (ev i)) ∘ₗ N).flip w + (T (ev i)).flip (N w))
    (fun j => ?_) v
  exact lin_zero (T (N (ev i)) (ev j) + T (ev i) (N (ev j)) + (T (ev i) (ev j)) ∘ₗ N)
    (fun k => h0 i j k) w

lemma dact_zero_left {n : ℕ} (y : WedgeIndex n 3 → ℝ) :
    dact (0 : Matrix (Fin n) (Fin n) ℝ) y = 0 := by
  rw [← dL_apply, map_zero, LinearMap.zero_apply]

theorem trace_zero (n : ℕ) (hn : n ≤ 8) (y w : WedgeIndex n 3 → ℝ)
    (h : dact (mu y w)ᵀ y = 0) : y ⬝ᵥ w = 0 := by
  set N := mu y w with hN
  have hNc : ∀ a b c, derT (triL y) (Matrix.toLin' (N.map Complex.ofReal)) a b c = 0 := by
    apply derT_zero
    intro I
    rw [derT_eq]
    have e1 : (N.map Complex.ofReal).map Complex.re = N := by ext i j; simp
    have e2 : (N.map Complex.ofReal).map Complex.im = 0 := by ext i j; simp
    rw [e1, e2, h, transpose_zero, dact_zero_left]
    simp
  obtain ⟨A, hA, hpos, htr⟩ := abs_trace (triL y) _ hNc
  obtain ⟨M, rfl⟩ : ∃ M, A = Matrix.toLin' M := ⟨LinearMap.toMatrix' A, by simp⟩
  have hM : dact (M.map Complex.re)ᵀ y = 0 := by
    funext I
    have := hA (ev (indices I 0)) (ev (indices I 1)) (ev (indices I 2))
    rw [derT_eq] at this
    have := congrArg Complex.re this
    simpa using this
  rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq] at hpos
  rw [Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq] at htr
  have t1 : (M * N.map Complex.ofReal).trace.re = (M.map Complex.re * N).trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  have t2 : M.trace.re = (M.map Complex.re).trace := by simp [Matrix.trace]
  have t3 : (N.map Complex.ofReal).trace.re = N.trace := by simp [Matrix.trace]
  rw [t1, hN, trace_mul_mu, hM, zero_dotProduct] at hpos
  rw [t2, t3, hN, trace_mu] at htr
  rw [htr] at hpos
  have h9 : (0 : ℝ) < 9 - n := by
    have : (n : ℝ) ≤ 8 := by exact_mod_cast hn
    linarith
  have hsq : (9 - (n : ℝ)) * (y ⬝ᵥ w) ^ 2 ≤ 0 := by nlinarith
  have : (y ⬝ᵥ w) ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    exact absurd hsq (not_le.mpr (mul_pos h9 hc))
  exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg _))

theorem partB2 (n : ℕ) (hn : n ≤ 8) : OMA.X431.B2Prop n :=
  partB2_of n (trace_zero n hn)

theorem sliceProp_of (n : ℕ) (hn : n ≤ 8) (h1 : OMA.X431.B1Prop n) : OMA.X431.SliceProp n :=
  sliceProp_of_aux n h1 (partB2 n hn)

end OMA.X431C

end

namespace OMA.X431

theorem finTri (n : ℕ) (hn : n ≤ 8) :
    (Set.range (OMA.S_mo_499644.orbit (n := n) (k := 3))).Finite :=
  OMA.X431A.partA n (OMA.X431C.sliceProp_of n hn (OMA.X431B.partB1 n hn))

end OMA.X431

theorem OMA.solution : type_of% @OMA.S_mo_499644.main :=
  OMA.X426W1.reduction_trivectors (OMA.X431.finTri 6 (by omega)) (OMA.X431.finTri 7 (by omega))
    (OMA.X431.finTri 8 (by omega))
