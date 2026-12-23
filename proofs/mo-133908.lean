import OMAStatements.S_mo_133908

-- Crux: For every pair of commutative rings R and S, every R-algebra structure
-- on S with S faithfully flat over R, and every R-module M, if S ⊗[R] M is
-- projective as an S-module, then M is projective as an R-module.

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_133908 (FormallySmooth)

universe u

-- end original header

namespace Mo133908

open TensorProduct

section Faithful

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem memRangeOfTensor (f : M →ₗ[R] N) (y : N) (z : S ⊗[R] M)
    (hz : f.lTensor S z = (1 : S) ⊗ₜ[R] y) : y ∈ LinearMap.range f := by
  let q := (LinearMap.range f).mkQ
  have hq : q.comp f = 0 := by ext x; simp [q]
  have hy : (1 : S) ⊗ₜ[R] q y = (1 : S) ⊗ₜ[R] (0 : N ⧸ LinearMap.range f) := by
    rw [← LinearMap.lTensor_tmul, ← hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hq]
    simp
  have hzero := (Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := S)
    (N ⧸ LinearMap.range f)) hy
  exact (Submodule.Quotient.mk_eq_zero _).mp hzero

private theorem solveFiniteEquations {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ι → R) (b : κ → M) (v : ι → S ⊗[R] M)
    (hv : ∀ j, ∑ i, c j i • v i = (1 : S) ⊗ₜ[R] b j) :
    ∃ w : ι → M, ∀ j, ∑ i, c j i • w i = b j := by
  classical
  let L : (ι → M) →ₗ[R] (κ → M) :=
    LinearMap.pi fun j ↦ ∑ i, c j i • LinearMap.proj i
  have hL (w : ι → M) (j : κ) : L w j = ∑ i, c j i • w i := by
    simp [L]
  let e₁ := TensorProduct.piRight R S S (fun _ : ι ↦ M)
  let e₂ := TensorProduct.piRight R S S (fun _ : κ ↦ M)
  have he (z : S ⊗[R] (ι → M)) (j : κ) :
      e₂ (L.lTensor S z) j = ∑ i, c j i • e₁ z i := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s w =>
      simp only [LinearMap.lTensor_tmul, e₁, e₂, TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul, hL, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    | add z z' hz hz' =>
      rw [map_add, map_add, Pi.add_apply, hz, hz']
      simp [Finset.sum_add_distrib, smul_add]
  have hb : L.lTensor S (e₁.symm v) = (1 : S) ⊗ₜ[R] b := by
    apply e₂.injective
    funext j
    rw [he, e₁.apply_symm_apply]
    simpa [e₂] using hv j
  obtain ⟨w, hw⟩ := memRangeOfTensor L b _ hb
  exact ⟨w, fun j ↦ (hL w j).symm.trans (congrFun hw j)⟩

end Faithful

section InverseLimit

variable {α : ℕ → Type*} (r : ∀ n m : ℕ, n ≤ m → α m → α n)
  (rid : ∀ n x, r n n (le_refl n) x = x)
  (rcomp : ∀ n m k hnm hmk x, r n m hnm (r m k hmk x) = r n k (hnm.trans hmk) x)

include rid rcomp

/-- A countable inverse system of nonempty sets with stabilizing images has a point. -/
private theorem existsCompatible (hne : ∀ n, Nonempty (α n))
    (hs : ∀ n, ∃ m, ∃ h : n ≤ m, ∀ k (hmk : m ≤ k),
      Set.range (r n k (h.trans hmk)) = Set.range (r n m h)) :
    ∃ a : ∀ n, α n, ∀ n m h, r n m h (a m) = a n := by
  classical
  choose m hm hstable using hs
  let β (n : ℕ) := Set.range (r n (m n) (hm n))
  have hsurlift (n : ℕ) (x : α n) (hx : x ∈ β n) :
      ∃ y : α (n+1), y ∈ β (n+1) ∧ r n (n+1) (Nat.le_succ n) y = x := by
    let k := max (m n) (m (n+1))
    have hn : m n ≤ k := le_max_left _ _
    have hs : m (n+1) ≤ k := le_max_right _ _
    have hx' : x ∈ Set.range (r n k ((hm n).trans hn)) := (hstable n k hn).symm ▸ hx
    obtain ⟨z, rfl⟩ := hx'
    refine ⟨r (n+1) k ((hm (n+1)).trans hs) z, ?_, ?_⟩
    · change r (n+1) k _ z ∈ Set.range (r (n+1) (m (n+1)) (hm (n+1)))
      rw [← hstable (n+1) k hs]
      exact Set.mem_range_self z
    · exact rcomp _ _ _ _ _ _
  let a : ∀ n, β n :=
    Nat.rec ⟨_, Set.mem_range_self (Classical.choice (hne (m 0)))⟩
      (fun n x ↦ ⟨(hsurlift n x x.property).choose,
        (hsurlift n x x.property).choose_spec.1⟩)
  refine ⟨fun n ↦ (a n).val, fun n k hnk ↦ ?_⟩
  induction k, hnk using Nat.le_induction with
  | base => exact rid _ _
  | succ k hnk ih =>
    rw [← rcomp _ _ _ hnk (Nat.le_succ k)]
    rw [show r k (k+1) (Nat.le_succ k) (a (k+1)).val = (a k).val from by
      change r k (k+1) _ ((hsurlift k (a k).val (a k).property).choose) = (a k).val
      exact (hsurlift k (a k).val (a k).property).choose_spec.2]
    exact ih

end InverseLimit


section CountableSplit

variable {R S K ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] [AddCommGroup K] [Module R K]

private theorem combination_eq_sum {N : Type*} [AddCommMonoid N] [Module R N]
    (J : Finset ι) (a : ι →₀ R) (ha : a.support ⊆ J) (v : ι → N) :
    Finsupp.linearCombination R v a = ∑ i : J, a i • v i := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ ha _ (by simp)]
  exact (Finset.sum_attach J fun i ↦ a i • v i).symm

private theorem combination_congr {N : Type*} [AddCommMonoid N] [Module R N]
    (J : Finset ι) (a : ι →₀ R) (ha : a.support ⊆ J) (v w : ι → N)
    (h : ∀ i ∈ J, v i = w i) :
    Finsupp.linearCombination R v a = Finsupp.linearCombination R w a := by
  rw [combination_eq_sum J a ha, combination_eq_sum J a ha]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i • ·) (h i i.property)

private theorem solveFinsuppEquations {κ : Type*} [Fintype κ]
    (a : κ → ι →₀ R) (b : κ → K) (v : ι → S ⊗[R] K)
    (hv : ∀ j, Finsupp.linearCombination R v (a j) = (1 : S) ⊗ₜ[R] b j) :
    ∃ w : ι → K, ∀ j, Finsupp.linearCombination R w (a j) = b j := by
  classical
  let J := Finset.univ.biUnion fun j ↦ (a j).support
  have hJ (j : κ) : (a j).support ⊆ J :=
    fun i hi ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩
  obtain ⟨w, hw⟩ := solveFiniteEquations (S := S) (fun j (i : J) ↦ a j i) b
    (fun i : J ↦ v i) (by intro j; rw [← combination_eq_sum J (a j) (hJ j), hv])
  let w' (i : ι) := if hi : i ∈ J then w ⟨i, hi⟩ else 0
  refine ⟨w', fun j ↦ ?_⟩
  rw [combination_eq_sum J (a j) (hJ j)]
  simpa [w'] using hw j

private theorem combination_tmul (v : ι → K) (a : ι →₀ R) :
    Finsupp.linearCombination R (fun i ↦ (1 : S) ⊗ₜ[R] v i) a =
      (1 : S) ⊗ₜ[R] Finsupp.linearCombination R v a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, tmul_add]
  | single i c => simp [Finsupp.linearCombination_single, tmul_smul]

private theorem combination_tensorMap {N : Type*} [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] (s : (S ⊗[R] (ι →₀ R)) →ₗ[S] N)
    (a : ι →₀ R) :
    Finsupp.linearCombination R (fun i ↦ s ((1 : S) ⊗ₜ[R] Finsupp.single i 1)) a =
      s ((1 : S) ⊗ₜ[R] a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [tmul_add, ha, hb]
  | single i c =>
    rw [Finsupp.linearCombination_single, ← LinearMap.map_smul_of_tower s]
    congr 1
    rw [← tmul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

private noncomputable def extendToTensor
    (v : ι → S ⊗[R] K) : (S ⊗[R] (ι →₀ R)) →ₗ[S] (S ⊗[R] K) :=
  ((Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).baseChange S).constr S v

private theorem extendToTensor_tmul (v : ι → S ⊗[R] K) (a : ι →₀ R) :
    extendToTensor v ((1 : S) ⊗ₜ[R] a) = Finsupp.linearCombination R v a := by
  rw [← combination_tensorMap]
  apply congrArg (fun y : ι → S ⊗[R] K ↦ Finsupp.linearCombination R y a)
  funext i
  let B : Module.Basis ι R (ι →₀ R) := Finsupp.basisSingleOne
  change (B.baseChange S).constr S v ((1 : S) ⊗ₜ[R] B i) = v i
  rw [← Module.Basis.baseChange_apply, Module.Basis.constr_basis]

private theorem spanInitial {N : Type*} [AddCommMonoid N] [Module S N]
    (r : ℕ → N) (x : N) (hx : x ∈ Submodule.span S (Set.range r)) :
    ∃ n, x ∈ Submodule.span S (r '' Set.Iio n) := by
  refine Submodule.span_induction (fun y hy ↦ ?_) ?_ (fun y z _ _ hy hz ↦ ?_)
    (fun a y _ hy ↦ ?_) hx
  · obtain ⟨i, rfl⟩ := hy
    exact ⟨i+1, Submodule.subset_span ⟨i, Nat.lt_succ_self i, rfl⟩⟩
  · exact ⟨0, Submodule.zero_mem _⟩
  · obtain ⟨n, hn⟩ := hy
    obtain ⟨m, hm⟩ := hz
    exact ⟨max n m, Submodule.add_mem _
      (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_max_left _ _))) hn)
      (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (le_max_right _ _))) hm)⟩
  · obtain ⟨n, hn⟩ := hy
    exact ⟨n, Submodule.smul_mem _ a hn⟩

set_option maxHeartbeats 1500000 in
private theorem solveCountableEquations (a : ℕ → ι →₀ R) (b : ℕ → K)
    (s : (S ⊗[R] (ι →₀ R)) →ₗ[S] (S ⊗[R] K))
    (P : (S ⊗[R] (ι →₀ R)) →ₗ[S] (S ⊗[R] (ι →₀ R)))
    (heq : ∀ j, s ((1 : S) ⊗ₜ[R] a j) = (1 : S) ⊗ₜ[R] b j)
    (hP : ∀ j, P ((1 : S) ⊗ₜ[R] a j) = (1 : S) ⊗ₜ[R] a j)
    (hspan : ∀ i, P ((1 : S) ⊗ₜ[R] Finsupp.single i 1) ∈
      Submodule.span S (Set.range fun j ↦ (1 : S) ⊗ₜ[R] a j))
    (e : ℕ → ι) (he : Function.Surjective e) :
    ∃ t : ι → K, ∀ j, Finsupp.linearCombination R t (a j) = b j := by
  classical
  let J (n : ℕ) : Finset ι :=
    ((Finset.range n).image e) ∪ (Finset.range n).biUnion fun j ↦ (a j).support
  have hJ : Monotone J := by
    intro n m h i hi
    simp only [J, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_biUnion] at hi ⊢
    exact hi.imp (fun ⟨j, hj, hij⟩ ↦ ⟨j, hj.trans_le h, hij⟩)
      (fun ⟨j, hj, hij⟩ ↦ ⟨j, hj.trans_le h, hij⟩)
  have hJr {n j : ℕ} (hj : j < n) : (a j).support ⊆ J n := by
    intro i hi
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hi⟩)
  have hJe (i : ι) : ∃ n, i ∈ J n := by
    obtain ⟨k, rfl⟩ := he i
    exact ⟨k+1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
      (Nat.lt_succ_self k), rfl⟩)⟩
  let restr {n : ℕ} (w : ι → K) (i : J n) := w i
  let fill {n : ℕ} (w : J n → K) (i : ι) := if hi : i ∈ J n then w ⟨i, hi⟩ else 0
  let X (n : ℕ) := {w : J n → K // ∀ j : Fin n,
    Finsupp.linearCombination R (fill w) (a j) = b j}
  let makes {n : ℕ} (w : ι → K)
      (hw : ∀ j : Fin n, Finsupp.linearCombination R w (a j) = b j) : X n :=
    ⟨restr w, fun j ↦ (combination_congr (J n) _ (hJr j.isLt) _ w
      (by intro i hi; simp [fill, restr, hi])).trans (hw j)⟩
  let cut (n m : ℕ) (hnm : n ≤ m) (w : X m) : X n :=
    ⟨fun i ↦ w.val ⟨i, hJ hnm i.property⟩, fun j ↦
      (combination_congr (J n) _ (hJr j.isLt) _ (fill w.val)
        (by intro i hi; simp [fill, hi, hJ hnm hi])).trans
        (w.property ⟨j, j.isLt.trans_le hnm⟩)⟩
  have hcutId : ∀ n x, cut n n le_rfl x = x := by intro n x; rfl
  have hcutComp : ∀ n m k hnm hmk x,
      cut n m hnm (cut m k hmk x) = cut n k (hnm.trans hmk) x := by intros; rfl
  have hne (n : ℕ) : Nonempty (X n) := by
    obtain ⟨w, hw⟩ := solveFinsuppEquations (fun j : Fin n ↦ a j) (fun j ↦ b j)
      (fun i ↦ s ((1 : S) ⊗ₜ[R] Finsupp.single i 1))
      (fun j ↦ (combination_tensorMap s _).trans (heq j))
    exact ⟨makes w hw⟩
  have hstable : ∀ n, ∃ m, ∃ h : n ≤ m, ∀ k (hmk : m ≤ k),
      Set.range (cut n k (h.trans hmk)) = Set.range (cut n m h) := by
    intro n
    have hbound (i : J n) : ∃ m, P ((1 : S) ⊗ₜ[R] Finsupp.single (i : ι) 1) ∈
        Submodule.span S ((fun j ↦ (1 : S) ⊗ₜ[R] a j) '' Set.Iio m) := by
      exact spanInitial _ _ (hspan i)
    choose bound hb using hbound
    let m := max n (Finset.univ.sup bound)
    have hnm : n ≤ m := le_max_left _ _
    refine ⟨m, hnm, fun k hmk ↦ Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨cut m k hmk x, hcutComp n m k hnm hmk x⟩
    · rintro _ ⟨x, rfl⟩
      let w := extendToTensor (fun i ↦ (1 : S) ⊗ₜ[R] fill x.val i)
      let d := w - s
      have hd (j : ℕ) (hj : j < m) : d ((1 : S) ⊗ₜ[R] a j) = 0 := by
        change w _ - s _ = 0
        rw [show w ((1 : S) ⊗ₜ[R] a j) = (1 : S) ⊗ₜ[R] b j from by
          rw [extendToTensor_tmul, combination_tmul, x.property ⟨j, hj⟩], heq, sub_self]
      let v := s + d.comp (LinearMap.id - P)
      have hva (j : ℕ) : v ((1 : S) ⊗ₜ[R] a j) = (1 : S) ⊗ₜ[R] b j := by
        simp [v, hP, heq]
      have hvb (i : J n) : v ((1 : S) ⊗ₜ[R] Finsupp.single (i : ι) 1) =
          (1 : S) ⊗ₜ[R] x.val ⟨i, hJ hnm i.property⟩ := by
        let z := (1 : S) ⊗ₜ[R] Finsupp.single (i : ι) (1 : R)
        have hp : d (P z) = 0 := by
          apply LinearMap.mem_ker.mp
          refine (Submodule.span_le.mpr ?_) (hb i)
          rintro _ ⟨j, hj, rfl⟩
          exact hd j (hj.trans_le ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)))
        change v z = _
        have hw : w z = (1 : S) ⊗ₜ[R] x.val ⟨i, hJ hnm i.property⟩ := by
          simp [z, w, extendToTensor_tmul, Finsupp.linearCombination_single, fill, hJ hnm i.property]
        rw [← hw]
        simp only [v, d, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, map_sub, hp, sub_zero]
        abel
      let a' : Fin k ⊕ J n → ι →₀ R := Sum.elim (fun j ↦ a j) (fun i ↦ Finsupp.single i 1)
      let b' : Fin k ⊕ J n → K := Sum.elim (fun j ↦ b j) (fun i ↦ x.val ⟨i, hJ hnm i.property⟩)
      obtain ⟨y, hy⟩ := solveFinsuppEquations a' b'
        (fun i ↦ v ((1 : S) ⊗ₜ[R] Finsupp.single i 1)) (by
          intro j
          rw [combination_tensorMap]
          cases j with
          | inl j => exact hva j
          | inr i => exact hvb i)
      refine ⟨makes y (fun j ↦ hy (Sum.inl j)), ?_⟩
      apply Subtype.ext
      funext i
      change y (i : ι) = x.val ⟨i, hJ hnm i.property⟩
      simpa [a', b', Finsupp.linearCombination_single] using hy (Sum.inr i)
  obtain ⟨x, hx⟩ := existsCompatible cut hcutId hcutComp hne hstable
  let t (i : ι) := (x (hJe i).choose).val ⟨i, (hJe i).choose_spec⟩
  have ht (n : ℕ) (i : ι) (hi : i ∈ J n) : t i = (x n).val ⟨i, hi⟩ := by
    let l := max n (hJe i).choose
    have h₁ := congrArg (fun w : X n ↦ w.val ⟨i, hi⟩) (hx n l (le_max_left _ _))
    have h₂ := congrArg (fun w : X (hJe i).choose ↦ w.val ⟨i, (hJe i).choose_spec⟩)
      (hx (hJe i).choose l (le_max_right _ _))
    exact h₂.symm.trans h₁
  refine ⟨t, fun j ↦ ?_⟩
  exact (combination_congr (J (j+1)) _ (hJr (Nat.lt_succ_self j)) _ (fill (x (j+1)).val)
    (by intro i hi; simp [fill, hi, ht _ _ hi])).trans ((x (j+1)).property ⟨j, Nat.lt_succ_self j⟩)

end CountableSplit

section ArbitrarySplit

variable {R S K ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] [AddCommGroup K] [Module R K]

private theorem solveCountableFamily {κ : Type*} [Countable ι] [Countable κ]
    (a : κ → ι →₀ R) (b : κ → K)
    (s : (S ⊗[R] (ι →₀ R)) →ₗ[S] (S ⊗[R] K))
    (P : (S ⊗[R] (ι →₀ R)) →ₗ[S] (S ⊗[R] (ι →₀ R)))
    (hs : ∀ j, s ((1 : S) ⊗ₜ[R] a j) = (1 : S) ⊗ₜ[R] b j)
    (hP : ∀ j, P ((1 : S) ⊗ₜ[R] a j) = (1 : S) ⊗ₜ[R] a j)
    (hspan : ∀ i, P ((1 : S) ⊗ₜ[R] Finsupp.single i 1) ∈
      Submodule.span S (Set.range fun j ↦ (1 : S) ⊗ₜ[R] a j)) :
    ∃ t : ι → K, ∀ j, Finsupp.linearCombination R t (a j) = b j := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    refine ⟨0, fun j ↦ ?_⟩
    have hzero : a j = 0 := Subsingleton.elim _ _
    have h := hs j
    rw [hzero, tmul_zero, map_zero] at h
    simpa [hzero] using (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := R) (A := S) K (b j)).mp h.symm |>.symm
  | inr hi =>
    cases isEmpty_or_nonempty κ with
    | inl hk => exact ⟨0, fun j ↦ isEmptyElim j⟩
    | inr hk =>
      obtain ⟨e, he⟩ := exists_surjective_nat ι
      obtain ⟨n, hn⟩ := exists_surjective_nat κ
      have hspan' : ∀ i, P ((1 : S) ⊗ₜ[R] Finsupp.single i 1) ∈
          Submodule.span S (Set.range fun j ↦ (1 : S) ⊗ₜ[R] a (n j)) := by
        intro i
        apply Submodule.span_mono ?_ (hspan i)
        rintro _ ⟨j, rfl⟩
        obtain ⟨k, rfl⟩ := hn j
        exact ⟨k, rfl⟩
      obtain ⟨t, ht⟩ := solveCountableEquations (a ∘ n) (b ∘ n) s P
        (fun j ↦ hs (n j)) (fun j ↦ hP (n j)) hspan' e he
      exact ⟨t, fun j ↦ let ⟨k, hk⟩ := hn j; hk ▸ ht k⟩

private noncomputable def coordinateIn (U : Set ι) : (U →₀ R) →ₗ[R] (ι →₀ R) :=
  Finsupp.lmapDomain R R Subtype.val

private noncomputable def coordinateOut (U : Set ι) : (ι →₀ R) →ₗ[R] (U →₀ R) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

private theorem coordinateIn_single (U : Set ι) (i : U) (c : R) :
    coordinateIn U (Finsupp.single i c) = Finsupp.single (i : ι) c :=
  Finsupp.mapDomain_single

private theorem coordinateOut_zero (U : Set ι) (a : ι →₀ R)
    (h : ∀ i ∈ a.support, i ∉ U) : coordinateOut U a = 0 := by
  ext i
  change a i = 0
  exact Finsupp.notMem_support_iff.mp (fun hi ↦ h _ hi i.property)

private theorem coordinateRemainder (U W : Set ι) (a : ι →₀ R)
    (ha : (a.support : Set ι) ⊆ W) :
    ((a - coordinateIn (W \ U) (coordinateOut (W \ U) a)).support : Set ι) ⊆ U := by
  classical
  intro i hi
  by_contra h
  have hz : (a - coordinateIn (W \ U) (coordinateOut (W \ U) a)) i = 0 := by
    by_cases hw : i ∈ W
    · let j : ↥(W \ U) := ⟨i, hw, h⟩
      change a i - Finsupp.mapDomain Subtype.val (coordinateOut (W \ U) a) (j : ι) = 0
      rw [Finsupp.mapDomain_apply Subtype.val_injective]
      exact sub_self _
    · have hai : a i = 0 := Finsupp.notMem_support_iff.mp (fun hi ↦ hw (ha hi))
      change a i - Finsupp.mapDomain Subtype.val (coordinateOut (W \ U) a) i = 0
      rw [hai, Finsupp.mapDomain_of_notMem_range]
      · simp
      · rintro ⟨j, hj⟩
        exact hw (hj ▸ j.property.1)
  exact Finsupp.mem_support_iff.mp hi hz

private theorem tensorMap_agreeOn {N : Type*} [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] (s t : (S ⊗[R] (ι →₀ R)) →ₗ[S] N)
    (a : ι →₀ R) (h : ∀ i ∈ a.support, s ((1 : S) ⊗ₜ[R] Finsupp.single i 1) =
      t ((1 : S) ⊗ₜ[R] Finsupp.single i 1)) :
    s ((1 : S) ⊗ₜ[R] a) = t ((1 : S) ⊗ₜ[R] a) := by
  rw [← combination_tensorMap s, ← combination_tensorMap t]
  exact combination_congr a.support a (fun _ hi ↦ hi) _ _ h

private theorem tensorMap_extOnSingles {N : Type*} [AddCommMonoid N] [Module S N]
    {s t : (S ⊗[R] (ι →₀ R)) →ₗ[S] N}
    (h : ∀ i, s ((1 : S) ⊗ₜ[R] Finsupp.single i 1) =
      t ((1 : S) ⊗ₜ[R] Finsupp.single i 1)) : s = t := by
  let B : Module.Basis ι R (ι →₀ R) := Finsupp.basisSingleOne
  apply (B.baseChange S).ext
  intro i
  rw [Module.Basis.baseChange_apply]
  exact h i

private theorem countableClosedEnlargement (dep : ι → Set ι)
    (hdep : ∀ i, (dep i).Countable) (U : Set ι) (hU : ∀ i ∈ U, dep i ⊆ U) (i : ι) :
    ∃ W : Set ι, U ⊆ W ∧ i ∈ W ∧ (∀ j ∈ W, dep j ⊆ W) ∧ (W \ U).Countable := by
  let stage : ℕ → Set ι := Nat.rec {i} (fun _ V ↦ ⋃ j ∈ V, dep j)
  let V := ⋃ n, stage n
  have hcount (n : ℕ) : (stage n).Countable := by
    induction n with
    | zero => exact Set.countable_singleton _
    | succ n ih => exact ih.biUnion (fun j _ ↦ hdep j)
  have hclosed (j : ι) (hj : j ∈ V) : dep j ⊆ V := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hj
    intro k hk
    exact Set.mem_iUnion.mpr ⟨n+1, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hn, hk⟩⟩⟩
  exact ⟨U ∪ V, Set.subset_union_left, Or.inr (Set.mem_iUnion.mpr ⟨0, rfl⟩),
    fun j hj k hk ↦ hj.elim (fun hj ↦ Or.inl (hU j hj hk)) (fun hj ↦ Or.inr (hclosed j hj hk)),
    (Set.countable_iUnion hcount).mono (fun _ h ↦ h.1.resolve_left h.2)⟩

set_option maxHeartbeats 2000000 in
private theorem extendPartialSplit (f : K →ₗ[R] (ι →₀ R))
    (s : (S ⊗[R] (ι →₀ R)) →ₗ[S] (S ⊗[R] K))
    (hs : s.comp (f.baseChange S) = LinearMap.id)
    (n : ι → ℕ) (r : ∀ i, Fin (n i) → K) (c : ∀ i, Fin (n i) → S)
    (hformula : ∀ i, (f.baseChange S) (s ((1 : S) ⊗ₜ[R] Finsupp.single i 1)) =
      ∑ j, c i j • ((1 : S) ⊗ₜ[R] f (r i j)))
    (U W : Set ι) (hUW : U ⊆ W) (hcount : (W \ U).Countable)
    (hU : ∀ i ∈ U, ∀ j, ((f (r i j)).support : Set ι) ⊆ U)
    (hW : ∀ i ∈ W, ∀ j, ((f (r i j)).support : Set ι) ⊆ W)
    (v : ι → K) (hv : ∀ i ∈ U, ∀ j, Finsupp.linearCombination R v (f (r i j)) = r i j) :
    ∃ v' : ι → K, (∀ i ∈ U, v' i = v i) ∧
      ∀ i ∈ W, ∀ j, Finsupp.linearCombination R v' (f (r i j)) = r i j := by
  classical
  let D := W \ U
  letI : Countable D := hcount.to_subtype
  let P := (f.baseChange S).comp s
  let w := extendToTensor (fun i ↦ (1 : S) ⊗ₜ[R] v i)
  let d := w - s
  let s' := s + d.comp (LinearMap.id - P)
  have hs_rel (k : K) : s ((1 : S) ⊗ₜ[R] f k) = (1 : S) ⊗ₜ[R] k := by
    simpa using LinearMap.congr_fun hs ((1 : S) ⊗ₜ[R] k)
  have hp_rel (k : K) : P ((1 : S) ⊗ₜ[R] f k) = (1 : S) ⊗ₜ[R] f k := by
    simp [P, hs_rel]
  have hs'_rel (k : K) : s' ((1 : S) ⊗ₜ[R] f k) = (1 : S) ⊗ₜ[R] k := by
    simp [s', hs_rel, hp_rel]
  have hw (a : ι →₀ R) : w ((1 : S) ⊗ₜ[R] a) =
      (1 : S) ⊗ₜ[R] Finsupp.linearCombination R v a := by
    rw [extendToTensor_tmul, combination_tmul]
  have hd (i : ι) (hi : i ∈ U) (j : Fin (n i)) :
      d ((1 : S) ⊗ₜ[R] f (r i j)) = 0 := by
    change w _ - s _ = 0
    rw [hw, hs_rel, hv _ hi, sub_self]
  have hs'_agree (a : ι →₀ R) (ha : (a.support : Set ι) ⊆ U) :
      s' ((1 : S) ⊗ₜ[R] a) = w ((1 : S) ⊗ₜ[R] a) := by
    apply tensorMap_agreeOn s' w a
    intro i hi
    let z := (1 : S) ⊗ₜ[R] Finsupp.single i (1 : R)
    have hh : d (P z) = 0 := by
      change d ((f.baseChange S) (s z)) = 0
      rw [hformula, map_sum]
      simp [hd i (ha hi)]
    change s' z = w z
    simp only [s', d, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub, hh, sub_zero]
    abel
  let pr := coordinateOut (R := R) D
  let ins := coordinateIn (R := R) D
  let prS := pr.baseChange S
  let insS := ins.baseChange S
  have hpr_zero (i : ι) (hi : i ∈ U) (j : Fin (n i)) : pr (f (r i j)) = 0 :=
    coordinateOut_zero D _ (fun z hz hd ↦ hd.2 (hU i hi j hz))
  have hprP_zero (a : ι →₀ R) (ha : (a.support : Set ι) ⊆ U) :
      prS (P ((1 : S) ⊗ₜ[R] a)) = 0 := by
    change (prS.comp P) ((1 : S) ⊗ₜ[R] a) =
      (0 : (S ⊗[R] (ι →₀ R)) →ₗ[S] (S ⊗[R] (D →₀ R))) ((1 : S) ⊗ₜ[R] a)
    apply tensorMap_agreeOn
    intro i hi
    change prS ((f.baseChange S) (s ((1 : S) ⊗ₜ[R] Finsupp.single i 1))) = 0
    rw [hformula, map_sum]
    simp [prS, hpr_zero i (ha hi)]
  let Q := prS.comp (P.comp insS)
  let sD := s'.comp insS
  let κ := Σ i : D, Fin (n i)
  let rem (k : K) := f k - ins (pr (f k))
  let a : κ → D →₀ R := fun j ↦ pr (f (r j.1 j.2))
  let b : κ → K := fun j ↦ r j.1 j.2 - Finsupp.linearCombination R v (rem (r j.1 j.2))
  have hrem (i : ι) (hi : i ∈ W) (j : Fin (n i)) :
      ((rem (r i j)).support : Set ι) ⊆ U := coordinateRemainder U W _ (hW i hi j)
  have hins (k : K) : insS ((1 : S) ⊗ₜ[R] pr (f k)) =
      (1 : S) ⊗ₜ[R] f k - (1 : S) ⊗ₜ[R] rem k := by
    simp [insS, rem, tmul_sub]
  have hQ (j : κ) : Q ((1 : S) ⊗ₜ[R] a j) = (1 : S) ⊗ₜ[R] a j := by
    change prS (P (insS ((1 : S) ⊗ₜ[R] pr (f (r j.1 j.2))))) = _
    rw [hins, map_sub, map_sub, hp_rel, hprP_zero _ (hrem _ j.1.property.1 _), sub_zero]
    exact LinearMap.baseChange_tmul _ _ _
  have hsD (j : κ) : sD ((1 : S) ⊗ₜ[R] a j) = (1 : S) ⊗ₜ[R] b j := by
    change s' (insS ((1 : S) ⊗ₜ[R] pr (f (r j.1 j.2)))) = _
    rw [hins, map_sub, hs'_rel, hs'_agree _ (hrem _ j.1.property.1 _), hw]
    exact (tmul_sub _ _ _).symm
  have hspan (i : D) : Q ((1 : S) ⊗ₜ[R] Finsupp.single i 1) ∈
      Submodule.span S (Set.range fun j ↦ (1 : S) ⊗ₜ[R] a j) := by
    change prS ((f.baseChange S) (s (insS ((1 : S) ⊗ₜ[R] Finsupp.single i 1)))) ∈ _
    rw [LinearMap.baseChange_tmul, coordinateIn_single, hformula, map_sum]
    simp only [map_smul]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨⟨i, j⟩, LinearMap.baseChange_tmul _ _ _⟩
  obtain ⟨x, hx⟩ := solveCountableFamily a b sD Q hsD hQ hspan
  let v' (i : ι) := if hi : i ∈ D then x ⟨i, hi⟩ else v i
  have hval (i : ι) (hi : i ∈ U) : v' i = v i := by simp [v', D, hi]
  refine ⟨v', hval, fun i hi j ↦ ?_⟩
  by_cases hui : i ∈ U
  · exact (combination_congr (f (r i j)).support _ (fun _ h ↦ h) _ _
      (fun z hz ↦ hval z (hU i hui j hz))).trans (hv i hui j)
  · let ij : κ := ⟨⟨i, hi, hui⟩, j⟩
    have hfirst : Finsupp.linearCombination R v' (ins (pr (f (r i j)))) = b ij := by
      change ((Finsupp.linearCombination R v').comp (coordinateIn D)) (a ij) = b ij
      rw [coordinateIn, ← Finsupp.linearCombination_comp]
      have hvx : (v' ∘ (Subtype.val : D → ι)) = x := by
        funext z
        simp [v', z.property]
      exact hvx ▸ hx ij
    have hsecond : Finsupp.linearCombination R v' (rem (r i j)) =
        Finsupp.linearCombination R v (rem (r i j)) :=
      combination_congr _ _ (fun _ h ↦ h) _ _ (fun z hz ↦ hval z (hrem i hi j hz))
    have he : ins (pr (f (r i j))) + rem (r i j) = f (r i j) := by
      simp [rem]
    rw [← he, map_add, hfirst, hsecond]
    change r i j - _ + _ = r i j
    abel

private structure PartialSplit (f : K →ₗ[R] (ι →₀ R))
    (n : ι → ℕ) (r : ∀ i, Fin (n i) → K) where
  domain : Set ι
  value : ι → K
  closed : ∀ i ∈ domain, ∀ j, ((f (r i j)).support : Set ι) ⊆ domain
  solves : ∀ i ∈ domain, ∀ j, Finsupp.linearCombination R value (f (r i j)) = r i j

set_option maxHeartbeats 2000000 in
private theorem descendSplit (f : K →ₗ[R] (ι →₀ R))
    (s : (S ⊗[R] (ι →₀ R)) →ₗ[S] (S ⊗[R] K))
    (hs : s.comp (f.baseChange S) = LinearMap.id) :
    ∃ t : (ι →₀ R) →ₗ[R] K, t.comp f = LinearMap.id := by
  classical
  have hsum (i : ι) := TensorProduct.exists_sum_tmul_eq (s ((1 : S) ⊗ₜ[R] Finsupp.single i 1))
  choose n c r hr using hsum
  have hformula (i : ι) : (f.baseChange S) (s ((1 : S) ⊗ₜ[R] Finsupp.single i 1)) =
      ∑ j, c i j • ((1 : S) ⊗ₜ[R] f (r i j)) := by
    rw [hr, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearMap.baseChange_tmul, tmul_eq_smul_one_tmul]
  let A := PartialSplit f n r
  let le : A → A → Prop := fun x y ↦ x.domain ⊆ y.domain ∧ ∀ i ∈ x.domain, y.value i = x.value i
  letI : Preorder A := {
    le := le
    le_refl := fun _ ↦ ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩
    le_trans := fun x y z hxy hyz ↦ ⟨hxy.1.trans hyz.1,
      fun i hi ↦ (hyz.2 i (hxy.1 hi)).trans (hxy.2 i hi)⟩ }
  have hchain (C : Set A) (hC : IsChain (· ≤ ·) C) : BddAbove C := by
    let U : Set ι := {i | ∃ x ∈ C, i ∈ x.domain}
    let v (i : ι) := if hi : i ∈ U then hi.choose.value i else 0
    have hv (x : A) (hx : x ∈ C) (i : ι) (hi : i ∈ x.domain) : v i = x.value i := by
      have h : i ∈ U := ⟨x, hx, hi⟩
      rw [show v i = h.choose.value i from dif_pos h]
      rcases hC.total h.choose_spec.1 hx with h₁ | h₂
      · exact (h₁.2 i h.choose_spec.2).symm
      · exact h₂.2 i hi
    have hU : ∀ i ∈ U, ∀ j, ((f (r i j)).support : Set ι) ⊆ U := by
      rintro i ⟨x, hx, hi⟩ j z hz
      exact ⟨x, hx, x.closed i hi j hz⟩
    have hvsol : ∀ i ∈ U, ∀ j, Finsupp.linearCombination R v (f (r i j)) = r i j := by
      rintro i ⟨x, hx, hi⟩ j
      exact (combination_congr _ _ (fun _ h ↦ h) _ _
        (fun z hz ↦ hv x hx z (x.closed i hi j hz))).trans (x.solves i hi j)
    exact ⟨⟨U, v, hU, hvsol⟩, fun x hx ↦ ⟨fun i hi ↦ ⟨x, hx, hi⟩, hv x hx⟩⟩
  obtain ⟨x, hx⟩ := zorn_le hchain
  have hfull (i : ι) : i ∈ x.domain := by
    let dep (i : ι) : Set ι := ⋃ j, ((f (r i j)).support : Set ι)
    have hdep (i : ι) : (dep i).Countable :=
      Set.countable_iUnion (fun j ↦ (f (r i j)).support.finite_toSet.countable)
    have hclosed : ∀ i ∈ x.domain, dep i ⊆ x.domain := by
      intro k hk z hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
      exact x.closed k hk j hj
    obtain ⟨W, hsub, hi, hw, hc⟩ := countableClosedEnlargement dep hdep x.domain hclosed i
    have hw' (k : ι) (hk : k ∈ W) (j : Fin (n k)) : ((f (r k j)).support : Set ι) ⊆ W :=
      fun z hz ↦ hw k hk (Set.mem_iUnion.mpr ⟨j, hz⟩)
    obtain ⟨v, hv, hsolve⟩ := extendPartialSplit f s hs n r c hformula x.domain W hsub hc
      x.closed hw' x.value x.solves
    let y : A := ⟨W, v, hw', hsolve⟩
    have hy : x ≤ y := ⟨hsub, hv⟩
    exact (hx hy).1 hi
  let t := Finsupp.linearCombination R x.value
  let g := t.comp f - LinearMap.id
  have hg (i : ι) (j : Fin (n i)) : g (r i j) = 0 := by simp [g, t, x.solves i (hfull i) j]
  have hbase : (g.baseChange S).comp s = 0 := by
    apply tensorMap_extOnSingles
    intro i
    change (g.baseChange S) (s ((1 : S) ⊗ₜ[R] Finsupp.single i 1)) = 0
    rw [hr, map_sum]
    simp [hg]
  refine ⟨t, LinearMap.ext fun z ↦ ?_⟩
  have hh := LinearMap.congr_fun hbase ((f.baseChange S) ((1 : S) ⊗ₜ[R] z))
  change (g.baseChange S) ((s.comp (f.baseChange S)) ((1 : S) ⊗ₜ[R] z)) = 0 at hh
  rw [hs, LinearMap.id_apply, LinearMap.baseChange_tmul] at hh
  have hz := (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := R) (A := S) K (g z)).mp hh
  exact sub_eq_zero.mp hz

end ArbitrarySplit

private theorem baseChangeKernelSplit {R S F M : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M]
    [Module.Projective S (S ⊗[R] M)] (q : F →ₗ[R] M) (hq : Function.Surjective q) :
    ∃ s : S ⊗[R] F →ₗ[S] S ⊗[R] ↥q.ker,
      s.comp (q.ker.subtype.baseChange S) = LinearMap.id := by
  let f := q.ker.subtype
  let qS := q.baseChange S
  let fS := f.baseChange S
  obtain ⟨u, hu⟩ := Module.projective_lifting_property qS LinearMap.id
    (LinearMap.baseChange_surjective S hq)
  let e := LinearMap.id - u.comp qS
  have hExact0 : Function.Exact f q := LinearMap.exact_subtype_ker_map q
  have hExact := Module.Flat.lTensor_exact S hExact0
  have hrange : LinearMap.range fS = LinearMap.ker qS := by
    apply SetLike.ext
    intro x
    exact (hExact x).symm
  have he (x) : e x ∈ LinearMap.range fS := by
    rw [hrange, LinearMap.mem_ker]
    change qS (x - u (qS x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hu, LinearMap.id_apply, sub_self]
  have hfS : Function.Injective fS :=
    Module.Flat.lTensor_preserves_injective_linearMap f Subtype.val_injective
  let ef := LinearEquiv.ofInjective fS hfS
  let s := ef.symm.toLinearMap.comp (e.codRestrict _ he)
  have hs : s.comp fS = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change ef.symm ⟨e (fS x), he (fS x)⟩ = x
    apply ef.injective
    rw [ef.apply_symm_apply]
    apply Subtype.ext
    have hx : qS (fS x) = 0 := (hExact (fS x)).mpr ⟨x, rfl⟩
    change fS x - u (qS (fS x)) = fS x
    rw [hx, map_zero, sub_zero]
  exact ⟨s, hs⟩

set_option maxHeartbeats 600000 in
private theorem descendProjective
    (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M]
    [Module.Projective S (S ⊗[R] M)] : Module.Projective R M := by
  classical
  let q := Finsupp.linearCombination R (id : M → M)
  have hq : Function.Surjective q := Finsupp.linearCombination_id_surjective R M
  let f := q.ker.subtype
  obtain ⟨s, hs⟩ := baseChangeKernelSplit (S := S) q hq
  obtain ⟨t, ht⟩ := descendSplit (R := R) (S := S) (K := ↥q.ker) (ι := M) f s hs
  let e' := LinearMap.id - f.comp t
  have he' : q.ker ≤ e'.ker := by
    intro x hx
    change x - f (t x) = 0
    have h := LinearMap.congr_fun ht ⟨x, hx⟩
    change t x = ⟨x, hx⟩ at h
    rw [h]
    exact sub_self x
  let σ := (q.ker.liftQ e' he').comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  refine Module.Projective.of_split σ q (LinearMap.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := hq y
  change q (q.ker.liftQ e' he' ((q.quotKerEquivOfSurjective hq).symm (q x))) = q x
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  change q (x - f (t x)) = q x
  rw [map_sub, show q (f (t x)) = 0 from (t x).property, sub_zero]


end Mo133908

private theorem existsAffineRefinement {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    (hg : Presieve.singleton g ∈ Scheme.fpqcPrecoverage Y) (R : CommRingCat.{u})
    (b : Spec R ⟶ Y) :
    ∃ (S : CommRingCat.{u}) (q : R ⟶ S) (b' : Spec S ⟶ Y'),
      RingHom.FaithfullyFlat q.hom ∧ Spec.map q ≫ b = b' ≫ g := by
  let p : pullback g b ⟶ Spec R := pullback.snd g b
  have hp : Presieve.singleton p ∈ Scheme.fpqcPrecoverage (Spec R) := by
    simpa only [Presieve.pullback_singleton] using Precoverage.pullbackArrows_mem b hg
  have hp' := (Scheme.singleton_mem_precoverage_iff (@Flat) p).mp hp.2
  letI : Surjective p := ⟨hp'.1⟩
  let 𝒰 : Scheme.Cover.{u, u} (Scheme.precoverage @Flat) (Spec R) := p.cover hp'.2
  have hqc : 𝒰.toPreZeroHypercover.presieve₀ ∈ Scheme.qcPrecoverage (Spec R) :=
    (Scheme.Hom.presieve₀_cover (P := @Flat) p hp'.2).symm ▸ hp.1
  letI : QuasiCompactCover 𝒰.toPreZeroHypercover :=
    Scheme.presieve₀_mem_qcPrecoverage_iff.mp hqc
  letI : MorphismProperty.RespectsLeft (@Flat) (@IsOpenImmersion) :=
    ⟨by intro X Y Z i hi f hf; infer_instance⟩
  have hcover : ∃ (𝒱 : Scheme.AffineCover.{u, u} (@Flat) (Spec R)) (φ : 𝒱.cover ⟶ 𝒰),
      Finite 𝒱.I₀ ∧ ∀ j, IsOpenImmersion (φ.h₀ j) := QuasiCompactCover.exists_hom 𝒰
  obtain ⟨𝒱, φ, hfin, _⟩ := hcover
  letI : Finite 𝒱.I₀ := hfin
  let W := ∐ 𝒱.cover.X
  let h : W ⟶ pullback g b := Sigma.desc fun j ↦ φ.h₀ j
  let k : W ⟶ Spec R := Sigma.desc 𝒱.cover.f
  have hk : h ≫ p = k := by
    apply Sigma.hom_ext
    intro j
    have hh : Sigma.ι 𝒱.cover.X j ≫ h = φ.h₀ j := Sigma.ι_desc (fun j ↦ φ.h₀ j) j
    have hk : Sigma.ι 𝒱.cover.X j ≫ k = 𝒱.cover.f j := Sigma.ι_desc 𝒱.cover.f j
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ t ≫ p) hh).trans ((φ.w₀ j).trans hk.symm))
  let e : W ≅ Spec (CommRingCat.of (∀ j, 𝒱.X j)) := by
    haveI : IsIso (sigmaSpec.{u, u} 𝒱.X) :=
      instIsIsoSchemeSigmaSpecOfFinite 𝒱.X
    exact @asIso _ _ _ _ (sigmaSpec.{u, u} 𝒱.X) (instIsIsoSchemeSigmaSpecOfFinite 𝒱.X)
  let q := Spec.preimage (e.inv ≫ k)
  have hq : Spec.map q = e.inv ≫ k := Spec.map_preimage _
  letI : ∀ j, Flat (𝒱.cover.f j) := 𝒱.map_prop
  haveI : Flat k := inferInstanceAs (Flat (Sigma.desc 𝒱.cover.f))
  haveI : Surjective k := ⟨by
    intro x
    obtain ⟨y, hy⟩ := 𝒱.covers x
    refine ⟨Sigma.ι 𝒱.cover.X (𝒱.idx x) y, ?_⟩
    change (Sigma.ι 𝒱.cover.X (𝒱.idx x) ≫ k) y = x
    have he : Sigma.ι 𝒱.cover.X (𝒱.idx x) ≫ k = 𝒱.cover.f (𝒱.idx x) :=
      Sigma.ι_desc 𝒱.cover.f (𝒱.idx x)
    exact congrArg (fun f ↦ f y) he |>.trans hy⟩
  refine ⟨_, q, e.inv ≫ h ≫ pullback.fst g b, ?_, ?_⟩
  · rw [← flat_and_surjective_SpecMap_iff, hq]
    exact ⟨inferInstance, inferInstance⟩
  · rw [hq, ← hk]
    simp only [Category.assoc, p]
    rw [← pullback.condition]

private theorem smoothOverRefinement {X Y Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hf : FormallySmooth (pullback.snd f g)) {R S : CommRingCat.{u}} (q : R ⟶ S)
    (b : Spec R ⟶ Y) (b' : Spec S ⟶ Y') (h : Spec.map q ≫ b = b' ≫ g) :
    FormallySmooth (pullback.snd (pullback.snd f b) (Spec.map q)) := by
  intro T J hJ a c i hac
  let f₁ := pullback.snd f b
  let f₂ := pullback.snd f₁ (Spec.map q)
  let p := pullback.fst f₁ (Spec.map q)
  have hbase : a ≫ p ≫ f₁ = i ≫ c ≫ Spec.map q := by
    rw [pullback.condition, ← Category.assoc]
    exact congrArg (fun t ↦ t ≫ Spec.map q) hac
  have hsquare :
      (a ≫ p ≫ pullback.fst f b) ≫ f = (i ≫ c ≫ b') ≫ g := by
    simp only [Category.assoc, pullback.condition, ← h]
    simp only [← Category.assoc]
    exact congrArg (fun t ↦ t ≫ b) (by simpa only [Category.assoc] using hbase)
  let a' := pullback.lift (a ≫ p ≫ pullback.fst f b) (i ≫ c ≫ b') hsquare
  obtain ⟨l, hl, hl'⟩ := hf T J hJ a' (c ≫ b') (pullback.lift_snd _ _ _)
  have hfirst : (l ≫ pullback.fst f g) ≫ f = (c ≫ Spec.map q) ≫ b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hl']
    simp only [Category.assoc, h]
  let m := pullback.lift (l ≫ pullback.fst f g) (c ≫ Spec.map q) hfirst
  refine ⟨pullback.lift m c (pullback.lift_snd _ _ _), ?_, pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, show m ≫ pullback.fst f b =
          l ≫ pullback.fst f g from pullback.lift_fst _ _ _, ← Category.assoc, hl]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, show m ≫ f₁ = c ≫ Spec.map q from pullback.lift_snd _ _ _]
      exact hbase.symm
  · simpa only [Category.assoc, pullback.lift_snd] using hac.symm

open TopologicalSpace

private theorem graphImmersion {D Z B : Scheme.{u}} (j : D ⟶ Z) (p : Z ⟶ B)
    [IsImmersion (j ≫ p)] : IsImmersion j := by
  let gr : D ⟶ pullback (j ≫ p) p := pullback.lift (𝟙 D) j (by simp)
  have hg : j = gr ≫ pullback.snd _ _ := (pullback.lift_snd (f := j ≫ p) (g := p) _ _ _).symm
  haveI : IsImmersion gr := MorphismProperty.of_isPullback
    (pullback_lift_diagonal_isPullback j p) inferInstance
  rw [hg]
  exact IsImmersion.comp _ _

private theorem affineOfClosedIntoOverAffine {E W B : Scheme.{u}} (k : E ⟶ W)
    (p : W ⟶ B) [IsClosedImmersion k] [IsAffine B]
    (h : IsHomeomorph (k ≫ p : E ⟶ B)) : IsAffine E := by
  let e : E ≃ₜ B := h.homeomorph _
  haveI : IsAffineHom (k ≫ p) := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro x
    obtain ⟨V, hV, hxV, _⟩ := Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
      (show k (e.symm x) ∈ (⊤ : W.Opens) from trivial)
    let V' : B.Opens := ⟨e '' (k ⁻¹ᵁ V : E.Opens).1,
      e.isOpenMap _ (k ⁻¹ᵁ V).isOpen⟩
    have hxV' : x ∈ V' := ⟨e.symm x, hxV, e.apply_symm_apply x⟩
    obtain ⟨_, ⟨r, rfl⟩, hxr, hsub⟩ := Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen B) hxV'
    refine ⟨_, hxr, (isAffineOpen_top B).basicOpen _, ?_⟩
    have heq : (k ≫ p) ⁻¹ᵁ B.basicOpen r = k ⁻¹ᵁ (W.basicOpen (p.appTop r) ⊓ V) := by
      rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.comp_preimage]
      ext t
      constructor
      · intro ht
        refine ⟨ht, ?_⟩
        obtain ⟨s, hs, hst⟩ := hsub ht
        exact (e.injective hst ▸ hs)
      · exact fun ht ↦ ht.1
    rw [heq]
    apply IsAffineOpen.preimage _ k
    rw [inf_comm, ← Scheme.basicOpen_res _ _ (homOfLE (le_top : V ≤ ⊤)).op]
    exact hV.basicOpen _
  exact isAffine_of_isAffineHom (k ≫ p)

private theorem powKerLeOfComp {D T W : Scheme.{u}} (d : D ⟶ T) (t : T ⟶ W)
    (J : W.IdealSheafData) (hd : d.ker ^ 2 = ⊥) [QuasiCompact d]
    (h : J ≤ (d ≫ t).ker) : J ^ 2 ≤ t.ker := by
  apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
  intro U
  let V := t ⁻¹ᵁ U.1
  have hprod (x y : Γ(W, U.1)) (hx : x ∈ J.ideal U) (hy : y ∈ J.ideal U) :
      t.app U.1 (x * y) = 0 := by
    have hxd : t.app U.1 x ∈ RingHom.ker (d.app V).hom := by
      have hx' := (d ≫ t).ideal_ker_le U (h U hx)
      change (d ≫ t).app U.1 x = 0 at hx'
      rw [Scheme.Hom.comp_app] at hx'
      exact hx' 
    have hyd : t.app U.1 y ∈ RingHom.ker (d.app V).hom := by
      have hy' := (d ≫ t).ideal_ker_le U (h U hy)
      change (d ≫ t).app U.1 y = 0 at hy'
      rw [Scheme.Hom.comp_app] at hy'
      exact hy' 
    -- Compare on an affine cover of V, since V itself need not be affine.
    have hrestrict (A : T.affineOpens) (hA : A.1 ≤ V) :
        T.presheaf.map (homOfLE hA).op (t.app U.1 (x * y)) = 0 := by
      have hr (v : Γ(T, V)) (hv : v ∈ RingHom.ker (d.app V).hom) :
          T.presheaf.map (homOfLE hA).op v ∈ d.ker.ideal A := by
        rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
        have hn := d.naturality (homOfLE hA).op
        rw [← CommRingCat.comp_apply, hn]
        rw [CommRingCat.comp_apply]
        change d.app V v = 0 at hv
        rw [hv, map_zero]
      rw [map_mul, map_mul]
      have hm := Submodule.mul_mem_mul (hr _ hxd) (hr _ hyd)
      have hz := congrArg (fun K : T.IdealSheafData ↦ K.ideal A) hd
      simp only [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_bot, pow_two] at hz
      change d.ker.ideal A * d.ker.ideal A = ⊥ at hz
      rw [hz] at hm
      exact hm
    let A := {A : T.affineOpens // A.1 ≤ V}
    refine T.sheaf.eq_of_locally_eq' (fun a : A ↦ a.1.1) V
      (fun a ↦ homOfLE a.2) ?_ _ _ ?_
    · intro v hv
      obtain ⟨B, hB, hvB, hBV⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hv
      exact Opens.mem_iSup.mpr ⟨⟨⟨B, hB⟩, hBV⟩, hvB⟩
    · intro a
      change T.presheaf.map (homOfLE a.2).op _ = T.presheaf.map (homOfLE a.2).op 0
      rw [map_zero]
      exact hrestrict a.1 a.2
  simp only [Scheme.IdealSheafData.ideal_pow, pow_two]
  exact Submodule.mul_le.mpr fun x hx y hy ↦ hprod x y hx hy

private theorem firstOrderFactors {D T W : Scheme.{u}} (k : D ⟶ W) [IsClosedImmersion k]
    (d : D ⟶ T) [QuasiCompact d] (t : T ⟶ W) (h : d ≫ t = k) (hd : d.ker ^ 2 = ⊥) :
    ∃ l : T ⟶ (k.ker ^ 2).subscheme, l ≫ (k.ker ^ 2).subschemeι = t := by
  have hh : (k.ker ^ 2).subschemeι.ker ≤ t.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact powKerLeOfComp d t k.ker hd (by rw [h])
  exact ⟨IsClosedImmersion.lift _ t hh, IsClosedImmersion.lift_fac _ _ _⟩

private theorem isAffineFirstOrder {D W B : Scheme.{u}} (k : D ⟶ W) (p : W ⟶ B)
    [IsClosedImmersion k] [IsAffine B] (h : IsHomeomorph (k ≫ p : D ⟶ B)) :
    IsAffine (k.ker ^ 2).subscheme := by
  let J := k.ker ^ 2
  have hle : J ≤ k.ker := by
    intro U
    exact Ideal.pow_le_self two_ne_zero
  let i := J.subschemeι
  let j : D ⟶ J.subscheme := IsClosedImmersion.lift i k (by simpa [i] using hle)
  have hj : j ≫ i = k := IsClosedImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion (j ≫ i) := hj ▸ inferInstance
  haveI : IsClosedImmersion j := IsClosedImmersion.of_comp_isClosedImmersion j i
  have hr : Set.range i = Set.range k := by
    dsimp [i, J]
    rw [Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.support_pow_succ, Scheme.Hom.support_ker]
    exact k.isClosedEmbedding.isClosed_range.closure_eq
  have hjs : Function.Surjective j := by
    intro x
    obtain ⟨y, hy⟩ := hr ▸ Set.mem_range_self (f := i) x
    refine ⟨y, i.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun f : D ⟶ W ↦ f y) hj).trans hy
  have hjh : IsHomeomorph j := isHomeomorph_iff_isEmbedding_surjective.mpr ⟨j.isEmbedding, hjs⟩
  have hp : IsHomeomorph (i ≫ p : J.subscheme ⟶ B) := by
    let e : D ≃ₜ J.subscheme := hjh.homeomorph j
    convert h.comp e.symm.isHomeomorph using 1
    funext x
    change p (i x) = p (k (e.symm x))
    rw [← hj]
    change p (i x) = p (i (e (e.symm x)))
    rw [e.apply_symm_apply]
  exact affineOfClosedIntoOverAffine i p hp

private theorem isHomeomorphSpecQuotient (R : CommRingCat.{u}) (I : Ideal R)
    (hI : I ^ 2 = ⊥) : IsHomeomorph (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  change IsHomeomorph (PrimeSpectrum.comap (Ideal.Quotient.mk I))
  apply PrimeSpectrum.isHomeomorph_comap
  · intro x
    exact ⟨1, by omega, Ideal.Quotient.mk_surjective (x ^ 1)⟩
  · rw [Ideal.mk_ker]
    intro x hx
    rw [mem_nilradical]
    exact ⟨2, Ideal.mem_bot.mp (hI ▸ Ideal.pow_mem_pow hx 2)⟩

private theorem liftThroughFirstOrder {D Z D' T : Scheme.{u}} (j : D ⟶ Z) [IsImmersion j]
    (a : D' ⟶ D) (d : D' ⟶ T) [QuasiCompact d] (t : T ⟶ Z) (h : d ≫ t = a ≫ j)
    (hd : d.ker ^ 2 = ⊥) (hds : Function.Surjective d) :
    ∃ l : T ⟶ (j.liftCoborder.ker ^ 2).subscheme,
        l ≫ (j.liftCoborder.ker ^ 2).subschemeι ≫ j.coborderRange.ι = t := by
  let k := j.liftCoborder
  have hr : Set.range t ⊆ Set.range j.coborderRange.ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hds x
    refine ⟨k (a y), ?_⟩
    calc
      j.coborderRange.ι (k (a y)) = j (a y) :=
        congrArg (fun f : D ⟶ Z ↦ f (a y)) j.liftCoborder_ι
      _ = t (d y) := congrArg (fun f : D' ⟶ Z ↦ f y) h.symm
  let t' := IsOpenImmersion.lift j.coborderRange.ι t hr
  have ht' : t' ≫ j.coborderRange.ι = t := IsOpenImmersion.lift_fac _ _ _
  have he : d ≫ t' = a ≫ k := by
    rw [← cancel_mono j.coborderRange.ι, Category.assoc, Category.assoc, j.liftCoborder_ι, ht', h]
  have hle : k.ker ≤ (d ≫ t').ker := he ▸ a.le_ker_comp k
  have hle' : (k.ker ^ 2).subschemeι.ker ≤ t'.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact powKerLeOfComp d t' k.ker hd hle
  let l := IsClosedImmersion.lift (k.ker ^ 2).subschemeι t' hle'
  refine ⟨l, ?_⟩
  rw [← Category.assoc, IsClosedImmersion.lift_fac, ht']

private theorem appTopKernelSpecMap {T D : CommRingCat.{u}} (d : T ⟶ D)
    (x : Γ(Spec T, ⊤)) :
    x ∈ RingHom.ker (Spec.map d).appTop.hom ↔
      (Scheme.ΓSpecIso T).hom x ∈ RingHom.ker d.hom := by
  have hn := congrArg (fun f : Γ(Spec T, ⊤) ⟶ D ↦ f x) (Scheme.ΓSpecIso_naturality d)
  change (Scheme.ΓSpecIso D).hom ((Spec.map d).appTop x) = d ((Scheme.ΓSpecIso T).hom x) at hn
  change (Spec.map d).appTop x = 0 ↔ d ((Scheme.ΓSpecIso T).hom x) = 0
  rw [← hn]
  exact (map_eq_zero_iff (Scheme.ΓSpecIso D).hom.hom
    (Scheme.ΓSpecIso D).commRingCatIsoToRingEquiv.injective).symm

private theorem kerSpecMapSq {T D : CommRingCat.{u}} (d : T ⟶ D)
    (hd : RingHom.ker d.hom ^ 2 = ⊥) : (Spec.map d).ker ^ 2 = ⊥ := by
  let U : (Spec T).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hK : (Spec.map d).ker.ideal U = RingHom.ker (Spec.map d).appTop.hom := by
    rw [Scheme.ker_of_isAffine]
    simp [U]
  apply Scheme.IdealSheafData.ext_of_isAffine
  change ((Spec.map d).ker ^ 2).ideal U = (⊥ : (Spec T).IdealSheafData).ideal U
  rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_bot]
  change ((Spec.map d).ker.ideal U) ^ 2 = ⊥
  rw [hK, eq_bot_iff, pow_two, Submodule.mul_le]
  intro x hx y hy
  have hm := Submodule.mul_mem_mul ((appTopKernelSpecMap d x).mp hx)
    ((appTopKernelSpecMap d y).mp hy)
  rw [← pow_two, hd, Ideal.mem_bot] at hm
  apply Ideal.mem_bot.mpr
  apply (Scheme.ΓSpecIso T).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso T).hom (x * y) = (Scheme.ΓSpecIso T).hom 0
  rwa [map_mul, map_zero]

private theorem specMapSurjectiveOfSq {T D : CommRingCat.{u}} (d : T ⟶ D)
    (hds : Function.Surjective d) (hd : RingHom.ker d.hom ^ 2 = ⊥) :
    Function.Surjective (Spec.map d) := by
  change Function.Surjective (PrimeSpectrum.comap d.hom)
  apply IsHomeomorph.surjective
  apply PrimeSpectrum.isHomeomorph_comap
  · intro x
    exact ⟨1, by omega, hds (x ^ 1)⟩
  · intro x hx
    rw [mem_nilradical]
    exact ⟨2, Ideal.mem_bot.mp (hd ▸ Ideal.pow_mem_pow hx 2)⟩

private theorem smoothLiftSpecMap {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : FormallySmooth f)
    {T D : CommRingCat.{u}} (d : T ⟶ D) (hds : Function.Surjective d)
    (hd : RingHom.ker d.hom ^ 2 = ⊥) {a : Spec D ⟶ X} {b : Spec T ⟶ Y}
    (h : a ≫ f = Spec.map d ≫ b) :
    ∃ t : Spec T ⟶ X, Spec.map d ≫ t = a ∧ t ≫ f = b := by
  let I := RingHom.ker d.hom
  let e := CommRingCat.ofHom (RingHom.quotientKerEquivOfSurjective hds).symm.toRingHom
  have he : d ≫ e = CommRingCat.ofHom (Ideal.Quotient.mk I) :=
    CommRingCat.hom_ext (RingHom.quotientKerEquivOfSurjective_symm_comp hds)
  haveI : IsIso e := (RingHom.quotientKerEquivOfSurjective hds).symm.toCommRingCatIso.isIso_hom
  obtain ⟨t, ht, hb⟩ := hf T I hd (Spec.map e ≫ a) b (by
    rw [Category.assoc, h, ← Spec.map_comp_assoc, he])
  refine ⟨t, ?_, hb⟩
  apply (cancel_epi (Spec.map e)).mp
  rw [← Spec.map_comp_assoc, he]
  exact ht

private theorem firstOrderLiftOfRings {R S C A : CommRingCat.{u}}
    (q : R ⟶ S) (r : R ⟶ C) (α : C ⟶ A)
    {Z : Scheme.{u}} (p : Z ⟶ Spec R) (k : Spec C ⟶ Z) [Mono k]
    (hr : k ≫ p = Spec.map r)
    (hs : FormallySmooth (pullback.snd p (Spec.map q)))
    (hfactor : ∀ {D T : Scheme.{u}} (a : D ⟶ Spec A)
      (d : D ⟶ T) [QuasiCompact d] (t : T ⟶ Z), d ≫ t = a ≫ Spec.map α ≫ k →
      d.ker ^ 2 = ⊥ → Function.Surjective d → ∃ l : T ⟶ Spec C, l ≫ k = t)
    {T D B : CommRingCat.{u}} (s : S ⟶ T) (d : T ⟶ D) (b : D ⟶ B)
    (u₀ : A ⟶ B) (v : C ⟶ D)
    (hd : Function.Surjective d) (hds : RingHom.ker d.hom ^ 2 = ⊥)
    (hdb : Function.Surjective (d ≫ b)) (hdbs : RingHom.ker (d ≫ b).hom ^ 2 = ⊥)
    (hv : r ≫ v = q ≫ s ≫ d) (hvb : v ≫ b = α ≫ u₀) :
    ∃ w : C ⟶ T, r ≫ w = q ≫ s ∧ w ≫ d = v := by
  have hc : (Spec.map v ≫ k) ≫ p = Spec.map (s ≫ d) ≫ Spec.map q := by
    rw [Category.assoc, hr, ← Spec.map_comp, hv, ← Spec.map_comp]
  let a := pullback.lift (Spec.map v ≫ k) (Spec.map (s ≫ d)) hc
  have ha : a ≫ pullback.snd p (Spec.map q) = Spec.map d ≫ Spec.map s := by
    rw [pullback.lift_snd, Spec.map_comp]
  obtain ⟨l, hl, hs'⟩ := smoothLiftSpecMap hs d hd hds ha
  let t := l ≫ pullback.fst p (Spec.map q)
  have ht : Spec.map d ≫ t = Spec.map v ≫ k := by
    rw [← Category.assoc, hl, pullback.lift_fst]
  have htp : t ≫ p = Spec.map (q ≫ s) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs', Spec.map_comp]
  have hb : Spec.map (d ≫ b) ≫ t = Spec.map u₀ ≫ Spec.map α ≫ k := by
    rw [Spec.map_comp, Category.assoc, ht, ← Spec.map_comp_assoc, hvb, Spec.map_comp_assoc]
  obtain ⟨l₀, hl₀⟩ := hfactor (Spec.map u₀) (Spec.map (d ≫ b)) t hb
    (kerSpecMapSq _ hdbs) (specMapSurjectiveOfSq _ hdb hdbs)
  let w := Spec.preimage l₀
  refine ⟨w, Spec.map_injective ?_, Spec.map_injective ?_⟩
  · rw [Spec.map_comp, Spec.map_preimage, ← hr, ← Category.assoc, hl₀, htp]
  · apply (cancel_mono k).mp
    rw [Spec.map_comp_assoc, Spec.map_preimage, hl₀, ht]

private theorem firstOrderAppTopKer {W D : Scheme.{u}} (j : D ⟶ W) [IsClosedImmersion j]
    {a : D ⟶ (j.ker ^ 2).subscheme} (ha : a ≫ (j.ker ^ 2).subschemeι = j) :
    RingHom.ker a.appTop.hom ^ 2 = ⊥ := by
  let i := (j.ker ^ 2).subschemeι
  letI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (j.ker ^ 2).subschemeι)
  let K := RingHom.ker a.appTop.hom
  change K ^ 2 = ⊥
  rw [eq_bot_iff, pow_two K, Submodule.mul_le]
  intro x hx y hy
  apply Ideal.mem_bot.mpr
  let E := (j.ker ^ 2).subscheme
  have hrestrict (U : W.affineOpens) :
      E.presheaf.map (homOfLE (le_top (a := i ⁻¹ᵁ U.1))).op (x * y) = 0 := by
    let V := i ⁻¹ᵁ U.1
    let res : Γ(E, ⊤) ⟶ Γ(E, V) := E.presheaf.map (homOfLE le_top).op
    have hsurj := i.app_surjective U.1 U.2
    obtain ⟨x₀, hx₀⟩ := hsurj (res x)
    obtain ⟨y₀, hy₀⟩ := hsurj (res y)
    have hker (z : Γ(E, ⊤)) (hz : z ∈ RingHom.ker a.appTop.hom)
        (z₀ : Γ(W, U.1)) (hz₀ : i.app U.1 z₀ = res z) : z₀ ∈ j.ker.ideal U := by
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← ha, Scheme.Hom.comp_app]
      change a.app V (i.app U.1 z₀) = 0
      rw [hz₀]
      change a.app V (E.presheaf.map _ z) = 0
      rw [← CommRingCat.comp_apply, a.naturality, CommRingCat.comp_apply]
      have hz' : a.app ⊤ z = 0 := hz
      rw [hz', map_zero]
    have hxy := Submodule.mul_mem_mul (hker x hx x₀ hx₀) (hker y hy y₀ hy₀)
    have hh : x₀ * y₀ ∈ i.ker.ideal U := by
      rw [show i.ker = j.ker ^ 2 from Scheme.IdealSheafData.ker_subschemeι _,
        Scheme.IdealSheafData.ideal_pow, pow_two]
      exact hxy
    rw [Scheme.Hom.ker_apply, RingHom.mem_ker, map_mul, hx₀, hy₀] at hh
    exact (map_mul res.hom x y).trans hh
  apply E.sheaf.eq_of_locally_eq' (fun U : W.affineOpens ↦ i ⁻¹ᵁ U.1) ⊤
    (fun _ ↦ homOfLE le_top)
  · intro e _
    obtain ⟨V, hV, heV, _⟩ := Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
      (show i e ∈ (⊤ : W.Opens) from trivial)
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, heV⟩
  · intro U
    exact (hrestrict U).trans (map_zero _).symm

namespace EnvelopeRings

open TensorProduct

section SquareZeroAlgebra

variable {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]
  {I : Ideal R} (α : C →ₐ[R] R ⧸ I)

private def idealInclusion : I →ₗ[R] α.toLinearMap.ker :=
  ((Algebra.linearMap R C).comp I.subtype).codRestrict _ (fun x ↦ by
    change α (algebraMap R C (x : R)) = 0
    rw [α.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr x.property)

private theorem kerProductZero (hα : RingHom.ker α.toRingHom ^ 2 = ⊥)
    (x y : α.toLinearMap.ker) : (x : C) * (y : C) = 0 :=
  Ideal.mem_bot.mp (hα ▸ (show (x : C) * (y : C) ∈ RingHom.ker α.toRingHom ^ 2 from
    by rw [pow_two]; exact Submodule.mul_mem_mul x.property y.property))

private theorem extendFromIdeal {D : Type*} [CommRing D] [Algebra R D]
    (hα : RingHom.ker α.toRingHom ^ 2 = ⊥) (φ : α.toLinearMap.ker →ₗ[R] D)
    (hφ : ∀ i : I, φ (idealInclusion α i) = algebraMap R D (i : R))
    (hmul : ∀ x y, φ x * φ y = 0) :
    ∃ v : C →ₐ[R] D, ∀ k : α.toLinearMap.ker, v (k : C) = φ k := by
  let K := α.toLinearMap.ker
  let ρ : R × K →ₗ[R] C := (Algebra.linearMap R C).coprod K.subtype
  let ψ : R × K →ₗ[R] D := (Algebra.linearMap R D).coprod φ
  have hρ : Function.Surjective ρ := by
    intro c
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (α c)
    refine ⟨(r, ⟨c - algebraMap R C r, ?_⟩), ?_⟩
    · change α (c - algebraMap R C r) = 0
      rw [map_sub, α.commutes]
      exact sub_eq_zero.mpr hr.symm
    · change algebraMap R C r + (c - algebraMap R C r) = c
      abel
  have hk : ρ.ker ≤ ψ.ker := by
    rintro ⟨r, k⟩ hk
    change algebraMap R C r + (k : C) = 0 at hk
    have hr : r ∈ I := by
      have h := congrArg α hk
      have hz : α (k : C) = 0 := k.property
      rw [map_add, α.commutes, hz, add_zero, map_zero] at h
      exact Ideal.Quotient.eq_zero_iff_mem.mp h
    have he : k = -idealInclusion α ⟨r, hr⟩ := by
      apply Subtype.ext
      change (k : C) = -algebraMap R C r
      exact eq_neg_of_add_eq_zero_right hk
    change algebraMap R D r + φ k = 0
    rw [he, map_neg, hφ]
    exact add_neg_cancel _
  let v := (ρ.ker.liftQ ψ hk).comp (ρ.quotKerEquivOfSurjective hρ).symm.toLinearMap
  have hv (r : R) (k : K) :
      v (algebraMap R C r + (k : C)) = algebraMap R D r + φ k := by
    change ρ.ker.liftQ ψ hk ((ρ.quotKerEquivOfSurjective hρ).symm (ρ (r,k))) = ψ (r,k)
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hcomm (r : R) : v (algebraMap R C r) = algebraMap R D r := by
    simpa using hv r 0
  have hvk (k : K) : v (k : C) = φ k := by
    simpa using hv 0 k
  have hprod (x y : C) : v (x * y) = v x * v y := by
    obtain ⟨⟨r, k⟩, rfl⟩ := hρ x
    obtain ⟨⟨s, l⟩, rfl⟩ := hρ y
    change v ((algebraMap R C r + (k : C)) * (algebraMap R C s + (l : C))) =
      v (algebraMap R C r + (k : C)) * v (algebraMap R C s + (l : C))
    rw [hv, hv]
    have h : (algebraMap R C r + (k : C)) * (algebraMap R C s + (l : C)) =
        algebraMap R C (r * s) + ((r • l + s • k : K) : C) := by
      change _ = _ + (r • (l : C) + s • (k : C))
      simp only [map_mul, Algebra.smul_def, add_mul, mul_add, kerProductZero α hα, add_zero]
      ring
    rw [h, hv, map_add, map_smul, map_smul, map_mul, Algebra.smul_def, Algebra.smul_def]
    simp only [add_mul, mul_add, hmul, add_zero]
    ring
  refine ⟨{ toFun := v
            map_one' := ?_
            map_mul' := hprod
            map_zero' := map_zero v
            map_add' := map_add v
            commutes' := hcomm }, hvk⟩
  simpa using hcomm 1

end SquareZeroAlgebra

private def EnvelopeLifting (R S C B : Type u)
    [CommRing R] [CommRing S] [CommRing C] [CommRing B]
    [Algebra R S] [Algebra R C] [Algebra R B]
    {A : Type u} [CommRing A] [Algebra R A]
    (α : C →ₐ[R] A) (a : A →ₐ[R] B) : Prop :=
  ∀ (T D : Type u) [CommRing T] [CommRing D] [Algebra R T] [Algebra R D]
    (s : S →+* T), s.comp (algebraMap R S) = algebraMap R T →
    ∀ (d : T →ₐ[R] D) (b : D →ₐ[R] B) (v : C →ₐ[R] D),
    Function.Surjective d → RingHom.ker d.toRingHom ^ 2 = ⊥ →
    Function.Surjective (b.comp d) → RingHom.ker (b.comp d).toRingHom ^ 2 = ⊥ →
    b.comp v = a.comp α → ∃ w : C →ₐ[R] T, d.comp w = v

section CommutativeSquareZero

local instance oppositeModule (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M] :
    Module Bᵐᵒᵖ M := Module.compHom M ((RingHom.id B).fromOpposite mul_comm)

local instance centralScalar (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M] :
    IsCentralScalar B M := ⟨fun _ _ ↦ rfl⟩

local instance commScalar (B M : Type*) [CommRing B] [AddCommGroup M] [Module B M] :
    SMulCommClass B Bᵐᵒᵖ M := ⟨fun x y z ↦ by
      change x • (y.unop • z) = y.unop • (x • z)
      rw [← mul_smul, ← mul_smul, mul_comm]⟩

local instance oppositeTower (R B M : Type*) [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M] :
    IsScalarTower R Bᵐᵒᵖ M := ⟨fun r b x ↦ by
      change (r • b.unop) • x = r • (b.unop • x)
      exact smul_assoc r b.unop x⟩

private theorem sqZeroKerOfFst {B D M : Type*} [CommRing B] [CommRing D]
    [AddCommGroup M] [Module B M] (d : TrivSqZeroExt B M →+* D)
    (h : ∀ x, d x = 0 → x.fst = 0) : RingHom.ker d ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Submodule.mul_le]
  intro x hx y hy
  apply Ideal.mem_bot.mpr
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, h x hx, zero_mul, TrivSqZeroExt.fst_zero]
  · simp [TrivSqZeroExt.snd_mul, h x hx, h y hy]

set_option maxHeartbeats 1000000 in
private theorem liftLinearOfEnvelope {R S C B : Type u}
    [CommRing R] [CommRing S] [CommRing C] [CommRing B]
    [Algebra R S] [Algebra R C] [Algebra R B]
    {I : Ideal R} (α : C →ₐ[R] R ⧸ I) (a : (R ⧸ I) →ₐ[R] B)
    (hα : RingHom.ker α.toRingHom ^ 2 = ⊥)
    (hlift : EnvelopeLifting R S C B α a)
    (s₀ : S →+* B) (hs₀ : s₀.comp (algebraMap R S) = algebraMap R B)
    {L F N : Type u} [AddCommGroup L] [Module R L] [AddCommGroup F] [Module B F]
    [Module R F] [IsScalarTower R B F] [AddCommGroup N] [Module B N]
    [Module R N] [IsScalarTower R B N]
    (π : α.toLinearMap.ker →ₗ[R] L) (hπ : ∀ i, π (idealInclusion α i) = 0)
    (m : L →ₗ[R] N) (q : F →ₗ[B] N) (hq : Function.Surjective q) :
    ∃ ψ : α.toLinearMap.ker →ₗ[R] F,
      (∀ i, ψ (idealInclusion α i) = 0) ∧ (∀ k, q (ψ k) = m (π k)) := by
  let K := α.toLinearMap.ker
  let ι := idealInclusion α
  let T := TrivSqZeroExt B F
  let D := TrivSqZeroExt B N
  letI : IsScalarTower R B T := ⟨fun r b t ↦ by
    apply TrivSqZeroExt.ext <;> exact smul_assoc r b _⟩
  letI : IsScalarTower R B D := ⟨fun r b t ↦ by
    apply TrivSqZeroExt.ext <;> exact smul_assoc r b _⟩
  let s : S →+* T := (algebraMap B T).comp s₀
  have hs : s.comp (algebraMap R S) = algebraMap R T := by
    apply RingHom.ext
    intro x
    change algebraMap B T (s₀ (algebraMap R S x)) = algebraMap R T x
    have hx : s₀ (algebraMap R S x) = algebraMap R B x := DFunLike.congr_fun hs₀ x
    rw [hx, ← IsScalarTower.algebraMap_apply R B T]
  let d : T →ₐ[R] D := (TrivSqZeroExt.map q).restrictScalars R
  let b : D →ₐ[R] B := TrivSqZeroExt.fstHom R B N
  have hd : Function.Surjective d := by
    intro z
    obtain ⟨x, hx⟩ := hq z.snd
    refine ⟨TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr x, ?_⟩
    change TrivSqZeroExt.map q _ = _
    rw [map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, hx,
      TrivSqZeroExt.inl_fst_add_inr_snd_eq]
  have hds : RingHom.ker d.toRingHom ^ 2 = ⊥ := by
    apply sqZeroKerOfFst
    intro x hx
    have h := congrArg TrivSqZeroExt.fst hx
    change (TrivSqZeroExt.map q x).fst = 0 at h
    simpa only [TrivSqZeroExt.fst_map] using h
  have hbds : RingHom.ker (b.comp d).toRingHom ^ 2 = ⊥ := by
    apply sqZeroKerOfFst
    intro x hx
    change (TrivSqZeroExt.map q x).fst = 0 at hx
    simpa only [TrivSqZeroExt.fst_map] using hx
  have hb : Function.Surjective b := fun x ↦ ⟨TrivSqZeroExt.inl x, rfl⟩
  let φ : K →ₗ[R] D :=
    ((TrivSqZeroExt.inrHom B N).restrictScalars R).comp (m.comp π)
  obtain ⟨v, hv⟩ := extendFromIdeal α hα φ (fun i ↦ by
    have hz : π (ι i) = 0 := hπ i
    change TrivSqZeroExt.inr (m (π (ι i))) = TrivSqZeroExt.inl (algebraMap R B (i : R))
    rw [hz, map_zero, TrivSqZeroExt.inr_zero]
    have hi : algebraMap R B (i : R) = 0 := by
      rw [← a.commutes]
      have : algebraMap R (R ⧸ I) (i : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr i.property
      rw [this, map_zero]
    rw [hi, TrivSqZeroExt.inl_zero]) (fun _ _ ↦ TrivSqZeroExt.inr_mul_inr _ _ _)
  have hvb : b.comp v = a.comp α := by
    apply AlgHom.ext
    intro c
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (α c)
    let k : K := ⟨c - algebraMap R C r, by
      change α (c - algebraMap R C r) = 0
      rw [map_sub, α.commutes]
      exact sub_eq_zero.mpr hr.symm⟩
    have hc : c = algebraMap R C r + (k : C) := by
      change c = algebraMap R C r + (c - algebraMap R C r)
      abel
    rw [hc, map_add, map_add]
    change b (v (algebraMap R C r)) + b (v (k : C)) =
      a (α (algebraMap R C r)) + a (α (k : C))
    rw [v.commutes, b.commutes, α.commutes, a.commutes, hv]
    have hk : α (k : C) = 0 := k.property
    rw [hk, map_zero]
    rfl
  obtain ⟨w, hw⟩ := hlift T D s hs d b v hd hds (hb.comp hd) hbds hvb
  let ψ : K →ₗ[R] F := ((TrivSqZeroExt.sndHom B F).restrictScalars R).comp
    (w.toLinearMap.comp K.subtype)
  have hψ (x : I) : ψ (ι x) = 0 := by
    change (w (algebraMap R C (x : R))).snd = 0
    rw [w.commutes]
    rfl
  refine ⟨ψ, hψ, fun k ↦ ?_⟩
  have h := congrArg (fun f : C →ₐ[R] D ↦ (f (k : C)).snd) hw
  change (TrivSqZeroExt.map q (w (k : C))).snd = (v (k : C)).snd at h
  rw [TrivSqZeroExt.snd_map, hv] at h
  exact h

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem sectionOfEnvelopeRings (R S C : Type u)
    [CommRing R] [CommRing S] [CommRing C] [Algebra R S] [Algebra R C] [Module.FaithfullyFlat R S]
    (I : Ideal R) (hI : I ^ 2 = ⊥) (α : C →ₐ[R] R ⧸ I)
    (hα : RingHom.ker α.toRingHom ^ 2 = ⊥)
    (hlift : EnvelopeLifting R S C (S ⧸ I.map (algebraMap R S)) α
      (IsScalarTower.toAlgHom R (R ⧸ I) (S ⧸ I.map (algebraMap R S))))
    (descend : ∀ (A B L : Type u) [CommRing A] [CommRing B] [Algebra A B]
      [Module.FaithfullyFlat A B] [AddCommGroup L] [Module A L]
      [Module.Projective B (B ⊗[A] L)], Module.Projective A L) :
    ∃ w : C →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp w = α := by
  classical
  let A := R ⧸ I
  let J := I.map (algebraMap R S)
  let B := S ⧸ J
  let a : A →ₐ[R] B := IsScalarTower.toAlgHom R A B
  let K := α.toLinearMap.ker
  let ι : I →ₗ[R] K := idealInclusion α
  let L := K ⧸ LinearMap.range ι
  let π : K →ₗ[R] L := (LinearMap.range ι).mkQ
  have hι : Function.Injective ι := by
    let d := Ideal.Quotient.mkₐ R J
    have hds : RingHom.ker d.toRingHom ^ 2 = ⊥ := by
      change RingHom.ker (Ideal.Quotient.mk J) ^ 2 = ⊥
      rw [Ideal.mk_ker]
      change (I.map (algebraMap R S)) ^ 2 = ⊥
      rw [← Ideal.map_pow, hI, Ideal.map_bot]
    obtain ⟨w, _⟩ := hlift S B (RingHom.id S) (RingHom.id_comp _) d (AlgHom.id R B)
      (a.comp α) Ideal.Quotient.mk_surjective hds Ideal.Quotient.mk_surjective
      (by simpa only [AlgHom.id_comp] using hds) (AlgHom.id_comp _)
    intro x y hxy
    apply Subtype.ext
    apply FaithfulSMul.algebraMap_injective R S
    rw [← w.commutes, ← w.commutes]
    exact congrArg (fun k : K ↦ w (k : C)) hxy
  have hK : Module.IsTorsionBySet R K I := by
    intro k r
    apply Subtype.ext
    change (r : R) • (k : C) = 0
    rw [Algebra.smul_def]
    exact kerProductZero α hα (ι r) k
  have hL : Module.IsTorsionBySet R L I := hK.quotient (LinearMap.range ι)
  letI : Module A K := hK.module
  letI : IsScalarTower R A K := hK.isScalarTower
  letI : Module A L := hL.module
  letI : IsScalarTower R A L := hL.isScalarTower
  let πA : K →ₗ[A] L := π.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  let N := B ⊗[A] L
  let F := N →₀ B
  let q : F →ₗ[B] N := Finsupp.linearCombination B id
  have hq : Function.Surjective q := Finsupp.linearCombination_id_surjective B N
  let m : L →ₗ[A] N := TensorProduct.mk A B L 1
  have hs₀ : (algebraMap S B).comp (algebraMap R S) = algebraMap R B :=
    (IsScalarTower.algebraMap_eq R S B).symm
  obtain ⟨ψ, hψ₀, hqψ⟩ := liftLinearOfEnvelope α a hα hlift (algebraMap S B) hs₀
    π (fun i ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨i, rfl⟩)
    (m.restrictScalars R) q hq
  have hψ : LinearMap.range ι ≤ ψ.ker := by
    rintro _ ⟨i, rfl⟩
    exact hψ₀ i
  let g : L →ₗ[A] F :=
    ((LinearMap.range ι).liftQ ψ hψ).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  let j := g.liftBaseChange B
  have hqj : q.comp j = LinearMap.id := by
    apply (LinearMap.liftBaseChangeEquiv B).symm.injective
    apply LinearMap.ext
    intro z
    obtain ⟨k, rfl⟩ := (LinearMap.range ι).mkQ_surjective z
    change q (j ((1 : B) ⊗ₜ[A] π k)) = (1 : B) ⊗ₜ[A] π k
    rw [LinearMap.liftBaseChange_one_tmul]
    exact hqψ k
  letI : Module.Projective B F :=
    Module.Projective.of_basis (Finsupp.basisSingleOne : Module.Basis N B (N →₀ B))
  letI : Module.Projective B N := Module.Projective.of_split j q hqj
  letI : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_linearEquiv A _
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv
  letI : Module.Projective A L := descend A B L
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property πA LinearMap.id
    (LinearMap.range ι).mkQ_surjective
  let e : K →ₗ[R] K := LinearMap.id - (σ.restrictScalars R).comp π
  have he (k : K) : e k ∈ LinearMap.range ι := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change π (k - σ (π k)) = 0
    rw [map_sub]
    change π k - (πA.comp σ) (π k) = 0
    rw [hσ, LinearMap.id_apply, sub_self]
  let t : K →ₗ[R] I := (LinearEquiv.ofInjective ι hι).symm.toLinearMap.comp (e.codRestrict _ he)
  have ht (i : I) : t (ι i) = i := by
    apply (LinearEquiv.ofInjective ι hι).injective
    change (LinearEquiv.ofInjective ι hι) ((LinearEquiv.ofInjective ι hι).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change ι i - σ (π (ι i)) = ι i
    have hz : π (ι i) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨i, rfl⟩
    rw [hz, map_zero, sub_zero]
  obtain ⟨z, hz⟩ := extendFromIdeal α hα (I.subtype.comp t)
    (fun i ↦ congrArg Subtype.val (ht i)) (fun x y ↦ by
      change (t x : R) * (t y : R) = 0
      exact Ideal.mem_bot.mp (hI ▸ (show (t x : R) * (t y : R) ∈ I ^ 2 from by
        rw [pow_two]
        exact Submodule.mul_mem_mul (t x).property (t y).property)))
  refine ⟨z, ?_⟩
  apply AlgHom.ext
  intro c
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (α c)
  let k : K := ⟨c - algebraMap R C r, by
    change α (c - algebraMap R C r) = 0
    rw [map_sub, α.commutes]
    exact sub_eq_zero.mpr hr.symm⟩
  have hc : c = algebraMap R C r + (k : C) := by
    change c = algebraMap R C r + (c - algebraMap R C r)
    abel
  change Ideal.Quotient.mk I (z c) = α c
  rw [hc, map_add z, map_add (Ideal.Quotient.mk I), map_add α, z.commutes, α.commutes, hz]
  have hk : α (k : C) = 0 := k.property
  rw [hk, show Ideal.Quotient.mk I ((I.subtype.comp t) k) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (t k).property]
  rfl

end CommutativeSquareZero

end EnvelopeRings

set_option maxHeartbeats 900000 in
private theorem sectionOfFirstOrderEnvelope {R S : CommRingCat.{u}} (q : R ⟶ S)
    (hq : RingHom.FaithfullyFlat q.hom) {Z : Scheme.{u}} (p : Z ⟶ Spec R)
    (hs : FormallySmooth (pullback.snd p (Spec.map q))) (I : Ideal R) (hI : I ^ 2 = ⊥)
    (j : Spec (CommRingCat.of (R ⧸ I)) ⟶ Z) [IsImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
    (E : Scheme.{u}) (k : E ⟶ Z) (j₀ : Spec (CommRingCat.of (R ⧸ I)) ⟶ E)
    [IsAffine E] [Mono k] [IsClosedImmersion j₀] (hk : j₀ ≫ k = j)
    (hJ : RingHom.ker j₀.appTop.hom ^ 2 = ⊥)
    (hfactor : ∀ {D T : Scheme.{u}} (a : D ⟶ Spec (CommRingCat.of (R ⧸ I)))
      (d : D ⟶ T) [QuasiCompact d] (t : T ⟶ Z), d ≫ t = a ≫ j →
      d.ker ^ 2 = ⊥ → Function.Surjective d →
      ∃ l : T ⟶ E, l ≫ k = t) :
    ∃ s : Spec R ⟶ E, s ≫ k ≫ p = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s = j₀ := by
  let C := Γ(E, ⊤)
  let A := CommRingCat.of (R ⧸ I)
  let e : E ≅ Spec C := E.isoSpec
  let k' : Spec C ⟶ Z := e.inv ≫ k
  let r := Spec.preimage (k' ≫ p)
  let α : C ⟶ A := j₀.appTop ≫ (Scheme.ΓSpecIso A).hom
  have hα : Spec.map α = j₀ ≫ e.hom := by
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom]
    exact (Scheme.toSpecΓ_naturality j₀).symm
  have hj' : Spec.map α ≫ k' = j := by simp [hα, k', hk]
  have hr : k' ≫ p = Spec.map r := (Spec.map_preimage _).symm
  have hrα : r ≫ α = CommRingCat.ofHom (Ideal.Quotient.mk I) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hr, ← Category.assoc, hj', hj]
  have hαsq : RingHom.ker α.hom ^ 2 = ⊥ := by
    have hker : RingHom.ker α.hom = RingHom.ker j₀.appTop.hom := by
      ext x
      change (Scheme.ΓSpecIso A).hom (j₀.appTop x) = 0 ↔ j₀.appTop x = 0
      exact map_eq_zero_iff (Scheme.ΓSpecIso A).hom.hom
        (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.injective
    rw [hker, hJ]
  letI : Algebra R S := q.hom.toAlgebra
  letI : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hq
  letI : Algebra R C := r.hom.toAlgebra
  let αa : C →ₐ[R] R ⧸ I :=
    { toRingHom := α.hom
      commutes' := fun x ↦ congrArg (fun f : R ⟶ A ↦ f x) hrα }
  let B := S ⧸ I.map (algebraMap R S)
  let a : (R ⧸ I) →ₐ[R] B := IsScalarTower.toAlgHom R (R ⧸ I) B
  have hLift : EnvelopeRings.EnvelopeLifting R S C B αa a := by
    intro T D _ _ _ _ s hsr d b v hd hds hdb hdbs hvb
    have hrv : r ≫ CommRingCat.ofHom v.toRingHom =
        q ≫ CommRingCat.ofHom s ≫ CommRingCat.ofHom d.toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change v (algebraMap R C x) = d (s (algebraMap R S x))
      have ht := DFunLike.congr_fun hsr x
      change s (algebraMap R S x) = algebraMap R T x at ht
      rw [v.commutes, ht, d.commutes]
    have hvb' : CommRingCat.ofHom v.toRingHom ≫ CommRingCat.ofHom b.toRingHom =
        α ≫ CommRingCat.ofHom a.toRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact congrArg (fun f : C →ₐ[R] B ↦ f x) hvb
    haveI : Mono k' := inferInstanceAs (Mono (e.inv ≫ k))
    obtain ⟨w, hrw, hwd⟩ := firstOrderLiftOfRings q r α p k' hr hs
      (fun a₀ d₀ _ t ht hds₀ hd₀ ↦ by
        obtain ⟨l, hl⟩ := hfactor a₀ d₀ t (by simpa only [← hj', Category.assoc] using ht)
          hds₀ hd₀
        exact ⟨l ≫ e.hom, by simp [k', hl]⟩)
      (CommRingCat.ofHom s) (CommRingCat.ofHom d.toRingHom)
      (CommRingCat.ofHom b.toRingHom) (CommRingCat.ofHom a.toRingHom)
      (CommRingCat.ofHom v.toRingHom) hd hds hdb hdbs hrv hvb'
    have hw' (x : R) : w (algebraMap R C x) = algebraMap R T x := by
      exact (congrArg (fun f : R ⟶ CommRingCat.of T ↦ f x) hrw).trans (DFunLike.congr_fun hsr x)
    exact ⟨{ toRingHom := w.hom, commutes' := hw' },
      AlgHom.ext fun x ↦ congrArg (fun f : C ⟶ CommRingCat.of D ↦ f x) hwd⟩
  obtain ⟨w, hw⟩ := EnvelopeRings.sectionOfEnvelopeRings R S C I hI αa hαsq hLift
    (fun A B L _ _ _ _ _ _ _ ↦ Mo133908.descendProjective A B L)
  let w' : C ⟶ R := CommRingCat.ofHom w.toRingHom
  have hwr : r ≫ w' = 𝟙 R := CommRingCat.hom_ext (RingHom.ext w.commutes)
  have hwα : w' ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = α := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact congrArg (fun f : C →ₐ[R] R ⧸ I ↦ f x) hw
  refine ⟨Spec.map w' ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc e.inv, ← show k' = e.inv ≫ k from rfl,
      hr, ← Spec.map_comp, hwr, Spec.map_id]
  · rw [← Spec.map_comp_assoc, hwα, hα, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem liftOverAffine {R S : CommRingCat.{u}} (q : R ⟶ S)
    (hq : RingHom.FaithfullyFlat q.hom) {Z : Scheme.{u}} (p : Z ⟶ Spec R)
    (hs : FormallySmooth (pullback.snd p (Spec.map q))) (I : Ideal R) (hI : I ^ 2 = ⊥)
    (j : Spec (CommRingCat.of (R ⧸ I)) ⟶ Z)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    ∃ s : Spec R ⟶ Z, s ≫ p = 𝟙 _ ∧
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ s = j := by
  haveI : IsClosedImmersion (j ≫ p) := hj ▸ inferInstance
  haveI : IsImmersion j := graphImmersion j p
  let W := j.coborderRange
  let k := j.liftCoborder
  let J := k.ker ^ 2
  let i := J.subschemeι
  have hp : IsHomeomorph (k ≫ W.ι ≫ p) := by
    rw [← Category.assoc, j.liftCoborder_ι, hj]
    exact isHomeomorphSpecQuotient R I hI
  haveI : IsAffine J.subscheme := isAffineFirstOrder k (W.ι ≫ p) hp
  have hle : i.ker ≤ k.ker := by
    rw [show i.ker = J from Scheme.IdealSheafData.ker_subschemeι J]
    intro U
    exact Ideal.pow_le_self two_ne_zero
  let j₀ := IsClosedImmersion.lift i k hle
  have hj₀ : j₀ ≫ i = k := IsClosedImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion (j₀ ≫ i) := hj₀ ▸ inferInstance
  haveI : IsClosedImmersion j₀ := IsClosedImmersion.of_comp_isClosedImmersion j₀ i
  have hj₀' : j₀ ≫ i ≫ W.ι = j := by
    rw [← Category.assoc, hj₀, j.liftCoborder_ι]
  obtain ⟨s, hs₁, hs₂⟩ := sectionOfFirstOrderEnvelope q hq p hs I hI j hj _ (i ≫ W.ι) j₀ hj₀'
    (firstOrderAppTopKer k hj₀)
    (fun a d _ t h hd hds ↦ liftThroughFirstOrder j a d t h hd hds)
  refine ⟨s ≫ i ≫ W.ι, ?_, ?_⟩
  · rwa [Category.assoc]
  · rw [← Category.assoc, hs₂, hj₀']

theorem OMA.solution : type_of% @OMA.S_mo_133908.main := by
  intro X Y Y' f g hg hf R I hI a b i hab
  obtain ⟨S, q, b', hq, hb'⟩ := existsAffineRefinement g hg R b
  have hs := smoothOverRefinement hf q b b' hb'
  let j := pullback.lift a i hab
  obtain ⟨s, hs₁, hs₂⟩ := liftOverAffine q hq (pullback.snd f b) hs I hI j
    (pullback.lift_snd _ _ _)
  refine ⟨s ≫ pullback.fst f b, ?_, ?_⟩
  · rw [← Category.assoc, hs₂]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hs₁, Category.id_comp]
