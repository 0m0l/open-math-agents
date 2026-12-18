import OMAReductions.R_mo_130401_R1
import Mathlib

namespace OMA.Sol_mo_130401_R1_H2
open OMA.R_mo_130401_R1

namespace Swindle


private theorem eventuallyConstantAlgEquiv
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (F : ℕ → IntermediateField k K) (hF : Monotone F)
    (cover : ∀ x : K, ∃ n, x ∈ F n)
    (p : ℕ → K ≃ₐ[k] K)
    (stable : ∀ n m, n ≤ m → ∀ x ∈ F n, p m x = p n x)
    (onto : ∀ y, ∃ n, ∃ x ∈ F n, p n x = y) :
    ∃ t : K ≃ₐ[k] K, ∀ n, ∀ x ∈ F n, t x = p n x := by
  classical
  let index (x : K) : ℕ := (cover x).choose
  have memIndex (x : K) : x ∈ F (index x) := (cover x).choose_spec
  let t (x : K) : K := p (index x) x
  have agrees (n : ℕ) (x : K) (hx : x ∈ F n) : t x = p n x := by
    exact (stable _ _ (le_max_left _ n) x (memIndex x)).symm.trans
      (stable _ _ (le_max_right (index x) _) x hx)
  have bij : Function.Bijective t := by
    constructor
    · intro x y h
      let n := max (index x) (index y)
      exact (p n).injective ((agrees n x (hF (le_max_left _ _) (memIndex x))).symm.trans
        (h.trans (agrees n y (hF (le_max_right _ _) (memIndex y)))))
    · intro y
      obtain ⟨n, x, hx, he⟩ := onto y
      exact ⟨x, (agrees _ _ hx).trans he⟩
  let hom : K →ₐ[k] K :=
    { toFun := t
      map_zero' := (agrees 0 0 (F 0).zero_mem).trans (map_zero _)
      map_one' := (agrees 0 1 (F 0).one_mem).trans (map_one _)
      map_add' := by
        intro x y
        let n := max (index x) (index y)
        have hx : x ∈ F n := hF (le_max_left _ _) (memIndex x)
        have hy : y ∈ F n := hF (le_max_right _ _) (memIndex y)
        rw [agrees n _ ((F n).add_mem hx hy), agrees n x hx, agrees n y hy, map_add]
      map_mul' := by
        intro x y
        let n := max (index x) (index y)
        have hx : x ∈ F n := hF (le_max_left _ _) (memIndex x)
        have hy : y ∈ F n := hF (le_max_right _ _) (memIndex y)
        rw [agrees n _ ((F n).mul_mem hx hy), agrees n x hx, agrees n y hy, map_mul]
      commutes' := fun a => (agrees 0 _ ((F 0).algebraMap_mem a)).trans ((p 0).commutes a) }
  exact ⟨AlgEquiv.ofBijective hom bij, agrees⟩

/-- An automorphism preserving every level and fixing the initial field is a
commutator with the automorphism shifting the filtration. -/
theorem eq_commutator_of_exhausting_filtration
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (F : ℕ → IntermediateField k K) (hF : Monotone F)
    (cover : ∀ x : K, ∃ n, x ∈ F n)
    (s w : K ≃ₐ[k] K)
    (shift : ∀ n x, x ∈ F (n + 1) ↔ s.symm x ∈ F n)
    (fix : ∀ x ∈ F 0, w x = x)
    (preserve : ∀ n x, w x ∈ F n ↔ x ∈ F n) :
    ∃ t : K ≃ₐ[k] K, w = t * s * t⁻¹ * s⁻¹ := by
  let p : ℕ → K ≃ₐ[k] K := Nat.rec 1 (fun _ e => w * (s * e * s⁻¹))
  have step (n : ℕ) (x : K) : p (n + 1) x = w (s (p n (s.symm x))) := rfl
  have stableStep (n : ℕ) : ∀ x ∈ F n, p (n + 1) x = p n x := by
    induction n with
    | zero =>
      intro x hx
      simpa only [step, show ∀ z, p 0 z = z from fun _ => rfl, AlgEquiv.apply_symm_apply]
        using fix x hx
    | succ n ih =>
      intro x hx
      rw [step (n + 1) x, step n x, ih _ ((shift n x).mp hx)]
  have stable (n m : ℕ) (hnm : n ≤ m) (x : K) (hx : x ∈ F n) :
      p m x = p n x := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact (stableStep m x (hF hnm hx)).trans ih
  have pPreserve (m n : ℕ) (x : K) : p m x ∈ F n ↔ x ∈ F n := by
    induction m generalizing n x with
    | zero => rfl
    | succ m ih =>
      cases n with
      | zero =>
        constructor
        · intro hx
          have he : p (m + 1) (p (m + 1) x) = p (m + 1) x :=
            stable 0 (m + 1) (Nat.zero_le _) _ hx
          exact (p (m + 1)).injective he ▸ hx
        · intro hx
          rw [stable 0 (m + 1) (Nat.zero_le _) x hx]
          exact hx
      | succ n =>
        rw [step, preserve, shift n (s _), AlgEquiv.symm_apply_apply, ih, ← shift]
  obtain ⟨t, ht⟩ := eventuallyConstantAlgEquiv F hF cover p stable (by
    intro y
    obtain ⟨n, hy⟩ := cover y
    refine ⟨n, (p n).symm y, (pPreserve n n _).mp ?_, (p n).apply_symm_apply y⟩
    simpa only [AlgEquiv.apply_symm_apply] using hy)
  have htEq : t = w * (s * t * s⁻¹) := by
    ext x
    obtain ⟨n, hn⟩ := cover x
    change t x = w (s (t (s.symm x)))
    rw [ht (n + 1) x (hF (Nat.le_succ n) hn), step, ht n _]
    exact (shift n x).mp (hF (Nat.le_succ n) hn)
  refine ⟨t, ?_⟩
  calc
    w = (w * (s * t * s⁻¹)) * (s * t * s⁻¹)⁻¹ := by group
    _ = t * s * t⁻¹ * s⁻¹ := by rw [← htEq]; group

theorem mem_normal_of_exhausting_filtration
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (N : Subgroup (K ≃ₐ[k] K)) [hN : N.Normal]
    (F : ℕ → IntermediateField k K) (hF : Monotone F)
    (cover : ∀ x : K, ∃ n, x ∈ F n)
    (s w : K ≃ₐ[k] K) (hs : s ∈ N)
    (shift : ∀ n x, x ∈ F (n + 1) ↔ s.symm x ∈ F n)
    (fix : ∀ x ∈ F 0, w x = x)
    (preserve : ∀ n x, w x ∈ F n ↔ x ∈ F n) :
    w ∈ N := by
  obtain ⟨t, rfl⟩ := eq_commutator_of_exhausting_filtration F hF cover s w shift fix preserve
  exact N.mul_mem (hN.conj_mem s hs t) (N.inv_mem hs)

/-- Inverse stabilization makes the limiting homomorphism surjective even when
the approximating automorphisms move elements outside their starting levels. -/
theorem eq_commutator_of_level_bound
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (F : ℕ → IntermediateField k K) (hF : Monotone F)
    (cover : ∀ x : K, ∃ n, x ∈ F n)
    (s w : K ≃ₐ[k] K)
    (shift : ∀ n x, x ∈ F (n + 1) ↔ s.symm x ∈ F n)
    (fix : ∀ x ∈ F 0, w x = x)
    (bound : ∀ n x, x ∈ F n → w.symm x ∈ F (n + 1)) :
    ∃ t : K ≃ₐ[k] K, w = t * (s * s) * t⁻¹ * (s * s)⁻¹ := by
  let σ := s * s
  have lower (n : ℕ) (x : K) (hx : x ∈ F (n + 2)) : σ.symm x ∈ F n :=
    (shift n _).mp ((shift (n + 1) x).mp hx)
  have fixInv (x : K) (hx : x ∈ F 0) : w.symm x = x :=
    w.symm_apply_eq.mpr (fix x hx).symm
  let p : ℕ → K ≃ₐ[k] K := Nat.rec 1 (fun _ e => w * (σ * e * σ⁻¹))
  have step (n : ℕ) (x : K) : p (n + 1) x = w (σ (p n (σ.symm x))) := rfl
  have invStep (n : ℕ) (x : K) :
      (p (n + 1)).symm x = σ ((p n).symm (σ.symm (w.symm x))) := rfl
  have stableStep (n : ℕ) (x : K) (hx : x ∈ F n) :
      p (n + 1) x = p n x ∧ (p (n + 1)).symm x = (p n).symm x := by
    induction n generalizing x with
    | zero =>
      constructor
      · simpa only [step, show ∀ z, p 0 z = z from fun _ => rfl,
          AlgEquiv.apply_symm_apply] using fix x hx
      · simpa only [invStep, show ∀ z, (p 0).symm z = z from fun _ => rfl,
          AlgEquiv.apply_symm_apply] using fixInv x hx
    | succ n ih =>
      constructor
      · rw [step (n + 1) x, step n x, (ih _ (lower n x (hF (Nat.le_succ _) hx))).1]
      · rw [invStep (n + 1) x, invStep n x, (ih _ (lower n _ (bound (n + 1) x hx))).2]
  have stable (n m : ℕ) (hnm : n ≤ m) (x : K) (hx : x ∈ F n) :
      p m x = p n x ∧ (p m).symm x = (p n).symm x := by
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ m hnm ih =>
      obtain ⟨hp, hq⟩ := stableStep m x (hF hnm hx)
      exact ⟨hp.trans ih.1, hq.trans ih.2⟩
  obtain ⟨t, agrees⟩ := eventuallyConstantAlgEquiv F hF cover p
    (fun n m hnm x hx => (stable n m hnm x hx).1) (by
      intro y
      obtain ⟨n, hn⟩ := cover y
      obtain ⟨m, hm⟩ := cover ((p n).symm y)
      have he := (stable n (max n m) (le_max_left _ _) y hn).2
      refine ⟨max n m, (p (max n m)).symm y, ?_, (p (max n m)).apply_symm_apply y⟩
      rw [he]
      exact hF (le_max_right _ _) hm)
  have ht : t = w * (σ * t * σ⁻¹) := by
    ext x
    obtain ⟨n, hn⟩ := cover x
    change t x = w (σ (t (σ.symm x)))
    rw [agrees (n + 1) x (hF (Nat.le_succ n) hn), step,
      agrees n _ (lower n x (hF (by omega) hn))]
  refine ⟨t, ?_⟩
  change w = t * σ * t⁻¹ * σ⁻¹
  calc
    w = (w * (σ * t * σ⁻¹)) * (σ * t * σ⁻¹)⁻¹ := by group
    _ = t * σ * t⁻¹ * σ⁻¹ := by rw [← ht]; group

theorem mem_normal_of_level_bound
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (N : Subgroup (K ≃ₐ[k] K)) [hN : N.Normal]
    (F : ℕ → IntermediateField k K) (hF : Monotone F)
    (cover : ∀ x : K, ∃ n, x ∈ F n)
    (s w : K ≃ₐ[k] K) (hs : s ∈ N)
    (shift : ∀ n x, x ∈ F (n + 1) ↔ s.symm x ∈ F n)
    (fix : ∀ x ∈ F 0, w x = x)
    (bound : ∀ n x, x ∈ F n → w.symm x ∈ F (n + 1)) :
    w ∈ N := by
  obtain ⟨t, rfl⟩ := eq_commutator_of_level_bound F hF cover s w shift fix bound
  have hss := N.mul_mem hs hs
  exact N.mul_mem (hN.conj_mem (s * s) hss t) (N.inv_mem hss)

/-- The group-theoretic conclusion given a shift in the normal subgroup and
a factorization into conjugates of automorphisms with the one-level bound. -/
theorem normal_eq_top_of_level_bound_factorization
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (N : Subgroup (K ≃ₐ[k] K)) [hN : N.Normal]
    (F : ℕ → IntermediateField k K) (hF : Monotone F)
    (cover : ∀ x : K, ∃ n, x ∈ F n)
    (s : K ≃ₐ[k] K) (hs : s ∈ N)
    (shift : ∀ n x, x ∈ F (n + 1) ↔ s.symm x ∈ F n)
    (factor : ∀ f : K ≃ₐ[k] K, ∃ u v c d : K ≃ₐ[k] K,
      (∀ x ∈ F 0, u x = x) ∧
      (∀ n x, x ∈ F n → u.symm x ∈ F (n + 1)) ∧
      (∀ x ∈ F 0, v x = x) ∧
      (∀ n x, x ∈ F n → v.symm x ∈ F (n + 1)) ∧
      f = (c * u * c⁻¹) * (d * v * d⁻¹)) : N = ⊤ := by
  apply top_le_iff.mp
  intro f _
  obtain ⟨u, v, c, d, huf, hub, hvf, hvb, rfl⟩ := factor f
  have hu := mem_normal_of_level_bound N F hF cover s u hs shift huf hub
  have hv := mem_normal_of_level_bound N F hF cover s v hs shift hvf hvb
  exact N.mul_mem (hN.conj_mem u hu c) (hN.conj_mem v hv d)

end Swindle

namespace Shift

open Set Cardinal

/-- The movement hypothesis supplies countably many jointly independent pairs. -/
private theorem exists_independent_moved_pairs
    {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    (hK : ℵ₀ ≤ Algebra.trdeg k K) (g : K ≃ₐ[k] K)
    (move : ∀ D : IntermediateField k K, IsAlgClosed D →
      ℵ₀ ≤ Algebra.trdeg D K → ∃ a : K, AlgebraicIndependent D ![a, g a]) :
    ∃ a : ℕ → K, AlgebraicIndependent k (fun i : ℕ × Fin 2 => ![a i.1, g (a i.1)] i.2) := by
  classical
  let pair (x : K) : Fin 2 → K := ![x, g x]
  have fresh (s : Finset K) :
      ∃ a : K, AlgebraicIndependent (IntermediateField.adjoin k (s : Set K)) (pair a) := by
    let E := IntermediateField.adjoin k (s : Set K)
    let D := algebraicClosure E K
    have : Algebra.EssFiniteType k E :=
      IntermediateField.essFiniteType_iff.mpr ⟨s, rfl⟩
    have hE : Algebra.trdeg k E < ℵ₀ :=
      finTrdeg_iff_trdeg.mp inferInstance
    have hEK : ℵ₀ ≤ Algebra.trdeg E K := by
      by_contra! h
      rw [← trdeg_add_eq (A := K) k E] at hK
      exact (Cardinal.add_lt_aleph0 hE h).not_ge hK
    have hD : Algebra.trdeg D K = Algebra.trdeg E K := by
      have : FaithfulSMul (↥E) (↥D) := (faithfulSMul_iff_algebraMap_injective (↥E) (↥D)).mpr (algebraMap (↥E) (↥D)).injective
      have h := trdeg_add_eq (A := K) (↥E) (↥D)
      rw [trdeg_eq_zero_iff.mpr inferInstance, zero_add] at h
      exact h
    have hclosed : IsAlgClosed (↥D) := IsAlgClosure.isAlgClosed E
    obtain ⟨a, ha⟩ := move (D.restrictScalars k) hclosed (hD ▸ hEK)
    change AlgebraicIndependent (↥D) (pair a) at ha
    change ∃ a, AlgebraicIndependent (↥E) (pair a)
    exact ⟨a, ha.restrictScalars (algebraMap (↥E) (↥D)).injective⟩
  let values (n : ℕ) (a : Fin n → K) := fun i : Fin n × Fin 2 => pair (a i.1) i.2
  let next (n : ℕ) (a : Fin n → K) :=
    (fresh (Finset.univ.image (values n a))).choose
  let initial : (n : ℕ) → Fin n → K :=
    Nat.rec Fin.elim0 (fun n a => Fin.snoc a (next n a))
  let a (n : ℕ) := next n (initial n)
  have agree (n : ℕ) (i : Fin n) : initial n i = a i := by
    induction n with
    | zero => exact i.elim0
    | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Fin.snoc_last _ _
      · exact (Fin.snoc_castSucc _ _ j).trans (ih j)
  have indep (n : ℕ) : AlgebraicIndependent k (values n (initial n)) := by
    induction n with
    | zero =>
      exact algebraicIndependent_empty_type_iff.mpr (algebraMap k K).injective
    | succ n ih =>
      let x := values n (initial n)
      let E := IntermediateField.adjoin k ((Finset.univ.image x : Finset K) : Set K)
      have ha : AlgebraicIndependent E (pair (next n (initial n))) :=
        (fresh (Finset.univ.image x)).choose_spec
      have hr : range x ⊆ range (algebraMap E K) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨x i, IntermediateField.mem_adjoin_of_mem _
          (Finset.mem_image_of_mem x (Finset.mem_univ i))⟩, rfl⟩
      let f (i : Fin (n + 1) × Fin 2) : Fin 2 ⊕ (Fin n × Fin 2) :=
        Fin.lastCases (Sum.inl i.2) (fun j => Sum.inr (j, i.2)) i.1
      have hf : Function.Injective f := by
        rintro ⟨i, r⟩ ⟨j, s⟩
        refine Fin.lastCases ?_ (fun i => ?_) i <;>
          refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [f]
      have he : values (n + 1) (initial (n + 1)) =
          Sum.elim (pair (next n (initial n))) x ∘ f := by
        funext i
        obtain ⟨j, r⟩ := i
        refine Fin.lastCases ?_ (fun j => ?_) j <;>
          simp [f, values, x, initial]
      rw [he]
      exact (ih.sumElim_of_tower hr ha).comp f hf
  refine ⟨a, algebraicIndependent_of_finite_type fun s hs => ?_⟩
  obtain ⟨n, hn⟩ := (hs.image Prod.fst).exists_le
  let f (i : s) : Fin (n + 1) × Fin 2 :=
    (⟨i.1.1, Nat.lt_succ_of_le (hn _ ⟨i, i.2, rfl⟩)⟩, i.1.2)
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact Prod.ext (congrArg (fun p : Fin (n + 1) × Fin 2 => p.1.val) hij)
      (congrArg (fun p : Fin (n + 1) × Fin 2 => p.2) hij)
  simpa only [Function.comp_def, values, f, agree] using (indep (n + 1)).comp f hf


private theorem extend_independent_permutation
    {k K ι : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {x : ι → K} (hx : AlgebraicIndependent k x) (τ : Equiv.Perm ι) :
    ∃ h : K ≃ₐ[k] K, ∀ i, h (x i) = x (τ i) := by
  classical
  obtain ⟨B, hB, hb⟩ := exists_isTranscendenceBasis_superset hx.to_subtype_range
  let j (i : ι) : B := ⟨x i, hB ⟨i, rfl⟩⟩
  have hj : Function.Injective j := fun i i' h =>
    hx.injective (congrArg Subtype.val h)
  let e : ι ≃ range j := Equiv.ofInjective j hj
  let p : Equiv.Perm B := τ.extendDomain e
  obtain ⟨h, hh⟩ := extend_basis_bijection hb (hb.comp_equiv p)
  refine ⟨h, fun i => ?_⟩
  have he (i : ι) : (e i : B) = j i := rfl
  have hp : p (j i) = j (τ i) := by
    simpa only [he] using τ.extendDomain_apply_image e i
  exact (hh (j i)).trans (congrArg Subtype.val hp)

/-- The normal closure contains a shift on an algebraically independent family. -/
private theorem exists_normal_shift_on_independent_family
    {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    (hK : ℵ₀ ≤ Algebra.trdeg k K) (g : K ≃ₐ[k] K)
    (move : ∀ D : IntermediateField k K, IsAlgClosed D →
      ℵ₀ ≤ Algebra.trdeg D K → ∃ a : K, AlgebraicIndependent D ![a, g a]) :
    ∃ (b : ℤ × ℕ → K) (s : K ≃ₐ[k] K),
      AlgebraicIndependent k (fun i : (ℤ × ℕ) × Fin 2 => ![b i.1, g (b i.1)] i.2) ∧
      s ∈ Subgroup.normalClosure ({g} : Set (K ≃ₐ[k] K)) ∧
      ∀ i : ℤ × ℕ, s (b i) = b (i.1 + 1, i.2) := by
  classical
  obtain ⟨a, ha⟩ := exists_independent_moved_pairs hK g move
  let e : ℤ × ℕ ≃ ℕ :=
    (Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 _).trans Cardinal.mk_nat.symm)).some
  let b := a ∘ e
  let x (i : (ℤ × ℕ) × Fin 2) : K := ![b i.1, g (b i.1)] i.2
  have hx : AlgebraicIndependent k x :=
    ha.comp (e.prodCongr (Equiv.refl (Fin 2))) (Equiv.injective _)
  let τ : Equiv.Perm (ℤ × ℕ) := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℕ)
  let z : (ℤ × ℕ) ≃ {i : (ℤ × ℕ) × Fin 2 | i.2 = 0} :=
    { toFun := fun i => ⟨(i, 0), rfl⟩
      invFun := fun i => i.1.1
      left_inv := fun _ => rfl
      right_inv := fun i => Subtype.ext (Prod.ext rfl i.2.symm) }
  let p := τ.extendDomain z
  obtain ⟨h, hh⟩ := extend_independent_permutation hx p
  have hzero (i : ℤ × ℕ) : h (b i) = b (τ i) := by
    have hp : p (i, 0) = (τ i, 0) := τ.extendDomain_apply_image z i
    simpa only [hp, x, Matrix.cons_val_zero] using hh (i, 0)
  have hone (i : ℤ × ℕ) : h (g (b i)) = g (b i) := by
    have hp : p (i, 1) = (i, 1) :=
      τ.extendDomain_apply_not_subtype z (by decide : (1 : Fin 2) ≠ 0)
    simpa only [hp, x, Matrix.cons_val_one, Matrix.cons_val_zero] using hh (i, 1)
  let N := Subgroup.normalClosure ({g} : Set (K ≃ₐ[k] K))
  have hg : g ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton g)
  let s := h * g⁻¹ * h⁻¹ * g
  refine ⟨b, s, hx, N.mul_mem (Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hg) h) hg, ?_⟩
  intro i
  change h (g.symm (h.symm (g (b i)))) = b (τ i)
  have hfix : h.symm (g (b i)) = g (b i) := h.symm_apply_eq.mpr (hone i).symm
  rw [hfix, g.symm_apply_apply, hzero]

private theorem isAlgebraic_map_of_commutes
    {R S K : Type} [Field R] [Field S] [Field K] [Algebra R K] [Algebra S K]
    (e : R ≃+* S) (s : K ≃+* K)
    (commute : ∀ y, s (algebraMap R K y) = algebraMap S K (e y))
    {x : K} (hx : IsAlgebraic R x) : IsAlgebraic S (s x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hcomp : (algebraMap S K).comp e.toRingHom =
      s.toRingHom.comp (algebraMap R K) := RingHom.ext fun y => (commute y).symm
  refine ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  change p.eval₂ (s.toRingHom.comp (algebraMap R K)) (s.toRingHom x) = 0
  rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpx, map_zero]

section Filtration
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

private abbrev IF := IntermediateField k K

private def closedHull (A : IF (k := k) (K := K)) : IntermediateField k K :=
  (algebraicClosure A K).restrictScalars k

private theorem le_closedHull (A : IF (k := k) (K := K)) : A ≤ closedHull A :=
  fun x hx => mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : A))

private theorem closedHull_closed (A : IF (k := k) (K := K)) : IsAlgClosed (closedHull A) :=
  (IsAlgClosure.isAlgClosed A : IsAlgClosed (algebraicClosure A K))

private theorem alg_mono {A B : IF (k := k) (K := K)} (h : A ≤ B) {x : K}
    (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  exact hx.tower_top B

private theorem closedHull_le {A B : IF (k := k) (K := K)} (h : A ≤ B)
    (hc : IsAlgClosed B) : closedHull A ≤ B := by
  intro x hx
  have hx' := mem_algebraicClosure_iff.mpr (alg_mono h (mem_algebraicClosure_iff.mp hx))
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff B K).mpr hc] at hx'
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hx'
  exact z.2

private theorem closedHull_mono {A B : IF (k := k) (K := K)} (h : A ≤ B) :
    closedHull A ≤ closedHull B :=
  closedHull_le (h.trans (le_closedHull B)) (closedHull_closed B)

private theorem mem_shift (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) (x : K) :
    x ∈ A.map s.toAlgHom ↔ s.symm x ∈ A := by
  change (∃ y ∈ A, s y = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa
  · intro h
    exact ⟨s.symm x, h, s.apply_symm_apply x⟩

private theorem alg_shift (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) (x : K) :
    IsAlgebraic A x ↔ IsAlgebraic (A.map s.toAlgHom) (s x) := by
  let e := A.equivMap s.toAlgHom
  constructor
  · exact isAlgebraic_map_of_commutes e.toRingEquiv s.toRingEquiv (fun _ => rfl)
  · intro h
    have he (y : A.map s.toAlgHom) :
        s.symm (algebraMap _ K y) = algebraMap A K (e.symm y) := by
      apply s.injective
      rw [s.apply_symm_apply]
      exact (congrArg Subtype.val (e.apply_symm_apply y)).symm
    simpa using isAlgebraic_map_of_commutes e.symm.toRingEquiv s.symm.toRingEquiv he h

private theorem map_hull (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) :
    (closedHull A).map s.toAlgHom = closedHull (A.map s.toAlgHom) := by
  ext x
  rw [mem_shift]
  rw [show s.symm x ∈ closedHull A ↔ _ from mem_algebraicClosure_iff,
    show x ∈ closedHull (A.map s.toAlgHom) ↔ _ from mem_algebraicClosure_iff]
  simpa using alg_shift s A (s.symm x)

private theorem mem_chain {C : ℕ → IF (k := k) (K := K)} (h : Monotone C) {x : K} :
    x ∈ (⨆ n, C n) ↔ ∃ n, x ∈ C n := by
  change x ∈ ((⨆ n, C n : IntermediateField k K) : Set K) ↔ _
  rw [IntermediateField.coe_iSup_of_directed
    (fun i j => ⟨max i j, h (le_max_left _ _), h (le_max_right _ _)⟩)]
  exact Set.mem_iUnion

private theorem alg_chain {C : ℕ → IF (k := k) (K := K)} (h : Monotone C) {x : K} :
    IsAlgebraic (⨆ n, C n : IntermediateField k K) x → ∃ n, IsAlgebraic (C n) x := by
  classical
  let J := ⨆ n, C n
  rintro ⟨p, hp, hpx⟩
  have coeffLevel (i : ℕ) : ∃ n, (p.coeff i : K) ∈ C n :=
    (mem_chain h).mp (p.coeff i).property
  let n := p.support.sup (fun i => (coeffLevel i).choose)
  let hincl : C n →ₐ[k] J := IntermediateField.inclusion (le_iSup C n)
  have hrange : p ∈ (Polynomial.mapRingHom hincl.toRingHom).range := by
    rw [Polynomial.mem_map_range]
    intro i
    by_cases hi : i ∈ p.support
    · exact ⟨⟨_, h (Finset.le_sup (f := fun i => (coeffLevel i).choose) hi)
        (coeffLevel i).choose_spec⟩, Subtype.ext rfl⟩
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := hrange
  refine ⟨n, q, fun he => hp (hq ▸ he ▸ map_zero _), ?_⟩
  rw [← hq] at hpx
  change (Polynomial.aeval x) (q.map hincl.toRingHom) = 0 at hpx
  have hcomp : (algebraMap J K).comp hincl.toRingHom = algebraMap (C n) K := rfl
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] using hpx

private theorem hull_chain {C : ℕ → IF (k := k) (K := K)} (h : Monotone C)
    (hc : ∀ n, IsAlgClosed (C n)) : IsAlgClosed (⨆ n, C n : IntermediateField k K) := by
  rw [← IsAlgClosed.algebraicClosure_eq_bot_iff _ K]
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨n, hn⟩ := alg_chain h (mem_algebraicClosure_iff.mp hx)
  have hm := (closedHull_le (le_refl (C n)) (hc n))
    (show x ∈ closedHull (C n) from mem_algebraicClosure_iff.mpr hn)
  exact IntermediateField.mem_bot.mpr ⟨⟨x, le_iSup C n hm⟩, rfl⟩

private theorem sup_chain {C : ℕ → IF (k := k) (K := K)} (D : IntermediateField k K) :
    (⨆ n, C n) ⊔ D = ⨆ n, C n ⊔ D := by
  apply le_antisymm
  · exact sup_le (iSup_le fun n => le_iSup_of_le n le_sup_left)
      (le_iSup_of_le 0 le_sup_right)
  · exact iSup_le fun n => sup_le_sup_right (le_iSup C n) D

private theorem mem_closedHull_of_alg {A : IF (k := k) (K := K)} {x : K} :
    IsAlgebraic A x → x ∈ closedHull A := mem_algebraicClosure_iff.mpr

private theorem independent_shift {ι : Type} (s : K ≃ₐ[k] K)
    (A : IF (k := k) (K := K)) (w : ι → K) :
    AlgebraicIndependent A w ↔
      AlgebraicIndependent (A.map s.toAlgHom) (s ∘ w) := by
  symm
  exact algebraicIndependent_ringHom_iff_of_comp_eq
    (A.equivMap s.toAlgHom).toRingEquiv s.toRingEquiv s.injective rfl

private theorem independent_mono {ι : Type} {A B : IF (k := k) (K := K)}
    (h : A ≤ B) {w : ι → K} (hw : AlgebraicIndependent B w) :
    AlgebraicIndependent A w := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  exact
    hw.restrictScalars (IntermediateField.inclusion h).injective

private theorem independent_hull {ι : Type} {A : IF (k := k) (K := K)} {w : ι → K}
    (hw : AlgebraicIndependent A w) : AlgebraicIndependent (closedHull A) w :=
  hw.algebraicClosure

private theorem independent_of_chain {ι : Type} {C : ℕ → IF (k := k) (K := K)}
    (h : Monotone C) {w : ι → K} (hw : ∀ n, AlgebraicIndependent (C n) w) :
    AlgebraicIndependent (⨆ n, C n : IntermediateField k K) w := by
  rw [algebraicIndependent_iff]
  intro p hp
  let J := ⨆ n, C n
  have coeffLevel (d : ι →₀ ℕ) : ∃ n, ((MvPolynomial.coeff d p : J) : K) ∈ C n :=
    (mem_chain h).mp (p.coeff d).property
  let n := p.support.sup (fun d => (coeffLevel d).choose)
  let hincl : C n →ₐ[k] J := IntermediateField.inclusion (le_iSup C n)
  have hrange : p ∈ (MvPolynomial.map hincl.toRingHom).range := by
    change p ∈ Set.range (MvPolynomial.map hincl.toRingHom)
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc

    exact ⟨⟨_, h (Finset.le_sup (f := fun d => (coeffLevel d).choose) hd)
        (coeffLevel d).choose_spec⟩, Subtype.ext rfl⟩
  obtain ⟨q, hqmap⟩ := hrange
  have hqmap' : MvPolynomial.map hincl.toRingHom q = p := hqmap
  rw [← hqmap'] at hp
  have hq : MvPolynomial.aeval w q = 0 := by
    change MvPolynomial.eval₂ (algebraMap J K) w (MvPolynomial.map hincl.toRingHom q) = 0 at hp
    rw [MvPolynomial.eval₂_map] at hp
    exact hp
  rw [← hqmap', algebraicIndependent_iff.mp (hw n) q hq, map_zero]

private def translate (s : K ≃ₐ[k] K) (n : ℤ) (A : IF (k := k) (K := K)) :=
  A.map (s ^ n).toAlgHom

private theorem translate_add (s : K ≃ₐ[k] K) (n m : ℤ) (A : IF (k := k) (K := K)) :
    translate s (n + m) A = translate s n (translate s m A) := by
  rw [translate, zpow_add, translate, translate, IntermediateField.map_map]
  rfl

private theorem translate_zero (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) :
    translate s 0 A = A := by
  rw [translate, zpow_zero]
  exact IntermediateField.map_id A

private theorem translate_one (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) :
    translate s 1 A = A.map s.toAlgHom := by simp [translate]

private theorem translate_mono (s : K ≃ₐ[k] K) (n : ℤ) :
    Monotone (translate (k := k) s n) :=
  fun _ _ h => IntermediateField.map_mono _ h

private theorem forward_mono (s : K ≃ₐ[k] K) {A : IF (k := k) (K := K)}
    (h : A ≤ translate s 1 A) : Monotone (fun n : ℕ => translate s (n : ℤ) A) := by
  apply monotone_nat_of_le_succ
  intro n
  simpa only [Nat.cast_succ, translate_add] using translate_mono s (n : ℤ) h

private theorem translate_adj (s : K ≃ₐ[k] K) (n : ℤ)
    {A B : IF (k := k) (K := K)} :
    translate s n A ≤ B ↔ A ≤ translate s (-n) B := by
  constructor <;> intro h
  · simpa only [← translate_add, neg_add_cancel, translate_zero] using
      translate_mono s (-n) h
  · simpa only [← translate_add, add_neg_cancel, translate_zero] using
      translate_mono s n h

private theorem translate_hull (s : K ≃ₐ[k] K) (n : ℤ) (A : IF (k := k) (K := K)) :
    translate s n (closedHull A) = closedHull (translate s n A) :=
  map_hull (s ^ n) A

private theorem independent_sup {ι ι' : Type} {A B : IF (k := k) (K := K)}
    (h : A ≤ B) {w : ι → K} {t : ι' → K}
    (hw : AlgebraicIndependent A w) (hm : range w ⊆ (B : Set K))
    (ht : AlgebraicIndependent B t) :
    AlgebraicIndependent (A ⊔ IntermediateField.adjoin k (range t) : IntermediateField k K) w := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  have hi := hw.sumElim_of_tower (S := B)
    (fun x hx => ⟨⟨x, hm hx⟩, rfl⟩) ht
  have hj : AlgebraicIndependent A (Sum.elim w t) := by
    convert
      hi.comp (Equiv.sumComm ι ι') (Equiv.injective _) using 1
    funext i; cases i <;> rfl
  have hk := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp hj).2
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup]
  exact hk

private theorem orbit_relation {C : IF (k := k) (K := K)} {z : ℕ → K}
    (h : ¬ AlgebraicIndependent C z) :
    ∃ d : ℕ, IsAlgebraic (C ⊔ IntermediateField.adjoin k (z '' Iio d) :
      IntermediateField k K) (z d) := by
  classical
  by_contra! hh
  have hi (d : ℕ) : AlgebraicIndepOn C z (Iio d) := by
    induction d with
    | zero =>
      simpa using (algebraicIndependent_empty_iff C K).mpr (algebraMap C K).injective
    | succ d ih =>
      have he : Iio (d + 1) = insert d (Iio d) := by ext j; simp
      rw [he]
      apply ih.insert
      apply IntermediateField.transcendental_adjoin_iff.mp
      have hd := hh d
      rw [← IntermediateField.restrictScalars_adjoin_eq_sup] at hd
      exact hd
  apply h
  apply algebraicIndependent_of_finite_type
  intro S hS
  obtain ⟨d, hd⟩ := hS.bddAbove
  exact (hi (d + 1)).comp (Set.inclusion (fun j hj => Nat.lt_succ_of_le (hd hj)))
    (Set.inclusion_injective _)

private theorem backward_stable (s : K ≃ₐ[k] K) {A : IF (k := k) (K := K)}
    (h : A ≤ translate s 1 A) (n : ℕ) : translate s (-(n : ℤ)) A ≤ A := by
  apply (translate_adj s (-(n : ℤ))).mpr
  rw [neg_neg]
  simpa only [Nat.cast_zero, translate_zero] using forward_mono s h (Nat.zero_le n)

private theorem translate_sup (s : K ≃ₐ[k] K) (n : ℤ) (A B : IF (k := k) (K := K)) :
    translate s n (A ⊔ B) = translate s n A ⊔ translate s n B :=
  IntermediateField.map_sup _ _ _

private theorem translate_adjoin (s : K ≃ₐ[k] K) (n : ℤ) (T : Set K) :
    translate s n (IntermediateField.adjoin k T) =
      IntermediateField.adjoin k ((s ^ n) '' T) :=
  IntermediateField.adjoin_map _ _ _

private theorem orbit_add (s : K ≃ₐ[k] K) (x : K) (i j : ℕ) :
    (s ^ (-(i : ℤ))) ((s ^ (-(j : ℤ))) x) = (s ^ (-((i + j : ℕ) : ℤ))) x := by
  rw [← AlgEquiv.mul_apply, ← zpow_add]
  congr 2
  push_cast
  omega

private theorem shift_alg (s : K ≃ₐ[k] K) (n : ℤ) {A : IF (k := k) (K := K)} {x : K}
    (h : IsAlgebraic A x) : IsAlgebraic (translate s n A) ((s ^ n) x) :=
  (alg_shift (s ^ n) A x).mp h

private theorem orbit_recurrence (s : K ≃ₐ[k] K) (x : K)
    {A : IF (k := k) (K := K)} (ha : A ≤ translate s 1 A) (d : ℕ)
    (h : IsAlgebraic (A ⊔ IntermediateField.adjoin k
      ((fun i : ℕ => (s ^ (-(i : ℤ))) x) '' Iio d) : IntermediateField k K)
      ((s ^ (-(d : ℤ))) x)) :
    range (fun i : ℕ => (s ^ (-(i : ℤ))) x) ⊆
      (closedHull (A ⊔ IntermediateField.adjoin k
        ((fun i : ℕ => (s ^ (-(i : ℤ))) x) '' Iio d)) : Set K) := by
  let z (i : ℕ) := (s ^ (-(i : ℤ))) x
  let B := closedHull (A ⊔ IntermediateField.adjoin k (z '' Iio d))
  rintro _ ⟨i, rfl⟩
  change z i ∈ B
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < d
    · have hgen : IntermediateField.adjoin k (z '' Iio d) ≤
          A ⊔ IntermediateField.adjoin k (z '' Iio d) := le_sup_right
      exact le_closedHull _ (hgen (IntermediateField.mem_adjoin_of_mem _ ⟨i, hi, rfl⟩))
    · let j := i - d
      have hj : j + d = i := by dsimp [j]; omega
      have ht := shift_alg s (-(j : ℤ)) h
      rw [translate_sup, translate_adjoin, orbit_add, hj] at ht
      apply (closedHull_le (B := B) ?_ (closedHull_closed _)) (mem_closedHull_of_alg ht)
      refine sup_le ((backward_stable s ha j).trans (le_sup_left.trans (le_closedHull _))) ?_
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      rw [orbit_add]
      exact ih (j + l) (by change l < d at hl; omega)

private theorem translate_cancel (s : K ≃ₐ[k] K) (n : ℤ) (A : IF (k := k) (K := K)) :
    translate s n (translate s (-n) A) = A := by
  rw [← translate_add, add_neg_cancel, translate_zero]

private theorem translate_subset_of_stable (s : K ≃ₐ[k] K) (n : ℤ)
    {A B : IF (k := k) (K := K)} (ha : A ≤ translate s 1 A)
    (hb : B ≤ translate s 1 B) :
    closedHull (A ⊔ translate s n B) ≤
      translate s 1 (closedHull (A ⊔ translate s n B)) := by
  rw [translate_hull, translate_sup]
  apply closedHull_mono (sup_le_sup ha ?_)
  rw [← translate_add, add_comm, translate_add]
  exact translate_mono s n hb

private theorem orbit_field_stable (s : K ≃ₐ[k] K) (x : K) :
    let Q := IntermediateField.adjoin k (range fun i : ℕ => (s ^ (-(i : ℤ))) x)
    Q ≤ translate s 1 Q := by
  dsimp
  apply (translate_adj s (-1)).mp
  rw [translate_adjoin]
  apply IntermediateField.adjoin.mono
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  refine ⟨1 + i, ?_⟩
  simpa using (orbit_add s x 1 i).symm

private theorem orbit_field_contains (s : K ≃ₐ[k] K) (x : K) (m : ℕ) :
    x ∈ translate s (m : ℤ) (IntermediateField.adjoin k
      (range fun i : ℕ => (s ^ (-(i : ℤ))) ((s ^ (-(m : ℤ))) x))) := by
  apply (mem_shift _ _ _).mpr
  have hh : (s ^ (m : ℤ)).symm = s ^ (-(m : ℤ)) := by
    rw [zpow_neg]
    rfl
  rw [hh]
  exact IntermediateField.mem_adjoin_of_mem _ ⟨0, by simp⟩

/-- Algebraic relations of a finite set over a directed union descend to one stage. -/
private theorem finite_basis_at_stage {C : ℕ → IF (k := k) (K := K)}
    (h : Monotone C) {S : Set K} (hs : S.Finite) :
    ∃ (T : Set K) (n : ℕ),
      AlgebraicIndependent (⨆ i, C i : IntermediateField k K) (fun t : T => (t : K)) ∧
      S ⊆ (closedHull (C n ⊔ IntermediateField.adjoin k T) : Set K) := by
  classical
  let U := ⨆ i, C i
  obtain ⟨T, hT⟩ := (AlgebraicIndependent.matroid U K).exists_isBasis S
  obtain ⟨hTi, -, hTa⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hT
  let D := IntermediateField.adjoin k T
  have loc (a : S) : ∃ n, IsAlgebraic (C n ⊔ D : IntermediateField k K) (a : K) := by
    apply alg_chain (fun _ _ hnm => sup_le_sup_right (h hnm) D)
    rw [← sup_chain]
    change IsAlgebraic (U ⊔ D : IntermediateField k K) (a : K)
    rw [show U ⊔ D = (IntermediateField.adjoin U T).restrictScalars k from
      by rw [IntermediateField.restrictScalars_adjoin_eq_sup]]
    change IsAlgebraic (IntermediateField.adjoin U T) (a : K)
    exact IntermediateField.isAlgebraic_adjoin_iff.mpr (hTa a a.2)
  letI := hs.fintype
  let n := (Finset.univ : Finset S).sup (fun a => (loc a).choose)
  refine ⟨T, n, hTi, fun a ha => ?_⟩
  let p : S := ⟨a, ha⟩
  have hn : (loc p).choose ≤ n := Finset.le_sup (f := fun a => (loc a).choose) (Finset.mem_univ p)
  exact mem_closedHull_of_alg (alg_mono (sup_le_sup_right (h hn) D) (loc p).choose_spec)

set_option maxHeartbeats 1600000 in
/-- A backward orbit can be adjoined after a finite delay while preserving the
independent family at the next level. -/

private theorem extend_shift_base (s : K ≃ₐ[k] K) {A : IF (k := k) (K := K)}
    (ha : A ≤ translate s 1 A) {w : ℕ → K} (hw : AlgebraicIndependent A w)
    (hm : range w ⊆ (translate s 1 A : Set K)) (x : K) :
    ∃ B : IntermediateField k K, A ≤ B ∧ B ≤ translate s 1 B ∧ IsAlgClosed B ∧
      AlgebraicIndependent B w ∧ ∃ n : ℕ, x ∈ translate s (n : ℤ) B := by
  classical
  let C (n : ℕ) := translate s (n : ℤ) A
  let U := ⨆ n, C n
  have hc : Monotone C := forward_mono s ha
  have finish (Q : IntermediateField k K) (hq : Q ≤ translate s 1 Q) (m n : ℕ)
      (hx : x ∈ translate s (m : ℤ) Q)
      {ι : Type} (t : ι → K) (ht : AlgebraicIndependent U t)
      (hQ : Q ≤ closedHull (C n ⊔ IntermediateField.adjoin k (range t))) :
      ∃ B : IntermediateField k K, A ≤ B ∧ B ≤ translate s 1 B ∧ IsAlgClosed B ∧
        AlgebraicIndependent B w ∧ ∃ n : ℕ, x ∈ translate s (n : ℤ) B := by
    let B := closedHull (A ⊔ translate s (-(n : ℤ)) Q)
    have hB : translate s (n : ℤ) B = closedHull (C n ⊔ Q) := by
      rw [translate_hull, translate_sup, translate_cancel]
    have hle : translate s (n : ℤ) B ≤
        closedHull (C n ⊔ IntermediateField.adjoin k (range t)) := by
      rw [hB]
      exact closedHull_le (sup_le (le_sup_left.trans (le_closedHull _)) hQ) (closedHull_closed _)
    have hwm : range ((s ^ (n : ℤ)) ∘ w) ⊆ (U : Set K) := by
      rintro _ ⟨j, rfl⟩
      apply le_iSup C (n + 1)
      change _ ∈ translate s ((n + 1 : ℕ) : ℤ) A
      rw [Nat.cast_succ, translate_add]
      exact ⟨w j, hm ⟨j, rfl⟩, rfl⟩
    have hwi : AlgebraicIndependent (C n) ((s ^ (n : ℤ)) ∘ w) :=
      (independent_shift _ _ _).mp hw
    refine ⟨B, le_sup_left.trans (le_closedHull _),
      translate_subset_of_stable s _ ha hq, closedHull_closed _, ?_, ?_⟩
    · exact (independent_shift (s ^ (n : ℤ)) B w).mpr
        (independent_mono hle (independent_hull (independent_sup (le_iSup C n) hwi hwm ht)))
    · refine ⟨m + n, ?_⟩
      rw [Nat.cast_add, translate_add, hB]
      exact translate_mono s _ (le_sup_right.trans (le_closedHull _)) hx
  let z (i : ℕ) := (s ^ (-(i : ℤ))) x
  by_cases hi : AlgebraicIndependent U z
  · let Q := IntermediateField.adjoin k (range z)
    exact finish Q (orbit_field_stable s x) 0 0
      (by rw [Nat.cast_zero, translate_zero]; exact IntermediateField.mem_adjoin_of_mem _ ⟨0, by change (s ^ (-(0 : ℤ))) x = x; rw [neg_zero, zpow_zero]; rfl⟩)
      z hi (le_sup_right.trans (le_closedHull _))
  · obtain ⟨d, hd⟩ := orbit_relation hi
    rw [sup_chain] at hd
    obtain ⟨m, hm⟩ := alg_chain (fun _ _ h => sup_le_sup_right (hc h) _) hd
    let y := (s ^ (-(m : ℤ))) x
    let v (i : ℕ) := (s ^ (-(i : ℤ))) y
    have hmr := shift_alg s (-(m : ℤ)) hm
    dsimp only [C] at hmr
    rw [translate_sup, translate_adjoin, ← translate_add, neg_add_cancel, translate_zero] at hmr
    have heq : (s ^ (-(m : ℤ))) '' (z '' Iio d) = v '' Iio d := by
      rw [Set.image_image]
      congr 1
      funext i
      dsimp [z, v, y]
      rw [orbit_add, orbit_add, Nat.add_comm m i]
    rw [heq] at hmr
    have hre : IsAlgebraic (A ⊔ IntermediateField.adjoin k (v '' Iio d) :
        IntermediateField k K) (v d) := by
      convert hmr using 1
      dsimp [v, y, z]
      rw [orbit_add, orbit_add, Nat.add_comm m d]
    obtain ⟨T, n, hTi, hn⟩ := finite_basis_at_stage hc ((Set.finite_Iio d).image v)
    let Q := IntermediateField.adjoin k (range v)
    refine finish Q (orbit_field_stable s y) m n (orbit_field_contains s x m)
      (fun a : T => (a : K)) hTi ?_
    rw [Subtype.range_coe]
    apply IntermediateField.adjoin_le_iff.mpr
    apply (orbit_recurrence s y ha d hre).trans
    apply closedHull_le _ (closedHull_closed _)
    have hAn : A ≤ C n := by
      simpa only [C, Nat.cast_zero, translate_zero] using hc (Nat.zero_le n)
    refine sup_le (hAn.trans (le_sup_left.trans (le_closedHull _))) ?_
    exact IntermediateField.adjoin_le_iff.mpr hn

set_option maxHeartbeats 1000000 in
/-- A shift in the normal closure with an exhausting sequence of algebraically closed
fields and countably infinite transcendence degree at each step. -/
theorem exists_normal_exhausting_shift_with_trdeg
    {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
    (hK : Algebra.trdeg k K = ℵ₀)
    (g : K ≃ₐ[k] K)
    (move : ∀ D : IntermediateField k K, IsAlgClosed D →
      ℵ₀ ≤ Algebra.trdeg D K → ∃ a : K, AlgebraicIndependent D ![a, g a]) :
    ∃ (F : ℕ → IntermediateField k K) (hF : Monotone F) (s : K ≃ₐ[k] K),
      (∀ n, IsAlgClosed (F n)) ∧
      (∀ x : K, ∃ n, x ∈ F n) ∧
      s ∈ Subgroup.normalClosure ({g} : Set (K ≃ₐ[k] K)) ∧
      (∀ n x, x ∈ F (n + 1) ↔ s.symm x ∈ F n) ∧
      Algebra.trdeg k (F 0) = ℵ₀ ∧
      (∀ n, letI := (IntermediateField.inclusion (hF (Nat.le_succ n))).toRingHom.toAlgebra
        Algebra.trdeg (F n) (F (n + 1)) = ℵ₀) := by
  classical
  obtain ⟨b, s, hb', hs, hbs⟩ := exists_normal_shift_on_independent_family hK.ge g move
  have hb : AlgebraicIndependent k b := by
    simpa only [Function.comp_def, Matrix.cons_val_zero] using
      hb'.comp (fun i => (i, (0 : Fin 2))) (fun _ _ h => congrArg Prod.fst h)
  let L : Set (ℤ × ℕ) := {i | i.1 ≤ 0}
  let E := IntermediateField.adjoin k (b '' L)
  let A := closedHull E
  let w (j : ℕ) := b (1, j)
  have hA : A ≤ translate s 1 A := by
    rw [translate_hull, translate_one]
    apply closedHull_mono
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨⟨i, j⟩, hi, rfl⟩
    refine ⟨b (i - 1, j), ⟨(i - 1, j), ?_, rfl⟩, ?_⟩
    · change i ≤ 0 at hi
      change i - 1 ≤ 0
      omega
    · simpa using hbs (i - 1, j)
  have hw : AlgebraicIndependent A w := by
    apply independent_hull
    apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
    let M : Set (ℤ × ℕ) := {i | i.1 = 1}
    have hLM : Disjoint L M := by
      rw [Set.disjoint_left]
      intro i hi hj
      change i.1 ≤ 0 at hi
      change i.1 = 1 at hj
      omega
    let f (j : ℕ) : M := ⟨(1, j), rfl⟩
    exact (hb.adjoin_of_disjoint hLM).comp f (fun _ _ h => congrArg (Prod.snd ∘ Subtype.val) h)
  have hwmem : range w ⊆ (translate s 1 A : Set K) := by
    rintro _ ⟨j, rfl⟩
    rw [translate_one]
    exact ⟨b (0, j), le_closedHull _ (IntermediateField.mem_adjoin_of_mem _
      ⟨(0, j), show (0 : ℤ) ≤ 0 from le_rfl, rfl⟩), hbs (0, j)⟩
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis k K
  let e : ℕ ≃ T := (Cardinal.eq.mp (Cardinal.mk_nat.trans (hT.cardinalMk_eq_trdeg.trans hK).symm)).some
  let a (i : ℕ) : K := e i
  have ha : IsTranscendenceBasis k a := hT.comp_equiv e
  let P (D : IntermediateField k K) :=
    A ≤ D ∧ D ≤ translate s 1 D ∧ IsAlgClosed D ∧ AlgebraicIndependent D w
  have next (i : ℕ) (D : {D // P D}) :
      ∃ B : {D // P D}, D.val ≤ B.val ∧ ∃ n : ℕ, a i ∈ translate s (n : ℤ) B.val := by
    obtain ⟨B, hDB, hsB, hcB, hiB, hmB⟩ := extend_shift_base s D.2.2.1 D.2.2.2.2
      (hwmem.trans (show (translate s 1 A : Set K) ⊆ translate s 1 D.val from
        translate_mono s 1 D.2.1)) (a i)
    exact ⟨⟨B, D.2.1.trans hDB, hsB, hcB, hiB⟩, hDB, hmB⟩
  let stages : ℕ → {D // P D} := Nat.rec ⟨A, le_rfl, hA, closedHull_closed _, hw⟩
    (fun i D => (next i D).choose)
  let D (i : ℕ) := (stages i).val
  have HD : Monotone D :=
    monotone_nat_of_le_succ (fun i => (next i (stages i)).choose_spec.1)
  let J := ⨆ i, D i
  have A_le_J : A ≤ J := le_iSup D 0
  have hJ : J ≤ translate s 1 J := iSup_le fun i =>
    (stages i).2.2.1.trans (translate_mono s 1 (le_iSup D i))
  have hJclosed : IsAlgClosed J := hull_chain HD (fun i => (stages i).2.2.2.1)
  have hJw : AlgebraicIndependent J w := independent_of_chain HD (fun i => (stages i).2.2.2.2)
  let F (n : ℕ) := translate s (n : ℤ) J
  have hF : Monotone F := forward_mono s hJ
  have hFc (n : ℕ) : IsAlgClosed (F n) := by
    have he : closedHull J = J := le_antisymm (closedHull_le le_rfl hJclosed) (le_closedHull _)
    change IsAlgClosed (translate s (n : ℤ) J)
    rw [← he, translate_hull]
    exact closedHull_closed _
  have hCover (x : K) : ∃ n, x ∈ F n := by
    let U := ⨆ n, F n
    have hu : IntermediateField.adjoin k (range a) ≤ U := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨n, hn⟩ := (next i (stages i)).choose_spec.2
      exact (le_iSup F n) (translate_mono s (n : ℤ) (le_iSup D (i + 1)) hn)
    have haa : Algebra.IsAlgebraic (IntermediateField.adjoin k (range a)) K := ha.isAlgebraic_field
    have hx : IsAlgebraic U x := alg_mono hu (Algebra.IsAlgebraic.isAlgebraic x :
      IsAlgebraic (IntermediateField.adjoin k (range a)) x)
    have hxU : x ∈ U := closedHull_le le_rfl (hull_chain hF hFc) (mem_closedHull_of_alg hx)
    exact (mem_chain hF).mp hxU
  refine ⟨F, hF, s, hFc, hCover, hs, ?_, ?_, ?_⟩
  · intro n x
    show x ∈ translate s ((n + 1 : ℕ) : ℤ) J ↔ _
    rw [Nat.cast_succ, add_comm, translate_add, translate_one, mem_shift]
  · have initial : Algebra.trdeg k J = ℵ₀ := by
      apply le_antisymm
      · exact (self_le_add_right _ _).trans ((trdeg_add_eq (A := K) k J).trans hK).le
      · let u (j : ℕ) : J := ⟨b (0, j), A_le_J (le_closedHull _
          (IntermediateField.mem_adjoin_of_mem _ ⟨(0, j), show (0 : ℤ) ≤ 0 from le_rfl, rfl⟩))⟩
        have hi : AlgebraicIndependent k (J.val ∘ u) :=
          hb.comp (fun j => (0, j)) (fun _ _ h => congrArg Prod.snd h)
        simpa using (hi.of_comp J.val).cardinalMk_le_trdeg
    change Algebra.trdeg k (translate s 0 J) = ℵ₀
    rwa [translate_zero]
  · intro n
    letI := (IntermediateField.inclusion (hF (Nat.le_succ n))).toRingHom.toAlgebra
    letI : IsScalarTower k (F n) (F (n + 1)) := IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower (F n) (F (n + 1)) K := IsScalarTower.of_algebraMap_eq' rfl
    letI : FaithfulSMul (F n) (F (n + 1)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (F n) (F (n + 1))).injective
    letI : FaithfulSMul k (F (n + 1)) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (F (n + 1))).injective
    apply le_antisymm
    · have hn := trdeg_add_eq (A := F (n + 1)) k (F n)
      have hm := trdeg_add_eq (A := K) k (F (n + 1))
      exact (self_le_add_left _ _).trans (hn.le.trans
        ((self_le_add_right _ _).trans (hm.trans hK).le))
    · let u (j : ℕ) : F (n + 1) :=
        ⟨(s ^ (n : ℤ)) (w j), by
          show _ ∈ translate s ((n + 1 : ℕ) : ℤ) J
          rw [Nat.cast_succ, translate_add]
          exact ⟨w j, translate_mono s 1 A_le_J (hwmem ⟨j, rfl⟩), rfl⟩⟩
      have hi : AlgebraicIndependent (F n)
          ((IsScalarTower.toAlgHom (F n) (F (n + 1)) K) ∘ u) :=
        (independent_shift (s ^ (n : ℤ)) J w).mp hJw
      simpa using (hi.of_comp (IsScalarTower.toAlgHom (F n) (F (n + 1)) K)).cardinalMk_le_trdeg

end
end Filtration

end Shift

namespace Factor


open Set Cardinal

/-- A level bound transports along an automorphism identifying the two filtrations. -/
theorem level_bound_of_filtration_equiv
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (F G : ℕ → IntermediateField k K) (w c : K ≃ₐ[k] K)
    (hc : ∀ n x, c x ∈ G n ↔ x ∈ F n)
    (hfix : ∀ x ∈ G 0, w x = x)
    (hstep : ∀ n x, x ∈ G n → w.symm x ∈ G (n + 1)) :
    ∃ u : K ≃ₐ[k] K, (∀ x ∈ F 0, u x = x) ∧
      (∀ n x, x ∈ F n → u.symm x ∈ F (n + 1)) ∧
      w = c * u * c⁻¹ := by
  let u := c⁻¹ * w * c
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x hx
    change c.symm (w (c x)) = x
    rw [hfix _ ((hc 0 x).mpr hx), c.symm_apply_apply]
  · intro n x hx
    apply (hc (n + 1) (u.symm x)).mp
    change c (c.symm (w.symm (c x))) ∈ G (n + 1)
    rw [c.apply_symm_apply]
    exact hstep n _ ((hc n x).mpr hx)
  · simp [u, mul_assoc]

set_option maxHeartbeats 1000000 in
/-- Isomorphic base fields with equal relative transcendence degree have
isomorphic algebraically closed extensions, compatibly with the base map. -/
private theorem extend_ringEquiv
    {R S L T : Type} [Field R] [Field S] [Field L] [Field T]
    [Algebra R L] [Algebra S T] [IsAlgClosed L] [IsAlgClosed T]
    (e : R ≃+* S) (h : Algebra.trdeg R L = Algebra.trdeg S T) :
    ∃ g : L ≃+* T, ∀ r, g (algebraMap R L r) = algebraMap S T (e r) := by
  classical
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' R L
  obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' S T
  let i : ι ≃ κ := (Cardinal.eq.mp
    (hx.cardinalMk_eq_trdeg.trans (h.trans hy.cardinalMk_eq_trdeg.symm))).some
  let z := y ∘ i
  have hz : IsTranscendenceBasis S z := hy.comp_equiv i
  let X := IntermediateField.adjoin R (range x)
  let Z := IntermediateField.adjoin S (range z)
  let q : FractionRing (MvPolynomial ι R) ≃+* FractionRing (MvPolynomial ι S) :=
    IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv ι e)
  let p : X ≃+* Z :=
    hx.1.aevalEquivField.toRingEquiv.symm.trans (q.trans hz.1.aevalEquivField.toRingEquiv)
  have p_base (r : R) : p (algebraMap R X r) = algebraMap S Z (e r) := by
    let a := algebraMap R (FractionRing (MvPolynomial ι R)) r
    have ha := hx.1.aevalEquivField.commutes r
    change hx.1.aevalEquivField a = _ at ha
    rw [← ha]
    simp only [p, RingEquiv.trans_apply]
    have cancel := hx.1.aevalEquivField.toRingEquiv.symm_apply_apply a
    rw [show hx.1.aevalEquivField.toRingEquiv.symm (hx.1.aevalEquivField a) = a from cancel]
    have hq : q a = algebraMap S (FractionRing (MvPolynomial ι S)) (e r) := by
      change q (algebraMap (MvPolynomial ι R) _ (MvPolynomial.C r)) = _
      rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      rw [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.C_eq_algebraMap,
        IsScalarTower.algebraMap_apply S (MvPolynomial ι S) (FractionRing (MvPolynomial ι S))]
      rfl
    change hz.1.aevalEquivField (q a) = _
    rw [hq, AlgEquiv.commutes]
  have : Module.IsTorsionFree X L := .of_smul_eq_zero fun r a h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr => (algebraMap X L).injective (by simpa using hr)) id
  have : Module.IsTorsionFree Z T := .of_smul_eq_zero fun r a h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun hr => (algebraMap Z T).injective (by simpa using hr)) id
  have : IsAlgClosure X L := ⟨inferInstance, hx.isAlgebraic_field⟩
  have : IsAlgClosure Z T := ⟨inferInstance, hz.isAlgebraic_field⟩
  refine ⟨IsAlgClosure.equivOfEquiv L T p, fun r => ?_⟩
  change IsAlgClosure.equivOfEquiv L T p (algebraMap X L (algebraMap R X r)) =
    algebraMap Z T (algebraMap S Z (e r))
  rw [IsAlgClosure.equivOfEquiv_algebraMap, p_base]

/-- Two exhausting filtrations with matching initial and relative transcendence
degrees admit compatible isomorphisms at all levels. -/
private theorem compatible_filtration_equivs
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (F G : ℕ → IntermediateField k K) (hF : Monotone F) (hG : Monotone G)
    (aF : ∀ n, IsAlgClosed (F n)) (aG : ∀ n, IsAlgClosed (G n))
    (h0 : Algebra.trdeg k (F 0) = Algebra.trdeg k (G 0))
    (hs : ∀ n,
      letI := (IntermediateField.inclusion (hF (Nat.le_succ n))).toRingHom.toAlgebra
      letI := (IntermediateField.inclusion (hG (Nat.le_succ n))).toRingHom.toAlgebra
      Algebra.trdeg (F n) (F (n + 1)) = Algebra.trdeg (G n) (G (n + 1))) :
    ∃ p : ∀ n, F n ≃ₐ[k] G n,
      ∀ n x, p (n + 1) (IntermediateField.inclusion (hF (Nat.le_succ n)) x) =
        IntermediateField.inclusion (hG (Nat.le_succ n)) (p n x) := by
  classical
  have initial : Nonempty (F 0 ≃ₐ[k] G 0) := by
    have := aF 0
    have := aG 0
    obtain ⟨e, he⟩ := extend_ringEquiv (RingEquiv.refl k) h0
    exact ⟨{ e with commutes' := he }⟩
  have step (n : ℕ) (e : F n ≃ₐ[k] G n) :
      ∃ g : F (n + 1) ≃ₐ[k] G (n + 1),
        ∀ x, g (IntermediateField.inclusion (hF (Nat.le_succ n)) x) =
          IntermediateField.inclusion (hG (Nat.le_succ n)) (e x) := by
    let i := IntermediateField.inclusion (hF (Nat.le_succ n))
    let j := IntermediateField.inclusion (hG (Nat.le_succ n))
    let := i.toRingHom.toAlgebra
    let := j.toRingHom.toAlgebra
    have := aF (n + 1)
    have := aG (n + 1)
    obtain ⟨g, hg⟩ := extend_ringEquiv e.toRingEquiv (hs n)
    refine ⟨{ g with commutes' := fun r => ?_ }, hg⟩
    change g (i (algebraMap k (F n) r)) = j (algebraMap k (G n) r)
    exact (hg (algebraMap k (F n) r)).trans (congrArg j (e.commutes r))
  let p : ∀ n, F n ≃ₐ[k] G n :=
    Nat.rec (Classical.choice initial) (fun n e => (step n e).choose)
  exact ⟨p, fun n => (step n (p n)).choose_spec⟩

private theorem glue_filtration_equivs
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (F G : ℕ → IntermediateField k K) (hF : Monotone F)
    (coverF : ∀ x : K, ∃ n, x ∈ F n) (coverG : ∀ x : K, ∃ n, x ∈ G n)
    (p : ∀ n, F n ≃ₐ[k] G n)
    (hp : ∀ n x, ((p (n + 1) (IntermediateField.inclusion (hF (Nat.le_succ n)) x)
      : G (n + 1)) : K) = p n x) :
    ∃ c : K ≃ₐ[k] K, ∀ n x, c x ∈ G n ↔ x ∈ F n := by
  classical
  have stable (n m : ℕ) (hnm : n ≤ m) (x : F n) :
      ((p m (IntermediateField.inclusion (hF hnm) x) : G m) : K) = p n x := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (hp m (IntermediateField.inclusion (hF hm) x)).trans ih
  let index (x : K) := (coverF x).choose
  have memIndex (x : K) : x ∈ F (index x) := (coverF x).choose_spec
  let t (x : K) : K := p (index x) ⟨x, memIndex x⟩
  have agrees (n : ℕ) (x : F n) : t x = p n x :=
    (stable _ _ (le_max_left (index (x : K)) n) ⟨x, memIndex x⟩).symm.trans
      (stable _ _ (le_max_right (index (x : K)) n) x)
  let hom : K →ₐ[k] K :=
    { toFun := t
      map_zero' := (agrees 0 0).trans (by simp)
      map_one' := (agrees 0 1).trans (by simp)
      map_add' := by
        intro x y
        let n := max (index x) (index y)
        let a : F n := ⟨x, hF (le_max_left _ _) (memIndex x)⟩
        let b : F n := ⟨y, hF (le_max_right _ _) (memIndex y)⟩
        exact (agrees n (a + b)).trans (by simp [← agrees]; rfl)
      map_mul' := by
        intro x y
        let n := max (index x) (index y)
        let a : F n := ⟨x, hF (le_max_left _ _) (memIndex x)⟩
        let b : F n := ⟨y, hF (le_max_right _ _) (memIndex y)⟩
        exact (agrees n (a * b)).trans (by simp [← agrees]; rfl)
      commutes' := fun r => (agrees 0 (algebraMap k (F 0) r)).trans (by simp) }
  have onto : Function.Surjective hom := by
    intro y
    obtain ⟨n, hy⟩ := coverG y
    let x := (p n).symm ⟨y, hy⟩
    exact ⟨x, (agrees n x).trans (congrArg Subtype.val ((p n).apply_symm_apply ⟨y, hy⟩))⟩
  let c := AlgEquiv.ofBijective hom ⟨hom.injective, onto⟩
  refine ⟨c, fun n x => ⟨?_, ?_⟩⟩
  · intro hx
    let y := (p n).symm ⟨c x, hx⟩
    have he : c y = c x :=
      (agrees n y).trans (congrArg Subtype.val ((p n).apply_symm_apply ⟨c x, hx⟩))
    exact c.injective he ▸ y.property
  · intro hx
    change t x ∈ G n
    rw [agrees n ⟨x, hx⟩]
    exact (p n ⟨x, hx⟩).property

/-- Matching transcendence degrees identify two exhausting algebraically
closed filtrations by an automorphism of the ambient field. -/
theorem filtration_equiv_of_trdeg
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (F G : ℕ → IntermediateField k K) (hF : Monotone F) (hG : Monotone G)
    (aF : ∀ n, IsAlgClosed (F n)) (aG : ∀ n, IsAlgClosed (G n))
    (coverF : ∀ x : K, ∃ n, x ∈ F n) (coverG : ∀ x : K, ∃ n, x ∈ G n)
    (h0 : Algebra.trdeg k (F 0) = Algebra.trdeg k (G 0))
    (hs : ∀ n,
      letI := (IntermediateField.inclusion (hF (Nat.le_succ n))).toRingHom.toAlgebra
      letI := (IntermediateField.inclusion (hG (Nat.le_succ n))).toRingHom.toAlgebra
      Algebra.trdeg (F n) (F (n + 1)) = Algebra.trdeg (G n) (G (n + 1))) :
    ∃ c : K ≃ₐ[k] K, ∀ n x, c x ∈ G n ↔ x ∈ F n := by
  obtain ⟨p, hp⟩ := compatible_filtration_equivs F G hF hG aF aG h0 hs
  exact glue_filtration_equivs F G hF coverF coverG p
    (fun n x => congrArg Subtype.val (hp n x))

/-- Direct reduction from two factors equipped with matching filtrations. -/
theorem factor_of_matching_filtrations
    {k K : Type} [Field k] [Field K] [Algebra k K]
    (F : ℕ → IntermediateField k K)
    (G : Bool → ℕ → IntermediateField k K)
    (w : Bool → K ≃ₐ[k] K)
    (c : Bool → K ≃ₐ[k] K)
    (hc : ∀ i n x, c i x ∈ G i n ↔ x ∈ F n)
    (hfix : ∀ i x, x ∈ G i 0 → w i x = x)
    (hstep : ∀ i n x, x ∈ G i n → (w i).symm x ∈ G i (n + 1)) :
    ∃ u v : K ≃ₐ[k] K,
      (∀ x ∈ F 0, u x = x) ∧
      (∀ n x, x ∈ F n → u.symm x ∈ F (n + 1)) ∧
      (∀ x ∈ F 0, v x = x) ∧
      (∀ n x, x ∈ F n → v.symm x ∈ F (n + 1)) ∧
      w false * w true =
        (c false * u * (c false)⁻¹) * (c true * v * (c true)⁻¹) := by
  obtain ⟨u, hu0, hu, eu⟩ :=
    level_bound_of_filtration_equiv F (G false) (w false) (c false) (hc false)
      (hfix false) (hstep false)
  obtain ⟨v, hv0, hv, ev⟩ :=
    level_bound_of_filtration_equiv F (G true) (w true) (c true) (hc true)
      (hfix true) (hstep true)
  exact ⟨u, v, hu0, hu, hv0, hv, congrArg₂ (· * ·) eu ev⟩

private theorem isAlgebraic_map_of_commutes
    {R S K : Type} [Field R] [Field S] [Field K] [Algebra R K] [Algebra S K]
    (e : R ≃+* S) (s : K ≃+* K)
    (commute : ∀ y, s (algebraMap R K y) = algebraMap S K (e y))
    {x : K} (hx : IsAlgebraic R x) : IsAlgebraic S (s x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hcomp : (algebraMap S K).comp e.toRingHom =
      s.toRingHom.comp (algebraMap R K) := RingHom.ext fun y => (commute y).symm
  refine ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  change p.eval₂ (s.toRingHom.comp (algebraMap R K)) (s.toRingHom x) = 0
  rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpx, map_zero]

open scoped TensorProduct
private theorem specialize {k C : Type} [Field k] [IsAlgClosed k] [CommRing C]
    [Nontrivial C] [Algebra k C] [Algebra.FiniteType k C] : Nonempty (C →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C
  let := Ideal.Quotient.field m
  let := finite_of_finite_type_of_isJacobsonRing k (C ⧸ m)
  exact ⟨(IsAlgClosed.lift : (C ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

-- Specialize the finitely many coefficients of two tensors to the closed base field.
-- Inverting one nonzero coefficient of each tensor keeps both specializations nonzero.
private theorem tensor_domain {k A B : Type} [Field k] [IsAlgClosed k]
    [Field A] [Field B] [Algebra k A] [Algebra k B] :
    IsDomain (A ⊗[k] B) := by
  classical
  let I := Module.Free.ChooseBasisIndex k B
  let b : Module.Basis I k B := Module.Free.chooseBasis k B
  let basis := b.baseChange A
  suffices NoZeroDivisors (A ⊗[k] B) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra! h
  obtain ⟨i, hi⟩ : ∃ i, basis.repr x i ≠ 0 := by
    by_contra! hn
    apply h.1
    exact basis.repr.injective (Finsupp.ext fun j => by simp [hn j])
  obtain ⟨j, hj⟩ : ∃ j, basis.repr y j ≠ 0 := by
    by_contra! hn
    apply h.2
    exact basis.repr.injective (Finsupp.ext fun i => by simp [hn i])
  let a := basis.repr x
  let d := basis.repr y
  let s : Finset A := a.support.image a ∪ d.support.image d ∪ { (a i)⁻¹, (d j)⁻¹ }
  let C := Algebra.adjoin k (s : Set A)
  have : Algebra.FiniteType k C := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  obtain ⟨φ⟩ := specialize (k := k) (C := C)
  let lifts (r : I →₀ A) (hr : ∀ l ∈ r.support, r l ∈ C) : C ⊗[k] B :=
    ∑ l ∈ r.support.attach, (⟨r l, hr l l.property⟩ : C) ⊗ₜ[k] b l
  have ha (l) (hl : l ∈ a.support) : a l ∈ C :=
    Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hl)))
  have hd (l) (hl : l ∈ d.support) : d l ∈ C :=
    Algebra.subset_adjoin (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hl)))
  let F := Algebra.TensorProduct.map C.val (AlgHom.id k B)
  have hF : Function.Injective F :=
    TensorProduct.map_injective_of_flat_flat C.val.toLinearMap (LinearMap.id : B →ₗ[k] B)
      Subtype.val_injective Function.injective_id
  have liftF (z : A ⊗[k] B) (hr : ∀ l ∈ (basis.repr z).support, basis.repr z l ∈ C) :
      F (lifts (basis.repr z) hr) = z := by
    simp only [lifts, map_sum, F, Algebra.TensorProduct.map_tmul, Subalgebra.val_apply,
      AlgHom.id_apply]
    rw [Finset.sum_attach _ (fun i => (basis.repr z) i ⊗ₜ[k] b i)]
    simpa [basis, Finsupp.linearCombination_apply, Finsupp.sum, Module.Basis.baseChange_apply, TensorProduct.smul_tmul'] using
      basis.linearCombination_repr z
  have hp : lifts a ha * lifts d hd = 0 := by
    apply hF
    rw [map_mul, map_zero, liftF x ha, liftF y hd, hxy]
  let g := (Algebra.TensorProduct.lid k B).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id k B))
  have coeff (r : I →₀ A) (hr : ∀ l ∈ r.support, r l ∈ C) (l) (hl : l ∈ r.support) :
      b.repr (g (lifts r hr)) l = φ ⟨r l, hr l hl⟩ := by
    simp [g, lifts, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single
      (⟨l, hl⟩ : r.support)]
    · simp
    · intro q hq hne
      have hval : (q : I) ≠ l := fun e => hne (Subtype.ext e)
      simp [hval]
    · simp
  have nz (u : C) (hu : (u : A) ≠ 0) (hv : (u : A)⁻¹ ∈ C) : φ u ≠ 0 := by
    intro he
    have hh : u * (⟨(u : A)⁻¹, hv⟩ : C) = 1 := Subtype.ext (mul_inv_cancel₀ hu)
    have := congrArg φ hh
    simp [he] at this
  have nzLift (r : I →₀ A) (hr : ∀ l ∈ r.support, r l ∈ C) (l) (hl : r l ≠ 0)
      (hv : (r l)⁻¹ ∈ C) : g (lifts r hr) ≠ 0 := by
    intro he
    have hmem := Finsupp.mem_support_iff.mpr hl
    have hc := coeff r hr l hmem
    rw [he, map_zero, Finsupp.zero_apply] at hc
    exact nz ⟨r l, hr l hmem⟩ hl hv hc.symm
  have ni := nzLift a ha i hi (Algebra.subset_adjoin (by simp [s]))
  have nj := nzLift d hd j hj (Algebra.subset_adjoin (by simp [s]))
  exact (mul_ne_zero ni nj) (by simpa only [map_mul, map_zero] using congrArg g hp)

-- A nonzero kernel element would have an algebraic relation with nonzero constant term.
private theorem algebraic_map_injective {R T L : Type} [CommRing R] [Nontrivial R] [CommRing T]
    [IsDomain T] [CommRing L] [Algebra R T] [Algebra.IsAlgebraic R T]
    (f : T →+* L) (hf : Function.Injective (f.comp (algebraMap R T))) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra hn
  have root (p : Polynomial R) (hp : p ≠ 0) (hz : Polynomial.aeval x p = 0) : False := by
    induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
    | h n ih =>
      have hzero : p.coeff 0 = 0 := by
        apply hf
        have he := congrArg f hz
        rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hx,
          Polynomial.eval₂_at_zero] at he
        simpa using he
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hzero
      have hqn : q ≠ 0 := fun h => hp (by simp [hq, h])
      have hqr : Polynomial.aeval x q = 0 := by
        rw [hq, map_mul, Polynomial.aeval_X, mul_eq_zero] at hz
        exact hz.resolve_left hn
      apply ih q.natDegree _ q hqn hqr rfl
      rw [← hd, hq, Polynomial.natDegree_X_mul hqn]
      omega
  obtain ⟨p, hp, hz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := R) x
  exact root p hp hz

private theorem algebraic_in_adjoin
    {k A T ι κ : Type} [Field k] [Field A] [CommRing T] [Algebra k A] [Algebra k T]
    {a : ι → A} (ha : IsTranscendenceBasis k a) {z : κ → T} (f : A →ₐ[k] T)
    (hf : Function.Injective f) (hz : range (f ∘ a) ⊆ range z) (x : A) :
    IsAlgebraic (Algebra.adjoin k (range z)) (f x) := by
  let C := Algebra.adjoin k (range z)
  let D := Algebra.adjoin k (range a)
  have hle : D.map f ≤ C := by
    rw [AlgHom.map_adjoin]
    exact Algebra.adjoin_mono (by simpa [Set.range_comp] using hz)
  let g : D →ₐ[k] C :=
    (f.comp D.val).codRestrict C (fun d => hle ⟨d, d.property, rfl⟩)
  have := ha.isAlgebraic
  exact (Algebra.IsAlgebraic.isAlgebraic (R := D) x).ringHom_of_comp_eq
    g.toRingHom f.toRingHom (fun a b h => Subtype.ext (hf (congrArg Subtype.val h))) rfl

-- The joint basis controls the polynomial subalgebra, and the tensor product
-- is algebraic over it.
private theorem tensor_map_injective
    {k A B K ι κ : Type} [Field k] [Field A] [Field B] [Field K]
    [Algebra k A] [Algebra k B] [Algebra k K] [IsDomain (A ⊗[k] B)]
    {a : ι → A} {b : κ → B} (ha : IsTranscendenceBasis k a) (hb : IsTranscendenceBasis k b)
    (m : A ⊗[k] B →ₐ[k] K)
    (hm : AlgebraicIndependent k
      (Sum.elim (m ∘ (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) ∘ a)
        (m ∘ (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) ∘ b))) : Function.Injective m := by
  let L : A →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeLeft
  let R : B →ₐ[k] A ⊗[k] B := Algebra.TensorProduct.includeRight
  let z : ι ⊕ κ → A ⊗[k] B := Sum.elim (L ∘ a) (R ∘ b)
  let C := Algebra.adjoin k (range z)
  have hL (x : A) : IsAlgebraic C (L x) :=
    algebraic_in_adjoin ha L (RingHom.injective L.toRingHom)
      (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) x
  have hR (x : B) : IsAlgebraic C (R x) :=
    algebraic_in_adjoin hb R (RingHom.injective R.toRingHom)
      (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩) x
  have : Algebra.IsAlgebraic C (A ⊗[k] B) := ⟨fun x => by
    induction x with
    | zero => exact isAlgebraic_zero
    | add x y hx hy => exact hx.add hy
    | tmul x y =>
      have h := (hL x).mul (hR y)
      simpa [L, R, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul] using h⟩
  apply algebraic_map_injective (R := C) m.toRingHom
  have hm' : AlgebraicIndependent k (m ∘ z) := by
    convert hm using 1
    funext i
    cases i <;> rfl
  intro x y hxy
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial (ι ⊕ κ) k, MvPolynomial.aeval z p = (x : A ⊗[k] B) := by
    have hx : (x : A ⊗[k] B) ∈ Algebra.adjoin k (range z) := x.property
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    exact hx
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial (ι ⊕ κ) k, MvPolynomial.aeval z q = (y : A ⊗[k] B) := by
    have hy : (y : A ⊗[k] B) ∈ Algebra.adjoin k (range z) := y.property
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    exact hy
  have he : m.comp (MvPolynomial.aeval z) = MvPolynomial.aeval (m ∘ z) := by
    ext i
    simp
  have hpq : p = q := hm' (by
    change m (x : A ⊗[k] B) = m (y : A ⊗[k] B) at hxy
    rw [← hp, ← hq] at hxy
    exact DFunLike.congr_fun he p ▸ DFunLike.congr_fun he q ▸ hxy)
  exact Subtype.ext (hp.symm.trans (hpq ▸ hq))

section Filtration
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

private abbrev IF := IntermediateField k K

private def relTrdeg {A B : IF (k := k) (K := K)} (h : A ≤ B) : Cardinal :=
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  Algebra.trdeg A B

private def closedHull (A : IF (k := k) (K := K)) : IntermediateField k K :=
  (algebraicClosure A K).restrictScalars k

private theorem le_closedHull (A : IF (k := k) (K := K)) : A ≤ closedHull A :=
  fun x hx => mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : A))

private theorem closedHull_closed (A : IF (k := k) (K := K)) : IsAlgClosed (closedHull A) :=
  (IsAlgClosure.isAlgClosed A : IsAlgClosed (algebraicClosure A K))

private theorem alg_mono {A B : IF (k := k) (K := K)} (h : A ≤ B) {x : K}
    (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  exact hx.tower_top B

private theorem closedHull_le {A B : IF (k := k) (K := K)} (h : A ≤ B)
    (hc : IsAlgClosed B) : closedHull A ≤ B := by
  intro x hx
  have hx' := mem_algebraicClosure_iff.mpr (alg_mono h (mem_algebraicClosure_iff.mp hx))
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff B K).mpr hc] at hx'
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hx'
  exact z.2

private theorem closedHull_mono {A B : IF (k := k) (K := K)} (h : A ≤ B) :
    closedHull A ≤ closedHull B :=
  closedHull_le (h.trans (le_closedHull B)) (closedHull_closed B)

private theorem mem_shift (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) (x : K) :
    x ∈ A.map s.toAlgHom ↔ s.symm x ∈ A := by
  change (∃ y ∈ A, s y = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa
  · intro h
    exact ⟨s.symm x, h, s.apply_symm_apply x⟩

private theorem alg_shift (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) (x : K) :
    IsAlgebraic A x ↔ IsAlgebraic (A.map s.toAlgHom) (s x) := by
  let e := A.equivMap s.toAlgHom
  constructor
  · exact isAlgebraic_map_of_commutes e.toRingEquiv s.toRingEquiv (fun _ => rfl)
  · intro h
    have he (y : A.map s.toAlgHom) :
        s.symm (algebraMap _ K y) = algebraMap A K (e.symm y) := by
      apply s.injective
      rw [s.apply_symm_apply]
      exact (congrArg Subtype.val (e.apply_symm_apply y)).symm
    simpa using isAlgebraic_map_of_commutes e.symm.toRingEquiv s.symm.toRingEquiv he h

private theorem map_hull (s : K ≃ₐ[k] K) (A : IF (k := k) (K := K)) :
    (closedHull A).map s.toAlgHom = closedHull (A.map s.toAlgHom) := by
  ext x
  rw [mem_shift]
  rw [show s.symm x ∈ closedHull A ↔ _ from mem_algebraicClosure_iff,
    show x ∈ closedHull (A.map s.toAlgHom) ↔ _ from mem_algebraicClosure_iff]
  simpa using alg_shift s A (s.symm x)

private theorem mem_chain {C : ℕ → IF (k := k) (K := K)} (h : Monotone C) {x : K} :
    x ∈ (⨆ n, C n) ↔ ∃ n, x ∈ C n := by
  change x ∈ ((⨆ n, C n : IntermediateField k K) : Set K) ↔ _
  rw [IntermediateField.coe_iSup_of_directed
    (fun i j => ⟨max i j, h (le_max_left _ _), h (le_max_right _ _)⟩)]
  exact Set.mem_iUnion

private theorem alg_chain {C : ℕ → IF (k := k) (K := K)} (h : Monotone C) {x : K} :
    IsAlgebraic (⨆ n, C n : IntermediateField k K) x → ∃ n, IsAlgebraic (C n) x := by
  classical
  let J := ⨆ n, C n
  rintro ⟨p, hp, hpx⟩
  have coeffLevel (i : ℕ) : ∃ n, (p.coeff i : K) ∈ C n :=
    (mem_chain h).mp (p.coeff i).property
  let n := p.support.sup (fun i => (coeffLevel i).choose)
  let hincl : C n →ₐ[k] J := IntermediateField.inclusion (le_iSup C n)
  have hrange : p ∈ (Polynomial.mapRingHom hincl.toRingHom).range := by
    rw [Polynomial.mem_map_range]
    intro i
    by_cases hi : i ∈ p.support
    · exact ⟨⟨_, h (Finset.le_sup (f := fun i => (coeffLevel i).choose) hi)
        (coeffLevel i).choose_spec⟩, Subtype.ext rfl⟩
    · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq⟩ := hrange
  refine ⟨n, q, fun he => hp (hq ▸ he ▸ map_zero _), ?_⟩
  rw [← hq] at hpx
  change (Polynomial.aeval x) (q.map hincl.toRingHom) = 0 at hpx
  have hcomp : (algebraMap J K).comp hincl.toRingHom = algebraMap (C n) K := rfl
  simpa only [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] using hpx

private theorem hull_chain {C : ℕ → IF (k := k) (K := K)} (h : Monotone C)
    (hc : ∀ n, IsAlgClosed (C n)) : IsAlgClosed (⨆ n, C n : IntermediateField k K) := by
  rw [← IsAlgClosed.algebraicClosure_eq_bot_iff _ K]
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨n, hn⟩ := alg_chain h (mem_algebraicClosure_iff.mp hx)
  have hm := (closedHull_le (le_refl (C n)) (hc n))
    (show x ∈ closedHull (C n) from mem_algebraicClosure_iff.mpr hn)
  exact IntermediateField.mem_bot.mpr ⟨⟨x, le_iSup C n hm⟩, rfl⟩


private theorem rel_upper (hK : Algebra.trdeg k K = ℵ₀) (A : IF (k := k) (K := K)) :
    Algebra.trdeg A K ≤ ℵ₀ := by
  rw [← hK, ← trdeg_add_eq k A (A := K)]
  exact self_le_add_left _ _

private theorem independent_over_adjoin {ι : Type} {b : ι → K}
    (hb : AlgebraicIndependent k b) (s : Set ι) :
    AlgebraicIndependent (IntermediateField.adjoin k (b '' s)) (fun i : (sᶜ : Set ι) => b i) := by
  have hi := ((AlgebraicIndependent.iff_adjoin_image s).mp hb).2
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr hi

private theorem chainStep_lower {ι : Type} {b : ι → K}
    (hb : AlgebraicIndependent k b) {s : Set ι} {C : IF (k := k) (K := K)}
    (h : closedHull (IntermediateField.adjoin k (b '' s)) ≤ C)
    {j : ℕ → ι} (hj : Function.Injective j) (hd : ∀ i, j i ∉ s)
    (hm : ∀ i, b (j i) ∈ C) : ℵ₀ ≤ relTrdeg h := by
  let A := closedHull (IntermediateField.adjoin k (b '' s))
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower A C K := IsScalarTower.of_algebraMap_eq' rfl
  have hi := independent_over_adjoin hb s
  have hi' : AlgebraicIndependent A (fun i => b (j i)) :=
    (hi.comp (fun i => (⟨j i, hd i⟩ : (sᶜ : Set ι)))
      (fun i l he => hj (congrArg (fun x : (sᶜ : Set ι) => x.val) he))).algebraicClosure
  have hsub : AlgebraicIndependent A (fun i => (⟨b (j i), hm i⟩ : C)) :=
    (algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl A) (IsScalarTower.toAlgHom A C K)
      (algebraMap C K).injective rfl).mp hi'
  simpa [relTrdeg] using hsub.cardinalMk_le_trdeg

private theorem initial_lower {b : ℕ → K} (hb : AlgebraicIndependent k b)
    {A : IF (k := k) (K := K)} (hm : ∀ i, b i ∈ A) : ℵ₀ ≤ Algebra.trdeg k A := by
  have hi : AlgebraicIndependent k (fun i => (⟨b i, hm i⟩ : A)) :=
    (algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl k) A.val A.val.injective rfl).mp hb
  simpa using hi.cardinalMk_le_trdeg

private theorem sub_upper (hK : Algebra.trdeg k K = ℵ₀) (A : IF (k := k) (K := K)) :
    Algebra.trdeg k A ≤ ℵ₀ := by
  rw [← hK, ← trdeg_add_eq k A (A := K)]
  exact self_le_add_right _ _

private theorem rel_sub_upper (hK : Algebra.trdeg k K = ℵ₀)
    {A C : IF (k := k) (K := K)} (h : A ≤ C) : relTrdeg h ≤ ℵ₀ := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower A C K := IsScalarTower.of_algebraMap_eq' rfl
  letI : FaithfulSMul A C :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap A C).injective
  refine le_trans ?_ (rel_upper hK A)
  rw [← trdeg_add_eq A C (A := K)]
  exact self_le_add_right _ _


private theorem indexed_basis {R L ι : Type} [Field R] [Field L] [Algebra R L]
    (h : Algebra.trdeg R L = #ι) : ∃ b : ι → L, IsTranscendenceBasis R b := by
  obtain ⟨J, b, hb⟩ := exists_isTranscendenceBasis' R L
  let e : ι ≃ J := (Cardinal.eq.mp (hb.cardinalMk_eq_trdeg.trans h).symm).some
  exact ⟨b ∘ e, hb.comp_equiv e⟩

set_option maxHeartbeats 4000000 in
private theorem exists_matching_filtration_of_fix
    (hK : Algebra.trdeg k K = ℵ₀)
    (B : IF (k := k) (K := K)) (hB : IsAlgClosed B)
    (hBk : Algebra.trdeg k B = ℵ₀) (hKB : Algebra.trdeg B K = ℵ₀)
    (w : K ≃ₐ[k] K) (hw : ∀ x ∈ B, w x = x) :
    ∃ (G : ℕ → IntermediateField k K) (hG : Monotone G),
      (∀ n, IsAlgClosed (G n)) ∧ (∀ x : K, ∃ n, x ∈ G n) ∧
      (∀ x ∈ G 0, w x = x) ∧
      (∀ n x, x ∈ G n → w.symm x ∈ G (n + 1)) ∧
      Algebra.trdeg k (G 0) = ℵ₀ ∧
      (∀ n, relTrdeg (hG (Nat.le_succ n)) = ℵ₀) := by
  classical
  obtain ⟨b, hb⟩ := indexed_basis (ι := ℕ × ℕ)
    (hBk.trans (Cardinal.mk_eq_aleph0 _).symm)
  obtain ⟨t, ht⟩ := indexed_basis (ι := ℕ)
    (hKB.trans (Cardinal.mk_eq_aleph0 _).symm)
  let z : (ℕ × ℕ) ⊕ ℕ → K := Sum.elim ((algebraMap B K) ∘ b) t
  have hz : IsTranscendenceBasis k z := by
    convert (hb.sumElim_comp ht).comp_equiv (Equiv.sumComm (ℕ × ℕ) ℕ) using 1
    funext i
    cases i <;> rfl
  let S (r s : ℕ) : Set ((ℕ × ℕ) ⊕ ℕ) :=
    {i | Sum.elim (fun p => p.1 ≤ r) (fun j => j < s) i}
  let E (r s : ℕ) := IntermediateField.adjoin k (z '' S r s)
  let D (r s : ℕ) := closedHull (E r s)
  have memD (r s i) (hi : i ∈ S r s) : z i ∈ D r s :=
    le_closedHull _ (IntermediateField.mem_adjoin_of_mem _ ⟨i, hi, rfl⟩)
  have monoD {r s R T : ℕ} (hr : r ≤ R) (hs : s ≤ T) : D r s ≤ D R T := by
    apply closedHull_mono
    apply IntermediateField.adjoin.mono
    apply Set.image_mono
    intro i hi
    cases i with
    | inl p => exact le_trans hi hr
    | inr j => exact lt_of_lt_of_le hi hs
  have diagonal : Monotone (fun n => D n n) := fun _ _ h => monoD h h
  have coverD (x : K) : ∃ n, x ∈ D n n := by
    let J := ⨆ n, D n n
    have hJ : IsAlgClosed J := hull_chain diagonal (fun _ => closedHull_closed _)
    have hle : IntermediateField.adjoin k (range z) ≤ J := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      cases i with
      | inl p => exact le_iSup (fun n => D n n) p.1 (memD p.1 p.1 (Sum.inl p) (show p.1 ≤ p.1 from le_rfl))
      | inr j => exact le_iSup (fun n => D n n) (j + 1) (memD _ _ _ (Nat.lt_succ_self j))
    have := hz.isAlgebraic_field
    have hx : IsAlgebraic (IntermediateField.adjoin k (range z)) x :=
      Algebra.IsAlgebraic.isAlgebraic x
    exact (mem_chain diagonal).mp (closedHull_le hle hJ (mem_algebraicClosure_iff.mpr hx))
  -- Only the finite relative-basis segment needs extra room for its inverse images.
  have shiftGen (r s : ℕ) : ∃ R T : ℕ, r < R ∧ s < T ∧
      (E r s).map w.symm.toAlgHom ≤ D R T := by
    let n := (Finset.range s).sup (fun i => (coverD (w.symm (t i))).choose)
    refine ⟨max (r + 1) n, max (s + 1) n, by omega, by omega, ?_⟩
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    cases i with
    | inl p =>
      have hfix : w.symm (z (Sum.inl p)) = z (Sum.inl p) :=
        w.symm_apply_eq.mpr (hw _ (b p).property).symm
      change w.symm (z (Sum.inl p)) ∈ D _ _
      rw [hfix]
      exact monoD (show r ≤ max (r + 1) n by omega) (Nat.zero_le _)
        (memD r 0 (Sum.inl p) hi)
    | inr i =>
      have hn : (coverD (w.symm (t i))).choose ≤ n :=
        Finset.le_sup (f := fun i => (coverD (w.symm (t i))).choose)
          (Finset.mem_range.mpr hi)
      exact monoD (hn.trans (le_max_right _ _)) (hn.trans (le_max_right _ _))
        (coverD (w.symm (t i))).choose_spec
  let next (p : ℕ × ℕ) : ℕ × ℕ :=
    ((shiftGen p.1 p.2).choose, (shiftGen p.1 p.2).choose_spec.choose)
  let a : ℕ → ℕ × ℕ := Nat.rec (0, 0) (fun _ p => next p)
  have step (n : ℕ) : (a n).1 < (a (n + 1)).1 ∧
      (a n).2 < (a (n + 1)).2 ∧
      (E (a n).1 (a n).2).map w.symm.toAlgHom ≤ D (a (n + 1)).1 (a (n + 1)).2 :=
    (shiftGen (a n).1 (a n).2).choose_spec.choose_spec
  let G (n : ℕ) := D (a n).1 (a n).2
  have hG : Monotone G := monotone_nat_of_le_succ fun n =>
    monoD (step n).1.le (step n).2.1.le
  have hclosed (n : ℕ) : IsAlgClosed (G n) := closedHull_closed _
  refine ⟨G, hG, hclosed, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨n, hx⟩ := coverD x
    have hn (j : ℕ) : j ≤ (a j).1 ∧ j ≤ (a j).2 := by
      induction j with
      | zero => simp
      | succ j ih => exact ⟨by have := (step j).1; omega, by have := (step j).2.1; omega⟩
    exact ⟨n, monoD (hn n).1 (hn n).2 hx⟩
  · refine fun x hx => hw x ((?_ : D 0 0 ≤ B) hx)
    apply closedHull_le _ hB
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, hi, rfl⟩
    cases i with
    | inl p => exact (b p).property
    | inr j => exact (Nat.not_lt_zero _ hi).elim
  · intro n x hx
    have hm : w.symm x ∈ (G n).map w.symm.toAlgHom := ⟨x, hx, rfl⟩
    change w.symm x ∈ (closedHull (E (a n).1 (a n).2)).map w.symm.toAlgHom at hm
    rw [map_hull] at hm
    have hle : closedHull ((E (a n).1 (a n).2).map w.symm.toAlgHom) ≤ G (n + 1) :=
      closedHull_le (step n).2.2 (hclosed (n + 1))
    exact hle hm
  · apply le_antisymm (sub_upper hK _)
    exact initial_lower (hz.1.comp (fun m => Sum.inl (0, m))
      (fun i j h => congrArg Prod.snd (Sum.inl.inj h)))
      (fun i => memD 0 0 (Sum.inl (0, i)) (show 0 ≤ 0 from le_rfl))
  · intro n
    apply le_antisymm (rel_sub_upper hK _)
    refine chainStep_lower hz.1 (s := S (a n).1 (a n).2) (hG (Nat.le_succ n))
      (j := fun m => Sum.inl ((a n).1 + 1, m))
      (fun i j h => congrArg Prod.snd (Sum.inl.inj h)) ?_ ?_
    · intro i hi
      change (a n).1 + 1 ≤ (a n).1 at hi
      omega
    · intro i
      exact memD _ _ _ (step n).1


private theorem fresh_transcendental (hK : Algebra.trdeg k K = ℵ₀) (s : Finset K) :
    ∃ x : K, Transcendental (IntermediateField.adjoin k (s : Set K)) x := by
  let E := IntermediateField.adjoin k (s : Set K)
  have : Algebra.EssFiniteType k E := IntermediateField.essFiniteType_iff.mpr ⟨s, rfl⟩
  have hE : Algebra.trdeg k E < ℵ₀ := finTrdeg_iff_trdeg.mp inferInstance
  have he : Algebra.trdeg E K ≠ 0 := by
    intro h
    have ht := trdeg_add_eq k E (A := K)
    rw [h, add_zero, hK] at ht
    exact hE.ne ht
  exact not_forall.mp (fun h => (Algebra.transcendental_iff_not_isAlgebraic.mp
    (trdeg_ne_zero_iff.mp he)) ⟨h⟩)

private theorem independent_snoc {n : ℕ} {p : Fin n → K} {x : K}
    (hp : AlgebraicIndependent k p)
    (hx : Transcendental (IntermediateField.adjoin k (range p)) x) :
    AlgebraicIndependent k (Fin.snoc p x) := by
  have h := ((hp.option_iff_transcendental x).mpr
    (IntermediateField.transcendental_adjoin_iff.mp hx)).comp
      (finSuccEquiv' (Fin.last n)) (finSuccEquiv' (Fin.last n)).injective
  convert h using 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · have he : finSuccEquiv' (Fin.last n) (Fin.castSucc j) = some j :=
      finSuccEquiv'_below (by simp)
    simp [he]

set_option maxHeartbeats 1000000 in
private theorem independent_twist (hK : Algebra.trdeg k K = ℵ₀)
    (f : K ≃ₐ[k] K) :
    ∃ a : ℕ → K, AlgebraicIndependent k a ∧
      AlgebraicIndependent k (fun i => if i % 3 = 0 then f (a i) else a i) := by
  classical
  let P (i : ℕ) (x : K) := if i % 3 = 0 then f x else x
  let Q (i : ℕ) (x : K) := if i % 3 = 0 then f.symm x else x
  let twist {n : ℕ} (p : Fin n → K) (i : Fin n) := P i (p i)
  have chooseNext {n : ℕ} (p : Fin n → K) :
      ∃ x : K, Transcendental (IntermediateField.adjoin k (range p)) x ∧
        Transcendental (IntermediateField.adjoin k (range (twist p))) (P n x) := by
    let s := Finset.univ.image p ∪ Finset.univ.image (Q n ∘ twist p)
    obtain ⟨x, hx⟩ := fresh_transcendental hK s
    have hl : IntermediateField.adjoin k (range p) ≤ IntermediateField.adjoin k (s : Set K) := by
      apply IntermediateField.adjoin.mono
      rintro _ ⟨i, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
    have hr : IntermediateField.adjoin k (range (Q n ∘ twist p)) ≤
        IntermediateField.adjoin k (s : Set K) := by
      apply IntermediateField.adjoin.mono
      rintro _ ⟨i, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    refine ⟨x, fun h => hx (alg_mono hl h), fun h => hx (alg_mono hr ?_)⟩
    by_cases hn : n % 3 = 0
    · simp only [P, hn, if_true] at h
      rw [show range (Q n ∘ twist p) = f.symm '' range (twist p) by
        simp [Q, hn, Set.range_comp]]
      change IsAlgebraic (IntermediateField.adjoin k (f.symm.toAlgHom '' range (twist p))) x
      rw [← IntermediateField.adjoin_map]
      simpa using (alg_shift f.symm _ (f x)).mp h
    · rw [show Q n ∘ twist p = twist p by funext i; simp [Q, hn]]
      simpa [P, hn] using h
  let next {n : ℕ} (p : Fin n → K) := (chooseNext p).choose
  let initial : (n : ℕ) → Fin n → K := Nat.rec Fin.elim0 (fun _ p => Fin.snoc p (next p))
  let a (n : ℕ) := next (initial n)
  have agrees (n : ℕ) (i : Fin n) : initial n i = a i := by
    induction n with
    | zero => exact i.elim0
    | succ n ih =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Fin.snoc_last _ _
      · exact (Fin.snoc_castSucc _ _ j).trans (ih j)
  have compatible (n : ℕ) (p : Fin n → K) (x : K) :
      twist (Fin.snoc p x) = Fin.snoc (twist p) (P n x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [twist]
    · simp [twist]
  have hprefix (n : ℕ) :
      AlgebraicIndependent k (initial n) ∧ AlgebraicIndependent k (twist (initial n)) := by
    induction n with
    | zero =>
      exact ⟨algebraicIndependent_empty_type_iff.mpr (algebraMap k K).injective,
        algebraicIndependent_empty_type_iff.mpr (algebraMap k K).injective⟩
    | succ n ih =>
      refine ⟨independent_snoc ih.1 (chooseNext (initial n)).choose_spec.1, ?_⟩
      change AlgebraicIndependent k (twist (Fin.snoc (initial n) (next (initial n))))
      rw [compatible]
      exact independent_snoc ih.2 (chooseNext (initial n)).choose_spec.2
  have limit (z : ℕ → K)
      (hz : ∀ n, AlgebraicIndependent k (fun i : Fin n => z i)) :
      AlgebraicIndependent k z := by
    apply algebraicIndependent_of_finite_type
    intro s hs
    obtain ⟨n, hn⟩ := hs.exists_le
    let e (i : s) : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le (hn i i.property)⟩
    exact (hz (n + 1)).comp e (fun i j h => Subtype.ext (congrArg Fin.val h))
  refine ⟨a, limit a (fun n => ?_), limit (fun i => P i (a i)) (fun n => ?_)⟩
  · simpa only [← agrees] using (hprefix n).1
  · simpa only [← agrees, twist] using (hprefix n).2


private theorem basis_of_hull {ι : Type} {a : ι → K} (ha : AlgebraicIndependent k a) :
    let E := IntermediateField.adjoin k (range a)
    let A := closedHull E
    IsTranscendenceBasis k (fun i => (⟨a i, le_closedHull E
      (IntermediateField.mem_adjoin_of_mem _ (mem_range_self i))⟩ : A)) := by
  dsimp only
  let E := IntermediateField.adjoin k (range a)
  let A := closedHull E
  let b (i : ι) : A := ⟨a i, le_closedHull E
    (IntermediateField.mem_adjoin_of_mem _ (mem_range_self i))⟩
  change IsTranscendenceBasis k b
  let J := IntermediateField.adjoin k (range b)
  have hj : J.map A.val = E := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let e := (J.equivMap A.val).trans (IntermediateField.equivOfEq hj)
  have hJA : Algebra.IsAlgebraic J A :=
    ⟨fun x => (show IsAlgebraic E (x : K) from mem_algebraicClosure_iff.mp x.property)
      |>.of_ringHom_of_comp_eq e.toRingHom A.val.toRingHom e.surjective
        Subtype.val_injective rfl⟩
  apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
  exact ⟨(algebraicIndependent_ringHom_iff_of_comp_eq (RingEquiv.refl k)
    A.val A.val.injective rfl).mp ha, IntermediateField.isAlgebraic_adjoin_iff_top.mp hJA⟩

private theorem reserve_independent {ι : Type} {z : ι → K}
    (hz : AlgebraicIndependent k z) (s : Set ι) {j : ℕ → ι}
    (hj : Function.Injective j) (hd : ∀ i, j i ∉ s)
    {C : IF (k := k) (K := K)} (hC : C ≤ closedHull (IntermediateField.adjoin k (z '' s))) :
    AlgebraicIndependent C (z ∘ j) := by
  let D := closedHull (IntermediateField.adjoin k (z '' s))
  letI := (IntermediateField.inclusion hC).toRingHom.toAlgebra
  letI : IsScalarTower C D K := IsScalarTower.of_algebraMap_eq' rfl
  have hi : AlgebraicIndependent D (z ∘ j) :=
    ((independent_over_adjoin hz s).comp
      (fun i => (⟨j i, hd i⟩ : (sᶜ : Set ι)))
      (fun i l he => hj (congrArg (fun x : (sᶜ : Set ι) => x.val) he))).algebraicClosure
  exact hi.restrictScalars (IntermediateField.inclusion hC).injective

private theorem reserve_trdeg {ι : Type} {z : ι → K}
    (hK : Algebra.trdeg k K = ℵ₀) (hz : AlgebraicIndependent k z) (s : Set ι)
    {j : ℕ → ι} (hj : Function.Injective j) (hd : ∀ i, j i ∉ s)
    {C : IF (k := k) (K := K)} (hC : C ≤ closedHull (IntermediateField.adjoin k (z '' s))) :
    Algebra.trdeg C K = ℵ₀ :=
  le_antisymm (rel_upper hK _) (by simpa using
    (reserve_independent hz s hj hd hC).cardinalMk_le_trdeg)



private theorem amalgam_embedding
    {A B ι κ : Type} [Field A] [Field B] [Algebra k A] [Algebra k B]
    [IsDomain (A ⊗[k] B)] {a : ι → A} {b : κ → B}
    (ha : IsTranscendenceBasis k a) (hb : IsTranscendenceBasis k b)
    (φ : A →ₐ[k] K) (ψ : B →ₐ[k] K)
    (hi : AlgebraicIndependent k (Sum.elim (φ ∘ a) (ψ ∘ b))) :
    ∃ j : FractionRing (A ⊗[k] B) →ₐ[k] K,
      (∀ x : A, j (algebraMap (A ⊗[k] B) _ (x ⊗ₜ[k] (1 : B))) = φ x) ∧
      (∀ y : B, j (algebraMap (A ⊗[k] B) _ ((1 : A) ⊗ₜ[k] y)) = ψ y) ∧
      (∀ (D : IntermediateField k K), (∀ x, φ x ∈ D) → (∀ y, ψ y ∈ D) → j.fieldRange ≤ D) := by
  let T := A ⊗[k] B
  let m : T →ₐ[k] K := Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _)
  have hm : Function.Injective m := by
    apply tensor_map_injective ha hb
    convert hi using 1
    funext i
    cases i <;> simp [m, Function.comp_def, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply]
  let j : FractionRing T →ₐ[k] K := IsFractionRing.liftAlgHom hm
  have hj (u : T) : j (algebraMap T (FractionRing T) u) = m u :=
    IsFractionRing.lift_algebraMap hm u
  refine ⟨j, fun x => ?_, fun y => ?_, ?_⟩
  · rw [hj]
    change Algebra.TensorProduct.lift φ ψ _ (x ⊗ₜ[k] (1 : B)) = φ x
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · rw [hj]
    change Algebra.TensorProduct.lift φ ψ _ ((1 : A) ⊗ₜ[k] y) = ψ y
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  ·
    intro D hφ hψ _ hz
    obtain ⟨z, rfl⟩ := hz
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective T z
    change j (algebraMap T (FractionRing T) u / algebraMap T (FractionRing T) v) ∈ D
    rw [map_div₀]
    change j (algebraMap T (FractionRing T) u) / j (algebraMap T (FractionRing T) v) ∈ D
    rw [hj, hj]
    have mem (x : T) : m x ∈ D := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        change Algebra.TensorProduct.lift φ ψ _ (a ⊗ₜ[k] b) ∈ D
        rw [Algebra.TensorProduct.lift_tmul]
        exact D.mul_mem (hφ a) (hψ b)
      | add x y u v => simpa only [map_add] using D.add_mem u v
    exact D.div_mem (mem u) (mem v)

-- Use the same fraction field for both composita so the extension respects
-- the prescribed maps on the entire algebraically closed subfields.
private theorem extend_amalgam [IsAlgClosed k]
    {A B ι κ : Type} [Field A] [Field B] [Algebra k A] [Algebra k B]
    {a : ι → A} {b : κ → B}
    (ha : IsTranscendenceBasis k a) (hb : IsTranscendenceBasis k b)
    (φ : Bool → A →ₐ[k] K) (ψ : B →ₐ[k] K)
    (hi : ∀ i, AlgebraicIndependent k (Sum.elim (φ i ∘ a) (ψ ∘ b)))
    (D : Bool → IntermediateField k K)
    (hφ : ∀ i x, φ i x ∈ D i) (hψ : ∀ i y, ψ y ∈ D i)
    (hD : ∀ i C, C ≤ D i → Algebra.trdeg C K = ℵ₀) :
    ∃ g : K ≃ₐ[k] K, (∀ x : A, g (φ false x) = φ true x) ∧
      (∀ y : B, g (ψ y) = ψ y) := by
  classical
  letI : IsDomain (A ⊗[k] B) := tensor_domain
  choose j hjA hjB hjD using fun i => amalgam_embedding ha hb (φ i) ψ (hi i)
  let e := (AlgEquiv.ofInjectiveField (j false)).symm.trans (AlgEquiv.ofInjectiveField (j true))
  have htr (i : Bool) : Algebra.trdeg (j i).fieldRange K = ℵ₀ :=
    hD i _ (hjD i (D i) (hφ i) (hψ i))
  obtain ⟨g, hg⟩ := extend_ringEquiv e.toRingEquiv ((htr false).trans (htr true).symm)
  have hcomm (r : k) : g (algebraMap k K r) = algebraMap k K r := by
    change g (algebraMap (j false).fieldRange K (algebraMap k (j false).fieldRange r)) = _
    rw [hg]
    exact congrArg (algebraMap (j true).fieldRange K) (e.commutes r)
  let u : K ≃ₐ[k] K := { g with commutes' := hcomm }
  have hu (x : FractionRing (A ⊗[k] B)) : u (j false x) = j true x := by
    have he := hg (AlgEquiv.ofInjectiveField (j false) x)
    change u (j false x) = ((e (AlgEquiv.ofInjectiveField (j false) x)) :
      (j true).fieldRange) at he
    simpa only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
      AlgEquiv.ofInjectiveField, AlgEquiv.ofInjective_apply] using he
  refine ⟨u, fun x => ?_, fun y => ?_⟩
  · rw [← hjA false x, ← hjA true x]
    exact hu _
  · exact (congrArg u (hjB false y).symm).trans ((hu _).trans (hjB true y))


set_option maxHeartbeats 1500000 in
private theorem factor_two_pointwise_fixers [IsAlgClosed k]
    (hK : Algebra.trdeg k K = ℵ₀) (f : K ≃ₐ[k] K) :
    ∃ (B : Bool → IntermediateField k K) (w : Bool → K ≃ₐ[k] K),
      (∀ i, IsAlgClosed (B i)) ∧ (∀ i, Algebra.trdeg k (B i) = ℵ₀) ∧
      (∀ i, Algebra.trdeg (B i) K = ℵ₀) ∧ (∀ i x, x ∈ B i → w i x = x) ∧
      f = w false * w true := by
  classical
  obtain ⟨z, hz, hfz⟩ := independent_twist hK f
  let q : Bool → ℕ → K := fun i =>
    if i then fun n => if n % 3 = 0 then f (z n) else z n else z
  have hq (i : Bool) : AlgebraicIndependent k (q i) := by cases i; exact hz; exact hfz
  let X (n : ℕ) := 3 * n
  let Y (n : ℕ) := 3 * n + 1
  let Z (n : ℕ) := 3 * n + 2
  have hX : Function.Injective X := by intro i j h; dsimp [X] at h; omega
  have hY : Function.Injective Y := by intro i j h; dsimp [Y] at h; omega
  have hZ : Function.Injective Z := by intro i j h; dsimp [Z] at h; omega
  let x := z ∘ X
  let y := z ∘ Y
  let E (p : ℕ → K) := IntermediateField.adjoin k (range p)
  let A := closedHull (E x)
  let B := closedHull (E y)
  let a (n : ℕ) : A := ⟨x n, le_closedHull _ (IntermediateField.mem_adjoin_of_mem _ (mem_range_self n))⟩
  let b (n : ℕ) : B := ⟨y n, le_closedHull _ (IntermediateField.mem_adjoin_of_mem _ (mem_range_self n))⟩
  have ha : IsTranscendenceBasis k a := basis_of_hull (hz.comp X hX)
  have hb : IsTranscendenceBasis k b := basis_of_hull (hz.comp Y hY)
  let φ : Bool → A →ₐ[k] K := fun i => if i then f.toAlgHom.comp A.val else A.val
  let ψ := B.val
  have hqX (i : Bool) (n : ℕ) : q i (X n) = φ i (a n) := by
    cases i <;> simp [q, X, φ, a, x]
  have hqY (i : Bool) (n : ℕ) : q i (Y n) = ψ (b n) := by
    have h : Y n % 3 ≠ 0 := by dsimp [Y]; omega
    cases i <;> simp [q, h, ψ, b, y]
  have hjoin (i : Bool) : AlgebraicIndependent k (Sum.elim (φ i ∘ a) (ψ ∘ b)) := by
    let e := Sum.elim X Y
    have he : Function.Injective e := by
      intro i j hij
      cases i <;> cases j
      · exact congrArg Sum.inl (hX hij)
      · change 3 * _ = 3 * _ + 1 at hij
        omega
      · change 3 * _ + 1 = 3 * _ at hij
        omega
      · exact congrArg Sum.inr (hY hij)
    convert (hq i).comp e he using 1
    funext j
    cases j with
    | inl n => exact (hqX i n).symm
    | inr n => exact (hqY i n).symm
  -- The third residue class reserves infinitely many independent elements over both composita.
  let s : Set ℕ := {n | n % 3 ≠ 2}
  let D (i : Bool) := closedHull (IntermediateField.adjoin k (q i '' s))
  have memD (i : Bool) (n : ℕ) (hn : n ∈ s) : q i n ∈ D i :=
    le_closedHull _ (IntermediateField.mem_adjoin_of_mem _ ⟨n, hn, rfl⟩)
  have dx (i : Bool) (n : ℕ) : φ i (a n) ∈ D i := by
    rw [← hqX]
    exact memD i _ (by change X n % 3 ≠ 2; dsimp [X]; omega)
  have dy (i : Bool) (n : ℕ) : ψ (b n) ∈ D i := by
    rw [← hqY i]
    exact memD i _ (by change Y n % 3 ≠ 2; dsimp [Y]; omega)
  have hA : A ≤ D false := closedHull_le
    (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨n, rfl⟩; exact dx false n))
    (closedHull_closed _)
  have hB (i : Bool) : B ≤ D i := closedHull_le
    (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨n, rfl⟩; exact dy i n))
    (closedHull_closed _)
  have hfA : A.map f.toAlgHom ≤ D true := by
    change (closedHull (E x)).map f.toAlgHom ≤ D true
    rw [map_hull]
    apply closedHull_le _ (closedHull_closed _)
    rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact dx true n
  have hD (i : Bool) (C : IntermediateField k K) (hC : C ≤ D i) :
      Algebra.trdeg C K = ℵ₀ :=
    reserve_trdeg hK (hq i) s hZ (by intro n; change ¬ Z n % 3 ≠ 2; dsimp [Z]; omega) hC
  obtain ⟨u, huA, huB⟩ := extend_amalgam ha hb φ ψ hjoin D
    (fun i p => by cases i; exact hA p.property; exact hfA ⟨p, p.property, rfl⟩)
    (fun i p => hB i p.property) hD
  let v := u⁻¹ * f
  refine ⟨fun i => if i then A else B, fun i => if i then v else u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact closedHull_closed _
    · exact closedHull_closed _
  · intro i
    cases i
    · exact hb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_eq_aleph0 _)
    · exact ha.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_eq_aleph0 _)
  · intro i
    cases i
    · exact hD false B (hB false)
    · exact hD false A hA
  · intro i p hp
    cases i
    · exact huB ⟨p, hp⟩
    · change u.symm (f p) = p
      exact u.symm_apply_eq.mpr (huA ⟨p, hp⟩).symm
  · change f = u * (u⁻¹ * f)
    simp

/-- Every automorphism is a product of two conjugates with the prescribed level bound. -/
theorem factor_into_level_bound_conjugates
    {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsAlgClosed K]
    (hK : Algebra.trdeg k K = ℵ₀)
    (F : ℕ → IntermediateField k K)
    (hF : Monotone F)
    (hAlg : ∀ n, IsAlgClosed (F n))
    (cover : ∀ x : K, ∃ n, x ∈ F n)
    (htr0 : Algebra.trdeg k (F 0) = ℵ₀)
    (htrStep : ∀ n, letI := (IntermediateField.inclusion (hF (Nat.le_succ n))).toRingHom.toAlgebra
      Algebra.trdeg (F n) (F (n + 1)) = ℵ₀)
    (f : K ≃ₐ[k] K) :
    ∃ u v c d : K ≃ₐ[k] K,
      (∀ x ∈ F 0, u x = x) ∧
      (∀ n x, x ∈ F n → u.symm x ∈ F (n + 1)) ∧
      (∀ x ∈ F 0, v x = x) ∧
      (∀ n x, x ∈ F n → v.symm x ∈ F (n + 1)) ∧
      f = (c * u * c⁻¹) * (d * v * d⁻¹) := by
  classical
  obtain ⟨B, w, hB, hBk, hKB, hw, hf⟩ := factor_two_pointwise_fixers hK f
  choose G hG hclosed hcover hfix hstep hG0 hGs using fun i =>
    exists_matching_filtration_of_fix hK (B i) (hB i) (hBk i) (hKB i) (w i) (hw i)
  choose c hc using fun i =>
    filtration_equiv_of_trdeg F (G i) hF (hG i) hAlg (hclosed i) cover (hcover i)
      (htr0.trans (hG0 i).symm) (fun n => (htrStep n).trans (hGs i n).symm)
  obtain ⟨u, v, hu0, hu, hv0, hv, he⟩ :=
    factor_of_matching_filtrations F G w c hc hfix hstep
  exact ⟨u, v, c false, c true, hu0, hu, hv0, hv, hf.trans he⟩

end
end Filtration

end Factor

theorem h2_main : OMA.R_mo_130401_R1.H2 := by
  intro k K _ _ _ _ _ hK g hmove
  obtain ⟨F, hF, s, hAlg, cover, hs, shift, htr0, htrStep⟩ :=
    Shift.exists_normal_exhausting_shift_with_trdeg hK g hmove
  exact Swindle.normal_eq_top_of_level_bound_factorization
    (Subgroup.normalClosure ({g} : Set (K ≃ₐ[k] K))) F hF cover s hs shift
    (fun f => Factor.factor_into_level_bound_conjugates hK F hF hAlg cover htr0 htrStep f)

end OMA.Sol_mo_130401_R1_H2

theorem OMA.solution : OMA.R_mo_130401_R1.H2 :=
  OMA.Sol_mo_130401_R1_H2.h2_main
