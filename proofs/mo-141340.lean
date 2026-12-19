import OMAStatements.S_mo_141340

open OMA.S_mo_141340
open Polynomial

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_141340.main := by
  classical
  intro ℓ _ f hf hd m b Λ hinc hstable v
  let R := ℤ_[ℓ]
  let K := ℚ_[ℓ]
  let g := f.map (algebraMap R K)
  have hg : g.Monic := hf.map _
  have hdeg : g.natDegree = f.natDegree := hf.natDegree_map _
  have hn : 0 < g.natDegree := hdeg.symm ▸ hd
  let A := RationalOrder ℓ f
  let a : Module.Basis (Fin g.natDegree) K A := AdjoinRoot.powerBasisAux' hg
  have apow (i : Fin g.natDegree) : a i = AdjoinRoot.root g ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hg).basis_eq_pow i
  let t : Fin g.natDegree := ⟨g.natDegree - 1, by omega⟩
  let τ : A →ₗ[K] K := a.coord t
  let S := (algebraMap R K).range
  let I := (integralOrderMap ℓ f).range
  have root_mem (i : Fin g.natDegree) : a i ∈ I := by
    refine ⟨AdjoinRoot.root f ^ (i : ℕ), ?_⟩
    rw [map_pow]
    change (AdjoinRoot.map (algebraMap R K) f g (dvd_refl g) (AdjoinRoot.root f)) ^ (i : ℕ) = _
    rw [AdjoinRoot.map_root]
    exact ((AdjoinRoot.powerBasis' hg).basis_eq_pow i).symm
  have const_mem (r : R) : algebraMap K A (algebraMap R K r) ∈ I := by
    refine ⟨AdjoinRoot.of f r, ?_⟩
    change AdjoinRoot.map (algebraMap R K) f g (dvd_refl g) (AdjoinRoot.of f r) = _
    rw [AdjoinRoot.map_of]
    rfl
  have mapmk (p : R[X]) : integralOrderMap ℓ f (AdjoinRoot.mk f p) =
      AdjoinRoot.mk g (p.map (algebraMap R K)) := by
    change AdjoinRoot.map (algebraMap R K) f g (dvd_refl g) (AdjoinRoot.mk f p) = _
    rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_map]
    rfl
  have repr_mem (x : A) (hx : x ∈ I) (i : Fin g.natDegree) : a.repr x i ∈ S := by
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
    rw [mapmk]
    change (AdjoinRoot.modByMonicHom hg (AdjoinRoot.mk g (p.map (algebraMap R K)))).coeff i ∈ S
    rw [AdjoinRoot.modByMonicHom_mk, ← Polynomial.map_modByMonic (algebraMap R K) hf, coeff_map]
    exact (algebraMap R K).mem_range_self _
  have integral_of_repr (x : A) (hx : ∀ i, a.repr x i ∈ S) : x ∈ I := by
    rw [← a.sum_repr x]
    apply I.sum_mem
    intro i _
    obtain ⟨r, hr⟩ := hx i
    rw [← hr, Algebra.smul_def]
    exact I.mul_mem (const_mem r) (root_mem i)
  have τ_mem (x : A) (hx : x ∈ I) : τ x ∈ S := repr_mem x hx t
  have tau_pow (i j : Fin g.natDegree) (hij : (i : ℕ) + (j : ℕ) < g.natDegree) :
      τ (a i * a j) = if (i : ℕ) + (j : ℕ) = t.val then 1 else 0 := by
    let k : Fin g.natDegree := ⟨i.val + j.val, hij⟩
    have e : a i * a j = a k := by
      rw [apow, apow, apow, ← pow_add]
    rw [e]
    change a.repr (a k) t = _
    rw [a.repr_self_apply]
    simp [k, Fin.ext_iff]
  have triangular (G : AddSubgroup K) (x : A)
      (h : ∀ j, τ (x * a j) ∈ G)
      (hmul : ∀ k j : Fin g.natDegree, ∀ z ∈ G, z * τ (a k * a j) ∈ G) :
      ∀ i, a.repr x i ∈ G := by
    suffices hh : ∀ n : ℕ, ∀ i : Fin g.natDegree, g.natDegree - 1 - i.val = n →
        a.repr x i ∈ G from fun i => hh _ i rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      let j : Fin g.natDegree := ⟨g.natDegree - 1 - i.val, by have := i.isLt; omega⟩
      have hji : i.val + j.val = t.val := by
        have := i.isLt
        dsimp [j, t]
        omega
      have e : τ (x * a j) = ∑ k : Fin g.natDegree, a.repr x k * τ (a k * a j) := by
        calc
          τ (x * a j) = τ ((∑ k : Fin g.natDegree, a.repr x k • a k) * a j) :=
            congrArg (fun z : A => τ (z * a j)) (a.sum_repr x).symm
          _ = _ := by
            rw [Finset.sum_mul, map_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [smul_mul_assoc, map_smul, smul_eq_mul]
      have hsum := h j
      rw [e, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
      have hdiag : τ (a i * a j) = 1 := by
        rw [tau_pow i j (by rw [hji]; exact t.isLt), if_pos hji]
      rw [hdiag, mul_one] at hsum
      have hoff : (∑ k ∈ Finset.univ.erase i, a.repr x k * τ (a k * a j)) ∈ G := by
        apply G.sum_mem
        intro k hk
        have hki := (Finset.mem_erase.mp hk).1
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · have hlt' : k.val < i.val := hlt
          rw [tau_pow k j (by have := t.isLt; omega), if_neg (by omega), mul_zero]
          exact G.zero_mem
        · have hgt' : i.val < k.val := hgt
          exact hmul k j _ (ih _ (by have := k.isLt; omega) k rfl)
      simpa using G.sub_mem hsum hoff
  have test (x : A) (h : ∀ j, τ (x * a j) ∈ S) : x ∈ I := by
    apply integral_of_repr
    exact triangular S.toAddSubgroup x h (fun k j z hz =>
      S.mul_mem hz (τ_mem _ (I.mul_mem (root_mem k) (root_mem j))))
  let B : A →ₗ[K] Module.Dual K A := (LinearMap.mul K A).compr₂ τ
  have B_apply (x y : A) : B x y = τ (x * y) := rfl
  haveI : FiniteDimensional K A := Module.Finite.of_basis b
  have hsurj : Function.Surjective B := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := A)).symm).mp
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro x hx
    have hx' : B x = 0 := LinearMap.mem_ker.mp hx
    have hh : ∀ j, τ (x * a j) ∈ (⊥ : AddSubgroup K) := by
      intro j
      rw [← B_apply, hx']
      exact AddSubgroup.zero_mem _
    have hc := triangular (⊥ : AddSubgroup K) x hh (by
      intro k j z hz
      have hz' : z = 0 := hz
      simp [hz'])
    have hz : x = 0 := by
      apply a.repr.injective
      ext i
      simpa using hc i
    simpa [hz]
  have hΛ (x : A) : x ∈ Λ ↔ ∀ i, b.repr x i ∈ S := by
    exact b.mem_span_iff_repr_mem R x
  constructor
  · intro hv c hc
    exact hc v hv
  · intro hv
    apply (hΛ v).2
    intro i
    obtain ⟨c, hc⟩ := hsurj (b.coord i)
    have he (y : A) : τ (c * y) = b.repr y i := by
      rw [← B_apply, hc]
      rfl
    have hcy (y : A) (hy : y ∈ Λ) : c * y ∈ I := by
      apply test
      intro j
      rw [mul_assoc, he]
      apply (hΛ _).1
      rw [mul_comm]
      exact hstable (a j) (root_mem j) y hy
    rw [← he]
    exact τ_mem _ (hv c hcy)
