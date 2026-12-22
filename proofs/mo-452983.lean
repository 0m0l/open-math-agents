/-
SPDX-License-Identifier: Apache-2.0
Lean statement credited to Sudharsan Rajendiran, from MathOverflow question 452983.
Proof by @xor2k (Michael), from lefttosolve2/open-math-agents PR #183226.
Source head: f99059c6c9c38c63b73dd96eb2484a3240d236cd.
-/
import OMAStatements.S_mo_452983
import Mathlib

/-!
The Cartan weights of a representation of the symplectic Lie algebra are invariant under
signed permutations. In dimension at most `2*m + 2` with `m ≥ 3`, the short and long root
operators force the nonzero weights to be the signed coordinate weights. Each positive
coordinate weight space contains the image of the corresponding long root operator. A
nonzero skew-symmetric matrix has rank at least two, so the dimension is at least `3*m`.
-/

open scoped Matrix BigOperators DirectSum
open Function Module Set

namespace OMA.Mo452983

local instance (priority := 100) {R : Type*} [Ring R] : LieRing R :=
  LieRing.ofAssociativeRing

noncomputable section

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private def weightSpace (A : ι → End ℂ V) (w : ι → ℂ) : Submodule ℂ V :=
  ⨅ i, (A i).maxGenEigenspace (w i)

private abbrev Weights (A : ι → End ℂ V) := {w : ι → ℂ // weightSpace A w ≠ ⊥}

omit [FiniteDimensional ℂ V] in
private lemma mapsTo_weightSpace (A : ι → End ℂ V)
    (hc : ∀ i j, Commute (A i) (A j)) (i : ι) (w : ι → ℂ) :
    MapsTo (A i) (weightSpace A w) (weightSpace A w) := by
  intro v hv
  change v ∈ weightSpace A w at hv
  change A i v ∈ weightSpace A w
  simp only [weightSpace, Submodule.mem_iInf] at hv ⊢
  exact fun j => End.mapsTo_maxGenEigenspace_of_comm (hc j i) _ (hv j)

omit [FiniteDimensional ℂ V] in
private lemma weightSpace_indep (A : ι → End ℂ V)
    (hc : ∀ i j, Commute (A i) (A j)) :
    iSupIndep (weightSpace A) :=
  End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A
    (fun i j z => End.mapsTo_maxGenEigenspace_of_comm (hc j i) z)

private lemma weightSpace_span (A : ι → End ℂ V)
    (hc : ∀ i j, Commute (A i) (A j)) :
    ⨆ w, weightSpace A w = ⊤ :=
  End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    A (fun i j _ => hc i j) (fun i => (A i).iSup_maxGenEigenspace_eq_top)

private lemma weights_finite (A : ι → End ℂ V)
    (hc : ∀ i j, Commute (A i) (A j)) : Finite (Weights A) := by
  classical
  have hw (w : Weights A) : ∃ v ∈ weightSpace A w.1, v ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot w.2
  choose v hv hn using hw
  exact (((weightSpace_indep A hc).comp Subtype.val_injective).linearIndependent _ hv hn).finite

omit [FiniteDimensional ℂ V] in
private lemma weight_shift {A : ι → End ℂ V} {X : End ℂ V} {a w : ι → ℂ}
    (hX : ∀ i, A i * X - X * A i = a i • X) :
    MapsTo X (weightSpace A w) (weightSpace A (w + a)) := by
  intro v hv
  change v ∈ weightSpace A w at hv
  change X v ∈ weightSpace A (w + a)
  rw [weightSpace, End.mem_iInf_maxGenEigenspace_iff] at hv
  rw [weightSpace, End.mem_iInf_maxGenEigenspace_iff]
  intro i
  obtain ⟨k, hk⟩ := hv i
  have h : SemiconjBy X (A i - w i • 1) (A i - (w i + a i) • 1) := by
    change X * (A i - w i • 1) = (A i - (w i + a i) • 1) * X
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, add_smul]
    have hh := sub_eq_iff_eq_add.mp (hX i)
    rw [hh]
    abel
  refine ⟨k, ?_⟩
  have he := LinearMap.congr_fun (h.pow_right k).eq v
  simpa only [Pi.add_apply, End.mul_apply, hk, map_zero] using he.symm

private lemma root_occurs {A : ι → End ℂ V} (hc : ∀ i j, Commute (A i) (A j))
    {X : End ℂ V} {a : ι → ℂ} (hX : ∀ i, A i * X - X * A i = a i • X)
    (hx : X ≠ 0) : ∃ w, weightSpace A w ≠ ⊥ ∧ weightSpace A (w + a) ≠ ⊥ := by
  by_contra! h
  apply hx
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← weightSpace_span A hc, iSup_le_iff]
  intro w v hv
  change X v = 0
  by_cases hw : weightSpace A w = ⊥
  · rw [hw, Submodule.mem_bot] at hv
    simp [hv]
  · have hm := weight_shift (w := w) hX hv
    change X v ∈ weightSpace A (w + a) at hm
    rwa [h w hw, Submodule.mem_bot] at hm

omit [FiniteDimensional ℂ V] in
private lemma eigen_mem_weightSpace {A : ι → End ℂ V} {v : V} {w : ι → ℂ}
    (hv : ∀ i, A i v = w i • v) : v ∈ weightSpace A w := by
  rw [weightSpace, End.mem_iInf_maxGenEigenspace_iff]
  exact fun i => ⟨1, by simp [hv i]⟩

omit [FiniteDimensional ℂ V] in
private lemma exists_eigenvector {ι : Type*} [Fintype ι] {A : ι → End ℂ V}
    (hc : ∀ i j, Commute (A i) (A j)) {w : ι → ℂ} (hw : weightSpace A w ≠ ⊥) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, A i v = w i • v := by
  classical
  suffices ∀ s : Finset ι, ∃ v ∈ weightSpace A w, v ≠ 0 ∧ ∀ i ∈ s, A i v = w i • v by
    obtain ⟨v, _, hn, hv⟩ := this Finset.univ
    exact ⟨v, hn, fun i => hv i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
      exact ⟨v, hv, hn, by simp⟩
  | @insert j s hj ih =>
      obtain ⟨v, hv, hn, he⟩ := ih
      let D : End ℂ V := A j - w j • 1
      obtain ⟨k, hk⟩ := (End.mem_iInf_maxGenEigenspace_iff A w v).mp hv j
      obtain ⟨p, hp, hp'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
        (p := fun k => (D ^ k) v = 0) (by simpa using hn) ⟨k, hk⟩
      have hm : MapsTo D (weightSpace A w) (weightSpace A w) :=
        fun u hu => (weightSpace A w).sub_mem (mapsTo_weightSpace A hc j w hu)
          ((weightSpace A w).smul_mem _ hu)
      refine ⟨(D ^ p) v, ?_, hp, ?_⟩
      · change (D ^ p) v ∈ (weightSpace A w : Set V)
        simpa only [End.coe_pow] using hm.iterate p hv
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rw [pow_succ', End.mul_apply] at hp'
          exact sub_eq_zero.mp hp'
        · have hd : Commute (A i) D :=
            (hc i j).sub_right ((Commute.one_right _).smul_right _)
          have hh := LinearMap.congr_fun (hd.pow_right p).eq v
          simpa only [End.mul_apply, he i hi, map_smul] using hh

omit [FiniteDimensional ℂ V] in
private lemma eigen_shift_pow {A : ι → End ℂ V} {X : End ℂ V} {a w : ι → ℂ} {v : V}
    (hX : ∀ i, A i * X - X * A i = a i • X)
    (hv : ∀ i, A i v = w i • v) (k : ℕ) (i : ι) :
    A i ((X ^ k) v) = (w + (k : ℂ) • a) i • (X ^ k) v := by
  induction k with
  | zero => simpa using hv i
  | succ k ih =>
      have hh (u : V) : A i (X u) = X (A i u) + a i • X u :=
        by
          simpa only [End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, add_comm] using
            LinearMap.congr_fun (sub_eq_iff_eq_add.mp (hX i)) u
      rw [pow_succ', End.mul_apply, hh, ih, map_smul, ← add_smul]
      congr 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
      ring

/-- Raise a weight vector to the top of an `sl₂` string and lower it to the reflected weight. -/
private lemma reflect_weight_of_nonneg {A : ι → End ℂ V}
    (hc : ∀ i j, Commute (A i) (A j)) {H E F : End ℂ V} (t : IsSl2Triple H E F)
    {a w : ι → ℂ} (ha : a ≠ 0)
    (hE : ∀ i, A i * E - E * A i = a i • E)
    (hF : ∀ i, A i * F - F * A i = (-a) i • F)
    {v : V} {μ : ℂ} (hv : ∀ i, A i v = w i • v) (hn : v ≠ 0)
    (hH : H v = μ • v) (hμ : 0 ≤ μ.re) :
    weightSpace A (w - μ • a) ≠ ⊥ := by
  have hex : ∃ k : ℕ, (E ^ k) v = 0 := by
    by_contra! h
    let _ := weights_finite A hc
    let g (k : ℕ) : Weights A :=
      ⟨w + (k : ℂ) • a, fun hb =>
        h k ((Submodule.mem_bot ℂ).mp
          (hb ▸ eigen_mem_weightSpace (eigen_shift_pow hE hv k)))⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    have hg : Injective g := by
      intro k l hkl
      have hh := congrFun (congrArg Subtype.val hkl) i
      change w i + (k : ℂ) * a i = w i + (l : ℂ) * a i at hh
      exact Nat.cast_injective (mul_right_cancel₀ hi (add_left_cancel hh))
    let _ := Finite.of_injective g hg
    exact not_finite ℕ
  obtain ⟨p, hp, hp'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (E ^ k) v = 0) (by simpa using hn) hex
  have prim : t.HasPrimitiveVectorWith ((E ^ p) v) (μ + 2 * p : ℂ) := by
    refine ⟨hp, ?_, ?_⟩
    · simpa only [LieModule.toEnd_module_end, LieHom.id_apply] using
        (t.lie_h_pow_toEnd_e (show ⁅H, v⁆ = μ • v from hH) p)
    · change E ((E ^ p) v) = 0
      simpa only [pow_succ', End.mul_apply] using hp'
  obtain ⟨r, hr⟩ := prim.exists_nat
  have hpr : p ≤ r := by
    have he := congrArg Complex.re hr
    simp at he
    exact_mod_cast (show (p : ℝ) ≤ r by linarith)
  have hz : (F ^ (r - p)) ((E ^ p) v) ≠ 0 := by
    simpa only [LieModule.toEnd_module_end, LieHom.id_apply] using
      prim.pow_toEnd_f_ne_zero_of_eq_nat hr (Nat.sub_le r p)
  have he := eigen_shift_pow hF (eigen_shift_pow hE hv p) (r - p)
  have hw : w + (p : ℂ) • a + ((r - p : ℕ) : ℂ) • -a = w - μ • a := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Nat.cast_sub hpr]
    linear_combination a i * hr
  rw [hw] at he
  intro hb
  exact hz ((Submodule.mem_bot ℂ).mp (hb ▸ eigen_mem_weightSpace he))

private lemma reflect_weight [Fintype ι] {A : ι → End ℂ V}
    (hc : ∀ i j, Commute (A i) (A j)) {H E F : End ℂ V} (t : IsSl2Triple H E F)
    {a w : ι → ℂ} (ha : a ≠ 0)
    (hE : ∀ i, A i * E - E * A i = a i • E)
    (hF : ∀ i, A i * F - F * A i = (-a) i • F)
    {μ : ℂ} (hH : ∀ v, (∀ i, A i v = w i • v) → H v = μ • v)
    (hw : weightSpace A w ≠ ⊥) : weightSpace A (w - μ • a) ≠ ⊥ := by
  obtain ⟨v, hn, hv⟩ := exists_eigenvector hc hw
  rcases le_total 0 μ.re with h | h
  · exact reflect_weight_of_nonneg hc t ha hE hF hv hn (hH v hv) h
  · have hh : (-H) v = (-μ) • v := by simp [hH v hv, neg_smul]
    have := reflect_weight_of_nonneg hc t.symm (neg_ne_zero.mpr ha) hF
      (by simpa using hE) hv hn hh (by simpa using h)
    simpa only [smul_neg, neg_smul, neg_neg] using this

section Symplectic

open Matrix LieAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Sp (I : Type*) [Fintype I] [DecidableEq I] := Symplectic.sp I ℂ

private abbrev unit (i j : I) := Matrix.single i j (1 : ℂ)

omit [Fintype I] [DecidableEq I] in
private lemma blocks_sub (A B C D E F G H : Matrix I I ℂ) :
    fromBlocks A B C D - fromBlocks E F G H =
      fromBlocks (A - E) (B - F) (C - G) (D - H) := by
  ext (i | i) (j | j) <;> rfl

private def blockDiag (B : Matrix I I ℂ) : Sp I :=
  ⟨fromBlocks B 0 0 (-Bᵀ), by
    change _ ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (fromBlocks B 0 0 (-Bᵀ))ᵀ * Matrix.J I ℂ =
      Matrix.J I ℂ * (-fromBlocks B 0 0 (-Bᵀ))
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]⟩

private def longPos (i : I) : Sp I :=
  ⟨fromBlocks 0 (unit i i) 0 0, by
    change _ ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (fromBlocks 0 (unit i i) 0 0)ᵀ * Matrix.J I ℂ =
      Matrix.J I ℂ * (-fromBlocks 0 (unit i i) 0 0)
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]⟩

private def longNeg (i : I) : Sp I :=
  ⟨fromBlocks 0 0 (unit i i) 0, by
    change _ ∈ skewAdjointMatricesLieSubalgebra (Matrix.J I ℂ)
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    change (fromBlocks 0 0 (unit i i) 0)ᵀ * Matrix.J I ℂ =
      Matrix.J I ℂ * (-fromBlocks 0 0 (unit i i) 0)
    simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg]⟩

private abbrev cartan (i : I) : Sp I := blockDiag (unit i i)

private abbrev short (i j : I) : Sp I := blockDiag (unit i j)

private def coord (i : I) : I → ℂ := fun j => if j = i then 1 else 0

private lemma cartan_comm (i j : I) : ⁅cartan i, cartan j⁆ = 0 := by
  by_cases h : i = j
  · subst j
    exact lie_self _
  · apply Subtype.ext
    change (fromBlocks (unit i i) 0 0 (-(unit i i)ᵀ)) * (fromBlocks (unit j j) 0 0 (-(unit j j)ᵀ)) -
      (fromBlocks (unit j j) 0 0 (-(unit j j)ᵀ)) * (fromBlocks (unit i i) 0 0 (-(unit i i)ᵀ)) = 0
    simp [fromBlocks_multiply, h, Ne.symm h]

private lemma cartan_longPos (i j : I) :
    ⁅cartan i, longPos j⁆ = ((2 : ℂ) • coord j) i • longPos j := by
  apply Subtype.ext
  change fromBlocks (unit i i) 0 0 (-(unit i i)ᵀ) * fromBlocks 0 (unit j j) 0 0 -
    fromBlocks 0 (unit j j) 0 0 * fromBlocks (unit i i) 0 0 (-(unit i i)ᵀ) =
      ((2 : ℂ) • coord j) i • fromBlocks 0 (unit j j) 0 0
  rcases eq_or_ne i j with rfl | hij
  · simp [fromBlocks_multiply, blocks_sub, two_smul, coord, fromBlocks_add]
  · simp [fromBlocks_multiply, hij, hij.symm, coord]

private lemma cartan_longNeg (i j : I) :
    ⁅cartan i, longNeg j⁆ = (-((2 : ℂ) • coord j)) i • longNeg j := by
  apply Subtype.ext
  change fromBlocks (unit i i) 0 0 (-(unit i i)ᵀ) * fromBlocks 0 0 (unit j j) 0 -
    fromBlocks 0 0 (unit j j) 0 * fromBlocks (unit i i) 0 0 (-(unit i i)ᵀ) =
      (-((2 : ℂ) • coord j)) i • fromBlocks 0 0 (unit j j) 0
  rcases eq_or_ne i j with rfl | hij
  · simp [fromBlocks_multiply, fromBlocks_neg, two_smul, coord,
      add_smul, sub_eq_add_neg, fromBlocks_add]
  · simp [fromBlocks_multiply, hij, hij.symm, coord]

private lemma lie_blockDiag (B C : Matrix I I ℂ) :
    ⁅blockDiag B, blockDiag C⁆ = blockDiag (B * C - C * B) := by
  apply Subtype.ext
  change fromBlocks B 0 0 (-Bᵀ) * fromBlocks C 0 0 (-Cᵀ) -
    fromBlocks C 0 0 (-Cᵀ) * fromBlocks B 0 0 (-Bᵀ) =
      fromBlocks (B * C - C * B) 0 0 (-(B * C - C * B)ᵀ)
  simp [fromBlocks_multiply, blocks_sub, Matrix.transpose_mul, neg_sub]

private lemma cartan_short (i j k : I) (hjk : j ≠ k) :
    ⁅cartan i, short j k⁆ = (coord j - coord k) i • short j k := by
  rw [lie_blockDiag]
  apply Subtype.ext
  change fromBlocks (unit i i * unit j k - unit j k * unit i i) 0 0
    (-(unit i i * unit j k - unit j k * unit i i)ᵀ) =
    (coord j - coord k) i • fromBlocks (unit j k) 0 0 (-(unit j k)ᵀ)
  rcases eq_or_ne i j with rfl | hij
  · simp [hjk, hjk.symm, coord]
  rcases eq_or_ne i k with rfl | hik
  · simp [hjk.symm, coord, fromBlocks_neg]
  · simp [hij, hik.symm, coord, hik]

private lemma cartan_ne_zero (i : I) : cartan i ≠ 0 := by
  intro h
  have hh := congrArg (fun M : Sp I => M.1 (Sum.inl i) (Sum.inl i)) h
  simp [blockDiag] at hh

private lemma cartan_sub_ne_zero (i j : I) (hij : i ≠ j) : cartan i - cartan j ≠ 0 := by
  intro h
  have hh := congrArg (fun M : Sp I => M.1 (Sum.inl i) (Sum.inl i)) h
  simp [blockDiag, Matrix.single, hij.symm] at hh

private lemma long_triple (i : I) : IsSl2Triple (cartan i) (longPos i) (longNeg i) where
  h_ne_zero := cartan_ne_zero i
  lie_e_f := by
    apply Subtype.ext
    change fromBlocks 0 (unit i i) 0 0 * fromBlocks 0 0 (unit i i) 0 -
      fromBlocks 0 0 (unit i i) 0 * fromBlocks 0 (unit i i) 0 0 =
      fromBlocks (unit i i) 0 0 (-(unit i i)ᵀ)
    simp [fromBlocks_multiply, blocks_sub]
  lie_h_e_nsmul := by rw [cartan_longPos]; simp [coord, two_smul]
  lie_h_f_nsmul := by rw [cartan_longNeg]; simp [coord, two_smul, add_smul]

private lemma short_triple (i j : I) (hij : i ≠ j) :
    IsSl2Triple (cartan i - cartan j) (short i j) (short j i) where
  h_ne_zero := cartan_sub_ne_zero i j hij
  lie_e_f := by
    rw [lie_blockDiag]
    apply Subtype.ext
    change fromBlocks (unit i j * unit j i - unit j i * unit i j) 0 0
      (-(unit i j * unit j i - unit j i * unit i j)ᵀ) =
      fromBlocks (unit i i) 0 0 (-(unit i i)ᵀ) -
        fromBlocks (unit j j) 0 0 (-(unit j j)ᵀ)
    simp [blocks_sub, Matrix.transpose_sub, neg_sub]
    abel
  lie_h_e_nsmul := by
    rw [sub_lie, cartan_short i i j hij, cartan_short j i j hij]
    simp [coord, hij, hij.symm, two_smul, sub_eq_add_neg, neg_smul]
  lie_h_f_nsmul := by
    rw [sub_lie, cartan_short i j i hij.symm, cartan_short j j i hij.symm]
    simp [coord, hij, hij.symm, two_smul, sub_eq_add_neg, neg_smul]

private lemma map_triple {L L' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L']
    [LieAlgebra ℂ L'] {H E F : L} (t : IsSl2Triple H E F) {g : L →ₗ⁅ℂ⁆ L'}
    (hg : Injective g) : IsSl2Triple (g H) (g E) (g F) where
  h_ne_zero := fun h => t.h_ne_zero (hg (h.trans g.map_zero.symm))
  lie_e_f := by rw [← g.map_lie, t.lie_e_f]
  lie_h_e_nsmul := by rw [← g.map_lie, t.lie_h_e_nsmul, map_nsmul]
  lie_h_f_nsmul := by rw [← g.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]

end Symplectic

section WeightCount

variable {I : Type*} [Fintype I] [DecidableEq I]

private def support (w : I → ℂ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => w i ≠ 0)

omit [DecidableEq I] in
@[simp] private lemma mem_support (w : I → ℂ) (i : I) : i ∈ support w ↔ w i ≠ 0 := by
  classical
  simp [support]

private def signed (w : I → ℂ) (b : I → Bool) : I → ℂ :=
  fun i => if b i then -w i else w i

omit [Fintype I] [DecidableEq I] in
@[simp] private lemma signed_false (w : I → ℂ) : signed w (fun _ => false) = w := by
  funext i
  simp [signed]

omit [Fintype I] [DecidableEq I] in
@[simp] private lemma signed_true (w : I → ℂ) : signed w (fun _ => true) = -w := by
  funext i
  simp [signed]

omit [DecidableEq I] in
private lemma support_signed (w : I → ℂ) (b : I → Bool) :
    support (signed w b) = support w := by
  ext i
  cases h : b i <;> simp [signed, h]

omit [DecidableEq I] in
private lemma support_perm (w : I → ℂ) (σ : Equiv.Perm I) :
    support (w ∘ σ.symm) = (support w).map σ.toEmbedding := by
  ext i
  simp only [mem_support, Function.comp_apply, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro h
    exact ⟨σ.symm i, h, σ.apply_symm_apply i⟩
  · rintro ⟨j, hj, rfl⟩
    simpa using hj

private def flipCoord (w : I → ℂ) (i : I) : I → ℂ :=
  fun j => if j = i then -w j else w j

private lemma signed_mem {P : (I → ℂ) → Prop}
    (hflip : ∀ w i, P w → P (flipCoord w i)) {w : I → ℂ} (hw : P w) (b : I → Bool) :
    P (signed w b) := by
  have aux (s : Finset I) : P (signed w (fun j => decide (j ∈ s))) := by
    induction s using Finset.induction_on with
    | empty =>
        convert hw using 1
        funext j
        simp [signed]
    | @insert i s hi ih =>
        convert hflip _ i ih using 1
        funext j
        by_cases h : j = i
        · subst j
          simp [signed, flipCoord, hi]
        · simp [signed, flipCoord, h]
  simpa [signed] using aux (Finset.univ.filter (fun i => b i))

private lemma perm_mem {P : (I → ℂ) → Prop}
    (hswap : ∀ w i j, i ≠ j → P w → P (w ∘ Equiv.swap i j))
    {w : I → ℂ} (hw : P w) (σ : Equiv.Perm I) : P (w ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact hw
  | mul_swap σ i j hij ih =>
      exact hswap _ i j hij ih

omit [Fintype I] [DecidableEq I] in
private lemma signed_eq_imp {w : I → ℂ} {b c : I → Bool}
    (h : signed w b = signed w c) {i : I} (hi : w i ≠ 0) : b i = c i := by
  have he := congrFun h i
  cases hb : b i <;> cases hc : c i <;> simp [signed, hb, hc] at he ⊢
  · exact hi (by linear_combination he / 2)
  · exact hi (by linear_combination -he / 2)

/-- Each support of the same size occurs, and each nonzero coordinate has two signs. -/
private lemma orbit_bound {P : (I → ℂ) → Prop} [Fintype {w // P w}]
    (hflip : ∀ w i, P w → P (flipCoord w i))
    (hperm : ∀ w (σ : Equiv.Perm I), P w → P (w ∘ σ))
    {w : I → ℂ} (hw : P w) :
    (Fintype.card I).choose (support w).card * 2 ^ (support w).card ≤
      Fintype.card {w // P w} := by
  classical
  let k := (support w).card
  let S := {s : Finset I // s.card = k}
  have hS (s : S) : ∃ v, P v ∧ support v = s.1 := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (support w) s.1 s.2.symm
    exact ⟨w ∘ σ.symm, hperm _ _ hw, (support_perm w σ).trans hσ⟩
  choose v hv hs using hS
  let enum (s : S) : s.1 ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using s.2)
  let extend (s : S) (b : Fin k → Bool) (i : I) :=
    if hi : i ∈ s.1 then b (enum s ⟨i, hi⟩) else false
  let g : S × (Fin k → Bool) → {w // P w} :=
    fun z => ⟨signed (v z.1) (extend z.1 z.2), signed_mem hflip (hv z.1) _⟩
  have hg : Injective g := by
    rintro ⟨s, b⟩ ⟨t, c⟩ h
    have hh := congrArg Subtype.val h
    change signed (v s) (extend s b) = signed (v t) (extend t c) at hh
    have hst := congrArg support hh
    simp only [support_signed, hs] at hst
    have hst' : s = t := Subtype.ext hst
    subst t
    congr 1
    funext j
    let x := (enum s).symm j
    have hx : v s x ≠ 0 := (mem_support _ _).mp ((hs s).symm ▸ x.2)
    have hbc := signed_eq_imp hh hx
    simpa [extend, x, (enum s).apply_symm_apply j] using hbc
  simpa [S, k, Fintype.card_prod, Fintype.card_fun] using Fintype.card_le_of_injective g hg

private lemma le_choose_of_pos_of_lt {m k : ℕ} (hk : 0 < k) (hm : k < m) :
    m ≤ m.choose k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      cases j with
      | zero => simp
      | succ j =>
          rw [Nat.choose_succ_succ]
          have h₁ := ih (k := j + 1) (by omega) (by omega)
          have h₂ := Nat.choose_pos (n := m) (k := j + 2) (by omega)
          change 0 < m.choose (j + 1).succ at h₂
          omega

private lemma two_mul_add_two_lt_pow {m : ℕ} (hm : 4 ≤ m) : 2 * m + 2 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases h : 4 ≤ m
      · rw [pow_succ]
        have := ih h
        omega
      · have : m = 3 := by omega
        subst m
        decide

private lemma support_small {m k d : ℕ} (hm : 3 ≤ m) (hk : k ≤ m)
    (hd : m.choose k * 2 ^ k ≤ d) (hd' : d ≤ 2 * m + 2) :
    k ≤ 1 ∨ (m = 3 ∧ k = m) := by
  by_contra! h
  by_cases he : k = m
  · subst k
    simp only [Nat.choose_self, one_mul] at hd
    have hh : 4 ≤ m := by omega
    have := two_mul_add_two_lt_pow hh
    omega
  · have hh := le_choose_of_pos_of_lt (k := k) (m := m) (by omega) (by omega)
    have hpow : 4 ≤ 2 ^ k := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k)
    have := Nat.mul_le_mul hh hpow
    omega

private lemma differ_by_nonzero {x y a d : ℂ} (hx : x = a ∨ x = -a)
    (hy : y = a ∨ y = -a) (h : x + d = y) (hd : d ≠ 0) : d = 2 * a ∨ d = -(2 * a) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at h
  · exact (hd (by linear_combination h)).elim
  · right
    linear_combination h
  · left
    linear_combination h
  · exact (hd (by linear_combination h)).elim

/-- In rank three, a weight of full support would exhaust the eight available weights
by sign changes alone, allowing at most one nonzero difference up to sign at each coordinate. -/
private lemma not_full_support {P : (I → ℂ) → Prop} [Fintype {w // P w}]
    (hflip : ∀ w i, P w → P (flipCoord w i))
    (hcard : Fintype.card {w // P w} ≤ 8) (hm : Fintype.card I = 3)
    {w : I → ℂ} (hw : P w) (hf : (support w).card = Fintype.card I)
    {i : I} (h₁ : ∃ u v, P u ∧ P v ∧ u i + 1 = v i)
    (h₂ : ∃ u v, P u ∧ P v ∧ u i + 2 = v i) : False := by
  have hn (j : I) : w j ≠ 0 := by
    have hu : support w = Finset.univ := Finset.eq_univ_of_card _ hf
    exact (mem_support w j).mp (by rw [hu]; exact Finset.mem_univ j)
  let g (b : I → Bool) : {v // P v} := ⟨signed w b, signed_mem hflip hw b⟩
  have hg : Injective g := fun b c h => funext fun j => signed_eq_imp (congrArg Subtype.val h) (hn j)
  have hc : Fintype.card (I → Bool) = 8 := by simp [hm]
  have hle := Fintype.card_le_of_injective g hg
  have hs : Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg, by omega⟩ |>.2
  have ht (v : I → ℂ) (hv : P v) : v i = w i ∨ v i = -w i := by
    obtain ⟨b, hb⟩ := hs ⟨v, hv⟩
    have he : signed w b i = v i := congrFun (congrArg Subtype.val hb) i
    cases h : b i <;> simp [signed, h] at he
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  obtain ⟨u, v, hu, hv, he⟩ := h₁
  obtain ⟨x, y, hx, hy, he'⟩ := h₂
  have p := differ_by_nonzero (ht u hu) (ht v hv) he one_ne_zero
  have q := differ_by_nonzero (ht x hx) (ht y hy) he' (by norm_num)
  rcases p with p | p <;> rcases q with q | q
  · have : (2 : ℂ) = 1 := by linear_combination q - p
    norm_num at this
  · have : (2 : ℂ) = -1 := by linear_combination q + p
    norm_num at this
  · have : (2 : ℂ) = -1 := by linear_combination q + p
    norm_num at this
  · have : (2 : ℂ) = 1 := by linear_combination q - p
    norm_num at this

private lemma eq_smul_coord {w : I → ℂ} (hs : (support w).card ≤ 1) {i : I}
    (hi : w i ≠ 0) : w = w i • coord i := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [coord]
  · have hz : w j = 0 := by
      by_contra hn
      exact hj (Finset.card_le_one_iff.mp hs ((mem_support w j).mpr hn)
        ((mem_support w i).mpr hi))
    simp [coord, hj, hz]

private def axis (a : ℂ) (p : I × Bool) : I → ℂ :=
  (if p.2 then -a else a) • coord p.1

omit [Fintype I] in
@[simp] private lemma axis_apply_self (a : ℂ) (i : I) (b : Bool) :
    axis a (i, b) i = (if b then -a else a) := by simp [axis, coord]

omit [Fintype I] in
private lemma axis_apply_ne (a : ℂ) (i j : I) (b : Bool) (h : j ≠ i) :
    axis a (i, b) j = 0 := by simp [axis, coord, h]

omit [Fintype I] in
private lemma axis_injective {a : ℂ} (ha : a ≠ 0) : Injective (axis (I := I) a) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hi := congrFun h i
  have hij : i = j := by
    by_contra hn
    rw [axis_apply_self, axis_apply_ne _ _ _ _ hn] at hi
    cases b <;> simp [ha] at hi
  subst j
  rw [axis_apply_self, axis_apply_self] at hi
  have hbc : b = c := by
    cases b <;> cases c <;> simp at hi ⊢
    · exact ha (by linear_combination hi / 2)
    · exact ha (by linear_combination -hi / 2)
  rw [hbc]

omit [Fintype I] in
private lemma axis_ne (a : ℂ) (ha : a ≠ 1) (ha' : a ≠ -1) (p q : I × Bool) :
    axis 1 p ≠ axis a q := by
  rcases p with ⟨i, b⟩
  rcases q with ⟨j, c⟩
  intro h
  have he := congrFun h i
  by_cases hij : i = j
  · subst j
    rw [axis_apply_self, axis_apply_self] at he
    cases b <;> cases c <;> simp at he
    · exact ha he.symm
    · exact ha' (by linear_combination he)
    · exact ha' he.symm
    · exact ha he.symm
  · rw [axis_apply_self, axis_apply_ne _ _ _ _ hij] at he
    cases b <;> norm_num at he

private lemma axis_mem {P : (I → ℂ) → Prop}
    (hflip : ∀ w i, P w → P (flipCoord w i))
    (hperm : ∀ w (σ : Equiv.Perm I), P w → P (w ∘ σ))
    {a : ℂ} {i : I} (h : P (a • coord i)) (p : I × Bool) : P (axis a p) := by
  rcases p with ⟨j, b⟩
  have he : (a • coord i) ∘ Equiv.swap j i = a • coord j := by
    funext k
    have hk : Equiv.swap j i k = i ↔ k = j := by
      constructor
      · intro hh
        exact (Equiv.swap j i).injective (hh.trans (Equiv.swap_apply_left j i).symm)
      · intro hkj
        rw [hkj]
        exact Equiv.swap_apply_left j i
    simp [coord, hk]
  have hp := hperm _ (Equiv.swap j i) h
  rw [he] at hp
  cases b
  · simpa [axis] using hp
  · simpa [axis, neg_smul] using signed_mem hflip hp (fun _ => true)

private lemma axis_one_occurs {P : (I → ℂ) → Prop}
    (hflip : ∀ w i, P w → P (flipCoord w i)) (hsmall : ∀ w, P w → (support w).card ≤ 1)
    {i j : I} (hij : i ≠ j) {w : I → ℂ} (hw : P w) (hv : P (w + (coord i - coord j))) :
    P ((1 : ℂ) • coord j) := by
  let v := w + (coord i - coord j)
  have vi : v i = w i + 1 := by simp [v, coord, hij]
  have vj : v j = w j - 1 := by simp [v, coord, hij.symm, sub_eq_add_neg]
  by_cases hi : w i = 0
  · have hvi : v i ≠ 0 := by simp [vi, hi]
    have hve := eq_smul_coord (hsmall v hv) hvi
    have hvj : v j = 0 := by
      simpa [coord, hij.symm] using congrFun hve j
    have hwj : w j = 1 := by linear_combination hvj - vj
    have hwe := eq_smul_coord (hsmall w hw) (hwj.symm ▸ one_ne_zero)
    rwa [hwe, hwj] at hw
  · have hwe := eq_smul_coord (hsmall w hw) hi
    have hwj : w j = 0 := by
      simpa [coord, hij.symm] using congrFun hwe j
    have hvj : v j ≠ 0 := by simp [vj, hwj]
    have hve := eq_smul_coord (hsmall v hv) hvj
    have hvv : v j = -1 := by simp [vj, hwj]
    have hneg : P ((-1 : ℂ) • coord j) := by
      have he : v = (-1 : ℂ) • coord j := by simpa only [hvv] using hve
      exact he ▸ hv
    simpa [neg_smul] using signed_mem hflip hneg (fun _ => true)

private lemma all_axes {P : (I → ℂ) → Prop} [Fintype {w // P w}]
    (hflip : ∀ w i, P w → P (flipCoord w i))
    (hperm : ∀ w (σ : Equiv.Perm I), P w → P (w ∘ σ))
    (hsmall : ∀ w, P w → (support w).card ≤ 1) (hm : 3 ≤ Fintype.card I)
    (hcard : Fintype.card {w // P w} ≤ 2 * Fintype.card I + 2)
    (hone : ∀ p : I × Bool, P (axis 1 p)) {w : I → ℂ} (hw : P w) :
    w = 0 ∨ ∃ p : I × Bool, w = axis 1 p := by
  by_cases h : w = 0
  · exact Or.inl h
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    change w i ≠ 0 at hi
    have he := eq_smul_coord (hsmall w hw) hi
    by_cases h₁ : w i = 1
    · exact ⟨(i, false), by simpa [axis, h₁] using (show w = w i • coord i from he)⟩
    by_cases h₂ : w i = -1
    · exact ⟨(i, true), by simpa [axis, h₂] using (show w = w i • coord i from he)⟩
    exfalso
    have hp : P (w i • coord i) := he ▸ hw
    let g : (I × Bool) ⊕ (I × Bool) → {w // P w}
      | .inl p => ⟨axis 1 p, hone p⟩
      | .inr p => ⟨axis (w i) p, axis_mem hflip hperm hp p⟩
    have hg : Injective g := by
      intro p q hh
      have hv := congrArg Subtype.val hh
      rcases p with p | p <;> rcases q with q | q
      · exact congrArg Sum.inl (axis_injective one_ne_zero hv)
      · exact (axis_ne _ h₁ h₂ p q hv).elim
      · exact (axis_ne _ h₁ h₂ q p hv.symm).elim
      · exact congrArg Sum.inr (axis_injective hi hv)
    have hle := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at hle
    omega

omit [Fintype I] in
private lemma axis_values {w : I → ℂ}
    (hw : w = 0 ∨ ∃ p : I × Bool, w = axis 1 p) (i : I) :
    w i = 0 ∨ w i = 1 ∨ w i = -1 := by
  rcases hw with rfl | ⟨⟨j, b⟩, rfl⟩
  · exact Or.inl rfl
  by_cases hij : i = j
  · subst j
    cases b <;> simp
  · exact Or.inl (axis_apply_ne _ _ _ _ hij)

private lemma axis_shift {w : I → ℂ} {i : I} (hs : (support w).card ≤ 1)
    (hw : w = 0 ∨ ∃ p : I × Bool, w = axis 1 p)
    (hv : (w + (2 : ℂ) • coord i) = 0 ∨
      ∃ p : I × Bool, (w + (2 : ℂ) • coord i) = axis 1 p) :
    w + (2 : ℂ) • coord i = coord i := by
  have hc := axis_values hv i
  have hwi : w i = -1 := by
    rcases axis_values hw i with h | h | h
    · norm_num [Pi.add_apply, Pi.smul_apply, coord, h] at hc
    · norm_num [Pi.add_apply, Pi.smul_apply, coord, h] at hc
    · exact h
  have hn : w i ≠ 0 := by simp [hwi]
  calc
    w + (2 : ℂ) • coord i = w i • coord i + (2 : ℂ) • coord i :=
      congrArg (fun x => x + (2 : ℂ) • coord i) (eq_smul_coord hs hn)
    _ = coord i := by rw [← add_smul, hwi]; norm_num

/-- A long root operator of rank at least two requires a positive coordinate weight space
of dimension at least two. The negative coordinate weight spaces require one dimension each. -/
private lemma no_small_representation {A : I → End ℂ V}
    (hc : ∀ i j, Commute (A i) (A j))
    (hm : 3 ≤ Fintype.card I) (hd : finrank ℂ V ≤ 2 * Fintype.card I + 2)
    (hflip : ∀ w i, weightSpace A w ≠ ⊥ → weightSpace A (flipCoord w i) ≠ ⊥)
    (hswap : ∀ w i j, i ≠ j → weightSpace A w ≠ ⊥ →
      weightSpace A (w ∘ Equiv.swap i j) ≠ ⊥)
    (X : I → End ℂ V) (hrank : ∀ i, 2 ≤ finrank ℂ (LinearMap.range (X i)))
    (hX : ∀ i k, A k * X i - X i * A k = ((2 : ℂ) • coord i) k • X i)
    {i j : I} (hij : i ≠ j) {Y : End ℂ V} (hY : Y ≠ 0)
    (hY' : ∀ k, A k * Y - Y * A k = (coord i - coord j) k • Y) : False := by
  classical
  let _ : Finite (Weights A) := weights_finite A hc
  let _ : Fintype (Weights A) := Fintype.ofFinite _
  have hn (w : Weights A) : ∃ v ∈ weightSpace A w.1, v ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot w.2
  choose v hv hv' using hn
  have hlin := ((weightSpace_indep A hc).comp Subtype.val_injective).linearIndependent _ hv hv'
  have hd' : Fintype.card (Weights A) ≤ 2 * Fintype.card I + 2 :=
    hlin.fintype_card_le_finrank.trans hd
  have hperm (w : I → ℂ) (σ : Equiv.Perm I) (hw : weightSpace A w ≠ ⊥) :
      weightSpace A (w ∘ σ) ≠ ⊥ := perm_mem hswap hw σ
  have hXn (k : I) : X k ≠ 0 := by
    have hpos : 1 ≤ finrank ℂ (LinearMap.range (X k)) := (by decide : 1 ≤ 2).trans (hrank k)
    exact fun h => (Submodule.one_le_finrank_iff.mp hpos) (LinearMap.range_eq_bot.mpr h)
  obtain ⟨u, hu, hu'⟩ := root_occurs hc hY' hY
  obtain ⟨z, hz, hz'⟩ := root_occurs hc (hX i) (hXn i)
  have hsmall (w : I → ℂ) (hw : weightSpace A w ≠ ⊥) : (support w).card ≤ 1 := by
    have hb := orbit_bound (P := fun w => weightSpace A w ≠ ⊥) hflip hperm hw
    rcases support_small hm (Finset.card_le_univ _) hb hd' with hs | ⟨hc3, hs⟩
    · exact hs
    · exfalso
      refine not_full_support (P := fun w => weightSpace A w ≠ ⊥) hflip
        (by simpa [hc3] using hd') hc3 hw hs (i := i) ?_ ?_
      · exact ⟨u, u + (coord i - coord j), hu, hu', by simp [coord, hij]⟩
      · exact ⟨z, z + (2 : ℂ) • coord i, hz, hz', by simp [coord]⟩
  have hone (p : I × Bool) : weightSpace A (axis 1 p) ≠ ⊥ :=
    axis_mem hflip hperm (axis_one_occurs hflip hsmall hij hu hu') p
  have hclass (w : I → ℂ) (hw : weightSpace A w ≠ ⊥) :
      w = 0 ∨ ∃ p : I × Bool, w = axis 1 p :=
    all_axes hflip hperm hsmall hm hd' hone hw
  have hrange (k : I) : LinearMap.range (X k) ≤ weightSpace A (coord k) := by
    rw [← Submodule.map_top, ← weightSpace_span A hc, Submodule.map_iSup, iSup_le_iff]
    intro w
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    change X k x ∈ weightSpace A (coord k)
    by_cases h : X k x = 0
    · simp [h]
    · have hnx : x ≠ 0 := fun hh => h (by simp [hh])
      have hw : weightSpace A w ≠ ⊥ := fun hb => hnx ((Submodule.mem_bot ℂ).mp (hb ▸ hx))
      have ht := weight_shift (w := w) (hX k) hx
      change X k x ∈ weightSpace A (w + (2 : ℂ) • coord k) at ht
      have hw' : weightSpace A (w + (2 : ℂ) • coord k) ≠ ⊥ :=
        fun hb => h ((Submodule.mem_bot ℂ).mp (hb ▸ ht))
      rwa [axis_shift (hsmall w hw) (hclass w hw) (hclass _ hw')] at ht
  let W (p : I × Bool) := weightSpace A (axis 1 p)
  have hind : iSupIndep W := (weightSpace_indep A hc).comp (axis_injective one_ne_zero)
  have hsum : (∑ p : I × Bool, finrank ℂ (W p)) ≤ finrank ℂ V := by
    rw [← finrank_directSum]
    exact LinearMap.finrank_le_finrank_of_injective hind.dfinsupp_lsum_injective
  have hpos (k : I) : 2 ≤ finrank ℂ (W (k, false)) := by
    change 2 ≤ finrank ℂ (weightSpace A (axis 1 (k, false)))
    have he : axis 1 (k, false) = coord k := by simp [axis]
    rw [he]
    exact (hrank k).trans (Submodule.finrank_mono (hrange k))
  have hneg (k : I) : 1 ≤ finrank ℂ (W (k, true)) := by
    exact Submodule.one_le_finrank_iff.mpr (hone (k, true))
  have hthree : 3 * Fintype.card I ≤ ∑ p : I × Bool, finrank ℂ (W p) := calc
    _ = ∑ _ : I, 3 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Fintype.sum_bool]
      have := hpos k
      have := hneg k
      omega
  omega

end WeightCount

section Orthogonal

open Matrix LieAlgebra

/-- A nonzero entry of a skew-symmetric matrix gives an invertible principal minor of size two. -/
private lemma skew_rank {J : Type*} [Fintype J] [DecidableEq J] {M : Matrix J J ℂ}
    (hM : Mᵀ = -M) (hn : M ≠ 0) : 2 ≤ M.rank := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext h)
  have he (a b : J) : M b a = -M a b :=
    congrArg (fun N : Matrix J J ℂ => N a b) hM
  have hd (a : J) : M a a = 0 := by
    linear_combination he a a / 2
  let e : Fin 2 → J := ![i, j]
  have hdet : (M.submatrix e e).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change M i i * M j j - M i j * M j i ≠ 0
    rw [hd, hd, he i j]
    simpa using hij
  have hr := Matrix.rank_submatrix_le M e e
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hr
  exact hr

private lemma not_embedding {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (hm : 3 ≤ Fintype.card I)
    (hd : Fintype.card J ≤ 2 * Fintype.card I + 2)
    (f : Sp I →ₗ⁅ℂ⁆ Orthogonal.so J ℂ) (hf : Injective f) : False := by
  let e : Matrix J J ℂ ≃ₗ⁅ℂ⁆ End ℂ (J → ℂ) := lieEquivMatrix'.symm
  let g : Sp I →ₗ⁅ℂ⁆ End ℂ (J → ℂ) := e.toLieHom.comp ((Orthogonal.so J ℂ).incl.comp f)
  have hg : Injective g := e.injective.comp (Subtype.val_injective.comp hf)
  let A (i : I) := g (cartan i)
  let X (i : I) := g (longPos i)
  let Z (i : I) := g (longNeg i)
  let Y (i j : I) := g (short i j)
  have hc (i j : I) : Commute (A i) (A j) := by
    apply sub_eq_zero.mp
    change ⁅g (cartan i), g (cartan j)⁆ = 0
    rw [← g.map_lie, cartan_comm, map_zero]
  have hp (i k : I) : A k * X i - X i * A k = ((2 : ℂ) • coord i) k • X i := by
    change ⁅g (cartan k), g (longPos i)⁆ = _
    rw [← g.map_lie, cartan_longPos, map_smul]
  have hn (i k : I) : A k * Z i - Z i * A k = (-((2 : ℂ) • coord i)) k • Z i := by
    change ⁅g (cartan k), g (longNeg i)⁆ = _
    rw [← g.map_lie, cartan_longNeg, map_smul]
  have hs (i j : I) (hij : i ≠ j) (k : I) :
      A k * Y i j - Y i j * A k = (coord i - coord j) k • Y i j := by
    change ⁅g (cartan k), g (short i j)⁆ = _
    rw [← g.map_lie, cartan_short k i j hij, map_smul]
  have hflip (w : I → ℂ) (i : I) (hw : weightSpace A w ≠ ⊥) :
      weightSpace A (flipCoord w i) ≠ ⊥ := by
    have ha : (2 : ℂ) • coord i ≠ 0 := by
      intro h
      have hh := congrFun h i
      norm_num [coord] at hh
    have he := reflect_weight hc (map_triple (long_triple i) hg) ha (hp i) (hn i)
      (fun v hv => hv i) hw
    have hh : w - w i • ((2 : ℂ) • coord i) = flipCoord w i := by
      ext k
      by_cases h : k = i
      · subst k
        simp [coord, flipCoord, smul_smul]
        ring
      · simp [coord, flipCoord, h]
    rwa [hh] at he
  have hswap (w : I → ℂ) (i j : I) (hij : i ≠ j) (hw : weightSpace A w ≠ ⊥) :
      weightSpace A (w ∘ Equiv.swap i j) ≠ ⊥ := by
    have ha : coord i - coord j ≠ 0 := by
      intro h
      have hh := congrFun h i
      simp [coord, hij] at hh
    have hneg (k : I) : A k * Y j i - Y j i * A k = (-(coord i - coord j)) k • Y j i := by
      simpa only [neg_sub] using hs j i hij.symm k
    have hH (v : J → ℂ) (hv : ∀ k, A k v = w k • v) :
        g (cartan i - cartan j) v = (w i - w j) • v := by
      rw [map_sub]
      change A i v - A j v = _
      rw [hv, hv, sub_smul]
    have he := reflect_weight hc (map_triple (short_triple i j hij) hg) ha
      (hs i j hij) hneg hH hw
    have hh : w - (w i - w j) • (coord i - coord j) = w ∘ Equiv.swap i j := by
      ext k
      by_cases hi : k = i
      · subst k
        simp [coord, hij]
      by_cases hj : k = j
      · subst k
        simp [coord, hij.symm]
      · simp [coord, hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
    rwa [hh] at he
  have hr (i : I) : 2 ≤ finrank ℂ (LinearMap.range (X i)) := by
    change 2 ≤ (f (longPos i)).1.rank
    apply skew_rank ((Orthogonal.mem_so J ℂ _).mp (f (longPos i)).2)
    intro h
    apply (long_triple i).e_ne_zero
    apply hf
    rw [map_zero]
    exact Subtype.ext h
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card I by omega)
  have hY : Y i j ≠ 0 := (map_triple (short_triple i j hij) hg).e_ne_zero
  exact no_small_representation hc hm (by simpa using hd) hflip hswap X hr hp hij hY (hs i j hij)

end Orthogonal

end

end OMA.Mo452983

theorem OMA.solution : type_of% @OMA.S_mo_452983.main := by
  intro n hn
  rintro ⟨f, hf⟩
  apply OMA.Mo452983.not_embedding _ _ f hf
  · simp
    omega
  · simp
    omega
