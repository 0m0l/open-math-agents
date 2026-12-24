import OMAReductions.R_mo_464253_R1
import Mathlib

/-!
# Rank bound for abelian subalgebras and dimension classification for simple subalgebras of so(196883, ℝ)

We prove `OMA.R_mo_464253_R1.H4`: for any Lie subalgebra `L ≤ so(196883, ℝ)`,
1. If `L` is abelian, simultaneous diagonalization of the commuting Hermitian matrices `i · A`
   on `ℂ^196883` pairs nonzero eigenvalues into complex-conjugate pairs `(λ, -λ)` on real
   orthogonal 2-planes, yielding `finrank ℝ L ≤ 196883 / 2`.
2. If `L` is simple, its Killing form is negative definite on `L ≤ so(196883, ℝ)`, so the
   complexification `ℂ ⊗[ℝ] L` is a finite-dimensional complex simple Killing Lie algebra with
   Cartan subalgebra `H`, irreducible reduced crystallographic root system `P = rootSystem H`,
   base `b`, and `finrank ℝ L = b.support.card + Fintype.card H.root`.
   We classify all finite connected crystallographic Cartan matrices into types
   `A_r`, `B_r`, `C_r` (`B_rᵀ`), `D_r`, `G_2`, `F_4`, `E_6`, `E_7`, `E_8`, and prove exact
   root-count identities/bounds for every type, showing that `finrank ℝ L` is either `≤ 248`,
   one less than a square (`A_r`), or a triangular number (`B_r`, `C_r`, `D_r`).
-/

open scoped Matrix TensorProduct BigOperators ComplexConjugate DirectSum

namespace SolverF.H4

section Part12

local instance {m : ℕ} : LieRing (Matrix (Fin m) (Fin m) ℝ) := LieRing.ofAssociativeRing


/-! ### Part 1: Abelian subalgebras of so(n, ℝ) have finrank ≤ n / 2 -/

section AbelianRank

variable {n : ℕ}

private lemma hermitian_I_smul_of_mem_so {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ) :
    (Complex.I • A.map Complex.ofReal).IsHermitian := by
  rw [LieAlgebra.Orthogonal.mem_so] at hA
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  have hij : A j i = -A i j := by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
  rw [hij]
  push_cast
  ring

/-- Simultaneous diagonalization of a family of commuting self-adjoint operators on a
finite-dimensional complex inner product space: on any common invariant subspace `W`,
there is a basis of `W` of simultaneous eigenvectors with real eigenvalues. -/
private lemma exists_simultaneous_eigenbasis {L : Type*} [AddCommGroup L] [Module ℝ L]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : L →ₗ[ℝ] (E →ₗ[ℂ] E))
    (hsym : ∀ a : L, (T a).IsSymmetric)
    (hcomm : ∀ a b : L, T a ∘ₗ T b = T b ∘ₗ T a) :
    ∀ k : ℕ, ∀ W : Submodule ℂ E, Module.finrank ℂ W = k →
      (∀ a : L, ∀ w ∈ W, T a w ∈ W) →
      ∃ (v : Fin k → E) (χ : Fin k → (L →ₗ[ℝ] ℝ)),
        (∀ i, v i ∈ W) ∧
        LinearIndependent ℂ v ∧
        (∀ i a, T a (v i) = (χ i a : ℂ) • v i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W hW hW_inv
    by_cases hk : k = 0
    · subst hk
      exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type,
        fun i => Fin.elim0 i⟩
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hW
      exact hk hW.symm
    by_cases hscalar : ∀ a : L, ∃ c : ℝ, ∀ w ∈ W, T a w = (c : ℂ) • w
    · choose c hc using hscalar
      have hclin : ∀ a b : L, c (a + b) = c a + c b := by
        intro a b
        obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
        have h1 := hc (a + b) w hwW
        have h2 := hc a w hwW
        have h3 := hc b w hwW
        have h4 : ((c (a + b) : ℂ) - ((c a : ℂ) + (c b : ℂ))) • w = 0 := by
          rw [sub_smul, add_smul, ← h1, ← h2, ← h3, map_add, LinearMap.add_apply, sub_self]
        have h5 : (c (a + b) : ℂ) = (c a : ℂ) + (c b : ℂ) :=
          sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hw0)
        exact_mod_cast h5
      have hcsmul : ∀ (r : ℝ) (a : L), c (r • a) = r * c a := by
        intro r a
        obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
        have h1 := hc (r • a) w hwW
        have h2 := hc a w hwW
        have h4 : ((c (r • a) : ℂ) - (r : ℂ) * (c a : ℂ)) • w = 0 := by
          rw [sub_smul, mul_smul, ← h1, ← h2]
          have hT : T (r • a) w = (r : ℂ) • T a w := by
            rw [map_smul]
            rfl
          rw [hT, sub_self]
        have h5 : (c (r • a) : ℂ) = (r : ℂ) * (c a : ℂ) :=
          sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hw0)
        exact_mod_cast h5
      let f : L →ₗ[ℝ] ℝ :=
        { toFun := c
          map_add' := hclin
          map_smul' := fun r a => by simpa using hcsmul r a }
      let bW := Module.finBasisOfFinrankEq ℂ W hW
      refine ⟨fun i => (bW i : E), fun _ => f, fun i => (bW i).2, ?_, ?_⟩
      · have hli : LinearIndependent ℂ (fun i : Fin k => bW i) := bW.linearIndependent
        exact hli.map' W.subtype W.ker_subtype
      · intro i a
        exact hc a (bW i) (bW i).2
    · push Not at hscalar
      obtain ⟨a₀, ha₀⟩ := hscalar
      let S : W →ₗ[ℂ] W := LinearMap.restrict (T a₀) (fun w hw => hW_inv a₀ w hw)
      have hS_sym : S.IsSymmetric := fun x y => hsym a₀ x.1 y.1
      let eb := hS_sym.eigenvectorBasis hW
      let idx0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      let μ : ℝ := hS_sym.eigenvalues hW idx0
      let e0 : W := eb idx0
      have he0_eig : S e0 = (μ : ℂ) • e0 :=
        hS_sym.apply_eigenvectorBasis hW idx0
      let W₁ : Submodule ℂ E := W ⊓ Module.End.eigenspace (T a₀) (μ : ℂ)
      let W₂ : Submodule ℂ E := W ⊓ W₁ᗮ
      have hW₁_inv : ∀ a : L, ∀ w ∈ W₁, T a w ∈ W₁ := by
        intro a w hw
        rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff] at hw ⊢
        refine ⟨hW_inv a w hw.1, ?_⟩
        have hc := LinearMap.congr_fun (hcomm a₀ a) w
        simp only [LinearMap.comp_apply] at hc
        rw [hc, hw.2, map_smul]
      have hW₂_inv : ∀ a : L, ∀ w ∈ W₂, T a w ∈ W₂ := by
        intro a w hw
        rw [Submodule.mem_inf, Submodule.mem_orthogonal] at hw ⊢
        refine ⟨hW_inv a w hw.1, fun u hu => ?_⟩
        rw [← hsym a u w]
        exact hw.2 (T a u) (hW₁_inv a u hu)
      have hW₁_pos : 0 < Module.finrank ℂ W₁ := by
        rw [Module.finrank_pos_iff]
        have he0_mem : (e0 : E) ∈ W₁ := by
          rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff]
          exact ⟨e0.2, congrArg Subtype.val he0_eig⟩
        have he0_ne : (e0 : E) ≠ 0 := by
          intro h0
          have hnorm := eb.orthonormal.1 idx0
          have : e0 = 0 := Subtype.ext h0
          simp [e0, this] at hnorm
        exact ⟨⟨⟨e0.1, he0_mem⟩, 0, fun h => he0_ne (congrArg Subtype.val h)⟩⟩
      have hW₁_lt : Module.finrank ℂ W₁ < k := by
        have hle : W₁ ≤ W := inf_le_left
        have hne : W₁ ≠ W := by
          intro heq
          obtain ⟨w, hwW, hwn⟩ := ha₀ μ
          have hw1 : w ∈ W₁ := heq.symm ▸ hwW
          exact hwn (Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hw1).2)
        rw [← hW]
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
      have hW₁W₂_disj : Disjoint W₁ W₂ := by
        rw [disjoint_iff]
        ext x
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        refine ⟨fun ⟨hx1, _, hxorth⟩ => ?_, fun h => by subst h; simp⟩
        have hxorth' : x ∈ W₁ᗮ := hxorth
        rw [Submodule.mem_orthogonal] at hxorth'
        exact inner_self_eq_zero.mp (hxorth' x hx1)
      have hW₁W₂_sup : W₁ ⊔ W₂ = W := by
        refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
        intro w hwW
        let u : E := (W₁.orthogonalProjectionOnto w : E)
        have hu1 : u ∈ W₁ := (W₁.orthogonalProjectionOnto w).2
        have hvorth : w - u ∈ W₁ᗮ := W₁.sub_starProjection_mem_orthogonal w
        have hvW : w - u ∈ W := W.sub_mem hwW hu1.1
        have heq : u + (w - u) = w := add_sub_cancel u w
        rw [← heq]
        exact Submodule.mem_sup.mpr ⟨u, hu1, w - u, ⟨hvW, hvorth⟩, rfl⟩
      have hdim_sum : Module.finrank ℂ W₁ + Module.finrank ℂ W₂ = k := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
        rw [hW₁W₂_sup, hW₁W₂_disj.eq_bot, finrank_bot, add_zero, hW] at h
        exact h.symm
      have hW₂_lt : Module.finrank ℂ W₂ < k := by omega
      obtain ⟨v₁, χ₁, hv₁W, hv₁li, hv₁eig⟩ := ih _ hW₁_lt W₁ rfl hW₁_inv
      obtain ⟨v₂, χ₂, hv₂W, hv₂li, hv₂eig⟩ := ih _ hW₂_lt W₂ rfl hW₂_inv
      let k₁ := Module.finrank ℂ W₁
      let k₂ := Module.finrank ℂ W₂
      let eFin : Fin k ≃ Fin k₁ ⊕ Fin k₂ :=
        (finCongr hdim_sum.symm).trans finSumFinEquiv.symm
      refine ⟨fun i => Sum.elim v₁ v₂ (eFin i), fun i => Sum.elim χ₁ χ₂ (eFin i), ?_, ?_, ?_⟩
      · intro i
        cases h : eFin i with
        | inl j => simpa [h] using (hv₁W j).1
        | inr j => simpa [h] using (hv₂W j).1
      · refine LinearIndependent.comp ?_ eFin eFin.injective
        refine hv₁li.sum_type hv₂li ?_
        refine Disjoint.mono (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_) hW₁W₂_disj
        · rintro _ ⟨j, rfl⟩; exact hv₁W j
        · rintro _ ⟨j, rfl⟩; exact hv₂W j
      · intro i a
        cases h : eFin i with
        | inl j => simpa [h] using hv₁eig j a
        | inr j => simpa [h] using hv₂eig j a

/-- A finite set with a fixed-point-free involution has a half-size transversal subset. -/
private lemma exists_half_transversal_sub {α : Type*} [DecidableEq α]
    (S : Finset α) (inv : α → α)
    (hinv_mem : ∀ x ∈ S, inv x ∈ S)
    (hinv_invol : ∀ x ∈ S, inv (inv x) = x)
    (hinv_ne : ∀ x ∈ S, inv x ≠ x) :
    ∃ T : Finset α, T ⊆ S ∧ 2 * T.card = S.card ∧ ∀ x ∈ S, x ∈ T ∨ inv x ∈ T := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hS : S = ∅
    · subst hS
      simp at hcard
      subst hcard
      exact ⟨∅, Finset.empty_subset _, by simp, fun x hx => by simp at hx⟩
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hix : inv x ∈ S := hinv_mem x hx
    have hne : inv x ≠ x := hinv_ne x hx
    let S' := (S.erase x).erase (inv x)
    have hx_not : x ∉ S' := by simp [S']
    have hS'_sub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hS'_card : S'.card + 2 = S.card := by
      have h1 : inv x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hix⟩
      have h2 := Finset.card_erase_add_one h1
      have h3 := Finset.card_erase_add_one hx
      dsimp [S']
      omega
    have hS'_inv : ∀ y ∈ S', inv y ∈ S' := by
      intro y hy
      have hyS : y ∈ S := hS'_sub hy
      have hy_ne_ix : y ≠ inv x := (Finset.mem_erase.mp hy).1
      have hy_ne_x : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨fun h => hy_ne_x (by rw [← hinv_invol y hyS, h, hinv_invol x hx]),
        fun h => hy_ne_ix (by rw [← hinv_invol y hyS, h]), hinv_mem y hyS⟩
    obtain ⟨T', hT'sub, hT'card, hT'cov⟩ :=
      ih S'.card (by omega) S' hS'_inv
        (fun y hy => hinv_invol y (hS'_sub hy))
        (fun y hy => hinv_ne y (hS'_sub hy)) rfl
    have hx_notT' : x ∉ T' := fun h => hx_not (hT'sub h)
    refine ⟨insert x T', Finset.insert_subset_iff.mpr ⟨hx, hT'sub.trans hS'_sub⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_notT']
      omega
    · intro y hy
      by_cases hyx : y = x
      · left; subst hyx; exact Finset.mem_insert_self _ _
      by_cases hyix : y = inv x
      · right; subst hyix; rw [hinv_invol x hx]; exact Finset.mem_insert_self _ _
      have hy' : y ∈ S' := Finset.mem_erase.mpr ⟨hyix, Finset.mem_erase.mpr ⟨hyx, hy⟩⟩
      rcases hT'cov y hy' with h1 | h2
      · left; exact Finset.mem_insert_of_mem h1
      · right; exact Finset.mem_insert_of_mem h2

/-- Any abelian Lie subalgebra of `so(n, ℝ)` has real dimension at most `n / 2`. -/
private theorem finrank_le_half_of_abelian_le_so
    (L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hL : L ≤ LieAlgebra.Orthogonal.so (Fin n) ℝ)
    (hab : IsLieAbelian L) :
    Module.finrank ℝ L ≤ n / 2 := by
  classical
  by_cases hn : n = 0
  · subst hn
    have _ : Subsingleton L := ⟨fun A B => Subtype.ext (by ext i; exact Fin.elim0 i)⟩
    simp [Module.finrank_zero_of_subsingleton]
  have _ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let T : L →ₗ[ℝ] (EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun A => Matrix.toLpLin 2 2 (Complex.I • A.1.map Complex.ofReal)
      map_add' := fun A B => by
        ext x i
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_add, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun r A => by
        ext x i
        simp only [RingHom.id_apply, LinearMap.smul_apply, Matrix.toLpLin_apply,
          PiLp.smul_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul]
        change ∑ j, Complex.I * ((r * A.1 i j : ℝ) : ℂ) * x.ofLp j =
          (r : ℂ) * ∑ j, Complex.I * (A.1 i j : ℂ) * x.ofLp j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by push_cast; ring }
  have hsym : ∀ A : L, (T A).IsSymmetric := fun A =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hermitian_I_smul_of_mem_so (hL A.2))
  have hcomm : ∀ A B : L, T A ∘ₗ T B = T B ∘ₗ T A := by
    intro A B
    have hAB : A.1 * B.1 = B.1 * A.1 := by
      have h0 : (⁅A, B⁆ : L) = 0 := hab.trivial A B
      have h0' : A.1 * B.1 - B.1 * A.1 = 0 := congrArg Subtype.val h0
      exact sub_eq_zero.mp h0'
    have hMC : (Complex.I • A.1.map Complex.ofReal) * (Complex.I • B.1.map Complex.ofReal) =
        (Complex.I • B.1.map Complex.ofReal) * (Complex.I • A.1.map Complex.ofReal) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
      congr 2
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      exact congrArg Complex.ofReal (congrFun (congrFun hAB i) j)
    ext x i
    simp only [LinearMap.comp_apply, T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMC]
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) = n := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  obtain ⟨v, χ, _, hv_li, hv_eig⟩ :=
    exists_simultaneous_eigenbasis T hsym hcomm n ⊤ htop (fun _ _ _ => trivial)
  let hv_basis : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hv_basis_apply : ∀ j : Fin n, hv_basis j = v j := fun j => by
    simp [hv_basis]
  let S : Finset (L →ₗ[ℝ] ℝ) := Finset.univ.image χ
  have hS_neg : ∀ lam ∈ S, -lam ∈ S := by
    intro lam hlam
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hlam
    let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j => conj (v k j))
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hv0 : v k = 0 := by
        ext j
        have := congrArg (fun u : EuclideanSpace ℂ (Fin n) => u j) hw0
        simpa [w] using this
      exact hv_li.ne_zero k hv0
    have hw_eig : ∀ A : L, T A w = (-(χ k A) : ℂ) • w := by
      intro A
      have hvk := hv_eig k A
      ext i
      have hvi := congrArg (fun u : EuclideanSpace ℂ (Fin n) => conj (u i)) hvk
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        PiLp.smul_apply, WithLp.ofLp_toLp, map_sum, map_mul, Complex.conj_I,
        Complex.conj_ofReal, w] at hvi ⊢
      have hlhs : ∑ j, Complex.I * (A.1 i j : ℂ) * conj (v k j) =
          -∑ j, -(Complex.I * (A.1 i j : ℂ) * conj (v k j)) := by
        rw [Finset.sum_neg_distrib, neg_neg]
      have hvi' : ∑ j, -(Complex.I * (A.1 i j : ℂ) * conj (v k j)) =
          (χ k A : ℂ) * conj (v k i) := by
        simpa [neg_mul] using hvi
      rw [hlhs, hvi']
      ring
    have hex : ∃ j₀ : Fin n, hv_basis.repr w j₀ ≠ 0 := by
      by_contra! hzero
      apply hw_ne
      apply hv_basis.repr.injective
      ext j
      simpa using hzero j
    obtain ⟨j₀, hj₀⟩ := hex
    have hχ_eq : χ j₀ = -χ k := by
      ext A
      have h1 : T A w = ∑ j : Fin n, (hv_basis.repr w j * (χ j A : ℂ)) • hv_basis j := by
        conv_lhs => rw [← hv_basis.sum_repr w]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hv_basis_apply, hv_eig j A, ← hv_basis_apply, smul_smul]
      have h2 : T A w = ∑ j : Fin n, ((-(χ k A) : ℂ) * hv_basis.repr w j) • hv_basis j := by
        rw [hw_eig A]
        conv_lhs => rw [← hv_basis.sum_repr w]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
      have h3 : (hv_basis.repr (T A w)) j₀ = hv_basis.repr w j₀ * (χ j₀ A : ℂ) := by
        rw [h1, map_sum]
        simp only [map_smul, hv_basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h4 : (hv_basis.repr (T A w)) j₀ = (-(χ k A) : ℂ) * hv_basis.repr w j₀ := by
        rw [h2, map_sum]
        simp only [map_smul, hv_basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h5 : hv_basis.repr w j₀ * (χ j₀ A : ℂ) = hv_basis.repr w j₀ * (-(χ k A) : ℂ) := by
        rw [← h3, h4, mul_comm]
      have h6 : (χ j₀ A : ℂ) = (-(χ k A) : ℂ) := mul_left_cancel₀ hj₀ h5
      change χ j₀ A = -(χ k A)
      exact_mod_cast h6
    exact Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, hχ_eq⟩
  let S₀ : Finset (L →ₗ[ℝ] ℝ) := S.erase 0
  have hS₀_card : S₀.card ≤ n := by
    calc S₀.card ≤ S.card := Finset.card_erase_le
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  have hS₀_neg : ∀ lam ∈ S₀, -lam ∈ S₀ := by
    intro lam hlam
    rw [Finset.mem_erase] at hlam ⊢
    exact ⟨neg_ne_zero.mpr hlam.1, hS_neg lam hlam.2⟩
  have hS₀_ne : ∀ lam ∈ S₀, -lam ≠ lam := by
    intro lam hlam heq
    have h0 : (2 : ℝ) • lam = 0 := by
      have : lam + lam = 0 := by
        calc lam + lam = -lam + lam := by rw [heq]
          _ = 0 := neg_add_cancel lam
      rw [two_smul, this]
    have hlam0 : lam = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
    exact (Finset.mem_erase.mp hlam).1 hlam0
  obtain ⟨U, _, hUcard, hUcov⟩ :=
    exists_half_transversal_sub S₀ (fun lam => -lam) hS₀_neg (fun lam _ => neg_neg lam) hS₀_ne
  let evalMap : L →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun A lam => lam.1 A
      map_add' := fun A B => by ext lam; simp
      map_smul' := fun r A => by ext lam; simp }
  have heval_inj : Function.Injective evalMap := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    have hχ0 : ∀ k : Fin n, χ k A = 0 := by
      intro k
      by_cases hk0 : χ k = 0
      · simp [hk0]
      · have hkS₀ : χ k ∈ S₀ :=
          Finset.mem_erase.mpr ⟨hk0, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
        rcases hUcov (χ k) hkS₀ with hmem | hmem
        · exact congrFun hA ⟨χ k, hmem⟩
        · have hneg := congrFun hA ⟨-χ k, hmem⟩
          change -(χ k A) = 0 at hneg
          linarith
    have hTA : T A = 0 := by
      apply hv_basis.ext
      intro k
      rw [hv_basis_apply, hv_eig k A, hχ0 k]
      simp
    apply Subtype.ext
    ext i j
    have hvec := congrArg (fun u : EuclideanSpace ℂ (Fin n) => u i)
      (LinearMap.congr_fun hTA (EuclideanSpace.single j (1 : ℂ)))
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLpLin_apply,
      LinearMap.zero_apply, PiLp.zero_apply, WithLp.ofLp_toLp] at hvec
    have hval : ((Complex.I • A.1.map Complex.ofReal) *ᵥ
        (EuclideanSpace.single j (1 : ℂ)).ofLp) i = Complex.I * (A.1 i j : ℂ) := by
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply]
    rw [hval] at hvec
    have hAij : (A.1 i j : ℂ) = 0 := (mul_eq_zero.mp hvec).resolve_left Complex.I_ne_zero
    exact_mod_cast hAij
  have hle := LinearMap.finrank_le_finrank_of_injective heval_inj
  rw [Module.finrank_pi, Fintype.card_coe] at hle
  omega

end AbelianRank

/-! ### Part 2: Compact simple Lie subalgebra of so(n, ℝ) -> irreducible root system -/

section CompactSimpleBridge

variable {n : ℕ}

/-- Frobenius inner product on a subalgebra `L ≤ so(n, ℝ)`. -/
private def frobBilin (L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ)) (X Y : L) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, X.1 i j * Y.1 i j

private lemma frobBilin_eq_neg_trace {L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hL : L ≤ LieAlgebra.Orthogonal.so (Fin n) ℝ) (X Y : L) :
    frobBilin L X Y = -(X.1 * Y.1).trace := by
  have hXmem : X.1 ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := hL X.2
  rw [LieAlgebra.Orthogonal.mem_so] at hXmem
  have hX : X.1ᵀ = -X.1 := hXmem
  have htr : (X.1ᵀ * Y.1).trace = -(X.1 * Y.1).trace := by
    rw [hX, Matrix.neg_mul, Matrix.trace_neg]
  rw [← htr]
  simp [frobBilin, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]

private lemma frobBilin_ad_skew {L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (hL : L ≤ LieAlgebra.Orthogonal.so (Fin n) ℝ) (Z X Y : L) :
    frobBilin L ⁅Z, X⁆ Y + frobBilin L X ⁅Z, Y⁆ = 0 := by
  rw [frobBilin_eq_neg_trace hL, frobBilin_eq_neg_trace hL]
  have hZX : (⁅Z, X⁆ : L).1 = Z.1 * X.1 - X.1 * Z.1 := rfl
  have hZY : (⁅Z, Y⁆ : L).1 = Z.1 * Y.1 - Y.1 * Z.1 := rfl
  rw [hZX, hZY]
  have h1 : (Z.1 * X.1 - X.1 * Z.1) * Y.1 + X.1 * (Z.1 * Y.1 - Y.1 * Z.1) =
      Z.1 * (X.1 * Y.1) - (X.1 * Y.1) * Z.1 := by noncomm_ring
  have h2 : ((Z.1 * X.1 - X.1 * Z.1) * Y.1 + X.1 * (Z.1 * Y.1 - Y.1 * Z.1)).trace = 0 := by
    rw [h1, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  rw [Matrix.trace_add] at h2
  linarith

private lemma frobBilin_pos {L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {X : L} (hX : X ≠ 0) : 0 < frobBilin L X X := by
  have hex : ∃ i j : Fin n, X.1 i j ≠ 0 := by
    by_contra! h0
    apply hX
    apply Subtype.ext
    ext i j
    exact h0 i j
  obtain ⟨i₀, j₀, hij⟩ := hex
  have hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, X.1 i j * X.1 i j := fun i =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hpos : 0 < ∑ j : Fin n, X.1 i₀ j * X.1 i₀ j :=
    Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨j₀, Finset.mem_univ _, mul_self_pos.mpr hij⟩
  exact Finset.sum_pos' (fun i _ => hnn i) ⟨i₀, Finset.mem_univ _, hpos⟩

/-- For any simple Lie subalgebra `L ≤ so(n, ℝ)`, the real Killing form is strictly negative
definite: `killingForm ℝ L X X < 0` for all `X ≠ 0`. -/
private lemma killingForm_neg_def_of_simple_le_so
    (L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hL : L ≤ LieAlgebra.Orthogonal.so (Fin n) ℝ)
    [LieAlgebra.IsSimple ℝ L] :
    ∀ X : L, X ≠ 0 → killingForm ℝ L X X < 0 := by
  let core : InnerProductSpace.Core ℝ L :=
    { inner := fun X Y => frobBilin L X Y
      conj_inner_symm := fun X Y => by
        simp only [conj_trivial, frobBilin]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      re_inner_nonneg := fun X => by
        simp only [RCLike.re_to_real, frobBilin]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
      add_left := fun X Y Z => by
        change ∑ i, ∑ j, (X.1 i j + Y.1 i j) * Z.1 i j =
          (∑ i, ∑ j, X.1 i j * Z.1 i j) + (∑ i, ∑ j, Y.1 i j * Z.1 i j)
        simp only [add_mul, Finset.sum_add_distrib]
      smul_left := fun X Y r => by
        change ∑ i, ∑ j, (r * X.1 i j) * Y.1 i j =
          r * ∑ i, ∑ j, X.1 i j * Y.1 i j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      definite := fun X hX => by
        by_contra hne
        exact (frobBilin_pos hne).ne' hX }
  let _ : NormedAddCommGroup L := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ L := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ X Y : L, inner ℝ X Y = frobBilin L X Y := fun _ _ => rfl
  let d := Module.finrank ℝ L
  let b : OrthonormalBasis (Fin d) ℝ L := stdOrthonormalBasis ℝ L
  intro X hX
  let f : Module.End ℝ L := LieAlgebra.ad ℝ L X
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix b.toBasis b.toBasis f
  have hM_entry : ∀ i j : Fin d, M i j = inner ℝ (b i) (f (b j)) := by
    intro i j
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      b.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  have hM_skew : ∀ i j : Fin d, M i j = -M j i := by
    intro i j
    rw [hM_entry, hM_entry, hinner, hinner]
    have hsk := frobBilin_ad_skew hL X (b i) (b j)
    have hsym : frobBilin L (b i) ⁅X, b j⁆ = frobBilin L ⁅X, b j⁆ (b i) := by
      simp only [frobBilin]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_comm _ _
    change frobBilin L (b i) ⁅X, b j⁆ = -frobBilin L (b j) ⁅X, b i⁆
    have hsym2 : frobBilin L (b j) ⁅X, b i⁆ = frobBilin L ⁅X, b i⁆ (b j) := by
      simp only [frobBilin]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_comm _ _
    linarith
  have hkf : killingForm ℝ L X X = -(∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2) := by
    change LinearMap.trace ℝ L (f ∘ₗ f) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis (f ∘ₗ f),
      LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change M i j * M j i = -(M i j) ^ 2
    rw [hM_skew j i]
    ring
  rw [hkf]
  have hM_ne : ∃ i j : Fin d, M i j ≠ 0 := by
    by_contra! h0
    have hf0 : f = 0 := by
      apply b.toBasis.ext
      intro j
      have hrepr : ∀ i, b.toBasis.repr (f (b j)) i = 0 := fun i => by
        simpa [M, LinearMap.toMatrix_apply] using h0 i j
      apply b.toBasis.repr.injective
      ext i
      simpa using hrepr i
    have hmem_center : X ∈ LieAlgebra.center ℝ L := by
      intro Y
      have hY := LinearMap.congr_fun hf0 Y
      change ⁅X, Y⁆ = 0 at hY
      rw [← lie_skew, hY, neg_zero]
    have hcenter_bot : LieAlgebra.center ℝ L = ⊥ := by
      rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (L := L) (LieAlgebra.center ℝ L) with hbot | htop
      · exact hbot
      · exfalso
        apply LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L)
        exact (LieAlgebra.isLieAbelian_iff_center_eq_top ℝ L).mpr htop
    rw [hcenter_bot] at hmem_center
    exact hX hmem_center
  obtain ⟨i₀, j₀, hij⟩ := hM_ne
  have hpos : 0 < ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 :=
    Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨j₀, Finset.mem_univ _, sq_pos_of_ne_zero hij⟩⟩
  linarith

/-- Real and imaginary projections on `ℂ ⊗[ℝ] L`. -/
private noncomputable def reL (L : Type*) [AddCommGroup L] [Module ℝ L] : (ℂ ⊗[ℝ] L) →ₗ[ℝ] L :=
  TensorProduct.lift
    { toFun := fun z => z.re • LinearMap.id
      map_add' := fun z w => by ext x; simp [add_smul]
      map_smul' := fun r z => by ext x; simp [mul_smul] }

private noncomputable def imL (L : Type*) [AddCommGroup L] [Module ℝ L] : (ℂ ⊗[ℝ] L) →ₗ[ℝ] L :=
  TensorProduct.lift
    { toFun := fun z => z.im • LinearMap.id
      map_add' := fun z w => by ext x; simp [add_smul]
      map_smul' := fun r z => by ext x; simp [mul_smul] }

private lemma reL_tmul {L : Type*} [AddCommGroup L] [Module ℝ L] (z : ℂ) (x : L) :
    reL L (z ⊗ₜ[ℝ] x) = z.re • x := rfl

private lemma imL_tmul {L : Type*} [AddCommGroup L] [Module ℝ L] (z : ℂ) (x : L) :
    imL L (z ⊗ₜ[ℝ] x) = z.im • x := rfl

private lemma decomp_complexify {L : Type*} [AddCommGroup L] [Module ℝ L] (u : ℂ ⊗[ℝ] L) :
    u = (1 : ℂ) ⊗ₜ[ℝ] reL L u + Complex.I ⊗ₜ[ℝ] imL L u := by
  refine u.induction_on ?_ ?_ ?_
  · simp
  · intro z x
    rw [reL_tmul, imL_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  · intro u v hu hv
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]
    conv_lhs => rw [hu, hv]
    abel

private lemma reL_I_smul {L : Type*} [AddCommGroup L] [Module ℝ L] (u : ℂ ⊗[ℝ] L) :
    reL L (Complex.I • u) = -imL L u := by
  refine u.induction_on ?_ ?_ ?_
  · simp
  · intro z x
    rw [TensorProduct.smul_tmul', smul_eq_mul, reL_tmul, imL_tmul]
    simp [Complex.mul_re]
  · intro u v hu hv
    rw [smul_add, map_add, map_add, hu, hv, neg_add]

private lemma reL_lie_one_tmul {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (x : L) (u : ℂ ⊗[ℝ] L) :
    reL L ⁅(1 : ℂ) ⊗ₜ[ℝ] x, u⁆ = ⁅x, reL L u⁆ := by
  refine u.induction_on ?_ ?_ ?_
  · have h0 : ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (0 : ℂ ⊗[ℝ] L)⁆ = 0 := map_zero (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x))
    rw [h0, map_zero, lie_zero]
  · intro z y
    change reL L ((1 * z) ⊗ₜ[ℝ] ⁅x, y⁆) = ⁅x, reL L (z ⊗ₜ[ℝ] y)⁆
    rw [one_mul, reL_tmul, reL_tmul, lie_smul]
  · intro u v hu hv
    rw [LieRing.lie_add, map_add, map_add, lie_add, hu, hv]

/-- If `L` is a finite-dimensional simple real Lie algebra with strictly negative-definite
Killing form, then its complexification `ℂ ⊗[ℝ] L` is a simple complex Lie algebra. -/
private lemma isSimple_complexify_of_killing_neg_def
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSimple ℝ L]
    (hkf : ∀ X : L, X ≠ 0 → killingForm ℝ L X X < 0) :
    LieAlgebra.IsSimple ℂ (ℂ ⊗[ℝ] L) := by
  constructor
  · intro I
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    by_cases htop : I = ⊤
    · exact Or.inr htop
    exfalso
    let I_real : LieIdeal ℝ L :=
      { carrier := {x : L | (1 : ℂ) ⊗ₜ[ℝ] x ∈ I}
        add_mem' := fun {x y} hx hy => by
          simpa [TensorProduct.tmul_add] using I.add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun r {x} hx => by
          have h1 : (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] x) ∈ I := I.smul_mem (r : ℂ) hx
          simpa [TensorProduct.smul_tmul', TensorProduct.tmul_smul] using h1
        lie_mem := fun {x y} hy => by
          have h1 : ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ ∈ I := I.lie_mem hy
          simpa using h1 }
    have hI_real_bot : I_real = ⊥ := by
      rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (L := L) I_real with h | h
      · exact h
      · exfalso
        apply htop
        rw [eq_top_iff]
        intro u _
        have hre : (1 : ℂ) ⊗ₜ[ℝ] reL L u ∈ I := by
          change reL L u ∈ I_real
          rw [h]; trivial
        have him : (1 : ℂ) ⊗ₜ[ℝ] imL L u ∈ I := by
          change imL L u ∈ I_real
          rw [h]; trivial
        have him' : Complex.I ⊗ₜ[ℝ] imL L u ∈ I := by
          have := I.smul_mem Complex.I him
          simpa [TensorProduct.smul_tmul'] using this
        rw [decomp_complexify u]
        exact I.add_mem hre him'
    let K : LieIdeal ℝ L :=
      { carrier := {x : L | ∃ u ∈ I, reL L u = x}
        add_mem' := by
          rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
          exact ⟨u + v, I.add_mem hu hv, map_add _ u v⟩
        zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
        smul_mem' := by
          rintro r x ⟨u, hu, rfl⟩
          refine ⟨(r : ℂ) • u, I.smul_mem (r : ℂ) hu, ?_⟩
          exact map_smul (reL L) r u
        lie_mem := by
          rintro x y ⟨u, hu, rfl⟩
          exact ⟨⁅(1 : ℂ) ⊗ₜ[ℝ] x, u⁆, I.lie_mem hu, reL_lie_one_tmul x u⟩ }
    have hK_top : K = ⊤ := by
      rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (L := L) K with h | h
      · exfalso
        apply hbot
        rw [eq_bot_iff]
        intro u hu
        have hre0 : reL L u = 0 := by
          have : reL L u ∈ K := ⟨u, hu, rfl⟩
          rwa [h] at this
        have him0 : imL L u = 0 := by
          have : reL L (Complex.I • u) ∈ K := ⟨Complex.I • u, I.smul_mem Complex.I hu, rfl⟩
          rw [reL_I_smul, h] at this
          simpa using this
        rw [decomp_complexify u, hre0, him0]
        simp
      · exact h
    have hre_inj : ∀ u ∈ I, reL L u = 0 → u = 0 := by
      intro u hu hre0
      have hu' : u = Complex.I ⊗ₜ[ℝ] imL L u := by
        calc u = (1 : ℂ) ⊗ₜ[ℝ] reL L u + Complex.I ⊗ₜ[ℝ] imL L u := decomp_complexify u
          _ = (1 : ℂ) ⊗ₜ[ℝ] 0 + Complex.I ⊗ₜ[ℝ] imL L u := by rw [hre0]
          _ = Complex.I ⊗ₜ[ℝ] imL L u := by simp
      have h1 : (1 : ℂ) ⊗ₜ[ℝ] imL L u ∈ I := by
        have := I.smul_mem (-Complex.I) hu
        rw [hu', TensorProduct.smul_tmul', smul_eq_mul] at this
        simpa using this
      have him0 : imL L u = 0 := by
        change imL L u ∈ I_real at h1
        rwa [hI_real_bot] at h1
      rw [hu', him0, TensorProduct.tmul_zero]
    have hexJ : ∀ x : L, ∃ y : L, (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y ∈ I := by
      intro x
      have hxK : x ∈ K := by rw [hK_top]; trivial
      obtain ⟨u, huI, hre⟩ := hxK
      refine ⟨imL L u, ?_⟩
      rwa [← hre, ← decomp_complexify u]
    choose J hJ using hexJ
    have hJ_uniq : ∀ x y : L, (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y ∈ I → y = J x := by
      intro x y hmem
      have hdiff : Complex.I ⊗ₜ[ℝ] (y - J x) ∈ I := by
        have h1 := I.sub_mem hmem (hJ x)
        have h2 : ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) -
            ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] J x) = Complex.I ⊗ₜ[ℝ] (y - J x) := by
          rw [TensorProduct.tmul_sub]
          abel
        rwa [h2] at h1
      have h0 : Complex.I ⊗ₜ[ℝ] (y - J x) = 0 := hre_inj _ hdiff (by simp [reL_tmul])
      have him0 := congrArg (imL L) h0
      simp only [imL_tmul, Complex.I_im, one_smul, map_zero] at him0
      exact sub_eq_zero.mp him0
    let Jlin : L →ₗ[ℝ] L :=
      { toFun := J
        map_add' := fun x y => by
          symm
          apply hJ_uniq
          have hadd := I.add_mem (hJ x) (hJ y)
          simpa [TensorProduct.tmul_add, add_add_add_comm] using hadd
        map_smul' := fun r x => by
          symm
          apply hJ_uniq
          have hsm := I.smul_mem (r : ℂ) (hJ x)
          simpa [smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul] using hsm }
    have hJ_sq : Jlin ∘ₗ Jlin = -LinearMap.id := by
      ext x
      change J (J x) = -x
      symm
      apply hJ_uniq
      have hm := I.smul_mem (-Complex.I) (hJ x)
      have heq : (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] J x) =
          (1 : ℂ) ⊗ₜ[ℝ] J x + Complex.I ⊗ₜ[ℝ] (-x) := by
        rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
        have h1 : (-Complex.I) * (1 : ℂ) = -Complex.I := mul_one _
        have h2 : (-Complex.I) * Complex.I = (1 : ℂ) := by simp
        rw [h1, h2, TensorProduct.neg_tmul, ← TensorProduct.tmul_neg, add_comm]
      rwa [heq] at hm
    have hJ_lie : ∀ x y : L, ⁅x, Jlin y⁆ = Jlin ⁅x, y⁆ := by
      intro x y
      apply hJ_uniq
      have hbr := I.lie_mem (x := (1 : ℂ) ⊗ₜ[ℝ] x) (hJ y)
      have heq : ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] J y⁆ =
          (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ + Complex.I ⊗ₜ[ℝ] ⁅x, J y⁆ := by
        rw [LieRing.lie_add]
        change (1 * 1) ⊗ₜ[ℝ] ⁅x, y⁆ + (1 * Complex.I) ⊗ₜ[ℝ] ⁅x, J y⁆ = _
        simp
      rwa [heq] at hbr
    have had_J : ∀ x : L, LieAlgebra.ad ℝ L (Jlin x) = Jlin ∘ₗ LieAlgebra.ad ℝ L x := by
      intro x
      ext y
      change ⁅Jlin x, y⁆ = Jlin ⁅x, y⁆
      rw [← neg_neg ⁅Jlin x, y⁆, lie_skew, hJ_lie y x, ← map_neg, lie_skew]
    have hcomm_J : ∀ x : L, LieAlgebra.ad ℝ L x ∘ₗ Jlin = Jlin ∘ₗ LieAlgebra.ad ℝ L x := by
      intro x
      ext y
      exact hJ_lie x y
    have hkf_J : ∀ x : L, killingForm ℝ L (Jlin x) (Jlin x) = -killingForm ℝ L x x := by
      intro x
      change LinearMap.trace ℝ L (LieAlgebra.ad ℝ L (Jlin x) ∘ₗ LieAlgebra.ad ℝ L (Jlin x)) =
        -LinearMap.trace ℝ L (LieAlgebra.ad ℝ L x ∘ₗ LieAlgebra.ad ℝ L x)
      have hcomp : LieAlgebra.ad ℝ L (Jlin x) ∘ₗ LieAlgebra.ad ℝ L (Jlin x) =
          -(LieAlgebra.ad ℝ L x ∘ₗ LieAlgebra.ad ℝ L x) := by
        ext y
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, had_J x]
        have h1 : LieAlgebra.ad ℝ L x (Jlin (LieAlgebra.ad ℝ L x y)) =
            Jlin (LieAlgebra.ad ℝ L x (LieAlgebra.ad ℝ L x y)) :=
          LinearMap.congr_fun (hcomm_J x) (LieAlgebra.ad ℝ L x y)
        rw [h1]
        exact LinearMap.congr_fun hJ_sq (LieAlgebra.ad ℝ L x (LieAlgebra.ad ℝ L x y))
      rw [hcomp, map_neg]
    have hne : ∃ x : L, x ≠ 0 := by
      by_contra! h0
      apply LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L)
      exact ⟨fun x y => by rw [h0 x, zero_lie]⟩
    obtain ⟨x, hx⟩ := hne
    have hJx : Jlin x ≠ 0 := by
      intro h0
      have := LinearMap.congr_fun hJ_sq x
      simp [h0] at this
      exact hx this
    have h1 := hkf x hx
    have h2 := hkf (Jlin x) hJx
    rw [hkf_J x] at h2
    linarith
  · intro hab
    apply LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L)
    refine ⟨fun x y => ?_⟩
    have h0 : ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆ = 0 := hab.trivial _ _
    have h1 := congrArg (reL L) h0
    simpa [reL_tmul] using h1

/-- Complexification of a Lie algebra with negative-definite Killing form is `IsKilling ℂ`. -/
private lemma isKilling_complexify_of_killing_neg_def
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (hkf : ∀ X : L, X ≠ 0 → killingForm ℝ L X X < 0) :
    LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L) := by
  have hreal_nondeg : ∀ X : L, (∀ Y : L, killingForm ℝ L X Y = 0) → X = 0 := by
    intro X hX
    by_contra hne
    exact (hkf X hne).ne (hX X)
  have hkf_tmul : ∀ x y : L,
      killingForm ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x) ((1 : ℂ) ⊗ₜ[ℝ] y) =
        (killingForm ℝ L x y : ℂ) := by
    intro x y
    change LinearMap.trace ℂ (ℂ ⊗[ℝ] L)
      (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x) ∘ₗ
        LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] y)) =
      ((LinearMap.trace ℝ L (LieAlgebra.ad ℝ L x ∘ₗ LieAlgebra.ad ℝ L y) : ℝ) : ℂ)
    have h1 : LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] x) =
        (LieAlgebra.ad ℝ L x).baseChange ℂ := LieModule.toEnd_baseChange ℝ ℂ L L x
    have h2 : LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] y) =
        (LieAlgebra.ad ℝ L y).baseChange ℂ := LieModule.toEnd_baseChange ℝ ℂ L L y
    rw [h1, h2, ← LinearMap.baseChange_comp, LinearMap.trace_baseChange]
    rfl
  constructor
  rw [eq_bot_iff]
  intro u hu
  rw [LieIdeal.mem_killingCompl] at hu
  have hu_all : ∀ y : L, killingForm ℂ (ℂ ⊗[ℝ] L) ((1 : ℂ) ⊗ₜ[ℝ] y) u = 0 := fun y =>
    hu ((1 : ℂ) ⊗ₜ[ℝ] y) trivial
  have hdecomp := decomp_complexify u
  have hre_zero : reL L u = 0 := by
    apply hreal_nondeg
    intro y
    have h := hu_all y
    rw [hdecomp, map_add, show Complex.I ⊗ₜ[ℝ] imL L u = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] imL L u) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, hkf_tmul, hkf_tmul] at h
    have hre := congrArg Complex.re h
    simpa [LieModule.traceForm_comm ℝ L L] using hre
  have him_zero : imL L u = 0 := by
    apply hreal_nondeg
    intro y
    have h := hu_all y
    rw [hdecomp, map_add, show Complex.I ⊗ₜ[ℝ] imL L u = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] imL L u) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, hkf_tmul, hkf_tmul] at h
    have him := congrArg Complex.im h
    simpa [LieModule.traceForm_comm ℝ L L] using him
  rw [hdecomp, hre_zero, him_zero]
  simp

/-- Root-space dimension formula: for a finite-dimensional Killing Lie algebra over ℂ with
Cartan subalgebra `H` and base `b`, `finrank ℂ L = b.support.card + Fintype.card H.root`. -/
private lemma finrank_eq_base_add_roots
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsKilling ℂ L] [Nontrivial L]
    (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) :
    Module.finrank ℂ L = b.support.card + Fintype.card H.root := by
  classical
  let f : LieModule.Weight ℂ H L → Submodule ℂ L :=
    fun χ => (LieAlgebra.rootSpace H χ : Submodule ℂ L)
  have hindep : iSupIndep f := by
    have h0 := LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace ℂ H L)
    exact h0.comp (f := fun χ : LieModule.Weight ℂ H L => (χ : H → ℂ)) DFunLike.coe_injective
  have hsup : ⨆ χ : LieModule.Weight ℂ H L, f χ = ⊤ := by
    rw [eq_top_iff]
    rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top ℂ H L)]
    refine iSup_le fun α => ?_
    by_cases hα : LieModule.genWeightSpace L α = ⊥
    · rw [hα]; exact bot_le
    · exact le_iSup f ⟨α, hα⟩
  have hds : DirectSum.IsInternal f :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hsup
  let e1 : (⨁ χ : LieModule.Weight ℂ H L, f χ) ≃ₗ[ℂ] L :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap f) hds
  let e2 : (⨁ χ : LieModule.Weight ℂ H L, f χ) ≃ₗ[ℂ] (∀ χ : LieModule.Weight ℂ H L, f χ) :=
    DirectSum.linearEquivFunOnFintype ℂ (LieModule.Weight ℂ H L) (fun χ => f χ)
  have hsum : Module.finrank ℂ L =
      ∑ χ : LieModule.Weight ℂ H L, Module.finrank ℂ (f χ) := by
    rw [← e1.finrank_eq, e2.finrank_eq, Module.finrank_pi_fintype]
  rw [hsum]
  -- H ≠ ⊥ since L is nontrivial and Killing
  have hH_ne_bot : H ≠ ⊥ := by
    intro hH0
    have h0 : LieAlgebra.rootSpace H (0 : H → ℂ) = ⊥ := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ L H, hH0]
      rfl
    -- If H = ⊥ then every linear map H → ℂ is 0, so every weight is 0, hence L = ⊥
    have hLbot : (⊤ : Submodule ℂ L) = ⊥ := by
      rw [← hsup]
      refine iSup_eq_bot.mpr fun χ => ?_
      have hχ0 : (χ : H → ℂ) = 0 := by
        ext ⟨x, hx⟩
        have hx0 : x = 0 := by rw [hH0] at hx; exact hx
        have hx0' : (⟨x, hx⟩ : H) = 0 := Subtype.ext hx0
        rw [hx0']
        exact map_zero χ.toLinear
      change (LieAlgebra.rootSpace H (χ : H → ℂ) : Submodule ℂ L) = ⊥
      rw [hχ0, h0]
      rfl
    obtain ⟨x, y, hxy⟩ := exists_pair_ne L
    have hx : x ∈ (⊤ : Submodule ℂ L) := trivial
    have hy : y ∈ (⊤ : Submodule ℂ L) := trivial
    rw [hLbot, Submodule.mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  have hzero_ne : LieModule.genWeightSpace L (0 : H → ℂ) ≠ ⊥ := by
    change LieAlgebra.rootSpace H (0 : H → ℂ) ≠ ⊥
    rw [LieAlgebra.rootSpace_zero_eq ℂ L H]
    intro h
    apply hH_ne_bot
    ext x
    have hx : x ∈ H.toLieSubmodule ↔ x ∈ (⊥ : LieSubmodule ℂ H L) := by rw [h]
    simpa using hx
  let w0 : LieModule.Weight ℂ H L := ⟨0, hzero_ne⟩
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : LieModule.Weight ℂ H L => Module.finrank ℂ (f χ)) (Finset.mem_univ w0)
  rw [← hsplit]
  have h0_dim : Module.finrank ℂ (f w0) = b.support.card := by
    have heq0 : f w0 = (H : Submodule ℂ L) := by
      change (LieAlgebra.rootSpace H (0 : H → ℂ) : Submodule ℂ L) = (H : Submodule ℂ L)
      rw [LieAlgebra.rootSpace_zero_eq ℂ L H]
      rfl
    rw [heq0]
    change Module.finrank ℂ H = b.support.card
    have hdual : Module.finrank ℂ (Module.Dual ℂ H) = Module.finrank ℂ H :=
      Subspace.dual_finrank_eq
    have hbas : Module.finrank ℂ (Module.Dual ℂ H) = b.support.card := by
      have hcard := Module.finrank_eq_card_basis b.toWeightBasis
      simpa using hcard
    rw [← hdual, hbas]
  have hroots_dim : ∑ χ ∈ Finset.univ.erase w0, Module.finrank ℂ (f χ) = Fintype.card H.root := by
    have hone : ∀ χ ∈ Finset.univ.erase w0, Module.finrank ℂ (f χ) = 1 := by
      intro χ hχ
      have hnz : χ.IsNonZero := by
        intro hz
        apply (Finset.mem_erase.mp hχ).1
        ext x
        exact congrFun hz x
      exact LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ hnz
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_eq : (Finset.univ.erase w0 : Finset (LieModule.Weight ℂ H L)).card =
        Fintype.card H.root := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun χ hχ => ⟨χ, ?_⟩) ?_ ?_ ?_
      · simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hz
        apply (Finset.mem_erase.mp hχ).1
        ext x
        exact congrFun hz x
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h; exact congrArg Subtype.val h
      · intro r _
        refine ⟨r.1, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Subtype.ext rfl⟩
        intro heq
        exact (H.isNonZero_coe_root r) (by rw [heq]; rfl)
    exact hcard_eq
  rw [h0_dim, hroots_dim]

/-- Bridge theorem: from a simple Lie subalgebra `L ≤ so(n, ℝ)`, construct a finite, reduced,
crystallographic, irreducible root system `P` over `ℂ` with base `b` whose `support.card + card ι`
equals `finrank ℝ L`. -/
private lemma exists_rootSystem_of_simple_le_so
    (L : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hL : L ≤ LieAlgebra.Orthogonal.so (Fin n) ℝ)
    [LieAlgebra.IsSimple ℝ L] :
    ∃ (L_C : Type) (_ : LieRing L_C) (_ : LieAlgebra ℂ L_C) (_ : FiniteDimensional ℂ L_C)
      (_ : LieAlgebra.IsKilling ℂ L_C) (_ : LieAlgebra.IsSimple ℂ L_C)
      (H : LieSubalgebra ℂ L_C) (_ : H.IsCartanSubalgebra)
      (b : (LieAlgebra.IsKilling.rootSystem H).Base),
      Module.finrank ℝ L = b.support.card + Fintype.card H.root := by
  have hkf := killingForm_neg_def_of_simple_le_so L hL
  let _ : LieAlgebra.IsSimple ℂ (ℂ ⊗[ℝ] L) := isSimple_complexify_of_killing_neg_def hkf
  let _ : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexify_of_killing_neg_def hkf
  have _ : Nontrivial (ℂ ⊗[ℝ] L) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := ℂ ⊗[ℝ] L)
      ⟨fun x y => Subsingleton.elim _ _⟩
  obtain ⟨x₀, hH⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ (ℂ ⊗[ℝ] L)
  let H : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) := LieSubalgebra.engel ℂ x₀
  let _ : H.IsCartanSubalgebra := hH
  obtain ⟨b⟩ := (LieAlgebra.IsKilling.rootSystem H).nonempty_base
  refine ⟨ℂ ⊗[ℝ] L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    H, hH, b, ?_⟩
  have hfr : Module.finrank ℂ (ℂ ⊗[ℝ] L) = Module.finrank ℝ L := by
    let e := Module.finBasis ℝ L
    let eC := e.baseChange ℂ
    rw [Module.finrank_eq_card_basis eC, Module.finrank_eq_card_basis e]
    simp
  rw [← hfr]
  exact finrank_eq_base_add_roots H b

end CompactSimpleBridge


end Part12

end SolverF.H4

namespace SolverF.H4.Dynkin

/-! ### Part 3: Classification of connected crystallographic Cartan matrices -/

/-- Canonical Cartan matrices for types A_r, B_r, D_r, G_2, F_4, E_r. -/
private def isCartanA (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∀ i j : Fin r, M i j =
    if i = j then 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

private def isCartanB (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  2 ≤ r ∧ ∀ i j : Fin r, M i j =
    if i = j then 2
    else if i.val = r - 2 ∧ j.val = r - 1 then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

private def isCartanD (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  4 ≤ r ∧ ∀ i j : Fin r, M i j =
    if i = j then 2
    else if (i.val + 1 = j.val ∧ j.val + 1 < r) ∨
            (j.val + 1 = i.val ∧ i.val + 1 < r) ∨
            (i.val + 3 = r ∧ j.val + 1 = r) ∨
            (j.val + 3 = r ∧ i.val + 1 = r) then -1
    else 0

private def isCartanG2 (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  M 0 0 = 2 ∧ M 1 1 = 2 ∧ M 0 1 = -1 ∧ M 1 0 = -3

private def isCartanF4 (M : Matrix (Fin 4) (Fin 4) ℤ) : Prop :=
  ∀ i j : Fin 4, M i j =
    if i = j then 2
    else if i.val = 1 ∧ j.val = 2 then -2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

private def isCartanE (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  (r = 6 ∨ r = 7 ∨ r = 8) ∧ ∀ i j : Fin r, M i j =
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 3) ∨ (j.val = 0 ∧ i.val = 3) ∨
            (1 ≤ i.val ∧ i.val + 1 = j.val) ∨ (1 ≤ j.val ∧ j.val + 1 = i.val) then -1
    else 0

/-! #### Step 3.1: Lifting integer `Matrix.PosDef` to the real quadratic form `Q(x) > 0` -/

private lemma rat_quad_pos_of_int_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℤ} (hM : M.PosDef) (q : V → ℚ) (hq : q ≠ 0) :
    0 < ∑ i : V, ∑ j : V, q i * (M i j : ℚ) * q j := by
  let D : ℕ := ∏ i : V, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  have hDq_int : ∀ i : V, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q i := by
    intro i
    have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨(q i).num * (k : ℤ), ?_⟩
    have hqeq : q i = ((q i).num : ℚ) / ((q i).den : ℚ) := (Rat.num_div_den (q i)).symm
    have hden_ne : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).pos.ne'
    conv_rhs => rw [hqeq, hk]
    push_cast
    field_simp [hden_ne]
  choose z hz using hDq_int
  have hz_ne : z ≠ 0 := by
    intro hz0
    apply hq
    ext i
    have hi := hz i
    rw [hz0, Pi.zero_apply, Int.cast_zero] at hi
    have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    exact (mul_eq_zero.mp hi.symm).resolve_left hDne
  have hpos_int : (0 : ℤ) < star z ⬝ᵥ M *ᵥ z := by
    have h1 := hM.2 (x := Finsupp.equivFunOnFinite.symm z) (by
      intro h0
      apply hz_ne
      ext i
      have := congrArg (fun f : V →₀ ℤ => f i) h0
      simpa using this)
    simpa [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h1
  have hpos_q : (0 : ℚ) < ((star z ⬝ᵥ M *ᵥ z : ℤ) : ℚ) := by exact_mod_cast hpos_int
  have heq : ((star z ⬝ᵥ M *ᵥ z : ℤ) : ℚ) =
      (D : ℚ) ^ 2 * ∑ i : V, ∑ j : V, q i * (M i j : ℚ) * q j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz i, hz j]
    ring
  rw [heq] at hpos_q
  have hD2 : (0 : ℚ) < (D : ℚ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hD_pos)
  nlinarith

private lemma real_quad_pos_of_int_posDef {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℤ} (hM : M.PosDef) (x : V → ℝ) (hx : x ≠ 0) :
    0 < ∑ i : V, ∑ j : V, x i * (M i j : ℝ) * x j := by
  let MR : Matrix V V ℝ := M.map (Int.cast : ℤ → ℝ)
  have hMR_herm : MR.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, MR, Matrix.map_apply, star_trivial]
    have h := congr_fun (congr_fun hM.1 i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using congrArg (Int.cast : ℤ → ℝ) h
  have heig_pos : ∀ k : V, 0 < hMR_herm.eigenvalues k := by
    intro k
    by_contra! hle
    rcases hle.lt_or_eq with hlt | heq0
    · let u : V → ℝ := (hMR_herm.eigenvectorBasis k).ofLp
      have hu_norm : ∑ i : V, u i ^ 2 = 1 := by
        have h1 := hMR_herm.eigenvectorBasis.orthonormal.1 k
        have h2 : ‖hMR_herm.eigenvectorBasis k‖ ^ 2 = 1 := by rw [h1]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at h2
        simpa [u, Real.norm_eq_abs, sq_abs] using h2
      have hu_eig : MR *ᵥ u = hMR_herm.eigenvalues k • u := by
        have h := hMR_herm.mulVec_eigenvectorBasis k
        simpa [u] using h
      have hu_val : ∑ i : V, ∑ j : V, u i * (M i j : ℝ) * u j = hMR_herm.eigenvalues k := by
        have h1 : u ⬝ᵥ (MR *ᵥ u) = hMR_herm.eigenvalues k := by
          rw [hu_eig, dotProduct_smul, smul_eq_mul]
          have : u ⬝ᵥ u = 1 := by
            simpa [dotProduct, sq] using hu_norm
          rw [this, mul_one]
        rw [← h1]
        simp only [dotProduct, Matrix.mulVec, MR, Matrix.map_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      let Q : (V → ℝ) → ℝ := fun y => ∑ i : V, ∑ j : V, y i * (M i j : ℝ) * y j
      have hQ_cont : Continuous Q := by
        dsimp [Q]
        fun_prop
      have hQu : Q u < 0 := by change ∑ i : V, ∑ j : V, u i * (M i j : ℝ) * u j < 0; rw [hu_val]; exact hlt
      have hu_ne : u ≠ 0 := by
        intro hu0
        simp [hu0] at hu_norm
      have hU : {y : V → ℝ | Q y < 0 ∧ y ≠ 0} ∈ nhds u := by
        refine Filter.inter_mem (hQ_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds hQu)) ?_
        exact isOpen_ne.mem_nhds hu_ne
      rw [Metric.mem_nhds_iff] at hU
      obtain ⟨ε, hε, hball⟩ := hU
      have hrat : ∀ i : V, ∃ q : ℚ, |(q : ℝ) - u i| < ε := fun i => by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show u i - ε < u i + ε by linarith)
        exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq using hrat
      have hq_mem : (fun i => (q i : ℝ)) ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro i
        simpa [Real.dist_eq] using hq i
      have ⟨hQq_neg, hqR_ne⟩ := hball hq_mem
      have hq_ne : q ≠ 0 := by
        intro hq0
        apply hqR_ne
        ext i; simp [hq0]
      have hQq_pos : (0 : ℝ) < Q (fun i => (q i : ℝ)) := by
        have hposQ := rat_quad_pos_of_int_posDef hM q hq_ne
        have hcast : (0 : ℝ) < ((∑ i : V, ∑ j : V, q i * (M i j : ℚ) * q j : ℚ) : ℝ) := by
          exact_mod_cast hposQ
        simpa [Q] using hcast
      linarith
    · have hdetR : MR.det = 0 := by
        rw [hMR_herm.det_eq_prod_eigenvalues]
        exact Finset.prod_eq_zero (Finset.mem_univ k) heq0
      have hdet_int : M.det = 0 := by
        have h1 : (M.det : ℝ) = MR.det := by
          have := RingHom.map_det (Int.castRingHom ℝ) M
          simpa [MR] using this
        rw [hdetR] at h1
        exact_mod_cast h1
      let MQ : Matrix V V ℚ := M.map (Int.cast : ℤ → ℚ)
      have hdetQ : MQ.det = 0 := by
        have h1 : (M.det : ℚ) = MQ.det := by
          have := RingHom.map_det (Int.castRingHom ℚ) M
          simpa [MQ] using this
        rw [hdet_int, Int.cast_zero] at h1
        exact h1.symm
      obtain ⟨q, hq_ne, hMq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
      have hzero : ∑ i : V, ∑ j : V, q i * (M i j : ℚ) * q j = 0 := by
        have h1 : q ⬝ᵥ (MQ *ᵥ q) = 0 := by rw [hMq, dotProduct_zero]
        rw [← h1]
        simp only [dotProduct, Matrix.mulVec, MQ, Matrix.map_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      exact (rat_quad_pos_of_int_posDef hM q hq_ne).ne' hzero
  let b := hMR_herm.eigenvectorBasis
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hxE_ne : xE ≠ 0 := by
    intro h0
    apply hx
    ext i
    exact congrArg (fun u : EuclideanSpace ℝ V => u i) h0
  have hinner_eq : inner ℝ xE (Matrix.toLpLin 2 2 MR xE) =
      ∑ i : V, ∑ j : V, x i * (M i j : ℝ) * x j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, dotProduct, Pi.star_apply, star_trivial,
      Matrix.mulVec, MR, Matrix.map_apply, xE]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← hinner_eq]
  have hrepr : ∑ k : V, hMR_herm.eigenvalues k * (b.repr xE k) ^ 2 =
      inner ℝ xE (Matrix.toLpLin 2 2 MR xE) := by
    have h1 : Matrix.toLpLin 2 2 MR xE =
        ∑ k : V, (b.repr xE k * hMR_herm.eigenvalues k) • b k := by
      conv_lhs => rw [← b.sum_repr xE]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      have hek : Matrix.toLpLin 2 2 MR (b k) = hMR_herm.eigenvalues k • b k := by
        ext i
        have := congrFun (hMR_herm.mulVec_eigenvectorBasis k) i
        simpa [Matrix.toLpLin_apply, b] using this
      rw [hek, smul_smul]
    rw [h1, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, b.repr_apply_apply, real_inner_comm]
    ring
  rw [← hrepr]
  have hex : ∃ k : V, b.repr xE k ≠ 0 := by
    by_contra! h0
    apply hxE_ne
    apply b.repr.injective
    ext k
    simpa using h0 k
  obtain ⟨k₀, hk₀⟩ := hex
  exact Finset.sum_pos' (fun k _ => mul_nonneg (heig_pos k).le (sq_nonneg _))
    ⟨k₀, Finset.mem_univ _, mul_pos (heig_pos k₀) (sq_pos_of_ne_zero hk₀)⟩

/-! #### Step 3.2: Universal real quadratic form `Q(x) > 0` for a Cartan matrix -/

/-- Symmetric edge weight `W i j = (C i j * C j i).toNat` for `i ≠ j`, and `0` for `i = j`. -/
private def edgeWeight {V : Type*} [DecidableEq V] (C : Matrix V V ℤ) (i j : V) : ℕ :=
  if i = j then 0 else (C i j * C j i).toNat

/-- Underlying simple graph of a Cartan matrix (`i ≠ j` and `C i j ≠ 0`). -/
private def dynkinGraph {V : Type*} [DecidableEq V] (C : Matrix V V ℤ)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0) : SimpleGraph V where
  Adj i j := i ≠ j ∧ C i j ≠ 0
  symm := ⟨fun i j h => ⟨h.1.symm, mt (hsym0 j i).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma cartan_real_quad_pos {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2)
    (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (x : V → ℝ) (hx : x ≠ 0) :
    0 < 2 * (∑ i : V, x i ^ 2) -
      ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
  obtain ⟨d, hd_pos, hMd⟩ := hpos
  let y : V → ℝ := fun i => x i / Real.sqrt (d i : ℝ)
  have hd_posR : ∀ i : V, (0 : ℝ) < (d i : ℝ) := fun i => by exact_mod_cast hd_pos i
  have hsq_pos : ∀ i : V, 0 < Real.sqrt (d i : ℝ) := fun i => Real.sqrt_pos.mpr (hd_posR i)
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    ext i
    have hi : x i / Real.sqrt (d i : ℝ) = 0 := congrFun hy0 i
    exact (div_eq_zero_iff.mp hi).resolve_right (hsq_pos i).ne'
  have hQ := real_quad_pos_of_int_posDef hMd y hy_ne
  have hsym_d : ∀ i j : V, C i j * d j = C j i * d i := by
    intro i j
    have h := congr_fun (congr_fun hMd.1 j) i
    simpa [Matrix.conjTranspose_apply, Matrix.mul_diagonal, star_trivial] using h
  have hterm : ∀ i j : V,
      y i * ((C * Matrix.diagonal d) i j : ℝ) * y j =
        (if i = j then 2 * x i ^ 2 else -(Real.sqrt (edgeWeight C i j : ℝ) * x i * x j)) := by
    intro i j
    simp only [Matrix.mul_diagonal, Int.cast_mul, y]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hdiag i]
      have hne : Real.sqrt (d i : ℝ) ≠ 0 := (hsq_pos i).ne'
      push_cast
      field_simp [hne]
      rw [Real.sq_sqrt (hd_posR i).le]
    · rw [if_neg hij]
      have hci : C i j ≤ 0 := hle i j hij
      have hcj : C j i ≤ 0 := hle j i (Ne.symm hij)
      have hprod_nn : 0 ≤ C i j * C j i := mul_nonneg_of_nonpos_of_nonpos hci hcj
      have hw_eq : (edgeWeight C i j : ℝ) = (C i j : ℝ) * (C j i : ℝ) := by
        simp only [edgeWeight, if_neg hij]
        exact_mod_cast Int.toNat_of_nonneg hprod_nn
      have hsymR : (C i j : ℝ) * (d j : ℝ) = (C j i : ℝ) * (d i : ℝ) := by
        exact_mod_cast hsym_d i j
      have hneg_val : (C i j : ℝ) * (d j : ℝ) / (Real.sqrt (d i : ℝ) * Real.sqrt (d j : ℝ)) =
          -Real.sqrt (edgeWeight C i j : ℝ) := by
        have hle0 : (C i j : ℝ) * (d j : ℝ) / (Real.sqrt (d i : ℝ) * Real.sqrt (d j : ℝ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hci) (hd_posR j).le)
            (mul_nonneg (hsq_pos i).le (hsq_pos j).le)
        rw [← neg_eq_iff_eq_neg]
        apply Eq.symm
        apply Real.sqrt_eq_iff_eq_sq (by rw [hw_eq]; exact_mod_cast hprod_nn) (by linarith) |>.mpr
        rw [hw_eq, neg_sq, div_pow, mul_pow, mul_pow, Real.sq_sqrt (hd_posR i).le,
          Real.sq_sqrt (hd_posR j).le]
        have hdi_ne : (d i : ℝ) ≠ 0 := (hd_posR i).ne'
        have hdj_ne : (d j : ℝ) ≠ 0 := (hd_posR j).ne'
        field_simp [hdi_ne, hdj_ne]
        linear_combination -(C i j : ℝ) * hsymR
      calc (x i / Real.sqrt (d i : ℝ)) * ((C i j : ℝ) * (d j : ℝ)) * (x j / Real.sqrt (d j : ℝ))
          = ((C i j : ℝ) * (d j : ℝ) / (Real.sqrt (d i : ℝ) * Real.sqrt (d j : ℝ))) * x i * x j := by
              ring
        _ = -(Real.sqrt (edgeWeight C i j : ℝ) * x i * x j) := by rw [hneg_val]; ring
  have hsum_eq : ∑ i : V, ∑ j : V, y i * ((C * Matrix.diagonal d) i j : ℝ) * y j =
      2 * (∑ i : V, x i ^ 2) -
        ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
    simp_rw [hterm]
    have hsplit : ∀ i : V, (∑ j : V, if i = j then 2 * x i ^ 2
          else -(Real.sqrt (edgeWeight C i j : ℝ) * x i * x j)) =
        2 * x i ^ 2 - ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
      intro i
      have hw0 : Real.sqrt (edgeWeight C i i : ℝ) * x i * x i = 0 := by
        simp [edgeWeight]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j => Real.sqrt (edgeWeight C i j : ℝ) * x i * x j) (Finset.mem_univ i),
        hw0, zero_add, if_pos rfl, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.mul_sum]
  rwa [hsum_eq] at hQ

/-! #### Step 3.3: Consequences of `cartan_real_quad_pos` -/

private lemma edgeWeight_symm {V : Type*} [DecidableEq V] (C : Matrix V V ℤ) (i j : V) :
    edgeWeight C i j = edgeWeight C j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp [edgeWeight, hij, Ne.symm hij, mul_comm]

private lemma edgeWeight_pos_iff {V : Type*} [DecidableEq V] {C : Matrix V V ℤ}
    (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0) (i j : V) :
    0 < edgeWeight C i j ↔ (dynkinGraph C hsym0).Adj i j := by
  by_cases hij : i = j
  · subst hij; simp [edgeWeight, dynkinGraph]
  · rw [edgeWeight, if_neg hij]
    change 0 < (C i j * C j i).toNat ↔ i ≠ j ∧ C i j ≠ 0
    have hci := hle i j hij
    have hcj := hle j i (Ne.symm hij)
    constructor
    · intro hpos
      refine ⟨hij, fun h0 => ?_⟩
      rw [h0, zero_mul] at hpos
      simp at hpos
    · rintro ⟨-, hne⟩
      have hne' : C j i ≠ 0 := mt (hsym0 i j).mpr hne
      have hprod : 0 < C i j * C j i :=
        mul_pos_of_neg_of_neg (lt_of_le_of_ne hci hne) (lt_of_le_of_ne hcj hne')
      omega

/-- For any vertex `v`, the sum of incident edge weights is at most 3. -/
private lemma sum_edgeWeight_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2)
    (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (v : V) :
    ∑ u : V, edgeWeight C v u ≤ 3 := by
  let x : V → ℝ := fun u => if u = v then 2 else Real.sqrt (edgeWeight C v u : ℝ)
  have hx : x ≠ 0 := by
    intro h0
    have := congrFun h0 v
    simp [x] at this
  have hQ := cartan_real_quad_pos hdiag hle hpos x hx
  have hx_nn : ∀ u : V, 0 ≤ x u := fun u => by
    dsimp [x]; split_ifs <;> positivity
  have hsum_sq : ∑ i : V, x i ^ 2 = 4 + ∑ u : V, (edgeWeight C v u : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase _ (fun u => (edgeWeight C v u : ℝ)) (Finset.mem_univ v)]
    have hvv : (edgeWeight C v v : ℝ) = 0 := by simp [edgeWeight]
    rw [hvv, zero_add]
    have hxv : x v ^ 2 = 4 := by simp [x]; norm_num
    rw [hxv]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    simp only [x, if_neg huv, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcross_ge : 4 * ∑ u : V, (edgeWeight C v u : ℝ) ≤
      ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
    have h1 : ∀ i : V,
        (if i = v then 2 * ∑ u : V, (edgeWeight C v u : ℝ)
         else 2 * (edgeWeight C v i : ℝ)) ≤
        ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
      intro i
      by_cases hiv : i = v
      · subst hiv
        rw [if_pos rfl, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hjv : j = i
        · subst hjv; simp [edgeWeight]
        · simp only [x, if_pos rfl, if_neg hjv]
          have hsq : Real.sqrt (edgeWeight C i j : ℝ) * Real.sqrt (edgeWeight C i j : ℝ) =
              (edgeWeight C i j : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
          nlinarith
      · rw [if_neg hiv]
        have hle_single : Real.sqrt (edgeWeight C i v : ℝ) * x i * x v ≤
            ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j :=
          Finset.single_le_sum
            (f := fun j => Real.sqrt (edgeWeight C i j : ℝ) * x i * x j)
            (fun j _ => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hx_nn i)) (hx_nn j))
            (Finset.mem_univ v)
        refine le_trans ?_ hle_single
        simp only [x, if_neg hiv, if_pos rfl, edgeWeight_symm C i v]
        have hsq : Real.sqrt (edgeWeight C v i : ℝ) * Real.sqrt (edgeWeight C v i : ℝ) =
            (edgeWeight C v i : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        nlinarith
    calc 4 * ∑ u : V, (edgeWeight C v u : ℝ)
        = 2 * (∑ u : V, (edgeWeight C v u : ℝ)) + 2 * (∑ u : V, (edgeWeight C v u : ℝ)) := by ring
      _ = ∑ i : V, (if i = v then 2 * ∑ u : V, (edgeWeight C v u : ℝ)
            else 2 * (edgeWeight C v i : ℝ)) := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun i => if i = v then 2 * ∑ u : V, (edgeWeight C v u : ℝ)
              else 2 * (edgeWeight C v i : ℝ)) (Finset.mem_univ v), if_pos rfl]
          congr 1
          rw [← Finset.add_sum_erase Finset.univ (fun u => (edgeWeight C v u : ℝ)) (Finset.mem_univ v)]
          have hvv : (edgeWeight C v v : ℝ) = 0 := by simp [edgeWeight]
          rw [hvv, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => by rw [if_neg (Finset.mem_erase.mp hu).1]
      _ ≤ ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j :=
          Finset.sum_le_sum fun i _ => h1 i
  have hlt4 : (∑ u : V, (edgeWeight C v u : ℝ)) < 4 := by
    rw [hsum_sq] at hQ
    linarith
  have hlt4N : ∑ u : V, edgeWeight C v u < 4 := by
    exact_mod_cast (by simpa using hlt4 : ((∑ u : V, edgeWeight C v u : ℕ) : ℝ) < 4)
  omega

/-- No simple cycles of length ≥ 3 in `dynkinGraph C`. -/
private lemma dynkinGraph_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2)
    (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef) :
    (dynkinGraph C hsym0).IsAcyclic := by
  classical
  intro v c hc
  let G := dynkinGraph C hsym0
  have hlen : 3 ≤ c.length := hc.three_le_length
  let m := c.length
  let f : Fin m → V := fun t => c.getVert t.val
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_supp : c.support.length = m + 1 := c.length_support
  have hf_inj : Function.Injective f := by
    intro a b hab
    -- Map t : Fin m to position in c.support.tail: 0 ↦ m - 1, (k+1) ↦ k
    let pos : Fin m → Fin c.support.tail.length := fun t =>
      ⟨if t.val = 0 then m - 1 else t.val - 1, by
        rw [List.length_tail, hlen_supp]; split_ifs <;> omega⟩
    have hpos_val : ∀ t : Fin m, c.support.tail[pos t] = f t := by
      intro t
      dsimp [pos, f]
      rw [List.getElem_tail]
      split_ifs with ht0
      · have h1 := c.getVert_eq_support_getElem (n := m) le_rfl
        have h2 : c.support[m - 1 + 1]'(by omega) = c.support[m]'(by omega) := by
          congr 1; omega
        rw [h2, ← h1, c.getVert_length, ht0, SimpleGraph.Walk.getVert_zero]
      · have h1 := c.getVert_eq_support_getElem (n := t.val) (le_of_lt t.2)
        have h2 : c.support[t.val - 1 + 1]'(by omega) = c.support[t.val]'(by omega) := by
          congr 1; omega
        rw [h2, ← h1]
    have hEq : c.support.tail[pos a] = c.support.tail[pos b] := by
      rw [hpos_val a, hpos_val b, hab]
    have hpeq : (pos a).val = (pos b).val := (List.Nodup.getElem_inj_iff hnodup).mp hEq
    dsimp [pos] at hpeq
    apply Fin.ext
    split_ifs at hpeq <;> omega
  have hf_adj : ∀ t : Fin m, G.Adj (f t) (f ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    dsimp [f]
    by_cases hlast : t.val + 1 = m
    · have hmod : (t.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      have h := c.adj_getVert_succ t.2
      rw [hlast, c.getVert_length] at h
      rw [hmod, SimpleGraph.Walk.getVert_zero]
      exact h
    · have hmod : (t.val + 1) % m = t.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact c.adj_getVert_succ t.2
  let S : Finset V := Finset.univ.image f
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  let x : V → ℝ := fun u => if u ∈ S then 1 else 0
  have hx_ne : x ≠ 0 := by
    have h0 : f ⟨0, by omega⟩ ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    intro hxz
    have := congrFun hxz (f ⟨0, by omega⟩)
    simp [x, h0] at this
  have hQ := cartan_real_quad_pos hdiag hle hpos x hx_ne
  have hdeg_in_S : ∀ u ∈ S, 2 ≤ (S.filter fun w => G.Adj u w).card := by
    intro u hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hu
    let t₁ : Fin m := ⟨(t.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let t₂ : Fin m := ⟨(t.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hadj₁ : G.Adj (f t) (f t₁) := hf_adj t
    have hadj₂ : G.Adj (f t) (f t₂) := by
      have h1 := hf_adj t₂
      have hstep : (t₂.val + 1) % m = t.val := by
        dsimp [t₂]
        have hlt : t.val < m := t.2
        by_cases ht0 : t.val = 0
        · rw [ht0]; simp only [zero_add]
          rw [Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
        · have : t.val + m - 1 = m + (t.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t.val - 1 < m),
            show t.val - 1 + 1 = t.val by omega, Nat.mod_eq_of_lt hlt]
      have hft : (⟨(t₂.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t := Fin.ext hstep
      rw [hft] at h1
      exact h1.symm
    have hne12 : f t₁ ≠ f t₂ := by
      intro heq
      have ht12 : t₁ = t₂ := hf_inj heq
      have hval := congrArg Fin.val ht12
      dsimp [t₁, t₂] at hval
      have hlt : t.val < m := t.2
      have hm3 : 3 ≤ m := hlen
      by_cases ht0 : t.val = 0
      · rw [ht0] at hval; simp only [zero_add] at hval
        rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hval
        omega
      · by_cases htl : t.val + 1 = m
        · rw [htl, Nat.mod_self] at hval
          have : t.val + m - 1 = m + (m - 2) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : m - 2 < m)] at hval
          omega
        · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < m)] at hval
          have : t.val + m - 1 = m + (t.val - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t.val - 1 < m)] at hval
          omega
    have hsub : ({f t₁, f t₂} : Finset V) ⊆ S.filter fun w => G.Adj (f t) w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_filter]
      rcases hw with rfl | rfl
      · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hadj₁⟩
      · exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hadj₂⟩
    calc 2 = ({f t₁, f t₂} : Finset V).card := (Finset.card_pair hne12).symm
      _ ≤ (S.filter fun w => G.Adj (f t) w).card := Finset.card_le_card hsub
  have hsum_sq : ∑ i : V, x i ^ 2 = (S.card : ℝ) := by
    simp [x]
  have hcross : 2 * (S.card : ℝ) ≤
      ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
    calc 2 * (S.card : ℝ) = ∑ i ∈ S, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ i ∈ S, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
          refine Finset.sum_le_sum fun i hi => ?_
          calc (2 : ℝ) ≤ ((S.filter fun w => G.Adj i w).card : ℝ) := by exact_mod_cast hdeg_in_S i hi
            _ = ∑ j ∈ S.filter fun w => G.Adj i w, (1 : ℝ) := by simp
            _ ≤ ∑ j ∈ S.filter fun w => G.Adj i w, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
                refine Finset.sum_le_sum fun j hj => ?_
                have ⟨hjS, hij⟩ := Finset.mem_filter.mp hj
                have hw1 : 1 ≤ edgeWeight C i j := (edgeWeight_pos_iff hle hsym0 i j).mpr hij
                have hsq1 : (1 : ℝ) ≤ Real.sqrt (edgeWeight C i j : ℝ) := by
                  rw [← Real.sqrt_one]
                  exact Real.sqrt_le_sqrt (by exact_mod_cast hw1)
                simpa [x, hi, hjS] using hsq1
            _ ≤ ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
                refine Finset.sum_le_univ_sum_of_nonneg fun j => ?_
                dsimp [x]; split_ifs <;> positivity
      _ ≤ ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
          refine Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => ?_
          dsimp [x]; split_ifs <;> positivity
  rw [hsum_sq] at hQ
  linarith

/-! #### Step 3.4: Tree structure, path contraction, and maximal-path decomposition -/

private lemma edgeWeight_eq_zero_of_not_adj {V : Type*} [DecidableEq V] {C : Matrix V V ℤ}
    (hle : ∀ i j, i ≠ j → C i j ≤ 0) (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    {i j : V} (h : ¬(dynkinGraph C hsym0).Adj i j) :
    edgeWeight C i j = 0 := by
  by_contra hne
  exact h ((edgeWeight_pos_iff hle hsym0 i j).mp (Nat.pos_of_ne_zero hne))

private lemma edgeWeight_le_three {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (i j : V) : edgeWeight C i j ≤ 3 :=
  le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    (sum_edgeWeight_le_three hdiag hle hpos i)

private lemma degree_le_sum_edgeWeight {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hle : ∀ i j, i ≠ j → C i j ≤ 0) (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    [DecidableRel (dynkinGraph C hsym0).Adj] (v : V) :
    (dynkinGraph C hsym0).degree v ≤ ∑ u : V, edgeWeight C v u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc ((dynkinGraph C hsym0).neighborFinset v).card
      = ∑ u ∈ (dynkinGraph C hsym0).neighborFinset v, 1 := by simp
    _ ≤ ∑ u ∈ (dynkinGraph C hsym0).neighborFinset v, edgeWeight C v u := by
        refine Finset.sum_le_sum fun u hu => ?_
        have hadj : (dynkinGraph C hsym0).Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        exact (edgeWeight_pos_iff hle hsym0 v u).mpr hadj
    _ ≤ ∑ u : V, edgeWeight C v u :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private lemma degree_le_three {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    [DecidableRel (dynkinGraph C hsym0).Adj] (v : V) :
    (dynkinGraph C hsym0).degree v ≤ 3 :=
  (degree_le_sum_edgeWeight hle hsym0 v).trans (sum_edgeWeight_le_three hdiag hle hpos v)

private lemma cartan_entries_of_weight {V : Type*} [DecidableEq V] {C : Matrix V V ℤ}
    (hle : ∀ i j, i ≠ j → C i j ≤ 0) (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    {i j : V} (hij : i ≠ j) :
    (edgeWeight C i j = 0 → C i j = 0) ∧
    (edgeWeight C i j = 1 → C i j = -1 ∧ C j i = -1) ∧
    (edgeWeight C i j = 2 → (C i j = -1 ∧ C j i = -2) ∨ (C i j = -2 ∧ C j i = -1)) ∧
    (edgeWeight C i j = 3 → (C i j = -1 ∧ C j i = -3) ∨ (C i j = -3 ∧ C j i = -1)) := by
  have hw : edgeWeight C i j = (C i j * C j i).toNat := by simp [edgeWeight, hij]
  have hci := hle i j hij
  have hcj := hle j i hij.symm
  have hnn : 0 ≤ C i j * C j i := mul_nonneg_of_nonpos_of_nonpos hci hcj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have hprod0 : C i j * C j i = 0 := by omega
    rcases mul_eq_zero.mp hprod0 with h | h
    · exact h
    · exact (hsym0 i j).mpr h
  · intro h1
    have hprod1 : C i j * C j i = 1 := by omega
    have ha : -C i j ≥ 0 := by omega
    have hb : -C j i ≥ 0 := by omega
    have hmul : (-C i j) * (-C j i) = 1 := by linarith
    have ha_pos : 1 ≤ -C i j := by nlinarith
    have hb_pos : 1 ≤ -C j i := by nlinarith
    have h1a : -C i j = 1 := by nlinarith
    have h1b : -C j i = 1 := by nlinarith
    omega
  · intro h2
    have hprod2 : C i j * C j i = 2 := by omega
    have hmul : (-C i j) * (-C j i) = 2 := by linarith
    have ha_pos : 1 ≤ -C i j := by nlinarith
    have hb_pos : 1 ≤ -C j i := by nlinarith
    have ha_le : -C i j ≤ 2 := by nlinarith
    have hb_le : -C j i ≤ 2 := by nlinarith
    have hcases : (-C i j = 1 ∧ -C j i = 2) ∨ (-C i j = 2 ∧ -C j i = 1) := by
      rcases (show -C i j = 1 ∨ -C i j = 2 by omega) with h | h
      · left; exact ⟨h, by nlinarith⟩
      · right; exact ⟨h, by nlinarith⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega
  · intro h3
    have hprod3 : C i j * C j i = 3 := by omega
    have hmul : (-C i j) * (-C j i) = 3 := by linarith
    have ha_pos : 1 ≤ -C i j := by nlinarith
    have hb_pos : 1 ≤ -C j i := by nlinarith
    have ha_le : -C i j ≤ 3 := by nlinarith
    have hb_le : -C j i ≤ 3 := by nlinarith
    have hcases : (-C i j = 1 ∧ -C j i = 3) ∨ (-C i j = 3 ∧ -C j i = 1) := by
      rcases (show -C i j = 1 ∨ -C i j = 2 ∨ -C i j = 3 by omega) with h | h | h
      · left; exact ⟨h, by nlinarith⟩
      · exfalso; rw [h] at hmul; omega
      · right; exact ⟨h, by nlinarith⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega

/-- Helper: build a walk along `f 0, f 1, ..., f len`. -/
private def mkWalk {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (len : ℕ), (∀ i < len, G.Adj (f i) (f (i + 1))) → G.Walk (f 0) (f len)
  | 0, _ => SimpleGraph.Walk.nil
  | len + 1, hf =>
    (mkWalk f len (fun i hi => hf i (Nat.lt_succ_of_lt hi))).concat (hf len (Nat.lt_succ_self len))

private lemma mkWalk_support {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (len : ℕ) (hf : ∀ i < len, G.Adj (f i) (f (i + 1))),
      (mkWalk f len hf).support = (List.range (len + 1)).map f
  | 0, _ => by simp [mkWalk]
  | len + 1, hf => by
    rw [mkWalk, SimpleGraph.Walk.support_concat, mkWalk_support f len _]
    conv_rhs => rw [List.range_succ, List.map_append]
    simp

private lemma mkWalk_edges {V : Type*} {G : SimpleGraph V} (f : ℕ → V) :
    ∀ (len : ℕ) (hf : ∀ i < len, G.Adj (f i) (f (i + 1))),
      (mkWalk f len hf).edges = (List.range len).map (fun i => s(f i, f (i + 1)))
  | 0, _ => by simp [mkWalk]
  | len + 1, hf => by
    rw [mkWalk, SimpleGraph.Walk.edges_concat, mkWalk_edges f len _, List.range_succ,
      List.map_append]
    simp

/-- An acyclic graph has no simple ring of length `m ≥ 3`. -/
private lemma not_ring_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {m : ℕ} (hm : 3 ≤ m) (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hclose : G.Adj (f ⟨m - 1, by omega⟩) (f ⟨0, by omega⟩)) : False := by
  let g : ℕ → V := fun i => f ⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hg_adj : ∀ i < m - 1, G.Adj (g i) (g (i + 1)) := by
    intro i hi
    dsimp [g]
    by_cases hlast : i + 1 = m - 1
    · have h1 : (i + 1) % m = m - 1 := by rw [hlast]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (i + 1 + 1) % m = 0 := by
        have : i + 1 + 1 = m := by omega
        rw [this, Nat.mod_self]
      have hf1 : (⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext h1
      have hf2 : (⟨(i + 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext h2
      rw [hf1, hf2]
      exact hclose
    · have h1 : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
      have h2 : (i + 1 + 1) % m = i + 2 := Nat.mod_eq_of_lt (by omega)
      have hf1 : (⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i + 1, by omega⟩ := Fin.ext h1
      have hf2 : (⟨(i + 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i + 1 + 1, by omega⟩ := Fin.ext h2
      rw [hf1, hf2]
      exact hadj (i + 1) (by omega)
  let p : G.Walk (g 0) (g (m - 1)) := mkWalk g (m - 1) hg_adj
  have hg_inj : Set.InjOn g {i : ℕ | i < m} := by
    intro a ha b hb hab
    have hfeq := hinj hab
    have hval := congrArg Fin.val hfeq
    dsimp at ha hb hval
    by_cases ha1 : a + 1 = m <;> by_cases hb1 : b + 1 = m
    · omega
    · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hp_nodup : p.support.Nodup := by
    rw [mkWalk_support, show m - 1 + 1 = m by omega]
    exact List.nodup_range.map_on fun a ha b hb hab =>
      hg_inj (List.mem_range.mp ha) (List.mem_range.mp hb) hab
  have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.mk' hp_nodup
  have hg0 : g 0 = f ⟨1, by omega⟩ := by
    dsimp [g]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (by omega))
  have hgm1 : g (m - 1) = f ⟨0, by omega⟩ := by
    dsimp [g]; congr 1; apply Fin.ext; dsimp
    rw [show m - 1 + 1 = m by omega, Nat.mod_self]
  have hstep0 : G.Adj (g (m - 1)) (g 0) := by
    rw [hgm1, hg0]; exact hadj 0 (by omega)
  have hnot_edge : s(g (m - 1), g 0) ∉ p.edges := by
    rw [mkWalk_edges, List.mem_map]
    rintro ⟨i, hi, heq⟩
    have hi_lt : i < m - 1 := List.mem_range.mp hi
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hg_inj (show i < m by omega) (show m - 1 < m by omega) h1
      omega
    · have hi0 := hg_inj (show i < m by omega) (show 0 < m by omega) h1
      have hi1 := hg_inj (show i + 1 < m by omega) (show m - 1 < m by omega) h2
      omega
  let c : G.Walk (g (m - 1)) (g (m - 1)) := SimpleGraph.Walk.cons hstep0 p
  have hc : c.IsCycle :=
    { edges_nodup := by
        rw [SimpleGraph.Walk.edges_cons]
        exact List.nodup_cons.mpr ⟨hnot_edge, hp_path.edges_nodup⟩
      ne_nil := by dsimp [c]; intro h; cases h
      support_nodup := by
        change (SimpleGraph.Walk.cons hstep0 p).support.tail.Nodup
        simpa [SimpleGraph.Walk.support_cons] using hp_nodup }
  exact hacyc c hc

/-- Any two distinct vertices in a connected graph are joined by an injective path `Fin m → V` (`m ≥ 2`). -/
private lemma exists_injective_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (huv : u ≠ v) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (f : Fin m → V),
      Function.Injective f ∧
      f ⟨0, by omega⟩ = u ∧
      f ⟨m - 1, by omega⟩ = v ∧
      ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
  obtain ⟨w⟩ := hconn u v
  let p : G.Walk u v := w.toPath.1
  have hp : p.IsPath := w.toPath.2
  have hlen1 : 1 ≤ p.length := by
    by_contra h0
    have hlen0 : p.length = 0 := by omega
    exact huv (p.eq_of_length_eq_zero hlen0)
  refine ⟨p.length + 1, by omega, fun t => p.getVert t.val, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hnodup : p.support.Nodup := hp.support_nodup
    have hlen_s : p.support.length = p.length + 1 := p.length_support
    have ha : p.getVert a.val = p.support[a.val]'(by omega) :=
      p.getVert_eq_support_getElem (by omega)
    have hb : p.getVert b.val = p.support[b.val]'(by omega) :=
      p.getVert_eq_support_getElem (by omega)
    dsimp only at hab
    rw [ha, hb] at hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab)
  · exact SimpleGraph.Walk.getVert_zero p
  · simp [p.getVert_length]
  · intro i hi
    exact p.adj_getVert_succ (show i < p.length by omega)

/-- An injective path in an acyclic graph has no chord edges. -/
private lemma path_no_chord {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {m : ℕ} (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < m) :
    ¬G.Adj (f ⟨i, by omega⟩) (f ⟨j, hj⟩) := by
  intro hchord
  let k := j - i + 1
  let g : Fin k → V := fun t => f ⟨i + t.val, by omega⟩
  have hginj : Function.Injective g := fun a b hab => by
    have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  have hgadj : ∀ t : ℕ, (ht : t + 1 < k) → G.Adj (g ⟨t, by omega⟩) (g ⟨t + 1, ht⟩) := by
    intro t ht
    have h := hadj (i + t) (by omega)
    simpa [g, Nat.add_assoc] using h
  have hclose : G.Adj (g ⟨k - 1, by omega⟩) (g ⟨0, by omega⟩) := by
    have h1 : (⟨i + (k - 1), by omega⟩ : Fin m) = ⟨j, hj⟩ := Fin.ext (by dsimp [k]; omega)
    dsimp [g]
    rw [h1]
    exact hchord.symm
  exact not_ring_of_isAcyclic hacyc (by dsimp [k]; omega) g hginj hgadj hclose

/-- In an acyclic graph, no vertex outside an injective path of length ≥ 2 is adjacent to both ends. -/
private lemma path_no_common_outer_neighbor {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {m : ℕ} (hm : 2 ≤ m) (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    {w : V} (hw : ∀ t : Fin m, f t ≠ w) :
    ¬(G.Adj (f ⟨0, by omega⟩) w ∧ G.Adj (f ⟨m - 1, by omega⟩) w) := by
  rintro ⟨h0, h1⟩
  let g : Fin (m + 1) → V := fun t => if h : t.val < m then f ⟨t.val, h⟩ else w
  have hginj : Function.Injective g := by
    intro a b hab
    have halt := a.2; have hblt := b.2
    dsimp [g] at hab
    split_ifs at hab with ha hb hb
    · have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext this
    · exact absurd hab (hw _)
    · exact absurd hab.symm (hw _)
    · exact Fin.ext (by omega)
  have hgadj : ∀ t : ℕ, (ht : t + 1 < m + 1) → G.Adj (g ⟨t, by omega⟩) (g ⟨t + 1, ht⟩) := by
    intro t ht
    dsimp [g]
    by_cases htm : t + 1 < m
    · rw [dif_pos (by omega), dif_pos htm]
      exact hadj t htm
    · have ht_eq : t = m - 1 := by omega
      rw [dif_pos (by omega), dif_neg htm]
      have : (⟨t, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext ht_eq
      rw [this]
      exact h1
  have hclose : G.Adj (g ⟨m, by omega⟩) (g ⟨0, by omega⟩) := by
    have hm0 : 0 < m := by omega
    simp only [g, lt_irrefl, ↓reduceDIte, hm0]
    exact h0.symm
  exact not_ring_of_isAcyclic hacyc (by omega) g hginj hgadj hclose

/-- Path contraction inequality: for any injective path `f : Fin m → V` (`m ≥ 2`), the sum of
outer incident weights at the two endpoints `f 0` and `f (m - 1)` is at most `3`. -/
private lemma path_weight_bound {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    {m : ℕ} (hm : 2 ≤ m) (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → (dynkinGraph C hsym0).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    (∑ u ∈ Finset.univ \ Finset.univ.image f, edgeWeight C (f ⟨0, by omega⟩) u) +
    (∑ u ∈ Finset.univ \ Finset.univ.image f, edgeWeight C (f ⟨m - 1, by omega⟩) u) ≤ 3 := by
  classical
  let G := dynkinGraph C hsym0
  have hacyc : G.IsAcyclic := dynkinGraph_isAcyclic hdiag hle hsym0 hpos
  let P : Finset V := Finset.univ.image f
  let u₀ : V := f ⟨0, by omega⟩
  let u₁ : V := f ⟨m - 1, by omega⟩
  have hu01 : u₀ ≠ u₁ := by
    intro h; have := congrArg Fin.val (hinj h); dsimp at this; omega
  have hu0P : u₀ ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hu1P : u₁ ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hP_card : P.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hdisj_w : ∀ u ∈ Finset.univ \ P, edgeWeight C u₀ u = 0 ∨ edgeWeight C u₁ u = 0 := by
    intro u hu
    have huP : u ∉ P := (Finset.mem_sdiff.mp hu).2
    have hnotr : ∀ t : Fin m, f t ≠ u := fun t ht => huP (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
    have hnc := path_no_common_outer_neighbor hacyc hm f hinj hadj hnotr
    by_cases h0 : G.Adj u₀ u
    · right
      have h1 : ¬G.Adj u₁ u := fun h => hnc ⟨h0, h⟩
      exact edgeWeight_eq_zero_of_not_adj hle hsym0 h1
    · left
      exact edgeWeight_eq_zero_of_not_adj hle hsym0 h0
  let x : V → ℝ := fun u =>
    if u ∈ P then 2
    else Real.sqrt (edgeWeight C u₀ u : ℝ) + Real.sqrt (edgeWeight C u₁ u : ℝ)
  have hx_nn : ∀ u : V, 0 ≤ x u := fun u => by dsimp [x]; split_ifs <;> positivity
  have hx_ne : x ≠ 0 := by
    intro h0; have := congrFun h0 u₀; simp [x, hu0P] at this
  have hQ := cartan_real_quad_pos hdiag hle hpos x hx_ne
  let A : ℕ := ∑ u ∈ Finset.univ \ P, edgeWeight C u₀ u
  let B : ℕ := ∑ u ∈ Finset.univ \ P, edgeWeight C u₁ u
  have hsum_sq : ∑ u : V, x u ^ 2 = 4 * (m : ℝ) + (A : ℝ) + (B : ℝ) := by
    have hsplit : ∑ u : V, x u ^ 2 = (∑ u ∈ P, x u ^ 2) + ∑ u ∈ Finset.univ \ P, x u ^ 2 := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ P)]
    rw [hsplit]
    have hPsum : ∑ u ∈ P, x u ^ 2 = 4 * (m : ℝ) := by
      have : ∀ u ∈ P, x u ^ 2 = 4 := fun u hu => by simp [x, hu]; norm_num
      rw [Finset.sum_congr rfl this, Finset.sum_const, hP_card, nsmul_eq_mul]; ring
    have hOsum : ∑ u ∈ Finset.univ \ P, x u ^ 2 = (A : ℝ) + (B : ℝ) := by
      have hterm : ∀ u ∈ Finset.univ \ P, x u ^ 2 = (edgeWeight C u₀ u : ℝ) + (edgeWeight C u₁ u : ℝ) := by
        intro u hu
        have huP : u ∉ P := (Finset.mem_sdiff.mp hu).2
        simp only [x, if_neg huP]
        rcases hdisj_w u hu with h0 | h1
        · rw [h0]; simp [Real.sq_sqrt (Nat.cast_nonneg _)]
        · rw [h1]; simp [Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      simp [A, B]
    rw [hPsum, hOsum]; ring
  -- Lower bound on ∑ i, ∑ j, √(W i j) * x i * x j using pairwise disjoint pair sets!
  let F : V × V → ℝ := fun p => Real.sqrt (edgeWeight C p.1 p.2 : ℝ) * x p.1 * x p.2
  have hF_nn : ∀ p : V × V, 0 ≤ F p := fun p => by
    dsimp [F]; exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hx_nn p.1)) (hx_nn p.2)
  have hdouble_eq : ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j =
      ∑ p : V × V, F p := (Fintype.sum_prod_type F).symm
  let E_fwd : Finset (V × V) := (Finset.univ : Finset (Fin (m - 1))).image fun t =>
    (f ⟨t.val, by omega⟩, f ⟨t.val + 1, by omega⟩)
  let E_bwd : Finset (V × V) := (Finset.univ : Finset (Fin (m - 1))).image fun t =>
    (f ⟨t.val + 1, by omega⟩, f ⟨t.val, by omega⟩)
  let O0_fwd : Finset (V × V) := (Finset.univ \ P).image fun u => (u₀, u)
  let O0_bwd : Finset (V × V) := (Finset.univ \ P).image fun u => (u, u₀)
  let O1_fwd : Finset (V × V) := (Finset.univ \ P).image fun u => (u₁, u)
  let O1_bwd : Finset (V × V) := (Finset.univ \ P).image fun u => (u, u₁)
  have hsum_Efwd : 4 * ((m - 1 : ℕ) : ℝ) ≤ ∑ p ∈ E_fwd, F p := by
    have hinjE : Function.Injective (fun t : Fin (m - 1) =>
        (f ⟨t.val, by omega⟩, f ⟨t.val + 1, by omega⟩)) := fun a b h => by
      have := congrArg Fin.val (hinj (Prod.mk.inj h).1); dsimp at this; exact Fin.ext this
    rw [Finset.sum_image (fun a _ b _ h => hinjE h)]
    calc 4 * ((m - 1 : ℕ) : ℝ) = ∑ _ : Fin (m - 1), (4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ t : Fin (m - 1), F (f ⟨t.val, by omega⟩, f ⟨t.val + 1, by omega⟩) := by
          refine Finset.sum_le_sum fun t _ => ?_
          dsimp [F]
          have h1 : f ⟨t.val, by omega⟩ ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have h2 : f ⟨t.val + 1, by omega⟩ ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hw1 : 1 ≤ edgeWeight C (f ⟨t.val, by omega⟩) (f ⟨t.val + 1, by omega⟩) :=
            (edgeWeight_pos_iff hle hsym0 _ _).mpr (hadj t.val (by omega))
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (edgeWeight C (f ⟨t.val, by omega⟩) (f ⟨t.val + 1, by omega⟩) : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hw1)
          simp only [x, if_pos h1, if_pos h2]
          linarith
  have hsum_Ebwd : 4 * ((m - 1 : ℕ) : ℝ) ≤ ∑ p ∈ E_bwd, F p := by
    have hinjE : Function.Injective (fun t : Fin (m - 1) =>
        (f ⟨t.val + 1, by omega⟩, f ⟨t.val, by omega⟩)) := fun a b h => by
      have := congrArg Fin.val (hinj (Prod.mk.inj h).2); dsimp at this; exact Fin.ext this
    rw [Finset.sum_image (fun a _ b _ h => hinjE h)]
    calc 4 * ((m - 1 : ℕ) : ℝ) = ∑ _ : Fin (m - 1), (4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ t : Fin (m - 1), F (f ⟨t.val + 1, by omega⟩, f ⟨t.val, by omega⟩) := by
          refine Finset.sum_le_sum fun t _ => ?_
          dsimp [F]
          have h1 : f ⟨t.val, by omega⟩ ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have h2 : f ⟨t.val + 1, by omega⟩ ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hw1 : 1 ≤ edgeWeight C (f ⟨t.val + 1, by omega⟩) (f ⟨t.val, by omega⟩) :=
            (edgeWeight_pos_iff hle hsym0 _ _).mpr (hadj t.val (by omega)).symm
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (edgeWeight C (f ⟨t.val + 1, by omega⟩) (f ⟨t.val, by omega⟩) : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hw1)
          simp only [x, if_pos h1, if_pos h2]
          linarith
  have hsum_O0f : 2 * (A : ℝ) ≤ ∑ p ∈ O0_fwd, F p := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    simp only [A, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have huP : u ∉ P := (Finset.mem_sdiff.mp hu).2
    dsimp [F]
    simp only [x, if_pos hu0P, if_neg huP]
    have hsq : Real.sqrt (edgeWeight C u₀ u : ℝ) * Real.sqrt (edgeWeight C u₀ u : ℝ) =
        (edgeWeight C u₀ u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hnn : 0 ≤ Real.sqrt (edgeWeight C u₀ u : ℝ) * Real.sqrt (edgeWeight C u₁ u : ℝ) := by positivity
    nlinarith
  have hsum_O0b : 2 * (A : ℝ) ≤ ∑ p ∈ O0_bwd, F p := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    simp only [A, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have huP : u ∉ P := (Finset.mem_sdiff.mp hu).2
    dsimp [F]
    simp only [x, if_pos hu0P, if_neg huP, edgeWeight_symm C u u₀]
    have hsq : Real.sqrt (edgeWeight C u₀ u : ℝ) * Real.sqrt (edgeWeight C u₀ u : ℝ) =
        (edgeWeight C u₀ u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hnn : 0 ≤ Real.sqrt (edgeWeight C u₀ u : ℝ) * Real.sqrt (edgeWeight C u₁ u : ℝ) := by positivity
    nlinarith
  have hsum_O1f : 2 * (B : ℝ) ≤ ∑ p ∈ O1_fwd, F p := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    simp only [B, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have huP : u ∉ P := (Finset.mem_sdiff.mp hu).2
    dsimp [F]
    simp only [x, if_pos hu1P, if_neg huP]
    have hsq : Real.sqrt (edgeWeight C u₁ u : ℝ) * Real.sqrt (edgeWeight C u₁ u : ℝ) =
        (edgeWeight C u₁ u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hnn : 0 ≤ Real.sqrt (edgeWeight C u₁ u : ℝ) * Real.sqrt (edgeWeight C u₀ u : ℝ) := by positivity
    nlinarith
  have hsum_O1b : 2 * (B : ℝ) ≤ ∑ p ∈ O1_bwd, F p := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    simp only [B, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have huP : u ∉ P := (Finset.mem_sdiff.mp hu).2
    dsimp [F]
    simp only [x, if_pos hu1P, if_neg huP, edgeWeight_symm C u u₁]
    have hsq : Real.sqrt (edgeWeight C u₁ u : ℝ) * Real.sqrt (edgeWeight C u₁ u : ℝ) =
        (edgeWeight C u₁ u : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hnn : 0 ≤ Real.sqrt (edgeWeight C u₁ u : ℝ) * Real.sqrt (edgeWeight C u₀ u : ℝ) := by positivity
    nlinarith
  -- Pairwise disjointness of the 6 sets
  have hd_ef_eb : Disjoint E_fwd E_bwd := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨t₂, -, heq⟩ := Finset.mem_image.mp hp2
    have h1 := congrArg Fin.val (hinj (Prod.mk.inj heq).1)
    have h2 := congrArg Fin.val (hinj (Prod.mk.inj heq).2)
    dsimp at h1 h2; omega
  have hE_in_P : ∀ p ∈ E_fwd ∪ E_bwd, p.1 ∈ P ∧ p.2 ∈ P := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h <;>
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hO_fwd_shape : ∀ p ∈ O0_fwd ∪ O1_fwd, p.1 ∈ P ∧ p.2 ∉ P := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hu0P, (Finset.mem_sdiff.mp hu).2⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hu1P, (Finset.mem_sdiff.mp hu).2⟩
  have hO_bwd_shape : ∀ p ∈ O0_bwd ∪ O1_bwd, p.1 ∉ P ∧ p.2 ∈ P := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact ⟨(Finset.mem_sdiff.mp hu).2, hu0P⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact ⟨(Finset.mem_sdiff.mp hu).2, hu1P⟩
  have hd_0f_1f : Disjoint O0_fwd O1_fwd := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨v, -, heq⟩ := Finset.mem_image.mp hp2
    exact hu01 (Prod.mk.inj heq).1.symm
  have hd_0b_1b : Disjoint O0_bwd O1_bwd := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨v, -, heq⟩ := Finset.mem_image.mp hp2
    exact hu01 (Prod.mk.inj heq).2.symm
  have hd_E_Of : Disjoint (E_fwd ∪ E_bwd) (O0_fwd ∪ O1_fwd) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (hO_fwd_shape p h2).2 (hE_in_P p h1).2
  have hd_EOf_Ob : Disjoint ((E_fwd ∪ E_bwd) ∪ (O0_fwd ∪ O1_fwd)) (O0_bwd ∪ O1_bwd) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hp1 : p.1 ∉ P := (hO_bwd_shape p h2).1
    rcases Finset.mem_union.mp h1 with h | h
    · exact hp1 (hE_in_P p h).1
    · exact hp1 (hO_fwd_shape p h).1
  have hcross_ge : 8 * ((m - 1 : ℕ) : ℝ) + 4 * (A : ℝ) + 4 * (B : ℝ) ≤ ∑ p : V × V, F p := by
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := ((E_fwd ∪ E_bwd) ∪ (O0_fwd ∪ O1_fwd)) ∪ (O0_bwd ∪ O1_bwd)) hF_nn
    rw [Finset.sum_union hd_EOf_Ob, Finset.sum_union hd_E_Of, Finset.sum_union hd_ef_eb,
      Finset.sum_union hd_0f_1f, Finset.sum_union hd_0b_1b] at hsub
    linarith
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hsum_sq, hdouble_eq] at hQ
  rw [hm1] at hcross_ge
  have hlt4 : (A : ℝ) + (B : ℝ) < 4 := by linarith
  have hlt4N : A + B < 4 := by exact_mod_cast (by simpa using hlt4 : ((A + B : ℕ) : ℝ) < 4)
  exact Nat.le_of_lt_succ hlt4N

/-! #### Step 3.5: Three structural exclusions (≤1 deg-3, ≤1 double edge, never both) -/

/-- Shorten an injective path from `f 0 ∉ T` to `f (m-1) ∈ T` to stop at the first hit of `T`. -/
private lemma shorten_path_right {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (hm : 2 ≤ m) (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (T : Set V) (h0 : f ⟨0, by omega⟩ ∉ T) (hlast : f ⟨m - 1, by omega⟩ ∈ T) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (hkm : k ≤ m) (g : Fin k → V),
      (∀ t : Fin k, g t = f ⟨t.val, by omega⟩) ∧
      Function.Injective g ∧
      g ⟨0, by omega⟩ = f ⟨0, by omega⟩ ∧
      g ⟨k - 1, by omega⟩ ∈ T ∧
      (∀ t : Fin k, t.val < k - 1 → g t ∉ T) ∧
      ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
  classical
  have hex : ∃ n : ℕ, ∃ hn : n < m, f ⟨n, hn⟩ ∈ T := ⟨m - 1, by omega, hlast⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀, hmem₀⟩ := Nat.find_spec hex
  have hn₀_pos : 1 ≤ n₀ := by
    by_contra h
    have h0' : n₀ = 0 := by omega
    have : f ⟨0, by omega⟩ ∈ T := by
      convert hmem₀ using 2
      exact Fin.ext (by dsimp; omega)
    exact h0 this
  refine ⟨n₀ + 1, by omega, by omega, fun t => f ⟨t.val, by omega⟩, fun _ => rfl, ?_, rfl, ?_, ?_, ?_⟩
  · intro a b hab; have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext this
  · simpa using hmem₀
  · intro t ht htmem
    exact Nat.find_min hex (show t.val < n₀ by omega) ⟨by omega, htmem⟩
  · intro i hi; exact hadj i (by omega)

/-- Reverse an injective path `Fin m → V`. -/
private lemma reverse_path {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (hm : 2 ≤ m) (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    let g : Fin m → V := fun t => f ⟨m - 1 - t.val, by omega⟩
    Function.Injective g ∧
    g ⟨0, by omega⟩ = f ⟨m - 1, by omega⟩ ∧
    g ⟨m - 1, by omega⟩ = f ⟨0, by omega⟩ ∧
    ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    have halt := a.2; have hblt := b.2
    have := congrArg Fin.val (hinj hab); dsimp at this; exact Fin.ext (by omega)
  · congr 1
  · congr 1; exact Fin.ext (by dsimp; omega)
  · intro i hi
    have h := hadj (m - 2 - i) (by omega)
    have h1 : (⟨m - 2 - i, by omega⟩ : Fin m) = ⟨m - 1 - (i + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨m - 2 - i + 1, by omega⟩ : Fin m) = ⟨m - 1 - i, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, h2] at h
    exact h.symm

/-- For an endpoint of an injective path in an acyclic graph, a degree-3 endpoint contributes ≥ 2 outer weight. -/
private lemma outer_weight_ge_two_of_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    [DecidableRel (dynkinGraph C hsym0).Adj]
    {m : ℕ} (hm : 2 ≤ m) (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < m) → (dynkinGraph C hsym0).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hdeg : (dynkinGraph C hsym0).degree (f ⟨0, by omega⟩) = 3) :
    2 ≤ ∑ u ∈ Finset.univ \ Finset.univ.image f, edgeWeight C (f ⟨0, by omega⟩) u := by
  let G := dynkinGraph C hsym0
  have hacyc := dynkinGraph_isAcyclic hdiag hle hsym0 hpos
  let P : Finset V := Finset.univ.image f
  let u₀ := f ⟨0, by omega⟩
  let N := G.neighborFinset u₀
  have hN_card : N.card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
  have hN_inter : N ∩ P ⊆ {f ⟨1, by omega⟩} := by
    intro w hw
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨hadj0, hwP⟩ := hw
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hwP
    rw [Finset.mem_singleton]
    have ht0 : t.val ≠ 0 := fun h0 => by
      have : f t = u₀ := by congr 1; exact Fin.ext h0
      rw [this] at hadj0
      exact G.loopless.irrefl u₀ hadj0
    have ht_lt2 : t.val < 2 := by
      by_contra hge
      exact path_no_chord hacyc f hinj hadj (show 0 + 2 ≤ t.val by omega) t.2 hadj0
    congr 1; exact Fin.ext (by dsimp; omega)
  have hN_out : 2 ≤ (N \ P).card := by
    have h1 := Finset.card_sdiff_add_card_inter N P
    have h2 : (N ∩ P).card ≤ 1 := (Finset.card_le_card hN_inter).trans (by simp)
    omega
  calc 2 ≤ (N \ P).card := hN_out
    _ = ∑ _ ∈ N \ P, 1 := by simp
    _ ≤ ∑ u ∈ N \ P, edgeWeight C u₀ u := by
        refine Finset.sum_le_sum fun u hu => ?_
        have huN := (SimpleGraph.mem_neighborFinset G u₀ u).mp (Finset.mem_sdiff.mp hu).1
        exact (edgeWeight_pos_iff hle hsym0 u₀ u).mpr huN
    _ ≤ ∑ u ∈ Finset.univ \ P, edgeWeight C u₀ u := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro u hu
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hu).2⟩

private lemma at_most_one_deg_three {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (hconn : (dynkinGraph C hsym0).Connected)
    [DecidableRel (dynkinGraph C hsym0).Adj]
    {u v : V} (hu : (dynkinGraph C hsym0).degree u = 3) (hv : (dynkinGraph C hsym0).degree v = 3) :
    u = v := by
  by_contra huv
  obtain ⟨m, hm, f, hinj, hf0, hfm, hadj⟩ := exists_injective_path hconn huv
  have hbound := path_weight_bound hdiag hle hsym0 hpos hm f hinj hadj
  have hA := outer_weight_ge_two_of_deg_three hdiag hle hsym0 hpos hm f hinj hadj (by rwa [hf0])
  obtain ⟨hginj, hg0, hgm, hgadj⟩ := reverse_path hm f hinj hadj
  let g : Fin m → V := fun t => f ⟨m - 1 - t.val, by omega⟩
  have hg0' : g ⟨0, by omega⟩ = f ⟨m - 1, by omega⟩ := hg0
  have hB_g := outer_weight_ge_two_of_deg_three hdiag hle hsym0 hpos hm g hginj hgadj (by rw [hg0', hfm]; exact hv)
  have himg : Finset.univ.image g = Finset.univ.image f := by
    ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨⟨m - 1 - t.val, by omega⟩, by congr 1; exact Fin.ext (by have := t.2; dsimp; omega)⟩
  rw [himg, hg0'] at hB_g
  omega

private lemma at_most_one_double_edge {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (hconn : (dynkinGraph C hsym0).Connected)
    {a₁ b₁ a₂ b₂ : V} (h1 : edgeWeight C a₁ b₁ = 2) (h2 : edgeWeight C a₂ b₂ = 2) :
    ({a₁, b₁} : Finset V) = {a₂, b₂} := by
  have hne1 : a₁ ≠ b₁ := fun h => by subst h; simp [edgeWeight] at h1
  have hne2 : a₂ ≠ b₂ := fun h => by subst h; simp [edgeWeight] at h2
  have hshare : ∀ x y z : V, edgeWeight C x y = 2 → edgeWeight C x z = 2 → y = z := by
    intro x y z hxy hxz
    by_contra hyz
    have hsum := sum_edgeWeight_le_three hdiag hle hpos x
    have hle2 : edgeWeight C x y + edgeWeight C x z ≤ ∑ u : V, edgeWeight C x u := by
      have : edgeWeight C x y + edgeWeight C x z = ∑ u ∈ ({y, z} : Finset V), edgeWeight C x u := by
        rw [Finset.sum_pair hyz]
      rw [this]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  by_cases ha12 : a₁ = a₂
  · subst ha12; rw [hshare a₁ b₁ b₂ h1 h2]
  by_cases ha1b2 : a₁ = b₂
  · subst ha1b2
    have h2' : edgeWeight C a₁ a₂ = 2 := by rw [edgeWeight_symm]; exact h2
    rw [hshare a₁ b₁ a₂ h1 h2', Finset.pair_comm]
  by_cases hb1a2 : b₁ = a₂
  · subst hb1a2
    have h1' : edgeWeight C b₁ a₁ = 2 := by rw [edgeWeight_symm]; exact h1
    rw [hshare b₁ a₁ b₂ h1' h2, Finset.pair_comm]
  by_cases hb1b2 : b₁ = b₂
  · subst hb1b2
    have h1' : edgeWeight C b₁ a₁ = 2 := by rw [edgeWeight_symm]; exact h1
    have h2' : edgeWeight C b₁ a₂ = 2 := by rw [edgeWeight_symm]; exact h2
    rw [hshare b₁ a₁ a₂ h1' h2']
  exfalso
  obtain ⟨m, hm, f, hinj, hf0, hfm, hadj⟩ := exists_injective_path hconn ha12
  obtain ⟨k₁, hk₁, hk₁m, g₁, hg₁eq, hg₁inj, hg₁0, hg₁end, hg₁out, hg₁adj⟩ :=
    shorten_path_right hm f hinj hadj {a₂, b₂} (by rw [hf0]; simp [ha12, ha1b2]) (by rw [hfm]; simp)
  obtain ⟨hrinj, hr0, hrend, hradj⟩ := reverse_path hk₁ g₁ hg₁inj hg₁adj
  let g₁r : Fin k₁ → V := fun t => g₁ ⟨k₁ - 1 - t.val, by omega⟩
  have hr0' : g₁r ⟨0, by omega⟩ = g₁ ⟨k₁ - 1, by omega⟩ := hr0
  have hrend' : g₁r ⟨k₁ - 1, by omega⟩ = g₁ ⟨0, by omega⟩ := hrend
  have hr0_not : g₁r ⟨0, by omega⟩ ∉ ({a₁, b₁} : Set V) := by
    rw [hr0']
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁end ⊢
    rcases hg₁end with h | h <;> simp [h, Ne.symm ha12, Ne.symm ha1b2, Ne.symm hb1a2, Ne.symm hb1b2]
  have hrend_in : g₁r ⟨k₁ - 1, by omega⟩ ∈ ({a₁, b₁} : Set V) := by
    rw [hrend', hg₁0, hf0]; simp
  obtain ⟨k₂, hk₂, hk₂k₁, g₂, hg₂eq, hg₂inj, hg₂0, hg₂end, hg₂out, hg₂adj⟩ :=
    shorten_path_right hk₁ g₁r hrinj hradj {a₁, b₁} hr0_not hrend_in
  have hbound := path_weight_bound hdiag hle hsym0 hpos hk₂ g₂ hg₂inj hg₂adj
  have hpartner0 : ∃ w ∉ Finset.univ.image g₂, edgeWeight C (g₂ ⟨0, by omega⟩) w = 2 := by
    have hg20_in : g₂ ⟨0, by omega⟩ ∈ ({a₂, b₂} : Set V) := by rw [hg₂0, hr0']; exact hg₁end
    have hnot_in : ∀ w ∈ ({a₂, b₂} : Set V), w ≠ g₂ ⟨0, by omega⟩ → w ∉ Finset.univ.image g₂ := by
      intro w hw hne hwim
      obtain ⟨t, -, hgt⟩ := Finset.mem_image.mp hwim
      have htlt := t.2
      have ht0 : t.val ≠ 0 := fun h0 => hne (by rw [← hgt]; congr 1; exact Fin.ext (by dsimp; omega))
      have hgt1 : g₂ t = g₁ ⟨k₁ - 1 - t.val, by omega⟩ := hg₂eq t
      rw [hgt1] at hgt
      exact hg₁out ⟨k₁ - 1 - t.val, by omega⟩ (by dsimp; omega) (hgt ▸ hw)
    rcases hg20_in with h0 | h0
    · exact ⟨b₂, hnot_in b₂ (Set.mem_insert_of_mem _ rfl) (h0.symm ▸ hne2.symm), by rw [h0]; exact h2⟩
    · exact ⟨a₂, hnot_in a₂ (Set.mem_insert _ _) (h0.symm ▸ hne2), by rw [h0, edgeWeight_symm]; exact h2⟩
  have hpartner1 : ∃ w ∉ Finset.univ.image g₂, edgeWeight C (g₂ ⟨k₂ - 1, by omega⟩) w = 2 := by
    have hnot_in : ∀ w ∈ ({a₁, b₁} : Set V), w ≠ g₂ ⟨k₂ - 1, by omega⟩ → w ∉ Finset.univ.image g₂ := by
      intro w hw hne hwim
      obtain ⟨t, -, hgt⟩ := Finset.mem_image.mp hwim
      have htlt := t.2
      have htl : t.val < k₂ - 1 := by
        by_contra hge
        exact hne (by rw [← hgt]; congr 1; exact Fin.ext (by dsimp; omega))
      exact hg₂out t htl (hgt ▸ hw)
    rcases hg₂end with h0 | h0
    · exact ⟨b₁, hnot_in b₁ (Set.mem_insert_of_mem _ rfl) (h0.symm ▸ hne1.symm), by rw [h0]; exact h1⟩
    · exact ⟨a₁, hnot_in a₁ (Set.mem_insert _ _) (h0.symm ▸ hne1), by rw [h0, edgeWeight_symm]; exact h1⟩
  obtain ⟨w₀, hw₀, hwt₀⟩ := hpartner0
  obtain ⟨w₁, hw₁, hwt₁⟩ := hpartner1
  have hA : 2 ≤ ∑ u ∈ Finset.univ \ Finset.univ.image g₂, edgeWeight C (g₂ ⟨0, by omega⟩) u := by
    rw [← hwt₀]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₀⟩)
  have hB : 2 ≤ ∑ u ∈ Finset.univ \ Finset.univ.image g₂, edgeWeight C (g₂ ⟨k₂ - 1, by omega⟩) u := by
    rw [← hwt₁]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw₁⟩)
  omega

private lemma no_deg_three_and_double_edge {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (hconn : (dynkinGraph C hsym0).Connected)
    [DecidableRel (dynkinGraph C hsym0).Adj]
    {c a b : V} (hc : (dynkinGraph C hsym0).degree c = 3) (hab : edgeWeight C a b = 2) : False := by
  let G := dynkinGraph C hsym0
  have hne_ab : a ≠ b := fun h => by subst h; simp [edgeWeight] at hab
  have hc_not_ab : c ∉ ({a, b} : Set V) := by
    intro hmem
    have hex : ∃ w, edgeWeight C c w = 2 := by
      rcases hmem with rfl | rfl
      · exact ⟨b, hab⟩
      · exact ⟨a, by rw [edgeWeight_symm]; exact hab⟩
    obtain ⟨w, hcw⟩ := hex
    have hw_adj : G.Adj c w := (edgeWeight_pos_iff hle hsym0 c w).mp (by omega)
    have hN_card : (G.neighborFinset c).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hc
    have hw_mem : w ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c w).mpr hw_adj
    have hsum := sum_edgeWeight_le_three hdiag hle hpos c
    have hge4 : 4 ≤ ∑ u : V, edgeWeight C c u := by
      calc 4 = 2 + ((G.neighborFinset c).erase w).card := by
            rw [Finset.card_erase_of_mem hw_mem, hN_card]
        _ = edgeWeight C c w + ∑ _ ∈ (G.neighborFinset c).erase w, 1 := by simp [hcw]
        _ ≤ edgeWeight C c w + ∑ u ∈ (G.neighborFinset c).erase w, edgeWeight C c u := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun u hu => ?_) _
            have huN := (SimpleGraph.mem_neighborFinset G c u).mp (Finset.mem_erase.mp hu).2
            exact (edgeWeight_pos_iff hle hsym0 c u).mpr huN
        _ = ∑ u ∈ G.neighborFinset c, edgeWeight C c u := Finset.add_sum_erase _ _ hw_mem
        _ ≤ ∑ u : V, edgeWeight C c u := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hca : c ≠ a := fun h => hc_not_ab (h ▸ Set.mem_insert a {b})
  obtain ⟨m, hm, f, hinj, hf0, hfm, hadj⟩ := exists_injective_path hconn hca
  obtain ⟨k, hk, hkm, g, hgeq, hginj, hg0, hgend, hgout, hgadj⟩ :=
    shorten_path_right hm f hinj hadj {a, b} (by rw [hf0]; exact hc_not_ab) (by rw [hfm]; simp)
  have hbound := path_weight_bound hdiag hle hsym0 hpos hk g hginj hgadj
  have hA := outer_weight_ge_two_of_deg_three hdiag hle hsym0 hpos hk g hginj hgadj (by rw [hg0, hf0]; exact hc)
  have hpartner : ∃ w ∉ Finset.univ.image g, edgeWeight C (g ⟨k - 1, by omega⟩) w = 2 := by
    have hnot_in : ∀ w ∈ ({a, b} : Set V), w ≠ g ⟨k - 1, by omega⟩ → w ∉ Finset.univ.image g := by
      intro w hw hne hwim
      obtain ⟨t, -, hgt⟩ := Finset.mem_image.mp hwim
      have htlt := t.2
      have htl : t.val < k - 1 := by
        by_contra hge
        exact hne (by rw [← hgt]; congr 1; exact Fin.ext (by dsimp; omega))
      exact hgout t htl (hgt ▸ hw)
    rcases hgend with h0 | h0
    · exact ⟨b, hnot_in b (Set.mem_insert_of_mem _ rfl) (h0.symm ▸ hne_ab.symm), by rw [h0]; exact hab⟩
    · exact ⟨a, hnot_in a (Set.mem_insert _ _) (h0.symm ▸ hne_ab), by rw [h0, edgeWeight_symm]; exact hab⟩
  obtain ⟨w, hw, hwt⟩ := hpartner
  have hB : 2 ≤ ∑ u ∈ Finset.univ \ Finset.univ.image g, edgeWeight C (g ⟨k - 1, by omega⟩) u := by
    rw [← hwt]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩)
  omega

/-! #### Step 3.6: Triple edge (`G_2`), maximal-path decomposition (path and 3-arm spider) -/

private lemma triple_edge_classify {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (hconn : (dynkinGraph C hsym0).Connected)
    {u v : V} (h3 : edgeWeight C u v = 3) :
    ∃ e : Fin 2 ≃ V, isCartanG2 (Matrix.of fun i j => C (e i) (e j)) := by
  let G := dynkinGraph C hsym0
  have huv : u ≠ v := fun h => by subst h; simp [edgeWeight] at h3
  have honly_u : ∀ w : V, G.Adj u w → w = v := by
    intro w hw
    by_contra hne
    have hpos_w : 1 ≤ edgeWeight C u w := (edgeWeight_pos_iff hle hsym0 u w).mpr hw
    have hsum := sum_edgeWeight_le_three hdiag hle hpos u
    have hge : edgeWeight C u v + edgeWeight C u w ≤ ∑ x : V, edgeWeight C u x := by
      rw [← Finset.sum_pair (Ne.symm hne)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have honly_v : ∀ w : V, G.Adj v w → w = u := by
    intro w hw
    by_contra hne
    have hpos_w : 1 ≤ edgeWeight C v w := (edgeWeight_pos_iff hle hsym0 v w).mpr hw
    have hsum := sum_edgeWeight_le_three hdiag hle hpos v
    have h3' : edgeWeight C v u = 3 := by rw [edgeWeight_symm]; exact h3
    have hge : edgeWeight C v u + edgeWeight C v w ≤ ∑ x : V, edgeWeight C v x := by
      rw [← Finset.sum_pair (Ne.symm hne)]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  have hwalk_closed : ∀ {a b : V}, G.Walk a b → (a = u ∨ a = v) → (b = u ∨ b = v) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      rcases hx with rfl | rfl
      · exact Or.inr (honly_u y hxy)
      · exact Or.inl (honly_v y hxy)
  have hall : ∀ w : V, w = u ∨ w = v := fun w => by
    obtain ⟨p⟩ := hconn u w
    exact hwalk_closed p (Or.inl rfl)
  have hmk : ∀ (a b : V), a ≠ b → (∀ w : V, w = a ∨ w = b) →
      C a b = -1 → C b a = -3 →
      ∃ e : Fin 2 ≃ V, isCartanG2 (Matrix.of fun i j => C (e i) (e j)) := by
    intro a b hab hcov hcab hcba
    let f : Fin 2 → V := ![a, b]
    have hbij : Function.Bijective f := by
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact absurd hij hab
        · exact absurd hij.symm hab
      · intro w
        rcases hcov w with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    refine ⟨Equiv.ofBijective f hbij, ?_⟩
    refine ⟨hdiag _, hdiag _, ?_, ?_⟩
    · simpa [Matrix.of_apply, f] using hcab
    · simpa [Matrix.of_apply, f] using hcba
  rcases (cartan_entries_of_weight hle hsym0 huv).2.2.2 h3 with ⟨huv1, hvu3⟩ | ⟨huv3, hvu1⟩
  · exact hmk u v huv hall huv1 hvu3
  · exact hmk v u huv.symm (fun w => (hall w).symm) hvu1 huv3

/-- Connectedness helper: if `S` is nonempty and closed under `G.Adj`, then `S = Set.univ`. -/
private lemma eq_univ_of_adj_closed {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) {v₀ : V} (hv₀ : v₀ ∈ S) (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) :
    ∀ w : V, w ∈ S := by
  have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih => intro hx; exact ih (hclosed x hx y hxy)
  intro w
  obtain ⟨p⟩ := hconn v₀ w
  exact hwalk p hv₀

/-- A connected acyclic finite graph with max degree ≤ 2 is a single path `Fin r ≃ V`. -/
private lemma tree_path_equiv {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hacyc : G.IsAcyclic) (hdeg2 : ∀ v : V, G.degree v ≤ 2) :
    ∃ (r : ℕ) (e : Fin r ≃ V),
      ∀ i j : Fin r, G.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  let Valid (m : ℕ) : Prop :=
    1 ≤ m ∧ ∃ f : Fin m → V, Function.Injective f ∧
      ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)
  classical
  have hcard_le : ∀ m, Valid m → m ≤ Fintype.card V := by
    rintro m ⟨-, f, hinj, -⟩
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  have hvalid1 : Valid 1 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact ⟨le_rfl, fun _ => v₀, fun a b _ => Fin.ext (by omega), fun i hi => by omega⟩
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter Valid
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hcard_le 1 hvalid1; omega), hvalid1⟩⟩
  obtain ⟨r, hrS, hrmax⟩ := S.exists_max_image id hS_ne
  obtain ⟨hr1, f, hfinj, hfadj⟩ := (Finset.mem_filter.mp hrS).2
  have hmax : ∀ m, Valid m → m ≤ r := fun m hm =>
    hrmax m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hcard_le m hm; omega), hm⟩)
  -- Show Set.range f is closed under G.Adj!
  have hclosed : ∀ x ∈ Set.range f, ∀ y, G.Adj x y → y ∈ Set.range f := by
    rintro x ⟨t, rfl⟩ y hxy
    by_contra hy_not
    have hy_ne : ∀ s : Fin r, f s ≠ y := fun s hs => hy_not ⟨s, hs⟩
    have htlt := t.2
    by_cases ht0 : t.val = 0
    · -- Prepend y to f: contradicts maximality of r
      let g : Fin (r + 1) → V := fun i => if h : i.val = 0 then y else f ⟨i.val - 1, by omega⟩
      have hginj : Function.Injective g := by
        intro a b hab
        have halt := a.2; have hblt := b.2
        dsimp [g] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact absurd hab.symm (hy_ne _)
        · exact absurd hab (hy_ne _)
        · have := congrArg Fin.val (hfinj hab); dsimp at this; exact Fin.ext (by omega)
      have hgadj : ∀ i : ℕ, (hi : i + 1 < r + 1) → G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
        intro i hi
        by_cases hi0 : i = 0
        · simp only [g, hi0, ↓reduceDIte, show ¬(0 + 1 = 0) by omega]
          have : (⟨0 + 1 - 1, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
          rw [this]; exact hxy.symm
        · simp only [g, hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
          have h := hfadj (i - 1) (by omega)
          have h1 : (⟨i - 1 + 1, by omega⟩ : Fin r) = ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [h1] at h
      have := hmax (r + 1) ⟨by omega, g, hginj, hgadj⟩
      omega
    · by_cases htl : t.val + 1 = r
      · -- Append y to f: contradicts maximality of r
        let g : Fin (r + 1) → V := fun i => if h : i.val < r then f ⟨i.val, h⟩ else y
        have hginj : Function.Injective g := by
          intro a b hab
          have halt := a.2; have hblt := b.2
          dsimp [g] at hab
          split_ifs at hab with ha hb hb
          · have := congrArg Fin.val (hfinj hab); dsimp at this; exact Fin.ext this
          · exact absurd hab (hy_ne _)
          · exact absurd hab.symm (hy_ne _)
          · exact Fin.ext (by omega)
        have hgadj : ∀ i : ℕ, (hi : i + 1 < r + 1) → G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩) := by
          intro i hi
          by_cases hir : i + 1 < r
          · simp only [g, hir, show i < r by omega, ↓reduceDIte]; exact hfadj i hir
          · simp only [g, hir, show i < r by omega, ↓reduceDIte]
            have : (⟨i, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
            rw [this]; exact hxy
        have := hmax (r + 1) ⟨by omega, g, hginj, hgadj⟩
        omega
      · -- Internal vertex t: has 3 distinct neighbors f(t-1), f(t+1), y -> degree ≥ 3!
        let n₁ := f ⟨t.val - 1, by omega⟩
        let n₂ := f ⟨t.val + 1, by omega⟩
        have h1 : G.Adj (f t) n₁ := by
          have h := hfadj (t.val - 1) (by omega)
          have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin r) = t := Fin.ext (by dsimp; omega)
          rw [heq] at h; exact h.symm
        have h2 : G.Adj (f t) n₂ := hfadj t.val (by omega)
        have hne12 : n₁ ≠ n₂ := fun h => by
          have := congrArg Fin.val (hfinj h); dsimp at this; omega
        have hne1y : n₁ ≠ y := hy_ne _
        have hne2y : n₂ ≠ y := hy_ne _
        have hsub : ({n₁, n₂, y} : Finset V) ⊆ G.neighborFinset (f t) := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hcard3 : ({n₁, n₂, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne1y]), Finset.card_pair hne2y]
        have hd3 : 3 ≤ G.degree (f t) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]
          exact Finset.card_le_card hsub
        have := hdeg2 (f t)
        omega
  have hsurj : Function.Surjective f := fun w =>
    eq_univ_of_adj_closed hconn (Set.range f) ⟨⟨0, by omega⟩, rfl⟩ hclosed w
  refine ⟨r, Equiv.ofBijective f ⟨hfinj, hsurj⟩, fun i j => ?_⟩
  change G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
  constructor
  · intro hadj
    have hne : i ≠ j := fun h => by subst h; exact G.loopless.irrefl _ hadj
    have hne_v : i.val ≠ j.val := fun h => hne (Fin.ext h)
    by_contra hnot
    rcases lt_or_gt_of_ne hne_v with hlt | hgt
    · exact path_no_chord hacyc f hfinj hfadj (show i.val + 2 ≤ j.val by omega) j.2 hadj
    · exact path_no_chord hacyc f hfinj hfadj (show j.val + 2 ≤ i.val by omega) i.2 hadj.symm
  · rintro (h1 | h2)
    · have : j = ⟨i.val + 1, by omega⟩ := Fin.ext h1.symm
      rw [this]; exact hfadj i.val (by omega)
    · have : i = ⟨j.val + 1, by omega⟩ := Fin.ext h2.symm
      rw [this]; exact (hfadj j.val (by omega)).symm

/-- Maximal arm avoiding `c` starting at neighbor `u` of `c` in a graph where all `v ≠ c` have deg ≤ 2. -/
private lemma exists_maximal_arm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hacyc : G.IsAcyclic) {c u : V} (hcu : G.Adj c u)
    (hdeg2 : ∀ v : V, v ≠ c → G.degree v ≤ 2) :
    ∃ (L : ℕ) (hL : 1 ≤ L) (g : Fin L → V),
      Function.Injective g ∧
      g ⟨0, by omega⟩ = u ∧
      (∀ t : Fin L, g t ≠ c) ∧
      (∀ i : ℕ, (hi : i + 1 < L) → G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)) ∧
      (∀ t : Fin L, ∀ y : V, G.Adj (g t) y → y = c ∨ y ∈ Set.range g) ∧
      (∀ t : Fin L, G.Adj c (g t) ↔ t.val = 0) := by
  classical
  have huc_ne : u ≠ c := (G.ne_of_adj hcu).symm
  let Valid (L : ℕ) : Prop :=
    ∃ (hL : 1 ≤ L) (g : Fin L → V), Function.Injective g ∧ g ⟨0, by omega⟩ = u ∧
      (∀ t : Fin L, g t ≠ c) ∧
      ∀ i : ℕ, (hi : i + 1 < L) → G.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)
  have hcard_le : ∀ L, Valid L → L ≤ Fintype.card V := by
    rintro L ⟨-, g, hinj, -⟩
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hinj
  have hvalid1 : Valid 1 :=
    ⟨le_rfl, fun _ => u, fun a b _ => Fin.ext (by omega), rfl, fun _ => huc_ne, fun _ hi => by omega⟩
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter Valid
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := hcard_le 1 hvalid1; omega), hvalid1⟩⟩
  obtain ⟨L, hLS, hLmax⟩ := S.exists_max_image id hS_ne
  obtain ⟨hL1, g, hginj, hg0, hgne, hgadj⟩ := (Finset.mem_filter.mp hLS).2
  have hmax : ∀ M, Valid M → M ≤ L := fun M hM =>
    hLmax M (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hcard_le M hM; omega), hM⟩)
  have hclosed : ∀ t : Fin L, ∀ y : V, G.Adj (g t) y → y = c ∨ y ∈ Set.range g := by
    intro t y hty
    by_contra hnot
    push Not at hnot
    obtain ⟨hyc, hy_not⟩ := hnot
    have hy_ne : ∀ s : Fin L, g s ≠ y := fun s hs => hy_not ⟨s, hs⟩
    have htlt := t.2
    by_cases htl : t.val + 1 = L
    · -- Append y to g: contradicts maximality of L
      let g' : Fin (L + 1) → V := fun i => if h : i.val < L then g ⟨i.val, h⟩ else y
      have hginj' : Function.Injective g' := by
        intro a b hab
        have halt := a.2; have hblt := b.2
        dsimp [g'] at hab
        split_ifs at hab with ha hb hb
        · have := congrArg Fin.val (hginj hab); dsimp at this; exact Fin.ext this
        · exact absurd hab (hy_ne _)
        · exact absurd hab.symm (hy_ne _)
        · exact Fin.ext (by omega)
      have hgadj' : ∀ i : ℕ, (hi : i + 1 < L + 1) → G.Adj (g' ⟨i, by omega⟩) (g' ⟨i + 1, hi⟩) := by
        intro i hi
        by_cases hiL : i + 1 < L
        · simp only [g', hiL, show i < L by omega, ↓reduceDIte]; exact hgadj i hiL
        · simp only [g', hiL, show i < L by omega, ↓reduceDIte]
          have : (⟨i, by omega⟩ : Fin L) = t := Fin.ext (by dsimp; omega)
          rw [this]; exact hty
      have := hmax (L + 1) ⟨by omega, g', hginj', by simp only [g', show 0 < L by omega, ↓reduceDIte, hg0],
        fun i => by dsimp [g']; split_ifs <;> [ exact hgne _; exact hyc ], hgadj'⟩
      omega
    · -- t < L - 1: g t has 3 distinct neighbors: (if t=0 then c else g(t-1)), g(t+1), and y -> deg ≥ 3!
      let n₁ : V := if h : t.val = 0 then c else g ⟨t.val - 1, by omega⟩
      let n₂ : V := g ⟨t.val + 1, by omega⟩
      have h1 : G.Adj (g t) n₁ := by
        dsimp [n₁]
        split_ifs with ht0
        · have : g t = u := by rw [← hg0]; congr 1; exact Fin.ext ht0
          rw [this]; exact hcu.symm
        · have h := hgadj (t.val - 1) (by omega)
          have heq : (⟨t.val - 1 + 1, by omega⟩ : Fin L) = t := Fin.ext (by dsimp; omega)
          rw [heq] at h; exact h.symm
      have h2 : G.Adj (g t) n₂ := hgadj t.val (by omega)
      have hne12 : n₁ ≠ n₂ := by
        dsimp [n₁, n₂]
        split_ifs with ht0
        · exact (hgne _).symm
        · intro h; have := congrArg Fin.val (hginj h); dsimp at this; omega
      have hne1y : n₁ ≠ y := by
        dsimp [n₁]
        split_ifs with ht0
        · exact hyc.symm
        · exact hy_ne _
      have hne2y : n₂ ≠ y := hy_ne _
      have hsub : ({n₁, n₂, y} : Finset V) ⊆ G.neighborFinset (g t) := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hcard3 : ({n₁, n₂, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne1y]), Finset.card_pair hne2y]
      have hd3 : 3 ≤ G.degree (g t) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]
        exact Finset.card_le_card hsub
      have := hdeg2 (g t) (hgne t)
      omega
  have hc_adj_iff : ∀ t : Fin L, G.Adj c (g t) ↔ t.val = 0 := by
    intro t
    constructor
    · intro hct
      by_contra ht0
      -- Ring c, g 0, g 1, ..., g t of length t + 2 ≥ 3
      let m := t.val + 2
      let ring : Fin m → V := fun i => if h : i.val = 0 then c else g ⟨i.val - 1, by omega⟩
      have hrinj : Function.Injective ring := by
        intro a b hab
        have halt := a.2; have hblt := b.2
        dsimp [ring] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by omega)
        · exact absurd hab.symm (hgne _)
        · exact absurd hab (hgne _)
        · have := congrArg Fin.val (hginj hab); dsimp at this; exact Fin.ext (by omega)
      have hradj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (ring ⟨i, by omega⟩) (ring ⟨i + 1, hi⟩) := by
        intro i hi
        by_cases hi0 : i = 0
        · simp only [ring, hi0, ↓reduceDIte, show ¬(0 + 1 = 0) by omega]
          have : (⟨0 + 1 - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ := Fin.ext rfl
          rw [this, hg0]; exact hcu
        · simp only [ring, hi0, ↓reduceDIte, show ¬(i + 1 = 0) by omega]
          have h := hgadj (i - 1) (by omega)
          have heq : (⟨i - 1 + 1, by omega⟩ : Fin L) = ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [heq] at h
      have hclose : G.Adj (ring ⟨m - 1, by omega⟩) (ring ⟨0, by omega⟩) := by
        simp only [ring, show ¬(m - 1 = 0) by dsimp [m]; omega, ↓reduceDIte]
        have : (⟨m - 1 - 1, by omega⟩ : Fin L) = t := Fin.ext (by dsimp [m]; try omega)
        rw [this]; exact hct.symm
      exact not_ring_of_isAcyclic hacyc (by dsimp [m]; omega) ring hrinj hradj hclose
    · intro ht0
      have : g t = u := by rw [← hg0]; congr 1; exact Fin.ext ht0
      rw [this]; exact hcu
  exact ⟨L, hL1, g, hginj, hg0, hgne, hgadj, hclosed, hc_adj_iff⟩

/-- Two maximal arms from distinct neighbors of `c` in an acyclic graph are disjoint. -/
private lemma arms_disjoint {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {c : V} {L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₂ : 1 ≤ L₂)
    {g₁ : Fin L₁ → V} {g₂ : Fin L₂ → V}
    (h1inj : Function.Injective g₁) (h2inj : Function.Injective g₂)
    (h1ne : ∀ t, g₁ t ≠ c) (h2ne : ∀ t, g₂ t ≠ c)
    (h1c : G.Adj c (g₁ ⟨0, by omega⟩)) (h2c : G.Adj c (g₂ ⟨0, by omega⟩))
    (h12ne : g₁ ⟨0, by omega⟩ ≠ g₂ ⟨0, by omega⟩)
    (h1adj : ∀ i : ℕ, (hi : i + 1 < L₁) → G.Adj (g₁ ⟨i, by omega⟩) (g₁ ⟨i + 1, hi⟩))
    (h2adj : ∀ i : ℕ, (hi : i + 1 < L₂) → G.Adj (g₂ ⟨i, by omega⟩) (g₂ ⟨i + 1, hi⟩))
    (a : Fin L₁) (b : Fin L₂) : g₁ a ≠ g₂ b := by
  classical
  intro heq
  have hex : ∃ n : ℕ, ∃ hn : n < L₁, g₁ ⟨n, hn⟩ ∈ Set.range g₂ := ⟨a.val, a.2, ⟨b, heq.symm⟩⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀, b₀, hb₀⟩ := Nat.find_spec hex
  have hn₀_lt : n₀ < L₁ := hn₀
  have hmin : ∀ i (hi : i < n₀), ∀ s : Fin L₂, g₁ ⟨i, by omega⟩ ≠ g₂ s := fun i hi s hs => by
    have hi' : i < Nat.find hex := hi
    exact Nat.find_min hex hi' ⟨by omega, ⟨s, hs.symm⟩⟩
  have hnot00 : ¬(n₀ = 0 ∧ b₀.val = 0) := by
    rintro ⟨hn0, hb0⟩
    apply h12ne
    have h1 : (⟨n₀, hn₀⟩ : Fin L₁) = ⟨0, by omega⟩ := Fin.ext hn0
    have h2 : b₀ = ⟨0, by omega⟩ := Fin.ext hb0
    rw [← h1, ← h2, hb₀]
  -- Build injective ring: c, g₁ 0, ..., g₁ n₀ (= g₂ b₀), g₂ (b₀ - 1), ..., g₂ 0 of length n₀ + b₀ + 2 ≥ 3!
  let m := n₀ + b₀.val + 2
  let ring : Fin m → V := fun i =>
    if h0 : i.val = 0 then c
    else if h1 : i.val ≤ n₀ + 1 then g₁ ⟨i.val - 1, by omega⟩
    else g₂ ⟨n₀ + b₀.val + 1 - i.val, by omega⟩
  have hrinj : Function.Injective ring := by
    intro x y hxy
    have hxlt := x.2; have hylt := y.2
    dsimp [ring] at hxy
    split_ifs at hxy with hx0 hy0 hx1 hy1 hx1 hy1
    · exact Fin.ext (by omega)
    · exact absurd hxy.symm (h1ne _)
    · exact absurd hxy.symm (h2ne _)
    · exact absurd hxy (h1ne _)
    · have := congrArg Fin.val (h1inj hxy); dsimp at this; exact Fin.ext (by omega)
    · by_cases hxn : x.val = n₀ + 1
      · have : g₁ ⟨x.val - 1, by omega⟩ = g₂ b₀ := by
          rw [hb₀]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [this] at hxy
        have := congrArg Fin.val (h2inj hxy); dsimp at this; omega
      · exact absurd hxy (hmin (x.val - 1) (by omega) _)
    · exact absurd hxy (h2ne _)
    · by_cases hyn : y.val = n₀ + 1
      · have : g₁ ⟨y.val - 1, by omega⟩ = g₂ b₀ := by
          rw [hb₀]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [this] at hxy
        have := congrArg Fin.val (h2inj hxy); dsimp at this; omega
      · exact absurd hxy.symm (hmin (y.val - 1) (by omega) _)
    · have := congrArg Fin.val (h2inj hxy); dsimp at this; exact Fin.ext (by omega)
  have hradj : ∀ i : ℕ, (hi : i + 1 < m) → G.Adj (ring ⟨i, by omega⟩) (ring ⟨i + 1, hi⟩) := by
    intro i hi
    by_cases hi0 : i = 0
    · simp only [ring, hi0, ↓reduceDIte, show ¬(0 + 1 = 0) by omega, show 0 + 1 ≤ n₀ + 1 by omega]
      have : (⟨0 + 1 - 1, by omega⟩ : Fin L₁) = ⟨0, by omega⟩ := Fin.ext rfl
      rw [this]; exact h1c
    · by_cases hi1 : i + 1 ≤ n₀ + 1
      · simp only [ring, hi0, hi1, show ¬(i + 1 = 0) by omega, show i ≤ n₀ + 1 by omega, ↓reduceDIte]
        have h := h1adj (i - 1) (by omega)
        have heq : (⟨i - 1 + 1, by omega⟩ : Fin L₁) = ⟨i + 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [heq] at h
      · by_cases hieq : i = n₀ + 1
        · simp only [ring, hi0, hi1, show ¬(i + 1 = 0) by omega, show i ≤ n₀ + 1 by omega, ↓reduceDIte]
          have h1 : g₁ ⟨i - 1, by omega⟩ = g₂ b₀ := by
            rw [hb₀]; congr 1; exact Fin.ext (by dsimp; omega)
          rw [h1]
          have h := h2adj (b₀.val - 1) (by omega)
          have h2a : (⟨b₀.val - 1, by omega⟩ : Fin L₂) = ⟨n₀ + b₀.val + 1 - (i + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2b : (⟨b₀.val - 1 + 1, by omega⟩ : Fin L₂) = b₀ := Fin.ext (by dsimp; omega)
          rw [h2a, h2b] at h; exact h.symm
        · simp only [ring, hi0, hi1, show ¬(i + 1 = 0) by omega, show ¬(i ≤ n₀ + 1) by omega, ↓reduceDIte]
          have h := h2adj (n₀ + b₀.val + 1 - (i + 1)) (by omega)
          have h2b : (⟨n₀ + b₀.val + 1 - (i + 1) + 1, by omega⟩ : Fin L₂) =
              ⟨n₀ + b₀.val + 1 - i, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h2b] at h; exact h.symm
  have hclose : G.Adj (ring ⟨m - 1, by omega⟩) (ring ⟨0, by omega⟩) := by
    by_cases hb0z : b₀.val = 0
    · simp only [ring, show ¬(m - 1 = 0) by dsimp [m]; omega, show m - 1 ≤ n₀ + 1 by dsimp [m]; omega, ↓reduceDIte]
      have : g₁ ⟨m - 1 - 1, by omega⟩ = g₂ ⟨0, by omega⟩ := by
        have h1 : (⟨m - 1 - 1, by omega⟩ : Fin L₁) = ⟨n₀, hn₀⟩ := Fin.ext (by dsimp [m]; omega)
        have h2 : b₀ = ⟨0, by omega⟩ := Fin.ext hb0z
        rw [h1, ← hb₀, h2]
      rw [this]; exact h2c.symm
    · simp only [ring, show ¬(m - 1 = 0) by dsimp [m]; omega, show ¬(m - 1 ≤ n₀ + 1) by dsimp [m]; omega, ↓reduceDIte]
      have : (⟨n₀ + b₀.val + 1 - (m - 1), by omega⟩ : Fin L₂) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp [m]; omega)
      rw [this]; exact h2c.symm
  exact not_ring_of_isAcyclic hacyc (by dsimp [m]; omega) ring hrinj hradj hclose

/-! #### Step 3.7: Numerical exclusions (`F_4~` and star arm inequality) and final classification -/

/-- On a path with a unique double edge at `(p, p + 1)`, either `p = 0`, `p + 2 = r`, or `r = 4 ∧ p = 1`. -/
private lemma path_double_edge_positions {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    {r : ℕ} (e : Fin r ≃ V)
    (hadj : ∀ i j : Fin r, (dynkinGraph C hsym0).Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    {p : ℕ} (hp : p + 1 < r) (h2 : edgeWeight C (e ⟨p, by omega⟩) (e ⟨p + 1, hp⟩) = 2) :
    p = 0 ∨ p + 2 = r ∨ (r = 4 ∧ p = 1) := by
  by_contra hnot
  -- Then we have 5 consecutive distinct vertices v0, v1, v2, v3, v4 with W(v1, v2) = 2 and W ≥ 1 on other 3 edges
  have hfive : ∃ v : Fin 5 → V, Function.Injective v ∧
      edgeWeight C (v 1) (v 2) = 2 ∧
      1 ≤ edgeWeight C (v 0) (v 1) ∧
      1 ≤ edgeWeight C (v 2) (v 3) ∧
      1 ≤ edgeWeight C (v 3) (v 4) := by
    by_cases hright : p + 3 < r
    · refine ⟨fun k => e ⟨p - 1 + k.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab; have := congrArg Fin.val (e.injective hab); dsimp at this; exact Fin.ext (by omega)
      · have h1 : (⟨p - 1 + 1, by omega⟩ : Fin r) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2' : (⟨p - 1 + 2, by omega⟩ : Fin r) = ⟨p + 1, hp⟩ := Fin.ext (by dsimp; omega)
        simpa [h1, h2'] using h2
      · exact (edgeWeight_pos_iff hle hsym0 _ _).mpr ((hadj _ _).mpr (Or.inl (by dsimp; try omega)))
      · exact (edgeWeight_pos_iff hle hsym0 _ _).mpr ((hadj _ _).mpr (Or.inl (by dsimp; try omega)))
      · exact (edgeWeight_pos_iff hle hsym0 _ _).mpr ((hadj _ _).mpr (Or.inl (by dsimp; try omega)))
    · have hp2 : 2 ≤ p := by omega
      have hpr : p + 2 < r := by omega
      refine ⟨fun k => e ⟨p + 2 - k.val, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        have halt := a.2; have hblt := b.2
        have := congrArg Fin.val (e.injective hab); dsimp at this; exact Fin.ext (by omega)
      · have h1 : (⟨p + 2 - 1, by omega⟩ : Fin r) = ⟨p + 1, hp⟩ := Fin.ext (by dsimp; try omega)
        have h2' : (⟨p + 2 - 2, by omega⟩ : Fin r) = ⟨p, by omega⟩ := Fin.ext (by dsimp; try omega)
        simpa [h1, h2', edgeWeight_symm] using h2
      · exact (edgeWeight_pos_iff hle hsym0 _ _).mpr ((hadj _ _).mpr (Or.inr (by dsimp; try omega)))
      · exact (edgeWeight_pos_iff hle hsym0 _ _).mpr ((hadj _ _).mpr (Or.inr (by dsimp; try omega)))
      · exact (edgeWeight_pos_iff hle hsym0 _ _).mpr ((hadj _ _).mpr (Or.inr (by dsimp; try omega)))
  obtain ⟨v, hvinj, hw12, hw01, hw23, hw34⟩ := hfive
  let coeff : Fin 5 → ℝ := ![Real.sqrt 2, 2 * Real.sqrt 2, 3, 2, 1]
  let x : V → ℝ := fun u => ∑ k : Fin 5, if u = v k then coeff k else 0
  have hx_v : ∀ k : Fin 5, x (v k) = coeff k := fun k => by
    dsimp [x]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hvinj.ne hjk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hx_nn : ∀ u : V, 0 ≤ x u := fun u =>
    Finset.sum_nonneg fun k _ => by
      split_ifs
      · fin_cases k <;> (dsimp [coeff]; positivity)
      · exact le_rfl
  have hx_ne : x ≠ 0 := by
    intro h0; have := congrFun h0 (v 4); rw [hx_v 4] at this; simp [coeff] at this
  have hQ := cartan_real_quad_pos hdiag hle hpos x hx_ne
  have hsum_sq : ∑ u : V, x u ^ 2 = 24 := by
    let S : Finset V := Finset.univ.image v
    have hzero : ∀ u ∈ Finset.univ, u ∉ S → x u ^ 2 = 0 := by
      intro u _ huS
      have hxu : x u = 0 := Finset.sum_eq_zero fun k _ =>
        if_neg (fun h => huS (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩))
      rw [hxu]; norm_num
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero,
      Finset.sum_image (fun a _ b _ h => hvinj h)]
    simp_rw [hx_v]
    rw [Fin.sum_univ_five]
    simp only [coeff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  -- Lower bound cross term by the 8 directed edges among v 0..v 4!
  let F : V × V → ℝ := fun q => Real.sqrt (edgeWeight C q.1 q.2 : ℝ) * x q.1 * x q.2
  have hF_nn : ∀ q : V × V, 0 ≤ F q := fun q =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hx_nn q.1)) (hx_nn q.2)
  let pairs : Finset (Fin 5 × Fin 5) :=
    {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3)}
  have hpair_inj : Set.InjOn (fun q : Fin 5 × Fin 5 => (v q.1, v q.2)) (pairs : Set _) :=
    fun a _ b _ h => Prod.ext (hvinj (Prod.mk.inj h).1) (hvinj (Prod.mk.inj h).2)
  have hcross_ge : (48 : ℝ) ≤ ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
    rw [← Fintype.sum_prod_type F]
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := pairs.image fun q => (v q.1, v q.2)) hF_nn
    rw [Finset.sum_image hpair_inj] at hsub
    refine le_trans ?_ hsub
    have hsum_p : ∑ q ∈ pairs, F (v q.1, v q.2) =
        2 * Real.sqrt (edgeWeight C (v 0) (v 1) : ℝ) * (coeff 0 * coeff 1) +
        2 * Real.sqrt (edgeWeight C (v 1) (v 2) : ℝ) * (coeff 1 * coeff 2) +
        2 * Real.sqrt (edgeWeight C (v 2) (v 3) : ℝ) * (coeff 2 * coeff 3) +
        2 * Real.sqrt (edgeWeight C (v 3) (v 4) : ℝ) * (coeff 3 * coeff 4) := by
      dsimp only [pairs]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [F, hx_v, edgeWeight_symm C (v 1) (v 0), edgeWeight_symm C (v 2) (v 1),
        edgeWeight_symm C (v 3) (v 2), edgeWeight_symm C (v 4) (v 3)]
      ring
    rw [hsum_p, hw12]
    have hs01 : (1 : ℝ) ≤ Real.sqrt (edgeWeight C (v 0) (v 1) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hw01)
    have hs23 : (1 : ℝ) ≤ Real.sqrt (edgeWeight C (v 2) (v 3) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hw23)
    have hs34 : (1 : ℝ) ≤ Real.sqrt (edgeWeight C (v 3) (v 4) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hw34)
    simp only [coeff, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_ofNat]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
    nlinarith
  rw [hsum_sq] at hQ
  linarith

/-- Telescoping arm quadratic identity: for `y 0 = 1`, `y (k+1) = (L - k) / (L + 1)`,
`2 * ∑_{k=0}^{L-1} y(k+1)^2 - 2 * ∑_{k=0}^{L-1} y(k) * y(k+1) = 1 / (L + 1) - 1`. -/
private lemma arm_ramp_identity (L : ℕ) :
    let y : ℕ → ℝ := fun k => ((L + 1 - k : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
    2 * (∑ k : Fin L, y (k.val + 1) ^ 2) - 2 * (∑ k : Fin L, y k.val * y (k.val + 1)) =
      1 / ((L + 1 : ℕ) : ℝ) - 1 := by
  dsimp only
  let D : ℝ := ((L + 1 : ℕ) : ℝ)
  have hD_pos : (0 : ℝ) < D := by positivity
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let y : ℕ → ℝ := fun k => ((L + 1 - k : ℕ) : ℝ) / D
  have hstep : ∀ k : ℕ, k ≤ L → y k - y (k + 1) = 1 / D := fun k hk => by
    dsimp [y]
    have h1 : ((L + 1 - k : ℕ) : ℝ) - ((L + 1 - (k + 1) : ℕ) : ℝ) = 1 := by
      have : L + 1 - k = (L + 1 - (k + 1)) + 1 := by omega
      rw [this]; push_cast; ring
    rw [← sub_div, h1]
  have hsum_diff : ∑ k ∈ Finset.range (L + 1), (y k - y (k + 1)) ^ 2 = 1 / D := by
    have hterm : ∀ k ∈ Finset.range (L + 1), (y k - y (k + 1)) ^ 2 = (1 / D) ^ 2 := fun k hk => by
      rw [hstep k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show ((L + 1 : ℕ) : ℝ) = D from rfl]
    field_simp [hD_ne]
  -- Expand ∑_{k=0}^L (y k - y (k+1))^2 = y 0 ^ 2 + 2 * ∑_{k=0}^{L-1} y (k+1)^2 - 2 * ∑_{k=0}^{L-1} y k * y (k+1)
  have hexp : ∑ k ∈ Finset.range (L + 1), (y k - y (k + 1)) ^ 2 =
      1 + 2 * (∑ k : Fin L, y (k.val + 1) ^ 2) - 2 * (∑ k : Fin L, y k.val * y (k.val + 1)) := by
    have h1 : ∑ k ∈ Finset.range (L + 1), (y k - y (k + 1)) ^ 2 =
        (∑ k ∈ Finset.range (L + 1), y k ^ 2) + (∑ k ∈ Finset.range (L + 1), y (k + 1) ^ 2) -
        2 * (∑ k ∈ Finset.range (L + 1), y k * y (k + 1)) := by
      have : ∀ k, (y k - y (k + 1)) ^ 2 = y k ^ 2 + y (k + 1) ^ 2 - 2 * (y k * y (k + 1)) := fun k => by ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hy0 : y 0 = 1 := by simp only [y, Nat.sub_zero]; exact div_self hD_ne
    have hyL1 : y (L + 1) = 0 := by simp [y]
    have hA : ∑ k ∈ Finset.range (L + 1), y k ^ 2 = 1 + ∑ k : Fin L, y (k.val + 1) ^ 2 := by
      rw [Finset.sum_range_succ', hy0, one_pow, add_comm, Fin.sum_univ_eq_sum_range (fun k => y (k + 1) ^ 2)]
    have hB : ∑ k ∈ Finset.range (L + 1), y (k + 1) ^ 2 = ∑ k : Fin L, y (k.val + 1) ^ 2 := by
      rw [Finset.sum_range_succ, hyL1, zero_pow (by norm_num), add_zero,
        Fin.sum_univ_eq_sum_range (fun k => y (k + 1) ^ 2)]
    have hC : ∑ k ∈ Finset.range (L + 1), y k * y (k + 1) = ∑ k : Fin L, y k.val * y (k.val + 1) := by
      rw [Finset.sum_range_succ, hyL1, mul_zero, add_zero,
        Fin.sum_univ_eq_sum_range (fun k => y k * y (k + 1))]
    rw [h1, hA, hB, hC]; ring
  linarith

/-- On a 3-arm spider with center `c` and disjoint arms of lengths `p, q, s ≥ 1` (all single edges),
`1/(p+1) + 1/(q+1) + 1/(s+1) > 1`. -/
private lemma star_arm_ineq {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    {c : V} {p q s : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s)
    {g₁ : Fin p → V} {g₂ : Fin q → V} {g₃ : Fin s → V}
    (h1inj : Function.Injective g₁) (h2inj : Function.Injective g₂) (h3inj : Function.Injective g₃)
    (h1ne : ∀ t, g₁ t ≠ c) (h2ne : ∀ t, g₂ t ≠ c) (h3ne : ∀ t, g₃ t ≠ c)
    (hd12 : ∀ a b, g₁ a ≠ g₂ b) (hd13 : ∀ a b, g₁ a ≠ g₃ b) (hd23 : ∀ a b, g₂ a ≠ g₃ b)
    (h1c : (dynkinGraph C hsym0).Adj c (g₁ ⟨0, by omega⟩))
    (h2c : (dynkinGraph C hsym0).Adj c (g₂ ⟨0, by omega⟩))
    (h3c : (dynkinGraph C hsym0).Adj c (g₃ ⟨0, by omega⟩))
    (h1adj : ∀ i : ℕ, (hi : i + 1 < p) → (dynkinGraph C hsym0).Adj (g₁ ⟨i, by omega⟩) (g₁ ⟨i + 1, hi⟩))
    (h2adj : ∀ i : ℕ, (hi : i + 1 < q) → (dynkinGraph C hsym0).Adj (g₂ ⟨i, by omega⟩) (g₂ ⟨i + 1, hi⟩))
    (h3adj : ∀ i : ℕ, (hi : i + 1 < s) → (dynkinGraph C hsym0).Adj (g₃ ⟨i, by omega⟩) (g₃ ⟨i + 1, hi⟩)) :
    (q + 1) * (s + 1) + (p + 1) * (s + 1) + (p + 1) * (q + 1) > (p + 1) * (q + 1) * (s + 1) := by
  classical
  let y (L k : ℕ) : ℝ := ((L + 1 - k : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ)
  let x : V → ℝ := fun u =>
    (if u = c then (1 : ℝ) else 0) +
    (∑ k : Fin p, if u = g₁ k then y p (k.val + 1) else 0) +
    (∑ k : Fin q, if u = g₂ k then y q (k.val + 1) else 0) +
    (∑ k : Fin s, if u = g₃ k then y s (k.val + 1) else 0)
  have hx_c : x c = 1 := by
    dsimp [x]
    have s1 : ∑ k : Fin p, (if c = g₁ k then y p (k.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => if_neg (h1ne k).symm
    have s2 : ∑ k : Fin q, (if c = g₂ k then y q (k.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => if_neg (h2ne k).symm
    have s3 : ∑ k : Fin s, (if c = g₃ k then y s (k.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => if_neg (h3ne k).symm
    simp [s1, s2, s3]
  have hx_g1 : ∀ k : Fin p, x (g₁ k) = y p (k.val + 1) := fun k => by
    dsimp [x]
    have s1 : ∑ j : Fin p, (if g₁ k = g₁ j then y p (j.val + 1) else 0) = y p (k.val + 1) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [h1inj.ne hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have s2 : ∑ j : Fin q, (if g₁ k = g₂ j then y q (j.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (hd12 k j)
    have s3 : ∑ j : Fin s, (if g₁ k = g₃ j then y s (j.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (hd13 k j)
    simp [h1ne k, s1, s2, s3]
  have hx_g2 : ∀ k : Fin q, x (g₂ k) = y q (k.val + 1) := fun k => by
    dsimp [x]
    have s1 : ∑ j : Fin p, (if g₂ k = g₁ j then y p (j.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (hd12 j k).symm
    have s2 : ∑ j : Fin q, (if g₂ k = g₂ j then y q (j.val + 1) else 0) = y q (k.val + 1) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [h2inj.ne hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have s3 : ∑ j : Fin s, (if g₂ k = g₃ j then y s (j.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (hd23 k j)
    simp [h2ne k, s1, s2, s3]
  have hx_g3 : ∀ k : Fin s, x (g₃ k) = y s (k.val + 1) := fun k => by
    dsimp [x]
    have s1 : ∑ j : Fin p, (if g₃ k = g₁ j then y p (j.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (hd13 j k).symm
    have s2 : ∑ j : Fin q, (if g₃ k = g₂ j then y q (j.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg (hd23 j k).symm
    have s3 : ∑ j : Fin s, (if g₃ k = g₃ j then y s (j.val + 1) else 0) = y s (k.val + 1) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [h3inj.ne hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp [h3ne k, s1, s2, s3]
  have hx_nn : ∀ u : V, 0 ≤ x u := fun u => by
    dsimp [x]
    have h0 : 0 ≤ (if u = c then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h1 : 0 ≤ ∑ k : Fin p, if u = g₁ k then y p (k.val + 1) else 0 :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> [ dsimp [y]; exact le_rfl ]; positivity
    have h2 : 0 ≤ ∑ k : Fin q, if u = g₂ k then y q (k.val + 1) else 0 :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> [ dsimp [y]; exact le_rfl ]; positivity
    have h3 : 0 ≤ ∑ k : Fin s, if u = g₃ k then y s (k.val + 1) else 0 :=
      Finset.sum_nonneg fun k _ => by split_ifs <;> [ dsimp [y]; exact le_rfl ]; positivity
    linarith
  have hx_ne : x ≠ 0 := by intro h0; have := congrFun h0 c; rw [hx_c] at this; norm_num at this
  have hQ := cartan_real_quad_pos hdiag hle hpos x hx_ne
  let S1 : Finset V := Finset.univ.image g₁
  let S2 : Finset V := Finset.univ.image g₂
  let S3 : Finset V := Finset.univ.image g₃
  have hsum_sq : ∑ u : V, x u ^ 2 =
      1 + (∑ k : Fin p, y p (k.val + 1) ^ 2) +
          (∑ k : Fin q, y q (k.val + 1) ^ 2) +
          (∑ k : Fin s, y s (k.val + 1) ^ 2) := by
    let S : Finset V := insert c (S1 ∪ S2 ∪ S3)
    have hzero : ∀ u ∈ Finset.univ, u ∉ S → x u ^ 2 = 0 := by
      intro u _ huS
      have huc : u ≠ c := fun h => huS (h ▸ Finset.mem_insert_self _ _)
      have hu1 : ∀ k : Fin p, u ≠ g₁ k := fun k h =>
        huS (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩))))
      have hu2 : ∀ k : Fin q, u ≠ g₂ k := fun k h =>
        huS (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩))))
      have hu3 : ∀ k : Fin s, u ≠ g₃ k := fun k h =>
        huS (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)))
      have hxu : x u = 0 := by
        dsimp [x]
        simp [huc, hu1, hu2, hu3]
      rw [hxu]; norm_num
    rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
    have hc_not : c ∉ S1 ∪ S2 ∪ S3 := by
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro ((⟨k, hk⟩ | ⟨k, hk⟩) | ⟨k, hk⟩)
      · exact h1ne k hk
      · exact h2ne k hk
      · exact h3ne k hk
    have hd_12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨b, -, hab⟩ := Finset.mem_image.mp hu2
      exact hd12 a b hab.symm
    have hd_12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun u hu12 hu3 => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hu3
      rcases Finset.mem_union.mp hu12 with h | h
      · obtain ⟨a, -, hab⟩ := Finset.mem_image.mp h; exact hd13 a b hab
      · obtain ⟨a, -, hab⟩ := Finset.mem_image.mp h; exact hd23 a b hab
    rw [Finset.sum_insert hc_not, Finset.sum_union hd_12_3, Finset.sum_union hd_12,
      hx_c, one_pow,
      Finset.sum_image (fun a _ b _ h => h1inj h),
      Finset.sum_image (fun a _ b _ h => h2inj h),
      Finset.sum_image (fun a _ b _ h => h3inj h)]
    simp_rw [hx_g1, hx_g2, hx_g3]
    ring
  -- Directed arm edge helper: sum over forward+backward edges along an arm!
  let F : V × V → ℝ := fun e => Real.sqrt (edgeWeight C e.1 e.2 : ℝ) * x e.1 * x e.2
  have hF_nn : ∀ e : V × V, 0 ≤ F e := fun e =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hx_nn e.1)) (hx_nn e.2)
  let armFwd {L : ℕ} (g : Fin L → V) : Finset (V × V) :=
    (Finset.univ : Finset (Fin L)).image fun k =>
      (if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩, g k)
  let armBwd {L : ℕ} (g : Fin L → V) : Finset (V × V) :=
    (Finset.univ : Finset (Fin L)).image fun k =>
      (g k, if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩)
  have harm_sum : ∀ {L : ℕ} (hL : 1 ≤ L) (g : Fin L → V)
      (hginj : Function.Injective g) (hgne : ∀ t, g t ≠ c)
      (hgc : (dynkinGraph C hsym0).Adj c (g ⟨0, by omega⟩))
      (hgadj : ∀ i : ℕ, (hi : i + 1 < L) → (dynkinGraph C hsym0).Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩))
      (hxg : ∀ k : Fin L, x (g k) = y L (k.val + 1)),
      Disjoint (armFwd g) (armBwd g) ∧
      2 * (∑ k : Fin L, y L k.val * y L (k.val + 1)) ≤ ∑ e ∈ armFwd g ∪ armBwd g, F e := by
    intro L hL g hginj hgne hgc hgadj hxg
    have hdisj : Disjoint (armFwd g) (armBwd g) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨k₂, -, heq⟩ := Finset.mem_image.mp he2
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      split_ifs at h1 h2 with hk1 hk2 hk2
      · exact hgne k₂ h1
      · exact hgne k₂ h1
      · exact hgne k₁ h2.symm
      · have a1 := congrArg Fin.val (hginj h1)
        have a2 := congrArg Fin.val (hginj h2)
        dsimp at a1 a2; omega
    refine ⟨hdisj, ?_⟩
    rw [Finset.sum_union hdisj]
    have hfwd_inj : Function.Injective (fun k : Fin L =>
        (if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩, g k)) :=
      fun a b h => hginj (Prod.mk.inj h).2
    have hbwd_inj : Function.Injective (fun k : Fin L =>
        (g k, if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩)) :=
      fun a b h => hginj (Prod.mk.inj h).1
    rw [Finset.sum_image (fun a _ b _ h => hfwd_inj h),
      Finset.sum_image (fun a _ b _ h => hbwd_inj h)]
    have hge_term : ∀ k : Fin L, y L k.val * y L (k.val + 1) ≤
        F (if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩, g k) ∧
        y L k.val * y L (k.val + 1) ≤
        F (g k, if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩) := by
      intro k
      have hklt := k.2
      let prev : V := if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩
      change y L k.val * y L (k.val + 1) ≤ Real.sqrt (edgeWeight C prev (g k) : ℝ) * x prev * x (g k) ∧
        y L k.val * y L (k.val + 1) ≤ Real.sqrt (edgeWeight C (g k) prev : ℝ) * x (g k) * x prev
      have hadj_k : (dynkinGraph C hsym0).Adj prev (g k) := by
        dsimp [prev]
        split_ifs with hk0
        · have : g k = g ⟨0, by omega⟩ := by congr 1; exact Fin.ext hk0
          rw [this]; exact hgc
        · have h := hgadj (k.val - 1) (by omega)
          have heq : (⟨k.val - 1 + 1, by omega⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
          rwa [heq] at h
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (edgeWeight C prev (g k) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (edgeWeight_pos_iff hle hsym0 _ _).mpr hadj_k)
      have hx_prev : x prev = y L k.val := by
        dsimp [prev]
        split_ifs with hk0
        · rw [hx_c, hk0]; dsimp [y]; exact (div_self (by positivity)).symm
        · rw [hxg ⟨k.val - 1, by omega⟩]; congr 1; dsimp; omega
      have hnn : 0 ≤ y L k.val * y L (k.val + 1) := by dsimp [y]; positivity
      rw [hx_prev, hxg k, edgeWeight_symm C (g k) prev]
      constructor <;> nlinarith
    have h1 : ∑ k : Fin L, y L k.val * y L (k.val + 1) ≤
        ∑ k : Fin L, F (if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩, g k) :=
      Finset.sum_le_sum fun k _ => (hge_term k).1
    have h2 : ∑ k : Fin L, y L k.val * y L (k.val + 1) ≤
        ∑ k : Fin L, F (g k, if h : k.val = 0 then c else g ⟨k.val - 1, by omega⟩) :=
      Finset.sum_le_sum fun k _ => (hge_term k).2
    linarith
  have ⟨_, hsum1⟩ := harm_sum hp g₁ h1inj h1ne h1c h1adj hx_g1
  have ⟨_, hsum2⟩ := harm_sum hq g₂ h2inj h2ne h2c h2adj hx_g2
  have ⟨_, hsum3⟩ := harm_sum hs g₃ h3inj h3ne h3c h3adj hx_g3
  -- Pairwise disjointness of the 3 arm edge sets!
  have harm_disj : ∀ {L₁ L₂ : ℕ} {gₐ : Fin L₁ → V} {g_b : Fin L₂ → V}
      (ha : ∀ t, gₐ t ≠ c) (hb : ∀ t, g_b t ≠ c) (hab : ∀ x y, gₐ x ≠ g_b y),
      Disjoint (armFwd gₐ ∪ armBwd gₐ) (armFwd g_b ∪ armBwd g_b) := by
    intro L₁ L₂ gₐ g_b ha hb hab
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hmemA : e.1 ∈ Set.range gₐ ∨ e.2 ∈ Set.range gₐ := by
      rcases Finset.mem_union.mp he1 with h | h <;>
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
        first | exact Or.inr ⟨k, rfl⟩ | exact Or.inl ⟨k, rfl⟩
    have hmemB : (e.1 = c ∨ e.1 ∈ Set.range g_b) ∧ (e.2 = c ∨ e.2 ∈ Set.range g_b) := by
      rcases Finset.mem_union.mp he2 with h | h
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
        refine ⟨?_, Or.inr ⟨k, rfl⟩⟩
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
        refine ⟨Or.inr ⟨k, rfl⟩, ?_⟩
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
    rcases hmemA with ⟨k, hk⟩ | ⟨k, hk⟩
    · rcases hmemB.1 with hc | ⟨j, hj⟩
      · exact ha k (hk.trans hc)
      · exact hab k j (hk.trans hj.symm)
    · rcases hmemB.2 with hc | ⟨j, hj⟩
      · exact ha k (hk.trans hc)
      · exact hab k j (hk.trans hj.symm)
  let E1 := armFwd g₁ ∪ armBwd g₁
  let E2 := armFwd g₂ ∪ armBwd g₂
  let E3 := armFwd g₃ ∪ armBwd g₃
  have hE12 : Disjoint E1 E2 := harm_disj h1ne h2ne hd12
  have hE13 : Disjoint E1 E3 := harm_disj h1ne h3ne hd13
  have hE23 : Disjoint E2 E3 := harm_disj h2ne h3ne hd23
  have hcross_ge :
      2 * (∑ k : Fin p, y p k.val * y p (k.val + 1)) +
      2 * (∑ k : Fin q, y q k.val * y q (k.val + 1)) +
      2 * (∑ k : Fin s, y s k.val * y s (k.val + 1)) ≤
      ∑ i : V, ∑ j : V, Real.sqrt (edgeWeight C i j : ℝ) * x i * x j := by
    rw [← Fintype.sum_prod_type F]
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := E1 ∪ E2 ∪ E3) hF_nn
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hE13, hE23⟩), Finset.sum_union hE12] at hsub
    linarith
  have hid1 := arm_ramp_identity p
  have hid2 := arm_ramp_identity q
  have hid3 := arm_ramp_identity s
  rw [hsum_sq] at hQ
  have hfrac : (1 : ℝ) < 1 / ((p + 1 : ℕ) : ℝ) + 1 / ((q + 1 : ℕ) : ℝ) + 1 / ((s + 1 : ℕ) : ℝ) := by
    linarith
  have hP : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have hQ' : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hS : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((p + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) <
      ((q + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) +
      ((p + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) +
      ((p + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hfrac (mul_pos (mul_pos hP hQ') hS)
    have hPne := hP.ne'; have hQne := hQ'.ne'; have hSne := hS.ne'
    have hsimp : ((p + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) *
        (1 / ((p + 1 : ℕ) : ℝ) + 1 / ((q + 1 : ℕ) : ℝ) + 1 / ((s + 1 : ℕ) : ℝ)) =
        ((q + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) +
        ((p + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) +
        ((p + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) := by
      field_simp [hPne, hQne, hSne]
    linarith
  exact_mod_cast hmul

/-- Classify a 3-arm spider with sorted arm lengths `1 ≤ p ≤ q ≤ s` and all single edges as `D_r` or `E_r`. -/
private lemma spider_classify {V : Type*} [Fintype V] [DecidableEq V] {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2) (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (hacyc : (dynkinGraph C hsym0).IsAcyclic)
    [DecidableRel (dynkinGraph C hsym0).Adj]
    (hC_of_adj : ∀ u v : V, C u v = if u = v then 2 else if (dynkinGraph C hsym0).Adj u v then -1 else 0)
    {c : V} {p q s : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hs : 1 ≤ s) (hpq : p ≤ q) (hqs : q ≤ s)
    (a₁ : Fin p → V) (a₂ : Fin q → V) (a₃ : Fin s → V)
    (ha1inj : Function.Injective a₁) (ha2inj : Function.Injective a₂) (ha3inj : Function.Injective a₃)
    (ha1ne : ∀ t, a₁ t ≠ c) (ha2ne : ∀ t, a₂ t ≠ c) (ha3ne : ∀ t, a₃ t ≠ c)
    (hda12 : ∀ i j, a₁ i ≠ a₂ j) (hda13 : ∀ i j, a₁ i ≠ a₃ j) (hda23 : ∀ i j, a₂ i ≠ a₃ j)
    (ha1c : ∀ t, (dynkinGraph C hsym0).Adj c (a₁ t) ↔ t.val = 0)
    (ha2c : ∀ t, (dynkinGraph C hsym0).Adj c (a₂ t) ↔ t.val = 0)
    (ha3c : ∀ t, (dynkinGraph C hsym0).Adj c (a₃ t) ↔ t.val = 0)
    (ha1adj : ∀ i : ℕ, (hi : i + 1 < p) → (dynkinGraph C hsym0).Adj (a₁ ⟨i, by omega⟩) (a₁ ⟨i + 1, hi⟩))
    (ha2adj : ∀ i : ℕ, (hi : i + 1 < q) → (dynkinGraph C hsym0).Adj (a₂ ⟨i, by omega⟩) (a₂ ⟨i + 1, hi⟩))
    (ha3adj : ∀ i : ℕ, (hi : i + 1 < s) → (dynkinGraph C hsym0).Adj (a₃ ⟨i, by omega⟩) (a₃ ⟨i + 1, hi⟩))
    (ha1cl : ∀ t y, (dynkinGraph C hsym0).Adj (a₁ t) y → y = c ∨ y ∈ Set.range a₁)
    (ha2cl : ∀ t y, (dynkinGraph C hsym0).Adj (a₂ t) y → y = c ∨ y ∈ Set.range a₂)
    (ha3cl : ∀ t y, (dynkinGraph C hsym0).Adj (a₃ t) y → y = c ∨ y ∈ Set.range a₃)
    (hacov : ∀ w : V, w = c ∨ w ∈ Set.range a₁ ∨ w ∈ Set.range a₂ ∨ w ∈ Set.range a₃) :
    (∃ (r : ℕ) (e : Fin r ≃ V), isCartanD r (Matrix.of fun i j => C (e i) (e j))) ∨
    (∃ (r : ℕ) (e : Fin r ≃ V), isCartanE r (Matrix.of fun i j => C (e i) (e j))) := by
  let G := dynkinGraph C hsym0
  have hineq := star_arm_ineq hdiag hle hsym0 hpos hp hq hs ha1inj ha2inj ha3inj
    ha1ne ha2ne ha3ne hda12 hda13 hda23 ((ha1c ⟨0, by omega⟩).mpr rfl)
    ((ha2c ⟨0, by omega⟩).mpr rfl) ((ha3c ⟨0, by omega⟩).mpr rfl) ha1adj ha2adj ha3adj
  have hp1 : p = 1 := by
    by_contra hpne
    have hp2 : 2 ≤ p := by omega
    have h1 : (p + 1) * (s + 1) ≤ (q + 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (p + 1) * (q + 1) ≤ (q + 1) * (s + 1) := by
      calc (p + 1) * (q + 1) ≤ (q + 1) * (q + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (q + 1) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 3 * ((q + 1) * (s + 1)) ≤ (p + 1) * (q + 1) * (s + 1) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    omega
  subst hp1
  have hqs_cases : q = 1 ∨ (q = 2 ∧ (s = 2 ∨ s = 3 ∨ s = 4)) := by
    have hltZ : ((q : ℤ) - 1) * ((s : ℤ) - 1) < 4 := by
      have hineqZ : ((1 + 1 : ℤ)) * ((q : ℤ) + 1) * ((s : ℤ) + 1) <
          ((q : ℤ) + 1) * ((s : ℤ) + 1) + (1 + 1) * ((s : ℤ) + 1) + (1 + 1) * ((q : ℤ) + 1) := by
        exact_mod_cast hineq
      nlinarith
    by_cases hq1 : q = 1
    · exact Or.inl hq1
    · have hq2 : (2 : ℤ) ≤ (q : ℤ) := by omega
      have hqsZ : (q : ℤ) ≤ (s : ℤ) := by omega
      have hq_le2 : (q : ℤ) ≤ 2 := by nlinarith
      have hq_eq : q = 2 := by omega
      have hs_le4 : (s : ℤ) ≤ 4 := by nlinarith
      right; exact ⟨hq_eq, by omega⟩
  have harm_adj_iff : ∀ {L : ℕ} (a : Fin L → V) (hinj : Function.Injective a)
      (hadj : ∀ i : ℕ, (hi : i + 1 < L) → G.Adj (a ⟨i, by omega⟩) (a ⟨i + 1, hi⟩))
      (i j : Fin L), G.Adj (a i) (a j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro L a hinj hadj i j
    constructor
    · intro h
      have hne : i.val ≠ j.val := fun h' => G.loopless.irrefl _ (by rwa [Fin.ext h'] at h)
      by_contra hnot
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact path_no_chord hacyc a hinj hadj (show i.val + 2 ≤ j.val by omega) j.2 h
      · exact path_no_chord hacyc a hinj hadj (show j.val + 2 ≤ i.val by omega) i.2 h.symm
    · rintro (h1 | h2)
      · have : j = ⟨i.val + 1, by omega⟩ := Fin.ext h1.symm; rw [this]; exact hadj i.val (by omega)
      · have : i = ⟨j.val + 1, by omega⟩ := Fin.ext h2.symm; rw [this]; exact (hadj j.val (by omega)).symm
  have hno_cross12 : ∀ i j, ¬G.Adj (a₁ i) (a₂ j) := fun i j h => by
    rcases ha1cl i (a₂ j) h with hc | ⟨k, hk⟩
    · exact ha2ne j hc
    · exact hda12 k j hk
  have hno_cross13 : ∀ i j, ¬G.Adj (a₁ i) (a₃ j) := fun i j h => by
    rcases ha1cl i (a₃ j) h with hc | ⟨k, hk⟩
    · exact ha3ne j hc
    · exact hda13 k j hk
  have hno_cross23 : ∀ i j, ¬G.Adj (a₂ i) (a₃ j) := fun i j h => by
    rcases ha2cl i (a₃ j) h with hc | ⟨k, hk⟩
    · exact ha3ne j hc
    · exact hda23 k j hk
  rcases hqs_cases with rfl | ⟨rfl, hs_cases⟩
  · -- Type D_r with r = s + 3 ≥ 4
    left
    let r := s + 3
    let f : Fin r → V := fun i =>
      if h1 : i.val < s then a₃ ⟨s - 1 - i.val, by omega⟩
      else if h2 : i.val = s then c
      else if h3 : i.val = s + 1 then a₁ ⟨0, by omega⟩
      else a₂ ⟨0, by omega⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      have hilt := i.2; have hjlt := j.2
      dsimp [f] at hij
      split_ifs at hij with hi1 hj1 hj2 hj3 hi2 hj1 hj2 hj3 hi3 hj1 hj2 hj3
      all_goals
        first
        | exact Fin.ext (by omega)
        | (have := congrArg Fin.val (ha3inj hij); dsimp at this; exact Fin.ext (by omega))
        | exact absurd hij (ha3ne _)
        | exact absurd hij.symm (ha3ne _)
        | exact absurd hij (ha1ne _)
        | exact absurd hij.symm (ha1ne _)
        | exact absurd hij (ha2ne _)
        | exact absurd hij.symm (ha2ne _)
        | exact absurd hij (hda13 _ _).symm
        | exact absurd hij (hda13 _ _)
        | exact absurd hij (hda23 _ _).symm
        | exact absurd hij (hda23 _ _)
        | exact absurd hij (hda12 _ _)
        | exact absurd hij (hda12 _ _).symm
    have hfsurj : Function.Surjective f := by
      intro w
      rcases hacov w with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨⟨s, by dsimp [r]; omega⟩, by simp [f]⟩
      · have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.2; omega)
        refine ⟨⟨s + 1, by dsimp [r]; omega⟩, ?_⟩
        simp only [f, show ¬(s + 1 < s) by omega, show ¬(s + 1 = s) by omega, ↓reduceDIte, ht0]
      · have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.2; omega)
        refine ⟨⟨s + 2, by dsimp [r]; omega⟩, ?_⟩
        simp only [f, show ¬(s + 2 < s) by omega, show ¬(s + 2 = s) by omega, show ¬(s + 2 = s + 1) by omega, ↓reduceDIte, ht0]
      · refine ⟨⟨s - 1 - t.val, by have := t.2; dsimp [r]; omega⟩, ?_⟩
        simp only [f, show s - 1 - t.val < s by have := t.2; omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by have := t.2; dsimp; omega)
    let e : Fin r ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    refine ⟨r, e, by dsimp [r]; omega, fun i j => ?_⟩
    have hilt := i.2; have hjlt := j.2
    change C (f i) (f j) = _
    rw [hC_of_adj]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (hfinj.ne hij)]
      have hadj_iff : G.Adj (f i) (f j) ↔
          (i.val + 1 = j.val ∧ j.val + 1 < r) ∨
          (j.val + 1 = i.val ∧ i.val + 1 < r) ∨
          (i.val + 3 = r ∧ j.val + 1 = r) ∨
          (j.val + 3 = r ∧ i.val + 1 = r) := by
        dsimp [f]
        split_ifs with hi1 hj1 hj2 hj3 hi2 hj1 hj2 hj3 hi3 hj1 hj2 hj3
        · rw [harm_adj_iff a₃ ha3inj ha3adj]; dsimp [r]; omega
        · rw [SimpleGraph.adj_comm, ha3c]; dsimp [r]; omega
        · simp only [show ¬G.Adj (a₃ _) (a₁ _) from fun h => hno_cross13 _ _ h.symm, false_iff]; dsimp [r]; omega
        · simp only [show ¬G.Adj (a₃ _) (a₂ _) from fun h => hno_cross23 _ _ h.symm, false_iff]; dsimp [r]; omega
        · rw [ha3c]; dsimp [r]; omega
        · simp only [G.loopless.irrefl c, false_iff]; dsimp [r]; omega
        · rw [ha1c]; dsimp [r]; omega
        · rw [ha2c]; dsimp [r]; omega
        · simp only [hno_cross13, false_iff]; dsimp [r]; omega
        · rw [SimpleGraph.adj_comm, ha1c]; dsimp [r]; omega
        · simp only [G.loopless.irrefl _, false_iff]; dsimp [r]; omega
        · simp only [hno_cross12, false_iff]; dsimp [r]; omega
        · simp only [hno_cross23, false_iff]; dsimp [r]; omega
        · rw [SimpleGraph.adj_comm, ha2c]; dsimp [r]; omega
        · simp only [show ¬G.Adj (a₂ _) (a₁ _) from fun h => hno_cross12 _ _ h.symm, false_iff]; dsimp [r]; omega
        · simp only [G.loopless.irrefl _, false_iff]; dsimp [r]; omega
      change (if G.Adj (f i) (f j) then (-1 : ℤ) else 0) = _
      simp only [hadj_iff]
  · -- Type E_r with r = s + 4 ∈ {6, 7, 8}
    right
    let r := s + 4
    let f : Fin r → V := fun i =>
      if h0 : i.val = 0 then a₁ ⟨0, by omega⟩
      else if h1 : i.val = 1 then a₂ ⟨1, by omega⟩
      else if h2 : i.val = 2 then a₂ ⟨0, by omega⟩
      else if h3 : i.val = 3 then c
      else a₃ ⟨i.val - 4, by omega⟩
    have hfinj : Function.Injective f := by
      intro i j hij
      have hilt := i.2; have hjlt := j.2
      dsimp [f] at hij
      split_ifs at hij with hi0 hj0 hj1 hj2 hj3 hi1 hj0 hj1 hj2 hj3 hi2 hj0 hj1 hj2 hj3 hi3 hj0 hj1 hj2 hj3
      all_goals
        first
        | exact Fin.ext (by omega)
        | (have := congrArg Fin.val (ha2inj hij); dsimp at this; omega)
        | (have := congrArg Fin.val (ha3inj hij); dsimp at this; exact Fin.ext (by omega))
        | exact absurd hij (ha1ne _)
        | exact absurd hij.symm (ha1ne _)
        | exact absurd hij (ha2ne _)
        | exact absurd hij.symm (ha2ne _)
        | exact absurd hij (ha3ne _)
        | exact absurd hij.symm (ha3ne _)
        | exact absurd hij (hda12 _ _)
        | exact absurd hij (hda12 _ _).symm
        | exact absurd hij (hda13 _ _)
        | exact absurd hij (hda13 _ _).symm
        | exact absurd hij (hda23 _ _)
        | exact absurd hij (hda23 _ _).symm
    have hfsurj : Function.Surjective f := by
      intro w
      rcases hacov w with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
      · refine ⟨⟨3, by dsimp [r]; omega⟩, ?_⟩
        simp only [f, show ¬((3 : ℕ) = 0) by omega, show ¬((3 : ℕ) = 1) by omega,
          show ¬((3 : ℕ) = 2) by omega, ↓reduceDIte]
      · have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by have := t.2; omega)
        refine ⟨⟨0, by dsimp [r]; omega⟩, ?_⟩
        simp only [f, ↓reduceDIte, ht0]
      · have htlt := t.2
        by_cases ht0 : t.val = 0
        · have ht0' : t = ⟨0, by omega⟩ := Fin.ext ht0
          refine ⟨⟨2, by dsimp [r]; omega⟩, ?_⟩
          simp only [f, show ¬((2 : ℕ) = 0) by omega, show ¬((2 : ℕ) = 1) by omega, ↓reduceDIte, ht0']
        · have ht1 : t = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          refine ⟨⟨1, by dsimp [r]; omega⟩, ?_⟩
          simp only [f, show ¬((1 : ℕ) = 0) by omega, ↓reduceDIte, ht1]
      · refine ⟨⟨t.val + 4, by have := t.2; dsimp [r]; omega⟩, ?_⟩
        simp only [f, show ¬(t.val + 4 = 0) by omega, show ¬(t.val + 4 = 1) by omega,
          show ¬(t.val + 4 = 2) by omega, show ¬(t.val + 4 = 3) by omega, ↓reduceDIte]
        rfl
    let e : Fin r ≃ V := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    refine ⟨r, e, by rcases hs_cases with rfl | rfl | rfl <;> dsimp [r] <;> omega, fun i j => ?_⟩
    have hilt := i.2; have hjlt := j.2
    change C (f i) (f j) = _
    rw [hC_of_adj]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, if_neg (hfinj.ne hij)]
      have hadj_iff : G.Adj (f i) (f j) ↔
          (i.val = 0 ∧ j.val = 3) ∨ (j.val = 0 ∧ i.val = 3) ∨
          (1 ≤ i.val ∧ i.val + 1 = j.val) ∨ (1 ≤ j.val ∧ j.val + 1 = i.val) := by
        dsimp [f]
        split_ifs with hi0 hj0 hj1 hj2 hj3 hi1 hj0 hj1 hj2 hj3 hi2 hj0 hj1 hj2 hj3 hi3 hj0 hj1 hj2 hj3
        · simp only [G.loopless.irrefl _, false_iff]; omega
        · simp only [hno_cross12, false_iff]; omega
        · simp only [hno_cross12, false_iff]; omega
        · rw [SimpleGraph.adj_comm, ha1c]; dsimp; omega
        · simp only [hno_cross13, false_iff]; omega
        · simp only [show ¬G.Adj (a₂ _) (a₁ _) from fun h => hno_cross12 _ _ h.symm, false_iff]; omega
        · simp only [G.loopless.irrefl _, false_iff]; omega
        · rw [harm_adj_iff a₂ ha2inj ha2adj]; dsimp; omega
        · rw [SimpleGraph.adj_comm, ha2c]; dsimp; omega
        · simp only [hno_cross23, false_iff]; omega
        · simp only [show ¬G.Adj (a₂ _) (a₁ _) from fun h => hno_cross12 _ _ h.symm, false_iff]; omega
        · rw [harm_adj_iff a₂ ha2inj ha2adj]; dsimp; omega
        · simp only [G.loopless.irrefl _, false_iff]; omega
        · rw [SimpleGraph.adj_comm, ha2c]; dsimp; omega
        · simp only [hno_cross23, false_iff]; omega
        · rw [ha1c]; dsimp; omega
        · rw [ha2c]; dsimp; omega
        · rw [ha2c]; dsimp; omega
        · simp only [G.loopless.irrefl c, false_iff]; omega
        · rw [ha3c]; dsimp; omega
        · simp only [show ¬G.Adj (a₃ _) (a₁ _) from fun h => hno_cross13 _ _ h.symm, false_iff]; omega
        · simp only [show ¬G.Adj (a₃ _) (a₂ _) from fun h => hno_cross23 _ _ h.symm, false_iff]; omega
        · simp only [show ¬G.Adj (a₃ _) (a₂ _) from fun h => hno_cross23 _ _ h.symm, false_iff]; omega
        · rw [SimpleGraph.adj_comm, ha3c]; dsimp; omega
        · rw [harm_adj_iff a₃ ha3inj ha3adj]; dsimp; omega
      change (if G.Adj (f i) (f j) then (-1 : ℤ) else 0) = _
      simp only [hadj_iff]

/-- Main Dynkin diagram classification theorem for finite connected crystallographic Cartan matrices. -/
private theorem classify_cartanMatrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {C : Matrix V V ℤ}
    (hdiag : ∀ i, C i i = 2)
    (hle : ∀ i j, i ≠ j → C i j ≤ 0)
    (hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0)
    (hpos : ∃ d : V → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef)
    (hconn : (dynkinGraph C hsym0).Connected) :
    (∃ (r : ℕ) (e : Fin r ≃ V), isCartanA r (Matrix.of fun i j => C (e i) (e j))) ∨
    (∃ (r : ℕ) (e : Fin r ≃ V), isCartanB r (Matrix.of fun i j => C (e i) (e j))) ∨
    (∃ (r : ℕ) (e : Fin r ≃ V), isCartanB r (Matrix.of fun i j => C (e j) (e i))) ∨
    (∃ (r : ℕ) (e : Fin r ≃ V), isCartanD r (Matrix.of fun i j => C (e i) (e j))) ∨
    (∃ (e : Fin 2 ≃ V), isCartanG2 (Matrix.of fun i j => C (e i) (e j))) ∨
    (∃ (e : Fin 4 ≃ V), isCartanF4 (Matrix.of fun i j => C (e i) (e j))) ∨
    (∃ (r : ℕ) (e : Fin r ≃ V), isCartanE r (Matrix.of fun i j => C (e i) (e j))) := by
  classical
  let G := dynkinGraph C hsym0
  have hacyc : G.IsAcyclic := dynkinGraph_isAcyclic hdiag hle hsym0 hpos
  -- Case 1: there is a triple edge (weight 3) -> G_2!
  by_cases h3 : ∃ u v : V, edgeWeight C u v = 3
  · obtain ⟨u, v, huv3⟩ := h3
    right; right; right; right; left
    exact triple_edge_classify hdiag hle hsym0 hpos hconn huv3
  push Not at h3
  have hw_le2 : ∀ u v : V, edgeWeight C u v ≤ 2 := fun u v => by
    have := edgeWeight_le_three hdiag hle hpos u v
    have := h3 u v
    omega
  -- Case 2: there is a vertex of degree 3 -> 3-arm spider with all single edges -> D_r or E_6/E_7/E_8!
  by_cases hdeg3 : ∃ c : V, G.degree c = 3
  · obtain ⟨c, hc3⟩ := hdeg3
    have hall_wt1 : ∀ u v : V, G.Adj u v → edgeWeight C u v = 1 := fun u v huv => by
      have hpos_w : 1 ≤ edgeWeight C u v := (edgeWeight_pos_iff hle hsym0 u v).mpr huv
      have hle2 := hw_le2 u v
      have hne2 : edgeWeight C u v ≠ 2 := fun h2 =>
        no_deg_three_and_double_edge hdiag hle hsym0 hpos hconn hc3 h2
      omega
    have hC_of_adj : ∀ u v : V, C u v = if u = v then 2 else if G.Adj u v then -1 else 0 := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp [hdiag]
      · rw [if_neg huv]
        by_cases hadj : G.Adj u v
        · rw [if_pos hadj]
          exact ((cartan_entries_of_weight hle hsym0 huv).2.1 (hall_wt1 u v hadj)).1
        · rw [if_neg hadj]
          exact (cartan_entries_of_weight hle hsym0 huv).1 (edgeWeight_eq_zero_of_not_adj hle hsym0 hadj)
    have hdeg2_other : ∀ v : V, v ≠ c → G.degree v ≤ 2 := fun v hvc => by
      have hle3 : G.degree v ≤ 3 := degree_le_three hdiag hle hsym0 hpos v
      have hne3 : G.degree v ≠ 3 := fun hv3 => hvc (at_most_one_deg_three hdiag hle hsym0 hpos hconn hv3 hc3)
      omega
    have hNc_card : (G.neighborFinset c).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hc3
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hNc_eq⟩ := Finset.card_eq_three.mp hNc_card
    have hu1c : G.Adj c u₁ := (SimpleGraph.mem_neighborFinset G c u₁).mp (hNc_eq ▸ by simp)
    have hu2c : G.Adj c u₂ := (SimpleGraph.mem_neighborFinset G c u₂).mp (hNc_eq ▸ by simp)
    have hu3c : G.Adj c u₃ := (SimpleGraph.mem_neighborFinset G c u₃).mp (hNc_eq ▸ by simp)
    obtain ⟨L₁, hL₁, g₁, h1inj, h10, h1ne, h1adj, h1cl, h1ciff⟩ := exists_maximal_arm hacyc hu1c hdeg2_other
    obtain ⟨L₂, hL₂, g₂, h2inj, h20, h2ne, h2adj, h2cl, h2ciff⟩ := exists_maximal_arm hacyc hu2c hdeg2_other
    obtain ⟨L₃, hL₃, g₃, h3inj, h30, h3ne, h3adj, h3cl, h3ciff⟩ := exists_maximal_arm hacyc hu3c hdeg2_other
    have hd12 : ∀ a b, g₁ a ≠ g₂ b := arms_disjoint hacyc hL₁ hL₂ h1inj h2inj h1ne h2ne
      (h10.symm ▸ hu1c) (h20.symm ▸ hu2c) (by rw [h10, h20]; exact h12) h1adj h2adj
    have hd13 : ∀ a b, g₁ a ≠ g₃ b := arms_disjoint hacyc hL₁ hL₃ h1inj h3inj h1ne h3ne
      (h10.symm ▸ hu1c) (h30.symm ▸ hu3c) (by rw [h10, h30]; exact h13) h1adj h3adj
    have hd23 : ∀ a b, g₂ a ≠ g₃ b := arms_disjoint hacyc hL₂ hL₃ h2inj h3inj h2ne h3ne
      (h20.symm ▸ hu2c) (h30.symm ▸ hu3c) (by rw [h20, h30]; exact h23) h2adj h3adj
    have hcov : ∀ w : V, w = c ∨ w ∈ Set.range g₁ ∨ w ∈ Set.range g₂ ∨ w ∈ Set.range g₃ := by
      refine eq_univ_of_adj_closed hconn
        {w | w = c ∨ w ∈ Set.range g₁ ∨ w ∈ Set.range g₂ ∨ w ∈ Set.range g₃} (Or.inl rfl) ?_
      intro x hx y hxy
      rcases hx with hxc | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [hxc] at hxy
        have hyN : y ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c y).mpr hxy
        rw [hNc_eq] at hyN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyN
        rcases hyN with rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨⟨0, by omega⟩, h10⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨0, by omega⟩, h20⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, h30⟩))
      · rcases h1cl t y hxy with rfl | hy1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hy1)
      · rcases h2cl t y hxy with rfl | hy2
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hy2))
      · rcases h3cl t y hxy with rfl | hy3
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hy3))
    have hDE : (∃ (r : ℕ) (e : Fin r ≃ V), isCartanD r (Matrix.of fun i j => C (e i) (e j))) ∨
               (∃ (r : ℕ) (e : Fin r ≃ V), isCartanE r (Matrix.of fun i j => C (e i) (e j))) := by
      rcases le_total L₁ L₂ with h12le | h21le
      · rcases le_total L₂ L₃ with h23le | h32le
        · exact spider_classify hdiag hle hsym0 hpos hacyc hC_of_adj hL₁ hL₂ hL₃ h12le h23le g₁ g₂ g₃
            h1inj h2inj h3inj h1ne h2ne h3ne hd12 hd13 hd23 h1ciff h2ciff h3ciff h1adj h2adj h3adj h1cl h2cl h3cl hcov
        · rcases le_total L₁ L₃ with h13le | h31le
          · exact spider_classify hdiag hle hsym0 hpos hacyc hC_of_adj hL₁ hL₃ hL₂ h13le h32le g₁ g₃ g₂
              h1inj h3inj h2inj h1ne h3ne h2ne hd13 hd12 (fun a b => (hd23 b a).symm) h1ciff h3ciff h2ciff
              h1adj h3adj h2adj h1cl h3cl h2cl (fun w => by rcases hcov w with h | h | h | h <;> tauto)
          · exact spider_classify hdiag hle hsym0 hpos hacyc hC_of_adj hL₃ hL₁ hL₂ h31le h12le g₃ g₁ g₂
              h3inj h1inj h2inj h3ne h1ne h2ne (fun a b => (hd13 b a).symm) (fun a b => (hd23 b a).symm) hd12
              h3ciff h1ciff h2ciff h3adj h1adj h2adj h3cl h1cl h2cl
              (fun w => by rcases hcov w with h | h | h | h <;> tauto)
      · rcases le_total L₁ L₃ with h13le | h31le
        · exact spider_classify hdiag hle hsym0 hpos hacyc hC_of_adj hL₂ hL₁ hL₃ h21le h13le g₂ g₁ g₃
            h2inj h1inj h3inj h2ne h1ne h3ne (fun a b => (hd12 b a).symm) hd23 hd13 h2ciff h1ciff h3ciff
            h2adj h1adj h3adj h2cl h1cl h3cl (fun w => by rcases hcov w with h | h | h | h <;> tauto)
        · rcases le_total L₂ L₃ with h23le | h32le
          · exact spider_classify hdiag hle hsym0 hpos hacyc hC_of_adj hL₂ hL₃ hL₁ h23le h31le g₂ g₃ g₁
              h2inj h3inj h1inj h2ne h3ne h1ne hd23 (fun a b => (hd12 b a).symm) (fun a b => (hd13 b a).symm)
              h2ciff h3ciff h1ciff h2adj h3adj h1adj h2cl h3cl h1cl
              (fun w => by rcases hcov w with h | h | h | h <;> tauto)
          · exact spider_classify hdiag hle hsym0 hpos hacyc hC_of_adj hL₃ hL₂ hL₁ h32le h21le g₃ g₂ g₁
              h3inj h2inj h1inj h3ne h2ne h1ne (fun a b => (hd23 b a).symm) (fun a b => (hd13 b a).symm)
              (fun a b => (hd12 b a).symm) h3ciff h2ciff h1ciff h3adj h2adj h1adj h3cl h2cl h1cl
              (fun w => by rcases hcov w with h | h | h | h <;> tauto)
    rcases hDE with hD | hE
    · right; right; right; left; exact hD
    · right; right; right; right; right; right; exact hE
  -- Case 3: max degree ≤ 2 -> path e : Fin r ≃ V!
  push Not at hdeg3
  have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v => by
    have hle3 : G.degree v ≤ 3 := degree_le_three hdiag hle hsym0 hpos v
    have hne3 : G.degree v ≠ 3 := hdeg3 v
    omega
  obtain ⟨r, e, hadj⟩ := tree_path_equiv hconn hacyc hdeg2
  -- Subcase 3a: no double edge -> Type A_r!
  by_cases h2 : ∃ u v : V, edgeWeight C u v = 2
  swap
  · push Not at h2
    left
    refine ⟨r, e, fun i j => ?_⟩
    dsimp [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    · rw [if_neg hij]
      by_cases hstep : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · rw [if_pos hstep]
        have hpos_w : 1 ≤ edgeWeight C (e i) (e j) :=
          (edgeWeight_pos_iff hle hsym0 _ _).mpr ((hadj i j).mpr hstep)
        have hle2 := hw_le2 (e i) (e j)
        have hne2 := h2 (e i) (e j)
        exact ((cartan_entries_of_weight hle hsym0 (e.injective.ne hij)).2.1 (by omega)).1
      · rw [if_neg hstep]
        have hnotadj : ¬G.Adj (e i) (e j) := mt (hadj i j).mp hstep
        exact (cartan_entries_of_weight hle hsym0 (e.injective.ne hij)).1
          (edgeWeight_eq_zero_of_not_adj hle hsym0 hnotadj)
  -- Subcase 3b: unique double edge on the path -> B_r, C_r (= B_rᵀ), or F_4!
  obtain ⟨u, v, huv2⟩ := h2
  have huv_adj : G.Adj u v := (edgeWeight_pos_iff hle hsym0 u v).mp (by omega)
  let iu := e.symm u
  let iv := e.symm v
  have hstep_uv : iu.val + 1 = iv.val ∨ iv.val + 1 = iu.val := by
    have := (hadj iu iv).mp (by simpa [iu, iv] using huv_adj)
    exact this
  have hex_p : ∃ p : ℕ, ∃ hp : p + 1 < r, edgeWeight C (e ⟨p, by omega⟩) (e ⟨p + 1, hp⟩) = 2 := by
    rcases hstep_uv with h | h
    · refine ⟨iu.val, by have := iv.2; omega, ?_⟩
      have h1 : e ⟨iu.val, by omega⟩ = u := by simp [iu]
      have h2' : e ⟨iu.val + 1, by have := iv.2; omega⟩ = v := by
        have : (⟨iu.val + 1, by have := iv.2; omega⟩ : Fin r) = iv := Fin.ext h
        rw [this]; simp [iv]
      rw [h1, h2']; exact huv2
    · refine ⟨iv.val, by have := iu.2; omega, ?_⟩
      have h1 : e ⟨iv.val, by omega⟩ = v := by simp [iv]
      have h2' : e ⟨iv.val + 1, by have := iu.2; omega⟩ = u := by
        have : (⟨iv.val + 1, by have := iu.2; omega⟩ : Fin r) = iu := Fin.ext h
        rw [this]; simp [iu]
      rw [h1, h2', edgeWeight_symm]; exact huv2
  obtain ⟨p, hp, hp2⟩ := hex_p
  -- Helper: check path with double edge at (q, q+1) gives all other adjacent edges weight 1
  have hother_wt1 : ∀ (e' : Fin r ≃ V) (q : ℕ) (hq : q + 1 < r),
      (∀ i j : Fin r, G.Adj (e' i) (e' j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      edgeWeight C (e' ⟨q, by omega⟩) (e' ⟨q + 1, hq⟩) = 2 →
      ∀ i j : Fin r, i ≠ j →
        (i.val = q ∧ j.val = q + 1) ∨ (i.val = q + 1 ∧ j.val = q) ∨
        C (e' i) (e' j) = (if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0) := by
    intro e' q hq hadj' hq2 i j hij
    by_cases hpair : (i.val = q ∧ j.val = q + 1) ∨ (i.val = q + 1 ∧ j.val = q)
    · rcases hpair with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · right; right
      by_cases hstep : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · rw [if_pos hstep]
        have hpos_w : 1 ≤ edgeWeight C (e' i) (e' j) :=
          (edgeWeight_pos_iff hle hsym0 _ _).mpr ((hadj' i j).mpr hstep)
        have hle2 := hw_le2 (e' i) (e' j)
        have hne2 : edgeWeight C (e' i) (e' j) ≠ 2 := by
          intro hew2
          have hset := at_most_one_double_edge hdiag hle hsym0 hpos hconn hew2 hq2
          have hi_in : e' i ∈ ({e' ⟨q, by omega⟩, e' ⟨q + 1, hq⟩} : Finset V) :=
            hset ▸ Finset.mem_insert_self _ _
          have hj_in : e' j ∈ ({e' ⟨q, by omega⟩, e' ⟨q + 1, hq⟩} : Finset V) :=
            hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in hj_in
          have hne_ij : i.val ≠ j.val := fun h => hij (Fin.ext h)
          rcases hi_in with hi1 | hi2 <;> rcases hj_in with hj1 | hj2
          · have a1 := congrArg Fin.val (e'.injective hi1)
            have a2 := congrArg Fin.val (e'.injective hj1)
            dsimp at a1 a2; omega
          · have a1 := congrArg Fin.val (e'.injective hi1)
            have a2 := congrArg Fin.val (e'.injective hj2)
            dsimp at a1 a2; exact hpair (Or.inl ⟨a1, a2⟩)
          · have a1 := congrArg Fin.val (e'.injective hi2)
            have a2 := congrArg Fin.val (e'.injective hj1)
            dsimp at a1 a2; exact hpair (Or.inr ⟨a1, a2⟩)
          · have a1 := congrArg Fin.val (e'.injective hi2)
            have a2 := congrArg Fin.val (e'.injective hj2)
            dsimp at a1 a2; omega
        exact ((cartan_entries_of_weight hle hsym0 (e'.injective.ne hij)).2.1 (by omega)).1
      · rw [if_neg hstep]
        have hnotadj : ¬G.Adj (e' i) (e' j) := mt (hadj' i j).mp hstep
        exact (cartan_entries_of_weight hle hsym0 (e'.injective.ne hij)).1
          (edgeWeight_eq_zero_of_not_adj hle hsym0 hnotadj)
  -- Helper: path with double edge at (r - 2, r - 1) gives B_r or B_rᵀ!
  have hB_or_C : ∀ (e' : Fin r ≃ V), 2 ≤ r →
      (∀ i j : Fin r, G.Adj (e' i) (e' j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      edgeWeight C (e' ⟨r - 2, by omega⟩) (e' ⟨r - 1, by omega⟩) = 2 →
      (∃ (e'' : Fin r ≃ V), isCartanB r (Matrix.of fun i j => C (e'' i) (e'' j))) ∨
      (∃ (e'' : Fin r ≃ V), isCartanB r (Matrix.of fun i j => C (e'' j) (e'' i))) := by
    intro e' hr2 hadj' hend2
    have hr1 : r - 1 < r := by omega
    have hr2' : r - 2 < r := by omega
    have hne : e' ⟨r - 2, hr2'⟩ ≠ e' ⟨r - 1, hr1⟩ :=
      e'.injective.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    have hend2' : edgeWeight C (e' ⟨r - 2, hr2'⟩) (e' ⟨r - 2 + 1, by omega⟩) = 2 := by
      have hidx : (⟨r - 2 + 1, by omega⟩ : Fin r) = ⟨r - 1, hr1⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; exact hend2
    rcases (cartan_entries_of_weight hle hsym0 hne).2.2.1 hend2 with ⟨h12, h21⟩ | ⟨h12, h21⟩
    · -- C(r-2, r-1) = -1, C(r-1, r-2) = -2 -> Cᵀ is B_r!
      right
      refine ⟨e', hr2, fun i j => ?_⟩
      change C (e' j) (e' i) = _
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · rw [if_neg hij]
        rcases hother_wt1 e' (r - 2) (by omega) hadj' hend2' j i (Ne.symm hij) with ⟨hj, hi⟩ | ⟨hj, hi⟩ | hother
        · have hji : ¬(i.val = r - 2 ∧ j.val = r - 1) := by omega
          rw [if_neg hji, if_pos (Or.inr (by omega))]
          have hej : j = ⟨r - 2, hr2'⟩ := Fin.ext hj
          have hei : i = ⟨r - 1, hr1⟩ := Fin.ext (by dsimp; omega)
          rw [hej, hei]; exact h12
        · rw [if_pos ⟨by omega, by omega⟩]
          have hei : i = ⟨r - 2, hr2'⟩ := Fin.ext hi
          have hej : j = ⟨r - 1, hr1⟩ := Fin.ext (by dsimp; omega)
          rw [hei, hej]; exact h21
        · have hnot : ¬(i.val = r - 2 ∧ j.val = r - 1) := by
            rintro ⟨hi, hj⟩
            have hej : j = ⟨r - 1, hr1⟩ := Fin.ext hj
            have hei : i = ⟨r - 2, hr2'⟩ := Fin.ext hi
            rw [hej, hei] at hother
            simp only [show r - 1 + 1 = r - 2 ∨ r - 2 + 1 = r - 1 from Or.inr (by omega), ↓reduceIte] at hother
            omega
          rw [if_neg hnot]
          simpa [or_comm] using hother
    · -- C(r-2, r-1) = -2, C(r-1, r-2) = -1 -> C is B_r!
      left
      refine ⟨e', hr2, fun i j => ?_⟩
      change C (e' i) (e' j) = _
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · rw [if_neg hij]
        rcases hother_wt1 e' (r - 2) (by omega) hadj' hend2' i j hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ | hother
        · rw [if_pos ⟨hi, by omega⟩]
          have hei : i = ⟨r - 2, hr2'⟩ := Fin.ext hi
          have hej : j = ⟨r - 1, hr1⟩ := Fin.ext (by dsimp; omega)
          rw [hei, hej]; exact h12
        · have hnot : ¬(i.val = r - 2 ∧ j.val = r - 1) := by omega
          rw [if_neg hnot, if_pos (Or.inr (by omega))]
          have hei : i = ⟨r - 1, hr1⟩ := Fin.ext (by dsimp; omega)
          have hej : j = ⟨r - 2, hr2'⟩ := Fin.ext hj
          rw [hei, hej]; exact h21
        · have hnot : ¬(i.val = r - 2 ∧ j.val = r - 1) := by
            rintro ⟨hi, hj⟩
            have hei : i = ⟨r - 2, hr2'⟩ := Fin.ext hi
            have hej : j = ⟨r - 1, hr1⟩ := Fin.ext hj
            rw [hei, hej] at hother
            simp only [show r - 2 + 1 = r - 1 ∨ r - 1 + 1 = r - 2 from Or.inl (by omega), ↓reduceIte] at hother
            omega
          rw [if_neg hnot]; exact hother
  -- Reversal equivalence on Fin r
  let revEquiv : Fin r ≃ Fin r :=
    { toFun := fun i => ⟨r - 1 - i.val, by omega⟩
      invFun := fun i => ⟨r - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by have := i.2; dsimp; omega)
      right_inv := fun i => Fin.ext (by have := i.2; dsimp; omega) }
  have hrev_adj : ∀ i j : Fin r, G.Adj ((revEquiv.trans e) i) ((revEquiv.trans e) j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro i j
    have hilt := i.2; have hjlt := j.2
    change G.Adj (e ⟨r - 1 - i.val, by omega⟩) (e ⟨r - 1 - j.val, by omega⟩) ↔ _
    rw [hadj]
    dsimp
    omega
  rcases path_double_edge_positions hdiag hle hsym0 hpos e hadj hp hp2 with rfl | hpr | ⟨rfl, rfl⟩
  · -- p = 0: reverse e puts double edge at (r - 2, r - 1)!
    have hend2 : edgeWeight C ((revEquiv.trans e) ⟨r - 2, by omega⟩) ((revEquiv.trans e) ⟨r - 1, by omega⟩) = 2 := by
      simp only [Equiv.trans_apply, revEquiv, Equiv.coe_fn_mk]
      have h1 : (⟨r - 1 - (r - 2), by omega⟩ : Fin r) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2' : (⟨r - 1 - (r - 1), by omega⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2', edgeWeight_symm]; exact hp2
    rcases hB_or_C (revEquiv.trans e) (by omega) hrev_adj hend2 with ⟨e'', hB⟩ | ⟨e'', hC⟩
    · right; left; exact ⟨r, e'', hB⟩
    · right; right; left; exact ⟨r, e'', hC⟩
  · -- p + 2 = r: double edge is already at (r - 2, r - 1)!
    have hend2 : edgeWeight C (e ⟨r - 2, by omega⟩) (e ⟨r - 1, by omega⟩) = 2 := by
      have h1 : (⟨r - 2, by omega⟩ : Fin r) = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2' : (⟨r - 1, by omega⟩ : Fin r) = ⟨p + 1, hp⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2']; exact hp2
    rcases hB_or_C e (by omega) hadj hend2 with ⟨e'', hB⟩ | ⟨e'', hC⟩
    · right; left; exact ⟨r, e'', hB⟩
    · right; right; left; exact ⟨r, e'', hC⟩
  · -- r = 4, p = 1: Type F_4! (Orient so C(1, 2) = -2 by reversing if C(1, 2) = -1!)
    right; right; right; right; right; left
    have hF4_mk : ∀ (e' : Fin 4 ≃ V),
        (∀ i j : Fin 4, G.Adj (e' i) (e' j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
        C (e' 1) (e' 2) = -2 → C (e' 2) (e' 1) = -1 →
        ∃ e'' : Fin 4 ≃ V, isCartanF4 (Matrix.of fun i j => C (e'' i) (e'' j)) := by
      intro e' hadj' h12 h21
      have h12_w : edgeWeight C (e' ⟨1, by omega⟩) (e' ⟨2, by omega⟩) = 2 := by
        have hne : e' 1 ≠ e' 2 := e'.injective.ne (by decide)
        change edgeWeight C (e' 1) (e' 2) = 2
        simp [edgeWeight, hne, h12, h21]
      refine ⟨e', fun i j => ?_⟩
      dsimp [Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · rw [if_neg hij]
        rcases hother_wt1 e' 1 (by omega) hadj' h12_w i j hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ | hother
        · rw [if_pos ⟨hi, hj⟩]
          have hei : i = 1 := Fin.ext hi
          have hej : j = 2 := Fin.ext hj
          rw [hei, hej]; exact h12
        · have hnot : ¬(i.val = 1 ∧ j.val = 2) := by omega
          rw [if_neg hnot, if_pos (Or.inr (by omega))]
          have hei : i = 2 := Fin.ext hi
          have hej : j = 1 := Fin.ext hj
          rw [hei, hej]; exact h21
        · have hnot : ¬(i.val = 1 ∧ j.val = 2) := by
            rintro ⟨hi, hj⟩
            have hei : i = 1 := Fin.ext hi
            have hej : j = 2 := Fin.ext hj
            rw [hei, hej] at hother
            simp at hother
            omega
          rw [if_neg hnot]; exact hother
    have hne12 : e 1 ≠ e 2 := e.injective.ne (by decide)
    rcases (cartan_entries_of_weight hle hsym0 hne12).2.2.1 hp2 with ⟨h12, h21⟩ | ⟨h12, h21⟩
    · exact hF4_mk (revEquiv.trans e) hrev_adj (by simpa [revEquiv] using h21) (by simpa [revEquiv] using h12)
    · exact hF4_mk e hadj h12 h21

end SolverF.H4.Dynkin

namespace SolverF.H4.RootCount

open SolverF.H4.Dynkin (isCartanA isCartanB isCartanD isCartanG2 isCartanF4 isCartanE)

section GenericModel

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

/-- Embedding of rational vectors into complex vectors. -/
private def toC {d : ℕ} : (Fin d → ℚ) ↪ (Fin d → ℂ) where
  toFun v t := (v t : ℂ)
  inj' u v h := by
    ext t
    have ht : (u t : ℂ) = (v t : ℂ) := congrFun h t
    exact_mod_cast ht

@[simp]
private lemma toC_apply {d : ℕ} (v : Fin d → ℚ) (t : Fin d) : toC v t = (v t : ℂ) := rfl

private lemma toC_neg {d : ℕ} (v : Fin d → ℚ) : toC (-v) = -toC v := by
  ext t; simp

private lemma toC_sub_smul {d : ℕ} (v w : Fin d → ℚ) (c : ℚ) :
    toC (v - c • w) = toC v - (c : ℂ) • toC w := by
  ext t; simp

/-- Inductive closure of simple roots under negation and simple reflections. -/
private inductive InOrbit {r d : ℕ} (α : Fin r → (Fin d → ℚ))
    (α' : Fin r → Fin d → ℚ) : (Fin d → ℚ) → Prop
  | base (i : Fin r) : InOrbit α α' (α i)
  | neg {v : Fin d → ℚ} : InOrbit α α' v → InOrbit α α' (-v)
  | refl (j : Fin r) {v : Fin d → ℚ} : InOrbit α α' v →
      InOrbit α α' (v - (∑ t : Fin d, α' j t * v t) • α j)

private lemma linearIndependent_toC_of_left_inv {r d : ℕ}
    (α : Fin r → (Fin d → ℚ)) (L : Fin r → Fin d → ℚ)
    (hL : ∀ i j : Fin r, ∑ t : Fin d, L i t * α j t = if i = j then 1 else 0) :
    LinearIndependent ℂ (fun i : Fin r => toC (α i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : ∑ t : Fin d, (L i t : ℂ) * (∑ j : Fin r, c j • toC (α j)) t = 0 := by
    rw [hc]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toC_apply] at hsum
  have hswap : ∑ t : Fin d, (L i t : ℂ) * ∑ j : Fin r, c j * (α j t : ℂ) =
      ∑ j : Fin r, c j * ∑ t : Fin d, (L i t : ℂ) * (α j t : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hswap] at hsum
  have hkron : ∀ j : Fin r, ∑ t : Fin d, (L i t : ℂ) * (α j t : ℂ) = if i = j then 1 else 0 := by
    intro j
    have hq := hL i j
    have hcast : ((∑ t : Fin d, L i t * α j t : ℚ) : ℂ) =
        ((if i = j then (1 : ℚ) else 0 : ℚ) : ℂ) := congrArg Rat.cast hq
    simpa [apply_ite] using hcast
  simp_rw [hkron] at hsum
  simpa using hsum

/-- Generic root-counting transfer theorem. -/
private lemma rootCard_bounds_of_model {r d : ℕ}
    (b : P.Base) (e : Fin r ≃ b.support)
    (α : Fin r → (Fin d → ℚ))
    (α' : Fin r → Fin d → ℚ)
    (L : Fin r → Fin d → ℚ)
    (hL : ∀ i j : Fin r, ∑ t : Fin d, L i t * α j t = if i = j then 1 else 0)
    (hpair : ∀ i j : Fin r, ∑ t : Fin d, α' j t * α i t = (b.cartanMatrix (e i) (e j) : ℚ))
    (S : Finset (Fin d → ℚ))
    (hS_base : ∀ i : Fin r, α i ∈ S)
    (hS_neg : ∀ v ∈ S, -v ∈ S)
    (hS_refl : ∀ j : Fin r, ∀ v ∈ S, v - (∑ t : Fin d, α' j t * v t) • α j ∈ S) :
    Fintype.card ι ≤ S.card ∧
    ((∀ v ∈ S, InOrbit α α' v) → Fintype.card ι = S.card) := by
  classical
  let φ : M →ₗ[ℂ] (Fin d → ℂ) :=
    b.toWeightBasis.constr ℂ (fun s : b.support => toC (α (e.symm s)))
  have hφ_root : ∀ i : Fin r, φ (P.root (e i)) = toC (α i) := by
    intro i
    have hb : b.toWeightBasis (e i) = P.root (e i) := by simp
    rw [← hb, Module.Basis.constr_basis]
    simp
  have hφ_inj : Function.Injective φ := by
    have hli : LinearIndependent ℂ (fun s : b.support => toC (α (e.symm s))) :=
      (linearIndependent_toC_of_left_inv α L hL).comp e.symm e.symm.injective
    rw [injective_iff_map_eq_zero]
    intro m hm
    rw [← b.toWeightBasis.sum_repr m] at hm ⊢
    rw [map_sum] at hm
    have hm' : ∑ s : b.support, b.toWeightBasis.repr m s • toC (α (e.symm s)) = 0 := by
      simpa only [φ, map_smul, Module.Basis.constr_basis] using hm
    have h0 := Fintype.linearIndependent_iff.mp hli (fun s => b.toWeightBasis.repr m s) hm'
    simp [h0]
  let sC (j : Fin r) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun v => v - (∑ t : Fin d, (α' j t : ℂ) * v t) • toC (α j)
      map_add' := fun u v => by
        ext t
        simp [mul_add, Finset.sum_add_distrib, add_mul]
        ring
      map_smul' := fun c v => by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.sub_apply]
        have : ∑ x : Fin d, (α' j x : ℂ) * (c * v x) =
            c * ∑ x : Fin d, (α' j x : ℂ) * v x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [this]
        ring }
  have hsC_toC : ∀ (j : Fin r) (v : Fin d → ℚ),
      sC j (toC v) = toC (v - (∑ t : Fin d, α' j t * v t) • α j) := by
    intro j v
    ext t
    simp [sC]
  have hφ_refl : ∀ (j : Fin r) (m : M), φ (P.reflection (e j) m) = sC j (φ m) := by
    intro j
    suffices hlin : φ ∘ₗ (P.reflection (e j)).toLinearMap = sC j ∘ₗ φ by
      intro m
      exact LinearMap.congr_fun hlin m
    apply b.toWeightBasis.ext
    intro s
    obtain ⟨i, rfl⟩ := e.surjective s
    have hb : b.toWeightBasis (e i) = P.root (e i) := by simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hb]
    rw [P.reflection_apply_root, map_sub, map_smul, hφ_root i, hφ_root j, hsC_toC]
    have hp : P.pairing (e i) (e j) = ((b.cartanMatrix (e i) (e j) : ℚ) : ℂ) := by
      have h1 := b.algebraMap_cartanMatrixIn_apply ℤ (e i) (e j)
      simpa using h1.symm
    rw [hp, ← hpair i j, toC_sub_smul]
  have hmem_S : ∀ k : ι, ∃ v ∈ S, φ (P.root k) = toC v := by
    intro k
    refine b.induction_reflect (p := fun k => ∃ v ∈ S, φ (P.root k) = toC v) k ?_ ?_ ?_
    · rintro l ⟨v, hvS, hvl⟩
      refine ⟨-v, hS_neg v hvS, ?_⟩
      rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, hvl, toC_neg]
    · intro l hl
      let s : b.support := ⟨l, hl⟩
      obtain ⟨i, hi⟩ := e.surjective s
      have hl_eq : (e i : ι) = l := congrArg Subtype.val hi
      refine ⟨α i, hS_base i, ?_⟩
      rw [← hl_eq, hφ_root i]
    · rintro l m ⟨v, hvS, hvl⟩ hm
      let s : b.support := ⟨m, hm⟩
      obtain ⟨j, hj⟩ := e.surjective s
      have hm_eq : (e j : ι) = m := congrArg Subtype.val hj
      refine ⟨v - (∑ t : Fin d, α' j t * v t) • α j, hS_refl j v hvS, ?_⟩
      rw [P.root_reflectionPerm, ← hm_eq, hφ_refl j, hvl, hsC_toC]
  have hcard_le : Fintype.card ι ≤ S.card := by
    have hinj : Function.Injective (fun k : ι => φ (P.root k)) := hφ_inj.comp P.root.injective
    have hsub : Finset.univ.image (fun k : ι => φ (P.root k)) ⊆ S.map toC := by
      intro w hw
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨v, hvS, hvk⟩ := hmem_S k
      rw [hvk]
      exact Finset.mem_map.mpr ⟨v, hvS, rfl⟩
    calc Fintype.card ι = (Finset.univ.image (fun k : ι => φ (P.root k))).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ (S.map toC).card := Finset.card_le_card hsub
      _ = S.card := Finset.card_map toC
  refine ⟨hcard_le, fun horbit => le_antisymm hcard_le ?_⟩
  have horb_img : ∀ v : Fin d → ℚ, InOrbit α α' v → ∃ k : ι, φ (P.root k) = toC v := by
    intro v hv
    induction hv with
    | base i => exact ⟨(e i : ι), hφ_root i⟩
    | neg _ ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨P.reflectionPerm k k, ?_⟩
      rw [P.root_reflectionPerm, P.reflection_apply_self, map_neg, hk, toC_neg]
    | refl j _ ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨P.reflectionPerm (e j) k, ?_⟩
      rw [P.root_reflectionPerm, hφ_refl j, hk, hsC_toC]
  have hsub2 : S.map toC ⊆ Finset.univ.image (fun k : ι => φ (P.root k)) := by
    intro w hw
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_map.mp hw
    obtain ⟨k, hk⟩ := horb_img v (horbit v hvS)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
  have hinj : Function.Injective (fun k : ι => φ (P.root k)) := hφ_inj.comp P.root.injective
  calc S.card = (S.map toC).card := (Finset.card_map toC).symm
    _ ≤ (Finset.univ.image (fun k : ι => φ (P.root k))).card := Finset.card_le_card hsub2
    _ = Fintype.card ι := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

/-! #### Helper: standard basis vectors and adjacent-swap reflections -/

private def stdVec {d : ℕ} (a : Fin d) : Fin d → ℚ :=
  fun t => if t = a then 1 else 0

private lemma stdVec_comp_swap {d : ℕ} (a b c : Fin d) :
    stdVec c ∘ Equiv.swap a b = stdVec (Equiv.swap a b c) := by
  ext t
  simp only [Function.comp_apply, stdVec, Equiv.swap_apply_eq_iff]

private lemma swap_reflect_eq {d : ℕ} (a b : Fin d) (hab : a ≠ b) (v : Fin d → ℚ) :
    v - (v a - v b) • (stdVec a - stdVec b) = v ∘ Equiv.swap a b := by
  ext t
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdVec, Function.comp_apply]
  by_cases hta : t = a
  · subst hta; simp [hab, Equiv.swap_apply_left]
  · by_cases htb : t = b
    · subst htb; simp [hab.symm, Equiv.swap_apply_right]
    · simp [hta, htb, Equiv.swap_apply_of_ne_of_ne hta htb]

private lemma dot_stdVec_sub {d : ℕ} (a b : Fin d) (v : Fin d → ℚ) :
    ∑ t : Fin d, (stdVec a - stdVec b) t * v t = v a - v b := by
  simp only [Pi.sub_apply, stdVec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma dot_stdVec_add {d : ℕ} (a b : Fin d) (v : Fin d → ℚ) :
    ∑ t : Fin d, (stdVec a + stdVec b) t * v t = v a + v b := by
  simp only [Pi.add_apply, stdVec, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma dot_stdVec {d : ℕ} (a : Fin d) (v : Fin d → ℚ) :
    ∑ t : Fin d, stdVec a t * v t = v a := by
  simp only [stdVec, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma dot_stdVec_sub_sub {d : ℕ} (a b c e : Fin d) :
    ∑ t : Fin d, (stdVec a - stdVec b) t * (stdVec c - stdVec e) t =
      (if a.val = c.val then (1 : ℚ) else 0) - (if a.val = e.val then 1 else 0) -
      (if b.val = c.val then 1 else 0) + (if b.val = e.val then 1 else 0) := by
  rw [dot_stdVec_sub]
  simp only [Pi.sub_apply, stdVec, Fin.ext_iff]
  ring

private lemma dot_stdVec_sub_add {d : ℕ} (a b c e : Fin d) :
    ∑ t : Fin d, (stdVec a - stdVec b) t * (stdVec c + stdVec e) t =
      (if a.val = c.val then (1 : ℚ) else 0) + (if a.val = e.val then 1 else 0) -
      (if b.val = c.val then 1 else 0) - (if b.val = e.val then 1 else 0) := by
  rw [dot_stdVec_sub]
  simp only [Pi.add_apply, stdVec, Fin.ext_iff]
  ring

private lemma dot_stdVec_add_sub {d : ℕ} (a b c e : Fin d) :
    ∑ t : Fin d, (stdVec a + stdVec b) t * (stdVec c - stdVec e) t =
      (if a.val = c.val then (1 : ℚ) else 0) - (if a.val = e.val then 1 else 0) +
      (if b.val = c.val then 1 else 0) - (if b.val = e.val then 1 else 0) := by
  rw [dot_stdVec_add]
  simp only [Pi.sub_apply, stdVec, Fin.ext_iff]
  ring

/-- Swapping `a` and `b` via adjacent swaps on a signed pair `s₁ • e_a + s₂ • e_b` (`a ≠ b`). -/
private lemma inOrbit_swap_adj {r d : ℕ} {α α' : Fin r → (Fin d → ℚ)}
    (j : Fin r) (a b : Fin d) (hab : a ≠ b)
    (hα : α j = stdVec a - stdVec b) (hα' : α' j = stdVec a - stdVec b)
    {v : Fin d → ℚ} (hv : InOrbit α α' v) :
    InOrbit α α' (v ∘ Equiv.swap a b) := by
  have hstep := InOrbit.refl j hv
  rw [hα', dot_stdVec_sub, hα, swap_reflect_eq a b hab] at hstep
  exact hstep

private def signedPairs (d : ℕ) : Finset (Fin d → ℚ) :=
  ((Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val) ×ˢ
    (({(-1 : ℚ), 1} : Finset ℚ) ×ˢ ({(-1 : ℚ), 1} : Finset ℚ))).image
      (fun q => q.2.1 • stdVec q.1.1 + q.2.2 • stdVec q.1.2)

private lemma mem_signedPairs_iff {d : ℕ} (v : Fin d → ℚ) :
    v ∈ signedPairs d ↔
      ∃ (a b : Fin d) (s₁ s₂ : ℚ), a.val < b.val ∧ (s₁ = -1 ∨ s₁ = 1) ∧ (s₂ = -1 ∨ s₂ = 1) ∧
        v = s₁ • stdVec a + s₂ • stdVec b := by
  simp only [signedPairs, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  constructor
  · rintro ⟨a, b, s₁, s₂, ⟨hab, hs₁, hs₂⟩, rfl⟩
    exact ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩
  · rintro ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩
    exact ⟨a, b, s₁, s₂, ⟨hab, hs₁, hs₂⟩, rfl⟩

private lemma card_signedPairs (d : ℕ) : (signedPairs d).card = 2 * d * (d - 1) := by
  classical
  let dom := (Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val) ×ˢ
    (({(-1 : ℚ), 1} : Finset ℚ) ×ˢ ({(-1 : ℚ), 1} : Finset ℚ))
  let f : (Fin d × Fin d) × (ℚ × ℚ) → (Fin d → ℚ) :=
    fun q => q.2.1 • stdVec q.1.1 + q.2.2 • stdVec q.1.2
  have hinj : Set.InjOn f (dom : Set _) := by
    rintro ⟨⟨a₁, b₁⟩, ⟨s₁, t₁⟩⟩ h1 ⟨⟨a₂, b₂⟩, ⟨s₂, t₂⟩⟩ h2 heq
    simp only [dom, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    obtain ⟨hab₁, hs₁, ht₁⟩ := h1
    obtain ⟨hab₂, hs₂, ht₂⟩ := h2
    have hne₁ : a₁ ≠ b₁ := fun h => by subst h; omega
    have hne₂ : a₂ ≠ b₂ := fun h => by subst h; omega
    have hs₁_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
    have ht₁_ne : t₁ ≠ 0 := by rcases ht₁ with rfl | rfl <;> norm_num
    have hmem : ∀ c : Fin d, f ((a₁, b₁), (s₁, t₁)) c ≠ 0 ↔ c = a₁ ∨ c = b₁ := by
      intro c
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdVec]
      by_cases hca : c = a₁
      · subst hca; simp [hne₁, hs₁_ne]
      · by_cases hcb : c = b₁
        · subst hcb; simp [hne₁.symm, ht₁_ne]
        · simp [hca, hcb]
    have hmem2 : ∀ c : Fin d, f ((a₂, b₂), (s₂, t₂)) c ≠ 0 ↔ c = a₂ ∨ c = b₂ := by
      intro c
      have hs₂_ne : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
      have ht₂_ne : t₂ ≠ 0 := by rcases ht₂ with rfl | rfl <;> norm_num
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdVec]
      by_cases hca : c = a₂
      · subst hca; simp [hne₂, hs₂_ne]
      · by_cases hcb : c = b₂
        · subst hcb; simp [hne₂.symm, ht₂_ne]
        · simp [hca, hcb]
    have ha1_in : a₁ = a₂ ∨ a₁ = b₂ := (hmem2 a₁).mp (heq ▸ (hmem a₁).mpr (Or.inl rfl))
    have hb1_in : b₁ = a₂ ∨ b₁ = b₂ := (hmem2 b₁).mp (heq ▸ (hmem b₁).mpr (Or.inr rfl))
    have ha_eq : a₁ = a₂ := by
      rcases ha1_in with rfl | rfl
      · rfl
      · rcases hb1_in with rfl | rfl <;> omega
    have hb_eq : b₁ = b₂ := by
      rcases hb1_in with h | rfl
      · subst ha_eq; subst h; omega
      · rfl
    subst ha_eq; subst hb_eq
    have hfa := congrFun heq a₁
    have hfb := congrFun heq b₁
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdVec, ↓reduceIte,
      if_neg hne₁, if_neg hne₁.symm, mul_one, mul_zero, add_zero, zero_add] at hfa hfb
    subst hfa; subst hfb; rfl
  change (dom.image f).card = 2 * d * (d - 1)
  rw [Finset.card_image_of_injOn hinj]
  simp only [dom, Finset.card_product]
  have h2 : ({(-1 : ℚ), 1} : Finset ℚ).card = 2 := by decide
  rw [h2]
  -- Count {(a, b) : Fin d × Fin d | a.val < b.val} = d * (d - 1) / 2
  have hlt : 2 * (Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val).card =
      d * (d - 1) := by
    let ltSet := Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val
    let gtSet := Finset.univ.filter fun p : Fin d × Fin d => p.2.val < p.1.val
    let eqSet := Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2
    have hgt_eq : gtSet.card = ltSet.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; exact ⟨(p.2, p.1), by simpa [gtSet, ltSet] using hp, rfl⟩
    have heq_card : eqSet.card = d := by
      have h : eqSet = Finset.univ.image (fun a : Fin d => (a, a)) := by
        ext ⟨a, b⟩; simp [eqSet, eq_comm]
      rw [h, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hdisj1 : Disjoint ltSet gtSet := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
    have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, ltSet, gtSet, eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h <;> (rw [hp2] at h; omega)
    have hunion : ltSet ∪ gtSet ∪ eqSet = Finset.univ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, ltSet, gtSet, eqSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy a.val b.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Fin.ext h)
      · exact Or.inl (Or.inr h)
    have htot : ltSet.card + gtSet.card + eqSet.card = d * d := by
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
        hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hd_sub : d * d = d * (d - 1) + d := by
      cases d with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    change 2 * ltSet.card = d * (d - 1)
    omega
  have hmul : (Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val).card * (2 * 2) =
      2 * (2 * (Finset.univ.filter fun p : Fin d × Fin d => p.1.val < p.2.val).card) := by ring
  rw [hmul, hlt]
  ring

private lemma signedPairs_comp_swap {d : ℕ} (a b : Fin d) {v : Fin d → ℚ}
    (hv : v ∈ signedPairs d) : v ∘ Equiv.swap a b ∈ signedPairs d := by
  rw [mem_signedPairs_iff] at hv ⊢
  obtain ⟨u, w, s₁, s₂, huw, hs₁, hs₂, rfl⟩ := hv
  let sw := Equiv.swap a b
  have hne : sw u ≠ sw w := sw.injective.ne (fun h => by subst h; omega)
  have hcomp : (s₁ • stdVec u + s₂ • stdVec w) ∘ sw = s₁ • stdVec (sw u) + s₂ • stdVec (sw w) := by
    ext t
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdVec,
      Equiv.swap_apply_eq_iff, sw]
  rw [hcomp]
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · exact ⟨sw u, sw w, s₁, s₂, hlt, hs₁, hs₂, rfl⟩
  · exact ⟨sw w, sw u, s₂, s₁, hgt, hs₂, hs₁, add_comm _ _⟩

/-! #### Model 1: Type A_r (`Fintype.card ι = r * (r + 1)`) -/

private theorem card_roots_typeA {r : ℕ}
    (b : P.Base) (e : Fin r ≃ b.support)
    (hA : isCartanA r (Matrix.of fun i j => b.cartanMatrix (e i) (e j))) :
    Fintype.card ι = r * (r + 1) := by
  classical
  let α : Fin r → (Fin (r + 1) → ℚ) := fun i =>
    stdVec ⟨i.val, by omega⟩ - stdVec ⟨i.val + 1, by omega⟩
  let α' : Fin r → Fin (r + 1) → ℚ := α
  let L : Fin r → Fin (r + 1) → ℚ := fun i t => if t.val ≤ i.val then 1 else 0
  have hL : ∀ i j : Fin r, ∑ t : Fin (r + 1), L i t * α j t = if i = j then 1 else 0 := by
    intro i j
    have hsum : ∑ t : Fin (r + 1), L i t * α j t =
        L i ⟨j.val, by omega⟩ - L i ⟨j.val + 1, by omega⟩ := by
      simp only [α, Pi.sub_apply, stdVec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    dsimp [L]
    by_cases hij : i = j
    · subst hij
      rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, sub_zero]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [if_neg hij]
      split_ifs <;> first | omega | norm_num
  have hpair : ∀ i j : Fin r, ∑ t : Fin (r + 1), α' j t * α i t = (b.cartanMatrix (e i) (e j) : ℚ) := by
    intro i j
    have hilt := i.2
    have hjlt := j.2
    have hM := hA i j
    dsimp [Matrix.of_apply] at hM
    rw [hM]
    have hα'j : α' j = stdVec ⟨j.val, by omega⟩ - stdVec ⟨j.val + 1, by omega⟩ := rfl
    have hαi : α i = stdVec ⟨i.val, by omega⟩ - stdVec ⟨i.val + 1, by omega⟩ := rfl
    rw [hα'j, hαi, dot_stdVec_sub_sub]
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  let pairs : Finset (Fin (r + 1) × Fin (r + 1)) := Finset.univ.filter fun p => p.1 ≠ p.2
  let mkRoot : Fin (r + 1) × Fin (r + 1) → (Fin (r + 1) → ℚ) := fun p => stdVec p.1 - stdVec p.2
  let S : Finset (Fin (r + 1) → ℚ) := pairs.image mkRoot
  have hmk_inj : Set.InjOn mkRoot (pairs : Set (Fin (r + 1) × Fin (r + 1))) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    have hab₁ : a₁ ≠ b₁ := (Finset.mem_filter.mp h1).2
    have ha : a₁ = a₂ := by
      have h := congrFun heq a₁
      simp only [mkRoot, Pi.sub_apply, stdVec, ↓reduceIte, if_neg hab₁] at h
      by_contra hne
      rw [if_neg hne] at h
      split_ifs at h <;> norm_num at h
    have hb : b₁ = b₂ := by
      have h := congrFun heq b₁
      simp only [mkRoot, Pi.sub_apply, stdVec, ↓reduceIte, if_neg hab₁.symm] at h
      by_contra hne
      rw [if_neg hne] at h
      split_ifs at h <;> norm_num at h
    exact Prod.ext ha hb
  have hS_card : S.card = r * (r + 1) := by
    rw [Finset.card_image_of_injOn hmk_inj]
    let diag : Finset (Fin (r + 1) × Fin (r + 1)) := Finset.univ.filter fun p => p.1 = p.2
    have hdisj : Disjoint pairs diag := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hunion : pairs ∪ diag = Finset.univ := by
      ext p; simp only [pairs, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact ne_or_eq p.1 p.2
    have h1 : pairs.card + diag.card = (r + 1) * (r + 1) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    have hdiag : diag.card = r + 1 := by
      have heq : diag = Finset.univ.image (fun a : Fin (r + 1) => (a, a)) := by
        ext ⟨a, b⟩; simp [diag, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    nlinarith
  have hrefl_eq : ∀ (j : Fin r) (a b : Fin (r + 1)),
      (stdVec a - stdVec b) - (∑ t : Fin (r + 1), α' j t * (stdVec a - stdVec b) t) • α j =
        stdVec (Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ a) -
        stdVec (Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ b) := by
    intro j a b
    have hne : (⟨j.val, by omega⟩ : Fin (r + 1)) ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hαj : α j = stdVec ⟨j.val, by omega⟩ - stdVec ⟨j.val + 1, by omega⟩ := rfl
    have hα'j : α' j = stdVec ⟨j.val, by omega⟩ - stdVec ⟨j.val + 1, by omega⟩ := rfl
    rw [hα'j, dot_stdVec_sub, hαj, swap_reflect_eq _ _ hne]
    ext t
    simp only [Function.comp_apply, Pi.sub_apply, stdVec, Equiv.swap_apply_eq_iff]
  have hS_base : ∀ i : Fin r, α i ∈ S := by
    intro i
    refine Finset.mem_image.mpr ⟨(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  have hS_neg : ∀ v ∈ S, -v ∈ S := by
    intro v hv
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2.symm⟩, ?_⟩
    simp [mkRoot]
  have hS_refl : ∀ j : Fin r, ∀ v ∈ S, v - (∑ t : Fin (r + 1), α' j t * v t) • α j ∈ S := by
    intro j v hv
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
    have hne : a ≠ b := (Finset.mem_filter.mp hab).2
    rw [hrefl_eq j a b]
    let sw := Equiv.swap (⟨j.val, by omega⟩ : Fin (r + 1)) ⟨j.val + 1, by omega⟩
    refine Finset.mem_image.mpr ⟨(sw a, sw b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, sw.injective.ne hne⟩, rfl⟩
  have horbit_lt : ∀ (d_gap : ℕ) (a b : Fin (r + 1)), a.val < b.val → b.val - a.val = d_gap →
      InOrbit α α' (stdVec a - stdVec b) := by
    intro d_gap
    induction d_gap with
    | zero => intro a b hlt h0; omega
    | succ g ih =>
      intro a b hlt hgap
      have hblt := b.2
      by_cases hg : g = 0
      · have hba : b.val = a.val + 1 := by omega
        have ha_lt : a.val < r := by omega
        have heq : stdVec a - stdVec b = α ⟨a.val, ha_lt⟩ := by
          dsimp [α]
          congr 1
          exact congrArg stdVec (Fin.ext hba)
        rw [heq]
        exact InOrbit.base ⟨a.val, ha_lt⟩
      · have hb1 : a.val < b.val - 1 := by omega
        let b' : Fin (r + 1) := ⟨b.val - 1, by omega⟩
        have hprev : InOrbit α α' (stdVec a - stdVec b') := ih a b' hb1 (by dsimp [b']; omega)
        let j : Fin r := ⟨b.val - 1, by omega⟩
        have hjlt := j.2
        have hstep := InOrbit.refl j hprev
        rw [hrefl_eq j a b'] at hstep
        have hsw_a : Equiv.swap (⟨j.val, by omega⟩ : Fin (r + 1)) ⟨j.val + 1, by omega⟩ a = a := by
          apply Equiv.swap_apply_of_ne_of_ne <;> (intro h; have := congrArg Fin.val h; dsimp [j] at this; omega)
        have hsw_b' : Equiv.swap (⟨j.val, by omega⟩ : Fin (r + 1)) ⟨j.val + 1, by omega⟩ b' = b := by
          have hb'eq : b' = ⟨j.val, by omega⟩ := rfl
          have hbeq : b = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hb'eq, Equiv.swap_apply_left, ← hbeq]
        rwa [hsw_a, hsw_b'] at hstep
  have horbit : ∀ v ∈ S, InOrbit α α' v := by
    intro v hv
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
    have hne : a ≠ b := (Finset.mem_filter.mp hab).2
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact horbit_lt (b.val - a.val) a b hlt rfl
    · have h := InOrbit.neg (horbit_lt (a.val - b.val) b a hgt rfl)
      simpa [mkRoot] using h
  rw [← hS_card]
  exact (rootCard_bounds_of_model b e α α' L hL hpair S hS_base hS_neg hS_refl).2 horbit

/-! #### Model 2: Type B_r (`2 ≤ r`, `Fintype.card ι = 2 * r ^ 2`) -/

private theorem card_roots_typeB {r : ℕ}
    (b : P.Base) (e : Fin r ≃ b.support)
    (hB : isCartanB r (Matrix.of fun i j => b.cartanMatrix (e i) (e j))) :
    Fintype.card ι = 2 * r ^ 2 := by
  classical
  obtain ⟨hr2, hBmat⟩ := hB
  let α : Fin r → (Fin r → ℚ) := fun i =>
    if h : i.val + 1 < r then stdVec i - stdVec ⟨i.val + 1, h⟩ else stdVec ⟨r - 1, by omega⟩
  let α' : Fin r → Fin r → ℚ := fun j =>
    if h : j.val + 1 < r then stdVec j - stdVec ⟨j.val + 1, h⟩ else (2 : ℚ) • stdVec ⟨r - 1, by omega⟩
  let L : Fin r → Fin r → ℚ := fun i t => if t.val ≤ i.val then 1 else 0
  have hL : ∀ i j : Fin r, ∑ t : Fin r, L i t * α j t = if i = j then 1 else 0 := by
    intro i j
    have hilt := i.2
    have hjlt := j.2
    by_cases hj : j.val + 1 < r
    · have hαj : α j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := dif_pos hj
      rw [hαj]
      have hsum : ∑ t : Fin r, L i t * (stdVec j - stdVec ⟨j.val + 1, hj⟩) t =
          L i j - L i ⟨j.val + 1, hj⟩ := by
        simp only [Pi.sub_apply, stdVec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      dsimp [L]
      by_cases hij : i = j
      · subst hij; rw [if_pos le_rfl, if_neg (by omega), if_pos rfl, sub_zero]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [if_neg hij]; split_ifs <;> first | omega | norm_num
    · have hαj : α j = stdVec ⟨r - 1, by omega⟩ := dif_neg hj
      rw [hαj]
      have hsum : ∑ t : Fin r, L i t * stdVec ⟨r - 1, by omega⟩ t = L i ⟨r - 1, by omega⟩ := by
        simp only [stdVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      dsimp [L]
      have hj_eq : j.val = r - 1 := by omega
      by_cases hij : i = j
      · subst hij; rw [if_pos (by omega), if_pos rfl]
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rw [if_neg (by omega), if_neg hij]
  have hpair : ∀ i j : Fin r, ∑ t : Fin r, α' j t * α i t = (b.cartanMatrix (e i) (e j) : ℚ) := by
    intro i j
    have hilt := i.2
    have hjlt := j.2
    have hM := hBmat i j
    dsimp [Matrix.of_apply] at hM
    rw [hM]
    by_cases hj : j.val + 1 < r <;> by_cases hi : i.val + 1 < r
    · have hα'j : α' j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := by dsimp [α']; rw [dif_pos hj]
      have hαi : α i = stdVec i - stdVec ⟨i.val + 1, hi⟩ := by dsimp [α]; rw [dif_pos hi]
      rw [hα'j, hαi, dot_stdVec_sub_sub]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have hα'j : α' j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := by dsimp [α']; rw [dif_pos hj]
      have hαi : α i = stdVec ⟨r - 1, by omega⟩ := by dsimp [α]; rw [dif_neg hi]
      rw [hα'j, hαi, dot_stdVec_sub]
      simp only [stdVec, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have hα'j : α' j = (2 : ℚ) • stdVec ⟨r - 1, by omega⟩ := by dsimp [α']; rw [dif_neg hj]
      have hαi : α i = stdVec i - stdVec ⟨i.val + 1, hi⟩ := by dsimp [α]; rw [dif_pos hi]
      rw [hα'j, hαi]
      have hsum : ∑ t : Fin r, ((2 : ℚ) • stdVec ⟨r - 1, by omega⟩) t *
          (stdVec i - stdVec ⟨i.val + 1, hi⟩) t =
          2 * ((if r - 1 = i.val then (1 : ℚ) else 0) - (if r - 1 = i.val + 1 then 1 else 0)) := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [dot_stdVec]
        simp only [Pi.sub_apply, stdVec, Fin.ext_iff]
      rw [hsum]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have hα'j : α' j = (2 : ℚ) • stdVec ⟨r - 1, by omega⟩ := by dsimp [α']; rw [dif_neg hj]
      have hαi : α i = stdVec ⟨r - 1, by omega⟩ := by dsimp [α]; rw [dif_neg hi]
      rw [hα'j, hαi]
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rw [if_pos rfl]
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [dot_stdVec]
      simp only [stdVec, ↓reduceIte, mul_one]
      norm_num
  -- S = short ∪ signedPairs r
  let shortSet : Finset (Fin r → ℚ) :=
    (Finset.univ ×ˢ ({(-1 : ℚ), 1} : Finset ℚ)).image (fun p : Fin r × ℚ => p.2 • stdVec p.1)
  let S : Finset (Fin r → ℚ) := shortSet ∪ signedPairs r
  have hshort_card : shortSet.card = 2 * r := by
    let shortDom : Finset (Fin r × ℚ) := Finset.univ ×ˢ ({(-1 : ℚ), 1} : Finset ℚ)
    have hinj : Set.InjOn (fun p : Fin r × ℚ => p.2 • stdVec p.1) (shortDom : Set (Fin r × ℚ)) := by
      rintro ⟨a₁, s₁⟩ h1 ⟨a₂, s₂⟩ h2 heq
      simp only [shortDom, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hs₁ : s₁ ≠ 0 := by rcases h1 with rfl | rfl <;> norm_num
      have ha : a₁ = a₂ := by
        have h := congrFun heq a₁
        simp only [Pi.smul_apply, smul_eq_mul, stdVec, ↓reduceIte, mul_one] at h
        by_contra hne
        rw [if_neg hne, mul_zero] at h
        exact hs₁ h
      subst ha
      have hs := congrFun heq a₁
      simp only [Pi.smul_apply, smul_eq_mul, stdVec, ↓reduceIte, mul_one] at hs
      exact Prod.ext rfl hs
    change (shortDom.image (fun p : Fin r × ℚ => p.2 • stdVec p.1)).card = 2 * r
    rw [Finset.card_image_of_injOn hinj]
    simp only [shortDom, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h2 : ({(-1 : ℚ), 1} : Finset ℚ).card = 2 := by decide
    rw [h2, mul_comm]
  have hdisj : Disjoint shortSet (signedPairs r) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨⟨c, s⟩, hs, rfl⟩ := Finset.mem_image.mp hv1
    rw [mem_signedPairs_iff] at hv2
    obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, heq⟩ := hv2
    have hne : a ≠ b := fun h => by subst h; omega
    have hs₁0 : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
    have hs₂0 : s₂ ≠ 0 := by rcases hs₂ with rfl | rfl <;> norm_num
    have hfa := congrFun heq a
    have hfb := congrFun heq b
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec, ↓reduceIte,
      if_neg hne, if_neg hne.symm, mul_one, mul_zero, add_zero, zero_add] at hfa hfb
    by_cases hca : a = c
    · subst hca; rw [if_neg hne.symm, mul_zero] at hfb; exact hs₂0 hfb.symm
    · rw [if_neg hca, mul_zero] at hfa; exact hs₁0 hfa.symm
  have hS_card : S.card = 2 * r ^ 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hshort_card, card_signedPairs]
    have hr1 : 1 ≤ r := by omega
    zify [hr1]
    ring
  have hS_base : ∀ i : Fin r, α i ∈ S := by
    intro i
    dsimp [α]
    split_ifs with hi
    · refine Finset.mem_union_right _ ((mem_signedPairs_iff _).mpr ?_)
      refine ⟨i, ⟨i.val + 1, hi⟩, 1, -1, by simp, Or.inr rfl, Or.inl rfl, ?_⟩
      ext t; simp [sub_eq_add_neg]
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(⟨r - 1, by omega⟩, 1), by simp, ?_⟩)
      simp
  have hS_neg : ∀ v ∈ S, -v ∈ S := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨⟨c, s⟩, hs, rfl⟩ := Finset.mem_image.mp hv1
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hs
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(c, -s), ?_, by ext t; simp⟩)
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases hs with rfl | rfl <;> simp
    · rw [mem_signedPairs_iff] at hv2
      obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hv2
      refine Finset.mem_union_right _ ((mem_signedPairs_iff _).mpr ?_)
      refine ⟨a, b, -s₁, -s₂, hab, ?_, ?_, by ext t; simp; ring⟩
      · rcases hs₁ with rfl | rfl <;> simp
      · rcases hs₂ with rfl | rfl <;> simp
  have hS_refl : ∀ j : Fin r, ∀ v ∈ S, v - (∑ t : Fin r, α' j t * v t) • α j ∈ S := by
    intro j v hv
    by_cases hj : j.val + 1 < r
    · have hαj : α j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := dif_pos hj
      have hα'j : α' j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := dif_pos hj
      have hne : j ≠ ⟨j.val + 1, hj⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hαj, hα'j, dot_stdVec_sub, swap_reflect_eq _ _ hne]
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨⟨c, s⟩, hs, rfl⟩ := Finset.mem_image.mp hv1
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(Equiv.swap j ⟨j.val + 1, hj⟩ c, s), ?_, ?_⟩)
        · simpa using hs
        · ext t; simp [stdVec, Equiv.swap_apply_eq_iff]
      · exact Finset.mem_union_right _ (signedPairs_comp_swap _ _ hv2)
    · -- j = r - 1: negates coordinate r - 1
      have hαj : α j = stdVec ⟨r - 1, by omega⟩ := dif_neg hj
      have hα'j : α' j = (2 : ℚ) • stdVec ⟨r - 1, by omega⟩ := dif_neg hj
      have hstep : v - (∑ t : Fin r, α' j t * v t) • α j =
          fun t => if t = ⟨r - 1, by omega⟩ then -v t else v t := by
        rw [hαj, hα'j]
        have hdot : ∑ t : Fin r, ((2 : ℚ) • stdVec ⟨r - 1, by omega⟩) t * v t =
            2 * v ⟨r - 1, by omega⟩ := by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, dot_stdVec]
        rw [hdot]
        ext t
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdVec]
        split_ifs with ht
        · subst ht; ring
        · ring
      rw [hstep]
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨⟨c, s⟩, hs, rfl⟩ := Finset.mem_image.mp hv1
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hs
        refine Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(c, if c = ⟨r - 1, by omega⟩ then -s else s), ?_, ?_⟩)
        · simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          split_ifs <;> (rcases hs with rfl | rfl <;> simp)
        · ext t
          simp only [Pi.smul_apply, smul_eq_mul, stdVec]
          split_ifs <;> subst_vars <;> first | contradiction | ring
      · rw [mem_signedPairs_iff] at hv2
        obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hv2
        refine Finset.mem_union_right _ ((mem_signedPairs_iff _).mpr ?_)
        have ha_ne : a ≠ ⟨r - 1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        refine ⟨a, b, s₁, if b = ⟨r - 1, by omega⟩ then -s₂ else s₂, hab, hs₁, ?_, ?_⟩
        · split_ifs <;> (rcases hs₂ with rfl | rfl <;> simp)
        · ext t
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdVec]
          split_ifs <;> subst_vars <;> first | contradiction | ring
  -- Orbit check: every v ∈ S is in InOrbit α α'
  have hswap_orb : ∀ {v : Fin r → ℚ}, InOrbit α α' v →
      ∀ k : ℕ, (hk : k + 1 < r) →
        InOrbit α α' (v ∘ Equiv.swap (⟨k, by omega⟩ : Fin r) ⟨k + 1, hk⟩) := fun hv k hk =>
    inOrbit_swap_adj ⟨k, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (dif_pos hk) (dif_pos hk) hv
  have hshort_pos : ∀ (d_gap : ℕ) (a : Fin r), r - 1 - a.val = d_gap → InOrbit α α' (stdVec a) := by
    intro d_gap
    induction d_gap with
    | zero =>
      intro a ha
      have halt := a.2
      have ha_eq : a = ⟨r - 1, by omega⟩ := Fin.ext (show a.val = r - 1 by omega)
      rw [ha_eq]
      have hbase : α ⟨r - 1, by omega⟩ = stdVec ⟨r - 1, by omega⟩ := by
        dsimp [α]; rw [dif_neg (by omega)]
      rw [← hbase]
      exact InOrbit.base ⟨r - 1, by omega⟩
    | succ g ih =>
      intro a ha
      have halt := a.2
      let a' : Fin r := ⟨a.val + 1, by omega⟩
      have hprev : InOrbit α α' (stdVec a') := ih a' (by dsimp [a']; omega)
      have hstep := hswap_orb hprev a.val (by omega)
      rw [stdVec_comp_swap] at hstep
      have hsw : Equiv.swap (⟨a.val, by omega⟩ : Fin r) ⟨a.val + 1, by omega⟩ a' = a := by
        have : a' = ⟨a.val + 1, by omega⟩ := rfl
        rw [this, Equiv.swap_apply_right]
      rwa [hsw] at hstep
  have hdiff_orb : ∀ (d_gap : ℕ) (a b : Fin r), a.val < b.val → b.val - a.val = d_gap →
      InOrbit α α' (stdVec a - stdVec b) := by
    intro d_gap
    induction d_gap with
    | zero => intro a b hlt h0; omega
    | succ g ih =>
      intro a b hlt hgap
      have hblt := b.2
      by_cases hg : g = 0
      · have hba : b.val = a.val + 1 := by omega
        have halt : a.val + 1 < r := by omega
        have heq : stdVec a - stdVec b = α a := by
          dsimp [α]; rw [dif_pos halt]; congr 1; exact congrArg stdVec (Fin.ext hba)
        rw [heq]; exact InOrbit.base a
      · let p1 : Fin r := ⟨b.val - 1, by omega⟩
        let p2 : Fin r := ⟨b.val - 1 + 1, by omega⟩
        have hprev := ih a p1 (by dsimp [p1]; omega) (by dsimp [p1]; omega)
        have hstep := hswap_orb hprev (b.val - 1) (by omega)
        have hp2 : p2 = b := Fin.ext (by dsimp [p2]; omega)
        have heq : (stdVec a - stdVec p1) ∘ Equiv.swap p1 p2 = stdVec a - stdVec b := by
          ext t
          simp only [Function.comp_apply, Pi.sub_apply, stdVec, Equiv.swap_apply_eq_iff]
          have ha_fix : Equiv.swap p1 p2 a = a :=
            Equiv.swap_apply_of_ne_of_ne
              (by intro h; have := congrArg Fin.val h; dsimp [p1] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [p2] at this; omega)
          have hb_sw : Equiv.swap p1 p2 p1 = b := by rw [Equiv.swap_apply_left, hp2]
          rw [ha_fix, hb_sw]
        rwa [heq] at hstep
  have hsum_orb : ∀ (d_gap : ℕ) (a b : Fin r), a.val < b.val → r - 1 - b.val = d_gap →
      InOrbit α α' (stdVec a + stdVec b) := by
    intro d_gap
    induction d_gap with
    | zero =>
      intro a b hab hb
      have hblt := b.2
      have hbeq : b = ⟨r - 1, by omega⟩ := Fin.ext (show b.val = r - 1 by omega)
      have hbase := hdiff_orb (b.val - a.val) a b hab rfl
      have hstep := InOrbit.refl ⟨r - 1, by omega⟩ hbase
      have hαj : α ⟨r - 1, by omega⟩ = stdVec ⟨r - 1, by omega⟩ := by
        dsimp [α]; rw [dif_neg (by omega)]
      have hα'j : α' ⟨r - 1, by omega⟩ = (2 : ℚ) • stdVec ⟨r - 1, by omega⟩ := by
        dsimp [α']; rw [dif_neg (by omega)]
      rw [hαj, hα'j] at hstep
      have heq : (stdVec a - stdVec b) -
          (∑ t : Fin r, ((2 : ℚ) • stdVec ⟨r - 1, by omega⟩) t * (stdVec a - stdVec b) t) •
            stdVec ⟨r - 1, by omega⟩ = stdVec a + stdVec b := by
        have hdot : ∑ t : Fin r, ((2 : ℚ) • stdVec ⟨r - 1, by omega⟩) t * (stdVec a - stdVec b) t = -2 := by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [dot_stdVec]
          simp only [Pi.sub_apply, stdVec, ← hbeq, ↓reduceIte,
            if_neg (show b ≠ a by intro h; subst h; omega)]
          norm_num
        rw [hdot, ← hbeq]
        ext t; simp; ring
      rwa [heq] at hstep
    | succ g ih =>
      intro a b hab hb
      have hblt := b.2
      let p1 : Fin r := ⟨b.val, by omega⟩
      let p2 : Fin r := ⟨b.val + 1, by omega⟩
      have hprev := ih a p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega)
      have hstep := hswap_orb hprev b.val (by omega)
      have hp1 : p1 = b := Fin.ext rfl
      have heq : (stdVec a + stdVec p2) ∘ Equiv.swap p1 p2 = stdVec a + stdVec b := by
        ext t
        simp only [Function.comp_apply, Pi.add_apply, stdVec, Equiv.swap_apply_eq_iff]
        have ha_fix : Equiv.swap p1 p2 a = a :=
          Equiv.swap_apply_of_ne_of_ne
            (by intro h; have := congrArg Fin.val h; dsimp [p1] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [p2] at this; omega)
        have hb_sw : Equiv.swap p1 p2 p2 = b := by rw [Equiv.swap_apply_right, hp1]
        rw [ha_fix, hb_sw]
      rwa [heq] at hstep
  have horbit : ∀ v ∈ S, InOrbit α α' v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨⟨c, s⟩, hs, rfl⟩ := Finset.mem_image.mp hv1
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · simpa using InOrbit.neg (hshort_pos (r - 1 - c.val) c rfl)
      · simpa using hshort_pos (r - 1 - c.val) c rfl
    · rw [mem_signedPairs_iff] at hv2
      obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hv2
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · have h := InOrbit.neg (hsum_orb (r - 1 - b.val) a b hab rfl)
        convert h using 1; ext t; simp; ring
      · have h := InOrbit.neg (hdiff_orb (b.val - a.val) a b hab rfl)
        convert h using 1; ext t; simp; ring
      · have h := hdiff_orb (b.val - a.val) a b hab rfl
        convert h using 1; ext t; simp; ring
      · have h := hsum_orb (r - 1 - b.val) a b hab rfl
        convert h using 1; ext t; simp
  rw [← hS_card]
  exact (rootCard_bounds_of_model b e α α' L hL hpair S hS_base hS_neg hS_refl).2 horbit

/-! #### Model 3: Type D_r (`4 ≤ r`, `Fintype.card ι = 2 * r * (r - 1)`) -/

private theorem card_roots_typeD {r : ℕ}
    (b : P.Base) (e : Fin r ≃ b.support)
    (hD : isCartanD r (Matrix.of fun i j => b.cartanMatrix (e i) (e j))) :
    Fintype.card ι = 2 * r * (r - 1) := by
  classical
  obtain ⟨hr4, hDmat⟩ := hD
  let α : Fin r → (Fin r → ℚ) := fun i =>
    if h : i.val + 1 < r then stdVec i - stdVec ⟨i.val + 1, h⟩
    else stdVec ⟨r - 2, by omega⟩ + stdVec ⟨r - 1, by omega⟩
  let α' : Fin r → Fin r → ℚ := α
  let L : Fin r → Fin r → ℚ := fun i t =>
    if i.val + 2 < r then (if t.val ≤ i.val then 1 else 0)
    else if i.val + 2 = r then (if t.val + 1 < r then 1 / 2 else -1 / 2)
    else 1 / 2
  have hL : ∀ i j : Fin r, ∑ t : Fin r, L i t * α j t = if i = j then 1 else 0 := by
    intro i j
    have hilt := i.2
    have hjlt := j.2
    by_cases hj : j.val + 1 < r
    · have hαj : α j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := dif_pos hj
      rw [hαj]
      have hsum : ∑ t : Fin r, L i t * (stdVec j - stdVec ⟨j.val + 1, hj⟩) t =
          L i j - L i ⟨j.val + 1, hj⟩ := by
        simp only [Pi.sub_apply, stdVec, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      simp only [L, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have hαj : α j = stdVec ⟨r - 2, by omega⟩ + stdVec ⟨r - 1, by omega⟩ := by
        dsimp [α]; rw [dif_neg hj]
      rw [hαj]
      have hsum : ∑ t : Fin r, L i t * (stdVec (⟨r - 2, by omega⟩ : Fin r) + stdVec (⟨r - 1, by omega⟩ : Fin r)) t =
          L i ⟨r - 2, by omega⟩ + L i ⟨r - 1, by omega⟩ := by
        simp only [Pi.add_apply, stdVec, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      simp only [L, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
  have hpair : ∀ i j : Fin r, ∑ t : Fin r, α' j t * α i t = (b.cartanMatrix (e i) (e j) : ℚ) := by
    intro i j
    have hilt := i.2
    have hjlt := j.2
    have hM := hDmat i j
    dsimp [Matrix.of_apply] at hM
    rw [hM]
    by_cases hj : j.val + 1 < r <;> by_cases hi : i.val + 1 < r
    · have hα'j : α' j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := by dsimp [α', α]; rw [dif_pos hj]
      have hαi : α i = stdVec i - stdVec ⟨i.val + 1, hi⟩ := by dsimp [α]; rw [dif_pos hi]
      rw [hα'j, hαi, dot_stdVec_sub_sub]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have hα'j : α' j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := by dsimp [α', α]; rw [dif_pos hj]
      have hαi : α i = stdVec ⟨r - 2, by omega⟩ + stdVec ⟨r - 1, by omega⟩ := by dsimp [α]; rw [dif_neg hi]
      rw [hα'j, hαi, dot_stdVec_sub_add]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have hα'j : α' j = stdVec ⟨r - 2, by omega⟩ + stdVec ⟨r - 1, by omega⟩ := by dsimp [α', α]; rw [dif_neg hj]
      have hαi : α i = stdVec i - stdVec ⟨i.val + 1, hi⟩ := by dsimp [α]; rw [dif_pos hi]
      rw [hα'j, hαi, dot_stdVec_add_sub]
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    · have hα'j : α' j = stdVec ⟨r - 2, by omega⟩ + stdVec ⟨r - 1, by omega⟩ := by dsimp [α', α]; rw [dif_neg hj]
      have hαi : α i = stdVec ⟨r - 2, by omega⟩ + stdVec ⟨r - 1, by omega⟩ := by dsimp [α]; rw [dif_neg hi]
      rw [hα'j, hαi]
      have hij : i = j := Fin.ext (by omega)
      subst hij
      rw [if_pos rfl, dot_stdVec_add]
      have hne : (⟨r - 2, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [stdVec, hne, hne.symm]
      norm_num
  let S := signedPairs r
  have hS_base : ∀ i : Fin r, α i ∈ S := by
    intro i
    dsimp [α]
    split_ifs with hi
    · refine (mem_signedPairs_iff _).mpr ⟨i, ⟨i.val + 1, hi⟩, 1, -1, by simp, Or.inr rfl, Or.inl rfl, ?_⟩
      ext t; simp [sub_eq_add_neg]
    · refine (mem_signedPairs_iff _).mpr ⟨⟨r - 2, by omega⟩, ⟨r - 1, by omega⟩, 1, 1, by simp; omega, Or.inr rfl, Or.inr rfl, ?_⟩
      ext t; simp
  have hS_neg : ∀ v ∈ S, -v ∈ S := by
    intro v hv
    rw [mem_signedPairs_iff] at hv ⊢
    obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hv
    refine ⟨a, b, -s₁, -s₂, hab, ?_, ?_, by ext t; simp; ring⟩
    · rcases hs₁ with rfl | rfl <;> simp
    · rcases hs₂ with rfl | rfl <;> simp
  have hS_refl : ∀ j : Fin r, ∀ v ∈ S, v - (∑ t : Fin r, α' j t * v t) • α j ∈ S := by
    intro j v hv
    by_cases hj : j.val + 1 < r
    · have hαj : α j = stdVec j - stdVec ⟨j.val + 1, hj⟩ := dif_pos hj
      have hne : j ≠ ⟨j.val + 1, hj⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [show α' j = stdVec j - stdVec ⟨j.val + 1, hj⟩ from hαj, hαj, dot_stdVec_sub, swap_reflect_eq _ _ hne]
      exact signedPairs_comp_swap _ _ hv
    · -- j = r - 1: swaps r-2 and r-1 and negates both
      let p1 : Fin r := ⟨r - 2, by omega⟩
      let p2 : Fin r := ⟨r - 1, by omega⟩
      have hpne : p1 ≠ p2 := by intro h; have := congrArg Fin.val h; dsimp [p1, p2] at this; omega
      have hαj : α j = stdVec p1 + stdVec p2 := dif_neg hj
      have hstep : v - (∑ t : Fin r, α' j t * v t) • α j =
          fun t => if t = p1 then -v p2 else if t = p2 then -v p1 else v t := by
        rw [show α' j = stdVec p1 + stdVec p2 from hαj, hαj, dot_stdVec_add]
        ext t
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, stdVec]
        by_cases ht1 : t = p1
        · subst ht1; simp [hpne]
        · by_cases ht2 : t = p2
          · subst ht2; simp [hpne.symm]
          · simp [ht1, ht2]
      rw [hstep]
      rw [mem_signedPairs_iff] at hv ⊢
      obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hv
      let sw := Equiv.swap p1 p2
      let signFlip : Fin r → ℚ := fun c => if c = p1 ∨ c = p2 then -1 else 1
      have hvec : (fun t => if t = p1 then -(s₁ • stdVec a + s₂ • stdVec b) p2
            else if t = p2 then -(s₁ • stdVec a + s₂ • stdVec b) p1
            else (s₁ • stdVec a + s₂ • stdVec b) t) =
          (signFlip a * s₁) • stdVec (sw a) + (signFlip b * s₂) • stdVec (sw b) := by
        ext t
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdVec, signFlip, sw]
        by_cases ht1 : t = p1
        · subst ht1
          rw [if_pos rfl]
          have h1 : ∀ c : Fin r, (p1 = Equiv.swap p1 p2 c) ↔ (p2 = c) := fun c => by
            rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
          simp only [h1]
          by_cases ha : p2 = a <;> by_cases hb : p2 = b
          · exfalso; rw [ha] at hb; subst hb; omega
          · subst ha; simp [hb]
          · subst hb; simp [ha]
          · simp [ha, hb]
        · by_cases ht2 : t = p2
          · subst ht2
            rw [if_neg ht1, if_pos rfl]
            have h1 : ∀ c : Fin r, (p2 = Equiv.swap p1 p2 c) ↔ (p1 = c) := fun c => by
              rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
            simp only [h1]
            by_cases ha : p1 = a <;> by_cases hb : p1 = b
            · exfalso; rw [ha] at hb; subst hb; omega
            · subst ha; simp [hpne, hb]
            · subst hb; simp [hpne, ha]
            · simp [ha, hb]
          · rw [if_neg ht1, if_neg ht2]
            have h1 : ∀ c : Fin r, (t = Equiv.swap p1 p2 c) ↔ (t = c) := fun c => by
              rw [eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne ht1 ht2, eq_comm]
            simp only [h1]
            by_cases ha : t = a <;> by_cases hb : t = b
            · exfalso; rw [ha] at hb; subst hb; omega
            · subst ha; simp [ht1, ht2, hb]
            · subst hb; simp [ht1, ht2, ha]
            · simp [ha, hb]
      rw [hvec]
      have hne_sw : sw a ≠ sw b := sw.injective.ne (fun h => by subst h; omega)
      have hs1' : signFlip a * s₁ = -1 ∨ signFlip a * s₁ = 1 := by
        dsimp [signFlip]; split_ifs <;> (rcases hs₁ with rfl | rfl <;> norm_num)
      have hs2' : signFlip b * s₂ = -1 ∨ signFlip b * s₂ = 1 := by
        dsimp [signFlip]; split_ifs <;> (rcases hs₂ with rfl | rfl <;> norm_num)
      rcases lt_or_gt_of_ne (fun h => hne_sw (Fin.ext h)) with hlt | hgt
      · exact ⟨sw a, sw b, signFlip a * s₁, signFlip b * s₂, hlt, hs1', hs2', rfl⟩
      · exact ⟨sw b, sw a, signFlip b * s₂, signFlip a * s₁, hgt, hs2', hs1', add_comm _ _⟩
  -- Orbit check: all ±e_a ± e_b are in InOrbit α α'
  have hswap_orb : ∀ {v : Fin r → ℚ}, InOrbit α α' v →
      ∀ k : ℕ, (hk : k + 1 < r) →
        InOrbit α α' (v ∘ Equiv.swap (⟨k, by omega⟩ : Fin r) ⟨k + 1, hk⟩) := fun hv k hk =>
    inOrbit_swap_adj ⟨k, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (dif_pos hk) (dif_pos hk) hv
  have hdiff_orb : ∀ (d_gap : ℕ) (a b : Fin r), a.val < b.val → b.val - a.val = d_gap →
      InOrbit α α' (stdVec a - stdVec b) := by
    intro d_gap
    induction d_gap with
    | zero => intro a b hlt h0; omega
    | succ g ih =>
      intro a b hlt hgap
      have hblt := b.2
      by_cases hg : g = 0
      · have hba : b.val = a.val + 1 := by omega
        have halt : a.val + 1 < r := by omega
        have heq : stdVec a - stdVec b = α a := by
          dsimp [α]; rw [dif_pos halt]; congr 1; exact congrArg stdVec (Fin.ext hba)
        rw [heq]; exact InOrbit.base a
      · let p1 : Fin r := ⟨b.val - 1, by omega⟩
        let p2 : Fin r := ⟨b.val - 1 + 1, by omega⟩
        have hprev := ih a p1 (by dsimp [p1]; omega) (by dsimp [p1]; omega)
        have hstep := hswap_orb hprev (b.val - 1) (by omega)
        have hp2 : p2 = b := Fin.ext (by dsimp [p2]; omega)
        have heq : (stdVec a - stdVec p1) ∘ Equiv.swap p1 p2 = stdVec a - stdVec b := by
          ext t
          simp only [Function.comp_apply, Pi.sub_apply, stdVec, Equiv.swap_apply_eq_iff]
          have ha_fix : Equiv.swap p1 p2 a = a :=
            Equiv.swap_apply_of_ne_of_ne
              (by intro h; have := congrArg Fin.val h; dsimp [p1] at this; omega)
              (by intro h; have := congrArg Fin.val h; dsimp [p2] at this; omega)
          have hb_sw : Equiv.swap p1 p2 p1 = b := by rw [Equiv.swap_apply_left, hp2]
          rw [ha_fix, hb_sw]
        rwa [heq] at hstep
  have hsum_last : ∀ (d_gap : ℕ) (a : Fin r), a.val < r - 1 → r - 2 - a.val = d_gap →
      InOrbit α α' (stdVec a + stdVec ⟨r - 1, by omega⟩) := by
    intro d_gap
    induction d_gap with
    | zero =>
      intro a ha h0
      have halt := a.2
      have ha_eq : a = ⟨r - 2, by omega⟩ := Fin.ext (show a.val = r - 2 by omega)
      rw [ha_eq]
      have hbase : α ⟨r - 1, by omega⟩ = stdVec ⟨r - 2, by omega⟩ + stdVec ⟨r - 1, by omega⟩ := by
        dsimp [α]; rw [dif_neg (by omega)]
      rw [← hbase]
      exact InOrbit.base ⟨r - 1, by omega⟩
    | succ g ih =>
      intro a ha hgap
      have halt := a.2
      let p1 : Fin r := ⟨a.val, by omega⟩
      let p2 : Fin r := ⟨a.val + 1, by omega⟩
      have hprev := ih p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega)
      have hstep := hswap_orb hprev a.val (by omega)
      have hp1 : p1 = a := Fin.ext rfl
      have heq : (stdVec p2 + stdVec ⟨r - 1, by omega⟩) ∘ Equiv.swap p1 p2 =
          stdVec a + stdVec ⟨r - 1, by omega⟩ := by
        ext t
        simp only [Function.comp_apply, Pi.add_apply, stdVec, Equiv.swap_apply_eq_iff]
        have ha_sw : Equiv.swap p1 p2 p2 = a := by rw [Equiv.swap_apply_right, hp1]
        have hr_fix : Equiv.swap p1 p2 ⟨r - 1, by omega⟩ = ⟨r - 1, by omega⟩ :=
          Equiv.swap_apply_of_ne_of_ne
            (by intro h; have := congrArg Fin.val h; dsimp [p1] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [p2] at this; omega)
        rw [ha_sw, hr_fix]
      rwa [heq] at hstep
  have hsum_orb : ∀ (d_gap : ℕ) (a b : Fin r), a.val < b.val → r - 1 - b.val = d_gap →
      InOrbit α α' (stdVec a + stdVec b) := by
    intro d_gap
    induction d_gap with
    | zero =>
      intro a b hab hb
      have hblt := b.2
      have hbeq : b = ⟨r - 1, by omega⟩ := Fin.ext (show b.val = r - 1 by omega)
      rw [hbeq]
      exact hsum_last (r - 2 - a.val) a (by omega) rfl
    | succ g ih =>
      intro a b hab hb
      have hblt := b.2
      let p1 : Fin r := ⟨b.val, by omega⟩
      let p2 : Fin r := ⟨b.val + 1, by omega⟩
      have hprev := ih a p2 (by dsimp [p2]; omega) (by dsimp [p2]; omega)
      have hstep := hswap_orb hprev b.val (by omega)
      have hp1 : p1 = b := Fin.ext rfl
      have heq : (stdVec a + stdVec p2) ∘ Equiv.swap p1 p2 = stdVec a + stdVec b := by
        ext t
        simp only [Function.comp_apply, Pi.add_apply, stdVec, Equiv.swap_apply_eq_iff]
        have ha_fix : Equiv.swap p1 p2 a = a :=
          Equiv.swap_apply_of_ne_of_ne
            (by intro h; have := congrArg Fin.val h; dsimp [p1] at this; omega)
            (by intro h; have := congrArg Fin.val h; dsimp [p2] at this; omega)
        have hb_sw : Equiv.swap p1 p2 p2 = b := by rw [Equiv.swap_apply_right, hp1]
        rw [ha_fix, hb_sw]
      rwa [heq] at hstep
  have horbit : ∀ v ∈ S, InOrbit α α' v := by
    intro v hv
    rw [mem_signedPairs_iff] at hv
    obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hv
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · have h := InOrbit.neg (hsum_orb (r - 1 - b.val) a b hab rfl)
      convert h using 1; ext t; simp; ring
    · have h := InOrbit.neg (hdiff_orb (b.val - a.val) a b hab rfl)
      convert h using 1; ext t; simp; ring
    · have h := hdiff_orb (b.val - a.val) a b hab rfl
      convert h using 1; ext t; simp; ring
    · have h := hsum_orb (r - 1 - b.val) a b hab rfl
      convert h using 1; ext t; simp
  rw [← card_signedPairs r]
  exact (rootCard_bounds_of_model b e α α' L hL hpair S hS_base hS_neg hS_refl).2 horbit

/-! #### Model 4: Type G_2 (`Fintype.card ι ≤ 12`) -/

private theorem card_roots_typeG2
    (b : P.Base) (e : Fin 2 ≃ b.support)
    (hG : isCartanG2 (Matrix.of fun i j => b.cartanMatrix (e i) (e j))) :
    Fintype.card ι ≤ 12 := by
  obtain ⟨h00, h11, h01, h10⟩ := hG
  simp only [Matrix.of_apply] at h00 h11 h01 h10
  let α : Fin 2 → (Fin 2 → ℚ) := ![ ![1, 0], ![0, 1] ]
  let α' : Fin 2 → Fin 2 → ℚ := ![ ![2, -3], ![-1, 2] ]
  let L : Fin 2 → Fin 2 → ℚ := ![ ![1, 0], ![0, 1] ]
  have hL : ∀ i j : Fin 2, ∑ t : Fin 2, L i t * α j t = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> (simp [L, α, Fin.sum_univ_two])
  have hpair : ∀ i j : Fin 2, ∑ t : Fin 2, α' j t * α i t = (b.cartanMatrix (e i) (e j) : ℚ) := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ∑ t : Fin 2, α' 0 t * α 0 t = (b.cartanMatrix (e 0) (e 0) : ℚ)
      rw [h00]; simp [α, α', Fin.sum_univ_two]
    · change ∑ t : Fin 2, α' 1 t * α 0 t = (b.cartanMatrix (e 0) (e 1) : ℚ)
      rw [h01]; simp [α, α', Fin.sum_univ_two]
    · change ∑ t : Fin 2, α' 0 t * α 1 t = (b.cartanMatrix (e 1) (e 0) : ℚ)
      rw [h10]; simp [α, α', Fin.sum_univ_two]
    · change ∑ t : Fin 2, α' 1 t * α 1 t = (b.cartanMatrix (e 1) (e 1) : ℚ)
      rw [h11]; simp [α, α', Fin.sum_univ_two]
  let S : Finset (Fin 2 → ℚ) :=
    { ![1, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 1], ![3, 2],
      ![-1, 0], ![0, -1], ![-1, -1], ![-2, -1], ![-3, -1], ![-3, -2] }
  have hS_card : S.card ≤ 12 := by
    dsimp [S]
    repeat' (refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1))
    simp
  have hS_base : ∀ i : Fin 2, α i ∈ S := by
    intro i; fin_cases i <;> simp [α, S]
  have hS_neg : ∀ v ∈ S, -v ∈ S := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [funext_iff, Fin.forall_fin_two, Pi.neg_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num)
  have hS_refl : ∀ j : Fin 2, ∀ v ∈ S, v - (∑ t : Fin 2, α' j t * v t) • α j ∈ S := by
    intro j v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    fin_cases j <;>
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [α, α', Fin.sum_univ_two, funext_iff, Fin.forall_fin_two, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  exact (rootCard_bounds_of_model b e α α' L hL hpair S hS_base hS_neg hS_refl).1.trans hS_card

/-! #### Model 5: Type F_4 (`Fintype.card ι ≤ 48`) -/

private theorem card_roots_typeF4
    (b : P.Base) (e : Fin 4 ≃ b.support)
    (hF : isCartanF4 (Matrix.of fun i j => b.cartanMatrix (e i) (e j))) :
    Fintype.card ι ≤ 48 := by
  -- Scaled by 2 in Fin 4 → ℚ so all coordinates are in {-2, -1, 0, 1, 2}
  let α : Fin 4 → (Fin 4 → ℚ) :=
    ![ ![0, 2, -2, 0], ![0, 0, 2, -2], ![0, 0, 0, 2], ![1, -1, -1, -1] ]
  let α' : Fin 4 → Fin 4 → ℚ :=
    ![ ![0, 1 / 2, -1 / 2, 0], ![0, 0, 1 / 2, -1 / 2], ![0, 0, 0, 1], ![1 / 2, -1 / 2, -1 / 2, -1 / 2] ]
  let L : Fin 4 → Fin 4 → ℚ :=
    ![ ![1 / 2, 1 / 2, 0, 0], ![1, 1 / 2, 1 / 2, 0], ![3 / 2, 1 / 2, 1 / 2, 1 / 2], ![1, 0, 0, 0] ]
  have hL : ∀ i j : Fin 4, ∑ t : Fin 4, L i t * α j t = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> (simp [L, α, Fin.sum_univ_four]; try norm_num)
  have hpair : ∀ i j : Fin 4, ∑ t : Fin 4, α' j t * α i t = (b.cartanMatrix (e i) (e j) : ℚ) := by
    intro i j
    have hM := hF i j
    simp only [Matrix.of_apply] at hM
    rw [hM]
    fin_cases i <;> fin_cases j <;> (simp [α, α', Fin.sum_univ_four]; try norm_num)
  -- Build S as Finset (Fin 4 → ℚ) of size ≤ 48:
  -- 24 long (±2 e_a ± 2 e_b), 8 short axis (±2 e_a), 16 short spin (±1,±1,±1,±1)
  let Slong : Finset (Fin 4 → ℚ) := (signedPairs 4).image (fun v => (2 : ℚ) • v)
  let Saxis : Finset (Fin 4 → ℚ) :=
    (Finset.univ ×ˢ ({(-2 : ℚ), 2} : Finset ℚ)).image (fun p : Fin 4 × ℚ => p.2 • stdVec p.1)
  let Sspin : Finset (Fin 4 → ℚ) :=
    (Fintype.piFinset fun _ : Fin 4 => ({(-1 : ℚ), 1} : Finset ℚ))
  let S : Finset (Fin 4 → ℚ) := Slong ∪ Saxis ∪ Sspin
  have hS_card : S.card ≤ 48 := by
    have h1 : Slong.card ≤ 24 := by
      calc Slong.card ≤ (signedPairs 4).card := Finset.card_image_le
        _ = 24 := by rw [card_signedPairs]
    have h2 : Saxis.card ≤ 8 := by
      calc Saxis.card ≤ (Finset.univ ×ˢ ({(-2 : ℚ), 2} : Finset ℚ) : Finset (Fin 4 × ℚ)).card :=
            Finset.card_image_le
        _ = 8 := by decide
    have h3 : Sspin.card ≤ 16 := by
      rw [Fintype.card_piFinset]
      decide
    calc S.card ≤ (Slong ∪ Saxis).card + Sspin.card := Finset.card_union_le _ _
      _ ≤ Slong.card + Saxis.card + Sspin.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 48 := by omega
  -- Characterize membership in S via a clean predicate on v : Fin 4 → ℚ!
  have hmem_S_iff : ∀ v : Fin 4 → ℚ, v ∈ S ↔
      ((∑ t : Fin 4, v t ^ 2 = 8 ∧ ∀ t, v t ∈ ({-2, 0, 2} : Set ℚ)) ∨
       (∑ t : Fin 4, v t ^ 2 = 4 ∧ ∀ t, v t ∈ ({-2, 0, 2} : Set ℚ)) ∨
       (∀ t, v t = -1 ∨ v t = 1)) := by
    intro v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with hv12 | hv3
      · rcases Finset.mem_union.mp hv12 with hv1 | hv2
        · left
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv1
          rw [mem_signedPairs_iff] at hu
          obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hu
          have hne : a ≠ b := fun h => by subst h; omega
          refine ⟨?_, fun t => ?_⟩
          · have hsq : ∀ t : Fin 4, ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) t ^ 2 =
                if t = a then 4 else if t = b then 4 else 0 := by
              intro t
              simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec]
              by_cases hta : t = a
              · subst hta; simp only [↓reduceIte, if_neg hne]; rcases hs₁ with rfl | rfl <;> norm_num
              · by_cases htb : t = b
                · subst htb; simp only [if_neg hta, ↓reduceIte]; rcases hs₂ with rfl | rfl <;> norm_num
                · simp only [if_neg hta, if_neg htb]; norm_num
            simp_rw [hsq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
            have hfa : (Finset.univ.filter fun x : Fin 4 => x = a).card = 1 := by
              simp [Finset.filter_eq']
            have hfb : ((Finset.univ.filter fun x : Fin 4 => ¬x = a).filter fun x => x = b).card = 1 := by
              have : (Finset.univ.filter fun x : Fin 4 => ¬x = a).filter (fun x => x = b) = {b} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨And.right, fun h => ⟨h ▸ hne.symm, h⟩⟩
              rw [this]; simp
            rw [hfa, hfb]; norm_num
          · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec, Set.mem_insert_iff,
              Set.mem_singleton_iff]
            by_cases hta : t = a
            · subst hta; rw [if_pos rfl, if_neg hne]; rcases hs₁ with rfl | rfl <;> norm_num
            · by_cases htb : t = b
              · subst htb; rw [if_neg hta, if_pos rfl]; rcases hs₂ with rfl | rfl <;> norm_num
              · rw [if_neg hta, if_neg htb]; norm_num
        · right; left
          obtain ⟨⟨c, s⟩, hs, rfl⟩ := Finset.mem_image.mp hv2
          simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at hs
          refine ⟨?_, fun t => ?_⟩
          · have hsq : ∀ t : Fin 4, (s • stdVec c) t ^ 2 = if t = c then 4 else 0 := fun t => by
              simp only [Pi.smul_apply, smul_eq_mul, stdVec]
              by_cases htc : t = c
              · subst htc; simp only [↓reduceIte]; rcases hs with rfl | rfl <;> norm_num
              · simp only [if_neg htc]; norm_num
            simp_rw [hsq]; simp
          · simp only [Pi.smul_apply, smul_eq_mul, stdVec, Set.mem_insert_iff, Set.mem_singleton_iff]
            by_cases htc : t = c
            · subst htc; rw [if_pos rfl]; rcases hs with rfl | rfl <;> norm_num
            · rw [if_neg htc]; norm_num
      · right; right
        intro t
        have ht := (Fintype.mem_piFinset.mp hv3) t
        simpa using ht
    · rintro (⟨hsum, hall⟩ | ⟨hsum, hall⟩ | hspin)
      · -- Exactly two nonzero entries in {-2, 2}
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        let nz := Finset.univ.filter fun t : Fin 4 => v t ≠ 0
        have hsq4 : ∀ t ∈ nz, v t ^ 2 = 4 := fun t ht => by
          have hne := (Finset.mem_filter.mp ht).2
          have hm := hall t
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h
          · rw [h]; norm_num
          · exact absurd h hne
          · rw [h]; norm_num
        have hnz_card : nz.card = 2 := by
          have hsum_nz : ∑ t ∈ nz, v t ^ 2 = 8 := by
            rw [← hsum]
            refine Finset.sum_subset (Finset.subset_univ nz) fun t _ ht => ?_
            have ht0 : v t = 0 := by simp [nz] at ht; exact ht
            rw [ht0]; norm_num
          have hsum4 : ∑ t ∈ nz, v t ^ 2 = (nz.card : ℚ) * 4 := by
            rw [Finset.sum_congr rfl hsq4, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_nz] at hsum4
          have : (nz.card : ℚ) = 2 := by linarith
          exact_mod_cast this
        obtain ⟨a, b, hab_ne, hnz_eq⟩ := Finset.card_eq_two.mp hnz_card
        have hord : ∃ x y : Fin 4, x.val < y.val ∧ nz = {x, y} := by
          rcases lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with hlt | hgt
          · exact ⟨a, b, hlt, hnz_eq⟩
          · exact ⟨b, a, hgt, hnz_eq.trans (Finset.pair_comm a b)⟩
        obtain ⟨x, y, hxy, hnz_xy⟩ := hord
        have hxy_ne : x ≠ y := fun h => by subst h; omega
        have hx_mem : x ∈ nz := by rw [hnz_xy]; simp
        have hy_mem : y ∈ nz := by rw [hnz_xy]; simp
        have hx_nz : v x ≠ 0 := (Finset.mem_filter.mp hx_mem).2
        have hy_nz : v y ≠ 0 := (Finset.mem_filter.mp hy_mem).2
        have hvx : v x / 2 = -1 ∨ v x / 2 = 1 := by
          have hm := hall x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h <;> [ (left; rw [h]; norm_num); exact absurd h hx_nz; (right; rw [h]; norm_num) ]
        have hvy : v y / 2 = -1 ∨ v y / 2 = 1 := by
          have hm := hall y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h <;> [ (left; rw [h]; norm_num); exact absurd h hy_nz; (right; rw [h]; norm_num) ]
        refine Finset.mem_image.mpr ⟨(v x / 2) • stdVec x + (v y / 2) • stdVec y,
          (mem_signedPairs_iff _).mpr ⟨x, y, v x / 2, v y / 2, hxy, hvx, hvy, rfl⟩, ?_⟩
        ext t
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec]
        by_cases htx : t = x
        · subst htx; rw [if_pos rfl, if_neg hxy_ne]; ring
        · by_cases hty : t = y
          · subst hty; rw [if_neg htx, if_pos rfl]; ring
          · rw [if_neg htx, if_neg hty]
            have ht0 : t ∉ nz := by rw [hnz_xy]; simp [htx, hty]
            have hvt0 : v t = 0 := by simpa [nz] using ht0
            rw [hvt0]; ring
      · -- Exactly one nonzero entry in {-2, 2}
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        let nz := Finset.univ.filter fun t : Fin 4 => v t ≠ 0
        have hsq4 : ∀ t ∈ nz, v t ^ 2 = 4 := fun t ht => by
          have hne := (Finset.mem_filter.mp ht).2
          have hm := hall t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h <;> [ (rw [h]; norm_num); exact absurd h hne; (rw [h]; norm_num) ]
        have hnz_card : nz.card = 1 := by
          have hsum_nz : ∑ t ∈ nz, v t ^ 2 = 4 := by
            rw [← hsum]
            refine Finset.sum_subset (Finset.subset_univ nz) fun t _ ht => ?_
            have ht0 : v t = 0 := by simp [nz] at ht; exact ht
            rw [ht0]; norm_num
          have hsum4 : ∑ t ∈ nz, v t ^ 2 = (nz.card : ℚ) * 4 := by
            rw [Finset.sum_congr rfl hsq4, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_nz] at hsum4
          have : (nz.card : ℚ) = 1 := by linarith
          exact_mod_cast this
        obtain ⟨c, hnz_c⟩ := Finset.card_eq_one.mp hnz_card
        have hc_mem : c ∈ nz := by rw [hnz_c]; simp
        have hc_nz : v c ≠ 0 := (Finset.mem_filter.mp hc_mem).2
        have hvc : v c = -2 ∨ v c = 2 := by
          have hm := hall c; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with h | h | h <;> [ exact Or.inl h; exact absurd h hc_nz; exact Or.inr h ]
        refine Finset.mem_image.mpr ⟨(c, v c), ?_, ?_⟩
        · simpa using hvc
        · ext t
          simp only [Pi.smul_apply, smul_eq_mul, stdVec]
          by_cases htc : t = c
          · subst htc; simp
          · rw [if_neg htc, mul_zero]
            have ht0 : t ∉ nz := by rw [hnz_c]; simp [htc]
            exact (by simpa [nz] using ht0 : v t = 0).symm
      · refine Finset.mem_union_right _ (Fintype.mem_piFinset.mpr fun t => ?_)
        simpa using hspin t
  have hS_base : ∀ i : Fin 4, α i ∈ S := by
    intro i
    rw [hmem_S_iff]
    fin_cases i
    · left; refine ⟨by simp [α, Fin.sum_univ_four]; try norm_num, fun t => by fin_cases t <;> simp [α]⟩
    · left; refine ⟨by simp [α, Fin.sum_univ_four]; try norm_num, fun t => by fin_cases t <;> simp [α]⟩
    · right; left; refine ⟨by simp [α, Fin.sum_univ_four]; try norm_num, fun t => by fin_cases t <;> simp [α]⟩
    · right; right; intro t; fin_cases t <;> simp [α]
  have hS_neg : ∀ v ∈ S, -v ∈ S := by
    intro v hv
    rw [hmem_S_iff] at hv ⊢
    rcases hv with ⟨hsum, hall⟩ | ⟨hsum, hall⟩ | hspin
    · left; refine ⟨by simpa [neg_sq] using hsum, fun t => ?_⟩
      have hm := hall t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
      rcases hm with h | h | h <;> simp [h]
    · right; left; refine ⟨by simpa [neg_sq] using hsum, fun t => ?_⟩
      have hm := hall t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
      rcases hm with h | h | h <;> simp [h]
    · right; right; intro t; rcases hspin t with h | h <;> simp [h]
  have hS_refl : ∀ j : Fin 4, ∀ v ∈ S, v - (∑ t : Fin 4, α' j t * v t) • α j ∈ S := by
    intro j v hv
    rw [hmem_S_iff] at hv ⊢
    -- Compute reflection explicitly for each j = 0, 1, 2, 3
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj_cases with rfl | rfl | rfl | rfl
    · -- j = 0: swaps coords 1 and 2
      have hact : ∀ t : Fin 4, (v - (∑ x : Fin 4, α' 0 x * v x) • α 0) t =
          v (Equiv.swap (1 : Fin 4) 2 t) := by
        intro t
        rw [Fin.sum_univ_four]
        fin_cases t <;> (simp [α, α', Equiv.swap_apply_def]; try ring)
      simp_rw [hact]
      rcases hv with ⟨hsum, hall⟩ | ⟨hsum, hall⟩ | hspin
      · left; refine ⟨?_, fun t => hall _⟩
        rw [Equiv.sum_comp (Equiv.swap (1 : Fin 4) 2) (fun x => v x ^ 2)]; exact hsum
      · right; left; refine ⟨?_, fun t => hall _⟩
        rw [Equiv.sum_comp (Equiv.swap (1 : Fin 4) 2) (fun x => v x ^ 2)]; exact hsum
      · right; right; intro t; exact hspin _
    · -- j = 1: swaps coords 2 and 3
      have hact : ∀ t : Fin 4, (v - (∑ x : Fin 4, α' 1 x * v x) • α 1) t =
          v (Equiv.swap (2 : Fin 4) 3 t) := by
        intro t
        rw [Fin.sum_univ_four]
        fin_cases t <;> (simp [α, α', Equiv.swap_apply_def]; try ring)
      simp_rw [hact]
      rcases hv with ⟨hsum, hall⟩ | ⟨hsum, hall⟩ | hspin
      · left; refine ⟨?_, fun t => hall _⟩
        rw [Equiv.sum_comp (Equiv.swap (2 : Fin 4) 3) (fun x => v x ^ 2)]; exact hsum
      · right; left; refine ⟨?_, fun t => hall _⟩
        rw [Equiv.sum_comp (Equiv.swap (2 : Fin 4) 3) (fun x => v x ^ 2)]; exact hsum
      · right; right; intro t; exact hspin _
    · -- j = 2: negates coord 3
      have hact : ∀ t : Fin 4, (v - (∑ x : Fin 4, α' 2 x * v x) • α 2) t =
          if t = 3 then -v 3 else v t := by
        intro t
        rw [Fin.sum_univ_four]
        fin_cases t <;> (simp [α, α']; try ring)
      simp_rw [hact]
      rcases hv with ⟨hsum, hall⟩ | ⟨hsum, hall⟩ | hspin
      · left; refine ⟨?_, fun t => ?_⟩
        · rw [Fin.sum_univ_four] at hsum ⊢; simp at hsum ⊢; linarith
        · split_ifs with ht
          · have hm := hall 3; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
            rcases hm with h | h | h <;> simp [h]
          · exact hall t
      · right; left; refine ⟨?_, fun t => ?_⟩
        · rw [Fin.sum_univ_four] at hsum ⊢; simp at hsum ⊢; linarith
        · split_ifs with ht
          · have hm := hall 3; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
            rcases hm with h | h | h <;> simp [h]
          · exact hall t
      · right; right; intro t
        split_ifs with ht
        · rcases hspin 3 with h | h <;> simp [h]
        · exact hspin t
    · -- j = 3: reflection across (1, -1, -1, -1), norm² preserved
      let w := v - (∑ x : Fin 4, α' 3 x * v x) • α 3
      change (∑ t : Fin 4, w t ^ 2 = 8 ∧ ∀ t, w t ∈ ({-2, 0, 2} : Set ℚ)) ∨
             (∑ t : Fin 4, w t ^ 2 = 4 ∧ ∀ t, w t ∈ ({-2, 0, 2} : Set ℚ)) ∨
             (∀ t, w t = -1 ∨ w t = 1)
      have hdot3 : ∑ x : Fin 4, α' 3 x * v x = (v 0 - v 1 - v 2 - v 3) / 2 := by
        have h0 : α' 3 0 = 1 / 2 := rfl
        have h1 : α' 3 1 = -1 / 2 := rfl
        have h2 : α' 3 2 = -1 / 2 := rfl
        have h3 : α' 3 3 = -1 / 2 := rfl
        rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
      have ha0 : α 3 0 = 1 := rfl
      have ha1 : α 3 1 = -1 := rfl
      have ha2 : α 3 2 = -1 := rfl
      have ha3 : α 3 3 = -1 := rfl
      have hcoords :
          w 0 = (v 0 + v 1 + v 2 + v 3) / 2 ∧
          w 1 = (v 0 + v 1 - v 2 - v 3) / 2 ∧
          w 2 = (v 0 - v 1 + v 2 - v 3) / 2 ∧
          w 3 = (v 0 - v 1 - v 2 + v 3) / 2 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · show v 0 - (∑ x : Fin 4, α' 3 x * v x) * α 3 0 = _; rw [hdot3, ha0]; ring
        · show v 1 - (∑ x : Fin 4, α' 3 x * v x) * α 3 1 = _; rw [hdot3, ha1]; ring
        · show v 2 - (∑ x : Fin 4, α' 3 x * v x) * α 3 2 = _; rw [hdot3, ha2]; ring
        · show v 3 - (∑ x : Fin 4, α' 3 x * v x) * α 3 3 = _; rw [hdot3, ha3]; ring
      have hnorm : ∑ t : Fin 4, w t ^ 2 = ∑ t : Fin 4, v t ^ 2 := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four, hcoords.1, hcoords.2.1, hcoords.2.2.1, hcoords.2.2.2]
        ring
      have hpm_mul : ∀ a b : ℚ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) → a * b = -1 ∨ a * b = 1 := by
        intro a b ha hb; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
      have hpm_add : ∀ a b : ℚ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) →
          a + b ∈ ({-2, 0, 2} : Set ℚ) := by
        intro a b ha hb
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
      rcases hv with ⟨hsum, hall⟩ | ⟨hsum, hall⟩ | hspin
      · left
        refine ⟨hnorm.trans hsum, ?_⟩
        -- Extract the 2 nonzero coordinates of v from Slong
        have hvS : v ∈ S := (hmem_S_iff v).mpr (Or.inl ⟨hsum, hall⟩)
        have hv_long : v ∈ Slong := by
          rcases Finset.mem_union.mp hvS with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact h1
            · exfalso
              obtain ⟨⟨c, s⟩, hcs, rfl⟩ := Finset.mem_image.mp h2
              have hs : s = -2 ∨ s = 2 := by simpa using hcs
              have h4 : ∑ t : Fin 4, (s • stdVec c) t ^ 2 = 4 := by
                have hsq : ∀ t : Fin 4, (s • stdVec c) t ^ 2 = if t = c then 4 else 0 := fun t => by
                  simp only [Pi.smul_apply, smul_eq_mul, stdVec]
                  split_ifs with ht <;> [ (rcases hs with rfl | rfl <;> norm_num); norm_num ]
                simp_rw [hsq]; simp
              linarith
          · exfalso
            have hpm : ∀ t : Fin 4, v t = -1 ∨ v t = 1 := fun t => by simpa using Fintype.mem_piFinset.mp h3 t
            have h4 : ∑ t : Fin 4, v t ^ 2 = 4 := by
              have hsq : ∀ t : Fin 4, v t ^ 2 = 1 := fun t => by rcases hpm t with h | h <;> (rw [h]; norm_num)
              simp [hsq]
            linarith
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv_long
        rw [mem_signedPairs_iff] at hu
        obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hu
        have hne : a ≠ b := fun h => by subst h; omega
        have hlin : ∀ (σ : Fin 4 → ℚ), (∀ x, σ x = -1 ∨ σ x = 1) →
            (σ 0 * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) 0 +
             σ 1 * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) 1 +
             σ 2 * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) 2 +
             σ 3 * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) 3) / 2 ∈ ({-2, 0, 2} : Set ℚ) := by
          intro σ hσ
          have hsum_eq :
              (σ 0 * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) 0 +
               σ 1 * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) 1 +
               σ 2 * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) 2 +
               σ 3 * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) 3) / 2 =
              σ a * s₁ + σ b * s₂ := by
            have h1 : (∑ x : Fin 4, σ x * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) x) / 2 =
                σ a * s₁ + σ b * s₂ := by
              have hterm : ∀ x : Fin 4, σ x * ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) x =
                  (if x = a then 2 * (σ a * s₁) else 0) + (if x = b then 2 * (σ b * s₂) else 0) := fun x => by
                simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec]
                by_cases hxa : x = a <;> by_cases hxb : x = b
                · subst hxa hxb; exact absurd rfl hne
                · subst hxa; simp [if_neg hxb]; ring
                · subst hxb; simp [if_neg hxa]; ring
                · simp [if_neg hxa, if_neg hxb]
              simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
              simp; ring
            rw [← h1, Fin.sum_univ_four]
          rw [hsum_eq]
          exact hpm_add _ _ (hpm_mul _ _ (hσ a) hs₁) (hpm_mul _ _ (hσ b) hs₂)
        intro t
        have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> simp
        rcases ht with rfl | rfl | rfl | rfl
        · rw [hcoords.1]
          simpa using hlin ![1, 1, 1, 1] (fun x => by fin_cases x <;> simp)
        · rw [hcoords.2.1]
          have h := hlin ![1, 1, -1, -1] (fun x => by fin_cases x <;> simp)
          convert h using 1; simp; ring
        · rw [hcoords.2.2.1]
          have h := hlin ![1, -1, 1, -1] (fun x => by fin_cases x <;> simp)
          convert h using 1; simp; ring
        · rw [hcoords.2.2.2]
          have h := hlin ![1, -1, -1, 1] (fun x => by fin_cases x <;> simp)
          convert h using 1; simp; ring
      · right; right
        -- v ∈ Saxis: v = s • stdVec c with s = ±2 -> w ∈ Sspin
        have hvS : v ∈ S := (hmem_S_iff v).mpr (Or.inr (Or.inl ⟨hsum, hall⟩))
        have hv_axis : v ∈ Saxis := by
          rcases Finset.mem_union.mp hvS with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exfalso
              obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
              rw [mem_signedPairs_iff] at hu
              obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hu
              have hne : a ≠ b := fun h => by subst h; omega
              have h8 : ∑ t : Fin 4, ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) t ^ 2 = 8 := by
                have hsq : ∀ t : Fin 4, ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) t ^ 2 =
                    (if t = a then 4 else 0) + (if t = b then 4 else 0) := fun t => by
                  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec]
                  by_cases hta : t = a <;> by_cases htb : t = b
                  · subst hta htb; exact absurd rfl hne
                  · subst hta; simp [if_neg htb]; rcases hs₁ with rfl | rfl <;> norm_num
                  · subst htb; simp [if_neg hta]; rcases hs₂ with rfl | rfl <;> norm_num
                  · simp [if_neg hta, if_neg htb]
                simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq']
                simp; norm_num
              linarith
            · exact h2
          · exfalso
            have hpm : ∀ t : Fin 4, v t = -1 ∨ v t = 1 := fun t => by simpa using Fintype.mem_piFinset.mp h3 t
            have h0 := hall 0; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
            rcases hpm 0 with h | h <;> rcases h0 with h' | h' | h' <;> linarith
        obtain ⟨⟨c, s⟩, hcs, rfl⟩ := Finset.mem_image.mp hv_axis
        have hs : s = -2 ∨ s = 2 := by simpa using hcs
        have hs2 : s / 2 = -1 ∨ s / 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hlin : ∀ (σ : Fin 4 → ℚ), (∀ x, σ x = -1 ∨ σ x = 1) →
            let y := (σ 0 * (s • stdVec c) 0 + σ 1 * (s • stdVec c) 1 +
                      σ 2 * (s • stdVec c) 2 + σ 3 * (s • stdVec c) 3) / 2
            y = -1 ∨ y = 1 := by
          intro σ hσ
          have hsum_eq :
              (σ 0 * (s • stdVec c) 0 + σ 1 * (s • stdVec c) 1 +
               σ 2 * (s • stdVec c) 2 + σ 3 * (s • stdVec c) 3) / 2 = σ c * (s / 2) := by
            have h1 : (∑ x : Fin 4, σ x * (s • stdVec c) x) / 2 = σ c * (s / 2) := by
              have hterm : ∀ x : Fin 4, σ x * (s • stdVec c) x =
                  if x = c then σ c * s else 0 := fun x => by
                simp only [Pi.smul_apply, smul_eq_mul, stdVec]
                split_ifs with hx <;> [ (subst hx; ring); ring ]
              simp_rw [hterm, Finset.sum_ite_eq']; simp; ring
            rw [← h1, Fin.sum_univ_four]
          change _ = -1 ∨ _ = 1
          rw [hsum_eq]
          exact hpm_mul _ _ (hσ c) hs2
        intro t
        have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> simp
        rcases ht with rfl | rfl | rfl | rfl
        · rw [hcoords.1]
          simpa using hlin ![1, 1, 1, 1] (fun x => by fin_cases x <;> simp)
        · rw [hcoords.2.1]
          have h := hlin ![1, 1, -1, -1] (fun x => by fin_cases x <;> simp)
          have heq : (s • stdVec c) 0 + (s • stdVec c) 1 - (s • stdVec c) 2 - (s • stdVec c) 3 =
              (![1, 1, -1, -1] : Fin 4 → ℚ) 0 * (s • stdVec c) 0 +
              (![1, 1, -1, -1] : Fin 4 → ℚ) 1 * (s • stdVec c) 1 +
              (![1, 1, -1, -1] : Fin 4 → ℚ) 2 * (s • stdVec c) 2 +
              (![1, 1, -1, -1] : Fin 4 → ℚ) 3 * (s • stdVec c) 3 := by simp; ring
          rw [heq]; exact h
        · rw [hcoords.2.2.1]
          have h := hlin ![1, -1, 1, -1] (fun x => by fin_cases x <;> simp)
          have heq : (s • stdVec c) 0 - (s • stdVec c) 1 + (s • stdVec c) 2 - (s • stdVec c) 3 =
              (![1, -1, 1, -1] : Fin 4 → ℚ) 0 * (s • stdVec c) 0 +
              (![1, -1, 1, -1] : Fin 4 → ℚ) 1 * (s • stdVec c) 1 +
              (![1, -1, 1, -1] : Fin 4 → ℚ) 2 * (s • stdVec c) 2 +
              (![1, -1, 1, -1] : Fin 4 → ℚ) 3 * (s • stdVec c) 3 := by simp; ring
          rw [heq]; exact h
        · rw [hcoords.2.2.2]
          have h := hlin ![1, -1, -1, 1] (fun x => by fin_cases x <;> simp)
          have heq : (s • stdVec c) 0 - (s • stdVec c) 1 - (s • stdVec c) 2 + (s • stdVec c) 3 =
              (![1, -1, -1, 1] : Fin 4 → ℚ) 0 * (s • stdVec c) 0 +
              (![1, -1, -1, 1] : Fin 4 → ℚ) 1 * (s • stdVec c) 1 +
              (![1, -1, -1, 1] : Fin 4 → ℚ) 2 * (s • stdVec c) 2 +
              (![1, -1, -1, 1] : Fin 4 → ℚ) 3 * (s • stdVec c) 3 := by simp; ring
          rw [heq]; exact h
      · -- v ∈ Sspin: d = (v 0 - v 1 - v 2 - v 3) / 2 ∈ {-2, -1, 0, 1, 2}
        let d := ∑ x : Fin 4, α' 3 x * v x
        have hd_cases : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by
          have hd_eq : d = (v 0 - v 1 - v 2 - v 3) / 2 := hdot3
          rw [hd_eq]
          rcases hspin 0 with h0 | h0 <;> rcases hspin 1 with h1 | h1 <;>
            rcases hspin 2 with h2 | h2 <;> rcases hspin 3 with h3 | h3 <;>
            (rw [h0, h1, h2, h3]; norm_num)
        have hα3_pm : ∀ t : Fin 4, α 3 t = -1 ∨ α 3 t = 1 := fun t => by
          fin_cases t <;> simp [α]
        have hsum4 : ∑ t : Fin 4, v t ^ 2 = 4 := by
          have hsq : ∀ t : Fin 4, v t ^ 2 = 1 := fun t => by rcases hspin t with h | h <;> (rw [h]; norm_num)
          simp [hsq]
        have hle1 : ∀ t : Fin 4, -1 ≤ v t ∧ v t ≤ 1 := fun t => by
          rcases hspin t with h | h <;> (rw [h]; norm_num)
        rcases hd_cases with hd | hd | hd | hd | hd
        · -- d = -2 -> v = -α 3 -> w = -v ∈ Sspin
          right; right
          have hv_eq : v 0 = -1 ∧ v 1 = 1 ∧ v 2 = 1 ∧ v 3 = 1 := by
            have hd_eq : (v 0 - v 1 - v 2 - v 3) / 2 = -2 := hdot3.symm.trans hd
            have h0 := hle1 0; have h1 := hle1 1; have h2 := hle1 2; have h3 := hle1 3
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          intro t
          have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> simp
          rcases ht with rfl | rfl | rfl | rfl
          · rw [hcoords.1, hv_eq.1, hv_eq.2.1, hv_eq.2.2.1, hv_eq.2.2.2]; norm_num
          · rw [hcoords.2.1, hv_eq.1, hv_eq.2.1, hv_eq.2.2.1, hv_eq.2.2.2]; norm_num
          · rw [hcoords.2.2.1, hv_eq.1, hv_eq.2.1, hv_eq.2.2.1, hv_eq.2.2.2]; norm_num
          · rw [hcoords.2.2.2, hv_eq.1, hv_eq.2.1, hv_eq.2.2.1, hv_eq.2.2.2]; norm_num
        · -- d = -1 -> w t = v t + α 3 t ∈ {-2, 0, 2} -> w ∈ Saxis
          right; left; refine ⟨hnorm.trans hsum4, fun t => ?_⟩
          have hwt : w t = v t + α 3 t := by
            change v t - d * α 3 t = v t + α 3 t; rw [hd]; ring
          rw [hwt]
          exact hpm_add _ _ (hspin t) (hα3_pm t)
        · -- d = 0 -> w = v ∈ Sspin
          right; right; intro t
          have hwt : w t = v t := by change v t - d * α 3 t = v t; rw [hd]; ring
          rw [hwt]; exact hspin t
        · -- d = 1 -> w t = v t - α 3 t ∈ {-2, 0, 2} -> w ∈ Saxis
          right; left; refine ⟨hnorm.trans hsum4, fun t => ?_⟩
          have hwt : w t = v t + (-α 3 t) := by
            change v t - d * α 3 t = v t + -α 3 t; rw [hd]; ring
          rw [hwt]
          refine hpm_add _ _ (hspin t) ?_
          rcases hα3_pm t with h | h <;> (rw [h]; norm_num)
        · -- d = 2 -> v = α 3 -> w = -v ∈ Sspin
          right; right
          have hv_eq : v 0 = 1 ∧ v 1 = -1 ∧ v 2 = -1 ∧ v 3 = -1 := by
            have hd_eq : (v 0 - v 1 - v 2 - v 3) / 2 = 2 := hdot3.symm.trans hd
            have h0 := hle1 0; have h1 := hle1 1; have h2 := hle1 2; have h3 := hle1 3
            exact ⟨by linarith, by linarith, by linarith, by linarith⟩
          intro t
          have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by fin_cases t <;> simp
          rcases ht with rfl | rfl | rfl | rfl
          · rw [hcoords.1, hv_eq.1, hv_eq.2.1, hv_eq.2.2.1, hv_eq.2.2.2]; norm_num
          · rw [hcoords.2.1, hv_eq.1, hv_eq.2.1, hv_eq.2.2.1, hv_eq.2.2.2]; norm_num
          · rw [hcoords.2.2.1, hv_eq.1, hv_eq.2.1, hv_eq.2.2.1, hv_eq.2.2.2]; norm_num
          · rw [hcoords.2.2.2, hv_eq.1, hv_eq.2.1, hv_eq.2.2.1, hv_eq.2.2.2]; norm_num
  exact (rootCard_bounds_of_model b e α α' L hL hpair S hS_base hS_neg hS_refl).1.trans hS_card

/-! #### Model 6: Types E_6, E_7, E_8 (`r ∈ {6, 7, 8}`, `Fintype.card ι ≤ 240`) -/

private def e8Alpha : Fin 8 → (Fin 8 → ℚ) :=
  ![ ![-1, 1, 1, -1, -1, -1, -1, -1],
     ![2, 2, 0, 0, 0, 0, 0, 0],
     ![0, -2, 2, 0, 0, 0, 0, 0],
     ![0, 0, -2, 2, 0, 0, 0, 0],
     ![0, 0, 0, -2, 2, 0, 0, 0],
     ![0, 0, 0, 0, -2, 2, 0, 0],
     ![0, 0, 0, 0, 0, -2, 2, 0],
     ![0, 0, 0, 0, 0, 0, -2, 2] ]

private def e8Alpha' : Fin 8 → Fin 8 → ℚ := fun j t => e8Alpha j t / 4

private def e8L : Fin 8 → Fin 8 → ℚ := fun i t =>
  let c0 : ℚ := if t.val = 0 then 1 / 2 else -1 / 2
  if i.val = 0 then c0
  else if i.val = 1 then (if t.val = 0 then 1 / 2 else 0) + c0 / 2
  else if i.val = 2 then (if 2 ≤ t.val then 1 / 2 else 0) + 2 * c0
  else (if i.val ≤ t.val then 1 / 2 else 0) + ((8 - i.val : ℚ) / 2) * c0

private lemma e8L_mul_alpha (i j : Fin 8) :
    ∑ t : Fin 8, e8L i t * e8Alpha j t = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> (simp [e8L, e8Alpha, Fin.sum_univ_eight]; try norm_num)

private lemma e8Alpha'_mul_alpha (i j : Fin 8) :
    ∑ t : Fin 8, e8Alpha' j t * e8Alpha i t =
      if i = j then 2
      else if (i.val = 0 ∧ j.val = 3) ∨ (j.val = 0 ∧ i.val = 3) ∨
              (1 ≤ i.val ∧ i.val + 1 = j.val) ∨ (1 ≤ j.val ∧ j.val + 1 = i.val) then -1
      else 0 := by
  fin_cases i <;> fin_cases j <;> (simp [e8Alpha, e8Alpha', Fin.sum_univ_eight]; try norm_num)

private def e8S1 : Finset (Fin 8 → ℚ) := (signedPairs 8).image (fun v => (2 : ℚ) • v)

private def e8S2 : Finset (Fin 8 → ℚ) :=
  (Fintype.piFinset fun _ : Fin 8 => ({(-1 : ℚ), 1} : Finset ℚ)).filter
    (fun v => ∑ t : Fin 8, v t ∈ ({(-8 : ℚ), -4, 0, 4, 8} : Finset ℚ))

private def e8S : Finset (Fin 8 → ℚ) := e8S1 ∪ e8S2

private lemma e8S2_mem (v : Fin 8 → ℚ) : v ∈ e8S2 ↔
    (∀ t, v t = -1 ∨ v t = 1) ∧ ∃ k : ℤ, ∑ t : Fin 8, v t = 4 * (k : ℚ) := by
  simp only [e8S2, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hpm, hsum⟩
    refine ⟨hpm, ?_⟩
    rcases hsum with h | h | h | h | h
    · exact ⟨-2, by rw [h]; norm_num⟩
    · exact ⟨-1, by rw [h]; norm_num⟩
    · exact ⟨0, by rw [h]; norm_num⟩
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨2, by rw [h]; norm_num⟩
  · rintro ⟨hpm, k, hk⟩
    refine ⟨hpm, ?_⟩
    have hlo : (-8 : ℚ) ≤ ∑ t : Fin 8, v t := by
      calc (-8 : ℚ) = ∑ _ : Fin 8, (-1 : ℚ) := by simp
        _ ≤ ∑ t : Fin 8, v t := Finset.sum_le_sum fun t _ => by rcases hpm t with h | h <;> (rw [h]; try norm_num)
    have hhi : ∑ t : Fin 8, v t ≤ (8 : ℚ) := by
      calc ∑ t : Fin 8, v t ≤ ∑ _ : Fin 8, (1 : ℚ) := Finset.sum_le_sum fun t _ => by rcases hpm t with h | h <;> (rw [h]; try norm_num)
        _ = 8 := by simp
    have hk_lo : (-2 : ℤ) ≤ k := by exact_mod_cast (by linarith : (-2 : ℚ) ≤ (k : ℚ))
    have hk_hi : k ≤ (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℚ) ≤ (2 : ℚ))
    have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> (rw [hk]; norm_num)

private lemma e8S_card : e8S.card ≤ 240 := by
  have hS1_card : e8S1.card ≤ 112 := by
    calc e8S1.card ≤ (signedPairs 8).card := Finset.card_image_le
      _ = 112 := by rw [card_signedPairs]
  have hS2_card : e8S2.card ≤ 128 := by
    let proj : (Fin 8 → ℚ) → (Fin 7 → ℚ) := fun v t => v ⟨t.val, by omega⟩
    have hproj_inj : Set.InjOn proj (e8S2 : Set (Fin 8 → ℚ)) := by
      intro u hu v hv heq
      obtain ⟨hupm, ku, hku⟩ := (e8S2_mem u).mp hu
      obtain ⟨hvpm, kv, hkv⟩ := (e8S2_mem v).mp hv
      have h06 : ∀ t : Fin 8, t.val < 7 → u t = v t := fun t ht =>
        congrFun heq ⟨t.val, ht⟩
      have hsum_diff : u 7 - v 7 = 4 * ((ku - kv : ℤ) : ℚ) := by
        have hsu : ∑ t : Fin 8, u t = (∑ t : Fin 7, u ⟨t.val, by omega⟩) + u 7 := by
          rw [Fin.sum_univ_castSucc]; rfl
        have hsv : ∑ t : Fin 8, v t = (∑ t : Fin 7, v ⟨t.val, by omega⟩) + v 7 := by
          rw [Fin.sum_univ_castSucc]; rfl
        have hpre : ∑ t : Fin 7, u ⟨t.val, by omega⟩ = ∑ t : Fin 7, v ⟨t.val, by omega⟩ :=
          Finset.sum_congr rfl fun t _ => h06 ⟨t.val, by omega⟩ t.2
        push_cast
        linarith
      have hu7 : u 7 = -1 ∨ u 7 = 1 := hupm 7
      have hv7 : v 7 = -1 ∨ v 7 = 1 := hvpm 7
      have h7 : u 7 = v 7 := by
        rcases hu7 with h1 | h1 <;> rcases hv7 with h2 | h2
        · rw [h1, h2]
        · exfalso; rw [h1, h2] at hsum_diff
          have hZ : 4 * (ku - kv) = -2 := by exact_mod_cast (by linarith : (4 * ((ku - kv : ℤ) : ℚ)) = -2)
          omega
        · exfalso; rw [h1, h2] at hsum_diff
          have hZ : 4 * (ku - kv) = 2 := by exact_mod_cast (by linarith : (4 * ((ku - kv : ℤ) : ℚ)) = 2)
          omega
        · rw [h1, h2]
      ext t
      by_cases ht : t.val < 7
      · exact h06 t ht
      · have ht7 : t = 7 := Fin.ext (by omega)
        rw [ht7, h7]
    have hsub : e8S2.image proj ⊆ Fintype.piFinset fun _ : Fin 7 => ({(-1 : ℚ), 1} : Finset ℚ) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact Fintype.mem_piFinset.mpr fun t => Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 ⟨t.val, by omega⟩
    calc e8S2.card = (e8S2.image proj).card := (Finset.card_image_of_injOn hproj_inj).symm
      _ ≤ (Fintype.piFinset fun _ : Fin 7 => ({(-1 : ℚ), 1} : Finset ℚ)).card := Finset.card_le_card hsub
      _ = 128 := by rw [Fintype.card_piFinset]; decide
  exact (Finset.card_union_le e8S1 e8S2).trans (by omega)

private lemma e8S1_mem (v : Fin 8 → ℚ) : v ∈ e8S1 ↔
    ∑ t : Fin 8, v t ^ 2 = 8 ∧ ∀ t, v t = -2 ∨ v t = 0 ∨ v t = 2 := by
  constructor
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [mem_signedPairs_iff] at hu
    obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hu
    have hne : a ≠ b := fun h => by subst h; omega
    refine ⟨?_, fun t => ?_⟩
    · have hsq : ∀ t : Fin 8, ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) t ^ 2 =
          if t = a then 4 else if t = b then 4 else 0 := fun t => by
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec]
        by_cases hta : t = a
        · subst hta; simp only [↓reduceIte, if_neg hne]; rcases hs₁ with rfl | rfl <;> norm_num
        · by_cases htb : t = b
          · subst htb; simp only [if_neg hta, ↓reduceIte]; rcases hs₂ with rfl | rfl <;> norm_num
          · simp only [if_neg hta, if_neg htb]; norm_num
      simp_rw [hsq, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      have hfa : (Finset.univ.filter fun x : Fin 8 => x = a).card = 1 := by
        simp [Finset.filter_eq']
      have hfb : ((Finset.univ.filter fun x : Fin 8 => ¬x = a).filter fun x => x = b).card = 1 := by
        have : (Finset.univ.filter fun x : Fin 8 => ¬x = a).filter (fun x => x = b) = {b} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨And.right, fun h => ⟨h ▸ hne.symm, h⟩⟩
        rw [this]; simp
      rw [hfa, hfb]; norm_num
    · simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec]
      by_cases hta : t = a
      · subst hta; rw [if_pos rfl, if_neg hne]; rcases hs₁ with rfl | rfl <;> norm_num
      · by_cases htb : t = b
        · subst htb; rw [if_neg hta, if_pos rfl]; rcases hs₂ with rfl | rfl <;> norm_num
        · rw [if_neg hta, if_neg htb]; norm_num
  · rintro ⟨hsum, hall⟩
    let nz := Finset.univ.filter fun t : Fin 8 => v t ≠ 0
    have hsq4 : ∀ t ∈ nz, v t ^ 2 = 4 := fun t ht => by
      have hne := (Finset.mem_filter.mp ht).2
      rcases hall t with h | h | h <;> [ (rw [h]; norm_num); exact absurd h hne; (rw [h]; norm_num) ]
    have hnz_card : nz.card = 2 := by
      have hsum_nz : ∑ t ∈ nz, v t ^ 2 = 8 := by
        rw [← hsum]
        refine Finset.sum_subset (Finset.subset_univ nz) fun t _ ht => ?_
        have ht0 : v t = 0 := by simp [nz] at ht; exact ht
        rw [ht0]; norm_num
      have hsum4 : ∑ t ∈ nz, v t ^ 2 = (nz.card : ℚ) * 4 := by
        rw [Finset.sum_congr rfl hsq4, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_nz] at hsum4
      have : (nz.card : ℚ) = 2 := by linarith
      exact_mod_cast this
    obtain ⟨a, b, hab_ne, hnz_eq⟩ := Finset.card_eq_two.mp hnz_card
    have hord : ∃ x y : Fin 8, x.val < y.val ∧ nz = {x, y} := by
      rcases lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with hlt | hgt
      · exact ⟨a, b, hlt, hnz_eq⟩
      · exact ⟨b, a, hgt, hnz_eq.trans (Finset.pair_comm a b)⟩
    obtain ⟨x, y, hxy, hnz_xy⟩ := hord
    have hxy_ne : x ≠ y := fun h => by subst h; omega
    have hx_mem : x ∈ nz := by rw [hnz_xy]; simp
    have hy_mem : y ∈ nz := by rw [hnz_xy]; simp
    have hx_nz : v x ≠ 0 := (Finset.mem_filter.mp hx_mem).2
    have hy_nz : v y ≠ 0 := (Finset.mem_filter.mp hy_mem).2
    have hvx : v x / 2 = -1 ∨ v x / 2 = 1 := by
      rcases hall x with h | h | h <;> [ (left; rw [h]; norm_num); exact absurd h hx_nz; (right; rw [h]; norm_num) ]
    have hvy : v y / 2 = -1 ∨ v y / 2 = 1 := by
      rcases hall y with h | h | h <;> [ (left; rw [h]; norm_num); exact absurd h hy_nz; (right; rw [h]; norm_num) ]
    refine Finset.mem_image.mpr ⟨(v x / 2) • stdVec x + (v y / 2) • stdVec y,
      (mem_signedPairs_iff _).mpr ⟨x, y, v x / 2, v y / 2, hxy, hvx, hvy, rfl⟩, ?_⟩
    ext t
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec]
    by_cases htx : t = x
    · subst htx; rw [if_pos rfl, if_neg hxy_ne]; ring
    · by_cases hty : t = y
      · subst hty; rw [if_neg htx, if_pos rfl]; ring
      · rw [if_neg htx, if_neg hty]
        have ht0 : t ∉ nz := by rw [hnz_xy]; simp [htx, hty]
        have hvt0 : v t = 0 := by simpa [nz] using ht0
        rw [hvt0]; ring

private lemma e8S_base (k : Fin 8) : e8Alpha k ∈ e8S := by
  fin_cases k
  · refine Finset.mem_union_right _ ((e8S2_mem _).mpr ⟨fun t => by fin_cases t <;> simp [e8Alpha],
      ⟨-1, by simp [e8Alpha, Fin.sum_univ_eight]; try norm_num⟩⟩)
  all_goals
    refine Finset.mem_union_left _ ((e8S1_mem _).mpr ⟨by simp [e8Alpha, Fin.sum_univ_eight]; try norm_num,
      fun t => by fin_cases t <;> simp [e8Alpha]⟩)

private lemma e8S_neg {v : Fin 8 → ℚ} (hv : v ∈ e8S) : -v ∈ e8S := by
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · rw [e8S1_mem] at hv1
    refine Finset.mem_union_left _ ((e8S1_mem _).mpr ⟨by simpa [neg_sq] using hv1.1, fun t => ?_⟩)
    rcases hv1.2 t with h | h | h <;> simp [h]
  · rw [e8S2_mem] at hv2
    obtain ⟨hpm, k, hk⟩ := hv2
    refine Finset.mem_union_right _ ((e8S2_mem _).mpr ⟨fun t => ?_, ⟨-k, ?_⟩⟩)
    · rcases hpm t with h | h <;> simp [h]
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hk, Int.cast_neg]; ring

private lemma e8_norm_refl (hj : Fin 8) (u : Fin 8 → ℚ) :
    ∑ t : Fin 8, (u t - (∑ x : Fin 8, e8Alpha' hj x * u x) * e8Alpha hj t) ^ 2 =
      ∑ t : Fin 8, u t ^ 2 := by
  have hα_sq : ∑ t : Fin 8, e8Alpha hj t ^ 2 = 8 := by
    fin_cases hj <;> (simp [e8Alpha, Fin.sum_univ_eight]; try norm_num)
  have hdot : ∑ t : Fin 8, e8Alpha' hj t * u t = (∑ t : Fin 8, e8Alpha hj t * u t) / 4 := by
    simp only [e8Alpha', div_mul_eq_mul_div, ← Finset.sum_div]
  set c := ∑ t : Fin 8, e8Alpha hj t * u t
  have hexp : ∀ t : Fin 8, (u t - (c / 4) * e8Alpha hj t) ^ 2 =
      u t ^ 2 - (c / 2) * (e8Alpha hj t * u t) + (c ^ 2 / 16) * e8Alpha hj t ^ 2 := fun t => by ring
  rw [hdot]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hα_sq]
  ring

private lemma e8S_refl0 {v : Fin 8 → ℚ} (hv : v ∈ e8S) :
    v - (∑ t : Fin 8, e8Alpha' 0 t * v t) • e8Alpha 0 ∈ e8S := by
  let c := ∑ x : Fin 8, e8Alpha' 0 x * v x
  let w := v - c • e8Alpha 0
  change w ∈ e8S
  have hsum_α0 : ∑ t : Fin 8, e8Alpha 0 t = -4 := by simp [e8Alpha, Fin.sum_univ_eight]; try norm_num
  have hα0_pm : ∀ t : Fin 8, e8Alpha 0 t = -1 ∨ e8Alpha 0 t = 1 := fun t => by fin_cases t <;> simp [e8Alpha]
  rcases Finset.mem_union.mp hv with hv1 | hv2
  · rw [e8S1_mem] at hv1
    have hc_cases : c = -1 ∨ c = 0 ∨ c = 1 := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ((e8S1_mem v).mpr hv1)
      rw [mem_signedPairs_iff] at hu
      obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hu
      have hc_eq : c = (e8Alpha 0 a * s₁ + e8Alpha 0 b * s₂) / 2 := by
        dsimp [c, e8Alpha']
        simp only [stdVec, mul_add, Finset.sum_add_distrib]
        have h1 : ∑ t : Fin 8, e8Alpha 0 t / 4 * (2 * (s₁ * (if t = a then 1 else 0))) =
            e8Alpha 0 a * s₁ / 2 := by
          have : ∀ t : Fin 8, e8Alpha 0 t / 4 * (2 * (s₁ * (if t = a then 1 else 0))) =
              if t = a then e8Alpha 0 a * s₁ / 2 else 0 := fun t => by
            split_ifs with ht <;> [ (subst ht; ring); ring ]
          simp_rw [this]; simp
        have h2 : ∑ t : Fin 8, e8Alpha 0 t / 4 * (2 * (s₂ * (if t = b then 1 else 0))) =
            e8Alpha 0 b * s₂ / 2 := by
          have : ∀ t : Fin 8, e8Alpha 0 t / 4 * (2 * (s₂ * (if t = b then 1 else 0))) =
              if t = b then e8Alpha 0 b * s₂ / 2 else 0 := fun t => by
            split_ifs with ht <;> [ (subst ht; ring); ring ]
          simp_rw [this]; simp
        rw [h1, h2]; ring
      rw [hc_eq]
      rcases hα0_pm a with ha | ha <;> rcases hα0_pm b with hb | hb <;>
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        (rw [ha, hb]; norm_num)
    rcases hc_cases with hc | hc | hc
    · refine Finset.mem_union_right _ ((e8S2_mem w).mpr ⟨?_, ?_⟩)
      · intro t
        have hwt : w t = v t + e8Alpha 0 t := by simp [w, hc]
        have hodd : w t = -3 ∨ w t = -1 ∨ w t = 1 ∨ w t = 3 := by
          rw [hwt]
          rcases hv1.2 t with h | h | h <;> rcases hα0_pm t with ha | ha <;>
            (rw [h, ha]; norm_num)
        have hwsq : ∑ x : Fin 8, w x ^ 2 = 8 := (e8_norm_refl 0 v).trans hv1.1
        have hge : w t ^ 2 + (7 : ℚ) ≤ ∑ x : Fin 8, w x ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
          have h7 : (7 : ℚ) ≤ ∑ x ∈ Finset.univ.erase t, w x ^ 2 := by
            have h1 : ∀ x ∈ Finset.univ.erase t, (1 : ℚ) ≤ w x ^ 2 := fun x _ => by
              have hwx : w x = v x + e8Alpha 0 x := by simp [w, hc]
              rw [hwx]
              rcases hv1.2 x with h | h | h <;> rcases hα0_pm x with ha | ha <;>
                (rw [h, ha]; norm_num)
            calc (7 : ℚ) = ∑ _ ∈ Finset.univ.erase t, (1 : ℚ) := by simp
              _ ≤ ∑ x ∈ Finset.univ.erase t, w x ^ 2 := Finset.sum_le_sum h1
          linarith
        rcases hodd with h | h | h | h
        · exfalso; rw [h, hwsq] at hge; norm_num at hge
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; rw [h, hwsq] at hge; norm_num at hge
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ((e8S1_mem v).mpr hv1)
        rw [mem_signedPairs_iff] at hu
        obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hu
        have hsum_v : ∑ t : Fin 8, ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) t = 2 * s₁ + 2 * s₂ := by
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec, mul_add,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          have ha : ∑ x : Fin 8, (if x = a then (1 : ℚ) else 0) = 1 := by simp
          have hb : ∑ x : Fin 8, (if x = b then (1 : ℚ) else 0) = 1 := by simp
          rw [ha, hb]; ring
        have hsum_w : ∑ t : Fin 8, w t = (2 * s₁ + 2 * s₂) - 4 := by
          have hw_eq : ∀ t : Fin 8, w t = ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) t + e8Alpha 0 t := fun t => by
            change _ - c * e8Alpha 0 t = _; rw [hc]; ring
          simp_rw [hw_eq, Finset.sum_add_distrib]
          rw [hsum_v, hsum_α0]; ring
        rw [hsum_w]
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
        · exact ⟨-2, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
        · exact ⟨-1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
    · have hwv : w = v := by simp [w, hc]
      rw [hwv]; exact hv
    · refine Finset.mem_union_right _ ((e8S2_mem w).mpr ⟨?_, ?_⟩)
      · intro t
        have hwt : w t = v t - e8Alpha 0 t := by simp [w, hc]
        have hodd : w t = -3 ∨ w t = -1 ∨ w t = 1 ∨ w t = 3 := by
          rw [hwt]
          rcases hv1.2 t with h | h | h <;> rcases hα0_pm t with ha | ha <;>
            (rw [h, ha]; norm_num)
        have hwsq : ∑ x : Fin 8, w x ^ 2 = 8 := (e8_norm_refl 0 v).trans hv1.1
        have hge : w t ^ 2 + (7 : ℚ) ≤ ∑ x : Fin 8, w x ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
          have h7 : (7 : ℚ) ≤ ∑ x ∈ Finset.univ.erase t, w x ^ 2 := by
            have h1 : ∀ x ∈ Finset.univ.erase t, (1 : ℚ) ≤ w x ^ 2 := fun x _ => by
              have hwx : w x = v x - e8Alpha 0 x := by simp [w, hc]
              rw [hwx]
              rcases hv1.2 x with h | h | h <;> rcases hα0_pm x with ha | ha <;>
                (rw [h, ha]; norm_num)
            calc (7 : ℚ) = ∑ _ ∈ Finset.univ.erase t, (1 : ℚ) := by simp
              _ ≤ ∑ x ∈ Finset.univ.erase t, w x ^ 2 := Finset.sum_le_sum h1
          linarith
        rcases hodd with h | h | h | h
        · exfalso; rw [h, hwsq] at hge; norm_num at hge
        · exact Or.inl h
        · exact Or.inr h
        · exfalso; rw [h, hwsq] at hge; norm_num at hge
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ((e8S1_mem v).mpr hv1)
        rw [mem_signedPairs_iff] at hu
        obtain ⟨a, b, s₁, s₂, hab, hs₁, hs₂, rfl⟩ := hu
        have hsum_v : ∑ t : Fin 8, ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) t = 2 * s₁ + 2 * s₂ := by
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, stdVec, mul_add,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          have ha : ∑ x : Fin 8, (if x = a then (1 : ℚ) else 0) = 1 := by simp
          have hb : ∑ x : Fin 8, (if x = b then (1 : ℚ) else 0) = 1 := by simp
          rw [ha, hb]; ring
        have hsum_w : ∑ t : Fin 8, w t = (2 * s₁ + 2 * s₂) + 4 := by
          have hw_eq : ∀ t : Fin 8, w t = ((2 : ℚ) • (s₁ • stdVec a + s₂ • stdVec b)) t - e8Alpha 0 t := fun t => by
            change _ - c * e8Alpha 0 t = _; rw [hc]; ring
          simp_rw [hw_eq, Finset.sum_sub_distrib]
          rw [hsum_v, hsum_α0]; ring
        rw [hsum_w]
        rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
        · exact ⟨0, by norm_num⟩
        · exact ⟨1, by norm_num⟩
        · exact ⟨1, by norm_num⟩
        · exact ⟨2, by norm_num⟩
  · rw [e8S2_mem] at hv2
    obtain ⟨hpm, kv, hkv⟩ := hv2
    have hvsq : ∑ t : Fin 8, v t ^ 2 = 8 := by
      have h1 : ∀ t : Fin 8, v t ^ 2 = 1 := fun t => by rcases hpm t with h | h <;> (rw [h]; norm_num)
      simp [h1]
    let dis := Finset.univ.filter fun t : Fin 8 => v t ≠ e8Alpha 0 t
    have hdot_dis : ∑ t : Fin 8, e8Alpha 0 t * v t = 8 - 2 * (dis.card : ℚ) := by
      have hterm : ∀ t : Fin 8, e8Alpha 0 t * v t = if t ∈ dis then -1 else 1 := fun t => by
        simp only [dis, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hα0_pm t with ha | ha <;> rcases hpm t with hb | hb <;>
          (rw [ha, hb]; norm_num)
      simp_rw [hterm]
      have h1 : ∑ t : Fin 8, (if t ∈ dis then (-1 : ℚ) else 1) =
          ∑ t : Fin 8, ((1 : ℚ) - if t ∈ dis then 2 else 0) :=
        Finset.sum_congr rfl fun t _ => by split_ifs <;> norm_num
      rw [h1, Finset.sum_sub_distrib]
      simp; ring
    have hdis_even : Even dis.card := by
      have hpar : ∀ t : Fin 8,
          (if v t = -1 then (1 : ℤ) else 0) + (if e8Alpha 0 t = -1 then 1 else 0) -
            (if t ∈ dis then 1 else 0) = 2 * (if v t = -1 ∧ e8Alpha 0 t = -1 then 1 else 0) := by
        intro t
        simp only [dis, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hpm t with h1 | h1 <;> rcases hα0_pm t with h2 | h2 <;>
          (rw [h1, h2]; norm_num)
      have hsum_par := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun t _ => hpar t
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_par
      have hv_neg : ((Finset.univ.filter fun t : Fin 8 => v t = -1).card : ℚ) = 4 - 2 * (kv : ℚ) := by
        have hterm : ∀ t : Fin 8, (1 : ℚ) - (if v t = -1 then 2 else 0) = v t := fun t => by
          rcases hpm t with h | h <;> (rw [h]; norm_num)
        have h1 : ∑ t : Fin 8, ((1 : ℚ) - if v t = -1 then 2 else 0) = 4 * (kv : ℚ) := by
          rw [← hkv]; exact Finset.sum_congr rfl fun t _ => hterm t
        rw [Finset.sum_sub_distrib] at h1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Finset.sum_ite] at h1
        norm_num at h1
        linarith
      have hv_neg_int : ∑ t : Fin 8, (if v t = -1 then (1 : ℤ) else 0) = 4 - 2 * kv := by
        have h1 : (∑ t : Fin 8, (if v t = -1 then (1 : ℤ) else 0) : ℚ) =
            ((Finset.univ.filter fun t : Fin 8 => v t = -1).card : ℚ) := by
          simp
        have h2 : ((∑ t : Fin 8, (if v t = -1 then (1 : ℤ) else 0) : ℤ) : ℚ) =
            ((4 - 2 * kv : ℤ) : ℚ) := by
          push_cast at h1 ⊢
          rw [h1, hv_neg]
        exact_mod_cast h2
      have hα_neg_int : ∑ t : Fin 8, (if e8Alpha 0 t = -1 then (1 : ℤ) else 0) = 6 := by
        rw [Fin.sum_univ_eight]
        have h0 : e8Alpha 0 0 = -1 := rfl
        have h1 : e8Alpha 0 1 = 1 := rfl
        have h2 : e8Alpha 0 2 = 1 := rfl
        have h3 : e8Alpha 0 3 = -1 := rfl
        have h4 : e8Alpha 0 4 = -1 := rfl
        have h5 : e8Alpha 0 5 = -1 := rfl
        have h6 : e8Alpha 0 6 = -1 := rfl
        have h7 : e8Alpha 0 7 = -1 := rfl
        rw [h0, h1, h2, h3, h4, h5, h6, h7]; norm_num
      have hdis_int : ∑ t : Fin 8, (if t ∈ dis then (1 : ℤ) else 0) = (dis.card : ℤ) := by
        simp
      rw [hv_neg_int, hα_neg_int, hdis_int] at hsum_par
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (dis.card : ℤ) = 2 * m :=
        ⟨5 - kv - ∑ t : Fin 8, if v t = -1 ∧ e8Alpha 0 t = -1 then (1 : ℤ) else 0, by linarith⟩
      refine ⟨dis.card / 2, by omega⟩
    have hdis_le : dis.card ≤ 8 := (Finset.card_le_univ dis).trans (by simp)
    have hc_eq : c = (8 - 2 * (dis.card : ℚ)) / 4 := by
      dsimp [c, e8Alpha']
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, hdot_dis]
    obtain ⟨m, hm⟩ := hdis_even
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl
    · have hc2 : c = 2 := by rw [hc_eq, hm]; norm_num
      have hveq : v = e8Alpha 0 := by
        ext t
        by_contra hne
        have hmem : t ∈ dis := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
        omega
      have hweq : w = -v := by
        ext t; change v t - c * e8Alpha 0 t = -v t; rw [hc2, hveq]; ring
      rw [hweq]; exact e8S_neg hv
    · have hc1 : c = 1 := by rw [hc_eq, hm]; norm_num
      refine Finset.mem_union_left _ ((e8S1_mem w).mpr ⟨(e8_norm_refl 0 v).trans hvsq, fun t => ?_⟩)
      have hwt : w t = v t - e8Alpha 0 t := by simp [w, hc1]
      rw [hwt]
      rcases hpm t with h1 | h1 <;> rcases hα0_pm t with h2 | h2 <;> (rw [h1, h2]; norm_num)
    · have hc0 : c = 0 := by rw [hc_eq, hm]; norm_num
      have hwv : w = v := by simp [w, hc0]
      rw [hwv]; exact hv
    · have hcm1 : c = -1 := by rw [hc_eq, hm]; norm_num
      refine Finset.mem_union_left _ ((e8S1_mem w).mpr ⟨(e8_norm_refl 0 v).trans hvsq, fun t => ?_⟩)
      have hwt : w t = v t + e8Alpha 0 t := by simp [w, hcm1]
      rw [hwt]
      rcases hpm t with h1 | h1 <;> rcases hα0_pm t with h2 | h2 <;> (rw [h1, h2]; norm_num)
    · have hcm2 : c = -2 := by rw [hc_eq, hm]; norm_num
      have hveq : v = -e8Alpha 0 := by
        ext t
        have hmem : t ∈ dis := by
          have hcard8 : dis.card = (Finset.univ : Finset (Fin 8)).card := by rw [hm]; simp
          rw [Finset.eq_univ_of_card dis hcard8]; exact Finset.mem_univ t
        have hne : v t ≠ e8Alpha 0 t := (Finset.mem_filter.mp hmem).2
        simp only [Pi.neg_apply]
        rcases hpm t with h1 | h1 <;> rcases hα0_pm t with h2 | h2 <;>
          (rw [h1, h2] at hne ⊢ <;> first | exact absurd rfl hne | norm_num)
      have hweq : w = -v := by
        ext t; change v t - c * e8Alpha 0 t = -v t; rw [hcm2, hveq]; simp; ring
      rw [hweq]; exact e8S_neg hv

private lemma e8S_refl (hj : Fin 8) {v : Fin 8 → ℚ} (hv : v ∈ e8S) :
    v - (∑ t : Fin 8, e8Alpha' hj t * v t) • e8Alpha hj ∈ e8S := by
  have hsw_case : ∀ (k a b : Fin 8),
      (∀ t : Fin 8, (v - (∑ x : Fin 8, e8Alpha' k x * v x) • e8Alpha k) t =
        v (Equiv.swap a b t)) →
      (v - (∑ x : Fin 8, e8Alpha' k x * v x) • e8Alpha k) ∈ e8S := by
    intro k a b hact
    have heq : v - (∑ x : Fin 8, e8Alpha' k x * v x) • e8Alpha k = v ∘ Equiv.swap a b :=
      funext hact
    rw [heq]
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rw [e8S1_mem] at hv1
      refine Finset.mem_union_left _ ((e8S1_mem _).mpr ⟨?_, fun t => hv1.2 _⟩)
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp (Equiv.swap a b) (fun x => v x ^ 2)]; exact hv1.1
    · rw [e8S2_mem] at hv2
      obtain ⟨hpm, km, hkm⟩ := hv2
      refine Finset.mem_union_right _ ((e8S2_mem _).mpr ⟨fun t => hpm _, ⟨km, ?_⟩⟩)
      simp only [Function.comp_apply]
      rw [Equiv.sum_comp (Equiv.swap a b) v]; exact hkm
  have hj_cases : hj = 0 ∨ hj = 1 ∨ hj = 2 ∨ hj = 3 ∨ hj = 4 ∨ hj = 5 ∨ hj = 6 ∨ hj = 7 := by
    fin_cases hj <;> simp
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact e8S_refl0 hv
  · have hact : ∀ t : Fin 8, (v - (∑ x : Fin 8, e8Alpha' 1 x * v x) • e8Alpha 1) t =
        if t = 0 then -v 1 else if t = 1 then -v 0 else v t := by
      intro t
      rw [Fin.sum_univ_eight]
      fin_cases t <;> (simp [e8Alpha, e8Alpha']; try ring)
    rw [funext hact]
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rw [e8S1_mem] at hv1
      refine Finset.mem_union_left _ ((e8S1_mem _).mpr ⟨?_, fun t => ?_⟩)
      · have h1 := e8_norm_refl 1 v
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hact
        simp_rw [hact] at h1
        exact h1.trans hv1.1
      · split_ifs
        · rcases hv1.2 1 with h | h | h <;> simp [h]
        · rcases hv1.2 0 with h | h | h <;> simp [h]
        · exact hv1.2 t
    · rw [e8S2_mem] at hv2
      obtain ⟨hpm, k, hk⟩ := hv2
      refine Finset.mem_union_right _ ((e8S2_mem _).mpr ⟨fun t => ?_, ?_⟩)
      · split_ifs
        · rcases hpm 1 with h | h <;> simp [h]
        · rcases hpm 0 with h | h <;> simp [h]
        · exact hpm t
      · have hsum_diff : (∑ t : Fin 8, if t = (0 : Fin 8) then -v 1 else if t = 1 then -v 0 else v t) =
            (∑ t : Fin 8, v t) - 2 * (v 0 + v 1) := by
          rw [Fin.sum_univ_eight, Fin.sum_univ_eight]; simp; ring
        rw [hsum_diff, hk]
        rcases hpm 0 with h0 | h0 <;> rcases hpm 1 with h1 | h1
        · exact ⟨k + 1, by rw [h0, h1]; push_cast; ring⟩
        · exact ⟨k, by rw [h0, h1]; ring⟩
        · exact ⟨k, by rw [h0, h1]; ring⟩
        · exact ⟨k - 1, by rw [h0, h1]; push_cast; ring⟩
  · exact hsw_case 2 1 2 (fun t => by rw [Fin.sum_univ_eight]; fin_cases t <;> (simp [e8Alpha, e8Alpha', Equiv.swap_apply_def]; try ring))
  · exact hsw_case 3 2 3 (fun t => by rw [Fin.sum_univ_eight]; fin_cases t <;> (simp [e8Alpha, e8Alpha', Equiv.swap_apply_def]; try ring))
  · exact hsw_case 4 3 4 (fun t => by rw [Fin.sum_univ_eight]; fin_cases t <;> (simp [e8Alpha, e8Alpha', Equiv.swap_apply_def]; try ring))
  · exact hsw_case 5 4 5 (fun t => by rw [Fin.sum_univ_eight]; fin_cases t <;> (simp [e8Alpha, e8Alpha', Equiv.swap_apply_def]; try ring))
  · exact hsw_case 6 5 6 (fun t => by rw [Fin.sum_univ_eight]; fin_cases t <;> (simp [e8Alpha, e8Alpha', Equiv.swap_apply_def]; try ring))
  · exact hsw_case 7 6 7 (fun t => by rw [Fin.sum_univ_eight]; fin_cases t <;> (simp [e8Alpha, e8Alpha', Equiv.swap_apply_def]; try ring))

private theorem card_roots_typeE {r : ℕ}
    (b : P.Base) (e : Fin r ≃ b.support)
    (hE : isCartanE r (Matrix.of fun i j => b.cartanMatrix (e i) (e j))) :
    Fintype.card ι ≤ 240 := by
  obtain ⟨hr, hEmat⟩ := hE
  have hr8 : r ≤ 8 := by rcases hr with rfl | rfl | rfl <;> omega
  let emb : Fin r → Fin 8 := Fin.castLE hr8
  let α : Fin r → (Fin 8 → ℚ) := fun i => e8Alpha (emb i)
  let α' : Fin r → Fin 8 → ℚ := fun j => e8Alpha' (emb j)
  let L : Fin r → Fin 8 → ℚ := fun i => e8L (emb i)
  have hL : ∀ i j : Fin r, ∑ t : Fin 8, L i t * α j t = if i = j then 1 else 0 := by
    intro i j
    have h := e8L_mul_alpha (emb i) (emb j)
    have hiff : (emb i = emb j) ↔ (i = j) :=
      ⟨fun heq => Fin.ext (by simpa [emb] using congrArg Fin.val heq), fun heq => heq ▸ rfl⟩
    simpa [L, α, hiff] using h
  have hpair : ∀ i j : Fin r, ∑ t : Fin 8, α' j t * α i t = (b.cartanMatrix (e i) (e j) : ℚ) := by
    intro i j
    have hM := hEmat i j
    simp only [Matrix.of_apply] at hM
    rw [hM]
    have h := e8Alpha'_mul_alpha (emb i) (emb j)
    have hiff : (emb i = emb j) ↔ (i = j) :=
      ⟨fun heq => Fin.ext (by simpa [emb] using congrArg Fin.val heq), fun heq => heq ▸ rfl⟩
    simpa [α, α', emb, hiff] using h
  exact (rootCard_bounds_of_model b e α α' L hL hpair e8S
    (fun i => e8S_base (emb i))
    (fun _ hv => e8S_neg hv)
    (fun j _ hv => e8S_refl (emb j) hv)).1.trans e8S_card

end GenericModel

end SolverF.H4.RootCount

namespace SolverF.H4

section Assembly

local instance {m : ℕ} : LieRing (Matrix (Fin m) (Fin m) ℝ) := LieRing.ofAssociativeRing

private theorem dim_bounds_of_simple_le_so
    (L : LieSubalgebra ℝ (Matrix (Fin 196883) (Fin 196883) ℝ))
    (hL : L ≤ LieAlgebra.Orthogonal.so (Fin 196883) ℝ)
    [LieAlgebra.IsSimple ℝ L] :
    Module.finrank ℝ L ≤ 248 ∨ IsSquare (Module.finrank ℝ L + 1) ∨
      ∃ k : ℕ, 2 * Module.finrank ℝ L = k * (k + 1) := by
  classical
  obtain ⟨L_C, _, _, _, _, _, H, _, b, hdim⟩ := exists_rootSystem_of_simple_le_so L hL
  have hL_pos : 0 < Module.finrank ℝ L := by
    have _ : Nontrivial L := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L)
        ⟨fun x y => Subsingleton.elim _ _⟩
    exact Module.finrank_pos
  have hHroot_ne : Nonempty H.root := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hcard0 : Fintype.card H.root = 0 := Fintype.card_eq_zero
    have hsup0 : b.support.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty b.support)
    omega
  have : Nonempty b.support := b.support_nonempty.to_subtype
  let C : Matrix b.support b.support ℤ := b.cartanMatrix
  have hdiag : ∀ i, C i i = 2 := b.cartanMatrix_apply_same
  have hle : ∀ i j, i ≠ j → C i j ≤ 0 := fun i j hij => b.cartanMatrix_le_zero_of_ne i j hij
  have hsym0 : ∀ i j, C i j = 0 ↔ C j i = 0 := fun _ _ => b.cartanMatrix_apply_eq_zero_iff_symm
  have hpos : ∃ d : b.support → ℤ, (∀ i, 0 < d i) ∧ (C * Matrix.diagonal d).PosDef :=
    b.exists_cartanMatrix_mul_diagaonal_posDef
  have hconn : (Dynkin.dynkinGraph C hsym0).Connected := by
    refine SimpleGraph.Connected.mk fun i j => ?_
    refine b.induction_on_cartanMatrix
      (fun k => (Dynkin.dynkinGraph C hsym0).Reachable i k)
      (SimpleGraph.Reachable.refl i) fun x y hx hne0 => ?_
    by_cases hxy : x = y
    · subst hxy; exact hx
    · refine hx.trans (SimpleGraph.Adj.reachable ?_)
      exact ⟨hxy, (hsym0 x y).not.mpr hne0⟩
  rcases Dynkin.classify_cartanMatrix hdiag hle hsym0 hpos hconn with
    ⟨r, e, hA⟩ | ⟨r, e, hB⟩ | ⟨r, e, hC⟩ | ⟨r, e, hD⟩ | ⟨e, hG2⟩ | ⟨e, hF4⟩ | ⟨r, e, hE⟩
  · -- Type A_r: dim = r + r * (r + 1), so dim + 1 = (r + 1) ^ 2
    have hr_card : b.support.card = r := by
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    have hroots : Fintype.card H.root = r * (r + 1) := RootCount.card_roots_typeA b e hA
    right; left
    refine ⟨r + 1, ?_⟩
    rw [hdim, hr_card, hroots]; ring
  · -- Type B_r: dim = r + 2 * r ^ 2, so 2 * dim = (2 * r) * (2 * r + 1)
    have hr_card : b.support.card = r := by
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    have hroots : Fintype.card H.root = 2 * r ^ 2 := RootCount.card_roots_typeB b e hB
    right; right
    refine ⟨2 * r, ?_⟩
    rw [hdim, hr_card, hroots]; ring
  · -- Type C_r (B_rᵀ): flip root system gives Type B_r with same support and root count
    have hr_card : b.support.card = r := by
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    have hflipC : ∀ i j : b.support, b.flip.cartanMatrix i j = b.cartanMatrix j i := fun i j => by
      apply FaithfulSMul.algebraMap_injective ℤ ℂ
      have h1 := b.flip.algebraMap_cartanMatrixIn_apply (S := ℤ) i j
      have h2 := b.algebraMap_cartanMatrixIn_apply (S := ℤ) j i
      exact h1.trans h2.symm
    have hBflip : Dynkin.isCartanB r (Matrix.of fun i j => b.flip.cartanMatrix (e i) (e j)) := by
      convert hC using 1
      ext i j
      simp only [Matrix.of_apply]
      exact hflipC (e i) (e j)
    have hroots : Fintype.card H.root = 2 * r ^ 2 := RootCount.card_roots_typeB b.flip e hBflip
    right; right
    refine ⟨2 * r, ?_⟩
    rw [hdim, hr_card, hroots]; ring
  · -- Type D_r (4 ≤ r): dim = r + 2 * r * (r - 1), so 2 * dim = (2 * r - 1) * (2 * r)
    have hr4 : 4 ≤ r := hD.1
    have hr_card : b.support.card = r := by
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    have hroots : Fintype.card H.root = 2 * r * (r - 1) := RootCount.card_roots_typeD b e hD
    right; right
    refine ⟨2 * r - 1, ?_⟩
    rw [hdim, hr_card, hroots]
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1]
    simp only [Nat.add_sub_cancel]
    ring
  · -- Type G_2: dim ≤ 2 + 12 = 14 ≤ 248
    have hr_card : b.support.card = 2 := by
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    have hroots : Fintype.card H.root ≤ 12 := RootCount.card_roots_typeG2 b e hG2
    left; omega
  · -- Type F_4: dim ≤ 4 + 48 = 52 ≤ 248
    have hr_card : b.support.card = 4 := by
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    have hroots : Fintype.card H.root ≤ 48 := RootCount.card_roots_typeF4 b e hF4
    left; omega
  · -- Type E_r (r ∈ {6, 7, 8}): dim ≤ 8 + 240 = 248
    have hr_card : b.support.card = r := by
      simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
    have hr8 : r ≤ 8 := by rcases hE.1 with rfl | rfl | rfl <;> omega
    have hroots : Fintype.card H.root ≤ 240 := RootCount.card_roots_typeE b e hE
    left; omega

end Assembly

end SolverF.H4

theorem OMA.solution : OMA.R_mo_464253_R1.H4 := by
  intro L hL
  exact ⟨fun hab => SolverF.H4.finrank_le_half_of_abelian_le_so L hL hab,
         fun _ => SolverF.H4.dim_bounds_of_simple_le_so L hL⟩
