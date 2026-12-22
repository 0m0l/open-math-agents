import OMAStatements.S_mo_259231

/- Credit: @bigdegenenergy for the order-two case and the complementary split. -/

namespace OMA.R_mo_259231_R1

open OMA.S_mo_259231 (regularInvariants syzygyIdeal liftedPolynomial)

/-- In the quadratic regular action, specialize the invariant ring at the elementary
symmetric values of the pair of conjugate roots of `X² + 1`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = 2 →
    ∃ φ : regularInvariants G →ₐ[ℚ] ℚ,
      (∀ f : regularInvariants G,
        (f : MvPolynomial G ℚ) = MvPolynomial.esymm G ℚ 1 → φ f = 0) ∧
      (∀ f : regularInvariants G,
        (f : MvPolynomial G ℚ) = MvPolynomial.esymm G ℚ 2 → φ f = 1)

/-- Outside order two, the open remainder is an intrinsic rational-point problem on the
invariant ring. It does not depend on any choice of generators or lifts. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Fintype.card G ≠ 2 →
    ∃ (e : Fin (Fintype.card G) → regularInvariants G) (φ : regularInvariants G →ₐ[ℚ] ℚ),
      (∀ j, (e j : MvPolynomial G ℚ) = MvPolynomial.esymm G ℚ (j.val + 1)) ∧
      Irreducible ((Polynomial.X : Polynomial ℚ) ^ Fintype.card G +
        ∑ j : Fin (Fintype.card G),
          Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φ (e j)))

/-- Order two is special because all permutations are left translations. Thus the
fundamental theorem of symmetric polynomials gives independent coordinates `e₁,e₂`. -/
lemma quadraticInvariantPoint : H1 := by
  intro G _ _ hn
  classical
  have hsurj : Function.Surjective (Equiv.mulLeft : G → Equiv.Perm G) := by
    apply (Fintype.bijective_iff_injective_and_card _).2 _ |>.2
    refine ⟨?_, ?_⟩
    · intro a b hab
      simpa using congrArg (fun e : Equiv.Perm G => e 1) hab
    · rw [Fintype.card_perm, hn]
      decide
  have hsub : regularInvariants G ≤ MvPolynomial.symmetricSubalgebra G ℚ := by
    intro f hf
    apply (MvPolynomial.mem_symmetricSubalgebra f).2
    intro e
    obtain ⟨b, rfl⟩ := hsurj e
    exact (Algebra.mem_iInf.mp hf b :
      (MvPolynomial.rename (Equiv.mulLeft b)) f = f)
  let a : Fin 2 → ℚ := fun j => if j = 0 then 0 else 1
  let k := MvPolynomial.esymmAlgEquiv G ℚ hn
  let φ := (MvPolynomial.aeval a).comp (k.symm.toAlgHom.comp (Subalgebra.inclusion hsub))
  refine ⟨φ, ?_, ?_⟩
  · intro f hf
    have he : Subalgebra.inclusion hsub f =
        ⟨MvPolynomial.esymm G ℚ ((0 : Fin 2).val + 1), MvPolynomial.esymm_isSymmetric G ℚ _⟩ :=
      Subtype.ext hf
    change MvPolynomial.aeval a (k.symm (Subalgebra.inclusion hsub f)) = 0
    rw [he, MvPolynomial.esymmAlgEquiv_symm_apply]
    simp [a]
  · intro f hf
    have he : Subalgebra.inclusion hsub f =
        ⟨MvPolynomial.esymm G ℚ ((1 : Fin 2).val + 1), MvPolynomial.esymm_isSymmetric G ℚ _⟩ :=
      Subtype.ext hf
    change MvPolynomial.aeval a (k.symm (Subalgebra.inclusion hsub f)) = 1
    rw [he, MvPolynomial.esymmAlgEquiv_symm_apply]
    simp [a]

private lemma quadraticIrreducible : Irreducible ((Polynomial.X : Polynomial ℚ) ^ 2 + 1) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
    simp
  · intro x hx
    have h : x ^ 2 + 1 = 0 := by
      simpa [Polynomial.IsRoot] using hx
    linarith [sq_nonneg x]

private lemma quadraticCoefficients {n : ℕ} (hn : n = 2) (c : Fin n → ℚ)
    (h0 : ∀ j : Fin n, j.val + 1 = 1 → c j = 0)
    (h1 : ∀ j : Fin n, j.val + 1 = 2 → c j = 1) :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ n +
      ∑ j : Fin n, Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * c j)) := by
  subst n
  rw [Fin.sum_univ_two, h0 0 rfl, h1 1 rfl]
  change Irreducible ((Polynomial.X : Polynomial ℚ) ^ 2 +
    (Polynomial.monomial 1 ((-1 : ℚ) ^ 1 * 0) + Polynomial.monomial 0 ((-1 : ℚ) ^ 2 * 1)))
  simpa [Polynomial.monomial_zero_left] using quadraticIrreducible

private lemma renameInvariants {G K : Type*} [Group G] [Group K] (u : G ≃* K) :
    ∃ ρ : regularInvariants G →ₐ[ℚ] regularInvariants K,
      ∀ f : regularInvariants G,
        (ρ f : MvPolynomial K ℚ) = MvPolynomial.rename u.toEquiv (f : MvPolynomial G ℚ) := by
  let r : MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial K ℚ := MvPolynomial.rename u.toEquiv
  have hm (f : regularInvariants G) : r (f : MvPolynomial G ℚ) ∈ regularInvariants K := by
    apply Algebra.mem_iInf.mpr
    intro b
    have hcomm : (MvPolynomial.rename (Equiv.mulLeft b)).comp r =
        r.comp (MvPolynomial.rename (Equiv.mulLeft (u.symm b))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, r, MvPolynomial.rename_X]
      change MvPolynomial.X (b * u i) = (MvPolynomial.X (u (u.symm b * i)) : MvPolynomial K ℚ)
      rw [map_mul, u.apply_symm_apply]
    have hfix : (MvPolynomial.rename (Equiv.mulLeft (u.symm b))) (f : MvPolynomial G ℚ) = f :=
      Algebra.mem_iInf.mp f.property (u.symm b)
    change (MvPolynomial.rename (Equiv.mulLeft b)) (r (f : MvPolynomial G ℚ)) = r (f : MvPolynomial G ℚ)
    exact (DFunLike.congr_fun hcomm (f : MvPolynomial G ℚ)).trans (congrArg r hfix)
  exact ⟨(r.comp (regularInvariants G).val).codRestrict (regularInvariants K) hm, fun _ => rfl⟩

private lemma smallPoint (hquad : H1) (hother : H2) (K : Type) [Group K] [Fintype K]
    {n : ℕ} (hk : Fintype.card K = n) (c : Fin n → regularInvariants K)
    (hc : ∀ j, (c j : MvPolynomial K ℚ) = MvPolynomial.esymm K ℚ (j.val + 1)) :
    ∃ φ : regularInvariants K →ₐ[ℚ] ℚ,
      Irreducible ((Polynomial.X : Polynomial ℚ) ^ n +
        ∑ j : Fin n, Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φ (c j))) := by
  subst n
  by_cases hn : Fintype.card K = 2
  · obtain ⟨φ, h0, h1⟩ := hquad K hn
    refine ⟨φ, quadraticCoefficients hn _ ?_ ?_⟩
    · intro j hj
      exact h0 (c j) ((hc j).trans (congrArg (MvPolynomial.esymm K ℚ) hj))
    · intro j hj
      exact h1 (c j) ((hc j).trans (congrArg (MvPolynomial.esymm K ℚ) hj))
  · obtain ⟨e, φ, he, hirr⟩ := hother K hn
    have hE (j) : c j = e j := Subtype.ext ((hc j).trans (he j).symm)
    exact ⟨φ, by simpa only [hE] using hirr⟩

/- The invariant-ring point, composed with the homomorphism sending the parameter
variables to the chosen generators, kills the kernel and evaluates every lift correctly. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_259231.main := by
  intro hquad hother G _ _ m g hg s hs _
  let γ (i : Fin m) : regularInvariants G := ⟨g i, by
    rw [hg]
    exact Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let F : MvPolynomial (Fin m) ℚ →ₐ[ℚ] regularInvariants G := MvPolynomial.aeval γ
  have hF : (regularInvariants G).val.comp F = MvPolynomial.aeval g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [F, γ]
  have hval (p : MvPolynomial (Fin m) ℚ) : (F p : MvPolynomial G ℚ) = MvPolynomial.aeval g p :=
    DFunLike.congr_fun hF p
  -- A finite group has an isomorphic model in `Type`, where both hypotheses apply.
  let K : Type := Shrink.{0} G
  let u : G ≃* K := Shrink.mulEquiv.symm
  letI : Fintype K := Fintype.ofEquiv G u.toEquiv
  obtain ⟨ρ, hρ⟩ := renameInvariants u
  have hk : Fintype.card K = Fintype.card G := Fintype.card_congr u.toEquiv.symm
  obtain ⟨ψ, hψ⟩ := smallPoint hquad hother K hk (fun j => ρ (F (s j))) (by
    intro j
    rw [hρ, hval, ← hs j, MvPolynomial.rename_esymm])
  let φ : regularInvariants G →ₐ[ℚ] ℚ := ψ.comp ρ
  have hφ : Irreducible ((Polynomial.X : Polynomial ℚ) ^ Fintype.card G +
        ∑ j : Fin (Fintype.card G),
          Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φ (F (s j)))) := hψ
  let a : Fin m → ℚ := fun i => φ (γ i)
  have ha : φ.comp F = MvPolynomial.aeval a := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [a, F]
  have heval (p : MvPolynomial (Fin m) ℚ) : MvPolynomial.eval a p = φ (F p) := by
    rw [← MvPolynomial.aeval_eq_eval]
    exact (DFunLike.congr_fun ha p).symm
  refine ⟨a, ?_, ?_⟩
  · intro p hp
    have hz : MvPolynomial.aeval g p = 0 := hp
    have hzero : F p = 0 := Subtype.ext ((hval p).trans hz)
    rw [heval, hzero, map_zero]
  · have hmap : Polynomial.map (MvPolynomial.eval a) (liftedPolynomial s) =
        (Polynomial.X : Polynomial ℚ) ^ Fintype.card G +
          ∑ j : Fin (Fintype.card G),
            Polynomial.monomial j.rev.val ((-1) ^ (j.val + 1) * φ (F (s j))) := by
      simp [liftedPolynomial, Polynomial.map_sum, Polynomial.map_monomial, heval]
    rw [hmap]
    exact hφ

end OMA.R_mo_259231_R1
