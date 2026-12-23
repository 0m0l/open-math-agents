import OMAStatements.S_arxiv_2309_01388
import Mathlib.Data.Finset.Lattice.Fold

open LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  let bound (i : Fin m) : ℕ := (1 - r i).toNat
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro n hn
  have generatorLift (i : Fin m) : ∃ p : Polynomial k,
      Polynomial.toLaurentAlg p = orbit n (g i) ∧
      Polynomial.aeval (0 : k) p = x₀ (g i) := by
    by_cases hx : x (g i) = 0
    · exact ⟨0, by simp [weights, hx], by simp [limitValue, hx]⟩
    by_cases hl : l i = 0
    · have hvalue : x₀ (g i) = x (g i) := by simpa [hl] using limitValue i
      have hr : r i = 0 := fixed i (hvalue ▸ hx)
      exact ⟨Polynomial.C (x (g i)), by simp [weights, hl, hr], by simp [hvalue]⟩
    have hbound : bound i ≤ n := (Finset.le_sup (f := bound) (Finset.mem_univ i)).trans hn
    have hl₀ := hasLimit i hx
    have hmul : (n : ℤ) ≤ (n : ℤ) * l i := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show 1 ≤ l i by omega) (Int.natCast_nonneg n)
    let e : ℤ := (n : ℤ) * l i + r i
    have he : 0 < e := by
      dsimp [bound] at hbound
      dsimp [e]
      omega
    refine ⟨Polynomial.monomial e.toNat (x (g i)), ?_, ?_⟩
    · rw [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_C_mul_T,
        Int.toNat_of_nonneg he.le, weights]
    · have hpos : 0 < e.toNat := by omega
      simp [Polynomial.aeval_monomial, zero_pow hpos.ne', limitValue, hl]
  let f : Polynomial k →ₐ[k] LaurentPolynomial k := Polynomial.toLaurentAlg
  have hle : Algebra.adjoin k (Set.range g) ≤ f.range.comap (orbit n) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, _⟩ := generatorLift i
    exact ⟨p, hp⟩
  have hmem (a : A) : orbit n a ∈ f.range :=
    hle (by rw [generates]; trivial)
  let e : Polynomial k ≃ₐ[k] f.range :=
    AlgEquiv.ofLeftInverse LaurentPolynomial.leftInverse_trunc_toLaurent
  let extension : A →ₐ[k] Polynomial k := e.symm.toAlgHom.comp ((orbit n).codRestrict f.range hmem)
  have hcomp : f.comp extension = orbit n := by
    apply AlgHom.ext
    intro a
    exact congrArg Subtype.val (e.apply_symm_apply ((orbit n).codRestrict f.range hmem a))
  refine ⟨extension, hcomp, AlgHom.ext_of_adjoin_eq_top generates ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨p, hp, hp₀⟩ := generatorLift i
  have hext : extension (g i) = p :=
    Polynomial.toLaurent_injective ((DFunLike.congr_fun hcomp (g i)).trans hp.symm)
  change Polynomial.aeval (0 : k) (extension (g i)) = x₀ (g i)
  rw [hext, hp₀]
