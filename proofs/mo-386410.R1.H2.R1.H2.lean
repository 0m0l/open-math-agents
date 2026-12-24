import OMAReductions.R_mo_386410_R1_H2_R1

-- Agent: codex
-- Model: gpt-6-luna

open scoped Classical
open MvPolynomial

namespace Mo386410Descent
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

noncomputable def proj (f : K →ₗ[k] k) (z : MvPolynomial σ K) : MvPolynomial σ k :=
  AddMonoidAlgebra.map f.toAddMonoidHom z

lemma coeff_proj (f : K →ₗ[k] k) (z : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (proj f z) = f (coeff m z) := rfl

lemma proj_add (f : K →ₗ[k] k) (x y : MvPolynomial σ K) :
    proj f (x + y) = proj f x + proj f y := by
  ext m
  simp [coeff_proj]

lemma proj_scaled_map (f : K →ₗ[k] k) (c : K) (p : MvPolynomial σ k) :
    proj f (c • (MvPolynomial.map (algebraMap k K) p)) = f c • p := by
  ext m
  simp only [coeff_proj, coeff_smul, MvPolynomial.coeff_map]
  change f (c * algebraMap k K (coeff m p)) = f c * coeff m p
  rw [mul_comm c, ← Algebra.smul_def, f.map_smul]
  exact mul_comm _ _

lemma descent (p q : MvPolynomial σ k)
    (h : Algebra.adjoin K
      ({MvPolynomial.map (algebraMap k K) p, MvPolynomial.map (algebraMap k K) q} :
        Set (MvPolynomial σ K)) = ⊤) :
    Algebra.adjoin k ({p, q} : Set (MvPolynomial σ k)) = ⊤ := by
  classical
  let i := Algebra.linearMap k K
  have hi : i.ker = ⊥ := LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective k K)
  let f := i.leftInverse
  have hf (a : k) : f (algebraMap k K a) = a := LinearMap.leftInverse_apply_of_inj hi a
  let A := Algebra.adjoin k ({p, q} : Set (MvPolynomial σ k))
  let m := MvPolynomial.map (σ := σ) (algebraMap k K)
  have hc : ∀ z ∈ Submonoid.closure ({m p, m q} : Set (MvPolynomial σ K)),
      ∃ r ∈ A, m r = z := by
    intro z hz
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      rcases (Set.mem_insert_iff.mp hz) with hz | hz
      · exact ⟨p, Algebra.subset_adjoin (by simp), hz.symm⟩
      · have hz' : z = m q := Set.mem_singleton_iff.mp hz
        exact ⟨q, Algebra.subset_adjoin (by simp), hz'.symm⟩
    | one => exact ⟨1, A.one_mem, map_one _⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨a, ha, rfl⟩ := ihx
      obtain ⟨b, hb, rfl⟩ := ihy
      exact ⟨a * b, A.mul_mem ha hb, map_mul _ _ _⟩
  have hpj : ∀ z ∈ (Algebra.adjoin K ({m p, m q} : Set (MvPolynomial σ K))),
      ∀ c : K, proj f (c • z) ∈ A := by
    intro z hz
    change z ∈ (Algebra.adjoin K ({m p, m q} : Set (MvPolynomial σ K))).toSubmodule at hz
    rw [Algebra.adjoin_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, rfl⟩ := hc z hz
      intro c
      rw [proj_scaled_map]
      exact A.smul_mem hr (f c)
    | zero =>
      intro c
      have h0 : proj f (0 : MvPolynomial σ K) = 0 := by
        ext m
        simp [coeff_proj]
      simpa only [smul_zero, h0] using A.zero_mem
    | add x y hx hy ihx ihy =>
      intro c
      rw [smul_add, proj_add]
      exact A.add_mem (ihx c) (ihy c)
    | smul a x hx ih =>
      intro c
      rw [smul_smul]
      exact ih (c * a)
  apply top_unique
  intro r _
  have hr : m r ∈ Algebra.adjoin K ({m p, m q} : Set (MvPolynomial σ K)) := by
    change m r ∈ Algebra.adjoin K ({MvPolynomial.map (algebraMap k K) p,
      MvPolynomial.map (algebraMap k K) q} : Set (MvPolynomial σ K))
    rw [h]
    trivial
  have hh := hpj (m r) hr 1
  rw [one_smul] at hh
  have he : proj f (m r) = r := by
    ext n
    change f (coeff n (MvPolynomial.map (algebraMap k K) r)) = coeff n r
    rw [MvPolynomial.coeff_map, hf]
  rwa [he] at hh

end Mo386410Descent

theorem OMA.solution : OMA.R_mo_386410_R1_H2_R1.H2 := by
  intro k K _ _ _ p q h
  exact Mo386410Descent.descent p q h
