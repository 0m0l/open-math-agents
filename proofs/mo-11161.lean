import OMAStatements.S_mo_11161
import Mathlib.Data.Finite.Perm

open OMA.S_mo_11161

namespace MonoProof

variable {ℓ n : ℕ}

lemma identity :
    monomialMat (fun _ : Fin n => (1 : rootsOfUnity ℓ ℂ)) (Equiv.refl _) = 1 := by
  ext i j
  simp [monomialMat, Matrix.one_apply, eq_comm]

lemma product (d e : Fin n → rootsOfUnity ℓ ℂ) (σ τ : Equiv.Perm (Fin n)) :
    monomialMat d σ * monomialMat e τ =
      monomialMat (fun i => d i * e (σ i)) (σ.trans τ) := by
  ext i j
  simp only [Matrix.mul_apply, monomialMat, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp [mul_ite]
  rfl

lemma adjoint [NeZero ℓ] (d : Fin n → rootsOfUnity ℓ ℂ) (σ : Equiv.Perm (Fin n)) :
    (monomialMat d σ).conjTranspose =
      monomialMat (fun i => (d (σ.symm i))⁻¹) σ.symm := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : j = σ.symm i
  · subst j
    simp only [monomialMat, Equiv.apply_symm_apply, if_true]
    exact Complex.conj_rootsOfUnity (d (σ.symm i)).property
  · have h' : i ≠ σ j := fun he => h (by rw [he, σ.symm_apply_apply])
    simp [monomialMat, h, h']

lemma uniqueData (d e : Fin n → rootsOfUnity ℓ ℂ) (σ τ : Equiv.Perm (Fin n))
    (h : monomialMat d σ = monomialMat e τ) : d = e ∧ σ = τ := by
  have he (i : Fin n) := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i (σ i)) h
  have hs : σ = τ := by
    apply Equiv.ext
    intro i
    by_contra hn
    have hz := he i
    simp only [monomialMat, if_true, if_neg hn] at hz
    exact (d i).val.ne_zero hz
  subst τ
  refine ⟨?_, rfl⟩
  funext i
  apply Subtype.ext
  apply Units.ext
  simpa only [monomialMat, if_true] using he i

lemma count [NeZero ℓ] :
    Nat.card (monomialGroup ℓ n) = ℓ ^ n * n.factorial := by
  let f : ((Fin n → rootsOfUnity ℓ ℂ) × Equiv.Perm (Fin n)) → monomialGroup ℓ n :=
    fun p => ⟨monomialMat p.1 p.2, p.1, p.2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨d, σ⟩ ⟨e, τ⟩ h
      obtain ⟨rfl, rfl⟩ := uniqueData d e σ τ (congrArg Subtype.val h)
      rfl
    · rintro ⟨A, d, σ, rfl⟩
      exact ⟨(d, σ), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fun,
    Nat.card_perm, Complex.card_rootsOfUnity, Nat.card_fin]

end MonoProof

open MonoProof

theorem OMA.solution : type_of% @OMA.S_mo_11161.main := by
  intro ℓ n inst
  refine ⟨?_, ⟨_, _, (MonoProof.identity (ℓ := ℓ) (n := n)).symm⟩, ?_, ?_, MonoProof.count⟩
  · rintro A ⟨d, σ, rfl⟩
    rw [adjoint, product, product]
    constructor <;> simpa using (MonoProof.identity (ℓ := ℓ) (n := n))
  · rintro A ⟨d, σ, rfl⟩ B ⟨e, τ, rfl⟩
    exact ⟨_, _, product d e σ τ⟩
  · rintro A ⟨d, σ, rfl⟩
    exact ⟨_, _, adjoint d σ⟩
