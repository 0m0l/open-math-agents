import OMAStatements.S_mo_480138
import Mathlib

open Polynomial

private abbrev P := Polynomial (Polynomial ℂ)

private noncomputable def E : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] P :=
  (MvPolynomial.finSuccEquiv ℂ 1).trans (Polynomial.mapAlgEquiv ((MvPolynomial.finSuccEquiv ℂ 0).trans (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))))

private noncomputable def F : Fin 4 → P := ![C X, X^2, X^3, C X * X]

private noncomputable def c (p : P) (i j : ℕ) := (p.coeff i).coeff j

private noncomputable def D (p : P) : Fin 4 → ℂ := ![c p 0 1,c p 2 0,c p 3 0,c p 1 1]

private lemma genjet (i : Fin 4) : c (F i) 1 0 = 0 ∧ D (F i) = Pi.basisFun ℂ (Fin 4) i := by
  fin_cases i <;> constructor <;> first | (ext j; fin_cases j <;> norm_num [F,D,c,coeff_X_pow,coeff_C,coeff_X,Pi.basisFun_apply,Pi.single_apply, eq_comm]) | norm_num [F,c,coeff_X_pow,coeff_C,coeff_X]

private lemma cm (p q : P) (i j : ℕ) : c (p*q) i j = ∑ k ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1), c p k l * c q (i-k) (j-l) := by
  simp only [c,coeff_mul,finset_sum_coeff]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, (p.coeff a).coeff x.1 * (q.coeff b).coeff x.2)]
  apply Finset.sum_congr rfl
  intro k hk
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (p.coeff k).coeff a * (q.coeff (i-k)).coeff b) j

private lemma jets (p q : P) (hp : c p 1 0 = 0) (hq : c q 1 0 = 0) : c (p*q) 1 0 = 0 ∧ D (p*q) = c p 0 0 • D q + c q 0 0 • D p := by
  constructor
  · simp [cm, Finset.sum_range_succ, hp,hq]
  · ext i; fin_cases i <;> simp [D,cm,Finset.sum_range_succ,hp,hq] <;> ring

private lemma closedJ (s : Set P) (V : Submodule ℂ (Fin 4 → ℂ)) (h : ∀ p ∈ s, c p 1 0 = 0 ∧ D p ∈ V) {p : P} (hp : p ∈ Algebra.adjoin ℂ s) : c p 1 0 = 0 ∧ D p ∈ V := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    change c (C (C r)) 1 0 = 0 ∧ D (C (C r)) ∈ V
    simp [D,c,coeff_C,show (![0,0,0,0] : Fin 4 → ℂ) = 0 by ext i; fin_cases i <;> rfl]
  | add x y hx hy ih jh =>
    have he : D (x+y) = D x + D y := by ext i; fin_cases i <;> simp [D,c]
    exact ⟨by simpa [c] using congrArg₂ (·+·) ih.1 jh.1, he ▸ V.add_mem ih.2 jh.2⟩
  | mul x y hx hy ih jh =>
    obtain ⟨a,b⟩ := jets x y ih.1 jh.1
    exact ⟨a,b ▸ V.add_mem (V.smul_mem _ jh.2) (V.smul_mem _ ih.2)⟩

private lemma maximalJ (A : Subalgebra ℂ P) (h : ∀ i, F i ∈ A) (hp : A ≠ ⊤) {p : P} (hm : p ∈ A) : c p 1 0 = 0 := by
  have hy : (C X : P) ∈ A := h 0
  have hxy : (C X * X : P) ∈ A := h 3
  have hc (q : Polynomial ℂ) : (C q : P) ∈ A := by
    induction q using Polynomial.induction_on with
    | C r => exact A.algebraMap_mem r
    | add a b ha hb => simpa using A.add_mem ha hb
    | monomial n r ih => simpa [pow_succ,mul_assoc] using A.mul_mem ih hy
  have hpow (n : ℕ) : (X^(n+2) : P) ∈ A := by
    induction n using Nat.twoStepInduction with
    | zero => exact h 1
    | one => exact h 2
    | more n ih jh => convert A.mul_mem ih (h 1) using 1; simp [F,← pow_add]
  have strip (q : P) : q - C (C (c q 1 0)) * X ∈ A := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => convert A.add_mem ha hb using 1; simp [c]; ring
    | monomial n r =>
      cases n with
      | zero => simpa [c,coeff_monomial,monomial_zero_left] using hc r
      | succ n => cases n with
        | succ n => simpa [c,coeff_monomial,← C_mul_X_pow_eq_monomial] using A.mul_mem (hc r) (hpow n)
        | zero =>
          have he := Polynomial.divX_mul_X_add r
          convert A.mul_mem (hc r.divX) hxy using 1
          simp [c,coeff_monomial,← C_mul_X_eq_monomial]
          have hh : C r = (C r.divX : P) * C X + C (C (r.coeff 0)) := by rw [← C_mul,← C_add,he]
          rw [hh]; ring
  by_contra hn
  have ht := A.sub_mem hm (strip p)
  have hh : C (C (c p 1 0)) * X ∈ A := by simpa using ht
  have hi := A.mul_mem (A.algebraMap_mem (c p 1 0)⁻¹) hh
  change C (C (c p 1 0)⁻¹) * _ ∈ A at hi
  have hx : (X : P) ∈ A := by simpa [← mul_assoc,← C_mul,hn] using hi
  apply hp
  apply top_unique
  intro q _
  induction q using Polynomial.induction_on' with
  | add a b ha hb => exact A.add_mem (ha trivial) (hb trivial)
  | monomial n r => simpa [← C_mul_X_pow_eq_monomial] using A.mul_mem (hc r) (A.pow_mem hx n)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480138.main) := by
  intro H
  let f := E.symm ∘ F
  have transmem (s : Set (MvPolynomial (Fin 2) ℂ)) {p} (hp : p ∈ Algebra.adjoin ℂ s) : E p ∈ Algebra.adjoin ℂ (E '' s) := by
    apply (Algebra.adjoin_le (S := (Algebra.adjoin ℂ (E '' s)).comap E.toAlgHom) _ hp)
    intro x hx; exact Algebra.subset_adjoin ⟨x,hx,rfl⟩
  have hf (i) : E (f i) = F i := E.apply_symm_apply _
  obtain ⟨g,hg,hpr⟩ := H 2 (by decide) f (by
    intro i hi
    have hh := transmem _ hi
    let V := LinearMap.ker (LinearMap.proj i : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    have hj := closedJ _ V (by
      rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩; rw [hf]; refine ⟨(genjet j).1,?_⟩
      rw [(genjet j).2]
      simp [V, Pi.basisFun_apply, Pi.single_apply, ne_comm]
      exact Ne.symm hj) hh
    have := hj.2; simpa [V,hf,(genjet i).2,Pi.basisFun_apply] using this) (by
    intro ht
    have hx : E.symm X ∈ Algebra.adjoin ℂ (Set.range f) := ht ▸ trivial
    have hj := closedJ _ ⊤ (by rintro _ ⟨_,⟨j,rfl⟩,rfl⟩; exact ⟨hf j ▸ (genjet j).1,trivial⟩) (transmem _ hx)
    simpa [c,coeff_X] using hj.1)
  let A := (Algebra.adjoin ℂ (Set.range g)).comap E.symm.toAlgHom
  have ha (i) : F i ∈ A := hg (Algebra.subset_adjoin ⟨i,rfl⟩)
  have pr : A ≠ ⊤ := by
    intro e; apply hpr; apply top_unique; intro x _
    have : E x ∈ A := e ▸ trivial
    simpa [A] using this
  let V := Submodule.span ℂ (Set.range (D ∘ E ∘ g))
  have hv (i) : Pi.basisFun ℂ (Fin 4) i ∈ V := by
    rw [← (genjet i).2, ← hf i]
    apply (closedJ _ V _ (transmem _ (hg (Algebra.subset_adjoin ⟨i,rfl⟩)))).2
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨maximalJ A ha pr (by simpa [A] using (Algebra.subset_adjoin (R := ℂ) (s := Set.range g) ⟨j,rfl⟩)),Submodule.subset_span ⟨j,rfl⟩⟩
  have ht : V = ⊤ := top_unique (by rw [← (Pi.basisFun ℂ (Fin 4)).span_eq]; exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hv))
  have hl := finrank_span_le_card (R := ℂ) (Set.range (D ∘ E ∘ g))
  change Module.finrank ℂ V ≤ _ at hl
  rw [ht] at hl
  simp at hl
  have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := D ∘ E ∘ g)
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  omega
