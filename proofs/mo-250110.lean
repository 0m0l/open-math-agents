import OMAStatements.S_mo_250110
import Mathlib

-- Credit: @pankajarm

open MvPolynomial OMA.S_mo_250110

noncomputable def OMA.x212w7eps (k : Type) [CommRing k] :
    MvPolynomial (Fin 2 × Fin 4) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval fun p => ![![1, 0, -X 3, -X 4], ![0, X 0, X 1, X 2]] p.1 p.2

noncomputable def OMA.x212w7L : (Fin 5 →₀ ℕ) →+ (Fin 5 →₀ ℕ) :=
  AddMonoidHom.id _ + (Finsupp.singleAddHom 0).comp
    ((Finsupp.applyAddHom 3) + (Finsupp.applyAddHom 4))

theorem OMA.x212w7_L_inj : Function.Injective OMA.x212w7L := by
  intro a b h
  have h3 := congrArg (fun c => c 3) h
  have h4 := congrArg (fun c => c 4) h
  simp [OMA.x212w7L] at h3 h4
  have : Finsupp.single (0 : Fin 5) (a 3 + a 4) = Finsupp.single 0 (b 3 + b 4) := by rw [h3, h4]
  simp only [OMA.x212w7L, AddMonoidHom.add_apply, AddMonoidHom.id_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, Finsupp.singleAddHom_apply, Finsupp.applyAddHom_apply] at h
  rw [this] at h
  exact add_right_cancel h

theorem OMA.x212w7_rel_ker (k : Type) [CommRing k] : pluckerHom k (pluckerRel k) = 0 := by
  simp [pluckerHom, pluckerRel]
  ring

theorem OMA.x212w7_mapX (k : Type) [CommRing k] (i : Fin 5) :
    AddMonoidAlgebra.mapDomain (⇑OMA.x212w7L) (X i : MvPolynomial (Fin 5) k) =
      monomial (OMA.x212w7L (Finsupp.single i 1)) 1 :=
  AddMonoidAlgebra.mapDomain_single

theorem OMA.x212w7_Phi (k : Type) [CommRing k] :
    ((OMA.x212w7eps k).comp (pluckerHom k)).comp (rename Fin.castSucc) =
      AddMonoidAlgebra.mapDomainAlgHom k k OMA.x212w7L := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  all_goals simp only [AlgHom.comp_apply, rename_X]
  all_goals simp [OMA.x212w7eps, pluckerHom]
  all_goals rw [OMA.x212w7_mapX]
  all_goals simp [OMA.x212w7L, X, monomial_mul]

theorem OMA.x212w7_Phi_inj (k : Type) [CommRing k] :
    Function.Injective (((OMA.x212w7eps k).comp (pluckerHom k)).comp (rename Fin.castSucc)) := by
  rw [OMA.x212w7_Phi]
  exact AddMonoidAlgebra.mapDomain_injective OMA.x212w7_L_inj

theorem OMA.x212w7_div (k : Type) [CommRing k] (f : MvPolynomial (Fin 6) k) :
    ∃ (N : ℕ) (q : MvPolynomial (Fin 6) k) (r : MvPolynomial (Fin 5) k),
      X 0 ^ N * f = q * pluckerRel k + rename Fin.castSucc r := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, C a, by simp⟩
  | add f g hf hg =>
    obtain ⟨N, q, r, h⟩ := hf
    obtain ⟨M, q', r', h'⟩ := hg
    refine ⟨N + M, X 0 ^ M * q + X 0 ^ N * q', X 0 ^ M * r + X 0 ^ N * r', ?_⟩
    simp only [map_add, map_mul, map_pow, rename_X, Fin.castSucc_zero]
    linear_combination (X 0 ^ M : MvPolynomial (Fin 6) k) * h + (X 0 ^ N : MvPolynomial (Fin 6) k) * h'
  | mul_X f i hf =>
    obtain ⟨N, q, r, h⟩ := hf
    induction i using Fin.lastCases with
    | last =>
      refine ⟨N + 1, q * X 0 * X 5 + rename Fin.castSucc r, r * (X 1 * X 4 - X 2 * X 3), ?_⟩
      have h5 : (Fin.last 5 : Fin 6) = 5 := rfl
      have c1 : (Fin.castSucc (1 : Fin 5) : Fin 6) = 1 := rfl
      have c2 : (Fin.castSucc (2 : Fin 5) : Fin 6) = 2 := rfl
      have c3 : (Fin.castSucc (3 : Fin 5) : Fin 6) = 3 := rfl
      have c4 : (Fin.castSucc (4 : Fin 5) : Fin 6) = 4 := rfl
      simp only [map_mul, map_sub, rename_X, c1, c2, c3, c4, h5]
      unfold pluckerRel
      unfold pluckerRel at h
      linear_combination (X 0 * X 5 : MvPolynomial (Fin 6) k) * h
    | cast j =>
      refine ⟨N, q * X (Fin.castSucc j), r * X j, ?_⟩
      simp only [map_mul, rename_X]
      linear_combination (X (Fin.castSucc j) : MvPolynomial (Fin 6) k) * h

theorem OMA.x212w7_ev0 (k : Type) [CommRing k] (h : MvPolynomial (Fin 6) k) :
    ∃ s, h = aeval (fun i : Fin 6 => if i = 0 then (0 : MvPolynomial (Fin 6) k) else X i) h +
      X 0 * s := by
  induction h using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨s', hs'⟩ := hg
    refine ⟨s + s', ?_⟩
    rw [map_add]
    linear_combination hs + hs'
  | mul_X f i hf =>
    obtain ⟨s, hs⟩ := hf
    by_cases hi : i = 0
    · subst hi
      refine ⟨f, ?_⟩
      simp
      ring
    · refine ⟨s * X i, ?_⟩
      simp only [map_mul, aeval_X, if_neg hi]
      linear_combination (X i : MvPolynomial (Fin 6) k) * hs

theorem OMA.x212w7_nzd (k : Type) [CommRing k] [IsDomain k] (g : MvPolynomial (Fin 6) k)
    (hg : X 0 * g ∈ Ideal.span {pluckerRel k}) : g ∈ Ideal.span {pluckerRel k} := by
  rw [Ideal.mem_span_singleton] at hg ⊢
  obtain ⟨h, hh⟩ := hg
  set e := aeval (R := k) (fun i : Fin 6 => if i = 0 then (0 : MvPolynomial (Fin 6) k) else X i)
  have he : e (X 0 * g) = e (pluckerRel k * h) := by rw [hh]
  have hrel : e (pluckerRel k) = X 2 * X 3 - X 1 * X 4 := by
    simp [e, pluckerRel]
    ring
  have hX0 : e (X 0) = 0 := by simp [e]
  rw [map_mul, map_mul, hX0, zero_mul, hrel] at he
  have hne : (X 2 * X 3 - X 1 * X 4 : MvPolynomial (Fin 6) k) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun i : Fin 6 => if i = 2 ∨ i = 3 then (1 : k) else 0)) h0
    simp at this
  have hz : e h = 0 := by
    rcases mul_eq_zero.1 he.symm with h1 | h1
    · exact absurd h1 hne
    · exact h1
  obtain ⟨s, hs⟩ := OMA.x212w7_ev0 k h
  have : e h = aeval (fun i : Fin 6 => if i = 0 then (0 : MvPolynomial (Fin 6) k) else X i) h := rfl
  rw [← this, hz, zero_add] at hs
  refine ⟨s, ?_⟩
  have hX : (X 0 : MvPolynomial (Fin 6) k) ≠ 0 := X_ne_zero 0
  apply mul_left_cancel₀ hX
  rw [hh, hs]; ring

theorem OMA.solution : type_of% @OMA.S_mo_250110.main := by
  intro k _ _
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    change pluckerHom k f = 0 at hf
    obtain ⟨N, q, r, h⟩ := OMA.x212w7_div k f
    have hr : r = 0 := by
      apply OMA.x212w7_Phi_inj k
      have := congrArg (fun p => OMA.x212w7eps k (pluckerHom k p)) h
      simp only [map_mul, map_add, hf, mul_zero, OMA.x212w7_rel_ker, map_zero, zero_add] at this
      simpa using this.symm
    rw [hr, map_zero, add_zero] at h
    have hmem : X 0 ^ N * f ∈ Ideal.span {pluckerRel k} := by
      rw [h]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    clear h
    induction N with
    | zero => simpa using hmem
    | succ N ih =>
      apply ih
      apply OMA.x212w7_nzd
      rw [← mul_assoc, ← pow_succ']
      exact hmem
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact OMA.x212w7_rel_ker k
