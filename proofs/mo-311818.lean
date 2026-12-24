import OMAStatements.S_mo_311818

open OMA.S_mo_311818
open Representation hiding prod

namespace OMA

variable {G : Type} [Group G] [Fintype G]
  {ι : Type} {V : ι → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
  (ρ : ∀ i, Representation ℂ G (V i))

private noncomputable def weight (i : ι) (x : G) : ℂ :=
  (Module.finrank ℂ (V i) : ℂ) / (Fintype.card G : ℂ) * (ρ i).character x⁻¹

-- The central character average is scalar by Schur's lemma. Its trace determines the scalar.
private theorem select [DecidableEq ι] (hirr : ∀ i, (ρ i).IsIrreducible)
    (hne : ∀ i j, i ≠ j → ¬ Nonempty ((ρ i).Equiv (ρ j))) (i j : ι) :
    (∑ x, weight ρ i x • ρ j x) = if i = j then 1 else 0 := by
  classical
  have hi := hirr i
  have hj := hirr j
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]; exact_mod_cast Fintype.card_ne_zero)
  let A : (ρ j).IntertwiningMap (ρ j) :=
    { toLinearMap := ∑ x, weight ρ i x • ρ j x
      isIntertwining' := by
        intro g
        ext v
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          map_sum, map_smul]
        symm
        apply Fintype.sum_equiv (MulAut.conj g).toEquiv
        intro x
        change weight ρ i x • ρ j g (ρ j x v) =
          weight ρ i (g * x * g⁻¹) • ρ j (g * x * g⁻¹) (ρ j g v)
        simp only [weight, mul_inv_rev, inv_inv, ← mul_assoc, char_conj]
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
          mul_assoc (g * x), inv_mul_cancel, mul_one] }
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ j)).surjective A
  have eq : (∑ x, weight ρ i x • ρ j x) = c • (1 : Module.End ℂ (V j)) :=
    congrArg IntertwiningMap.toLinearMap hc.symm
  have tr := congrArg (LinearMap.trace ℂ (V j)) eq
  simp only [map_sum, map_smul, LinearMap.trace_one, smul_eq_mul] at tr
  have key := char_orthonormal (ρ j) (ρ i)
  rw [Nat.card_eq_fintype_card] at key
  have val : c * (Module.finrank ℂ (V j) : ℂ) =
      (Module.finrank ℂ (V i) : ℂ) * (if Nonempty ((ρ i).Equiv (ρ j)) then 1 else 0) := by
    rw [← tr, ← key, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    simp only [weight, character, div_eq_mul_inv]
    ring
  rcases subsingleton_or_nontrivial (V j) with hsub | hV
  · exact Subsingleton.elim _ _
  have hd : (Module.finrank ℂ (V j) : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [eq]
  by_cases h : i = j
  · subst i
    rw [if_pos (show Nonempty ((ρ j).Equiv (ρ j)) from ⟨.refl _⟩), mul_one] at val
    have : c = 1 := mul_right_cancel₀ hd (by rw [val, one_mul])
    simp [this]
  · rw [if_neg (hne i j h), mul_zero] at val
    simp [h, (mul_eq_zero.mp val).resolve_right hd]

private noncomputable def col (i : ι) (a g : G) : ℂ := weight ρ i (g⁻¹ * a)

-- A column is the translated character, hence a sum of matrix coefficients.
private theorem col_mem (i : ι) (a : G) : col ρ i a ∈ coeff (ρ i) := by
  classical
  let b := Module.finBasis ℂ (V i)
  let φ (r : Fin (Module.finrank ℂ (V i))) := (b.coord r).comp (ρ i a⁻¹)
  have h : col ρ i a = ((Module.finrank ℂ (V i) : ℂ) / (Fintype.card G : ℂ)) •
      ∑ r, fun g => φ r (ρ i g (b r)) := by
    ext g
    simp only [col, weight, mul_inv_rev, inv_inv, character, map_mul,
      LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Matrix.diag_apply,
      LinearMap.toMatrix_apply, Module.End.mul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rfl
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ =>
    Submodule.subset_span ⟨b r, φ r, rfl⟩)

private theorem act [DecidableEq ι] (hirr : ∀ i, (ρ i).IsIrreducible)
    (hne : ∀ i j, i ≠ j → ¬ Nonempty ((ρ i).Equiv (ρ j))) (i j : ι)
    (f : G → ℂ) (hf : f ∈ coeff (ρ j)) (g : G) :
    ∑ a, f a * col ρ i a g = if i = j then f g else 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, φ, rfl⟩ := hf
    have h := congrArg (fun T : Module.End ℂ (V j) => φ (ρ j g (T v)))
      (select ρ hirr hne i j)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      smul_eq_mul] at h
    rw [← Fintype.sum_equiv (Equiv.mulLeft g) (fun x => weight ρ i x * φ (ρ j g (ρ j x v)))
        (fun a => φ (ρ j a v) * col ρ i a g) (by
          intro x
          change _ = φ (ρ j (g * x) v) * col ρ i (g * x) g
          simp only [col, inv_mul_cancel_left, map_mul, Module.End.mul_apply]
          exact mul_comm _ _)]
    rw [h]
    split <;> simp
  | zero => simp
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hv]
    split <;> simp
  | smul c u _ hu =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu]
    split <;> simp

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_311818.main := by
  classical
  intro G _ _ ι _ V _ _ _ ρ hirr hne
  -- Expand in columns. This makes the range constraint termwise.
  let P : (G × G → ℂ) →ₗ[ℂ] (G × G → ℂ) :=
    { toFun := fun F => ∑ i, ∑ a, ∑ b, F (a, b) • prod (col ρ i a) (col ρ i b)
      map_add' := by
        intro F H
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c F
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have ran (F) : P F ∈ tied ρ := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro a _
    apply Submodule.sum_mem
    intro b _
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨i, _, _, col_mem ρ i a, col_mem ρ i b, rfl⟩)
  have pair (i j) (f f' : G → ℂ) (hf : f ∈ coeff (ρ i)) (hf' : f' ∈ coeff (ρ j)) :
      P (prod f f') = if i = j then prod f f' else 0 := by
    ext p
    change (∑ k, ∑ a, ∑ b, prod f f' (a,b) • prod (col ρ k a) (col ρ k b)) p = _
    rw [Finset.sum_apply]
    have hs (k : ι) :
        (∑ a, ∑ b, prod f f' (a,b) • prod (col ρ k a) (col ρ k b)) p =
        (if k = i then f p.1 else 0) * (if k = j then f' p.2 else 0) := by
      rw [← act ρ hirr hne k i f hf p.1, ← act ρ hirr hne k j f' hf' p.2]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prod]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hs]
    by_cases h : i = j
    · simp [ite_mul, h, prod]
    · simp [ite_mul, h, Ne.symm h]
  have fix (F) (h : F ∈ tied ρ) : P F = F := by
    induction h using Submodule.span_induction with
    | mem F h =>
      obtain ⟨i, f, f', hf, hf', rfl⟩ := h
      exact (pair i i f f' hf hf').trans (if_pos rfl)
    | zero => exact map_zero _
    | add _ _ _ _ hf hg => rw [map_add, hf, hg]
    | smul _ _ _ hf => rw [map_smul, hf]
  refine ⟨P, ?_, LinearMap.ext (fun F => fix _ (ran F)), ran,
    fun i f f' hf hf' => (pair i i f f' hf hf').trans (if_pos rfl),
    fun i j h f f' hf hf' => (pair i j f f' hf hf').trans (if_neg h)⟩
  intro F p
  change (∑ i, ∑ a, ∑ b, F (a, b) • prod (col ρ i a) (col ρ i b)) p = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prod]
  symm
  apply Finset.sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Equiv.mulLeft p.1)
  intro x
  apply Fintype.sum_equiv (Equiv.mulLeft p.2)
  intro y
  change _ = F (p.1 * x, p.2 * y) * (col ρ i (p.1 * x) p.1 * col ρ i (p.2 * y) p.2)
  simp only [col, inv_mul_cancel_left, weight]
  ring
