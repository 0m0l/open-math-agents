import OMAStatements.S_mo_437123
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open AlgebraicGeometry CategoryTheory OMA.S_mo_437123
open scoped AlgebraicGeometry

universe u

section Algebra

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

private theorem det_zero_of_minors {k n : ℕ}
    (A : Matrix (Fin (k + n)) (Fin (k + n)) R)
    (h : ∀ r : Fin k ↪ Fin (k + n),
      Matrix.det (fun i j => A (r i) (j.castAdd n)) = 0) :
    A.det = 0 := by
  induction n with
  | zero =>
    simpa using h (Function.Embedding.refl _)
  | succ n ih =>
    rw [Matrix.det_succ_column A (Fin.last (k + n)), Finset.sum_eq_zero]
    intro i _
    have hz : (A.submatrix i.succAbove (Fin.last (k + n)).succAbove).det = 0 := by
      apply ih
      intro r
      simpa only [Matrix.submatrix_apply, Fin.succAbove_last_apply,
        Fin.castSucc_castAdd, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk] using h (r.trans ⟨i.succAbove, Fin.succAbove_right_injective⟩)
    rw [hz, mul_zero]

private theorem extendRows {k n : ℕ} (r : Fin k ↪ Fin (k + n)) :
    ∃ e : Fin k ⊕ Fin n ≃ Fin (k + n), ∀ i, e (.inl i) = r i := by
  classical
  let p : Fin (k + n) → Prop := fun i => i ∈ Set.range r
  let a : Fin k ≃ {i // p i} := Equiv.ofInjective r r.injective
  let e := Equiv.sumCompl p
  have hn : Fintype.card {i // ¬p i} = n := by
    have h := Fintype.card_congr e
    have ha := Fintype.card_congr a
    simp only [Fintype.card_sum, Fintype.card_fin] at h ha
    omega
  let b := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨(Equiv.sumCongr a b).trans e, fun _ => rfl⟩

private theorem minors_of_test {n k : ℕ}
    (h : DeterminantTest R M n)
    (q : (Fin (k + n) → R) →ₗ[R] M) (hq : Function.Surjective q) :
    minorIdeal q = ⊥ := by
  classical
  apply le_bot_iff.mp
  apply Ideal.span_le.mpr
  rintro _ ⟨r, v, hv, rfl⟩
  obtain ⟨e, he⟩ := extendRows r
  let I := Fin k ⊕ Fin n
  let D : Matrix I I R :=
    Matrix.fromBlocks (fun i j => v j (r i)) 0 (fun i j => v j (e (.inr i))) 1
  let B := Matrix.reindex e finSumFinEquiv D
  have hb : B.det = 0 := by
    apply h k q hq B (fun j => q (fun i => B i (j.natAdd k)))
    intro j
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    cases j with
    | inl j =>
      have col : (fun i => B i (finSumFinEquiv (.inl j))) = v j := by
        funext i
        obtain ⟨i, rfl⟩ := e.surjective i
        change D (e.symm (e i)) (finSumFinEquiv.symm (finSumFinEquiv (.inl j))) =
          v j (e i)
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        cases i with
        | inl i => exact congrArg (v j) (he i).symm
        | inr i => rfl
      rw [col, hv]
      exact Submodule.zero_mem _
    | inr j =>
      exact Submodule.subset_span ⟨j, by simp⟩
  have hd : D.det = 0 := by
    change (Matrix.reindex e finSumFinEquiv D).det = 0 at hb
    rw [Matrix.det_reindex] at hb
    exact (Units.map (Int.castRingHom R).toMonoidHom
      (Equiv.Perm.sign (finSumFinEquiv.trans e.symm))).isUnit.mul_right_eq_zero.mp hb
  have d : D.det = Matrix.det (fun i j => v j (r i)) := by
    calc
      D.det = (Matrix.of (fun i j => v j (r i))).det *
          (1 : Matrix (Fin n) (Fin n) R).det :=
        Matrix.det_fromBlocks_zero₁₂ _ _ _
      _ = _ := by simp only [Matrix.det_one, mul_one]; rfl
  simpa [RingHom.mem_ker, d] using hd

private theorem test_of_minors {n : ℕ}
    (h : ∀ (k : ℕ) (q : (Fin (k + n) → R) →ₗ[R] M),
      Function.Surjective q → minorIdeal q = ⊥) :
    DeterminantTest R M n := by
  classical
  intro k q hq B y hy
  choose x hx using fun i => hq (y i)
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun R).mp (hy j)
  let m := Fin (k + n)
  let L : Matrix m (Fin n) R := fun i j => x j i
  let C : Matrix (Fin n) m R := fun i j => c j i
  have hLC (j : m) : q (fun i => (L * C) i j) = q (fun i => B i j) := by
    have eq : (fun i => (L * C) i j) = ∑ l : Fin n, c j l • x l := by
      funext i
      rw [Matrix.mul_apply]
      simp [L, C, mul_comm]
    rw [eq, map_sum]
    simpa only [map_smul, hx] using hc j
  let K := B - L * C
  have hK (j : m) : q (fun i => K i j) = 0 := by
    change q ((fun i => B i j) - (fun i => (L * C) i j)) = 0
    rw [map_sub, hLC, sub_self]
  let e : m ⊕ Fin n ≃ Fin ((k + n) + n) := finSumFinEquiv
  let proj : (Fin ((k + n) + n) → R) →ₗ[R] (m → R) :=
    { toFun := fun v i => v (e (.inl i))
      map_add' := fun _ _ => rfl
      map_smul' := by intro a v; funext i; rfl }
  let q' := q.comp proj
  have hq' : Function.Surjective q' := by
    intro z
    obtain ⟨v, rfl⟩ := hq z
    refine ⟨fun j => Sum.elim v (fun _ => 0) (e.symm j), ?_⟩
    change q (fun i => Sum.elim v (fun _ => 0) (e.symm (e (.inl i)))) = q v
    simp
  let D := Matrix.fromBlocks K L (-C) (1 : Matrix (Fin n) (Fin n) R)
  let A := Matrix.reindex e e D
  have hA : A.det = 0 := by
    apply det_zero_of_minors (k := k + n) (n := n)
    intro r
    have hz : Matrix.det (fun i j => A (r i) (j.castAdd n)) ∈ minorIdeal q' := by
      apply Ideal.subset_span
      refine ⟨r, (fun j i => A i (j.castAdd n)), ?_, rfl⟩
      intro j
      change q (fun i => A (e (.inl i)) (j.castAdd n)) = 0
      simpa [A, D, Matrix.reindex_apply, show j.castAdd n = e (.inl j) by rfl] using hK j
    rw [h _ q' hq'] at hz
    exact hz
  let E := Matrix.fromBlocks (1 : Matrix m m R) (-L) 0 (1 : Matrix (Fin n) (Fin n) R)
  have hED : E * D = Matrix.fromBlocks B 0 (-C) (1 : Matrix (Fin n) (Fin n) R) := by
    simp [E, D, K, Matrix.fromBlocks_multiply]
  have hdet : D.det = 0 := by
    simpa only [A, Matrix.det_reindex_self] using hA
  have cut := congrArg Matrix.det hED
  simpa [Matrix.det_mul, hdet, Matrix.det_fromBlocks_zero₁₂] using cut.symm

end Algebra

theorem OMA.solution : type_of% @OMA.S_mo_437123.main := by
  intro S F n I hI T f
  have hlocal : HasDeterminantTest ((Scheme.Modules.pullback f).obj F) n ↔
      I.comap f = ⊥ := by
    constructor
    · intro h
      apply Scheme.IdealSheafData.ext
      funext U
      obtain ⟨⟨k, q, hq⟩, hEq⟩ := hI T f U
      exact (hEq k q hq).trans (minors_of_test (h U) q hq)
    · intro h U
      apply test_of_minors
      intro k q hq
      rw [← (hI T f U).2 k q hq, h]
      rfl
  have hker : I.comap f = ⊥ ↔ I ≤ f.ker := by
    rw [← le_bot_iff, (Scheme.IdealSheafData.map_gc f) I ⊥]
    change I ≤ Scheme.IdealSheafData.map ⊥ f ↔ I ≤ f.ker
    rw [Scheme.IdealSheafData.map_bot]
  rw [hlocal, hker]
  constructor
  · intro h
    have H : I.subschemeι.ker ≤ f.ker := by simpa using h
    refine ⟨IsClosedImmersion.lift I.subschemeι f H, IsClosedImmersion.lift_fac _ _ H, ?_⟩
    intro g hg
    apply (cancel_mono I.subschemeι).mp
    exact hg.trans (IsClosedImmersion.lift_fac _ _ H).symm
  · rintro ⟨g, hg, _⟩
    simpa only [I.ker_subschemeι, hg] using g.le_ker_comp I.subschemeι

