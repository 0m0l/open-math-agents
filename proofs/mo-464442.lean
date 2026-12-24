import OMAStatements.S_mo_464442
import Mathlib

namespace OMA_H_S
open OMA.S_mo_464442 Matrix

variable {k : Type} [Field k]

lemma rk (A : Matrix (Fin 2) (Fin 3) k) :
    A.rank + Module.finrank k (LinearMap.ker A.mulVecLin) = 3 := by
  have := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simpa [Matrix.rank] using this

lemma surj (v : Fin 3 → k) (hv : v ≠ 0) : Function.Surjective (evalAt v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  intro w
  refine ⟨Matrix.of fun a b => if b = i then w a / v i else 0, ?_⟩
  ext a
  have hi' : v i ≠ 0 := hi
  simp [evalAt, Matrix.mulVec, dotProduct, ite_mul, div_mul_cancel₀ _ hi']

lemma inc_mk (A : Matrix (Fin 2) (Fin 3) k) (v : Fin 3 → k) (hv : v ≠ 0) :
    inIncidence A (Projectivization.mk k v hv) ↔ A.mulVec v = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k v hv
  unfold inIncidence
  rw [← ha, Units.smul_def, Matrix.mulVec_smul]
  rw [← Units.smul_def, smul_eq_zero_iff_eq]

lemma fib (A : Matrix (Fin 2) (Fin 3) k) (v : Fin 3 → k) (hv : v ≠ 0) (h : A.mulVec v = 0) :
    Nonempty (fiberOver A) := ⟨⟨Projectivization.mk k v hv, (inc_mk A v hv).2 h⟩⟩

lemma kerne (A : Matrix (Fin 2) (Fin 3) k) : ∃ v : Fin 3 → k, v ≠ 0 ∧ A.mulVec v = 0 := by
  have h1 := rk A
  have h2 : A.rank ≤ 2 := by
    simpa using A.rank_le_card_height
  have : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨v, h0, by simpa using hv⟩

lemma cross_ker (A : Matrix (Fin 2) (Fin 3) k) : A.mulVec (crossRow A) = 0 := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossRow] <;> ring

lemma cross_span (A : Matrix (Fin 2) (Fin 3) k) (h : crossRow A ≠ 0) (v : Fin 3 → k)
    (hv : A.mulVec v = 0) : ∃ c : k, v = c • crossRow A := by
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hi' : crossRow A i ≠ 0 := hi
  refine ⟨v i / crossRow A i, ?_⟩
  ext j
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi']
  fin_cases i <;> fin_cases j <;> simp [crossRow]
  · linear_combination (A 1 2) * e0 - (A 0 2) * e1
  · linear_combination (-(A 1 1)) * e0 + (A 0 1) * e1
  · linear_combination (-(A 1 2)) * e0 + (A 0 2) * e1
  · linear_combination (A 1 0) * e0 - (A 0 0) * e1
  · linear_combination (A 1 1) * e0 - (A 0 1) * e1
  · linear_combination (-(A 1 0)) * e0 + (A 0 0) * e1

lemma rank2_iff (A : Matrix (Fin 2) (Fin 3) k) : A.rank = 2 ↔ crossRow A ≠ 0 := by
  constructor
  · intro hr hc
    have hli : LinearIndependent k A.row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← A.rank_eq_finrank_span_row, hr]
      simp
    rw [Fintype.linearIndependent_iff] at hli
    have c0 := congrFun hc 0
    have c1 := congrFun hc 1
    have c2 := congrFun hc 2
    simp [crossRow] at c0 c1 c2
    have key : ∀ j, A 1 j = 0 ∧ A 0 j = 0 := by
      intro j
      have := hli ![A 1 j, -A 0 j] (by
        ext m
        simp [Fin.sum_univ_two, Matrix.row]
        fin_cases j <;> fin_cases m <;> simp
        all_goals first
          | ring1
          | linear_combination c0
          | linear_combination -c0
          | linear_combination c1
          | linear_combination -c1
          | linear_combination c2
          | linear_combination -c2)
      have a := this 0
      have b := this 1
      simp at a b
      exact ⟨a, b⟩
    have := hli ![1, 0] (by
      ext m
      simp [Fin.sum_univ_two, Matrix.row, (key m).2])
    simpa using this 0
  · intro h
    have h1 := rk A
    have h2 : A.rank ≤ 2 := by simpa using A.rank_le_card_height
    have : Module.finrank k (LinearMap.ker A.mulVecLin) ≤ 1 := by
      have hle : LinearMap.ker A.mulVecLin ≤ Submodule.span k {crossRow A} := by
        intro v hv
        obtain ⟨c, hc⟩ := cross_span A h v (by simpa using hv)
        rw [hc]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      exact (Submodule.finrank_mono hle).trans (by rw [finrank_span_singleton h])
    omega

lemma equivP (A : Matrix (Fin 2) (Fin 3) k)
    (h : Module.finrank k (LinearMap.ker A.mulVecLin) = 2) :
    Nonempty (fiberOver A ≃ Projectivization k (Fin 2 → k)) := by
  have e : (Fin 2 → k) ≃ₗ[k] LinearMap.ker A.mulVecLin :=
    LinearEquiv.ofFinrankEq _ _ (by simp [h])
  let f : (Fin 2 → k) →ₗ[k] (Fin 3 → k) := (LinearMap.ker A.mulVecLin).subtype ∘ₗ e.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hA : ∀ x, A.mulVec (f x) = 0 := fun x => by
    have := (e x).2
    rw [LinearMap.mem_ker] at this
    exact this
  have hne : ∀ x : Fin 2 → k, x ≠ 0 → f x ≠ 0 := fun x hx h0 => hx (hf (by rw [h0, map_zero]))
  let g : Projectivization k (Fin 2 → k) → fiberOver A := fun p =>
    ⟨Projectivization.map f hf p, by
      induction p using Projectivization.ind with
      | h x hx =>
        rw [Projectivization.map_mk]
        exact (inc_mk A _ (hne x hx)).2 (hA x)⟩
  refine ⟨(Equiv.ofBijective g ⟨?_, ?_⟩).symm⟩
  · intro p q hpq
    exact Projectivization.map_injective f hf (congrArg Subtype.val hpq)
  · rintro ⟨q, hq⟩
    induction q using Projectivization.ind with
    | h v hv =>
      have hv0 := (inc_mk A v hv).1 hq
      let w : LinearMap.ker A.mulVecLin := ⟨v, by simpa using hv0⟩
      have hw : f (e.symm w) = v := by simp [f, w]
      have hx : e.symm w ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hw
        exact hv hw.symm
      refine ⟨Projectivization.mk k _ hx, Subtype.ext ?_⟩
      show Projectivization.map f hf (Projectivization.mk k (e.symm w) hx) = Projectivization.mk k v hv
      rw [Projectivization.map_mk]
      simp only [hw]

end OMA_H_S

open OMA.S_mo_464442 Matrix OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_464442.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Module.finrank_matrix]
  · intro A q v hv h
    subst h
    exact inc_mk A v hv
  · intro q
    have s := surj q.rep q.rep_nonzero
    refine ⟨s, ?_⟩
    have := LinearMap.finrank_range_add_finrank_ker (evalAt q.rep)
    rw [LinearMap.range_eq_top.2 s, finrank_top] at this
    simp [Module.finrank_matrix] at this
    omega
  · intro A
    obtain ⟨v, hv, h⟩ := kerne A
    exact fib A v hv h
  · intro A
    refine ⟨rank2_iff A, ?_, ?_, ?_⟩
    · intro hr
      have h := (rank2_iff A).1 hr
      refine ⟨h, fun q => ?_⟩
      induction q using Projectivization.ind with
      | h v hv =>
        rw [inc_mk, Projectivization.mk_eq_mk_iff']
        constructor
        · intro h0
          obtain ⟨c, hc⟩ := cross_span A h v h0
          exact ⟨c, hc.symm⟩
        · rintro ⟨c, hc⟩
          rw [← hc, Matrix.mulVec_smul, cross_ker, smul_zero]
    · intro hr
      have h1 := rk A
      have h2 : Module.finrank k (LinearMap.ker A.mulVecLin) = 2 := by omega
      exact ⟨h2, equivP A h2⟩
    · intro h0
      subst h0
      have h1 := rk (0 : Matrix (Fin 2) (Fin 3) k)
      rw [Matrix.rank_zero] at h1
      refine ⟨Matrix.rank_zero, by omega, fun q => ?_⟩
      simp [inIncidence]
  · let A₂ : Matrix (Fin 2) (Fin 3) k := !![1,0,0;0,1,0]
    let A₁ : Matrix (Fin 2) (Fin 3) k := !![1,0,0;0,0,0]
    have r2 : A₂.rank = 2 := by
      rw [rank2_iff]
      intro h
      have := congrFun h 2
      simp [crossRow, A₂] at this
    have r1 : A₁.rank = 1 := by
      have h2 : A₁.rank ≤ 2 := by simpa using A₁.rank_le_card_height
      have n2 : A₁.rank ≠ 2 := by
        rw [Ne, rank2_iff, not_not]
        ext i
        fin_cases i <;> simp [crossRow, A₁]
      have n0 : A₁.rank ≠ 0 := by
        intro h
        have h1 := rk A₁
        have : LinearMap.ker A₁.mulVecLin = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          simp
          omega
        have hm : (![1,0,0] : Fin 3 → k) ∈ LinearMap.ker A₁.mulVecLin := this ▸ Submodule.mem_top
        have := congrFun (LinearMap.mem_ker.1 hm) 0
        simp [A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this
      omega
    have r0 : (0 : Matrix (Fin 2) (Fin 3) k).rank = 0 := Matrix.rank_zero
    have h2 := rk A₂
    have h1 := rk A₁
    have h0 := rk (0 : Matrix (Fin 2) (Fin 3) k)
    exact ⟨A₂, A₁, 0, r2, r1, r0, by omega, by omega, by omega⟩
