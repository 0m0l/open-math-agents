import OMAStatements.S_mo_171573
import Mathlib
open OMA.S_mo_171573
namespace Sol
universe u
variable {k : Type u} [Field k]
theorem equiv (f : ℤ → k) : RepFun k f ↔ ShiftFinite k f := by
  constructor
  · rintro ⟨V, _, _, _, r, v, l, h0, hr, hf⟩
    let T : V →ₗ[k] (ℤ → k) :=
      { toFun := fun w n => l (r n w)
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    refine ⟨T.range, inferInstance, ?_, ?_⟩
    · exact ⟨v, funext fun n => (hf n).symm⟩
    · rintro g ⟨w, rfl⟩ a
      refine ⟨r a w, ?_⟩
      ext n
      exact (congrArg (fun t : V →ₗ[k] V => l (t w)) (hr n a)).symm
  · rintro ⟨W, hW, hf, hs⟩
    letI := hW
    let r : ℤ → W →ₗ[k] W := fun a =>
      { toFun := fun g => ⟨fun n => (g : ℤ → k) (n+a), hs g g.property a⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let l : W →ₗ[k] k := { toFun := fun g => (g : ℤ → k) 0, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    refine ⟨W, inferInstance, inferInstance, inferInstance, r, ⟨f,hf⟩, l, ?_, ?_, ?_⟩
    · ext g n; simp [r]
    · intro a b; ext g n; simp [r, add_assoc, add_comm, add_left_comm]
    · intro n; simp [r,l]
theorem constant (c : k) : RepFun k (fun _ => c) := by
  refine ⟨k, inferInstance, inferInstance, inferInstance, fun _ => LinearMap.id, c, LinearMap.id, rfl, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
theorem add {f g : ℤ → k} (hf : RepFun k f) (hg : RepFun k g) : RepFun k (f+g) := by
  rcases hf with ⟨V, _, _, _, r, v, l, h0, hr, hf⟩
  rcases hg with ⟨W, _, _, _, s, w, m, s0, hs, hg⟩
  refine ⟨V × W, inferInstance, inferInstance, inferInstance, fun n => (r n).prodMap (s n), (v,w), l.coprod m, ?_, ?_, ?_⟩
  · ext x <;> simp [h0,s0]
  · intro a b; ext x <;> simp [hr,hs]
  · intro n; simp [hf,hg]
theorem mul {f g : ℤ → k} (hf : RepFun k f) (hg : RepFun k g) : RepFun k (f*g) := by
  rcases hf with ⟨V, _, _, _, r, v, l, h0, hr, hf⟩
  rcases hg with ⟨W, _, _, _, s, w, m, s0, hs, hg⟩
  refine ⟨TensorProduct k V W, inferInstance, inferInstance, inferInstance,
    fun n => TensorProduct.map (r n) (s n), TensorProduct.tmul k v w,
    (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map l m), ?_, ?_, ?_⟩
  · simp [h0,s0]
  · intro a b
    simp [hr, hs, TensorProduct.map_comp]
  · intro n; simp [hf,hg]
theorem reflection {f : ℤ → k} (hf : RepFun k f) : RepFun k (fun n => f (-n)) := by
  rcases hf with ⟨V, _, _, _, r, v, l, h0, hr, hf⟩
  exact ⟨V, inferInstance, inferInstance, inferInstance, fun n => r (-n), v, l,
    by simpa using h0, fun a b => by simpa [add_comm] using hr (-a) (-b), fun n => hf (-n)⟩
theorem coalgebra {f : ℤ → k} (h : RepFun k f) :
    ∃ (d : ℕ) (p q : Fin d → ℤ → k),
      (∀ i, RepFun k (p i) ∧ RepFun k (q i)) ∧
      ∀ a b, f (a+b) = ∑ i, p i a * q i b := by
  classical
  rcases h with ⟨V, _, _, _, r, v, l, h0, hr, hf⟩
  let B := Module.finBasis k V
  refine ⟨Module.finrank k V, fun i a => l (r a (B i)), fun i b => B.repr (r b v) i, ?_, ?_⟩
  · intro i
    constructor
    · exact ⟨V, inferInstance, inferInstance, inferInstance, r, B i, l, h0, hr, fun _ => rfl⟩
    · exact ⟨V, inferInstance, inferInstance, inferInstance, r, v, B.coord i, h0, hr, fun _ => rfl⟩
  · intro a b
    rw [hf, hr]
    change l (r a (r b v)) = _
    conv_lhs => rw [← B.sum_repr (r b v)]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
end Sol
theorem OMA.solution : type_of% @OMA.S_mo_171573.main := by
  intro k _
  refine ⟨Sol.equiv, ?_, fun f h => Sol.reflection h, fun f h => Sol.coalgebra h⟩
  let A : Subalgebra k (ℤ → k) :=
    { carrier := {f | RepFun k f}
      mul_mem' := Sol.mul
      add_mem' := Sol.add
      algebraMap_mem' := fun c => Sol.constant c }
  exact ⟨A, fun _ => Iff.rfl⟩
