import OMAStatements.S_mo_252265
import Mathlib

open CategoryTheory Opposite OMA.S_mo_252265

theorem OMA.solution : type_of% @OMA.S_mo_252265.main := by
  intro I _ _ F
  let S {k : ℕ} (t : Fin (k+1) →o Fin 2) (c : Fin (k+1) →o I) : Fin (k+1) →o I :=
    ⟨fun i => if t i = 0 then c i else ⊤, fun i j h => by
      by_cases hj : t j = 0
      · simp [show t i = 0 from le_antisymm (hj ▸ t.monotone h) (Fin.zero_le _), hj, c.monotone h]
      · simp [hj]⟩
  have hS {k} t c (i : Fin (k+1)) : c i ≤ S t c i := by show c i ≤ ite _ _ _; split <;> simp
  have e i (h : i ≤ i) n (x : (F.obj i).obj n) : (F.map (homOfLE h)).app n x = x := by simp [homOfLE_refl]
  have T {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (h : i ⟶ k) n x : (F.map g).app n ((F.map f).app n x) = (F.map h).app n x := by
    rw [Subsingleton.elim h (f ≫ g)]; simp
  refine ⟨fun m n a x => ?_, fun m n a z => Sigma.ext rfl (heq_of_eq (e _ _ _ _)), fun n z => e _ _ _ _,
    fun n t x => ⟨S t x.1, (F.map (homOfLE (hS t x.1 0))).app _ x.2⟩, fun m n a t x => Sigma.ext rfl (heq_of_eq ?_),
    fun n x => Sigma.ext rfl (heq_of_eq (e _ _ _ _)), fun n x => rfl⟩ <;>
  simp [augment, restrict, ← NatTrans.naturality_apply]
  · exact T _ _ _ _ _
  · exact (T _ _ (homOfLE ((x.1.monotone (Fin.zero_le _)).trans (hS _ _ _))) _ _).trans (T _ _ _ _ _).symm
