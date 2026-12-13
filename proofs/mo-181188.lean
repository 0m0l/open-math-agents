import OMAStatements.S_mo_181188
import Mathlib

def HXs : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → ℕ // ∀ i j, (f i : ℤ) - f j ≤ 1}
  map g := TypeCat.ofHom (fun a => ⟨fun i => a.1 (g.unop.toOrderHom i), fun i j => a.2 _ _⟩)
  map_id k := by ext a; rfl
  map_comp f g := by ext a; rfl

open OMA.S_mo_181188 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := by
  intro h
  let X : ℕ → SSet.{0} := fun _ => HXs
  let v : ℕ → HXs.obj (Opposite.op (SimplexCategory.mk 0)) :=
    fun m => ⟨fun _ => m, by intros; simp⟩
  have hedge : ∀ m, Edge HXs (v m) (v (m + 1)) := by
    intro m
    refine ⟨⟨![m, m + 1], ?_⟩, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · apply Subtype.ext; funext i; fin_cases i; rfl
    · apply Subtype.ext; funext i; fin_cases i; rfl
  have hconn : ∀ m, ConnectedByEdges HXs (v 0) (v m) := by
    intro m
    induction m with
    | zero => exact Relation.EqvGen.refl _
    | succ m ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (hedge m))
  have key := h X (fun _ => v 0) (fun n => v n) (fun n => hconn n)
  have hR : ∀ c d, ConnectedByEdges (degreewiseProduct X) c d →
      ∃ N : ℤ, ∀ n, |((c n).1 0 : ℤ) - (d n).1 0| ≤ N := by
    intro c d hcd
    induction hcd with
    | rel c d he =>
      obtain ⟨e, he1, he2⟩ := he
      refine ⟨1, fun n => ?_⟩
      have h1 : (X n).map (SimplexCategory.δ (1 : Fin 2)).op (e n) = c n := congrFun he1 n
      have h2 : (X n).map (SimplexCategory.δ (0 : Fin 2)).op (e n) = d n := congrFun he2 n
      rw [← h1, ← h2]
      show |((e n).1 ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0) : ℤ) -
        (e n).1 ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0)| ≤ 1
      have hh := (e n).2 ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0)
        ((SimplexCategory.δ (1 : Fin 2)).toOrderHom 0)
      exact abs_le.mpr ⟨by linarith, (e n).2 _ _⟩
    | refl c => exact ⟨0, fun n => by simp⟩
    | symm c d _ ih =>
      obtain ⟨N, hN⟩ := ih
      exact ⟨N, fun n => by rw [abs_sub_comm]; exact hN n⟩
    | trans c d e _ _ ih1 ih2 =>
      obtain ⟨N1, h1⟩ := ih1
      obtain ⟨N2, h2⟩ := ih2
      exact ⟨N1 + N2, fun n => (abs_sub_le _ _ _).trans (add_le_add (h1 n) (h2 n))⟩
  obtain ⟨N, hN⟩ := hR _ _ key
  have := hN (N.toNat + 1)
  simp [v] at this
  rw [abs_le] at this
  omega
