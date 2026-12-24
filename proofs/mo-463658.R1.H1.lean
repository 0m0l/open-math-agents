import OMAReductions.R_mo_463658_R1

open OMA.S_mo_463658 OMA.R_mo_463658_R1

private theorem monochrome_column_blocks {w r : ℕ} (a : CellColouring w r) (i : Fin w)
    (hi : a i = fun _ => true) : ¬ crossing a := by
  intro path
  have col (y : ℕ) (hy : y < 2*r+2) : colour a (i.val+1) y = true := by
    have h : 0 < i.val+1 ∧ i.val+1 ≤ w := by omega
    simpa [colour, h, hy] using congrFun hi (⟨y,hy⟩ : Fin (2*r+2))
  have keep (u v : Vertex)
      (e : positiveEdge a u v ∨ positiveEdge a v u) (hu : u.1 ≤ i.val+1) :
      v.1 ≤ i.val+1 := by
    by_contra hv
    rcases e with (⟨eqv,_,hlo,hup,hd⟩ | ⟨eqv,_⟩) | (⟨equ,_⟩ | ⟨equ,_⟩)
    · have hstep : v.1 = u.1+1 := congrArg Prod.fst eqv
      have hx : u.1 = i.val+1 := by omega
      exact hd (by rw [hx, col _ (by omega), col _ (by omega)])
    · have : v.1 = u.1 := by rw [eqv]
      omega
    · have : u.1 = v.1+1 := congrArg Prod.fst equ
      omega
    · have : u.1 = v.1 := by rw [equ]
      omega
  have inv : ∀ {v : Vertex}, Relation.ReflTransGen
      (fun p q => positiveEdge a p q ∨ positiveEdge a q p) (0,r+1) v → v.1 ≤ i.val+1 := by
    intro v h
    induction h with
    | refl => exact Nat.zero_le _
    | tail _ e ih => exact keep _ _ e ih
  have := inv path
  change w+2 ≤ i.val+1 at this
  omega

theorem OMA.solution : OMA.R_mo_463658_R1.H1 := by
  classical
  intro w r
  let column := Fin (2*r+2) → Bool
  let good := {c : column // c ≠ fun _ => true}
  let f : {a : CellColouring w r // crossing a} → (Fin w → good) :=
    fun a i => ⟨a.val i, fun hi => monochrome_column_blocks a.val i hi a.property⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hab i)
  have hc : Fintype.card good = 2^(2*r+2)-1 := by
    change Fintype.card {c : column // ¬ c = (fun _ => true)} = _
    rw [Fintype.card_subtype_compl]
    simp [column]
  change (Finset.univ.filter (@crossing w r)).card ≤ _
  rw [← Fintype.card_subtype]
  calc
    _ ≤ Fintype.card (Fin w → good) := Fintype.card_le_of_injective f hf
    _ = _ := by simp [hc]
