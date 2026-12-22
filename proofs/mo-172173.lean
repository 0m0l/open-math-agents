import OMAStatements.S_mo_172173

open OMA.S_mo_172173 CategoryTheory Opposite

namespace OMA.P_mo_172173

def diagram : ℕᵒᵖ ⥤ Type where
  obj n := {k : ℕ // k ≤ n.unop} → Bool
  map f := ↾fun a k => a ⟨k.val, k.property.trans (leOfHom f.unop)⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

def sectionOf (a : ℕ → Bool) : diagram.sections :=
  ⟨fun _ k => a k.val, by
    simp only [Functor.sections, Set.mem_setOf_eq]
    intro j j' f
    rfl⟩

end OMA.P_mo_172173

open OMA.P_mo_172173

theorem OMA.solution : type_of% @OMA.S_mo_172173.main := by
  refine ⟨diagram, Prop, ?_⟩
  intro h
  let x := sectionOf (fun _ => false)
  obtain ⟨⟨n, g⟩, hg⟩ := h (fun s => s = x)
  let y := sectionOf (fun k => if k ≤ n then false else true)
  have hp : x.val (op n) = y.val (op n) := by
    change (fun _ : {k : ℕ // k ≤ n} => false) =
      (fun k : {k : ℕ // k ≤ n} => if k.val ≤ n then false else true)
    funext k
    simp [k.property]
  have hx : g (x.val (op n)) = (x = x) := congrFun hg x
  have hy : g (y.val (op n)) = (y = x) := congrFun hg y
  have hsame : (x = x) = (y = x) := hx.symm.trans ((congrArg g hp).trans hy)
  have hyx : y = x := Eq.mp hsame rfl
  have hbad := congrArg (fun s : diagram.sections => s.val (op (n+1)) ⟨n+1, le_rfl⟩) hyx
  change (if n+1 ≤ n then false else true) = false at hbad
  simp at hbad
