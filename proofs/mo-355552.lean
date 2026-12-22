import OMAStatements.S_mo_355552
import Mathlib

namespace OMA.P_mo_355552
open OMA.S_mo_355552

theorem gp_generic {m : Nat} (etas : List (Fin m → Bool)) (h : IsGloballyGeneric etas) :
    globalProd etas = charOne m := by
  induction etas with
  | nil => rfl
  | cons η rest ih =>
    have h1 : η = charOne m := h η (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [globalProd, h1, h2]
    funext i; simp [charMul, charOne]

theorem rep_generic (m k : Nat) : IsGloballyGeneric (List.replicate k (charOne m)) := by
  intro x hx; exact List.eq_of_mem_replicate hx

theorem uniq {m : Nat} (η P : Fin m → Bool) (h : charMul η P = charOne m) : η = P := by
  funext i
  have := congrFun h i
  simp only [charMul, charOne] at this
  cases hη : η i <;> cases hP : P i <;> simp_all

end OMA.P_mo_355552

open OMA.P_mo_355552 OMA.S_mo_355552 in
/-- XOR characters form an exponent-2 group; two copies of the all-true character plus trivial
ones give a non-generic admissible family; the last character is forced by the product. -/
theorem OMA.solution : type_of% @OMA.S_mo_355552.main := by
  refine ⟨fun m => ⟨?_, ?_, ?_, fun etas h => gp_generic etas h⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a; funext i; simp [charMul, charOne]
  · intro a b; funext i; simp [charMul, Bool.xor_comm]
  · intro a b c; funext i; simp [charMul, Bool.xor_assoc]
  · intro m n hm hn
    refine ⟨(fun _ => true) :: (fun _ => true) :: List.replicate (n - 2) (charOne m), ?_, ?_, ?_⟩
    · simp; omega
    · unfold SatisfiesArthurMult
      simp only [globalProd, gp_generic _ (rep_generic m (n - 2))]
      funext i; simp [charMul, charOne]
    · intro h
      have := congrFun (h (fun _ => true) (List.mem_cons_self ..)) ⟨0, by omega⟩
      simp [charOne] at this
  · intro etas η _; funext i; exact i.elim0
  · intro m etas hl hs
    match etas, hl with
    | [], _ => intro x hx; simp at hx
    | [η], _ =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      unfold SatisfiesArthurMult at hs
      simp only [globalProd] at hs
      rw [← hs]; funext i; simp [charMul, charOne]
  · intro m pre
    refine ⟨?_, fun η h => uniq η _ h⟩
    unfold SatisfiesArthurMult; simp only [globalProd]
    funext i; simp [charMul, charOne]
