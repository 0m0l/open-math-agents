import OMAStatements.S_mo_211181
import Mathlib
open OMA.S_mo_211181
private def ren {R : Nat → Type} : ∀ {n m}, F R n → (Fin n → Fin m) → F R m
 | _, _, .eq i j, f => .eq (f i) (f j)
 | _, _, .rel r g, f => .rel r (f ∘ g)
 | _, _, .neg p, f => .neg (ren p f)
 | _, _, .conj p q, f => .conj (ren p f) (ren q f)
 | _, _, .ex p, f => .ex (ren p (Fin.cons 0 (fun i => (f i).succ)))
private theorem sr {R : Nat → Type} {M : Type} (I : ∀ k, R k → (Fin k → M) → Prop) {n} (p : F R n) {m} (f : Fin n → Fin m) (v : Fin m → M) : Sat I (ren p f) v ↔ Sat I p (v ∘ f) := by
 induction p generalizing m with
 | eq => rfl
 | rel => rfl
 | neg p ih => exact not_congr (ih _ _)
 | conj p q ih jh => exact and_congr (ih _ _) (jh _ _)
 | ex p ih =>
   apply exists_congr
   intro x
   rw [ih]
   apply Iff.of_eq
   congr 1
   funext i
   refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
private def tr {R : Nat → Type} (d : F R 1) : ∀ {n}, F (Plus R) n → F R n
 | _, .eq i j => .eq i j
 | _, .rel (.old r) f => .rel r f
 | _, .rel .pred f => ren d f
 | _, .neg p => .neg (tr d p)
 | _, .conj p q => .conj (tr d p) (tr d q)
 | _, .ex p => .ex (tr d p)
private theorem st {R : Nat → Type} {M : Type} (I : ∀ k, R k → (Fin k → M) → Prop) (P : M → Prop) (d : F R 1) (h : ∀ x, P x ↔ Sat I d (fun _ => x)) {n} (p : F (Plus R) n) (v : Fin n → M) : Sat (expand I P) p v ↔ Sat I (tr d p) v := by
 induction p with
 | eq => rfl
 | rel r f =>
   cases r with
   | old => rfl
   | pred =>
     change P (v (f 0)) ↔ Sat I (ren d f) v
     rw [sr,h]
     apply Iff.of_eq
     congr 1
     funext i
     fin_cases i
     rfl
 | neg p ih => exact not_congr (ih _)
 | conj p q ih jh => exact and_congr (ih _) (jh _)
 | ex p ih => exact exists_congr (fun x => ih _)
theorem OMA.solution : type_of% @OMA.S_mo_211181.main := by
 intro R M _ I P ⟨d,h⟩ H a b p
 obtain ⟨k,hk⟩ := H a b (tr d p)
 refine ⟨k, ?_⟩
 rintro ⟨x,y,e⟩
 apply hk
 exact ⟨x,y,fun i j => (st I P d h p _).symm.trans (e i j)⟩
