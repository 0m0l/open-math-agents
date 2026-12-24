import OMAStatements.S_mo_248009
import Mathlib

namespace OMA.MO248009

open OMA.S_mo_248009

open OMA.S_mo_248009

open OMA.S_mo_248009
theorem main' : 
    ∀ (T R S H B : Type) (plusR : R → R → R) (plusS : S → S → S)
      (zeroR : R) (zeroS : S)
      (a : T → R → S) (ξ : T → S → S) (η : T → R → R)
      (left right : T → R → S) (cl : (T → R → S) → H)
      (pull : B → H) (eps alb : B),
    (∀ t, a t zeroR = zeroS) →
    (∀ x, plusR zeroR x = x) → (∀ y, plusS zeroS y = y) →
    (∀ x y, plusS x y = plusS y x) →
    (∀ t q, changeChart plusS (ξ t) (liftMap plusS (a t) (left t) q) =
      liftMap plusS (a t) (right t) (changeChart plusR (η t) q)) →
    (∀ c d : T → R → S,
      (∀ t x, plusS (c t x) (left t x) = plusS (d t x) (right t x)) →
      cl c = cl d) →
    pull eps = cl (fun t x => ξ t (a t x)) →
    pull alb = cl (fun t x => a t (η t x)) →
    (∀ u v, pull u = pull v → u = v) → eps = alb
    := by
  intro T R S H B plusR plusS zeroR zeroS a ξ η lft rgt cl pull eps alb ha0 hR0 hS0 hcomm hchart hcl heps halb hinj
  apply hinj
  rw [heps, halb]
  apply hcl
  intro t x
  have h2 : plusS (plusS (a t zeroR) (lft t x)) (ξ t (a t x)) = plusS (a t (plusR zeroR (η t x))) (rgt t x) := congrArg Prod.snd (hchart t (x, zeroR))
  rw [ha0, hS0, hR0] at h2
  show plusS (ξ t (a t x)) (lft t x) = plusS (a t (η t x)) (rgt t x)
  rw [hcomm]
  exact h2

end OMA.MO248009

theorem OMA.solution : type_of% @OMA.S_mo_248009.main := by
  exact OMA.MO248009.main'
