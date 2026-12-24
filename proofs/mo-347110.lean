import OMAStatements.S_mo_347110
import Mathlib

namespace OMA.MO347110

open OMA.S_mo_347110

open OMA.S_mo_347110

theorem main' : 
    ∀ (G A B T H M P U V R : Type) (cup : A → B → T)
      (apply : M → T → H) (m : M) (rest : M → U → (U → V) → V)
      (zero : H) (add : H → H → H) (addR : R → R → R)
      (one : R) (cl : P → H) (tr : H → R)
      (a : G → A → A) (b : G → B → B) (t : G → T → T) (h : G → H → H)
      (act : G → M → M) (point : G → P → P) (back : G → U → U)
      (tw : G → V → V) (untw : G → V → V),
    (∀ m₁ m₂, (∀ x l, rest m₁ x l = rest m₂ x l) → m₁ = m₂) →
    (∀ x l, rest m x l = l x) →
    (∀ s v, tw s (untw s v) = v) →
    (∀ s, ∃ forward : U → U, (∀ x, forward (back s x) = x) ∧
      ∀ q x l, rest (act s q) x l = tw s
        (rest q (back s x) (fun y => untw s (l (forward y))))) →
    (∀ s x y, cup (a s x) (b s y) = t s (cup x y)) →
    (∀ s q z, h s (apply q z) = apply (act s q) (t s z)) →
    (∀ s, h s zero = zero) →
    (∀ s x y, h s (add x y) = add (h s x) (h s y)) →
    (∀ s p, h s (cl p) = cl (point s p)) →
    (∀ z, ∃ ps : List P, z = ps.foldr (fun p y => add (cl p) y) zero) →
    (∀ x y, tr (add x y) = addR (tr x) (tr y)) →
    (∀ p, tr (cl p) = one) →
    (∀ s z, tr (h s z) = tr z) ∧
    ∀ s x y, tr (apply m (cup (a s x) (b s y))) = tr (apply m (cup x y))
    := by
  intro G A B T H M P U V R cup app m rest zero add addR one cl tr a b t h act point back tw untw hext hrest htw hact hcup happ hzero hadd hcl hgen htr hone
  have h1 : ∀ s z, tr (h s z) = tr z := by
    intro s z
    obtain ⟨ps, rfl⟩ := hgen z
    induction ps with
    | nil =>
      show tr (h s zero) = tr zero
      rw [hzero]
    | cons p ps ih =>
      show tr (h s (add (cl p) (ps.foldr (fun p y => add (cl p) y) zero))) = tr (add (cl p) (ps.foldr (fun p y => add (cl p) y) zero))
      rw [hadd, hcl, htr, htr, hone, hone, ih]
  refine ⟨h1, ?_⟩
  intro s x y
  have hm : act s m = m := by
    apply hext
    intro u l
    obtain ⟨forward, hfw, hr⟩ := hact s
    rw [hr, hrest, hrest, htw, hfw]
  have h2 : app m (t s (cup x y)) = h s (app m (cup x y)) := by
    rw [happ, hm]
  rw [hcup, h2, h1]

end OMA.MO347110

theorem OMA.solution : type_of% @OMA.S_mo_347110.main := by
  exact OMA.MO347110.main'
