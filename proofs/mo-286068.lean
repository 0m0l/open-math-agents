import OMAStatements.S_mo_286068
import Mathlib

namespace OMA.MO286068

open OMA.S_mo_286068

open OMA.S_mo_286068

open OMA.S_mo_286068
theorem main' : 
    (∀ d e f m : Nat, 0 < d →
      restricted d e f m = (e*f)*m ∧
      ∀ k, same (restricted d e f m + k*d) d ((e*f)*m) d) ∧
    ∀ e f : Nat, 0 < e → 0 < f →
      ∀ (Q : Type) (cls : Nat → Nat → Q) (cor : Q → Q),
      (∀ a b u v, 0 < b → 0 < v → same a b u v → cls a b = cls u v) →
      (∀ m d, 0 < d → cor (cls (restricted d e f m) d) = cls ((e*f)*m) d) →
      ∀ m d, 0 < d → cor (cls m d) = cls m d
    := by
  have hcar : ∀ d f : Nat, 0 < d → ∀ j, carries d f j = j * f / d := by
    intro d f hd j
    induction j with
    | zero =>
      show (0 : Nat) = 0 * f / d
      rw [Nat.zero_mul, Nat.zero_div]
    | succ j ih =>
      show carries d f j + (j * f % d + f) / d = (j + 1) * f / d
      rw [ih, Nat.succ_mul]
      conv_rhs => rw [← Nat.div_add_mod (j * f) d, Nat.add_assoc, Nat.mul_add_div hd]
  have hres : ∀ d e f m : Nat, 0 < d → restricted d e f m = e * f * m := by
    intro d e f m hd
    show e * m * carries d f d = e * f * m
    rw [hcar d f hd d, Nat.mul_div_cancel_left f hd]
    ring
  refine ⟨?_, ?_⟩
  · intro d e f m hd
    refine ⟨hres d e f m hd, ?_⟩
    intro k
    refine Exists.intro 0 (Exists.intro k ?_)
    rw [hres d e f m hd]
    ring
  · intro e f he hf Q cls cor hcls hcor m d hd
    have hpos : 0 < e * f * d := Nat.mul_pos (Nat.mul_pos he hf) hd
    have h1 : cls (e * f * m) (e * f * d) = cls m d := by
      apply hcls _ _ _ _ hpos hd
      refine Exists.intro 0 (Exists.intro 0 ?_)
      ring
    have h2 := hcor m (e * f * d) hpos
    rw [hres (e * f * d) e f m hpos, h1] at h2
    exact h2

end OMA.MO286068

theorem OMA.solution : type_of% @OMA.S_mo_286068.main := by
  exact OMA.MO286068.main'
