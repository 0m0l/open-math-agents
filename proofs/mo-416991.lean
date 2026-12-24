import OMAStatements.S_mo_416991
import Mathlib

namespace OMA.MO416991

open OMA.S_mo_416991

open OMA.S_mo_416991

open OMA.S_mo_416991
theorem main' : 
    ∀ (B : Type) (R : B → B → Type) (G U : B → Type)
      (mul : ∀ t, G t → G t → G t) (one : ∀ t, G t) (inv : ∀ t, G t → G t)
      (res : ∀ s t, R s t → G t → G s) (lift : ∀ s t, R s t → U t → U s),
    (∀ t x y z, mul t (mul t x y) z = mul t x (mul t y z)) →
    (∀ t x, mul t (one t) x = x) → (∀ t x, mul t x (one t) = x) →
    (∀ t x, mul t (inv t x) x = one t) → (∀ t x, mul t x (inv t x) = one t) →
    (∀ s t r, res s t r (one t) = one s) →
    (∀ s t r x y, res s t r (mul t x y) = mul s (res s t r x) (res s t r y)) →
    ∀ c d : ∀ t, U t → U t → G t,
    cocycle R G U mul res lift c → cocycle R G U mul res lift d →
    ((∃ F : ∀ t, U t → G t → G t,
      (∀ t u x y, F t u (mul t x y) = mul t (F t u x) y) ∧
      (∀ s t r u x, res s t r (F t u x) = F s (lift s t r u) (res s t r x)) ∧
      (∀ t u v x, F t u (mul t (c t u v) x) = mul t (d t u v) (F t v x)) ∧
      ∀ t u, ∃ I : G t → G t, (∀ x, I (F t u x) = x) ∧ (∀ x, F t u (I x) = x)) ↔
    ∃ h : ∀ t, U t → G t,
      (∀ s t r u, res s t r (h t u) = h s (lift s t r u)) ∧
      ∀ t u v, mul t (h t u) (c t u v) = mul t (d t u v) (h t v))
    := by
  intro B R G U mul one inv res lift hassoc h1l h1r hinvl hinvr hres1 hresm c d _ _
  constructor
  · rintro ⟨F, hF1, hF2, hF3, _⟩
    refine ⟨fun t u => F t u (one t), ?_, ?_⟩
    · intro s t r u
      show res s t r (F t u (one t)) = F s (lift s t r u) (one s)
      rw [hF2, hres1]
    · intro t u v
      show mul t (F t u (one t)) (c t u v) = mul t (d t u v) (F t v (one t))
      rw [← hF1, h1l, ← hF3, h1r]
  · rintro ⟨h, hh1, hh2⟩
    refine ⟨fun t u x => mul t (h t u) x, ?_, ?_, ?_, ?_⟩
    · intro t u x y
      show mul t (h t u) (mul t x y) = mul t (mul t (h t u) x) y
      rw [hassoc]
    · intro s t r u x
      show res s t r (mul t (h t u) x) = mul s (h s (lift s t r u)) (res s t r x)
      rw [hresm, hh1]
    · intro t u v x
      show mul t (h t u) (mul t (c t u v) x) = mul t (d t u v) (mul t (h t v) x)
      rw [← hassoc, hh2, hassoc]
    · intro t u
      refine ⟨fun x => mul t (inv t (h t u)) x, ?_, ?_⟩
      · intro x
        show mul t (inv t (h t u)) (mul t (h t u) x) = x
        rw [← hassoc, hinvl, h1l]
      · intro x
        show mul t (h t u) (mul t (inv t (h t u)) x) = x
        rw [← hassoc, hinvr, h1l]

end OMA.MO416991

theorem OMA.solution : type_of% @OMA.S_mo_416991.main := by
  exact OMA.MO416991.main'
