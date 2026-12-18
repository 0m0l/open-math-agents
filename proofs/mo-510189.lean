import OMAStatements.S_mo_510189
import Mathlib
-- Credit: @pankajarm

namespace OMA.X510189

open OMA.S_mo_510189

theorem walk_iff {V : Type} (G : SimpleGraph V) (c c' : V → Bool)
    (hc : IsProper2Coloring G c) (hc' : IsProper2Coloring G c') :
    ∀ (u v : V) (p : G.Walk u v), (c' u = c u ↔ c' v = c v) := by
  intro u v p
  induction p with
  | nil => exact Iff.rfl
  | cons hadj p ih =>
    rename_i a b w
    rw [← ih]
    have h1 := hc a b hadj
    have h2 := hc' a b hadj
    revert h1 h2
    cases c a <;> cases c b <;> cases c' a <;> cases c' b <;> simp

theorem part1 (V : Type) (G : SimpleGraph V) (hne : Nonempty V) (hG : G.Connected)
    (c : V → Bool) (hc : IsProper2Coloring G c) :
    c ≠ (fun v => !(c v)) ∧
    IsProper2Coloring G (fun v => !(c v)) ∧
    ∀ c' : V → Bool, IsProper2Coloring G c' → c' = c ∨ c' = (fun v => !(c v)) := by
  obtain ⟨v0⟩ := hne
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrFun h v0
    cases hv : c v0 <;> simp [hv] at this
  · intro u v huv h
    apply hc u v huv
    simpa using h
  · intro c' hc'
    by_cases h0 : c' v0 = c v0
    · left
      funext v
      obtain ⟨p⟩ := hG.preconnected v0 v
      exact (walk_iff G c c' hc hc' v0 v p).1 h0
    · right
      funext v
      obtain ⟨p⟩ := hG.preconnected v0 v
      have : ¬ c' v = c v := fun hv => h0 ((walk_iff G c c' hc hc' v0 v p).2 hv)
      cases h1 : c' v <;> cases h2 : c v <;> simp_all

end OMA.X510189

theorem OMA.solution : type_of% @OMA.S_mo_510189.main := by
  refine ⟨OMA.X510189.part1, ?_⟩
  intro Ω V G hne hT Ω' π
  have fib : ∀ T : Ω, ∃ x₁ x₂ : Ω', x₁ ≠ x₂ ∧ π x₁ = T ∧ π x₂ = T ∧
      ∀ x : Ω', π x = T → x = x₁ ∨ x = x₂ := by
    intro T
    obtain ⟨hV, hG, c, hc⟩ := hT T
    obtain ⟨hne', hflip, huniq⟩ := OMA.X510189.part1 (V T) (G T) hV hG c hc
    refine ⟨⟨⟨T, c⟩, hc⟩, ⟨⟨T, fun v => !(c v)⟩, hflip⟩, ?_, rfl, rfl, ?_⟩
    · intro h
      apply hne'
      have h2 := congrArg Subtype.val h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      exact h2
    · rintro ⟨⟨T', c'⟩, hc'⟩ hx
      simp only [π] at hx
      subst hx
      rcases huniq c' hc' with h | h
      · left
        subst h
        rfl
      · right
        subst h
        rfl
  refine ⟨fib, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨T⟩ := hne
  obtain ⟨x₁, x₂, hne, h1, h2, -⟩ := fib T
  apply hne
  rw [← hF x₁, ← hF x₂, h1, h2]
