import OMAStatements.S_mo_361180
import Mathlib
-- Credit: @pankajarm

namespace OMA.P361180
open OMA.S_mo_361180

theorem ptr_ext {m : ℕ} (r s : Bool ⊕ Fin m)
    (h : ∀ x : Fin m → Bool, readPointer x r = readPointer x s) : r = s := by
  rcases r with b | i <;> rcases s with b' | i'
  · have := h (fun _ => false); simpa [readPointer] using this
  · have := h (fun _ => !b); simp [readPointer] at this
  · have := h (fun _ => !b'); simp [readPointer] at this
  · have := h (fun t => decide (t = i)); simp [readPointer] at this
    rw [this]

theorem part1 (m n : ℕ) (f : (Fin m → Bool) → (Fin n → Bool)) :
    ordinaryCubeMorphism f ↔
      ∃! p : Bool ⊕ Fin n → Bool ⊕ Fin m, orderedPointer p ∧ evaluate p = f := by
  constructor
  · rintro ⟨h1, h2⟩
    have hr : ∀ j, ∃ r : Bool ⊕ Fin m, ∀ x, f x j = readPointer x r := by
      intro j
      rcases h1 j with ⟨b, hb⟩ | ⟨i, hi⟩
      · exact ⟨.inl b, fun x => by simp [readPointer, hb]⟩
      · exact ⟨.inr i, fun x => by simp [readPointer, hi]⟩
    choose r hr using hr
    refine ⟨fun s => Sum.elim (fun b => Sum.inl b) r s, ⟨⟨fun b => rfl, ?_⟩, ?_⟩, ?_⟩
    · intro j k x y hjk hx hy
      simp only [Sum.elim_inr] at hx hy
      apply h2 j k x y hjk
      · intro z; rw [hr j z, hx]; rfl
      · intro z; rw [hr k z, hy]; rfl
    · funext x j
      simp only [evaluate, Sum.elim_inr]
      exact (hr j x).symm
    · rintro q ⟨hq1, hq2⟩
      funext s
      rcases s with b | j
      · exact hq1.1 b
      · simp only [Sum.elim_inr]
        apply ptr_ext
        intro x
        rw [← hr j x, ← hq2]
        rfl
  · rintro ⟨p, ⟨hp1, hp2⟩, -⟩
    subst hp2
    refine ⟨fun j => ?_, ?_⟩
    · rcases hpj : p (.inr j) with b | i
      · left; exact ⟨b, fun x => by simp [evaluate, hpj, readPointer]⟩
      · right; exact ⟨i, fun x => by simp [evaluate, hpj, readPointer]⟩
    · intro j k i l hjk hi hl
      have e1 : p (.inr j) = .inr i := ptr_ext _ _ (fun x => hi x)
      have e2 : p (.inr k) = .inr l := ptr_ext _ _ (fun x => hl x)
      exact hp1.2 j k i l hjk e1 e2

theorem part2 (m n k : ℕ) (p : Bool ⊕ Fin n → Bool ⊕ Fin m) (q : Bool ⊕ Fin k → Bool ⊕ Fin n)
    (hp : orderedPointer p) (hq : orderedPointer q) :
    orderedPointer (p ∘ q) ∧ evaluate (p ∘ q) = evaluate q ∘ evaluate p := by
  refine ⟨⟨fun b => by simp [hq.1 b, hp.1 b], ?_⟩, ?_⟩
  · intro j k' x y hjk hx hy
    simp only [Function.comp_apply] at hx hy
    rcases hqj : q (.inr j) with b | a
    · rw [hqj, hp.1] at hx; cases hx
    rcases hqk : q (.inr k') with b | c
    · rw [hqk, hp.1] at hy; cases hy
    rw [hqj] at hx; rw [hqk] at hy
    exact hp.2 a c x y (hq.2 j k' a c hjk hqj hqk) hx hy
  · funext x j
    simp only [evaluate, Function.comp_apply]
    rcases hqj : q (.inr j) with b | a
    · simp [hp.1 b, readPointer]
    · simp [readPointer, evaluate]

theorem part3 (n : ℕ) : orderedPointer (id : Bool ⊕ Fin n → Bool ⊕ Fin n) ∧
      evaluate (id : Bool ⊕ Fin n → Bool ⊕ Fin n) = id := by
  refine ⟨⟨fun b => rfl, ?_⟩, ?_⟩
  · intro j k x y hjk hx hy
    simp only [id, Sum.inr.injEq] at hx hy
    subst hx; subst hy; exact hjk
  · funext x j; rfl

end OMA.P361180

theorem OMA.solution : type_of% @OMA.S_mo_361180.main :=
  ⟨OMA.P361180.part1, OMA.P361180.part2, OMA.P361180.part3⟩
