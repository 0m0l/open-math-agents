import OMAStatements.S_mo_290014
import Mathlib.Tactic

namespace OMA.MilovanovProof

open OMA.S_mo_290014

private def pad (b : Bool) (x : List Bool) : List Bool :=
  List.replicate (x.length ^ 3) b ++ x

private def tag (g : List Bool → Bool) (b : Bool) (x : List Bool) : Bool :=
  if b then !g x else g x

private lemma pad_head (b : Bool) (x : List Bool) (hx : 1 ≤ x.length) :
    (pad b x).head? = some b := by
  have hp : 0 < x.length ^ 3 := pow_pos (by omega) _
  cases hn : x.length ^ 3 with
  | zero => omega
  | succ n => simp [pad, hn, List.replicate_succ]

private lemma pad_eq {b c : Bool} {x y : List Bool}
    (hx : 1 ≤ x.length) (hy : 1 ≤ y.length) (h : pad b x = pad c y) :
    b = c ∧ x = y := by
  have hb : b = c := by
    simpa [pad_head, hx, hy] using congrArg List.head? h
  subst c
  have hl : x.length ^ 3 + x.length = y.length ^ 3 + y.length := by
    simpa [pad] using congrArg List.length h
  have hs : x.length = y.length := by
    rcases lt_trichotomy x.length y.length with hlt | heq | hgt
    · have hp := Nat.pow_le_pow_left hlt.le 3
      omega
    · exact heq
    · have hp := Nat.pow_le_pow_left hgt.le 3
      omega
  exact ⟨rfl, List.append_cancel_left (by simpa only [pad, hs] using h)⟩

private lemma pad_value (g : List Bool → Bool) (b : Bool) (x : List Bool)
    (hx : 1 ≤ x.length) :
    milovanovF g (pad b x) = tag g b x :: tag g b x :: x := by
  classical
  have hb : IsCubicPad b (pad b x) := ⟨x, hx, rfl⟩
  have chosen (c : Bool) (h : IsCubicPad c (pad b x)) :
      c = b ∧ Classical.choose h = x := by
    have hc := Classical.choose_spec h
    exact pad_eq hc.1 hx hc.2.symm
  cases b with
  | false =>
    rw [milovanovF, dif_pos hb, (chosen false hb).2]
    cases hg : g x <;> simp [tag, hg]
  | true =>
    have h0 : ¬ IsCubicPad false (pad true x) := fun h => by
      cases (chosen false h).1
    rw [milovanovF, dif_neg h0, dif_pos hb, (chosen true hb).2]
    cases hg : g x <;> simp [tag, hg]

private lemma classify (g : List Bool → Bool) (z : List Bool) :
    (∃ (b : Bool) (x : List Bool), 1 ≤ x.length ∧ z = pad b x ∧
      milovanovF g z = tag g b x :: tag g b x :: x) ∨
    milovanovF g z = false :: true :: z := by
  classical
  by_cases h0 : IsCubicPad false z
  · obtain ⟨x, hx, rfl⟩ := h0
    exact Or.inl ⟨false, x, hx, rfl, pad_value g false x hx⟩
  by_cases h1 : IsCubicPad true z
  · obtain ⟨x, hx, rfl⟩ := h1
    exact Or.inl ⟨true, x, hx, rfl, pad_value g true x hx⟩
  exact Or.inr (by rw [milovanovF, dif_neg h0, dif_neg h1]; rfl)

private lemma injective (g : List Bool → Bool) : Function.Injective (milovanovF g) := by
  intro z w h
  rcases classify g z with ⟨b, x, _, rfl, hz⟩ | hz <;>
    rcases classify g w with ⟨c, y, _, rfl, hw⟩ | hw <;>
    rw [hz, hw] at h
  · simp only [List.cons.injEq] at h
    obtain ⟨ht, _, rfl⟩ := h
    have hb : b = c := by
      cases b <;> cases c <;> cases g x <;> simp_all [tag]
    rw [hb]
  · simp only [List.cons.injEq] at h
    cases h.1.symm.trans h.2.1
  · simp only [List.cons.injEq] at h
    cases h.1.trans h.2.1.symm
  · simpa using h

end OMA.MilovanovProof

open OMA.MilovanovProof OMA.S_mo_290014

theorem OMA.solution : type_of% @OMA.S_mo_290014.main := by
  intro g
  refine ⟨injective g, ?_, ?_⟩
  · intro z
    rcases classify g z with ⟨b, x, _, rfl, hz⟩ | hz
    · rw [hz]
      simp only [pad, List.length_append, List.length_replicate, List.length_cons]
      have hp := Nat.pow_le_pow_left (show x.length ≤ x.length + 1 + 1 by omega) 3
      omega
    · rw [hz]
      simp only [List.length_cons]
      exact Nat.le_add_left_of_le (by omega)
  · intro x hx
    have hv : milovanovF g (pad (!g x) x) = [true, true] ++ x := by
      rw [pad_value g _ x hx]
      cases hg : g x <;> simp [tag, hg]
    exact ⟨pad (!g x) x, ⟨hv, pad_head _ _ hx⟩,
      fun z hz => injective g (hz.trans hv.symm)⟩
