import OMAStatements.S_mo_454256
import Mathlib
namespace OMA.P_mo_454256
open OMA.S_mo_454256

theorem signedSum_eq (l : List Bool) :
    signedSum l = (l.count true : ℤ) - l.count false := by
  induction l with
  | nil => simp [signedSum]
  | cons b bs ih =>
    cases b <;> simp [signedSum, ih] <;> ring

theorem ends_count (w : List Piece) : (ends w).count true = (ends w).count false := by
  induction w with
  | nil => simp [ends]
  | cons p ps ih =>
    cases p with
    | circle => simpa [ends] using ih
    | interval b => cases b <;> simp [ends, ih]

theorem signedSum_le (l : List Bool) : signedSum l ≤ l.length := by
  induction l with
  | nil => simp [signedSum]
  | cons b bs ih => cases b <;> simp [signedSum] <;> omega

theorem bound (k : ℕ) (q : List Bool)
    (h : OrientedBordism (List.replicate k true) q) : k ≤ q.length := by
  obtain ⟨w, hw⟩ := h
  have e1 := hw.count_eq true
  have e2 := hw.count_eq false
  have hs : signedSum ((List.replicate k true).map Bool.not ++ q) = 0 := by
    rw [signedSum_eq, e1, e2, ends_count]; simp
  have hrep : (List.replicate k true).map Bool.not = List.replicate k false := by simp
  rw [hrep, signedSum_eq] at hs
  have h2 := signedSum_le q
  rw [signedSum_eq] at h2
  simp [List.count_append, List.count_replicate] at hs
  omega

end OMA.P_mo_454256

/-- Signed count of ends is a permutation invariant vanishing on every 1-manifold, so k = signedSum q ≤ |q|; an injection into Unit forces |q| ≤ 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_454256.main := by
  intro k
  refine ⟨?_, fun q h => OMA.P_mo_454256.bound k q h, ?_⟩
  · intro i j h
    exact Fin.ext (Prod.mk.inj h).1
  · rintro hk q h ⟨f, hf⟩
    have h1 := OMA.P_mo_454256.bound k q h
    have h2 := Fintype.card_le_of_injective f (fun i j e => hf i j e)
    simp at h2
    omega
