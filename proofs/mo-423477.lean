import OMAStatements.S_mo_423477
import Mathlib.Data.List.FinRange

open OMA.S_mo_423477

namespace WordHelpers

variable {n : Nat}

private theorem bounded (n k : Nat) :
    ∃ L : FreeAlg n, ∀ w, w ∈ L ↔ w.length ≤ k := by
  induction k with
  | zero =>
    exact ⟨[[]], fun w => by simp⟩
  | succ k ih =>
    obtain ⟨L, h⟩ := ih
    refine ⟨[] :: (List.finRange n).flatMap (fun i => L.map (List.cons i)), ?_⟩
    intro w
    cases w with
    | nil => simp
    | cons i t => simp [List.mem_flatMap, List.mem_map, List.mem_finRange, h]

private theorem noConstant (g : Fin n → FreeAlg n) (hg : ∀ i, [] ∉ g i) :
    (∀ p, parityIn [] (dAlg g p) = false) ∧ ¬ ∃ p, AlgEq (dAlg g p) [[]] := by
  have hw : ∀ w, [] ∉ dWord g w := by
    intro w
    cases w with
    | nil => simp [dWord]
    | cons i t =>
      simp [dWord, freeMul, List.mem_flatMap, List.mem_map, hg]
  have hp : ∀ q : FreeAlg n, [] ∉ q → parityIn [] q = false := by
    intro q
    induction q with
    | nil => intro _; rfl
    | cons u t ih =>
      intro h
      have hu : u ≠ [] := fun e => h (e ▸ List.mem_cons_self)
      have ht : [] ∉ t := fun e => h (List.mem_cons_of_mem _ e)
      simp [parityIn, hu, ih ht]
  have hd : ∀ p, parityIn [] (dAlg g p) = false := by
    intro p
    apply hp
    simp [dAlg, List.mem_flatMap, hw]
  refine ⟨hd, ?_⟩
  rintro ⟨p, h⟩
  have he := h []
  rw [hd] at he
  contradiction

end WordHelpers

open WordHelpers

theorem OMA.solution : type_of% @OMA.S_mo_423477.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A D
    refine ⟨⟨fun h => h D.one D.d_one, ?_⟩, ?_⟩
    · rintro ⟨e, he⟩ z hz
      exact ⟨D.mul z e, by rw [D.d_leibniz, hz, he, D.zero_mul, D.zero_add, D.mul_one]⟩
    · rintro ⟨e, he⟩ ⟨a⟩
      have h := a.eval_d e
      rw [he, a.eval_one] at h
      contradiction
  · intro n deg hd
    have hl : ∀ w, List.length w ≤ wordDeg deg w := by
      intro w
      induction w with
      | nil => exact Nat.le_refl 0
      | cons i t ih =>
        simp only [List.length_cons, wordDeg]
        have := hd i
        omega
    refine ⟨hl, ?_, ?_⟩
    · intro w
      constructor
      · intro h
        have := hl w
        rw [h] at this
        simpa using this
      · rintro rfl
        rfl
    · intro N
      obtain ⟨L, hL⟩ := bounded n N
      refine ⟨L.filter (fun w => wordDeg deg w == N), ?_⟩
      intro w
      simp only [List.mem_filter, hL, beq_iff_eq]
      exact ⟨And.right, fun h => ⟨h ▸ hl w, h⟩⟩
  · intro n deg g hd hg
    apply noConstant
    intro i hi
    have h := hg i [] hi
    simp only [wordDeg] at h
    have := hd i
    omega
  · refine ⟨fun _ => Nat.le_refl 1, ?_, ?_, ?_, ?_⟩
    · intro i u h
      cases h
    · exact (noConstant (n := 1) (fun _ => []) (by simp)).2
    · intro i u h
      have hu : u = [] := List.mem_singleton.mp h
      subst u
      rfl
    · exact ⟨[[0]], fun _ => rfl⟩
