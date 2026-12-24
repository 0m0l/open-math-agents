import OMAStatements.S_mo_423477
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange

open OMA.S_mo_423477

namespace OMA.P_mo_423477

def wordsUpTo (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => [] :: (List.finRange n).flatMap
      (fun i => (wordsUpTo n k).map (List.cons i))

theorem mem_wordsUpTo {n k : Nat} {w : List (Fin n)} (hw : w.length ≤ k) :
    w ∈ wordsUpTo n k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons i w => simp at hw
  | succ k ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons i w =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨i, by simp, List.mem_map.mpr ⟨w, ih ?_, rfl⟩⟩
      simpa using hw

theorem noEmptyDifferential {n : Nat} (g : Fin n → FreeAlg n)
    (hg : ∀ i, [] ∉ g i) (p : FreeAlg n) :
    [] ∉ dAlg g p := by
  have wordCase (w : List (Fin n)) : [] ∉ dWord g w := by
    cases w with
    | nil => simp [dWord]
    | cons i w =>
      intro h
      simp only [dWord, freeMul, List.mem_append, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨u, hu, v, _, huv⟩ | ⟨u, hu, v, _, huv⟩
      · exact hg i ((List.append_eq_nil_iff.mp huv).1 ▸ hu)
      · simp at hu
        subst u
        simp at huv
  intro h
  obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
  exact wordCase w hw

theorem parityEmptyOfNotMem {n : Nat} (p : FreeAlg n) (h : [] ∉ p) :
    parityIn [] p = false := by
  induction p with
  | nil => rfl
  | cons u p ih =>
    have hu : u ≠ [] := fun he => h (he ▸ List.mem_cons_self)
    have hp : [] ∉ p := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [parityIn, hu, ih hp]

theorem noUnitBoundary {n : Nat} (g : Fin n → FreeAlg n)
    (hg : ∀ i, [] ∉ g i) : ¬ ∃ p, AlgEq (dAlg g p) [[]] := by
  rintro ⟨p, hp⟩
  have h := hp []
  rw [parityEmptyOfNotMem _ (noEmptyDifferential g hg p)] at h
  contradiction

end OMA.P_mo_423477

open OMA.P_mo_423477

theorem OMA.solution : type_of% @OMA.S_mo_423477.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A D
    constructor
    · constructor
      · intro h
        exact h D.one D.d_one
      · rintro ⟨e, he⟩ z hz
        refine ⟨D.mul e z, ?_⟩
        rw [D.d_leibniz, he, hz, D.one_mul, D.mul_zero, D.add_comm z, D.zero_add]
    · rintro ⟨e, he⟩ ⟨aug⟩
      have h := aug.eval_d e
      rw [he, aug.eval_one] at h
      contradiction
  · intro n deg hdeg
    have hlen (w : List (Fin n)) : w.length ≤ wordDeg deg w := by
      induction w with
      | nil => simp [wordDeg]
      | cons i w ih =>
        have hi := hdeg i
        simp only [List.length_cons, wordDeg]
        omega
    refine ⟨hlen, ?_, ?_⟩
    · intro w
      constructor
      · intro h
        have hw := hlen w
        rw [h] at hw
        exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      · rintro rfl
        rfl
    · intro N
      refine ⟨(wordsUpTo n N).filter (fun w => decide (wordDeg deg w = N)), ?_⟩
      intro w
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨mem_wordsUpTo (h ▸ hlen w), h⟩⟩
  · intro n deg g hdeg hg
    have he (i : Fin n) : [] ∉ g i := by
      intro h
      have hd := hg i [] h
      have hi := hdeg i
      simp only [wordDeg] at hd
      omega
    exact ⟨fun p => parityEmptyOfNotMem _ (noEmptyDifferential g he p), noUnitBoundary g he⟩
  · dsimp only
    refine ⟨fun _ => Nat.le.refl, ?_, noUnitBoundary _ (by simp), ?_, ?_⟩
    · intro i u hu
      simp at hu
    · intro i u hu
      simp at hu
      subst u
      rfl
    · exact ⟨[[0]], fun _ => rfl⟩
