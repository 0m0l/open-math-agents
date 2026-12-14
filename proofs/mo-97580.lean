import OMAStatements.S_mo_97580
import Mathlib

open OMA.S_mo_97580

namespace OMA.P_mo_97580

lemma up (d : Nat) (l : List Bool) (h : Int) (hh : 0 ≤ h)
    (hv : IsGradedInterval l (h + (d : Int))) :
    IsGradedInterval (List.replicate d true ++ l) h := by
  induction d generalizing h with
  | zero => simpa using hv
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, IsGradedInterval]
    refine ⟨hh, ih (h + 1) (by omega) ?_⟩
    convert hv using 1 <;> omega

lemma down (d : Nat) (l : List Bool) (h : Int) (hh : (d : Int) ≤ h)
    (hv : IsGradedInterval l (h - (d : Int))) :
    IsGradedInterval (List.replicate d false ++ l) h := by
  induction d generalizing h with
  | zero => simpa using hv
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, IsGradedInterval]
    refine ⟨by omega, ih (h - 1) (by omega) ?_⟩
    convert hv using 1 <;> omega

lemma expand_valid (l : List (Nat × Nat)) (prev last : Nat)
    (hv : ValidDoubleSeqAux prev l last) :
    IsGradedInterval (expandDoubleSeqAux prev l last) (prev : Int) := by
  induction l generalizing prev with
  | nil =>
    simp only [ValidDoubleSeqAux] at hv
    simp only [expandDoubleSeqAux]
    apply up _ _ _ (by omega)
    have hd := down last [] ((prev : Int) + (↑(last - prev) : Int)) (by omega) (by
      simp only [IsGradedInterval]
      omega)
    simpa using hd
  | cons pv l ih =>
    rcases pv with ⟨p,v⟩
    simp only [ValidDoubleSeqAux] at hv
    simp only [expandDoubleSeqAux]
    rw [List.append_assoc]
    apply up _ _ _ (by omega)
    apply down _ _ _ (by omega)
    convert ih v hv.2.2 using 1 <;> omega

lemma expand_len (l : List (Nat × Nat)) (prev last acc : Nat)
    (hv : ValidDoubleSeqAux prev l last) :
    (expandDoubleSeqAux prev l last).length + prev + 2 * acc =
      2 * (l.foldl (fun a pv => a + pv.1 - pv.2) acc + last) := by
  induction l generalizing prev acc with
  | nil =>
    simp only [ValidDoubleSeqAux] at hv
    simp only [expandDoubleSeqAux, List.length_append, List.length_replicate, List.foldl_nil]
    omega
  | cons pv l ih =>
    rcases pv with ⟨p,v⟩
    simp only [ValidDoubleSeqAux] at hv
    have he := ih v (acc + p - v) hv.2.2
    simp only [expandDoubleSeqAux, List.length_append, List.length_replicate, List.foldl_cons]
    omega

lemma zigzag (n : Nat) : IsGradedInterval (simplexSteps n) 0 ∧
    (simplexSteps n).length = 2 * n := by
  induction n with
  | zero => simp [simplexSteps, IsGradedInterval]
  | succ n ih =>
    simp only [simplexSteps, IsGradedInterval, List.length_cons]
    constructor
    · norm_num
      exact ih.1
    · omega

def face (n : Nat) (p : Fin (n + 1)) : SimplexFace n :=
  ⟨p.succAbove, fun _ _ h => Fin.strictMono_succAbove p h⟩

lemma face_equiv (n : Nat) : Nonempty (SimplexFace n ≃ Fin (n + 1)) := by
  classical
  have hi : Function.Injective (face n) := by
    intro p q h
    apply Fin.succAbove_left_injective
    exact congrArg SimplexFace.map h
  have hs : Function.Surjective (face n) := by
    intro f
    have hf : StrictMono f.map := fun _ _ h => f.strictMono _ _ h
    have hh : ∃! x, ¬ ∃ i, f.map i = x := by
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using
        Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f.map hf.injective (by simp)
    rcases hh with ⟨p, hp, hu⟩
    have hr : Set.range (p.succAbove) = Set.range f.map := by
      ext y
      rw [Fin.range_succAbove]
      change (y ≠ p) ↔ ∃ i, f.map i = y
      constructor
      · intro hy
        by_contra hn
        exact hy (hu y hn)
      · rintro ⟨i, hi⟩ he
        exact hp ⟨i, hi.trans he⟩
    have hm := ((Fin.strictMono_succAbove p).range_inj hf).mp hr
    refine ⟨p, ?_⟩
    cases f
    unfold face
    congr
  exact ⟨(Equiv.ofBijective (face n) ⟨hi, hs⟩).symm⟩

lemma erase_pair (l : List Bool) (j : Nat) (h : Int)
    (hv : IsGradedInterval l h) (ht : l[j]? = some true)
    (hf : l[j+1]? = some false) :
    IsGradedInterval (dropAt j (dropAt (j+1) l)) h ∧
      (dropAt j (dropAt (j+1) l)).length + 2 = l.length := by
  induction j generalizing l h with
  | zero =>
    cases l with
    | nil => simp at ht
    | cons a l =>
      cases l with
      | nil => simp at hf
      | cons b l =>
        simp at ht hf
        subst a
        subst b
        simp only [dropAt, IsGradedInterval] at hv ⊢
        constructor
        · convert hv.2.2 using 1 <;> omega
        · simp
  | succ j ih =>
    cases l with
    | nil => simp at ht
    | cons a l =>
      simp only [List.getElem?_cons_succ] at ht hf
      cases a <;> simp only [IsGradedInterval, dropAt, List.length_cons] at hv ⊢
      · have hh := ih l (h - 1) hv.2 ht hf
        exact ⟨⟨hv.1, hh.1⟩, by omega⟩
      · have hh := ih l (h + 1) hv.2 ht hf
        exact ⟨⟨hv.1, hh.1⟩, by omega⟩

end OMA.P_mo_97580

open OMA.P_mo_97580

theorem OMA.solution : type_of% @OMA.S_mo_97580.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨expand_valid s.mid 0 s.lastPeak hs, by
      simpa [expandDoubleSeq, doubleSeqDim] using expand_len s.mid 0 s.lastPeak 0 hs⟩
  · intro n
    exact ⟨(zigzag n).1, (zigzag n).2, face_equiv n⟩
  · intro n g k _ _ ht hf _
    have hh := erase_pair g.steps (k+1) 0 g.valid ht hf
    have he : (dropAt (k + 1) (dropAt (k + 2) g.steps)).length + 2 = g.steps.length := hh.2
    exact ⟨hh.1, by have hl := g.len_eq; omega⟩
  · simp [ValidDoubleSeq, ValidDoubleSeqAux, zigzag2, doubleFork2, expandDoubleSeq,
      expandDoubleSeqAux, simplexSteps, doubleSeqDim, choose]
