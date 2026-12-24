import OMAStatements.S_mo_281582
import Mathlib
namespace OMA.P_mo_281582
open OMA.S_mo_281582

/-- Number of top coordinates. -/
def cnt {d k : Nat} (a : Grid d k) : Nat := (Finset.univ.filter fun i => a i = top k).card

theorem zero_ne_top {k : Nat} (hk : 0 < k) : (0 : Fin (k + 1)) ≠ top k := by
  intro h; have := congrArg Fin.val h; simp [top] at this; omega

theorem reset_self {d k : Nat} (a : Grid d k) (i : Fin d) : reset a i i = 0 := by simp [reset]

theorem reset_ne {d k : Nat} (a : Grid d k) {i j : Fin d} (h : j ≠ i) : reset a i j = a j := by
  simp [reset, h]

theorem reset_comm {d k : Nat} (a : Grid d k) (i j : Fin d) :
    reset (reset a i) j = reset (reset a j) i := by
  funext l; simp only [reset]; split_ifs <;> simp_all

theorem cnt_reset {d k : Nat} (hk : 0 < k) (a : Grid d k) (i : Fin d) (hi : a i = top k) :
    cnt (reset a i) + 1 = cnt a := by
  have e : (Finset.univ.filter fun j => reset a i j = top k) =
      (Finset.univ.filter fun j => a j = top k).erase i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hj : j = i
    · subst hj; simp [reset_self, zero_ne_top hk]
    · simp [reset_ne a hj, hj]
  unfold cnt
  rw [e, Finset.card_erase_of_mem (by simp [hi])]
  have : 0 < (Finset.univ.filter fun j => a j = top k).card :=
    Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  omega

noncomputable def fx {d k : Nat} (hk : 0 < k) {V : Type} (T : Fin d → Grid d k → V → V)
    (h : {a : Grid d k // ∀ i, a i ≠ top k} → V) (a : Grid d k) : V :=
  if hx : ∃ i, a i = top k then
    T (Classical.choose hx) a (fx hk T h (reset a (Classical.choose hx)))
  else h ⟨a, fun i hi => hx ⟨i, hi⟩⟩
termination_by cnt a
decreasing_by
  have := cnt_reset hk a _ (Classical.choose_spec hx)
  omega

theorem fx_spec {d k : Nat} (hk : 0 < k) {V : Type} (T : Fin d → Grid d k → V → V)
    (h : {a : Grid d k // ∀ i, a i ≠ top k} → V)
    (hT : ∀ i j a, i ≠ j → a i = top k → a j = top k → ∀ v,
      T i a (T j (reset a i) v) = T j a (T i (reset a j) v)) :
    ∀ n (a : Grid d k), cnt a = n → ∀ i, a i = top k →
      fx hk T h a = T i a (fx hk T h (reset a i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha i hi
    have hx : ∃ i, a i = top k := ⟨i, hi⟩
    rw [fx, dif_pos hx]
    set i0 := Classical.choose hx with hi0
    have hi0t : a i0 = top k := Classical.choose_spec hx
    by_cases hii : i0 = i
    · rw [hii]
    · have c0 := cnt_reset hk a i0 hi0t
      have c1 := cnt_reset hk a i hi
      have h1 : fx hk T h (reset a i0) =
          T i (reset a i0) (fx hk T h (reset (reset a i0) i)) :=
        ih _ (by omega) _ rfl i (by rw [reset_ne a (Ne.symm hii)]; exact hi)
      have h2 : fx hk T h (reset a i) =
          T i0 (reset a i) (fx hk T h (reset (reset a i) i0)) :=
        ih _ (by omega) _ rfl i0 (by rw [reset_ne a hii]; exact hi0t)
      rw [h1, h2, reset_comm a i0 i]
      exact hT i0 i a hii hi0t hi _
end OMA.P_mo_281582

/-- Define f by well-founded recursion on the number of top coordinates, resetting a chosen top coordinate; the commutation hypothesis makes the gluing hold for every top coordinate, and uniqueness follows by the same induction. -/
theorem OMA.solution : type_of% @OMA.S_mo_281582.main := by
  intro d k hk V _ T hT nodes _ h
  refine ⟨OMA.P_mo_281582.fx hk T h, fun i a hi =>
    OMA.P_mo_281582.fx_spec hk T h hT _ a rfl i hi, ?_, ?_⟩
  · intro a ha
    rw [OMA.P_mo_281582.fx, dif_neg (by rintro ⟨i, hi⟩; exact ha i hi)]
  · intro g hg1 hg2
    funext a
    suffices ∀ n (a : OMA.S_mo_281582.Grid d k), OMA.P_mo_281582.cnt a = n →
        g a = OMA.P_mo_281582.fx hk T h a from this _ a rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      by_cases hx : ∃ i, a i = OMA.S_mo_281582.top k
      · obtain ⟨i, hi⟩ := hx
        have c1 := OMA.P_mo_281582.cnt_reset hk a i hi
        rw [hg1 i a hi, OMA.P_mo_281582.fx_spec hk T h hT _ a rfl i hi, ih _ (by omega) _ rfl]
      · push_neg at hx
        rw [hg2 a hx, OMA.P_mo_281582.fx, dif_neg (by rintro ⟨i, hi⟩; exact hx i hi)]
