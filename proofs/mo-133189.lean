import OMAStatements.S_mo_133189
import Mathlib
open OMA.S_mo_133189
private theorem bound (m : ℤ) (hm : 3 ≤ m) (b : Bool) (w : List Bool)
    (hc : (b::w).IsChain (· ≠ ·)) (hl : (b::w).getLast? = some false) :
    let p := act m (b::w) (1,1)
    if b then p.1 < 0 ∧ -p.1 < p.2 else p.2 < 0 ∧ -p.2 < p.1 := by
  induction w generalizing b with
  | nil =>
    simp at hl
    subst b
    simp [act,OMA.S_mo_133189.refl] <;> omega
  | cons c w ih =>
    have h := ih c (List.isChain_cons_cons.mp hc).2 (by simpa using hl)
    have hn := (List.isChain_cons_cons.mp hc).1
    change (let p := OMA.S_mo_133189.refl m b (act m (c::w) (1,1)); if b then p.1 < 0 ∧ -p.1 < p.2 else p.2 < 0 ∧ -p.2 < p.1)
    generalize act m (c::w) (1,1) = p at h ⊢
    clear ih hl hc
    cases b <;> cases c <;> try contradiction
    all_goals dsimp [OMA.S_mo_133189.refl] at h ⊢
    · have hp : 0 ≤ p.2 := by omega
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp]
    · have hp : 0 ≤ p.1 := by omega
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hm) hp]

theorem OMA.solution : type_of% @OMA.S_mo_133189.main := by
  intro m hm w hc hl
  cases w with
  | nil => simp at hl
  | cons b w =>
    have h := bound m hm b w hc hl
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at h <;> omega
