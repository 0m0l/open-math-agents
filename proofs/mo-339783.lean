import OMAStatements.S_mo_339783
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_mo_339783 MvPolynomial

private theorem countListed : Nat.card {b // Listed b} = 34 := by
  letI : DecidablePred Listed := fun b => by
    unfold Listed
    infer_instance
  rw [Nat.card_eq_fintype_card]
  decide

private theorem bitcast (b : Fin 6 → Bool) (i : Fin 6) :
    pt b i = ((b i).toNat : ℂ) := by
  cases h : b i <;> simp [pt, h]

private theorem bitsq (b : Fin 6 → Bool) (i : Fin 6) :
    pt b i ^ 2 = pt b i := by
  cases h : b i <;> simp [pt, h]

private theorem bitcube (b : Fin 6 → Bool) (i : Fin 6) :
    pt b i ^ 3 = pt b i := by
  cases h : b i <;> simp [pt, h]

private theorem sval (b : Fin 6 → Bool) (h : Listed b) :
    eval (pt b) s = 0 ∨ eval (pt b) s = 1 := by
  simp only [s, map_add, map_sub, eval_X, bitcast]
  rcases h.2 with h | h
  · left
    have hc := congrArg (fun n : ℕ => (n : ℂ)) h
    push_cast at hc
    linear_combination hc
  · right
    have hc := congrArg (fun n : ℕ => (n : ℂ)) h
    push_cast at hc
    linear_combination hc

private theorem derivRel (b : Fin 6 → Bool) (h : Listed b) (i : Fin 6) :
    2 * eval (pt b) (pderiv i G) = 3 * eval (pt b) (pderiv i F) := by
  have hs : eval (pt b) s ^ 2 = eval (pt b) s := by
    rcases sval b h with hh | hh <;> rw [hh] <;> norm_num
  simp only [F, G, map_add, map_sub, pderiv_pow, map_mul, map_pow,
    map_natCast, eval_X, Nat.reduceSub, pow_one, bitsq, hs]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_339783.main := by
  refine ⟨?_, countListed, ?_⟩
  · intro b h
    have h2 : eval (pt b) s ^ 2 = eval (pt b) s := by
      rcases sval b h with hh | hh <;> rw [hh] <;> norm_num
    have h3 : eval (pt b) s ^ 3 = eval (pt b) s := by
      rcases sval b h with hh | hh <;> rw [hh] <;> norm_num
    refine ⟨?_, ?_, ?_⟩
    · simp only [F, map_add, map_sub, map_pow, eval_X, bitsq, h2]
      simp [s]
    · simp only [G, map_add, map_sub, map_pow, eval_X, bitcube, h3]
      simp [s]
    · intro i j
      have hi := derivRel b h i
      have hj := derivRel b h j
      linear_combination (eval (pt b) (pderiv i F) * hj -
        eval (pt b) (pderiv j F) * hi) / 2
  · intro b b' hb hb' c he
    obtain ⟨i, hi⟩ := hb.1
    obtain ⟨j, hj⟩ := hb'.1
    have hpoint (k : Fin 6) : pt b' k = c * pt b k := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun he k
    have hc0 : c ≠ 0 := by
      intro hc
      simpa [pt, hj, hc] using hpoint j
    have hc1 : c = 1 := by
      have hh := hpoint i
      cases hh' : b' i with
      | false => simp [pt, hi, hh'] at hh; exact (hc0 hh.symm).elim
      | true => simpa [pt, hi, hh'] using hh.symm
    funext k
    have hh := hpoint k
    cases hk : b k <;> cases hk' : b' k <;> simp_all [pt, hc1]
