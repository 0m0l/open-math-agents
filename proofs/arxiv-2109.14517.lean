import OMAStatements.S_arxiv_2109_14517
import Mathlib

-- Problem: arxiv-2109.14517
-- Upstream: https://arxiv.org/abs/2109.14517
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_arxiv_2109_14517
namespace OMA.Aux_arxiv_2109_14517

lemma choose (n k : Nat) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih => cases k <;> simp [binom, Nat.choose, ih]

lemma shuffle {α : Type} (u v : List α) :
    (shuf u v).length = (u.length + v.length).choose u.length ∧
    ∀ w ∈ shuf u v, w.length = u.length + v.length := by
  induction u generalizing v with
  | nil => simp [shuf]
  | cons a u ih =>
    induction v with
    | nil => simp [shuf]
    | cons b v jh =>
      obtain ⟨hl, hm⟩ := ih (b :: v)
      obtain ⟨hr, hn⟩ := jh
      rw [shuf]
      constructor
      · rw [List.length_append, List.length_map, List.length_map, hl, hr]
        simp only [List.length_cons, Nat.succ_add, Nat.add_succ, Nat.choose_succ_succ]
      · intro w hw
        simp only [List.mem_append, List.mem_map] at hw
        rcases hw with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
        · rw [List.length_cons, hm x hx, List.length_cons, List.length_cons]
          omega
        · rw [List.length_cons, hn x hx, List.length_cons, List.length_cons]
          omega

lemma row0 (q : Int) (j : B3) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) (false, false, false) j =
    mul8 (mul8 (R23 q) (R13 q)) (R12 q) (false, false, false) j := by
  rcases j with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [mul8, R12, R13, R23, Rmat]

lemma row1 (q : Int) (j : B3) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) (false, false, true) j =
    mul8 (mul8 (R23 q) (R13 q)) (R12 q) (false, false, true) j := by
  rcases j with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [mul8, R12, R13, R23, Rmat] <;> ring

lemma row2 (q : Int) (j : B3) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) (false, true, false) j =
    mul8 (mul8 (R23 q) (R13 q)) (R12 q) (false, true, false) j := by
  rcases j with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [mul8, R12, R13, R23, Rmat]
  ring

lemma row3 (q : Int) (j : B3) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) (false, true, true) j =
    mul8 (mul8 (R23 q) (R13 q)) (R12 q) (false, true, true) j := by
  rcases j with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [mul8, R12, R13, R23, Rmat] <;> ring

lemma row4 (q : Int) (j : B3) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) (true, false, false) j =
    mul8 (mul8 (R23 q) (R13 q)) (R12 q) (true, false, false) j := by
  rcases j with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [mul8, R12, R13, R23, Rmat]
  ring

lemma row5 (q : Int) (j : B3) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) (true, false, true) j =
    mul8 (mul8 (R23 q) (R13 q)) (R12 q) (true, false, true) j := by
  rcases j with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [mul8, R12, R13, R23, Rmat]
  ring

lemma row6 (q : Int) (j : B3) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) (true, true, false) j =
    mul8 (mul8 (R23 q) (R13 q)) (R12 q) (true, true, false) j := by
  rcases j with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [mul8, R12, R13, R23, Rmat]
  ring

lemma row7 (q : Int) (j : B3) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) (true, true, true) j =
    mul8 (mul8 (R23 q) (R13 q)) (R12 q) (true, true, true) j := by
  rcases j with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [mul8, R12, R13, R23, Rmat]

end OMA.Aux_arxiv_2109_14517

open OMA.Aux_arxiv_2109_14517

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14517.main := by
  refine ⟨fun d e => add_comm _ _, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · rintro ⟨x,y⟩
    have h : cartanA2 (x,y) (x,y) = x*x + y*y + (x-y)*(x-y) := by
      unfold cartanA2 eulerA2
      dsimp
      ring
    rw [h]
    refine ⟨rfl, by nlinarith [sq_nonneg (x-y)], ?_⟩
    simp only [Prod.mk.injEq]
    constructor
    · intro he
      constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
    · rintro ⟨rfl,rfl⟩
      simp
  · intro α u v
    rw [choose]
    exact shuffle u v
  · intro a b m n h
    simp only [slopeLe, Nat.cast_add] at *
    constructor <;> linarith
  · intro a b m n h
    simp only [slopeEq, Nat.cast_add] at *
    linarith
  · intro q
    constructor
    · funext i j
      rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
        simp [smul4, mul4, Rmat, Rdiag, Rupper] <;> ring
    · funext i j
      rcases i with ⟨_ | _, _ | _, _ | _⟩
      · exact row0 q j
      · exact row1 q j
      · exact row2 q j
      · exact row3 q j
      · exact row4 q j
      · exact row5 q j
      · exact row6 q j
      · exact row7 q j
