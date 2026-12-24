import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R2
-- Credit: @ipt01titus

/-!
A short prefix with a small circuit should have a singleton state fibre.
The code budget (r+1)*n^3 allows at most floor(n^3/8) old gates. The
first hypothesis is a circuit construction with no scanner. The second
asks for a collision with one small endpoint, with no recognizer or readout.
The implication below amplifies one collision to more tables than codes.

For the construction, reserve five blocks of controls among the high inputs.
Gate x by the conjunction of the five block ORs. Pick one control per block
and permute the chosen five to just above the r data bits. With the other
controls zero, the initial segment is 31 zero blocks followed by x.
Distinct choices have disjoint active blocks. Changing selected blocks to y
gives the cube, since permuting inputs preserves the NAND gate budget.
There are at least floor(n/10)^5 choices when 2*r ≤ n, enough for the
2*(n+1)^4+1 edits for all sufficiently large n. The additional gates
cost O(n) against the quadratic gap between the two gate budgets.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2

open ComplexityTheory

/-- Independent edits. Each edge, after permuting variables, replaces x
by y after the same zero padding, keeping a common tail on that edge. -/
def H1 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  let bit := fun (t a : List Bool) =>
    (t[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false
  let fits := fun (n b : ℕ) (t : List Bool) =>
    ∃ c : List Bool, c.length ≤ b ∧ ∀ a : List Bool, a.length = n → eval (c,a) = bit t a
  ∃ N : ℕ, ∀ n r : ℕ, N ≤ n → r+r ≤ n → ∀ x y : List Bool,
    x.length = 2^r → y.length = 2^r → x ≠ y → fits r ((r+1)*n^3) x →
    let b := (n+1)^4
    let ok := fits n b
    let pad := List.replicate (31 * 2^r) false
    ∃ cube : Finset (Fin (2*b+1)) → List Bool,
      (∀ A B, A ≠ B → ∃ a : List Bool, a.length = n ∧ bit (cube A) a ≠ bit (cube B) a) ∧
      ok (cube ∅) ∧
      ∀ A i, i ∉ A → ∃ t : List Bool, (pad ++ x ++ t).length = 2^n ∧
        (ok (cube A) ↔ ok (pad ++ x ++ t)) ∧
        (ok (cube (insert i A)) ↔ ok (pad ++ y ++ t))

/-- The open computational step. At arbitrarily large widths, a uniform
bounded update merges two distinct short inputs, one with a small NAND code.
Only states on prefixes are constrained. No output function is assumed. -/
def H2 : Prop :=
  let eval : (List Bool × List Bool) → Bool := fun input =>
    let bits := input.1
    let addr := input.2
    let w := 4 * (addr.length + 1)
    let read := fun start : ℕ =>
      ((bits.drop start).take w).foldl (fun j b => 2*j + cond b 1 0) 0
    let wires := (List.range (bits.length / (2*w))).foldl (fun (wires : List Bool) g =>
      let a := (wires[read (2*w*g)]?).getD false
      let b := (wires[read (2*w*g+w)]?).getD false
      wires ++ [!(a && b)]) (false :: true :: addr)
    if bits.length % (2*w) = 0 then wires.getLastD false else false
  ∀ (init : List Bool → List Bool) (step : List Bool × Bool → List Bool) (k : ℕ),
    IsPolyTime init → IsPolyTime step →
    let scan := fun (n : ℕ) (t : List Bool) =>
      t.foldl (fun s b => step (s,b)) (init (List.replicate n false))
    (∀ n t, t.length ≤ 2^n → (scan n t).length ≤ (n+1)^k+k) →
    ∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ r+r ≤ n ∧
      ∃ x y : List Bool, x.length = 2^r ∧ y.length = 2^r ∧ x ≠ y ∧
        (∃ c : List Bool, c.length ≤ (r+1)*n^3 ∧ ∀ a : List Bool, a.length = r →
          eval (c,a) = (x[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false) ∧
        let pad := List.replicate (31 * 2^r) false
        scan n (pad ++ x) = scan n (pad ++ y)

/-- Padded option-valued words distinguish codes of different lengths. -/
lemma no_code_cube (b : ℕ) (c : Finset (Fin (2*b+1)) → List Bool)
    (bound : ∀ A, (c A).length ≤ b) (inj : Function.Injective c) : False := by
  let key := fun (A : Finset (Fin (2*b+1))) (j : Fin b) => (c A)[j.val]?
  have unique : Function.Injective key := by
    intro A B h
    apply inj
    apply List.ext_getElem?
    intro j
    by_cases hj : j < b
    · exact congrFun h ⟨j,hj⟩
    · rw [List.getElem?_eq_none (le_trans (bound A) (Nat.le_of_not_gt hj)),
          List.getElem?_eq_none (le_trans (bound B) (Nat.le_of_not_gt hj))]
  have hc := Fintype.card_le_of_injective key unique
  simp only [Fintype.card_finset, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_option, Fintype.card_bool] at hc
  change (2:ℕ)^(2*b+1) ≤ 3^b at hc
  have sm : (3:ℕ)^b ≤ (2^2)^b := Nat.pow_le_pow_left (by decide) b
  rw [pow_succ, pow_mul] at hc
  have hp : 0 < ((2:ℕ)^2)^b := by positivity
  omega

/-- Closure under a single edit suffices for arbitrary subsets. -/
lemma propagate {m : ℕ} (cube : Finset (Fin m) → List Bool) (ok : List Bool → Prop)
    (base : ok (cube ∅))
    (edge : ∀ A i, i ∉ A → (ok (cube A) ↔ ok (cube (insert i A)))) :
    ∀ A, ok (cube A) := by
  intro A
  induction A using Finset.induction_on with
  | empty => exact base
  | @insert i A hi ih => exact (edge A i hi).mp ih

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1.H2 := by
  intro build collision
  unfold H1 at build
  unfold H2 at collision
  unfold OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1.H2
  intro eval
  obtain ⟨N, build⟩ := build
  rintro ⟨init, step, out, k, hi, hs, _, budget, correct⟩
  obtain ⟨n, r, hn, hr, x, y, hx, hy, hxy, easy, merge⟩ :=
    collision init step k hi hs budget N
  obtain ⟨cube, distinct, base, edges⟩ := build n r hn hr x y hx hy hxy easy
  let pad := List.replicate (31 * 2^r) false
  have same (t : List Bool) :
      (pad ++ x ++ t).foldl (fun s b => step (s,b)) (init (List.replicate n false)) =
      (pad ++ y ++ t).foldl (fun s b => step (s,b)) (init (List.replicate n false)) := by
    have h := congrArg (fun s => t.foldl (fun u b => step (u,b)) s) merge
    change t.foldl _ ((pad ++ x).foldl (fun s b => step (s,b)) (init (List.replicate n false))) =
      t.foldl _ ((pad ++ y).foldl (fun s b => step (s,b)) (init (List.replicate n false))) at h
    simpa only [List.foldl_append] using h
  have transfer (t : List Bool) :
      out ((pad ++ x ++ t).foldl (fun s b => step (s,b)) (init (List.replicate n false))) = true ↔
      out ((pad ++ y ++ t).foldl (fun s b => step (s,b)) (init (List.replicate n false))) = true := by
    rw [same t]
  let ok := fun t : List Bool => ∃ c : List Bool, c.length ≤ (n+1)^4 ∧
    ∀ a : List Bool, a.length = n →
      eval (c,a) = (t[a.foldl (fun j b => 2*j + cond b 1 0) 0]?).getD false
  have allFit : ∀ A, ok (cube A) := by
    refine propagate cube ok base ?_
    intro A i hiA
    obtain ⟨t, len, left, right⟩ := edges A i hiA
    have len' : (pad ++ y ++ t).length = 2^n := by
      change (pad ++ x ++ t).length = 2^n at len
      simp only [List.length_append, hx] at len
      simpa only [List.length_append, hy] using len
    exact left.trans ((correct n _ len).symm.trans
      ((transfer t).trans ((correct n _ len').trans right.symm)))
  unfold ok at allFit
  choose c small realizes using allFit
  apply no_code_cube ((n+1)^4) c small
  intro A B eq
  by_contra ne
  obtain ⟨a, ha, diff⟩ := distinct A B ne
  apply diff
  have e := realizes A a ha
  rw [eq] at e
  exact e.symm.trans (realizes B a ha)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R2
