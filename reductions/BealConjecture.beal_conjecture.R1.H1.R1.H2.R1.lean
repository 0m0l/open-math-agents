import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1

/-!
# Singular-Chart Trace-Norm Vanishing Reduction for the `(5, p, 3)` Beal Modular Input

Eliminates the explicit hyperelliptic point-counting formula `traceNorm` and `fits` from
`BealConjecture.beal_conjecture.R1.H1.R1.H2`, reducing it to its exact Diophantine divisibility
equivalent `(11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c`:

* `H1`: for any primitive solution `a^5 + b^p = c^3` (`0 < p`, `a.Coprime b`), the divisibility
  conditions `(11 ∣ c ∨ 19 ∣ a)` and `29 ∣ a * c` force the local coprimality charts
  `(11, 2)`, `(19, 1)`, `(29, 1)`, `(29, 2)`, on each of which `traceNorm l chart 1 = 0`,
  hence `(fits a b c p 11 ∨ fits a b c p 19) ∧ fits a b c p 29`.
* `H2`: the modular divisibility input `(11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c` for primitive
  `(5, p, 3)` solutions with `p > 109` prime, `b` odd coprime to `15`, and `3 ∤ c`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1

/-- Singular-chart vanishing bridge: for `a.Coprime b`, `0 < p`, and `a^5 + b^p = c^3`, the
divisibilities `11 ∣ c ∨ 19 ∣ a` and `29 ∣ a * c` imply the `fits` conditions at `11, 19, 29`. -/
def H1 : Prop :=
  let traceNorm (l chart t : Nat) : Int :=
    let mask := if l=11 then 570 else if l=19 then 199410 else 332473074
    let chi (r : Nat) : Int := if r=0 then 0 else if mask.testBit r then 1 else -1
    let val (a b : Nat) :=
      let m := a*a
      let n := b*b
      let u := a*(m+6*n)
      let v := b*(3*m+2*n)
      let s := if chart=1 then 0 else 5
      let f := if chart=2 then 0 else l-12%l
      let g := if chart=1 then 0 else 10*t
      ((s*(u*u+2*v*v)+f*a*(m*m+20*m*n+20*n*n)+g*u+t*t)%l,
       (s*2*u*v+f*b*(5*m*m+20*m*n+4*n*n)+g*v)%l)
    let e : Int := if chart=1 then 0 else 1
    let xs := List.range l
    let ys := xs.map (fun a => (val a 0).1)
    let tr := -e - (ys.map chi).sum
    let s2 := (ys.filter (· != 0)).length + 2 * ((List.range (l/2)).map fun j =>
      (xs.map fun a => let v := val a (j+1); chi ((v.1*v.1+(l-2)*v.2*v.2)%l)).sum).sum
    (tr*tr+e+s2)/2-2*(l:Int)
  let fits (a b c p l : Nat) := if l ∣ b then p ∣ l+1 else
    ∃ t : Fin l, (if l ∣ a ∨ l ∣ c then 0 else 1) < t.val ∧
      (p:Int) ∣ traceNorm l (if l ∣ a then 1 else if l ∣ c then 2 else 0) t.val
  ∀ {a b c p : Nat}, 0 < p → a.Coprime b → a ^ 5 + b ^ p = c ^ 3 →
    (11 ∣ c ∨ 19 ∣ a) → 29 ∣ a * c →
    (fits a b c p 11 ∨ fits a b c p 19) ∧ fits a b c p 29

/-- Clean Diophantine form of the modular level-lowering input at `l ∈ {11, 19, 29}` for
primitive `(5, p, 3)` solutions. -/
def H2 : Prop :=
  ∀ {a b c p : Nat}, 0 < a → 0 < b → 0 < c → a.Coprime b → p.Prime →
    109 < p → b % 2 = 1 → b.Coprime 15 → ¬ 3 ∣ c → a ^ 5 + b ^ p = c ^ 3 →
    (11 ∣ c ∨ 19 ∣ a) ∧ 29 ∣ a * c

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 a b c p ha hb hc hab hp hp109 hodd h15 h3 heq
  obtain ⟨h1119, h29⟩ := h2 ha hb hc hab hp hp109 hodd h15 h3 heq
  exact h1 hp.pos hab heq h1119 h29

end OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1
