import OMAReductions.R_mo_511219_R1

/-! Uniform fixed-distance shells of polygon triangulations.
Source: Sudharsan Rajendiran, https://mathoverflow.net/questions/511219 .
With D = n−3, independent choices of initial diagonal flips give the
leading binomial term. An explicit threshold makes the strict inequality
uniform in the triangulation for each fixed shell. -/

namespace OMA.R_mo_511219_R1_H4_R1
open OMA.S_mo_511219
open scoped Classical

/-- All centers satisfy the first-shell inequality and eventual strict
log-concavity at each fixed distance, with an effective threshold. -/
def H1 : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ T : Tri n,
  s n T 0 * s n T 2 ≤ s n T 1 ^ 2 ∧
  ∀ k : ℕ, 2 ≤ k →
    let K := k+1
    (8*K+1)*(4*K.factorial+K^2+5*K^2*K.factorial+K+1) ≤ n-3 →
    s n T (k-1) * s n T (k+1) < s n T k ^ 2

/-- For any fixed distance only polygon sizes below the explicit threshold
remain, with the fan and near-fan symmetry orbits already removed. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 3 ≤ n →
  let Fset := Finset.univ.filter (fun d : Fin n × Fin n => IsDiag n d ∧ d.1.val = 0)
  let fam (X : Tri n) := X.val = Fset ∨ ∃ j l r : Fin n,
    l.val+1 = j.val ∧ j.val+1 = r.val ∧ IsDiag n (0,j) ∧
    X.val = insert (l,r) (Fset.erase (0,j))
  ∀ T : Tri n, (∀ (X : Tri n) (f : (assoc n) ≃g (assoc n)), fam X → f X ≠ T) →
    ∀ k : ℕ, 2 ≤ k →
      let K := k+1
      n-3 < (8*K+1)*(4*K.factorial+K^2+5*K^2*K.factorial+K+1) →
      s n T (k-1) * s n T (k+1) ≤ s n T k ^ 2

theorem main : H1 → H2 → OMA.R_mo_511219_R1.H4 := by
  intro uniform residual n nz hn
  dsimp only
  intro T outside k hk
  obtain ⟨first,large⟩:=uniform n hn T
  by_cases one : k=1
  · subst k;exact first
  have two : 2≤k := by omega
  let K:=k+1
  by_cases enough : (8*K+1)*(4*K.factorial+K^2+5*K^2*K.factorial+K+1) ≤ n-3
  · exact (large k two enough).le
  · exact residual n hn T outside k two (lt_of_not_ge enough)

end OMA.R_mo_511219_R1_H4_R1
