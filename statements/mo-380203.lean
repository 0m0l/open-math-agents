import Mathlib
/-! # Word/Loop in L(Λ)
https://mathoverflow.net/questions/380203

A recursive contraction formula using the Chevalley operator relations. `A i j`
is the Cartan entry and `lam i` is the highest weight on the simple coroot.
-/
namespace OMA.S_mo_380203
variable {I K V : Type*} [DecidableEq I] [Field K] [AddCommGroup V] [Module K V]
def word (g : I → V →ₗ[K] V) (v : V) : List I → V
| [] => v
| j::t => g j (word g v t)
def wt (A : I → I → K) (lam : I → K) (i : I) : List I → K
| [] => lam i
| j::t => wt A lam i t - A i j
/-- Sum over deletions of a matching letter, weighted by the suffix weight. -/
def contract (A : I → I → K) (lam : I → K) (i : I) (k : List I → K) : List I → K
| [] => 0
| j::t => contract A lam i (fun s => k (j::s)) t + (if i=j then wt A lam i t * k t else 0)
/-- The raising letters are supplied in order of application (rightmost first). -/
def coeff (A : I → I → K) (lam : I → K) : List I → List I → K
| [], q => if q.isEmpty then 1 else 0
| i::r, q => contract A lam i (coeff A lam r) q

theorem main : ∀ {I K V : Type*} [DecidableEq I] [Field K] [AddCommGroup V] [Module K V]
 (A : I → I → K) (lam : I → K) (e f h : I → V →ₗ[K] V) (v : V),
 (∀ i, e i v = 0) → (∀ i, h i v = lam i • v) →
 (∀ i j x, e i (f j x) = f j (e i x) + (if i=j then h i x else 0)) →
 (∀ i j x, h i (f j x) = f j (h i x) - A i j • f j x) →
 ∀ (p q : List I), (∀ i, p.count i = q.count i) →
 word e (word f v q) p = coeff A lam p.reverse q • v := by sorry
end OMA.S_mo_380203
