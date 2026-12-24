import OMAReductions.R_arxiv_2305_00279_R1
import Mathlib

/-!
# A cut-vertex obstruction to integral transposition Cayley graphs

For Conjecture 1 of https://arxiv.org/abs/2305.00279 we refine the necessity
direction of @dynamicwebpaige's reduction (PR #195014).

After deleting a cut vertex v, weight two sides by the opposite neighbor
counts with opposite signs. The Laplacian of this function is its restriction
to the neighbors of v. Lifting to the symmetric group, the gap between
consecutive integers forces this restriction to be fixed by the Laplacian.
Consequently there can be no vertex at distance two from v. H4 leaves the
classification of graphs obeying this restriction open.
-/
-- Credit: @pankajarm

namespace OMA.R_arxiv_2305_00279_R1_H2_R1

open OMA.S_arxiv_2305_00279
open scoped Matrix Classical

/-- An integral spectral gap forces equality when the image is a truncation. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), A.IsHermitian →
    (∀ z : ℂ, A.charpoly.IsRoot z → ∃ k : ℤ, z = (k : ℂ)) →
    ∀ (d : ℕ) (f : ι → ℂ), let t := (d : ℂ) • f - A *ᵥ f
    (∀ i, t i = 0 ∨ t i = f i) → (d : ℂ) • t - A *ᵥ t = t

/-- Pullback along evaluation of inverse permutations intertwines the Laplacians. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Graph n), ∃ d : ℕ, ∀ (f : Fin n → ℂ) (v : Fin n) (p : Equiv.Perm (Fin n)),
    (d : ℂ) * f (p.symm v) - (cayleyMatrix G *ᵥ (fun q => f (q.symm v))) p =
      ∑ j : Fin n, if G.Adj (p.symm v) j then f (p.symm v) - f j else 0

/-- Under truncation rigidity each cut vertex dominates its component. -/
def H3 : Prop := ∀ (n : ℕ) (G : Graph n),
  let L := fun (f : Fin n → ℂ) (i : Fin n) =>
    ∑ j : Fin n, if G.Adj i j then f i - f j else 0
  (∀ f : Fin n → ℂ, (∀ i, L f i = 0 ∨ L f i = f i) → L (L f) = L f) →
  ∀ (v : Fin n) (S : Finset (Fin n)), v ∉ S →
    (∀ i ∈ S, ∀ j, G.Adj i j → j = v ∨ j ∈ S) →
    (∃ i ∈ S, G.Adj v i) → (∃ j ∉ S, G.Adj v j) →
    ∀ i j, G.Adj v i → G.Adj i j → j ≠ v → G.Adj v j

/-- Remaining direction, restricted to graphs satisfying the cut obstruction. -/
def H4 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G : Graph n, IntegralCayley G →
    (∀ (v : Fin n) (S : Finset (Fin n)), v ∉ S →
      (∀ i ∈ S, ∀ j, G.Adj i j → j = v ∨ j ∈ S) →
      (∃ i ∈ S, G.Adj v i) → (∃ j ∉ S, G.Adj v j) →
      ∀ i j, G.Adj v i → G.Adj i j → j ≠ v → G.Adj v j) →
    ∃ depth : ℕ, GeneralizedAtMost depth Set.univ G

private theorem herm {n : ℕ} (G : Graph n) : (cayleyMatrix G).IsHermitian := by
  have rev (p q : Equiv.Perm (Fin n)) :
      (∃ u v, G.Adj u v ∧ q = p * Equiv.swap u v) →
        ∃ u v, G.Adj u v ∧ p = q * Equiv.swap u v := by
    rintro ⟨u, v, huv, rfl⟩
    exact ⟨u, v, huv, by rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
  unfold Matrix.IsHermitian
  ext p q
  have e := Iff.intro (rev q p) (rev p q)
  simp [Matrix.conjTranspose_apply, cayleyMatrix, e]

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2305_00279_R1.H2 := by
  intro spec lift cut rem n hn G hi
  apply rem n hn G hi
  apply cut n G
  intro f hf
  obtain ⟨d, hd⟩ := lift n G
  let L := fun (g : Fin n → ℂ) (i : Fin n) =>
    ∑ j : Fin n, if G.Adj i j then g i - g j else 0
  funext v
  let F := fun (g : Fin n → ℂ) (p : Equiv.Perm (Fin n)) => g (p.symm v)
  let B := fun (g : Equiv.Perm (Fin n) → ℂ) => (d : ℂ) • g - cayleyMatrix G *ᵥ g
  have intertwine (g : Fin n → ℂ) : B (F g) = F (L g) := funext (hd g v)
  have z := spec _ (cayleyMatrix G) (herm G) hi d (F f)
  change (∀ p, B (F f) p = 0 ∨ B (F f) p = F f p) → B (B (F f)) = B (F f) at z
  rw [intertwine, intertwine] at z
  exact congrFun (z fun p => hf (p.symm v)) 1

end OMA.R_arxiv_2305_00279_R1_H2_R1
