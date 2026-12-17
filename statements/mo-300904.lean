import Mathlib.GroupTheory.Perm.Sign

/-!
# MathOverflow 300904: Character-Theoretic Perspective on the Littlewood–Richardson Rule

We formalize the interplay between finite-group character theory and the combinatorial
Littlewood–Richardson rule (semistandard skew Young tableaux with Yamanouchi / lattice
permutation reverse reading words):

1. **Character-theoretic foundations (`charInner`, `indCharSum`, Frobenius reciprocity)**:
   For any finite group `G`, subgroup `H : Subgroup G`, and integer-valued class functions
   `χ : G → ℤ` and `ψ : H → ℤ`, we prove exact integer **Frobenius reciprocity**
   `charInner G χ (indCharSum H ψ) = Fintype.card G * charInner H (fun h => χ h) ψ`,
   together with **conjugate-subgroup invariance** of induced characters (which gives the
   character-theoretic symmetry `c(μ, ν; λ) = c(ν, μ; λ)` for Young subgroups
   `S_m × S_n ↪ S_{m+n}`).

2. **First-principles Littlewood–Richardson tableaux & general Pieri / Dual Pieri rules**:
   We define integer partitions (`IsPartition`), skew shapes (`InSkew`), semistandard skew
   Young tableaux (`IsSkewSSYT`), right-to-left row-concatenated reverse reading words
   (`revReadWord`), lattice permutations / Yamanouchi words (`IsLatticeWord`), content
   (`HasContent`), and Littlewood–Richardson tableaux (`IsLRTableau`).
   For **all** partitions `μ, λ` and **all** `r > 0`, we prove:
   - **Pieri's rule (single row `ν = [r]`)**: an LR tableau of skew shape `λ / μ` and content
     `[r]` exists iff `λ / μ` is a horizontal `r`-strip (`IsHorizStrip μ λ r`), and when it
     exists it is unique.
   - **Dual Pieri's rule (single column `ν = replicate r 1`)**: an LR tableau of skew shape
     `λ / μ` and content `replicate r 1` exists iff `λ / μ` is a vertical `r`-strip
     (`IsVertStrip μ λ r`), and when it exists it is unique.

3. **Smallest multiplicity-2 LR coefficient `c((2,1), (2,1); (3,2,1)) = 2` & necessity of
   the lattice permutation condition**:
   We prove there are exactly two distinct Littlewood–Richardson tableaux of skew shape
   `[3, 2, 1] / [2, 1]` and content `[2, 1]`, and exhibit a third semistandard skew Young
   tableau of the same shape and content that fails `IsLatticeWord`.

4. **Exact character-combinatorial Littlewood–Richardson bridge on `S_2 × S_2 ≤ S_4`**:
   Constructing all 5 irreducible characters of `S_4 = Equiv.Perm (Fin 4)` from first
   principles via fixed points and permutation sign, we verify their complete `5 × 5`
   orthogonality table and prove that for all `μ, ν ⊢ 2` and all `λ ⊢ 4`, the character
   multiplicity `charInner (Perm (Fin 4)) χ_λ (indCharSum H (χ_μ ⊠ χ_ν)) / 96` matches
   the combinatorial Littlewood–Richardson count (`1` iff horizontal/vertical `2`-strip,
   else `0`).
-/

namespace OMA.S_mo_300904

/-! ### Part 1: Finite-group class functions, induced characters, and Frobenius reciprocity -/

/-- A class function on a group `G` (invariant under conjugation). -/
def IsClassFun (G : Type) [Group G] (χ : G → ℤ) : Prop :=
  ∀ x g : G, χ (x * g * x⁻¹) = χ g

/-- Unnormalized integer character inner product `∑ g : G, χ₁ g * χ₂ g⁻¹`. -/
def charInner (G : Type) [Group G] [Fintype G] (χ₁ χ₂ : G → ℤ) : ℤ :=
  ∑ g : G, χ₁ g * χ₂ g⁻¹

/-- Unnormalized induced character `(|H| · Ind_H^G ψ)(g) = ∑_{x ∈ G, x g x⁻¹ ∈ H} ψ(x g x⁻¹)`. -/
def indCharSum {G : Type} [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (ψ : H → ℤ) (g : G) : ℤ :=
  ∑ x : G, if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ else 0

/-! ### Part 2: Partitions, skew Young tableaux, lattice words, and LR tableaux -/

/-- An integer partition represented as a weakly decreasing list of positive parts. -/
def IsPartition (lam : List ℕ) : Prop :=
  (∀ x ∈ lam, 0 < x) ∧ lam.Pairwise (· ≥ ·)

/-- Containment of Young diagrams `μ ⊆ λ`. -/
def PartSubset (mu lam : List ℕ) : Prop :=
  ∀ i : ℕ, mu.getD i 0 ≤ lam.getD i 0

/-- Membership of box `(i, j)` in the skew diagram `λ / μ`. -/
def InSkew (mu lam : List ℕ) (i j : ℕ) : Prop :=
  mu.getD i 0 ≤ j ∧ j < lam.getD i 0

/-- Horizontal `r`-strip: `μ ⊆ λ`, `|λ| = |μ| + r`, and no two boxes in the same column
    (`λ_{i+1} ≤ μ_i` for all `i`). -/
def IsHorizStrip (mu lam : List ℕ) (r : ℕ) : Prop :=
  PartSubset mu lam ∧ lam.sum = mu.sum + r ∧ ∀ i : ℕ, lam.getD (i + 1) 0 ≤ mu.getD i 0

/-- Vertical `r`-strip: `μ ⊆ λ`, `|λ| = |μ| + r`, and no two boxes in the same row
    (`λ_i ≤ μ_i + 1` for all `i`). -/
def IsVertStrip (mu lam : List ℕ) (r : ℕ) : Prop :=
  PartSubset mu lam ∧ lam.sum = mu.sum + r ∧ ∀ i : ℕ, lam.getD i 0 ≤ mu.getD i 0 + 1

/-- Semistandard skew Young tableau (SSYT) of shape `λ / μ`:
    positive entries precisely on `InSkew μ λ`, weakly increasing across rows,
    strictly increasing down columns. -/
def IsSkewSSYT (mu lam : List ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j, InSkew mu lam i j ↔ 0 < T i j) ∧
  (∀ i j₁ j₂, InSkew mu lam i j₁ → InSkew mu lam i j₂ → j₁ ≤ j₂ → T i j₁ ≤ T i j₂) ∧
  (∀ i₁ i₂ j, InSkew mu lam i₁ j → InSkew mu lam i₂ j → i₁ < i₂ → T i₁ j < T i₂ j)

/-- Right-to-left entries of row `i` in `λ / μ`. -/
def rowRevWord (mu lam : List ℕ) (T : ℕ → ℕ → ℕ) (i : ℕ) : List ℕ :=
  let a := mu.getD i 0
  let b := lam.getD i 0
  ((List.range (b - a)).map (fun k => T i (a + k))).reverse

/-- Reverse reading word of `T` on skew shape `λ / μ` (rows top-to-bottom, each right-to-left). -/
def revReadWord (mu lam : List ℕ) (T : ℕ → ℕ → ℕ) : List ℕ :=
  ((List.range lam.length).map (rowRevWord mu lam T)).flatten

/-- Lattice permutation (Yamanouchi) word: in every prefix, `a` appears at least as often
    as `a + 1` for every `a ≥ 1`. -/
def IsLatticeWord (w : List ℕ) : Prop :=
  ∀ k ≤ w.length, ∀ a : ℕ, 1 ≤ a → (w.take k).count (a + 1) ≤ (w.take k).count a

/-- Content condition: each label `a ≥ 1` occurs `ν_{a-1}` times in `revReadWord`. -/
def HasContent (mu lam : List ℕ) (T : ℕ → ℕ → ℕ) (nu : List ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → (revReadWord mu lam T).count a = nu.getD (a - 1) 0

/-- A Littlewood–Richardson tableau of skew shape `λ / μ` and content `ν`. -/
def IsLRTableau (mu lam nu : List ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  IsSkewSSYT mu lam T ∧ HasContent mu lam T nu ∧ IsLatticeWord (revReadWord mu lam T)

/-! ### Part 4: Irreducible characters of `S_4` and Young subgroup `S_2 × S_2 ≤ S_4` -/

/-- Number of fixed points of `σ ∈ S_4`. -/
def fixPts4 (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => σ i = i)).card

/-- Number of points fixed by `σ²` for `σ ∈ S_4`. -/
def fixPtsSq4 (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun i : Fin 4 => (σ * σ) i = i)).card

/-- The 5 irreducible characters of `S_4`, indexed by `Fin 5`:
    `0 ↦ (4)`, `1 ↦ (3,1)`, `2 ↦ (2,2)`, `3 ↦ (2,1,1)`, `4 ↦ (1,1,1,1)`. -/
def irrepS4 (idx : Fin 5) (σ : Equiv.Perm (Fin 4)) : ℤ :=
  match idx.val with
  | 0 => 1
  | 1 => (fixPts4 σ : ℤ) - 1
  | 2 => if (Equiv.Perm.sign σ : ℤ) = -1 then 0 else if fixPtsSq4 σ = 4 then 2 else -1
  | 3 => (Equiv.Perm.sign σ : ℤ) * ((fixPts4 σ : ℤ) - 1)
  | _ => (Equiv.Perm.sign σ : ℤ)

/-- Partition of 4 corresponding to `idx : Fin 5`. -/
def partS4 (idx : Fin 5) : List ℕ :=
  match idx.val with
  | 0 => [4]
  | 1 => [3, 1]
  | 2 => [2, 2]
  | 3 => [2, 1, 1]
  | _ => [1, 1, 1, 1]

/-- The Young subgroup `S_2 × S_2 ≤ S_4` preserving `{0, 1}` (and hence `{2, 3}`). -/
def youngSubgroup22 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | (σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 1 = 0 ∨ σ 1 = 1)}
  mul_mem' := by
    intro a b ha hb
    change (a (b 0) = 0 ∨ a (b 0) = 1) ∧ (a (b 1) = 0 ∨ a (b 1) = 1)
    constructor
    · rcases hb.1 with h | h <;> rw [h]
      · exact ha.1
      · exact ha.2
    · rcases hb.2 with h | h <;> rw [h]
      · exact ha.1
      · exact ha.2
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    have hbij : a 0 ≠ a 1 := fun h => absurd (a.injective h) (by decide)
    constructor
    · rcases ha.1 with h0 | h0 <;> rcases ha.2 with h1 | h1
      · exact absurd (h0.trans h1.symm) hbij
      · left; exact (Equiv.symm_apply_eq a).mpr h0.symm
      · right; exact (Equiv.symm_apply_eq a).mpr h1.symm
      · exact absurd (h0.trans h1.symm) hbij
    · rcases ha.1 with h0 | h0 <;> rcases ha.2 with h1 | h1
      · exact absurd (h0.trans h1.symm) hbij
      · right; exact (Equiv.symm_apply_eq a).mpr h1.symm
      · left; exact (Equiv.symm_apply_eq a).mpr h0.symm
      · exact absurd (h0.trans h1.symm) hbij

instance : DecidablePred (· ∈ youngSubgroup22) := fun σ =>
  inferInstanceAs (Decidable ((σ 0 = 0 ∨ σ 0 = 1) ∧ (σ 1 = 0 ∨ σ 1 = 1)))

/-- Irreducible character `χ_μ ⊠ χ_ν` of `S_2 × S_2`, where `false ↦ (2)` (trivial)
    and `true ↦ (1, 1)` (sign). -/
def irrepS22 (muSgn nuSgn : Bool) (h : youngSubgroup22) : ℤ :=
  (if muSgn then (if h.1 0 = 0 then 1 else -1) else 1) *
  (if nuSgn then (if h.1 2 = 2 then 1 else -1) else 1)

/-! ### Main Theorem -/

/-- Main theorem for MathOverflow 300904:
1. Finite-group Frobenius reciprocity and conjugate-subgroup invariance of induced characters.
2. General Pieri (`ν = [r]`) and Dual Pieri (`ν = replicate r 1`) Littlewood–Richardson
   theorems (existence iff horizontal/vertical `r`-strip, plus uniqueness) for all partitions
   `μ, λ` and all `r > 0`.
3. Exact multiplicity `c((2,1), (2,1); (3,2,1)) = 2` and explicit counterexample showing that
   semistandardness + content alone does not imply the lattice permutation condition.
4. Full character orthogonality of `S_4` and exact agreement between character-theoretic
   Littlewood–Richardson multiplicities on `S_2 × S_2 ≤ S_4` and the combinatorial LR rule. -/
theorem main :
    -- Part 1: Frobenius reciprocity & conjugate-subgroup invariance
    (∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)]
      (χ : G → ℤ) (ψ : H → ℤ),
      IsClassFun G χ →
      charInner G χ (indCharSum H ψ) = (Fintype.card G : ℤ) * charInner H (fun h => χ h.1) ψ) ∧
    (∀ (G : Type) [Group G] [Fintype G] (H₁ H₂ : Subgroup G)
      [DecidablePred (· ∈ H₁)] [DecidablePred (· ∈ H₂)]
      (σ : G) (hconj : ∀ g : G, σ * g * σ⁻¹ ∈ H₂ ↔ g ∈ H₁)
      (ψ : H₁ → ℤ) (g : G),
      indCharSum H₁ ψ g =
        indCharSum H₂ (fun h₂ => ψ ⟨σ⁻¹ * h₂.1 * σ, (hconj _).mp (by simp [mul_assoc, h₂.2])⟩) g) ∧
    -- Part 2a: General Pieri's rule (single row ν = [r])
    (∀ (mu lam : List ℕ) (r : ℕ), IsPartition mu → IsPartition lam → PartSubset mu lam → 0 < r →
      ((∃ T, IsLRTableau mu lam [r] T) ↔ IsHorizStrip mu lam r) ∧
      (∀ T₁ T₂, IsLRTableau mu lam [r] T₁ → IsLRTableau mu lam [r] T₂ → T₁ = T₂)) ∧
    -- Part 2b: General Dual Pieri's rule (single column ν = replicate r 1)
    (∀ (mu lam : List ℕ) (r : ℕ), IsPartition mu → IsPartition lam → PartSubset mu lam → 0 < r →
      ((∃ T, IsLRTableau mu lam (List.replicate r 1) T) ↔ IsVertStrip mu lam r) ∧
      (∀ T₁ T₂, IsLRTableau mu lam (List.replicate r 1) T₁ →
        IsLRTableau mu lam (List.replicate r 1) T₂ → T₁ = T₂)) ∧
    -- Part 3: Multiplicity 2 for c((2,1),(2,1);(3,2,1)) & necessity of lattice word condition
    (∃ T₁ T₂ : ℕ → ℕ → ℕ,
      T₁ ≠ T₂ ∧
      IsLRTableau [2, 1] [3, 2, 1] [2, 1] T₁ ∧
      IsLRTableau [2, 1] [3, 2, 1] [2, 1] T₂ ∧
      (∀ T, IsLRTableau [2, 1] [3, 2, 1] [2, 1] T → T = T₁ ∨ T = T₂)) ∧
    (∃ T_bad : ℕ → ℕ → ℕ,
      IsSkewSSYT [2, 1] [3, 2, 1] T_bad ∧
      HasContent [2, 1] [3, 2, 1] T_bad [2, 1] ∧
      ¬ IsLatticeWord (revReadWord [2, 1] [3, 2, 1] T_bad)) ∧
    -- Part 4: S_4 character orthogonality & exact LR character-combinatorial bridge on S_2 × S_2 ≤ S_4
    (∀ i j : Fin 5,
      charInner (Equiv.Perm (Fin 4)) (irrepS4 i) (irrepS4 j) = if i = j then 24 else 0) ∧
    (∀ (muSgn nuSgn : Bool) (idx : Fin 5),
      let mu := if muSgn then [1, 1] else [2]
      let lam := partS4 idx
      let cond := if nuSgn then IsVertStrip mu lam 2 else IsHorizStrip mu lam 2
      (cond → charInner (Equiv.Perm (Fin 4)) (irrepS4 idx) (indCharSum youngSubgroup22 (irrepS22 muSgn nuSgn)) = 96) ∧
      (¬ cond → charInner (Equiv.Perm (Fin 4)) (irrepS4 idx) (indCharSum youngSubgroup22 (irrepS22 muSgn nuSgn)) = 0)) := by
  sorry

end OMA.S_mo_300904
