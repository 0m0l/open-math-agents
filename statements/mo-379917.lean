import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic

/-!
# Statement for `mo-379917`: Minimal Faithful Permutation Degree of Finite Simple and Sporadic Groups

We formalize the exact characterization of the minimal degree $n$ (and hence minimal symmetric group
order $n!$) such that a finite group $G$ embeds into $S_n = \operatorname{Equiv.Perm}(\operatorname{Fin} n)$:
1. The universal Johnson--Wright orbit-core characterization for all finite groups $G$;
2. The exact reduction for every finite simple group $G$ (in particular all 26 sporadic groups),
   showing that $G \hookrightarrow S_n$ iff $G$ has a proper subgroup of index $\le n$, iff $G$ has
   a maximal subgroup (`IsCoatom`) of index $\le n$ (so $\mu(G) = \min_{M \lessdot G} [G : M]$);
3. For every non-abelian finite simple group $G$, every faithful permutation representation
   $G \hookrightarrow S_n$ lands in the alternating group $A_n$, forcing $2 \cdot |G| \mid n!$ and
   $p \le n$ for every prime $p \mid |G|$;
4. Sharpness of simplicity via the non-simple group $C_4$, which has a maximal subgroup of index $2$
   yet minimal faithful permutation degree $4$.
-/

namespace OMA.S_mo_379917

/-- A group $G$ admits a faithful permutation representation of degree $n$ (equivalently, is
isomorphic to a subgroup of $S_n = \operatorname{Equiv.Perm}(\operatorname{Fin} n)$). -/
def HasFaithfulPerm (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∃ f : G →* Equiv.Perm (Fin n), Function.Injective f

/--
Main theorem for `mo-379917` (Minimal orders of symmetric groups containing a given finite simple /
sporadic group):

1. **Universal orbit-core criterion (Johnson--Wright)**: A finite group $G$ embeds into $S_n$
   if and only if there exist subgroups $H_1, \dots, H_k \le G$ whose normal cores intersect
   trivially and whose indices satisfy $\sum_{i=1}^k [G : H_i] \le n$.
2. **Exact minimal degree theorem for finite simple groups (including all sporadic groups)**:
   For every finite simple group $G$ and $n \in \mathbb{N}$, $G$ embeds into $S_n$ if and only if
   $G$ has a proper subgroup of index $\le n$, if and only if $G$ has a maximal subgroup
   (`IsCoatom`) of index $\le n$.
3. **Alternating-group factorization & prime/Lagrange bounds**: For every non-abelian finite simple
   group $G$ and every embedding $f : G \hookrightarrow S_n$, the image lies in $A_n$,
   $2 \cdot |G| \mid n!$, and every prime divisor $p \mid |G|$ satisfies $p \le n$.
4. **Sharpness of simplicity**: For $G = C_4 \cong \operatorname{Multiplicative}(\operatorname{ZMod} 4)$,
   there is a maximal subgroup of index $2$, yet $G$ embeds into $S_4$ and not into $S_2$ or $S_3$.
-/
theorem main :
    (∀ (G : Type) [Group G] [Finite G] (n : ℕ),
      HasFaithfulPerm G n ↔
        ∃ (k : ℕ) (H : Fin k → Subgroup G),
          (∀ g : G, (∀ i : Fin k, ∀ x : G, x * g * x⁻¹ ∈ H i) → g = 1) ∧
          (∑ i : Fin k, (H i).index) ≤ n) ∧
    (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (n : ℕ),
      (HasFaithfulPerm G n ↔ ∃ H : Subgroup G, H < ⊤ ∧ H.index ≤ n) ∧
      (HasFaithfulPerm G n ↔ ∃ M : Subgroup G, IsCoatom M ∧ M.index ≤ n)) ∧
    (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G],
      (∃ a b : G, a * b ≠ b * a) →
      ∀ (n : ℕ) (f : G →* Equiv.Perm (Fin n)), Function.Injective f →
        (∀ g : G, f g ∈ alternatingGroup (Fin n)) ∧
        (2 * Nat.card G ∣ Nat.factorial n) ∧
        (∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ≤ n)) ∧
    ((∃ M : Subgroup (Multiplicative (ZMod 4)), IsCoatom M ∧ M.index = 2) ∧
      ¬ HasFaithfulPerm (Multiplicative (ZMod 4)) 2 ∧
      ¬ HasFaithfulPerm (Multiplicative (ZMod 4)) 3 ∧
      HasFaithfulPerm (Multiplicative (ZMod 4)) 4) := by
  sorry

end OMA.S_mo_379917
