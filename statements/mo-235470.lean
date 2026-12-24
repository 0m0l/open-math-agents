import Mathlib.Algebra.Group.Defs

/-!
# Relative Hurewicz Homomorphism and Relative Homotopy Groups via Moore Complexes

Formalization of MathOverflow 235470 (*Relative Hurewicz Theorem*):
For a zero-reduced simplicial set `X` with subcomplex `K ⊆ X`, Kan's simplicial loop group
`GX` and its abelianization `AX = GX / [GX, GX]` model the loop space and homology via the
homology of their Moore complexes. In the relative case `(X, K)`, the subgroup `GK ⊆ GX` is
generally non-normal, so the naive quotient `GX / GK` is not a simplicial group and relative
Moore homology cannot be formed by taking a quotient simplicial group.

We resolve this noncommutativity obstruction completely from first principles on the Moore
complex level:
1. **Moore Complex of a Simplicial Group**: For any simplicial group `G`, the Moore complex
   `N_n G = ⋂_{i=1}^n ker(d_i)` with boundary `∂_n = d_0|_{N_n G}` satisfies `∂_{n-1} ∘ ∂_n = 1`,
   Moore boundaries `∂_{n+1}(N_{n+1} G)` are normal in `N_n G`, and the absolute homotopy groups
   `π_n(G) = Z_n(G) / B_n(G)` are groups for all `n ≥ 0` and abelian for all `n ≥ 1`.
2. **Relative Moore Homotopy Groups for Non-Normal Subgroups & Long Exact Sequence**:
   For ANY simplicial subgroup `H ≤ G` (not assumed normal in `G`), the relative Moore cycles
   `Z_{n+1}(G, H) = { x ∈ N_{n+1} G | ∂_{n+1}(x) ∈ H_n }` form a subgroup of `N_{n+1} G`,
   and the relative Moore boundaries `B_{n+1}(G, H) = ∂_{n+2}(N_{n+2} G) · N_{n+1} H` form a
   **normal** subgroup of `Z_{n+1}(G, H)` for every `n ≥ 0` (degree `n + 1 ≥ 1`).
   Hence `π_{n+1}(G, H) = Z_{n+1}(G, H) / B_{n+1}(G, H)` is a well-defined group for all `n ≥ 0`,
   is **abelian** for all `n ≥ 1` (degree `≥ 2`), and fits into the Moore-complex long exact
   sequence
   `⋯ → π_{n+1}(H) → π_{n+1}(G) → π_{n+1}(G, H) → π_n(H) → π_n(G) → ⋯ → π_0(G)`
   whose maps are the canonical representative-level maps and which is exact at every term.
3. **Abelianization, Relative Moore Chain Homology, and the Relative Hurewicz Ladder**:
   Every simplicial group `G` admits a universal simplicial abelianization `ab_G : G → AG`.
   For any simplicial abelian pair `(A, B)`, the relative Moore chain quotients
   `C_n(A, B) = N_n A / N_n B` carry canonical induced group structures with boundary maps
   `∂̄_{n+1} : C_{n+1}(A, B) → C_n(A, B)` induced by `d_0`, and `π_{n+1}(A, B)` is canonically
   the homology `H_{n+1}(NA / NB)` of the quotient Moore chain complex `NA / NB`.
   For any simplicial group pair `(G, H)` with abelianized image pair `(AG, H̄)`, the induced
   relative Hurewicz homomorphism
   `h_{n+1} : π_{n+1}(G, H) → π_{n+1}(AG, H̄) ≅ H_{n+1}(N(AG) / N(H̄))`
   commutes with the entire long exact sequence ladder and is invariant under the conjugation
   action of `H_0` (via `s_0^{n+1}(g)`).
4. **Kan's Simplicial Loop Group `GX` for Simplicial Pairs `(X, K)`**:
   Every simplicial set `X` (in particular every zero-reduced simplicial set) admits Kan's
   simplicial loop group `GX` (generated in degree `n` by `X_{n+1}` subject to `τ(s_0 y) = 1`
   with Kan's face/degeneracy laws), and every subcomplex `K ⊆ X` induces a simplicial
   homomorphism `ι : GK → GX` commuting with `τ`, bringing `(GX, im(ι))` and its abelianization
   directly under Parts 1–3.
-/

namespace OMA.S_mo_235470

/-! ### Basic Group Homomorphisms and Subgroups -/

/-- A homomorphism of groups. -/
structure GroupHom (A B : Type) [Group A] [Group B] where
  toFun : A → B
  map_mul : ∀ x y : A, toFun (x * y) = toFun x * toFun y

/-- A predicate-based subgroup of a group `G`. -/
structure SubgroupP (G : Type) [Group G] where
  mem : G → Prop
  one_mem : mem 1
  mul_mem : ∀ {x y : G}, mem x → mem y → mem (x * y)
  inv_mem : ∀ {x : G}, mem x → mem x⁻¹

/-- Group structure on the subtype of a predicate-based subgroup. -/
abbrev subgroupGroup {G : Type} [Group G] (P : SubgroupP G) : Group {x : G // P.mem x} where
  mul := fun a b => ⟨a.1 * b.1, P.mul_mem a.2 b.2⟩
  mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1)
  one := ⟨1, P.one_mem⟩
  one_mul := fun a => Subtype.ext (one_mul a.1)
  mul_one := fun a => Subtype.ext (mul_one a.1)
  inv := fun a => ⟨a.1⁻¹, P.inv_mem a.2⟩
  inv_mul_cancel := fun a => Subtype.ext (inv_mul_cancel a.1)

/-- A group operation on a quotient type `Q` induced by a surjection `q : A → Q` from a group `A`. -/
def IsInducedGroupOp {A Q : Type} [Group A] (q : A → Q) (grp : Group Q) : Prop :=
  grp.one = q 1 ∧ ∀ x y : A, grp.mul (q x) (q y) = q (x * y)

/-! ### Simplicial Groups and Subgroups -/

/-- A simplicial group: a sequence of groups `G n` with face homomorphisms
`d n i : G (n + 1) →* G n` (`i ≤ n + 1`) and degeneracy homomorphisms
`s n i : G n →* G (n + 1)` (`i ≤ n`) satisfying the five simplicial identities. -/
structure SimplicialGroup where
  G : Nat → Type
  grp : ∀ n : Nat, Group (G n)
  d : ∀ (n i : Nat), i ≤ n + 1 → @GroupHom (G (n + 1)) (G n) (grp (n + 1)) (grp n)
  s : ∀ (n i : Nat), i ≤ n → @GroupHom (G n) (G (n + 1)) (grp n) (grp (n + 1))
  d_d : ∀ (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n + 2) (_ : i < j) (x : G (n + 2)),
    (d n i hi).toFun ((d (n + 1) j hj).toFun x) =
      (d n (j - 1) (by omega)).toFun ((d (n + 1) i (by omega)).toFun x)
  s_s : ∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (_ : i ≤ j) (x : G n),
    (s (n + 1) i (by omega)).toFun ((s n j hj).toFun x) =
      (s (n + 1) (j + 1) (by omega)).toFun ((s n i hi).toFun x)
  d_s_lt : ∀ (m i j : Nat) (hi : i ≤ m + 1) (hj : j ≤ m + 1) (_ : i < j) (x : G (m + 1)),
    (d (m + 1) i (by omega)).toFun ((s (m + 1) j hj).toFun x) =
      (s m (j - 1) (by omega)).toFun ((d m i hi).toFun x)
  d_s_eq : ∀ (n j : Nat) (hj : j ≤ n) (x : G n),
    (d n j (by omega)).toFun ((s n j hj).toFun x) = x
  d_s_succ : ∀ (n j : Nat) (hj : j ≤ n) (x : G n),
    (d n (j + 1) (by omega)).toFun ((s n j hj).toFun x) = x
  d_s_gt : ∀ (m i j : Nat) (hi : i ≤ m + 2) (hj : j ≤ m + 1) (_ : j + 1 < i) (x : G (m + 1)),
    (d (m + 1) i hi).toFun ((s (m + 1) j hj).toFun x) =
      (s m j (by omega)).toFun ((d m (i - 1) (by omega)).toFun x)

instance instSimplicialGroupDegree (S : SimplicialGroup) (n : Nat) : Group (S.G n) :=
  S.grp n

/-- A simplicial group is abelian if every degree `G n` is commutative. -/
def IsSimplicialAbelian (S : SimplicialGroup) : Prop :=
  ∀ (n : Nat) (x y : S.G n), x * y = y * x

/-- A homomorphism of simplicial groups. -/
structure SimplicialHom (S T : SimplicialGroup) where
  level : ∀ n : Nat, GroupHom (S.G n) (T.G n)
  comm_d : ∀ (n i : Nat) (hi : i ≤ n + 1) (x : S.G (n + 1)),
    (level n).toFun ((S.d n i hi).toFun x) = (T.d n i hi).toFun ((level (n + 1)).toFun x)
  comm_s : ∀ (n i : Nat) (hi : i ≤ n) (x : S.G n),
    (level (n + 1)).toFun ((S.s n i hi).toFun x) = (T.s n i hi).toFun ((level n).toFun x)

/-- A simplicial subgroup `H ≤ S` (NOT assumed normal in `S`). -/
structure SimplicialSubgroup (S : SimplicialGroup) where
  sub : ∀ n : Nat, SubgroupP (S.G n)
  d_closed : ∀ (n i : Nat) (hi : i ≤ n + 1) (x : S.G (n + 1)),
    (sub (n + 1)).mem x → (sub n).mem ((S.d n i hi).toFun x)
  s_closed : ∀ (n i : Nat) (hi : i ≤ n) (x : S.G n),
    (sub n).mem x → (sub (n + 1)).mem ((S.s n i hi).toFun x)

/-- Iterated `s_0` degeneracy `s_0^k : G 0 → G k`. -/
def iterS0 (S : SimplicialGroup) : (k : Nat) → S.G 0 → S.G k
  | 0, g => g
  | k + 1, g => (S.s k 0 (Nat.zero_le k)).toFun (iterS0 S k g)

/-! ### Moore Complex and Absolute/Relative Homotopy Quotients -/

/-- Membership in the degree-`n` Moore subgroup `N_n S = ⋂_{i=1}^n ker(d_i)`. -/
def mooreMem (S : SimplicialGroup) : (n : Nat) → S.G n → Prop
  | 0, _ => True
  | k + 1, x => ∀ (i : Nat) (hi : i ≤ k), (S.d k (i + 1) (by omega)).toFun x = 1

/-- Membership in the absolute Moore cycles `Z_n(S)`. -/
def mooreCycleMem (S : SimplicialGroup) : (n : Nat) → S.G n → Prop
  | 0, _ => True
  | k + 1, x => mooreMem S (k + 1) x ∧ (S.d k 0 (Nat.zero_le (k + 1))).toFun x = 1

/-- Membership in the absolute Moore boundaries `B_n(S) = ∂_{n+1}(N_{n+1} S)`. -/
def mooreBoundaryMem (S : SimplicialGroup) (n : Nat) (x : S.G n) : Prop :=
  ∃ y : S.G (n + 1), mooreMem S (n + 1) y ∧ (S.d n 0 (Nat.zero_le (n + 1))).toFun y = x

/-- Membership in the relative Moore cycles `Z_{n+1}(S, H) = { x ∈ N_{n+1} S | d_0 x ∈ H_n }`. -/
def relCycleMem (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) (x : S.G (n + 1)) : Prop :=
  mooreMem S (n + 1) x ∧ (H.sub n).mem ((S.d n 0 (Nat.zero_le (n + 1))).toFun x)

/-- Membership in the relative Moore boundaries
`B_{n+1}(S, H) = ∂_{n+2}(N_{n+2} S) · N_{n+1} H`. -/
def relBoundaryMem (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) (x : S.G (n + 1)) : Prop :=
  ∃ b h : S.G (n + 1),
    mooreBoundaryMem S (n + 1) b ∧ mooreMem S (n + 1) h ∧ (H.sub (n + 1)).mem h ∧ x = b * h

/-- Equivalence relation on absolute Moore cycles `Z_n(S)` modulo `B_n(S)`. -/
def piRel (S : SimplicialGroup) (n : Nat)
    (x y : {a : S.G n // mooreCycleMem S n a}) : Prop :=
  mooreBoundaryMem S n (x.1⁻¹ * y.1)

/-- The `n`-th absolute Moore homotopy quotient `π_n(S) = Z_n(S) / B_n(S)`. -/
def PiType (S : SimplicialGroup) (n : Nat) : Type :=
  Quot (piRel S n)

/-- Canonical projection `Z_n(S) → π_n(S)`. -/
def piMk (S : SimplicialGroup) (n : Nat) (x : {a : S.G n // mooreCycleMem S n a}) : PiType S n :=
  Quot.mk (piRel S n) x

/-- Equivalence relation on relative Moore cycles `Z_{n+1}(S, H)` modulo `B_{n+1}(S, H)`. -/
def piRelPairRel (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x y : {a : S.G (n + 1) // relCycleMem S H n a}) : Prop :=
  relBoundaryMem S H n (x.1⁻¹ * y.1)

/-- The `(n+1)`-st relative Moore homotopy quotient `π_{n+1}(S, H) = Z_{n+1}(S, H) / B_{n+1}(S, H)`. -/
def PiRelType (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat) : Type :=
  Quot (piRelPairRel S H n)

/-- Canonical projection `Z_{n+1}(S, H) → π_{n+1}(S, H)`. -/
def piRelMk (S : SimplicialGroup) (H : SimplicialSubgroup S) (n : Nat)
    (x : {a : S.G (n + 1) // relCycleMem S H n a}) : PiRelType S H n :=
  Quot.mk (piRelPairRel S H n) x

/-- Underlying simplicial group associated to a simplicial subgroup `H ≤ S`. -/
def subSimplicialGroup (S : SimplicialGroup) (H : SimplicialSubgroup S) : SimplicialGroup where
  G := fun n => {x : S.G n // (H.sub n).mem x}
  grp := fun n => subgroupGroup (H.sub n)
  d := fun n i hi =>
    @GroupHom.mk _ _ (subgroupGroup (H.sub (n + 1))) (subgroupGroup (H.sub n))
      (fun a => ⟨(S.d n i hi).toFun a.1, H.d_closed n i hi a.1 a.2⟩)
      (fun a b => Subtype.ext ((S.d n i hi).map_mul a.1 b.1))
  s := fun n i hi =>
    @GroupHom.mk _ _ (subgroupGroup (H.sub n)) (subgroupGroup (H.sub (n + 1)))
      (fun a => ⟨(S.s n i hi).toFun a.1, H.s_closed n i hi a.1 a.2⟩)
      (fun a b => Subtype.ext ((S.s n i hi).map_mul a.1 b.1))
  d_d := fun n i j hi hj hij a => Subtype.ext (S.d_d n i j hi hj hij a.1)
  s_s := fun n i j hi hj hij a => Subtype.ext (S.s_s n i j hi hj hij a.1)
  d_s_lt := fun m i j hi hj hij a => Subtype.ext (S.d_s_lt m i j hi hj hij a.1)
  d_s_eq := fun n j hj a => Subtype.ext (S.d_s_eq n j hj a.1)
  d_s_succ := fun n j hj a => Subtype.ext (S.d_s_succ n j hj a.1)
  d_s_gt := fun m i j hi hj hij a => Subtype.ext (S.d_s_gt m i j hi hj hij a.1)

/-! ### Simplicial Abelianization and Relative Moore Chain Complex `NA / NB` -/

/-- Universal property of the simplicial abelianization `q : S → A`. -/
def IsAbelianization (S A : SimplicialGroup) (q : SimplicialHom S A) : Prop :=
  IsSimplicialAbelian A ∧
  ∀ (C : SimplicialGroup), IsSimplicialAbelian C →
    ∀ (f : SimplicialHom S C),
      (∃ g : SimplicialHom A C, ∀ n x, (g.level n).toFun ((q.level n).toFun x) = (f.level n).toFun x) ∧
      (∀ g₁ g₂ : SimplicialHom A C,
        (∀ n x, (g₁.level n).toFun ((q.level n).toFun x) = (g₂.level n).toFun ((q.level n).toFun x)) →
        ∀ n y, (g₁.level n).toFun y = (g₂.level n).toFun y)

/-- Image of a simplicial subgroup `H ≤ S` under a simplicial homomorphism `q : S → A`. -/
def imageSubgroup {S A : SimplicialGroup} (q : SimplicialHom S A)
    (H : SimplicialSubgroup S) : SimplicialSubgroup A where
  sub := fun n =>
    { mem := fun y => ∃ x : S.G n, (H.sub n).mem x ∧ (q.level n).toFun x = y
      one_mem := ⟨1, (H.sub n).one_mem, by
        have h1 : (q.level n).toFun 1 * (q.level n).toFun 1 = (q.level n).toFun 1 := by
          rw [← (q.level n).map_mul, one_mul]
        have h2 := congrArg (fun z => ((q.level n).toFun 1)⁻¹ * z) h1
        rw [← mul_assoc, inv_mul_cancel, one_mul] at h2
        exact h2⟩
      mul_mem := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, (H.sub n).mul_mem hx hy, (q.level n).map_mul x y⟩
      inv_mem := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x⁻¹, (H.sub n).inv_mem hx, ?_⟩
        have h1 : (q.level n).toFun 1 = 1 := by
          have h0 : (q.level n).toFun 1 * (q.level n).toFun 1 = (q.level n).toFun 1 := by
            rw [← (q.level n).map_mul, one_mul]
          have h2 := congrArg (fun z => ((q.level n).toFun 1)⁻¹ * z) h0
          rw [← mul_assoc, inv_mul_cancel, one_mul] at h2
          exact h2
        have hmul : (q.level n).toFun x * (q.level n).toFun x⁻¹ = 1 := by
          rw [← (q.level n).map_mul, mul_inv_cancel, h1]
        have h2 := congrArg (fun z => ((q.level n).toFun x)⁻¹ * z) hmul
        rw [← mul_assoc, inv_mul_cancel, one_mul, mul_one] at h2
        exact h2 }
  d_closed := by
    rintro n i hi _ ⟨x, hx, rfl⟩
    exact ⟨(S.d n i hi).toFun x, H.d_closed n i hi x hx, q.comm_d n i hi x⟩
  s_closed := by
    rintro n i hi _ ⟨x, hx, rfl⟩
    exact ⟨(S.s n i hi).toFun x, H.s_closed n i hi x hx, q.comm_s n i hi x⟩

/-- Quotient relation for the degree-`n` relative Moore chain group `N_n A / N_n B`. -/
def relChainRel (A : SimplicialGroup) (B : SimplicialSubgroup A) (n : Nat)
    (x y : {a : A.G n // mooreMem A n a}) : Prop :=
  (B.sub n).mem (x.1⁻¹ * y.1)

/-- The degree-`n` relative Moore chain quotient `C_n(A, B) = N_n A / N_n B`. -/
def RelMooreChain (A : SimplicialGroup) (B : SimplicialSubgroup A) (n : Nat) : Type :=
  Quot (relChainRel A B n)

/-- Canonical projection `N_n A → N_n A / N_n B`. -/
def relChainMk (A : SimplicialGroup) (B : SimplicialSubgroup A) (n : Nat)
    (x : {a : A.G n // mooreMem A n a}) : RelMooreChain A B n :=
  Quot.mk (relChainRel A B n) x

/-- A homology group `H_{n+1}(NA / NB)` of the relative Moore chain complex `(NA / NB, ∂̄)`
for a simplicial abelian pair `(A, B)`: a group `M` equipped with a surjective homomorphism from
`ker(∂̄_{n+1})` whose kernel is precisely `im(∂̄_{n+2})`. -/
def IsRelMooreHomology (A : SimplicialGroup) (B : SimplicialSubgroup A) (n : Nat)
    (grpC1 : Group (RelMooreChain A B (n + 1)))
    (grpC0 : Group (RelMooreChain A B n))
    (grpC2 : Group (RelMooreChain A B (n + 2)))
    (bd1 : @GroupHom (RelMooreChain A B (n + 1)) (RelMooreChain A B n) grpC1 grpC0)
    (bd2 : @GroupHom (RelMooreChain A B (n + 2)) (RelMooreChain A B (n + 1)) grpC2 grpC1)
    (M : Type) (grpM : Group M) : Prop :=
  let _ := grpC1; let _ := grpC0; let _ := grpC2; let _ := grpM
  ∃ (proj : {c : RelMooreChain A B (n + 1) // bd1.toFun c = 1} → M),
    (proj ⟨1, by
      have h0 : bd1.toFun 1 * bd1.toFun 1 = bd1.toFun 1 := by
        rw [← bd1.map_mul, one_mul]
      have h2 := congrArg (fun z => (bd1.toFun 1)⁻¹ * z) h0
      rw [← mul_assoc, inv_mul_cancel, one_mul] at h2
      exact h2⟩ = 1) ∧
    (∀ x y : {c : RelMooreChain A B (n + 1) // bd1.toFun c = 1},
      proj ⟨x.1 * y.1, by rw [bd1.map_mul, x.2, y.2, one_mul]⟩ = proj x * proj y) ∧
    (∀ m : M, ∃ x, proj x = m) ∧
    (∀ x : {c : RelMooreChain A B (n + 1) // bd1.toFun c = 1},
      proj x = 1 ↔ ∃ y : RelMooreChain A B (n + 2), bd2.toFun y = x.1)

/-! ### Simplicial Sets, Subcomplexes, and Kan's Loop Group `GX` -/

/-- A simplicial set `(X_n, d_i, s_i)`. -/
structure SimplicialSet where
  S : Nat → Type
  d : ∀ (n i : Nat), i ≤ n + 1 → S (n + 1) → S n
  s : ∀ (n i : Nat), i ≤ n → S n → S (n + 1)
  d_d : ∀ (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n + 2) (_ : i < j) (x : S (n + 2)),
    d n i hi (d (n + 1) j hj x) = d n (j - 1) (by omega) (d (n + 1) i (by omega) x)
  s_s : ∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n) (_ : i ≤ j) (x : S n),
    s (n + 1) i (by omega) (s n j hj x) = s (n + 1) (j + 1) (by omega) (s n i hi x)
  d_s_lt : ∀ (m i j : Nat) (hi : i ≤ m + 1) (hj : j ≤ m + 1) (_ : i < j) (x : S (m + 1)),
    d (m + 1) i (by omega) (s (m + 1) j hj x) = s m (j - 1) (by omega) (d m i hi x)
  d_s_eq : ∀ (n j : Nat) (hj : j ≤ n) (x : S n),
    d n j (by omega) (s n j hj x) = x
  d_s_succ : ∀ (n j : Nat) (hj : j ≤ n) (x : S n),
    d n (j + 1) (by omega) (s n j hj x) = x
  d_s_gt : ∀ (m i j : Nat) (hi : i ≤ m + 2) (hj : j ≤ m + 1) (_ : j + 1 < i) (x : S (m + 1)),
    d (m + 1) i hi (s (m + 1) j hj x) = s m j (by omega) (d m (i - 1) (by omega) x)

/-- A subcomplex `K ⊆ X` of a simplicial set. -/
structure SimplicialSubset (X : SimplicialSet) where
  mem : ∀ n : Nat, X.S n → Prop
  d_closed : ∀ (n i : Nat) (hi : i ≤ n + 1) (x : X.S (n + 1)),
    mem (n + 1) x → mem n (X.d n i hi x)
  s_closed : ∀ (n i : Nat) (hi : i ≤ n) (x : X.S n),
    mem n x → mem (n + 1) (X.s n i hi x)

/-- Underlying simplicial set of a subcomplex `K ⊆ X`. -/
def subSimplicialSet (X : SimplicialSet) (K : SimplicialSubset X) : SimplicialSet where
  S := fun n => {x : X.S n // K.mem n x}
  d := fun n i hi a => ⟨X.d n i hi a.1, K.d_closed n i hi a.1 a.2⟩
  s := fun n i hi a => ⟨X.s n i hi a.1, K.s_closed n i hi a.1 a.2⟩
  d_d := fun n i j hi hj hij a => Subtype.ext (X.d_d n i j hi hj hij a.1)
  s_s := fun n i j hi hj hij a => Subtype.ext (X.s_s n i j hi hj hij a.1)
  d_s_lt := fun m i j hi hj hij a => Subtype.ext (X.d_s_lt m i j hi hj hij a.1)
  d_s_eq := fun n j hj a => Subtype.ext (X.d_s_eq n j hj a.1)
  d_s_succ := fun n j hj a => Subtype.ext (X.d_s_succ n j hj a.1)
  d_s_gt := fun m i j hi hj hij a => Subtype.ext (X.d_s_gt m i j hi hj hij a.1)

/-- Universal characterization of Kan's simplicial loop group `(G, τ)` of a simplicial set `X`:
in each degree `n`, `G_n` is the free group on `X_{n+1}` modulo `τ(s_0 y) = 1`, with Kan's
explicit face and degeneracy laws. -/
def IsKanLoopGroup (X : SimplicialSet) (G : SimplicialGroup)
    (τ : ∀ n : Nat, X.S (n + 1) → G.G n) : Prop :=
  (∀ (n : Nat) (y : X.S n), τ n (X.s n 0 (Nat.zero_le n) y) = 1) ∧
  (∀ (n : Nat) (x : X.S (n + 2)),
    (G.d n 0 (Nat.zero_le (n + 1))).toFun (τ (n + 1) x) =
      τ n (X.d (n + 1) 1 (by omega) x) * (τ n (X.d (n + 1) 0 (by omega) x))⁻¹) ∧
  (∀ (n i : Nat) (hi : i ≤ n) (x : X.S (n + 2)),
    (G.d n (i + 1) (by omega)).toFun (τ (n + 1) x) =
      τ n (X.d (n + 1) (i + 2) (by omega) x)) ∧
  (∀ (n i : Nat) (hi : i ≤ n) (x : X.S (n + 1)),
    (G.s n i hi).toFun (τ n x) = τ (n + 1) (X.s (n + 1) (i + 1) (by omega) x)) ∧
  (∀ (n : Nat) (H : Type) [Group H] (f : X.S (n + 1) → H),
    (∀ y : X.S n, f (X.s n 0 (Nat.zero_le n) y) = 1) →
    (∃ φ : GroupHom (G.G n) H, ∀ x, φ.toFun (τ n x) = f x) ∧
    (∀ φ₁ φ₂ : GroupHom (G.G n) H,
      (∀ x, φ₁.toFun (τ n x) = φ₂.toFun (τ n x)) → ∀ g, φ₁.toFun g = φ₂.toFun g))

/-! ### Main Theorem -/

/--
**Main Theorem (Relative Hurewicz Homomorphism and Relative Moore Homotopy Groups)**:
1. **Absolute Moore Complex & Homotopy Groups**: For every simplicial group `S`, Moore boundaries
   `B_n(S)` are normal in `N_n(S)`, `π_n(S) = Z_n(S) / B_n(S)` carries a canonical induced group
   structure for every `n ≥ 0`, and `π_n(S)` is abelian for every `n ≥ 1`.
2. **Relative Moore Homotopy Groups & Long Exact Sequence (Without Normality of `H`)**:
   For every simplicial group `S` and EVERY simplicial subgroup `H ≤ S` (not assumed normal),
   the relative Moore boundaries `B_{n+1}(S, H) = ∂_{n+2}(N_{n+2} S) · N_{n+1} H` are **normal**
   in `Z_{n+1}(S, H)`, the quotient `π_{n+1}(S, H) = Z_{n+1}(S, H) / B_{n+1}(S, H)` carries a
   canonical induced group structure which is **abelian for all `n ≥ 1`** (degree `n + 1 ≥ 2`),
   and the canonical maps `i_* : π_n(H) → π_n(S)`, `j_* : π_{n+1}(S) → π_{n+1}(S, H)`, and
   `δ_* : π_{n+1}(S, H) → π_n(H)` (pinned to inclusion / inclusion / `d_0` on representatives)
   form a long exact sequence exact at every term.
3. **Abelianization, Relative Moore Chain Homology `H_*(NA / NB)`, and Relative Hurewicz**:
   (a) Every simplicial group `S` admits a universal simplicial abelianization `ab_S : S → AS`.
   (b) For every simplicial abelian pair `(A, B)`, the relative Moore chain quotients
       `C_n(A, B) = N_n A / N_n B` carry canonical induced group structures with boundary maps
       `∂̄_{n+1} : C_{n+1}(A, B) → C_n(A, B)` induced by `d_0` satisfying `∂̄_n ∘ ∂̄_{n+1} = 1`,
       and `π_{n+1}(A, B)` satisfies `IsRelMooreHomology` (i.e., `π_{n+1}(A, B) ≅ H_{n+1}(NA / NB)`).
   (c) For every simplicial group pair `(S, H)` and any simplicial abelianization `q : S → A` with
       image subgroup `H̄ = imageSubgroup q H`, the canonical relative Hurewicz homomorphisms
       `h_{n+1} : π_{n+1}(S, H) → π_{n+1}(A, H̄)` (induced by `q` on representatives) commute with
       the entire long exact sequence ladder (`i_*`, `j_*`, `δ_*`) and are invariant under the
       `H_0`-conjugation action `x ↦ s_0^{n+1}(g) · x · s_0^{n+1}(g)⁻¹`.
4. **Kan's Simplicial Loop Group `GX` for Simplicial Pairs `(X, K)`**:
   For every simplicial set `X` and subcomplex `K ⊆ X`, there exist Kan simplicial loop groups
   `(GX, τ_X)` for `X` and `(GK, τ_K)` for `K`, together with a simplicial homomorphism
   `ι : GK → GX` commuting with `τ`.
-/
theorem main :
    -- Part 1: Absolute Moore complex, normality of boundaries, group structure & abelianness of π_n
    (∀ (S : SimplicialGroup),
      (∀ (n : Nat) (z x : S.G n),
        mooreMem S n z → mooreBoundaryMem S n x → mooreBoundaryMem S n (z * x * z⁻¹)) ∧
      (∀ (n : Nat),
        ∃ (grpZ : Group {a : S.G n // mooreCycleMem S n a})
          (grpPi : Group (PiType S n)),
          (∀ x y : {a : S.G n // mooreCycleMem S n a}, (grpZ.mul x y).1 = x.1 * y.1) ∧
          @IsInducedGroupOp _ _ grpZ (piMk S n) grpPi ∧
          (n ≥ 1 → ∀ u v : PiType S n, grpPi.mul u v = grpPi.mul v u))) ∧
    -- Part 2: Relative Moore homotopy groups π_{n+1}(S, H) without normality of H & full LES
    (∀ (S : SimplicialGroup) (H : SimplicialSubgroup S),
      ∃ (grpPiS : ∀ n, Group (PiType S n))
        (grpPiH : ∀ n, Group (PiType (subSimplicialGroup S H) n))
        (grpPiRel : ∀ n, Group (PiRelType S H n))
        (iMap : ∀ n, @GroupHom (PiType (subSimplicialGroup S H) n) (PiType S n) (grpPiH n) (grpPiS n))
        (jMap : ∀ n, @GroupHom (PiType S (n + 1)) (PiRelType S H n) (grpPiS (n + 1)) (grpPiRel n))
        (dMap : ∀ n, @GroupHom (PiRelType S H n) (PiType (subSimplicialGroup S H) n) (grpPiRel n) (grpPiH n)),
        -- Normality of B_{n+1}(S, H) in Z_{n+1}(S, H) and induced multiplication
        (∀ (n : Nat) (z x : S.G (n + 1)),
          relCycleMem S H n z → relBoundaryMem S H n x → relBoundaryMem S H n (z * x * z⁻¹)) ∧
        (∀ (n : Nat) (x y : {a : S.G (n + 1) // relCycleMem S H n a}),
          ∃ hxy : relCycleMem S H n (x.1 * y.1),
            (grpPiRel n).mul (piRelMk S H n x) (piRelMk S H n y) = piRelMk S H n ⟨x.1 * y.1, hxy⟩) ∧
        -- Canonical representative actions of i_*, j_*, δ_*
        (∀ (n : Nat) (x : {a : (subSimplicialGroup S H).G n // mooreCycleMem (subSimplicialGroup S H) n a}),
          ∃ hx : mooreCycleMem S n x.1.1,
            (iMap n).toFun (piMk (subSimplicialGroup S H) n x) = piMk S n ⟨x.1.1, hx⟩) ∧
        (∀ (n : Nat) (x : {a : S.G (n + 1) // mooreCycleMem S (n + 1) a}),
          ∃ hx : relCycleMem S H n x.1,
            (jMap n).toFun (piMk S (n + 1) x) = piRelMk S H n ⟨x.1, hx⟩) ∧
        (∀ (n : Nat) (x : {a : S.G (n + 1) // relCycleMem S H n a}),
          ∃ hx : mooreCycleMem (subSimplicialGroup S H) n ⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩,
            (dMap n).toFun (piRelMk S H n x) =
              piMk (subSimplicialGroup S H) n ⟨⟨(S.d n 0 (Nat.zero_le (n + 1))).toFun x.1, x.2.2⟩, hx⟩) ∧
        -- Abelianness of π_{n+1}(S, H) for n ≥ 1 (degree ≥ 2)
        (∀ (n : Nat), n ≥ 1 → ∀ u v : PiRelType S H n,
          (grpPiRel n).mul u v = (grpPiRel n).mul v u) ∧
        -- Exactness at π_{n+1}(S), π_{n+1}(S, H), and π_n(H) for all n ≥ 0
        (∀ (n : Nat) (x : PiType S (n + 1)),
          (∃ y, (iMap (n + 1)).toFun y = x) ↔ (jMap n).toFun x = (grpPiRel n).one) ∧
        (∀ (n : Nat) (x : PiRelType S H n),
          (∃ y, (jMap n).toFun y = x) ↔ (dMap n).toFun x = (grpPiH n).one) ∧
        (∀ (n : Nat) (x : PiType (subSimplicialGroup S H) n),
          (∃ y, (dMap n).toFun y = x) ↔ (iMap n).toFun x = (grpPiS n).one)) ∧
    -- Part 3: Abelianization, relative Moore homology H_*(NA/NB), and relative Hurewicz ladder
    ((∀ (S : SimplicialGroup), ∃ (A : SimplicialGroup) (q : SimplicialHom S A), IsAbelianization S A q) ∧
     (∀ (A : SimplicialGroup) (B : SimplicialSubgroup A), IsSimplicialAbelian A →
       ∃ (grpC : ∀ n, Group (RelMooreChain A B n))
         (bd : ∀ n, @GroupHom (RelMooreChain A B (n + 1)) (RelMooreChain A B n) (grpC (n + 1)) (grpC n))
         (grpRel : ∀ n, Group (PiRelType A B n)),
         (∀ n (x : {a : A.G (n + 1) // mooreMem A (n + 1) a}),
           ∃ hdx : mooreMem A n ((A.d n 0 (Nat.zero_le (n + 1))).toFun x.1),
             (bd n).toFun (relChainMk A B (n + 1) x) =
               relChainMk A B n ⟨(A.d n 0 (Nat.zero_le (n + 1))).toFun x.1, hdx⟩) ∧
         (∀ n (x : RelMooreChain A B (n + 2)), (bd n).toFun ((bd (n + 1)).toFun x) = (grpC n).one) ∧
         (∀ n, IsRelMooreHomology A B n (grpC (n + 1)) (grpC n) (grpC (n + 2))
                 (bd n) (bd (n + 1)) (PiRelType A B n) (grpRel n))) ∧
     (∀ (S A : SimplicialGroup) (q : SimplicialHom S A) (H : SimplicialSubgroup S),
       IsSimplicialAbelian A →
       let Hb := imageSubgroup q H
       ∃ (grpPiS : ∀ n, Group (PiType S n))
         (grpPiH : ∀ n, Group (PiType (subSimplicialGroup S H) n))
         (grpPiRel : ∀ n, Group (PiRelType S H n))
         (grpPiA : ∀ n, Group (PiType A n))
         (grpPiHb : ∀ n, Group (PiType (subSimplicialGroup A Hb) n))
         (grpPiRelA : ∀ n, Group (PiRelType A Hb n))
         (iS : ∀ n, @GroupHom (PiType (subSimplicialGroup S H) n) (PiType S n) (grpPiH n) (grpPiS n))
         (jS : ∀ n, @GroupHom (PiType S (n + 1)) (PiRelType S H n) (grpPiS (n + 1)) (grpPiRel n))
         (dS : ∀ n, @GroupHom (PiRelType S H n) (PiType (subSimplicialGroup S H) n) (grpPiRel n) (grpPiH n))
         (iA : ∀ n, @GroupHom (PiType (subSimplicialGroup A Hb) n) (PiType A n) (grpPiHb n) (grpPiA n))
         (jA : ∀ n, @GroupHom (PiType A (n + 1)) (PiRelType A Hb n) (grpPiA (n + 1)) (grpPiRelA n))
         (dA : ∀ n, @GroupHom (PiRelType A Hb n) (PiType (subSimplicialGroup A Hb) n) (grpPiRelA n) (grpPiHb n))
         (hAbs : ∀ n, @GroupHom (PiType S n) (PiType A n) (grpPiS n) (grpPiA n))
         (hSub : ∀ n, @GroupHom (PiType (subSimplicialGroup S H) n) (PiType (subSimplicialGroup A Hb) n) (grpPiH n) (grpPiHb n))
         (hRel : ∀ n, @GroupHom (PiRelType S H n) (PiRelType A Hb n) (grpPiRel n) (grpPiRelA n)),
         -- Canonical representative action of the relative Hurewicz map hRel
         (∀ (n : Nat) (x : {a : S.G (n + 1) // relCycleMem S H n a}),
           ∃ hqx : relCycleMem A Hb n ((q.level (n + 1)).toFun x.1),
             (hRel n).toFun (piRelMk S H n x) =
               piRelMk A Hb n ⟨(q.level (n + 1)).toFun x.1, hqx⟩) ∧
         -- Commuting LES ladder
         (∀ n x, (hAbs n).toFun ((iS n).toFun x) = (iA n).toFun ((hSub n).toFun x)) ∧
         (∀ n x, (hRel n).toFun ((jS n).toFun x) = (jA n).toFun ((hAbs (n + 1)).toFun x)) ∧
         (∀ n x, (hSub n).toFun ((dS n).toFun x) = (dA n).toFun ((hRel n).toFun x)) ∧
         -- Invariance under the H_0-conjugation action on π_{n+1}(S, H)
         (∀ (n : Nat) (g : S.G 0) (_ : (H.sub 0).mem g)
           (x : {a : S.G (n + 1) // relCycleMem S H n a}),
           let gS := iterS0 S (n + 1) g
           ∃ hconj : relCycleMem S H n (gS * x.1 * gS⁻¹),
             (hRel n).toFun (piRelMk S H n ⟨gS * x.1 * gS⁻¹, hconj⟩) =
               (hRel n).toFun (piRelMk S H n x)))) ∧
    -- Part 4: Kan's simplicial loop group GX for simplicial pairs (X, K)
    (∀ (X : SimplicialSet) (K : SimplicialSubset X),
      ∃ (GX : SimplicialGroup) (τX : ∀ n, X.S (n + 1) → GX.G n)
        (GK : SimplicialGroup) (τK : ∀ n, (subSimplicialSet X K).S (n + 1) → GK.G n)
        (ι : SimplicialHom GK GX),
        IsKanLoopGroup X GX τX ∧
        IsKanLoopGroup (subSimplicialSet X K) GK τK ∧
        (∀ n (k : (subSimplicialSet X K).S (n + 1)),
          (ι.level n).toFun (τK n k) = τX n k.1)) := by
  sorry

end OMA.S_mo_235470
