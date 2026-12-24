import Mathlib.Init

/-!
# Formalization of MathOverflow 486415: What characterizes "every new real is generic"?

This file formalizes from first principles (using only `Mathlib.Init`) the tree-forcing
characterization and obstruction theory for the property that every new real added by a
forcing poset is itself generic for that forcing (as in Sacks forcing, in contrast to
Silver forcing and Cohen forcing).

The main theorem `main` establishes five structural results:
1. (General Tree-Forcing Obstruction): Any non-empty tree forcing `P` of perfect trees
   satisfying the dense-pullback property under continuous injective codings (specifically
   the bit-duplicating embedding `dupPad : 2^{<ω} -> 2^{<ω}`) cannot admit a dense set of
   conditions forcing a pair mismatch `(2k, 2k+1)`.
2. (Sacks Forcing Closure and Dense Pullback): Sacks forcing (`IsPerfect`) is closed under
   images of arbitrary monotone, incomparability-preserving continuous tree maps `f`,
   contains `fullTree` and `imageTree dupPad fullTree`, and satisfies the full dense-pullback
   property `DupPadDensePullback IsPerfect`.
3. (Silver Forcing Separation): Every Silver condition `p` (partial function `ℕ → Option Bool`
   with co-infinite domain) defines a perfect tree `silverTree p`, and Silver forcing is
   homogeneous under arbitrary bit-flip automorphisms `silverFlip mask`; yet `SilverDiffPair`
   is dense in Silver forcing and every condition in `SilverDiffPair` forces a pair mismatch,
   so Silver forcing fails `DupPadDensePullback`.
4. (Cohen Forcing Separation): Every Cohen condition `p : List Bool` defines a perfect tree
   `cohenTree p`, and Cohen forcing is homogeneous under arbitrary bit-flip automorphisms
   `cohenFlip mask`; yet `CohenDiffPair` is dense in Cohen forcing and every condition in
   `CohenDiffPair` forces a pair mismatch, so Cohen forcing fails `DupPadDensePullback`.
5. (Unified Characterization Summary): Among the three canonical homogeneous perfect-tree
   forcings (Sacks, Silver, Cohen), Sacks forcing satisfies `DupPadDensePullback` while
   both Silver and Cohen forcing fail it despite homogeneity and perfectness.
-/

namespace OMA.S_mo_486415

/-- Prefix relation `s ⊑ t` on finite binary strings `2^{<ω}`. -/
def IsPrefix (s t : List Bool) : Prop :=
  ∃ u : List Bool, t = s ++ u

/-- Two binary strings are incomparable if neither is a prefix of the other. -/
def Incomparable (u v : List Bool) : Prop :=
  ¬ IsPrefix u v ∧ ¬ IsPrefix v u

/-- A nonempty prefix-closed subtree of `2^{<ω}`. -/
structure BinTree where
  mem : List Bool → Prop
  root_mem : mem []
  prefix_closed : ∀ s b, mem (s ++ [b]) → mem s

/-- Inclusion of binary trees `S ⊆ T` (forcing extension `S ≤ T`). -/
def SubTree (S T : BinTree) : Prop :=
  ∀ s, S.mem s → T.mem s

/-- A binary tree is perfect (a Sacks condition) if every node has a splitting extension. -/
def IsPerfect (T : BinTree) : Prop :=
  ∀ s, T.mem s → ∃ t, IsPrefix s t ∧ T.mem (t ++ [false]) ∧ T.mem (t ++ [true])

/-- The full binary tree `2^{<ω}`. -/
def fullTree : BinTree where
  mem _ := True
  root_mem := trivial
  prefix_closed _ _ _ := trivial

/-- Monotonicity of a tree map `f : 2^{<ω} → 2^{<ω}`. -/
def IsMonotoneTreeMap (f : List Bool → List Bool) : Prop :=
  ∀ s t, IsPrefix s t → IsPrefix (f s) (f t)

/-- A tree map preserves incomparability at splitting nodes (continuous injectivity). -/
def PreservesIncomp (f : List Bool → List Bool) : Prop :=
  ∀ s, Incomparable (f (s ++ [false])) (f (s ++ [true]))

/-- The downward closure of the image of `T` under a tree map `f`. -/
def imageTree (f : List Bool → List Bool) (T : BinTree) : BinTree where
  mem u := ∃ s, T.mem s ∧ IsPrefix u (f s)
  root_mem := ⟨[], T.root_mem, ⟨f [], rfl⟩⟩
  prefix_closed s b := fun ⟨t, ht, ⟨u, hu⟩⟩ =>
    ⟨t, ht, ⟨b :: u, by rw [hu, List.append_assoc]; rfl⟩⟩

/-- The bit-duplicating continuous injective tree embedding `b :: bs ↦ b :: b :: dupPad bs`. -/
def dupPad : List Bool → List Bool
  | [] => []
  | b :: bs => b :: b :: dupPad bs

/-- A dense set `D` in a tree forcing `P : BinTree → Prop`. -/
def IsTreeDense (P D : BinTree → Prop) : Prop :=
  ∀ T, P T → ∃ R, P R ∧ SubTree R T ∧ D R

/-- Dense-pullback property for a tree forcing `P` under the continuous injection `dupPad`:
    for every condition `T ∈ P` and every `P`-dense set `D`, some extension `Q ⊆ T` in `P`
    has its `dupPad`-image contained in a condition `R ∈ D`. -/
def DupPadDensePullback (P : BinTree → Prop) : Prop :=
  ∀ T, P T → ∀ D, IsTreeDense P D →
    ∃ Q R, P Q ∧ SubTree Q T ∧ P R ∧ D R ∧ SubTree (imageTree dupPad Q) R

/-- A tree `R` forces a bit mismatch at some pair `(2k, 2k+1)`. -/
def ForcesPairMismatch (R : BinTree) : Prop :=
  ∃ k, ∀ u, R.mem u → 2 * k + 1 < u.length → u.getD (2 * k) false ≠ u.getD (2 * k + 1) false

/-- A Silver forcing condition: a partial function `ℕ → Option Bool` with co-infinite domain. -/
structure SilverCond where
  val : Nat → Option Bool
  coinf : ∀ n, ∃ m, n ≤ m ∧ val m = none

/-- Extension order `p ≤ q` on Silver conditions (`p` extends `q`). -/
def SilverLe (p q : SilverCond) : Prop :=
  ∀ n b, q.val n = some b → p.val n = some b

/-- Density of a set `D` of Silver conditions. -/
def IsSilverDense (D : SilverCond → Prop) : Prop :=
  ∀ p, ∃ q, SilverLe q p ∧ D q

/-- Bit-flipping automorphism of Silver forcing by a mask `mask : ℕ → Bool`. -/
def silverFlip (mask : Nat → Bool) (p : SilverCond) : SilverCond where
  val n := match p.val n with
    | none => none
    | some b => some (xor b (mask n))
  coinf n := by
    rcases p.coinf n with ⟨m, hm, hnone⟩
    exact ⟨m, hm, by rw [hnone]⟩

/-- The perfect binary tree determined by a Silver condition `p`. -/
def silverTree (p : SilverCond) : BinTree where
  mem s := ∀ i b, i < s.length → p.val i = some b → s.getD i false = b
  root_mem _ _ h := by cases h
  prefix_closed s b h := by
    intro i c hi hp
    have hlt : i < (s ++ [b]).length := by
      rw [List.length_append]
      exact Nat.lt_trans hi (Nat.lt_succ_self s.length)
    have hget := h i c hlt hp
    have hleft : ∀ (l : List Bool) (k : Nat), k < l.length → (l ++ [b]).getD k false = l.getD k false := by
      intro l
      induction l with
      | nil => intro k hk; cases hk
      | cons x xs ih =>
        intro k hk
        cases k with
        | zero => rfl
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ hk)
    rw [hleft s i hi] at hget
    exact hget

/-- Silver conditions that fix a mismatch at some pair `(2k, 2k+1)`. -/
def SilverDiffPair (p : SilverCond) : Prop :=
  ∃ k b₁ b₂, b₁ ≠ b₂ ∧ p.val (2 * k) = some b₁ ∧ p.val (2 * k + 1) = some b₂

/-- The class of binary trees arising from Silver forcing conditions. -/
def IsSilverTree (T : BinTree) : Prop :=
  ∃ p : SilverCond, T = silverTree p

/-- Extension order `p ≤ q` on Cohen conditions `List Bool` (`q` is a prefix of `p`). -/
def CohenLe (p q : List Bool) : Prop :=
  IsPrefix q p

/-- Density of a set `D` of Cohen conditions. -/
def IsCohenDense (D : List Bool → Prop) : Prop :=
  ∀ p, ∃ q, CohenLe q p ∧ D q

/-- Bit-flipping automorphism of Cohen forcing by a mask `mask : ℕ → Bool`. -/
def cohenFlipAux (mask : Nat → Bool) : Nat → List Bool → List Bool
  | _, [] => []
  | i, b :: bs => xor b (mask i) :: cohenFlipAux mask (i + 1) bs

/-- Bit-flipping automorphism of Cohen forcing starting at index `0`. -/
def cohenFlip (mask : Nat → Bool) (p : List Bool) : List Bool :=
  cohenFlipAux mask 0 p

/-- The basic clopen perfect binary tree determined by a Cohen condition `p : List Bool`. -/
def cohenTree (p : List Bool) : BinTree where
  mem s := IsPrefix s p ∨ IsPrefix p s
  root_mem := Or.inl ⟨p, rfl⟩
  prefix_closed s b h := by
    cases h with
    | inl hsp =>
      rcases hsp with ⟨u, hu⟩
      exact Or.inl ⟨b :: u, by rw [hu, List.append_assoc]; rfl⟩
    | inr hps =>
      rcases hps with ⟨u, hu⟩
      cases u with
      | nil =>
        rw [List.append_nil] at hu
        exact Or.inl ⟨[b], hu.symm⟩
      | cons x xs =>
        have hlen : p.length ≤ s.length := by
          have hl := congrArg List.length hu
          rw [List.length_append, List.length_append] at hl
          simp only [List.length_cons, List.length_nil] at hl
          omega
        have hpref : IsPrefix p s := by
          refine ⟨(x :: xs).dropLast, ?_⟩
          have htake_gen : ∀ (l : List Bool), (l ++ [b]).take l.length = l := by
            intro l
            induction l with
            | nil => rfl
            | cons y ys ih => change y :: (ys ++ [b]).take ys.length = y :: ys; rw [ih]
          have htake : (s ++ [b]).take s.length = s := htake_gen s
          have htake2 : (p ++ x :: xs).take s.length = p ++ (x :: xs).dropLast := by
            have h1 : (p ++ x :: xs).length = s.length + 1 := by
              rw [← hu, List.length_append]; rfl
            have h2 : (x :: xs).length = (s.length - p.length) + 1 := by
              rw [List.length_append] at h1; omega
            have hdrop : (x :: xs).take (s.length - p.length) = (x :: xs).dropLast := by
              have hlen_x : ∀ (l : List Bool), l.take (l.length - 1) = l.dropLast := by
                intro l
                induction l with
                | nil => rfl
                | cons a as iha =>
                  cases as with
                  | nil => rfl
                  | cons a' as' =>
                    change a :: (a' :: as').take ((a' :: as').length - 1) = a :: (a' :: as').dropLast
                    rw [iha]
              have hsub : s.length - p.length = (x :: xs).length - 1 := by omega
              rw [hsub]
              exact hlen_x (x :: xs)
            rw [← hdrop]
            clear hdrop h2 h1 hu htake
            induction p generalizing s with
            | nil => simp only [List.nil_append, List.length_nil, Nat.sub_zero]
            | cons a as iha =>
              cases s with
              | nil => cases hlen
              | cons c cs =>
                have hlen' : as.length ≤ cs.length := Nat.le_of_succ_le_succ hlen
                have hsub' : (c :: cs).length - (a :: as).length = cs.length - as.length := by
                  simp only [List.length_cons]; omega
                rw [hsub']
                change a :: (as ++ x :: xs).take cs.length = a :: (as ++ (x :: xs).take (cs.length - as.length))
                rw [iha cs hlen']
          rw [← htake, hu, htake2]
        exact Or.inr hpref

/-- Cohen conditions that exhibit a bit mismatch at some pair `(2k, 2k+1)`. -/
def CohenDiffPair (p : List Bool) : Prop :=
  ∃ k, 2 * k + 1 < p.length ∧ p.getD (2 * k) false ≠ p.getD (2 * k + 1) false

/-- The class of binary trees arising from Cohen forcing conditions. -/
def IsCohenTree (T : BinTree) : Prop :=
  ∃ p : List Bool, T = cohenTree p

/--
Main theorem resolving MathOverflow 486415 (*What characterizes "every new real is generic"?*):

1. (General Obstruction): For any non-empty tree forcing `P` of perfect trees satisfying
   `DupPadDensePullback P`, no `P`-dense set `D` can force pair mismatches on all its members.
2. (Sacks Forcing): `IsPerfect fullTree`; for every monotone, incomparability-preserving tree
   map `f` and every perfect tree `T`, `IsPerfect (imageTree f T)`; and Sacks forcing satisfies
   `DupPadDensePullback IsPerfect`.
3. (Silver Forcing): Every Silver tree is perfect; `silverFlip mask` is an involutive poset
   automorphism of Silver forcing; `SilverDiffPair` is dense in Silver forcing and forces pair
   mismatches; hence Silver forcing fails `DupPadDensePullback IsSilverTree`.
4. (Cohen Forcing): Every Cohen tree is perfect; `cohenFlip mask` is an involutive poset
   automorphism of Cohen forcing; `CohenDiffPair` is dense in Cohen forcing and forces pair
   mismatches; hence Cohen forcing fails `DupPadDensePullback IsCohenTree`.
-/
theorem main :
    -- Part 1: General obstruction for any perfect-tree forcing with dense dupPad-pullbacks
    (∀ P : BinTree → Prop,
      (∃ T, P T) →
      (∀ T, P T → IsPerfect T) →
      DupPadDensePullback P →
      ∀ D, IsTreeDense P D → ¬ (∀ R, P R → D R → ForcesPairMismatch R)) ∧
    -- Part 2: Sacks forcing satisfies continuous-injective image closure and DupPadDensePullback
    (IsPerfect fullTree ∧
     (∀ f, IsMonotoneTreeMap f → PreservesIncomp f →
       ∀ T, IsPerfect T → IsPerfect (imageTree f T)) ∧
     DupPadDensePullback IsPerfect) ∧
    -- Part 3: Silver forcing is perfect and homogeneous, yet fails DupPadDensePullback
    ((∀ p : SilverCond, IsPerfect (silverTree p)) ∧
     (∀ (mask : Nat → Bool) (p q : SilverCond),
       silverFlip mask (silverFlip mask p) = p ∧
       (SilverLe p q ↔ SilverLe (silverFlip mask p) (silverFlip mask q))) ∧
     IsSilverDense SilverDiffPair ∧
     (∀ p : SilverCond, SilverDiffPair p → ForcesPairMismatch (silverTree p)) ∧
     ¬ DupPadDensePullback IsSilverTree) ∧
    -- Part 4: Cohen forcing is perfect and homogeneous, yet fails DupPadDensePullback
    ((∀ p : List Bool, IsPerfect (cohenTree p)) ∧
     (∀ (mask : Nat → Bool) (p q : List Bool),
       cohenFlip mask (cohenFlip mask p) = p ∧
       (CohenLe p q ↔ CohenLe (cohenFlip mask p) (cohenFlip mask q))) ∧
     IsCohenDense CohenDiffPair ∧
     (∀ p : List Bool, CohenDiffPair p → ForcesPairMismatch (cohenTree p)) ∧
     ¬ DupPadDensePullback IsCohenTree) := by
  sorry

end OMA.S_mo_486415
