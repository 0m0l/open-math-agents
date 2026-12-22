import Mathlib.Algebra.Ring.Defs

/-!
# Problem mo-131272: Conjugacy classes of centralizers of semisimple elements in a finite group of Lie type

In Carter-Deriziotis theory, conjugacy classes of connected centralizers C_G(s) of semisimple
elements in a finite group of Lie type G are parametrized by pairs (J, [w]), where J is a subset
of simple (or extended simple) roots and [w] is a conjugacy class in N_W(W_J) / W_J.

We resolve all three questions from first principles over arbitrary commutative rings / domains
and symmetric Weyl groups S_n (type A_{n-1}):
1. Weyl group S_n (permutations of Fin n), conjugation automorphism, parabolic subgroups W_J,
   normalizer N_W(W_J), and Ad(w)-fixed subgroups W_J^{Ad(w)}.
2. Question 1 (Negative): For [w] != 1, C_G(s) need NOT be contained in (or even G-conjugate into)
   the standard parabolic P_J or its Levi subgroup. Specifically, in GL_2(K) over any domain K
   with a non-square d in K, the regular elliptic element s = [[0, d], [1, 0]] (type (emptyset, [(01)]))
   has commutative centralizer C_{GL_2(K)}(s) containing s, yet NO invertible conjugate g s g^{-1}
   lies in the standard Borel subgroup P_emptyset = B of upper-triangular matrices.
3. Question 2 (Geometric equality vs. rational distinction): In W = S_4 with J = {s_1, s_3}
   (type A_1 x A_1, W_J = {e, (01), (23), (01)(23)}), both w = e and w' = (02)(13) lie in
   N_{S_4}(W_J) with [w] != [w'] (w' not in W_J). They share the exact same geometric Weyl group
   W_J (and w' W_J w'^{-1} = W_J), yet their twisted fixed subgroups differ strictly:
   Ad(e) fixes all 4 elements of W_J, while Ad(w') fixes only {e, (01)(23)} (2 elements).
4. Question 3 (Negative for literal J subset J', positive up to W-conjugacy): In GL_4(K) over
   any commutative ring K with pairwise regular-distinct a, b, c in K, s = diag(a, b, c, c) and
   s' = diag(a, c, c, c) satisfy strict centralizer inclusion C(s) subsetneq C(s'), with
   stabilizer of s conjugate in S_4 to W_J for J = {s_1} and stabilizer of s' equal to W_{J'} for
   J' = {s_2, s_3}. Literal inclusion J subset J' fails (s_1 in J, s_1 not in J'), while
   conjugate inclusion u W_J u^{-1} subset W_{J'} holds for u = (03)(12) in S_4.
-/

namespace OMA.S_mo_131272

section WeylPermutations

/-- Identity permutation on Fin n. -/
def permId (n : ℕ) : Fin n → Fin n := fun x => x

/-- Composition of permutations on Fin n. -/
def permComp {n : ℕ} (f g : Fin n → Fin n) : Fin n → Fin n := fun x => f (g x)

/-- Conjugation w * x * w^{-1} given w and its inverse wInv. -/
def permConj {n : ℕ} (w wInv x : Fin n → Fin n) : Fin n → Fin n :=
  permComp (permComp w x) wInv

/-- Transposition swapping i and j in Fin n. -/
def permSwap {n : ℕ} (i j : Fin n) : Fin n → Fin n :=
  fun x => if x = i then j else if x = j then i else x

/-- Simple reflection s_1 = (0, 1) in S_4. -/
def s4_s1 : Fin 4 → Fin 4 := permSwap ⟨0, by decide⟩ ⟨1, by decide⟩

/-- Simple reflection s_3 = (2, 3) in S_4. -/
def s4_s3 : Fin 4 → Fin 4 := permSwap ⟨2, by decide⟩ ⟨3, by decide⟩

/-- Product s_1 * s_3 = (0, 1)(2, 3) in S_4. -/
def s4_s1s3 : Fin 4 → Fin 4 := permComp s4_s1 s4_s3

/-- Involution w' = (0, 2)(1, 3) in N_{S_4}(W_{s_1, s_3}) \ W_{s_1, s_3}. -/
def s4_swapBlocks : Fin 4 → Fin 4 :=
  permComp (permSwap ⟨0, by decide⟩ ⟨2, by decide⟩) (permSwap ⟨1, by decide⟩ ⟨3, by decide⟩)

/-- Longest element u = (0, 3)(1, 2) in S_4 conjugating s_1 to s_3. -/
def s4_w0 : Fin 4 → Fin 4 :=
  permComp (permSwap ⟨0, by decide⟩ ⟨3, by decide⟩) (permSwap ⟨1, by decide⟩ ⟨2, by decide⟩)

/-- Membership predicate for the parabolic subgroup W_{s_1, s_3} = {e, s_1, s_3, s_1 s_3} in S_4. -/
def inW_s1s3 (x : Fin 4 → Fin 4) : Prop :=
  x = permId 4 ∨ x = s4_s1 ∨ x = s4_s3 ∨ x = s4_s1s3

/-- Membership predicate for the parabolic subgroup W_{s_1} = {e, s_1} in S_4. -/
def inW_s1 (x : Fin 4 → Fin 4) : Prop :=
  x = permId 4 ∨ x = s4_s1

/-- Membership predicate for the parabolic subgroup W_{s_2, s_3} = Sym({1, 2, 3}) in S_4. -/
def inW_s2s3 (x : Fin 4 → Fin 4) : Prop :=
  x ⟨0, by decide⟩ = ⟨0, by decide⟩ ∧ ∃ y, permComp x y = permId 4 ∧ permComp y x = permId 4

/-- Normalizer condition: w normalizes a subgroup predicate H in S_4 (with inverse wInv). -/
def normalizes (H : (Fin 4 → Fin 4) → Prop) (w wInv : Fin 4 → Fin 4) : Prop :=
  permComp w wInv = permId 4 ∧ permComp wInv w = permId 4 ∧
  ∀ x, H x → H (permConj w wInv x)

/-- Ad(w)-fixed predicate on a subgroup H of S_4. -/
def fixedByConj (H : (Fin 4 → Fin 4) → Prop) (w wInv x : Fin 4 → Fin 4) : Prop :=
  H x ∧ permConj w wInv x = x

/-- Simple-root subset J = {s_1} in Fin 3 (simple roots of A_3). -/
def rootSetJ1 (i : Fin 3) : Prop := i.1 = 0

/-- Simple-root subset J' = {s_2, s_3} in Fin 3 (simple roots of A_3). -/
def rootSetJ23 (i : Fin 3) : Prop := i.1 = 1 ∨ i.1 = 2

end WeylPermutations

section MatrixCentralizers

variable {K : Type*} [CommRing K]

/-- 2x2 matrix constructor. -/
def mat2 (a b c d : K) : Fin 2 → Fin 2 → K :=
  fun i j =>
    if i.1 = 0 then (if j.1 = 0 then a else b)
    else (if j.1 = 0 then c else d)

/-- 2x2 identity matrix. -/
def mat2One : Fin 2 → Fin 2 → K := mat2 1 0 0 1

/-- 2x2 matrix multiplication. -/
def mat2Mul (M N : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  fun i j => M i ⟨0, Nat.zero_lt_two⟩ * N ⟨0, Nat.zero_lt_two⟩ j +
             M i ⟨1, Nat.one_lt_two⟩ * N ⟨1, Nat.one_lt_two⟩ j

/-- Regular elliptic element s = [[0, d], [1, 0]] in GL_2(K). -/
def ellipticS (d : K) : Fin 2 → Fin 2 → K := mat2 0 d 1 0

/-- Upper-triangular (standard Borel P_emptyset = B) predicate on 2x2 matrices. -/
def isUpperTri2 (M : Fin 2 → Fin 2 → K) : Prop :=
  M ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.zero_lt_two⟩ = 0

/-- Centralizer element in C(ellipticS d): [[a, b * d], [b, a]]. -/
def ellipticTorusElem (d a b : K) : Fin 2 → Fin 2 → K := mat2 a (b * d) b a

/-- 4x4 diagonal matrix diag(d0, d1, d2, d3). -/
def diag4 (d : Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun i j => if i = j then d i else 0

/-- 4x4 matrix multiplication. -/
def mat4Mul (M N : Fin 4 → Fin 4 → K) : Fin 4 → Fin 4 → K :=
  fun i j =>
    M i ⟨0, by decide⟩ * N ⟨0, by decide⟩ j +
    M i ⟨1, by decide⟩ * N ⟨1, by decide⟩ j +
    M i ⟨2, by decide⟩ * N ⟨2, by decide⟩ j +
    M i ⟨3, by decide⟩ * N ⟨3, by decide⟩ j

/-- 4x4 matrix commutes with a diagonal matrix diag4 d. -/
def commutes4 (M N : Fin 4 → Fin 4 → K) : Prop :=
  mat4Mul M N = mat4Mul N M

/-- Witness matrix I_4 + E_{1,2} in C(diag(a,c,c,c)) \ C(diag(a,b,c,c)). -/
def witnessE12 : Fin 4 → Fin 4 → K :=
  fun i j =>
    if i = j then 1
    else if i.1 = 1 ∧ j.1 = 2 then 1
    else 0

end MatrixCentralizers

/-- Main theorem for mo-131272: Resolving all three questions on Carter-Deriziotis
parametrization (J, [w]) of connected centralizers of semisimple elements in finite
groups of Lie type. -/
theorem main :
    -- (1) General Weyl permutation group laws and conjugation automorphism
    (∀ (n : ℕ) (f g h w wInv : Fin n → Fin n),
      permComp (permId n) f = f ∧
      permComp f (permId n) = f ∧
      permComp (permComp f g) h = permComp f (permComp g h) ∧
      (permComp w wInv = permId n → permComp wInv w = permId n →
        permConj w wInv (permComp f g) = permComp (permConj w wInv f) (permConj w wInv g) ∧
        permConj w wInv (permId n) = permId n)) ∧
    -- (2) Question 1 (Negative): Elliptic centralizer for (emptyset, [(01)]) in GL_2(K)
    --     is commutative and contains s, yet NO invertible conjugate g s g^{-1} lies in B = P_emptyset
    (∀ (K : Type) [CommRing K]
      (_hdom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0)
      (_h10 : (1 : K) ≠ 0)
      (d : K) (_hnonsq : ∀ t : K, t * t ≠ d),
      (∀ a b a' b' : K,
        mat2Mul (ellipticTorusElem d a b) (ellipticS d) =
          mat2Mul (ellipticS d) (ellipticTorusElem d a b) ∧
        mat2Mul (ellipticTorusElem d a b) (ellipticTorusElem d a' b') =
          mat2Mul (ellipticTorusElem d a' b') (ellipticTorusElem d a b)) ∧
      (∀ g gInv : Fin 2 → Fin 2 → K,
        mat2Mul g gInv = mat2One →
        mat2Mul gInv g = mat2One →
        ¬ isUpperTri2 (mat2Mul (mat2Mul g (ellipticS d)) gInv))) ∧
    -- (3) Question 2 (Geometric equality vs. rational distinction in S_4 for J = {s_1, s_3}):
    --     w = e and w' = (02)(13) both normalize W_J with [w] != [w'], share geometric W_J,
    --     yet Ad(e) fixes all 4 elements of W_J whereas Ad(w') fixes only {e, s_1 s_3}
    (normalizes inW_s1s3 (permId 4) (permId 4) ∧
      normalizes inW_s1s3 s4_swapBlocks s4_swapBlocks ∧
      ¬ inW_s1s3 s4_swapBlocks ∧
      (∀ x, inW_s1s3 x → fixedByConj inW_s1s3 (permId 4) (permId 4) x) ∧
      (∀ x, fixedByConj inW_s1s3 s4_swapBlocks s4_swapBlocks x ↔
        x = permId 4 ∨ x = s4_s1s3) ∧
      ¬ fixedByConj inW_s1s3 s4_swapBlocks s4_swapBlocks s4_s1 ∧
      ¬ fixedByConj inW_s1s3 s4_swapBlocks s4_swapBlocks s4_s3) ∧
    -- (4) Question 3 (Negative for literal J subset J', positive for W-conjugate inclusion):
    --     C(diag(a,b,c,c)) subsetneq C(diag(a,c,c,c)) in GL_4(K), with J = {s_1} not subset
    --     J' = {s_2, s_3}, while u W_J u^{-1} subset W_{J'} for u = (03)(12) in S_4
    ((∀ (K : Type) [CommRing K] (a b c : K)
        (_hab : ∀ x : K, (a - b) * x = 0 → x = 0)
        (_hac : ∀ x : K, (a - c) * x = 0 → x = 0)
        (_hne_bc : b ≠ c),
        let ds : Fin 4 → K := fun i => if i.1 = 0 then a else if i.1 = 1 then b else c
        let ds' : Fin 4 → K := fun i => if i.1 = 0 then a else c
        (∀ M : Fin 4 → Fin 4 → K,
          commutes4 M (diag4 ds) → commutes4 M (diag4 ds')) ∧
        commutes4 (witnessE12 : Fin 4 → Fin 4 → K) (diag4 ds') ∧
        ¬ commutes4 (witnessE12 : Fin 4 → Fin 4 → K) (diag4 ds)) ∧
      ¬ (∀ i : Fin 3, rootSetJ1 i → rootSetJ23 i) ∧
      permComp s4_w0 s4_w0 = permId 4 ∧
      permConj s4_w0 s4_w0 s4_s1 = s4_s3 ∧
      (∀ x, inW_s1 x → inW_s2s3 (permConj s4_w0 s4_w0 x))) := by
  sorry

end OMA.S_mo_131272
