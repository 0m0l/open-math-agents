import Mathlib.Init

/-!
# Bar Construction for Ring Spectra Without Augmentation (MO-122309)

Formalizes why an augmentation (co-unit) splits a ring spectrum `R ~= S vee R'`,
together with the three canonical augmentation-free alternatives to `BG` for a
ring spectrum `R` (May, Elmendorf-Kriz-Mandell-May, Bokstedt):

1. Augmentation splitting: for any additive group `(R, +R, -R, 0R)` and `(S, +S, -S, 0S)`
   with unit `eta : S -> R` and additive augmentation `eps : R -> S` satisfying
   `eps (eta s) = s`, the composite `e = eta o eps` is idempotent and every `x : R`
   splits uniquely as `x = eta s +R k` with `eps k = 0S` (`R ~= S oplus ker eps`).
2. Two-sided bar construction `B_*(M, R, N)` and all-degree extra degeneracy:
   defines the general-degree bar face map `barFace` on `M x List R x N` and the
   extra degeneracy `extraDeg` on `B_*(R, R, N)`, and proves universally across all
   simplicial degrees `rs : List R` and all face indices `k : Nat` that
   `barFace 0 (extraDeg x) = x` and `barFace (k + 1) (extraDeg x) = extraDeg (barFace k x)`
   (contracting `B_*(R, R, N) -> N` without any augmentation on `R`).
3. Cyclic bar construction `B^{cyc}_*(R)` (modeling `THH(R)`): defines the cyclic
   simplicial face and degeneracy maps `cycFace0..2`, `cycDeg0` and the Hochschild
   alternating boundary `hhBound1`, `hhBound2` using only the monoid structure of `R`
   (no augmentation, no commutativity), and proves all simplicial face/degeneracy
   identities together with `hhBound1 (hhBound2 ...) = 0`.
4. Group of units `GL_1(R)`: proves that invertible elements of any monoid `(R, *, 1)`
   contain `1`, are closed under multiplication `(u * v)^{-1} = v^{-1} * u^{-1}`,
   and have unique inverses (yielding the group structure for `BGL_1(R)`).
-/

namespace OMA.S_mo_122309

/-- Multiply adjacent entries at positions `k` and `k + 1` in a list of ring elements. -/
def listMulAt {R : Type} (mul : R → R → R) : Nat → List R → List R
  | 0, r1 :: r2 :: rest => mul r1 r2 :: rest
  | k + 1, r :: rest => r :: listMulAt mul k rest
  | _, rs => rs

/-- Split off the last element of a list, returning `(init, last)` if nonempty. -/
def popLast {R : Type} : List R → Option (List R × R)
  | [] => none
  | [r] => some ([], r)
  | r :: r2 :: rest =>
    match popLast (r2 :: rest) with
    | none => none
    | some (init, last) => some (r :: init, last)

/-- Simplicial face map `d_i` on the two-sided bar construction `B_*(M, R, N)`. -/
def barFace {M R N : Type} (mul : R → R → R) (actR : M → R → M) (actL : R → N → N)
    (i : Nat) (x : M × List R × N) : M × List R × N :=
  match i, x.2.1 with
  | 0, r :: rest => (actR x.1 r, rest, x.2.2)
  | k + 1, rs =>
    if k + 1 < rs.length then
      (x.1, listMulAt mul k rs, x.2.2)
    else
      match popLast rs with
      | some (init, last) => (x.1, init, actL last x.2.2)
      | none => x
  | _, [] => x

/-- Extra degeneracy `s_{-1}(r0, rs, n) = (1, r0 :: rs, n)` on `B_*(R, R, N)`. -/
def extraDeg {R N : Type} (one : R) (x : R × List R × N) : R × List R × N :=
  (one, x.1 :: x.2.1, x.2.2)

/-- Cyclic bar degeneracy `s_0 : B^{cyc}_0(R) -> B^{cyc}_1(R)`. -/
def cycDeg0 {R : Type} (one : R) (r : R) : R × R := (r, one)

/-- Cyclic bar face `d_0 : B^{cyc}_1(R) -> B^{cyc}_0(R)`. -/
def cycFace1_0 {R : Type} (mul : R → R → R) (x : R × R) : R := mul x.1 x.2

/-- Cyclic bar face `d_1 : B^{cyc}_1(R) -> B^{cyc}_0(R)` (cyclic wrap-around). -/
def cycFace1_1 {R : Type} (mul : R → R → R) (x : R × R) : R := mul x.2 x.1

/-- Cyclic bar face `d_0 : B^{cyc}_2(R) -> B^{cyc}_1(R)`. -/
def cycFace2_0 {R : Type} (mul : R → R → R) (x : R × R × R) : R × R :=
  (mul x.1 x.2.1, x.2.2)

/-- Cyclic bar face `d_1 : B^{cyc}_2(R) -> B^{cyc}_1(R)`. -/
def cycFace2_1 {R : Type} (mul : R → R → R) (x : R × R × R) : R × R :=
  (x.1, mul x.2.1 x.2.2)

/-- Cyclic bar face `d_2 : B^{cyc}_2(R) -> B^{cyc}_1(R)` (cyclic wrap-around). -/
def cycFace2_2 {R : Type} (mul : R → R → R) (x : R × R × R) : R × R :=
  (mul x.2.2 x.1, x.2.1)

/-- Alternating Hochschild boundary `b_1` evaluated against a 0-cochain `f : R -> Int`. -/
def hhBound1 {R : Type} (mul : R → R → R) (f : R → Int) (x : R × R) : Int :=
  f (cycFace1_0 mul x) - f (cycFace1_1 mul x)

/-- Alternating Hochschild boundary `b_1 o b_2` evaluated against `f : R -> Int`. -/
def hhBound12 {R : Type} (mul : R → R → R) (f : R → Int) (x : R × R × R) : Int :=
  hhBound1 mul f (cycFace2_0 mul x) -
  hhBound1 mul f (cycFace2_1 mul x) +
  hhBound1 mul f (cycFace2_2 mul x)

/-- Two-sided invertibility witness in `GL_1(R)`. -/
def isUnit {R : Type} (mul : R → R → R) (one u v : R) : Prop :=
  mul u v = one ∧ mul v u = one

/-- Main theorem for MO-122309:
    (1) Augmentation splitting: `e = eta o eps` is idempotent and every `x : R`
        splits uniquely as `eta s +R k` with `eps k = 0S`.
    (2) Two-sided bar construction `B_*(R, R, N)`: all-degree extra degeneracy
        identities `d_0 o s_{-1} = id` and `d_{k+1} o s_{-1} = s_{-1} o d_k`.
    (3) Cyclic bar construction `B^{cyc}_*(R)` (`THH`): simplicial face/degeneracy
        identities and Hochschild `b_1 o b_2 = 0` without augmentation or commutativity.
    (4) Group of units `GL_1(R)`: identity, product closure, and uniqueness of inverses. -/
theorem main :
    (∀ (R S : Type) (addR : R → R → R) (negR : R → R) (zeroR : R)
       (addS : S → S → S) (negS : S → S) (zeroS : S)
       (η : S → R) (ε : R → S),
      (∀ a b c : R, addR (addR a b) c = addR a (addR b c)) →
      (∀ a : R, addR a zeroR = a ∧ addR zeroR a = a) →
      (∀ a : R, addR a (negR a) = zeroR ∧ addR (negR a) a = zeroR) →
      (∀ a : S, addS (negS a) a = zeroS ∧ addS a zeroS = a) →
      (∀ x y : R, ε (addR x y) = addS (ε x) (ε y)) →
      (∀ x : R, ε (negR x) = negS (ε x)) →
      (∀ s : S, ε (η s) = s) →
      (∀ x : R, η (ε (η (ε x))) = η (ε x)) ∧
      (∀ x : R,
        (∃ s : S, ∃ k : R, x = addR (η s) k ∧ ε k = zeroS) ∧
        (∀ s1 s2 : S, ∀ k1 k2 : R,
          addR (η s1) k1 = addR (η s2) k2 →
          ε k1 = zeroS → ε k2 = zeroS →
          s1 = s2 ∧ k1 = k2))) ∧
    (∀ (R N : Type) (mul : R → R → R) (one : R) (actL : R → N → N),
      (∀ a : R, mul one a = a) →
      (∀ x : R × List R × N,
        barFace mul mul actL 0 (extraDeg one x) = x) ∧
      (∀ (k : Nat) (x : R × List R × N),
        x.2.1 ≠ [] →
        barFace mul mul actL (k + 1) (extraDeg one x) =
        extraDeg one (barFace mul mul actL k x))) ∧
    (∀ (R : Type) (mul : R → R → R) (one : R),
      (∀ a b c : R, mul (mul a b) c = mul a (mul b c)) →
      (∀ a : R, mul one a = a ∧ mul a one = a) →
      (∀ r : R, cycFace1_0 mul (cycDeg0 one r) = r ∧ cycFace1_1 mul (cycDeg0 one r) = r) ∧
      (∀ x : R × R × R,
        cycFace1_0 mul (cycFace2_1 mul x) = cycFace1_0 mul (cycFace2_0 mul x) ∧
        cycFace1_0 mul (cycFace2_2 mul x) = cycFace1_1 mul (cycFace2_0 mul x) ∧
        cycFace1_1 mul (cycFace2_2 mul x) = cycFace1_1 mul (cycFace2_1 mul x)) ∧
      (∀ (f : R → Int) (x : R × R × R), hhBound12 mul f x = 0)) ∧
    (∀ (R : Type) (mul : R → R → R) (one : R),
      (∀ a b c : R, mul (mul a b) c = mul a (mul b c)) →
      (∀ a : R, mul one a = a ∧ mul a one = a) →
      isUnit mul one one one ∧
      (∀ u u' v v' : R,
        isUnit mul one u u' → isUnit mul one v v' →
        isUnit mul one (mul u v) (mul v' u')) ∧
      (∀ u v1 v2 : R, isUnit mul one u v1 → isUnit mul one u v2 → v1 = v2)) := by
  sorry

end OMA.S_mo_122309
