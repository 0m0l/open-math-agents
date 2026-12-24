import Mathlib

/-!
# The Dehn-twist presentation of the closed genus-three skein algebra

Source: https://arxiv.org/abs/1803.09804v2 (Conjecture 1.3).
Credit: @marcusbuffett

For a closed genus-three surface, Conjecture 1.3 asks for a presentation
of the mapping class group modulo its center whose algebra (4) is
isomorphic over ℚ(A) to the Kauffman bracket skein algebra. We allow every
list of Dehn-twist relators, which includes those presenting the group.

The target is specified by the local skein identities needed for this
instance. In each of the three handles in Lemma 4.3, the six nonseparating
curves are listed as z', z, x, x', y, y'. Each has a nonseparating partner
intersecting it once, so the two identities (9) hold after rescaling to
unnormalized skein classes. The two end curves δ₀ and δ₃ are contractible.
Any isomorphism claimed by the conjecture would in particular give one
with a target satisfying all of these identities.
-/

namespace OMA.S_arxiv_1803_09804

abbrev K := RatFunc ℚ

noncomputable def A : K := RatFunc.X

noncomputable def loopValue : K := -(A ^ 2 + (A⁻¹) ^ 2)

noncomputable def bracket {S : Type} [Ring S] [Algebra K S] (x y : S) : S :=
  A • (x * y) - A⁻¹ • (y * x)

abbrev Letter (n : ℕ) := Fin n × Bool

noncomputable def twist {n : ℕ} (meet : Fin n → Fin n → Bool) (t : Letter n) :
    FreeAlgebra K (Fin n) →ₐ[K] FreeAlgebra K (Fin n) :=
  FreeAlgebra.lift K fun j =>
    let x := FreeAlgebra.ι K t.1
    let y := FreeAlgebra.ι K j
    if meet t.1 j then
      if t.2 then bracket y x else bracket x y
    else y

noncomputable def act {n : ℕ} (meet : Fin n → Fin n → Bool) (word : List (Letter n))
    (x : FreeAlgebra K (Fin n)) : FreeAlgebra K (Fin n) :=
  word.foldr (fun t y => twist meet t y) x

inductive Relations {n : ℕ} (meet : Fin n → Fin n → Bool)
    (words : List (List (Letter n))) :
    FreeAlgebra K (Fin n) → FreeAlgebra K (Fin n) → Prop
  | relator (w : List (Letter n)) (hw : w ∈ words) (i : Fin n) :
      Relations meet words (act meet w (FreeAlgebra.ι K i)) (FreeAlgebra.ι K i)
  | inverse (j i : Fin n) :
      Relations meet words (act meet [(j, false), (j, true)] (FreeAlgebra.ι K i))
        (FreeAlgebra.ι K i)
  | disjoint (i j : Fin n) (hij : meet i j = false) :
      Relations meet words (FreeAlgebra.ι K i * FreeAlgebra.ι K j)
        (FreeAlgebra.ι K j * FreeAlgebra.ι K i)

abbrev Presented {n : ℕ} (meet : Fin n → Fin n → Bool)
    (words : List (List (Letter n))) :=
  (ringConGen (Relations meet words)).Quotient

structure SkeinLaws (S : Type) [Ring S] [Algebra K S] where
  nonsep : Fin 3 → Fin 6 → S
  partner : Fin 3 → Fin 6 → S
  boundary : Fin 4 → S
  left : boundary 0 = algebraMap K S loopValue
  right : boundary 3 = algebraMap K S loopValue
  handle (j : Fin 3) :
    nonsep j 0 * nonsep j 1 =
      A ^ 2 • (nonsep j 2 * nonsep j 3) +
      (A⁻¹) ^ 2 • (nonsep j 4 * nonsep j 5) +
      boundary j.succ + boundary j.castSucc
  intersects (j : Fin 3) (i : Fin 6) :
    let x := nonsep j i
    let y := partner j i
    let d := A ^ 2 - (A⁻¹) ^ 2
    bracket (bracket y x) y = d ^ 2 • x ∧
      bracket (bracket x y) x = d ^ 2 • y

structure ProposedIsomorphism where
  n : ℕ
  meet : Fin n → Fin n → Bool
  words : List (List (Letter n))
  S : Type
  ring : Ring S
  alg : @Algebra K S _ ring.toSemiring
  laws : @SkeinLaws S ring alg
  iso :
    letI := ring
    letI := alg
    Presented meet words ≃ₐ[K] S

theorem main : Nonempty ProposedIsomorphism := by sorry

end OMA.S_arxiv_1803_09804
