import Mathlib

/-!
# Holomorphy of the unramified Rankin–Selberg product on the line Re(s) = 1

Source: https://mathoverflow.net/questions/461286

Let π and π' be irreducible admissible cuspidal automorphic representations of
GL(r₁, 𝔸_ℚ) and GL(r₂, 𝔸_ℚ), respectively. Suppose that π is not isomorphic to
π' twisted by |det|^(it), for any real t. Is the partial Rankin–Selberg product
over all places outside S holomorphic on Re(s) = 1? Here S is finite and
contains infinity and all primes where either representation is ramified.
The final question allows all positive ranks, including rank one.

We use isomorphism classes, so equality at equal ranks expresses isomorphism.
In rank one the classes are Hecke characters of ℚ. A character is specified by
a primitive Dirichlet character and a complex norm exponent z. This uses the
usual coordinates on the idèle class group of ℚ, namely positive reals and
the product of the local integer unit groups. The Dirichlet character convention
uses χ(p) as the unramified character value at the local uniformizer p.
Norm twisting changes z by it and leaves the finite character unchanged.
Every such class is cuspidal in rank one because there is no proper parabolic.

Higher-rank classes, ramification, Satake parameters and the action of twists
are parameters. In the automorphic interpretation they are those of the stated
irreducible admissible cuspidal representations. The higher-rank portion can
be arbitrary because the disproof holds for every interpretation of it.
The same unramified tensor product Euler factor is used in all ranks.
Analyticity is tested on a meromorphic continuation of the convergent Euler
product, so a totalized value at a pole does not count as holomorphy.
-/

namespace OMA.S_mo_461286

structure HeckeCharacter where
  conductor : ℕ
  positive : 0 < conductor
  character : DirichletCharacter ℂ conductor
  primitive : character.IsPrimitive
  exponent : ℂ

/-- Higher-rank automorphic data, indexed by rank minus two. -/
structure HigherRankData where
  classes : ℕ → Type
  twist : {n : ℕ} → ℝ → classes n → classes n
  unramified : {n : ℕ} → classes n → Nat.Primes → Prop
  satake : {n : ℕ} → classes n → Nat.Primes → Fin (n + 2) → ℂ

/-- Index by rank minus one. -/
def CuspidalClass (D : HigherRankData) : ℕ → Type
  | 0 => HeckeCharacter
  | n + 1 => D.classes n

def twist (D : HigherRankData) (t : ℝ) :
    {n : ℕ} → CuspidalClass D n → CuspidalClass D n
  | 0, χ => { χ with exponent := χ.exponent + (t : ℂ) * Complex.I }
  | _ + 1, π => D.twist t π

def unramified (D : HigherRankData) :
    {n : ℕ} → CuspidalClass D n → Nat.Primes → Prop
  | 0, χ, p => ¬ (p : ℕ) ∣ χ.conductor
  | _ + 1, π, p => D.unramified π p

noncomputable def satake (D : HigherRankData) :
    {n : ℕ} → CuspidalClass D n → Nat.Primes → Fin (n + 1) → ℂ
  | 0, χ, p, _ => χ.character (p : ℕ) * (p : ℂ) ^ (-χ.exponent)
  | _ + 1, π, p, i => D.satake π p i

/-- The source excludes a norm twist of the second class itself. -/
def NoTwist (D : HigherRankData) {n m : ℕ}
    (π : CuspidalClass D n) (π' : CuspidalClass D m) : Prop :=
  ∀ (h : m = n) (t : ℝ), π ≠ twist D t (h ▸ π')

noncomputable def localFactor (D : HigherRankData) {n m : ℕ}
    (π : CuspidalClass D n) (π' : CuspidalClass D m) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (∏ i : Fin (n + 1), ∏ j : Fin (m + 1),
    (1 - satake D π p i * satake D π' p j * (p : ℂ) ^ (-s)))⁻¹

def IsContinuation (D : HigherRankData) {n m : ℕ}
    (π : CuspidalClass D n) (π' : CuspidalClass D m)
    (S : Finset Nat.Primes) (F : ℂ → ℂ) : Prop :=
  MeromorphicOn F Set.univ ∧
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      HasProd (fun p : {p : Nat.Primes // p ∉ S} => localFactor D π π' p.val s) (F s)

def Claim (D : HigherRankData) : Prop :=
  ∀ {n m : ℕ} (π : CuspidalClass D n) (π' : CuspidalClass D m),
    NoTwist D π π' →
    ∀ (S : Finset Nat.Primes),
      (∀ p, p ∉ S → unramified D π p ∧ unramified D π' p) →
      ∀ F : ℂ → ℂ, IsContinuation D π π' S F →
        ∀ s : ℂ, s.re = 1 → AnalyticAt ℂ F s

theorem main : ∀ D : HigherRankData, Claim D := by
  sorry

end OMA.S_mo_461286
