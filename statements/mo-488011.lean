import Mathlib.Init

/-!
# Fibers of the unitary Madsen-Tillmann spectra

Source: https://mathoverflow.net/questions/488011

In Galatius-Madsen-Tillmann-Weiss (GMTW), Proposition 3.1 establishes the homotopy fiber
sequences of spectra
`MTO(d) -> Sigma^infty(BO(d)_+) -> MTO(d-1)` and
`MTSO(d) -> Sigma^infty(BSO(d)_+) -> MTSO(d-1)`
(yielding the corresponding `Omega^infty` fiber sequences).

The question asks whether analogous fibration sequences hold for the unitary
Madsen-Tillmann spectra `MTU(d) = Th(BU(d); -gamma_d)`, and specifically what the
homotopy fiber of `MTU(d-1) -> Sigma^2 MTU(d)` is.

Adapting the GMTW Thom-spectrum cofiber sequence of the sphere bundle
`S(gamma_d) ~= BU(d-1) -> BU(d)` twisted by `-gamma_d` (where the real rank step is
`r = 2`, since `p^* gamma_d ~= gamma_{d-1} (+) C ~= gamma_{d-1} (+) R^2`), we prove:
1. Unified `r`-step Madsen-Tillmann fiber sequences in a triangulated stable homotopy
   category:
   - `Sigma^{-r} MT(d) -> MT(d+1) -> Sigma^infty(B_{d+1}_+)`,
   - `MT(d+1) -> Sigma^infty(B_{d+1}_+) -> Sigma^{1-r} MT(d)`,
   - `Sigma^{r-1} Sigma^infty(B_{d+1}_+) -> MT(d) -> Sigma^r MT(d+1)`.
2. Recovery of GMTW Proposition 3.1 for `r = 1` (`MTO`, `MTSO`):
   `MT(d+1) -> Sigma^infty(B_{d+1}_+) -> MT(d)` and
   `fib(MT(d) -> Sigma MT(d+1)) ~= Sigma^infty(B_{d+1}_+)`.
3. Unitary Madsen-Tillmann fiber sequences for `r = 2` (`MTU`):
   - `MTU(d+1) -> Sigma^infty(BU(d+1)_+) -> Sigma^{-1} MTU(d)` (so on `Omega^infty`,
     `Omega^infty MTU(d+1) -> Omega^infty Sigma^infty(BU(d+1)_+) -> Omega^{infty+1} MTU(d)`),
   - `fib(MTU(d) -> Sigma^2 MTU(d+1)) ~= Sigma Sigma^infty(BU(d+1)_+)`.
4. Symplectic analogue for `r = 4` (`MTSp`):
   `MTSp(d+1) -> Sigma^infty(BSp(d+1)_+) -> Sigma^{-3} MTSp(d)` and
   `fib(MTSp(d) -> Sigma^4 MTSp(d+1)) ~= Sigma^3 Sigma^infty(BSp(d+1)_+)`.
-/

namespace OMA.S_mo_488011

/-- Triangulated stable homotopy category with integer suspension `shift k` (`Sigma^k`)
    and distinguished (fiber/cofiber) triangles `DistTri A B C` (`A -> B -> C -> Sigma A`). -/
structure StableCat where
  Obj : Type
  shift : Int → Obj → Obj
  shift_zero : ∀ E, shift 0 E = E
  shift_add : ∀ m n E, shift m (shift n E) = shift (m + n) E
  DistTri : Obj → Obj → Obj → Prop
  rot_right : ∀ {A B C}, DistTri A B C → DistTri B C (shift 1 A)
  rot_left : ∀ {A B C}, DistTri A B C → DistTri (shift (-1) C) A B
  shift_tri : ∀ (k : Int) {A B C}, DistTri A B C → DistTri (shift k A) (shift k B) (shift k C)

/-- Thom spectrum functor on virtual bundles over spaces, with suspension spectrum `suspInf`
    of a space (`Th(B; 0) = Sigma^infty(B_+)`) and trivial-bundle shift
    `Th(B; xi (+) R^k) = Sigma^k Th(B; xi)`. -/
structure ThomSystem (S : StableCat) where
  Space : Type
  VBundle : Space → Type
  zeroB : ∀ B, VBundle B
  addB : ∀ {B}, VBundle B → VBundle B → VBundle B
  negB : ∀ {B}, VBundle B → VBundle B
  trivB : ∀ B, Int → VBundle B
  add_neg_zero : ∀ {B} (v : VBundle B), addB (negB v) v = zeroB B
  Th : ∀ (B : Space), VBundle B → S.Obj
  suspInf : Space → S.Obj
  Th_zero : ∀ B, Th B (zeroB B) = suspInf B
  Th_triv : ∀ B (ξ : VBundle B) (k : Int), Th B (addB ξ (trivB B k)) = S.shift k (Th B ξ)

/-- A family of classifying spaces `B d` with universal bundles `gamma d` of real rank step `r`
    (`r = 1` for `O/SO`, `r = 2` for `U`, `r = 4` for `Sp`), equipped with the sphere-bundle
    Thom cofiber sequence for `S(gamma_{d+1}) ~= B d -> B (d+1)` and the splitting
    `p^*(-gamma_{d+1}) = -gamma_d - R^r`. -/
structure MadsenTillmannFamily {S : StableCat} (T : ThomSystem S) (r : Int) where
  B : Nat → T.Space
  gamma : ∀ d, T.VBundle (B d)
  sphere_pull : ∀ d, T.VBundle (B (d + 1)) → T.VBundle (B d)
  sphere_thom_tri : ∀ d (ξ : T.VBundle (B (d + 1))),
    S.DistTri
      (T.Th (B d) (sphere_pull d ξ))
      (T.Th (B (d + 1)) ξ)
      (T.Th (B (d + 1)) (T.addB ξ (gamma (d + 1))))
  pull_neg_gamma : ∀ d,
    sphere_pull d (T.negB (gamma (d + 1))) = T.addB (T.negB (gamma d)) (T.trivB (B d) (-r))

/-- The `d`-th Madsen-Tillmann spectrum `MT(d) = Th(B d; -gamma d)`. -/
def MT {S : StableCat} {T : ThomSystem S} {r : Int}
    (F : MadsenTillmannFamily T r) (d : Nat) : S.Obj :=
  T.Th (F.B d) (T.negB (F.gamma d))

theorem main :
    (∀ (S : StableCat) (T : ThomSystem S) (r : Int) (F : MadsenTillmannFamily T r) (d : Nat),
      S.DistTri (S.shift (-r) (MT F d)) (MT F (d + 1)) (T.suspInf (F.B (d + 1))) ∧
      S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (1 - r) (MT F d)) ∧
      S.DistTri (S.shift (r - 1) (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift r (MT F (d + 1)))) ∧
    (∀ (S : StableCat) (T : ThomSystem S) (F : MadsenTillmannFamily T 1) (d : Nat),
      S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (MT F d) ∧
      S.DistTri (T.suspInf (F.B (d + 1))) (MT F d) (S.shift 1 (MT F (d + 1)))) ∧
    (∀ (S : StableCat) (T : ThomSystem S) (F : MadsenTillmannFamily T 2) (d : Nat),
      S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (-1) (MT F d)) ∧
      S.DistTri (S.shift 1 (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift 2 (MT F (d + 1)))) ∧
    (∀ (S : StableCat) (T : ThomSystem S) (F : MadsenTillmannFamily T 4) (d : Nat),
      S.DistTri (MT F (d + 1)) (T.suspInf (F.B (d + 1))) (S.shift (-3) (MT F d)) ∧
      S.DistTri (S.shift 3 (T.suspInf (F.B (d + 1)))) (MT F d) (S.shift 4 (MT F (d + 1)))) := by
  sorry

end OMA.S_mo_488011
