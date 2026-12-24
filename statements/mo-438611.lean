import Mathlib.Init

/-!
# Projective Bundle Formula for Deligne Cohomology (MO-438611)

Given a complex manifold `X` and a holomorphic vector bundle `E -> X` of rank `r + 1` with
associated projective bundle `pi : P(E) -> X`, Deligne cohomology satisfies the projective bundle
formula: for all integers `n` and `p`,
  `bigoplus_{k=0}^{r} H_D^{n - 2k}(X, Z(p - k))  ~=  H_D^n(P(E), Z(p))`
via `(a_0, ..., a_r) |-> sum_{k=0}^r pi^*(a_k) cup c_1^D(O_{P(E)}(1))^k`.
In particular, setting `p = n` decomposes `H_D^n(P(E), Z(n))` into
`bigoplus_{k=0}^{r} H_D^{n - 2k}(X, Z(n - k))`.
-/

namespace OMA.S_mo_438611

/-- An abelian group with explicit operations and axioms (zero `Classical.choice`). -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.carrier → B.carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_zero : toFun A.zero = B.zero
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- Bijectivity of a map between carriers. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- Exactness of `A --f--> B --g--> C` at `B`: `im(f) = ker(g)`. -/
def ExactAt {A B C : AbGroup} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧ (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = b)

/-- Finite sum of `m` elements in an abelian group. -/
def finSumAux (B : AbGroup) : (m : Nat) → (Fin m → B.carrier) → B.carrier
  | 0, _ => B.zero
  | m + 1, v => B.add (finSumAux B m (fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (v ⟨m, Nat.lt_succ_self m⟩)

/-- Finite direct sum `bigoplus_{k=0}^{r} A_k` of `r + 1` abelian groups. -/
def FinDirectSum (r : Nat) (A : Fin (r + 1) → AbGroup) : AbGroup where
  carrier := (k : Fin (r + 1)) → (A k).carrier
  zero := fun k => (A k).zero
  add := fun x y k => (A k).add (x k) (y k)
  neg := fun x k => (A k).neg (x k)
  add_assoc := fun x y z => funext fun k => (A k).add_assoc (x k) (y k) (z k)
  zero_add := fun x => funext fun k => (A k).zero_add (x k)
  add_zero := fun x => funext fun k => (A k).add_zero (x k)
  add_left_neg := fun x => funext fun k => (A k).add_left_neg (x k)
  add_comm := fun x y => funext fun k => (A k).add_comm (x k) (y k)

/-- Sum map `bigoplus_{k=0}^r A_k -> B` induced by a family `f_k : A_k -> B`. -/
def sumMap (r : Nat) (A : Fin (r + 1) → AbGroup) (B : AbGroup)
    (f : (k : Fin (r + 1)) → AbHom (A k) B) :
    (FinDirectSum r A).carrier → B.carrier :=
  fun x => finSumAux B (r + 1) (fun k => (f k).toFun (x k))

/-- Bigraded Deligne cohomology long exact sequence system for a complex manifold `Y`:
`... -> H_B^{n-1,p}(Y) --beta--> H_dR^{n-1,p}(Y) --delta--> H_D^{n,p}(Y) --alpha--> H_B^{n,p}(Y) --beta--> H_dR^{n,p}(Y) -> ...`
where `H_B^{n,p}(Y) = H^n(Y, Z(p))`, `H_dR^{n,p}(Y) = H^n(Y, Omega^{<p})`, and
`H_D^{n,p}(Y) = H_D^n(Y, Z(p))`. -/
structure DeligneCohomologySystem where
  H_B : Int → Int → AbGroup
  H_dR : Int → Int → AbGroup
  H_D : Int → Int → AbGroup
  beta : ∀ n p, AbHom (H_B n p) (H_dR n p)
  delta : ∀ n p, AbHom (H_dR (n - 1) p) (H_D n p)
  alpha : ∀ n p, AbHom (H_D n p) (H_B n p)
  exact_at_dR : ∀ n p, ExactAt (beta (n - 1) p) (delta n p)
  exact_at_D : ∀ n p, ExactAt (delta n p) (alpha n p)
  exact_at_B : ∀ n p, ExactAt (alpha n p) (beta n p)

/-- Projective bundle data for `pi : P(E) -> X` of fiber dimension `r` (rank `r + 1`),
equipped with compatible pullback-and-cup morphisms `psi_k(a) = pi^*(a) cup xi^k`
on Betti, truncated de Rham, and Deligne cohomology, satisfying the classical
Leray-Hirsch projective bundle isomorphisms on Betti and truncated de Rham cohomology. -/
structure ProjectiveBundleDeligneData (r : Nat) where
  base : DeligneCohomologySystem
  bundle : DeligneCohomologySystem
  psi_B : ∀ (n p : Int) (k : Fin (r + 1)),
    AbHom (base.H_B (n - 2 * (k.val : Int)) (p - (k.val : Int))) (bundle.H_B n p)
  psi_dR : ∀ (n p : Int) (k : Fin (r + 1)),
    AbHom (base.H_dR (n - 2 * (k.val : Int)) (p - (k.val : Int))) (bundle.H_dR n p)
  psi_D : ∀ (n p : Int) (k : Fin (r + 1)),
    AbHom (base.H_D (n - 2 * (k.val : Int)) (p - (k.val : Int))) (bundle.H_D n p)
  comm_beta : ∀ (n p : Int) (k : Fin (r + 1)) (x : (base.H_B (n - 2 * (k.val : Int)) (p - (k.val : Int))).carrier),
    (bundle.beta n p).toFun ((psi_B n p k).toFun x) =
      (psi_dR n p k).toFun ((base.beta (n - 2 * (k.val : Int)) (p - (k.val : Int))).toFun x)
  comm_delta : ∀ (n p : Int) (k : Fin (r + 1)) (x : (base.H_dR ((n - 1) - 2 * (k.val : Int)) (p - (k.val : Int))).carrier),
    (bundle.delta n p).toFun ((psi_dR (n - 1) p k).toFun x) =
      (psi_D n p k).toFun ((base.delta (n - 2 * (k.val : Int)) (p - (k.val : Int))).toFun
        (cast (by
          have h : (n - 1) - 2 * (k.val : Int) = (n - 2 * (k.val : Int)) - 1 := by omega
          rw [h]) x))
  comm_alpha : ∀ (n p : Int) (k : Fin (r + 1)) (x : (base.H_D (n - 2 * (k.val : Int)) (p - (k.val : Int))).carrier),
    (bundle.alpha n p).toFun ((psi_D n p k).toFun x) =
      (psi_B n p k).toFun ((base.alpha (n - 2 * (k.val : Int)) (p - (k.val : Int))).toFun x)
  betti_pbf : ∀ (n p : Int),
    IsBijective (sumMap r
      (fun k => base.H_B (n - 2 * (k.val : Int)) (p - (k.val : Int)))
      (bundle.H_B n p) (psi_B n p))
  dR_pbf : ∀ (n p : Int),
    IsBijective (sumMap r
      (fun k => base.H_dR (n - 2 * (k.val : Int)) (p - (k.val : Int)))
      (bundle.H_dR n p) (psi_dR n p))

/-- The projective bundle map on Deligne cohomology:
`bigoplus_{k=0}^r H_D^{n - 2k, p - k}(X) -> H_D^{n, p}(P(E))`. -/
def delignePBFMap {r : Nat} (P : ProjectiveBundleDeligneData r) (n p : Int) :
    (FinDirectSum r (fun k => P.base.H_D (n - 2 * (k.val : Int)) (p - (k.val : Int)))).carrier →
      (P.bundle.H_D n p).carrier :=
  sumMap r
    (fun k => P.base.H_D (n - 2 * (k.val : Int)) (p - (k.val : Int)))
    (P.bundle.H_D n p) (P.psi_D n p)

/-- Main theorem (MO-438611):
1. Projective bundle formula for Deligne cohomology in all bidegrees `(n, p)`:
   `bigoplus_{k=0}^r H_D^{n - 2k}(X, Z(p - k)) ~= H_D^n(P(E), Z(p))` as an abelian group
   isomorphism (both additive and bijective).
2. Diagonal specialization `p = n` (the exact decomposition asked in MO-438611):
   `bigoplus_{k=0}^r H_D^{n - 2k}(X, Z(n - k)) ~= H_D^n(P(E), Z(n))`.
3. Non-vacuity witness: for every fiber dimension `r`, there exists a nontrivial
   `ProjectiveBundleDeligneData r` (modeling `P^r -> pt`) with nonzero Deligne cohomology
   `H_D^{2k, 0}(P^r)` for every `0 <= k <= r`. -/
theorem main :
    (∀ (r : Nat) (P : ProjectiveBundleDeligneData r) (n p : Int),
      (∃ (f : AbHom (FinDirectSum r (fun k => P.base.H_D (n - 2 * (k.val : Int)) (p - (k.val : Int))))
          (P.bundle.H_D n p)), f.toFun = delignePBFMap P n p) ∧
      IsBijective (delignePBFMap P n p)) ∧
    (∀ (r : Nat) (P : ProjectiveBundleDeligneData r) (n : Int),
      IsBijective (delignePBFMap P n n)) ∧
    (∀ (r : Nat), ∃ (P : ProjectiveBundleDeligneData r),
      ∀ (k : Fin (r + 1)),
        ∃ (x : (P.bundle.H_D (2 * (k.val : Int)) 0).carrier),
          x ≠ (P.bundle.H_D (2 * (k.val : Int)) 0).zero) := by
  sorry

end OMA.S_mo_438611
