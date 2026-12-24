import Mathlib

/-!
MathOverflow 312562
Source: https://mathoverflow.net/questions/312562/semicontinuity-of-cohomology-of-torsion-free-sheaves-restricted-to-divisors
Credit: @asieke
-/

namespace OMA.S_mo_312562

noncomputable section
open Filter Module
open scoped TensorProduct
universe u

/-- Homogeneous pieces with the action of the coordinate variables. -/
structure Gr (k : Type u) [Field k] (I : Type) where
  V : ℕ → Type u
  [add : ∀ n, AddCommGroup (V n)]
  [mod : ∀ n, Module k (V n)]
  [fin : ∀ n, FiniteDimensional k (V n)]
  X : ∀ n, I → V n →ₗ[k] V (n+1)
  comm : ∀ n i j v, X (n+1) i (X n j v) = X (n+1) j (X n i v)

instance Gr.addInst {k : Type u} [Field k] {I : Type} (M : Gr k I) (n : ℕ) :
    AddCommGroup (M.V n) := M.add n

instance Gr.modInst {k : Type u} [Field k] {I : Type} (M : Gr k I) (n : ℕ) :
    Module k (M.V n) := M.mod n

instance Gr.finInst {k : Type u} [Field k] {I : Type} (M : Gr k I) (n : ℕ) :
    FiniteDimensional k (M.V n) := M.fin n

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {I J : Type} [fi : Fintype I] [Fintype J]

/-- Graded Noetherian condition. Every graded submodule of a finite sum
is generated in bounded degree. -/
def Gr.Coherent (M : Gr k I) : Prop :=
  ∀ (T : Type) [Fintype T] (P : ∀ n, Submodule k (T → M.V n)),
    (∀ n i v, v ∈ P n → (fun t => M.X n i (v t)) ∈ P (n+1)) →
    ∀ᶠ n in atTop, P (n+1) ≤ Submodule.span k
      {w | ∃ i v, v ∈ P n ∧ w = fun t => M.X n i (v t)}

/-- Generic coordinates on an integral projective variety.
B represents E and A represents E tensored with the inverse line bundle.
The maps are multiplication by the sections in a basis of the system.
The formulation allows arbitrary such pairs of coherent modules. -/
structure System (k K : Type u) [Field k] [CommRing K] [Algebra k K] (I J : Type) where
  A : Gr k I
  B : Gr k I
  r : ℕ
  x : I → K
  nonzero : ∃ i, x i ≠ 0
  s : J → K
  indep : LinearIndependent k s
  a : ∀ n, A.V n →ₗ[k] (Fin r → K)
  b : ∀ n, B.V n →ₗ[k] (Fin r → K)
  injA : ∀ n, Function.Injective (a n)
  injB : ∀ n, Function.Injective (b n)
  coordA : ∀ n i v, a (n+1) (A.X n i v) = x i • a n v
  coordB : ∀ n i v, b (n+1) (B.X n i v) = x i • b n v
  f : ∀ n, J → A.V n →ₗ[k] B.V n
  mult : ∀ n j v, b n (f n j v) = s j • a n v

/-- Rational homogeneous coordinates for X, a torsion-free module E,
basis sections s of L and auxiliary generators y of H tensor L inverse.
H is the very ample bundle giving the coordinates x. The equations of
the family are the products of y with the moving combination of s. -/
structure Projective (k K : Type u) [Field k] [Field K] [Algebra k K] (I J : Type) where
  x : I → K
  nonzero : ∃ i, x i ≠ 0
  r : ℕ
  E : ℕ → Submodule k (Fin r → K)
  finite : ∀ n, FiniteDimensional k (E n)
  stable : ∀ n i v, v ∈ E n → x i • v ∈ E (n+1)
  s : J → K
  indep : LinearIndependent k s
  count : ℕ
  y : Fin count → K
  forms : ∀ j t, s j * y t ∈ Submodule.span k (Set.range x)

namespace Projective
variable (P : Projective k K I J)

/-- Multiplication by a list of generators, with values at the generic point. -/
def products (n : ℕ) : (Fin P.count → P.E n) →ₗ[k] (Fin P.r → K) where
  toFun v := ∑ t, P.y t • (v t).val
  map_add' v w := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, smul_comm a]

def twist : ℕ → Submodule k (Fin P.r → K)
  | 0 => ⊥
  | n+1 => LinearMap.range (P.products n)

/-- Coordinate multiplication on graded subspaces of rational vectors. -/
def graded (M : ℕ → Submodule k (Fin P.r → K)) (fin : ∀ n, FiniteDimensional k (M n))
    (stable : ∀ n i v, v ∈ M n → P.x i • v ∈ M (n+1)) : Gr k I where
  V n := M n
  fin := fin
  X n i := (DistribSMul.toLinearMap k (Fin P.r → K) (P.x i)).restrict (stable n i)
  comm _ i j v := Subtype.ext (smul_comm (P.x i) (P.x j) v.val)

def original : Gr k I := P.graded P.E P.finite P.stable

def inverseTwist : Gr k I :=
  P.graded P.twist (by
    intro n
    cases n with
    | zero => exact Module.Finite.of_fg Submodule.fg_bot
    | succ n =>
      let := P.finite n
      exact Module.Finite.range (P.products n)) (by
    intro n i v hv
    cases n with
    | zero =>
      have he : v = 0 := hv
      rw [he, smul_zero]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨w,rfl⟩ := hv
      refine ⟨fun t => ⟨P.x i • (w t).val, P.stable n i _ (w t).property⟩, ?_⟩
      simp only [products, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _)

def multiplication (n : ℕ) (j : J) : P.twist n →ₗ[k] P.E n :=
  (DistribSMul.toLinearMap k (Fin P.r → K) (P.s j)).restrict (by
    intro v hv
    change P.s j • v ∈ P.E n
    cases n with
    | zero =>
      have he : v = 0 := hv
      rw [he, smul_zero]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨w,rfl⟩ := hv
      simp only [products, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, ← mul_smul]
      apply Submodule.sum_mem
      intro t _
      have h := P.forms j t
      generalize P.s j * P.y t = a at h ⊢
      induction h using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i,rfl⟩ := hu
        exact P.stable n i _ (w t).property
      | zero => rw [zero_smul]; exact Submodule.zero_mem _
      | add _ _ _ _ hu hv => rw [add_smul]; exact Submodule.add_mem _ hu hv
      | smul a u _ hu => rw [smul_assoc]; exact Submodule.smul_mem _ a hu)

def system : System k K I J where
  A := P.inverseTwist
  B := P.original
  r := P.r
  x := P.x
  nonzero := P.nonzero
  s := P.s
  indep := P.indep
  a n := (P.twist n).subtype
  b n := (P.E n).subtype
  injA _ := Subtype.val_injective
  injB _ := Subtype.val_injective
  coordA _ _ _ := rfl
  coordB _ _ _ := rfl
  f := P.multiplication
  mult _ _ _ := rfl

end Projective

/-- Arrays giving images of monomials, in all degrees. -/
abbrev Arrays (M : Gr k I) := ∀ n, Sym I n → M.V n

def tails (M : Gr k I) : Submodule k (Arrays M) where
  carrier := {v | ∀ᶠ n in atTop, ∀ i t, v (n+1) (Sym.cons i t) = M.X n i (v n t)}
  zero_mem' := Eventually.of_forall fun n i t => (map_zero _).symm
  add_mem' := by
    intro v w hv hw
    exact (Eventually.and hv hw).mono fun n h i t => by
      simp only [Pi.add_apply, h.1 i t, h.2 i t, map_add]
  smul_mem' := by
    intro c v h
    exact Eventually.mono h fun n h i t => by
      simp only [Pi.smul_apply, h i t, map_smul]

def transient (M : Gr k I) : Submodule k (Arrays M) where
  carrier := {v | ∀ᶠ n in atTop, v n = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro v w hv hw
    exact (Eventually.and hv hw).mono fun n h => by simp [h.1, h.2]
  smul_mem' := by
    intro c v h
    exact Eventually.mono h fun n h => by simp [h]

/-- Global sections in the homogeneous coordinate description of Proj.
Take maps from tails of the polynomial ring modulo agreement on a tail. -/
def H0 (M : Gr k I) := (tails M).map (transient M).mkQ

variable (D : System k K I J)

section Incidence
variable {R : Type u} [CommRing R] [Algebra k R]

/-- Universal incidence equation with coefficients in the base ring. -/
def equation (c : J → R) (n : ℕ) := ∑ j, c j • (D.f n j).baseChange R

abbrev Piece (c : J → R) (n : ℕ) :=
  (R ⊗[k] D.B.V n) ⧸ LinearMap.range (equation D c n)

def step (c : J → R) (i : I) (n : ℕ) : Piece D c n →ₗ[R] Piece D c (n+1) :=
  Submodule.mapQ _ _ ((D.B.X n i).baseChange R) (by
    rintro _ ⟨v, rfl⟩
    refine ⟨(D.A.X n i).baseChange R v, ?_⟩
    simp only [equation, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => congrArg (c j • ·) ?_
    have h : D.f (n+1) j ∘ₗ D.A.X n i = D.B.X n i ∘ₗ D.f n j := by
      ext w : 1
      apply D.injB
      simp only [LinearMap.comp_apply, D.mult, D.coordA, D.coordB, smul_comm (D.s j) (D.x i)]
    have hR := congrArg (fun t => LinearMap.baseChange R t) h
    simp only [LinearMap.baseChange_comp] at hR
    exact LinearMap.congr_fun hR v)

def iterate {S : Type u} [CommRing S] {V : ℕ → Type u} [∀ n, AddCommGroup (V n)]
    [∀ n, Module S (V n)] (g : ∀ n, V n →ₗ[S] V (n+1)) (n m : ℕ) (h : n ≤ m) :
    V n →ₗ[S] V m :=
  Nat.leRec (motive := fun m _ => V n →ₗ[S] V m) LinearMap.id
    (fun {l} _ f => g l ∘ₗ f) h

/-- Sections on the standard affine open where coordinate i is invertible.
This is the degree zero part after homogeneous localization. -/
abbrev Chart (c : J → R) (i : I) :=
  Module.DirectLimit (Piece D c) (iterate (step D c i))

end Incidence

/-- Flatness over the parameter space, on all coordinate opens and
over every local base with given residue field. The domain condition
expresses geometric integrality at the field extension in question. -/
def IncidenceFlat : Prop :=
  ∀ (R L : Type u) [CommRing R] [Field L] [Algebra k R] [Algebra k L]
    [IsDomain (L ⊗[k] K)] (e : R →ₐ[k] L), Function.Surjective e → IsLocalHom e →
    ∀ c : J → R, (∃ j, c j = 1) → ∀ i : I, Module.Flat R (Chart D c i)

/-- Restriction to a member over any residue field. The same incidence
equation and localization maps describe both fibers and total space. -/
def fiber {L : Type u} [Field L] [Algebra k L] (c : J → L) : Gr L I where
  V := Piece D c
  X n i := step D c i n
  comm := by
    intro n i j v
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have h : D.B.X (n+1) i ∘ₗ D.B.X n j = D.B.X (n+1) j ∘ₗ D.B.X n i :=
      LinearMap.ext (D.B.comm n i j)
    have hL := congrArg (fun t => LinearMap.baseChange L t) h
    simp only [LinearMap.baseChange_comp] at hL
    exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun hL v)

def h0 {L : Type u} [Field L] [Algebra k L] (c : J → L) := finrank L (H0 (fiber D c))

/-- A single principal open over k containing the given point works
simultaneously over every residue field, in each normalized affine chart. -/
def Upper : Prop :=
  ∀ (j : J) (L : Type u) [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)]
    (c : J → L), c j = 1 →
    ∃ p : MvPolynomial J k, MvPolynomial.aeval c p ≠ 0 ∧
      ∀ (F : Type u) [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)]
        (d : J → F), d j = 1 → MvPolynomial.aeval d p ≠ 0 → h0 D d ≤ h0 D c

include fi in
theorem main : ∀ (P : Projective k K I J) (coherent : P.original.Coherent),
    (∀ (L : Type u) [Field L] [Algebra k L] [IsDomain (L ⊗[k] K)]
      (c : J → L), c ≠ 0 → FiniteDimensional L (H0 (fiber P.system c))) ∧
      Upper P.system ∧ IncidenceFlat P.system := by
  sorry

end
end OMA.S_mo_312562
