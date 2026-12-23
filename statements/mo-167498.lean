import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_167498

/-!
# Global Artin Reciprocity Law from Local Class Field Theory (mo-167498)

For a global function field `K = F_q(t)`, the global Artin map `psi_K : A_K^* -> Gal(K^ab / K)`
is defined as the product of the local Artin maps `psi_v : K_v^* -> G_v <= Gal(K^ab / K)`
over all places `v` of `K`. Global class field theory asserts:
  (1) `ker(psi_K) = K^*` (global reciprocity on the diagonal `K^*`, plus injectivity on `A_K^* / K^*`),
  (2) `Im(psi_K)` is dense in `Gal(K^ab / K)`.

This formalization characterizes what can and cannot be deduced from local class field theory alone:
  1. Existence and uniqueness of the global Artin homomorphism on the restricted product (idele group)
     from any almost-everywhere unramified family of local Artin homomorphisms.
  2. Density of `Im(psi_K)` in any profinite inverse system (and surjectivity onto each finite abelian
     quotient) is equivalent to the local decomposition images generating each finite level.
  3. Local-twist obstruction: global reciprocity `psi_K(K^*) = 1` cannot be deduced from local Artin
     data alone; twisting a single local map `psi_{v0}` by a nontrivial automorphism preserves every
     local kernel, ramification filtration, and unramified set while breaking `psi_K(K^*) = 1`.
  4. Explicit global function-field realization over any field `k`: polynomial irreducible factorization
     yields the global product formula `sum_p deg(p) v_p(f/g) + v_infty(f/g) = 0`, whereas twisting
     only the infinite-place map by `-1` evaluates to `2 != 0` on `t` (and `2 mod m != 0` for `m >= 3`).
  5. Exact kernel and density of the constant-field Artin embedding `Z -> Z_hat`: injective with dense
     but strictly proper image in the profinite completion `Z_hat`.
-/

/-- A subgroup of a commutative group, used to specify local unit groups `U_v <= K_v^*`. -/
structure UnitSubgroup (G : Type) [CommGroup G] where
  mem : G → Prop
  one_mem : mem 1
  mul_mem : ∀ {x y : G}, mem x → mem y → mem (x * y)
  inv_mem : ∀ {x : G}, mem x → mem x⁻¹

/-- The restricted product (idele group) `prod'_v (K_v, U_v)` over a set of places `V`. -/
structure Idele {V : Type} (K : V → Type) [∀ v, CommGroup (K v)]
    (U : ∀ v, UnitSubgroup (K v)) where
  val : ∀ v : V, K v
  fin_support : ∃ S : List V, ∀ v : V, v ∉ S → (U v).mem (val v)

/-- The identity idele `(1)_v`. -/
def ideleOne {V : Type} {K : V → Type} [∀ v, CommGroup (K v)]
    {U : ∀ v, UnitSubgroup (K v)} : Idele K U where
  val := fun _ => 1
  fin_support := ⟨[], fun v _ => (U v).one_mem⟩

/-- Componentwise multiplication of ideles. -/
def ideleMul {V : Type} {K : V → Type} [∀ v, CommGroup (K v)]
    {U : ∀ v, UnitSubgroup (K v)} (x y : Idele K U) : Idele K U where
  val := fun v => x.val v * y.val v
  fin_support := by
    rcases x.fin_support with ⟨Sx, hSx⟩
    rcases y.fin_support with ⟨Sy, hSy⟩
    refine ⟨Sx ++ Sy, fun v hv => ?_⟩
    have hx : v ∉ Sx := fun h => hv (List.mem_append_left Sy h)
    have hy : v ∉ Sy := fun h => hv (List.mem_append_right Sx h)
    exact (U v).mul_mem (hSx v hx) (hSy v hy)

/-- Componentwise inversion of an idele. -/
def ideleInv {V : Type} {K : V → Type} [∀ v, CommGroup (K v)]
    {U : ∀ v, UnitSubgroup (K v)} (x : Idele K U) : Idele K U where
  val := fun v => (x.val v)⁻¹
  fin_support := by
    rcases x.fin_support with ⟨Sx, hSx⟩
    exact ⟨Sx, fun v hv => (U v).inv_mem (hSx v hv)⟩

/-- Embedding of a single local component `K_v^*` into the idele group. -/
def embedLocal {V : Type} [DecidableEq V] {K : V → Type} [∀ v, CommGroup (K v)]
    {U : ∀ v, UnitSubgroup (K v)} (v₀ : V) (a : K v₀) : Idele K U where
  val := fun v => if h : v = v₀ then h ▸ a else 1
  fin_support := ⟨[v₀], fun v hv => by
    have hne : v ≠ v₀ := fun heq => hv (by simp [heq])
    simp [hne, (U v).one_mem]⟩

/-- Predicate for a multiplicative group homomorphism between commutative groups. -/
def IsGroupHom {G H : Type} [CommGroup G] [CommGroup H] (f : G → H) : Prop :=
  f 1 = 1 ∧ ∀ x y : G, f (x * y) = f x * f y

/-- Product of a list of elements in a commutative group. -/
def listProd {G : Type} [CommGroup G] : List G → G
  | [] => 1
  | a :: l => a * listProd l

/-- A family of local Artin maps is unramified almost everywhere if it vanishes on `U_v`
outside finitely many places. -/
def IsUnramifiedAE {V : Type} {K : V → Type} [∀ v, CommGroup (K v)]
    (U : ∀ v, UnitSubgroup (K v)) {G : Type} [CommGroup G]
    (ψ : ∀ v : V, K v → G) : Prop :=
  ∃ S : List V, ∀ v : V, v ∉ S → ∀ u : K v, (U v).mem u → ψ v u = 1

/-- Predicate that a group element is a finite product of elements in the union of local images. -/
def InGeneratedByLocalImages {V : Type} {K : V → Type} [∀ v, CommGroup (K v)]
    {G : Type} [CommGroup G] (ψ : ∀ v : V, K v → G) (g : G) : Prop :=
  ∃ l : List (Sigma K), listProd (l.map (fun p => ψ p.1 p.2)) = g

/-- An inverse system of commutative groups modeling finite abelian Galois quotients. -/
structure ProfiniteSystem (I : Type) where
  G : I → Type
  instG : ∀ i : I, CommGroup (G i)
  le : I → I → Prop
  proj : ∀ {i j : I}, le i j → G j → G i
  proj_hom : ∀ {i j : I} (h : le i j),
    @IsGroupHom (G j) (G i) (instG j) (instG i) (proj h)

/-- Elements of the inverse limit `lim_i G_i`. -/
structure ProfiniteLim {I : Type} (sys : ProfiniteSystem I) where
  val : ∀ i : I, sys.G i
  compat : ∀ {i j : I} (h : sys.le i j), sys.proj h (val j) = val i

/-- Density of a subset of the inverse limit with respect to the basic clopen level cylinders. -/
def IsDenseInProfinite {I : Type} {sys : ProfiniteSystem I}
    (S : ProfiniteLim sys → Prop) : Prop :=
  ∀ (g : ProfiniteLim sys) (i : I), ∃ h : ProfiniteLim sys, S h ∧ h.val i = g.val i

/-- Univariate polynomials over a field `k` as little-endian coefficient lists. -/
abbrev Poly (k : Type) := List k

/-- Remove trailing zeros from a coefficient list. -/
def polyTrim {k : Type} [Field k] [DecidableEq k] : Poly k → Poly k
  | [] => []
  | a :: l =>
    let l' := polyTrim l
    if l' = [] ∧ a = 0 then [] else a :: l'

/-- Scalar multiplication on polynomials. -/
def polyScale {k : Type} [Field k] (c : k) : Poly k → Poly k
  | [] => []
  | a :: l => (c * a) :: polyScale c l

/-- Addition of polynomials. -/
def polyAdd {k : Type} [Field k] : Poly k → Poly k → Poly k
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Multiplication of polynomials. -/
def polyMul {k : Type} [Field k] : Poly k → Poly k → Poly k
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

/-- Product of a list of polynomials. -/
def polyProd {k : Type} [Field k] : List (Poly k) → Poly k
  | [] => [1]
  | p :: ps => polyMul p (polyProd ps)

/-- Degree of a polynomial (`0` for constants and the zero polynomial). -/
def polyDeg {k : Type} [Field k] [DecidableEq k] (p : Poly k) : Nat :=
  (polyTrim p).length - 1

/-- Leading coefficient of a polynomial (`0` for the zero polynomial). -/
def polyLead {k : Type} [Field k] [DecidableEq k] (p : Poly k) : k :=
  match (polyTrim p).reverse with
  | [] => 0
  | a :: _ => a

/-- Predicate for a monic polynomial. -/
def polyIsMonic {k : Type} [Field k] [DecidableEq k] (p : Poly k) : Prop :=
  polyTrim p ≠ [] ∧ polyLead p = 1

/-- Predicate for an irreducible polynomial over a field `k`. -/
def polyIsIrred {k : Type} [Field k] [DecidableEq k] (p : Poly k) : Prop :=
  1 ≤ polyDeg p ∧
    ∀ a b : Poly k, polyTrim (polyMul a b) = polyTrim p →
      polyDeg a = 0 ∨ polyDeg b = 0

/-- Sum of a list of natural numbers. -/
def natListSum : List Nat → Nat
  | [] => 0
  | a :: l => a + natListSum l

/-- The profinite completion `Z_hat` as compatible residue families modulo every `m > 0`. -/
structure ZHat where
  val : ∀ m : Nat, 0 < m → Nat
  lt_mod : ∀ m (hm : 0 < m), val m hm < m
  compat : ∀ d m (hd : 0 < d) (hm : 0 < m), d ∣ m → val m hm % d = val d hd

/-- Addition on `Z_hat`. -/
def zHatAdd (x y : ZHat) : ZHat where
  val := fun m hm => (x.val m hm + y.val m hm) % m
  lt_mod := fun m hm => Nat.mod_lt _ hm
  compat := fun d m hd hm hdm => by
    have h1 : (x.val m hm + y.val m hm) % m % d = (x.val m hm + y.val m hm) % d :=
      Nat.mod_mod_of_dvd _ hdm
    rw [h1, Nat.add_mod, x.compat d m hd hm hdm, y.compat d m hd hm hdm]

/-- Canonical embedding `Z -> Z_hat`. -/
def zToZHat (n : Int) : ZHat where
  val := fun m _ => (n % (m : Int)).toNat
  lt_mod := fun m hm => by
    have hm' : (0 : Int) < (m : Int) := by omega
    have hnn : 0 ≤ n % (m : Int) := Int.emod_nonneg n (Int.ne_of_gt hm')
    have hlt : n % (m : Int) < (m : Int) := Int.emod_lt_of_pos n hm'
    omega
  compat := fun d m hd hm hdm => by
    rcases hdm with ⟨k, rfl⟩
    have hd' : (0 : Int) < (d : Int) := by omega
    have hm' : (0 : Int) < ((d * k : Nat) : Int) := by omega
    have hnn1 : 0 ≤ n % ((d * k : Nat) : Int) := Int.emod_nonneg n (Int.ne_of_gt hm')
    have hnn2 : 0 ≤ n % (d : Int) := Int.emod_nonneg n (Int.ne_of_gt hd')
    have hdiv : (d : Int) ∣ ((d * k : Nat) : Int) := ⟨(k : Int), by simp⟩
    have heq : (n % ((d * k : Nat) : Int)) % (d : Int) = n % (d : Int) :=
      Int.emod_emod_of_dvd n hdiv
    have hnat1 : ((n % ((d * k : Nat) : Int)).toNat : Int) = n % ((d * k : Nat) : Int) :=
      Int.toNat_of_nonneg hnn1
    have hnat2 : ((n % (d : Int)).toNat : Int) = n % (d : Int) :=
      Int.toNat_of_nonneg hnn2
    have hcast : (((n % ((d * k : Nat) : Int)).toNat % d : Nat) : Int) = ((n % (d : Int)).toNat : Int) := by
      rw [Int.natCast_emod, hnat1, heq, hnat2]
    exact Int.ofNat.inj hcast

/-- Main theorem for mo-167498: Global Artin Reciprocity from Local Class Field Theory. -/
theorem main :
    -- Part 1: Existence and uniqueness of the global Artin homomorphism on the idele group
    (∀ (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
       (U : ∀ v, UnitSubgroup (K v)) (G : Type) [CommGroup G]
       (ψ : ∀ v : V, K v → G),
       (∀ v, IsGroupHom (ψ v)) → IsUnramifiedAE U ψ →
       ∃ ψK : Idele K U → G,
         (ψK ideleOne = 1 ∧
          (∀ x y : Idele K U, ψK (ideleMul x y) = ψK x * ψK y) ∧
          (∀ x : Idele K U, ψK (ideleInv x) = (ψK x)⁻¹) ∧
          (∀ (v : V) (a : K v), ψK (embedLocal v a) = ψ v a) ∧
          (∀ (S : List V) (x : Idele K U),
             S.Nodup →
             (∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) →
             ψK x = listProd (S.map (fun v => ψ v (x.val v))))) ∧
         ∀ ψK' : Idele K U → G,
           (ψK' ideleOne = 1 ∧
            (∀ x y : Idele K U, ψK' (ideleMul x y) = ψK' x * ψK' y) ∧
            (∀ (v : V) (a : K v), ψK' (embedLocal v a) = ψ v a) ∧
            (∀ x : Idele K U, (∀ v, (U v).mem (x.val v) → ψ v (x.val v) = 1) →
              (∀ v, (U v).mem (x.val v)) → ψK' x = 1)) →
           ∀ x : Idele K U, ψK' x = ψK x) ∧
    -- Part 2: Density of Im(psi_K) in any profinite inverse system reduces to local generation
    (∀ (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
       (U : ∀ v, UnitSubgroup (K v)) (I : Type) (sys : ProfiniteSystem I)
       (ψ : ∀ (i : I) (v : V), K v → sys.G i),
       (∀ i v, @IsGroupHom (K v) (sys.G i) _ (sys.instG i) (ψ i v)) →
       (∀ i, @IsUnramifiedAE V K _ U (sys.G i) (sys.instG i) (ψ i)) →
       (∀ {i j : I} (h : sys.le i j) (v : V) (a : K v), sys.proj h (ψ j v a) = ψ i v a) →
       (∀ (i : I) (g : sys.G i), ∃ lim : ProfiniteLim sys, lim.val i = g) →
       ∃ ψ_ab : Idele K U → ProfiniteLim sys,
         (∀ i v a, (ψ_ab (embedLocal v a)).val i = ψ i v a) ∧
         (IsDenseInProfinite (fun g => ∃ x : Idele K U, ψ_ab x = g) ↔
          ∀ (i : I) (g : sys.G i),
            @InGeneratedByLocalImages V K _ (sys.G i) (sys.instG i) (ψ i) g)) ∧
    -- Part 3: Local-twist obstruction — local Artin data alone cannot force global reciprocity
    (∀ (V : Type) [DecidableEq V] (K : V → Type) [∀ v, CommGroup (K v)]
       (U : ∀ v, UnitSubgroup (K v)) (G : Type) [CommGroup G]
       (K_glob : Type) (diag : K_glob → Idele K U)
       (ψ : ∀ v : V, K v → G) (ψK : Idele K U → G),
       (∀ v, IsGroupHom (ψ v)) → IsUnramifiedAE U ψ →
       (ψK ideleOne = 1 ∧
        (∀ x y : Idele K U, ψK (ideleMul x y) = ψK x * ψK y) ∧
        (∀ (v : V) (a : K v), ψK (embedLocal v a) = ψ v a) ∧
        (∀ (S : List V) (x : Idele K U),
           S.Nodup →
           (∀ v, v ∉ S → (U v).mem (x.val v) ∧ ∀ u, (U v).mem u → ψ v u = 1) →
           ψK x = listProd (S.map (fun v => ψ v (x.val v))))) →
       (∀ x : K_glob, ψK (diag x) = 1) →
       ∀ (v₀ : V) (α α_inv : G → G) (x₀ : K_glob),
         IsGroupHom α → IsGroupHom α_inv →
         (∀ g : G, α_inv (α g) = g) → (∀ g : G, α (α_inv g) = g) →
         α (ψ v₀ ((diag x₀).val v₀)) ≠ ψ v₀ ((diag x₀).val v₀) →
         ∃ (ψ' : ∀ v : V, K v → G) (ψK' : Idele K U → G),
           (∀ v, IsGroupHom (ψ' v)) ∧
           IsUnramifiedAE U ψ' ∧
           (∀ v (a : K v), ψ' v a = 1 ↔ ψ v a = 1) ∧
           (∀ v, (∀ u, (U v).mem u → ψ' v u = 1) ↔ (∀ u, (U v).mem u → ψ v u = 1)) ∧
           (∀ (v : V) (a : K v), ψK' (embedLocal v a) = ψ' v a) ∧
           (∀ x y : Idele K U, ψK' (ideleMul x y) = ψK' x * ψK' y) ∧
           ψK' (diag x₀) ≠ 1) ∧
    -- Part 4: Function-field k(t) product formula and explicit infinite-place twist witness
    (∀ (k : Type) [Field k] [DecidableEq k],
       (∀ f : Poly k, polyTrim f ≠ [] →
          ∃ (c : k) (ps : List (Poly k)),
            c ≠ 0 ∧ (∀ p ∈ ps, polyIsMonic p ∧ polyIsIrred p) ∧
            polyTrim f = polyTrim (polyScale c (polyProd ps)) ∧
            natListSum (ps.map polyDeg) = polyDeg f) ∧
       (∀ (f g : Poly k) (cf cg : k) (psf psg : List (Poly k)),
          cf ≠ 0 → cg ≠ 0 →
          (∀ p ∈ psf, polyIsMonic p ∧ polyIsIrred p) →
          (∀ q ∈ psg, polyIsMonic q ∧ polyIsIrred q) →
          polyTrim f = polyTrim (polyScale cf (polyProd psf)) →
          polyTrim g = polyTrim (polyScale cg (polyProd psg)) →
          ((natListSum (psf.map polyDeg) : Int) - (natListSum (psg.map polyDeg) : Int)) +
            ((polyDeg g : Int) - (polyDeg f : Int)) = 0) ∧
       (polyIsMonic ([0, 1] : Poly k) ∧ polyIsIrred ([0, 1] : Poly k) ∧
        polyDeg ([0, 1] : Poly k) = 1 ∧
        ((polyDeg ([0, 1] : Poly k) : Int) - ((polyDeg ([1] : Poly k) : Int) - (polyDeg ([0, 1] : Poly k) : Int)) = 2) ∧
        ∀ m : Nat, 3 ≤ m → 2 % m ≠ 0)) ∧
    -- Part 5: Constant-field profinite Artin map Z -> Z_hat: injective, dense, not surjective
    ((∀ a b : Int, zToZHat (a + b) = zHatAdd (zToZHat a) (zToZHat b)) ∧
     (∀ a b : Int, zToZHat a = zToZHat b → a = b) ∧
     (∀ (x : ZHat) (m : Nat) (hm : 0 < m), ∃ n : Int, (zToZHat n).val m hm = x.val m hm) ∧
     (∃ ω : ZHat, ∀ n : Int, zToZHat n ≠ ω)) := by
  sorry

end OMA.S_mo_167498
