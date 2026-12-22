import Mathlib.Init

namespace OMA.S_mo_211221

/-- Constructive discrete field structure for first-principles linear and symplectic algebra. -/
structure FieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : ∀ a : Carrier, a ≠ zero → Carrier
  decEq : DecidableEq Carrier
  one_ne_zero : one ≠ zero
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a (ha : a ≠ zero), mul a (inv a ha) = one

/-- Coordinate vector space F^n. -/
abbrev Vec (F : FieldData) (n : Nat) : Type := Fin n → F.Carrier

/-- Finite sum over Fin n in F. -/
def finSum (F : FieldData) : ∀ {n : Nat}, (Fin n → F.Carrier) → F.Carrier
  | 0, _ => F.zero
  | _ + 1, f => F.add (finSum F (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

/-- Vector zero, addition, and scalar multiplication on F^n. -/
def vecZero (F : FieldData) (n : Nat) : Vec F n := fun _ => F.zero
def vecAdd (F : FieldData) {n : Nat} (u v : Vec F n) : Vec F n := fun i => F.add (u i) (v i)
def vecSmul (F : FieldData) {n : Nat} (c : F.Carrier) (u : Vec F n) : Vec F n := fun i => F.mul c (u i)

/-- Standard pairing / dot product on F^n. -/
def vecDot (F : FieldData) {n : Nat} (u v : Vec F n) : F.Carrier :=
  finSum F (fun i => F.mul (u i) (v i))

/-- Linear subspace of F^n. -/
structure Subspace (F : FieldData) (n : Nat) where
  mem : Vec F n → Prop
  zero_mem : mem (vecZero F n)
  add_mem : ∀ u v, mem u → mem v → mem (vecAdd F u v)
  smul_mem : ∀ c u, mem u → mem (vecSmul F c u)

/-- Linear combination of a family of k vectors in F^n. -/
def linComb (F : FieldData) {n k : Nat} (B : Fin k → Vec F n) (c : Vec F k) : Vec F n :=
  fun j => finSum F (fun i => F.mul (c i) (B i j))

/-- A subspace W of F^n has dimension k iff it admits a k-element basis (linearly independent spanning family). -/
def HasDim (F : FieldData) {n : Nat} (W : Subspace F n) (k : Nat) : Prop :=
  ∃ B : Fin k → Vec F n,
    (∀ i, W.mem (B i)) ∧
    (∀ c : Vec F k, linComb F B c = vecZero F n → c = vecZero F k) ∧
    (∀ w, W.mem w → ∃ c : Vec F k, linComb F B c = w)

/-- Linear map F^m → F^n. -/
structure LinMap (F : FieldData) (m n : Nat) where
  fn : Vec F m → Vec F n
  map_add : ∀ u v, fn (vecAdd F u v) = vecAdd F (fn u) (fn v)
  map_smul : ∀ c u, fn (vecSmul F c u) = vecSmul F c (fn u)

/-- Kernel of a linear map as a subspace. -/
def kerSubspace (F : FieldData) {m n : Nat} (L : LinMap F m n) : Subspace F m where
  mem v := L.fn v = vecZero F n
  zero_mem := by
    have h0 := L.map_smul F.zero (vecZero F m)
    have hz : vecSmul F F.zero (vecZero F m) = vecZero F m := by
      funext i
      show F.mul F.zero F.zero = F.zero
      have h1 := F.mul_add F.zero F.zero F.zero
      rw [F.zero_add] at h1
      have h2 := congrArg (fun x => F.add x (F.neg (F.mul F.zero F.zero))) h1
      rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm, F.zero_add] at h2
      exact h2.symm
    rw [hz] at h0
    funext i
    have hi := congrFun h0 i
    show L.fn (vecZero F m) i = F.zero
    rw [hi]
    show F.mul F.zero (L.fn (vecZero F m) i) = F.zero
    have h1 := F.mul_add F.zero F.zero (L.fn (vecZero F m) i)
    have h1' := F.mul_add F.zero F.zero F.zero
    rw [F.zero_add] at h1 h1'
    have hz0 : F.mul F.zero F.zero = F.zero := by
      have h2 := congrArg (fun x => F.add x (F.neg (F.mul F.zero F.zero))) h1'
      rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm, F.zero_add] at h2
      exact h2.symm
    have ha : F.add (F.mul F.zero (L.fn (vecZero F m) i)) (F.mul F.zero (L.fn (vecZero F m) i)) =
        F.mul F.zero (L.fn (vecZero F m) i) := by
      have h3 := F.mul_add (L.fn (vecZero F m) i) F.zero F.zero
      rw [F.zero_add] at h3
      rw [F.mul_comm F.zero _]
      exact h3.symm
    have h4 := congrArg (fun x => F.add x (F.neg (F.mul F.zero (L.fn (vecZero F m) i)))) ha
    rw [F.add_assoc, F.add_neg, F.add_comm, F.zero_add] at h4
    exact h4
  add_mem u v hu hv := by
    rw [L.map_add, hu, hv]
    funext i; exact F.zero_add F.zero
  smul_mem c u hu := by
    rw [L.map_smul, hu]
    funext i
    show F.mul c F.zero = F.zero
    have h1 := F.mul_add c F.zero F.zero
    rw [F.zero_add] at h1
    have h2 := congrArg (fun x => F.add x (F.neg (F.mul c F.zero))) h1
    rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm, F.zero_add] at h2
    exact h2.symm

/-- Image of a linear map as a subspace. -/
def imSubspace (F : FieldData) {m n : Nat} (L : LinMap F m n) : Subspace F n where
  mem w := ∃ v, L.fn v = w
  zero_mem := ⟨vecZero F m, (kerSubspace F L).zero_mem⟩
  add_mem _ _ := fun ⟨v1, h1⟩ ⟨v2, h2⟩ => ⟨vecAdd F v1 v2, by rw [L.map_add, h1, h2]⟩
  smul_mem c _ := fun ⟨v, hv⟩ => ⟨vecSmul F c v, by rw [L.map_smul, hv]⟩

/-- Symplectic vector space (F^n, omega): skew-symmetric, bilinear, nondegenerate 2-form. -/
structure SymplecticSpace (F : FieldData) (n : Nat) where
  omega : Vec F n → Vec F n → F.Carrier
  add_left : ∀ u v w, omega (vecAdd F u v) w = F.add (omega u w) (omega v w)
  smul_left : ∀ c u w, omega (vecSmul F c u) w = F.mul c (omega u w)
  skew : ∀ u v, omega u v = F.neg (omega v u)
  nondeg : ∀ u, (∀ v, omega u v = F.zero) → u = vecZero F n

/-- Symplectic orthogonal complement W^perp. -/
def sympOrth (F : FieldData) {n : Nat} (S : SymplecticSpace F n) (W : Subspace F n) : Subspace F n where
  mem v := ∀ w, W.mem w → S.omega w v = F.zero
  zero_mem w _ := by
    rw [S.skew]
    have h0 := S.smul_left F.zero (vecZero F n) w
    have hz : vecSmul F F.zero (vecZero F n) = vecZero F n := by
      funext i
      show F.mul F.zero F.zero = F.zero
      have h1 := F.mul_add F.zero F.zero F.zero
      rw [F.zero_add] at h1
      have h2 := congrArg (fun x => F.add x (F.neg (F.mul F.zero F.zero))) h1
      rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm, F.zero_add] at h2
      exact h2.symm
    rw [hz] at h0
    have hmul0 : ∀ x, F.mul F.zero x = F.zero := fun x => by
      have h1 := F.mul_add x F.zero F.zero
      rw [F.zero_add] at h1
      have h2 := congrArg (fun y => F.add y (F.neg (F.mul x F.zero))) h1
      rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm, F.zero_add] at h2
      rw [F.mul_comm]; exact h2.symm
    rw [hmul0] at h0
    rw [h0]
    have hn0 := F.add_neg F.zero
    rw [F.zero_add] at hn0
    exact hn0
  add_mem u v hu hv w hw := by
    rw [S.skew, S.add_left, S.skew u w, S.skew v w, hu w hw, hv w hw]
    have hn0 : F.neg F.zero = F.zero := by have h := F.add_neg F.zero; rw [F.zero_add] at h; exact h
    rw [hn0, F.zero_add, hn0]
  smul_mem c u hu w hw := by
    rw [S.skew, S.smul_left, S.skew u w, hu w hw]
    have hn0 : F.neg F.zero = F.zero := by have h := F.add_neg F.zero; rw [F.zero_add] at h; exact h
    have hm0 : F.mul c F.zero = F.zero := by
      have h1 := F.mul_add c F.zero F.zero
      rw [F.zero_add] at h1
      have h2 := congrArg (fun y => F.add y (F.neg (F.mul c F.zero))) h1
      rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm, F.zero_add] at h2
      exact h2.symm
    rw [hn0, hm0, hn0]

/-- Subspace inclusion W1 <= W2. -/
def SubspaceLe {F : FieldData} {n : Nat} (W1 W2 : Subspace F n) : Prop :=
  ∀ v, W1.mem v → W2.mem v

/-- Isotropic, coisotropic, and Lagrangian predicates in a symplectic space. -/
def IsIsotropic {F : FieldData} {n : Nat} (S : SymplecticSpace F n) (W : Subspace F n) : Prop :=
  SubspaceLe W (sympOrth F S W)

def IsCoisotropic {F : FieldData} {n : Nat} (S : SymplecticSpace F n) (W : Subspace F n) : Prop :=
  SubspaceLe (sympOrth F S W) W

def IsLagrangian {F : FieldData} {n : Nat} (S : SymplecticSpace F n) (W : Subspace F n) : Prop :=
  IsIsotropic S W ∧ IsCoisotropic S W

/-- Pullback of a subspace L0 in F^r along a linear map pi : F^n → F^r restricted to W <= F^n. -/
def pullbackSubspace (F : FieldData) {n r : Nat} (W : Subspace F n) (pi : LinMap F n r)
    (L0 : Subspace F r) : Subspace F n where
  mem v := W.mem v ∧ L0.mem (pi.fn v)
  zero_mem := ⟨W.zero_mem, by rw [(kerSubspace F pi).zero_mem]; exact L0.zero_mem⟩
  add_mem u v hu hv := ⟨W.add_mem u v hu.1 hv.1, by rw [pi.map_add]; exact L0.add_mem _ _ hu.2 hv.2⟩
  smul_mem c u hu := ⟨W.smul_mem c u hu.1, by rw [pi.map_smul]; exact L0.smul_mem c _ hu.2⟩

/-- A presymplectic reduction map from a coisotropic subspace W <= (F^n, S) onto a symplectic space (F^r, S_U):
    pi maps W onto F^r, its kernel on W is W^perp, and it intertwines the symplectic forms on W. -/
structure PresympReduction (F : FieldData) {n r : Nat}
    (S : SymplecticSpace F n) (W : Subspace F n) (SU : SymplecticSpace F r) where
  pi : LinMap F n r
  coiso : IsCoisotropic S W
  surj : ∀ u : Vec F r, ∃ w, W.mem w ∧ pi.fn w = u
  ker_eq_orth : ∀ w, W.mem w → (pi.fn w = vecZero F r ↔ (sympOrth F S W).mem w)
  preserves_omega : ∀ w1 w2, W.mem w1 → W.mem w2 → SU.omega (pi.fn w1) (pi.fn w2) = S.omega w1 w2

/-- Finite-dimensional Lie algebra on F^d. -/
structure LieAlg (F : FieldData) (d : Nat) where
  bracket : Vec F d → Vec F d → Vec F d
  add_left : ∀ x y z, bracket (vecAdd F x y) z = vecAdd F (bracket x z) (bracket y z)
  smul_left : ∀ c x z, bracket (vecSmul F c x) z = vecSmul F c (bracket x z)
  skew : ∀ x y, bracket x y = vecSmul F (F.neg F.one) (bracket y x)
  jacobi : ∀ x y z,
    vecAdd F (vecAdd F (bracket x (bracket y z)) (bracket y (bracket z x)))
      (bracket z (bracket x y)) = vecZero F d

/-- Infinitesimal coadjoint action ad^*_xi(mu) in g* = F^d, defined by <ad^*_xi(mu), eta> = <mu, [eta, xi]>. -/
def coadjVec (F : FieldData) {d : Nat} (g : LieAlg F d) (xi mu : Vec F d) : Vec F d :=
  fun i => vecDot F mu (g.bracket (fun j => if j = i then F.one else F.zero) xi)

/-- Infinitesimal Hamiltonian action of a Lie algebra g on a symplectic space (F^n, S) at momentum mu in g*. -/
structure InfHamiltonianAction (F : FieldData) {d n : Nat}
    (g : LieAlg F d) (S : SymplecticSpace F n) (mu : Vec F d) where
  act : LinMap F d n
  dPhi : LinMap F n d
  moment_eq : ∀ xi v, vecDot F (dPhi.fn v) xi = S.omega (act.fn xi) v
  equivariant : ∀ xi, dPhi.fn (act.fn xi) = coadjVec F g xi mu

/-- Inductive chain of coisotropic presymplectic reductions modeling a multiplicity-free chain
    {1} = G_l subset ... subset G_1 = G from a symplectic space down to the trivial 0-dimensional point {0}. -/
inductive MFReductionChain (F : FieldData) : (n : Nat) → SymplecticSpace F n → Type
  | base (S0 : SymplecticSpace F 0) : MFReductionChain F 0 S0
  | step {n r : Nat} {S : SymplecticSpace F n} {SU : SymplecticSpace F r}
      (W : Subspace F n) (k : Nat) (hk : HasDim F W k)
      (red : PresympReduction F S W SU)
      (tail : MFReductionChain F r SU) : MFReductionChain F n S

/-- Total number of independent first integrals contributed by all levels of a multiplicity-free reduction chain:
    sum of (dim V_i - dim W_i) across all steps. -/
def chainIntegralCount {F : FieldData} : ∀ {n : Nat} {S : SymplecticSpace F n}, MFReductionChain F n S → Nat
  | _, _, .base _ => 0
  | n, _, .step _ k _ _ tail => (n - k) + chainIntegralCount tail

/-- Iterated pullback of the trivial Lagrangian subspace {0} from the terminal 0-dimensional space
    along a multiplicity-free reduction chain. -/
def chainPullbackLagrangian (F : FieldData) :
    ∀ {n : Nat} {S : SymplecticSpace F n}, MFReductionChain F n S → Subspace F n
  | _, _, .base _ =>
      { mem := fun _ => True
        zero_mem := trivial
        add_mem := fun _ _ _ _ => trivial
        smul_mem := fun _ _ _ => trivial }
  | _, _, .step W _ _ red tail =>
      pullbackSubspace F W red.pi (chainPullbackLagrangian F tail)

/-- Commutative associative Poisson algebra over F. -/
structure PoissonAlg (F : FieldData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : F.Carrier → Carrier → Carrier
  br : Carrier → Carrier → Carrier
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  br_add_left : ∀ a b c, br (add a b) c = add (br a c) (br b c)
  br_smul_left : ∀ c a b, br (smul c a) b = smul c (br a b)
  br_skew : ∀ a b, br a b = neg (br b a)
  br_jacobi : ∀ a b c, add (add (br a (br b c)) (br b (br c a))) (br c (br a b)) = zero
  br_leibniz : ∀ a b c, br a (mul b c) = add (mul (br a b) c) (mul b (br a c))

/-- Poisson algebra homomorphism. -/
structure PoissonHom (F : FieldData) (P Q : PoissonAlg F) where
  fn : P.Carrier → Q.Carrier
  map_zero : fn P.zero = Q.zero
  map_one : fn P.one = Q.one
  map_add : ∀ a b, fn (P.add a b) = Q.add (fn a) (fn b)
  map_mul : ∀ a b, fn (P.mul a b) = Q.mul (fn a) (fn b)
  map_br : ∀ a b, fn (P.br a b) = Q.br (fn a) (fn b)

/-- A Poisson-commutative (abelian) predicate on a subset of a Poisson algebra. -/
def IsPoissonComm {F : FieldData} (P : PoissonAlg F) (S : P.Carrier → Prop) : Prop :=
  ∀ a b, S a → S b → P.br a b = P.zero

/-- A Casimir (central) element of a Poisson algebra: Poisson-commutes with every element. -/
def IsCasimir {F : FieldData} (P : PoissonAlg F) (a : P.Carrier) : Prop :=
  ∀ b, P.br a b = P.zero

/-- Thimm collective tower of Poisson algebras P_0 -> P_1 -> ... -> P_m -> P_N
    modeling pullbacks along moment maps N -> g_1* -> g_2* -> ... -> g_l*
    with Poisson-commutative multiplicity-free invariant families at each level. -/
structure ThimmPoissonTower (F : FieldData) (L : Nat) where
  P : Fin (L + 1) → PoissonAlg F
  proj : ∀ (i j : Fin (L + 1)), i.val ≤ j.val → PoissonHom F (P j) (P i)
  proj_refl : ∀ (i : Fin (L + 1)) (x : (P i).Carrier), (proj i i (Nat.le_refl _)).fn x = x
  proj_comp : ∀ (i j k : Fin (L + 1)) (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val) (x : (P k).Carrier),
    (proj i k (Nat.le_trans hij hjk)).fn x = (proj i j hij).fn ((proj j k hjk).fn x)
  inv : ∀ (i : Fin (L + 1)), (P i).Carrier → Prop
  inv_casimir : ∀ (i : Fin (L + 1)) (x : (P i).Carrier), inv i x → IsCasimir (P i) x

/-- The collective family in P_0 generated by pulling back invariants from all levels of a Thimm tower. -/
def ThimmCollectiveFamily {F : FieldData} {L : Nat} (T : ThimmPoissonTower F L) : (T.P ⟨0, Nat.zero_lt_succ L⟩).Carrier → Prop :=
  fun f => ∃ (i : Fin (L + 1)) (x : (T.P i).Carrier), T.inv i x ∧ (T.proj ⟨0, Nat.zero_lt_succ L⟩ i (Nat.zero_le _)).fn x = f

/-- Main theorem for mo-211221 (Guillemin–Sternberg / Thimm collective complete integrability):
    (1) Symplectic rank-nullity: for any symplectic space (F^n, omega) and k-dimensional subspace W,
        W^perp has dimension n - k, (W^perp)^perp = W, and W is Lagrangian iff W is isotropic with 2k = n.
    (2) Infinitesimal Hamiltonian duality (Guillemin–Sternberg): for any infinitesimal Hamiltonian action
        of a Lie algebra g on (F^n, omega) at mu in g*, ker(dPhi) = (im(act))^perp; the G-invariant
        differentials Poisson-commute (ker(dPhi) is isotropic) iff the G-orbit tangent space im(act) is
        coisotropic; and omega(act xi, act eta) = <mu, [xi, eta]>.
    (3) Lagrangian pullback lemma: for any coisotropic presymplectic reduction W -> (F^r, SU) of a
        k-dimensional coisotropic subspace W <= (F^n, S), we have r = 2k - n, and pulling back any
        Lagrangian subspace L0 of (F^r, SU) yields a Lagrangian subspace L of (F^n, S) with 2 * dim L = n
        and dim L = (n - k) + dim L0.
    (4) Inductive Thimm chain theorem: for any multiplicity-free reduction chain from (F^n, S) down to
        {0}, the iterated pullback of the trivial Lagrangian subspace on {0} is a Lagrangian subspace
        of (F^n, S) whose dimension equals chainIntegralCount (the sum of dim V_i - dim W_i across all
        levels), so 2 * chainIntegralCount = n (exact half-dimension of independent first integrals).
    (5) Thimm collective Poisson-commutativity: in any Thimm Poisson tower, the collective family pulled
        back from all levels is mutually Poisson-commutative in P_0.
    (6) Concrete realizations over a discrete field:
        (a) Positive 2-step multiplicity-free realization modeling so(2) subset so(3) acting on T*S^2
            (dim 4 -> dim 2 -> dim 0) with chainIntegralCount = 1 + 1 = 2 = 4/2;
        (b) Necessity counterexample: a genuine Hamiltonian so(3)-action on a 6-dimensional symplectic space
            (modeling T*SO(3)) whose orbit tangent space is NOT coisotropic, showing why the
            multiplicity-free hypothesis cannot be dropped. -/
theorem main :
    -- (1) Symplectic rank-nullity, double orthogonal, and Lagrangian dimension characterization
    (∀ (F : FieldData) (n k : Nat) (S : SymplecticSpace F n) (W : Subspace F n),
      HasDim F W k →
      HasDim F (sympOrth F S W) (n - k) ∧
      (∀ v, (sympOrth F S (sympOrth F S W)).mem v ↔ W.mem v) ∧
      (IsLagrangian S W ↔ IsIsotropic S W ∧ 2 * k = n)) ∧
    -- (2) Infinitesimal Hamiltonian duality and multiplicity-free = coisotropic criterion
    (∀ (F : FieldData) (d n : Nat) (g : LieAlg F d) (S : SymplecticSpace F n) (mu : Vec F d)
      (H : InfHamiltonianAction F g S mu),
      (∀ v, (kerSubspace F H.dPhi).mem v ↔ (sympOrth F S (imSubspace F H.act)).mem v) ∧
      (IsIsotropic S (kerSubspace F H.dPhi) ↔ IsCoisotropic S (imSubspace F H.act)) ∧
      (∀ xi eta, S.omega (H.act.fn xi) (H.act.fn eta) = vecDot F mu (g.bracket xi eta))) ∧
    -- (3) Lagrangian pullback lemma and exact dimension decomposition
    (∀ (F : FieldData) (n r k m : Nat) (S : SymplecticSpace F n) (SU : SymplecticSpace F r)
      (W : Subspace F n) (red : PresympReduction F S W SU) (L0 : Subspace F r),
      HasDim F W k →
      IsLagrangian SU L0 →
      HasDim F L0 m →
      r + 2 * (n - k) = n ∧
      IsLagrangian S (pullbackSubspace F W red.pi L0) ∧
      HasDim F (pullbackSubspace F W red.pi L0) ((n - k) + m) ∧
      2 * ((n - k) + m) = n) ∧
    -- (4) Inductive Thimm chain theorem: iterated pullback from {0} is Lagrangian with half-dim integral count
    (∀ (F : FieldData) (n : Nat) (S : SymplecticSpace F n) (ch : MFReductionChain F n S),
      IsLagrangian S (chainPullbackLagrangian F ch) ∧
      HasDim F (chainPullbackLagrangian F ch) (chainIntegralCount ch) ∧
      2 * chainIntegralCount ch = n) ∧
    -- (5) Thimm collective Poisson-commutativity across all levels of a Poisson tower
    (∀ (F : FieldData) (L : Nat) (T : ThimmPoissonTower F L),
      IsPoissonComm (T.P ⟨0, Nat.zero_lt_succ L⟩) (ThimmCollectiveFamily T)) ∧
    -- (6a) Positive 2-step multiplicity-free realization (so(2) subset so(3) on 4-dim symplectic space)
    (∃ (F : FieldData) (S4 : SymplecticSpace F 4) (ch : MFReductionChain F 4 S4),
      chainIntegralCount ch = 2 ∧
      IsLagrangian S4 (chainPullbackLagrangian F ch) ∧
      HasDim F (chainPullbackLagrangian F ch) 2) ∧
    -- (6b) Necessity counterexample: non-coisotropic Hamiltonian so(3)-action on 6-dim symplectic space
    (∃ (F : FieldData) (g : LieAlg F 3) (S6 : SymplecticSpace F 6) (mu : Vec F 3)
      (H : InfHamiltonianAction F g S6 mu),
      ¬ IsCoisotropic S6 (imSubspace F H.act) ∧
      ¬ IsIsotropic S6 (kerSubspace F H.dPhi)) := by
  sorry

end OMA.S_mo_211221
