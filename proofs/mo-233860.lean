import OMAStatements.S_mo_233860

namespace OMA.S_mo_233860.D230
open OMA.S_mo_233860

structure AG (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

namespace AG
variable {α : Type} (G : AG α)

theorem add_zero (a : α) : G.add a G.zero = a := by rw [G.add_comm, G.zero_add]

theorem add_right_neg (a : α) : G.add a (G.neg a) = G.zero := by rw [G.add_comm, G.add_left_neg]

theorem cancel {a b c : α} (h : G.add a b = G.add a c) : b = c := by
  have := congrArg (G.add (G.neg a)) h
  rwa [← G.add_assoc, ← G.add_assoc, G.add_left_neg, G.zero_add, G.zero_add] at this

theorem eq_neg {a b : α} (h : G.add a b = G.zero) : a = G.neg b := by
  apply G.cancel (a := b)
  rw [G.add_comm, h, G.add_right_neg]

theorem neg_neg (a : α) : G.neg (G.neg a) = a := (G.eq_neg (G.add_right_neg a)).symm

theorem neg_zero : G.neg G.zero = G.zero := (G.eq_neg (G.zero_add G.zero)).symm

theorem neg_add (a b : α) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  refine (G.eq_neg ?_).symm
  rw [G.add_assoc, ← G.add_assoc (G.neg b), G.add_comm (G.neg b) a, G.add_assoc a,
    G.add_left_neg, G.add_zero, G.add_left_neg]

theorem swap4 (a b c d : α) : G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, ← G.add_assoc]

theorem self_eq_zero {a : α} (h : G.add a a = a) : a = G.zero := by
  apply G.cancel (a := a); rw [h, G.add_zero]

end AG

def kG (k : CommRing) : AG k.carrier :=
  ⟨k.zero, k.add, k.neg, k.add_assoc, k.zero_add, k.add_comm, k.add_left_neg⟩
def aG {k : CommRing} (A : AssocAlg k) : AG A.carrier :=
  ⟨A.zero, A.add, A.neg, A.add_assoc, A.zero_add, A.add_comm, A.add_left_neg⟩
def lG {k : CommRing} (g : LieAlg k) : AG g.carrier :=
  ⟨g.zero, g.add, g.neg, g.add_assoc, g.zero_add, g.add_comm, g.add_left_neg⟩

section K
variable (k : CommRing)

theorem k_rd (a b c : k.carrier) : k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm c, k.mul_comm c]

theorem k_mul_one (a : k.carrier) : k.mul a k.one = a := by rw [k.mul_comm, k.one_mul]

theorem k_mul_zero (a : k.carrier) : k.mul a k.zero = k.zero :=
  (kG k).self_eq_zero (by show k.add _ _ = _; rw [← k.left_distrib, k.zero_add])

theorem k_zero_mul (a : k.carrier) : k.mul k.zero a = k.zero := by rw [k.mul_comm, k_mul_zero]

theorem k_mul_neg (a b : k.carrier) : k.mul a (k.neg b) = k.neg (k.mul a b) :=
  (kG k).eq_neg (by show k.add _ _ = _; rw [← k.left_distrib, k.add_left_neg, k_mul_zero]; rfl)

theorem k_neg_mul (a b : k.carrier) : k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, k_mul_neg, k.mul_comm]

end K

/-- linear forms -/
theorem lf_zero {k : CommRing} {g : LieAlg k} (φ : LieLinearForm g) : φ.toFun g.zero = k.zero :=
  (kG k).self_eq_zero (by show k.add _ _ = _; rw [← φ.map_add, g.zero_add])

theorem lf_neg {k : CommRing} {g : LieAlg k} (φ : LieLinearForm g) (x : g.carrier) :
    φ.toFun (g.neg x) = k.neg (φ.toFun x) :=
  (kG k).eq_neg (by show k.add _ _ = _; rw [← φ.map_add, g.add_left_neg, lf_zero]; rfl)

section L
variable {k : CommRing} (g : LieAlg k)

theorem br_zero_l (b : g.carrier) : g.bracket g.zero b = g.zero :=
  (lG g).self_eq_zero (by show g.add _ _ = _; rw [← g.bracket_add_left, g.zero_add])

theorem br_zero_r (b : g.carrier) : g.bracket b g.zero = g.zero :=
  (lG g).self_eq_zero (by show g.add _ _ = _; rw [← g.bracket_add_right, g.zero_add])

theorem br_skew (a b : g.carrier) : g.bracket b a = g.neg (g.bracket a b) := by
  refine (lG g).eq_neg ?_
  have h := g.bracket_self (g.add a b)
  rw [g.bracket_add_left, g.bracket_add_right, g.bracket_add_right, g.bracket_self,
    g.bracket_self, g.zero_add, g.add_comm (g.bracket b a) g.zero, g.zero_add] at h
  show g.add _ _ = _
  rw [g.add_comm]; exact h

end L

end OMA.S_mo_233860.D230

namespace OMA.S_mo_233860.D230
open OMA.S_mo_233860

namespace AG
variable {α : Type} (G : AG α)

theorem perm (a b c : α) : G.add (G.add a b) c = G.add (G.add c a) b := by
  rw [G.add_comm (G.add a b) c, G.add_assoc]

theorem negs {a b c : α} (h : G.add (G.add a b) c = G.zero) :
    G.add (G.add (G.neg a) (G.neg b)) (G.neg c) = G.zero := by
  rw [← G.neg_add, ← G.neg_add, h, G.neg_zero]

theorem sub_eq {a b : α} (h : G.add a (G.neg b) = G.zero) : a = b := by
  have := G.eq_neg h; rwa [G.neg_neg] at this

end AG

theorem part1 (k : CommRing) (A : AssocAlg k) (φ : LieLinearForm (commutatorLie A)) :
    IsCE1Cocycle (commutatorLie A) φ ↔ ∀ a b : A.carrier, φ.toFun (A.mul a b) = φ.toFun (A.mul b a) := by
  have key : ∀ a b, φ.toFun ((commutatorLie A).bracket a b) =
      k.add (φ.toFun (A.mul a b)) (k.neg (φ.toFun (A.mul b a))) := fun a b =>
    (φ.map_add (A.mul a b) (A.neg (A.mul b a))).trans
      (congrArg (k.add _) (lf_neg φ (A.mul b a)))
  constructor
  · intro h a b
    exact (kG k).sub_eq ((key a b).symm.trans (h a b))
  · intro h a b
    show φ.toFun ((commutatorLie A).bracket a b) = k.zero
    exact (key a b).trans ((congrArg (fun t => k.add t _) (h a b)).trans ((kG k).add_right_neg _))

def cobd {k : CommRing} (g : LieAlg k) (lam : LieLinearForm g) : CE2Cocycle g where
  toFun x y := lam.toFun (g.bracket x y)
  map_add_left x y z := by rw [g.bracket_add_left, lam.map_add]
  map_add_right x y z := by rw [g.bracket_add_right, lam.map_add]
  map_smul_left r x y := by rw [g.bracket_smul_left, lam.map_smul]
  map_smul_right r x y := by rw [g.bracket_smul_right, lam.map_smul]
  alt x := by rw [g.bracket_self, lf_zero]
  cocycle x y z := by
    have j : g.add (g.add (g.bracket z (g.bracket x y)) (g.bracket x (g.bracket y z)))
        (g.bracket y (g.bracket z x)) = g.zero :=
      ((lG g).perm _ _ _).symm.trans (g.jacobi x y z)
    have j2 : g.add (g.add (g.neg (g.bracket z (g.bracket x y))) (g.neg (g.bracket x (g.bracket y z))))
        (g.neg (g.bracket y (g.bracket z x))) = g.zero := (lG g).negs j
    rw [← br_skew, ← br_skew, ← br_skew] at j2
    rw [← lam.map_add, ← lam.map_add]
    exact (congrArg lam.toFun j2).trans (lf_zero lam)

theorem part2 (k : CommRing) (g : LieAlg k) (lam : LieLinearForm g) :
    ∃ ω : CE2Cocycle g, (∀ x y, ω.toFun x y = lam.toFun (g.bracket x y)) ∧ IsCE2Coboundary g ω :=
  ⟨cobd g lam, fun _ _ => rfl, lam, fun _ _ => rfl⟩

theorem om_skew {k : CommRing} {g : LieAlg k} (ω : CE2Cocycle g) (a b : g.carrier) :
    ω.toFun b a = k.neg (ω.toFun a b) := by
  refine (kG k).eq_neg ?_
  have h := ω.alt (g.add a b)
  rw [ω.map_add_left, ω.map_add_right, ω.map_add_right, ω.alt, ω.alt, k.zero_add,
    k.add_comm (ω.toFun b a) k.zero, k.zero_add] at h
  show k.add _ _ = _
  rw [k.add_comm]; exact h

theorem pe {α β : Type} {a c : α} {b d : β} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by
  subst h1; subst h2; rfl

def cext {k : CommRing} (g : LieAlg k) (ω : CE2Cocycle g) : LieAlg k where
  carrier := g.carrier × k.carrier
  zero := (g.zero, k.zero)
  add p q := (g.add p.1 q.1, k.add p.2 q.2)
  neg p := (g.neg p.1, k.neg p.2)
  smul r p := (g.smul r p.1, k.mul r p.2)
  bracket p q := (g.bracket p.1 q.1, ω.toFun p.1 q.1)
  add_assoc a b c := pe (g.add_assoc _ _ _) (k.add_assoc _ _ _)
  zero_add a := pe (g.zero_add _) (k.zero_add _)
  add_comm a b := pe (g.add_comm _ _) (k.add_comm _ _)
  add_left_neg a := pe (g.add_left_neg _) (k.add_left_neg _)
  one_smul a := pe (g.one_smul _) (k.one_mul _)
  mul_smul r s a := pe (g.mul_smul _ _ _) (k.mul_assoc _ _ _)
  smul_add r a b := pe (g.smul_add _ _ _) (k.left_distrib _ _ _)
  add_smul r s a := pe (g.add_smul _ _ _) (k_rd k _ _ _)
  bracket_add_left a b c := pe (g.bracket_add_left _ _ _) (ω.map_add_left _ _ _)
  bracket_add_right a b c := pe (g.bracket_add_right _ _ _) (ω.map_add_right _ _ _)
  bracket_smul_left r a b := pe (g.bracket_smul_left _ _ _) (ω.map_smul_left _ _ _)
  bracket_smul_right r a b := pe (g.bracket_smul_right _ _ _) (ω.map_smul_right _ _ _)
  bracket_self a := pe (g.bracket_self _) (ω.alt _)
  jacobi a b c := by
    refine pe (g.jacobi _ _ _) ?_
    show k.add (k.add (ω.toFun a.1 (g.bracket b.1 c.1)) (ω.toFun b.1 (g.bracket c.1 a.1)))
      (ω.toFun c.1 (g.bracket a.1 b.1)) = k.zero
    rw [om_skew ω (g.bracket b.1 c.1), om_skew ω (g.bracket c.1 a.1), om_skew ω (g.bracket a.1 b.1)]
    exact (kG k).negs (((kG k).perm _ _ _).trans (ω.cocycle a.1 b.1 c.1))

theorem part3 (k : CommRing) (g : LieAlg k) (ω : CE2Cocycle g) :
    ∃ (ext : LieAlg k) (h : ext.carrier = (g.carrier × k.carrier)),
      ∀ (x y : g.carrier) (c d : k.carrier),
        Eq.mp h (ext.bracket (Eq.mpr h (x, c)) (Eq.mpr h (y, d))) = (g.bracket x y, ω.toFun x y) :=
  ⟨cext g ω, rfl, fun _ _ _ _ => rfl⟩

end OMA.S_mo_233860.D230

namespace OMA.S_mo_233860.D230
open OMA.S_mo_233860

theorem AG.tele {α : Type} (G : AG α) (a b c : α) :
    G.add (G.add a (G.neg b)) (G.add b c) = G.add a c := by
  rw [G.add_assoc, ← G.add_assoc (G.neg b), G.add_left_neg, G.zero_add]

section W
variable {k : CommRing} (A : AssocAlg k)

theorem a_mul_zero (a : A.carrier) : A.mul a A.zero = A.zero :=
  (aG A).self_eq_zero (by show A.add _ _ = _; rw [← A.left_distrib, A.zero_add])

theorem a_zero_mul (a : A.carrier) : A.mul A.zero a = A.zero :=
  (aG A).self_eq_zero (by show A.add _ _ = _; rw [← A.right_distrib, A.zero_add])

theorem a_mul_neg (a b : A.carrier) : A.mul a (A.neg b) = A.neg (A.mul a b) :=
  (aG A).eq_neg (by show A.add _ _ = _; rw [← A.left_distrib, A.add_left_neg, a_mul_zero]; rfl)

theorem a_neg_mul (a b : A.carrier) : A.mul (A.neg a) b = A.neg (A.mul a b) :=
  (aG A).eq_neg (by show A.add _ _ = _; rw [← A.right_distrib, A.add_left_neg, a_zero_mul]; rfl)

theorem a_add_zero (a : A.carrier) : A.add a A.zero = a := (aG A).add_zero a

/-- commutator with `d` -/
def Dd (d u : A.carrier) : A.carrier := A.add (A.mul d u) (A.neg (A.mul u d))

theorem Dd_mul (d u v : A.carrier) :
    Dd A d (A.mul u v) = A.add (A.mul (Dd A d u) v) (A.mul u (Dd A d v)) := by
  unfold Dd
  rw [A.right_distrib, A.left_distrib, a_neg_mul, a_mul_neg]
  simp only [A.mul_assoc]
  exact ((aG A).tele _ _ _).symm

theorem Dd_self (d : A.carrier) : Dd A d d = A.zero := (aG A).add_right_neg _

theorem Dd_pow_d (d : A.carrier) (n : Nat) : Dd A d (algPow A d n) = A.zero := by
  induction n with
  | zero =>
    show A.add (A.mul d A.one) (A.neg (A.mul A.one d)) = A.zero
    rw [A.mul_one, A.one_mul]; exact (aG A).add_right_neg _
  | succ n ih =>
    show Dd A d (A.mul (algPow A d n) d) = A.zero
    rw [Dd_mul, ih, Dd_self, a_zero_mul, a_mul_zero, A.zero_add]

theorem Dd_pow_x (x d : A.carrier) (hdx : A.add (A.mul d x) (A.neg (A.mul x d)) = A.one) (m : Nat) :
    Dd A d (algPow A x (m + 1)) = A.smul (natCast k (m + 1)) (algPow A x m) := by
  induction m with
  | zero =>
    show Dd A d (A.mul A.one x) = A.smul (k.add k.zero k.one) A.one
    rw [Dd_mul, k.zero_add, A.one_smul, A.one_mul]
    have h1 : Dd A d A.one = A.zero := by
      show A.add (A.mul d A.one) (A.neg (A.mul A.one d)) = A.zero
      rw [A.mul_one, A.one_mul]; exact (aG A).add_right_neg _
    have h2 : Dd A d x = A.one := hdx
    rw [h1, h2, a_zero_mul, A.zero_add]
  | succ m ih =>
    show Dd A d (A.mul (algPow A x (m + 1)) x) =
      A.smul (k.add (natCast k (m + 1)) k.one) (algPow A x (m + 1))
    have h2 : Dd A d x = A.one := hdx
    rw [Dd_mul, ih, h2, A.mul_one, A.smul_mul, A.add_smul, A.one_smul]
    rfl

theorem weyl_a (x d : A.carrier) (hdx : A.add (A.mul d x) (A.neg (A.mul x d)) = A.one) (m n : Nat) :
    A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
          (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d)) =
    A.smul (natCast k (m + 1)) (A.mul (algPow A x m) (algPow A d n)) := by
  show Dd A d (A.mul (algPow A x (m + 1)) (algPow A d n)) = _
  rw [Dd_mul, Dd_pow_x A x d hdx, Dd_pow_d, a_mul_zero, a_add_zero, A.smul_mul]

end W

theorem part4 (k : CharZeroBase) (A : AssocAlg k.toCommRing) (x d : A.carrier)
    (hdx : A.add (A.mul d x) (A.neg (A.mul x d)) = A.one) :
    (∀ m n : Nat,
      A.add (A.mul d (A.mul (algPow A x (m + 1)) (algPow A d n)))
            (A.neg (A.mul (A.mul (algPow A x (m + 1)) (algPow A d n)) d)) =
      A.smul (natCast k.toCommRing (m + 1)) (A.mul (algPow A x m) (algPow A d n))) ∧
    (∀ (φ : LieLinearForm (commutatorLie A)),
      IsCE1Cocycle (commutatorLie A) φ →
      ∀ a : A.carrier, WeylSubalg A x d a → φ.toFun a = k.zero) := by
  refine ⟨weyl_a A x d hdx, fun φ hφ a ha => ?_⟩
  induction ha with
  | mono m n =>
    have h0 := hφ d (A.mul (algPow A x (m + 1)) (algPow A d n))
    have e : φ.toFun ((commutatorLie A).bracket d (A.mul (algPow A x (m + 1)) (algPow A d n))) =
        k.mul (natCast k.toCommRing (m + 1)) (φ.toFun (A.mul (algPow A x m) (algPow A d n))) := by
      show φ.toFun (A.add _ _) = _
      rw [weyl_a A x d hdx]; exact φ.map_smul _ _
    rw [e] at h0
    obtain ⟨u, hu⟩ := k.invNat (m + 1) (Nat.succ_ne_zero m)
    have key : ∀ t : k.carrier, k.mul (natCast k.toCommRing (m + 1)) t = k.zero → t = k.zero :=
      fun t ht => by rw [← k.one_mul t, ← hu, k.mul_comm (natCast _ _) u, k.mul_assoc, ht, k_mul_zero]
    exact key _ h0
  | add _ _ ih1 ih2 =>
    exact (φ.map_add _ _).trans (by rw [ih1, ih2, k.zero_add])
  | smul r _ ih =>
    exact (φ.map_smul r _).trans (by rw [ih, k_mul_zero])

end OMA.S_mo_233860.D230

namespace OMA.S_mo_233860.D230
open OMA.S_mo_233860

section S
variable (k : CommRing)

theorem is_succ (lo : Int) (n : Nat) (f : Int → k.carrier) :
    intSum k lo (n + 1) f = k.add (intSum k lo n f) (f (lo + (n : Int))) := rfl

theorem is_zero (lo : Int) (n : Nat) (f : Int → k.carrier)
    (h : ∀ i : Nat, i < n → f (lo + (i : Int)) = k.zero) : intSum k lo n f = k.zero := by
  induction n with
  | zero => rfl
  | succ m ih => rw [is_succ, ih (fun i hi => h i (by omega)), h m (by omega), k.zero_add]

theorem is_congr (lo : Int) (n : Nat) (f g : Int → k.carrier)
    (h : ∀ i : Nat, i < n → f (lo + (i : Int)) = g (lo + (i : Int))) : intSum k lo n f = intSum k lo n g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [is_succ, is_succ, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem is_add (lo : Int) (n : Nat) (f g : Int → k.carrier) :
    intSum k lo n (fun i => k.add (f i) (g i)) = k.add (intSum k lo n f) (intSum k lo n g) := by
  induction n with
  | zero => exact (k.zero_add _).symm
  | succ m ih => rw [is_succ, is_succ, is_succ, ih]; exact (kG k).swap4 _ _ _ _

theorem is_neg (lo : Int) (n : Nat) (f : Int → k.carrier) :
    intSum k lo n (fun i => k.neg (f i)) = k.neg (intSum k lo n f) := by
  induction n with
  | zero => exact (kG k).neg_zero.symm
  | succ m ih => rw [is_succ, is_succ, ih]; exact ((kG k).neg_add _ _).symm

theorem is_mul (lo : Int) (n : Nat) (c : k.carrier) (f : Int → k.carrier) :
    intSum k lo n (fun i => k.mul c (f i)) = k.mul c (intSum k lo n f) := by
  induction n with
  | zero => exact (k_mul_zero k c).symm
  | succ m ih => rw [is_succ, is_succ, ih, k.left_distrib]

theorem is_mulr (lo : Int) (n : Nat) (c : k.carrier) (f : Int → k.carrier) :
    intSum k lo n (fun i => k.mul (f i) c) = k.mul (intSum k lo n f) c := by
  rw [k.mul_comm _ c, ← is_mul]
  exact is_congr k lo n _ _ (fun i _ => k.mul_comm _ _)

theorem is_split (lo : Int) (a b : Nat) (f : Int → k.carrier) :
    intSum k lo (a + b) f = k.add (intSum k lo a f) (intSum k (lo + a) b f) := by
  induction b with
  | zero => exact ((kG k).add_zero _).symm
  | succ m ih =>
    rw [← Nat.add_assoc, is_succ, ih, is_succ, k.add_assoc]
    congr 3; omega

theorem is_ext (lo' : Int) (a n b n' : Nat) (lo : Int) (f : Int → k.carrier)
    (hn : n' = a + (n + b)) (hlo : lo = lo' + a)
    (hf : ∀ x : Int, (x < lo ∨ lo + n ≤ x) → f x = k.zero) :
    intSum k lo' n' f = intSum k lo n f := by
  subst hn hlo
  rw [is_split, is_split, is_zero k lo' a f (fun i hi => hf _ (by omega)),
    is_zero k _ b f (fun i hi => hf _ (by omega)), k.zero_add]; exact (kG k).add_zero _

theorem is_swap (lo : Int) (n : Nat) (lo' : Int) (m : Nat) (f : Int → Int → k.carrier) :
    intSum k lo n (fun i => intSum k lo' m (fun j => f i j)) =
    intSum k lo' m (fun j => intSum k lo n (fun i => f i j)) := by
  induction n with
  | zero => exact (is_zero k lo' m _ (fun _ _ => rfl)).symm
  | succ p ih =>
    rw [is_succ, ih, ← is_add]; rfl

/-- box sum over `[-M, M)` -/
def Bx (M : Nat) (f : Int → k.carrier) : k.carrier := intSum k (-(M : Int)) (2 * M) f

theorem bx_ext (M : Nat) (lo : Int) (n : Nat) (f : Int → k.carrier)
    (h1 : -(M : Int) ≤ lo) (h2 : lo + n ≤ M)
    (hf : ∀ x : Int, (x < lo ∨ lo + n ≤ x) → f x = k.zero) :
    intSum k lo n f = Bx k M f :=
  (is_ext k (-(M : Int)) (lo + M).toNat n (2 * M - (lo + M).toNat - n) (2 * M) lo f
    (by omega) (by omega) hf).symm

theorem bx_congr (M : Nat) (f g : Int → k.carrier) (h : ∀ x, f x = g x) : Bx k M f = Bx k M g :=
  congrArg (Bx k M) (funext h)

theorem bx_add (M : Nat) (f g : Int → k.carrier) :
    Bx k M (fun i => k.add (f i) (g i)) = k.add (Bx k M f) (Bx k M g) := is_add k _ _ f g

theorem bx_neg (M : Nat) (f : Int → k.carrier) :
    Bx k M (fun i => k.neg (f i)) = k.neg (Bx k M f) := is_neg k _ _ f

theorem bx_zero (M : Nat) : Bx k M (fun _ => k.zero) = k.zero := is_zero k _ _ _ (fun _ _ => rfl)

theorem bx_swap (M : Nat) (f : Int → Int → k.carrier) :
    Bx k M (fun i => Bx k M (fun j => f i j)) = Bx k M (fun j => Bx k M (fun i => f i j)) :=
  is_swap k _ _ _ _ f

end S

end OMA.S_mo_233860.D230

namespace OMA.S_mo_233860.D230
open OMA.S_mo_233860

section B
variable (k : CommRing)

theorem k_add_zero (a : k.carrier) : k.add a k.zero = a := (kG k).add_zero a
theorem k_add_right_neg (a : k.carrier) : k.add a (k.neg a) = k.zero := (kG k).add_right_neg a
theorem k_neg_add (a b : k.carrier) : k.neg (k.add a b) = k.add (k.neg a) (k.neg b) := (kG k).neg_add a b
theorem k_neg_zero : k.neg k.zero = k.zero := (kG k).neg_zero

theorem single_prod (lo : Int) (n : Nat) (p : Int) (h1 : lo ≤ p) (h2 : p < lo + n)
    (P : Int → Prop) [∀ s, Decidable (P s)] (a : Int → k.carrier) (b : k.carrier) :
    intSum k lo n (fun s => k.mul (if P s then a s else k.zero) (if s = p then b else k.zero)) =
      k.mul (if P p then a p else k.zero) b := by
  rw [is_ext k lo (p - lo).toNat 1 (n - 1 - (p - lo).toNat) n p _ (by omega) (by omega)
    (fun x hx => by rw [show (if x = p then b else k.zero) = k.zero from if_neg (by omega), k_mul_zero])]
  show k.add k.zero (k.mul (if P (p + 0) then a (p + 0) else k.zero) (if p + 0 = p then b else k.zero)) = _
  rw [k.zero_add, Int.add_zero, if_pos rfl]

theorem ic_succ (c : Int) : intCast k (c + 1) = k.add (intCast k c) k.one := by
  cases c with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      show k.zero = k.add (k.neg (k.add k.zero k.one)) k.one
      rw [k.zero_add, k.add_left_neg]
    | succ m =>
      show k.neg (natCast k (m + 1)) = k.add (k.neg (k.add (natCast k (m + 1)) k.one)) k.one
      rw [k_neg_add, k.add_assoc, k.add_left_neg, k_add_zero]

theorem ic_pred (c : Int) : intCast k (c - 1) = k.add (intCast k c) (k.neg k.one) := by
  have h := ic_succ k (c - 1)
  rw [Int.sub_add_cancel] at h
  rw [h, k.add_assoc, k_add_right_neg, k_add_zero]

theorem band_a :
    BandOpEq (bandMul (shiftOp k 1) (shiftOp k (-1))) (shiftOp k 0) ∧
    BandOpEq (bandMul (shiftOp k (-1)) (shiftOp k 1)) (shiftOp k 0) ∧
    BandOpEq (bandBracket (derivOp k) (shiftOp k 1)) (shiftOp k 0) ∧
    BandOpEq (bandBracket (eulerOp k) (shiftOp k 1)) (shiftOp k 1) ∧
    BandOpEq (bandBracket (eulerOp k) (shiftOp k (-1))) (bandNeg (shiftOp k (-1))) := by
  have n1 : (shiftOp k (-1)).width = 1 := rfl
  have n2 : (shiftOp k 1).width = 1 := rfl
  have n3 : (derivOp k).width = 1 := rfl
  have n4 : (eulerOp k).width = 0 := rfl
  refine ⟨fun r c => ?_, fun r c => ?_, fun r c => ?_, fun r c => ?_, fun r c => ?_⟩
  · show intSum k _ _ (fun s => k.mul (if r = s + 1 then k.one else k.zero)
      (if s = c + -1 then k.one else k.zero)) = if r = c + 0 then k.one else k.zero
    rw [single_prod k _ _ (c + -1) ?_ ?_, k_mul_one]
    by_cases h : r = c
    · rw [if_pos (show r = c + -1 + 1 by omega), if_pos (show r = c + 0 by omega)]
    · rw [if_neg (show ¬ r = c + -1 + 1 by omega), if_neg (show ¬ r = c + 0 by omega)]
    all_goals omega
  · show intSum k _ _ (fun s => k.mul (if r = s + -1 then k.one else k.zero)
      (if s = c + 1 then k.one else k.zero)) = if r = c + 0 then k.one else k.zero
    rw [single_prod k _ _ (c + 1) ?_ ?_, k_mul_one]
    by_cases h : r = c
    · rw [if_pos (show r = c + 1 + -1 by omega), if_pos (show r = c + 0 by omega)]
    · rw [if_neg (show ¬ r = c + 1 + -1 by omega), if_neg (show ¬ r = c + 0 by omega)]
    all_goals omega
  · show k.add (intSum k _ _ (fun s => k.mul (if r = s - 1 then intCast k s else k.zero)
      (if s = c + 1 then k.one else k.zero)))
      (k.neg (intSum k _ _ (fun s => k.mul (if r = s + 1 then k.one else k.zero)
      (if s = c - 1 then intCast k c else k.zero)))) = if r = c + 0 then k.one else k.zero
    rw [single_prod k _ _ (c + 1) ?_ ?_, single_prod k _ _ (c - 1) ?_ ?_, k_mul_one]
    by_cases h : r = c
    · rw [if_pos (show r = c + 1 - 1 by omega), if_pos (show r = c - 1 + 1 by omega),
        if_pos (show r = c + 0 by omega), k.one_mul, ic_succ, k.add_comm (intCast k c) k.one,
        k.add_assoc, k_add_right_neg, k_add_zero]
    · rw [if_neg (show ¬ r = c + 1 - 1 by omega), if_neg (show ¬ r = c - 1 + 1 by omega),
        if_neg (show ¬ r = c + 0 by omega), k_zero_mul, k_neg_zero, k.zero_add]
    all_goals omega
  · show k.add (intSum k _ _ (fun s => k.mul (if r = s then intCast k s else k.zero)
      (if s = c + 1 then k.one else k.zero)))
      (k.neg (intSum k _ _ (fun s => k.mul (if r = s + 1 then k.one else k.zero)
      (if s = c then intCast k c else k.zero)))) = if r = c + 1 then k.one else k.zero
    rw [single_prod k _ _ (c + 1) ?_ ?_, single_prod k _ _ c ?_ ?_, k_mul_one]
    by_cases h : r = c + 1
    · rw [if_pos h, if_pos h, k.one_mul, ic_succ, k.add_comm (intCast k c) k.one, k.add_assoc,
        k_add_right_neg, k_add_zero]
    · rw [if_neg h, if_neg h, k_zero_mul, k_neg_zero, k.zero_add]
    all_goals omega
  · show k.add (intSum k _ _ (fun s => k.mul (if r = s then intCast k s else k.zero)
      (if s = c + -1 then k.one else k.zero)))
      (k.neg (intSum k _ _ (fun s => k.mul (if r = s + -1 then k.one else k.zero)
      (if s = c then intCast k c else k.zero)))) = k.neg (if r = c + -1 then k.one else k.zero)
    rw [single_prod k _ _ (c + -1) ?_ ?_, single_prod k _ _ c ?_ ?_, k_mul_one]
    by_cases h : r = c + -1
    · rw [if_pos h, if_pos h, k.one_mul, show c + -1 = c - 1 by omega, ic_pred,
        k.add_comm (intCast k c) (k.neg k.one), k.add_assoc, k_add_right_neg, k_add_zero]
    · rw [if_neg h, if_neg h, k_zero_mul, k.zero_add]
    all_goals omega

end B

end OMA.S_mo_233860.D230

namespace OMA.S_mo_233860.D230
open OMA.S_mo_233860

section C
variable (k : CommRing)

theorem kp_self (A : BandOp k) : kacPetersonCocycle A A = k.zero :=
  is_zero k _ _ _ (fun _ _ => is_zero k _ _ _ (fun _ _ => k_add_right_neg k _))

theorem kp_skew (A B : BandOp k) : kacPetersonCocycle A B = k.neg (kacPetersonCocycle B A) := by
  show _ = k.neg (intSum k 0 (B.width + A.width) (fun r =>
    intSum k (-((B.width + A.width : Nat) : Int)) (B.width + A.width) (fun s =>
      k.add (k.mul (B.val r s) (A.val s r)) (k.neg (k.mul (A.val r s) (B.val s r))))))
  rw [Nat.add_comm B.width A.width, ← is_neg]
  refine is_congr k _ _ _ _ (fun _ _ => ?_)
  rw [← is_neg]
  refine is_congr k _ _ _ _ (fun _ _ => ?_)
  rw [k_neg_add, show ∀ a : k.carrier, k.neg (k.neg a) = a from (kG k).neg_neg, k.add_comm]

theorem kp_tt : kacPetersonCocycle (shiftOp k 1) (shiftOp k (-1)) = k.one := by
  show k.add (k.add k.zero (k.add (k.add k.zero
      (k.add (k.mul k.zero k.zero) (k.neg (k.mul k.zero k.zero))))
      (k.add (k.mul k.one k.one) (k.neg (k.mul k.zero k.zero)))))
    (k.add (k.add k.zero (k.add (k.mul k.zero k.zero) (k.neg (k.mul k.zero k.zero))))
      (k.add (k.mul k.zero k.zero) (k.neg (k.mul k.zero k.zero)))) = k.one
  simp only [k_zero_mul, k_neg_zero, k.zero_add, k_add_zero, k.one_mul]

end C

theorem part5d (k : CharZeroBase) :
    BandOpEq (bandBracket (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1)))
        (bandSmul k.zero (shiftOp k.toCommRing 0)) ∧
      kacPetersonCocycle (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1)) = k.one ∧
      ∀ (lam : BandOp k.toCommRing → k.carrier),
        (∀ X Y, BandOpEq X Y → lam X = lam Y) →
        (∀ X Y, lam (bandAdd X Y) = k.add (lam X) (lam Y)) →
        ¬ (∀ X Y, kacPetersonCocycle X Y = lam (bandBracket X Y)) := by
  have hb : BandOpEq (bandBracket (shiftOp k.toCommRing 1) (shiftOp k.toCommRing (-1)))
      (bandSmul k.zero (shiftOp k.toCommRing 0)) := by
    intro r c
    obtain ⟨h1, h2, -⟩ := band_a k.toCommRing
    show k.add ((bandMul _ _).val r c) (k.neg ((bandMul _ _).val r c)) = k.mul k.zero _
    rw [h1 r c, h2 r c, k_add_right_neg, k_zero_mul]
  refine ⟨hb, kp_tt k.toCommRing, fun lam hl ha h => ?_⟩
  have hz : lam (bandSmul k.zero (shiftOp k.toCommRing 0)) = k.zero := by
    apply (kG k.toCommRing).self_eq_zero
    show k.add _ _ = _
    rw [← ha]
    apply hl
    intro r c
    show k.add (k.mul k.zero _) (k.mul k.zero _) = k.mul k.zero _
    rw [k_zero_mul, k.zero_add]
  apply k.one_ne_zero
  rw [← kp_tt k.toCommRing, h, hl _ _ hb, hz]

end OMA.S_mo_233860.D230

namespace OMA.S_mo_233860.D230
open OMA.S_mo_233860

section J
variable (k : CommRing)

theorem bx_mulr (M : Nat) (c : k.carrier) (f : Int → k.carrier) :
    Bx k M (fun i => k.mul (f i) c) = k.mul (Bx k M f) c := is_mulr k _ _ c f

theorem bx_mul (M : Nat) (c : k.carrier) (f : Int → k.carrier) :
    Bx k M (fun i => k.mul c (f i)) = k.mul c (Bx k M f) := is_mul k _ _ c f

def T3 (M : Nat) (f : Int → Int → Int → k.carrier) : k.carrier :=
  Bx k M (fun r => Bx k M (fun s => Bx k M (fun t => f r s t)))

def Tm (X Y : BandOp k) (r s : Int) : k.carrier :=
  k.add (k.mul (X.val r s) (Y.val s r)) (k.neg (k.mul (Y.val r s) (X.val s r)))

def FX (X Y Z : BandOp k) (r s t : Int) : k.carrier :=
  if 0 ≤ r ∧ s < 0 then
    k.add (k.mul (k.add (k.mul (X.val r t) (Y.val t s)) (k.neg (k.mul (Y.val r t) (X.val t s)))) (Z.val s r))
      (k.neg (k.mul (Z.val r s) (k.add (k.mul (X.val s t) (Y.val t r)) (k.neg (k.mul (Y.val s t) (X.val t r))))))
  else k.zero

theorem tm_zero (X Y : BandOp k) (r s : Int) (h1 : X.val r s = k.zero) (h2 : Y.val r s = k.zero) :
    Tm k X Y r s = k.zero := by
  unfold Tm; rw [h1, h2]; simp only [k_zero_mul, k_neg_zero, k.zero_add]

theorem kp_box (X Y : BandOp k) (M : Nat) (hM : X.width + Y.width ≤ M) :
    kacPetersonCocycle X Y =
      Bx k M (fun r => Bx k M (fun s => if 0 ≤ r ∧ s < 0 then Tm k X Y r s else k.zero)) := by
  have gz : ∀ r x : Int, ((X.width + Y.width : Nat) : Int) < r - x ∨ ¬ (0 ≤ r ∧ x < 0) →
      (if 0 ≤ r ∧ x < 0 then Tm k X Y r x else k.zero) = k.zero := by
    intro r x h
    by_cases hc : 0 ≤ r ∧ x < 0
    · rw [if_pos hc]
      exact tm_zero k X Y r x (X.vanish r x (by omega)) (Y.vanish r x (by omega))
    · rw [if_neg hc]
  show intSum k 0 (X.width + Y.width) (fun r =>
    intSum k (-((X.width + Y.width : Nat) : Int)) (X.width + Y.width) (fun s => Tm k X Y r s)) = _
  rw [is_congr k 0 _ _ (fun r => Bx k M (fun s => if 0 ≤ r ∧ s < 0 then Tm k X Y r s else k.zero))
    (fun i hi => (is_congr k _ _ _ _ (fun j hj => (if_pos ⟨by omega, by omega⟩).symm)).trans
      (bx_ext k M _ _ _ (by omega) (by omega) (fun x hx => gz _ x (by omega))))]
  refine bx_ext k M 0 _ _ (by omega) (by omega) (fun r hr => ?_)
  exact (bx_congr k M _ _ (fun x => gz r x (by omega))).trans (bx_zero k M)

theorem br_val (X Y : BandOp k) (M : Nat) (r s : Int)
    (h1 : -(M : Int) + (X.width + Y.width : Nat) ≤ s) (h2 : s + (X.width + Y.width : Nat) + 1 ≤ M) :
    (bandBracket X Y).val r s = Bx k M (fun t =>
      k.add (k.mul (X.val r t) (Y.val t s)) (k.neg (k.mul (Y.val r t) (X.val t s)))) := by
  show k.add (intSum k (s - Y.width) (2 * Y.width + 1) (fun t => k.mul (X.val r t) (Y.val t s)))
    (k.neg (intSum k (s - X.width) (2 * X.width + 1) (fun t => k.mul (Y.val r t) (X.val t s)))) = _
  rw [bx_ext k M (s - Y.width) _ _ (by omega) (by omega)
      (fun x hx => by rw [Y.vanish x s (by omega), k_mul_zero]),
    bx_ext k M (s - X.width) _ _ (by omega) (by omega)
      (fun x hx => by rw [X.vanish x s (by omega), k_mul_zero]), ← bx_neg, ← bx_add]

theorem exp_br (X Y Z : BandOp k) (M : Nat) (hM : 2 * (X.width + Y.width + Z.width) + 1 ≤ M) :
    kacPetersonCocycle (bandBracket X Y) Z = T3 k M (FX k X Y Z) := by
  have hw : (bandBracket X Y).width = X.width + Y.width + (Y.width + X.width) := rfl
  rw [kp_box k _ _ M (by omega)]
  unfold T3
  refine bx_congr k M _ _ (fun r => bx_congr k M _ _ (fun s => ?_))
  by_cases hc : 0 ≤ r ∧ s < 0
  · rw [if_pos hc]
    by_cases hz : (Z.width : Int) < r - s
    · have z1 := Z.vanish s r (Or.inr hz)
      have z2 := Z.vanish r s (Or.inl hz)
      unfold Tm
      rw [z1, z2, k_mul_zero, k_zero_mul, k_neg_zero, k.zero_add]
      refine (bx_zero k M).symm.trans (bx_congr k M _ _ (fun t => ?_))
      unfold FX
      rw [if_pos hc, z1, z2, k_mul_zero, k_zero_mul, k_neg_zero, k.zero_add]
    · unfold Tm
      rw [br_val k X Y M r s (by omega) (by omega), br_val k X Y M s r (by omega) (by omega),
        ← bx_mulr, ← bx_mul, ← bx_neg, ← bx_add]
      refine bx_congr k M _ _ (fun t => ?_)
      unfold FX
      rw [if_pos hc]
  · rw [if_neg hc]
    refine (bx_zero k M).symm.trans (bx_congr k M _ _ (fun t => ?_))
    unfold FX
    rw [if_neg hc]

end J

end OMA.S_mo_233860.D230

namespace OMA.S_mo_233860.D230
open OMA.S_mo_233860

theorem AG.reg6 {α : Type} (G : AG α) (a b c d e f : α) :
    G.add (G.add (G.add a b) (G.add c d)) (G.add e f) =
      G.add (G.add (G.add a c) e) (G.add (G.add b d) f) := by
  rw [G.swap4 a b c d, G.swap4]

section J2
variable (k : CommRing)

theorem t3_congr (M : Nat) (f g : Int → Int → Int → k.carrier) (h : ∀ r s t, f r s t = g r s t) :
    T3 k M f = T3 k M g :=
  congrArg (T3 k M) (funext fun r => funext fun s => funext fun t => h r s t)

theorem t3_add (M : Nat) (f g : Int → Int → Int → k.carrier) :
    T3 k M (fun r s t => k.add (f r s t) (g r s t)) = k.add (T3 k M f) (T3 k M g) :=
  (bx_congr k M _ _ (fun r => (bx_congr k M _ _ (fun s => bx_add k M _ _)).trans (bx_add k M _ _))).trans
    (bx_add k M _ _)

theorem t3_neg (M : Nat) (f : Int → Int → Int → k.carrier) :
    T3 k M (fun r s t => k.neg (f r s t)) = k.neg (T3 k M f) :=
  (bx_congr k M _ _ (fun r => (bx_congr k M _ _ (fun s => bx_neg k M _)).trans (bx_neg k M _))).trans
    (bx_neg k M _)

theorem t3_zero (M : Nat) : T3 k M (fun _ _ _ => k.zero) = k.zero :=
  (bx_congr k M _ _ (fun r => (bx_congr k M _ _ (fun s => bx_zero k M)).trans (bx_zero k M))).trans
    (bx_zero k M)

theorem t3_p12 (M : Nat) (f : Int → Int → Int → k.carrier) :
    T3 k M f = T3 k M (fun i j l => f j i l) :=
  bx_swap k M (fun r s => Bx k M (fun t => f r s t))

theorem t3_p23 (M : Nat) (f : Int → Int → Int → k.carrier) :
    T3 k M f = T3 k M (fun i j l => f i l j) :=
  bx_congr k M _ _ (fun r => bx_swap k M (fun s t => f r s t))

theorem t3_kij (M : Nat) (f : Int → Int → Int → k.carrier) :
    T3 k M f = T3 k M (fun i j l => f l i j) := (t3_p12 k M f).trans (t3_p23 k M _)

theorem t3_jki (M : Nat) (f : Int → Int → Int → k.carrier) :
    T3 k M f = T3 k M (fun i j l => f j l i) := (t3_p23 k M f).trans (t3_p12 k M _)

theorem t3_kji (M : Nat) (f : Int → Int → Int → k.carrier) :
    T3 k M f = T3 k M (fun i j l => f l j i) :=
  ((t3_p12 k M f).trans (t3_p23 k M _)).trans (t3_p12 k M _)

def dd (x y : Int) (a : k.carrier) : k.carrier :=
  k.add (if 0 ≤ x ∧ y < 0 then a else k.zero) (k.neg (if 0 ≤ y ∧ x < 0 then a else k.zero))

def al (X Y Z : BandOp k) (i j l : Int) : k.carrier :=
  k.mul (k.mul (X.val i j) (Y.val j l)) (Z.val l i)

theorem dd3 (x y z : Int) (a : k.carrier) :
    k.add (k.add (dd k x z a) (dd k y x a)) (dd k z y a) = k.zero := by
  unfold dd
  by_cases h1 : 0 ≤ x <;> by_cases h2 : x < 0 <;> by_cases h3 : 0 ≤ y <;> by_cases h4 : y < 0 <;>
    by_cases h5 : 0 ≤ z <;> by_cases h6 : z < 0 <;>
    first
    | (exfalso; omega)
    | simp only [h1, h2, h3, h4, h5, h6, and_self, true_and, and_true, false_and, and_false,
        ↓reduceIte, k_neg_zero, k.zero_add, k_add_zero, k_add_right_neg, k.add_left_neg]

theorem fx_split (X Y Z : BandOp k) (r s t : Int) :
    FX k X Y Z r s t =
      k.add (k.add (if 0 ≤ r ∧ s < 0 then al k X Y Z r t s else k.zero)
          (k.neg (if 0 ≤ r ∧ s < 0 then al k X Z Y t s r else k.zero)))
        (k.add (k.neg (if 0 ≤ r ∧ s < 0 then al k X Y Z s t r else k.zero))
          (if 0 ≤ r ∧ s < 0 then al k X Z Y t r s else k.zero)) := by
  unfold FX al
  by_cases hc : 0 ≤ r ∧ s < 0
  · simp only [hc, and_self, ↓reduceIte]
    rw [k_rd, k.left_distrib, k_neg_mul, k_mul_neg, k_neg_add,
      show ∀ a : k.carrier, k.neg (k.neg a) = a from (kG k).neg_neg,
      k.mul_assoc (Y.val r t), k.mul_comm (Y.val r t),
      k.mul_comm (Z.val r s) (k.mul (X.val s t) (Y.val t r)),
      k.mul_comm (Z.val r s) (k.mul (Y.val s t) (X.val t r)), k.mul_assoc (Y.val s t),
      k.mul_comm (Y.val s t)]
  · simp only [hc, ↓reduceIte, k_neg_zero, k.zero_add]

theorem gen (X Y Z : BandOp k) (M : Nat) :
    T3 k M (FX k X Y Z) =
      k.add (T3 k M (fun i j l => dd k i l (al k X Y Z i j l)))
        (T3 k M (fun i j l => dd k j l (al k X Z Y i j l))) := by
  rw [t3_congr k M _ _ (fx_split k X Y Z), t3_add, t3_add, t3_add, t3_neg, t3_neg]
  unfold dd
  rw [t3_add, t3_add, t3_neg, t3_neg]
  rw [t3_p23 k M (fun r s t => if 0 ≤ r ∧ s < 0 then al k X Y Z r t s else k.zero),
    t3_kji k M (fun r s t => if 0 ≤ r ∧ s < 0 then al k X Z Y t s r else k.zero),
    t3_kij k M (fun r s t => if 0 ≤ r ∧ s < 0 then al k X Y Z s t r else k.zero),
    t3_jki k M (fun r s t => if 0 ≤ r ∧ s < 0 then al k X Z Y t r s else k.zero)]
  exact ((kG k).swap4 _ _ _ _).trans (congrArg (k.add _) (k.add_comm _ _))

theorem jacobi (A B C : BandOp k) :
    k.add (k.add (kacPetersonCocycle (bandBracket A B) C) (kacPetersonCocycle (bandBracket B C) A))
      (kacPetersonCocycle (bandBracket C A) B) = k.zero := by
  rw [exp_br k A B C (2 * (A.width + B.width + C.width) + 1) (by omega),
    exp_br k B C A (2 * (A.width + B.width + C.width) + 1) (by omega),
    exp_br k C A B (2 * (A.width + B.width + C.width) + 1) (by omega), gen, gen, gen]
  generalize 2 * (A.width + B.width + C.width) + 1 = M
  rw [show ∀ a b c d e f : k.carrier, k.add (k.add (k.add a b) (k.add c d)) (k.add e f) =
      k.add (k.add (k.add a c) e) (k.add (k.add b d) f) from (kG k).reg6]
  rw [t3_jki k M (fun i j l => dd k i l (al k B C A i j l)),
    t3_kij k M (fun i j l => dd k i l (al k C A B i j l)),
    t3_kij k M (fun i j l => dd k j l (al k B A C i j l)),
    t3_jki k M (fun i j l => dd k j l (al k C B A i j l))]
  rw [← t3_add, ← t3_add, ← t3_add, ← t3_add]
  have e1 : ∀ i j l, al k B C A j l i = al k A B C i j l := fun i j l => by
    unfold al; rw [k.mul_comm, k.mul_assoc]
  have e2 : ∀ i j l, al k C A B l i j = al k A B C i j l := fun i j l => by
    unfold al; rw [k.mul_assoc, k.mul_comm]
  have e3 : ∀ i j l, al k B A C l i j = al k A C B i j l := fun i j l => by
    unfold al; rw [k.mul_assoc, k.mul_comm]
  have e4 : ∀ i j l, al k C B A j l i = al k A C B i j l := fun i j l => by
    unfold al; rw [k.mul_comm, k.mul_assoc]
  have z : ∀ f : Int → Int → Int → k.carrier, (∀ i j l, f i j l = k.zero) → T3 k M f = k.zero :=
    fun f h => (t3_congr k M f _ h).trans (t3_zero k M)
  refine ((congrArg (fun u => k.add u _) (z _ ?_)).trans (congrArg (k.add k.zero) (z _ ?_))).trans (k.zero_add _)
  · intro i j l; rw [e1, e2]; exact dd3 k i j l _
  · intro i j l; rw [e3, e4]; exact dd3 k j i l _

end J2

end OMA.S_mo_233860.D230

theorem OMA.solution : type_of% @OMA.S_mo_233860.main := by
  refine ⟨fun k A φ => OMA.S_mo_233860.D230.part1 k A φ, fun k g lam => OMA.S_mo_233860.D230.part2 k g lam,
    fun k g ω => OMA.S_mo_233860.D230.part3 k g ω,
    fun k A x d hdx => OMA.S_mo_233860.D230.part4 k A x d hdx, fun k => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := OMA.S_mo_233860.D230.band_a k.toCommRing
  exact ⟨b1, b2, b3, b4, b5,
    fun A B => ⟨OMA.S_mo_233860.D230.kp_self _ A, OMA.S_mo_233860.D230.kp_skew _ A B⟩,
    fun A B C => OMA.S_mo_233860.D230.jacobi _ A B C, OMA.S_mo_233860.D230.part5d k⟩
