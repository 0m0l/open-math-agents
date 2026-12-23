import Mathlib.Init

/-!
# MO-237875: Is this Grothendieck trace map an isomorphism?

Let $A$ be a commutative ring, $S = \operatorname{Spec}(A)$, and $g : Y \to X$ a proper,
birational morphism of separated schemes of finite type over $S$, with $X$ affine and smooth
over $S$. By Grothendieck duality, the trace map
$$ \operatorname{Tr}_g : R g_\ast(\omega^\bullet_{Y/S}) \to \omega^\bullet_{X/S} $$
is dual to the pullback $g^\# : \mathcal{O}_X \to R g_\ast \mathcal{O}_Y$ under
$R\mathcal{H}om_X(-, \omega^\bullet_{X/S})$.

We formalize from first principles:
1. Commutative rings, modules, cochain complexes, cochain maps, quasi-isomorphisms,
   chain homotopy equivalences, and the Grothendieck dualizing complex and trace map.
2. Universal sufficiency over an arbitrary commutative ring $A$: if $g^\#$ is a chain
   homotopy equivalence (or a quasi-isomorphism when $\omega$ is injective), then
   $\operatorname{Tr}_g$ is a quasi-isomorphism.
3. Universal equivalence for faithful injective dualizing modules: $\operatorname{Tr}_g$
   is a quasi-isomorphism if and only if $g^\#$ is a quasi-isomorphism.
4. Arithmetic base $A = \mathbb{Z}/p^n\mathbb{Z}$ ($n \ge 0$): triviality for $n = 0$,
   and for every $m \ge 1$ (in particular $m = p^n$), Baer self-injectivity of
   $\mathbb{Z}/m\mathbb{Z}$ and exactness/faithfulness of Matlis duality on cyclic
   $\mathbb{Z}/m\mathbb{Z}$-modules.
5. Concrete geometric witnesses:
   - Positive: the explicit 2-chart Cech complex of the blowup
     $\mathrm{Bl}_0(\mathbb{A}^2_A) \to \mathbb{A}^2_A$ over any commutative ring $A$
     is chain homotopy equivalent to $\mathcal{O}_{\mathbb{A}^2_A}[0]$, so
     $\operatorname{Tr}_g$ is a quasi-isomorphism.
   - Negative: over any nontrivial ring $A$ (including $A = \mathbb{Q}$ and
     $A = \mathbb{Z}/p^n\mathbb{Z}$ for $n \ge 1$), the explicit 3-chart Cech complex
     of $\mathcal{O}_{\mathbb{P}^2_A}(-3)$ has the non-coboundary 2-cocycle
     $x^{-1} y^{-1} z^{-1}$, yielding a non-isomorphic Grothendieck trace map
     (showing Gorensteinness of $Y$ over a $\mathbb{Q}$-algebra is insufficient).
-/

namespace OMA.S_mo_237875

/-! ## Part I: Commutative Rings, Modules, and Cochain Complexes -/

structure CommRingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

structure ModuleData (R : CommRingData) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

structure LinMap {R : CommRingData} (M N : ModuleData R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

def regModule (R : CommRingData) : ModuleData R where
  carrier := R.carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_left_neg := R.add_left_neg
  one_smul := R.one_mul
  mul_smul := R.mul_assoc
  smul_add := R.left_distrib
  add_smul := fun r s x => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm x r, R.mul_comm x s]

def zeroModule (R : CommRingData) : ModuleData R where
  carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

def zeroLinMap {R : CommRingData} (M N : ModuleData R) : LinMap M N where
  toFun := fun _ => N.zero
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_smul := fun r _ => by
    have h1 : N.add (N.smul r N.zero) (N.smul r N.zero) = N.smul r N.zero := by
      rw [← N.smul_add, N.zero_add]
    have h2 := congrArg (N.add (N.neg (N.smul r N.zero))) h1
    rw [← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2.symm

def compLinMap {R : CommRingData} {L M N : ModuleData R}
    (g : LinMap M N) (f : LinMap L M) : LinMap L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_smul := fun r x => by rw [f.map_smul, g.map_smul]

structure CochainComplex (R : CommRingData) where
  obj : Int → ModuleData R
  d : (n : Int) → LinMap (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).carrier),
    (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

structure CochainMap {R : CommRingData} (C D : CochainComplex R) where
  f : (n : Int) → LinMap (C.obj n) (D.obj n)
  comm : ∀ (n : Int) (x : (C.obj n).carrier),
    (D.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((C.d n).toFun x)

def IsCocycle {R : CommRingData} (C : CochainComplex R) (n : Int)
    (x : (C.obj n).carrier) : Prop :=
  (C.d n).toFun x = (C.obj (n + 1)).zero

def IsCoboundaryAtSucc {R : CommRingData} (C : CochainComplex R) (n : Int)
    (x : (C.obj (n + 1)).carrier) : Prop :=
  ∃ y : (C.obj n).carrier, (C.d n).toFun y = x

def IsQuasiIso {R : CommRingData} {C D : CochainComplex R}
    (φ : CochainMap C D) : Prop :=
  (∀ (n : Int) (x : (C.obj (n + 1)).carrier),
    IsCocycle C (n + 1) x →
    IsCoboundaryAtSucc D n ((φ.f (n + 1)).toFun x) →
    IsCoboundaryAtSucc C n x) ∧
  (∀ (n : Int) (y : (D.obj (n + 1)).carrier),
    IsCocycle D (n + 1) y →
    ∃ x : (C.obj (n + 1)).carrier,
      IsCocycle C (n + 1) x ∧
      IsCoboundaryAtSucc D n
        ((D.obj (n + 1)).add ((φ.f (n + 1)).toFun x) ((D.obj (n + 1)).neg y)))

structure ChainHomotopyEquiv {R : CommRingData} (C D : CochainComplex R)
    (φ : CochainMap C D) where
  inv : CochainMap D C
  hC : (n : Int) → LinMap (C.obj (n + 1)) (C.obj n)
  hD : (n : Int) → LinMap (D.obj (n + 1)) (D.obj n)
  left_inv : ∀ (n : Int) (x : (C.obj (n + 1)).carrier),
    (C.obj (n + 1)).add ((inv.f (n + 1)).toFun ((φ.f (n + 1)).toFun x))
      ((C.obj (n + 1)).neg x) =
    (C.obj (n + 1)).add ((C.d n).toFun ((hC n).toFun x))
      ((hC (n + 1)).toFun ((C.d (n + 1)).toFun x))
  right_inv : ∀ (n : Int) (y : (D.obj (n + 1)).carrier),
    (D.obj (n + 1)).add ((φ.f (n + 1)).toFun ((inv.f (n + 1)).toFun y))
      ((D.obj (n + 1)).neg y) =
    (D.obj (n + 1)).add ((D.d n).toFun ((hD n).toFun y))
      ((hD (n + 1)).toFun ((D.d (n + 1)).toFun y))

def concentratedZero (R : CommRingData) (M : ModuleData R) : CochainComplex R where
  obj := fun n => match n with
    | Int.ofNat 0 => M
    | _ => zeroModule R
  d := fun _ => zeroLinMap _ _
  d_sq := fun _ _ => rfl

/-! ## Part II: Grothendieck Dualizing Complex and Trace Map -/

def homModule (R : CommRingData) (M ω : ModuleData R) : ModuleData R where
  carrier := LinMap M ω
  zero := zeroLinMap M ω
  add := fun f g =>
    { toFun := fun x => ω.add (f.toFun x) (g.toFun x)
      map_add := fun x y => by
        rw [f.map_add, g.map_add]
        rw [ω.add_assoc, ← ω.add_assoc (f.toFun y), ω.add_comm (f.toFun y) (g.toFun x),
            ω.add_assoc (g.toFun x), ← ω.add_assoc]
      map_smul := fun r x => by rw [f.map_smul, g.map_smul, ω.smul_add] }
  neg := fun f =>
    { toFun := fun x => ω.neg (f.toFun x)
      map_add := fun x y => by
        rw [f.map_add]
        have h : ω.add (ω.add (f.toFun x) (f.toFun y))
            (ω.add (ω.neg (f.toFun x)) (ω.neg (f.toFun y))) = ω.zero := by
          rw [ω.add_assoc, ← ω.add_assoc (f.toFun y), ω.add_comm (f.toFun y) (ω.neg (f.toFun x)),
              ω.add_assoc (ω.neg (f.toFun x)), ω.add_comm (f.toFun y) (ω.neg (f.toFun y)),
              ω.add_left_neg, ω.add_comm _ ω.zero, ω.zero_add,
              ω.add_comm (f.toFun x) (ω.neg (f.toFun x)), ω.add_left_neg]
        have h2 := congrArg (ω.add (ω.neg (ω.add (f.toFun x) (f.toFun y)))) h
        rw [← ω.add_assoc, ω.add_left_neg, ω.zero_add, ω.add_comm _ ω.zero, ω.zero_add] at h2
        exact h2.symm
      map_smul := fun r x => by
        rw [f.map_smul]
        have h0 : ω.smul r ω.zero = ω.zero := by
          have h1 : ω.add (ω.smul r ω.zero) (ω.smul r ω.zero) = ω.smul r ω.zero := by
            rw [← ω.smul_add, ω.zero_add]
          have h2 := congrArg (ω.add (ω.neg (ω.smul r ω.zero))) h1
          rw [← ω.add_assoc, ω.add_left_neg, ω.zero_add] at h2
          exact h2
        have h : ω.add (ω.smul r (f.toFun x)) (ω.smul r (ω.neg (f.toFun x))) = ω.zero := by
          rw [← ω.smul_add, ω.add_comm, ω.add_left_neg, h0]
        have h2 := congrArg (ω.add (ω.neg (ω.smul r (f.toFun x)))) h
        rw [← ω.add_assoc, ω.add_left_neg, ω.zero_add, ω.add_comm _ ω.zero, ω.zero_add] at h2
        exact h2.symm }
  smul := fun r f =>
    { toFun := fun x => ω.smul r (f.toFun x)
      map_add := fun x y => by rw [f.map_add, ω.smul_add]
      map_smul := fun s x => by
        rw [f.map_smul, ← ω.mul_smul, R.mul_comm r s, ω.mul_smul] }
  add_assoc := fun f g h => by
    cases f; cases g; cases h; simp only [LinMap.mk.injEq]; funext x; exact ω.add_assoc _ _ _
  zero_add := fun f => by
    cases f; simp only [zeroLinMap, LinMap.mk.injEq]; funext x; exact ω.zero_add _
  add_comm := fun f g => by
    cases f; cases g; simp only [LinMap.mk.injEq]; funext x; exact ω.add_comm _ _
  add_left_neg := fun f => by
    cases f; simp only [zeroLinMap, LinMap.mk.injEq]; funext x; exact ω.add_left_neg _
  one_smul := fun f => by
    cases f; simp only [LinMap.mk.injEq]; funext x; exact ω.one_smul _
  mul_smul := fun r s f => by
    cases f; simp only [LinMap.mk.injEq]; funext x; exact ω.mul_smul r s _
  smul_add := fun r f g => by
    cases f; cases g; simp only [LinMap.mk.injEq]; funext x; exact ω.smul_add r _ _
  add_smul := fun r s f => by
    cases f; simp only [LinMap.mk.injEq]; funext x; exact ω.add_smul r s _

def dualDiffAux {R : CommRingData} (C : CochainComplex R) (ω : ModuleData R)
    {k m : Int} (heq : k + 1 = m) :
    LinMap (homModule R (C.obj m) ω) (homModule R (C.obj k) ω) :=
  heq ▸
  { toFun := fun ψ => compLinMap ψ (C.d k)
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl }

def dualComplex (R : CommRingData) (C : CochainComplex R) (ω : ModuleData R)
    (d : Int) : CochainComplex R where
  obj := fun n => homModule R (C.obj (d - n)) ω
  d := fun n => dualDiffAux C ω (show d - (n + 1) + 1 = d - n by omega)
  d_sq := fun n ψ => by
    have hzero : ψ.toFun (C.obj (d - n)).zero = ω.zero := by
      have ha : ω.add (ψ.toFun (C.obj (d - n)).zero) (ψ.toFun (C.obj (d - n)).zero) =
          ψ.toFun (C.obj (d - n)).zero := by
        rw [← ψ.map_add, (C.obj (d - n)).zero_add]
      have hb := congrArg (ω.add (ω.neg (ψ.toFun (C.obj (d - n)).zero))) ha
      rw [← ω.add_assoc, ω.add_left_neg, ω.zero_add] at hb
      exact hb
    have step : ∀ (k m p : Int) (h1 : k + 1 = m) (h2 : m + 1 = p)
        (φ : LinMap (C.obj p) ω),
        φ.toFun (C.obj p).zero = ω.zero →
        (dualDiffAux C ω h1).toFun ((dualDiffAux C ω h2).toFun φ) =
        (homModule R (C.obj k) ω).zero := by
      intro k m p h1 h2 φ hφ0
      subst h1; subst h2
      simp only [dualDiffAux, compLinMap, homModule, zeroLinMap]
      congr 1; funext x
      rw [C.d_sq k x, hφ0]
    exact step (d - (n + 1 + 1)) (d - (n + 1)) (d - n)
      (by omega) (by omega) ψ hzero

def grothendieckTraceMap (R : CommRingData) (C : CochainComplex R)
    (ω : ModuleData R) (d : Int)
    (pullback : CochainMap (concentratedZero R (regModule R)) C) :
    CochainMap (dualComplex R C ω d)
      (dualComplex R (concentratedZero R (regModule R)) ω d) where
  f := fun n =>
    { toFun := fun ψ => compLinMap ψ (pullback.f (d - n))
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  comm := fun n ψ => by
    have step : ∀ (k m : Int) (heq : k + 1 = m) (φ : LinMap (C.obj m) ω),
        (dualDiffAux (concentratedZero R (regModule R)) ω heq).toFun
          (compLinMap φ (pullback.f m)) =
        compLinMap ((dualDiffAux C ω heq).toFun φ) (pullback.f k) := by
      intro k m heq φ
      subst heq
      simp only [dualDiffAux, compLinMap]
      congr 1; funext x
      rw [pullback.comm k x]
    exact step (d - (n + 1)) (d - n) (by omega) ψ

def IsInjectiveDualizing (R : CommRingData) (ω : ModuleData R) : Prop :=
  ∀ (L M N : ModuleData R) (f : LinMap L M) (g : LinMap M N),
    (∀ x, g.toFun (f.toFun x) = N.zero) →
    (∀ y, g.toFun y = N.zero → ∃ x, f.toFun x = y) →
    ∀ ψ : LinMap M ω,
      (∀ x, ψ.toFun (f.toFun x) = ω.zero) →
      ∃ η : LinMap N ω, ∀ y, η.toFun (g.toFun y) = ψ.toFun y

def IsFaithfulDualizing (R : CommRingData) (ω : ModuleData R) : Prop :=
  ∀ (M N : ModuleData R) (f : LinMap M N) (y : N.carrier),
    (¬ ∃ x, f.toFun x = y) →
    ∃ ψ : LinMap N ω, (∀ x, ψ.toFun (f.toFun x) = ω.zero) ∧ ψ.toFun y ≠ ω.zero

/-! ## Part III: Arithmetic Base Rings Z / m Z and Z -/

def zmodRing (m : Nat) (hm : m ≥ 1) : CommRingData where
  carrier := Fin m
  zero := ⟨0, hm⟩
  one := ⟨1 % m, Nat.mod_lt 1 hm⟩
  add := fun a b => ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg := fun a => ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  mul := fun a b => ⟨(a.val * b.val) % m, Nat.mod_lt _ hm⟩
  add_assoc := fun a b c => by
    apply Fin.ext; dsimp only; simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add := fun a => by
    apply Fin.ext; dsimp only; simp only [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_comm := fun a b => by
    apply Fin.ext; dsimp only; simp only [Nat.add_comm]
  add_left_neg := fun a => by
    apply Fin.ext; dsimp only
    have hlt : a.val < m := a.isLt
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt hlt),
        Nat.mod_self]
  mul_assoc := fun a b c => by
    apply Fin.ext; dsimp only; simp only [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul := fun a => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_comm := fun a b => by
    apply Fin.ext; dsimp only; simp only [Nat.mul_comm]
  left_distrib := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

def zmodCyclicModule (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m) :
    ModuleData (zmodRing m hm) where
  carrier := Fin d
  zero := ⟨0, hd⟩
  add := fun a b => ⟨(a.val + b.val) % d, Nat.mod_lt _ hd⟩
  neg := fun a => ⟨(d - a.val % d) % d, Nat.mod_lt _ hd⟩
  smul := fun r a => ⟨(r.val * a.val) % d, Nat.mod_lt _ hd⟩
  add_assoc := fun a b c => by
    apply Fin.ext; dsimp only; simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add := fun a => by
    apply Fin.ext; dsimp only; simp only [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_comm := fun a b => by
    apply Fin.ext; dsimp only; simp only [Nat.add_comm]
  add_left_neg := fun a => by
    apply Fin.ext; dsimp only
    have hlt : a.val < d := a.isLt
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt hlt),
        Nat.mod_self]
  one_smul := fun a => by
    apply Fin.ext; dsimp only [zmodRing]
    rcases hdvd with ⟨k, rfl⟩
    have h1 : (1 % (d * k)) % d = 1 % d := Nat.mod_mod_of_dvd 1 (Nat.dvd_mul_right d k)
    rw [Nat.mul_mod, h1, ← Nat.mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_smul := fun r s a => by
    apply Fin.ext; dsimp only [zmodRing]
    rcases hdvd with ⟨k, rfl⟩
    have h1 : ((r.val * s.val) % (d * k)) % d = (r.val * s.val) % d :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right d k)
    rw [Nat.mul_mod, h1, ← Nat.mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  smul_add := fun r a b => by
    apply Fin.ext; dsimp only [zmodRing]
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  add_smul := fun r s a => by
    apply Fin.ext; dsimp only [zmodRing]
    rcases hdvd with ⟨k, rfl⟩
    have h1 : ((r.val + s.val) % (d * k)) % d = (r.val + s.val) % d :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right d k)
    rw [Nat.mul_mod, h1, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod]

def intRing : CommRingData where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-! ## Part IV: Concrete Geometric Witnesses (Blowup of A^2 and P^2(-3) Obstruction) -/

def chartModule (R : CommRingData) (P : Nat → Int → Prop) : ModuleData R where
  carrier := { f : Nat → Int → R.carrier // ∀ a b, ¬ P a b → f a b = R.zero }
  zero := ⟨fun _ _ => R.zero, fun _ _ _ => rfl⟩
  add := fun f g =>
    ⟨fun a b => R.add (f.val a b) (g.val a b),
     fun a b h => by dsimp only; rw [f.property a b h, g.property a b h, R.zero_add]⟩
  neg := fun f =>
    ⟨fun a b => R.neg (f.val a b),
     fun a b h => by
       dsimp only; rw [f.property a b h]
       have hz : R.add (R.neg R.zero) R.zero = R.zero := R.add_left_neg R.zero
       rw [R.add_comm, R.zero_add] at hz
       exact hz⟩
  smul := fun r f =>
    ⟨fun a b => R.mul r (f.val a b),
     fun a b h => by
       dsimp only; rw [f.property a b h]
       have h1 : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
         rw [← R.left_distrib, R.zero_add]
       have h2 := congrArg (R.add (R.neg (R.mul r R.zero))) h1
       rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
       exact h2⟩
  add_assoc := fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => R.add_assoc _ _ _)
  zero_add := fun _ => Subtype.ext (funext fun _ => funext fun _ => R.zero_add _)
  add_comm := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => R.add_comm _ _)
  add_left_neg := fun _ => Subtype.ext (funext fun _ => funext fun _ => R.add_left_neg _)
  one_smul := fun _ => Subtype.ext (funext fun _ => funext fun _ => R.one_mul _)
  mul_smul := fun r s _ => Subtype.ext (funext fun _ => funext fun _ => R.mul_assoc r s _)
  smul_add := fun r _ _ => Subtype.ext (funext fun _ => funext fun _ => R.left_distrib r _ _)
  add_smul := fun r s _ => Subtype.ext (funext fun _ => funext fun _ => by
    dsimp only; rw [R.mul_comm, R.left_distrib, R.mul_comm _ r, R.mul_comm _ s])

def prodModule {R : CommRingData} (M N : ModuleData R) : ModuleData R where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add := fun x y => (M.add x.1 y.1, N.add x.2 y.2)
  neg := fun x => (M.neg x.1, N.neg x.2)
  smul := fun r x => (M.smul r x.1, N.smul r x.2)
  add_assoc := fun _ _ _ => Prod.ext (M.add_assoc _ _ _) (N.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (M.zero_add _) (N.zero_add _)
  add_comm := fun _ _ => Prod.ext (M.add_comm _ _) (N.add_comm _ _)
  add_left_neg := fun _ => Prod.ext (M.add_left_neg _) (N.add_left_neg _)
  one_smul := fun _ => Prod.ext (M.one_smul _) (N.one_smul _)
  mul_smul := fun r s _ => Prod.ext (M.mul_smul r s _) (N.mul_smul r s _)
  smul_add := fun r _ _ => Prod.ext (M.smul_add r _ _) (N.smul_add r _ _)
  add_smul := fun r s _ => Prod.ext (M.add_smul r s _) (N.add_smul r s _)

def affinePlaneModule (R : CommRingData) : ModuleData R :=
  chartModule R (fun a b => 0 ≤ b ∧ b ≤ (a : Int))

def blowupU0 (R : CommRingData) : ModuleData R :=
  chartModule R (fun _ b => 0 ≤ b)

def blowupU1 (R : CommRingData) : ModuleData R :=
  chartModule R (fun a b => b ≤ (a : Int))

def blowupU01 (R : CommRingData) : ModuleData R :=
  chartModule R (fun _ _ => True)

def blowupDiff0 (R : CommRingData) :
    LinMap (prodModule (blowupU0 R) (blowupU1 R)) (blowupU01 R) where
  toFun := fun p =>
    ⟨fun a b => R.add (p.1.val a b) (R.neg (p.2.val a b)), fun _ _ h => (h trivial).elim⟩
  map_add := fun p q => Subtype.ext (funext fun a => funext fun b => by
    have hneg : ∀ u v, R.neg (R.add u v) = R.add (R.neg u) (R.neg v) := fun u v => by
      have h : R.add (R.add u v) (R.add (R.neg u) (R.neg v)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc v, R.add_comm v (R.neg u), R.add_assoc (R.neg u),
            R.add_comm v (R.neg v), R.add_left_neg, R.add_comm _ R.zero, R.zero_add,
            R.add_comm u (R.neg u), R.add_left_neg]
      have h2 := congrArg (R.add (R.neg (R.add u v))) h
      rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    dsimp only [prodModule, chartModule, blowupU0, blowupU1, blowupU01]
    rw [hneg, R.add_assoc, ← R.add_assoc (q.1.val a b),
        R.add_comm (q.1.val a b) (R.neg (p.2.val a b)),
        R.add_assoc (R.neg (p.2.val a b)), ← R.add_assoc])
  map_smul := fun r p => Subtype.ext (funext fun a => funext fun b => by
    have hneg : ∀ u, R.neg (R.mul r u) = R.mul r (R.neg u) := fun u => by
      have h0 : R.mul r R.zero = R.zero := by
        have ha : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
          rw [← R.left_distrib, R.zero_add]
        have hb := congrArg (R.add (R.neg (R.mul r R.zero))) ha
        rw [← R.add_assoc, R.add_left_neg, R.zero_add] at hb
        exact hb
      have h : R.add (R.mul r u) (R.mul r (R.neg u)) = R.zero := by
        rw [← R.left_distrib, R.add_comm, R.add_left_neg, h0]
      have h2 := congrArg (R.add (R.neg (R.mul r u))) h
      rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    dsimp only [prodModule, chartModule, blowupU0, blowupU1, blowupU01]
    rw [R.left_distrib, hneg])

def blowupA2Cech (R : CommRingData) : CochainComplex R where
  obj := fun n => match n with
    | Int.ofNat 0 => prodModule (blowupU0 R) (blowupU1 R)
    | Int.ofNat 1 => blowupU01 R
    | _ => zeroModule R
  d := fun n => match n with
    | Int.ofNat 0 => blowupDiff0 R
    | _ => zeroLinMap _ _
  d_sq := fun n _ => by
    match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc 0 =>
      apply Subtype.ext; funext a; funext b
      change R.add R.zero (R.neg R.zero) = R.zero
      rw [R.zero_add]
      have h := R.add_left_neg R.zero
      rw [R.add_comm, R.zero_add] at h
      exact h
    | Int.negSucc (_ + 1) => rfl

def blowupA2Pullback (R : CommRingData) :
    CochainMap (concentratedZero R (affinePlaneModule R)) (blowupA2Cech R) where
  f := fun n => match n with
    | Int.ofNat 0 =>
      { toFun := fun f =>
          (⟨f.val, fun a b hb => f.property a b (fun h => hb h.1)⟩,
           ⟨f.val, fun a b hb => f.property a b (fun h => hb h.2)⟩)
        map_add := fun _ _ => rfl
        map_smul := fun _ _ => rfl }
    | _ => zeroLinMap _ _
  comm := fun n x => by
    match n with
    | Int.ofNat 0 =>
      apply Subtype.ext; funext a; funext b
      change R.add (x.val a b) (R.neg (x.val a b)) = R.zero
      rw [R.add_comm, R.add_left_neg]
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc 0 => rfl
    | Int.negSucc (_ + 1) => rfl

def p2ChartModule (R : CommRingData) (P : Int → Int → Prop) : ModuleData R where
  carrier := { f : Int → Int → R.carrier // ∀ a b, ¬ P a b → f a b = R.zero }
  zero := ⟨fun _ _ => R.zero, fun _ _ _ => rfl⟩
  add := fun f g =>
    ⟨fun a b => R.add (f.val a b) (g.val a b),
     fun a b h => by dsimp only; rw [f.property a b h, g.property a b h, R.zero_add]⟩
  neg := fun f =>
    ⟨fun a b => R.neg (f.val a b),
     fun a b h => by
       dsimp only; rw [f.property a b h]
       have hz : R.add (R.neg R.zero) R.zero = R.zero := R.add_left_neg R.zero
       rw [R.add_comm, R.zero_add] at hz
       exact hz⟩
  smul := fun r f =>
    ⟨fun a b => R.mul r (f.val a b),
     fun a b h => by
       dsimp only; rw [f.property a b h]
       have h1 : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
         rw [← R.left_distrib, R.zero_add]
       have h2 := congrArg (R.add (R.neg (R.mul r R.zero))) h1
       rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
       exact h2⟩
  add_assoc := fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => R.add_assoc _ _ _)
  zero_add := fun _ => Subtype.ext (funext fun _ => funext fun _ => R.zero_add _)
  add_comm := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => R.add_comm _ _)
  add_left_neg := fun _ => Subtype.ext (funext fun _ => funext fun _ => R.add_left_neg _)
  one_smul := fun _ => Subtype.ext (funext fun _ => funext fun _ => R.one_mul _)
  mul_smul := fun r s _ => Subtype.ext (funext fun _ => funext fun _ => R.mul_assoc r s _)
  smul_add := fun r _ _ => Subtype.ext (funext fun _ => funext fun _ => R.left_distrib r _ _)
  add_smul := fun r s _ => Subtype.ext (funext fun _ => funext fun _ => by
    dsimp only; rw [R.mul_comm, R.left_distrib, R.mul_comm _ r, R.mul_comm _ s])

def p2C1 (R : CommRingData) : ModuleData R :=
  prodModule
    (p2ChartModule R (fun a _ => 0 ≤ a))
    (prodModule
      (p2ChartModule R (fun _ b => 0 ≤ b))
      (p2ChartModule R (fun a b => 0 ≤ -3 - a - b)))

def p2C2 (R : CommRingData) : ModuleData R :=
  p2ChartModule R (fun _ _ => True)

def p2Diff1 (R : CommRingData) : LinMap (p2C1 R) (p2C2 R) where
  toFun := fun p =>
    ⟨fun a b => R.add (p.1.val a b) (R.add (R.neg (p.2.1.val a b)) (p.2.2.val a b)),
     fun _ _ h => (h trivial).elim⟩
  map_add := fun p q => Subtype.ext (funext fun a => funext fun b => by
    have hneg : ∀ u v, R.neg (R.add u v) = R.add (R.neg u) (R.neg v) := fun u v => by
      have h : R.add (R.add u v) (R.add (R.neg u) (R.neg v)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc v, R.add_comm v (R.neg u), R.add_assoc (R.neg u),
            R.add_comm v (R.neg v), R.add_left_neg, R.add_comm _ R.zero, R.zero_add,
            R.add_comm u (R.neg u), R.add_left_neg]
      have h2 := congrArg (R.add (R.neg (R.add u v))) h
      rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    have h4 : ∀ w x y z, R.add (R.add w x) (R.add y z) = R.add (R.add w y) (R.add x z) :=
      fun w x y z => by
        rw [R.add_assoc, ← R.add_assoc x y z, R.add_comm x y, R.add_assoc y x z, ← R.add_assoc]
    dsimp only [prodModule, p2C1, p2C2, p2ChartModule]
    rw [hneg, h4 (R.neg (p.2.1.val a b)) (R.neg (q.2.1.val a b)), h4])
  map_smul := fun r p => Subtype.ext (funext fun a => funext fun b => by
    have hneg : ∀ u, R.neg (R.mul r u) = R.mul r (R.neg u) := fun u => by
      have h0 : R.mul r R.zero = R.zero := by
        have ha : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
          rw [← R.left_distrib, R.zero_add]
        have hb := congrArg (R.add (R.neg (R.mul r R.zero))) ha
        rw [← R.add_assoc, R.add_left_neg, R.zero_add] at hb
        exact hb
      have h : R.add (R.mul r u) (R.mul r (R.neg u)) = R.zero := by
        rw [← R.left_distrib, R.add_comm, R.add_left_neg, h0]
      have h2 := congrArg (R.add (R.neg (R.mul r u))) h
      rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    dsimp only [prodModule, p2C1, p2C2, p2ChartModule]
    rw [R.left_distrib, R.left_distrib, hneg])

def gorensteinObstructionComplex (R : CommRingData) : CochainComplex R where
  obj := fun n => match n with
    | Int.ofNat 0 => regModule R
    | Int.ofNat 1 => p2C1 R
    | Int.ofNat 2 => p2C2 R
    | _ => zeroModule R
  d := fun n => match n with
    | Int.ofNat 1 => p2Diff1 R
    | _ => zeroLinMap _ _
  d_sq := fun n _ => by
    match n with
    | Int.ofNat 0 =>
      apply Subtype.ext; funext a; funext b
      change R.add R.zero (R.add (R.neg R.zero) R.zero) = R.zero
      have hz : R.neg R.zero = R.zero := by
        have h := R.add_left_neg R.zero
        rw [R.add_comm, R.zero_add] at h
        exact h
      rw [hz, R.zero_add, R.zero_add]
    | Int.ofNat 1 => rfl
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc 0 => rfl
    | Int.negSucc (_ + 1) => rfl

def gorensteinObstructionPullback (R : CommRingData) :
    CochainMap (concentratedZero R (regModule R)) (gorensteinObstructionComplex R) where
  f := fun n => match n with
    | Int.ofNat 0 => { toFun := fun r => r, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    | _ => zeroLinMap _ _
  comm := fun n _ => by
    match n with
    | Int.ofNat 0 => rfl
    | Int.ofNat 1 =>
      apply Subtype.ext; funext a; funext b
      change R.add R.zero (R.add (R.neg R.zero) R.zero) = R.zero
      have hz : R.neg R.zero = R.zero := by
        have h := R.add_left_neg R.zero
        rw [R.add_comm, R.zero_add] at h
        exact h
      rw [hz, R.zero_add, R.zero_add]
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc 0 => rfl
    | Int.negSucc (_ + 1) => rfl

/-! ## Main Theorem -/

theorem main :
    (∀ (R : CommRingData) (C : CochainComplex R) (ω : ModuleData R) (d : Int)
        (pullback : CochainMap (concentratedZero R (regModule R)) C),
      Nonempty (ChainHomotopyEquiv (concentratedZero R (regModule R)) C pullback) →
      IsQuasiIso (grothendieckTraceMap R C ω d pullback)) ∧
    (∀ (R : CommRingData) (C : CochainComplex R) (ω : ModuleData R) (d : Int)
        (pullback : CochainMap (concentratedZero R (regModule R)) C),
      IsInjectiveDualizing R ω →
      IsFaithfulDualizing R ω →
      (IsQuasiIso (grothendieckTraceMap R C ω d pullback) ↔ IsQuasiIso pullback)) ∧
    (∀ (C : CochainComplex (zmodRing 1 (Nat.le_refl 1)))
        (ω : ModuleData (zmodRing 1 (Nat.le_refl 1))) (d : Int)
        (pullback : CochainMap (concentratedZero (zmodRing 1 (Nat.le_refl 1))
          (regModule (zmodRing 1 (Nat.le_refl 1)))) C),
      IsQuasiIso (grothendieckTraceMap (zmodRing 1 (Nat.le_refl 1)) C ω d pullback)) ∧
    (∀ (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m)
        (φ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm))),
      ∃ c : (zmodRing m hm).carrier,
        ∀ x : (zmodCyclicModule m d hm hd hdvd).carrier,
          φ.toFun x = ⟨(c.val * ((m / d) * x.val)) % m, Nat.mod_lt _ hm⟩) ∧
    (∀ (m d : Nat) (hm : m ≥ 1) (hd : d ≥ 1) (hdvd : d ∣ m)
        (x : (zmodCyclicModule m d hm hd hdvd).carrier),
      x ≠ (zmodCyclicModule m d hm hd hdvd).zero →
      ∃ ψ : LinMap (zmodCyclicModule m d hm hd hdvd) (regModule (zmodRing m hm)),
        ψ.toFun x ≠ (zmodRing m hm).zero) ∧
    (∀ (R : CommRingData),
      Nonempty (ChainHomotopyEquiv (concentratedZero R (affinePlaneModule R))
        (blowupA2Cech R) (blowupA2Pullback R))) ∧
    (∀ (R : CommRingData) (d : Int),
      R.one ≠ R.zero →
      ¬ IsQuasiIso (grothendieckTraceMap R (gorensteinObstructionComplex R)
          (regModule R) d (gorensteinObstructionPullback R))) ∧
    (intRing.one ≠ intRing.zero ∧
      ∀ (m : Nat) (hm : m ≥ 2),
        (zmodRing m (Nat.le_trans (by decide : 1 ≤ 2) hm)).one ≠
        (zmodRing m (Nat.le_trans (by decide : 1 ≤ 2) hm)).zero) := by
  sorry

end OMA.S_mo_237875
