import Mathlib.Init

namespace OMA.S_mo_379448

/-!
# $\ell$-adic Cohomology of a Quotient by Group Action (`mo-379448`)

First-principles formalization of the finite-group cohomology vanishing,
Hochschild–Serre degeneration, Reynolds-averaging commutation with cohomology,
and mod-$\ell$ obstruction underlying $H_c^r(Y/G) \cong H_c^r(Y)^G$:

1. **Contracting Homotopy & Vanishing of $H^s(G, M)$ for All $s \ge 1$**:
   For any finite group $G$ of order $|G|$, any commutative ring $R$, and any
   $R[G]$-module $M$, the explicit averaging homotopy $h^s$ on inhomogeneous
   group cochains satisfies `d^{s-1} (h^s f) + h^{s+1} (d^s f) = |G| · f`
   in every degree $s \ge 1$. Consequently, every $s$-cocycle ($s \ge 1$) is
   annihilated by $|G|$ in cohomology, and whenever $|G|$ is invertible in $R$
   (e.g. $R = \mathbb{Q}_\ell$ or $R = \mathbb{Z}/\ell^n\mathbb{Z}$ with $\ell \nmid |G|$),
   every $s$-cocycle ($s \ge 1$) is a coboundary ($H^s(G, M) = 0$).
2. **Direct Cohomology Commutation via Reynolds Averaging**:
   For any $G$-equivariant cochain complex $(C^\bullet, d)$ of $R[G]$-modules
   with $|G| \in R^\times$, the Reynolds projector $\pi_G(m) = |G|^{-1} \sum_{g \in G} g \cdot m$
   commutes with $d$, and the canonical map $H^r((C^\bullet)^G) \to H^r(C^\bullet)^G$
   is bijective in every degree $r \ge 0$.
3. **Mod-$\ell$ Obstruction When $\ell \mid |G|$**:
   For every $\ell \ge 2$, on $G = \mathbb{Z}/\ell\mathbb{Z}$ acting trivially on
   $M = \mathbb{Z}/\ell\mathbb{Z}$, there exists a 1-cocycle that is not a 1-coboundary
   ($H^1(\mathbb{Z}/\ell\mathbb{Z}, \mathbb{Z}/\ell\mathbb{Z}) \ne 0$), showing why
   $\ell \nmid |G|$ (or passing to $\mathbb{Q}_\ell$) is necessary for $E_2$-collapse
   to the $s = 0$ line.
-/

/-- A commutative ring `(R, 0, 1, +, *, -)`. -/
structure CommRingR where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Natural-number embedding into a commutative ring. -/
def CommRingR.ofNat (R : CommRingR) : Nat → R.carrier
  | 0 => R.zero
  | n + 1 => R.add (R.ofNat n) R.one

/-- Invertibility of a ring element `u ∈ R`. -/
def IsUnitR (R : CommRingR) (u : R.carrier) : Prop :=
  ∃ v : R.carrier, R.mul u v = R.one

/-- A finite group equipped with a duplicate-free enumeration of its elements. -/
structure FinGroup where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_inv : ∀ a, mul a (inv a) = one
  inv_mul : ∀ a, mul (inv a) a = one
  elems : List carrier
  mem_elems : ∀ g, g ∈ elems
  nodup_elems : elems.Nodup

/-- The order `|G|` of a finite group. -/
def FinGroup.order (G : FinGroup) : Nat := G.elems.length

/-- An `R[G]`-module: an `R`-module equipped with a compatible left `G`-action. -/
structure RGMod (R : CommRingR) (G : FinGroup) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  act : G.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)
  act_smul : ∀ g r x, act g (smul r x) = smul r (act g x)

/-- Subtraction in an `R[G]`-module. -/
def RGMod.sub {R : CommRingR} {G : FinGroup} (M : RGMod R G) (x y : M.carrier) : M.carrier :=
  M.add x (M.neg y)

/-- Alternating sign `(-1)^i • x` in an `R[G]`-module. -/
def altSign {R : CommRingR} {G : FinGroup} (M : RGMod R G) (i : Nat) (x : M.carrier) : M.carrier :=
  if i % 2 == 0 then x else M.neg x

/-- Sum of a list of elements in an `R[G]`-module. -/
def modSum {R : CommRingR} {G : FinGroup} (M : RGMod R G) : List M.carrier → M.carrier
  | [] => M.zero
  | x :: xs => M.add x (modSum M xs)

/-- Sum of a function `f : G → M` over all elements of the finite group `G`. -/
def sumOverG {R : CommRingR} {G : FinGroup} (M : RGMod R G) (f : G.carrier → M.carrier) : M.carrier :=
  modSum M (G.elems.map f)

/-- Append an element `x : G` to the end of a tuple `g : Fin s → G`. -/
def snocG {G : FinGroup} {s : Nat} (g : Fin s → G.carrier) (x : G.carrier) :
    Fin (s + 1) → G.carrier :=
  fun j => if h : j.val < s then g ⟨j.val, h⟩ else x

/-- 0-th face map of an `(s+1)`-tuple: drop the first coordinate `g_0`. -/
def face0 {G : FinGroup} {s : Nat} (g : Fin (s + 1) → G.carrier) : Fin s → G.carrier :=
  fun j => g ⟨j.val + 1, by omega⟩

/-- Interior face map `d_i` (`1 ≤ i ≤ s`): multiply `g_{i-1}` and `g_i`. -/
def faceMid {G : FinGroup} {s : Nat} (i : Nat)
    (g : Fin (s + 1) → G.carrier) : Fin s → G.carrier :=
  fun j =>
    if h1 : j.val + 1 < i then g ⟨j.val, by omega⟩
    else if h2 : j.val + 1 = i then G.mul (g ⟨j.val, by omega⟩) (g ⟨j.val + 1, by omega⟩)
    else g ⟨j.val + 1, by omega⟩

/-- Last face map: drop the last coordinate `g_s`. -/
def faceLast {G : FinGroup} {s : Nat} (g : Fin (s + 1) → G.carrier) : Fin s → G.carrier :=
  fun j => g ⟨j.val, by omega⟩

/-- Sum of the interior coboundary terms `∑_{k=0}^{m-1} (-1)^{k+1} f(faceMid (k+1) g)`. -/
def coboundaryMid {R : CommRingR} {G : FinGroup} (M : RGMod R G) (s : Nat)
    (f : (Fin s → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier) :
    Nat → M.carrier
  | 0 => M.zero
  | k + 1 =>
    M.add (coboundaryMid M s f g k)
      (altSign M (k + 1) (f (faceMid (k + 1) g)))

/-- Standard inhomogeneous group cohomology coboundary `d^s : C^s(G, M) → C^{s+1}(G, M)`. -/
def coboundary {R : CommRingR} {G : FinGroup} (M : RGMod R G) (s : Nat)
    (f : (Fin s → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier) : M.carrier :=
  M.add
    (M.add (M.act (g ⟨0, by omega⟩) (f (face0 g))) (coboundaryMid M s f g s))
    (altSign M (s + 1) (f (faceLast g)))

/-- Averaging contracting homotopy `h^{s+1} : C^{s+1}(G, M) → C^s(G, M)`. -/
def avgHomotopy {R : CommRingR} {G : FinGroup} (M : RGMod R G) (s : Nat)
    (f : (Fin (s + 1) → G.carrier) → M.carrier) (g : Fin s → G.carrier) : M.carrier :=
  altSign M (s + 1) (sumOverG M (fun x => f (snocG g x)))

/-- Predicate that an `s`-cochain `f` is a cocycle (`d^s f = 0`). -/
def IsCocycle {R : CommRingR} {G : FinGroup} (M : RGMod R G) (s : Nat)
    (f : (Fin s → G.carrier) → M.carrier) : Prop :=
  ∀ g : Fin (s + 1) → G.carrier, coboundary M s f g = M.zero

/-- Predicate that an `(s+1)`-cochain `f` is a coboundary (`∃ c, d^s c = f`). -/
def IsCoboundary {R : CommRingR} {G : FinGroup} (M : RGMod R G) (s : Nat)
    (f : (Fin (s + 1) → G.carrier) → M.carrier) : Prop :=
  ∃ c : (Fin s → G.carrier) → M.carrier, ∀ g : Fin (s + 1) → G.carrier, coboundary M s c g = f g

/-- A `G`-equivariant cochain complex `(C^•, d)` of `R[G]`-modules indexed by `Nat`. -/
structure RGComplex (R : CommRingR) (G : FinGroup) where
  obj : Nat → RGMod R G
  d : (r : Nat) → (obj r).carrier → (obj (r + 1)).carrier
  d_add : ∀ r x y, d r ((obj r).add x y) = (obj (r + 1)).add (d r x) (d r y)
  d_smul : ∀ r a x, d r ((obj r).smul a x) = (obj (r + 1)).smul a (d r x)
  d_act : ∀ r g x, d r ((obj r).act g x) = (obj (r + 1)).act g (d r x)
  d_sq : ∀ r x, d (r + 1) (d r x) = (obj (r + 2)).zero

/-- The submodule of `G`-invariant elements `M^G`. -/
def IsGInv {R : CommRingR} {G : FinGroup} (M : RGMod R G) (x : M.carrier) : Prop :=
  ∀ g : G.carrier, M.act g x = x

/-- The Reynolds averaging projector `π_G(x) = invOrd • ∑_{g ∈ G} g • x`. -/
def reynolds {R : CommRingR} {G : FinGroup} (M : RGMod R G) (invOrd : R.carrier)
    (x : M.carrier) : M.carrier :=
  M.smul invOrd (sumOverG M (fun g => M.act g x))

/-- Degree-`r` coboundaries in `C^•` (zero in degree `0`, image of `d_{r-1}` for `r ≥ 1`). -/
def IsComplexCoboundary {R : CommRingR} {G : FinGroup} (C : RGComplex R G) :
    (r : Nat) → (C.obj r).carrier → Prop
  | 0, x => x = (C.obj 0).zero
  | r + 1, x => ∃ b : (C.obj r).carrier, C.d r b = x

/-- Degree-`r` coboundaries in the `G`-invariant subcomplex `(C^•)^G`. -/
def IsInvCoboundary {R : CommRingR} {G : FinGroup} (C : RGComplex R G) :
    (r : Nat) → (C.obj r).carrier → Prop
  | 0, x => x = (C.obj 0).zero
  | r + 1, x => ∃ b : (C.obj r).carrier, IsGInv (C.obj r) b ∧ C.d r b = x

/-- The ring `ℤ/ℓℤ` (for `ℓ ≥ 2`). -/
def ZModRing (ell : Nat) (hell : 2 ≤ ell) : CommRingR where
  carrier := Fin ell
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % ell, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % ell, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(ell - a.val % ell) % ell, Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % ell + c.val) % ell = (a.val + (b.val + c.val) % ell) % ell
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext
    change (a.val + b.val) % ell = (b.val + a.val) % ell
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext
    change (0 + a.val) % ell = a.val
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt a.isLt
  add_neg a := by
    apply Fin.ext
    change (a.val + (ell - a.val % ell) % ell) % ell = 0
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
    have hle : a.val ≤ ell := Nat.le_of_lt a.isLt
    rw [Nat.add_sub_of_le hle, Nat.mod_self]
  mul_assoc a b c := by
    apply Fin.ext
    change ((a.val * b.val) % ell * c.val) % ell = (a.val * ((b.val * c.val) % ell)) % ell
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm a b := by
    apply Fin.ext
    change (a.val * b.val) % ell = (b.val * a.val) % ell
    rw [Nat.mul_comm]
  one_mul a := by
    apply Fin.ext
    change (1 * a.val) % ell = a.val
    rw [Nat.one_mul]
    exact Nat.mod_eq_of_lt a.isLt
  left_distrib a b c := by
    apply Fin.ext
    change (a.val * ((b.val + c.val) % ell)) % ell =
           ((a.val * b.val) % ell + (a.val * c.val) % ell) % ell
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

/-- The finite cyclic group `ℤ/ℓℤ` (for `ℓ ≥ 2`). -/
def ZModGroup (ell : Nat) (hell : 2 ≤ ell) : FinGroup where
  carrier := Fin ell
  one := ⟨0, by omega⟩
  mul a b := ⟨(a.val + b.val) % ell, Nat.mod_lt _ (by omega)⟩
  inv a := ⟨(ell - a.val % ell) % ell, Nat.mod_lt _ (by omega)⟩
  mul_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % ell + c.val) % ell = (a.val + (b.val + c.val) % ell) % ell
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul a := by
    apply Fin.ext
    change (0 + a.val) % ell = a.val
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt a.isLt
  mul_one a := by
    apply Fin.ext
    change (a.val + 0) % ell = a.val
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt a.isLt
  mul_inv a := by
    apply Fin.ext
    change (a.val + (ell - a.val % ell) % ell) % ell = 0
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
    have hle : a.val ≤ ell := Nat.le_of_lt a.isLt
    rw [Nat.add_sub_of_le hle, Nat.mod_self]
  inv_mul a := by
    apply Fin.ext
    change ((ell - a.val % ell) % ell + a.val) % ell = 0
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt]
    have hle : a.val ≤ ell := Nat.le_of_lt a.isLt
    rw [Nat.sub_add_cancel hle, Nat.mod_self]
  elems := List.finRange ell
  mem_elems g := List.mem_finRange g
  nodup_elems := List.nodup_finRange ell

/-- The trivial `(ℤ/ℓℤ)[ℤ/ℓℤ]`-module `ℤ/ℓℤ`. -/
def ZModTrivMod (ell : Nat) (hell : 2 ≤ ell) :
    RGMod (ZModRing ell hell) (ZModGroup ell hell) where
  carrier := (ZModRing ell hell).carrier
  zero := (ZModRing ell hell).zero
  add := (ZModRing ell hell).add
  neg := (ZModRing ell hell).neg
  smul := (ZModRing ell hell).mul
  act _ x := x
  add_assoc := (ZModRing ell hell).add_assoc
  add_comm := (ZModRing ell hell).add_comm
  zero_add := (ZModRing ell hell).zero_add
  add_neg := (ZModRing ell hell).add_neg
  smul_add := (ZModRing ell hell).left_distrib
  add_smul r s x := by
    rw [(ZModRing ell hell).mul_comm, (ZModRing ell hell).left_distrib,
        (ZModRing ell hell).mul_comm x r, (ZModRing ell hell).mul_comm x s]
  mul_smul := (ZModRing ell hell).mul_assoc
  one_smul := (ZModRing ell hell).one_mul
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl

/-- Main theorem for `mo-379448` (*$\ell$-adic cohomology of a quotient by group action*):
1. **Group Cohomology Contracting Homotopy & Vanishing (`s ≥ 1`)**: For any finite
   group `G`, commutative ring `R`, `R[G]`-module `M`, and degree `s : Nat` (i.e.
   cochain degree `s + 1 ≥ 1`), the averaging homotopy satisfies
   `coboundary M s (avgHomotopy M s f) g + avgHomotopy M (s + 1) (coboundary M (s + 1) f) g = |G| • f g`.
   Hence whenever `|G|` is a unit in `R`, every `(s + 1)`-cocycle is a coboundary
   (`H^{s+1}(G, M) = 0`, collapsing the Hochschild–Serre spectral sequence to `s = 0`).
2. **Direct Commutation of `G`-Invariants with Cohomology (`H^r((C^•)^G) ≅ H^r(C^•)^G`)**:
   For any `G`-equivariant cochain complex `C` with `|G| · invOrd = 1` in `R` and
   every degree `r`:
   - `reynolds` projects onto `(C^r)^G`, fixes `(C^r)^G`, and commutes with `d`;
   - **Injectivity**: a `G`-invariant cocycle that is a coboundary in `C^•` is already
     a coboundary in `(C^•)^G`;
   - **Surjectivity**: every cocycle `z ∈ C^r` whose cohomology class is `G`-invariant
     (`∀ g, IsComplexCoboundary C r (g • z - z)`) is cohomologous in `C^•` to a
     `G`-invariant cocycle `z' ∈ (C^r)^G` (namely `z' = reynolds (C.obj r) invOrd z`).
3. **Mod-`ℓ` Obstruction When `ℓ ∣ |G|`**: For every `ℓ ≥ 2`, there exists a
   1-cocycle `f : (Fin 1 → ℤ/ℓℤ) → ℤ/ℓℤ` for the trivial action that is NOT a
   1-coboundary (`H¹(ℤ/ℓℤ, ℤ/ℓℤ) ≠ 0`). -/
theorem main :
    -- (1) Contracting homotopy & vanishing of H^{s+1}(G, M) when |G| ∈ R^×
    (∀ (R : CommRingR) (G : FinGroup) (M : RGMod R G) (s : Nat)
      (f : (Fin (s + 1) → G.carrier) → M.carrier) (g : Fin (s + 1) → G.carrier),
      M.add (coboundary M s (avgHomotopy M s f) g)
            (avgHomotopy M (s + 1) (coboundary M (s + 1) f) g) =
      M.smul (R.ofNat G.order) (f g)) ∧
    (∀ (R : CommRingR) (G : FinGroup) (M : RGMod R G),
      IsUnitR R (R.ofNat G.order) →
      ∀ (s : Nat) (f : (Fin (s + 1) → G.carrier) → M.carrier),
        IsCocycle M (s + 1) f → IsCoboundary M s f) ∧
    -- (2) Direct commutation H^r((C^•)^G) ≅ H^r(C^•)^G via Reynolds projector
    (∀ (R : CommRingR) (G : FinGroup) (C : RGComplex R G) (invOrd : R.carrier),
      R.mul (R.ofNat G.order) invOrd = R.one →
      ∀ r : Nat,
        -- Reynolds projector properties
        (∀ x, IsGInv (C.obj r) (reynolds (C.obj r) invOrd x)) ∧
        (∀ x, IsGInv (C.obj r) x → reynolds (C.obj r) invOrd x = x) ∧
        (∀ x, C.d r (reynolds (C.obj r) invOrd x) = reynolds (C.obj (r + 1)) invOrd (C.d r x)) ∧
        -- Injectivity of H^r((C^•)^G) → H^r(C^•)^G
        (∀ z, IsGInv (C.obj r) z → IsComplexCoboundary C r z → IsInvCoboundary C r z) ∧
        -- Surjectivity of H^r((C^•)^G) → H^r(C^•)^G
        (∀ z, C.d r z = (C.obj (r + 1)).zero →
          (∀ g, IsComplexCoboundary C r ((C.obj r).sub ((C.obj r).act g z) z)) →
          ∃ z', IsGInv (C.obj r) z' ∧ C.d r z' = (C.obj (r + 1)).zero ∧
            IsComplexCoboundary C r ((C.obj r).sub z' z))) ∧
    -- (3) Mod-ℓ obstruction when ℓ ∣ |G|: H¹(ℤ/ℓℤ, ℤ/ℓℤ) ≠ 0 for all ℓ ≥ 2
    (∀ (ell : Nat) (hell : 2 ≤ ell),
      ∃ f : (Fin 1 → (ZModGroup ell hell).carrier) → (ZModTrivMod ell hell).carrier,
        IsCocycle (ZModTrivMod ell hell) 1 f ∧ ¬ IsCoboundary (ZModTrivMod ell hell) 0 f) := by
  sorry

end OMA.S_mo_379448
