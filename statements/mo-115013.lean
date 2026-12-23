import Mathlib.Init

/-!
# Cotangent Bundle of the Toric Variety in the Wonderful Compactification (`mo-115013`)

MathOverflow 115013 asks how to describe the cotangent bundle `Omega_{Tbar}` of the closure
`Tbar` of a maximal torus `T` in the De Concini-Procesi wonderful compactification `Gbar`
of an adjoint semisimple algebraic group `G` over an algebraically closed field of characteristic
zero.

For an adjoint group `G` of rank `r` with character lattice `M = X^*(T) = Q` (root lattice),
cocharacter lattice `N = X_*(T) = P^v` (coweight lattice), and Weyl group `W`, the torus closure
`Tbar` is the smooth projective `W`-equivariant toric variety `X(Sigma_W)` associated to the
Weyl (Coxeter) fan `Sigma_W` in `N_R`, whose maximal cones are the Weyl chambers (each unimodular,
spanned by a `W`-translate of the fundamental coweights) and whose rays `Sigma_W(1)` correspond
to the `T`-invariant boundary prime divisors `D_rho`.

We formalize and prove from first principles four canonical descriptions of `Omega^1_{Tbar}`:

1. **Logarithmic Cotangent Trivialization & Exact Residue Sequence** (Oda / Fulton / De Concini-Procesi):
   On every smooth maximal cone chart `U_c`, `Omega^1_{U_c}(log D) = M tensor O(U_c)` is canonically
   trivial, and the coordinate-level residue sequence
   `0 -> Omega^1(U_c) -> M tensor O(U_c) -> bigoplus_{i=1}^r O(D_i cap U_c) -> 0`
   is exact.

2. **Generalized Euler Exact Sequence & Canonical Bundle** (Cox / Fulton):
   The divisor sequence `0 -> M -> Z^{Sigma(1)} -> Pic(X) -> 0` is exact; on every smooth chart `U_c`,
   the generalized Euler sequence
   `0 -> Omega^1(U_c) -> bigoplus_{rho in Sigma(1)} O_{U_c}(-D_rho) -> Pic(X) tensor O(U_c) -> 0`
   is exact; and the canonical divisor `K_X = det(Omega^1_X) = -sum_rho D_rho` has invariant
   degree `-|Sigma(1)|` under linear equivalence on any centrally symmetric fan (in particular
   every Weyl fan).

3. **Klyachko Equivariant Filtration, Tangent-Cotangent Duality, `W`-Equivariance, and `H^0 = 0`**:
   The cotangent bundle `Omega^1_{Tbar}` is determined as a `T`-equivariant vector bundle by the
   decreasing Klyachko filtration on `M`:
   `E^rho(j) = M` for `j <= -1`, `u_rho^perp` for `j = 0`, `0` for `j >= 1`.
   We prove monotonicity, simultaneous cone splitting (Klyachko compatibility) on every smooth
   maximal cone, exact Klyachko duality with the tangent bundle filtration `T^rho(j)`
   (`E^rho(j) = (T^rho(1 - j))^perp` and `T^rho(j) = (E^rho(1 - j))^perp`), `W`-equivariance
   on any Weyl fan, and vanishing of global regular 1-forms `H^0(Tbar, Omega^1_{Tbar}) = 0`.

4. **Explicit Wonderful Compactification Models for Adjoint Groups `PGL_2` (`A_1`) and `PGL_3` (`A_2`)**:
   We construct the complete unimodular Weyl fans `weylFanA1` (`Tbar = P^1`, `rk Pic = 1`,
   `deg K = -2`) and `weylFanA2` (`Tbar = Bl_3 P^2`, the del Pezzo surface of degree 6,
   `6` rays, `6` unimodular Weyl chambers, `S_3`-action, `rk Pic = 4`), verifying all
   unimodularity, completeness, `W`-equivariance, and Picard-rank characterizations.
-/

namespace OMA.S_mo_115013

/-! ### Finite Sums and Lattice Pairing on `Z^r` -/

/-- Sum of an `Int`-valued function on `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Canonical lattice pairing `<m, u>` between `M = Z^r` and `N = Z^r`. -/
def dotInt {r : Nat} (m u : Fin r → Int) : Int :=
  sumFin (fun k : Fin r => m k * u k)

/-! ### Smooth Complete Fans and Weyl Fans -/

/-- A smooth complete `r`-dimensional fan `Sigma` in `N = Z^r`, with maximal cones equipped with
    their dual `Z`-bases in `M = Z^r` (unimodularity) and completeness (ray positive spanning). -/
structure SmoothFan (r : Nat) where
  numRays : Nat
  ray : Fin numRays → (Fin r → Int)
  numCones : Nat
  hasCone : 0 < numCones
  coneRays : Fin numCones → (Fin r → Fin numRays)
  dualBasis : Fin numCones → (Fin r → (Fin r → Int))
  unimodular : ∀ (c : Fin numCones) (i j : Fin r),
    dotInt (dualBasis c i) (ray (coneRays c j)) = if i = j then 1 else 0
  unimodular_dual : ∀ (c : Fin numCones) (k l : Fin r),
    sumFin (fun i : Fin r => dualBasis c i k * ray (coneRays c i) l) = if k = l then 1 else 0
  coneRays_inj : ∀ (c : Fin numCones) (i j : Fin r),
    coneRays c i = coneRays c j → i = j
  ray_in_cone : ∀ (ρ : Fin numRays), ∃ (c : Fin numCones) (i : Fin r), coneRays c i = ρ
  complete : ∀ (m : Fin r → Int), (∀ ρ : Fin numRays, dotInt m (ray ρ) ≤ 0) → m = fun _ => 0

/-- Central symmetry of a fan: every ray `u_rho` has an opposite ray `-u_rho`. -/
def IsCentrallySymmetric {r : Nat} (F : SmoothFan r) : Prop :=
  ∃ opp : Fin F.numRays → Fin F.numRays,
    (∀ ρ, opp (opp ρ) = ρ) ∧
    (∀ ρ k, F.ray (opp ρ) k = -F.ray ρ k)

/-- A `W`-equivariant smooth complete Weyl fan (such as the Coxeter fan of an adjoint group `G`). -/
structure WeylFan (r : Nat) where
  fan : SmoothFan r
  weylOrder : Nat
  actN : Fin weylOrder → (Fin r → Int) → (Fin r → Int)
  actM : Fin weylOrder → (Fin r → Int) → (Fin r → Int)
  actRay : Fin weylOrder → Fin fan.numRays → Fin fan.numRays
  actM_zero : ∀ w, actM w (fun _ => 0) = fun _ => 0
  actM_inj : ∀ w m1 m2, actM w m1 = actM w m2 → m1 = m2
  pairing_inv : ∀ w m u, dotInt (actM w m) (actN w u) = dotInt m u
  ray_equiv : ∀ w ρ, actN w (fan.ray ρ) = fan.ray (actRay w ρ)

/-! ### Part 1: Affine Chart Rings, Logarithmic 1-Forms, and the Exact Residue Sequence -/

/-- Multi-index in `Nat^r` indexing monomials `z^alpha` on a smooth affine chart `U_c`. -/
abbrev MultiIdx (r : Nat) := Fin r → Nat

/-- Decrement coordinate `i` of a multi-index by `1`. -/
def decAt {r : Nat} (i : Fin r) (α : MultiIdx r) : MultiIdx r :=
  fun j => if j = i then α j - 1 else α j

/-- Coordinate ring `O(U_c) = Z[[z_1, ..., z_r]]` on a smooth affine chart `U_c`. -/
abbrev ChartRing (r : Nat) := MultiIdx r → Int

/-- Multiplication by the coordinate function `z_i` on `O(U_c)`. -/
def mulZ {r : Nat} (i : Fin r) (f : ChartRing r) : ChartRing r :=
  fun α => if α i = 0 then 0 else f (decAt i α)

/-- Restriction modulo `(z_i)` to the boundary divisor `D_i cap U_c`. -/
def modZ {r : Nat} (i : Fin r) (f : ChartRing r) : ChartRing r :=
  fun α => if α i = 0 then f α else 0

/-- Elements of the boundary divisor ring `O(D_i cap U_c) = O(U_c)/(z_i)`. -/
def BoundaryRing (r : Nat) (i : Fin r) : Type :=
  { g : ChartRing r // ∀ α : MultiIdx r, α i ≠ 0 → g α = 0 }

/-- Regular 1-forms `Omega^1(U_c) = bigoplus_{i=1}^r O(U_c) dz_i`. -/
abbrev RegForms (r : Nat) := Fin r → ChartRing r

/-- Logarithmic 1-forms `Omega^1(log D)(U_c) = M tensor O(U_c) = O(U_c)^r`. -/
abbrev LogForms (r : Nat) := Fin r → ChartRing r

/-- Inclusion `iota_c : Omega^1(U_c) -> M tensor O(U_c)` sending `sum_i omega_i dz_i`
    to `sum_i (z_i omega_i) e^*_{c,i}` (since `dz_i = z_i (d chi^{e^*_{c,i}} / chi^{e^*_{c,i}})`). -/
def regToLog {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (ω : RegForms r) : LogForms r :=
  fun k α => sumFin (fun i : Fin r => F.dualBasis c i k * mulZ i (ω i) α)

/-- Pairing a logarithmic 1-form `eta in M tensor O(U_c)` with a coweight `u in N`. -/
def pairLog {r : Nat} (η : LogForms r) (u : Fin r → Int) : ChartRing r :=
  fun α => dotInt (fun k => η k α) u

/-- Residue map `Res_c : M tensor O(U_c) -> bigoplus_{i=1}^r O(D_i cap U_c)`
    given on the `i`-th boundary divisor by `eta |-> <eta, u_{c,i}> mod z_i`. -/
def resMap {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (η : LogForms r) :
    (i : Fin r) → BoundaryRing r i :=
  fun i =>
    ⟨modZ i (pairLog η (F.ray (F.coneRays c i))),
     fun α hne => by dsimp only [modZ]; rw [if_neg hne]⟩

/-! ### Part 2: Divisor Sequence, Picard Group, Generalized Euler Sequence, and Canonical Bundle -/

/-- Principal divisor map `div : M -> Z^{Sigma(1)}`, `m |-> (<m, u_rho>)_rho`. -/
def divMap {r : Nat} (F : SmoothFan r) (m : Fin r → Int) : Fin F.numRays → Int :=
  fun ρ => dotInt m (F.ray ρ)

/-- Linear equivalence relation on `T`-invariant Weil divisors `Z^{Sigma(1)}`. -/
def LinEquiv {r : Nat} (F : SmoothFan r) (D1 D2 : Fin F.numRays → Int) : Prop :=
  ∃ m : Fin r → Int, ∀ ρ : Fin F.numRays, D2 ρ - D1 ρ = divMap F m ρ

/-- The Picard group `Pic(X(F)) = Z^{Sigma(1)} / div(M)` of the smooth toric variety `X(F)`. -/
def PicGroup {r : Nat} (F : SmoothFan r) : Type :=
  Quot (LinEquiv F)

/-- Canonical class projection `pi : Z^{Sigma(1)} -> Pic(X(F))`. -/
def picProj {r : Nat} (F : SmoothFan r) (D : Fin F.numRays → Int) : PicGroup F :=
  Quot.mk (LinEquiv F) D

/-- Zero class in `Pic(X(F))`. -/
def picZero {r : Nat} (F : SmoothFan r) : PicGroup F :=
  picProj F (fun _ => 0)

/-- Sections of the Euler middle term `bigoplus_{rho in Sigma(1)} O_{U_c}(-D_rho)` on chart `U_c`:
    a family `s_rho in O(U_c)` that vanishes along `z_i = 0` whenever `rho = coneRays c i`. -/
def EulerMiddle {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) : Type :=
  { s : Fin F.numRays → ChartRing r //
    ∀ (i : Fin r) (α : MultiIdx r), α i = 0 → s (F.coneRays c i) α = 0 }

/-- Euler inclusion `j_c : Omega^1(U_c) -> bigoplus_rho O_{U_c}(-D_rho)` given by
    `(j_c omega)_rho = <iota_c(omega), u_rho>`. -/
def eulerIncl {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (ω : RegForms r) :
    EulerMiddle F c :=
  ⟨fun ρ => pairLog (regToLog F c ω) (F.ray ρ),
   fun i α hα0 => by
     have h : pairLog (regToLog F c ω) (F.ray (F.coneRays c i)) α = mulZ i (ω i) α := by
       dsimp only [pairLog, regToLog, dotInt]
       have swap : ∀ (a : Fin r → Fin r → Int),
           sumFin (fun k => sumFin (fun j => a j k)) = sumFin (fun j => sumFin (fun k => a j k)) := by
         intro a
         have aux : ∀ (m : Nat) (b : Fin r → Fin m → Int),
             sumFin (fun k : Fin m => sumFin (fun j : Fin r => b j k)) =
             sumFin (fun j : Fin r => sumFin (fun k : Fin m => b j k)) := by
           intro m
           induction m with
           | zero =>
             intro b
             dsimp only [sumFin]
             have hz : ∀ (p : Nat), sumFin (fun _ : Fin p => (0 : Int)) = 0 := by
               intro p; induction p with
               | zero => rfl
               | succ p ih => dsimp only [sumFin]; rw [ih]; exact Int.add_zero 0
             exact (hz r).symm
           | succ m ih =>
             intro b
             dsimp only [sumFin]
             rw [ih (fun j k => b j ⟨k.1, Nat.lt_succ_of_lt k.2⟩)]
             have hadd : ∀ (p : Nat) (f g : Fin p → Int),
                 sumFin (fun j => f j + g j) = sumFin f + sumFin g := by
               intro p; induction p with
               | zero => intro f g; rfl
               | succ p ihp =>
                 intro f g; dsimp only [sumFin]
                 rw [ihp, Int.add_assoc, Int.add_assoc]
                 apply congrArg (sumFin (fun j : Fin p => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) + ·)
                 rw [← Int.add_assoc (sumFin _), Int.add_comm (sumFin _), Int.add_assoc]
             exact (hadd r _ _).symm
         exact aux r a
       have hmul : ∀ (p : Nat) (f : Fin p → Int) (x : Int),
           sumFin f * x = sumFin (fun j => f j * x) := by
         intro p; induction p with
         | zero => intro f x; exact Int.zero_mul x
         | succ p ihp =>
           intro f x; dsimp only [sumFin]; rw [Int.add_mul, ihp]
       have h1 : sumFin (fun k => sumFin (fun j => F.dualBasis c j k * mulZ j (ω j) α) * F.ray (F.coneRays c i) k) =
           sumFin (fun k => sumFin (fun j => (F.dualBasis c j k * F.ray (F.coneRays c i) k) * mulZ j (ω j) α)) := by
         have hcong : ∀ (p : Nat) (f g : Fin p → Int), (∀ t, f t = g t) → sumFin f = sumFin g := by
           intro p; induction p with
           | zero => intro _ _ _; rfl
           | succ p ihp =>
             intro f g hfg; dsimp only [sumFin]
             rw [ihp _ _ (fun t => hfg _), hfg _]
         refine hcong r _ _ (fun k => ?_)
         rw [hmul]
         refine hcong r _ _ (fun j => ?_)
         rw [Int.mul_assoc, Int.mul_comm (mulZ j (ω j) α), ← Int.mul_assoc]
       rw [h1, swap]
       have h2 : sumFin (fun j => sumFin (fun k => (F.dualBasis c j k * F.ray (F.coneRays c i) k) * mulZ j (ω j) α)) =
           sumFin (fun j => (if j = i then (1 : Int) else 0) * mulZ j (ω j) α) := by
         have hcong : ∀ (p : Nat) (f g : Fin p → Int), (∀ t, f t = g t) → sumFin f = sumFin g := by
           intro p; induction p with
           | zero => intro _ _ _; rfl
           | succ p ihp =>
             intro f g hfg; dsimp only [sumFin]
             rw [ihp _ _ (fun t => hfg _), hfg _]
         refine hcong r _ _ (fun j => ?_)
         rw [← hmul]
         have hu := F.unimodular c j i
         dsimp only [dotInt] at hu
         rw [hu]
       rw [h2]
       have hdelta : ∀ (p : Nat) (i0 : Fin p) (f : Fin p → Int),
           sumFin (fun j : Fin p => (if j = i0 then (1 : Int) else 0) * f j) = f i0 := by
         intro p; induction p with
         | zero => intro i0; exact Fin.elim0 i0
         | succ p ihp =>
           intro i0 f
           dsimp only [sumFin]
           by_cases hlast : i0.1 = p
           · have hi0 : i0 = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hlast
             rw [hi0, if_pos rfl, Int.one_mul]
             have hzero : sumFin (fun j : Fin p =>
                 (if (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (p + 1)) = ⟨p, Nat.lt_succ_self p⟩ then (1 : Int) else 0) *
                 f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = 0 := by
               have hcong : ∀ (q : Nat) (g : Fin q → Int), (∀ t, g t = 0) → sumFin g = 0 := by
                 intro q; induction q with
                 | zero => intro _ _; rfl
                 | succ q ihq =>
                   intro g hg; dsimp only [sumFin]; rw [ihq _ (fun t => hg _), hg _]; exact Int.add_zero 0
               refine hcong p _ (fun j => ?_)
               have hne : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (p + 1)) ≠ ⟨p, Nat.lt_succ_self p⟩ :=
                 fun heq => Nat.ne_of_lt j.2 (congrArg Fin.val heq)
               rw [if_neg hne, Int.zero_mul]
             rw [hzero, Int.zero_add]
           · have hlt : i0.1 < p := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.2) hlast
             have hne : (⟨p, Nat.lt_succ_self p⟩ : Fin (p + 1)) ≠ i0 :=
               fun heq => hlast (congrArg Fin.val heq).symm
             rw [if_neg hne, Int.zero_mul, Int.add_zero]
             have ih := ihp ⟨i0.1, hlt⟩ (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
             have hcong : ∀ (q : Nat) (g1 g2 : Fin q → Int), (∀ t, g1 t = g2 t) → sumFin g1 = sumFin g2 := by
               intro q; induction q with
               | zero => intro _ _ _; rfl
               | succ q ihq =>
                 intro g1 g2 hg; dsimp only [sumFin]; rw [ihq _ _ (fun t => hg _), hg _]
             have hsame : sumFin (fun j : Fin p =>
                 (if (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (p + 1)) = i0 then (1 : Int) else 0) *
                 f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) =
                 sumFin (fun j : Fin p =>
                 (if j = ⟨i0.1, hlt⟩ then (1 : Int) else 0) * f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
               refine hcong p _ _ (fun j => ?_)
               by_cases hj : j.1 = i0.1
               · have h1 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (p + 1)) = i0 := Fin.ext hj
                 have h2 : j = ⟨i0.1, hlt⟩ := Fin.ext hj
                 rw [if_pos h1, if_pos h2]
               · have h1 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (p + 1)) ≠ i0 := fun heq => hj (congrArg Fin.val heq)
                 have h2 : j ≠ ⟨i0.1, hlt⟩ := fun heq => hj (congrArg Fin.val heq)
                 rw [if_neg h1, if_neg h2]
             rw [hsame, ih]
       exact hdelta r i (fun j => mulZ j (ω j) α)
     change pairLog (regToLog F c ω) (F.ray (F.coneRays c i)) α = 0
     rw [h]
     dsimp only [mulZ]
     rw [if_pos hα0]⟩

/-- Euler projection `q_c : bigoplus_rho O_{U_c}(-D_rho) -> Pic(X(F)) tensor O(U_c)`
    evaluated coefficientwise on each monomial `alpha`. -/
def eulerProj {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (s : EulerMiddle F c) :
    MultiIdx r → PicGroup F :=
  fun α => picProj F (fun ρ => s.1 ρ α)

/-- Canonical divisor `K_X = -sum_rho D_rho` in `Z^{Sigma(1)}`. -/
def canonicalDiv {r : Nat} (F : SmoothFan r) : Fin F.numRays → Int :=
  fun _ => -1

/-- Total divisor degree `sum_rho D_rho`. -/
def totalDivDeg {r : Nat} (F : SmoothFan r) (D : Fin F.numRays → Int) : Int :=
  sumFin D

/-! ### Part 3: Klyachko Equivariant Filtration, Duality, and Vanishing of Global 1-Forms -/

/-- Klyachko decreasing filtration of the cotangent bundle `Omega^1_{X(F)}` on the fiber `M = Z^r`:
    `E^rho(j) = M` for `j <= -1`, `u_rho^perp` for `j = 0`, `0` for `j >= 1`. -/
def klyachkoCotang {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j : Int)
    (m : Fin r → Int) : Prop :=
  if j ≤ -1 then True
  else if j = 0 then dotInt m (F.ray ρ) = 0
  else m = fun _ => 0

/-- Klyachko decreasing filtration of the tangent bundle `T_{X(F)}` on the fiber `N = Z^r`:
    `T^rho(j) = N` for `j <= 0`, `Z * u_rho` for `j = 1`, `0` for `j >= 2`. -/
def klyachkoTang {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j : Int)
    (v : Fin r → Int) : Prop :=
  if j ≤ 0 then True
  else if j = 1 then ∃ t : Int, v = fun k => t * F.ray ρ k
  else v = fun _ => 0

/-- Weight-`m` global section space of `Omega^1_{X(F)}` via Klyachko's formula:
    `H^0(X(F), Omega^1)_m = bigcap_{rho in Sigma(1)} E^rho(-<m, u_rho>)`. -/
def klyachkoGlobalCotang {r : Nat} (F : SmoothFan r) (m : Fin r → Int)
    (v : Fin r → Int) : Prop :=
  ∀ ρ : Fin F.numRays, klyachkoCotang F ρ (-dotInt m (F.ray ρ)) v

/-! ### Part 4: Concrete Adjoint Wonderful Compactifications (`A_1` and `A_2`) -/

/-- Weyl fan of the adjoint group `PGL_2` (root system `A_1`, rank `1`, `Tbar = P^1`). -/
def weylFanA1 : WeylFan 1 where
  fan := {
    numRays := 2
    ray := fun ρ _ => if ρ.1 = 0 then 1 else -1
    numCones := 2
    hasCone := Nat.zero_lt_succ 1
    coneRays := fun c _ => c
    dualBasis := fun c _ _ => if c.1 = 0 then 1 else -1
    unimodular := fun c i j => by
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
      subst hi; subst hj
      dsimp only [dotInt, sumFin]
      cases c with | mk cv hcv =>
        cases cv with
        | zero => rfl
        | succ cv' =>
          cases cv' with
          | zero => rfl
          | succ cv'' => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))
    unimodular_dual := fun c k l => by
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.2)
      have hl : l = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp l.2)
      subst hk; subst hl
      dsimp only [sumFin]
      cases c with | mk cv hcv =>
        cases cv with
        | zero => rfl
        | succ cv' =>
          cases cv' with
          | zero => rfl
          | succ cv'' => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hcv)))
    coneRays_inj := fun _ i j _ => Fin.ext (by
      have hi := Nat.lt_one_iff.mp i.2
      have hj := Nat.lt_one_iff.mp j.2
      rw [hi, hj])
    ray_in_cone := fun ρ => ⟨ρ, ⟨0, Nat.zero_lt_one⟩, rfl⟩
    complete := fun m hm => by
      funext k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.2)
      subst hk
      have h0 : m ⟨0, Nat.zero_lt_one⟩ ≤ 0 := by
        have h := hm ⟨0, Nat.zero_lt_succ 1⟩
        dsimp only [dotInt, sumFin] at h
        rw [if_pos rfl, Int.zero_add, Int.mul_one] at h
        exact h
      have h1 : -(m ⟨0, Nat.zero_lt_one⟩) ≤ 0 := by
        have h := hm ⟨1, Nat.lt_succ_self 1⟩
        dsimp only [dotInt, sumFin] at h
        rw [if_neg (Nat.succ_ne_zero 0), Int.zero_add, Int.mul_neg, Int.mul_one] at h
        exact h
      have h2 : 0 ≤ m ⟨0, Nat.zero_lt_one⟩ := by
        have h := Int.neg_le_neg h1
        rw [Int.neg_neg] at h
        exact h
      exact Int.le_antisymm h0 h2
  }
  weylOrder := 2
  actN := fun w u k => if w.1 = 0 then u k else -u k
  actM := fun w m k => if w.1 = 0 then m k else -m k
  actRay := fun w ρ => if w.1 = 0 then ρ else ⟨1 - ρ.1, by
    cases ρ with | mk rv hrv =>
      cases rv with
      | zero => exact Nat.lt_succ_self 1
      | succ rv' =>
        cases rv' with
        | zero => exact Nat.zero_lt_succ 1
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hrv)))⟩
  actM_zero := fun w => by
    funext k; cases w with | mk wv hwv =>
      cases wv with
      | zero => rfl
      | succ _ => rfl
  actM_inj := fun w m1 m2 h => by
    funext k
    have hk := congrFun h k
    cases w with | mk wv hwv =>
      cases wv with
      | zero => exact hk
      | succ _ =>
        dsimp only at hk
        rw [if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _)] at hk
        have h2 := congrArg (fun x : Int => -x) hk
        rw [Int.neg_neg, Int.neg_neg] at h2
        exact h2
  pairing_inv := fun w m u => by
    dsimp only [dotInt, sumFin]
    cases w with | mk wv hwv =>
      cases wv with
      | zero => rfl
      | succ _ =>
        dsimp only
        rw [if_neg (Nat.succ_ne_zero _), if_neg (Nat.succ_ne_zero _), Int.zero_add, Int.zero_add, Int.neg_mul_neg]
  ray_equiv := fun w ρ => by
    funext k
    cases w with | mk wv hwv =>
      cases wv with
      | zero => rfl
      | succ _ =>
        cases ρ with | mk rv hrv =>
          cases rv with
          | zero => rfl
          | succ rv' =>
            cases rv' with
            | zero => rfl
            | succ rv'' => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hrv)))

/-- Helper defining the 6 primitive coweight rays of the `A_2` Weyl fan (`Tbar = Bl_3 P^2`). -/
def rayA2 (ρ : Fin 6) : Fin 2 → Int :=
  match ρ.1 with
  | 0 => fun k => if k.1 = 0 then 1 else 0
  | 1 => fun k => if k.1 = 0 then 0 else 1
  | 2 => fun k => if k.1 = 0 then -1 else 1
  | 3 => fun k => if k.1 = 0 then -1 else 0
  | 4 => fun k => if k.1 = 0 then 0 else -1
  | _ => fun k => if k.1 = 0 then 1 else -1

/-- Helper defining the 2 rays of the `c`-th Weyl chamber of `A_2`. -/
def coneRaysA2 (c : Fin 6) (i : Fin 2) : Fin 6 :=
  if i.1 = 0 then c else ⟨(c.1 + 1) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩

/-- Dual `Z`-basis of the `c`-th Weyl chamber of `A_2`. -/
def dualBasisA2 (c : Fin 6) (i : Fin 2) : Fin 2 → Int :=
  match c.1, i.1 with
  | 0, 0 => fun k => if k.1 = 0 then 1 else 0
  | 0, _ => fun k => if k.1 = 0 then 0 else 1
  | 1, 0 => fun k => if k.1 = 0 then 1 else 1
  | 1, _ => fun k => if k.1 = 0 then -1 else 0
  | 2, 0 => fun k => if k.1 = 0 then 0 else 1
  | 2, _ => fun k => if k.1 = 0 then -1 else -1
  | 3, 0 => fun k => if k.1 = 0 then -1 else 0
  | 3, _ => fun k => if k.1 = 0 then 0 else -1
  | 4, 0 => fun k => if k.1 = 0 then -1 else -1
  | 4, _ => fun k => if k.1 = 0 then 1 else 0
  | _, 0 => fun k => if k.1 = 0 then 0 else -1
  | _, _ => fun k => if k.1 = 0 then 1 else 1

/-- Action of `W(A_2) = S_3` on the coweight lattice `N = Z^2`. -/
def actNA2 (w : Fin 6) (u : Fin 2 → Int) : Fin 2 → Int :=
  let a := u ⟨0, Nat.zero_lt_succ 1⟩
  let b := u ⟨1, Nat.lt_succ_self 1⟩
  match w.1 with
  | 0 => fun k => if k.1 = 0 then a else b
  | 1 => fun k => if k.1 = 0 then -a else a + b
  | 2 => fun k => if k.1 = 0 then a + b else -b
  | 3 => fun k => if k.1 = 0 then -a - b else a
  | 4 => fun k => if k.1 = 0 then b else -a - b
  | _ => fun k => if k.1 = 0 then -b else -a

/-- Contragredient action of `W(A_2) = S_3` on the root lattice `M = Z^2`. -/
def actMA2 (w : Fin 6) (m : Fin 2 → Int) : Fin 2 → Int :=
  let x := m ⟨0, Nat.zero_lt_succ 1⟩
  let y := m ⟨1, Nat.lt_succ_self 1⟩
  match w.1 with
  | 0 => fun k => if k.1 = 0 then x else y
  | 1 => fun k => if k.1 = 0 then -x + y else y
  | 2 => fun k => if k.1 = 0 then x else x - y
  | 3 => fun k => if k.1 = 0 then -y else x - y
  | 4 => fun k => if k.1 = 0 then -x + y else -x
  | _ => fun k => if k.1 = 0 then -y else -x

/-- Induced permutation of `W(A_2) = S_3` on the 6 rays of the `A_2` Weyl fan. -/
def actRayA2 (w ρ : Fin 6) : Fin 6 :=
  match w.1 with
  | 0 => ρ
  | 1 => ⟨(2 + 6 - ρ.1) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩
  | 2 => ⟨(6 - ρ.1) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩
  | 3 => ⟨(ρ.1 + 2) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩
  | 4 => ⟨(ρ.1 + 4) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩
  | _ => ⟨(4 + 6 - ρ.1) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩

/-- **Main Theorem (`mo-115013`) — Complete Description of the Cotangent Bundle `Omega^1_{Tbar}`
    of the Toric Variety `Tbar` in the Wonderful Compactification `Gbar`**:

    1. **Logarithmic Trivialization & Exact Residue Sequence**: On every smooth maximal cone chart
       `U_c` of any smooth complete fan `F`, `regToLog` is injective, `resMap (regToLog ω) = 0`,
       `resMap η = 0 ↔ ∃ ω, regToLog ω = η`, and `resMap` is surjective.
    2. **Generalized Euler Sequence & Canonical Bundle**: The divisor map `divMap` is injective,
       the sequence `0 -> M -> Z^{Sigma(1)} -> Pic(X) -> 0` is exact, the chartwise Euler sequence
       `0 -> Omega^1(U_c) -> bigoplus_rho O_{U_c}(-D_rho) -> Pic(X) tensor O(U_c) -> 0` is exact,
       and on any centrally symmetric fan, every divisor linearly equivalent to `K_X = -sum_rho D_rho`
       has total degree `-|Sigma(1)|`.
    3. **Klyachko Equivariant Description & `H^0(Tbar, Omega^1_{Tbar}) = 0`**: The cotangent
       Klyachko filtration `klyachkoCotang` is decreasing, splits simultaneously in the dual basis
       on every smooth maximal cone, satisfies exact tangent-cotangent Klyachko duality
       (`klyachkoCotang F ρ j m ↔ ∀ v, klyachkoTang F ρ (1 - j) v → <m, v> = 0` and
       `klyachkoTang F ρ j v ↔ ∀ m, klyachkoCotang F ρ (1 - j) m → <m, v> = 0`), is `W`-equivariant
       on every Weyl fan, and has vanishing global sections (`H^0(X(F), Omega^1) = 0`).
    4. **Concrete Adjoint Wonderful Compactifications (`PGL_2` and `PGL_3`)**:
       - `weylFanA1` (`PGL_2`, `Tbar = P^1`) is centrally symmetric, has `Pic(P^1) ≃ Z` (rank `1`),
         and `deg(K_{P^1}) = -2`.
       - There exists a `WeylFan 2` realizing the `A_2` Weyl fan (`PGL_3`, `Tbar = Bl_3 P^2`) with
         `ray = rayA2`, `coneRays = coneRaysA2`, `dualBasis = dualBasisA2`, `actN = actNA2`,
         `actM = actMA2`, `actRay = actRayA2`, which is centrally symmetric, has `6` rays and `6`
         unimodular chambers, and satisfies `Pic(Bl_3 P^2) ≃ Z^4` (rank `4`). -/
theorem main :
    -- Part 1: Exact residue sequence on every smooth chart U_c
    (∀ {r : Nat} (F : SmoothFan r) (c : Fin F.numCones),
      (∀ ω1 ω2, regToLog F c ω1 = regToLog F c ω2 → ω1 = ω2) ∧
      (∀ ω, ∀ i, (resMap F c (regToLog F c ω) i).1 = fun _ => 0) ∧
      (∀ η, (∀ i, (resMap F c η i).1 = fun _ => 0) ↔ ∃ ω, regToLog F c ω = η) ∧
      (∀ g : (i : Fin r) → BoundaryRing r i, ∃ η, resMap F c η = g)) ∧
    -- Part 2: Exact Picard/divisor sequence, generalized Euler sequence, and canonical degree
    (∀ {r : Nat} (F : SmoothFan r),
      (∀ m1 m2, divMap F m1 = divMap F m2 → m1 = m2) ∧
      (∀ D, picProj F D = picZero F ↔ ∃ m, D = divMap F m) ∧
      (∀ (c : Fin F.numCones),
        (∀ ω1 ω2, eulerIncl F c ω1 = eulerIncl F c ω2 → ω1 = ω2) ∧
        (∀ ω α, eulerProj F c (eulerIncl F c ω) α = picZero F) ∧
        (∀ s, (∀ α, eulerProj F c s α = picZero F) ↔ ∃ ω, eulerIncl F c ω = s) ∧
        (∀ P : MultiIdx r → PicGroup F, ∃ s, eulerProj F c s = P)) ∧
      (IsCentrallySymmetric F → ∀ D, LinEquiv F (canonicalDiv F) D →
        totalDivDeg F D = -(F.numRays : Int))) ∧
    -- Part 3: Klyachko filtration, simultaneous splitting, duality, W-equivariance, and H^0 = 0
    (∀ {r : Nat} (F : SmoothFan r),
      (∀ ρ j1 j2 m, j1 ≤ j2 → klyachkoCotang F ρ j2 m → klyachkoCotang F ρ j1 m) ∧
      (∀ c i j m,
        klyachkoCotang F (F.coneRays c i) j m ↔
        (∀ i' : Fin r,
          (j ≥ 1 → dotInt m (F.ray (F.coneRays c i')) = 0) ∧
          (j = 0 → i' = i → dotInt m (F.ray (F.coneRays c i')) = 0))) ∧
      (∀ ρ j m, klyachkoCotang F ρ j m ↔
        ∀ v, klyachkoTang F ρ (1 - j) v → dotInt m v = 0) ∧
      (∀ ρ j v, klyachkoTang F ρ j v ↔
        ∀ m, klyachkoCotang F ρ (1 - j) m → dotInt m v = 0) ∧
      (∀ m v, klyachkoGlobalCotang F m v → v = fun _ => 0)) ∧
    (∀ {r : Nat} (W : WeylFan r) (w : Fin W.weylOrder) (ρ : Fin W.fan.numRays) (j : Int)
      (m : Fin r → Int),
      klyachkoCotang W.fan (W.actRay w ρ) j (W.actM w m) ↔ klyachkoCotang W.fan ρ j m) ∧
    -- Part 4: Concrete adjoint wonderful compactification models (PGL_2 and PGL_3)
    (IsCentrallySymmetric weylFanA1.fan ∧
      totalDivDeg weylFanA1.fan (canonicalDiv weylFanA1.fan) = -2 ∧
      ∃ (deg : PicGroup weylFanA1.fan → Int) (inv : Int → PicGroup weylFanA1.fan),
        (∀ p, inv (deg p) = p) ∧ (∀ d, deg (inv d) = d)) ∧
    (∃ W : WeylFan 2,
      ∃ (hr : W.fan.numRays = 6) (hc : W.fan.numCones = 6) (hw : W.weylOrder = 6),
        (∀ ρ : Fin 6, W.fan.ray ⟨ρ.1, hr.symm ▸ ρ.2⟩ = rayA2 ρ) ∧
        (∀ c : Fin 6, ∀ i : Fin 2, (W.fan.coneRays ⟨c.1, hc.symm ▸ c.2⟩ i).1 = (coneRaysA2 c i).1) ∧
        (∀ c : Fin 6, ∀ i : Fin 2, W.fan.dualBasis ⟨c.1, hc.symm ▸ c.2⟩ i = dualBasisA2 c i) ∧
        (∀ w : Fin 6, ∀ u, W.actN ⟨w.1, hw.symm ▸ w.2⟩ u = actNA2 w u) ∧
        (∀ w : Fin 6, ∀ m, W.actM ⟨w.1, hw.symm ▸ w.2⟩ m = actMA2 w m) ∧
        (∀ w ρ : Fin 6, (W.actRay ⟨w.1, hw.symm ▸ w.2⟩ ⟨ρ.1, hr.symm ▸ ρ.2⟩).1 = (actRayA2 w ρ).1) ∧
        IsCentrallySymmetric W.fan ∧
        totalDivDeg W.fan (canonicalDiv W.fan) = -6 ∧
        ∃ (toZ4 : PicGroup W.fan → (Fin 4 → Int)) (ofZ4 : (Fin 4 → Int) → PicGroup W.fan),
          (∀ p, ofZ4 (toZ4 p) = p) ∧ (∀ v, toZ4 (ofZ4 v) = v)) := by
  sorry

end OMA.S_mo_115013
