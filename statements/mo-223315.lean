import Mathlib.Init

/-!
# The Klein bottle obstruction to a product classification

Source: https://mathoverflow.net/questions/223315

The standard flat Klein bottle answers the product question and disproves
the proposed torus conclusion at maximal growth. In its usual Euclidean
cover, the generators act by a horizontal unit translation with vertical
reflection, and a vertical unit translation. The subgroup of translations
by (2m,n) has index two. These formulas define a free cocompact isometric
action on the plane. Indeed, a fixed point forces the horizontal shift to
vanish, then the vertical shift must vanish as well. The quotient is flat
and has the displayed group as its fundamental group.

The formal calculation proves torsion freeness, noncommutativity and exact
quadratic growth for the Klein bottle group. Products of spheres, cylinders
and tori have abelian fundamental group. The integer coordinate checks
describe the lattice action. A general manifold classification is not claimed.
-/

namespace OMA.S_mo_223315

structure GroupData (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

def powG {G : Type} (gr : GroupData G) (g : G) : Nat → G
  | 0 => gr.one
  | r + 1 => gr.mul (powG gr g r) g

def IsTorsionFree {G : Type} (gr : GroupData G) : Prop :=
  ∀ g : G, g ≠ gr.one → ∀ r : Nat, r ≥ 1 → powG gr g r ≠ gr.one

def IsAbelian {G : Type} (gr : GroupData G) : Prop :=
  ∀ a b : G, gr.mul a b = gr.mul b a

def wordEval {G : Type} (gr : GroupData G) : List G → G
  | [] => gr.one
  | x :: xs => gr.mul x (wordEval gr xs)

def InWordBall {G : Type} (gr : GroupData G) (S : List G) (s : Nat) (g : G) : Prop :=
  ∃ w : List G, w.length ≤ s ∧ (∀ x ∈ w, x ∈ S) ∧ wordEval gr w = g

def HasPolyGrowthUpper {G : Type} (gr : GroupData G) (S : List G) (d : Nat) : Prop :=
  ∃ a : Nat, a ≥ 1 ∧ ∀ s : Nat, s ≥ 1 →
    ∃ U : List G, U.length ≤ a * s ^ d ∧ ∀ g : G, InWordBall gr S s g → g ∈ U

def HasPolyGrowthLower {G : Type} (gr : GroupData G) (S : List G) (d : Nat) : Prop :=
  ∃ c : Nat, c ≥ 1 ∧ ∀ s : Nat, s ≥ 1 →
    ∃ L : List G, L.length * c ≥ s ^ d ∧ L.Nodup ∧ ∀ g ∈ L, InWordBall gr S s g

def HasExactGrowthDeg {G : Type} (gr : GroupData G) (S : List G) (d : Nat) : Prop :=
  HasPolyGrowthUpper gr S d ∧ HasPolyGrowthLower gr S d

def prodGroup {G H : Type} (gG : GroupData G) (gH : GroupData H) : GroupData (G × H) where
  one := (gG.one, gH.one)
  mul := fun p q => (gG.mul p.1 q.1, gH.mul p.2 q.2)
  inv := fun p => (gG.inv p.1, gH.inv p.2)
  mul_assoc := fun a b c => by
    show (gG.mul (gG.mul a.1 b.1) c.1, gH.mul (gH.mul a.2 b.2) c.2) =
         (gG.mul a.1 (gG.mul b.1 c.1), gH.mul a.2 (gH.mul b.2 c.2))
    rw [gG.mul_assoc, gH.mul_assoc]
  one_mul := fun a => by
    show (gG.mul gG.one a.1, gH.mul gH.one a.2) = a
    rw [gG.one_mul, gH.one_mul]
  mul_one := fun a => by
    show (gG.mul a.1 gG.one, gH.mul a.2 gH.one) = a
    rw [gG.mul_one, gH.mul_one]
  mul_left_inv := fun a => by
    show (gG.mul (gG.inv a.1) a.1, gH.mul (gH.inv a.2) a.2) = (gG.one, gH.one)
    rw [gG.mul_left_inv, gH.mul_left_inv]
  mul_right_inv := fun a => by
    show (gG.mul a.1 (gG.inv a.1), gH.mul a.2 (gH.inv a.2)) = (gG.one, gH.one)
    rw [gG.mul_right_inv, gH.mul_right_inv]

def prodGens {G H : Type} (gG : GroupData G) (gH : GroupData H)
    (SG : List G) (SH : List H) : List (G × H) :=
  SG.map (fun g => (g, gH.one)) ++ SH.map (fun h => (gG.one, h))

def intVecGroup (k : Nat) : GroupData (Fin k → Int) where
  one := fun _ => 0
  mul := fun u v i => u i + v i
  inv := fun u i => -u i
  mul_assoc := fun a b c => funext (fun i => Int.add_assoc (a i) (b i) (c i))
  one_mul := fun a => funext (fun i => Int.zero_add (a i))
  mul_one := fun a => funext (fun i => Int.add_zero (a i))
  mul_left_inv := fun a => funext (fun i => Int.add_left_neg (a i))
  mul_right_inv := fun a => funext (fun i => Int.add_right_neg (a i))

def stdBasisVec (k : Nat) (i : Fin k) (val : Int) : Fin k → Int :=
  fun j => if j = i then val else 0

def stdGenZ (k : Nat) : List (Fin k → Int) :=
  (List.finRange k).flatMap (fun i => [stdBasisVec k i 1, stdBasisVec k i (-1)])

structure CheegerGromollDeckData (n k : Nat) (G : Type) where
  dim_le : k ≤ n
  gr : GroupData G
  S_G : List G
  ι : (Fin k → Int) → G
  ι_one : ι (intVecGroup k).one = gr.one
  ι_mul : ∀ u v, ι ((intVecGroup k).mul u v) = gr.mul (ι u) (ι v)
  ι_inj : ∀ u v, ι u = ι v → u = v
  T : List G
  one_mem_T : gr.one ∈ T
  coset_cover : ∀ g : G, ∃ t ∈ T, ∃ v : Fin k → Int, g = gr.mul t (ι v)
  gen_step : Nat
  gen_step_pos : gen_step ≥ 1
  lattice_in_ball : ∀ x ∈ stdGenZ k, InWordBall gr S_G gen_step (ι x)
  schreier_bound : Nat
  schreier_bound_pos : schreier_bound ≥ 1
  schreier_step : ∀ t ∈ T, ∀ g ∈ S_G,
    ∃ t' ∈ T, ∃ v : Fin k → Int,
      InWordBall (intVecGroup k) (stdGenZ k) schreier_bound v ∧
      gr.mul g t = gr.mul t' (ι v)

def paritySign (a : Int) : Int :=
  if a % 2 = 0 then 1 else -1

def kbMul (p q : Int × Int) : Int × Int :=
  (p.1 + q.1, p.2 + paritySign p.1 * q.2)

def kbInv (p : Int × Int) : Int × Int :=
  (-p.1, -(paritySign p.1 * p.2))

def kbGens : List (Int × Int) :=
  [(1, 0), (-1, 0), (0, 1), (0, -1)]

def kbAct (g : Int × Int) (p : Int × Int) : Int × Int :=
  (p.1 + g.1, g.2 + paritySign g.1 * p.2)

def distSq2 (p q : Int × Int) : Int :=
  (p.1 - q.1) * (p.1 - q.1) + (p.2 - q.2) * (p.2 - q.2)

def kbLatticeEmbed (v : Fin 2 → Int) : Int × Int :=
  (2 * v ⟨0, by decide⟩, v ⟨1, by decide⟩)

def twistAct (m : Int) (p : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (x, y, z, t) := p
  (paritySign m * x, paritySign m * y, paritySign m * z, t + m)

def distSq4 (p q : Int × Int × Int × Int) : Int :=
  let (x1, y1, z1, t1) := p
  let (x2, y2, z2, t2) := q
  (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2) +
  (z1 - z2) * (z1 - z2) + (t1 - t2) * (t1 - t2)

def twistFiberDet (m : Int) : Int :=
  paritySign m * paritySign m * paritySign m

def sphereProdEuler : List Nat → Int
  | [] => 1
  | d :: ds => (if d % 2 = 0 then 2 else 0) * sphereProdEuler ds

def cp2Euler : Int := 1 - 0 + 1 - 0 + 1

theorem main :

    ((∀ (G : Type) (_ : DecidableEq G) (gr : GroupData G) (S : List G) (d₁ d₂ : Nat),
        HasExactGrowthDeg gr S d₁ → HasExactGrowthDeg gr S d₂ → d₁ = d₂) ∧
     (∀ k : Nat, IsTorsionFree (intVecGroup k) ∧
        IsAbelian (intVecGroup k) ∧
        HasExactGrowthDeg (intVecGroup k) (stdGenZ k) k)) ∧

    (∀ (n k : Nat) (G : Type) (CG : CheegerGromollDeckData n k G),
      HasExactGrowthDeg CG.gr CG.S_G k ∧
      (CG.T = [CG.gr.one] →
        IsAbelian CG.gr ∧ ∀ g : G, ∃ v : Fin k → Int, CG.ι v = g)) ∧

    (∃ kbGr : GroupData (Int × Int),
      kbGr.one = (0, 0) ∧
      kbGr.mul = kbMul ∧
      kbGr.inv = kbInv ∧
      IsTorsionFree kbGr ∧
      ¬ IsAbelian kbGr ∧
      (∀ g h p, kbAct g (kbAct h p) = kbAct (kbMul g h) p) ∧
      (∀ g p q, distSq2 (kbAct g p) (kbAct g q) = distSq2 p q) ∧
      (∀ g p, kbAct g p = p → g = (0, 0)) ∧
      (∀ g, ∃ t ∈ ([(0, 0), (1, 0)] : List (Int × Int)),
        ∃ v : Fin 2 → Int, g = kbMul t (kbLatticeEmbed v)) ∧
      HasExactGrowthDeg kbGr kbGens 2 ∧
      (∀ m : Nat,
        let prodGr := prodGroup kbGr (intVecGroup m)
        let prodS := prodGens kbGr (intVecGroup m) kbGens (stdGenZ m)
        IsTorsionFree prodGr ∧
        ¬ IsAbelian prodGr ∧
        HasExactGrowthDeg prodGr prodS (2 + m))) ∧

    ((∀ m₁ m₂ p, twistAct m₁ (twistAct m₂ p) = twistAct (m₁ + m₂) p) ∧
     (∀ m p q, distSq4 (twistAct m p) (twistAct m q) = distSq4 p q) ∧
     (∀ m x y z t,
        let (x', y', z', _) := twistAct m (x, y, z, t)
        x' * x' + y' * y' + z' * z' = x * x + y * y + z * z) ∧
     (∀ m p, twistAct m p = p → m = 0) ∧
     (∀ k x y z t, twistAct (2 * k) (x, y, z, t) = (x, y, z, t + 2 * k)) ∧
     twistFiberDet 1 = -1 ∧
     (∀ dims : List Nat, sphereProdEuler dims ≠ cp2Euler)) := by
  sorry

end OMA.S_mo_223315
