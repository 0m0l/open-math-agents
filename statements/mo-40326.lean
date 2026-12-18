import Mathlib
/-! # What is the right notion of equivariant Cech cohomology?
https://mathoverflow.net/questions/40326

The covers here are indexed by points (one chart neighborhood per point), a cofinal choice. `Cocycle` uses all arrows of the cover groupoid of the action, not just invariant ordinary transition functions. `Bundle` is an atlas presentation: identify the underlying right torsors set-theoretically with H. The action is then left translation by a(g,x); f_i(x) is the chosen local frame. The charts (x,h) ↦ (x,f_i(x)h) specify the total-space topology. The smooth field means continuity, including chart compatibility at g=1. -/
namespace OMA.S_mo_40326
variable (G X H : Type) [Group G] [MulAction G X] [Group H] [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace H]
structure Cover where
  U : X → Set X
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
structure Cocycle extends Cover X where
  c : X → X → G → X → H
  cont : ∀ i j, ContinuousOn (fun p : G × X => c i j p.1 p.2) {p | p.2 ∈ U i ∧ p.1 • p.2 ∈ U j}
  comp : ∀ i j k g h x, x ∈ U i → g • x ∈ U j → h • g • x ∈ U k → c j k h (g • x) * c i j g x = c i k (h*g) x
structure Bundle extends Cover X where
  a : G → X → H
  act : ∀ h g x, a h (g • x) * a g x = a (h*g) x
  f : X → X → H
  smooth : ∀ i j, ContinuousOn (fun p : G × X => (f j (p.1 • p.2))⁻¹ * a p.1 p.2 * f i p.2) {p | p.2 ∈ U i ∧ p.1 • p.2 ∈ U j}
variable {G X H}
def gauge (C D : Cocycle G X H) := ∃ b : X → X → X → H, (∀ i j, ContinuousOn (b i j) (C.U i ∩ D.U j)) ∧ ∀ i j k l g x, x ∈ C.U i → x ∈ D.U j → g • x ∈ C.U k → g • x ∈ D.U l → b k l (g • x) * C.c i k g x = D.c j l g x * b i j x
def iso (B D : Bundle G X H) := ∃ t : X → H, (∀ g x, t (g • x) * B.a g x = D.a g x * t x) ∧ ∀ i j, ContinuousOn (fun x => (D.f j x)⁻¹ * t x * B.f i x) (B.U i ∩ D.U j)
variable [IsTopologicalGroup G] [IsTopologicalGroup H] [ContinuousSMul G X]
def coords (B : Bundle G X H) : Cocycle G X H where
  toCover := B.toCover
  c i j g x := (B.f j (g • x))⁻¹ * B.a g x * B.f i x
  cont := B.smooth
  comp := by intros; simp only [mul_smul]; grind [B.act, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
theorem main : (∀ C : Cocycle G X H, ∃ B : Bundle G X H, gauge (coords B) C) ∧ (∀ B D : Bundle G X H, gauge (coords B) (coords D) ↔ iso B D) := by sorry
end OMA.S_mo_40326
