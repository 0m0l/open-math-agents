import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H1_R1
import Mathlib

/-!
# Axial derivatives and common fixed directions
This reduction uses the first and mixed second directional derivatives of a smooth
maximizing axis, followed by JD Jones's stationary-axis and fixed-direction arguments.
-/

namespace OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1
open OMA.S_arxiv_2609_07551
open Set Metric
open scoped Topology ContDiff

def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
  let E := Space d
  let jets (p h : E) :=
    let C:=B p; let j:=fderiv ℝ B p
    2 • C h (j h h h)+5 • j (C h h) h h-4 • j h h (C h h)=0 ∧
    let X (s:List (E)):=(Fintype.card (Equiv.Perm (Fin s.length)):ℝ)⁻¹ •
      ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)
    let K:=X []; let J a:=X [a]; let H a b:=X [a,b]; let T a b c:=X [a,b,c]
    let k:=K h h; let l:=K h k; let m:=K h l; let n:=K k k; let L:=K h
    let U:=J h k h; let V:=J k h h; let t:=J h h h; let v:=H h h h h; let w:=T h h h h h
    let sum (r:List (ℚ × E)):=(r.map fun i ↦ (i.1:ℝ) • i.2).sum
    ((1/180:ℚ):ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),(2,L (K k t)),
      (4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),(12,K k (L t)),
      (-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),(-4,J h l k),
      (-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
    sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),
      (1/60,H h t h h),(-1/45,T h h h h k),(1/40,T h h k h h)]=0
  (IsOpen Ω ∧ ContDiffOn ℝ ∞ B Ω ∧ ∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B →
    ∀ (V : Set E) (e : E → E) (a : ℝ),
    IsOpen V → V.Nonempty → V ⊆ Ω → ContDiffOn ℝ ∞ e V → 0 < a →
    (∀ q ∈ V, sSup ((fun z : E => inner ℝ (B q z z) z) '' closedBall 0 1) = a) →
    (∀ q ∈ V, let v := e q
      ‖v‖ = 1 ∧ B q v v = a • v ∧
      fderiv ℝ e q v = (2*a)⁻¹ • (fderiv ℝ B q v) v v ∧
      (∀ z : E, ‖z‖ = 1 → inner ℝ (B q z z) z ≤ a) ∧
      ∀ l : E, let h := 2 • B q v l + a • l
        fderiv ℝ e q (10 • B q v h - (2*a) • h) = 0) →
    (∀ q ∈ V, fderiv ℝ B q (e q) = 0) →
    (∀ p ∈ Ω, ∀ h, jets p h) ∧ (∀ v q, q ∈ V → fderiv ℝ B q (fderiv ℝ e q v) = 0)

def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
  let E := Space d
  let jets (p h : E) :=
    let C:=B p; let j:=fderiv ℝ B p
    2 • C h (j h h h)+5 • j (C h h) h h-4 • j h h (C h h)=0 ∧
    let X (s:List (E)):=(Fintype.card (Equiv.Perm (Fin s.length)):ℝ)⁻¹ •
      ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)
    let K:=X []; let J a:=X [a]; let H a b:=X [a,b]; let T a b c:=X [a,b,c]
    let k:=K h h; let l:=K h k; let m:=K h l; let n:=K k k; let L:=K h
    let U:=J h k h; let V:=J k h h; let t:=J h h h; let v:=H h h h h; let w:=T h h h h h
    let sum (r:List (ℚ × E)):=(r.map fun i ↦ (i.1:ℝ) • i.2).sum
    ((1/180:ℚ):ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),(2,L (K k t)),
      (4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),(12,K k (L t)),
      (-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),(-4,J h l k),
      (-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
    sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),
      (1/60,H h t h h),(-1/45,T h h h h k),(1/40,T h h k h h)]=0
  (IsOpen Ω ∧ ContDiffOn ℝ ∞ B Ω ∧ ∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B → (∀ p ∈ Ω, ∀ h, jets p h) →
    ∀ (V : Set E) (e : E → E) (a : ℝ),
    IsOpen V → V.Nonempty → V ⊆ Ω → ContDiffOn ℝ ∞ e V → 0 < a →
    (∀ q ∈ V, sSup ((fun z : E => inner ℝ (B q z z) z) '' closedBall 0 1) = a) →
    (∀ q ∈ V, let v := e q
      ‖v‖ = 1 ∧ B q v v = a • v ∧
      fderiv ℝ e q v = (2*a)⁻¹ • (fderiv ℝ B q v) v v ∧
      (∀ z : E, ‖z‖ = 1 → inner ℝ (B q z z) z ≤ a) ∧
      ∀ l : E, let h := 2 • B q v l + a • l
        fderiv ℝ e q (10 • B q v h - (2*a) • h) = 0) →
    (∀ q ∈ V, fderiv ℝ B q (e q) = 0) →
    (∀ v q, q ∈ V → fderiv ℝ B q (fderiv ℝ e q v) = 0) →
    ∀ w v q, q ∈ V → fderiv ℝ B q (fderiv ℝ (fun p => fderiv ℝ e p v) q w) = 0

def H3 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    (IsOpen Ω ∧ ContDiffOn ℝ ∞ B Ω ∧ ∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B →
    ∀ (V : Set (Space d)) (e : Space d → Space d) (a : ℝ),
    IsOpen V → V.Nonempty → V ⊆ Ω → ContDiffOn ℝ ∞ e V → 0 < a →
    (∀ q ∈ V, sSup ((fun z : Space d => inner ℝ (B q z z) z) '' closedBall 0 1) = a) →
    (∀ q ∈ V, let v := e q
      ‖v‖ = 1 ∧ B q v v = a • v ∧
      fderiv ℝ e q v = (2*a)⁻¹ • (fderiv ℝ B q v) v v ∧
      (∀ z : Space d, ‖z‖ = 1 → inner ℝ (B q z z) z ≤ a) ∧
      ∀ l : Space d, let h := 2 • B q v l + a • l
        fderiv ℝ e q (10 • B q v h - (2*a) • h) = 0) →
    (∀ q ∈ V, fderiv ℝ B q (e q) = 0) →
    (∀ v q, q ∈ V → fderiv ℝ B q (fderiv ℝ e q v) = 0) →
    (∀ w v q, q ∈ V → fderiv ℝ B q (fderiv ℝ (fun p => fderiv ℝ e p v) q w) = 0) →
    ∃ p ∈ V, ∃ r : ℝ, 0 < r ∧ ball p r ⊆ V ∧
    ∀ y ∈ ball p r, fderiv ℝ B y (a⁻¹ • e p) = 0

def H4 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    (IsOpen Ω ∧ ContDiffOn ℝ ∞ B Ω ∧ ∀ q ∈ Ω, CubicSymmetric (B q)) →
    MidpointInvariant Ω B →
    ∀ (V : Set (Space d)) (e : Space d → Space d) (a : ℝ),
    IsOpen V → V.Nonempty → V ⊆ Ω → ContDiffOn ℝ ∞ e V → 0 < a →
    (∀ q ∈ V, sSup ((fun z : Space d => inner ℝ (B q z z) z) '' closedBall 0 1) = a) →
    (∀ q ∈ V, let v := e q
      ‖v‖ = 1 ∧ B q v v = a • v ∧
      fderiv ℝ e q v = (2*a)⁻¹ • (fderiv ℝ B q v) v v ∧
      (∀ z : Space d, ‖z‖ = 1 → inner ℝ (B q z z) z ≤ a) ∧
      ∀ l : Space d, let h := 2 • B q v l + a • l
        fderiv ℝ e q (10 • B q v h - (2*a) • h) = 0) →
    (∃ p ∈ V, ∃ r : ℝ, 0 < r ∧ ball p r ⊆ V ∧
    ∀ y ∈ ball p r, fderiv ℝ B y (a⁻¹ • e p) = 0) →
    ∃ p ∈ V, ∃ s : ℝ, 0 < s ∧ ball p s ⊆ V ∧
    ∃ z : Space d, z ≠ 0 ∧ ∀ y ∈ ball p s, fderiv ℝ B y z = 0 ∧
      ∀ l v : Space d, (fderiv ℝ B y l) z v = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1.H4 := by
  intro first second stationary fixed d Ω B reg mid gate V e a ov nv sub se pos height axis
  have localJet := gate V e a ov sub se pos (fun q hq =>
    ⟨height q hq, (axis q hq).1, (axis q hq).2.1⟩)
  have low : ∀ q ∈ V, fderiv ℝ B q (e q) = 0 := fun q hq => (localJet q hq).1
  obtain ⟨ambient,one⟩ := first d Ω B reg mid V e a ov nv sub se pos height axis low
  have two := second d Ω B reg mid ambient V e a ov nv sub se pos height axis low one
  have line := stationary d Ω B reg mid V e a ov nv sub se pos height axis low one two
  exact fixed d Ω B reg mid V e a ov nv sub se pos height axis line

end OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1
