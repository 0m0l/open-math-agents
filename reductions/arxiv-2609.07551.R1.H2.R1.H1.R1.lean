import OMAReductions.R_arxiv_2609_07551_R1_H2_R1
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff InnerProductSpace Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)

namespace OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1

/-- Constancy of the maximal cubic amplitude under the fourth and sixth jet equations. -/
def H1 : Prop :=
  let amp {d : ℕ} (b : ConnectionTensor d) :=
    sSup ((fun z : Space d ↦ inner ℝ (b z z) z) '' closedBall 0 1)
  let regular {d : ℕ} (U : Set (Space d)) (B : Space d → ConnectionTensor d) :=
    IsOpen U ∧ ContDiffOn ℝ ∞ B U ∧ ∀ q ∈ U, CubicSymmetric (B q)
  let jets {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) :=
    let C:=B p; let j:=fderiv ℝ B p
    2 • C h (j h h h)+5 • j (C h h) h h-4 • j h h (C h h)=0 ∧
    let X (s:List (Space d)):=(Fintype.card (Equiv.Perm (Fin s.length)):ℝ)⁻¹ •
      ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)
    let K:=X []; let J a:=X [a]; let H a b:=X [a,b]; let T a b c:=X [a,b,c]
    let k:=K h h; let l:=K h k; let m:=K h l; let n:=K k k; let L:=K h
    let U:=J h k h; let V:=J k h h; let t:=J h h h; let v:=H h h h h; let w:=T h h h h h
    let sum (r:List (ℚ × Space d)):=(r.map fun i ↦ (i.1:ℝ) • i.2).sum
    ((1/180:ℚ):ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),(2,L (K k t)),
      (4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),(12,K k (L t)),
      (-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),(-4,J h l k),
      (-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
    sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),
      (1/60,H h t h h),(-1/45,T h h h h k),(1/40,T h h k h h)]=0
  (∀ (d : ℕ) (U : Set (Space d)) B, regular U B → IsPreconnected U →
    (∀ p ∈ U, ∀ h, jets B p h) → ∃ a, ∀ p ∈ U, amp (B p) = a)

/-- The two first derivatives along a smooth maximizing axis vanish in the indicated directions. -/
def H2 : Prop :=
  let amp {d : ℕ} (b : ConnectionTensor d) :=
    sSup ((fun z : Space d ↦ inner ℝ (b z z) z) '' closedBall 0 1)
  let regular {d : ℕ} (U : Set (Space d)) (B : Space d → ConnectionTensor d) :=
    IsOpen U ∧ ContDiffOn ℝ ∞ B U ∧ ∀ q ∈ U, CubicSymmetric (B q)
  let jets {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) :=
    let C:=B p; let j:=fderiv ℝ B p
    2 • C h (j h h h)+5 • j (C h h) h h-4 • j h h (C h h)=0 ∧
    let X (s:List (Space d)):=(Fintype.card (Equiv.Perm (Fin s.length)):ℝ)⁻¹ •
      ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length B p (s.get ∘ π)
    let K:=X []; let J a:=X [a]; let H a b:=X [a,b]; let T a b c:=X [a,b,c]
    let k:=K h h; let l:=K h k; let m:=K h l; let n:=K k k; let L:=K h
    let U:=J h k h; let V:=J k h h; let t:=J h h h; let v:=H h h h h; let w:=T h h h h h
    let sum (r:List (ℚ × Space d)):=(r.map fun i ↦ (i.1:ℝ) • i.2).sum
    ((1/180:ℚ):ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),(2,L (K k t)),
      (4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),(12,K k (L t)),
      (-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),(-4,J h l k),
      (-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
    sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),
      (1/60,H h t h h),(-1/45,T h h h h k),(1/40,T h h k h h)]=0
  (∀ (d : ℕ) (U : Set (Space d)) B, regular U B → IsPreconnected U →
    (∀ p ∈ U, ∀ h, jets B p h) → ∃ a, ∀ p ∈ U, amp (B p) = a) →
  ∀ (d : ℕ) (Ω : Set (Space d)) B, regular Ω B → MidpointInvariant Ω B → (∀ p ∈ Ω, ∀ h, jets B p h) →
  (∀ (W : Set (Space d)) (e : Space d → Space d) (a : ℝ), IsOpen W → W ⊆ Ω →
    ContDiffOn ℝ ∞ e W → 0 < a →
    (∀ q ∈ W, amp (B q) = a ∧ ‖e q‖ = 1 ∧ B q (e q) (e q) = a • e q) →
    ∀ p ∈ W, fderiv ℝ B p (e p) = 0 ∧ ∀ l, (fderiv ℝ B p l) (e p) (e p) = 0)

/-- The midpoint law gives the raw jets and permits selection of a smooth horizontal maximizing axis from its first-derivative test. -/
def H3 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
  let E := Space d
  let amp (q : E) := sSup ((fun z : E ↦ inner ℝ (B q z z) z) '' closedBall 0 1)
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
  IsOpen Ω → ContDiffOn ℝ ∞ B Ω → (∀ q ∈ Ω, CubicSymmetric (B q)) → MidpointInvariant Ω B →
  (∀ p ∈ Ω, ∀ h, jets p h) ∧
  ((∀ W (e : E → E) a, IsOpen W → W ⊆ Ω →
    ContDiffOn ℝ ∞ e W → 0 < a →
    (∀ q ∈ W, amp q = a ∧ ‖e q‖ = 1 ∧ B q (e q) (e q) = a • e q) →
    ∀ p ∈ W, fderiv ℝ B p (e p) = 0 ∧ ∀ l, (fderiv ℝ B p l) (e p) (e p) = 0) →
   ∀ U a, IsOpen U → U.Nonempty → U ⊆ Ω → 0 < a →
   (∀ q ∈ U, amp q = a) → ∃ (V : Set E) (e : E → E),
   IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ e V ∧
   (∀ q ∈ V, let v := e q
    ‖v‖ = 1 ∧ B q v v = a • v ∧
    fderiv ℝ e q v = (2*a)⁻¹ • (fderiv ℝ B q v) v v ∧
    (∀ z, ‖z‖ = 1 → inner ℝ (B q z z) z ≤ a) ∧
    ∀ l, let h := 2 • B q v l + a • l
      fderiv ℝ e q (10 • B q v h - (2*a) • h) = 0))

/-- A horizontal maximizing axis yields a fixed direction on a smaller ball. -/
def H4 : Prop :=
  let amp {d : ℕ} (b : ConnectionTensor d) :=
    sSup ((fun z : Space d ↦ inner ℝ (b z z) z) '' closedBall 0 1)
  let regular {d : ℕ} (U : Set (Space d)) (B : Space d → ConnectionTensor d) :=
    IsOpen U ∧ ContDiffOn ℝ ∞ B U ∧ ∀ q ∈ U, CubicSymmetric (B q)
  ∀ (d : ℕ) (Ω : Set (Space d)) B, regular Ω B → MidpointInvariant Ω B →
  (∀ (W : Set (Space d)) (e : Space d → Space d) (a : ℝ), IsOpen W → W ⊆ Ω →
    ContDiffOn ℝ ∞ e W → 0 < a →
    (∀ q ∈ W, amp (B q) = a ∧ ‖e q‖ = 1 ∧ B q (e q) (e q) = a • e q) →
    ∀ p ∈ W, fderiv ℝ B p (e p) = 0 ∧ ∀ l, (fderiv ℝ B p l) (e p) (e p) = 0) →
  ∀ (V : Set (Space d)) (e : Space d → Space d) (a : ℝ),
    IsOpen V → V.Nonempty → V ⊆ Ω → ContDiffOn ℝ ∞ e V →
    0 < a → (∀ q ∈ V, amp (B q) = a) →
  (∀ q ∈ V, let v := e q
    ‖v‖ = 1 ∧ B q v v = a • v ∧
    fderiv ℝ e q v = (2*a)⁻¹ • (fderiv ℝ B q v) v v ∧
    (∀ z : Space d, ‖z‖ = 1 → inner ℝ (B q z z) z ≤ a) ∧
    ∀ l : Space d, let h := 2 • B q v l + a • l
      fderiv ℝ e q (10 • B q v h - (2*a) • h) = 0) →
  ∃ p ∈ V, ∃ s : ℝ, 0 < s ∧ ball p s ⊆ V ∧ ∃ z : Space d, z ≠ 0 ∧
    ∀ y ∈ ball p s, fderiv ℝ B y z = 0 ∧ ∀ l v : Space d, (fderiv ℝ B y l) z v = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2609_07551_R1_H2_R1.H1 := by
  intro scalar firstJet selectAxis findVector d Ω B openΩ _ smooth symmetric midpoint a positive height x hx r hr
  have regular : IsOpen Ω ∧ ContDiffOn ℝ ∞ B Ω ∧ ∀ q ∈ Ω, CubicSymmetric (B q) :=
    ⟨openΩ, smooth, symmetric⟩
  obtain ⟨jets, choose⟩ := selectAxis d Ω B openΩ smooth symmetric midpoint
  have gate := firstJet scalar d Ω B regular midpoint jets
  let U := Ω ∩ ball x r
  have openU : IsOpen U := openΩ.inter isOpen_ball
  have member : U.Nonempty := ⟨x, hx, mem_ball_self hr⟩
  have sub : U ⊆ Ω := inter_subset_left
  obtain ⟨V, e, openV, nonemptyV, subV, smoothE, axis⟩ :=
    choose gate U a openU member sub positive (fun q hq ↦ height q (sub hq))
  obtain ⟨p, hp, s, hs, ballV, z, hz, fixedZ⟩ :=
    findVector d Ω B regular midpoint gate V e a openV nonemptyV (subV.trans sub) smoothE
      positive (fun q hq ↦ height q (sub (subV hq))) axis
  exact ⟨p, (subV hp).1, (subV hp).2, s, hs, ballV.trans (subV.trans sub), z, hz, fixedZ⟩

end OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1
end
