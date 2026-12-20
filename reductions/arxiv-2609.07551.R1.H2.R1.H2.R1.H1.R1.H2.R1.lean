import OMAReductions.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1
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
open scoped ContDiff InnerProductSpace Topology Polynomial
open OMA.S_arxiv_2609_07551
namespace OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-- A fourth-order flat line germ extends to a polynomial path with local jet neighborhoods. -/
def H1 : Prop :=
  ∀ d : ℕ,
    let E := Space d
    let T := ConnectionTensor d
    let sixth (G : E → T) (p h : E) :=
      let X (s : List E) := (Fintype.card (Equiv.Perm (Fin s.length)) : ℝ)⁻¹ •
        ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length G p (s.get ∘ π)
      let K := X []
      let J a := X [a]
      let H a b := X [a,b]
      let T a b c := X [a,b,c]
      let k := K h h
      let l := K h k
      let m := K h l
      let n := K k k
      let L := K h
      let U := J h k h
      let V := J k h h
      let t := J h h h
      let v := H h h h h
      let w := T h h h h h
      let sum (r : List (ℚ × E)) := (r.map fun i ↦ (i.1 : ℝ) • i.2).sum
      ((1/180 : ℚ) : ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),
        (2,L (K k t)),(4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),
        (12,K k (L t)),(-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),
        (-4,J h l k),(-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
      sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),(1/60,H h t h h),
        (-1/45,T h h h h k),(1/40,T h h k h h)] = 0
    let germ (q w : E) (P : ℝ → T) := ∀ t : ℝ, ∃ (U : Set E) (G : E → T),
      IsOpen U ∧ IsPreconnected U ∧ ContDiffOn ℝ ∞ G U ∧ (∀ y ∈ U, CubicSymmetric (G y)) ∧
      (∀ y ∈ U, ∀ h : E,
        let C := G y
        let J := fderiv ℝ G y
        2 • C h (J h h h) + 5 • J (C h h) h h - 4 • J h h (C h h) = 0) ∧
      (∀ y ∈ U, ∀ h : E, sixth G y h) ∧ ∀ᶠ s in 𝓝 t, q+s • w ∈ U ∧ G (q+s • w) = P s
    ∀ (Ω : Set E) (B : E → T), IsOpen Ω → ContDiffOn ℝ ∞ B Ω →
      (∀ x ∈ Ω, CubicSymmetric (B x)) → MidpointInvariant Ω B →
      ∀ (p : E) (s : ℝ), 0 < s → ball p s ⊆ Ω → ∀ w : E,
      (let D (F : E → T) (q : E) := fderiv ℝ F q w
       ∀ q ∈ ball p s, D (D (D (D B))) q = 0) → ∀ q ∈ ball p s, ∃ P : ℝ → T,
        (∀ᶠ t in 𝓝 (0:ℝ), P t = B (q+t • w)) ∧
        (∀ z : E, ∃ f : ℝ[X], ∀ t, f.eval t = inner ℝ (P t z z) z) ∧ germ q w P

/-- A polynomial tensor path with local midpoint jet neighborhoods is constant. -/
def H2 : Prop :=
  ∀ d : ℕ,
    let E := Space d
    let T := ConnectionTensor d
    let sixth (G : E → T) (p h : E) :=
      let X (s : List E) := (Fintype.card (Equiv.Perm (Fin s.length)) : ℝ)⁻¹ •
        ∑ π : Equiv.Perm (Fin s.length), iteratedFDeriv ℝ s.length G p (s.get ∘ π)
      let K := X []
      let J a := X [a]
      let H a b := X [a,b]
      let T a b c := X [a,b,c]
      let k := K h h
      let l := K h k
      let m := K h l
      let n := K k k
      let L := K h
      let U := J h k h
      let V := J k h h
      let t := J h h h
      let v := H h h h h
      let w := T h h h h h
      let sum (r : List (ℚ × E)) := (r.map fun i ↦ (i.1 : ℝ) • i.2).sum
      ((1/180 : ℚ) : ℝ) • sum [(-12,L (L (L t))),(16,L (L U)),(-26,L (L V)),
        (2,L (K k t)),(4,L (J h l h)),(12,L (J h k k)),(-18,L (J k k h)),(-6,L (J l h h)),
        (12,K k (L t)),(-16,K k U),(26,K k V),(-12,K l t),(24,J h m h),(-8,J h n h),
        (-4,J h l k),(-32,J k l h),(9,J k k k),(12,J l k h),(-22,J m h h),(14,J n h h)] +
      sum [(1/90,K h w),(-1/45,J h h v),(7/180,J v h h),(-1/180,H h h h t),(1/60,H h t h h),
        (-1/45,T h h h h k),(1/40,T h h k h h)] = 0
    let germ (q w : E) (P : ℝ → T) := ∀ t : ℝ, ∃ (U : Set E) (G : E → T),
      IsOpen U ∧ IsPreconnected U ∧ ContDiffOn ℝ ∞ G U ∧ (∀ y ∈ U, CubicSymmetric (G y)) ∧
      (∀ y ∈ U, ∀ h : E,
        let C := G y
        let J := fderiv ℝ G y
        2 • C h (J h h h) + 5 • J (C h h) h h - 4 • J h h (C h h) = 0) ∧
      (∀ y ∈ U, ∀ h : E, sixth G y h) ∧ ∀ᶠ s in 𝓝 t, q+s • w ∈ U ∧ G (q+s • w) = P s
    ∀ (p w : E) (P : ℝ → T),
      (∀ z : E, ∃ f : ℝ[X], ∀ t, f.eval t = inner ℝ (P t z z) z) →
      germ p w P → ∀ t, P t = P 0

theorem main : H1 → H2 → OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro extend rigid d Ω B hΩ smooth symmetric midpoint p s hs sub w fourth q hq
  obtain ⟨P, fit, polynomial, neighborhoods⟩ :=
    extend d Ω B hΩ smooth symmetric midpoint p s hs sub w fourth q hq
  have same := rigid d q w P polynomial neighborhoods
  have atZero : P 0 = B q := by simpa using fit.self_of_nhds
  have localLine : (fun t : ℝ ↦ B (q+t • w)) =ᶠ[𝓝 0] fun _ ↦ B q :=
    fit.mono fun t ht ↦ ht.symm.trans ((same t).trans atZero)
  have dl : HasDerivAt (fun t : ℝ ↦ q+t • w) w 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add q
  have hd := ((smooth.contDiffAt (hΩ.mem_nhds (sub hq))).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp_hasDerivAt_of_eq 0 dl (by simp)).unique
    ((hasDerivAt_const (0:ℝ) (B q)).congr_of_eventuallyEq localLine)

end OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1_H2_R1
end
