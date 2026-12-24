import OMAReductions.R_arxiv_2009_08622_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Descent reduction of the finite rank statement (Lang–Néron over `ℚ(T)`) for the curves
`y² = x³ + A x + B`.  The naive height of a point is the degree of its `x`-coordinate
(written inline with the recursor of `Point`, zero at the point at infinity).
H1: weak Mordell–Weil, the group modulo twice the group is finite.
H2: doubling multiplies the height by at least four, up to a constant.
H3: translation by a fixed point at most doubles the height, up to a constant.
H4: the points of bounded height lie in a finitely generated subgroup
(Northcott modulo the constant part).
The descent argument proved here shows that the group is finitely generated,
so its rank is finite.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1

open Polynomial
open OMA.S_arxiv_2009_08622

open Classical in
/-- Weak Mordell–Weil over `ℚ(T)`: finitely many classes modulo `2 E(ℚ(T))`. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    ∃ S : Finset (genericCurve P).Point, ∀ p : (genericCurve P).Point,
      ∃ q ∈ S, ∃ r : (genericCurve P).Point, p = q + 2 • r

open Classical in
/-- Doubling estimate for the naive height. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    ∃ C : ℕ, ∀ r : (genericCurve P).Point,
      4 * (WeierstrassCurve.Affine.Point.rec (motive := fun _ => ℕ) 0
        (fun x _ _ => max x.num.natDegree x.denom.natDegree) r) ≤
        (WeierstrassCurve.Affine.Point.rec (motive := fun _ => ℕ) 0
        (fun x _ _ => max x.num.natDegree x.denom.natDegree) (2 • r)) + C

open Classical in
/-- Translation estimate for the naive height. -/
def H3 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    ∀ q : (genericCurve P).Point, ∃ C : ℕ, ∀ p : (genericCurve P).Point,
      (WeierstrassCurve.Affine.Point.rec (motive := fun _ => ℕ) 0
        (fun x _ _ => max x.num.natDegree x.denom.natDegree) (p - q)) ≤
        2 * (WeierstrassCurve.Affine.Point.rec (motive := fun _ => ℕ) 0
        (fun x _ _ => max x.num.natDegree x.denom.natDegree) p) + C

open Classical in
/-- Northcott modulo constants: points of bounded height lie in a finitely generated
subgroup. -/
def H4 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 → ∀ B : ℕ,
    ∃ T : Finset (genericCurve P).Point, ∀ p : (genericCurve P).Point,
      (WeierstrassCurve.Affine.Point.rec (motive := fun _ => ℕ) 0
        (fun x _ _ => max x.num.natDegree x.denom.natDegree) p) ≤ B →
        p ∈ AddSubgroup.closure (T : Set (genericCurve P).Point)

theorem fg_of_descent {A : Type*} [AddCommGroup A] (h : A → ℕ)
    (S : Finset A) (hS : ∀ p, ∃ q ∈ S, ∃ r, p = q + 2 • r)
    (Cb : ℕ) (hb : ∀ r, 4 * h r ≤ h (2 • r) + Cb)
    (Cs : A → ℕ) (hc : ∀ q ∈ S, ∀ p, h (p - q) ≤ 2 * h p + Cs q)
    (T : Finset A) (hT : ∀ p, h p ≤ Cb + S.sup Cs → p ∈ AddSubgroup.closure (T : Set A)) :
    AddGroup.FG A := by
  classical
  refine ⟨⟨T ∪ S, ?_⟩⟩
  apply eq_top_iff.mpr
  intro p _
  set G := AddSubgroup.closure ((T ∪ S : Finset A) : Set A) with hG
  have hTG : AddSubgroup.closure (T : Set A) ≤ G := by
    apply AddSubgroup.closure_mono
    intro x hx
    simp only [Finset.coe_union, Set.mem_union]
    exact Or.inl hx
  have hSG : ∀ q ∈ S, q ∈ G := by
    intro q hq
    apply AddSubgroup.subset_closure
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact Or.inr hq
  have key : ∀ n, ∀ p, h p = n → p ∈ G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hn
      by_cases hle : h p ≤ Cb + S.sup Cs
      · exact hTG (hT p hle)
      · obtain ⟨q, hq, r, rfl⟩ := hS p
        have h1 := hb r
        have h2 := hc q hq (q + 2 • r)
        have h3 : Cs q ≤ S.sup Cs := Finset.le_sup hq
        have hsub : q + 2 • r - q = 2 • r := by abel
        rw [hsub] at h2
        have hr : h r < n := by omega
        have hrG := ih (h r) hr r rfl
        exact G.add_mem (hSG q hq) (G.nsmul_mem hrG 2)
  exact key _ p rfl

theorem rank_lt_of_fg {A : Type*} [AddCommGroup A] (hA : AddGroup.FG A) :
    Module.rank ℤ A < Cardinal.aleph0 := by
  haveI : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hA
  exact Module.rank_lt_aleph0 ℤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2009_08622_R1.H1 := by
  intro h1 h2 h3 h4 P hP
  classical
  obtain ⟨S, hS⟩ := h1 P hP
  obtain ⟨Cb, hb⟩ := h2 P hP
  choose Cs hc using h3 P hP
  obtain ⟨T, hT⟩ := h4 P hP (Cb + S.sup Cs)
  have hfg := fg_of_descent
    (fun p => WeierstrassCurve.Affine.Point.rec (motive := fun _ => ℕ) 0
      (fun x _ _ => max x.num.natDegree x.denom.natDegree) p) S hS Cb hb Cs (fun q _ => hc q) T hT
  unfold genericRank
  exact rank_lt_of_fg hfg

end OMA.R_arxiv_2009_08622_R1_H1_R1
