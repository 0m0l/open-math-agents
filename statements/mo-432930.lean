import Mathlib

/-!
Source: https://mathoverflow.net/questions/432930

How does the disjoint Iwasawa decomposition give both Haar integration on
GL over a nonarchimedean local field and integration on its left unipotent
quotient? K is the image of GL over the ring of integers O, U is upper
unitriangular, and the representatives are diagonal powers of the uniformizer.
The compactness, openness and disjoint decomposition used in the question
are supplied explicitly. In fact only these properties of the local field
are needed. The modular factor delta(t) is the U-volume of its conjugated
integral subgroup, namely the stabilizer of tK. The original integral
subgroup has volume one. Left cosets are coded by inversion into right cosets.
Weil states the quotient measure normalization using functions descended
from their U-averages. Nonnegative measurable test functions specify the
measure identities and hence also the formulas for integrable functions.
There is no posted MathOverflow answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_432930

open MeasureTheory
open scoped ENNReal

abbrev GeneralLinear (n : ℕ) (F : Type) [Field F] := Matrix.GeneralLinearGroup (Fin n) F

def integralGroup {n : ℕ} {F : Type} [Field F] (O : Subring F) : Subgroup (GeneralLinear n F) :=
  (Matrix.GeneralLinearGroup.map (n:=Fin n) O.subtype).range

def upper {n : ℕ} {F : Type} [Field F] : Subgroup (GeneralLinear n F) := by
  let P (X : Matrix (Fin n) (Fin n) F) := ∀ i j, j ≤ i → X i j = if i=j then 1 else 0
  have mulP {a b} (ha : P a) (hb : P b) : P (a*b) := by
    intro i j hj
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · simp [ha i i le_rfl,hb i j hj]
    · intro k _ h
      rcases lt_or_gt_of_ne h with l|l
      · simp [ha i k l.le,l.ne']
      · simp [hb k j (hj.trans l.le),(hj.trans_lt l).ne']
    · simp
  let Q (g : GeneralLinear n F) := P g.val ∧ P g.inv
  exact { carrier := {g | Q g}
          one_mem' := by constructor <;> intro i j _ <;> simp [Matrix.one_apply]
          mul_mem' := fun ha hb => ⟨mulP ha.1 hb.1,mulP hb.2 ha.2⟩
          inv_mem' := fun h => ⟨h.2,h.1⟩ }

def diag {n : ℕ} {F : Type} [Field F] (pi : Fˣ) (e : Fin n → ℤ) : GeneralLinear n F :=
  ⟨Matrix.diagonal (fun i => ((pi^(e i):Fˣ):F)),Matrix.diagonal (fun i => (((pi^(e i))⁻¹:Fˣ):F)),
    by rw [Matrix.diagonal_mul_diagonal]; simp; funext i; exact mul_inv_cancel₀ (zpow_ne_zero _ pi.ne_zero),
    by rw [Matrix.diagonal_mul_diagonal]; simp; funext i; exact inv_mul_cancel₀ (zpow_ne_zero _ pi.ne_zero)⟩

def cell {G : Type} [Group G] (U K : Subgroup G) (t : G) : Set G :=
  {g | ∃ u : U, t⁻¹*(u.val⁻¹*g) ∈ K}

def stab {G : Type} [Group G] (U K : Subgroup G) (t : G) : Set U :=
  {u | t⁻¹*u.val*t ∈ K}

def proj {G : Type} [Group G] (U : Subgroup G) (g : G) : G ⧸ U := QuotientGroup.mk g⁻¹

def Weil {G : Type} [Group G] [MeasurableSpace G] (U : Subgroup G) (dg : Measure G)
    (du : Measure U) (dq : Measure (G ⧸ U)) : Prop :=
  ∀ (f : G → ℝ≥0∞) (h : G ⧸ U → ℝ≥0∞), Measurable f → Measurable h →
    (∀ g, ∫⁻ u : U, f (u.val*g) ∂du = h (proj U g)) → ∫⁻ q, h q ∂dq = ∫⁻ g, f g ∂dg

theorem main : ∀ (n : ℕ) (F : Type) [NormedField F] [MeasurableSpace (GeneralLinear n F)]
    [BorelSpace (GeneralLinear n F)] [SecondCountableTopology (GeneralLinear n F)] (O : Subring F) (pi : Fˣ),
    let U := upper (n:=n) (F:=F)
    let K := integralGroup (n:=n) O
    ∀ (dg : Measure (GeneralLinear n F)) (du : Measure U) [dg.IsHaarMeasure] [du.IsHaarMeasure]
      [du.IsMulRightInvariant] [SFinite dg] [SFinite du],
    IsOpen (K : Set (GeneralLinear n F)) → IsCompact (K : Set (GeneralLinear n F)) → IsClosed (U : Set (GeneralLinear n F)) →
    dg K=1 → du (stab U K 1)=1 → (∀ g, ∃! e : Fin n → ℤ, g∈cell U K (diag pi e)) →
    let delta := fun e => du (stab U K (diag pi e))
    (∀ f : GeneralLinear n F → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂dg = ∑' e, (delta e)⁻¹*∫⁻ u : U, ∫⁻ k in (K : Set (GeneralLinear n F)),
        f (u.val*diag pi e*k) ∂dg ∂du) ∧
    (∀ (dq : Measure (GeneralLinear n F ⧸ U)), Weil U dg du dq → ∀ h : GeneralLinear n F ⧸ U → ℝ≥0∞, Measurable h →
      ∫⁻ q, h q ∂dq = ∑' e, (delta e)⁻¹*∫⁻ k in (K : Set (GeneralLinear n F)), h (proj U (diag pi e*k)) ∂dg) := by
  sorry

end OMA.S_mo_432930
