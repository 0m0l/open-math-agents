import OMAReductions.R_wp_margulis_R1

/-!
The split Cartan is a closed connected subgroup: its nonnegative
determinant-one diagonal matrices are positive, and exponentiating
trace-zero real diagonals gives a connected parametrization. An ergodic
probability that charges a closed Cartan orbit gives that orbit full
measure. The rank-two residuals carry no mass on any closed Cartan orbit.
-/
namespace OMA.R_wp_margulis_R1_H1_R1

open MeasureTheory OMA.S_wp_margulis
open scoped ENNReal BigOperators

noncomputable section

local instance (k : ℕ) : MeasurableSpace (LatticeSpace k) := borel (LatticeSpace k)

private def logSpace (k : ℕ) : Submodule ℝ (Fin k → ℝ) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (∑ i, x i) = 0 at hx
    change (∑ i, y i) = 0 at hy
    change (∑ i, (x i + y i)) = 0
    rw [Finset.sum_add_distrib,hx,hy,add_zero]
  smul_mem' r x hx := by
    change (∑ i, x i) = 0 at hx
    change (∑ i, r * x i) = 0
    rw [← Finset.mul_sum,hx,mul_zero]

private def expDiag {k : ℕ} (x : logSpace k) : SL k :=
  ⟨Matrix.diagonal (fun i => Real.exp (x.1 i)), by
    have hx : (∑ i, x.1 i) = 0 := x.2
    rw [Matrix.det_diagonal,← Real.exp_sum,hx,Real.exp_zero]⟩

private def expDiagHom (k : ℕ) : Multiplicative (logSpace k) →* SL k where
  toFun x := expDiag x.toAdd
  map_one' := by
    apply Subtype.ext
    change Matrix.diagonal (fun _ : Fin k => Real.exp 0) = (1 : Matrix (Fin k) (Fin k) ℝ)
    simp
  map_mul' x y := by
    apply Subtype.ext
    change Matrix.diagonal (fun i => Real.exp (x.toAdd.1 i + y.toAdd.1 i)) =
      Matrix.diagonal (fun i => Real.exp (x.toAdd.1 i)) *
        Matrix.diagonal (fun i => Real.exp (y.toAdd.1 i))
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Real.exp_add]

private def cartan (k : ℕ) : Subgroup (SL k) := (expDiagHom k).range

private theorem diagonal_eq {k : ℕ} (a : SL k)
    (h : ∀ i j, i ≠ j → a.1 i j = 0) :
    a.1 = Matrix.diagonal (fun i => a.1 i i) := by
  ext i j
  by_cases he : i=j
  · subst j
    simp
  · simp [Matrix.diagonal_apply,he,h i j he]

private theorem diagonal_product {k : ℕ} (a : SL k)
    (h : ∀ i j, i ≠ j → a.1 i j = 0) : (∏ i, a.1 i i) = 1 := by
  calc
    _ = (Matrix.diagonal (fun i => a.1 i i)).det := Matrix.det_diagonal.symm
    _ = a.1.det := congrArg Matrix.det (diagonal_eq a h).symm
    _ = 1 := a.2

private theorem mem_cartan {k : ℕ} (a : SL k) : a ∈ cartan k ↔ IsPositiveDiagonal a := by
  constructor
  · rintro ⟨x,rfl⟩
    constructor
    · intro i j hij
      change Matrix.diagonal (fun p => Real.exp (x.toAdd.1 p)) i j = 0
      simp [Matrix.diagonal_apply,hij]
    · intro i
      change 0 < Matrix.diagonal (fun p => Real.exp (x.toAdd.1 p)) i i
      simpa only [Matrix.diagonal_apply_eq] using Real.exp_pos (x.toAdd.1 i)
  · intro h
    let x : Fin k → ℝ := fun i => Real.log (a.1 i i)
    have hx : (∑ i, x i)=0 := by
      apply Real.exp_injective
      rw [Real.exp_sum,Real.exp_zero,← diagonal_product a h.1]
      exact Finset.prod_congr rfl fun i _ => Real.exp_log (h.2 i)
    refine ⟨Multiplicative.ofAdd (⟨x,hx⟩ : logSpace k),?_⟩
    apply Subtype.ext
    change Matrix.diagonal (fun i => Real.exp (x i)) = a.1
    calc
      _ = Matrix.diagonal (fun i => a.1 i i) :=
        congrArg Matrix.diagonal (funext fun i => Real.exp_log (h.2 i))
      _ = _ := (diagonal_eq a h.1).symm

private theorem entry_continuous {k : ℕ} (i j : Fin k) :
    Continuous (fun a : SL k => a.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem exp_diag_continuous (k : ℕ) : Continuous (expDiag : logSpace k → SL k) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases he : i=j
  · subst j
    simpa only [Matrix.diagonal_apply_eq, Function.comp_def] using
      Real.continuous_exp.comp ((continuous_apply i).comp
        (continuous_subtype_val : Continuous (fun x : logSpace k => x.1)))
  · simpa only [Matrix.diagonal_apply,if_neg he] using
      (continuous_const : Continuous (fun _ : logSpace k => (0 : ℝ)))

private theorem cartan_connected (k : ℕ) : IsConnected (cartan k : Set (SL k)) := by
  have hU : IsConnected (Set.univ : Set (logSpace k)) :=
    (show Convex ℝ (Set.univ : Set (logSpace k)) from convex_univ).isConnected Set.univ_nonempty
  have hrange : (cartan k : Set (SL k)) = Set.range (expDiag : logSpace k → SL k) := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.toAdd,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨Multiplicative.ofAdd x,rfl⟩
  rw [hrange,← Set.image_univ]
  exact hU.image _ (exp_diag_continuous k).continuousOn

private theorem cartan_closed (k : ℕ) : IsClosed (cartan k : Set (SL k)) := by
  let off : Set (SL k) :=
    ⋂ i : Fin k, ⋂ j : Fin k, ⋂ _h : i ≠ j, {a : SL k | a.1 i j=0}
  let nonneg : Set (SL k) :=
    ⋂ i : Fin k, {a : SL k | 0 ≤ a.1 i i}
  have hOff : IsClosed off := by
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (entry_continuous i j) continuous_const
  have hNonneg : IsClosed nonneg := by
    exact isClosed_iInter fun i => isClosed_le continuous_const (entry_continuous i i)
  have he : (cartan k : Set (SL k))=off ∩ nonneg := by
    ext a
    change a ∈ cartan k ↔ a ∈ off ∩ nonneg
    simp only [mem_cartan,off,nonneg,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq,
      IsPositiveDiagonal]
    constructor
    · exact fun ⟨hd,hp⟩ => ⟨hd,fun i => (hp i).le⟩
    · rintro ⟨hd,hn⟩
      refine ⟨hd,fun i => ?_⟩
      have hDet : (Matrix.diagonal (fun j => a.1 j j)).det=1 :=
        Matrix.det_diagonal.trans (diagonal_product a hd)
      have hne := Matrix.SpecialLinearGroup.diagonal_neZero (fun j => a.1 j j) hDet i
      exact lt_of_le_of_ne (hn i) hne.symm
  rw [he]
  exact hOff.inter hNonneg

private def cartanOrbit {k : ℕ} (x : LatticeSpace k) : Set (LatticeSpace k) :=
  {y | ∃ a : SL k, a ∈ cartan k ∧ a • x = y}

private theorem preimage_cartan_orbit {k : ℕ} {a : SL k} (ha : a ∈ cartan k)
    (x : LatticeSpace k) :
    (fun y : LatticeSpace k => a • y) ⁻¹' cartanOrbit x = cartanOrbit x := by
  ext y
  change (∃ b : SL k, b ∈ cartan k ∧ b • x = a • y) ↔
    (∃ b : SL k, b ∈ cartan k ∧ b • x = y)
  constructor
  · rintro ⟨b,hb,hx⟩
    refine ⟨a⁻¹*b,(cartan k).mul_mem ((cartan k).inv_mem ha) hb,?_⟩
    rw [mul_smul,hx,inv_smul_smul]
  · rintro ⟨b,hb,hx⟩
    exact ⟨a*b,(cartan k).mul_mem ha hb,by rw [mul_smul,hx]⟩

private theorem homogeneous_of_charged_cartan_orbit {k : ℕ} (μ : Measure (LatticeSpace k))
    (hinv : ∀ a : SL k, IsPositiveDiagonal a → LeftInvariant μ a) (herg : CartanErgodic μ)
    (x : LatticeSpace k) (hc : IsClosed (cartanOrbit x)) (hMass : μ (cartanOrbit x) ≠ 0) :
    IsHomogeneous μ := by
  letI : BorelSpace (LatticeSpace k) := ⟨rfl⟩
  have hOne : μ (cartanOrbit x)=1 := by
    apply (herg (cartanOrbit x) hc.measurableSet ?_).resolve_left hMass
    intro a ha
    rw [preimage_cartan_orbit ((mem_cartan a).mpr ha) x] <;> exact Filter.EventuallyEq.rfl
  exact ⟨cartan k,x,cartan_closed k,cartan_connected k,fun a => (mem_cartan a).mpr,
    fun a ha => hinv a ((mem_cartan a).mp ha),hc,hOne⟩

private def orbitNull (μ : Measure (LatticeSpace 3)) : Prop :=
  ∀ x : LatticeSpace 3, IsClosed (cartanOrbit x) → μ (cartanOrbit x)=0

private def fullSupport (μ : Measure (LatticeSpace 3)) : Prop :=
  ∀ U : Set (LatticeSpace 3), IsOpen U → U.Nonempty → μ U ≠ 0

/-- Full-support measures that give zero mass to every closed Cartan orbit. -/
def H1 : Prop :=
  ∀ μ : Measure (LatticeSpace 3), IsProbabilityMeasure μ →
    (∀ a : SL 3, IsPositiveDiagonal a → LeftInvariant μ a) → CartanErgodic μ →
    (∀ S : Set (LatticeSpace 3), S.Countable → μ S=0) →
    orbitNull μ → fullSupport μ → IsHomogeneous μ

/-- Measures of proper support assigning zero mass to every closed Cartan orbit. -/
def H2 : Prop :=
  ∀ μ : Measure (LatticeSpace 3), IsProbabilityMeasure μ →
    (∀ a : SL 3, IsPositiveDiagonal a → LeftInvariant μ a) → CartanErgodic μ →
    (∀ S : Set (LatticeSpace 3), S.Countable → μ S=0) → orbitNull μ →
    (∃ U : Set (LatticeSpace 3), IsOpen U ∧ U.Nonempty ∧ μ U=0) → IsHomogeneous μ

theorem main : H1 → H2 → OMA.R_wp_margulis_R1.H1 := by
  intro hOne hTwo μ hProb hInv hErg hCount
  by_cases hMass : ∃ x : LatticeSpace 3, IsClosed (cartanOrbit x) ∧ μ (cartanOrbit x) ≠ 0
  · obtain ⟨x,hClosed,hPositive⟩ := hMass
    exact homogeneous_of_charged_cartan_orbit μ hInv hErg x hClosed hPositive
  have hNull : orbitNull μ := by
    intro x hClosed
    by_contra h
    exact hMass ⟨x,hClosed,h⟩
  by_cases hFull : fullSupport μ
  · exact hOne μ hProb hInv hErg hCount hNull hFull
  · unfold fullSupport at hFull
    push Not at hFull
    exact hTwo μ hProb hInv hErg hCount hNull hFull

end

end OMA.R_wp_margulis_R1_H1_R1
