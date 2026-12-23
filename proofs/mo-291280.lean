import OMAStatements.S_mo_291280
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

namespace OMA.S_mo_291280.Helper

private noncomputable abbrev ringOf (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc
    R.mul_comm R.one_mul R.left_distrib

private noncomputable abbrev groupOf {R : CommRingData} (V : RingModule R) :
    AddCommGroup V.Vec :=
  letI : Add V.Vec := ⟨V.add⟩
  letI : Neg V.Vec := ⟨V.neg⟩
  letI : Zero V.Vec := ⟨V.zero⟩
  { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with
    add_comm := V.add_comm }

private noncomputable abbrev moduleOf (R : CommRingData) (V : RingModule R) :
    let _ := ringOf R
    let _ := groupOf V
    Module R.Carrier V.Vec :=
  let _ := ringOf R
  let _ := groupOf V
  letI : SMul R.Carrier V.Vec := ⟨V.smul⟩
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

private theorem inversePair {R : CommRingData} (c : CutoffPair R)
    (V : RingModule R) (p : V.Vec × V.Vec) :
    totalGluingAdj V c (totalGluing V c p) = p ∧
      totalGluing V c (totalGluingAdj V c p) = p := by
  let _ := ringOf R
  let _ := groupOf V
  let _ := moduleOf R V
  have hsq : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
  rcases p with ⟨x, y⟩
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · change c.φ₁ • (c.φ₁ • x + c.φ₂ • y) +
      (-c.φ₂) • ((-c.φ₂) • x + c.φ₁ • y) = x
    match_scalars <;> first | (linear_combination hsq <;> done) | ring
  · change c.φ₂ • (c.φ₁ • x + c.φ₂ • y) +
      c.φ₁ • ((-c.φ₂) • x + c.φ₁ • y) = y
    match_scalars <;> first | (linear_combination hsq <;> done) | ring
  · change c.φ₁ • (c.φ₁ • x + (-c.φ₂) • y) +
      c.φ₂ • (c.φ₂ • x + c.φ₁ • y) = x
    match_scalars <;> first | (linear_combination hsq <;> done) | ring
  · change (-c.φ₂) • (c.φ₁ • x + (-c.φ₂) • y) +
      c.φ₁ • (c.φ₂ • x + c.φ₁ • y) = y
    match_scalars <;> first | (linear_combination hsq <;> done) | ring

private theorem innerPair {R : CommRingData} (c : CutoffPair R)
    (x y : R.Carrier × R.Carrier) :
    pairInner R (totalGluing (selfModule R) c x) (totalGluing (selfModule R) c y) =
      pairInner R x y := by
  let _ := ringOf R
  have hsq : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
  change (c.φ₁ * x.1 + c.φ₂ * x.2) * (c.φ₁ * y.1 + c.φ₂ * y.2) +
      ((-c.φ₂) * x.1 + c.φ₁ * x.2) * ((-c.φ₂) * y.1 + c.φ₁ * y.2) =
    x.1 * y.1 + x.2 * y.2
  linear_combination (x.1 * y.1 + x.2 * y.2) * hsq

private theorem conjugation {R : CommRingData} (c : CutoffPair R)
    (V : RingModule R) (D : FirstOrderOp V c) (p : V.Vec × V.Vec) :
    let q := totalGluing V c p
    let r := totalGluingAdj V c (D.apply q.1, D.apply q.2)
    let k := gluingPerturb V c p
    r = (V.add (D.apply p.1) k.1, V.add (D.apply p.2) k.2) := by
  let _ := ringOf R
  let _ := groupOf V
  let _ := moduleOf R V
  have hsq : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
  have horth : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 := c.deriv_orth
  rcases p with ⟨x, y⟩
  dsimp only [totalGluing, totalGluingAdj, gluingPerturb, cutoffOmega]
  rw [D.map_add, D.map_add, D.leibniz_φ₁, D.leibniz_φ₂,
    D.leibniz_neg_φ₂, D.leibniz_φ₁]
  refine Prod.ext ?_ ?_
  · change c.φ₁ • ((c.dφ₁ • x + c.φ₁ • D.apply x) + (c.dφ₂ • y + c.φ₂ • D.apply y)) +
      (-c.φ₂) • (((-c.dφ₂) • x + (-c.φ₂) • D.apply x) + (c.dφ₁ • y + c.φ₁ • D.apply y)) =
    D.apply x + (c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁)) • y
    match_scalars <;>
      first | (linear_combination hsq <;> done) | (linear_combination horth <;> done) | ring
  · change c.φ₂ • ((c.dφ₁ • x + c.φ₁ • D.apply x) + (c.dφ₂ • y + c.φ₂ • D.apply y)) +
      c.φ₁ • (((-c.dφ₂) • x + (-c.φ₂) • D.apply x) + (c.dφ₁ • y + c.φ₁ • D.apply y)) =
    D.apply y + (-(c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁))) • x
    match_scalars <;>
      first | (linear_combination hsq <;> done) | (linear_combination horth <;> done) | ring

private theorem omegaSquare {R : CommRingData} (c : CutoffPair R) :
    R.mul (cutoffOmega c) (cutoffOmega c) =
      R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂) := by
  let _ := ringOf R
  have hsq : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
  have horth : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 := c.deriv_orth
  change (c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁)) * (c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁)) =
    c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂
  linear_combination (c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂) * hsq -
    (c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂) * horth

private theorem perturbEnergy {R : CommRingData} (c : CutoffPair R)
    (x : R.Carrier × R.Carrier) :
    pairInner R (gluingPerturb (selfModule R) c x) (gluingPerturb (selfModule R) c x) =
      R.mul (R.add (R.mul c.dφ₁ c.dφ₁) (R.mul c.dφ₂ c.dφ₂)) (pairInner R x x) := by
  let _ := ringOf R
  have h : cutoffOmega c * cutoffOmega c = c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂ :=
    omegaSquare c
  change (cutoffOmega c * x.2) * (cutoffOmega c * x.2) +
      ((-cutoffOmega c) * x.1) * ((-cutoffOmega c) * x.1) =
    (c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂) * (x.1 * x.1 + x.2 * x.2)
  linear_combination (x.1 * x.1 + x.2 * x.2) * h

private theorem perturbZero {R : CommRingData} (c : CutoffPair R)
    (h₁ : c.dφ₁ = R.zero) (h₂ : c.dφ₂ = R.zero)
    (V : RingModule R) (p : V.Vec × V.Vec) :
    gluingPerturb V c p = (V.zero, V.zero) := by
  let _ := ringOf R
  let _ := groupOf V
  let _ := moduleOf R V
  have ha : c.dφ₁ = 0 := h₁
  have hb : c.dφ₂ = 0 := h₂
  have h : cutoffOmega c = 0 := by
    change c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁) = 0
    simp [ha, hb]
  change (cutoffOmega c • p.2, (-cutoffOmega c) • p.1) = (0, 0)
  simp [h]

private theorem indexAdd (F : FredholmSystem) (A B S T : F.Op)
    (ha : F.IsFredholm A) (hb : F.IsFredholm B) (hs : F.IsFredholm S)
    (ht : F.IsInvertible T)
    (hrel : F.conjugate (F.oplus S T) = F.perturb (F.oplus A B)) :
    fredIndex F S = fredIndex F A + fredIndex F B ∧
      (F.IsSurjective A → F.IsSurjective B →
        F.IsSurjective (F.perturb (F.oplus A B)) →
        F.IsSurjective S ∧ F.kerDim S = F.kerDim A + F.kerDim B) := by
  have hc := F.conj_index (F.oplus S T) (F.oplus_fred S T hs (F.inv_fred T ht))
  have hp := F.perturb_index (F.oplus A B) (F.oplus_fred A B ha hb)
  rw [hrel] at hc
  have hi : fredIndex F S = fredIndex F A + fredIndex F B := by
    rw [F.oplus_ker, F.oplus_coker, F.inv_ker_zero T ht, F.inv_coker_zero T ht] at hc
    rw [F.oplus_ker, F.oplus_coker] at hp
    unfold fredIndex
    omega
  refine ⟨hi, fun hsa hsb hsp => ?_⟩
  rw [← hrel] at hsp
  have hz := (F.surj_iff_coker_zero _).mp (F.conj_surj _ hsp)
  rw [F.oplus_coker] at hz
  have hzs : F.cokerDim S = 0 := by omega
  have hza := (F.surj_iff_coker_zero A).mp hsa
  have hzb := (F.surj_iff_coker_zero B).mp hsb
  refine ⟨(F.surj_iff_coker_zero S).mpr hzs, ?_⟩
  unfold fredIndex at hi
  omega

end OMA.S_mo_291280.Helper

open OMA.S_mo_291280.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_291280.main :=
  ⟨fun _ c => ⟨inversePair c, innerPair c⟩,
   fun _ c => ⟨conjugation c, omegaSquare c, perturbEnergy c, perturbZero c⟩,
   indexAdd⟩
