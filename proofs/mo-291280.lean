import OMAStatements.S_mo_291280
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_291280

namespace OMA.P_mo_291280

abbrev ringOf (R : CommRingData) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

abbrev groupOf {R : CommRingData} (V : RingModule R) : AddCommGroup V.Vec :=
  letI : Add V.Vec := ⟨V.add⟩
  letI : Neg V.Vec := ⟨V.neg⟩
  letI : Zero V.Vec := ⟨V.zero⟩
  { AddGroup.ofLeftAxioms V.add_assoc V.zero_add V.add_left_neg with
    add_comm := V.add_comm }

abbrev moduleOf {R : CommRingData} (V : RingModule R) :
    letI := ringOf R
    letI := groupOf V
    Module R.Carrier V.Vec :=
  letI := ringOf R
  letI := groupOf V
  letI : SMul R.Carrier V.Vec := ⟨V.smul⟩
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

theorem rotations {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (a b : A) (h : a * a + b * b = 1) (x y : M) :
    (a • (a • x + b • y) + (-b) • ((-b) • x + a • y),
      b • (a • x + b • y) + a • ((-b) • x + a • y)) = (x, y) ∧
    (a • (a • x + (-b) • y) + b • (b • x + a • y),
      (-b) • (a • x + (-b) • y) + a • (b • x + a • y)) = (x, y) := by
  constructor <;> apply Prod.ext <;> dsimp only
  all_goals match_scalars <;> first | ring1 | linear_combination h

theorem conjugation {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (a b d e : A) (h : a * a + b * b = 1) (ho : a * d + b * e = 0)
    (x y u v : M) :
    let s := (d • x + a • u) + (e • y + b • v)
    let t := ((-e) • x + (-b) • u) + (d • y + a • v)
    (a • s + (-b) • t, b • s + a • t) =
      (u + (a * e + -(b * d)) • y, v + (-(a * e + -(b * d))) • x) := by
  dsimp only
  apply Prod.ext <;> dsimp only
  all_goals
    match_scalars <;> first
    | ring1
    | linear_combination h
    | linear_combination ho

theorem lagrange {A : Type} [CommRing A] (a b d e : A)
    (h : a * a + b * b = 1) (ho : a * d + b * e = 0) :
    (a * e + -(b * d)) * (a * e + -(b * d)) = d * d + e * e := by
  calc
    _ = (a * a + b * b) * (d * d + e * e) - (a * d + b * e)^2 := by ring
    _ = _ := by simp [h, ho]

end OMA.P_mo_291280

open OMA.P_mo_291280

theorem OMA.solution : type_of% @OMA.S_mo_291280.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R c
    letI := ringOf R
    have h : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    constructor
    · intro V p
      letI := groupOf V
      letI := moduleOf V
      exact rotations c.φ₁ c.φ₂ h p.1 p.2
    · intro x y
      let a := c.φ₁
      let b := c.φ₂
      change (a*x.1 + b*x.2)*(a*y.1 + b*y.2) + ((-b)*x.1 + a*x.2)*((-b)*y.1 + a*y.2) =
        x.1*y.1 + x.2*y.2
      calc
        _ = (a*a + b*b) * (x.1*y.1 + x.2*y.2) := by ring
        _ = _ := by rw [show a*a + b*b = 1 from h, one_mul]
  · intro R c
    letI := ringOf R
    have h : c.φ₁ * c.φ₁ + c.φ₂ * c.φ₂ = 1 := c.sq_sum
    have ho : c.φ₁ * c.dφ₁ + c.φ₂ * c.dφ₂ = 0 := c.deriv_orth
    have hl : cutoffOmega c * cutoffOmega c = c.dφ₁ * c.dφ₁ + c.dφ₂ * c.dφ₂ :=
      lagrange c.φ₁ c.φ₂ c.dφ₁ c.dφ₂ h ho
    refine ⟨?_, hl, ?_, ?_⟩
    · intro V D p
      letI := groupOf V
      letI := moduleOf V
      simp only [totalGluing, totalGluingAdj, gluingPerturb, D.map_add, D.leibniz_φ₁,
        D.leibniz_φ₂, D.leibniz_neg_φ₂]
      exact conjugation c.φ₁ c.φ₂ c.dφ₁ c.dφ₂ h ho p.1 p.2 (D.apply p.1) (D.apply p.2)
    · intro x
      let w := cutoffOmega c
      change (w*x.2)*(w*x.2) + ((-w)*x.1)*((-w)*x.1) =
        (c.dφ₁*c.dφ₁ + c.dφ₂*c.dφ₂)*(x.1*x.1 + x.2*x.2)
      rw [← hl]
      ring
    · intro h₁ h₂ V p
      letI := groupOf V
      letI := moduleOf V
      have hw : cutoffOmega c = 0 := by
        change c.φ₁ * c.dφ₂ + -(c.φ₂ * c.dφ₁) = 0
        change c.dφ₁ = 0 at h₁
        change c.dφ₂ = 0 at h₂
        simp [h₁, h₂]
      change (cutoffOmega c • p.2, (-(cutoffOmega c)) • p.1) = (0, 0)
      simp [hw]
  · intro F D₁ D₂ Ds Dt h₁ h₂ hs ht hg
    have hk := F.inv_ker_zero Dt ht
    have hc := F.inv_coker_zero Dt ht
    have hi := (F.conj_index _ (F.oplus_fred _ _ hs (F.inv_fred _ ht))).symm
    rw [hg, F.perturb_index _ (F.oplus_fred _ _ h₁ h₂), F.oplus_ker, F.oplus_coker,
      F.oplus_ker, F.oplus_coker, hk, hc, Nat.add_zero, Nat.add_zero] at hi
    have hadd : fredIndex F Ds = fredIndex F D₁ + fredIndex F D₂ := by
      unfold fredIndex
      omega
    refine ⟨hadd, ?_⟩
    intro s₁ s₂ sp
    have ss := F.conj_surj _ (hg ▸ sp)
    have hcs := (F.surj_iff_coker_zero _).mp ss
    rw [F.oplus_coker, hc, Nat.add_zero] at hcs
    refine ⟨(F.surj_iff_coker_zero _).mpr hcs, ?_⟩
    unfold fredIndex at hadd
    rw [hcs, (F.surj_iff_coker_zero _).mp s₁, (F.surj_iff_coker_zero _).mp s₂] at hadd
    omega
