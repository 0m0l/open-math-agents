import OMAStatements.S_mo_77876
import Mathlib

namespace OMA.P_mo_77876
open OMA.S_mo_77876

theorem finSum_eq : ∀ (g : Nat) (u : Fin g → Int), finSum g u = ∑ i, u i
  | 0, _ => by simp [finSum]
  | g + 1, u => by
    rw [finSum, finSum_eq g, Fin.sum_univ_castSucc]
    rfl

theorem rf (g : Nat) (x y : LatticeVec g) :
    riemannForm g x y = ∑ i, (x.u i * y.v i - x.v i * y.u i) := by
  unfold riemannForm; rw [finSum_eq]

theorem de (g : Nat) (y x : LatticeVec g) : dualEval g (polMap g y) x = riemannForm g x y := by
  unfold dualEval; rw [finSum_eq, rf]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [polMap]; ring

theorem tw (g n : Nat) (x y : LatticeVec g) :
    twistedWeil g n x y = riemannForm g x y % Int.ofNat n := by
  unfold twistedWeil canonicalWeil; rw [de]

theorem anti (g : Nat) (x y : LatticeVec g) : riemannForm g x y = -riemannForm g y x := by
  rw [rf, rf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem radd (g : Nat) (x₁ x₂ y : LatticeVec g) :
    riemannForm g (lAdd x₁ x₂) y = riemannForm g x₁ y + riemannForm g x₂ y := by
  rw [rf, rf, rf, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lAdd]; ring

theorem eF (g : Nat) (x : LatticeVec g) (i : Fin g) : riemannForm g x (basisF g i) = x.u i := by
  rw [rf]; simp [basisF]

theorem eE (g : Nat) (x : LatticeVec g) (i : Fin g) : riemannForm g x (basisE g i) = -x.v i := by
  rw [rf]; simp [basisE]

end OMA.P_mo_77876

/-- Rewrite the recursive sum as a Finset sum; every claim is then bilinear algebra of the standard
symplectic form, reduced modulo n via divisibility of the coordinate differences. -/
theorem OMA.solution : type_of% @OMA.S_mo_77876.main := by
  open OMA.S_mo_77876 OMA.P_mo_77876 in
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro g x y
    refine ⟨?_, anti g x y⟩
    rw [rf]; refine Finset.sum_eq_zero fun i _ => ?_; ring
  · intro g x₁ x₂ y c
    constructor
    · exact radd g x₁ x₂ y
    · rw [rf, rf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [lSmul]; ring
  · intro g i j
    refine ⟨?_, ?_, ?_⟩
    · rw [eF]; simp [basisE, eq_comm]
    · rw [eE]; simp [basisE]
    · rw [rf]; simp [basisF]
  · intro g y ℓ x
    refine ⟨de g y x, ?_, ?_⟩
    · cases y; simp [polInv, polMap]
    · cases ℓ; simp [polInv, polMap]
  · intro g n x y
    refine ⟨tw g n x y, ?_, ?_, ?_⟩
    · rw [tw]; exact Int.emod_one _
    · rw [tw, rf]
      have : ∑ i, ((lSmul (Int.ofNat n) x).u i * y.v i - (lSmul (Int.ofNat n) x).v i * y.u i) =
          Int.ofNat n * ∑ i, (x.u i * y.v i - x.v i * y.u i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        simp only [lSmul]; ring
      rw [this]; exact Int.mul_emod_right _ _
    · rw [tw, rf]
      rw [Finset.sum_eq_zero fun i _ => by ring]
      exact Int.zero_emod _
  · intro g n x x' y y' _ hx hy
    rw [tw, tw]
    apply Int.ModEq.eq
    apply Int.modEq_iff_dvd.mpr
    rw [rf, rf, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have ha := Int.dvd_of_emod_eq_zero (hx i).1
    have hb := Int.dvd_of_emod_eq_zero (hx i).2
    have hc := Int.dvd_of_emod_eq_zero (hy i).1
    have hd := Int.dvd_of_emod_eq_zero (hy i).2
    have e : x'.u i * y'.v i - x'.v i * y'.u i - (x.u i * y.v i - x.v i * y.u i) =
        -((x.u i - x'.u i) * y'.v i) - x.u i * (y.v i - y'.v i) +
          ((x.v i - x'.v i) * y'.u i + x.v i * (y.u i - y'.u i)) := by ring
    rw [e]
    exact ((dvd_neg.2 (ha.mul_right _)).sub (hd.mul_left _)).add
      ((hb.mul_right _).add (hc.mul_left _))
  · intro g n x₁ x₂ y _
    constructor
    · rw [tw, tw, tw, radd]; exact Int.add_emod _ _ _
    · rw [tw, tw, anti g y x₁, ← Int.add_emod]; simp
  · intro g n x _
    constructor
    · intro h i
      have h1 := h (basisF g i)
      have h2 := h (basisE g i)
      rw [tw, eF] at h1
      rw [tw, eE] at h2
      show (x.u i - (lZero g).u i) % Int.ofNat n = 0 ∧ (x.v i - (lZero g).v i) % Int.ofNat n = 0
      simp only [lZero, sub_zero]
      exact ⟨h1, Int.emod_eq_zero_of_dvd (dvd_neg.1 (Int.dvd_of_emod_eq_zero h2))⟩
    · intro h y
      rw [tw, rf]
      apply Int.emod_eq_zero_of_dvd
      apply Finset.dvd_sum
      intro i _
      have := h i
      simp only [lZero, sub_zero] at this
      exact ((Int.dvd_of_emod_eq_zero this.1).mul_right _).sub
        ((Int.dvd_of_emod_eq_zero this.2).mul_right _)
  · intro g m n x y hm hn
    rw [tw, tw]
    simp only [Int.ofNat_eq_natCast, Nat.cast_mul]
    rw [Int.emod_def (riemannForm g x y) ((m : ℤ) * n)]
    rw [show (m : ℤ) * (riemannForm g x y - m * n * (riemannForm g x y / (m * n))) =
        m * riemannForm g x y + m * n * (-(m * (riemannForm g x y / (m * n)))) by ring,
      Int.add_mul_emod_self_left, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hm)]
  · intro g n T x y
    rw [tw, tw, T.preserves_form]
  · intro h
    have := congrArg (fun z => z.u ⟨0, by decide⟩) h
    simp [sp2Shear, basisF] at this
  · intro h
    have := (h ⟨0, by decide⟩).1
    simp [basisE, lZero] at this
  · intro y
    simp [polarizedWeil, polarizedForm, finSum]
