import OMAStatements.S_mo_119582
import Mathlib

open OMA.S_mo_119582

namespace KummerProof

noncomputable section

lemma integralRe (z : ℂ) (hz : z ∈ gaussianLattice) : ∃ n : ℤ, z.re = n := by
  unfold gaussianLattice at hz
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [ha, hb]⟩
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨-a, by simp [ha]⟩

lemma half : (1 / 2 : ℂ) ∉ gaussianLattice := by
  intro h
  obtain ⟨n, hn⟩ := integralRe _ h
  have hr : (1 / 2 : ℝ) = n := by
    rw [← Complex.ofReal_inj]
    rw [← hn]
    norm_num
  have he : 2 * n = (1 : ℤ) := by
    exact_mod_cast (show (2 : ℝ) * n = 1 by linarith)
  omega

lemma unitMem : (1 : ℂ) ∈ gaussianLattice :=
  AddSubgroup.subset_closure (by simp)

def reflection : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by simp [add_comm]
  map_smul' c z := by simp

def phi : AffineAutA where
  linear := reflection
  preserves_lattice z := by
    change (z.1 ∈ gaussianLattice ∧ z.2 ∈ gaussianLattice) ↔
      (z.1 ∈ gaussianLattice ∧ -z.2 ∈ gaussianLattice)
    simp
  trans := (1 / 2, 1 / 2)

lemma determinant : LinearMap.det phi.linear.toLinearMap = (-1 : ℂ) := by
  change LinearMap.det (LinearMap.prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (-(LinearMap.id : ℂ →ₗ[ℂ] ℂ))) = _
  rw [LinearMap.det_prodMap, ← neg_one_smul ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ),
    LinearMap.det_smul]
  simp

def pt (x y : ℂ) : AbelianSurface := QuotientAddGroup.mk (x, y)

lemma ptEq (x y a b : ℂ) : pt x y = pt a b ↔
    -x + a ∈ gaussianLattice ∧ -y + b ∈ gaussianLattice := by
  unfold pt
  rw [QuotientAddGroup.eq]
  rfl

lemma act (x y : ℂ) : phi.toFun (pt x y) = pt (x + 1/2) (-y + 1/2) := rfl
lemma opposite (x y : ℂ) : -pt x y = pt (-x) (-y) := rfl

lemma commutes (p : AbelianSurface) : phi.toFun (-p) = -phi.toFun p := by
  refine QuotientAddGroup.induction_on p ?_
  rintro ⟨x, y⟩
  change phi.toFun (-pt x y) = -phi.toFun (pt x y)
  rw [opposite, act, act, opposite, ptEq]
  constructor <;> convert gaussianLattice.neg_mem unitMem using 1 <;> ring

lemma twice (p : AbelianSurface) : phi.toFun (phi.toFun p) = p := by
  refine QuotientAddGroup.induction_on p ?_
  rintro ⟨x, y⟩
  change phi.toFun (phi.toFun (pt x y)) = pt x y
  rw [act, act, ptEq]
  constructor
  · convert gaussianLattice.neg_mem unitMem using 1 <;> ring
  · convert gaussianLattice.zero_mem using 1 <;> ring

lemma free (p : AbelianSurface) : ¬ (phi.toFun p = p ∨ phi.toFun p = -p) := by
  refine QuotientAddGroup.induction_on p ?_
  rintro ⟨x, y⟩
  change ¬ (phi.toFun (pt x y) = pt x y ∨ phi.toFun (pt x y) = -pt x y)
  rw [act, opposite, ptEq, ptEq]
  rintro (h | h)
  · apply half
    convert gaussianLattice.neg_mem h.1 using 1 <;> ring
  · apply half
    convert gaussianLattice.neg_mem h.2 using 1 <;> ring

end
end KummerProof

open KummerProof

theorem OMA.solution : type_of% @OMA.S_mo_119582.main := by
  refine ⟨phi, commutes, twice, ?_, ?_, determinant⟩
  · rintro (q | ⟨p, l⟩)
    · refine Quotient.inductionOn q ?_
      intro x
      apply congrArg Sum.inl
      apply Quotient.sound
      exact Or.inl (twice x.1)
    · apply congrArg Sum.inr
      apply Prod.ext
      · exact Subtype.ext (twice p.1)
      · induction l using Projectivization.ind with
        | h v hv =>
          simp only [AffineAutA.inducedOnKummer, Projectivization.map_mk]
          have e : phi.linear.toLinearMap (phi.linear.toLinearMap v) = v := by
            change (v.1, - -v.2) = v
            simp
          simp only [e]
  · rintro (q | ⟨p, l⟩)
    · refine Quotient.inductionOn q ?_
      intro x h
      exact free x.1 (Quotient.exact (Sum.inl.inj h))
    · intro h
      exact free p.1 (Or.inl (congrArg (fun z => z.1.val) (Sum.inr.inj h)))
