import OMAStatements.S_arxiv_1908_03647
import Mathlib

namespace OMA.R_arxiv_1908_03647_R1
open OMA.S_arxiv_1908_03647
open Matrix Set Module.End
open scoped BigOperators Matrix

private theorem spectrum_vec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  rw [← Matrix.spectrum_toLin' A, ← hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, mem_eigenspace_iff.mp hv.1⟩
  · rintro ⟨v, hv, e⟩
    exact hasEigenvalue_of_hasEigenvector (show HasEigenvector A.toLin' z v from ⟨mem_eigenspace_iff.mpr e, hv⟩)

private theorem complex_perm {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (p.permMatrix ℝ).map Complex.ofReal = p.permMatrix ℂ := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Matrix.map_apply]
  split <;> simp_all

private theorem lift_sum {n : ℕ} (w : Equiv.Perm (Fin n) → ℝ) :
    (∑ p, w p • p.permMatrix ℝ).map Complex.ofReal = ∑ p, w p • p.permMatrix ℂ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← complex_perm p]
  rfl

private theorem peripheral {n : ℕ} {z : ℂ} (hz : z ∈ eigenvalueRegion n) :
    ‖z‖ ≤ 1 ∧ (‖z‖ = 1 → ∃ p : Equiv.Perm (Fin n), z ∈ complexSpectrum (p.permMatrix ℝ)) := by
  classical
  obtain ⟨A, hA, hzA⟩ := hz
  obtain ⟨v, hv, ev⟩ := (spectrum_vec _ _).mp hzA
  obtain ⟨w, hw, hsum, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  rw [lift_sum, Matrix.sum_mulVec] at ev
  simp only [Matrix.smul_mulVec, Matrix.permMatrix_mulVec] at ev
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  let u (p : Equiv.Perm (Fin n)) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (v ∘ p)
  let K := convexHull ℝ (Set.range u)
  have hn (p : Equiv.Perm (Fin n)) : ‖u p‖ = ‖x‖ := by
    simp [u, x, EuclideanSpace.norm_eq, p.sum_comp _ (fun i => ‖v i‖ ^ 2)]
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (fun e => hv (congrArg WithLp.ofLp e))
  have he : ∑ p, w p • u p = z • x := by
    simpa only [u, x, WithLp.toLp_sum, WithLp.toLp_smul] using congrArg (WithLp.toLp 2) ev
  have hk : z • x ∈ K := by
    rw [← he]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hsum
      (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hball : K ⊆ Metric.closedBall 0 ‖x‖ := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨p,rfl⟩
    simpa using (hn p).le
  have hb := hball hk
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul] at hb
  refine ⟨?_, ?_⟩
  · nlinarith
  · intro hunit
    have hs : z • x ∈ Metric.sphere 0 ‖x‖ := by
      simp [norm_smul, hunit]
    have hxtr := StrictConvexSpace.sphere_subset_extremePoints_closedBall _ hx.ne' hs
    obtain ⟨p, hp⟩ := extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset hball ⟨hk, hxtr⟩)
    refine ⟨p, (spectrum_vec _ _).mpr ⟨v, hv, ?_⟩⟩
    rw [complex_perm, Matrix.permMatrix_mulVec]
    exact congrArg WithLp.ofLp hp

private theorem collinear_hull {ι E : Type*} [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E] (u : ι → E) (h : Collinear ℝ (Set.range u))
    {x : E} (hx : x ∈ convexHull ℝ (Set.range u)) :
    ∃ i j, x ∈ segment ℝ (u i) (u j) := by
  classical
  obtain ⟨base, d, line⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  have repr (i : ι) : ∃ r : ℝ, u i = r • d + base := line _ ⟨i, rfl⟩
  choose r hr using repr
  obtain ⟨i, _, lo⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  obtain ⟨j, _, hi⟩ := Finset.univ.exists_max_image r Finset.univ_nonempty
  refine ⟨i, j, convexHull_min (fun y hy => ?_) (convex_segment _ _) hx⟩
  obtain ⟨k, rfl⟩ := hy
  have hk : r k ∈ segment ℝ (r i) (r j) := by
    rw [segment_eq_Icc (lo j (Finset.mem_univ j))]
    exact ⟨lo k (Finset.mem_univ k), hi k (Finset.mem_univ k)⟩
  obtain ⟨a,b,ha,hb,hab,hrk⟩ := hk
  refine ⟨a,b,ha,hb,hab,?_⟩
  rw [hr i, hr j, hr k, smul_add, smul_add, smul_smul, smul_smul,
    add_add_add_comm, ← add_smul, ← add_smul, hab, one_smul]
  exact congrArg (fun t : ℝ => t • d + base) hrk

/-- The projection defining the eigenvalue region is closed. -/
def H1 : Prop := ∀ n : ℕ, IsClosed (eigenvalueRegion n)

/-- Strictly subunit boundary eigenvalues have an eigenvector whose permuted
coordinates contain a collinear family spanning its scalar multiple by convexity. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ z ∈ frontier (eigenvalueRegion n), ‖z‖ < 1 →
  ∃ (v : Fin n → ℂ) (S : Finset (Equiv.Perm (Fin n))), v ≠ 0 ∧ S.Nonempty ∧
    Collinear ℝ (Set.range fun p : S => v ∘ p.val) ∧
    z • v ∈ convexHull ℝ (Set.range fun p : S => v ∘ p.val)

private theorem lift_pair {n : ℕ} (a b : ℝ) (p q : Equiv.Perm (Fin n)) :
    (a • p.permMatrix ℝ + b • q.permMatrix ℝ).map Complex.ofReal =
      a • p.permMatrix ℂ + b • q.permMatrix ℂ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
  rw [← complex_perm p, ← complex_perm q]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1908_03647.main := by
  intro closed witness n hn z hz
  obtain ⟨hle, hper⟩ := peripheral (((closed n).closure_eq ▸ frontier_subset_closure hz) :
    z ∈ eigenvalueRegion n)
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨v, S, hv, hS, hline, hspan⟩ := witness n hn z hz hlt
    let : Nonempty S := hS.to_subtype
    obtain ⟨p,q,a,b,ha,hb,hab,h⟩ := collinear_hull _ hline hspan
    refine ⟨p.val, q.val, a, ⟨ha, by linarith⟩, (spectrum_vec _ _).mpr ⟨v, hv, ?_⟩⟩
    rw [show 1-a = b by linarith, lift_pair, Matrix.add_mulVec]
    simpa only [Matrix.smul_mulVec, Matrix.permMatrix_mulVec] using h
  · obtain ⟨p, hp⟩ := hper heq
    exact ⟨p, p, 1, by simp, by simpa using hp⟩

end OMA.R_arxiv_1908_03647_R1
