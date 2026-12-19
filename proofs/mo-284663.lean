import OMAStatements.S_mo_284663

open OMA.S_mo_284663 Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable section
namespace PairProof

abbrev E := EuclideanSpace ℝ (Fin 3)

local instance dimE : Fact (finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
local instance dimC : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

def L : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => !₂[-x 0, -x 1, x 2]
    map_add' := by intro x y; ext i; fin_cases i <;> simp [add_comm]
    map_smul' := by intro r x; ext i; fin_cases i <;> simp }

def pole : SphereTwo := ⟨!₂[0,0,1], by
  rw [mem_sphere_zero_iff_norm]
  have h := EuclideanSpace.norm_sq_eq (!₂[(0:ℝ),0,1])
  simp [Fin.sum_univ_succ] at h
  rcases h with h | h <;> nlinarith [norm_nonneg (!₂[(0:ℝ),0,1])]⟩

lemma preserves (x : SphereTwo) : L x ∈ SphereTwo := by
  have h := x.property
  rw [mem_sphere_zero_iff_norm] at h ⊢
  have he : ‖L x‖ ^ 2 = ‖(x : E)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ, L]
  nlinarith [norm_nonneg (L x)]

def turn : C(SphereTwo, SphereTwo) :=
  ⟨fun x => ⟨L x, preserves x⟩, by fun_prop⟩

lemma smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ turn := by
  apply ContMDiff.codRestrict_sphere (f := fun x : SphereTwo => L x)
  exact L.contDiff.contMDiff.comp contMDiff_coe_sphere

lemma fixed (x : SphereTwo) : turn x = x ↔ x = pole ∨ x = -pole := by
  constructor
  · intro hx
    have h : L x = (x : E) := congrArg Subtype.val hx
    have h0 := congrArg (fun z : E => z 0) h
    have h1 := congrArg (fun z : E => z 1) h
    simp [L] at h0 h1
    have a : (x : E) 0 = 0 := by linarith
    have b : (x : E) 1 = 0 := by linarith
    have c := EuclideanSpace.norm_sq_eq (x : E)
    simp [Fin.sum_univ_succ, a, b] at c
    have hc : (x : E) 2 = 1 ∨ (x : E) 2 = -1 := by
      apply sq_eq_one_iff.mp
      exact c.symm
    rcases hc with c | c
    · left; apply Subtype.ext; ext i; fin_cases i <;> simp [pole,a,b,c]
    · right; apply Subtype.ext; ext i; fin_cases i <;> simp [pole,a,b,c]
  · rintro (rfl | rfl) <;> apply Subtype.ext <;> ext i <;> fin_cases i <;>
      simp [turn,L,pole]

lemma flipOnPlane (x : SphereTwo) (hx : turn x = x) (y : E)
    (hy : inner ℝ (x : E) y = 0) : L y = -y := by
  have h : y 2 = 0 := by
    rcases (fixed x).mp hx with rfl | rfl <;>
      simpa [pole, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ] using hy
  ext i
  fin_cases i <;> simp [L,h]

lemma positive (x : SphereTwo) (hx : turn x = x) : 0 < localDet (n := 2) turn x := by
  let inc : SphereTwo → E := Subtype.val
  let D (z : SphereTwo) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    mfderiv (𝓡 2) 𝓘(ℝ, E) inc z
  have hi : MDifferentiable (𝓡 2) 𝓘(ℝ, E) inc :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) turn x
  have he : (D (turn x)).comp A = L.comp (D x) := by
    have h := mfderiv_comp x (hi (turn x)) (smooth.mdifferentiable (by simp) x)
    have k := mfderiv_comp x (L.differentiable.mdifferentiable (inc x)) (hi x)
    rw [mfderiv_eq_fderiv, L.fderiv] at k
    exact h.symm.trans k
  rw [show D (turn x) = D x from congrArg D hx] at he
  have hd : A.toLinearMap - LinearMap.id =
      (-2 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) := by
    apply LinearMap.ext
    intro v
    have hv : D x v ∈ (ℝ ∙ (x : E))ᗮ := by
      rw [← range_mfderiv_coe_sphere (n := 2) x]
      exact ⟨v,rfl⟩
    have hh := DFunLike.congr_fun he v
    change D x (A v) = L (D x v) at hh
    rw [flipOnPlane x hx _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)] at hh
    apply mfderiv_coe_sphere_injective (n := 2) x
    change D x (A v - v) = D x ((-2 : ℝ) • v)
    rw [map_sub, hh, map_smul, neg_smul, two_smul]
    abel
  suffices h : 0 < LinearMap.det (A.toLinearMap - LinearMap.id) from h
  rw [hd, LinearMap.det_smul, LinearMap.det_id]
  norm_num

open Real in
def rot (t : ℝ) (x : E) : E :=
  !₂[cos t * x 0 - sin t * x 1, sin t * x 0 + cos t * x 1, x 2]

lemma rot_mem (t : ℝ) (x : SphereTwo) : rot t x ∈ SphereTwo := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖rot t x‖ ^ 2 = ‖(x : E)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [rot, Fin.sum_univ_succ]
    linear_combination ((x : E) 0 ^ 2 + (x : E) 1 ^ 2) * Real.sin_sq_add_cos_sq t
  have hx := mem_sphere_zero_iff_norm.mp x.property
  nlinarith [norm_nonneg (rot t x)]

lemma hom : (ContinuousMap.id SphereTwo).Homotopic turn := by
  refine ⟨{
    toFun := fun p => ⟨rot (p.1.val * Real.pi) p.2, rot_mem _ _⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [rot] <;> fun_prop
  · intro x
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [rot]
  · intro x
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [rot,turn,L]

lemma pair (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [ConnectedSpace M] [CompactSpace M] [Nontrivial M] : CompactConnectedPair n M := by
  refine ⟨inferInstance, inferInstance, inferInstance, exists_pair_ne M,
    contMDiff_snd, contMDiff_fst, contMDiff_id.prodMk contMDiff_id,
    contMDiff_snd.prodMk contMDiff_fst, contMDiff_fst.prodMk ?_⟩
  exact contMDiff_snd.comp contMDiff_snd

local instance circleNontriv : Nontrivial Circle :=
  ⟨⟨_, _, Circle.exp_pi_ne_one⟩⟩

lemma circ : PairGraphIntersection 1 Circle 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (1 : Circle)
  let p := PathConnectedSpace.somePath (1 : Circle) a
  refine ⟨⟨fun x => a * x, by fun_prop⟩, ∅, contMDiff_mul_left, ?_, ?_, by simp, by simp⟩
  · exact ⟨{
      toFun := fun z => p z.1 * z.2
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp [p]
      map_one_left := by intro x; simp [p] }⟩
  · intro x
    simp [ha]

lemma poles : pole ≠ -pole := by
  intro h
  have := congrArg (fun x : SphereTwo => (x : E) 2) h
  change (1 : ℝ) = -1 at this
  norm_num at this

lemma two : PairGraphIntersection 2 SphereTwo 2 := by
  classical
  refine ⟨turn, {pole,-pole}, smooth, hom, ?_, ?_, ?_⟩
  · intro x
    simp [fixed]
  · intro x hx
    exact (positive x ((fixed x).mpr (by simpa using hx))).ne'
  · have a := positive pole ((fixed pole).mpr (.inl rfl))
    have b := positive (-pole) ((fixed _).mpr (.inr rfl))
    norm_num [poles, a, b]

lemma compactTwo : CompactConnectedPair 2 SphereTwo := by
  letI : Nontrivial SphereTwo := ⟨⟨_,_,poles⟩⟩
  letI : ConnectedSpace SphereTwo :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere (by norm_num [← finrank_eq_rank, E]) (0 : E) zero_le_one)
  exact pair 2 SphereTwo

open Cardinal

lemma size (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (h : 1 ≤ finrank ℝ V) : #V = 𝔠 := by
  rw [mk_congr (Module.finBasis ℝ V).equivFun.toEquiv, mk_arrow, lift_id, lift_id,
    mk_real, mk_fin, power_natCast, power_nat_eq aleph0_lt_continuum.le h]

lemma sphereSize {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (n : ℕ) [d : Fact (finrank ℝ V = n + 1)]
    (hn : 1 ≤ n) (v : sphere (0 : V) 1) : #(sphere (0 : V) 1) = 𝔠 := by
  apply le_antisymm
  · exact (mk_set_le _).trans_eq (size V (by rw [d.out]; omega))
  · have hs := (stereographic' n v).surjective_of_target_eq_univ (stereographic'_target v)
    exact (size (EuclideanSpace ℝ (Fin n)) (by simpa using hn)).symm.le.trans (mk_le_of_surjective hs)

lemma equiv : Nonempty (SphereTwo ≃ Circle) := by
  apply Cardinal.eq.mp
  exact (sphereSize 2 (by decide) pole).trans (sphereSize 1 le_rfl (1 : Circle)).symm

lemma compactCircle : CompactConnectedPair 1 Circle := pair 1 Circle

end PairProof

open PairProof in
theorem OMA.solution : type_of% @OMA.S_mo_284663.main := by
  refine ⟨compactTwo, two, compactCircle, circ, ?_⟩
  rintro ⟨Q, h, h₂, h₁⟩
  have he := h SphereTwo Circle PairProof.equiv
  omega
