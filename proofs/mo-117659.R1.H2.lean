import OMAReductions.R_mo_117659_R1
import Mathlib

namespace OMA_mo_117659_R1_H2

noncomputable section

open OMA.S_mo_117659

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev F (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Basic sphere, coordinates, Householder reflections, and Mobius generators -/

lemma norm_eq_one_of_mem_sph {n : ℕ} {x : E n} (hx : x ∈ Sph n) : ‖x‖ = 1 := by
  simpa [Sph, Metric.mem_sphere, dist_zero_right] using hx

lemma mem_sph_of_norm_eq_one {n : ℕ} {x : E n} (hx : ‖x‖ = 1) : x ∈ Sph n := by
  simpa [Sph, Metric.mem_sphere, dist_zero_right] using hx

def northVec (n : ℕ) : E n := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)

lemma norm_northVec (n : ℕ) : ‖northVec n‖ = 1 := by
  simp [northVec]

def northPole (n : ℕ) : Sph n :=
  ⟨northVec n, mem_sph_of_norm_eq_one (norm_northVec n)⟩

lemma northVec_apply_zero (n : ℕ) : northVec n 0 = 1 := by
  simp [northVec]

lemma northVec_apply_succ (n : ℕ) (i : Fin n) : northVec n i.succ = 0 := by
  simp [northVec]

def embLin (n : ℕ) : F n →ₗ[ℝ] E n where
  toFun u := WithLp.equiv 2 (Fin (n + 1) → ℝ) |>.symm (Fin.cons 0 (WithLp.equiv 2 (Fin n → ℝ) u))
  map_add' u v := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' c u := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

lemma embLin_apply_zero {n : ℕ} (u : F n) : embLin n u 0 = 0 := by
  simp [embLin]

lemma embLin_apply_succ {n : ℕ} (u : F n) (i : Fin n) : embLin n u i.succ = u i := by
  simp [embLin]

def emb (n : ℕ) : F n →ₗᵢ[ℝ] E n :=
  (embLin n).isometryOfInner (by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_succ, embLin_apply_zero,
      embLin_apply_succ, mul_zero, zero_add])

lemma emb_apply_zero {n : ℕ} (u : F n) : emb n u 0 = 0 := embLin_apply_zero u
lemma emb_apply_succ {n : ℕ} (u : F n) (i : Fin n) : emb n u i.succ = u i := embLin_apply_succ u i

def proj (n : ℕ) : E n →ₗ[ℝ] F n where
  toFun x := WithLp.equiv 2 (Fin n → ℝ) |>.symm (fun i => x i.succ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

lemma proj_apply {n : ℕ} (x : E n) (i : Fin n) : proj n x i = x i.succ := rfl

lemma proj_emb {n : ℕ} (u : F n) : proj n (emb n u) = u := by
  ext i; simp [proj_apply, emb_apply_succ]

lemma proj_northVec (n : ℕ) : proj n (northVec n) = 0 := by
  ext i; simp [proj_apply, northVec_apply_succ]

def coordZero (n : ℕ) : E n →ₗ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coordZero_apply {n : ℕ} (x : E n) : coordZero n x = x 0 := rfl

lemma eq_zero_smul_add_emb_proj {n : ℕ} (x : E n) :
    x = (x 0) • northVec n + emb n (proj n x) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [northVec_apply_zero, emb_apply_zero]
  · intro j
    simp [northVec_apply_succ, emb_apply_succ, proj_apply]

lemma norm_sq_decomp {n : ℕ} (x : E n) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖proj n x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [proj_apply]

lemma inner_decomp {n : ℕ} (x y : E n) :
    inner ℝ x y = x 0 * y 0 + inner ℝ (proj n x) (proj n y) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_succ, proj_apply, mul_comm]

lemma inner_northVec_emb {n : ℕ} (u : F n) : inner ℝ (northVec n) (emb n u) = 0 := by
  rw [inner_decomp, northVec_apply_zero, emb_apply_zero, proj_northVec, inner_zero_left]
  ring

lemma inner_emb_right {n : ℕ} (x : E n) (u : F n) :
    inner ℝ x (emb n u) = inner ℝ (proj n x) u := by
  rw [inner_decomp, emb_apply_zero, proj_emb]
  ring

lemma proj_norm_sq_of_mem_sph {n : ℕ} {x : E n} (hx : x ∈ Sph n) :
    ‖proj n x‖ ^ 2 = 1 - (x 0) ^ 2 := by
  have h1 : ‖x‖ ^ 2 = 1 := by rw [norm_eq_one_of_mem_sph hx, one_pow]
  linarith [norm_sq_decomp x]

lemma coord_zero_lt_one_of_ne_north {n : ℕ} {x : E n} (hx : x ∈ Sph n) (hne : x ≠ northVec n) :
    x 0 < 1 := by
  have h1 : (x 0) ^ 2 + ‖proj n x‖ ^ 2 = 1 := by
    rw [← norm_sq_decomp, norm_eq_one_of_mem_sph hx, one_pow]
  have hle : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg ‖proj n x‖]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hp0 : ‖proj n x‖ = 0 := by nlinarith [norm_nonneg (proj n x)]
    have hp : proj n x = 0 := norm_eq_zero.mp hp0
    apply hne
    rw [eq_zero_smul_add_emb_proj x, heq, one_smul, hp, map_zero, add_zero]

lemma exists_ne_zero_of_finrank_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Submodule ℝ V} (h : 0 < Module.finrank ℝ S) :
    ∃ v : V, v ∈ S ∧ v ≠ 0 := by
  have hnt : Nontrivial S := Module.nontrivial_of_finrank_pos (R := ℝ) h
  rcases exists_ne (0 : S) with ⟨⟨v, hv⟩, hne⟩
  exact ⟨v, hv, fun hv0 => hne (Subtype.ext hv0)⟩

lemma finrank_ker_of_ne_zero_linearForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (φ : V →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker φ) + 1 = Module.finrank ℝ V := by
  have hrng_le : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range φ)
  have hrng_pos : 0 < Module.finrank ℝ (LinearMap.range φ) := by
    have hnt : Nontrivial (LinearMap.range φ) := by
      have : ∃ v, φ v ≠ 0 := by
        by_contra h
        push Not at h
        exact hφ (LinearMap.ext h)
      rcases this with ⟨v, hv⟩
      exact ⟨⟨⟨φ v, ⟨v, rfl⟩⟩, 0, fun heq => hv (congr_arg Subtype.val heq)⟩⟩
    exact Module.finrank_pos (R := ℝ)
  have hrng : Module.finrank ℝ (LinearMap.range φ) = 1 := by omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  omega

lemma finrank_map_of_inj {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) (S : Submodule ℝ V) :
    Module.finrank ℝ (S.map f) = Module.finrank ℝ S := by
  have hrng : LinearMap.range (f.comp S.subtype) = S.map f := by
    ext w
    simp [Submodule.mem_map]
  rw [← hrng]
  exact (LinearEquiv.ofInjective (f.comp S.subtype) (hf.comp Subtype.val_injective)).finrank_eq.symm

lemma mem_sup_orthogonal_fin {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) (v : V) :
    v ∈ S ⊔ Sᗮ := by
  rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
  trivial

lemma finrank_span_pair_eq_two {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u v : V} (hli : LinearIndependent ℝ ![u, v]) :
    Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 := by
  have hset : ({u, v} : Set V) = Set.range ![u, v] := by ext z; simp [or_comm]
  rw [hset, finrank_span_eq_card hli]
  simp

lemma linearIndependent_pair_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : V) :
    LinearIndependent ℝ ![u, v] ↔ ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h a b hab
    have h0 := h ![a, b] (by simpa [Fin.sum_univ_two] using hab)
    exact ⟨h0 0, h0 1⟩
  · intro h g hg i
    have h01 := h (g 0) (g 1) (by simpa [Fin.sum_univ_two] using hg)
    fin_cases i
    · exact h01.1
    · exact h01.2

/-! ### Householder reflection and Mobius helpers -/

def householderLin {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : V) :
    V →ₗ[ℝ] V where
  toFun x := x - (2 * inner ℝ x u / ‖u‖ ^ 2) • u
  map_add' x y := by
    rw [inner_add_left]
    have : 2 * (inner ℝ x u + inner ℝ y u) / ‖u‖ ^ 2 =
        2 * inner ℝ x u / ‖u‖ ^ 2 + 2 * inner ℝ y u / ‖u‖ ^ 2 := by ring
    rw [this, add_smul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
    rw [smul_sub, smul_smul]
    congr 2
    ring

lemma householderLin_invol {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : V} (hu : u ≠ 0) (x : V) :
    householderLin u (householderLin u x) = x := by
  have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  simp only [householderLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  have h1 : 2 * (inner ℝ x u - 2 * inner ℝ x u / ‖u‖ ^ 2 * ‖u‖ ^ 2) / ‖u‖ ^ 2 =
      -(2 * inner ℝ x u / ‖u‖ ^ 2) := by
    field_simp [hnu]
    ring
  rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma householderLin_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : V} (hu : u ≠ 0) (x : V) :
    ‖householderLin u x‖ = ‖x‖ := by
  have hnu : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hsq : ‖householderLin u x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [householderLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hnu]
    ring
  nlinarith [norm_nonneg (householderLin u x), norm_nonneg x]

def householder {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : V} (hu : u ≠ 0) : V ≃ₗᵢ[ℝ] V where
  toLinearMap := householderLin u
  invFun := householderLin u
  left_inv := householderLin_invol hu
  right_inv := householderLin_invol hu
  norm_map' := householderLin_norm hu

lemma householder_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : V} (hu : u ≠ 0) (x : V) :
    householder hu x = x - (2 * inner ℝ x u / ‖u‖ ^ 2) • u := rfl

lemma exists_linIso_map_to_north {n : ℕ} (q : Sph n) :
    ∃ A : E n ≃ₗᵢ[ℝ] E n, A q.1 = northVec n := by
  by_cases hq : q.1 = northVec n
  · exact ⟨LinearIsometryEquiv.refl ℝ (E n), hq⟩
  · have hu : q.1 - northVec n ≠ 0 := sub_ne_zero.mpr hq
    refine ⟨householder hu, ?_⟩
    rw [householder_apply]
    have hq1 : ‖q.1‖ = 1 := norm_eq_one_of_mem_sph q.2
    have hN1 : ‖northVec n‖ = 1 := norm_northVec n
    have hnu : ‖q.1 - northVec n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    have hcoef : 2 * inner ℝ q.1 (q.1 - northVec n) / ‖q.1 - northVec n‖ ^ 2 = 1 := by
      rw [div_eq_iff hnu, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, hq1, hN1]
      ring
    rw [hcoef, one_smul, sub_sub_cancel]

def restrictLinIso {n : ℕ} (A : E n ≃ₗᵢ[ℝ] E n) : Sph n → Sph n :=
  fun x => ⟨A x.1, mem_sph_of_norm_eq_one ((A.norm_map x.1).trans (norm_eq_one_of_mem_sph x.2))⟩

lemma restrictLinIso_isMobius {n : ℕ} (A : E n ≃ₗᵢ[ℝ] E n) :
    IsMobius n (restrictLinIso A) :=
  Submonoid.subset_closure (Or.inl ⟨A, fun _ => rfl⟩)

lemma isMobius_id (n : ℕ) : IsMobius n id := by
  change (1 : Function.End (Sph n)) ∈ Submonoid.closure (MobiusGen n)
  exact Submonoid.one_mem _

lemma isMobius_comp {n : ℕ} {g f : Sph n → Sph n} (hg : IsMobius n g) (hf : IsMobius n f) :
    IsMobius n (g ∘ f) := by
  let gE : Function.End (Sph n) := g
  let fE : Function.End (Sph n) := f
  change gE * fE ∈ Submonoid.closure (MobiusGen n)
  exact Submonoid.mul_mem _ hg hf

lemma isRoundSphere_linIso_image {n d : ℕ} (A : E n ≃ₗᵢ[ℝ] E n)
    {C : Set (E n)} (hC : IsRoundSphere n d C) :
    IsRoundSphere n d (A '' C) := by
  rcases hC with ⟨P, hdim, rfl, hnt⟩
  let φ : E n →ᵃ[ℝ] E n := A.toLinearEquiv.toAffineEquiv.toAffineMap
  refine ⟨P.map φ, ?_, ?_, hnt.image A.injective⟩
  · rw [AffineSubspace.map_direction]
    exact (A.toLinearEquiv.finrank_map_eq P.direction).trans hdim
  · have hcoe : ((P.map φ : AffineSubspace ℝ (E n)) : Set (E n)) = A '' (P : Set (E n)) :=
      AffineSubspace.coe_map φ P
    have hsph : A '' Sph n = Sph n := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_sph_of_norm_eq_one ((A.norm_map x).trans (norm_eq_one_of_mem_sph hx))
      · intro hy
        refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
        exact mem_sph_of_norm_eq_one ((A.symm.norm_map y).trans (norm_eq_one_of_mem_sph hy))
    rw [Set.image_inter A.injective, hcoe, hsph]

/-! ### Section 2: Stereographic projection and line/circle correspondence -/

def stereo {n : ℕ} (x : E n) : F n :=
  (1 / (1 - x 0)) • proj n x

def stereoInv {n : ℕ} (u : F n) : E n :=
  ((‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1)) • northVec n + (2 / (‖u‖ ^ 2 + 1)) • emb n u

lemma stereoInv_coord_zero {n : ℕ} (u : F n) :
    stereoInv u 0 = (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) := by
  simp [stereoInv, northVec_apply_zero, emb_apply_zero]

lemma stereoInv_proj {n : ℕ} (u : F n) :
    proj n (stereoInv u) = (2 / (‖u‖ ^ 2 + 1)) • u := by
  simp [stereoInv, proj_northVec, proj_emb]

lemma one_sub_stereoInv_zero {n : ℕ} (u : F n) :
    1 - stereoInv u 0 = 2 / (‖u‖ ^ 2 + 1) := by
  rw [stereoInv_coord_zero]
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  field_simp [hpos.ne']
  ring

lemma stereoInv_sub_north {n : ℕ} (u : F n) :
    stereoInv u - northVec n = (2 / (‖u‖ ^ 2 + 1)) • (-northVec n + emb n u) := by
  rw [eq_zero_smul_add_emb_proj (stereoInv u), stereoInv_coord_zero, stereoInv_proj]
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have h1 : (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) - 1 = -(2 / (‖u‖ ^ 2 + 1)) := by
    field_simp [hpos.ne']
    ring
  rw [map_smul]
  calc ((‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1)) • northVec n + (2 / (‖u‖ ^ 2 + 1)) • emb n u - northVec n
      = ((‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) - 1) • northVec n + (2 / (‖u‖ ^ 2 + 1)) • emb n u := by
        rw [sub_smul, one_smul]; abel
    _ = (2 / (‖u‖ ^ 2 + 1)) • (-northVec n + emb n u) := by
        rw [h1, smul_add, smul_neg, neg_smul]

lemma stereoInv_mem_sph {n : ℕ} (u : F n) : stereoInv u ∈ Sph n := by
  apply mem_sph_of_norm_eq_one
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have hsq : ‖stereoInv u‖ ^ 2 = 1 := by
    rw [norm_sq_decomp, stereoInv_coord_zero, stereoInv_proj, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le), mul_pow]
    field_simp [hpos.ne']
    ring
  nlinarith [norm_nonneg (stereoInv u)]

lemma stereoInv_ne_north {n : ℕ} (u : F n) : stereoInv u ≠ northVec n := by
  intro h
  have h0 : 1 - stereoInv u 0 = 0 := by rw [h, northVec_apply_zero, sub_self]
  rw [one_sub_stereoInv_zero] at h0
  have hpos : 0 < 2 / (‖u‖ ^ 2 + 1) := by positivity
  linarith

lemma stereo_stereoInv {n : ℕ} (u : F n) : stereo (stereoInv u) = u := by
  rw [stereo, one_sub_stereoInv_zero, stereoInv_proj, smul_smul]
  have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
  have hcoef : 1 / (2 / (‖u‖ ^ 2 + 1)) * (2 / (‖u‖ ^ 2 + 1)) = 1 := by
    field_simp [hpos.ne']
  rw [hcoef, one_smul]

lemma stereoInv_injective (n : ℕ) : Function.Injective (@stereoInv n) :=
  Function.LeftInverse.injective stereo_stereoInv

lemma stereoInv_stereo {n : ℕ} {x : E n} (hx : x ∈ Sph n) (hxN : x ≠ northVec n) :
    stereoInv (stereo x) = x := by
  have hlt : x 0 < 1 := coord_zero_lt_one_of_ne_north hx hxN
  have hpos : 0 < 1 - x 0 := sub_pos.mpr hlt
  have hproj : ‖proj n x‖ ^ 2 = 1 - (x 0) ^ 2 := proj_norm_sq_of_mem_sph hx
  have hnorm : ‖stereo x‖ ^ 2 = (1 + x 0) / (1 - x 0) := by
    rw [stereo, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le),
      mul_pow, hproj]
    field_simp [hpos.ne']
    ring
  have hadd : ‖stereo x‖ ^ 2 + 1 = 2 / (1 - x 0) := by
    rw [hnorm]; field_simp [hpos.ne']; ring
  have hsub : ‖stereo x‖ ^ 2 - 1 = 2 * x 0 / (1 - x 0) := by
    rw [hnorm]; field_simp [hpos.ne']; ring
  unfold stereoInv
  rw [hadd, hsub, stereo, map_smul, smul_smul]
  have h1 : (2 * x 0 / (1 - x 0)) / (2 / (1 - x 0)) = x 0 := by
    field_simp [hpos.ne']
  have h2 : 2 / (2 / (1 - x 0)) * (1 / (1 - x 0)) = 1 := by
    field_simp [hpos.ne']
  rw [h1, h2, one_smul, ← eq_zero_smul_add_emb_proj x]

def IsAffLine (n : ℕ) (L : Set (F n)) : Prop :=
  ∃ P : AffineSubspace ℝ (F n), Module.finrank ℝ P.direction = 1 ∧ L = (P : Set (F n))

def IsEucCircle (n : ℕ) (K : Set (F n)) : Prop :=
  ∃ (Q : AffineSubspace ℝ (F n)) (a : F n) (r : ℝ),
    Module.finrank ℝ Q.direction = 2 ∧ a ∈ Q ∧ 0 < r ∧
      K = (Q : Set (F n)) ∩ Metric.sphere a r

lemma line_plane_inter_sph {n : ℕ} (a d : F n) (hd : d ≠ 0) :
    let P := AffineSubspace.mk' (northVec n) (Submodule.span ℝ {-northVec n + emb n a, emb n d})
    Module.finrank ℝ P.direction = 2 ∧
      (P : Set (E n)) ∩ Sph n =
        insert (northVec n) (stereoInv '' (AffineSubspace.mk' a (ℝ ∙ d) : Set (F n))) := by
  intro P
  have hli : LinearIndependent ℝ ![(-northVec n + emb n a), emb n d] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • (-northVec n + emb n a) + g 1 • emb n d = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have h0 : g 0 = 0 := by
      have hc := congr_arg (fun x : E n => x 0) hsum
      simp [northVec_apply_zero, emb_apply_zero] at hc
      exact hc
    have h1 : g 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hsum
      have := smul_eq_zero.mp hsum
      rcases this with h | h
      · exact h
      · exfalso
        exact hd ((emb n).injective (by simpa using h))
    intro i
    fin_cases i <;> assumption
  have hdim : Module.finrank ℝ P.direction = 2 := by
    rw [AffineSubspace.direction_mk']
    have hset : ({-northVec n + emb n a, emb n d} : Set (E n)) =
        Set.range ![(-northVec n + emb n a), emb n d] := by
      ext x; simp [or_comm]
    rw [hset, finrank_span_eq_card hli]
    simp
  refine ⟨hdim, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro ⟨hxP, hxS⟩
    by_cases hxN : x = northVec n
    · exact Or.inl hxN
    · right
      have hxdir : x - northVec n ∈ Submodule.span ℝ {-northVec n + emb n a, emb n d} := by
        simpa [P, AffineSubspace.mem_mk', vsub_eq_sub] using hxP
      rw [Submodule.mem_span_pair] at hxdir
      rcases hxdir with ⟨α, β, hαβ⟩
      have hα : α = 1 - x 0 := by
        have hc := congr_arg (fun z : E n => z 0) hαβ
        simp [northVec_apply_zero, emb_apply_zero] at hc
        linarith
      have hpos : 0 < 1 - x 0 := sub_pos.mpr (coord_zero_lt_one_of_ne_north hxS hxN)
      have hproj : proj n x = α • a + β • d := by
        have hp := congr_arg (proj n) hαβ
        simp [map_sub, map_add, map_smul, proj_northVec, proj_emb] at hp
        exact hp.symm
      refine ⟨stereo x, ?_, stereoInv_stereo hxS hxN⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
      refine ⟨β / (1 - x 0), ?_⟩
      rw [stereo, hproj, hα, smul_add, smul_smul, smul_smul]
      have h1 : 1 / (1 - x 0) * (1 - x 0) = 1 := by field_simp [hpos.ne']
      have h2 : 1 / (1 - x 0) * β = β / (1 - x 0) := by ring
      rw [h1, one_smul, h2, add_sub_cancel_left]
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · refine ⟨AffineSubspace.self_mem_mk' _ _, mem_sph_of_norm_eq_one (norm_northVec n)⟩
    · refine ⟨?_, stereoInv_mem_sph u⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨t, ht⟩
      have hu_eq : u = a + t • d := by
        calc u = a + (u - a) := (add_sub_cancel a u).symm
          _ = a + t • d := by rw [ht]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
      refine ⟨2 / (‖u‖ ^ 2 + 1), 2 / (‖u‖ ^ 2 + 1) * t, ?_⟩
      rw [stereoInv_sub_north, hu_eq, map_add, map_smul, smul_add, smul_add, smul_add, ← smul_smul]
      abel

lemma isRoundSphere_of_isAffLine {n : ℕ} {L : Set (F n)} (hL : IsAffLine n L) :
    IsRoundSphere n 2 (insert (northVec n) (stereoInv '' L)) := by
  rcases hL with ⟨Q, hdim, rfl⟩
  have hne : (Q : Set (F n)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hbot : Q = ⊥ := by
      ext x
      simp only [AffineSubspace.notMem_bot, iff_false]
      exact Set.eq_empty_iff_forall_notMem.mp h x
    rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hdim
    omega
  rcases hne with ⟨a, ha⟩
  rcases exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ Q.direction) with
    ⟨d, hd_mem, hd_ne⟩
  have hdir_eq : Q.direction = ℝ ∙ d := by
    apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hd_mem
    · rw [finrank_span_singleton hd_ne, hdim]
  have hQ_eq : Q = AffineSubspace.mk' a (ℝ ∙ d) := by
    rw [← hdir_eq, AffineSubspace.mk'_eq ha]
  rcases line_plane_inter_sph a d hd_ne with ⟨hPdim, hPinter⟩
  refine ⟨AffineSubspace.mk' (northVec n) (Submodule.span ℝ {-northVec n + emb n a, emb n d}),
    hPdim, ?_, ?_⟩
  · rw [hPinter, hQ_eq]
  · refine ⟨northVec n, Set.mem_insert _ _, stereoInv a,
      Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩, (stereoInv_ne_north a).symm⟩

lemma isAffLine_of_isRoundSphere_mem_north {n : ℕ} {C : Set (E n)}
    (hC : IsRoundSphere n 2 C) (hN : northVec n ∈ C) :
    IsAffLine n (stereo '' (C \ {northVec n})) := by
  rcases hC with ⟨P, hdim, rfl, hnt⟩
  have hNP : northVec n ∈ P := hN.1
  let φ : P.direction →ₗ[ℝ] ℝ := (coordZero n).comp P.direction.subtype
  have hφ_ne : φ ≠ 0 := by
    intro h0
    rcases hnt with ⟨x, hx, y, hy, hxy⟩
    have hxm : x = northVec n := by
      by_contra hxN
      have hv : x - northVec n ∈ P.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx.1 hNP
      have h1 : φ ⟨x - northVec n, hv⟩ = 0 := by rw [h0]; rfl
      have h2 : x 0 - 1 = 0 := by
        simpa [φ, northVec_apply_zero] using h1
      linarith [coord_zero_lt_one_of_ne_north hx.2 hxN]
    have hym : y = northVec n := by
      by_contra hyN
      have hv : y - northVec n ∈ P.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy.1 hNP
      have h1 : φ ⟨y - northVec n, hv⟩ = 0 := by rw [h0]; rfl
      have h2 : y 0 - 1 = 0 := by
        simpa [φ, northVec_apply_zero] using h1
      linarith [coord_zero_lt_one_of_ne_north hy.2 hyN]
    exact hxy (hxm.trans hym.symm)
  have hker : Module.finrank ℝ (LinearMap.ker φ) = 1 := by
    have hk := finrank_ker_of_ne_zero_linearForm φ hφ_ne
    omega
  have hv0_ex : ∃ v₀ : E n, v₀ ∈ P.direction ∧ v₀ 0 = -1 := by
    have : ∃ v : P.direction, φ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ_ne (LinearMap.ext h)
    rcases this with ⟨v, hv⟩
    have hv0 : v.1 0 ≠ 0 := hv
    refine ⟨(-1 / v.1 0) • v.1, P.direction.smul_mem _ v.2, ?_⟩
    change (-1 / v.1 0) * v.1 0 = -1
    field_simp [hv0]
  rcases hv0_ex with ⟨v₀, hv0_mem, hv0_0⟩
  rcases exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ (LinearMap.ker φ)) with
    ⟨⟨w, hw_mem⟩, hw_ker, hw_ne_sub⟩
  have hw_0 : w 0 = 0 := hw_ker
  have hw_ne : w ≠ 0 := fun h => hw_ne_sub (Subtype.ext h)
  let a : F n := proj n v₀
  let d : F n := proj n w
  have hv0_eq : v₀ = -northVec n + emb n a := by
    rw [eq_zero_smul_add_emb_proj v₀, hv0_0, neg_one_smul]
  have hw_eq : w = emb n d := by
    rw [eq_zero_smul_add_emb_proj w, hw_0, zero_smul, zero_add]
  have hd_ne : d ≠ 0 := by
    intro h
    apply hw_ne
    rw [hw_eq, h, map_zero]
  rcases line_plane_inter_sph a d hd_ne with ⟨hP'dim, hP'inter⟩
  have hdir_eq : P.direction = Submodule.span ℝ {-northVec n + emb n a, emb n d} := by
    apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
    · rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact hv0_eq ▸ hv0_mem
      · exact hw_eq ▸ hw_mem
    · rw [AffineSubspace.direction_mk'] at hP'dim
      rw [hP'dim, hdim]
  have hP_eq : P = AffineSubspace.mk' (northVec n) (Submodule.span ℝ {-northVec n + emb n a, emb n d}) := by
    rw [← hdir_eq, AffineSubspace.mk'_eq hNP]
  refine ⟨AffineSubspace.mk' a (ℝ ∙ d), ?_, ?_⟩
  · rw [AffineSubspace.direction_mk', finrank_span_singleton hd_ne]
  · rw [hP_eq, hP'inter]
    ext u
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, ⟨rfl | ⟨v, hv, rfl⟩, hxN⟩, rfl⟩
      · exact (hxN rfl).elim
      · rwa [stereo_stereoInv]
    · intro hu
      exact ⟨stereoInv u, ⟨Or.inr ⟨u, hu, rfl⟩, stereoInv_ne_north u⟩, stereo_stereoInv u⟩

lemma isRoundSphere_of_isEucCircle {n : ℕ} {K : Set (F n)} (hK : IsEucCircle n K) :
    IsRoundSphere n 2 (stereoInv '' K) ∧ northVec n ∉ stereoInv '' K := by
  rcases hK with ⟨Q, a, r, hQdim, haQ, hr, rfl⟩
  let c₀ : ℝ := ‖a‖ ^ 2 - r ^ 2
  let LH : E n →ₗ[ℝ] ℝ :=
    (1 - c₀) • coordZero n - (2 : ℝ) • ((innerSL ℝ a).toLinearMap.comp (proj n))
  have hLH_apply : ∀ x : E n, LH x = (1 - c₀) * x 0 - 2 * inner ℝ a (proj n x) := by
    intro x
    simp [LH]
  have hLH_north : LH (northVec n) = 1 - c₀ := by
    rw [hLH_apply, northVec_apply_zero, proj_northVec, inner_zero_right]
    ring
  have hLH_stereo : ∀ u : F n, LH (stereoInv u) = -(1 + c₀) ↔ ‖u - a‖ ^ 2 = r ^ 2 := by
    intro u
    rw [hLH_apply, stereoInv_coord_zero, stereoInv_proj, inner_smul_right, norm_sub_sq_real,
      real_inner_comm]
    have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
    constructor <;> intro h
    · field_simp [hpos.ne'] at h
      dsimp [c₀] at h
      linarith
    · field_simp [hpos.ne']
      dsimp [c₀]
      linarith
  let VM : Submodule ℝ (E n) :=
    (ℝ ∙ (-northVec n + emb n a)) ⊔ Q.direction.map (emb n).toLinearMap
  have hVM_inf : (ℝ ∙ (-northVec n + emb n a)) ⊓ Q.direction.map (emb n).toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv1
    rcases hv1 with ⟨t, rfl⟩
    rcases Submodule.mem_map.mp hv2 with ⟨w, _, hw⟩
    have h0 : (t • (-northVec n + emb n a)) 0 = 0 := by
      rw [← hw]; exact emb_apply_zero w
    simp [northVec_apply_zero, emb_apply_zero] at h0
    simp [h0]
  have hVM_dim : Module.finrank ℝ VM = 3 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (ℝ ∙ (-northVec n + emb n a)) (Q.direction.map (emb n).toLinearMap)
    rw [hVM_inf, finrank_bot, add_zero] at h1
    have hne : -northVec n + emb n a ≠ 0 := by
      intro h
      have hc := congr_arg (fun z : E n => z 0) h
      simp [northVec_apply_zero, emb_apply_zero] at hc
    have hd1 : Module.finrank ℝ (ℝ ∙ (-northVec n + emb n a)) = 1 :=
      finrank_span_singleton hne
    have hd2 : Module.finrank ℝ (Q.direction.map (emb n).toLinearMap) = 2 := by
      rw [finrank_map_of_inj (emb n).toLinearMap (emb n).injective, hQdim]
    dsimp [VM]
    rw [h1, hd1, hd2]
  rcases exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ Q.direction) with
    ⟨vQ, hvQ, hvQ_ne⟩
  let e : F n := ‖vQ‖⁻¹ • vQ
  have heQ : e ∈ Q.direction := Q.direction.smul_mem _ hvQ
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg vQ)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvQ_ne)]
  let u₀ : F n := a + r • e
  have hu₀_mem : u₀ ∈ (Q : Set (F n)) ∩ Metric.sphere a r := by
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq haQ, AffineSubspace.mem_mk', vsub_eq_sub,
        add_sub_cancel_left]
      exact Q.direction.smul_mem r heQ
    · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, he_norm, mul_one]
  let x₀ : E n := stereoInv u₀
  have hx₀_LH : LH x₀ = -(1 + c₀) := by
    rw [hLH_stereo]
    have hd : ‖u₀ - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hu₀_mem.2
    rw [hd]
  have hx₀_sub_VM : x₀ - northVec n ∈ VM := by
    rw [stereoInv_sub_north]
    refine VM.smul_mem _ ?_
    have : -northVec n + emb n u₀ = (-northVec n + emb n a) + emb n (r • e) := by
      simp [u₀, map_add, add_assoc]
    rw [this]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) ?_
    exact Submodule.mem_map_of_mem (Q.direction.smul_mem r heQ)
  let ψ : VM →ₗ[ℝ] ℝ := LH.comp VM.subtype
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hval : LH (x₀ - northVec n) = 0 := LinearMap.congr_fun h0 ⟨x₀ - northVec n, hx₀_sub_VM⟩
    rw [map_sub, hx₀_LH, hLH_north] at hval
    linarith
  have hker_dim : Module.finrank ℝ (LinearMap.ker ψ) = 2 := by
    have hk := finrank_ker_of_ne_zero_linearForm ψ hψ_ne
    omega
  let VP : Submodule ℝ (E n) := VM ⊓ LinearMap.ker LH
  have hVP_eq : VP = (LinearMap.ker ψ).map VM.subtype := by
    ext v
    simp only [VP, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map, Submodule.coe_subtype,
      ψ, LinearMap.comp_apply]
    constructor
    · rintro ⟨hvM, hvL⟩
      exact ⟨⟨v, hvM⟩, hvL, rfl⟩
    · rintro ⟨⟨w, hwM⟩, hwL, rfl⟩
      exact ⟨hwM, hwL⟩
  have hVP_dim : Module.finrank ℝ VP = 2 := by
    rw [hVP_eq, finrank_map_of_inj VM.subtype Subtype.val_injective, hker_dim]
  let P : AffineSubspace ℝ (E n) := AffineSubspace.mk' x₀ VP
  refine ⟨⟨P, ?_, ?_, ?_⟩, ?_⟩
  · rw [AffineSubspace.direction_mk']; exact hVP_dim
  · ext x
    simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, ⟨huQ, huS⟩, rfl⟩
      refine ⟨?_, stereoInv_mem_sph u⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      refine ⟨?_, ?_⟩
      · have hsub : stereoInv u - northVec n ∈ VM := by
          rw [stereoInv_sub_north]
          refine VM.smul_mem _ ?_
          have hu_dir : u - a ∈ Q.direction := by
            simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction huQ haQ
          have : -northVec n + emb n u = (-northVec n + emb n a) + emb n (u - a) := by
            rw [map_sub]; abel
          rw [this]
          exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
            (Submodule.mem_map_of_mem hu_dir)
        have : stereoInv u - x₀ = (stereoInv u - northVec n) - (x₀ - northVec n) := by abel
        rw [this]
        exact VM.sub_mem hsub hx₀_sub_VM
      · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hx₀_LH]
        have huR : ‖u - a‖ ^ 2 = r ^ 2 := by
          have : ‖u - a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using huS
          rw [this]
        rw [(hLH_stereo u).mpr huR, sub_self]
    · rintro ⟨hxP, hxS⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hxP
      rcases hxP with ⟨hxM, hxL⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hx₀_LH, sub_eq_zero] at hxL
      have hxN : x ≠ northVec n := by
        rintro rfl
        rw [hLH_north] at hxL
        linarith
      have hsubM : x - northVec n ∈ VM := by
        have : x - northVec n = (x - x₀) + (x₀ - northVec n) := by abel
        rw [this]
        exact VM.add_mem hxM hx₀_sub_VM
      refine ⟨stereo x, ⟨?_, ?_⟩, stereoInv_stereo hxS hxN⟩
      · rw [Submodule.mem_sup] at hsubM
        rcases hsubM with ⟨v1, hv1, v2, hv2, hv12⟩
        rw [Submodule.mem_span_singleton] at hv1
        rcases hv1 with ⟨t, rfl⟩
        rcases Submodule.mem_map.mp hv2 with ⟨w, hwQ, rfl⟩
        have ht : t = 1 - x 0 := by
          have hc := congr_arg (fun z : E n => z 0) hv12
          simp [northVec_apply_zero, emb_apply_zero] at hc
          linarith
        have hpos : 0 < 1 - x 0 := sub_pos.mpr (coord_zero_lt_one_of_ne_north hxS hxN)
        have hproj : proj n x = (1 - x 0) • a + w := by
          have hp := congr_arg (proj n) hv12
          simp [map_sub, map_add, map_smul, proj_northVec, proj_emb, ht] at hp
          exact hp.symm
        rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq haQ, AffineSubspace.mem_mk', vsub_eq_sub,
          stereo, hproj, smul_add, smul_smul]
        have h1 : 1 / (1 - x 0) * (1 - x 0) = 1 := by field_simp [hpos.ne']
        rw [h1, one_smul, add_sub_cancel_left]
        exact Q.direction.smul_mem _ hwQ
      · have hsq : ‖stereo x - a‖ ^ 2 = r ^ 2 := by
          rw [← hLH_stereo, stereoInv_stereo hxS hxN]
          exact hxL
        rw [Metric.mem_sphere, dist_eq_norm]
        nlinarith [norm_nonneg (stereo x - a)]
  · let u₁ : F n := a - r • e
    have hu₁_mem : u₁ ∈ (Q : Set (F n)) ∩ Metric.sphere a r := by
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq haQ, AffineSubspace.mem_mk', vsub_eq_sub,
          sub_sub_cancel_left]
        exact Q.direction.neg_mem (Q.direction.smul_mem r heQ)
      · rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hr.le, he_norm, mul_one]
    have hne : u₀ ≠ u₁ := by
      intro h
      have h2 : (2 * r) • e = 0 := by
        have hsub : u₀ - u₁ = 0 := sub_eq_zero.mpr h
        dsimp [u₀, u₁] at hsub
        have : a + r • e - (a - r • e) = (2 * r) • e := by
          rw [two_mul, add_smul]; abel
        rwa [this] at hsub
      rcases smul_eq_zero.mp h2 with hr0 | he0
      · linarith
      · rw [he0, norm_zero] at he_norm; norm_num at he_norm
    exact ⟨stereoInv u₀, ⟨u₀, hu₀_mem, rfl⟩, stereoInv u₁, ⟨u₁, hu₁_mem, rfl⟩,
      fun h => hne (stereoInv_injective n h)⟩
  · rintro ⟨u, _, hu⟩
    exact stereoInv_ne_north u hu

lemma isEucCircle_of_isRoundSphere_not_mem_north {n : ℕ} {C : Set (E n)}
    (hC : IsRoundSphere n 2 C) (hN : northVec n ∉ C) :
    IsEucCircle n (stereo '' C) := by
  rcases hC with ⟨P, hdim, rfl, hnt⟩
  have hNP : northVec n ∉ P := fun h => hN ⟨h, mem_sph_of_norm_eq_one (norm_northVec n)⟩
  rcases hnt.nonempty with ⟨x₀, hx₀P, hx₀S⟩
  have hx₀N : x₀ ≠ northVec n := fun h => hN (h ▸ ⟨hx₀P, hx₀S⟩)
  have hx₀_not_dir : x₀ - northVec n ∉ P.direction := by
    intro h
    apply hNP
    have := AffineSubspace.vadd_mem_of_mem_direction (P.direction.neg_mem h) hx₀P
    simpa [vadd_eq_add] using this
  let VM : Submodule ℝ (E n) := (ℝ ∙ (x₀ - northVec n)) ⊔ P.direction
  have hVM_inf : (ℝ ∙ (x₀ - northVec n)) ⊓ P.direction = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv1, hv2⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv1
    rcases hv1 with ⟨t, rfl⟩
    by_cases ht : t = 0
    · simp [ht]
    · exfalso
      apply hx₀_not_dir
      have := P.direction.smul_mem t⁻¹ hv2
      rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
  have hVM_dim : Module.finrank ℝ VM = 3 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ (x₀ - northVec n)) P.direction
    rw [hVM_inf, finrank_bot, add_zero] at h1
    have hne : x₀ - northVec n ≠ 0 := sub_ne_zero.mpr hx₀N
    rw [finrank_span_singleton hne, hdim] at h1
    omega
  let φ : VM →ₗ[ℝ] ℝ := (coordZero n).comp VM.subtype
  have hx₀_sub_VM : x₀ - northVec n ∈ VM :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hval : (x₀ - northVec n) 0 = 0 := LinearMap.congr_fun h0 ⟨x₀ - northVec n, hx₀_sub_VM⟩
    have h1 : x₀ 0 - 1 = 0 := by simpa [northVec_apply_zero] using hval
    linarith [coord_zero_lt_one_of_ne_north hx₀S hx₀N]
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    have hk := finrank_ker_of_ne_zero_linearForm φ hφ_ne
    omega
  let W : Submodule ℝ (E n) := (LinearMap.ker φ).map VM.subtype
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [finrank_map_of_inj VM.subtype Subtype.val_injective, hker_dim]
  have hW_zero : ∀ w ∈ W, w 0 = 0 := by
    rintro w ⟨⟨z, _⟩, hz, rfl⟩
    exact hz
  let VQ : Submodule ℝ (F n) := W.map (proj n)
  have hW_eq_emb : W = VQ.map (emb n).toLinearMap := by
    ext v
    simp only [VQ, Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨proj n v, ⟨v, hv, rfl⟩, ?_⟩
      have h0 : v 0 = 0 := hW_zero v hv
      have := eq_zero_smul_add_emb_proj v
      rw [h0, zero_smul, zero_add] at this
      exact this.symm
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have h0 : w 0 = 0 := hW_zero w hw
      have := eq_zero_smul_add_emb_proj w
      rw [h0, zero_smul, zero_add] at this
      exact this ▸ hw
  have hVQ_dim : Module.finrank ℝ VQ = 2 := by
    have h := congr_arg (fun S : Submodule ℝ (E n) => Module.finrank ℝ S) hW_eq_emb
    rw [hW_dim, finrank_map_of_inj (emb n).toLinearMap (emb n).injective] at h
    exact h.symm
  have hx₀_0_ne : x₀ 0 - 1 ≠ 0 := by
    linarith [coord_zero_lt_one_of_ne_north hx₀S hx₀N]
  let v₀ : E n := (-1 / (x₀ 0 - 1)) • (x₀ - northVec n)
  have hv₀_VM : v₀ ∈ VM := VM.smul_mem _ hx₀_sub_VM
  have hv₀_0 : v₀ 0 = -1 := by
    change (-1 / (x₀ 0 - 1)) * (x₀ 0 - northVec n 0) = -1
    rw [northVec_apply_zero]
    field_simp [hx₀_0_ne]
  let a₀ : F n := proj n v₀
  have hv₀_eq : v₀ = -northVec n + emb n a₀ := by
    rw [eq_zero_smul_add_emb_proj v₀, hv₀_0, neg_one_smul]
  have hVM_eq : VM = (ℝ ∙ v₀) ⊔ W := by
    apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
    · refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₀_VM) ?_
      rintro w ⟨⟨z, hzM⟩, _, rfl⟩
      exact hzM
    · have hinf : (ℝ ∙ v₀) ⊓ W = ⊥ := by
        rw [eq_bot_iff]
        rintro v ⟨hv1, hv2⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv1
        rcases hv1 with ⟨t, rfl⟩
        have h0 := hW_zero (t • v₀) hv2
        change t * v₀ 0 = 0 at h0
        rw [hv₀_0] at h0
        have ht : t = 0 := by linarith
        simp [ht]
      have hne : v₀ ≠ 0 := by
        intro h
        have := congr_arg (fun z : E n => z 0) h
        simp [hv₀_0] at this
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ v₀) W
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne, hW_dim] at hsum
      omega
  -- Orthogonal normal vector η ∈ VM ∩ P.directionᗮ
  have hdecomp_eta : x₀ - northVec n ∈ P.direction ⊔ P.directionᗮ :=
    mem_sup_orthogonal_fin P.direction (x₀ - northVec n)
  rcases Submodule.mem_sup.mp hdecomp_eta with ⟨p₀, hp₀_dir, η, hη_mem_orth, hp₀η⟩
  have hη_VM : η ∈ VM := by
    have : η = (x₀ - northVec n) - p₀ := by rw [← hp₀η]; abel
    rw [this]
    exact VM.sub_mem hx₀_sub_VM (Submodule.mem_sup_right hp₀_dir)
  have hη_orth : ∀ p ∈ P.direction, inner ℝ η p = 0 := by
    intro p hp
    have := Submodule.inner_right_of_mem_orthogonal hp hη_mem_orth
    rwa [real_inner_comm]
  have hη_ne : η ≠ 0 := by
    intro h0
    apply hx₀_not_dir
    rw [← hp₀η, h0, add_zero]
    exact hp₀_dir
  have hη_inner_x0 : inner ℝ η (x₀ - northVec n) = ‖η‖ ^ 2 := by
    rw [← hp₀η, inner_add_right, hη_orth p₀ hp₀_dir, zero_add, real_inner_self_eq_norm_sq]
  have hVM_eq_P_eta : VM = P.direction ⊔ (ℝ ∙ η) := by
    apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
    · exact sup_le le_sup_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hη_VM)
    · have hinf : P.direction ⊓ (ℝ ∙ η) = ⊥ := by
        rw [eq_bot_iff]
        rintro v ⟨hvP, hvη⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hvη
        rcases hvη with ⟨t, rfl⟩
        have h0 := hη_orth (t • η) hvP
        rw [inner_smul_right, real_inner_self_eq_norm_sq] at h0
        have hn : ‖η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hη_ne)
        have ht : t = 0 := (mul_eq_zero.mp h0).resolve_right hn
        simp [ht]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq P.direction (ℝ ∙ η)
      rw [hinf, finrank_bot, add_zero, hdim, finrank_span_singleton hη_ne] at hsum
      rw [hsum, hVM_dim]
  have hmem_P_iff : ∀ x : E n, x - northVec n ∈ VM →
      (x ∈ P ↔ inner ℝ η (x - northVec n) = ‖η‖ ^ 2) := by
    intro x hxM
    have hx_sub : x - x₀ ∈ VM := by
      have : x - x₀ = (x - northVec n) - (x₀ - northVec n) := by abel
      rw [this]
      exact VM.sub_mem hxM hx₀_sub_VM
    constructor
    · intro hxP
      have hd : x - x₀ ∈ P.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxP hx₀P
      have hsplit : x - northVec n = (x - x₀) + (x₀ - northVec n) := by abel
      rw [hsplit, inner_add_right, hη_orth _ hd, zero_add, hη_inner_x0]
    · intro hinner
      rw [hVM_eq_P_eta, Submodule.mem_sup] at hx_sub
      rcases hx_sub with ⟨p, hp, v, hv, hpv⟩
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨t, rfl⟩
      have hsplit : x - northVec n = p + t • η + (x₀ - northVec n) := by
        calc x - northVec n = (x - x₀) + (x₀ - northVec n) := by abel
          _ = p + t • η + (x₀ - northVec n) := by rw [← hpv]
      rw [hsplit, inner_add_right, inner_add_right, hη_orth p hp, zero_add, inner_smul_right,
        real_inner_self_eq_norm_sq, hη_inner_x0] at hinner
      have hn : ‖η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hη_ne)
      have ht : t = 0 := by
        have : t * ‖η‖ ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hn
      rw [ht, zero_smul, add_zero] at hpv
      have hx_eq : x = p +ᵥ x₀ := by
        rw [vadd_eq_add, hpv, sub_add_cancel]
      rw [hx_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction hp hx₀P
  let μ : E n := (-2 / ‖η‖ ^ 2) • η
  have hmem_P_mu : ∀ x : E n, x - northVec n ∈ VM →
      (x ∈ P ↔ inner ℝ μ (x - northVec n) = -2) := by
    intro x hxM
    rw [hmem_P_iff x hxM]
    have hn : ‖η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hη_ne)
    simp only [μ, inner_smul_left, RCLike.conj_to_real]
    constructor <;> intro h
    · rw [h]; field_simp [hn]
    · have : (-2 / ‖η‖ ^ 2) * inner ℝ η (x - northVec n) = (-2 / ‖η‖ ^ 2) * ‖η‖ ^ 2 := by
        rw [h]; field_simp [hn]
      have hne0 : (-2 / ‖η‖ ^ 2 : ℝ) ≠ 0 := div_ne_zero (by norm_num) hn
      exact mul_left_cancel₀ hne0 this
  let Q : AffineSubspace ℝ (F n) := AffineSubspace.mk' a₀ VQ
  let b : F n := -(a₀ + (1 / 2 : ℝ) • proj n μ)
  have hdecomp_b : b ∈ VQ ⊔ VQᗮ := mem_sup_orthogonal_fin VQ b
  rcases Submodule.mem_sup.mp hdecomp_b with ⟨c, hc_VQ, b_perp, hb_perp, hcb⟩
  have hc_inner : ∀ w ∈ VQ, inner ℝ (a₀ + (1 / 2 : ℝ) • proj n μ) w = -inner ℝ c w := by
    intro w hw
    have horth := Submodule.inner_right_of_mem_orthogonal hw hb_perp
    have hwb : inner ℝ w b = inner ℝ w c := by
      rw [← hcb, inner_add_right, horth, add_zero]
    rw [real_inner_comm b w, real_inner_comm c w] at hwb
    dsimp [b] at hwb
    rw [inner_neg_left] at hwb
    linarith
  let a : F n := a₀ + c
  have haQ : a ∈ Q := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact hc_VQ
  let R2 : ℝ := ‖c‖ ^ 2 - (‖a₀‖ ^ 2 + 1 + inner ℝ μ v₀)
  have hstereo_mem_VM : ∀ u : F n, u ∈ Q → stereoInv u - northVec n ∈ VM := by
    intro u huQ
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at huQ
    rw [stereoInv_sub_north, hVM_eq]
    refine Submodule.smul_mem _ _ ?_
    have hsplit : -northVec n + emb n u = v₀ + emb n (u - a₀) := by
      rw [hv₀_eq, map_sub]; abel
    rw [hsplit]
    refine Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) ?_
    rw [hW_eq_emb]
    exact Submodule.mem_map_of_mem huQ
  have hstereo_mem_P : ∀ u : F n, u ∈ Q → (stereoInv u ∈ P ↔ ‖u - a‖ ^ 2 = R2) := by
    intro u huQ
    rw [hmem_P_mu _ (hstereo_mem_VM u huQ), stereoInv_sub_north, inner_smul_right]
    have hwQ : u - a₀ ∈ VQ := by simpa [Q, AffineSubspace.mem_mk', vsub_eq_sub] using huQ
    let w : F n := u - a₀
    have hu_eq : u = a₀ + w := by dsimp [w]; abel
    have hsplit : -northVec n + emb n u = v₀ + emb n w := by
      rw [hu_eq, hv₀_eq, map_add]; abel
    rw [hsplit, inner_add_right, inner_emb_right]
    have hpos : 0 < ‖u‖ ^ 2 + 1 := by positivity
    have h1 : (2 / (‖u‖ ^ 2 + 1)) * (inner ℝ μ v₀ + inner ℝ (proj n μ) w) = -2 ↔
        ‖u‖ ^ 2 + 1 + inner ℝ μ v₀ + inner ℝ (proj n μ) w = 0 := by
      constructor <;> intro h
      · have hm : 2 * (inner ℝ μ v₀ + inner ℝ (proj n μ) w) = -2 * (‖u‖ ^ 2 + 1) := by
          have : (2 * (inner ℝ μ v₀ + inner ℝ (proj n μ) w)) / (‖u‖ ^ 2 + 1) = -2 := by
            simpa [mul_div_assoc, div_mul_eq_mul_div] using h
          rwa [div_eq_iff hpos.ne'] at this
        linarith
      · field_simp [hpos.ne']
        linarith
    rw [h1]
    have hwa : u - a = w - c := by dsimp [w, a]; abel
    rw [hwa, norm_sub_sq_real, hu_eq, norm_add_sq_real]
    have hci := hc_inner w hwQ
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hci
    rw [real_inner_comm w c] at hci
    dsimp [R2]
    constructor <;> intro h <;> linarith
  have hC_sub_Q : ∀ x ∈ (P : Set (E n)) ∩ Sph n, stereo x ∈ Q := by
    rintro x ⟨hxP, hxS⟩
    have hxN : x ≠ northVec n := fun h => hN (h ▸ ⟨hxP, hxS⟩)
    have hxM : x - northVec n ∈ VM := by
      have : x - northVec n = (x - x₀) + (x₀ - northVec n) := by abel
      rw [this]
      refine VM.add_mem (Submodule.mem_sup_right ?_) hx₀_sub_VM
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxP hx₀P
    rw [hVM_eq, Submodule.mem_sup] at hxM
    rcases hxM with ⟨v1, hv1, v2, hv2, hv12⟩
    rw [Submodule.mem_span_singleton] at hv1
    rcases hv1 with ⟨t, rfl⟩
    rw [hW_eq_emb] at hv2
    rcases Submodule.mem_map.mp hv2 with ⟨w, hwQ, rfl⟩
    have ht : t = 1 - x 0 := by
      have hc := congr_arg (fun z : E n => z 0) hv12
      simp [hv₀_0, northVec_apply_zero, emb_apply_zero] at hc
      linarith
    have hpos : 0 < 1 - x 0 := sub_pos.mpr (coord_zero_lt_one_of_ne_north hxS hxN)
    have hproj : proj n x = (1 - x 0) • a₀ + w := by
      have hp := congr_arg (proj n) hv12
      simp [map_sub, map_add, map_smul, proj_northVec, proj_emb, ht] at hp
      exact hp.symm
    rw [AffineSubspace.mem_mk', vsub_eq_sub, stereo, hproj, smul_add, smul_smul]
    have h1 : 1 / (1 - x 0) * (1 - x 0) = 1 := by field_simp [hpos.ne']
    rw [h1, one_smul, add_sub_cancel_left]
    exact VQ.smul_mem _ hwQ
  have hR2_pos : 0 < R2 := by
    rcases hnt with ⟨x₁, hx₁, x₂, hx₂, hx12⟩
    have hx₁N : x₁ ≠ northVec n := fun h => hN (h ▸ hx₁)
    have hx₂N : x₂ ≠ northVec n := fun h => hN (h ▸ hx₂)
    have hu₁Q : stereo x₁ ∈ Q := hC_sub_Q x₁ hx₁
    have hu₂Q : stereo x₂ ∈ Q := hC_sub_Q x₂ hx₂
    have h1 : ‖stereo x₁ - a‖ ^ 2 = R2 := by
      rw [← hstereo_mem_P _ hu₁Q, stereoInv_stereo hx₁.2 hx₁N]; exact hx₁.1
    have h2 : ‖stereo x₂ - a‖ ^ 2 = R2 := by
      rw [← hstereo_mem_P _ hu₂Q, stereoInv_stereo hx₂.2 hx₂N]; exact hx₂.1
    by_contra hle
    push Not at hle
    have hs1 : stereo x₁ = a := by
      have : ‖stereo x₁ - a‖ = 0 := by nlinarith [norm_nonneg (stereo x₁ - a)]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    have hs2 : stereo x₂ = a := by
      have : ‖stereo x₂ - a‖ = 0 := by nlinarith [norm_nonneg (stereo x₂ - a)]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    apply hx12
    rw [← stereoInv_stereo hx₁.2 hx₁N, ← stereoInv_stereo hx₂.2 hx₂N, hs1, hs2]
  let r : ℝ := Real.sqrt R2
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hR2_pos
  refine ⟨Q, a, r, ?_, haQ, hr_pos, ?_⟩
  · rw [AffineSubspace.direction_mk']; exact hVQ_dim
  · ext u
    simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_sphere, dist_eq_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxN : x ≠ northVec n := fun h => hN (h ▸ hx)
      have huQ : stereo x ∈ Q := hC_sub_Q x hx
      refine ⟨huQ, ?_⟩
      have hsq : ‖stereo x - a‖ ^ 2 = R2 := by
        rw [← hstereo_mem_P _ huQ, stereoInv_stereo hx.2 hxN]; exact hx.1
      have hr2 : r ^ 2 = R2 := Real.sq_sqrt hR2_pos.le
      nlinarith [norm_nonneg (stereo x - a)]
    · rintro ⟨huQ, hur⟩
      refine ⟨stereoInv u, ⟨?_, stereoInv_mem_sph u⟩, stereo_stereoInv u⟩
      rw [hstereo_mem_P u huQ, hur, Real.sq_sqrt hR2_pos.le]

/-! ### Section 3: Three-point determination of round circles and inverse property -/

lemma exists_three_distinct_of_isRoundSphere {n : ℕ} {C : Set (E n)}
    (hC : IsRoundSphere n 2 C) :
    ∃ x₁ x₂ x₃ : E n, x₁ ∈ C ∧ x₂ ∈ C ∧ x₃ ∈ C ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  have hC_sub_sph : C ⊆ Sph n := by
    rcases hC with ⟨P, _, rfl, _⟩
    exact Set.inter_subset_right
  by_cases hN : northVec n ∈ C
  · rcases isAffLine_of_isRoundSphere_mem_north hC hN with ⟨Q, hQdim, hQeq⟩
    have hne : (Q : Set (F n)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hbot : Q = ⊥ := by
        ext x
        simp only [AffineSubspace.notMem_bot, iff_false]
        exact Set.eq_empty_iff_forall_notMem.mp h x
      rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hQdim
      omega
    rcases hne with ⟨a, ha⟩
    rcases exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ Q.direction) with
      ⟨d, hdQ, hd0⟩
    have ha_mem : stereoInv a ∈ C := by
      have : a ∈ stereo '' (C \ {northVec n}) := hQeq.symm ▸ ha
      rcases this with ⟨x, ⟨hxC, hxN⟩, rfl⟩
      rwa [stereoInv_stereo (hC_sub_sph hxC) hxN]
    have had_mem : stereoInv (a + d) ∈ C := by
      have hadQ : a + d ∈ (Q : Set (F n)) := by
        rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq ha, AffineSubspace.mem_mk', vsub_eq_sub,
          add_sub_cancel_left]
        exact hdQ
      have : a + d ∈ stereo '' (C \ {northVec n}) := hQeq.symm ▸ hadQ
      rcases this with ⟨x, ⟨hxC, hxN⟩, hst⟩
      rw [← hst, stereoInv_stereo (hC_sub_sph hxC) hxN]
      exact hxC
    refine ⟨northVec n, stereoInv a, stereoInv (a + d), hN, ha_mem, had_mem,
      (stereoInv_ne_north a).symm, (stereoInv_ne_north (a + d)).symm, ?_⟩
    intro h
    have heq := stereoInv_injective n h
    apply hd0
    simpa using sub_eq_zero.mpr heq.symm
  · rcases isEucCircle_of_isRoundSphere_not_mem_north hC hN with ⟨Q, a, r, hQdim, haQ, hr, hQeq⟩
    rcases exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ Q.direction) with
      ⟨v₁, hv₁Q, hv₁0⟩
    let e₁ : F n := ‖v₁‖⁻¹ • v₁
    have he₁Q : e₁ ∈ Q.direction := Q.direction.smul_mem _ hv₁Q
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v₁)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁0)]
    have he₁_ne : e₁ ≠ 0 := by
      intro h; rw [h, norm_zero] at he₁_norm; norm_num at he₁_norm
    have hv₂_ex : ∃ v₂ : F n, v₂ ∈ Q.direction ∧ v₂ ∉ (ℝ ∙ e₁) := by
      by_contra h
      push Not at h
      have hle : Q.direction ≤ ℝ ∙ e₁ := fun v hv => h v hv
      have hfin := Submodule.finrank_mono hle
      rw [hQdim, finrank_span_singleton he₁_ne] at hfin
      omega
    rcases hv₂_ex with ⟨v₂, hv₂Q, hv₂_not⟩
    let w : F n := v₂ - (inner ℝ v₂ e₁) • e₁
    have hwQ : w ∈ Q.direction := Q.direction.sub_mem hv₂Q (Q.direction.smul_mem _ he₁Q)
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv₂_not
      have : v₂ = (inner ℝ v₂ e₁) • e₁ := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    let e₂ : F n := ‖w‖⁻¹ • w
    have he₂Q : e₂ ∈ Q.direction := Q.direction.smul_mem _ hwQ
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have he₁₂_orth : inner ℝ e₂ e₁ = 0 := by
      dsimp [e₂, w]
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, he₁_norm]
      ring
    have hmem : ∀ u : F n, u ∈ (Q : Set (F n)) ∩ Metric.sphere a r → stereoInv u ∈ C := by
      intro u hu
      have : u ∈ stereo '' C := hQeq.symm ▸ hu
      rcases this with ⟨x, hxC, rfl⟩
      have hxN : x ≠ northVec n := fun h => hN (h ▸ hxC)
      rwa [stereoInv_stereo (hC_sub_sph hxC) hxN]
    have hp1 : a + r • e₁ ∈ (Q : Set (F n)) ∩ Metric.sphere a r := by
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq haQ, AffineSubspace.mem_mk', vsub_eq_sub,
          add_sub_cancel_left]
        exact Q.direction.smul_mem r he₁Q
      · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le, he₁_norm, mul_one]
    have hp2 : a - r • e₁ ∈ (Q : Set (F n)) ∩ Metric.sphere a r := by
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq haQ, AffineSubspace.mem_mk', vsub_eq_sub,
          sub_sub_cancel_left]
        exact Q.direction.neg_mem (Q.direction.smul_mem r he₁Q)
      · rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hr.le, he₁_norm, mul_one]
    have hp3 : a + r • e₂ ∈ (Q : Set (F n)) ∩ Metric.sphere a r := by
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, ← AffineSubspace.mk'_eq haQ, AffineSubspace.mem_mk', vsub_eq_sub,
          add_sub_cancel_left]
        exact Q.direction.smul_mem r he₂Q
      · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le, he₂_norm, mul_one]
    refine ⟨stereoInv (a + r • e₁), stereoInv (a - r • e₁), stereoInv (a + r • e₂),
      hmem _ hp1, hmem _ hp2, hmem _ hp3, ?_, ?_, ?_⟩
    · intro h
      have heq := stereoInv_injective n h
      have h2 : (2 * r) • e₁ = 0 := by
        have hsub : (a + r • e₁) - (a - r • e₁) = 0 := sub_eq_zero.mpr heq
        have : (a + r • e₁) - (a - r • e₁) = (2 * r) • e₁ := by rw [two_mul, add_smul]; abel
        rwa [this] at hsub
      rcases smul_eq_zero.mp h2 with hr0 | he0
      · linarith
      · exact he₁_ne he0
    · intro h
      have heq := stereoInv_injective n h
      have hre : r • e₁ = r • e₂ := add_left_cancel heq
      have he12 : e₁ = e₂ := smul_right_injective (F n) hr.ne' hre
      rw [← he12, real_inner_self_eq_norm_sq, he₁_norm] at he₁₂_orth
      norm_num at he₁₂_orth
    · intro h
      have heq := stereoInv_injective n h
      have hre : -(r • e₁) = r • e₂ := by
        have hsub : (a - r • e₁) - a = (a + r • e₂) - a := congr_arg (· - a) heq
        simpa using hsub
      have he12 : -e₁ = e₂ := by
        rw [← smul_neg] at hre
        exact smul_right_injective (F n) hr.ne' hre
      rw [← he12, inner_neg_left, real_inner_self_eq_norm_sq, he₁_norm] at he₁₂_orth
      norm_num at he₁₂_orth

lemma linearIndependent_of_three_mem_sph {n : ℕ} {x₁ x₂ x₃ : E n}
    (h1 : x₁ ∈ Sph n) (h2 : x₂ ∈ Sph n) (h3 : x₃ ∈ Sph n)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    LinearIndependent ℝ ![x₂ - x₁, x₃ - x₁] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (x₂ - x₁) + g 1 • (x₃ - x₁) = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra hb
    let t : ℝ := -g 0 / g 1
    have hx3 : x₃ = x₁ + t • (x₂ - x₁) := by
      have hsub : x₃ - x₁ = t • (x₂ - x₁) := by
        have h1' : g 1 • (x₃ - x₁) = (-g 0) • (x₂ - x₁) := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hsum
        have := congr_arg (fun z : E n => (g 1)⁻¹ • z) h1'
        simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at this
        simpa [t, div_eq_inv_mul] using this
      calc x₃ = x₁ + (x₃ - x₁) := (add_sub_cancel x₁ x₃).symm
        _ = x₁ + t • (x₂ - x₁) := by rw [hsub]
    have hnorm1 : ‖x₁‖ ^ 2 = 1 := by rw [norm_eq_one_of_mem_sph h1, one_pow]
    have hnorm2 : ‖x₂‖ ^ 2 = 1 := by rw [norm_eq_one_of_mem_sph h2, one_pow]
    have hnorm3 : ‖x₃‖ ^ 2 = 1 := by rw [norm_eq_one_of_mem_sph h3, one_pow]
    have hinner : 2 * inner ℝ x₁ (x₂ - x₁) = -‖x₂ - x₁‖ ^ 2 := by
      have := norm_add_sq_real x₁ (x₂ - x₁)
      rw [add_sub_cancel, hnorm1, hnorm2] at this
      linarith
    have h3sq : 1 = 1 + (t ^ 2 - t) * ‖x₂ - x₁‖ ^ 2 := by
      have := norm_add_sq_real x₁ (t • (x₂ - x₁))
      rw [← hx3, hnorm3, hnorm1, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at this
      have h2' : 2 * (t * inner ℝ x₁ (x₂ - x₁)) = t * (2 * inner ℝ x₁ (x₂ - x₁)) := by ring
      rw [h2', hinner] at this
      linarith
    have hd_ne : ‖x₂ - x₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h12.symm))
    have ht01 : t ^ 2 - t = 0 := (mul_eq_zero.mp (by linarith : (t ^ 2 - t) * ‖x₂ - x₁‖ ^ 2 = 0)).resolve_right hd_ne
    have hcases : t = 0 ∨ t = 1 := by
      have : t * (t - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases hcases with ht | ht
    · rw [ht] at hx3; simp at hx3; exact h13 hx3.symm
    · rw [ht] at hx3; simp at hx3; exact h23 hx3.symm
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hsum
    exact (smul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr h12.symm)
  intro i
  fin_cases i <;> assumption

lemma isRoundSphere_unique_of_three {n : ℕ} {C₁ C₂ : Set (E n)}
    (hC₁ : IsRoundSphere n 2 C₁) (hC₂ : IsRoundSphere n 2 C₂)
    {x₁ x₂ x₃ : E n}
    (hx₁₁ : x₁ ∈ C₁) (hx₂₁ : x₂ ∈ C₁) (hx₃₁ : x₃ ∈ C₁)
    (hx₁₂ : x₁ ∈ C₂) (hx₂₂ : x₂ ∈ C₂) (hx₃₂ : x₃ ∈ C₂)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    C₁ = C₂ := by
  rcases hC₁ with ⟨P₁, hdim₁, rfl, _⟩
  rcases hC₂ with ⟨P₂, hdim₂, rfl, _⟩
  have hli := linearIndependent_of_three_mem_sph hx₁₁.2 hx₂₁.2 hx₃₁.2 h12 h13 h23
  have hSdim : Module.finrank ℝ (Submodule.span ℝ {x₂ - x₁, x₃ - x₁}) = 2 :=
    finrank_span_pair_eq_two hli
  let S : Submodule ℝ (E n) := Submodule.span ℝ {x₂ - x₁, x₃ - x₁}
  have hP₁ : P₁ = AffineSubspace.mk' x₁ S := by
    have hdir : P₁.direction = S := by
      apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
      · rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx₂₁.1 hx₁₁.1
        · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx₃₁.1 hx₁₁.1
      · rw [hSdim, hdim₁]
    rw [← hdir, AffineSubspace.mk'_eq hx₁₁.1]
  have hP₂ : P₂ = AffineSubspace.mk' x₁ S := by
    have hdir : P₂.direction = S := by
      apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
      · rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx₂₂.1 hx₁₂.1
        · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx₃₂.1 hx₁₂.1
      · rw [hSdim, hdim₂]
    rw [← hdir, AffineSubspace.mk'_eq hx₁₂.1]
  rw [hP₁, hP₂]

lemma isRoundSphere_of_three {n : ℕ} {x₁ x₂ x₃ : E n}
    (h1 : x₁ ∈ Sph n) (h2 : x₂ ∈ Sph n) (h3 : x₃ ∈ Sph n)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ C : Set (E n), IsRoundSphere n 2 C ∧ x₁ ∈ C ∧ x₂ ∈ C ∧ x₃ ∈ C := by
  have hli := linearIndependent_of_three_mem_sph h1 h2 h3 h12 h13 h23
  have hSdim : Module.finrank ℝ (Submodule.span ℝ {x₂ - x₁, x₃ - x₁}) = 2 :=
    finrank_span_pair_eq_two hli
  let S : Submodule ℝ (E n) := Submodule.span ℝ {x₂ - x₁, x₃ - x₁}
  let P : AffineSubspace ℝ (E n) := AffineSubspace.mk' x₁ S
  have hx1P : x₁ ∈ (P : Set (E n)) := AffineSubspace.self_mem_mk' x₁ S
  have hx2P : x₂ ∈ (P : Set (E n)) := by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    exact Submodule.subset_span (by simp)
  have hx3P : x₃ ∈ (P : Set (E n)) := by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    exact Submodule.subset_span (by simp)
  refine ⟨(P : Set (E n)) ∩ Sph n, ⟨P, ?_, rfl, ⟨x₁, ⟨hx1P, h1⟩, x₂, ⟨hx2P, h2⟩, h12⟩⟩,
    ⟨hx1P, h1⟩, ⟨hx2P, h2⟩, ⟨hx3P, h3⟩⟩
  rw [AffineSubspace.direction_mk']; exact hSdim

lemma roundCircle_onto_symm {n : ℕ} (e : Sph n ≃ Sph n)
    (honto : ∀ C : Set (E n), IsRoundSphere n 2 C →
      IsRoundSphere n 2 {y : E n | ∃ x : Sph n, (x : E n) ∈ C ∧ (e x : E n) = y}) :
    ∀ C' : Set (E n), IsRoundSphere n 2 C' →
      IsRoundSphere n 2 {y : E n | ∃ x : Sph n, (x : E n) ∈ C' ∧ (e.symm x : E n) = y} := by
  intro C' hC'
  have hC'_sub : C' ⊆ Sph n := by
    rcases hC' with ⟨_, _, rfl, _⟩; exact Set.inter_subset_right
  rcases exists_three_distinct_of_isRoundSphere hC' with
    ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, hy12, hy13, hy23⟩
  let q₁ : Sph n := ⟨y₁, hC'_sub hy₁⟩
  let q₂ : Sph n := ⟨y₂, hC'_sub hy₂⟩
  let q₃ : Sph n := ⟨y₃, hC'_sub hy₃⟩
  let p₁ : Sph n := e.symm q₁
  let p₂ : Sph n := e.symm q₂
  let p₃ : Sph n := e.symm q₃
  have hp12 : (p₁ : E n) ≠ p₂ := fun h => hy12 (congr_arg Subtype.val (e.symm.injective (Subtype.ext h)))
  have hp13 : (p₁ : E n) ≠ p₃ := fun h => hy13 (congr_arg Subtype.val (e.symm.injective (Subtype.ext h)))
  have hp23 : (p₂ : E n) ≠ p₃ := fun h => hy23 (congr_arg Subtype.val (e.symm.injective (Subtype.ext h)))
  rcases isRoundSphere_of_three p₁.2 p₂.2 p₃.2 hp12 hp13 hp23 with ⟨C, hC, hp1C, hp2C, hp3C⟩
  let D : Set (E n) := {y : E n | ∃ x : Sph n, (x : E n) ∈ C ∧ (e x : E n) = y}
  have hD : IsRoundSphere n 2 D := honto C hC
  have hy1D : y₁ ∈ D := ⟨p₁, hp1C, congr_arg Subtype.val (e.apply_symm_apply q₁)⟩
  have hy2D : y₂ ∈ D := ⟨p₂, hp2C, congr_arg Subtype.val (e.apply_symm_apply q₂)⟩
  have hy3D : y₃ ∈ D := ⟨p₃, hp3C, congr_arg Subtype.val (e.apply_symm_apply q₃)⟩
  have hDC' : D = C' := isRoundSphere_unique_of_three hD hC' hy1D hy2D hy3D hy₁ hy₂ hy₃ hy12 hy13 hy23
  have hC_sub : C ⊆ Sph n := by
    rcases hC with ⟨_, _, rfl, _⟩; exact Set.inter_subset_right
  have heq : {y : E n | ∃ x : Sph n, (x : E n) ∈ C' ∧ (e.symm x : E n) = y} = C := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hxC', rfl⟩
      rw [← hDC'] at hxC'
      rcases hxC' with ⟨w, hwC, hwe⟩
      have hwx : w = e.symm x := by
        apply e.injective
        rw [e.apply_symm_apply]
        exact Subtype.ext hwe
      rwa [← hwx]
    · intro hzC
      let w : Sph n := ⟨z, hC_sub hzC⟩
      refine ⟨e w, ?_, congr_arg Subtype.val (e.symm_apply_apply w)⟩
      rw [← hDC']
      exact ⟨w, hzC, rfl⟩
  rw [heq]
  exact hC

/-! ### Section 4: FTAG over R and circle-preserving similarity -/

def affLine {n : ℕ} (a b : F n) : Set (F n) :=
  (AffineSubspace.mk' a (ℝ ∙ (b - a)) : Set (F n))

lemma isAffLine_affLine {n : ℕ} {a b : F n} (hab : a ≠ b) :
    IsAffLine n (affLine a b) := by
  refine ⟨AffineSubspace.mk' a (ℝ ∙ (b - a)), ?_, rfl⟩
  rw [AffineSubspace.direction_mk', finrank_span_singleton (sub_ne_zero.mpr hab.symm)]

lemma mem_affLine_iff {n : ℕ} (a b x : F n) :
    x ∈ affLine a b ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  simp only [affLine, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, by calc x = a + (x - a) := (add_sub_cancel a x).symm
      _ = a + t • (b - a) := by rw [ht]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩

lemma isAffLine_eq_affLine {n : ℕ} {L : Set (F n)} (hL : IsAffLine n L)
    {a b : F n} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    L = affLine a b := by
  rcases hL with ⟨P, hdim, rfl⟩
  have hba : b - a ∈ P.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hb ha
  have hdir : P.direction = ℝ ∙ (b - a) := by
    apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr hba
    · rw [finrank_span_singleton (sub_ne_zero.mpr hab.symm), hdim]
  have hP : P = AffineSubspace.mk' a (ℝ ∙ (b - a)) := by
    rw [← hdir, AffineSubspace.mk'_eq ha]
  rw [hP]
  rfl

lemma ringHom_real_eq_id (φ : ℝ →+* ℝ) (t : ℝ) : φ t = t := by
  have hmono : ∀ a b : ℝ, a ≤ b → φ a ≤ φ b := by
    intro a b hab
    have hnonneg : 0 ≤ b - a := sub_nonneg.mpr hab
    have hsq : b - a = Real.sqrt (b - a) * Real.sqrt (b - a) :=
      (Real.mul_self_sqrt hnonneg).symm
    have hφ : 0 ≤ φ (b - a) := by
      rw [hsq, map_mul]
      exact mul_self_nonneg _
    rw [map_sub] at hφ
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases exists_rat_btwn hlt with ⟨q, h1, h2⟩
    have hle := hmono (q : ℝ) t h2.le
    rw [map_ratCast] at hle
    linarith
  · rcases exists_rat_btwn hgt with ⟨q, h1, h2⟩
    have hle := hmono t (q : ℝ) h1.le
    rw [map_ratCast] at hle
    linarith

lemma exists_linIndep_vec_of_ne_zero {n : ℕ} (hn : 1 < n) {x : F n} (hx : x ≠ 0) :
    ∃ z : F n, LinearIndependent ℝ ![x, z] := by
  have hfin : Module.finrank ℝ (F n) = n := finrank_euclideanSpace_fin
  have hne_top : (ℝ ∙ x) ≠ ⊤ := by
    intro htop
    have hle : Module.finrank ℝ (ℝ ∙ x) = 1 := finrank_span_singleton hx
    rw [htop, finrank_top, hfin] at hle
    omega
  have hz_ex : ∃ z : F n, z ∉ (ℝ ∙ x) := by
    by_contra h
    push Not at h
    apply hne_top
    ext v
    simp [h v]
  rcases hz_ex with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [linearIndependent_pair_iff]
  intro a b hab
  have hb : b = 0 := by
    by_contra hb0
    apply hz
    have h1 : z = (-a / b) • x := by
      have h2 : b • z = (-a) • x := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hab
      have := congr_arg (fun w : F n => b⁻¹ • w) h2
      simp only [smul_smul, inv_mul_cancel₀ hb0, one_smul] at this
      simpa [div_eq_inv_mul] using this
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [hb, zero_smul, add_zero] at hab
  exact ⟨(smul_eq_zero.mp hab).resolve_right hx, hb⟩

lemma line_and_circle_preserving_is_similarity {n : ℕ} (hn : 1 < n)
    (g : F n ≃ F n) (hg0 : g 0 = 0)
    (hL : ∀ L : Set (F n), IsAffLine n L → IsAffLine n (g '' L))
    (hLinv : ∀ L : Set (F n), IsAffLine n L → IsAffLine n (g.symm '' L))
    (hK : ∀ K : Set (F n), IsEucCircle n K → IsEucCircle n (g '' K)) :
    ∃ (r : ℝ) (O : F n ≃ₗᵢ[ℝ] F n), 0 < r ∧ ∀ u : F n, g u = r • O u := by
  -- Step 1: g and g.symm map affLine a b to affLine (g a) (g b)
  have hg_line : ∀ {a b : F n}, a ≠ b → g '' affLine a b = affLine (g a) (g b) := by
    intro a b hab
    apply isAffLine_eq_affLine (hL _ (isAffLine_affLine hab))
    · exact ⟨a, (mem_affLine_iff a b a).mpr ⟨0, by simp⟩, rfl⟩
    · exact ⟨b, (mem_affLine_iff a b b).mpr ⟨1, by simp⟩, rfl⟩
    · exact fun h => hab (g.injective h)
  have hgsymm_line : ∀ {a b : F n}, a ≠ b → g.symm '' affLine a b = affLine (g.symm a) (g.symm b) := by
    intro a b hab
    apply isAffLine_eq_affLine (hLinv _ (isAffLine_affLine hab))
    · exact ⟨a, (mem_affLine_iff a b a).mpr ⟨0, by simp⟩, rfl⟩
    · exact ⟨b, (mem_affLine_iff a b b).mpr ⟨1, by simp⟩, rfl⟩
    · exact fun h => hab (g.symm.injective h)
  -- Step 2: g preserves linear independence of pairs
  have hg_li : ∀ {x y : F n}, LinearIndependent ℝ ![x, y] → LinearIndependent ℝ ![g x, g y] := by
    intro x y hli
    have hx0 : x ≠ 0 := by
      intro h
      have h01 := (linearIndependent_pair_iff x y).mp hli 1 0 (by simp [h])
      norm_num at h01
    have hy0 : y ≠ 0 := by
      intro h
      have h01 := (linearIndependent_pair_iff x y).mp hli 0 1 (by simp [h])
      norm_num at h01
    have hgx0 : g x ≠ 0 := fun h => hx0 (g.injective (h.trans hg0.symm))
    rw [linearIndependent_pair_iff]
    intro a b hab
    have hb : b = 0 := by
      by_contra hb0
      have hgy_mem : g y ∈ affLine (0 : F n) (g x) := by
        rw [mem_affLine_iff]
        refine ⟨-a / b, ?_⟩
        have h1 : b • g y = (-a) • g x := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
        have := congr_arg (fun w : F n => b⁻¹ • w) h1
        simp only [smul_smul, inv_mul_cancel₀ hb0, one_smul] at this
        simpa [div_eq_inv_mul] using this
      have hy_mem : y ∈ affLine (0 : F n) x := by
        have h1 : g.symm (g y) ∈ g.symm '' affLine (0 : F n) (g x) := ⟨g y, hgy_mem, rfl⟩
        rw [hgsymm_line hgx0.symm, g.symm_apply_apply, g.symm_apply_apply] at h1
        have hg0' : g.symm 0 = 0 := by
          apply g.injective; rw [g.apply_symm_apply, hg0]
        rwa [hg0'] at h1
      rw [mem_affLine_iff] at hy_mem
      rcases hy_mem with ⟨t, ht⟩
      simp only [zero_add, sub_zero] at ht
      have h01 := (linearIndependent_pair_iff x y).mp hli t (-1) (by rw [ht]; simp)
      norm_num at h01
    rw [hb, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hgx0, hb⟩
  -- Step 3: g maps 2D affine plane span{0, x, y} into span{0, g x, g y}
  have hg_plane_sub : ∀ {x y : F n}, LinearIndependent ℝ ![x, y] →
      g '' (Submodule.span ℝ {x, y} : Set (F n)) ⊆
        (Submodule.span ℝ {g x, g y} : Set (F n)) := by
    intro x y hli
    have hx0 : x ≠ 0 := by
      intro h; exact one_ne_zero ((linearIndependent_pair_iff x y).mp hli 1 0 (by simp [h])).1
    have hy0 : y ≠ 0 := by
      intro h; exact one_ne_zero ((linearIndependent_pair_iff x y).mp hli 0 1 (by simp [h])).2
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_pair] at hu
    rcases hu with ⟨s, t, rfl⟩
    have hline_x : ∀ c : ℝ, g (c • x) ∈ Submodule.span ℝ {g x, g y} := by
      intro c
      have h1 : g (c • x) ∈ g '' affLine 0 x :=
        ⟨c • x, (mem_affLine_iff 0 x (c • x)).mpr ⟨c, by simp⟩, rfl⟩
      rw [hg_line hx0.symm, hg0, mem_affLine_iff] at h1
      rcases h1 with ⟨c', hc'⟩
      simp only [zero_add, sub_zero] at hc'
      rw [hc', Submodule.mem_span_pair]
      exact ⟨c', 0, by simp⟩
    have hline_y : ∀ c : ℝ, g (c • y) ∈ Submodule.span ℝ {g x, g y} := by
      intro c
      have h1 : g (c • y) ∈ g '' affLine 0 y :=
        ⟨c • y, (mem_affLine_iff 0 y (c • y)).mpr ⟨c, by simp⟩, rfl⟩
      rw [hg_line hy0.symm, hg0, mem_affLine_iff] at h1
      rcases h1 with ⟨c', hc'⟩
      simp only [zero_add, sub_zero] at hc'
      rw [hc', Submodule.mem_span_pair]
      exact ⟨0, c', by simp⟩
    by_cases hs : s = 0
    · rw [hs, zero_smul, zero_add]; exact hline_y t
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero]; exact hline_x s
    let p : F n := (2 * s) • x
    let q : F n := (2 * t) • y
    have hpq : p ≠ q := by
      intro h
      have h01 := (linearIndependent_pair_iff x y).mp hli (2 * s) (-(2 * t)) (by
        dsimp [p, q] at h
        rw [neg_smul, ← sub_eq_add_neg, h, sub_self])
      have : 2 * s = 0 := h01.1
      exact hs (by linarith)
    have hu_pq : s • x + t • y ∈ affLine p q := by
      rw [mem_affLine_iff]
      refine ⟨1 / 2, ?_⟩
      dsimp [p, q]
      rw [smul_sub, smul_smul, smul_smul]
      have h1 : (1 / 2 : ℝ) * (2 * t) = t := by ring
      have h2 : (1 / 2 : ℝ) * (2 * s) = s := by ring
      rw [h1, h2]
      have h3 : (2 * s) • x = s • x + s • x := by rw [← add_smul]; congr 1; ring
      rw [h3]
      abel
    have hgu : g (s • x + t • y) ∈ affLine (g p) (g q) := by
      rw [← hg_line hpq]
      exact ⟨s • x + t • y, hu_pq, rfl⟩
    rw [mem_affLine_iff] at hgu
    rcases hgu with ⟨lam, hlam⟩
    rw [SetLike.mem_coe, hlam]
    exact Submodule.add_mem _ (hline_x (2 * s))
      (Submodule.smul_mem _ lam (Submodule.sub_mem _ (hline_y (2 * t)) (hline_x (2 * s))))
  -- Step 4: Additivity for linearly independent pairs via parallelism
  have hg_add_li : ∀ {x y : F n}, LinearIndependent ℝ ![x, y] → g (x + y) = g x + g y := by
    intro x y hli
    have hli_g : LinearIndependent ℝ ![g x, g y] := hg_li hli
    have hx0 : x ≠ 0 := by
      intro h; exact one_ne_zero ((linearIndependent_pair_iff x y).mp hli 1 0 (by simp [h])).1
    have hy0 : y ≠ 0 := by
      intro h; exact one_ne_zero ((linearIndependent_pair_iff x y).mp hli 0 1 (by simp [h])).2
    have hgx0 : g x ≠ 0 := fun h => hx0 (g.injective (h.trans hg0.symm))
    have hgy0 : g y ≠ 0 := fun h => hy0 (g.injective (h.trans hg0.symm))
    -- Helper: if u, v are linearly independent, g(u + v) - g(u) ∈ ℝ ∙ g(v)
    have hpar : ∀ {u v : F n}, LinearIndependent ℝ ![u, v] →
        ∃ s : ℝ, g (u + v) = g u + s • g v := by
      intro u v huv
      have huv_g : LinearIndependent ℝ ![g u, g v] := hg_li huv
      have hv0 : v ≠ 0 := by
        intro h; exact one_ne_zero ((linearIndependent_pair_iff u v).mp huv 0 1 (by simp [h])).2
      have hgv0 : g v ≠ 0 := fun h => hv0 (g.injective (h.trans hg0.symm))
      have huv_ne : u ≠ u + v := by
        intro h; apply hv0; simpa using sub_eq_zero.mpr h.symm
      let L1 : Set (F n) := affLine u (u + v)
      let L0 : Set (F n) := affLine 0 v
      have hdisj : L1 ∩ L0 = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz0
        rw [mem_affLine_iff] at hz1 hz0
        rcases hz1 with ⟨t1, ht1⟩
        rcases hz0 with ⟨t0, ht0⟩
        simp only [add_sub_cancel_left, zero_add, sub_zero] at ht1 ht0
        have heq : (1 : ℝ) • u + (t1 - t0) • v = 0 := by
          rw [one_smul, sub_smul]
          calc u + (t1 • v - t0 • v) = (u + t1 • v) - t0 • v := by abel
            _ = z - z := by rw [← ht1, ← ht0]
            _ = 0 := sub_self z
        exact one_ne_zero ((linearIndependent_pair_iff u v).mp huv 1 (t1 - t0) heq).1
      have hL1_sub : L1 ⊆ (Submodule.span ℝ {u, v} : Set (F n)) := by
        intro z hz
        rw [mem_affLine_iff] at hz
        rcases hz with ⟨t, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_span_pair]
        exact ⟨1, t, by simp⟩
      have hguv_mem : g (u + v) ∈ (Submodule.span ℝ {g u, g v} : Set (F n)) := by
        apply hg_plane_sub huv
        exact ⟨u + v, by rw [SetLike.mem_coe, Submodule.mem_span_pair]; exact ⟨1, 1, by simp⟩, rfl⟩
      have hL1'_eq : g '' L1 = affLine (g u) (g (u + v)) := hg_line huv_ne
      have hL0'_eq : g '' L0 = affLine 0 (g v) := by
        rw [hg_line hv0.symm, hg0]
      have hdisj' : affLine (g u) (g (u + v)) ∩ affLine 0 (g v) = ∅ := by
        rw [← hL1'_eq, ← hL0'_eq, ← Set.image_inter g.injective, hdisj, Set.image_empty]
      rw [SetLike.mem_coe, Submodule.mem_span_pair] at hguv_mem
      rcases hguv_mem with ⟨α, β, hαβ⟩
      have hα1 : α = 1 := by
        by_contra hne1
        -- Then the line from g u to g (u + v) = α g u + β g v intersects ℝ ∙ g v!
        let t : ℝ := -1 / (α - 1)
        let w : F n := g u + t • (g (u + v) - g u)
        have hw1 : w ∈ affLine (g u) (g (u + v)) :=
          (mem_affLine_iff _ _ _).mpr ⟨t, rfl⟩
        have hw0 : w ∈ affLine 0 (g v) := by
          rw [mem_affLine_iff]
          refine ⟨t * β, ?_⟩
          dsimp [w]
          rw [← hαβ]
          have hsub : α • g u + β • g v - g u = (α - 1) • g u + β • g v := by
            rw [sub_smul, one_smul]; abel
          rw [hsub, smul_add, smul_smul, smul_smul]
          have hcoef : 1 + t * (α - 1) = 0 := by
            dsimp [t]; field_simp [sub_ne_zero.mpr hne1]; ring
          have : g u + (t * (α - 1)) • g u = (1 + t * (α - 1)) • g u := by
            rw [add_smul, one_smul]
          calc g u + ((t * (α - 1)) • g u + (t * β) • g v)
              = (g u + (t * (α - 1)) • g u) + (t * β) • g v := by abel
            _ = (1 + t * (α - 1)) • g u + (t * β) • g v := by rw [this]
            _ = 0 + (t * β) • (g v - 0) := by rw [hcoef, zero_smul, sub_zero]
        have hmem : w ∈ affLine (g u) (g (u + v)) ∩ affLine 0 (g v) := ⟨hw1, hw0⟩
        rw [hdisj'] at hmem
        exact hmem
      refine ⟨β, ?_⟩
      rw [← hαβ, hα1, one_smul]
    rcases hpar hli with ⟨s, hs⟩
    have hli_swap : LinearIndependent ℝ ![y, x] := by
      rw [linearIndependent_pair_iff]
      intro a b hab
      have h01 := (linearIndependent_pair_iff x y).mp hli b a (by rwa [add_comm])
      exact ⟨h01.2, h01.1⟩
    rcases hpar hli_swap with ⟨t, ht⟩
    rw [add_comm y x] at ht
    have hdiff : (1 - t) • g x + (s - 1) • g y = 0 := by
      rw [sub_smul, sub_smul, one_smul, one_smul]
      have heq : g x + s • g y = g y + t • g x := hs.symm.trans ht
      calc g x - t • g x + (s • g y - g y) = (g x + s • g y) - (g y + t • g x) := by abel
        _ = 0 := sub_eq_zero.mpr heq
    have h01 := (linearIndependent_pair_iff (g x) (g y)).mp hli_g (1 - t) (s - 1) hdiff
    have hs1 : s = 1 := by linarith [h01.2]
    rw [hs, hs1, one_smul]
  -- Step 5: g(-x) = -g(x)
  have hg_neg : ∀ x : F n, g (-x) = -g x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, hg0]
    rcases exists_linIndep_vec_of_ne_zero hn hx with ⟨z, hxz⟩
    have hli2 : LinearIndependent ℝ ![x + z, -x] := by
      rw [linearIndependent_pair_iff]
      intro a b hab
      have h1 : (a - b) • x + a • z = 0 := by
        rw [sub_smul]
        calc a • x - b • x + a • z = a • (x + z) + b • (-x) := by
              rw [smul_add, smul_neg]; abel
          _ = 0 := hab
      have h01 := (linearIndependent_pair_iff x z).mp hxz (a - b) a h1
      exact ⟨h01.2, by linarith [h01.1, h01.2]⟩
    have h1 := hg_add_li hxz
    have h2 := hg_add_li hli2
    have hsum : x + z + -x = z := by abel
    rw [hsum, h1] at h2
    calc g (-x) = (g x + g z + g (-x)) - g x - g z := by abel
      _ = g z - g x - g z := by rw [← h2]
      _ = -g x := by abel
  -- Step 6: Full additivity g(x + y) = g(x) + g(y)
  have hg_add : ∀ x y : F n, g (x + y) = g x + g y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx, hg0]
    by_cases hy : y = 0
    · simp [hy, hg0]
    by_cases hxy0 : x + y = 0
    · have hyx : y = -x := eq_neg_of_add_eq_zero_right hxy0
      rw [hyx, add_neg_cancel, hg0, hg_neg, add_neg_cancel]
    by_cases hli : LinearIndependent ℝ ![x, y]
    · exact hg_add_li hli
    · -- x and y are linearly dependent, both nonzero, x + y ≠ 0
      have hc_ex : ∃ c : ℝ, y = c • x := by
        rw [linearIndependent_pair_iff] at hli
        push Not at hli
        rcases hli with ⟨a, b, hab, hne⟩
        have hb : b ≠ 0 := by
          intro hb0
          rw [hb0, zero_smul, add_zero] at hab
          exact hne ((smul_eq_zero.mp hab).resolve_right hx) hb0
        refine ⟨-a / b, ?_⟩
        have h1 : b • y = (-a) • x := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
        have := congr_arg (fun w : F n => b⁻¹ • w) h1
        simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at this
        simpa [div_eq_inv_mul] using this
      rcases hc_ex with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := fun h => hy (by simp [h])
      have hc1 : 1 + c ≠ 0 := by
        intro h
        apply hxy0
        calc x + c • x = (1 + c) • x := by rw [add_smul, one_smul]
          _ = 0 := by rw [h, zero_smul]
      rcases exists_linIndep_vec_of_ne_zero hn hx with ⟨z, hxz⟩
      have hli_yz : LinearIndependent ℝ ![c • x, -z] := by
        rw [linearIndependent_pair_iff]
        intro a b hab
        have h1 : (a * c) • x + (-b) • z = 0 := by
          rw [mul_smul, neg_smul]
          simpa [smul_neg] using hab
        have h01 := (linearIndependent_pair_iff x z).mp hxz (a * c) (-b) h1
        exact ⟨(mul_eq_zero.mp h01.1).resolve_right hc0, by linarith [h01.2]⟩
      have hli_sum : LinearIndependent ℝ ![x + z, c • x + -z] := by
        rw [linearIndependent_pair_iff]
        intro a b hab
        have h1 : (a + b * c) • x + (a - b) • z = 0 := by
          rw [add_smul, mul_smul, sub_smul]
          calc a • x + b • c • x + (a • z - b • z)
              = a • (x + z) + b • (c • x + -z) := by rw [smul_add, smul_add, smul_neg]; abel
            _ = 0 := hab
        have h01 := (linearIndependent_pair_iff x z).mp hxz (a + b * c) (a - b) h1
        have hab_eq : a = b := by linarith [h01.2]
        have hbc : b * (1 + c) = 0 := by linarith [h01.1, hab_eq]
        have hb0 : b = 0 := (mul_eq_zero.mp hbc).resolve_right hc1
        exact ⟨by linarith, hb0⟩
      have h1 := hg_add_li hxz
      have h2 := hg_add_li hli_yz
      have h3 := hg_add_li hli_sum
      have hsum : (x + z) + (c • x + -z) = x + c • x := by abel
      rw [hsum, h1, h2, hg_neg] at h3
      calc g (x + c • x) = g x + g z + (g (c • x) + -g z) := h3
        _ = g x + g (c • x) := by abel
  -- Step 7: Scalar multiplication and R-linearity via RingHom R ->+* R
  have hsmul_ex : ∀ (x : F n) (t : ℝ), ∃ c : ℝ, g (t • x) = c • g x := by
    intro x t
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx, hg0]⟩
    · have h1 : g (t • x) ∈ g '' affLine 0 x :=
        ⟨t • x, (mem_affLine_iff 0 x (t • x)).mpr ⟨t, by simp⟩, rfl⟩
      rw [hg_line (Ne.symm hx), hg0, mem_affLine_iff] at h1
      rcases h1 with ⟨c, hc⟩
      exact ⟨c, by simpa using hc⟩
  let e0 : F n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congr_arg (fun v : F n => v ⟨0, by omega⟩) h
    simp [e0] at this
  have hge0_ne : g e0 ≠ 0 := fun h => he0_ne (g.injective (h.trans hg0.symm))
  let φFun : ℝ → ℝ := fun t => Classical.choose (hsmul_ex e0 t)
  have hφ_e0 : ∀ t : ℝ, g (t • e0) = φFun t • g e0 := fun t => Classical.choose_spec (hsmul_ex e0 t)
  have hφ_li : ∀ {u v : F n}, LinearIndependent ℝ ![u, v] →
      ∀ (t c₁ c₂ : ℝ), g (t • u) = c₁ • g u → g (t • v) = c₂ • g v → c₁ = c₂ := by
    intro u v huv t c₁ c₂ h₁ h₂
    rcases hsmul_ex (u + v) t with ⟨c₃, h₃⟩
    rw [smul_add, hg_add, h₁, h₂, hg_add, smul_add] at h₃
    have hdiff : (c₁ - c₃) • g u + (c₂ - c₃) • g v = 0 := by
      rw [sub_smul, sub_smul]
      calc c₁ • g u - c₃ • g u + (c₂ • g v - c₃ • g v)
          = (c₁ • g u + c₂ • g v) - (c₃ • g u + c₃ • g v) := by abel
        _ = 0 := sub_eq_zero.mpr h₃
    have h01 := (linearIndependent_pair_iff (g u) (g v)).mp (hg_li huv) (c₁ - c₃) (c₂ - c₃) hdiff
    linarith [h01.1, h01.2]
  have hφ_all : ∀ (x : F n) (t : ℝ), g (t • x) = φFun t • g x := by
    intro x t
    by_cases hx : x = 0
    · simp [hx, hg0]
    rcases hsmul_ex x t with ⟨cx, hcx⟩
    by_cases hli : LinearIndependent ℝ ![x, e0]
    · have hceq := hφ_li hli t cx (φFun t) hcx (hφ_e0 t)
      rwa [← hceq]
    · -- x and e0 are linearly dependent; pick z lin indep from e0
      rcases exists_linIndep_vec_of_ne_zero hn he0_ne with ⟨z, he0z⟩
      have hli_xz : LinearIndependent ℝ ![x, z] := by
        -- x = k • e0 for some k ≠ 0
        rw [linearIndependent_pair_iff] at hli
        push Not at hli
        rcases hli with ⟨a, b, hab, hne⟩
        have ha : a ≠ 0 := by
          intro ha0
          rw [ha0, zero_smul, zero_add] at hab
          exact hne ha0 ((smul_eq_zero.mp hab).resolve_right he0_ne)
        have hxk : x = (-b / a) • e0 := by
          have h1 : a • x = (-b) • e0 := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hab
          have := congr_arg (fun w : F n => a⁻¹ • w) h1
          simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
          simpa [div_eq_inv_mul] using this
        have hk0 : -b / a ≠ 0 := fun h => hx (by rw [hxk, h, zero_smul])
        rw [linearIndependent_pair_iff]
        intro p q hpq
        have h1 : (p * (-b / a)) • e0 + q • z = 0 := by
          rw [mul_smul, ← hxk]; exact hpq
        have h01 := (linearIndependent_pair_iff e0 z).mp he0z (p * (-b / a)) q h1
        exact ⟨(mul_eq_zero.mp h01.1).resolve_right hk0, h01.2⟩
      rcases hsmul_ex z t with ⟨cz, hcz⟩
      have h1 := hφ_li hli_xz t cx cz hcx hcz
      have h2 := hφ_li he0z t (φFun t) cz (hφ_e0 t) hcz
      rw [hcx, h1, ← h2]
  let φ : ℝ →+* ℝ :=
    { toFun := φFun
      map_one' := by
        have h1 := hφ_e0 1
        rw [one_smul] at h1
        have h2 : (φFun 1 - 1) • g e0 = 0 := by
          rw [sub_smul, one_smul, ← h1, sub_self]
        linarith [(smul_eq_zero.mp h2).resolve_right hge0_ne]
      map_mul' := fun s t => by
        have h1 := hφ_e0 (s * t)
        rw [mul_smul, hφ_all, hφ_e0, smul_smul] at h1
        have h2 : (φFun (s * t) - φFun s * φFun t) • g e0 = 0 := by
          rw [sub_smul, ← h1, sub_self]
        linarith [(smul_eq_zero.mp h2).resolve_right hge0_ne]
      map_zero' := by
        have h1 := hφ_e0 0
        rw [zero_smul, hg0] at h1
        exact (smul_eq_zero.mp h1.symm).resolve_right hge0_ne
      map_add' := fun s t => by
        have h1 := hφ_e0 (s + t)
        rw [add_smul, hg_add, hφ_e0, hφ_e0, ← add_smul] at h1
        have h2 : (φFun (s + t) - (φFun s + φFun t)) • g e0 = 0 := by
          rw [sub_smul, ← h1, sub_self]
        linarith [(smul_eq_zero.mp h2).resolve_right hge0_ne] }
  have hg_smul : ∀ (t : ℝ) (x : F n), g (t • x) = t • g x := by
    intro t x
    rw [hφ_all x t]
    change φ t • g x = t • g x
    rw [ringHom_real_eq_id φ t]
  let L : F n ≃ₗ[ℝ] F n :=
    { g with
      map_add' := hg_add
      map_smul' := hg_smul }
  -- Step 8: Circle preservation forces L to preserve equal norms and orthogonality
  have hL_orth : ∀ {u v : F n}, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 →
      ‖L u‖ = ‖L v‖ ∧ inner ℝ (L u) (L v) = 0 := by
    intro u v hu hv huv
    have hli_uv : LinearIndependent ℝ ![u, v] := by
      rw [linearIndependent_pair_iff]
      intro a b hab
      have h1 : inner ℝ (a • u + b • v) u = 0 := by rw [hab, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm u v, huv, hu] at h1
      have ha : a = 0 := by linarith
      rw [ha, zero_smul, zero_add] at hab
      have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; norm_num at hv
      exact ⟨ha, (smul_eq_zero.mp hab).resolve_right hv0⟩
    let Q0 : AffineSubspace ℝ (F n) := AffineSubspace.mk' 0 (Submodule.span ℝ {u, v})
    let K : Set (F n) := (Q0 : Set (F n)) ∩ Metric.sphere 0 1
    have hK_circ : IsEucCircle n K := by
      refine ⟨Q0, 0, 1, ?_, AffineSubspace.self_mem_mk' _ _, zero_lt_one, rfl⟩
      rw [AffineSubspace.direction_mk']
      exact finrank_span_pair_eq_two hli_uv
    rcases hK K hK_circ with ⟨Q, a, R, hQdim, haQ, hR, hQeq⟩
    have hmem_K : ∀ w : F n, w ∈ Submodule.span ℝ {u, v} → ‖w‖ = 1 →
        L w ∈ (Q : Set (F n)) ∧ ‖L w - a‖ = R := by
      intro w hwS hw1
      have hwK : w ∈ K := by
        refine ⟨?_, by simpa [Metric.mem_sphere, dist_zero_right] using hw1⟩
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
        exact hwS
      have hLw : L w ∈ (Q : Set (F n)) ∩ Metric.sphere a R := by
        rw [← hQeq]
        exact ⟨w, hwK, rfl⟩
      exact ⟨hLw.1, by simpa [Metric.mem_sphere, dist_eq_norm] using hLw.2⟩
    have hLu := hmem_K u (Submodule.subset_span (by simp)) hu
    have hLmu := hmem_K (-u) (Submodule.neg_mem _ (Submodule.subset_span (by simp))) (by rwa [norm_neg])
    have hLv := hmem_K v (Submodule.subset_span (by simp)) hv
    have hLmv := hmem_K (-v) (Submodule.neg_mem _ (Submodule.subset_span (by simp))) (by rwa [norm_neg])
    rw [map_neg] at hLmu hLmv
    have hau : inner ℝ (L u) a = 0 := by
      have h1 : ‖L u - a‖ ^ 2 = R ^ 2 := by rw [hLu.2]
      have h2 : ‖-L u - a‖ ^ 2 = R ^ 2 := by rw [hLmu.2]
      rw [norm_sub_sq_real] at h1 h2
      rw [norm_neg, inner_neg_left] at h2
      linarith
    have hav : inner ℝ (L v) a = 0 := by
      have h1 : ‖L v - a‖ ^ 2 = R ^ 2 := by rw [hLv.2]
      have h2 : ‖-L v - a‖ ^ 2 = R ^ 2 := by rw [hLmv.2]
      rw [norm_sub_sq_real] at h1 h2
      rw [norm_neg, inner_neg_left] at h2
      linarith
    have h0Q : (0 : F n) ∈ Q := by
      have hdir : -L u - L u ∈ Q.direction := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hLmu.1 hLu.1
      have hhalf : (-L u) ∈ Q.direction := by
        have := Q.direction.smul_mem (1 / 2 : ℝ) hdir
        have heq : (1 / 2 : ℝ) • (-L u - L u) = -L u := by
          rw [← neg_add', smul_neg, ← two_smul ℝ, smul_smul]
          norm_num
        rwa [heq] at this
      have := AffineSubspace.vadd_mem_of_mem_direction hhalf hLu.1
      simpa [vadd_eq_add] using this
    have hLu_dir : L u ∈ Q.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hLu.1 h0Q
    have hLv_dir : L v ∈ Q.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hLv.1 h0Q
    have hli_Luv : LinearIndependent ℝ ![L u, L v] := hg_li hli_uv
    have hQdir_eq : Q.direction = Submodule.span ℝ {L u, L v} := by
      apply (Submodule.eq_of_le_of_finrank_eq _ _).symm
      · rw [Submodule.span_le]
        rintro z (rfl | rfl)
        · exact hLu_dir
        · exact hLv_dir
      · rw [finrank_span_pair_eq_two hli_Luv, hQdim]
    have ha_dir : a ∈ Submodule.span ℝ {L u, L v} := by
      rw [← hQdir_eq]
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction haQ h0Q
    have ha0 : a = 0 := by
      rw [Submodule.mem_span_pair] at ha_dir
      rcases ha_dir with ⟨α, β, hαβ⟩
      have hnsq : ‖a‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        nth_rw 1 [← hαβ]
        rw [inner_add_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real, hau, hav]
        ring
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg a])
    have hnorm_u : ‖L u‖ = R := by simpa [ha0] using hLu.2
    have hnorm_v : ‖L v‖ = R := by simpa [ha0] using hLv.2
    -- Use (u + v) / sqrt 2 and (u - v) / sqrt 2 to get inner (L u) (L v) = 0
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hnorm_add : ‖(1 / Real.sqrt 2) • (u + v)‖ = 1 := by
      have hsq : ‖(1 / Real.sqrt 2) • (u + v)‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_add_sq_real,
          hu, hv, huv, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [norm_nonneg ((1 / Real.sqrt 2) • (u + v))]
    have hnorm_sub : ‖(1 / Real.sqrt 2) • (u - v)‖ = 1 := by
      have hsq : ‖(1 / Real.sqrt 2) • (u - v)‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_sub_sq_real,
          hu, hv, huv, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [norm_nonneg ((1 / Real.sqrt 2) • (u - v))]
    have hLadd := (hmem_K ((1 / Real.sqrt 2) • (u + v))
      (Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp)))) hnorm_add).2
    have hLsub := (hmem_K ((1 / Real.sqrt 2) • (u - v))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.subset_span (by simp)))) hnorm_sub).2
    rw [ha0, sub_zero, map_smul, map_add, norm_smul, Real.norm_of_nonneg (by positivity)] at hLadd
    rw [ha0, sub_zero, map_smul, map_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hLsub
    have hadd_sq : ‖L u + L v‖ ^ 2 = 2 * R ^ 2 := by
      have h1 := congr_arg (fun z : ℝ => z ^ 2) hLadd
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      linarith
    have hsub_sq : ‖L u - L v‖ ^ 2 = 2 * R ^ 2 := by
      have h1 := congr_arg (fun z : ℝ => z ^ 2) hLsub
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      linarith
    rw [norm_add_sq_real] at hadd_sq
    rw [norm_sub_sq_real] at hsub_sq
    refine ⟨hnorm_u.trans hnorm_v.symm, by linarith⟩
  -- Step 9: Apply to the standard basis of F n to get L = r • O
  let eb : Fin n → F n := fun i => EuclideanSpace.single i (1 : ℝ)
  have heb_norm : ∀ i : Fin n, ‖eb i‖ = 1 := fun i => by simp [eb]
  have heb_orth : ∀ i j : Fin n, i ≠ j → inner ℝ (eb i) (eb j) = 0 := by
    intro i j hij
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [eb, dotProduct, star_trivial]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  let i0 : Fin n := ⟨0, by omega⟩
  let r : ℝ := ‖L (eb i0)‖
  have hr_pos : 0 < r := by
    refine norm_pos_iff.mpr ?_
    intro h0
    have he0' : eb i0 = 0 := L.injective (h0.trans (map_zero L).symm)
    have := heb_norm i0
    rw [he0', norm_zero] at this
    norm_num at this
  have hL_eb_norm : ∀ i : Fin n, ‖L (eb i)‖ = r := by
    intro i
    by_cases hi : i = i0
    · subst hi; rfl
    · exact (hL_orth (heb_norm i) (heb_norm i0) (heb_orth i i0 hi)).1
  have hL_eb_orth : ∀ i j : Fin n, i ≠ j → inner ℝ (L (eb i)) (L (eb j)) = 0 := by
    intro i j hij
    exact (hL_orth (heb_norm i) (heb_norm j) (heb_orth i j hij)).2
  have hL_norm : ∀ u : F n, ‖L u‖ = r * ‖u‖ := by
    intro u
    have hu_exp : u = ∑ i : Fin n, u i • eb i := by
      ext j
      simp [eb, Finset.sum_apply, Pi.single_apply]
    have hLu_exp : L u = ∑ i : Fin n, u i • L (eb i) := by
      conv_lhs => rw [hu_exp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
    have hsq : ‖L u‖ ^ 2 = (r * ‖u‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hLu_exp, sum_inner]
      have hterm : ∀ i : Fin n,
          inner ℝ (u i • L (eb i)) (∑ j : Fin n, u j • L (eb j)) = (u i) ^ 2 * r ^ 2 := by
        intro i
        rw [inner_sum]
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, hL_eb_norm i]
          ring
        · intro j _ hji
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            hL_eb_orth i j hji.symm]
          ring
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      simp_rw [hterm, ← Finset.sum_mul]
      rw [mul_pow, EuclideanSpace.norm_sq_eq u]
      simp_rw [Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (L u), mul_nonneg hr_pos.le (norm_nonneg u)]
  let Olin : F n ≃ₗ[ℝ] F n :=
    { toFun := fun u => r⁻¹ • L u
      map_add' := fun u v => by rw [map_add, smul_add]
      map_smul' := fun c u => by rw [RingHom.id_apply, map_smul, smul_comm]
      invFun := fun u => L.symm (r • u)
      left_inv := fun u => by
        dsimp only
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, L.symm_apply_apply]
      right_inv := fun u => by
        dsimp only
        rw [L.apply_symm_apply, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul] }
  let O : F n ≃ₗᵢ[ℝ] F n :=
    { Olin with
      norm_map' := fun u => by
        change ‖r⁻¹ • L u‖ = ‖u‖
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hL_norm,
          ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] }
  refine ⟨r, O, hr_pos, fun u => ?_⟩
  change L u = r • (r⁻¹ • L u)
  rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]

/-! ### Section 5: Lifting Euclidean similarities to Mobius transformations -/

def liftMap {n : ℕ} (h : F n → F n) : Sph n → Sph n :=
  fun x =>
    if _ : x = northPole n then northPole n
    else ⟨stereoInv (h (stereo x.1)), stereoInv_mem_sph _⟩

lemma liftMap_north {n : ℕ} (h : F n → F n) : liftMap h (northPole n) = northPole n := by
  simp [liftMap]

lemma liftMap_stereoInv {n : ℕ} (h : F n → F n) (u : F n) :
    (liftMap h ⟨stereoInv u, stereoInv_mem_sph u⟩ : E n) = stereoInv (h u) := by
  have hne : (⟨stereoInv u, stereoInv_mem_sph u⟩ : Sph n) ≠ northPole n :=
    fun heq => stereoInv_ne_north u (congr_arg Subtype.val heq)
  simp [liftMap, hne, stereo_stereoInv]

lemma liftMap_id (n : ℕ) : liftMap (id : F n → F n) = id := by
  funext x
  by_cases hx : x = northPole n
  · subst hx; simp [liftMap]
  · apply Subtype.ext
    have hxN : x.1 ≠ northVec n := fun h => hx (Subtype.ext h)
    simp [liftMap, hx, stereoInv_stereo x.2 hxN]

lemma liftMap_comp {n : ℕ} (h₁ h₂ : F n → F n) :
    liftMap (h₁ ∘ h₂) = liftMap h₁ ∘ liftMap h₂ := by
  funext x
  by_cases hx : x = northPole n
  · subst hx; simp [liftMap]
  · have hne2 : (⟨stereoInv (h₂ (stereo x.1)), stereoInv_mem_sph _⟩ : Sph n) ≠ northPole n :=
      fun heq => stereoInv_ne_north _ (congr_arg Subtype.val heq)
    apply Subtype.ext
    simp [liftMap, hx, hne2, stereo_stereoInv]

lemma inv_mem_sph {n : ℕ} {x c : E n} (hx : x ∈ Sph n) (hc : 1 < ‖c‖) :
    c + ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) • (x - c) ∈ Sph n := by
  have hx1 : ‖x‖ = 1 := norm_eq_one_of_mem_sph hx
  have hne : x ≠ c := by
    rintro rfl; linarith
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr hne
  have hd_pos : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxc)
  have hinner : 2 * inner ℝ c (x - c) = 1 - ‖c‖ ^ 2 - ‖x - c‖ ^ 2 := by
    have hsum : ‖c + (x - c)‖ ^ 2 = 1 := by
      rw [add_sub_cancel, hx1, one_pow]
    rw [norm_add_sq_real] at hsum
    linarith
  let t : ℝ := (‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2
  have hsq : ‖c + t • (x - c)‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hstep : ‖c‖ ^ 2 + 2 * (t * inner ℝ c (x - c)) + t ^ 2 * ‖x - c‖ ^ 2 =
        ‖c‖ ^ 2 + t * (2 * inner ℝ c (x - c)) + t ^ 2 * ‖x - c‖ ^ 2 := by ring
    rw [hstep, hinner]
    dsimp [t]
    field_simp [hd_pos.ne']
    ring
  apply mem_sph_of_norm_eq_one
  nlinarith [norm_nonneg (c + t • (x - c))]

def invSphere {n : ℕ} (c : E n) (hc : 1 < ‖c‖) : Sph n → Sph n :=
  fun x => ⟨c + ((‖c‖ ^ 2 - 1) / ‖x.1 - c‖ ^ 2) • (x.1 - c), inv_mem_sph x.2 hc⟩

lemma invSphere_isMobius {n : ℕ} (c : E n) (hc : 1 < ‖c‖) :
    IsMobius n (invSphere c hc) :=
  Submonoid.subset_closure (Or.inr ⟨c, hc, fun _ => rfl⟩)

lemma liftMap_linIso_isMobius {n : ℕ} (O : F n ≃ₗᵢ[ℝ] F n) :
    IsMobius n (liftMap O) := by
  let Afun : E n →ₗ[ℝ] E n :=
    { toFun := fun x => (x 0) • northVec n + emb n (O (proj n x))
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul, map_add]
        abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, smul_add, smul_smul] }
  let Ainv : E n →ₗ[ℝ] E n :=
    { toFun := fun x => (x 0) • northVec n + emb n (O.symm (proj n x))
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul, map_add]
        abel
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul, smul_add, smul_smul] }
  let A : E n ≃ₗᵢ[ℝ] E n :=
    { toLinearMap := Afun
      invFun := Ainv
      left_inv := fun x => by
        change (Afun x 0) • northVec n + emb n (O.symm (proj n (Afun x))) = x
        have h0 : Afun x 0 = x 0 := by simp [Afun, northVec_apply_zero, emb_apply_zero]
        have hp : proj n (Afun x) = O (proj n x) := by simp [Afun, proj_northVec, proj_emb]
        rw [h0, hp, O.symm_apply_apply]
        exact (eq_zero_smul_add_emb_proj x).symm
      right_inv := fun x => by
        change (Ainv x 0) • northVec n + emb n (O (proj n (Ainv x))) = x
        have h0 : Ainv x 0 = x 0 := by simp [Ainv, northVec_apply_zero, emb_apply_zero]
        have hp : proj n (Ainv x) = O.symm (proj n x) := by simp [Ainv, proj_northVec, proj_emb]
        rw [h0, hp, O.apply_symm_apply]
        exact (eq_zero_smul_add_emb_proj x).symm
      norm_map' := fun x => by
        change ‖Afun x‖ = ‖x‖
        have hsq : ‖Afun x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sq_decomp, norm_sq_decomp x]
          have h0 : Afun x 0 = x 0 := by simp [Afun, northVec_apply_zero, emb_apply_zero]
          have hp : proj n (Afun x) = O (proj n x) := by simp [Afun, proj_northVec, proj_emb]
          rw [h0, hp, O.norm_map]
        nlinarith [norm_nonneg (Afun x), norm_nonneg x] }
  have heq : liftMap O = restrictLinIso A := by
    funext x
    apply Subtype.ext
    by_cases hx : x = northPole n
    · subst hx
      simp [liftMap, restrictLinIso, A, Afun, northPole, northVec_apply_zero, proj_northVec]
    · have hxN : x.1 ≠ northVec n := fun h => hx (Subtype.ext h)
      have hst : stereoInv (stereo x.1) = x.1 := stereoInv_stereo x.2 hxN
      simp only [liftMap, hx, dite_false, restrictLinIso, A, Afun, LinearIsometryEquiv.coe_mk,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      nth_rw 2 [← hst]
      nth_rw 3 [← hst]
      rw [stereoInv_coord_zero, stereoInv_proj, map_smul, map_smul]
      unfold stereoInv
      rw [O.norm_map]
  rw [heq]
  exact restrictLinIso_isMobius A

lemma liftMap_smul_isMobius {n : ℕ} (r : ℝ) (hr : 0 < r) :
    IsMobius n (liftMap (fun u : F n => r • u)) := by
  by_cases hr1 : r = 1
  · subst hr1
    have hfun : (fun u : F n => (1 : ℝ) • u) = id := by funext u; simp
    rw [hfun, liftMap_id]
    exact isMobius_id n
  · let t : ℝ := (1 + r) / (1 - r)
    have h1mr : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have ht2 : t ^ 2 - 1 = 4 * r / (1 - r) ^ 2 := by
      dsimp [t]; field_simp [h1mr]; ring
    have ht2_gt : 1 < t ^ 2 := by
      have hpos : 0 < 4 * r / (1 - r) ^ 2 := by positivity
      linarith
    let c : E n := t • northVec n
    have hc_norm_sq : ‖c‖ ^ 2 = t ^ 2 := by
      rw [norm_smul, norm_northVec, mul_one, Real.norm_eq_abs, sq_abs]
    have hc_gt : 1 < ‖c‖ := by
      nlinarith [norm_nonneg c]
    have hN_ne : northVec n ≠ 0 := by
      intro h; have := norm_northVec n; rw [h, norm_zero] at this; norm_num at this
    let R0 : E n ≃ₗᵢ[ℝ] E n := householder hN_ne
    have hR0_zero : ∀ x : E n, (R0 x) 0 = -x 0 := by
      intro x
      change (x - (2 * inner ℝ x (northVec n) / ‖northVec n‖ ^ 2) • northVec n) 0 = -x 0
      rw [real_inner_comm, inner_decomp, northVec_apply_zero, proj_northVec, inner_zero_left,
        norm_northVec]
      simp [northVec_apply_zero]
      ring
    have hR0_proj : ∀ x : E n, proj n (R0 x) = proj n x := by
      intro x
      change proj n (x - (2 * inner ℝ x (northVec n) / ‖northVec n‖ ^ 2) • northVec n) = proj n x
      simp [map_sub, map_smul, proj_northVec]
    have heq : liftMap (fun u : F n => r • u) = restrictLinIso R0 ∘ invSphere c hc_gt := by
      funext x
      apply Subtype.ext
      by_cases hx : x = northPole n
      · subst hx
        simp only [liftMap_north, Function.comp_apply, restrictLinIso, invSphere]
        symm
        change (R0 (c + ((‖c‖ ^ 2 - 1) / ‖northVec n - c‖ ^ 2) • (northVec n - c))) = northVec n
        have hsub : northVec n - c = (1 - t) • northVec n := by
          dsimp [c]; rw [sub_smul, one_smul]
        have h1mt : 1 - t ≠ 0 := by
          dsimp [t]; field_simp [h1mr]; linarith
        have hnsq : ‖northVec n - c‖ ^ 2 = (1 - t) ^ 2 := by
          rw [hsub, norm_smul, norm_northVec, mul_one, Real.norm_eq_abs, sq_abs]
        have hinvN : c + ((‖c‖ ^ 2 - 1) / ‖northVec n - c‖ ^ 2) • (northVec n - c) = -northVec n := by
          rw [hnsq, hc_norm_sq, hsub, smul_smul]
          dsimp [c]
          rw [← add_smul]
          have hcoef : t + (t ^ 2 - 1) / (1 - t) ^ 2 * (1 - t) = -1 := by
            field_simp [h1mt]; ring
          rw [hcoef, neg_one_smul]
        rw [hinvN, eq_zero_smul_add_emb_proj (R0 (-northVec n)), hR0_zero, hR0_proj]
        simp [northVec_apply_zero, proj_northVec]
      · have hxN : x.1 ≠ northVec n := fun h => hx (Subtype.ext h)
        let u : F n := stereo x.1
        have hxu : x.1 = stereoInv u := (stereoInv_stereo x.2 hxN).symm
        simp only [liftMap, hx, dite_false, Function.comp_apply, restrictLinIso, invSphere]
        change stereoInv (r • u) = R0 (c + ((‖c‖ ^ 2 - 1) / ‖x.1 - c‖ ^ 2) • (x.1 - c))
        rw [hxu]
        let s : ℝ := ‖u‖ ^ 2
        have hs1 : 0 < s + 1 := by positivity
        have hrs1 : 0 < r ^ 2 * s + 1 := by positivity
        have hdist : ‖stereoInv u - c‖ ^ 2 = (4 * r ^ 2 * s + 4) / ((1 - r) ^ 2 * (s + 1)) := by
          rw [norm_sq_decomp]
          have h0 : (stereoInv u - c) 0 = (s - 1) / (s + 1) - t := by
            simp [c, stereoInv_coord_zero, northVec_apply_zero, s]
          have hp : proj n (stereoInv u - c) = (2 / (s + 1)) • u := by
            simp [c, map_sub, map_smul, stereoInv_proj, proj_northVec, s]
          rw [h0, hp, norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) hs1.le), mul_pow]
          change ((s - 1) / (s + 1) - t) ^ 2 + (2 / (s + 1)) ^ 2 * s = _
          dsimp [t]
          field_simp [h1mr, hs1.ne']
          ring
        have hcoef_val : (‖c‖ ^ 2 - 1) / ‖stereoInv u - c‖ ^ 2 = r * (s + 1) / (r ^ 2 * s + 1) := by
          rw [hc_norm_sq, ht2, hdist]
          field_simp [h1mr, hs1.ne', hrs1.ne']
        let y : E n := c + ((‖c‖ ^ 2 - 1) / ‖stereoInv u - c‖ ^ 2) • (stereoInv u - c)
        change stereoInv (r • u) = R0 y
        rw [eq_zero_smul_add_emb_proj (stereoInv (r • u)), eq_zero_smul_add_emb_proj (R0 y)]
        have hnorm_ru : ‖r • u‖ ^ 2 = r ^ 2 * s := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
        have hy0 : (R0 y) 0 = (r ^ 2 * s - 1) / (r ^ 2 * s + 1) := by
          rw [hR0_zero]
          dsimp [y]
          rw [hcoef_val]
          change -(c 0 + r * (s + 1) / (r ^ 2 * s + 1) * (stereoInv u 0 - c 0)) = _
          simp only [c, PiLp.smul_apply, smul_eq_mul, northVec_apply_zero, mul_one,
            stereoInv_coord_zero]
          change -(t + r * (s + 1) / (r ^ 2 * s + 1) * ((s - 1) / (s + 1) - t)) = _
          dsimp [t]
          field_simp [h1mr, hs1.ne', hrs1.ne']
          ring
        have hyp : proj n (R0 y) = (2 / (r ^ 2 * s + 1)) • (r • u) := by
          rw [hR0_proj]
          dsimp [y]
          rw [hcoef_val]
          simp only [map_add, map_sub, map_smul, c, proj_northVec, smul_zero, zero_add, sub_zero,
            stereoInv_proj, smul_smul]
          congr 1
          change r * (s + 1) / (r ^ 2 * s + 1) * (2 / (s + 1)) = 2 / (r ^ 2 * s + 1) * r
          field_simp [hs1.ne', hrs1.ne']
        rw [stereoInv_coord_zero, stereoInv_proj, hnorm_ru, hy0, hyp]
    rw [heq]
    exact isMobius_comp (restrictLinIso_isMobius R0) (invSphere_isMobius c hc_gt)

lemma liftMap_add_isMobius {n : ℕ} (v : F n) :
    IsMobius n (liftMap (fun u : F n => u + v)) := by
  by_cases hv : v = 0
  · subst hv
    have hfun : (fun u : F n => u + (0 : F n)) = id := by funext u; simp
    rw [hfun, liftMap_id]
    exact isMobius_id n
  · have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    let a : F n := (2 / ‖v‖ ^ 2) • v
    have ha_ne : a ≠ 0 := by
      intro h
      rcases smul_eq_zero.mp h with h1 | h2
      · have : 0 < 2 / ‖v‖ ^ 2 := by positivity
        linarith
      · exact hv h2
    have ha2_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha_ne)
    let c : E n := northVec n + emb n a
    have hc_norm_sq : ‖c‖ ^ 2 = 1 + ‖a‖ ^ 2 := by
      rw [norm_sq_decomp]
      simp [c, northVec_apply_zero, emb_apply_zero, map_add, proj_northVec, proj_emb]
    have hc_gt : 1 < ‖c‖ := by
      nlinarith [norm_nonneg c]
    have hemb_ne : emb n a ≠ 0 := fun h => ha_ne ((emb n).injective (by simpa using h))
    let Ra : E n ≃ₗᵢ[ℝ] E n := householder hemb_ne
    have hRa_north : Ra (northVec n) = northVec n := by
      rw [householder_apply, inner_northVec_emb]
      simp
    have hRa_stereoInv : ∀ w : F n, Ra (stereoInv w) = stereoInv (householder ha_ne w) := by
      intro w
      rw [householder_apply, householder_apply]
      have hnorm_eq : ‖w - (2 * inner ℝ w a / ‖a‖ ^ 2) • a‖ = ‖w‖ :=
        householderLin_norm ha_ne w
      have hinn : inner ℝ (stereoInv w) (emb n a) = (2 / (‖w‖ ^ 2 + 1)) * inner ℝ w a := by
        rw [inner_emb_right, stereoInv_proj, inner_smul_left, RCLike.conj_to_real]
      have hn_emb : ‖emb n a‖ = ‖a‖ := (emb n).norm_map a
      rw [hinn, hn_emb]
      unfold stereoInv
      rw [hnorm_eq, map_sub, smul_sub]
      have hterm : ∀ z : F n, (2 * (2 / (‖w‖ ^ 2 + 1) * inner ℝ w a) / ‖a‖ ^ 2) • emb n z =
          (2 / (‖w‖ ^ 2 + 1)) • emb n ((2 * inner ℝ w a / ‖a‖ ^ 2) • z) := fun z => by
        rw [map_smul, smul_smul]
        congr 1
        ring
      rw [hterm a]
      abel
    have hinv_north : invSphere c hc_gt (northPole n) = northPole n := by
      apply Subtype.ext
      change c + ((‖c‖ ^ 2 - 1) / ‖northVec n - c‖ ^ 2) • (northVec n - c) = northVec n
      have hsub : northVec n - c = -emb n a := by dsimp [c]; abel
      have hnsq : ‖northVec n - c‖ ^ 2 = ‖a‖ ^ 2 := by
        rw [hsub, norm_neg, (emb n).norm_map]
      rw [hc_norm_sq, hnsq, hsub]
      have hcoef : (1 + ‖a‖ ^ 2 - 1) / ‖a‖ ^ 2 = 1 := by field_simp [ha2_pos.ne']; ring
      rw [hcoef, one_smul]
      dsimp [c]
      abel
    have hinv_stereo : ∀ w : F n,
        (invSphere c hc_gt ⟨stereoInv w, stereoInv_mem_sph w⟩ : E n) =
          stereoInv (w - (2 * (inner ℝ w a - 1) / ‖a‖ ^ 2) • a) := by
      intro w
      let x : E n := stereoInv w
      let y : E n := c + ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) • (x - c)
      change y = stereoInv (w - (2 * (inner ℝ w a - 1) / ‖a‖ ^ 2) • a)
      have hy_sph : y ∈ Sph n := inv_mem_sph (stereoInv_mem_sph w) hc_gt
      let s : ℝ := ‖w‖ ^ 2
      have hs1 : 0 < s + 1 := by positivity
      have hxc_ne : x - c ≠ 0 := by
        intro h0
        have : ‖x‖ = ‖c‖ := by rw [sub_eq_zero.mp h0]
        rw [norm_eq_one_of_mem_sph (stereoInv_mem_sph w)] at this
        linarith
      have hd_pos : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxc_ne)
      have hdist : (s + 1) * ‖x - c‖ ^ 2 = 4 + ‖a‖ ^ 2 * (s + 1) - 4 * inner ℝ w a := by
        rw [norm_sub_sq_real, norm_eq_one_of_mem_sph (stereoInv_mem_sph w), hc_norm_sq,
          inner_decomp]
        have hc0 : c 0 = 1 := by simp [c, northVec_apply_zero, emb_apply_zero]
        have hcp : proj n c = a := by simp [c, map_add, proj_northVec, proj_emb]
        rw [hc0, hcp, stereoInv_coord_zero, stereoInv_proj, inner_smul_left, RCLike.conj_to_real]
        change (s + 1) * (1 ^ 2 - 2 * ((s - 1) / (s + 1) * 1 + 2 / (s + 1) * inner ℝ w a) +
          (1 + ‖a‖ ^ 2)) = _
        field_simp [hs1.ne']
        ring
      have h1my0 : 1 - y 0 = 2 * ‖a‖ ^ 2 / ((s + 1) * ‖x - c‖ ^ 2) := by
        have hc0 : c 0 = 1 := by simp [c, northVec_apply_zero, emb_apply_zero]
        have hx0 : x 0 = (s - 1) / (s + 1) := stereoInv_coord_zero w
        change 1 - (c 0 + ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) * (x 0 - c 0)) = _
        rw [hc0, hx0, hc_norm_sq]
        field_simp [hs1.ne', hd_pos.ne']
        ring
      have hyN : y ≠ northVec n := by
        intro h
        have h0 : 1 - y 0 = 0 := by rw [h, northVec_apply_zero, sub_self]
        rw [h1my0] at h0
        have hpos : 0 < 2 * ‖a‖ ^ 2 / ((s + 1) * ‖x - c‖ ^ 2) := by positivity
        linarith
      rw [← stereoInv_stereo hy_sph hyN]
      congr 1
      rw [stereo, h1my0]
      have hyp : proj n y = a + (‖a‖ ^ 2 / ‖x - c‖ ^ 2) • ((2 / (s + 1)) • w - a) := by
        dsimp [y]
        rw [hc_norm_sq]
        have hcp : proj n c = a := by simp [c, map_add, proj_northVec, proj_emb]
        have hxp : proj n x = (2 / (s + 1)) • w := stereoInv_proj w
        simp only [map_add, map_sub, map_smul, hcp, hxp, add_sub_cancel_left]
      let α : ℝ := 1 / (2 * ‖a‖ ^ 2 / ((s + 1) * ‖x - c‖ ^ 2))
      let β : ℝ := ‖a‖ ^ 2 / ‖x - c‖ ^ 2
      have hcw : α * (β * (2 / (s + 1))) = 1 := by
        dsimp [α, β]
        field_simp [ha2_pos.ne', hs1.ne', hd_pos.ne']
      have hca : α - α * β = -(2 * (inner ℝ w a - 1) / ‖a‖ ^ 2) := by
        have hsimp : α - α * β = ((s + 1) * ‖x - c‖ ^ 2 - (s + 1) * ‖a‖ ^ 2) / (2 * ‖a‖ ^ 2) := by
          dsimp [α, β]
          field_simp [ha2_pos.ne', hs1.ne', hd_pos.ne']
        rw [hsimp, hdist]
        field_simp [ha2_pos.ne']
        ring
      change α • proj n y = w - (2 * (inner ℝ w a - 1) / ‖a‖ ^ 2) • a
      rw [hyp]
      change α • (a + β • ((2 / (s + 1)) • w - a)) = _
      have hexp : ∀ z : F n, α • (z + β • ((2 / (s + 1)) • w - z)) =
          (α * (β * (2 / (s + 1)))) • w + (α - α * β) • z := fun z => by
        rw [smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, sub_smul]
        simp only [mul_assoc]
        abel
      rw [hexp a, hcw, hca, one_smul, neg_smul, ← sub_eq_add_neg]
    have heq : liftMap (fun u : F n => u + v) = invSphere c hc_gt ∘ restrictLinIso Ra := by
      funext x
      apply Subtype.ext
      by_cases hx : x = northPole n
      · subst hx
        simp only [liftMap_north, Function.comp_apply]
        have h1 : restrictLinIso Ra (northPole n) = northPole n := Subtype.ext hRa_north
        rw [h1, hinv_north]
      · have hxN : x.1 ≠ northVec n := fun h => hx (Subtype.ext h)
        let u : F n := stereo x.1
        have hxu : x.1 = stereoInv u := (stereoInv_stereo x.2 hxN).symm
        simp only [liftMap, hx, dite_false, Function.comp_apply]
        have hRa_eq : restrictLinIso Ra x =
            ⟨stereoInv (householder ha_ne u), stereoInv_mem_sph _⟩ := by
          apply Subtype.ext
          change Ra x.1 = stereoInv (householder ha_ne u)
          rw [hxu, hRa_stereoInv]
        rw [hRa_eq, hinv_stereo]
        congr 1
        let w : F n := householder ha_ne u
        have hw_inn : inner ℝ w a = -inner ℝ u a := by
          dsimp [w]
          rw [householder_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
          field_simp [ha2_pos.ne']
          ring
        have ha_eq_v : (2 / ‖a‖ ^ 2) • a = v := by
          dsimp [a]
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, smul_smul]
          have hcoef : 2 / ((2 / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2) * (2 / ‖v‖ ^ 2) = 1 := by
            field_simp [hv2_pos.ne']
          rw [hcoef, one_smul]
        have hcalc : w - (2 * (inner ℝ w a - 1) / ‖a‖ ^ 2) • a = u + (2 / ‖a‖ ^ 2) • a := by
          rw [hw_inn]
          dsimp [w]
          rw [householder_apply]
          have h1 : 2 * (-inner ℝ u a - 1) / ‖a‖ ^ 2 =
              -(2 * inner ℝ u a / ‖a‖ ^ 2) - 2 / ‖a‖ ^ 2 := by ring
          rw [h1, sub_smul, neg_smul]
          abel
        rw [hcalc, ha_eq_v]
    rw [heq]
    exact isMobius_comp (invSphere_isMobius c hc_gt) (restrictLinIso_isMobius Ra)

lemma isAffLine_add_image {n : ℕ} (w : F n) {L : Set (F n)} (hL : IsAffLine n L) :
    IsAffLine n ((fun u => u + w) '' L) := by
  rcases hL with ⟨P, hdim, rfl⟩
  let φ : F n →ᵃ[ℝ] F n := (AffineEquiv.constVAdd ℝ (F n) w).toAffineMap
  refine ⟨P.map φ, ?_, ?_⟩
  · rw [AffineSubspace.map_direction]
    have hlin : φ.linear = LinearMap.id := rfl
    rw [hlin, Submodule.map_id, hdim]
  · have hcoe := AffineSubspace.coe_map φ P
    rw [hcoe]
    ext y
    simp [φ, add_comm]

lemma isEucCircle_add_image {n : ℕ} (w : F n) {K : Set (F n)} (hK : IsEucCircle n K) :
    IsEucCircle n ((fun u => u + w) '' K) := by
  rcases hK with ⟨Q, a, r, hdim, haQ, hr, rfl⟩
  let φ : F n →ᵃ[ℝ] F n := (AffineEquiv.constVAdd ℝ (F n) w).toAffineMap
  refine ⟨Q.map φ, a + w, r, ?_, ?_, hr, ?_⟩
  · rw [AffineSubspace.map_direction]
    have hlin : φ.linear = LinearMap.id := rfl
    rw [hlin, Submodule.map_id, hdim]
  · exact ⟨a, haQ, by simp [φ, add_comm]⟩
  · ext y
    simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.coe_map,
      Metric.mem_sphere, dist_eq_norm]
    constructor
    · rintro ⟨u, ⟨huQ, hur⟩, rfl⟩
      refine ⟨⟨u, huQ, by simp [φ, add_comm]⟩, ?_⟩
      simpa [add_sub_add_right_eq_sub] using hur
    · rintro ⟨⟨u, huQ, huy⟩, hyr⟩
      have hy_eq : u + w = y := by simpa [φ, add_comm] using huy
      refine ⟨u, ⟨huQ, ?_⟩, hy_eq⟩
      rw [← hy_eq, add_sub_add_right_eq_sub] at hyr
      exact hyr

end

end OMA_mo_117659_R1_H2

theorem OMA.solution : OMA.R_mo_117659_R1.H2 := by
  open OMA.S_mo_117659 OMA_mo_117659_R1_H2 in
  intro n hn f hbij honto
  let ef : Sph n ≃ Sph n := Equiv.ofBijective f hbij
  rcases exists_linIso_map_to_north (ef (northPole n)) with ⟨A, hA⟩
  let eA : Sph n ≃ Sph n :=
    { toFun := restrictLinIso A
      invFun := restrictLinIso A.symm
      left_inv := fun x => Subtype.ext (A.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (A.apply_symm_apply x.1) }
  let e1 : Sph n ≃ Sph n := ef.trans eA
  have he1_north : e1 (northPole n) = northPole n := Subtype.ext hA
  have he1_onto : ∀ C : Set (E n), IsRoundSphere n 2 C →
      IsRoundSphere n 2 {y : E n | ∃ x : Sph n, (x : E n) ∈ C ∧ (e1 x : E n) = y} := by
    intro C hC
    have hD := honto C hC
    have hAD := isRoundSphere_linIso_image A hD
    have heq : A '' {y : E n | ∃ x : Sph n, (x : E n) ∈ C ∧ (f x : E n) = y} =
        {y : E n | ∃ x : Sph n, (x : E n) ∈ C ∧ (e1 x : E n) = y} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨x, hxC, rfl⟩, rfl⟩
        exact ⟨x, hxC, rfl⟩
      · rintro ⟨x, hxC, rfl⟩
        exact ⟨(f x : E n), ⟨x, hxC, rfl⟩, rfl⟩
    rwa [← heq]
  have he1_symm_onto := roundCircle_onto_symm e1 he1_onto
  have he1_symm_north : e1.symm (northPole n) = northPole n := by
    apply e1.injective
    rw [e1.apply_symm_apply, he1_north]
  have he1_ne_north : ∀ u : F n, (e1 ⟨stereoInv u, stereoInv_mem_sph u⟩ : E n) ≠ northVec n := by
    intro u heq
    have h1 : e1 ⟨stereoInv u, stereoInv_mem_sph u⟩ = northPole n := Subtype.ext heq
    have h2 : (⟨stereoInv u, stereoInv_mem_sph u⟩ : Sph n) = northPole n :=
      e1.injective (h1.trans he1_north.symm)
    exact stereoInv_ne_north u (congr_arg Subtype.val h2)
  have he1_symm_ne_north : ∀ u : F n,
      (e1.symm ⟨stereoInv u, stereoInv_mem_sph u⟩ : E n) ≠ northVec n := by
    intro u heq
    have h1 : e1.symm ⟨stereoInv u, stereoInv_mem_sph u⟩ = northPole n := Subtype.ext heq
    have h2 : (⟨stereoInv u, stereoInv_mem_sph u⟩ : Sph n) = northPole n :=
      e1.symm.injective (h1.trans he1_symm_north.symm)
    exact stereoInv_ne_north u (congr_arg Subtype.val h2)
  let g : F n ≃ F n :=
    { toFun := fun u => stereo (e1 ⟨stereoInv u, stereoInv_mem_sph u⟩).1
      invFun := fun u => stereo (e1.symm ⟨stereoInv u, stereoInv_mem_sph u⟩).1
      left_inv := fun u => by
        dsimp only
        have h1 : (⟨stereoInv (stereo (e1 ⟨stereoInv u, stereoInv_mem_sph u⟩).1),
            stereoInv_mem_sph _⟩ : Sph n) = e1 ⟨stereoInv u, stereoInv_mem_sph u⟩ :=
          Subtype.ext (stereoInv_stereo (e1 _).2 (he1_ne_north u))
        rw [h1, e1.symm_apply_apply]
        exact stereo_stereoInv u
      right_inv := fun u => by
        dsimp only
        have h1 : (⟨stereoInv (stereo (e1.symm ⟨stereoInv u, stereoInv_mem_sph u⟩).1),
            stereoInv_mem_sph _⟩ : Sph n) = e1.symm ⟨stereoInv u, stereoInv_mem_sph u⟩ :=
          Subtype.ext (stereoInv_stereo (e1.symm _).2 (he1_symm_ne_north u))
        rw [h1, e1.apply_symm_apply]
        exact stereo_stereoInv u }
  have hg_line : ∀ L : Set (F n), IsAffLine n L → IsAffLine n (g '' L) := by
    intro L hL
    let C : Set (E n) := insert (northVec n) (stereoInv '' L)
    have hC : IsRoundSphere n 2 C := isRoundSphere_of_isAffLine hL
    let C' : Set (E n) := {y : E n | ∃ x : Sph n, (x : E n) ∈ C ∧ (e1 x : E n) = y}
    have hC' : IsRoundSphere n 2 C' := he1_onto C hC
    have hN' : northVec n ∈ C' :=
      ⟨northPole n, Set.mem_insert _ _, congr_arg Subtype.val he1_north⟩
    have hline' := isAffLine_of_isRoundSphere_mem_north hC' hN'
    have heq : g '' L = stereo '' (C' \ {northVec n}) := by
      ext v
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, huL, rfl⟩
        refine ⟨(e1 ⟨stereoInv u, stereoInv_mem_sph u⟩ : E n), ⟨?_, he1_ne_north u⟩, rfl⟩
        exact ⟨⟨stereoInv u, stereoInv_mem_sph u⟩, Set.mem_insert_of_mem _ ⟨u, huL, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨⟨x, hxC, rfl⟩, hyN⟩, rfl⟩
        rcases hxC with hxN | ⟨u, huL, hux⟩
        · exfalso
          have hx_eq : x = northPole n := Subtype.ext hxN
          exact hyN (by rw [hx_eq, he1_north]; rfl)
        · have hx_eq : x = ⟨stereoInv u, stereoInv_mem_sph u⟩ := Subtype.ext hux.symm
          exact ⟨u, huL, by rw [hx_eq]; rfl⟩
    rwa [heq]
  have hgsymm_line : ∀ L : Set (F n), IsAffLine n L → IsAffLine n (g.symm '' L) := by
    intro L hL
    let C : Set (E n) := insert (northVec n) (stereoInv '' L)
    have hC : IsRoundSphere n 2 C := isRoundSphere_of_isAffLine hL
    let C' : Set (E n) := {y : E n | ∃ x : Sph n, (x : E n) ∈ C ∧ (e1.symm x : E n) = y}
    have hC' : IsRoundSphere n 2 C' := he1_symm_onto C hC
    have hN' : northVec n ∈ C' :=
      ⟨northPole n, Set.mem_insert _ _, congr_arg Subtype.val he1_symm_north⟩
    have hline' := isAffLine_of_isRoundSphere_mem_north hC' hN'
    have heq : g.symm '' L = stereo '' (C' \ {northVec n}) := by
      ext v
      simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, huL, rfl⟩
        refine ⟨(e1.symm ⟨stereoInv u, stereoInv_mem_sph u⟩ : E n), ⟨?_, he1_symm_ne_north u⟩, rfl⟩
        exact ⟨⟨stereoInv u, stereoInv_mem_sph u⟩, Set.mem_insert_of_mem _ ⟨u, huL, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨⟨x, hxC, rfl⟩, hyN⟩, rfl⟩
        rcases hxC with hxN | ⟨u, huL, hux⟩
        · exfalso
          have hx_eq : x = northPole n := Subtype.ext hxN
          exact hyN (by rw [hx_eq, he1_symm_north]; rfl)
        · have hx_eq : x = ⟨stereoInv u, stereoInv_mem_sph u⟩ := Subtype.ext hux.symm
          exact ⟨u, huL, by rw [hx_eq]; rfl⟩
    rwa [heq]
  have hg_circ : ∀ K : Set (F n), IsEucCircle n K → IsEucCircle n (g '' K) := by
    intro K hK
    rcases isRoundSphere_of_isEucCircle hK with ⟨hC, _⟩
    let C : Set (E n) := stereoInv '' K
    let C' : Set (E n) := {y : E n | ∃ x : Sph n, (x : E n) ∈ C ∧ (e1 x : E n) = y}
    have hC' : IsRoundSphere n 2 C' := he1_onto C hC
    have hN' : northVec n ∉ C' := by
      rintro ⟨x, ⟨u, _, hux⟩, heq⟩
      have hx_eq : x = ⟨stereoInv u, stereoInv_mem_sph u⟩ := Subtype.ext hux.symm
      rw [hx_eq] at heq
      exact he1_ne_north u heq
    have hcirc' := isEucCircle_of_isRoundSphere_not_mem_north hC' hN'
    have heq : g '' K = stereo '' C' := by
      ext v
      simp only [Set.mem_image]
      constructor
      · rintro ⟨u, huK, rfl⟩
        exact ⟨(e1 ⟨stereoInv u, stereoInv_mem_sph u⟩ : E n),
          ⟨⟨stereoInv u, stereoInv_mem_sph u⟩, ⟨u, huK, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨x, ⟨u, huK, hux⟩, rfl⟩, rfl⟩
        have hx_eq : x = ⟨stereoInv u, stereoInv_mem_sph u⟩ := Subtype.ext hux.symm
        exact ⟨u, huK, by rw [hx_eq]; rfl⟩
    rwa [heq]
  let v : F n := g 0
  let g0 : F n ≃ F n := g.trans (Equiv.addRight (-v))
  have hg0_zero : g0 0 = 0 := by simp [g0, v]
  have hg0_line : ∀ L : Set (F n), IsAffLine n L → IsAffLine n (g0 '' L) := by
    intro L hL
    have : g0 '' L = (fun u => u + (-v)) '' (g '' L) := by
      rw [← Set.image_comp]; rfl
    rw [this]
    exact isAffLine_add_image (-v) (hg_line L hL)
  have hg0_symm_line : ∀ L : Set (F n), IsAffLine n L → IsAffLine n (g0.symm '' L) := by
    intro L hL
    have : g0.symm '' L = g.symm '' ((fun u => u + v) '' L) := by
      rw [← Set.image_comp]
      congr 1
      funext u
      change g.symm (u - (-v)) = g.symm (u + v)
      rw [sub_neg_eq_add]
    rw [this]
    exact hgsymm_line _ (isAffLine_add_image v hL)
  have hg0_circ : ∀ K : Set (F n), IsEucCircle n K → IsEucCircle n (g0 '' K) := by
    intro K hK
    have : g0 '' K = (fun u => u + (-v)) '' (g '' K) := by
      rw [← Set.image_comp]; rfl
    rw [this]
    exact isEucCircle_add_image (-v) (hg_circ K hK)
  rcases line_and_circle_preserving_is_similarity hn g0 hg0_zero hg0_line hg0_symm_line hg0_circ
    with ⟨r, O, hr, hg0_eq⟩
  have hg_eq : ∀ u : F n, g u = r • O u + v := by
    intro u
    have h1 := hg0_eq u
    change g u + (-v) = r • O u at h1
    calc g u = (g u + (-v)) + v := by abel
      _ = r • O u + v := by rw [h1]
  have he1_eq_lift : (e1 : Sph n → Sph n) = liftMap g := by
    funext x
    by_cases hx : x = northPole n
    · subst hx; rw [he1_north, liftMap_north]
    · apply Subtype.ext
      have hxN : x.1 ≠ northVec n := fun h => hx (Subtype.ext h)
      have hx_eq : x = ⟨stereoInv (stereo x.1), stereoInv_mem_sph _⟩ :=
        Subtype.ext (stereoInv_stereo x.2 hxN).symm
      simp only [liftMap, hx, dite_false]
      have hg_val : g (stereo x.1) = stereo (e1 x).1 := by
        change stereo (e1 ⟨stereoInv (stereo x.1), stereoInv_mem_sph _⟩).1 = stereo (e1 x).1
        rw [← hx_eq]
      rw [hg_val]
      have he1xN : (e1 x : E n) ≠ northVec n := by
        rw [hx_eq]; exact he1_ne_north (stereo x.1)
      exact (stereoInv_stereo (e1 x).2 he1xN).symm
  have hg_comp : (g : F n → F n) = (fun u => u + v) ∘ (fun u => r • u) ∘ (O : F n → F n) := by
    funext u
    exact hg_eq u
  have he1_mob : IsMobius n (e1 : Sph n → Sph n) := by
    rw [he1_eq_lift, hg_comp, liftMap_comp, liftMap_comp]
    exact isMobius_comp (liftMap_add_isMobius v)
      (isMobius_comp (liftMap_smul_isMobius r hr) (liftMap_linIso_isMobius O))
  have hf_eq : f = restrictLinIso A.symm ∘ (e1 : Sph n → Sph n) := by
    funext x
    apply Subtype.ext
    change (f x : E n) = A.symm (A (f x : E n))
    exact (A.symm_apply_apply (f x : E n)).symm
  rw [hf_eq]
  exact isMobius_comp (restrictLinIso_isMobius A.symm) he1_mob
