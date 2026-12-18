import OMAStatements.S_mo_95848

noncomputable section

namespace MappingPath

open scoped unitInterval

universe u v

variable {A : Type v} {B : Type u} [TopologicalSpace A] [TopologicalSpace B]

def clip : C(ℝ, I) := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

lemma clip_val (t : I) : clip t = t := Set.projIcc_val zero_le_one t

lemma clip_zero : clip 0 = 0 := clip_val 0

lemma clip_one : clip 1 = 1 := clip_val 1

variable (g : C(A, C(I, B))) (H : C(A × I, B)) (h : ∀ a, g a 1 = H (a, 0))

/-- Append the portion of the homotopy up to time s and rescale to unit time. -/
def append (h : ∀ a, g a 1 = H (a, 0)) : C(A × I, C(I, B)) :=
  ContinuousMap.curry
    { toFun := fun z =>
        if (z.2 : ℝ) * (1 + (z.1.2 : ℝ)) ≤ 1 then
          g z.1.1 (clip ((z.2 : ℝ) * (1 + (z.1.2 : ℝ))))
        else H (z.1.1, clip ((z.2 : ℝ) * (1 + (z.1.2 : ℝ)) - 1))
      continuous_toFun := by
        refine continuous_if_le (by fun_prop) continuous_const
          (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
        intro z hz
        rw [hz, sub_self, clip_zero, clip_one, h] }

include h

lemma append_start (a : A) (s : I) : append g H h (a, s) 0 = g a 0 := by
  simp [append, clip_zero]

lemma append_initial (a : A) : append g H h (a, 0) = g a := by
  ext t
  simp [append, t.2.2, clip_val]

lemma append_end (a : A) (s : I) : append g H h (a, s) 1 = H (a, s) := by
  by_cases hs : s = 0
  · rw [hs, append_initial, h]
  have hpos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (fun he => hs (Subtype.ext he.symm))
  have hgt : ¬ 1 + (s : ℝ) ≤ 1 := not_le.mpr (lt_add_of_pos_right 1 hpos)
  simp [append, hgt, clip_val]

end MappingPath

end

noncomputable section

namespace MappingPath

open AlgebraicTopology CategoryTheory
open scoped unitInterval

universe u v

variable {X B : TopCat.{u}} (f : X ⟶ B)

def total : TopCat.{u} := TopCat.of {z : X × C(I, B) // z.2 0 = f z.1}

def forgetPoint : C(total f, C(I, B)) :=
  ⟨fun z => z.val.2, continuous_subtype_val.snd⟩

def forgetPath : total f ⟶ X :=
  TopCat.ofHom ⟨fun z => z.val.1, continuous_subtype_val.fst⟩

def endpoint : total f ⟶ B :=
  TopCat.ofHom ⟨fun z => forgetPoint f z 1, (forgetPoint f).continuous.eval continuous_const⟩

/-- Lift a homotopy with an arbitrary parameter space. -/
theorem lift {A : Type v} [TopologicalSpace A] (g : C(A, total f)) (H : C(A × I, B))
    (h : ∀ a, endpoint f (g a) = H (a, 0)) :
    ∃ L : C(A × I, total f), (∀ a, L (a, 0) = g a) ∧ ∀ z, endpoint f (L z) = H z := by
  let P := (forgetPoint f).comp g
  have he : ∀ a, P a 1 = H (a, 0) := h
  let L : C(A × I, total f) :=
    { toFun := fun z => ⟨((g z.1).val.1, append P H he z), by
        rw [append_start]
        exact (g z.1).property⟩
      continuous_toFun := by
        exact (((continuous_subtype_val.comp (g.continuous.comp continuous_fst)).fst).prodMk
          (append P H he).continuous).subtype_mk _ }
  refine ⟨L, ?_, fun z => append_end P H he z.1 z.2⟩
  intro a
  apply Subtype.ext
  exact Prod.ext rfl (append_initial P H he a)

/-- The paths themselves give the homotopy over the original map. -/
def evaluation : TopCat.Homotopy (forgetPath f ≫ f) (endpoint f) where
  toFun z := forgetPoint f z.2 z.1
  continuous_toFun := ((forgetPoint f).continuous.comp continuous_snd).eval continuous_fst
  map_zero_left z := z.property
  map_one_left _ := rfl

abbrev homology (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  (singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj (ModuleCat.of ℚ (ULift.{u} ℚ))

theorem surjective_of_endpoint (n : ℕ)
    (h : Function.Surjective ((homology n).map (endpoint f))) :
    Function.Surjective ((homology n).map f) := by
  have he : (homology n).map (forgetPath f ≫ f) = (homology n).map (endpoint f) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat.{u} ℚ) (evaluation f) (ModuleCat.of ℚ (ULift.{u} ℚ)) n
  rw [← he, Functor.map_comp] at h
  intro y
  obtain ⟨z, hz⟩ := h y
  exact ⟨(homology n).map (forgetPath f) z, hz⟩

end MappingPath

end

noncomputable section

namespace MappingPath

open CategoryTheory

universe u

/-- The degree-three fragment of the naturality square for the Wang sequence.
The two equations are the components of the Mayer-Vietoris kernel condition. -/
structure TorusData {X B : TopCat.{u}} (f : X ⟶ B) where
  M : TopCat.{u}
  D : TopCat.{u}
  r : M ⟶ D
  phi : M ⟶ M
  seam : (homology 3).obj X → (homology 2).obj M
  interior : (homology 3).obj X → (homology 2).obj M
  base : (homology 3).obj B → (homology 2).obj D
  north : ∀ z, interior z + (homology 2).map phi (seam z) = 0
  south : ∀ z, interior z + seam z = 0
  natural : ∀ z, base ((homology 3).map f z) = (homology 2).map r (seam z)
  onto : Function.Surjective base

/-- A nontrivial shear detected by evaluating a class on the second homology. -/
structure Shear {M D : TopCat.{u}} (r : M ⟶ D) (phi : M ⟶ M) where
  x : (homology 2).obj M → ℚ
  degree : (homology 2).obj D → ℚ
  k : ℚ
  ne : k ≠ 0
  twist : ∀ a, x ((homology 2).map phi a) = x a + k * degree ((homology 2).map r a)
  detects : ∃ b, degree b ≠ 0

variable {X B : TopCat.{u}} {f : X ⟶ B}

theorem TorusData.invariant (W : TorusData f) (z : (homology 3).obj X) :
    (homology 2).map W.phi (W.seam z) = W.seam z :=
  add_left_cancel ((W.north z).trans (W.south z).symm)

theorem TorusData.obstruction (W : TorusData f) (S : Shear W.r W.phi) :
    ¬ Function.Surjective ((homology 3).map f) := by
  intro h
  obtain ⟨b, hb⟩ := S.detects
  obtain ⟨a, rfl⟩ := W.onto b
  obtain ⟨z, rfl⟩ := h a
  rw [W.natural] at hb
  have htwist := S.twist (W.seam z)
  rw [W.invariant] at htwist
  exact (mul_ne_zero S.ne hb) (add_left_cancel (htwist.symm.trans (add_zero _).symm))

end MappingPath

end

noncomputable section

namespace MappingPath

open OMA.S_mo_95848 CategoryTheory

universe u

def Claim : Prop :=
  ∀ (E B : TopCat.{u}) (p : E ⟶ B), IsSerreFibration p →
    (∀ b : B, SimplyConnectedSpace ↥{z : E | p z = b} ∧
      HasCompactCWType ↥{z : E | p z = b}) →
    Function.Surjective ((homology 3).map p)

variable {X B : TopCat.{u}} (f : X ⟶ B)

theorem serre : IsSerreFibration (endpoint f) := by
  intro n g H h
  exact lift f g H h

/-- A common model for the homotopy fibres suffices. -/
theorem refute (K : TopCat.{u}) [CompactSpace K] [T2Space K] [SimplyConnectedSpace K]
    (cells : Nonempty (Topology.CWComplex (Set.univ : Set K)))
    (fibres : ∀ b : B, Nonempty (ContinuousMap.HomotopyEquiv
      ↥{z : total f | endpoint f z = b} K))
    (bad : ¬ Function.Surjective ((homology 3).map f)) :
    ¬ Claim.{u} := by
  intro h
  apply bad
  apply surjective_of_endpoint
  apply h (total f) B (endpoint f) (serre f)
  intro b
  obtain ⟨e⟩ := fibres b
  exact ⟨e.simplyConnectedSpace, K, inferInstance, inferInstance, cells, ⟨e⟩⟩

theorem refute_of_shear (K : TopCat.{u}) [CompactSpace K] [T2Space K] [SimplyConnectedSpace K]
    (cells : Nonempty (Topology.CWComplex (Set.univ : Set K)))
    (fibres : ∀ b : B, Nonempty (ContinuousMap.HomotopyEquiv
      ↥{z : total f | endpoint f z = b} K))
    (W : TorusData f) (S : Shear W.r W.phi) :
    ¬ Claim.{u} :=
  refute f K cells fibres (W.obstruction S)

end MappingPath

end

noncomputable section

namespace Clutch

open scoped unitInterval
open Topology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)

abbrev Fiber := (G ⧸ T) × G

/-- Conjugating a point of the abelian subgroup by a representative of the coset. -/
def axis (comm : ∀ a b : T, (a : G) * b = (b : G) * a) :
    C((G ⧸ T) × T, G) where
  toFun p := p.1.out * (p.2 : G) * p.1.out⁻¹
  continuous_toFun := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    have e : (fun p : G × T => (QuotientGroup.mk p.1 : G ⧸ T).out * (p.2 : G) *
        (QuotientGroup.mk p.1 : G ⧸ T).out⁻¹) = fun p => p.1 * (p.2 : G) * p.1⁻¹ := by
      funext p
      obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul T p.1
      rw [ht, mul_assoc p.1 (t : G), comm]
      group
    exact (congrArg Continuous e).mpr (by fun_prop)

include comm

lemma axis_mk (q : G) (z : T) :
    axis T comm (QuotientGroup.mk q, z) = q * (z : G) * q⁻¹ := by
  change (QuotientGroup.mk q : G ⧸ T).out * (z : G) *
    (QuotientGroup.mk q : G ⧸ T).out⁻¹ = _
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul T q
  rw [ht, mul_assoc q (t : G), comm]
  group

lemma equivariant (g : G) (x : G ⧸ T) (z : T) :
    axis T comm (g • x, z) = g * axis T comm (x, z) * g⁻¹ := by
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, axis_mk, axis_mk]
  group

lemma fixes (x : G ⧸ T) (z : T) (k : ℕ) :
    axis T comm (x, z) ^ k • x = x := by
  induction k with
  | zero => rw [pow_zero, one_smul]
  | succ k ih =>
    rw [pow_succ', mul_smul, ih]
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
    rw [axis_mk, MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]
    exact QuotientGroup.mk_mul_of_mem q z.property

lemma hopf_lift (q g : G) (z : T) (k : ℕ) :
    g * axis T comm (QuotientGroup.mk q, z) ^ k * q = g * q * (z : G) ^ k := by
  rw [axis_mk, conj_pow]
  group

omit comm in
def north : Fiber T ≃ₜ Fiber T where
  toFun p := (p.2 • p.1, p.2)
  invFun p := (p.2⁻¹ • p.1, p.2)
  left_inv p := Prod.ext (inv_smul_smul p.2 p.1) rfl
  right_inv p := Prod.ext (smul_inv_smul p.2 p.1) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def transition (comm : ∀ a b : T, (a : G) * b = (b : G) * a) (k : ℕ) (z : T) :
    Fiber T ≃ₜ Fiber T where
  toFun p := (p.1, p.2 * axis T comm (p.1,z) ^ k)
  invFun p := (p.1, p.2 * (axis T comm (p.1,z) ^ k)⁻¹)
  left_inv p := Prod.ext rfl (mul_inv_cancel_right _ _)
  right_inv p := Prod.ext rfl (inv_mul_cancel_right _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A nullhomotopy of the commutator precomposed with an inverse power. -/
structure Filling (G : Type u) [Group G] [TopologicalSpace G] (k : ℕ) where
  Cmap : C(I × G × G, G)
  center : ∀ a h, Cmap (0, a, h) = 1
  boundary : ∀ a h, Cmap (1, a, h) = (a ^ k)⁻¹ * h * a ^ k * h⁻¹

variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable {k : ℕ} (H : Filling G k)

/-- The southern formula in polar coordinates. -/
def cap : C(I × T × Fiber T, Fiber T) where
  toFun p := (p.2.2.2 • p.2.2.1,
    p.2.2.2 * H.Cmap (p.1, axis T comm (p.2.2.1, p.2.1), p.2.2.2))
  continuous_toFun := by fun_prop

lemma cap_zero (z : T) (p : Fiber T) : cap T comm H (0,z,p) = north T p := by
  refine Prod.ext rfl ?_
  exact (congrArg (p.2 * ·) (H.center _ _)).trans (mul_one _)

lemma cap_glue (z : T) (p : Fiber T) :
    cap T comm H (1,z,transition T comm k z p) = transition T comm k z (north T p) := by
  rcases p with ⟨x,g⟩
  let a := axis T comm (x,z)
  let h := g * a ^ k
  have hx : h • x = g • x := by
    rw [show h = g * axis T comm (x,z) ^ k from rfl, mul_smul, fixes]
  apply Prod.ext hx
  change h * H.Cmap (1,a,h) = g * axis T comm (g • x,z) ^ k
  rw [H.boundary, ← hx, equivariant, conj_pow]
  change h * ((a ^ k)⁻¹ * h * a ^ k * h⁻¹) = g * (h * a ^ k * h⁻¹)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, show h * (a ^ k)⁻¹ = g from
    mul_inv_cancel_right g (a ^ k)]
  simp only [mul_assoc]

def localMap (s : I) (z : T) : C(Fiber T, Fiber T) :=
  ⟨fun p => cap T comm H (s,z,p), by fun_prop⟩

def deform (s : I) (z : T) :
    ContinuousMap.Homotopy (north T).toHomotopyEquiv.toFun (localMap T comm H s z) where
  toFun p := cap T comm H (p.1 * s,z,p.2)
  continuous_toFun := (cap T comm H).continuous.comp <| Continuous.prodMk (Continuous.subtype_mk (continuous_fst.subtype_val.mul continuous_const) _) (continuous_const.prodMk continuous_snd)
  map_zero_left p := by rw [zero_mul]; exact cap_zero T comm H z p
  map_one_left p := by rw [one_mul]; rfl

def capEquiv (s : I) (z : T) : ContinuousMap.HomotopyEquiv (Fiber T) (Fiber T) where
  toFun := localMap T comm H s z
  invFun := (north T).toHomotopyEquiv.invFun
  left_inv := ((ContinuousMap.Homotopic.refl (north T).toHomotopyEquiv.invFun).comp
    ⟨(deform T comm H s z).symm⟩).trans (north T).toHomotopyEquiv.left_inv
  right_inv := (ContinuousMap.Homotopic.comp ⟨(deform T comm H s z).symm⟩
    (.refl (north T).toHomotopyEquiv.invFun)).trans (north T).toHomotopyEquiv.right_inv

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)

/-- The orbit space of polar coordinates on a sphere. -/
inductive Poles : I × T → I × T → Prop
  | south (z w : T) : Poles (0,z) (0,w)
  | north (z w : T) : Poles (1,z) (1,w)

/-- Polar coordinates trivialize the bundle off the north pole.
The coordinate at the north pole is read in the northern trivialization. -/
inductive Glue (comm : ∀ a b : T, (a : G) * b = (b : G) * a) (k : ℕ) :
    I × T × Fiber T → I × T × Fiber T → Prop
  | south (z w : T) (p : Fiber T) : Glue comm k (0,z,p) (0,w,p)
  | north (z w : T) (p : Fiber T) :
      Glue comm k (1,z,transition T comm k z p) (1,w,transition T comm k w p)

abbrev Base := Quot (Poles T)
abbrev Bundle (comm : ∀ a b : T, (a : G) * b = (b : G) * a) (k : ℕ) := Quot (Glue T comm k)

variable (k : ℕ)

def project : C(Bundle T comm k, Base T) where
  toFun := Quot.map (fun p => (p.1,p.2.1)) (by
    intro a b h
    cases h with
    | south z w _ => exact Poles.south z w
    | north z w _ => exact Poles.north z w)
  continuous_toFun := continuous_quot_map _ (by fun_prop)

def orbit : C(Bundle T comm k, G ⧸ T) where
  toFun := Quot.lift (fun p => p.2.2.1) (by
    intro a b h
    cases h <;> rfl)
  continuous_toFun := continuous_quot_lift _ (by fun_prop)

variable {k} (H : Filling G k)

/-- The fibrewise map on the total space. -/
def phi : C(Bundle T comm k, Bundle T comm k) where
  toFun := Quot.map (fun p => (p.1,p.2.1,cap T comm H p)) (by
    intro a b h
    cases h with
    | south z w p =>
      dsimp only
      rw [cap_zero, cap_zero]
      exact Glue.south z w (north T p)
    | north z w p =>
      dsimp only
      rw [cap_glue, cap_glue]
      exact Glue.north z w (north T p))
  continuous_toFun := continuous_quot_map _ (by fun_prop)

lemma project_phi (m : Bundle T comm k) :
    project T comm k (phi T comm H m) = project T comm k m := by
  induction m using Quot.inductionOn
  rfl

lemma orbit_phi (s : I) (z : T) (p : Fiber T) :
    orbit T comm k (phi T comm H (Quot.mk _ (s,z,p))) = p.2 • p.1 := rfl

end Clutch

end

noncomputable section

namespace Clutch

open CategoryTheory
open scoped unitInterval

universe u

inductive Ends : I → I → Prop
  | seam : Ends 1 0

abbrev Loop := Quot Ends

variable {M D : Type u} [TopologicalSpace M] [TopologicalSpace D]

inductive Seam (A : C(M,M)) : M × I → M × I → Prop
  | glue (m : M) : Seam A (m,1) (A m,0)

abbrev Torus (A : C(M,M)) := Quot (Seam A)

/-- Projection of a mapping torus over a fixed base. -/
def torusMap (r : C(M,D)) (A : C(M,M)) (hr : ∀ m, r (A m) = r m) :
    C(Torus A, Loop × D) where
  toFun := Quot.lift (fun p => (Quot.mk Ends p.2, r p.1)) (by
    intro a b h
    cases h with
    | glue m => exact Prod.ext (Quot.sound Ends.seam) (hr m).symm)
  continuous_toFun := continuous_quot_lift _
    ((continuous_quot_mk.comp continuous_snd).prodMk (r.continuous.comp continuous_fst))

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable {k : ℕ} (H : Filling G k)

def candidate : TopCat.of (Torus (phi T comm H)) ⟶ TopCat.of (Loop × Base T) :=
  TopCat.ofHom (torusMap (project T comm k) (phi T comm H) (project_phi T comm H))

lemma candidate_apply (m : Bundle T comm k) (s : I) :
    candidate T comm H (Quot.mk _ (m,s)) = (Quot.mk Ends s, project T comm k m) := rfl

end Clutch

end

noncomputable section

namespace Clutch

open scoped Quaternion RealInnerProductSpace

universe u

abbrev Spin := ULift.{u} ↥(Metric.sphere (0 : ℍ) 1)
abbrev Phase := ↥(Metric.sphere (0 : ℂ) 1)

lemma complex_norm (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def',
    Complex.norm_def, Complex.normSq_apply]
  simp [sq]

def embed : Phase →* Spin.{u} where
  toFun z := ULift.up ⟨((z : ℂ) : ℍ), by
    rw [mem_sphere_zero_iff_norm, complex_norm]
    exact mem_sphere_zero_iff_norm.mp z.property⟩
  map_one' := congrArg ULift.up (Subtype.ext Quaternion.coeComplex_one)
  map_mul' z w := congrArg ULift.up (Subtype.ext (Quaternion.coeComplex_mul z w))

def phases : Subgroup Spin.{u} := embed.range

lemma phase_comm (a b : phases.{u}) : (a : Spin) * b = (b : Spin) * a := by
  obtain ⟨z,hz⟩ := a.property
  obtain ⟨w,hw⟩ := b.property
  rw [← hz, ← hw, ← map_mul, ← map_mul, mul_comm]

lemma continuous_embed : Continuous (embed.{u} : Phase → Spin.{u}) := by
  have h : Continuous (fun z : ℂ => (z : ℍ)) :=
    Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional
  exact continuous_uliftUp.comp ((h.comp continuous_subtype_val).subtype_mk _)

lemma phases_closed : IsClosed (phases.{u} : Set Spin.{u}) :=
  (isCompact_range continuous_embed).isClosed

lemma fiber_compact : CompactSpace (Fiber phases.{u}) := by infer_instance

lemma fiber_hausdorff : T2Space (Fiber phases.{u}) := by
  let : IsClosed (phases.{u} : Set Spin.{u}) := phases_closed
  have : T2Space (Spin.{u} ⧸ phases.{u}) := QuotientGroup.instT2Space
  infer_instance

end Clutch

end

noncomputable section

namespace Clutch

open MappingPath CategoryTheory

universe u

variable {k : ℕ} (H : Filling Spin.{u} k)

abbrev space := TopCat.of (Torus (phi phases phase_comm H))
abbrev target := TopCat.of (Loop × Base phases.{u})
abbrev model := TopCat.of (Fiber phases.{u})
abbrev stage (k : ℕ) := TopCat.of (Bundle phases.{u} phase_comm k)
abbrev sphereBase := TopCat.of (Base phases.{u})

def f : space H ⟶ target.{u} := candidate phases phase_comm H

def r (k : ℕ) : stage.{u} k ⟶ sphereBase.{u} :=
  TopCat.ofHom (project phases phase_comm k)

def monodromy : stage.{u} k ⟶ stage.{u} k :=
  TopCat.ofHom (phi phases phase_comm H)

theorem candidate_serre : OMA.S_mo_95848.IsSerreFibration (endpoint (f H)) := serre (f H)

/-- Boundary maps needed for the two-arc cover of the mapping torus. -/
structure Boundaries where
  seam : (homology 3).obj (space H) → (homology 2).obj (stage.{u} k)
  interior : (homology 3).obj (space H) → (homology 2).obj (stage.{u} k)
  base : (homology 3).obj target.{u} → (homology 2).obj sphereBase.{u}
  north : ∀ z, interior z + (homology 2).map (monodromy H) (seam z) = 0
  south : ∀ z, interior z + seam z = 0
  natural : ∀ z, base ((homology 3).map (f H) z) = (homology 2).map (r k) (seam z)
  onto : Function.Surjective base

def wang (W : Boundaries H) : TorusData (f H) :=
  ⟨stage k, sphereBase, r k, monodromy H, W.seam, W.interior, W.base,
    W.north, W.south, W.natural, W.onto⟩

theorem reduction (W : Boundaries H) (S : Shear (r k) (monodromy H))
    (sc : SimplyConnectedSpace model.{u})
    (cells : Nonempty (Topology.CWComplex (Set.univ : Set model.{u})))
    (fibres : ∀ b : target.{u}, Nonempty (ContinuousMap.HomotopyEquiv
      ↥{z : total (f H) | endpoint (f H) z = b} model.{u})) :
    ¬ Claim.{u} := by
  have : CompactSpace model.{u} := fiber_compact
  have : T2Space model.{u} := fiber_hausdorff
  exact refute_of_shear (f H) model cells fibres (wang H W) S

end Clutch

end

noncomputable section

namespace Clutch

open scoped Quaternion RealInnerProductSpace
open Submodule Metric

universe u

abbrev Imaginary := (ℝ ∙ (1 : ℍ))ᗮ
abbrev Directions := ↥(sphere (0 : Imaginary) 1)

lemma imaginary_iff (x : ℍ) : x ∈ Imaginary ↔ x.re = 0 := by
  rw [mem_orthogonal_singleton_iff_inner_left, Quaternion.inner_def, star_one, mul_one]

def raw : Spin.{u} →* ℍ where
  toFun x := x.down.val
  map_one' := rfl
  map_mul' _ _ := rfl

lemma raw_norm (g : Spin.{u}) : ‖raw g‖ = 1 :=
  mem_sphere_zero_iff_norm.mp g.down.property

lemma raw_injective : Function.Injective raw.{u} :=
  fun _ _ h => ULift.ext _ _ (Subtype.ext h)

def pole : phases.{u} :=
  ⟨embed ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩, ⟨_, rfl⟩⟩

def qi : ℍ := ⟨0,1,0,0⟩

def qj : ℍ := ⟨0,0,1,0⟩

lemma qi_sq : qi * qi = -1 := by
  ext
  · rw [Quaternion.re_mul]; norm_num [qi]
  · rw [Quaternion.imI_mul]; norm_num [qi]
  · rw [Quaternion.imJ_mul]; norm_num [qi]
  · rw [Quaternion.imK_mul]; norm_num [qi]

lemma raw_pole : raw (pole.val : Spin.{u}) = qi := rfl

lemma central_iff (g : Spin.{u}) : raw g * qi = qi * raw g ↔ g ∈ phases := by
  constructor
  · intro h
    have hj := congrArg (fun q : ℍ => q.imK) h
    have hk := congrArg (fun q : ℍ => q.imJ) h
    rw [Quaternion.imK_mul, Quaternion.imK_mul] at hj
    rw [Quaternion.imJ_mul, Quaternion.imJ_mul] at hk
    simp [qi] at hj hk
    let z : ℂ := ⟨(raw g).re, (raw g).imI⟩
    have hz : (z : ℍ) = raw g := by
      ext <;> simp [z] <;> linarith
    have hn : ‖z‖ = 1 := by rw [← complex_norm, hz, raw_norm]
    exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr hn⟩, raw_injective hz⟩
  · intro h
    exact congrArg raw (phase_comm ⟨g,h⟩ pole)

def hopfValue : C(Spin.{u} ⧸ phases, Spin.{u}) :=
  ⟨fun x => axis phases phase_comm (x,pole),
    (axis phases phase_comm).continuous.comp (continuous_id.prodMk continuous_const)⟩

lemma hopf_mk (g : Spin.{u}) :
    hopfValue (QuotientGroup.mk g) = g * pole.val * g⁻¹ :=
  axis_mk phases phase_comm g pole

lemma hopf_re (x : Spin.{u} ⧸ phases) : (raw (hopfValue x)).re = 0 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  have hr (a b : ℍ) : (a*b).re = (b*a).re := by
    simp only [Quaternion.re_mul]
    ring
  rw [hopf_mk, map_mul, hr, ← map_mul, inv_mul_cancel_left, raw_pole]
  rfl

def hopf : C(Spin.{u} ⧸ phases, Directions) where
  toFun x := ⟨⟨raw (hopfValue x), (imaginary_iff _).mpr (hopf_re x)⟩,
    mem_sphere_zero_iff_norm.mpr (raw_norm _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (continuous_uliftDown.comp hopfValue.continuous)

lemma hopf_injective : Function.Injective hopf.{u} := by
  intro x y h
  have e : hopfValue x = hopfValue y :=
    raw_injective (congrArg (fun z : Directions => z.val.val) h)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  rw [hopf_mk, hopf_mk] at e
  apply QuotientGroup.eq.mpr
  apply (central_iff _).mp
  have he := congrArg (fun q => a⁻¹ * q * b) e
  simp only [← mul_assoc, inv_mul_cancel, one_mul] at he
  rw [← raw_pole, ← map_mul, ← map_mul]
  apply congrArg raw
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using he.symm

lemma hopf_surjective : Function.Surjective hopf.{u} := by
  intro x
  let v : ℍ := x.val.val
  have hv : v.re = 0 := (imaginary_iff v).mp x.val.property
  have hn : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hs : v * v = -1 := by
    have e := Quaternion.sq_eq_neg_normSq.mpr hv
    simpa [pow_two, Quaternion.normSq_eq_norm_mul_self, hn] using e
  obtain ⟨w, hw, he⟩ : ∃ w : ℍ, w ≠ 0 ∧ w * qi = v * w := by
    by_cases h : v + qi = 0
    · rw [eq_neg_of_add_eq_zero_left h]
      refine ⟨qj, ?_, ?_⟩
      · intro hz
        have := congrArg (fun q : ℍ => q.imJ) hz
        norm_num [qj] at this
      · rw [neg_mul]
        ext
        · rw [Quaternion.re_neg, Quaternion.re_mul, Quaternion.re_mul]; norm_num [qi,qj]
        · rw [Quaternion.imI_neg, Quaternion.imI_mul, Quaternion.imI_mul]; norm_num [qi,qj]
        · rw [Quaternion.imJ_neg, Quaternion.imJ_mul, Quaternion.imJ_mul]; norm_num [qi,qj]
        · rw [Quaternion.imK_neg, Quaternion.imK_mul, Quaternion.imK_mul]; norm_num [qi,qj]
    · exact ⟨v + qi, h, by rw [add_mul, mul_add, hs, qi_sq, add_comm]⟩
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let g : Spin.{u} := ULift.up ⟨_, mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨QuotientGroup.mk g, Subtype.ext (Subtype.ext ?_)⟩
  change raw (hopfValue (QuotientGroup.mk g)) = v
  have eg : raw g * qi = v * raw g := by
    change (‖w‖⁻¹ • w) * qi = v * (‖w‖⁻¹ • w)
    rw [smul_mul_assoc, he, mul_smul_comm]
  rw [hopf_mk, map_mul, map_mul, raw_pole, eg, mul_assoc, ← map_mul, mul_inv_cancel,
    map_one, mul_one]

def hopfHomeo : (Spin.{u} ⧸ phases) ≃ₜ Directions :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective hopf ⟨hopf_injective, hopf_surjective⟩) hopf.continuous

end Clutch

end

noncomputable section

namespace Clutch

open Set
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X]

lemma homotopic_in {U : Set X} (hu : IsSimplyConnected U)
    {x y : X} (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    p.Homotopic q := by
  let := hu.simplyConnectedSpace
  have hx : x ∈ U := by simpa using hp 0
  have hy : y ∈ U := by simpa using hp 1
  let lift (r : Path x y) (hr : ∀ t, r t ∈ U) : Path (⟨x,hx⟩ : U) ⟨y,hy⟩ :=
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  exact (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨Subtype.val, continuous_subtype_val⟩

lemma transport_along {o : X} (s : ∀ x, Path o x)
    (U : Bool → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (step : ∀ i {x y} (p : Path x y), (∀ t, p t ∈ U i) →
      ((s x).trans p).Homotopic (s y))
    {x y : X} (p : Path x y) : ((s x).trans p).Homotopic (s y) := by
  obtain ⟨t, h0, hm, ⟨n, hn⟩, hs⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun i => p ⁻¹' U i)
      (fun i => (ho i).preimage p.continuous) (fun z _ => mem_iUnion.mpr (hc (p z)))
  have aux (m : ℕ) :
      ((s (p 0)).trans (p.subpath 0 (t m))).Homotopic (s (p (t m))) := by
    induction m with
    | zero =>
      rw [h0, Path.subpath_self]
      exact Path.Homotopic.trans_refl _
    | succ m ih =>
      obtain ⟨i, hi⟩ := hs m
      have hseg : ∀ r, p.subpath (t m) (t (m+1)) r ∈ U i := by
        apply range_subset_iff.mp
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ m))]
        exact image_subset_iff.mpr hi
      exact ((Path.Homotopic.refl _).hcomp
        ⟨(Path.Homotopy.subpathTransSubpath p 0 (t m) (t (m+1))).symm⟩).trans
          ((Path.Homotopic.trans_assoc _ _ _).symm.trans
            ((ih.hcomp (.refl _)).trans (step i _ hseg)))
  have last := aux n
  rw [hn n le_rfl, Path.subpath_zero_one] at last
  have cast_step {a b : X} (ha : a = x) (hb : b = y)
      (h : ((s a).trans (p.cast ha hb)).Homotopic (s b)) :
      ((s x).trans p).Homotopic (s y) := by
    subst a b
    exact h
  exact cast_step p.source p.target last

theorem simply_connected_cover {A B : Set X} (ha : IsOpen A) (hb : IsOpen B)
    (hc : A ∪ B = univ) (sa : IsSimplyConnected A) (sb : IsSimplyConnected B)
    (hab : IsPathConnected (A ∩ B)) : SimplyConnectedSpace X := by
  classical
  obtain ⟨o, hoa, hob⟩ := hab.nonempty
  let U : Bool → Set X := fun i => if i then B else A
  have cover (x : X) : x ∈ A ∨ x ∈ B := by
    change x ∈ A ∪ B
    rw [hc]
    trivial
  have spokes (x : X) : ∃ p : Path o x, ∀ i, x ∈ U i → ∀ t, p t ∈ U i := by
    by_cases hx : x ∈ A
    · by_cases hy : x ∈ B
      · obtain ⟨p,hp⟩ := hab.joinedIn o ⟨hoa,hob⟩ x ⟨hx,hy⟩
        exact ⟨p, fun i _ t => by cases i; exact (hp t).1; exact (hp t).2⟩
      · obtain ⟨p,hp⟩ := sa.isPathConnected.joinedIn o hoa x hx
        exact ⟨p, fun i h => by cases i; exact hp; exact (hy h).elim⟩
    · obtain ⟨p,hp⟩ := sb.isPathConnected.joinedIn o hob x ((cover x).resolve_left hx)
      exact ⟨p, fun i h => by cases i; exact (hx h).elim; exact hp⟩
  choose s hs using spokes
  have step (i : Bool) {x y : X} (p : Path x y) (hp : ∀ t, p t ∈ U i) :
      ((s x).trans p).Homotopic (s y) := by
    have hx : x ∈ U i := by simpa using hp 0
    have hy : y ∈ U i := by simpa using hp 1
    refine homotopic_in (U := U i) (by cases i; exact sa; exact sb) _ _ ?_ (hs y i hy)
    apply range_subset_iff.mp
    rw [Path.trans_range]
    exact union_subset (range_subset_iff.mpr (hs x i hx)) (range_subset_iff.mpr hp)
  have allpaths {x y : X} (p : Path x y) : ((s x).trans p).Homotopic (s y) :=
    transport_along s U (by intro i; cases i; exact ha; exact hb)
      (fun z => (cover z).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)) step p
  refine simply_connected_iff_paths_homotopic'.mpr
    ⟨⟨⟨o⟩, fun x y => ⟨(s x).symm.trans (s y)⟩⟩, ?_⟩
  intro x y p q
  have cancel (r : Path x y) : r.Homotopic ((s x).symm.trans (s y)) :=
    (Path.Homotopic.refl_trans r).symm.trans
      (((Path.Homotopic.symm_trans _).symm.hcomp (.refl r)).trans
        ((Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp (allpaths r))))
  exact (cancel p).trans (cancel q).symm

theorem simply_connected_product {Y : Type*} [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  exact ⟨Path.Homotopic.prodHomotopy
    (SimplyConnectedSpace.paths_homotopic (p.map continuous_fst) (q.map continuous_fst)).some
    (SimplyConnectedSpace.paths_homotopic (p.map continuous_snd) (q.map continuous_snd)).some⟩

end Clutch

end

noncomputable section

namespace Clutch

open Set Metric Topology

universe u

abbrev Cube (n : ℕ) := Fin n → ℝ

structure Tiles (X : Type u) [TopologicalSpace X] (ι : Type) where
  dim : ι → ℕ
  label : X → ι
  disk : ∀ i, PartialEquiv (Cube (dim i)) X
  source : ∀ i, (disk i).source = ball 0 1
  target : ∀ i, (disk i).target = {x | label x = i}
  cont : ∀ i, Continuous (disk i)
  back : ∀ i, ContinuousOn (disk i).symm (disk i).target
  edge : ∀ i x, x ∉ ball 0 1 → dim (label (disk i x)) < dim i

namespace Tiles

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {ι κ : Type}
    (T : Tiles X ι) (V : Tiles Y κ)

lemma index_eq (i : ι) (x : Cube (T.dim i)) (hx : x ∈ ball 0 1) :
    T.label (T.disk i x) = i := by
  have h := (T.disk i).map_source (show x ∈ (T.disk i).source by rwa [T.source])
  rwa [T.target] at h

lemma weak (i : ι) (x : Cube (T.dim i)) :
    T.dim (T.label (T.disk i x)) ≤ T.dim i := by
  by_cases h : x ∈ ball 0 1
  · rw [T.index_eq i x h]
  · exact (T.edge i x h).le

def split (m n : ℕ) : Cube (m+n) ≃ᵢ Cube m × Cube n := (Fin.appendIsometry m n).symm

lemma in_split (m n : ℕ) (p : Cube (m+n)) : p ∈ ball 0 1 ↔
    split m n p ∈ ball 0 1 ×ˢ ball 0 1 := by
  rw [ball_prod_same, mem_ball, mem_ball, ← show split m n 0 = (0,0) from rfl,
    IsometryEquiv.dist_eq]

def pairDisk (i : ι) (j : κ) : PartialEquiv (Cube (T.dim i + V.dim j)) (X × Y) :=
  let e := split (T.dim i) (V.dim j)
  let d := (T.disk i).prod (V.disk j)
  { toFun := fun p => d (e p)
    invFun := fun z => e.symm (d.symm z)
    source := e ⁻¹' d.source
    target := d.target
    map_source' := fun _ hp => d.map_source hp
    map_target' := by
      intro z hz
      rw [mem_preimage, e.apply_symm_apply]
      exact d.map_target hz
    left_inv' := fun p hp => by rw [d.left_inv hp, e.symm_apply_apply]
    right_inv' := fun z hz => by rw [e.apply_symm_apply, d.right_inv hz] }

def pair : Tiles (X × Y) (ι × κ) where
  dim p := T.dim p.1 + V.dim p.2
  label z := (T.label z.1, V.label z.2)
  disk p := T.pairDisk V p.1 p.2
  source := by
    rintro ⟨i,j⟩
    change split _ _ ⁻¹' ((T.disk i).source ×ˢ (V.disk j).source) = _
    rw [T.source, V.source]
    exact Set.ext fun p => (in_split _ _ p).symm
  target := by
    rintro ⟨i,j⟩
    change (T.disk i).target ×ˢ (V.disk j).target = _
    rw [T.target, V.target]
    exact Set.ext fun z => Prod.mk.injEq _ _ _ _ |>.symm.to_iff
  cont p := ((T.cont p.1).prodMap (V.cont p.2)).comp (split _ _).continuous
  back p := (split _ _).symm.continuous.comp_continuousOn
    ((T.back p.1).prodMap (V.back p.2))
  edge := by
    rintro ⟨i,j⟩ x hx
    let p := split (T.dim i) (V.dim j) x
    change T.dim (T.label (T.disk i p.1)) + V.dim (V.label (V.disk j p.2)) < _
    by_cases h : p.1 ∈ ball 0 1
    · exact Nat.add_lt_add_of_le_of_lt (T.weak _ _)
        (V.edge j p.2 fun h' => hx ((in_split _ _ x).mpr ⟨h,h'⟩))
    · exact Nat.add_lt_add_of_lt_of_le (T.edge _ _ h) (V.weak _ _)

abbrev Cell (n : ℕ) := ULift.{u} {i : ι // T.dim i = n}

def chart (n : ℕ) (i : T.Cell n) : PartialEquiv (Cube n) X :=
  i.down.property ▸ T.disk i.down.val

lemma covers (x : X) : ∃ i : T.Cell (T.dim (T.label x)),
    x ∈ T.chart _ i '' closedBall 0 1 := by
  let j := T.label x
  have h : x ∈ (T.disk j).target := by rw [T.target]; exact rfl
  have h' := (T.disk j).map_target h
  rw [T.source] at h'
  exact ⟨ULift.up ⟨j,rfl⟩, _, ball_subset_closedBall h', (T.disk j).right_inv h⟩

abbrev cells [T2Space X] [Finite ι] : CWComplex (univ : Set X) := by
  apply CWComplex.mkFinite univ T.Cell T.chart
  · obtain ⟨b,hb⟩ := (Set.finite_range T.dim).bddAbove
    exact (Filter.eventually_gt_atTop b).mono fun n hn =>
      ⟨fun i => hn.not_ge (hb ⟨i.down.val,i.down.property⟩)⟩
  · intro n
    infer_instance
  · rintro _ ⟨⟨i,rfl⟩⟩
    exact T.source i
  · rintro _ ⟨⟨i,rfl⟩⟩
    exact (T.cont i).continuousOn
  · rintro _ ⟨⟨i,rfl⟩⟩
    exact T.back i
  · rintro ⟨_,⟨⟨i,rfl⟩⟩⟩ _ ⟨_,⟨⟨j,rfl⟩⟩⟩ _ h
    apply disjoint_left.mpr
    rintro x ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
    change T.disk j z = T.disk i y at he
    have eq := T.index_eq j z hz
    rw [he, T.index_eq i y hy] at eq
    subst j
    exact h rfl
  · rintro _ ⟨⟨i,rfl⟩⟩ x hx
    have lt := T.edge i x (fun h => (mem_ball.mp h).ne (mem_sphere.mp hx))
    exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨lt, mem_iUnion.mpr (T.covers _)⟩⟩
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_, mem_iUnion.mpr (T.covers x)⟩

end Tiles

end Clutch

end

noncomputable section

namespace Clutch

open Set Metric Topology OnePoint

open scoped Classical in
def collapse {E : Type*} (s : Set E) (x : E) : OnePoint s :=
  if h : x ∈ s then ↑(⟨x,h⟩ : s) else ∞

lemma collapse_preimage {E : Type*} {s : Set E} {U : Set (OnePoint s)} (h : ∞ ∉ U) :
    collapse s ⁻¹' U = Subtype.val '' (((↑) : s → OnePoint s) ⁻¹' U) := by
  ext x
  by_cases hx : x ∈ s
  · simp only [mem_preimage, collapse, dif_pos hx, mem_image]
    exact ⟨fun hu => ⟨⟨x,hx⟩,hu,rfl⟩, by rintro ⟨⟨_,_⟩,hu,rfl⟩; exact hu⟩
  · simp only [mem_preimage, collapse, dif_neg hx, mem_image]
    exact ⟨fun hu => (h hu).elim, by rintro ⟨⟨_,hy⟩,_,rfl⟩; exact (hx hy).elim⟩

lemma collapse_continuous {E : Type*} [TopologicalSpace E] [T2Space E]
    {s : Set E} (hs : IsOpen s) : Continuous (collapse s) := by
  rw [continuous_def]
  intro U hU
  by_cases h : ∞ ∈ U
  · rw [← isClosed_compl_iff, ← preimage_compl, collapse_preimage (notMem_compl_iff.mpr h),
      preimage_compl]
    exact (((OnePoint.isOpen_def.mp hU).1 h).image continuous_subtype_val).isClosed
  · rw [collapse_preimage h]
    exact hs.isOpenMap_subtype_val _ ((OnePoint.isOpen_def.mp hU).2)

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

abbrev OpenCube (n : ℕ) := ↥(ball (0 : Cube n) 1)

def cubeChart (e : OnePoint (OpenCube n) ≃ₜ X) : PartialEquiv (Cube n) X where
  toFun x := e (collapse (ball 0 1) x)
  invFun y := (e.symm y).elim 0 Subtype.val
  source := ball 0 1
  target := {e ∞}ᶜ
  map_source' x hx := by
    simp [collapse, hx]
  map_target' y hy := by
    obtain ⟨x,rfl⟩ := e.surjective y
    cases x with
    | infty => exact (hy rfl).elim
    | coe x => rw [e.symm_apply_apply]; exact x.property
  left_inv' x hx := by rw [e.symm_apply_apply, collapse, dif_pos hx]; rfl
  right_inv' y hy := by
    obtain ⟨x,rfl⟩ := e.surjective y
    cases x with
    | infty => exact (hy rfl).elim
    | coe x =>
      rw [e.symm_apply_apply]
      change e (collapse _ x.val) = e x
      rw [collapse, dif_pos x.property]

lemma cubeChart_back (e : OnePoint (OpenCube n) ≃ₜ X) :
    ContinuousOn (cubeChart e).symm (cubeChart e).target := by
  have h : ContinuousOn (fun z : OnePoint (OpenCube n) => z.elim (0 : Cube n) Subtype.val)
      ({∞}ᶜ : Set (OnePoint (OpenCube n))) := by
    rw [OnePoint.compl_infty, ← image_univ,
      OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuousOn_image_iff]
    exact continuous_subtype_val.continuousOn
  refine h.comp e.symm.continuous.continuousOn ?_
  intro x hx he
  exact hx (e.symm_apply_eq.mp he)

def zeroChart (x : X) : PartialEquiv (Cube 0) X where
  toFun _ := x
  invFun _ := 0
  source := ball 0 1
  target := {x}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self one_pos
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ h := Eq.symm h

open scoped Classical in
def sphereTiles (hn : 0 < n) (f : OnePoint (Cube n) ≃ₜ X) : Tiles X Bool :=
  let e := Homeomorph.unitBall.symm.onePointCongr.trans f
  { dim := fun i => if i then n else 0
    label := fun x => if x = e ∞ then false else true
    disk := fun i => match i with
      | false => zeroChart (e ∞)
      | true => cubeChart e
    source := by intro i; cases i <;> rfl
    target := by
      intro i
      cases i
      · change {e ∞} = _
        ext x
        by_cases h : x = e ∞ <;> simp [h]
      · change {e ∞}ᶜ = _
        ext x
        by_cases h : x = e ∞ <;> simp [h]
    cont := by
      intro i
      cases i
      · exact continuous_const
      · exact e.continuous.comp (collapse_continuous isOpen_ball)
    back := by
      intro i
      cases i
      · exact continuousOn_const
      · exact cubeChart_back e
    edge := by
      intro i
      cases i
      · intro x hx
        have h : (x : Cube 0) = 0 := funext fun i => Fin.elim0 i
        exact (hx (by rw [h]; exact mem_ball_self one_pos)).elim
      · intro x hx
        have h : cubeChart e x = e ∞ :=
          congrArg e (show collapse (ball 0 1) x = ∞ by rw [collapse, dif_neg hx])
        change (if (if cubeChart e x = e ∞ then false else true) then n else 0) < n
        simpa only [h, if_true, Bool.false_eq_true, if_false] using hn }

end Clutch

end

noncomputable section

namespace Clutch

open Set Metric Topology OnePoint Module Submodule

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

lemma finite_part (e : OnePoint (Cube n) ≃ₜ X) :
    range (fun v : Cube n => e v) = {e ∞}ᶜ := by
  ext x
  obtain ⟨z,rfl⟩ := e.surjective x
  cases z with
  | infty => simp
  | coe v => exact iff_of_true ⟨v,rfl⟩ (fun h => OnePoint.coe_ne_infty v (e.injective h))

lemma chart_sc (e : OnePoint (Cube n) ≃ₜ X) :
    IsSimplyConnected ({e ∞}ᶜ : Set X) := by
  have h : IsEmbedding (fun v : Cube n => e v) :=
    e.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  rw [← finite_part, ← image_univ, h.isSimplyConnected_image]
  exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace

lemma chart_overlap (hn : 1 < n) (e : OnePoint (Cube n) ≃ₜ X) (x : X) (hx : x ≠ e ∞) :
    IsPathConnected ({e ∞}ᶜ ∩ {x}ᶜ : Set X) := by
  obtain ⟨v,rfl⟩ : ∃ v : Cube n, e v = x := by
    change x ∈ range (fun v : Cube n => e v)
    rwa [finite_part]
  have rank : 1 < Module.rank ℝ (Cube n) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Cube] using hn)
  have h : (fun w : Cube n => e w) '' {v}ᶜ = {e ∞}ᶜ ∩ {e v}ᶜ := by
    rw [← finite_part]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w,rfl⟩, fun he => hw (OnePoint.coe_injective (e.injective he))⟩
    · rintro ⟨⟨w,rfl⟩,hw⟩
      exact ⟨w, fun he => hw (congrArg (fun a : Cube n => e a) he), rfl⟩
  rw [← h]
  exact (isPathConnected_compl_singleton_of_one_lt_rank rank v).image
    (e.continuous.comp OnePoint.continuous_coe)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def sphere_chart (hd : finrank ℝ E = n + 1) (v : sphere (0 : E) 1) :
    OnePoint (Cube n) ≃ₜ sphere (0 : E) 1 := by
  have : Fact (finrank ℝ E = n + 1) := ⟨hd⟩
  have hv := mem_sphere_zero_iff_norm.mp v.property
  have heq : finrank ℝ (Cube n) = finrank ℝ (ℝ ∙ (v : E))ᗮ := by
    rw [finrank_orthogonal_span_singleton (n := n) (ne_zero_of_mem_sphere one_ne_zero v)]
    simp [Cube]
  let a : Cube n ≃ₜ (ℝ ∙ (v : E))ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq heq).some
  exact a.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv)

omit [FiniteDimensional ℝ E] in
lemma sphere_sc (hn : 1 < n) (e : OnePoint (Cube n) ≃ₜ sphere (0 : E) 1) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  let g : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  have h : e ∞ ≠ (e.trans g) ∞ := ne_neg_of_mem_unit_sphere ℝ (e ∞)
  refine simply_connected_cover isClosed_singleton.isOpen_compl
    isClosed_singleton.isOpen_compl ?_ (chart_sc e) (chart_sc (e.trans g))
    (chart_overlap hn e _ h.symm)
  exact eq_univ_of_forall fun x => by
    by_cases hx : x = e ∞
    · exact Or.inr (fun he => h (hx.symm.trans he))
    · exact Or.inl hx

end Clutch

end

noncomputable section

namespace Clutch

open scoped Quaternion
open Metric Module Submodule Topology

universe u

lemma dim_imaginary : finrank ℝ Imaginary = 3 := by
  have : Fact (finrank ℝ ℍ = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  exact finrank_orthogonal_span_singleton (𝕜 := ℝ) (one_ne_zero : (1 : ℍ) ≠ 0)

def chartTwo : OnePoint (Cube 2) ≃ₜ Directions :=
  sphere_chart dim_imaginary (hopf.{0} (QuotientGroup.mk 1))

def chartThree : OnePoint (Cube 3) ≃ₜ sphere (0 : ℍ) 1 :=
  sphere_chart Quaternion.finrank_eq_four 1

def chartOrbit : OnePoint (Cube 2) ≃ₜ (Spin.{u} ⧸ phases) :=
  chartTwo.trans hopfHomeo.symm

def chartSpin : OnePoint (Cube 3) ≃ₜ Spin.{u} :=
  chartThree.trans Homeomorph.ulift.symm

theorem orbit_sc : SimplyConnectedSpace (Spin.{u} ⧸ phases) := by
  have : SimplyConnectedSpace Directions := sphere_sc (by decide) chartTwo
  exact hopfHomeo.toHomotopyEquiv.simplyConnectedSpace

theorem spin_sc : SimplyConnectedSpace Spin.{u} := by
  have : SimplyConnectedSpace (sphere (0 : ℍ) 1) := sphere_sc (by decide) chartThree
  exact Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace

theorem model_sc : SimplyConnectedSpace model.{u} := by
  have := orbit_sc.{u}
  have := spin_sc.{u}
  exact simply_connected_product (X := Spin.{u} ⧸ phases) (Y := Spin.{u})

def modelTiles : Tiles (Fiber phases.{u}) (Bool × Bool) :=
  (sphereTiles (by decide) chartOrbit).pair (sphereTiles (by decide) chartSpin)

theorem model_cells : Nonempty (CWComplex (Set.univ : Set model.{u})) := by
  have : T2Space (Fiber phases.{u}) := fiber_hausdorff
  exact ⟨modelTiles.cells⟩

theorem model_cw_type : OMA.S_mo_95848.HasCompactCWType model.{u} :=
  ⟨model.{u}, fiber_compact, fiber_hausdorff, model_cells, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩

open MappingPath

theorem reduction_topology {k : ℕ} (H : Filling Spin.{u} k) (W : Boundaries H)
    (S : Shear (r k) (monodromy H))
    (fibres : ∀ b : target.{u}, Nonempty (ContinuousMap.HomotopyEquiv
      ↥{z : total (f H) | endpoint (f H) z = b} model.{u})) :
    ¬ Claim.{u} :=
  reduction H W S model_sc model_cells fibres

end Clutch

end

noncomputable section

namespace Clutch

open Set Topology
open scoped unitInterval

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a) (k : ℕ)

def latitude : C(Base T, I) where
  toFun := Quot.lift Prod.fst (by intro a b h; cases h <;> rfl)
  continuous_toFun := continuous_quot_lift _ continuous_fst

def excluded (i : Bool) : I := if i then 0 else 1

def patch (i : Bool) : Set (Base T) := {b | latitude T b ≠ excluded i}

lemma open_patch (i : Bool) : IsOpen (patch T i) :=
  isOpen_ne_fun (latitude T).continuous continuous_const

lemma cover_patch (b : Base T) : ∃ i, b ∈ patch T i := by
  by_cases h : latitude T b = 0
  · exact ⟨false, fun he => zero_ne_one (h.symm.trans he)⟩
  · exact ⟨true,h⟩

variable [IsTopologicalGroup G]

def frame (i : Bool) (z : T) : Fiber T ≃ₜ Fiber T :=
  if i then transition T comm k z else Homeomorph.refl _

lemma frame_cont (i : Bool) :
    Continuous (fun p : T × Fiber T => frame T comm k i p.1 p.2) := by
  cases i
  · exact continuous_snd
  · change Continuous (fun p : T × Fiber T =>
      (p.2.1, p.2.2 * axis T comm (p.2.1,p.1) ^ k))
    exact continuous_snd.fst.prodMk (continuous_snd.snd.mul
      (((axis T comm).continuous.comp (continuous_snd.fst.prodMk continuous_fst)).pow _))

lemma unframe_cont (i : Bool) :
    Continuous (fun p : T × Fiber T => (frame T comm k i p.1).symm p.2) := by
  cases i
  · exact continuous_snd
  · change Continuous (fun p : T × Fiber T =>
      (p.2.1, p.2.2 * (axis T comm (p.2.1,p.1) ^ k)⁻¹))
    exact continuous_snd.fst.prodMk (continuous_snd.snd.mul
      (((axis T comm).continuous.comp (continuous_snd.fst.prodMk continuous_fst)).pow _).inv)

open scoped Classical in
def unpackAt (i : Bool) : Bundle T comm k → Fiber T :=
  Quot.lift (fun p => if p.1 = excluded i then (QuotientGroup.mk 1, 1)
    else (frame T comm k i p.2.1).symm p.2.2) (by
      intro a b h
      cases h with
      | south z w p => cases i <;> simp [excluded, frame]
      | north z w p => cases i <;> simp [excluded, frame])

lemma unpack_mk (i : Bool) (s : I) (z : T) (p : Fiber T) (hs : s ≠ excluded i) :
    unpackAt T comm k i (Quot.mk _ (s,z,p)) = (frame T comm k i z).symm p := by
  simp [unpackAt, hs]

lemma unpack_cont (i : Bool) : ContinuousOn (unpackAt T comm k i)
    (project T comm k ⁻¹' patch T i) := by
  rw [isQuotientMap_quot_mk.continuousOn_isOpen_iff
    ((open_patch T i).preimage (project T comm k).continuous)]
  exact ((unframe_cont T comm k i).comp continuous_snd).continuousOn.congr
    fun p hp => unpack_mk T comm k i p.1 p.2.1 p.2.2 hp

def attach (i : Bool) : C((I × T) × Fiber T, Bundle T comm k) where
  toFun p := Quot.mk _ (p.1.1,p.1.2,frame T comm k i p.1.2 p.2)
  continuous_toFun := continuous_quot_mk.comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
      ((frame_cont T comm k i).comp (continuous_fst.snd.prodMk continuous_snd))))

open scoped Classical in
def packAt (i : Bool) : Base T → C(Fiber T, Bundle T comm k) :=
  Quot.lift (fun p => if p.1 = excluded i then (attach T comm k i).curry (0,1)
    else (attach T comm k i).curry p) (by
      intro a b h
      cases h with
      | south z w =>
        cases i
        · simp only [excluded, Bool.false_eq_true, if_false, zero_ne_one]
          exact ContinuousMap.ext fun p => Quot.sound (Glue.south z w p)
        · simp [excluded]
      | north z w =>
        cases i
        · simp [excluded]
        · simp only [excluded, if_true, one_ne_zero, if_false]
          exact ContinuousMap.ext fun p => Quot.sound (Glue.north z w p))

lemma pack_mk (i : Bool) (s : I) (z : T) (hs : s ≠ excluded i) :
    packAt T comm k i (Quot.mk _ (s,z)) = (attach T comm k i).curry (s,z) := by
  simp [packAt, hs]

lemma pack_cont (i : Bool) : ContinuousOn (packAt T comm k i) (patch T i) := by
  rw [isQuotientMap_quot_mk.continuousOn_isOpen_iff (open_patch T i)]
  exact (attach T comm k i).curry.continuous.continuousOn.congr
    fun p hp => pack_mk T comm k i p.1 p.2 hp

lemma project_pack (i : Bool) (b : Base T) (hb : b ∈ patch T i) (p : Fiber T) :
    project T comm k (packAt T comm k i b p) = b := by
  induction b using Quot.inductionOn with
  | _ x => rw [pack_mk T comm k i x.1 x.2 hb]; rfl

lemma unpack_pack (i : Bool) (b : Base T) (hb : b ∈ patch T i) (p : Fiber T) :
    unpackAt T comm k i (packAt T comm k i b p) = p := by
  induction b using Quot.inductionOn with
  | _ x =>
    rw [pack_mk T comm k i x.1 x.2 hb]
    exact (unpack_mk T comm k i x.1 x.2 _ hb).trans ((frame T comm k i x.2).symm_apply_apply p)

lemma pack_unpack (i : Bool) (m : Bundle T comm k) (hm : project T comm k m ∈ patch T i) :
    packAt T comm k i (project T comm k m) (unpackAt T comm k i m) = m := by
  induction m using Quot.inductionOn with
  | _ x =>
    rcases x with ⟨s,z,p⟩
    change packAt T comm k i (Quot.mk _ (s,z)) _ = _
    rw [pack_mk T comm k i s z hm, unpack_mk T comm k i s z p hm]
    exact congrArg (fun q => Quot.mk _ (s,z,q)) ((frame T comm k i z).apply_symm_apply p)

end Clutch

end

noncomputable section

namespace Clutch

open Set Topology ContinuousMap
open scoped unitInterval

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable (k : ℕ)

abbrev StageFibre (comm : ∀ a b : T, (a : G) * b = (b : G) * a) (k : ℕ) (b : Base T) :=
  ↥(project T comm k ⁻¹' ({b} : Set (Base T)))

variable [LocallyCompactSpace (Fiber T)]

def polarChart (i : Bool) :
    _root_.Bundle.Trivialization (Fiber T) (project T comm k) where
  baseSet := patch T i
  source := project T comm k ⁻¹' patch T i
  target := patch T i ×ˢ univ
  toFun m := (project T comm k m, unpackAt T comm k i m)
  invFun y := packAt T comm k i y.1 y.2
  map_source' _ hm := ⟨hm,trivial⟩
  map_target' y hy := by
    rw [mem_preimage, project_pack T comm k i _ hy.1]
    exact hy.1
  left_inv' m hm := pack_unpack T comm k i m hm
  right_inv' y hy := Prod.ext (project_pack T comm k i _ hy.1 _) (unpack_pack T comm k i _ hy.1 _)
  open_source := (open_patch T i).preimage (project T comm k).continuous
  open_target := (open_patch T i).prod isOpen_univ
  continuousOn_toFun := (project T comm k).continuous.continuousOn.prodMk (unpack_cont T comm k i)
  continuousOn_invFun :=
    ((pack_cont T comm k i).comp continuous_fst.continuousOn
      (fun _ hy => hy.1)).eval continuous_snd.continuousOn
  open_baseSet := open_patch T i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

def stageFibreHomeo (b : Base T) : StageFibre T comm k b ≃ₜ Fiber T :=
  (polarChart T comm k (cover_patch T b).choose).preimageSingletonHomeomorph
    (cover_patch T b).choose_spec

def fibreParam (s : I) (z : T) :
    Fiber T ≃ₜ StageFibre T comm k (Quot.mk _ (s,z)) :=
  let i := (cover_patch T (Quot.mk _ (s,z))).choose
  (frame T comm k i z).symm.trans (stageFibreHomeo T comm k _).symm

lemma fibreParam_apply (s : I) (z : T) (p : Fiber T) :
    (fibreParam T comm k s z p).val = Quot.mk _ (s,z,p) := by
  let i := (cover_patch T (Quot.mk _ (s,z))).choose
  have hs : s ≠ excluded i := (cover_patch T (Quot.mk _ (s,z))).choose_spec
  change packAt T comm k i (Quot.mk _ (s,z)) ((frame T comm k i z).symm p) = _
  rw [pack_mk T comm k i s z hs]
  exact congrArg (fun q => Quot.mk _ (s,z,q)) ((frame T comm k i z).apply_symm_apply p)

variable {k} (H : Filling G k)

def fibreAction (b : Base T) : C(StageFibre T comm k b, StageFibre T comm k b) where
  toFun m := ⟨phi T comm H m.val, (project_phi T comm H m.val).trans m.property⟩
  continuous_toFun := ((phi T comm H).continuous.comp continuous_subtype_val).subtype_mk _

theorem fibreAction_equiv (b : Base T) :
    ∃ e : StageFibre T comm k b ≃ₕ StageFibre T comm k b,
      e.toFun = fibreAction T comm H b := by
  induction b using Quot.inductionOn with
  | _ x =>
    rcases x with ⟨s,z⟩
    let a := fibreParam T comm k s z
    refine ⟨(a.symm.toHomotopyEquiv.trans (capEquiv T comm H s z)).trans a.toHomotopyEquiv, ?_⟩
    apply ContinuousMap.ext
    intro m
    obtain ⟨p,rfl⟩ := a.surjective m
    apply Subtype.ext
    change (a (localMap T comm H s z (a.symm (a p)))).val = phi T comm H (a p).val
    rw [a.symm_apply_apply, show ∀ q, (a q).val = Quot.mk _ (s,z,q) from
      fibreParam_apply T comm k s z, show (a p).val = Quot.mk _ (s,z,p) from
      fibreParam_apply T comm k s z p]
    rfl

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open MappingPath

abbrev Period := AddCircle (1 : ℝ)

def loopTo : C(Loop, Period) where
  toFun := Quot.lift (fun t : I => ((t : ℝ) : Period)) (by
    intro x y h
    cases h
    exact (AddCircle.coe_period 1).trans (AddCircle.coe_zero 1).symm)
  continuous_toFun := continuous_quot_lift _
    ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)

def toLoop : C(Period, Loop) where
  toFun := AddCircle.liftIco 1 0 (fun t : ℝ => Quot.mk Ends (clip t))
  continuous_toFun := AddCircle.liftIco_zero_continuous (by
    rw [clip_zero, clip_one]
    exact (Quot.sound Ends.seam).symm) (continuous_quot_mk.comp clip.continuous).continuousOn

lemma toLoop_value (s : I) : toLoop ((s : ℝ) : Period) = Quot.mk Ends s := by
  by_cases h : s = 1
  · subst s
    change toLoop ((1 : ℝ) : Period) = _
    rw [AddCircle.coe_period, ← AddCircle.coe_zero]
    change AddCircle.liftIco 1 0 (fun t => Quot.mk Ends (clip t)) _ = _
    rw [AddCircle.liftIco_zero_coe_apply (Set.left_mem_Ico.mpr zero_lt_one), clip_zero]
    exact (Quot.sound Ends.seam).symm
  · have hs : (s : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨s.property.1, s.property.2.lt_of_ne fun e => h (Subtype.ext e)⟩
    change AddCircle.liftIco 1 0 (fun t => Quot.mk Ends (clip t)) _ = _
    rw [AddCircle.liftIco_zero_coe_apply hs, clip_val]

def loopEquiv : Period ≃ₜ Loop where
  toFun := toLoop
  invFun := loopTo
  continuous_toFun := toLoop.continuous
  continuous_invFun := loopTo.continuous
  right_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ s => exact toLoop_value s
  left_inv := by
    intro a
    obtain ⟨s,hs,rfl⟩ : ∃ s ∈ Set.Icc (0 : ℝ) (0 + 1), (s : Period) = a := by
      change a ∈ ((↑) : ℝ → Period) '' Set.Icc 0 (0 + 1)
      rw [AddCircle.coe_image_Icc_eq]
      trivial
    rw [zero_add] at hs
    rw [toLoop_value (⟨s,hs⟩ : I)]
    rfl

def wrap : C(ℝ, Loop) :=
  ⟨fun t => loopEquiv (t : Period), loopEquiv.continuous.comp (AddCircle.continuous_mk' 1)⟩

lemma wrap_val (t : I) : wrap t = Quot.mk Ends t := toLoop_value t

theorem wrap_covers : IsCoveringMap wrap :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).homeomorph_comp loopEquiv

theorem wrap_surjective : Function.Surjective wrap := by
  intro x
  induction x using Quot.inductionOn with
  | _ s => exact ⟨s, wrap_val s⟩

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open ContinuousMap

universe u

variable {X D : Type u} [TopologicalSpace X] [TopologicalSpace D]
variable (a : C(X,Loop × D)) (t : ℝ) (d : D)

abbrev Ribbon := {z : X × C(I,Loop × D) // z.2 0 = a z.1 ∧ z.2 1 = (wrap t,d)}

abbrev Tower := {z : X × ℝ // wrap z.2 = (a z.1).1}

abbrev Upper := {z : Tower a × C(I,D) // z.2 0 = (a z.1.val.1).2 ∧ z.2 1 = d}

def lifted : C(I × Ribbon a t d, ℝ) :=
  let H : C(I × Ribbon a t d, Loop) :=
    ⟨fun z => (z.2.val.2 (unitInterval.symm z.1)).1,
      ((continuous_snd.subtype_val.snd).eval
        (unitInterval.continuous_symm.comp continuous_fst)).fst⟩
  let h : ∀ z, H (0,z) = wrap (const _ t z) := fun z => by
    change (z.val.2 (unitInterval.symm 0)).1 = wrap t
    rw [unitInterval.symm_zero, z.property.2]
  wrap_covers.liftHomotopy H (const _ t) h

def height : C(Ribbon a t d × I, ℝ) where
  toFun z := lifted a t d (unitInterval.symm z.2,z.1)
  continuous_toFun := (lifted a t d).continuous.comp
    ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)

lemma height_end (z : Ribbon a t d) : height a t d (z,1) = t := by
  change lifted a t d (unitInterval.symm 1,z) = _
  rw [unitInterval.symm_one]
  unfold lifted
  exact wrap_covers.liftHomotopy_zero _ _ _ _

lemma height_wrap (z : Ribbon a t d) (s : I) :
    wrap (height a t d (z,s)) = (z.val.2 s).1 := by
  change wrap (lifted a t d (unitInterval.symm s,z)) = _
  unfold lifted
  refine (congrFun (wrap_covers.liftHomotopy_lifts _ _ _) (unitInterval.symm s,z)).trans ?_
  change (z.val.2 (unitInterval.symm (unitInterval.symm s))).1 = _
  rw [unitInterval.symm_symm]

lemma height_start (z : Ribbon a t d) : wrap (height a t d (z,0)) = (a z.val.1).1 := by
  rw [height_wrap, z.property.1]

def ascend : C(Ribbon a t d, Upper a d) where
  toFun z := ⟨(⟨(z.val.1,height a t d (z,0)),height_start a t d z⟩,
    ⟨fun s => (z.val.2 s).2, z.val.2.continuous.snd⟩),
    congrArg Prod.snd z.property.1, congrArg Prod.snd z.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact (continuous_subtype_val.fst.prodMk ((height a t d).continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _
    · apply ContinuousMap.continuous_of_continuous_uncurry
      exact (continuous_fst.subtype_val.snd.eval continuous_snd).snd

def between (s : I) (x y : ℝ) := (1 - (s : ℝ)) * x + (s : ℝ) * y

lemma between_zero (x y : ℝ) : between 0 x y = x := by simp [between]
lemma between_one (x y : ℝ) : between 1 x y = y := by simp [between]
lemma between_self (s : I) (x : ℝ) : between s x x = x := by unfold between; ring

def descend : C(Upper a d, Ribbon a t d) where
  toFun z := ⟨(z.val.1.val.1,
    ⟨fun s => (wrap (between s z.val.1.val.2 t),z.val.2 s),
      ((wrap.continuous.comp (by unfold between; fun_prop)).prodMk z.val.2.continuous)⟩),
    by
      change (wrap (between 0 z.val.1.val.2 t),z.val.2 0) = _
      rw [between_zero, z.val.1.property, z.property.1],
    by
      change (wrap (between 1 z.val.1.val.2 t),z.val.2 1) = _
      rw [between_one, z.property.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk continuous_subtype_val.fst.subtype_val.fst ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((wrap.continuous.comp (by unfold between; fun_prop)).prodMk
      (continuous_fst.subtype_val.snd.eval continuous_snd))

lemma ascend_descend (z : Upper a d) : ascend a t d (descend a t d z) = z := by
  let w := descend a t d z
  have he : (fun s : I => height a t d (w,s)) = fun s => between s z.val.1.val.2 t := by
    apply wrap_covers.eq_of_comp_eq
      ((height a t d).continuous.comp (continuous_const.prodMk continuous_id))
      (by unfold between; fun_prop) _ 1
    · exact (height_end a t d w).trans (between_one _ _).symm
    · exact funext fun s => height_wrap a t d w s
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl
    ((congrFun he 0).trans (between_zero _ _)))) rfl)

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open ContinuousMap

universe u

variable {X D : Type u} [TopologicalSpace X] [TopologicalSpace D]
variable (a : C(X,Loop × D)) (t : ℝ) (d : D)

def straight : C((I × Ribbon a t d) × I, ℝ) where
  toFun p := between p.1.1 (height a t d (p.1.2,p.2))
    (between p.2 (height a t d (p.1.2,0)) t)
  continuous_toFun := by unfold between; fun_prop

lemma straight_start (s : I) (z : Ribbon a t d) :
    wrap (straight a t d ((s,z),0)) = (a z.val.1).1 := by
  change wrap (between s _ (between 0 _ t)) = _
  rw [between_zero, between_self, height_start]

lemma straight_end (s : I) (z : Ribbon a t d) :
    wrap (straight a t d ((s,z),1)) = wrap t := by
  change wrap (between s (height a t d (z,1)) (between 1 _ t)) = _
  rw [between_one, height_end, between_self]

def straightening : Homotopy (ContinuousMap.id (Ribbon a t d))
    ((descend a t d).comp (ascend a t d)) where
  toFun p := ⟨(p.2.val.1, ⟨fun s => (wrap (straight a t d (p,s)), (p.2.val.2 s).2),
    (wrap.continuous.comp ((straight a t d).continuous.comp
      (continuous_const.prodMk continuous_id))).prodMk p.2.val.2.continuous.snd⟩),
    Prod.ext (straight_start a t d p.1 p.2) (by have h := congrArg Prod.snd p.2.property.1; exact h),
    Prod.ext (straight_end a t d p.1 p.2) (by have h := congrArg Prod.snd p.2.property.2; exact h)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk continuous_snd.subtype_val.fst ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (wrap.continuous.comp (straight a t d).continuous).prodMk
      (continuous_fst.snd.subtype_val.snd.eval continuous_snd).snd
  map_zero_left z := by
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => Prod.ext ?_ rfl))
    change wrap (between 0 (height a t d (z,s)) _) = (z.val.2 s).1
    rw [between_zero, height_wrap]
  map_one_left z := by
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s => Prod.ext ?_ rfl))
    exact congrArg wrap (between_one _ _)

def unwrap : Ribbon a t d ≃ₕ Upper a d where
  toFun := ascend a t d
  invFun := descend a t d
  left_inv := ⟨(straightening a t d).symm⟩
  right_inv := by
    have e : (ascend a t d).comp (descend a t d) = ContinuousMap.id _ :=
      ContinuousMap.ext (ascend_descend a t d)
    rw [e]

open MappingPath

abbrev EndpointFibre (b : Loop × D) :=
  ↥{z : total (TopCat.ofHom a) | endpoint (TopCat.ofHom a) z = b}

def pathCoordinates : EndpointFibre a (wrap t,d) ≃ₜ Ribbon a t d where
  toFun z := ⟨z.val.val, z.val.property, z.property⟩
  invFun z := ⟨⟨z.val, z.property.1⟩, z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun z : EndpointFibre a (wrap t,d) => z.val) := continuous_subtype_val
    exact continuous_subtype_val.comp h
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem endpoint_upper (b : Loop × D) :
    Nonempty (EndpointFibre a b ≃ₕ Upper a b.2) := by
  rcases b with ⟨x,d⟩
  obtain ⟨t,rfl⟩ := wrap_surjective x
  exact ⟨(pathCoordinates a t d).toHomotopyEquiv.trans (unwrap a t d)⟩

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open MappingPath unitInterval Set

variable {Z F : Type*} [TopologicalSpace Z] [TopologicalSpace F]

/-- A family of maps whose two ends are homeomorphisms. -/
structure Track (Z F : Type*) [TopologicalSpace Z] [TopologicalSpace F] where
  val : C(I × Z × F, F)
  A : F ≃ₜ F
  B : Z → F ≃ₜ F
  invCont : Continuous (fun p : Z × F => (B p.1).symm p.2)
  zero : ∀ z x, val (0,z,x) = A x
  one : ∀ z x, val (1,z,x) = B z x

namespace Track

variable (P : Track Z F)

/-- Invert the endpoint maps and traverse the intervening path backwards. -/
def rev : Track Z F where
  val := ⟨fun p => (P.B p.2.1).symm (P.val (σ p.1,p.2.1,P.A.symm p.2.2)),
    P.invCont.comp (continuous_snd.fst.prodMk (P.val.continuous.comp
      ((continuous_symm.comp continuous_fst).prodMk
        (continuous_snd.fst.prodMk (P.A.symm.continuous.comp continuous_snd.snd)))))⟩
  A := P.A.symm
  B z := (P.B z).symm
  invCont := by
    have h : (fun p : Z × F => P.B p.1 p.2) = fun p => P.val (1,p.1,p.2) :=
      funext fun p => (P.one _ _).symm
    change Continuous (fun p : Z × F => P.B p.1 p.2)
    rw [h]
    exact P.val.continuous.comp (continuous_const.prodMk continuous_id)
  zero z x := by simp [P.one]
  one z x := by simp [P.zero]

lemma rev_rev (s : I) (z : Z) (x : F) :
    P.rev.rev.val (s,z,x) = P.val (s,z,x) := by
  change P.B z ((P.B z).symm (P.val (σ (σ s),z,P.A.symm (P.A x)))) = _
  rw [symm_symm, P.A.symm_apply_apply, (P.B z).apply_symm_apply]

def twice : C(I,I) := ⟨fun s => clip (2 * (s : ℝ)), by fun_prop⟩

lemma twice_zero : twice 0 = 0 := by
  change clip (2 * 0) = 0
  rw [mul_zero, clip_zero]

lemma twice_full (s : I) (h : 1 ≤ 2 * (s : ℝ)) : twice s = 1 := by
  apply Subtype.ext
  change (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)) : ℝ) = 1
  rw [coe_projIcc, min_eq_left h, max_eq_right zero_le_one]

lemma twice_one : twice 1 = 1 := twice_full _ (by norm_num)

def stretch : C(I × I,I) :=
  ⟨fun p => Icc.convexComb p.2 (twice p.2) p.1,
    Icc.continuous_convexComb_prod.comp
      (continuous_snd.prodMk ((twice.continuous.comp continuous_snd).prodMk continuous_fst))⟩

def peak : C(I,I) := ⟨fun s => min (twice s) (twice (σ s)), by fun_prop⟩

def bend : C(I × I × Z × F, F) where
  toFun p := P.val (stretch (p.1,p.2.1),p.2.2.1,
      (P.B p.2.2.1).symm (P.val (stretch (p.1,σ p.2.1),p.2.2.1,P.A.symm p.2.2.2)))
  continuous_toFun := by
    have h : Continuous (fun p : I × I × Z × F =>
        P.val (stretch (p.1,σ p.2.1),p.2.2.1,P.A.symm p.2.2.2)) := by fun_prop
    exact P.val.continuous.comp
      ((stretch.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        (continuous_snd.snd.fst.prodMk (P.invCont.comp (continuous_snd.snd.fst.prodMk h))))

lemma bend_end (s : I) (z : Z) (x : F) :
    P.bend (1,s,z,x) = P.val (peak s,z,P.A.symm x) := by
  simp only [bend, stretch, ContinuousMap.coe_mk, Icc.convexComb_one, peak]
  by_cases h : 1 ≤ 2 * (s : ℝ)
  · rw [twice_full s h, min_eq_right (show twice (σ s) ≤ 1 from (twice _).property.2),
      P.one, (P.B z).apply_symm_apply]
  · have h' : 1 ≤ 2 * (σ s : ℝ) := by rw [coe_symm_eq]; linarith
    rw [twice_full (σ s) h', min_eq_left (show twice s ≤ 1 from (twice _).property.2),
      P.one, (P.B z).symm_apply_apply]

def shrink : C(I × I × Z × F,F) where
  toFun p := P.val (Icc.convexComb (peak p.2.1) 0 p.1,p.2.2.1,P.A.symm p.2.2.2)
  continuous_toFun := by
    exact P.val.continuous.comp ((Icc.continuous_convexComb_prod.comp
      ((peak.continuous.comp continuous_snd.fst).prodMk
        (continuous_const.prodMk continuous_fst))).prodMk
          (continuous_snd.snd.fst.prodMk (P.A.symm.continuous.comp continuous_snd.snd.snd)))

lemma bend_poles (t s : I) (h : s = 0 ∨ s = 1) (z : Z) (x : F) :
    P.bend (t,s,z,x) = x := by
  rcases h with rfl | rfl <;> simp [bend, stretch, twice_zero, twice_one, P.zero, P.one]

lemma shrink_poles (t s : I) (h : s = 0 ∨ s = 1) (z : Z) (x : F) :
    P.shrink (t,s,z,x) = x := by
  rcases h with rfl | rfl <;> simp [shrink, peak, twice_zero, twice_one, P.zero]

end Track

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open MappingPath unitInterval ContinuousMap

namespace Track

variable {Z F : Type*} [TopologicalSpace Z] [TopologicalSpace F] (P : Track Z F)

def cancellation : C(I × I × Z × F, F) where
  toFun p := if 2 * (p.1 : ℝ) ≤ 1 then P.bend (clip (2 * (p.1 : ℝ)),p.2)
    else P.shrink (clip (2 * (p.1 : ℝ) - 1),p.2)
  continuous_toFun := by
    refine continuous_if_le (by fun_prop) continuous_const
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
    rintro ⟨t,s,z,x⟩ h
    rw [h, sub_self, clip_one, clip_zero, P.bend_end]
    simp [shrink]

lemma cancellation_zero (s : I) (z : Z) (x : F) :
    P.cancellation (0,s,z,x) = P.val (s,z,P.rev.val (s,z,x)) := by
  simp [cancellation, clip_zero, bend, stretch, rev]

lemma cancellation_one (s : I) (z : Z) (x : F) :
    P.cancellation (1,s,z,x) = x := by
  have h : ¬ (2 : ℝ) ≤ 1 := by norm_num
  have e : (2 : ℝ) - 1 = 1 := by norm_num
  simp [cancellation, h, e, clip_one, shrink, P.zero]

lemma cancellation_poles (t s : I) (h : s = 0 ∨ s = 1) (z : Z) (x : F) :
    P.cancellation (t,s,z,x) = x := by
  simp only [cancellation, ContinuousMap.coe_mk]
  split
  · exact P.bend_poles _ s h z x
  · exact P.shrink_poles _ s h z x

end Track

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable {k : ℕ} (H : Filling G k)

def southernTrack : Track T (Fiber T) where
  val := cap T comm H
  A := north T
  B z := ((transition T comm k z).symm.trans (north T)).trans (transition T comm k z)
  invCont := by
    have h : Continuous (fun p : T × Fiber T => (north T).symm
        ((transition T comm k p.1).symm p.2)) :=
      (north T).symm.continuous.comp (unframe_cont T comm k true)
    exact (frame_cont T comm k true).comp (continuous_fst.prodMk h)
  zero := cap_zero T comm H
  one z p := by
    obtain ⟨x,rfl⟩ := (transition T comm k z).surjective p
    change cap T comm H _ = transition T comm k z
      (north T ((transition T comm k z).symm (transition T comm k z x)))
    rw [Homeomorph.symm_apply_apply, cap_glue]

lemma reverse_zero (z : T) (p : Fiber T) :
    (southernTrack T comm H).rev.val (0,z,p) = (north T).symm p :=
  (southernTrack T comm H).rev.zero z p

lemma reverse_one (z : T) (p : Fiber T) :
    (southernTrack T comm H).rev.val (1,z,transition T comm k z p) =
      transition T comm k z ((north T).symm p) := by
  rw [Track.one]
  change transition T comm k z
    ((north T).symm ((transition T comm k z).symm (transition T comm k z p))) = _
  rw [Homeomorph.symm_apply_apply]

def psi : C(Bundle T comm k, Bundle T comm k) where
  toFun := Quot.map (fun p => (p.1,p.2.1,(southernTrack T comm H).rev.val p)) (by
    intro a b h
    cases h with
    | south z w p =>
      dsimp only
      rw [reverse_zero, reverse_zero]
      exact Glue.south z w ((north T).symm p)
    | north z w p =>
      dsimp only
      rw [reverse_one, reverse_one]
      exact Glue.north z w ((north T).symm p))
  continuous_toFun := continuous_quot_map _ (by fun_prop)

lemma project_psi (m : Bundle T comm k) :
    project T comm k (psi T comm H m) = project T comm k m := by
  induction m using Quot.inductionOn
  rfl

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open ContinuousMap

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable {k : ℕ} (H : Filling G k)

def contractStage (P : Track T (Fiber T)) : C(I × Bundle T comm k, Bundle T comm k) where
  toFun r := Quot.map (fun p => (p.1,p.2.1,P.cancellation (r.1,p))) (by
    intro a b h
    cases h with
    | south z w p =>
      dsimp only
      rw [P.cancellation_poles _ 0 (.inl rfl), P.cancellation_poles _ 0 (.inl rfl)]
      exact Glue.south z w p
    | north z w p =>
      dsimp only
      rw [P.cancellation_poles _ 1 (.inr rfl), P.cancellation_poles _ 1 (.inr rfl)]
      exact Glue.north z w p) r.2
  continuous_toFun := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right
    exact continuous_quot_mk.comp
      (continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk P.cancellation.continuous))

lemma contractStage_over (P : Track T (Fiber T)) (s : I) (m : Bundle T comm k) :
    project T comm k (contractStage T comm P (s,m)) = project T comm k m := by
  induction m using Quot.inductionOn
  rfl

lemma contractStage_end (P : Track T (Fiber T)) (m : Bundle T comm k) :
    contractStage T comm P (1,m) = m := by
  induction m using Quot.inductionOn with
  | _ x =>
    rcases x with ⟨s,z,p⟩
    exact congrArg (fun q => Quot.mk _ (s,z,q)) (P.cancellation_one s z p)

def psiPhi : Homotopy ((psi T comm H).comp (phi T comm H)) (ContinuousMap.id _) where
  toContinuousMap := contractStage T comm (southernTrack T comm H).rev
  map_one_left := contractStage_end T comm _
  map_zero_left m := by
    induction m using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨s,z,p⟩
      let P := southernTrack T comm H
      have e := P.rev.cancellation_zero s z p
      rw [P.rev_rev] at e
      exact congrArg (fun q => Quot.mk _ (s,z,q)) e

def phiPsi : Homotopy ((phi T comm H).comp (psi T comm H)) (ContinuousMap.id _) where
  toContinuousMap := contractStage T comm (southernTrack T comm H)
  map_one_left := contractStage_end T comm _
  map_zero_left m := by
    induction m using Quot.inductionOn with
    | _ x =>
      rcases x with ⟨s,z,p⟩
      exact congrArg (fun q => Quot.mk _ (s,z,q))
        ((southernTrack T comm H).cancellation_zero s z p)

lemma psiPhi_over (s : I) (m : Bundle T comm k) :
    project T comm k (psiPhi T comm H (s,m)) = project T comm k m :=
  contractStage_over T comm (southernTrack T comm H).rev s m

lemma phiPsi_over (s : I) (m : Bundle T comm k) :
    project T comm k (phiPsi T comm H (s,m)) = project T comm k m :=
  contractStage_over T comm (southernTrack T comm H) s m

/-- The clutching map has a fibrewise homotopy inverse on the entire bundle. -/
def stageEquiv : Bundle T comm k ≃ₕ Bundle T comm k where
  toFun := phi T comm H
  invFun := psi T comm H
  left_inv := ⟨psiPhi T comm H⟩
  right_inv := ⟨phiPsi T comm H⟩

end Clutch

end

noncomputable section

namespace Clutch

open Metric Set MappingPath
open scoped unitInterval

abbrev Profile := C(I,ℝ)

def badSteps : Set (Profile × ℝ) :=
  Prod.fst '' {p : (Profile × ℝ) × I × I |
    |(p.2.1 : ℝ) - (p.2.2 : ℝ)| ≤ p.1.2 ∧
    (1 : ℝ) / 4 ≤ |p.1.1 p.2.1 - p.1.1 p.2.2|} ∪ {p | 1 ≤ p.2}

lemma badSteps_closed : IsClosed badSteps := by
  apply IsClosed.union _ (isClosed_le continuous_const continuous_snd)
  apply isClosedMap_fst_of_compactSpace
  apply IsClosed.inter
  · exact isClosed_le (by fun_prop) continuous_fst.snd
  · have he : Continuous (fun p : (Profile × ℝ) × I × I =>
        |p.1.1 p.2.1 - p.1.1 p.2.2|) := by fun_prop
    exact isClosed_le (continuous_const (y := (1 : ℝ)/4)) he

lemma badSteps_nonempty : badSteps.Nonempty := ⟨(0,1), Or.inr (show (1 : ℝ) ≤ 1 from le_rfl)⟩

/-- A continuous choice of a subdivision length for each path of latitudes. -/
def mesh : C(Profile,ℝ) where
  toFun p := infDist (p,0) badSteps / 2
  continuous_toFun :=
    ((continuous_infDist_pt (s := badSteps)).comp
      (continuous_id.prodMk continuous_const)).div_const _

lemma mesh_pos (p : Profile) : 0 < mesh p := by
  refine half_pos ((badSteps_closed.notMem_iff_infDist_pos badSteps_nonempty).mp ?_)
  rintro (⟨⟨⟨q,r⟩,s,t⟩, ⟨hst,h⟩, he⟩ | h)
  · change (q,r) = (p,0) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have e : s = t := Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp hst))
    subst t
    change (1:ℝ) / 4 ≤ |q s - q s| at h
    norm_num at h
  · exact (one_pos : (0 : ℝ) < 1).not_ge h

lemma mesh_small (p : Profile) (s t : I) (h : |(s : ℝ) - t| ≤ mesh p) :
    |p s - p t| < 1 / 4 := by
  by_contra! h'
  have hb : (p,mesh p) ∈ badSteps := Or.inl ⟨((p,mesh p),s,t),⟨h,h'⟩,rfl⟩
  have he : dist (p, (0 : ℝ)) (p, mesh p) = mesh p := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (mesh_pos p), max_eq_right (mesh_pos p).le]
  have hle := (infDist_le_dist_of_mem (x := (p,(0 : ℝ))) hb).trans_eq he
  have e : mesh p = infDist (p,0) badSteps / 2 := rfl
  linarith [mesh_pos p]

def tick (n : ℕ) (p : Profile) (u : I) : I :=
  min u (clip (n * mesh p))

lemma tick_val (n : ℕ) (p : Profile) (u : I) :
    (tick n p u : ℝ) = min (u : ℝ) (n * mesh p) := by
  change min (u : ℝ) (projIcc 0 1 zero_le_one (n * mesh p) : ℝ) = _
  have h : 0 ≤ (n : ℝ) * mesh p := mul_nonneg (Nat.cast_nonneg _) (mesh_pos p).le
  rw [coe_projIcc, max_eq_right (le_min zero_le_one h), ← min_assoc, min_eq_left u.property.2]

lemma tick_last {n : ℕ} {p : Profile} (u : I) (h : 1 ≤ (n : ℝ) * mesh p) : tick n p u = u :=
  Subtype.ext ((tick_val n p u).trans (min_eq_left (u.property.2.trans h)))

lemma tick_close (n : ℕ) (p : Profile) (u : I) (s : I)
    (hs : s ∈ Icc (tick n p u) (tick (n+1) p u)) :
    |p (tick n p u) - p s| < 1 / 4 := by
  apply mesh_small
  have hi : (s : ℝ) ≤ tick (n+1) p u := hs.2
  have lo : (tick n p u : ℝ) ≤ s := hs.1
  rw [tick_val, Nat.cast_succ, add_mul, one_mul] at hi
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr lo), sub_le_iff_le_add, tick_val]
  rcases le_total (u : ℝ) (n * mesh p) with h | h
  · rw [min_eq_left h]
    exact hi.trans ((min_le_left _ _).trans (le_add_of_nonneg_left (mesh_pos p).le))
  · rw [min_eq_right h, add_comm]
    exact hi.trans (min_le_right _ _)

lemma tick_mono (n : ℕ) (p : Profile) (u : I) : tick n p u ≤ tick (n+1) p u := by
  change (tick n p u : ℝ) ≤ tick (n+1) p u
  rw [tick_val, tick_val, Nat.cast_succ, add_mul, one_mul]
  exact min_le_min_left _ (le_add_of_nonneg_right (mesh_pos p).le)

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open Set MappingPath

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable {k : ℕ} [LocallyCompactSpace (Fiber T)]
variable {Z : Type v} [TopologicalSpace Z]

lemma chartMove (i : Bool) (l r : C(Z,ℝ)) (w : C(Z,Bundle T comm k)) (b : C(Z,Base T))
    (inside : ∀ z, l z ≤ r z → project T comm k (w z) ∈ patch T i ∧ b z ∈ patch T i)
    (stay : ∀ z, r z ≤ l z → b z = project T comm k (w z)) :
    ∃ v : C(Z,Bundle T comm k), (∀ z, project T comm k (v z) = b z) ∧
      ∀ z, b z = project T comm k (w z) → v z = w z := by
  let move := fun z => packAt T comm k i (b z) (unpackAt T comm k i (w z))
  have fixed (z : Z) (h : l z ≤ r z) (he : b z = project T comm k (w z)) :
      move z = w z := by
    unfold move
    rw [he]
    exact pack_unpack T comm k i _ (inside z h).1
  have hc : ContinuousOn move {z | l z ≤ r z} :=
    ((pack_cont T comm k i).comp b.continuous.continuousOn
      (fun z h => (inside z h).2)).eval
        ((unpack_cont T comm k i).comp w.continuous.continuousOn (fun z h => (inside z h).1))
  refine ⟨⟨fun z => if l z ≤ r z then move z else w z,
    continuous_if_le l.continuous r.continuous hc w.continuous.continuousOn
      (fun z h => fixed z h.le (stay z h.ge))⟩, ?_, ?_⟩
  · intro z
    simp only [ContinuousMap.coe_mk]
    split
    · next h => exact project_pack T comm k i _ (inside z h).2 _
    · next h => exact (stay z (le_of_not_ge h)).symm
  · intro z he
    simp only [ContinuousMap.coe_mk]
    split
    · next h => exact fixed z h he
    · rfl

def cut : C(ℝ,I) := ⟨fun x => clip (2 - 3*x), by fun_prop⟩

lemma cut_lo {x : ℝ} (h : x ≤ 1/3) : cut x = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith : 1 ≤ 2 - 3*x)

lemma cut_hi {x : ℝ} (h : 2/3 ≤ x) : cut x = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith : 2 - 3*x ≤ 0)

def level (b : Base T) : ℝ := latitude T b

lemma shortMove (w : C(Z,Bundle T comm k)) (mid b : C(Z,Base T)) (a : C(Z,ℝ))
    (ha : ∀ z, a z = level T (project T comm k (w z)))
    (hm : ∀ z, |a z - level T (mid z)| < 1/4)
    (hb : ∀ z, |a z - level T (b z)| < 1/4)
    (lo : ∀ z, a z ≤ 1/3 → mid z = b z)
    (hi : ∀ z, 2/3 ≤ a z → mid z = project T comm k (w z)) :
    ∃ v : C(Z,Bundle T comm k), (∀ z, project T comm k (v z) = b z) ∧
      ∀ z, mid z = project T comm k (w z) → b z = mid z → v z = w z := by
  have south (z : Z) (h : a z ≤ 2/3) :
      project T comm k (w z) ∈ patch T false ∧ mid z ∈ patch T false := by
    constructor
    · intro he
      have e : level T (project T comm k (w z)) = 1 := congrArg Subtype.val he
      linarith [ha z]
    · intro he
      have e : level T (mid z) = 1 := congrArg Subtype.val he
      linarith [(abs_lt.mp (hm z)).1]
  obtain ⟨u,hu,hfix⟩ := chartMove T comm false a (.const _ (2/3)) w mid south hi
  have northSide (z : Z) (h : 1/3 ≤ a z) :
      project T comm k (u z) ∈ patch T true ∧ b z ∈ patch T true := by
    rw [hu]
    constructor
    · intro he
      have e : level T (mid z) = 0 := congrArg Subtype.val he
      linarith [(abs_lt.mp (hm z)).2]
    · intro he
      have e : level T (b z) = 0 := congrArg Subtype.val he
      linarith [(abs_lt.mp (hb z)).2]
  obtain ⟨v,hv,hfix'⟩ := chartMove T comm true (.const _ (1/3)) a u b northSide
    (fun z h => (lo z h).symm.trans (hu z).symm)
  exact ⟨v,hv, fun z h h' => (hfix' z (h'.trans (hu z).symm)).trans (hfix z h)⟩

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval Topology
open Set Filter

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable {k : ℕ} [LocallyCompactSpace (Fiber T)]
variable {Z : Type v} [TopologicalSpace Z]

def profile (H : C(Z × I,Base T)) : C(Z,Profile) :=
  ContinuousMap.curry ⟨fun p => level T (H p),
    ((latitude T).continuous.comp H.continuous).subtype_val⟩

def mark (H : C(Z × I,Base T)) (u : C(Z,I)) (n : ℕ) : C(Z,I) :=
  ⟨fun z => tick n (profile T H z) (u z), by unfold tick; fun_prop⟩

variable (H : C(Z × I,Base T)) (u : C(Z,I))

def stop (n : ℕ) : C(Z, Base T) :=
  ⟨fun z => H (z,mark T H u n z), H.continuous.comp
    (continuous_id.prodMk (mark T H u n).continuous)⟩

lemma tick_zero (p : Profile) (x : I) : tick 0 p x = 0 := by
  apply Subtype.ext
  rw [tick_val, Nat.cast_zero, zero_mul, min_eq_right x.property.1]
  rfl

lemma tick_at_zero (p : Profile) (n : ℕ) : tick n p 0 = 0 := by
  apply Subtype.ext
  rw [tick_val, min_eq_left]
  exact mul_nonneg (Nat.cast_nonneg _) (mesh_pos p).le

abbrev AtStop (k n : ℕ) :=
  {w : C(Z,Bundle T comm k) // ∀ z, project T comm k (w z) = stop T H u n z}

lemma next_stop (n : ℕ) (w : AtStop T comm H u k n) :
    ∃ v : AtStop T comm H u k (n+1), ∀ z, mark T H u n z = mark T H u (n+1) z →
      v.val z = w.val z := by
  let a : C(Z,ℝ) := ⟨fun z => profile T H z (mark T H u n z),
    (profile T H).continuous.eval (mark T H u n).continuous⟩
  let c : C(Z,I) :=
    ⟨fun z => Icc.convexComb (mark T H u n z) (mark T H u (n+1) z) (cut (a z)),
      Icc.continuous_convexComb_prod.comp ((mark T H u n).continuous.prodMk
        ((mark T H u (n+1)).continuous.prodMk (cut.continuous.comp a.continuous)))⟩
  let mid : C(Z,Base T) :=
    ⟨fun z => H (z,c z), H.continuous.comp (continuous_id.prodMk c.continuous)⟩
  have ha (z : Z) : a z = level T (project T comm k (w.val z)) := by rw [w.property]; rfl
  have hm (z : Z) : |a z - level T (mid z)| < 1/4 :=
    tick_close n (profile T H z) (u z) (c z) ⟨Icc.le_convexComb (tick_mono _ _ _) _,
      Icc.convexComb_le (tick_mono _ _ _) _⟩
  have hb (z : Z) : |a z - level T (stop T H u (n+1) z)| < 1/4 :=
    tick_close n (profile T H z) (u z) _ ⟨tick_mono _ _ _,le_rfl⟩
  have lo (z : Z) (h : a z ≤ 1/3) : mid z = stop T H u (n+1) z := by
    change H (z,Icc.convexComb _ _ (cut (a z))) = _
    rw [cut_lo h, Icc.convexComb_one]
    rfl
  have hi (z : Z) (h : 2/3 ≤ a z) : mid z = project T comm k (w.val z) := by
    change H (z,Icc.convexComb _ _ (cut (a z))) = _
    rw [cut_hi h, Icc.convexComb_zero, w.property]
    rfl
  obtain ⟨v,hv,he⟩ := shortMove T comm w.val mid _ a ha hm hb lo hi
  refine ⟨⟨v,hv⟩, fun z h => he z ?_ ?_⟩
  · rw [w.property]
    change H (z,Icc.convexComb (mark T H u n z) (mark T H u (n+1) z) _) =
      H (z,mark T H u n z)
    rw [h,Icc.convexComb_eq]
  · change H (z,mark T H u (n+1) z) =
      H (z,Icc.convexComb (mark T H u n z) (mark T H u (n+1) z) _)
    rw [h,Icc.convexComb_eq]

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval Topology
open Filter

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable {k : ℕ} [LocallyCompactSpace (Fiber T)]
variable {Z : Type v} [TopologicalSpace Z]

lemma stable_steps {Y : Type*} [TopologicalSpace Y] (p : C(Z,Profile))
    (f : ℕ → C(Z,Y)) (h : ∀ (n : ℕ) z, 1 ≤ (n : ℝ) * mesh (p z) → f (n+1) z = f n z) :
    ∃ g : C(Z,Y), ∀ (n : ℕ) z, 1 ≤ (n : ℝ) * mesh (p z) → g z = f n z := by
  have far (z : Z) : ∃ n : ℕ, 1 < (n : ℝ) * mesh (p z) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / mesh (p z))
    exact ⟨n, (div_lt_iff₀ (mesh_pos _)).mp hn⟩
  have stable (z : Z) (n : ℕ) (hn : 1 ≤ (n : ℝ) * mesh (p z)) (m : ℕ) (hm : n ≤ m) :
      f m z = f n z := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih =>
      exact (h m z (hn.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm)
        (mesh_pos _).le))).trans ih
  choose N hN using far
  let g := fun z => f (N z) z
  have eg (n : ℕ) (z : Z) (hn : 1 ≤ (n : ℝ) * mesh (p z)) : g z = f n z := by
    rcases le_total n (N z) with hle | hle
    · exact stable z n hn _ hle
    · exact (stable z _ (hN z).le n hle).symm
  refine ⟨⟨g,continuous_iff_continuousAt.mpr ?_⟩,eg⟩
  intro z
  apply (f (N z)).continuous.continuousAt.congr
  have hc : Continuous (fun w => (N z : ℝ) * mesh (p w)) := by fun_prop
  exact (hc.continuousAt.eventually (eventually_gt_nhds (hN z))).mono
    fun w hw => (eg (N z) w (le_of_lt hw)).symm

lemma reach (H : C(Z × I,Base T)) (u : C(Z,I))
    (w : C(Z,Bundle T comm k)) (h : ∀ z, project T comm k (w z) = H (z,0)) :
    ∃ g : C(Z,Bundle T comm k), (∀ z, project T comm k (g z) = H (z,u z)) ∧
      ∀ z, u z = 0 → g z = w z := by
  have hw (z : Z) : project T comm k (w z) = stop T H u 0 z := by
    change _ = H (z,tick 0 _ _)
    rw [tick_zero, h]
  let f : ∀ n, AtStop T comm H u k n :=
    Nat.rec ⟨w,hw⟩ (fun n v => (next_stop T comm H u n v).choose)
  have hf (n : ℕ) (z : Z) (hz : mark T H u n z = mark T H u (n+1) z) :
      (f (n+1)).val z = (f n).val z := (next_stop T comm H u n (f n)).choose_spec z hz
  have stable (n : ℕ) (z : Z) (hn : 1 ≤ (n : ℝ) * mesh (profile T H z)) :
      (f (n+1)).val z = (f n).val z := by
    apply hf
    change tick n _ (u z) = tick (n+1) _ (u z)
    rw [tick_last _ hn, tick_last]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact hn.trans (le_add_of_nonneg_right (mesh_pos _).le)
  obtain ⟨g,hg⟩ := stable_steps (profile T H) (fun n => (f n).val) stable
  have far (z : Z) : ∃ n : ℕ, 1 ≤ (n : ℝ) * mesh (profile T H z) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1 / mesh (profile T H z))
    exact ⟨n, ((div_lt_iff₀ (mesh_pos _)).mp hn).le⟩
  refine ⟨g, ?_, ?_⟩
  · intro z
    obtain ⟨n,hn⟩ := far z
    rw [hg n z hn, (f n).property]
    change H (z,tick n _ _) = _
    rw [tick_last _ hn]
  · intro z hz
    have aux (n : ℕ) : (f n).val z = w z := by
      induction n with
      | zero => rfl
      | succ n ih =>
        refine (hf n z ?_).trans ih
        change tick n _ (u z) = tick (n+1) _ (u z)
        rw [hz, tick_at_zero, tick_at_zero]
    obtain ⟨n,hn⟩ := far z
    exact (hg n z hn).trans (aux _)

theorem project_lift (H : C(Z × I,Base T))
    (w : C(Z,Bundle T comm k)) (h : ∀ z, project T comm k (w z) = H (z,0)) :
    ∃ g : C(Z × I,Bundle T comm k), (∀ p, project T comm k (g p) = H p) ∧
      ∀ z, g (z,0) = w z := by
  obtain ⟨g,hg,he⟩ := reach T comm
    (Z := Z × I) ⟨fun p => H (p.1.1,p.2), by fun_prop⟩ ⟨Prod.snd,continuous_snd⟩
    ⟨fun p => w p.1, by fun_prop⟩ (fun p => h p.1)
  exact ⟨g,hg,fun z => he (z,0) rfl⟩

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open Set ContinuousMap

universe u

variable {X D : Type u} [TopologicalSpace X] [TopologicalSpace D]

abbrev PathOver (r : C(X,D)) (d : D) :=
  {p : X × C(I,D) // p.2 0 = r p.1 ∧ p.2 1 = d}

abbrev Strict (r : C(X,D)) (d : D) := ↥(r ⁻¹' ({d} : Set D))

variable (r : C(X,D)) (d : D)

def pathIn : C(Strict r d, PathOver r d) where
  toFun x := ⟨(x.val, .const _ d), Eq.symm x.property, rfl⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def pathEval : C(PathOver r d × I, D) where
  toFun p := p.1.val.2 p.2
  continuous_toFun := continuous_fst.subtype_val.snd.eval continuous_snd

variable (L : C(PathOver r d × I,X)) (hL : ∀ z, r (L z) = pathEval r d z)
  (h0 : ∀ x : PathOver r d, L (x,0) = x.val.1)

def pathOut (hL : ∀ z, r (L z) = pathEval r d z) : C(PathOver r d, Strict r d) where
  toFun z := ⟨L (z,1), (hL (z,1)).trans z.property.2⟩
  continuous_toFun := (L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

def tailTime : C(I × I,I) :=
  ⟨fun p => Icc.convexComb p.1 1 p.2, Icc.continuous_convexComb_prod.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩

lemma tail_zero (t : I) : tailTime (0,t) = t := Icc.convexComb_zero_one t
lemma tail_one (t : I) : tailTime (1,t) = 1 := Icc.convexComb_eq 1 t

def slide (hL : ∀ z, r (L z) = pathEval r d z)
    (h0 : ∀ x : PathOver r d, L (x,0) = x.val.1) :
    Homotopy (ContinuousMap.id (PathOver r d)) ((pathIn r d).comp (pathOut r d L hL)) where
  toFun p := ⟨(L (p.2,p.1), ⟨fun s => p.2.val.2 (tailTime (p.1,s)),
    p.2.val.2.continuous.comp (tailTime.continuous.comp (continuous_const.prodMk continuous_id))⟩),
    by
      change p.2.val.2 (Icc.convexComb p.1 1 0) = r (L (p.2,p.1))
      rw [Icc.convexComb_zero, hL]
      rfl,
    by
      change p.2.val.2 (Icc.convexComb p.1 1 1) = d
      rw [Icc.convexComb_one, p.2.property.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk (L.continuous.comp continuous_swap) ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.snd.subtype_val.snd.eval
      (tailTime.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
  map_zero_left z := Subtype.ext (Prod.ext (h0 z)
    (ContinuousMap.ext fun s => congrArg z.val.2 (tail_zero s)))
  map_one_left z := Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun s => (congrArg z.val.2 (tail_one s)).trans z.property.2))

def slideStrict (hL : ∀ z, r (L z) = pathEval r d z)
    (h0 : ∀ x : PathOver r d, L (x,0) = x.val.1) :
    Homotopy (ContinuousMap.id (Strict r d)) ((pathOut r d L hL).comp (pathIn r d)) where
  toFun p := ⟨L (pathIn r d p.2,p.1), hL _⟩
  continuous_toFun := (L.continuous.comp (((pathIn r d).continuous.comp continuous_snd).prodMk
    continuous_fst)).subtype_mk _
  map_zero_left z := Subtype.ext (h0 (pathIn r d z))
  map_one_left _ := rfl

def liftEquiv (hL : ∀ z, r (L z) = pathEval r d z)
    (h0 : ∀ x : PathOver r d, L (x,0) = x.val.1) : PathOver r d ≃ₕ Strict r d where
  toFun := pathOut r d L hL
  invFun := pathIn r d
  left_inv := ⟨(slide r d L hL h0).symm⟩
  right_inv := ⟨(slideStrict r d L hL h0).symm⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable (k : ℕ) [LocallyCompactSpace (Fiber T)]

theorem stage_paths (b : Base T) :
    Nonempty (PathOver (project T comm k) b ≃ₕ Fiber T) := by
  obtain ⟨g,hg,he⟩ := project_lift T comm (k := k) (pathEval (project T comm k) b)
    ⟨fun z => z.val.1,continuous_subtype_val.fst⟩ (fun z => z.property.1.symm)
  exact ⟨(liftEquiv _ _ g hg he).trans (stageFibreHomeo T comm k b).toHomotopyEquiv⟩

end Clutch

end

noncomputable section

namespace Clutch

open ContinuousMap
open scoped unitInterval

universe u

variable {X Y D : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]

structure OverEquiv (r : C(X,D)) (q : C(Y,D)) where
  toMap : C(X,Y)
  fromMap : C(Y,X)
  overTo : ∀ x, q (toMap x) = r x
  overFrom : ∀ y, r (fromMap y) = q y
  left : Homotopy (fromMap.comp toMap) (ContinuousMap.id X)
  right : Homotopy (toMap.comp fromMap) (ContinuousMap.id Y)
  overLeft : ∀ t x, r (left (t,x)) = r x
  overRight : ∀ t y, q (right (t,y)) = q y

variable {r : C(X,D)} {q : C(Y,D)} (d : D)

def pathPush (g : C(X,Y)) (h : ∀ x, q (g x) = r x) :
    C(PathOver r d,PathOver q d) where
  toFun z := ⟨(g z.val.1,z.val.2), z.property.1.trans (h _).symm, z.property.2⟩
  continuous_toFun := ((g.continuous.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd).subtype_mk _

def pathCancel (g : C(X,Y)) (h : ∀ x, q (g x) = r x)
    (f : C(Y,X)) (hf : ∀ y, r (f y) = q y)
    (K : Homotopy (f.comp g) (ContinuousMap.id X)) (hk : ∀ t x, r (K (t,x)) = r x) :
    Homotopy ((pathPush d f hf).comp (pathPush d g h)) (ContinuousMap.id _) where
  toFun p := ⟨(K (p.1,p.2.val.1),p.2.val.2),
    p.2.property.1.trans (hk _ _).symm,p.2.property.2⟩
  continuous_toFun :=
    ((K.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _
  map_zero_left _ := Subtype.ext (Prod.ext (K.apply_zero _) rfl)
  map_one_left _ := Subtype.ext (Prod.ext (K.apply_one _) rfl)

def OverEquiv.paths (e : OverEquiv r q) : PathOver r d ≃ₕ PathOver q d where
  toFun := pathPush d e.toMap e.overTo
  invFun := pathPush d e.fromMap e.overFrom
  left_inv := ⟨pathCancel d e.toMap e.overTo e.fromMap e.overFrom e.left e.overLeft⟩
  right_inv := ⟨pathCancel d e.fromMap e.overFrom e.toMap e.overTo e.right e.overRight⟩

def towerBase (a : C(X,Loop × D)) : C(Tower a,D) :=
  ⟨fun z => (a z.val.1).2, (a.continuous.comp continuous_subtype_val.fst).snd⟩

abbrev TelescopeLemma.{v} : Prop :=
  ∀ {M B : Type v} [TopologicalSpace M] [TopologicalSpace B]
    (p : C(M,B)) (e : OverEquiv p p),
    Nonempty (OverEquiv (towerBase (torusMap p e.toMap e.overTo)) p)

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (T : Subgroup G) (comm : ∀ a b : T, (a : G) * b = (b : G) * a)
variable {k : ℕ} (H : Filling G k)

def stageOver : OverEquiv (project T comm k) (project T comm k) where
  toMap := phi T comm H
  fromMap := psi T comm H
  overTo := project_phi T comm H
  overFrom := project_psi T comm H
  left := psiPhi T comm H
  right := phiPsi T comm H
  overLeft := psiPhi_over T comm H
  overRight := phiPsi_over T comm H

abbrev clutched := torusMap (project T comm k) (phi T comm H) (project_phi T comm H)

theorem path_comparison [LocallyCompactSpace (Fiber T)]
    (e : OverEquiv (towerBase (clutched T comm H)) (project T comm k)) (b : Loop × Base T) :
    Nonempty (EndpointFibre (clutched T comm H) b ≃ₕ Fiber T) := by
  obtain ⟨i⟩ := endpoint_upper (clutched T comm H) b
  obtain ⟨j⟩ := stage_paths T comm k b.2
  exact ⟨(i.trans (e.paths b.2)).trans j⟩

end Clutch

end

noncomputable section

namespace Clutch

open ContinuousMap MappingPath

universe u

variable {k : ℕ} (H : Filling Spin.{u} k)

abbrev TowerComparison :=
  OverEquiv (towerBase (clutched phases phase_comm H)) (project phases phase_comm k)

lemma comparison_of_telescope (h : TelescopeLemma.{u}) : Nonempty (TowerComparison H) :=
  h _ (stageOver phases phase_comm H)

theorem candidate_fibres (e : TowerComparison H) (b : target.{u}) :
    Nonempty (↥{z : total (f H) | endpoint (f H) z = b} ≃ₕ model.{u}) := by
  have : CompactSpace (Fiber phases.{u}) := fiber_compact
  have : T2Space (Fiber phases.{u}) := fiber_hausdorff
  exact path_comparison phases phase_comm H e b

theorem reduction_tower (e : TowerComparison H) (W : Boundaries H)
    (S : Shear (r k) (monodromy H)) : ¬ Claim.{u} :=
  reduction_topology H W S (candidate_fibres H e)

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval Quaternion

universe u

lemma raw_cont : Continuous raw.{u} := continuous_subtype_val.comp continuous_uliftDown

def folded : C(Spin.{u},ℍ) where
  toFun g := if (raw g).re ≤ 0 then -star (raw g) else raw g
  continuous_toFun := by
    apply continuous_if_le (Quaternion.continuous_re.comp raw_cont) continuous_const
      (raw_cont.star.neg.continuousOn) raw_cont.continuousOn
    intro g h
    change -star (raw g) = raw g
    rw [Quaternion.star_eq_neg.mpr h, neg_neg]

lemma folded_norm (g : Spin.{u}) : ‖folded g‖ = 1 := by
  change ‖if (raw g).re ≤ 0 then -star (raw g) else raw g‖ = 1
  split
  · rw [norm_neg, Quaternion.norm_star, raw_norm]
  · exact raw_norm _

lemma folded_re (g : Spin.{u}) : 0 ≤ (folded g).re := by
  change 0 ≤ (if (raw g).re ≤ 0 then -star (raw g) else raw g).re
  split
  · next h => rw [Quaternion.re_neg, Quaternion.re_star]; exact neg_nonneg.mpr h
  · next h => exact le_of_not_ge h

def segmentQ : C(I × Spin.{u}, ℍ) where
  toFun p := (1 - (p.1 : ℝ)) • (1 : ℍ) + (p.1 : ℝ) • folded p.2
  continuous_toFun := by fun_prop

lemma segment_ne (p : I × Spin.{u}) : segmentQ p ≠ 0 := by
  rcases p with ⟨t,g⟩
  change (1 - (t : ℝ)) • (1 : ℍ) + (t : ℝ) • folded g ≠ 0
  rcases t.property.2.eq_or_lt with h | h
  · rw [h, sub_self, zero_smul, one_smul, zero_add]
    exact norm_ne_zero_iff.mp ((folded_norm g).trans_ne one_ne_zero)
  · intro h0
    have hr := congrArg (fun x : ℍ => x.re) h0
    change ((1 - (t : ℝ)) • (1 : ℍ) + (t : ℝ) • folded g).re = 0 at hr
    rw [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, Quaternion.re_one,
      smul_eq_mul, smul_eq_mul, mul_one] at hr
    linarith [mul_nonneg t.property.1 (folded_re g)]

def turn : C(I × Spin.{u},Spin.{u}) where
  toFun p := ULift.up ⟨‖segmentQ p‖⁻¹ • segmentQ p, mem_sphere_zero_iff_norm.mpr (by
    have h := norm_pos_iff.mpr (segment_ne p)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'])⟩
  continuous_toFun :=
    continuous_uliftUp.comp (((segmentQ.continuous.norm.inv₀
      (fun p => norm_ne_zero_iff.mpr (segment_ne p))).smul segmentQ.continuous).subtype_mk _)

lemma turn_zero (g : Spin.{u}) : turn (0,g) = 1 := by
  apply raw_injective
  change ‖segmentQ (0,g)‖⁻¹ • segmentQ (0,g) = raw.{u} 1
  simp [segmentQ]

lemma turn_one (g : Spin.{u}) : raw (turn (1,g)) = folded g := by
  change ‖segmentQ (1,g)‖⁻¹ • segmentQ (1,g) = folded g
  have h : segmentQ (1,g) = folded g := by simp [segmentQ]
  rw [h, folded_norm, inv_one, one_smul]

lemma separated (g : Spin.{u}) :
    (∀ h : Spin.{u}, (g * turn (1,g)) * h = h * (g * turn (1,g))) ∨
    g * (turn (1,g))⁻¹ = 1 := by
  by_cases hg : (raw g).re ≤ 0
  · left
    have h : raw (g * turn (1,g)) = -1 := by
      rw [map_mul, turn_one]
      change raw g * (if (raw g).re ≤ 0 then -star (raw g) else raw g) = -1
      rw [if_pos hg, mul_neg, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        raw_norm, one_mul, Quaternion.coe_one]
    intro y
    apply raw_injective
    rw [map_mul, map_mul raw y, h, neg_one_mul, mul_neg_one]
  · right
    have h : turn (1,g) = g := by
      apply raw_injective
      rw [turn_one]
      exact if_neg hg
    rw [h, mul_inv_cancel]

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open ContinuousMap

universe u

abbrev Word := C(Spin.{u} × Spin.{u},Spin.{u})

def obstruction (k : ℕ) : Word.{u} :=
  ⟨fun p => (p.1 ^ k)⁻¹ * p.2 * p.1 ^ k * p.2⁻¹, by fun_prop⟩

def shifted (k : ℕ) : Word.{u} :=
  ⟨fun p => p.1⁻¹ * obstruction k p * p.1, by fun_prop⟩

def displace (t : I) (a : Spin.{u}) := a * (turn (t,a))⁻¹
def conjugator (t : I) (a : Spin.{u}) := a * turn (t,a)

lemma disentangle (k : ℕ) (a h : Spin.{u}) :
    (conjugator 1 a)⁻¹ * obstruction k (displace 1 a,h) * conjugator 1 a =
      obstruction k (displace 1 a,h) := by
  rcases separated a with hc | he
  · have e := hc (obstruction k (displace 1 a,h))
    unfold conjugator
    rw [mul_assoc, ← e, inv_mul_cancel_left]
  · have e : displace 1 a = 1 := he
    rw [e]
    simp [obstruction]

lemma shifted_homotopic (k : ℕ) : Homotopic (shifted.{u} k) (obstruction k) := by
  let last : Word.{u} := ⟨fun p => obstruction k (displace 1 p.1,p.2),
    by unfold displace; fun_prop⟩
  let H : Homotopy (shifted k) last :=
    { toFun := fun p => (conjugator p.1 p.2.1)⁻¹ *
        obstruction k (displace p.1 p.2.1,p.2.2) * conjugator p.1 p.2.1
      continuous_toFun := by unfold conjugator displace; fun_prop
      map_zero_left := by intro p; simp [conjugator, displace, turn_zero, shifted]
      map_one_left := fun p => disentangle k p.1 p.2 }
  let K : Homotopy (obstruction k) last :=
    { toFun := fun p => obstruction k (displace p.1 p.2.1,p.2.2)
      continuous_toFun := by unfold displace; fun_prop
      map_zero_left := by intro p; simp [displace, turn_zero]
      map_one_left := fun _ => rfl }
  exact ⟨H.trans K.symm⟩

lemma obstruction_succ (k : ℕ) :
    obstruction.{u} (k+1) = shifted k * obstruction 1 := by
  apply ContinuousMap.ext
  rintro ⟨a,h⟩
  change (a ^ (k+1))⁻¹ * h * a ^ (k+1) * h⁻¹ =
    a⁻¹ * ((a ^ k)⁻¹ * h * a ^ k * h⁻¹) * a * ((a ^ 1)⁻¹ * h * a ^ 1 * h⁻¹)
  rw [pow_succ,pow_one,mul_inv_rev]
  group

lemma word_mul {f g : Word.{u}} (h : Homotopic f g) (w : Word.{u}) :
    Homotopic (f*w) (g*w) := by
  let m : Word.{u} := ⟨fun p => p.1 * p.2, by fun_prop⟩
  exact (Homotopic.refl m).comp (h.prodMk (.refl w))

theorem obstruction_power (k : ℕ) :
    Homotopic (obstruction.{u} k) (obstruction 1 ^ k) := by
  induction k with
  | zero =>
    have he : obstruction.{u} 0 = 1 := by
      apply ContinuousMap.ext
      intro p
      simp [obstruction]
    rw [he,pow_zero]
  | succ n ih =>
    rw [obstruction_succ, pow_succ]
    exact word_mul ((shifted_homotopic n).trans ih) _

theorem filling_iff (k : ℕ) : Nonempty (Filling Spin.{u} k) ↔
    Homotopic (1 : Word.{u}) (obstruction 1 ^ k) := by
  constructor
  · rintro ⟨H⟩
    refine Homotopic.trans ?_ (obstruction_power k)
    exact ⟨{ toContinuousMap := H.Cmap
             map_zero_left := fun p => H.center p.1 p.2
             map_one_left := fun p => H.boundary p.1 p.2 }⟩
  · intro h
    obtain ⟨H⟩ := h.trans (obstruction_power k).symm
    exact ⟨⟨H.toContinuousMap, fun a b => H.apply_zero (a,b),
      fun a b => H.apply_one (a,b)⟩⟩

end Clutch

end

noncomputable section

namespace Clutch

open scoped Quaternion unitInterval

universe u

lemma phase_J (a : Spin.{u}) (ha : a ∈ phases) : (raw a).imJ = 0 := by
  obtain ⟨z,rfl⟩ := ha
  exact Quaternion.imJ_coeComplex z.val

def chord (k : ℕ) : C(I × phases.{u},ℍ) where
  toFun p := (1 - (p.1 : ℝ)) • qj + (p.1 : ℝ) • raw (p.2.val ^ k)
  continuous_toFun := by
    have h : Continuous (fun p : I × phases.{u} => raw (p.2.val ^ k)) :=
      raw_cont.comp (continuous_snd.subtype_val.pow _)
    exact ((continuous_const.sub continuous_fst.subtype_val).smul continuous_const).add
      (continuous_fst.subtype_val.smul h)

lemma chord_ne (k : ℕ) (p : I × phases.{u}) : chord k p ≠ 0 := by
  rcases p with ⟨t,z⟩
  change (1 - (t : ℝ)) • qj + (t : ℝ) • raw (z.val ^ k) ≠ 0
  rcases t.property.2.eq_or_lt with ht | ht
  · rw [ht, sub_self, zero_smul, one_smul, zero_add]
    exact norm_ne_zero_iff.mp ((raw_norm _).trans_ne one_ne_zero)
  · intro he
    have h := congrArg (fun q : ℍ => q.imJ) he
    change ((1 - (t : ℝ)) • qj + (t : ℝ) • raw (z.val ^ k)).imJ = 0 at h
    rw [Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imJ_smul,
      phase_J _ (phases.pow_mem z.property k), smul_zero, add_zero,
      show qj.imJ = 1 from rfl, smul_eq_mul, mul_one] at h
    linarith

def capLift (k : ℕ) : C(I × phases.{u},Spin.{u}) where
  toFun p := ULift.up ⟨‖chord k p‖⁻¹ • chord k p, mem_sphere_zero_iff_norm.mpr (by
    have h := norm_pos_iff.mpr (chord_ne k p)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne'])⟩
  continuous_toFun :=
    continuous_uliftUp.comp ((((chord k).continuous.norm.inv₀
      (fun p => norm_ne_zero_iff.mpr (chord_ne k p))).smul (chord k).continuous).subtype_mk _)

lemma lift_south (k : ℕ) (z w : phases.{u}) : capLift k (0,z) = capLift k (0,w) := by
  apply raw_injective
  change ‖chord k (0,z)‖⁻¹ • chord k (0,z) = ‖chord k (0,w)‖⁻¹ • chord k (0,w)
  simp [chord]

lemma lift_north (k : ℕ) (z : phases.{u}) : capLift k (1,z) = z.val ^ k := by
  apply raw_injective
  change ‖chord k (1,z)‖⁻¹ • chord k (1,z) = raw (z.val ^ k)
  have h : chord k (1,z) = raw (z.val ^ k) := by simp [chord]
  rw [h, raw_norm, inv_one, one_smul]

def startAxis : Spin.{u} ⧸ phases := QuotientGroup.mk 1

lemma north_coordinate (k : ℕ) (z : phases.{u}) :
    (startAxis,capLift k (1,z)) = transition phases phase_comm k z (startAxis,1) := by
  refine Prod.ext rfl ?_
  change capLift k (1,z) = 1 * axis phases phase_comm (QuotientGroup.mk 1,z) ^ k
  rw [lift_north,axis_mk]
  simp

def sectionD (k : ℕ) : C(Base phases.{u},Bundle phases.{u} phase_comm k) where
  toFun := Quot.map (fun p => (p.1,p.2,startAxis,capLift k p)) (by
    intro a b h
    cases h with
    | south z w =>
      dsimp only
      rw [lift_south k z w]
      exact Glue.south z w _
    | north z w =>
      dsimp only
      rw [north_coordinate,north_coordinate]
      exact Glue.north z w _)
  continuous_toFun := continuous_quot_map _ (by fun_prop)

def sectionY (k : ℕ) : C(Spin.{u} ⧸ phases, Bundle phases.{u} phase_comm k) :=
  ⟨fun x => Quot.mk _ (0,1,x,1), by fun_prop⟩

lemma project_sectionD (k : ℕ) (b : Base phases.{u}) :
    project phases phase_comm k (sectionD k b) = b := by
  induction b using Quot.inductionOn
  rfl

lemma orbit_sectionD (k : ℕ) (b : Base phases.{u}) :
    orbit phases phase_comm k (sectionD k b) = startAxis := by
  induction b using Quot.inductionOn
  rfl

variable {k : ℕ} (H : Filling Spin.{u} k)

lemma phi_sectionY (x : Spin.{u} ⧸ phases) :
    phi phases phase_comm H (sectionY k x) = sectionY k x := by
  change Quot.mk _ (0,1,cap phases phase_comm H (0,1,x,1)) = _
  rw [cap_zero]
  change Quot.mk _ (0,1,(1 : Spin.{u}) • x,1) = _
  exact congrArg (fun y => Quot.mk (Glue phases phase_comm k) (0,1,y,1))
    (one_smul (Spin.{u}) x)

lemma twist_formula (s : I) (z : phases.{u}) :
    orbit phases phase_comm k (phi phases phase_comm H (sectionD k (Quot.mk _ (s,z)))) =
      QuotientGroup.mk (capLift k (s,z)) := by
  change capLift k (s,z) • (QuotientGroup.mk 1 : Spin ⧸ phases) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

end Clutch

end

noncomputable section

namespace Clutch

open MappingPath CategoryTheory

universe u

abbrev orbitSpace := TopCat.of (Spin.{u} ⧸ phases)
def diskSection (k : ℕ) : sphereBase.{u} ⟶ stage.{u} k := TopCat.ofHom (sectionD k)
def axisSection (k : ℕ) : orbitSpace.{u} ⟶ stage.{u} k := TopCat.ofHom (sectionY k)

variable {k : ℕ} (H : Filling Spin.{u} k)

lemma section_fixed :
    axisSection k ≫ monodromy H = axisSection k := by
  ext x
  exact phi_sectionY H x

lemma axis_fixed (x : (homology 2).obj orbitSpace.{u}) :
    (homology 2).map (monodromy H) ((homology 2).map (axisSection k) x) =
      (homology 2).map (axisSection k) x := by
  have h := congrArg (homology 2).map (section_fixed H)
  rw [Functor.map_comp] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

abbrev Generated (k : ℕ) : Prop :=
  ∀ m : (homology 2).obj (stage.{u} k), ∃ x : (homology 2).obj orbitSpace.{u},
    m = (homology 2).map (diskSection k) ((homology 2).map (r k) m) +
      (homology 2).map (axisSection k) x

abbrev Moved : Prop :=
  ∃ d : (homology 2).obj sphereBase.{u},
    (homology 2).map (monodromy H) ((homology 2).map (diskSection k) d) ≠
      (homology 2).map (diskSection k) d

theorem sections_shear (hg : Generated.{u} k) (hm : Moved H) :
    Nonempty (Shear (r k) (monodromy H)) := by
  obtain ⟨d,hd⟩ := hm
  obtain ⟨x,hx⟩ := Module.Projective.exists_dual_ne_zero ℚ (sub_ne_zero.mpr hd)
  let A := (homology 2).map (monodromy H)
  let D := (homology 2).map (diskSection.{u} k)
  let R := (homology 2).map (r.{u} k)
  refine ⟨⟨x,fun b => x (A (D b) - D b),1,one_ne_zero,?_,⟨d,hx⟩⟩⟩
  intro m
  obtain ⟨y,hy⟩ := hg m
  have e : A m - m = A (D (R m)) - D (R m) := by
    have e' : A m = A (D (R m)) + (homology 2).map (axisSection k) y := by
      exact (congrArg A hy).trans ((map_add A.hom _ _).trans
        (congrArg (A (D (R m)) + ·) (axis_fixed H y)))
    rw [e']
    exact (congrArg (fun z => A (D (R m)) + (homology 2).map (axisSection k) y - z) hy).trans
      (add_sub_add_right_eq_sub _ _ _)
  change x (A m) = x m + 1 * x (A (D (R m)) - D (R m))
  rw [one_mul, ← e, map_sub]
  abel

theorem reduction_sections (e : TowerComparison H) (W : Boundaries H)
    (hg : Generated.{u} k) (hm : Moved H) : ¬ Claim.{u} :=
  reduction_tower H e W (sections_shear H hg hm).some

end Clutch

end

noncomputable section

namespace Clutch.Telescope

open scoped unitInterval
open ContinuousMap MappingPath

universe u

variable {M D X : Type u} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace X]

variable {Y : Type u} [TopologicalSpace Y]

def CanLift (q : C(Y,X)) (r : C(X,D)) : Prop :=
  ∀ {Z : Type u} [TopologicalSpace Z] (A : C(I × Z,X))
    (_ : ∀ t z, r (A (t,z)) = r (A (0,z)))
    (a : C(Z,Y)) (_ : ∀ z, q (a z) = A (0,z)),
    ∃ F : C(I × Z,Y), (∀ z, F (0,z) = a z) ∧ ∀ t z, q (F (t,z)) = A (t,z)

def Linked (q : C(Y,X)) (a b : C(M,Y)) : Prop :=
  ∃ F : Homotopy a b, ∀ t m, q (F (t,m)) = q (a m)

variable {q : C(Y,X)} {r : C(X,D)} {a b c : C(M,Y)}

lemma Linked.symm (h : Linked q a b) : Linked q b a := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F.symm, fun t m => (hF (unitInterval.symm t) m).trans ?_⟩
  simpa using (hF 1 m).symm

lemma Linked.trans (h : Linked q a b) (k : Linked q b c) : Linked q a c := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := k
  refine ⟨F.trans G, fun t m => ?_⟩
  rw [Homotopy.trans_apply]
  split
  · exact hF _ _
  · exact (hG _ _).trans (by simpa using hF 1 m)

lemma Linked.pull (h : Linked q a b) (g : C(M,M)) :
    Linked q (a.comp g) (b.comp g) := by
  obtain ⟨F,hF⟩ := h
  exact ⟨{ toFun := fun z => F (z.1,g z.2)
           continuous_toFun := by fun_prop
           map_zero_left := fun m => F.apply_zero _
           map_one_left := fun m => F.apply_one _ }, fun t m => hF t (g m)⟩

def slice {Z : Type u} [TopologicalSpace Z] (F : C(I × M,Z)) (t : I) : C(M,Z) :=
  ⟨fun m => F (t,m), F.continuous.comp (continuous_const.prodMk continuous_id)⟩

lemma carry (L : CanLift q r) (F G : C(I × M,Y))
    (hr : ∀ t m, r (q (F (t,m))) = r (q (F (0,m))))
    (he : ∀ t m, q (G (t,m)) = q (F (t,m)))
    (h : Linked q (slice F 0) (slice G 0)) :
    Linked q (slice F 1) (slice G 1) := by
  let B : C(I × (I × M),X) :=
    ⟨fun z => q (F (clip ((z.2.1 : ℝ) + z.1),z.2.2)), by fun_prop⟩
  let Z := {z : (I × M) × Y // q z.2 = q (F z.1)}
  let A : C(I × Z,X) := ⟨fun z => B (z.1,z.2.val.1), B.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)⟩
  obtain ⟨P,hP,hQ⟩ := L A (fun _ z => (hr _ z.val.1.2).trans (hr _ _).symm)
    ⟨fun z => z.val.2, continuous_subtype_val.snd⟩ (by
      intro z
      change q z.val.2 = q (F (clip ((z.val.1.1 : ℝ) + (0 : I)),z.val.1.2))
      rw [show ((0 : I) : ℝ) = 0 from rfl, add_zero, clip_val]
      exact z.property)
  let R : C(Z,Y) := ⟨fun z => P (unitInterval.symm z.val.1.1,z), P.continuous.comp ((unitInterval.continuous_symm.comp continuous_subtype_val.fst.fst).prodMk continuous_id)⟩
  have hR (z : Z) : q (R z) = q (F (1,z.val.1.2)) := by
    refine (hQ _ z).trans ?_
    change q (F (clip ((z.val.1.1 : ℝ) + (1 - z.val.1.1)),z.val.1.2)) = _
    rw [add_sub_cancel, clip_one]
  have hT (m : M) (y : Y) (hy : q y = q (F (1,m))) : R ⟨((1,m),y),hy⟩ = y := by
    change P (unitInterval.symm 1,_) = _
    rw [unitInterval.symm_one]
    exact hP _
  let lift (U : C(I × M,Y)) (hU : ∀ t m, q (U (t,m)) = q (F (t,m))) : C(I × M,Y) :=
    ⟨fun z => R ⟨(z,U z),hU _ _⟩, R.continuous.comp ((continuous_id.prodMk U.continuous).subtype_mk _)⟩
  have join (U : C(I × M,Y)) (hU : ∀ t m, q (U (t,m)) = q (F (t,m))) :
      Linked q (slice (lift U hU) 0) (slice U 1) := by
    refine ⟨{ toContinuousMap := lift U hU
              map_zero_left := fun _ => rfl
              map_one_left := fun m => hT m _ _ }, fun t m => ?_⟩
    exact (hR ⟨((t,m),U (t,m)),hU _ _⟩).trans (hR ⟨((0,m),U (0,m)),hU _ _⟩).symm
  refine (join F (fun _ _ => rfl)).symm.trans (Linked.trans ?_ (join G he))
  obtain ⟨K,hK⟩ := h
  refine ⟨{ toFun := fun z => R ⟨((0,z.2),K z),hK _ _⟩
            continuous_toFun := R.continuous.comp
              (((continuous_const.prodMk continuous_snd).prodMk K.continuous).subtype_mk _)
            map_zero_left := ?_
            map_one_left := ?_ }, fun t m => ?_⟩
  · intro m
    exact congrArg R (Subtype.ext (Prod.ext rfl (K.apply_zero m)))
  · intro m
    exact congrArg R (Subtype.ext (Prod.ext rfl (K.apply_one m)))
  · exact (hR ⟨((0,m),K (t,m)),hK _ _⟩).trans (hR ⟨((0,m),F (0,m)),rfl⟩).symm

end Clutch.Telescope

end

noncomputable section

namespace Clutch.Telescope

open scoped unitInterval
open ContinuousMap MappingPath

universe u

variable {M D X : Type u} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace X]

variable {Y : Type u} [TopologicalSpace Y]
variable {q : C(Y,X)} {r : C(X,D)} {p : C(M,D)}

lemma Linked.refl (a : C(M,Y)) : Linked q a a :=
  ⟨ContinuousMap.Homotopy.refl a, fun _ _ => rfl⟩

lemma factor (L : CanLift q r) (e : OverEquiv p p)
    (w : C(M,X)) (hw : ∀ m, r (w m) = p m)
    (a : C(M,Y)) (ha : ∀ m, q (a m) = w (e.toMap m)) :
    ∃ b : C(M,Y), (∀ m, q (b m) = w m) ∧ Linked q a (b.comp e.toMap) := by
  let A : C(I × M,X) := ⟨fun z => w (e.right z), by fun_prop⟩
  have hA (t : I) (m : M) : r (A (t,m)) = p m :=
    (hw _).trans (e.overRight t m)
  obtain ⟨B,hB,hQ⟩ := L A (fun t m => (hA t m).trans (hA 0 m).symm)
    (a.comp e.fromMap) (fun m => (ha _).trans (congrArg w (e.right.apply_zero m).symm))
  let b := slice B 1
  have hb (m : M) : q (b m) = w m :=
    (hQ 1 m).trans (congrArg w (e.right.apply_one m))
  refine ⟨b,hb,?_⟩
  let F : C(I × M,Y) := ⟨fun z => B (unitInterval.symm z.1,z.2), by fun_prop⟩
  let G : C(I × M,Y) := ⟨fun z => b (e.right.symm z), by fun_prop⟩
  have hF (t : I) (m : M) : q (F (t,m)) = w (e.right.symm (t,m)) :=
    hQ (unitInterval.symm t) m
  have h0 : slice F 0 = slice G 0 := by
    apply ContinuousMap.ext
    intro m
    change B (unitInterval.symm 0,m) = b (e.right.symm (0,m))
    rw [unitInterval.symm_zero, Homotopy.apply_zero]
    rfl
  have h1 := carry L F G
    (fun t m => ((congrArg r (hF t m)).trans (hA _ m)).trans
      ((congrArg r (hF 0 m)).trans (hA _ m)).symm)
    (fun t m => (hb _).trans (hF t m).symm) (by rw [h0]; exact .refl _)
  have f1 : slice F 1 = a.comp e.fromMap := by
    apply ContinuousMap.ext
    intro m
    change B (unitInterval.symm 1,m) = _
    rw [unitInterval.symm_one, hB]
  have g1 : slice G 1 = (b.comp e.toMap).comp e.fromMap :=
    ContinuousMap.ext fun m => congrArg b (e.right.symm.apply_one m)
  rw [f1,g1] at h1
  let U : C(I × M,Y) := ⟨fun z => a (e.left z), by fun_prop⟩
  let V : C(I × M,Y) := ⟨fun z => b (e.toMap (e.left z)), by fun_prop⟩
  have hu (t : I) (m : M) : r (q (U (t,m))) = p m :=
    (congrArg r (ha _)).trans ((hw _).trans ((e.overTo _).trans (e.overLeft t m)))
  have hh : Linked q (slice U 0) (slice V 0) := by
    have eu : slice U 0 = (a.comp e.fromMap).comp e.toMap :=
      ContinuousMap.ext fun m => congrArg a (e.left.apply_zero m)
    have ev : slice V 0 = ((b.comp e.toMap).comp e.fromMap).comp e.toMap :=
      ContinuousMap.ext fun m => congrArg (b.comp e.toMap) (e.left.apply_zero m)
    rw [eu,ev]
    exact h1.pull _
  have last := carry L U V (fun t m => (hu t m).trans (hu 0 m).symm)
    (fun t m => (hb _).trans (ha (e.left (t,m))).symm) hh
  have eu : slice U 1 = a :=
    ContinuousMap.ext fun m => congrArg a (e.left.apply_one m)
  have ev : slice V 1 = b.comp e.toMap :=
    ContinuousMap.ext fun m => congrArg (b.comp e.toMap) (e.left.apply_one m)
  rwa [eu,ev] at last

end Clutch.Telescope

end

noncomputable section

namespace Clutch.Telescope

open scoped unitInterval
open ContinuousMap MappingPath

universe u

variable {M D X : Type u} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace X]

open Topology

lemma quotient_line {f : M → X} (hf : IsQuotientMap f) :
    IsQuotientMap (fun z : M × ℝ => (f z.1,z.2)) := by
  refine ⟨isCoinducing_iff.mpr fun s => ?_, ?_⟩
  · rw [isOpen_iff_continuous_mem,isOpen_iff_continuous_mem]
    exact ⟨fun h => hf.continuous_lift_prod_left h,
      fun h => h.comp ((hf.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  · rintro ⟨x,t⟩
    obtain ⟨m,rfl⟩ := hf.surjective x
    exact ⟨(m,t),rfl⟩

lemma quotient_closed {f : M → X} (hf : IsQuotientMap f) {s : Set X} (hs : IsClosed s) :
    IsQuotientMap (s.restrictPreimage f) := by
  refine ⟨isCoinducing_iff_isClosed.mpr fun t => ?_, hf.surjective.restrictPreimage s⟩
  rw [hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    ← hf.isCoinducing.isClosed_preimage,
    (hs.preimage hf.continuous).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    Set.image_val_preimage_restrictPreimage]

lemma wrap_diff (t : ℝ) (s : I) :
    wrap t = Quot.mk Ends s ↔ t - s ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  rw [← wrap_val]
  change loopEquiv (t : Period) = loopEquiv ((s : ℝ) : Period) ↔ _
  rw [loopEquiv.injective.eq_iff, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]

lemma wrap_sum (n : ℤ) (s : I) : wrap (n + (s : ℝ)) = Quot.mk Ends s := by
  rw [wrap_diff,add_sub_cancel_right,AddSubgroup.mem_zmultiples_iff]
  exact ⟨n, by simp⟩

variable {p : C(M,D)} (e : OverEquiv p p)

abbrev Space := Tower (torusMap p e.toMap e.overTo)
abbrev base := towerBase (torusMap p e.toMap e.overTo)

def strip (n : ℤ) : C(I × M,Space e) where
  toFun z := ⟨(Quot.mk _ (z.2,z.1),(n : ℝ) + z.1),wrap_sum n z.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_quot_mk.comp continuous_swap).prodMk
      (continuous_const.add continuous_fst.subtype_val)

def face (n : ℤ) : C(M,Space e) :=
  ⟨fun m => strip e n (0,m), by fun_prop⟩

lemma seam (n : ℤ) (m : M) : strip e n (1,m) = face e (n+1) (e.toMap m) := by
  refine Subtype.ext (Prod.ext (Quot.sound (Seam.glue m)) ?_)
  change (n : ℝ) + 1 = ((n+1 : ℤ) : ℝ) + 0
  simp

lemma chart_exists (z : Space e) : ∃ n t m, z = strip e n (t,m) := by
  rcases z with ⟨⟨w,t⟩,h⟩
  induction w using Quot.inductionOn with
  | _ x =>
    rcases x with ⟨m,s⟩
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp ((wrap_diff t s).mp h)
    refine ⟨n,s,m,Subtype.ext (Prod.ext rfl ?_)⟩
    change t = (n : ℝ) + s
    simpa using (eq_sub_iff_add_eq.mp hn).symm

lemma continuous_charts {f : Space e → X}
    (h : ∀ n, Continuous (fun z => f (strip e n z))) : Continuous f := by
  let S : Set (Torus e.toMap × ℝ) :=
    {z | wrap z.2 = (torusMap p e.toMap e.overTo z.1).1}
  have ht : T2Space Loop := loopEquiv.t2Space
  have hs : IsClosed S := isClosed_eq (wrap.continuous.comp continuous_snd)
    ((torusMap p e.toMap e.overTo).continuous.comp continuous_fst).fst
  let g := fun z : (M × I) × ℝ => (Quot.mk (Seam e.toMap) z.1,z.2)
  have hg : IsQuotientMap g := quotient_line isQuotientMap_quot_mk
  apply (quotient_closed hg hs).continuous_iff.mpr
  let d : C(↥(g ⁻¹' S),AddSubgroup.zmultiples (1 : ℝ)) :=
    ⟨fun z => ⟨z.val.2 - z.val.1.2, (wrap_diff _ _).mp z.property⟩,
      (continuous_subtype_val.snd.sub continuous_subtype_val.fst.snd.subtype_val).subtype_mk _⟩
  let W : AddSubgroup.zmultiples (1 : ℝ) × (I × M) → X :=
    fun z => f (strip e ⌊z.1.val⌋ z.2)
  have hW : Continuous W := continuous_prod_of_discrete_left.mpr fun a => h ⌊a.val⌋
  refine (hW.comp (d.continuous.prodMk
    (continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.fst.fst))).congr ?_
  intro z
  apply congrArg f
  refine Subtype.ext (Prod.ext rfl ?_)
  change (⌊(d z).val⌋ : ℝ) + z.val.1.2 = z.val.2
  have he : (⌊(d z).val⌋ : ℝ) = (d z).val := by
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (d z).property
    rw [← hn]
    simp
  rw [he]
  exact sub_add_cancel _ _

end Clutch.Telescope

end

noncomputable section

namespace Clutch.Telescope

open scoped unitInterval
open ContinuousMap MappingPath

universe u

variable {M D X : Type u} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace X]

variable {p : C(M,D)} (e : OverEquiv p p)

def paste (F : ℤ → C(I × M,X))
    (h : ∀ n m, F n (1,m) = F (n+1) (0,e.toMap m)) : C(Space e,X) where
  toFun z := Quot.lift (fun x : M × I => fun t : ℝ => F ⌊t - x.2⌋ (x.2,x.1))
    (by
      intro a b hab
      cases hab with
      | glue m =>
        funext t
        change F ⌊t - 1⌋ (1,m) = F ⌊t - 0⌋ (0,e.toMap m)
        rw [h,Int.floor_sub_one,sub_add_cancel,sub_zero]) z.val.1 z.val.2
  continuous_toFun := by
    apply continuous_charts e
    intro n
    refine (F n).continuous.congr ?_
    rintro ⟨s,m⟩
    change F n (s,m) = F ⌊(n : ℝ) + s - s⌋ (s,m)
    rw [add_sub_cancel_right, Int.floor_intCast]

lemma paste_strip (F : ℤ → C(I × M,X))
    (h : ∀ n m, F n (1,m) = F (n+1) (0,e.toMap m)) (n : ℤ) (t : I) (m : M) :
    paste e F h (strip e n (t,m)) = F n (t,m) := by
  change F ⌊(n : ℝ) + t - t⌋ (t,m) = _
  rw [add_sub_cancel_right, Int.floor_intCast]

def delay : C(I,I) := ⟨fun t => clip (2 * (t : ℝ)), by fun_prop⟩

lemma delay_zero : delay 0 = 0 := by simp [delay,clip_zero]

lemma delay_last {t : I} (h : 1 ≤ 2 * (t : ℝ)) : delay t = 1 :=
  Set.projIcc_of_right_le zero_le_one h

lemma delay_one : delay 1 = 1 := delay_last (by norm_num)

def paused (n : ℤ) : C(I × M,Space e) :=
  ⟨fun z => strip e n (delay z.1,z.2), by fun_prop⟩

lemma unpause (a : C(Space e,Space e))
    (ha : ∀ n t m, a (strip e n (t,m)) = paused e n (t,m)) :
    ∃ K : Homotopy a (ContinuousMap.id _), ∀ t x, base e (K (t,x)) = base e x := by
  let T : C(I × I,I) :=
    ⟨fun z => Set.Icc.convexComb (delay z.1) z.1 z.2, Set.Icc.continuous_convexComb_prod.comp
      ((delay.continuous.comp continuous_fst).prodMk (continuous_fst.prodMk continuous_snd))⟩
  let F (n : ℤ) : C(I × M,C(I,Space e)) := ContinuousMap.curry
    ⟨fun z => strip e n (T (z.1.1,z.2),z.1.2), by fun_prop⟩
  have h (n : ℤ) (m : M) : F n (1,m) = F (n+1) (0,e.toMap m) := by
    apply ContinuousMap.ext
    intro t
    change strip e n (Set.Icc.convexComb (delay 1) 1 t,m) =
      strip e (n+1) (Set.Icc.convexComb (delay 0) 0 t,e.toMap m)
    rw [delay_one, delay_zero, Set.Icc.convexComb_eq, Set.Icc.convexComb_eq]
    exact seam e n m
  refine ⟨{ toFun := fun z => paste e F h z.2 z.1
            continuous_toFun := ((paste e F h).continuous.comp continuous_snd).eval continuous_fst
            map_zero_left := ?_
            map_one_left := ?_ }, ?_⟩
  · intro x
    obtain ⟨n,t,m,rfl⟩ := chart_exists e x
    rw [paste_strip,ha]
    exact congrArg (fun s => strip e n (s,m)) (Set.Icc.convexComb_zero (delay t) t)
  · intro x
    obtain ⟨n,t,m,rfl⟩ := chart_exists e x
    rw [paste_strip]
    exact congrArg (fun s => strip e n (s,m)) (Set.Icc.convexComb_one (delay t) t)
  · intro t x
    obtain ⟨n,s,m,rfl⟩ := chart_exists e x
    change base e (paste e F h (strip e n (s,m)) t) = _
    rw [paste_strip]
    rfl

end Clutch.Telescope

end

noncomputable section

namespace Clutch.Telescope

open scoped unitInterval
open ContinuousMap MappingPath

universe u

variable {M D X : Type u} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace X]

variable {p : C(M,D)} {r : C(X,D)} (i : C(M,X))

abbrev Anchored (p : C(M,D)) (r : C(X,D)) (i : C(M,X)) :=
  {z : M × C(I,X) // z.2 0 = i z.1 ∧ ∀ t, r (z.2 t) = p z.1}

def tip (p : C(M,D)) (r : C(X,D)) (i : C(M,X)) : C(Anchored p r i,X) :=
  ⟨fun z => z.val.2 1, continuous_subtype_val.snd.eval continuous_const⟩

def still (hi : ∀ m, r (i m) = p m) : C(M,Anchored p r i) where
  toFun m := ⟨(m,.const _ (i m)),rfl,fun _ => hi m⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_id.prodMk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact i.continuous.comp continuous_fst

lemma tip_lift (p : C(M,D)) (r : C(X,D)) (i : C(M,X)) : CanLift (tip p r i) r := by
  intro Z _ A hA a ha
  let g : C(Z,C(I,X)) := ⟨fun z => (a z).val.2,a.continuous.subtype_val.snd⟩
  let H : C(Z × I,X) := ⟨fun z => A z.swap,A.continuous.comp continuous_swap⟩
  have e (z : Z) : g z 1 = H (z,0) := ha z
  let W := MappingPath.append g H e
  have hW (t : I) (z : Z) (s : I) : r (W (z,t) s) = p (a z).val.1 := by
    have hg (v : I) : r (g z v) = p (a z).val.1 := (a z).property.2 v
    have hH (v : I) : r (H (z,v)) = p (a z).val.1 :=
      (hA v z).trans ((congrArg r (ha z)).symm.trans (hg 1))
    simp only [W, MappingPath.append, curry_apply, coe_mk]
    split
    · exact hg _
    · exact hH _
  refine ⟨⟨fun z => ⟨((a z.2).val.1,W z.swap),
    (append_start g H e _ _).trans (a z.2).property.1,hW z.1 z.2⟩,
      (((a.continuous.comp continuous_snd).subtype_val.fst).prodMk
        (W.continuous.comp continuous_swap)).subtype_mk _⟩,?_,?_⟩
  · exact fun z => Subtype.ext (Prod.ext rfl (append_initial g H e z))
  · exact fun t z => append_end g H e z t

lemma retract_of_anchor (hi : ∀ m, r (i m) = p m)
    (a : C(X,Anchored p r i)) (ha : ∀ m, (a (i m)).val.1 = m)
    (K : Homotopy ((tip p r i).comp a) (ContinuousMap.id X))
    (hK : ∀ t x, r (K (t,x)) = r x) : Nonempty (OverEquiv r p) := by
  let f : C(X,M) := ⟨fun x => (a x).val.1,a.continuous.subtype_val.fst⟩
  have hf (x : X) : p (f x) = r x := by
    refine ((a x).property.2 1).symm.trans ?_
    exact (congrArg r (K.apply_zero x)).symm.trans (hK 0 x)
  let F : Homotopy (i.comp f) ((tip p r i).comp a) :=
    { toFun := fun z => (a z.2).val.2 z.1
      continuous_toFun := (a.continuous.comp continuous_snd).subtype_val.snd.eval continuous_fst
      map_zero_left := fun x => (a x).property.1
      map_one_left := fun _ => rfl }
  let J : Homotopy (f.comp i) (ContinuousMap.id M) := {
    toFun := fun z => z.2
    continuous_toFun := continuous_snd
    map_zero_left := fun m => (ha m).symm
    map_one_left := fun _ => rfl }
  refine ⟨⟨f,i,hf,hi,F.trans K,J,?_,?_⟩⟩
  · intro t x
    rw [Homotopy.trans_apply]
    split
    · exact ((a x).property.2 _).trans (hf x)
    · exact hK _ _
  · intro t m
    rfl

end Clutch.Telescope

end

noncomputable section

namespace Clutch.Telescope

universe u

lemma integer_chain {A : Type u} (P : ℤ → A → Prop) (R : ℤ → A → A → Prop)
    (up : ∀ n a, P n a → ∃ b, P (n+1) b ∧ R n a b)
    (down : ∀ n b, P (n+1) b → ∃ a, P n a ∧ R n a b)
    (a : A) (ha : P 0 a) :
    ∃ f : ℤ → A, f 0 = a ∧ ∀ n, R n (f n) (f (n+1)) := by
  let pos : ∀ i : ℕ, {b // P i b} :=
    Nat.rec ⟨a,ha⟩ (fun i b => ⟨(up i b.val b.property).choose,
      (up i b.val b.property).choose_spec.1⟩)
  have step (i : ℕ) (b : {b // P (-(i : ℤ)) b}) :
      ∃ c, P (-((i+1 : ℕ) : ℤ)) c ∧ R (-((i+1 : ℕ) : ℤ)) c b.val := by
    apply down
    rw [show -((i+1 : ℕ) : ℤ) + 1 = -(i : ℤ) by omega]
    exact b.property
  let neg : ∀ i : ℕ, {b // P (-(i : ℤ)) b} :=
    Nat.rec ⟨a,ha⟩ (fun i b => ⟨(step i b).choose,(step i b).choose_spec.1⟩)
  let f : ℤ → A
    | .ofNat i => (pos i).val
    | .negSucc i => (neg (i+1)).val
  have hf (i : ℕ) : f (-(i : ℤ)) = (neg i).val := by cases i <;> rfl
  refine ⟨f,rfl,?_⟩
  intro n
  cases n with
  | ofNat i => exact (up i _ (pos i).property).choose_spec.2
  | negSucc i =>
    rw [show Int.negSucc i + 1 = -(i : ℤ) by omega, hf]
    exact (step i (neg i)).choose_spec.2


variable {M D X : Type u} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace X]

open scoped unitInterval
open ContinuousMap MappingPath

variable {p : C(M,D)} (e : OverEquiv p p)
variable {Y : Type u} [TopologicalSpace Y] (q : C(Y,Space e))

def OnFace (n : ℤ) (a : C(M,Y)) : Prop := ∀ m, q (a m) = face e n m

def Across (n : ℤ) (a b : C(M,Y)) : Prop :=
  ∃ F : C(I × M,Y), (∀ t m, q (F (t,m)) = paused e n (t,m)) ∧
    (∀ m, F (0,m) = a m) ∧ ∀ m, F (1,m) = b (e.toMap m)

lemma advance (L : CanLift q (base e)) (n : ℤ) (a : C(M,Y)) (ha : OnFace e q n a) :
    ∃ b, OnFace e q (n+1) b ∧ Across e q n a b := by
  obtain ⟨F,h0,hF⟩ := L (strip e n) (fun _ _ => rfl) a ha
  obtain ⟨b,hb,⟨G,hG⟩⟩ := factor L e (face e (n+1)) (fun _ => rfl)
    (slice F 1) (fun m => (hF 1 m).trans (seam e n m))
  let K : C(I × M,Y) :=
    { toFun := fun z => if 2 * (z.1 : ℝ) ≤ 1 then F (delay z.1,z.2)
        else G (clip (2 * (z.1 : ℝ) - 1),z.2)
      continuous_toFun := by
        refine continuous_if_le (by fun_prop) continuous_const
          (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop)) ?_
        intro z hz
        rw [hz,sub_self,clip_zero,G.apply_zero,delay_last hz.ge]
        rfl }
  refine ⟨b,hb,K,?_,?_,?_⟩
  · intro t m
    simp only [K,coe_mk]
    split
    · exact hF _ _
    · rename_i h
      change _ = strip e n (delay t,m)
      rw [delay_last (le_of_not_ge h)]
      exact (hG _ m).trans (hF 1 m)
  · intro m
    simp [K,delay_zero,h0]
  · intro m
    have h : ¬ (2 : ℝ) ≤ 1 := by norm_num
    have h' : (2 : ℝ) - 1 = 1 := by norm_num
    simp [K,h,h',clip_one]

lemma retreat (L : CanLift q (base e)) (n : ℤ) (b : C(M,Y)) (hb : OnFace e q (n+1) b) :
    ∃ a, OnFace e q n a ∧ Across e q n a b := by
  let W : C(I × M,Space e) := ⟨fun z => paused e n (unitInterval.symm z.1,z.2), by fun_prop⟩
  obtain ⟨F,h0,hF⟩ := L W (fun _ _ => rfl) (b.comp e.toMap) (by
    intro m
    change q (b (e.toMap m)) = strip e n (delay (unitInterval.symm 0),m)
    rw [unitInterval.symm_zero,delay_one,seam,hb])
  refine ⟨slice F 1,?_,⟨fun z => F (unitInterval.symm z.1,z.2), by fun_prop⟩,?_,?_,?_⟩
  · intro m
    refine (hF 1 m).trans ?_
    change strip e n (delay (unitInterval.symm 1),m) = _
    rw [unitInterval.symm_one,delay_zero]
    rfl
  · intro t m
    refine (hF _ m).trans ?_
    change paused e n (unitInterval.symm (unitInterval.symm t),m) = _
    rw [unitInterval.symm_symm]
  · intro m
    simp [slice]
  · intro m
    simp [h0]

end Clutch.Telescope

end

noncomputable section

namespace Clutch.Telescope

open scoped unitInterval
open ContinuousMap MappingPath

universe u

variable {M D X : Type u} [TopologicalSpace M] [TopologicalSpace D] [TopologicalSpace X]

variable {p : C(M,D)} (e : OverEquiv p p)
variable {Y : Type u} [TopologicalSpace Y] (q : C(Y,Space e))

theorem extend_all (L : CanLift q (base e)) (a : C(M,Y)) (ha : OnFace e q 0 a) :
    ∃ g : C(Space e,Y), (∀ m, g (face e 0 m) = a m) ∧
      ∀ n t m, q (g (strip e n (t,m))) = paused e n (t,m) := by
  obtain ⟨f,hf,h⟩ := integer_chain (OnFace e q) (Across e q)
    (advance e q L) (retreat e q L) a ha
  unfold Across at h
  choose F hF h0 h1 using h
  have glue (n : ℤ) (m : M) : F n (1,m) = F (n+1) (0,e.toMap m) :=
    (h1 n m).trans (h0 _ _).symm
  refine ⟨paste e F glue,?_,?_⟩
  · intro m
    exact (paste_strip e F glue 0 0 m).trans ((h0 0 m).trans (DFunLike.congr_fun hf m))
  · intro n t m
    rw [paste_strip]
    exact hF _ _ _

theorem comparison : Nonempty (OverEquiv (base e) p) := by
  let i := face e 0
  have hi (m : M) : base e (i m) = p m := rfl
  let a := still i hi
  obtain ⟨g,hg,h⟩ := extend_all e _ (tip_lift p (base e) i) a (fun _ => rfl)
  obtain ⟨K,hK⟩ := unpause e ((tip p (base e) i).comp g) h
  exact retract_of_anchor i hi g (fun m => congrArg (fun z => z.val.1) (hg m)) K hK

end Clutch.Telescope

namespace Clutch

open MappingPath

universe u

theorem telescope : TelescopeLemma.{u} := fun _ e => Telescope.comparison e

variable {k : ℕ} (H : Filling Spin.{u} k)

theorem tower_comparison : Nonempty (TowerComparison H) :=
  comparison_of_telescope H telescope

theorem full_fibres (b : target.{u}) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥{z : total (f H) | endpoint (f H) z = b} model.{u}) :=
  candidate_fibres H (tower_comparison H).some b

theorem reduction_homology (W : Boundaries H) (hg : Generated.{u} k) (hm : Moved H) :
    ¬ Claim.{u} :=
  reduction_sections H (tower_comparison H).some W hg hm

end Clutch

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

variable {A B R : ModuleCat.{u} ℚ}

lemma primitive (i : ℤ → (R ⟶ A)) :
    ∃ j : ℤ → (R ⟶ A), j 0 = 0 ∧ ∀ n, j (n+1) = j n + i n := by
  obtain ⟨f,hf,h⟩ := Telescope.integer_chain (A := R ⟶ A) (fun _ _ => True)
    (fun n a b => b = a + i n)
    (fun n a _ => ⟨a + i n,trivial,rfl⟩)
    (fun n b _ => ⟨b - i n,trivial,(sub_add_cancel _ _).symm⟩) 0 trivial
  exact ⟨f,hf,h⟩

lemma telescope_identity (d : A ⟶ A) (i j : ℤ → (R ⟶ A))
    (hd : ∀ n, i n ≫ d = i (n+1) - i n)
    (h0 : j 0 = 0) (hj : ∀ n, j (n+1) = j n + i n) (n : ℤ) :
    j n ≫ d + i 0 = i n := by
  have step (k : ℤ) : j (k+1) ≫ d + i 0 = i (k+1) ↔ j k ≫ d + i 0 = i k := by
    rw [hj,Preadditive.add_comp,hd]
    constructor <;> intro h
    · calc
        _ = j k ≫ d + (i (k+1) - i k) + i 0 - (i (k+1) - i k) := by abel
        _ = _ := by rw [h]; abel
    · rw [add_right_comm, h]
      abel
  induction n using Int.induction_on with
  | zero => rw [h0,zero_comp,zero_add]
  | succ n ih => exact (step _).mpr ih
  | pred n ih => exact (step _).mp (by rw [sub_add_cancel]; exact ih)

lemma split {α β : Type u} (d : A ⟶ A) (g : A ⟶ B) (h : d ≫ g = 0)
    (i : α → (R ⟶ A)) (j : β → (R ⟶ B)) (e : β × ℤ ≃ α)
    (shift : ∀ b n, i (e (b,n)) ≫ d = i (e (b,n+1)) - i (e (b,n)))
    (proj : ∀ b n, i (e (b,n)) ≫ g = j b)
    (di : ∀ v : α → (R ⟶ A), ∃ f : A ⟶ A, ∀ a, i a ≫ f = v a)
    (dj : ∀ v : β → (R ⟶ A), ∃ f : B ⟶ A, ∀ b, j b ≫ f = v b)
    (ei : ∀ f g : A ⟶ A, (∀ a, i a ≫ f = i a ≫ g) → f = g)
    (ej : ∀ f g : B ⟶ B, (∀ b, j b ≫ f = j b ≫ g) → f = g) :
    (ShortComplex.mk d g h).ShortExact := by
  choose u hu0 hu using fun b : β => primitive (fun n => i (e (b,n)))
  obtain ⟨r,hr⟩ := di (fun a => u (e.symm a).1 (e.symm a).2)
  obtain ⟨s,hs⟩ := dj (fun b => i (e (b,0)))
  have hr' (b : β) (n : ℤ) : i (e (b,n)) ≫ r = u b n := by
    rw [hr,e.symm_apply_apply]
  have dr : d ≫ r = 𝟙 _ := by
    apply ei
    intro a
    obtain ⟨⟨b,n⟩,rfl⟩ := e.surjective a
    rw [← Category.assoc,shift,Preadditive.sub_comp,hr',hr',hu,Category.comp_id]
    abel
  refine ShortComplex.Splitting.shortExact
    { r := r
      s := s
      f_r := dr
      s_g := ?_
      id := ?_ }
  · change s ≫ g = 𝟙 _
    apply ej
    intro b
    rw [← Category.assoc,hs,proj,Category.comp_id]
  · change r ≫ d + g ≫ s = 𝟙 _
    apply ei
    intro a
    obtain ⟨⟨b,n⟩,rfl⟩ := e.surjective a
    rw [Preadditive.comp_add,← Category.assoc,hr',← Category.assoc,proj,hs,Category.comp_id]
    exact telescope_identity d (fun k => i (e (b,k))) (u b) (shift b) (hu0 b) (hu b) n

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

variable {X D : Type u} [TopologicalSpace X] [TopologicalSpace D] (a : C(X,Loop × D))

lemma wrap_sub (x y : ℝ) : wrap x = wrap y ↔ ∃ n : ℤ, (n : ℝ) = x - y := by
  change loopEquiv (x : Period) = loopEquiv (y : Period) ↔ _
  rw [loopEquiv.injective.eq_iff, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

def translate (n : ℤ) : C(Tower a,Tower a) where
  toFun z := ⟨(z.val.1,(n : ℝ) + z.val.2),
    ((wrap_sub _ _).mpr ⟨n,(add_sub_cancel_right _ _).symm⟩).trans z.property⟩
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    (continuous_const.add continuous_subtype_val.snd)).subtype_mk _

def projectDown : C(Tower a,X) := ⟨fun z => z.val.1,continuous_subtype_val.fst⟩

abbrev simplex (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))

lemma lift_exists {n : ℕ} (b : C(simplex n,X)) :
    ∃ c : C(simplex n,Tower a), (projectDown a).comp c = b := by
  let f : C(simplex n,Loop) := ⟨fun t => (a (b t)).1, by fun_prop⟩
  let t : simplex n := ⟨_,single_mem_stdSimplex ℝ 0⟩
  have : ContractibleSpace (simplex n) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_,t.property⟩
  have : LocallyPathConnectedSpace (simplex n) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  obtain ⟨y,hy⟩ := wrap_surjective (f t)
  obtain ⟨g,⟨_,hg⟩,_⟩ := wrap_covers.existsUnique_continuousMap_lifts f t y hy
  exact ⟨⟨fun s => ⟨(b s,g s),congrFun hg s⟩,
    (b.continuous.prodMk g.continuous).subtype_mk _⟩,ContinuousMap.ext fun _ => rfl⟩

lemma translate_unique {n : ℕ} (b c : C(simplex n,Tower a))
    (h : (projectDown a).comp b = (projectDown a).comp c) :
    ∃! k : ℤ, (translate a k).comp b = c := by
  let t : simplex n := ⟨_,single_mem_stdSimplex ℝ 0⟩
  have hp (s : simplex n) : (b s).val.1 = (c s).val.1 := DFunLike.congr_fun h s
  have hw (s : simplex n) : wrap (c s).val.2 = wrap (b s).val.2 := by
    rw [(c s).property,(b s).property,hp]
  obtain ⟨k,hk⟩ := (wrap_sub _ _).mp (hw t)
  have ht : (k : ℝ) + (b t).val.2 = (c t).val.2 := eq_sub_iff_add_eq.mp hk
  refine ⟨k,?_,?_⟩
  · have e : (fun s => (translate a k (b s)).val.2) = fun s => (c s).val.2 := by
      apply wrap_covers.eq_of_comp_eq
        ((translate a k).continuous.comp b.continuous).subtype_val.snd
        c.continuous.subtype_val.snd _ t ht
      exact funext fun s => (translate a k (b s)).property.trans
        (((b s).property).symm.trans (hw s).symm)
    exact ContinuousMap.ext fun s => Subtype.ext (Prod.ext (hp s) (congrFun e s))
  · intro j hj
    have he : (j : ℝ) + (b t).val.2 = (c t).val.2 :=
      congrArg (fun z : Tower a => z.val.2) (DFunLike.congr_fun hj t)
    exact Int.cast_injective (add_right_cancel (he.trans ht.symm))

def chosen {n : ℕ} (b : C(simplex n,X)) := (lift_exists a b).choose

def orbitEquiv (n : ℕ) : C(simplex n,X) × ℤ ≃ C(simplex n,Tower a) := by
  let f := fun z : C(simplex n,X) × ℤ => (translate a z.2).comp (chosen a z.1)
  have hf (b : C(simplex n,X)) (i : ℤ) : (projectDown a).comp (f (b,i)) = b :=
    (lift_exists a b).choose_spec
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨b,i⟩ ⟨c,j⟩ he
    have : b = c := (hf b i).symm.trans
      ((congrArg (projectDown a).comp he).trans (hf c j))
    subst c
    exact Prod.ext rfl ((translate_unique a (chosen a b) (f (b,j))
      ((lift_exists a b).choose_spec.trans (hf b j).symm)).unique he rfl)
  · intro c
    let b := (projectDown a).comp c
    obtain ⟨i,hi,_⟩ := translate_unique a (chosen a b) c (lift_exists a b).choose_spec
    exact ⟨(b,i),hi⟩

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

abbrev coeff := ModuleCat.of ℚ (ULift.{u} ℚ)
abbrev chains := (singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj coeff.{u}

variable {X D : Type u} [TopologicalSpace X] [TopologicalSpace D]

abbrev Sim (X : Type u) [TopologicalSpace X] (n : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌

def realize (X : Type u) [TopologicalSpace X] (n : ℕ) : Sim X n ≃ C(simplex n,X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)

def gen (X : Type u) [TopologicalSpace X] (n : ℕ) (b : Sim X n) :
    coeff.{u} ⟶ (chains.obj (TopCat.of X)).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex b

lemma gen_desc (X : Type u) [TopologicalSpace X] (n : ℕ) {B : ModuleCat.{u} ℚ}
    (v : Sim X n → (coeff.{u} ⟶ B)) :
    ∃ f : (chains.obj (TopCat.of X)).X n ⟶ B, ∀ b, gen X n b ≫ f = v b :=
  ⟨Sigma.desc v,fun b => Sigma.ι_desc v b⟩

lemma gen_ext (X : Type u) [TopologicalSpace X] (n : ℕ) {B : ModuleCat.{u} ℚ}
    (f g : (chains.obj (TopCat.of X)).X n ⟶ B)
    (h : ∀ b, gen X n b ≫ f = gen X n b ≫ g) : f = g :=
  SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj (TopCat.of X)) (R := coeff.{u})
    (n := n) h

lemma gen_map (f : C(X,D)) (n : ℕ) (b : Sim X n) :
    gen X n b ≫ (chains.map (TopCat.ofHom f)).f n =
      gen D n ((TopCat.toSSet.map (TopCat.ofHom f)).app _ b) :=
  SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f)) coeff.{u} b

variable (a : C(X,Loop × D))

def indices (n : ℕ) : Sim X n × ℤ ≃ Sim (Tower a) n :=
  ((Equiv.prodCongr (realize X n) (Equiv.refl ℤ)).trans (orbitEquiv a n)).trans
    (realize (Tower a) n).symm

lemma projected (n : ℕ) (b : Sim X n) (k : ℤ) :
    (TopCat.toSSet.map (TopCat.ofHom (projectDown a))).app _ (indices a n (b,k)) = b := by
  apply (realize X n).injective
  exact (lift_exists a (realize X n b)).choose_spec

lemma shifted (n : ℕ) (b : Sim X n) (k : ℤ) :
    (TopCat.toSSet.map (TopCat.ofHom (translate a 1))).app _ (indices a n (b,k)) =
      indices a n (b,k+1) := by
  apply (realize (Tower a) n).injective
  apply ContinuousMap.ext
  intro t
  refine Subtype.ext (Prod.ext rfl ?_)
  let y := (chosen a (realize X n b) t).val.2
  change ((1 : ℤ) : ℝ) + ((k : ℝ) + y) = ((k+1 : ℤ) : ℝ) + y
  rw [Int.cast_add,← add_assoc,add_comm _ (k : ℝ)]

abbrev shift := TopCat.ofHom (translate a 1)
abbrev down := TopCat.ofHom (projectDown a)

def sequence : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ) :=
  ShortComplex.mk (chains.map (shift a) - 𝟙 _) (chains.map (down a)) (by
    have h : shift a ≫ down a = down a := rfl
    rw [Preadditive.sub_comp,Category.id_comp,← Functor.map_comp,h,sub_self])

set_option maxHeartbeats 800000 in
theorem sequence_exact : (sequence a).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let S := (sequence a).map (HomologicalComplex.eval _ _ n)
  refine split ((chains.map (shift a)).f n - 𝟙 _) ((chains.map (down a)).f n) S.zero
    (gen (Tower a) n) (gen X n) (indices a n) ?_ ?_
    (gen_desc _ _) (gen_desc _ _) (gen_ext _ _) (gen_ext _ _)
  · intro b k
    rw [Preadditive.comp_sub, Category.comp_id, gen_map, shifted]
  · intro b k
    rw [gen_map, projected]

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

abbrev H (n : ℕ) (X : Type u) [TopologicalSpace X] := (homology n).obj (TopCat.of X)

variable {X D Y : Type u} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]

abbrev push (n : ℕ) (f : C(X,Y)) := (homology n).map (TopCat.ofHom f)

lemma push_comp (n : ℕ) (f : C(X,Y)) (g : C(Y,D)) (x : H n X) :
    push n (g.comp f) x = push n g (push n f x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((homology n).map_comp (TopCat.ofHom f) (TopCat.ofHom g))) x

lemma push_id (n : ℕ) (x : H n X) : push n (ContinuousMap.id X) x = x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((homology n).map_id (TopCat.of X))) x

lemma push_homotopy (n : ℕ) {f g : C(X,Y)} (K : ContinuousMap.Homotopy f g) (x : H n X) :
    push n f x = push n g x := by
  have e : push n f = push n g :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (C := ModuleCat.{u} ℚ) (f := TopCat.ofHom f) (g := TopCat.ofHom g) K coeff.{u} n
  rw [e]

variable (a : C(X,Loop × D))

def boundary (n : ℕ) : H (n+1) X ⟶ H n (Tower a) :=
  (sequence_exact a).δ (n+1) n rfl

lemma difference (n : ℕ) : HomologicalComplex.homologyMap (sequence a).f n =
    push n (translate a 1) - 𝟙 _ := by
  exact (HomologicalComplex.homologyMap_sub (chains.map (shift a)) (𝟙 _) n).trans
    (congrArg (fun v => HomologicalComplex.homologyMap (chains.map (shift a)) n - v)
      (HomologicalComplex.homologyMap_id _ n))

lemma invariant (n : ℕ) (x : H (n+1) X) :
    push n (translate a 1) (boundary a n x) = boundary a n x := by
  have h := (sequence_exact a).δ_comp (n+1) n rfl
  rw [difference] at h
  exact sub_eq_zero.mp (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x)

lemma hit (n : ℕ) (x : H n (Tower a)) (hx : push n (translate a 1) x = x) :
    ∃ z : H (n+1) X, boundary a n z = x := by
  have h := (sequence_exact a).homology_exact₁ (n+1) n rfl
  apply (ShortComplex.moduleCat_exact_iff _).mp h x
  change HomologicalComplex.homologyMap (sequence a).f n x = 0
  rw [difference]
  exact sub_eq_zero.mpr hx

def «over» : C(Tower a,Tower (ContinuousMap.id (Loop × D))) where
  toFun z := ⟨(a z.val.1,z.val.2),z.property⟩
  continuous_toFun := ((a.continuous.comp continuous_subtype_val.fst).prodMk
    continuous_subtype_val.snd).subtype_mk _

def projection : sequence a ⟶ sequence (ContinuousMap.id (Loop × D)) := by
  let b := ContinuousMap.id (Loop × D)
  let g := TopCat.ofHom («over» a)
  have hs : g ≫ shift b = shift a ≫ g := rfl
  have hd : g ≫ down b = down a ≫ TopCat.ofHom a := rfl
  refine ShortComplex.homMk (chains.map g) (chains.map g) (chains.map (TopCat.ofHom a)) ?_ ?_
  · change chains.map g ≫ (chains.map (shift b) - 𝟙 _) =
      (chains.map (shift a) - 𝟙 _) ≫ chains.map g
    rw [Preadditive.comp_sub,Preadditive.sub_comp,Category.id_comp,Category.comp_id,
      ← Functor.map_comp,← Functor.map_comp,hs]
  · change chains.map g ≫ chains.map (down b) = chains.map (down a) ≫ chains.map (TopCat.ofHom a)
    rw [← Functor.map_comp,← Functor.map_comp,hd]

theorem natural (n : ℕ) (x : H (n+1) X) :
    push n («over» a) (boundary a n x) =
      boundary (ContinuousMap.id (Loop × D)) n (push (n+1) a x) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality (projection a)
    (sequence_exact a) (sequence_exact _) (n+1) n rfl
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

open Telescope ContinuousMap

variable {M D : Type u} [TopologicalSpace M] [TopologicalSpace D]
variable {p : C(M,D)} (e : OverEquiv p p)

lemma stage_bijective (n : ℕ) : Function.Bijective (push n (face e 0)) := by
  let i := face e 0
  have hi (m : M) : base e (i m) = p m := rfl
  let a := still i hi
  obtain ⟨g,hg,h⟩ := extend_all e _ (tip_lift p (base e) i) a (fun _ => rfl)
  obtain ⟨K,_⟩ := unpause e ((tip p (base e) i).comp g) h
  let f : C(Space e,M) := ⟨fun x => (g x).val.1,g.continuous.subtype_val.fst⟩
  have he : f.comp i = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro m
    exact congrArg (fun z => z.val.1) (hg m)
  let F : ContinuousMap.Homotopy (i.comp f) ((tip p (base e) i).comp g) :=
    { toFun := fun z => (g z.2).val.2 z.1
      continuous_toFun := (g.continuous.comp continuous_snd).subtype_val.snd.eval continuous_fst
      map_zero_left := fun x => (g x).property.1
      map_one_left := fun _ => rfl }
  have hL : Function.LeftInverse (push n f) (push n i) := by
    intro x
    rw [← push_comp,he,push_id]
  refine ⟨hL.injective,fun x => ⟨push n f x,?_⟩⟩
  exact (push_comp n f i x).symm.trans ((push_homotopy n (F.trans K) x).trans (push_id n x))

abbrev mapOf := torusMap p e.toMap e.overTo

def stageBoundary (n : ℕ) (x : H (n+1) (Torus e.toMap)) : H n M :=
  ((stage_bijective e n).surjective (boundary (mapOf e) n x)).choose

lemma stage_eq (n : ℕ) (x : H (n+1) (Torus e.toMap)) :
    push n (face e 0) (stageBoundary e n x) = boundary (mapOf e) n x :=
  ((stage_bijective e n).surjective _).choose_spec

lemma stage_invariant (n : ℕ) (x : H (n+1) (Torus e.toMap)) :
    push n e.toMap (stageBoundary e n x) = stageBoundary e n x := by
  let T := translate (mapOf e) 1
  have ht : T.comp (face e 0) = face e (0+1) := by
    apply ContinuousMap.ext
    intro m
    refine Subtype.ext (Prod.ext rfl ?_)
    change ((1 : ℤ) : ℝ) + (((0 : ℤ) : ℝ) + 0) = ((0+1 : ℤ) : ℝ) + 0
    simp
  let K : ContinuousMap.Homotopy (face e 0) ((face e (0+1)).comp e.toMap) :=
    { toContinuousMap := strip e 0
      map_zero_left := fun _ => rfl
      map_one_left := seam e 0 }
  have hi : Function.Injective (push n (face e (0+1))) := by
    rw [← ht]
    have ht' : (translate (mapOf e) (-1)).comp T = ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro z
      refine Subtype.ext (Prod.ext rfl ?_)
      change ((-1 : ℤ) : ℝ) + (((1 : ℤ) : ℝ) + z.val.2) = z.val.2
      simp
    have hL : Function.LeftInverse (push n (translate (mapOf e) (-1))) (push n T) := by
      intro z
      rw [← push_comp,ht',push_id]
    intro y z hy
    rw [push_comp,push_comp] at hy
    exact (stage_bijective e n).injective (hL.injective hy)
  apply hi
  rw [← push_comp,← push_homotopy n K,← ht,push_comp,stage_eq]
  exact (invariant (mapOf e) n x).symm

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

open Telescope ContinuousMap

variable {M D : Type u} [TopologicalSpace M] [TopologicalSpace D]

abbrev productMap (D : Type u) [TopologicalSpace D] := ContinuousMap.id (Loop × D)

def line (D : Type u) [TopologicalSpace D] : C(I × D,Tower (productMap D)) where
  toFun z := ⟨((wrap z.1,z.2),z.1),rfl⟩
  continuous_toFun := (((wrap.continuous.comp continuous_fst.subtype_val).prodMk
    continuous_snd).prodMk continuous_fst.subtype_val).subtype_mk _

def baseBoundary (n : ℕ) (z : H (n+1) (Loop × D)) : H n D :=
  push n (towerBase (productMap D)) (boundary (productMap D) n z)

lemma base_onto (n : ℕ) : Function.Surjective (baseBoundary (D := D) n) := by
  intro x
  let b := productMap D
  let i := slice (line D) 0
  let K : ContinuousMap.Homotopy i ((translate b 1).comp i) :=
    { toContinuousMap := line D
      map_zero_left := fun _ => rfl
      map_one_left := by
        intro d
        refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) ?_)
        · change wrap 1 = wrap 0
          exact (wrap_sub _ _).mpr ⟨1,by simp⟩
        · change (1 : ℝ) = ((1 : ℤ) : ℝ) + 0
          simp }
  have h : push n (translate b 1) (push n i x) = push n i x :=
    (push_comp n i _ x).symm.trans (push_homotopy n K x).symm
  obtain ⟨z,hz⟩ := hit b n _ h
  refine ⟨z,?_⟩
  change push n (towerBase b) (boundary b n z) = _
  rw [hz,← push_comp]
  exact push_id n x

variable {p : C(M,D)} (e : OverEquiv p p)

lemma stage_natural (n : ℕ) (x : H (n+1) (Torus e.toMap)) :
    baseBoundary n (push (n+1) (mapOf e) x) = push n p (stageBoundary e n x) := by
  unfold baseBoundary
  rw [← natural,← push_comp,← stage_eq,← push_comp]
  rfl

end Clutch.Cyclic

namespace Clutch

open MappingPath Cyclic

universe u

variable {k : ℕ} (H : Filling Spin.{u} k)

def boundaries : Boundaries H where
  seam := stageBoundary (stageOver phases phase_comm H) 2
  interior z := -stageBoundary (stageOver phases phase_comm H) 2 z
  base := baseBoundary 2
  north z := by
    exact (congrArg (-stageBoundary (stageOver phases phase_comm H) 2 z + ·)
      (stage_invariant (stageOver phases phase_comm H) 2 z)).trans (neg_add_cancel _)
  south _ := neg_add_cancel _
  natural := stage_natural (stageOver phases phase_comm H) 2
  onto := base_onto 2

theorem reduction_shear (S : Shear (r k) (monodromy H)) : ¬ Claim.{u} :=
  reduction_tower H (tower_comparison H).some (boundaries H) S

theorem reduction_remaining (hg : Generated.{u} k) (hm : Moved H) : ¬ Claim.{u} :=
  reduction_homology H (boundaries H) hg hm

end Clutch

end

noncomputable section

namespace Clutch

open scoped unitInterval
open Topology

universe u

abbrev Axis := Spin.{u} ⧸ phases
abbrev Stage (k : ℕ) := Bundle phases.{u} phase_comm k
abbrev poleMap (k : ℕ) := orbit phases.{u} phase_comm k
abbrev latitudeMap (k : ℕ) := project phases.{u} phase_comm k

def lineClass : C(Spin.{u},Axis.{u}) :=
  ⟨QuotientGroup.mk, continuous_quotient_mk'⟩

def diskClass (k : ℕ) : C(Base phases.{u},Axis.{u}) where
  toFun := Quot.lift (fun z => lineClass (capLift k z)) (by
    intro a b h
    cases h with
    | south z w => rw [lift_south k z w]
    | north z w =>
      rw [lift_north,lift_north]
      exact QuotientGroup.eq.mpr (phases.mul_mem
        (phases.inv_mem (phases.pow_mem z.property k)) (phases.pow_mem w.property k)))
  continuous_toFun := continuous_quot_lift _ (lineClass.continuous.comp (capLift k).continuous)

lemma quotient_product {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [LocallyCompactSpace Z] {f : X → Y} (hf : IsQuotientMap f) :
    IsQuotientMap (fun z : X × Z => (f z.1,z.2)) := by
  refine ⟨isCoinducing_iff.mpr fun s => ?_, ?_⟩
  · rw [isOpen_iff_continuous_mem,isOpen_iff_continuous_mem]
    exact ⟨fun h => hf.continuous_lift_prod_left h,
      fun h => h.comp ((hf.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  · rintro ⟨x,t⟩
    obtain ⟨m,rfl⟩ := hf.surjective x
    exact ⟨(m,t),rfl⟩

variable (k : ℕ)

lemma tensor_north (z : phases.{u}) (g q : Spin.{u}) :
    (g * axis phases phase_comm (lineClass q,z) ^ k) * q * (capLift k (1,z))⁻¹ = g * q := by
  rw [lift_north]
  exact (congrArg (· * (z.val ^ k)⁻¹)
    (hopf_lift phases phase_comm q g z k)).trans (mul_inv_cancel_right _ _)

open scoped Classical in
def tensor : Stage.{u} k → Spin.{u} → Spin.{u} :=
  Quot.lift (fun v q => if v.2.2.1 = lineClass q then
    v.2.2.2 * q * (capLift k (v.1,v.2.1))⁻¹ else 1) (by
      intro a b h
      funext q
      cases h with
      | south z w p => dsimp only; rw [lift_south k z w]
      | north z w p =>
        rcases p with ⟨x,g⟩
        change (if x = lineClass q then (g * axis phases phase_comm (x,z) ^ k) * q *
          (capLift k (1,z))⁻¹ else 1) = (if x = lineClass q then
          (g * axis phases phase_comm (x,w) ^ k) * q * (capLift k (1,w))⁻¹ else 1)
        split
        · rename_i he
          subst x
          rw [tensor_north,tensor_north]
        · rfl)

lemma tensor_value (s : I) (z : phases.{u}) (g q : Spin.{u}) :
    tensor k (Quot.mk _ (s,z,lineClass q,g)) q = g * q * (capLift k (s,z))⁻¹ := by
  simp [tensor]

abbrev Align (k : ℕ) := {z : Stage.{u} k × Spin.{u} | poleMap k z.1 = lineClass z.2}

lemma tensor_continuous : Continuous (fun z : ↥(Align.{u} k) => tensor k z.val.1 z.val.2) := by
  have : IsClosed (phases.{u} : Set Spin.{u}) := phases_closed
  have : T2Space Axis.{u} := QuotientGroup.instT2Space
  have hs : IsClosed (Align.{u} k) := isClosed_eq ((poleMap k).continuous.comp continuous_fst)
    (lineClass.continuous.comp continuous_snd)
  have hq := Telescope.quotient_closed (quotient_product
    (isQuotientMap_quot_mk (r := Glue phases phase_comm k))) hs
  apply hq.continuous_iff.mpr
  refine ((continuous_subtype_val.fst.snd.snd.snd.mul continuous_subtype_val.snd).mul
    ((capLift k).continuous.comp
      (continuous_subtype_val.fst.fst.prodMk continuous_subtype_val.fst.snd.fst)).inv).congr ?_
  rintro ⟨⟨⟨s,z,x,g⟩,q⟩,hx⟩
  change x = lineClass q at hx
  subst x
  exact (tensor_value k s z g q).symm

end Clutch

end

noncomputable section

namespace Clutch

open Cyclic MappingPath
open scoped unitInterval

universe u

variable {X : Type u} [TopologicalSpace X]

structure TensorLaw (f g h : C(X,Axis.{u})) where
  pair : X → Spin.{u} → Spin.{u} → Spin.{u}
  cont : ∀ {Z : Type u} [TopologicalSpace Z] (x : C(Z,X)) (q v : C(Z,Spin.{u})),
    (∀ t, f (x t) = lineClass (q t)) → (∀ t, g (x t) = lineClass (v t)) →
    Continuous (fun t => pair (x t) (q t) (v t))
  lift : ∀ x q v, f x = lineClass q → g x = lineClass v → h x = lineClass (pair x q v)
  scale : ∀ x q v, f x = lineClass q → g x = lineClass v → ∀ a b : phases.{u},
    pair x (q * a.val) (v * b.val) = pair x q v * (a.val * b.val)

variable {k : ℕ} (F : Filling Spin.{u} k)

def stage_tensor : TensorLaw (poleMap k) ((diskClass k).comp (latitudeMap k))
    ((poleMap k).comp (phi phases phase_comm F)) where
  pair m q v := tensor k m q * v
  cont := by
    intro Z _ x q v hq _
    exact ((tensor_continuous k).comp
      ((x.continuous.prodMk q.continuous).subtype_mk hq)).mul v.continuous
  lift := by
    intro m q v
    induction m using Quot.inductionOn with
    | _ p =>
      rcases p with ⟨s,z,y,g⟩
      intro hq hv
      change y = lineClass q at hq
      subst y
      change lineClass (capLift k (s,z)) = lineClass v at hv
      change g • lineClass q = lineClass (tensor k (Quot.mk _ (s,z,lineClass q,g)) q * v)
      rw [tensor_value, mul_assoc]
      exact QuotientGroup.mk_mul_of_mem (g*q) (QuotientGroup.eq.mp hv) |>.symm
  scale := by
    intro m q v
    induction m using Quot.inductionOn with
    | _ p =>
      rcases p with ⟨s,z,y,g⟩
      intro hq hv a b
      change y = lineClass q at hq
      subst y
      change lineClass (capLift k (s,z)) = lineClass v at hv
      let c : phases.{u} := ⟨(capLift k (s,z))⁻¹ * v,QuotientGroup.eq.mp hv⟩
      have ha : lineClass (q * a.val) = lineClass q := QuotientGroup.mk_mul_of_mem _ a.property
      have he : tensor k (Quot.mk _ (s,z,lineClass q,g)) (q * a.val) =
          g * (q * a.val) * (capLift k (s,z))⁻¹ := by
        rw [← ha]
        exact tensor_value _ _ _ _ _
      rw [he,tensor_value]
      have hc : a.val * ((capLift k (s,z))⁻¹ * v) = ((capLift k (s,z))⁻¹ * v) * a.val :=
        phase_comm a c
      simp only [mul_assoc]
      rw [← mul_assoc (capLift k (s,z))⁻¹ v, ← mul_assoc a.val, hc]
      simp only [mul_assoc]

def AdditiveClass (c : H 2 Axis.{u} → ℚ) : Prop :=
  ∀ {Z : Type u} [TopologicalSpace Z] {f g h : C(Z,Axis.{u})}, TensorLaw f g h →
    ∀ x : H 2 Z, c (push 2 h x) = c (push 2 f x) + c (push 2 g x)

def DetectsDisk (k : ℕ) (c : H 2 Axis.{u} → ℚ) : Prop :=
  ∃ d : H 2 (Base phases.{u}), c (push 2 (diskClass k) d) ≠ 0

def tensorShear (c : H 2 Axis.{u} → ℚ) (ha : AdditiveClass c) (hd : DetectsDisk k c) :
    Shear (r k) (monodromy F) where
  x z := c (push 2 (poleMap k) z)
  degree z := c (push 2 (diskClass k) z)
  k := 1
  ne := one_ne_zero
  detects := hd
  twist z := by
    have h := ha (stage_tensor F) z
    rw [push_comp,push_comp] at h
    rw [one_mul]
    exact h

include F in
theorem reduction_class (c : H 2 Axis.{u} → ℚ) (ha : AdditiveClass c) (hd : DetectsDisk k c) :
    ¬ Claim.{u} :=
  reduction_shear F (tensorShear F c ha hd)

end Clutch

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

open HomologicalComplex

abbrev Cx (X : Type u) [TopologicalSpace X] := chains.obj (TopCat.of X)

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable {B : ModuleCat.{u} ℚ}

def evaluate (v : (Cx Y).X 2 ⟶ B) (hv : (Cx Y).d 3 2 ≫ v = 0) : (Cx Y).homology 2 ⟶ B :=
  ((Cx Y).sc 2).descHomology ((Cx Y).iCycles 2 ≫ v) (by
    erw [ShortComplex.toCycles_i_assoc]
    change (Cx Y).d ((ComplexShape.down ℕ).prev 2) 2 ≫ v = 0
    erw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)]
    exact hv)

lemma evaluate_eq (v : (Cx Y).X 2 ⟶ B) (hv : (Cx Y).d 3 2 ≫ v = 0) :
    (Cx Y).homologyπ 2 ≫ evaluate v hv = (Cx Y).iCycles 2 ≫ v :=
  ((Cx Y).sc 2).π_descHomology _ _

abbrev onChains (f : C(X,Y)) := chains.map (TopCat.ofHom f)

lemma evaluate_map (v : (Cx Y).X 2 ⟶ B) (hv : (Cx Y).d 3 2 ≫ v = 0) (f : C(X,Y)) :
    (Cx X).homologyπ 2 ≫ homologyMap (onChains f) 2 ≫ evaluate v hv =
      (Cx X).iCycles 2 ≫ (onChains f).f 2 ≫ v := by
  erw [homologyπ_naturality_assoc,evaluate_eq,cyclesMap_i_assoc]

lemma evaluate_sum (v : (Cx Y).X 2 ⟶ B) (hv : (Cx Y).d 3 2 ≫ v = 0)
    (f g h : C(X,Y)) (w : (Cx X).X 1 ⟶ B)
    (hw : (onChains h).f 2 ≫ v = (onChains f).f 2 ≫ v + (onChains g).f 2 ≫ v +
      (Cx X).d 2 1 ≫ w) :
    homologyMap (onChains h) 2 ≫ evaluate v hv = homologyMap (onChains f) 2 ≫ evaluate v hv + homologyMap (onChains g) 2 ≫ evaluate v hv := by
  apply (cancel_epi ((Cx X).homologyπ 2)).mp
  erw [Preadditive.comp_add,evaluate_map,evaluate_map,evaluate_map,hw,
    Preadditive.comp_add,Preadditive.comp_add,← Category.assoc _ ((Cx X).d 2 1),
    iCycles_d,zero_comp,add_zero]

lemma evaluate_cycle (v : (Cx Y).X 2 ⟶ B) (hv : (Cx Y).d 3 2 ≫ v = 0)
    (f : C(X,Y)) (z : coeff.{u} ⟶ (Cx X).X 2) (hz : z ≫ (Cx X).d 2 1 = 0) :
    ∃ x : coeff.{u} ⟶ (Cx X).homology 2, x ≫ homologyMap (onChains f) 2 ≫ evaluate v hv = z ≫ (onChains f).f 2 ≫ v := by
  refine ⟨(Cx X).liftCycles z 1 ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)) hz ≫ (Cx X).homologyπ 2, ?_⟩
  erw [Category.assoc,evaluate_map,liftCycles_i_assoc]

def cochain (n : ℕ) (v : Sim X n → (coeff.{u} ⟶ B)) : (Cx X).X n ⟶ B :=
  (gen_desc X n v).choose

lemma cochain_eq (n : ℕ) (v : Sim X n → (coeff.{u} ⟶ B)) (b : Sim X n) :
    gen X n b ≫ cochain n v = v b :=
  (gen_desc X n v).choose_spec b

abbrev faceOf {n : ℕ} (b : Sim X (n+1)) (j : Fin (n+2)) : Sim X n :=
  (TopCat.toSSet.obj (TopCat.of X)).δ j b

lemma triangle_d (b : Sim X 2) :
    gen X 2 b ≫ (Cx X).d 2 1 =
    gen X 1 (faceOf b 0) - gen X 1 (faceOf b 1) + gen X 1 (faceOf b 2) := by
  refine (SSet.ιChainComplex_d (TopCat.toSSet.obj (TopCat.of X)) coeff.{u} b).trans ?_
  simp [Fin.sum_univ_succ,gen,faceOf]
  abel

lemma tetrahedron_d (b : Sim X 3) :
    gen X 3 b ≫ (Cx X).d 3 2 =
    gen X 2 (faceOf b 0) - gen X 2 (faceOf b 1) +
      gen X 2 (faceOf b 2) - gen X 2 (faceOf b 3) := by
  refine (SSet.ιChainComplex_d (TopCat.toSSet.obj (TopCat.of X)) coeff.{u} b).trans ?_
  simp [Fin.sum_univ_succ,gen,faceOf]
  have aux {A : Type u} [AddCommGroup A] (a b c d : A) :
      a + (-b + (c + -d)) = a - b + c - d := by abel
  exact aux (gen X 2 (faceOf b 0)) (gen X 2 (faceOf b 1))
    (gen X 2 (faceOf b 2)) (gen X 2 (faceOf b 3))

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

abbrev Value := coeff.{u} ⟶ coeff.{u}

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev post (f : C(X,Y)) {n : ℕ} (b : Sim X n) : Sim Y n :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app _ b

def closed (v : Sim Y 2 → Value.{u}) : Prop :=
  ∀ b : Sim Y 3, v (faceOf b 0) - v (faceOf b 1) + v (faceOf b 2) - v (faceOf b 3) = 0

lemma cocycle (v : Sim Y 2 → Value.{u}) (hv : closed v) :
    (Cx Y).d 3 2 ≫ cochain 2 v = 0 := by
  apply gen_ext Y 3
  intro b
  erw [← Category.assoc,tetrahedron_d,Preadditive.sub_comp,Preadditive.add_comp,
    Preadditive.sub_comp,cochain_eq,cochain_eq,cochain_eq,cochain_eq,comp_zero]
  exact hv b

def additive (v : Sim Axis.{u} 2 → Value.{u}) : Prop :=
  ∀ {Z : Type u} [TopologicalSpace Z] {f g h : C(Z,Axis.{u})}, TensorLaw f g h →
    ∃ w : Sim Z 1 → Value.{u}, ∀ b : Sim Z 2,
      v (post h b) = v (post f b) + v (post g b) +
        (w (faceOf b 0) - w (faceOf b 1) + w (faceOf b 2))

lemma additive_evaluation (v : Sim Axis.{u} 2 → Value.{u}) (hv : closed v)
    (ha : additive v) :
    AdditiveClass (fun z => (evaluate _ (cocycle v hv) z).down) := by
  intro Z _ f g h K x
  obtain ⟨w,hw⟩ := ha K
  have e := evaluate_sum _ (cocycle v hv) f g h (cochain 1 w) (by
    apply gen_ext Z 2
    intro b
    dsimp only [onChains]
    simp only [Preadditive.comp_add,← Category.assoc,gen_map,triangle_d,
      Preadditive.add_comp,Preadditive.sub_comp,cochain_eq]
    exact hw b)
  exact congrArg ULift.down (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x)

def distinguishes (v : Sim Y 2 → Value.{u}) (f : C(X,Y)) : Prop :=
  ∃ b c : Sim X 2, (∀ i, faceOf b i = faceOf c i) ∧ v (post f b) ≠ v (post f c)

lemma detected (k : ℕ) (v : Sim Axis.{u} 2 → Value.{u}) (hv : closed v)
    (hd : distinguishes v (diskClass k)) :
    DetectsDisk k (fun z => (evaluate _ (cocycle v hv) z).down) := by
  obtain ⟨b,c,he,hne⟩ := hd
  obtain ⟨x,hx⟩ := evaluate_cycle _ (cocycle v hv) (diskClass k) (gen _ 2 b - gen _ 2 c) (by
    erw [Preadditive.sub_comp,triangle_d,triangle_d,he,he,he,sub_self])
  dsimp only [onChains] at hx
  erw [Preadditive.sub_comp,← Category.assoc (gen _ 2 b),← Category.assoc (gen _ 2 c),gen_map,gen_map,
    cochain_eq,cochain_eq] at hx
  by_contra h
  apply hne
  apply sub_eq_zero.mp
  change v ((TopCat.toSSet.map (TopCat.ofHom (diskClass k))).app _ b) -
    v ((TopCat.toSSet.map (TopCat.ofHom (diskClass k))).app _ c) = 0
  erw [← hx]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  apply ULift.ext
  exact not_ne_iff.mp fun hn => h ⟨x t,hn⟩

theorem triangle_reduction {k : ℕ} (F : Filling Spin.{u} k)
    (v : Sim Axis.{u} 2 → Value.{u}) (hv : closed v)
    (ha : additive v) (hd : distinguishes v (diskClass k)) : ¬ Claim.{u} :=
  reduction_class F _ (additive_evaluation v hv ha) (detected k v hv hd)

end Clutch.Cyclic

end

noncomputable section

namespace Clutch

open scoped unitInterval Quaternion Topology
open Filter Cyclic

universe u

def vector : C(Axis.{u},ℍ) :=
  ⟨fun x => raw (hopfValue x),raw_cont.comp hopfValue.continuous⟩

lemma vector_sq (x : Axis.{u}) : vector x * vector x = -1 := by
  have e := Quaternion.sq_eq_neg_normSq.mpr (hopf_re x)
  simpa [pow_two, Quaternion.normSq_eq_norm_mul_self, raw_norm,vector] using e

lemma vector_spin (g : Spin.{u}) (x : Axis.{u}) :
    vector (g • x) = raw g * vector x * raw g⁻¹ := by
  change raw (axis phases phase_comm (g • x,pole)) = _
  rw [equivariant,map_mul,map_mul]
  rfl

lemma vector_inj : Function.Injective vector.{u} := by
  intro x y h
  exact hopf_injective (Subtype.ext (Subtype.ext h))

variable {Z : Type*} [TopologicalSpace Z]

def Liftable (f : C(Z,Axis.{u})) : Prop := ∃ q : C(Z,Spin.{u}), ∀ t, lineClass (q t) = f t

lemma hopf_step (f g : C(Z,Axis.{u})) (h : ∀ z, vector (f z) + vector (g z) ≠ 0)
    (hf : Liftable f) : Liftable g := by
  obtain ⟨q,hq⟩ := hf
  let w : C(Z,ℍ) := ⟨fun z => vector (f z) + vector (g z),by fun_prop⟩
  have hw (z : Z) : ‖w z‖ ≠ 0 := norm_ne_zero_iff.mpr (h z)
  let r : C(Z,Spin.{u}) :=
    ⟨fun z => ULift.up ⟨‖w z‖⁻¹ • w z,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
        (norm_pos_iff.mpr (show w z ≠ 0 from h z))),inv_mul_cancel₀ (hw z)])⟩,
      continuous_uliftUp.comp (((w.continuous.norm.inv₀ hw).smul w.continuous).subtype_mk _)⟩
  refine ⟨⟨fun z => r z * q z,by fun_prop⟩,fun z => ?_⟩
  have e : w z * vector (f z) = vector (g z) * w z := by
    dsimp only [w,ContinuousMap.coe_mk]
    rw [add_mul,mul_add,vector_sq,vector_sq,add_comm]
  have he : raw (r z) * vector (f z) = vector (g z) * raw (r z) := by
    change (‖w z‖⁻¹ • w z) * _ = _ * (‖w z‖⁻¹ • w z)
    rw [smul_mul_assoc,e,mul_smul_comm]
  change r z • lineClass (q z) = g z
  apply vector_inj
  rw [hq,vector_spin,he,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem hopf_lift_compact [CompactSpace Z] [ContractibleSpace Z] (f : C(Z,Axis.{u})) :
    Liftable f := by
  obtain ⟨y,⟨K⟩⟩ := (id_nullhomotopic Z).comp_right f
  let A (s : I) : C(Z,Axis.{u}) := ⟨fun z => K (s,z),by fun_prop⟩
  let S := {s | Liftable (A s)}
  have local_eq (s : I) : ∀ᶠ t in 𝓝 s, t ∈ S ↔ s ∈ S := by
    let U := {p : I × Z | vector (K (s,p.2)) + vector (K p) = 0}
    have hc : IsClosed U := isClosed_eq (by fun_prop) continuous_const
    have hs : s ∉ Prod.fst '' U := by
      rintro ⟨⟨t,z⟩,hz,ht⟩
      change t = s at ht
      subst t
      change vector (K (s,z)) + vector (K (s,z)) = 0 at hz
      rw [← two_smul ℝ] at hz
      have h0 := (smul_eq_zero.mp hz).resolve_left two_ne_zero
      exact (norm_ne_zero_iff.mp ((raw_norm (hopfValue (K (s,z)))).trans_ne one_ne_zero)) h0
    filter_upwards [(isClosedMap_fst_of_compactSpace _ hc).isOpen_compl.mem_nhds hs] with t ht
    have h (z : Z) : vector (A s z) + vector (A t z) ≠ 0 := fun he => ht ⟨(t,z),he,rfl⟩
    exact ⟨hopf_step _ _ (fun z => by rw [add_comm]; exact h z),hopf_step _ _ h⟩
  have hc : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s hs => ?_),
      isOpen_iff_mem_nhds.mpr fun s hs => ?_⟩
    · exact (local_eq s).mono fun _ ht h => hs (ht.mp h)
    · exact (local_eq s).mono fun _ ht => ht.mpr hs
  obtain ⟨q,hq⟩ := QuotientGroup.mk_surjective y
  have h1 : (1 : I) ∈ S := ⟨ContinuousMap.const _ q,fun z => hq.trans (K.apply_one z).symm⟩
  have h0 : (0 : I) ∈ S := hc.eq_univ ⟨1,h1⟩ ▸ Set.mem_univ _
  obtain ⟨p,hp⟩ := h0
  exact ⟨p,fun z => (hp z).trans (K.apply_zero z)⟩

lemma hopf_simplex {n : ℕ} (b : Sim Axis.{u} n) :
    ∃ q : Sim Spin.{u} n, (TopCat.toSSet.map (TopCat.ofHom lineClass)).app _ q = b := by
  have : ContractibleSpace (simplex n) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_,single_mem_stdSimplex ℝ 0⟩
  obtain ⟨q,hq⟩ := hopf_lift_compact (realize _ n b)
  exact ⟨(realize _ n).symm q,(realize _ n).injective (ContinuousMap.ext hq)⟩

end Clutch

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

lemma post_face (f : C(X,Y)) {n : ℕ} (b : Sim X (n+1)) (i : Fin (n+2)) :
    faceOf (post f b) i = post f (faceOf b i) := rfl

def curl (w : Sim X 1 → Value.{u}) (b : Sim X 2) :=
  w (faceOf b 0) - w (faceOf b 1) + w (faceOf b 2)

lemma curl_closed (w : Sim X 1 → Value.{u}) : closed (curl w) := by
  intro b
  have face (i j : Fin 3) (h : i ≤ j) :
      faceOf (faceOf b j.succ) i = faceOf (faceOf b i.castSucc) j :=
    SSet.δ_comp_δ_apply (S := TopCat.toSSet.obj (TopCat.of X)) h b
  have h01 : faceOf (faceOf b 1) 0 = faceOf (faceOf b 0) 0 := face 0 0 le_rfl
  have h02 : faceOf (faceOf b 2) 0 = faceOf (faceOf b 0) 1 := face 0 1 (by decide)
  have h03 : faceOf (faceOf b 3) 0 = faceOf (faceOf b 0) 2 := face 0 2 (by decide)
  have h12 : faceOf (faceOf b 2) 1 = faceOf (faceOf b 1) 1 := face 1 1 le_rfl
  have h13 : faceOf (faceOf b 3) 1 = faceOf (faceOf b 1) 2 := face 1 2 (by decide)
  have h23 : faceOf (faceOf b 3) 2 = faceOf (faceOf b 2) 2 := face 2 2 le_rfl
  unfold curl
  rw [h01,h02,h03,h12,h13,h23]
  abel

def takeLift {n : ℕ} (b : Sim Axis.{u} n) : Sim Spin.{u} n := (hopf_simplex b).choose

lemma takeLift_eq {n : ℕ} (b : Sim Axis.{u} n) : post lineClass (takeLift b) = b :=
  (hopf_simplex b).choose_spec

variable (w : Sim Spin.{u} 1 → Value.{u})

def Descends : Prop :=
  ∀ a b : Sim Spin.{u} 2, post lineClass a = post lineClass b → curl w a = curl w b

def transgress (b : Sim Axis.{u} 2) := curl w (takeLift b)

lemma transgress_eq (h : Descends w) (b : Sim Spin.{u} 2) :
    transgress w (post lineClass b) = curl w b :=
  h _ _ (takeLift_eq _)

lemma transgress_closed (h : Descends w) : closed (transgress w) := by
  intro b
  obtain ⟨a,ha⟩ := hopf_simplex b
  change post lineClass a = b at ha
  subst b
  simp only [post_face,transgress_eq w h]
  exact curl_closed w a

lemma disk_test {k : ℕ} (h : Descends w)
    (b c : Sim (Base phases.{u}) 2) (he : ∀ i, faceOf b i = faceOf c i)
    (q v : Sim Spin.{u} 2) (hq : post lineClass q = post (diskClass k) b)
    (hv : post lineClass v = post (diskClass k) c)
    (hne : curl w q ≠ curl w v) :
    distinguishes (transgress w) (diskClass k) := by
  refine ⟨b,c,he,?_⟩
  rw [← hq,← hv,transgress_eq w h,transgress_eq w h]
  exact hne

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval Quaternion

universe u

def complexPhase : Circle ≃ₜ phases.{u} := by
  let f : Circle → phases.{u} := fun z => ⟨embed z,⟨z,rfl⟩⟩
  have h : Continuous f := continuous_embed.subtype_mk _
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_,?_⟩) h
  · intro z w he
    have e : ((z.val : ℂ) : ℍ) = ((w.val : ℂ) : ℍ) :=
      congrArg (fun t : phases.{u} => raw t.val) he
    exact Subtype.ext (Complex.ext (congrArg (fun q : ℍ => q.re) e) (congrArg (fun q : ℍ => q.imI) e))
  · rintro ⟨g,z,rfl⟩
    exact ⟨z,rfl⟩

def cycle : Period ≃ₜ phases.{u} :=
  (AddCircle.homeomorphCircle one_ne_zero).trans complexPhase

def wind (x : ℝ) : phases.{u} := cycle (x : Period)

lemma wind_add (x y : ℝ) :
    (wind.{u} (x+y)).val = (wind x).val * (wind y).val := by
  unfold wind cycle
  rw [AddCircle.coe_add,Homeomorph.trans_apply,Homeomorph.trans_apply,
    Homeomorph.trans_apply,AddCircle.homeomorphCircle_apply,
    AddCircle.homeomorphCircle_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]
  exact map_mul embed _ _

lemma wind_zero : (wind.{u} 0).val = 1 := by
  have h := wind_add.{u} 0 0
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma wind_one : wind.{u} 1 = wind 0 := by
  unfold wind
  rw [AddCircle.coe_period,AddCircle.coe_zero]

lemma wind_onto : Function.Surjective wind.{u} := by
  intro z
  obtain ⟨t,ht⟩ := wrap_surjective (loopEquiv (cycle.symm z))
  exact ⟨t,cycle.toEquiv.eq_symm_apply.mp (loopEquiv.injective ht)⟩

lemma wind_cover : IsCoveringMap wind.{u} :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).homeomorph_comp cycle

lemma wind_lift {n : ℕ} (z : C(simplex n,phases.{u})) :
    ∃ d : C(simplex n,ℝ), ∀ t, z t = wind (d t) := by
  let t : simplex n := ⟨_,single_mem_stdSimplex ℝ 0⟩
  have : ContractibleSpace (simplex n) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_,t.property⟩
  have : LocallyPathConnectedSpace (simplex n) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  obtain ⟨y,hy⟩ := wind_onto (z t)
  obtain ⟨d,⟨_,hd⟩,_⟩ := wind_cover.existsUnique_continuousMap_lifts z t y hy
  exact ⟨d,fun s => (congrFun hd s).symm⟩

lemma wind_unique {n : ℕ} (d e : C(simplex n,ℝ)) (h : ∀ t, wind.{u} (d t) = wind (e t))
    (x y : simplex n) : d x - d y = e x - e y := by
  have hw (t : simplex n) : wind.{u} (d t - e t) = wind 0 := by
    apply congrArg cycle.{u}
    rw [AddCircle.coe_sub,AddCircle.coe_zero,sub_eq_zero]
    exact cycle.injective (h t)
  have he : (fun t => d t - e t) = fun _ => d y - e y :=
    wind_cover.{u}.eq_of_comp_eq (d.continuous.sub e.continuous) continuous_const
      (funext fun t => (hw t).trans (hw y).symm) y rfl
  have hx : d x - e x = d y - e y := congrFun he x
  linarith

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

variable {n : ℕ}

def ByAngle (a b : Sim Spin.{u} n) (d : C(simplex n,ℝ)) : Prop :=
  ∀ t, realize _ n b t = realize _ n a t * (wind (d t)).val

lemma angle_exists (a b : Sim Spin.{u} n) (h : post lineClass a = post lineClass b) :
    ∃ d : C(simplex n,ℝ), ByAngle a b d := by
  let x := realize _ n a
  let y := realize _ n b
  have hm (t : simplex n) : (x t)⁻¹ * y t ∈ phases :=
    QuotientGroup.eq.mp (DFunLike.congr_fun (congrArg (realize _ n) h) t)
  let z : C(simplex n,phases.{u}) := ⟨fun t => ⟨_,hm t⟩,
    (x.continuous.inv.mul y.continuous).subtype_mk _⟩
  obtain ⟨d,hd⟩ := wind_lift z
  refine ⟨d,fun t => ?_⟩
  rw [← hd]
  exact (mul_inv_cancel_left (x t) (y t)).symm

def angle (b : Sim Spin.{u} n) : C(simplex n,ℝ) :=
  (angle_exists (takeLift (post lineClass b)) b (takeLift_eq _)).choose

lemma angle_spec (b : Sim Spin.{u} n) :
    ByAngle (takeLift (post lineClass b)) b (angle b) :=
  (angle_exists _ _ (takeLift_eq _)).choose_spec

def stepSize (b : Sim Spin.{u} 1) : ℝ :=
  angle b (stdSimplex.vertex 1) - angle b (stdSimplex.vertex 0)

lemma step_change {a b : Sim Spin.{u} 1} {d : C(simplex 1,ℝ)} (h : ByAngle a b d) :
    stepSize b = stepSize a + (d (stdSimplex.vertex 1) - d (stdSimplex.vertex 0)) := by
  have hp : post lineClass a = post lineClass b := by
    apply (realize _ 1).injective
    apply ContinuousMap.ext
    intro t
    change lineClass (realize _ 1 a t) = lineClass (realize _ 1 b t)
    rw [h t]
    exact (QuotientGroup.mk_mul_of_mem _ (wind (d t)).property).symm
  let e : C(simplex 1,ℝ) := ⟨fun t => angle a t + d t,by fun_prop⟩
  have hw (t : simplex 1) : wind.{u} (angle b t) = wind (e t) := by
    have hb := angle_spec b t
    rw [← hp,h t,angle_spec a t,mul_assoc,← wind_add] at hb
    exact Subtype.ext (mul_left_cancel hb.symm)
  exact (wind_unique _ _ hw (stdSimplex.vertex 1) (stdSimplex.vertex 0)).trans
    (add_sub_add_comm _ _ _ _)

def side (i : Fin 3) : C(simplex 1,simplex 2) :=
  ⟨_,stdSimplex.continuous_map (SimplexCategory.δ i)⟩

lemma side_vertex (i : Fin 3) (j : Fin 2) :
    side i (stdSimplex.vertex j) = stdSimplex.vertex (i.succAbove j) :=
  stdSimplex.map_vertex (SimplexCategory.δ i) j

variable (L : ℝ →+ Value.{u})

def weight (a : Sim Spin.{u} 1) := L (stepSize a)

lemma weight_descends : Descends (weight L) := by
  intro a b hab
  obtain ⟨d,hd⟩ := angle_exists a b hab
  have he (i : Fin 3) : weight L (faceOf b i) = weight L (faceOf a i) +
      L (d (stdSimplex.vertex (i.succAbove 1)) - d (stdSimplex.vertex (i.succAbove 0))) := by
    have h : ByAngle (faceOf a i) (faceOf b i) (d.comp (side i)) := fun t => hd (side i t)
    unfold weight
    rw [step_change h, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      side_vertex,side_vertex,map_add]
  unfold curl
  rw [he,he,he]
  change _ = (weight L (faceOf a 0) + L (d (stdSimplex.vertex 2) - d (stdSimplex.vertex 1))) -
    (weight L (faceOf a 1) + L (d (stdSimplex.vertex 2) - d (stdSimplex.vertex 0))) +
    (weight L (faceOf a 2) + L (d (stdSimplex.vertex 1) - d (stdSimplex.vertex 0)))
  rw [map_sub,map_sub,map_sub]
  abel

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

open Topology

def cone : C(I × I,simplex 2) where
  toFun p := ⟨![1 - (p.1 : ℝ), (p.1 : ℝ) * (1 - p.2), (p.1 : ℝ) * p.2], by
    constructor
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr p.1.property.2
      · exact mul_nonneg p.1.property.1 (sub_nonneg.mpr p.2.property.2)
      · exact mul_nonneg p.1.property.1 p.2.property.1
    · simp [Fin.sum_univ_succ]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

lemma cone_surj : Function.Surjective cone := by
  intro b
  have h : b.val 0 + (b.val 1 + b.val 2) = 1 := by
    simpa [Fin.sum_univ_succ] using b.property.2
  have h0 := b.property.1 0
  have h1 := b.property.1 1
  have h2 := b.property.1 2
  let s : I := ⟨b.val 1 + b.val 2,add_nonneg h1 h2,by linarith⟩
  have hs : (s : ℝ) = b.val 1 + b.val 2 := rfl
  have ht : ∃ t : I, (s : ℝ) * t = b.val 2 := by
    rcases s.property.1.eq_or_lt with hz | hz
    · exact ⟨0,by change (s : ℝ) * 0 = _; rw [mul_zero]; linarith⟩
    · exact ⟨⟨b.val 2 / s,div_nonneg h2 hz.le,(div_le_one hz).mpr (by linarith)⟩,
        mul_div_cancel₀ _ hz.ne'⟩
  obtain ⟨t,ht⟩ := ht
  refine ⟨(s,t),Subtype.ext (funext fun j => ?_)⟩
  fin_cases j
  · change 1 - (s : ℝ) = b.val 0
    linarith
  · change (s : ℝ) * (1 - t) = b.val 1
    rw [mul_sub,mul_one,ht,hs,add_sub_cancel_right]
  · exact ht

lemma cone_quot : IsQuotientMap cone :=
  IsQuotientMap.of_surjective_continuous cone_surj cone.continuous

variable {Z : Type u} [TopologicalSpace Z]

lemma cone_lift (g : C(I × I,Z)) (hg : ∀ t u, g (0,t) = g (0,u)) :
    ∃ f : C(simplex 2,Z), ∀ s t, f (cone (s,t)) = g (s,t) := by
  have h : Function.FactorsThrough g cone := by
    rintro ⟨s,t⟩ ⟨r,u⟩ he
    have h0 : 1 - (s : ℝ) = 1 - (r : ℝ) := congrArg (fun z => z.val 0) he
    have h2 : (s : ℝ) * t = (r : ℝ) * u := congrArg (fun z => z.val 2) he
    have : s = r := Subtype.ext (sub_right_inj.mp h0)
    subst r
    by_cases hz : (s : ℝ) = 0
    · rw [show s = 0 from Subtype.ext hz]
      exact hg _ _
    · rw [show t = u from Subtype.ext (mul_left_cancel₀ hz h2)]
  exact ⟨cone_quot.lift g h,fun s t => DFunLike.congr_fun (cone_quot.lift_comp g h) (s,t)⟩

def coord : C(simplex 1,I) :=
  ⟨fun z => ⟨z.val 1,z.property.1 1,stdSimplex.le_one z 1⟩,
    (continuous_apply 1 |>.comp continuous_subtype_val).subtype_mk _⟩

def edge (i : Fin 3) (t : simplex 1) : simplex 2 := stdSimplex.map (SimplexCategory.δ i) t

lemma edge_eq (i : Fin 3) (t : simplex 1) :
    edge i t = cone (![1,coord t,coord t] i,![coord t,1,0] i) := by
  have h : t.val 0 = 1 - t.val 1 := eq_sub_of_add_eq (stdSimplex.add_eq_one t)
  apply Subtype.ext
  funext j
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val j = _
  rw [FunOnFinite.linearMap_apply_apply,Finset.sum_filter,Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp +decide [cone,coord,h]

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

variable {X : Type u} [TopologicalSpace X] {f g h : C(X,Axis.{u})} (K : TensorLaw f g h)
variable {n : ℕ}

def pairSim (b : Sim X n) (q v : Sim Spin.{u} n)
    (hq : post lineClass q = post f b) (hv : post lineClass v = post g b) : Sim Spin.{u} n :=
  (realize _ n).symm
    ⟨fun t => K.pair (realize _ n b t) (realize _ n q t) (realize _ n v t), by
      let down : C(ULift.{u} (simplex n),simplex n) := ⟨ULift.down,continuous_uliftDown⟩
      have hc := K.cont ((realize _ n b).comp down) ((realize _ n q).comp down)
        ((realize _ n v).comp down)
        (fun t => DFunLike.congr_fun (congrArg (realize _ n) hq.symm) t.down)
        (fun t => DFunLike.congr_fun (congrArg (realize _ n) hv.symm) t.down)
      exact hc.comp continuous_uliftUp⟩

lemma pairSim_post (b : Sim X n) (q v : Sim Spin.{u} n)
    (hq : post lineClass q = post f b) (hv : post lineClass v = post g b) :
    post lineClass (pairSim K b q v hq hv) = post h b := by
  apply (realize _ n).injective
  apply ContinuousMap.ext
  intro t
  exact (K.lift _ _ _ (DFunLike.congr_fun (congrArg (realize _ n) hq.symm) t)
    (DFunLike.congr_fun (congrArg (realize _ n) hv.symm) t)).symm

variable (L : ℝ →+ Value.{u})

def paired (b : Sim X n) : Sim Spin.{u} n :=
  pairSim K b (takeLift (post f b)) (takeLift (post g b)) (takeLift_eq _) (takeLift_eq _)

def correction (b : Sim X 1) :=
  weight L (paired K b) - weight L (takeLift (post f b)) - weight L (takeLift (post g b))

lemma pair_edge (b : Sim X 1) (q v : Sim Spin.{u} 1)
    (hq : post lineClass q = post f b) (hv : post lineClass v = post g b) :
    weight L (pairSim K b q v hq hv) =
      weight L q + weight L v + correction K L b := by
  obtain ⟨d,hd⟩ := angle_exists (takeLift (post f b)) q ((takeLift_eq _).trans hq.symm)
  obtain ⟨e,he⟩ := angle_exists (takeLift (post g b)) v ((takeLift_eq _).trans hv.symm)
  let s : C(simplex 1,ℝ) := ⟨fun t => d t + e t,by fun_prop⟩
  have hs : ByAngle (paired K b) (pairSim K b q v hq hv) s := by
    intro t
    let x := realize _ 1 b t
    let y := realize _ 1 (takeLift (post f b)) t
    let z := realize _ 1 (takeLift (post g b)) t
    have hy : f x = lineClass y :=
      DFunLike.congr_fun (congrArg (realize _ 1) (takeLift_eq (post f b)).symm) t
    have hz : g x = lineClass z :=
      DFunLike.congr_fun (congrArg (realize _ 1) (takeLift_eq (post g b)).symm) t
    change K.pair x (realize _ 1 q t) (realize _ 1 v t) =
      K.pair x y z * (wind (d t + e t)).val
    rw [hd t,he t,wind_add]
    exact K.scale x y z hy hz _ _
  unfold correction weight
  rw [step_change hs,step_change hd,step_change he]
  simp only [s,ContinuousMap.coe_mk,map_add,map_sub]
  abel

set_option maxHeartbeats 1200000 in
theorem weight_additive : additive (transgress (weight L)) := by
  intro Z _ f g h P
  refine ⟨correction P L,fun b => ?_⟩
  have eq (i : Fin 3) : weight L (faceOf (paired P b) i) =
      weight L (faceOf (takeLift (post f b)) i) +
      weight L (faceOf (takeLift (post g b)) i) + correction P L (faceOf b i) := by
    exact pair_edge P L (faceOf b i) (faceOf (takeLift (post f b)) i)
      (faceOf (takeLift (post g b)) i)
      (congrArg (fun a => faceOf a i) (takeLift_eq (post f b)))
      (congrArg (fun a => faceOf a i) (takeLift_eq (post g b)))
  have eh : post lineClass (paired P b) = post h b :=
    pairSim_post P b (takeLift (post f b)) (takeLift (post g b))
      (takeLift_eq (post f b)) (takeLift_eq (post g b))
  rw [← eh,transgress_eq _ (weight_descends L)]
  unfold transgress curl
  rw [eq,eq,eq]
  abel

end Clutch.Cyclic

end

noncomputable section

namespace Clutch.Cyclic

open CategoryTheory CategoryTheory.Limits AlgebraicTopology MappingPath
open scoped Simplicial unitInterval

universe u

lemma wind_pow (x : ℝ) (k : ℕ) :
    (wind.{u} x).val ^ k = (wind ((k : ℝ)*x)).val := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero,wind_zero]
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,pow_succ,ih,wind_add]

def roundTrip : C(I,phases.{u}) :=
  ⟨fun t => wind t,wind_cover.continuous.comp continuous_subtype_val⟩

lemma disks (k : ℕ) (z : C(I,phases.{u})) :
    ∃ (b : Sim (Base phases.{u}) 2) (q : Sim Spin.{u} 2),
      post lineClass q = post (diskClass k) b ∧
      (∀ s t, realize _ 2 b (cone (s,t)) = Quot.mk _ (s,z t)) ∧
      ∀ s t, realize _ 2 q (cone (s,t)) = capLift k (s,z t) := by
  let f : C(I × I,Base phases.{u}) :=
    ⟨fun p => Quot.mk _ (p.1,z p.2),continuous_quot_mk.comp
      (continuous_fst.prodMk (z.continuous.comp continuous_snd))⟩
  let g : C(I × I,Spin.{u}) := ⟨fun p => capLift k (p.1,z p.2),by fun_prop⟩
  obtain ⟨b,hb⟩ := cone_lift f (fun t u => Quot.sound (Poles.south (z t) (z u)))
  obtain ⟨q,hq⟩ := cone_lift g (fun t u => lift_south k (z t) (z u))
  refine ⟨(realize _ 2).symm b,(realize _ 2).symm q,?_,hb,hq⟩
  apply (realize _ 2).injective
  apply ContinuousMap.ext
  intro t
  obtain ⟨⟨s,v⟩,rfl⟩ := cone_surj t
  change lineClass (q (cone (s,v))) = diskClass k (b (cone (s,v)))
  rw [hq,hb]
  rfl

lemma disk_witness (k : ℕ) :
    ∃ (b c : Sim (Base phases.{u}) 2) (q v : Sim Spin.{u} 2),
      post lineClass q = post (diskClass k) b ∧ post lineClass v = post (diskClass k) c ∧
      (∀ i, faceOf b i = faceOf c i) ∧ faceOf q 1 = faceOf v 1 ∧ faceOf q 2 = faceOf v 2 ∧
      stepSize (faceOf q 0) = stepSize (faceOf v 0) + k := by
  obtain ⟨b,q,hq,hb,hq'⟩ := disks.{u} k roundTrip
  obtain ⟨c,v,hv,hc,hv'⟩ := disks.{u} k (ContinuousMap.const _ (wind 0))
  refine ⟨b,c,q,v,hq,hv,?_,?_,?_,?_⟩
  · intro i
    apply (realize _ 1).injective
    apply ContinuousMap.ext
    intro t
    change realize _ 2 b (edge i t) = realize _ 2 c (edge i t)
    rw [edge_eq,hb,hc]
    fin_cases i
    · exact Quot.sound (Poles.north _ _)
    · exact congrArg (fun a => Quot.mk (Poles _) (coord t,a)) wind_one
    · rfl
  · apply (realize _ 1).injective
    apply ContinuousMap.ext
    intro t
    change realize _ 2 q (edge 1 t) = realize _ 2 v (edge 1 t)
    rw [edge_eq,hq',hv']
    exact congrArg (fun a => capLift k (coord t,a)) wind_one
  · apply (realize _ 1).injective
    apply ContinuousMap.ext
    intro t
    change realize _ 2 q (edge 2 t) = realize _ 2 v (edge 2 t)
    rw [edge_eq,hq',hv']
    rfl
  · let d : C(simplex 1,ℝ) := ⟨fun t => (k : ℝ) * (coord t : ℝ),continuous_const.mul coord.continuous.subtype_val⟩
    have ha : ByAngle (faceOf v 0) (faceOf q 0) d := by
      intro t
      change realize _ 2 q (edge 0 t) = realize _ 2 v (edge 0 t) * (wind (d t)).val
      rw [edge_eq,hq',hv']
      change capLift k (1,wind (coord t)) = capLift k (1,wind 0) * _
      rw [lift_north,lift_north,wind_zero,one_pow,one_mul,wind_pow]
      rfl
    rw [step_change ha]
    simp [d,coord]

end Clutch.Cyclic

end

noncomputable section

namespace Clutch

open Cyclic MappingPath CategoryTheory

universe u

lemma separating_weight {k : ℕ} (hk : 0 < k) :
    ∃ L : ℝ →+ Value.{u}, L k ≠ 0 := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ h
  let L : ℝ →+ Value.{u} :=
    { toFun := fun t => f t • 𝟙 coeff.{u}
      map_zero' := by rw [map_zero,zero_smul]
      map_add' := fun a b => by rw [map_add,add_smul] }
  refine ⟨L,fun he => hf ?_⟩
  have h1 : f k • (1 : ULift.{u} ℚ) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (1 : ULift.{u} ℚ)
  exact (smul_eq_zero.mp h1).resolve_right one_ne_zero

lemma detects_weight {k : ℕ} (L : ℝ →+ Value.{u}) (h : L k ≠ 0) :
    distinguishes (transgress (weight L)) (diskClass k) := by
  obtain ⟨b,c,q,v,hq,hv,he,h1,h2,h0⟩ := disk_witness.{u} k
  refine disk_test _ (weight_descends L) b c he q v hq hv ?_
  unfold curl
  rw [h1,h2]
  intro hh
  have e := sub_left_inj.mp (add_right_cancel hh)
  unfold weight at e
  rw [h0,map_add] at e
  exact h (add_left_cancel (e.trans (add_zero _).symm))

variable {k : ℕ} (F : Filling Spin.{u} k)

theorem positive_shear (hk : 0 < k) : Nonempty (Shear (r k) (monodromy F)) := by
  obtain ⟨L,hL⟩ := separating_weight.{u} hk
  have hv := transgress_closed _ (weight_descends L)
  exact ⟨tensorShear F _ (additive_evaluation _ hv (weight_additive L))
    (detected k _ hv (detects_weight L hL))⟩

theorem positive_moved (hk : 0 < k) : Moved F := by
  obtain ⟨S⟩ := positive_shear F hk
  obtain ⟨d,hd⟩ := S.detects
  refine ⟨d,fun he => ?_⟩
  have h := S.twist ((homology 2).map (diskSection k) d)
  have hr : (homology 2).map (r k) ((homology 2).map (diskSection k) d) = d := by
    have hp : (latitudeMap k).comp (sectionD.{u} k) = ContinuousMap.id _ :=
      ContinuousMap.ext (project_sectionD k)
    exact (push_comp 2 (sectionD k) (latitudeMap k) d).symm.trans (by rw [hp,push_id])
  rw [he,hr] at h
  exact (mul_ne_zero S.ne hd) (add_left_cancel (h.symm.trans (add_zero _).symm))

include F in
theorem reduction_positive (hk : 0 < k) : ¬ Claim.{u} :=
  reduction_shear F (positive_shear F hk).some

theorem reduction_power (hk : 0 < k)
    (h : ContinuousMap.Homotopic (1 : Word.{u}) (obstruction 1 ^ k)) : ¬ Claim.{u} :=
  reduction_positive ((filling_iff k).mpr h).some hk

end Clutch

end

noncomputable section

namespace Clutch.Twist

open scoped Quaternion unitInterval
open ContinuousMap

universe u

def leftC (q : ℍ) : ℂ := ⟨q.re,q.imI⟩
def rightC (q : ℍ) : ℂ := ⟨q.imJ,q.imK⟩
def pack (z w : ℂ) : ℍ := ⟨z.re,z.im,w.re,w.im⟩

lemma pack_pair (q : ℍ) : pack (leftC q) (rightC q) = q := rfl

lemma pack_zero {z w : ℂ} (h : pack z w = 0) : z = 0 ∧ w = 0 :=
  ⟨congrArg leftC h,congrArg rightC h⟩

lemma left_cont : Continuous leftC := by
  have e : leftC = fun q : ℍ => (q.re : ℂ) + (q.imI : ℂ) * Complex.I := by
    funext q
    exact (Complex.re_add_im (leftC q)).symm
  rw [e]
  exact (Complex.continuous_ofReal.comp Quaternion.continuous_re).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imI).mul continuous_const)

lemma right_cont : Continuous rightC := by
  have e : rightC = fun q : ℍ => (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I := by
    funext q
    exact (Complex.re_add_im (rightC q)).symm
  rw [e]
  exact (Complex.continuous_ofReal.comp Quaternion.continuous_imJ).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imK).mul continuous_const)

lemma pack_cont {X : Type*} [TopologicalSpace X] {z w : X → ℂ}
    (hz : Continuous z) (hw : Continuous w) : Continuous (fun x => pack (z x) (w x)) := by
  have hc : Continuous (fun x : ℂ => (x : ℍ)) :=
    Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional
  have e (a b : ℂ) : pack a b = (a : ℍ) + (b : ℍ) * qj := by
    ext <;> simp [pack] <;> simp [qj]
  simp_rw [e]
  exact (hc.comp hz).add ((hc.comp hw).mul continuous_const)

lemma raw_ne (a : Spin.{u}) : raw a ≠ 0 :=
  norm_ne_zero_iff.mp ((raw_norm a).trans_ne one_ne_zero)

def unitize (q : ℍ) (h : q ≠ 0) : Spin.{u} :=
  ULift.up ⟨‖q‖⁻¹ • q, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩

lemma unitize_cont {X : Type*} [TopologicalSpace X] {f : X → ℍ}
    (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous (fun x => unitize.{u} (f x) (h x)) :=
  continuous_uliftUp.comp (((hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (h x))).smul
    hf).subtype_mk _)

lemma unitize_raw {q : ℍ} (h : q ≠ 0) {a : Spin.{u}} (e : q = raw a) :
    unitize q h = a := by
  apply raw_injective
  change ‖q‖⁻¹ • q = raw a
  rw [e,raw_norm,inv_one,one_smul]

lemma unitize_action {q r : ℍ} (hq : q ≠ 0) (hr : r ≠ 0) (a b : Spin.{u})
    (e : q = raw a * r * raw b) : unitize q hq = a * unitize r hr * b := by
  apply raw_injective
  rw [map_mul,map_mul]
  change ‖q‖⁻¹ • q = raw a * (‖r‖⁻¹ • r) * raw b
  rw [e,norm_mul,norm_mul,raw_norm,raw_norm,one_mul,mul_one,mul_smul_comm,smul_mul_assoc]

lemma qj_norm : ‖qj‖ = 1 := by
  rw [norm_eq_sqrt_real_inner,Quaternion.inner_self,Quaternion.normSq_def']
  norm_num [qj]

def unitJ : Spin.{u} := ULift.up ⟨qj,mem_sphere_zero_iff_norm.mpr qj_norm⟩

lemma raw_unitJ : raw unitJ.{u} = qj := rfl

lemma raw_unitJ_inv : raw (unitJ.{u})⁻¹ = -qj := by
  have he : qj * qj = -1 := by
    ext <;> (first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] | rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]) <;> norm_num [qj]
  calc
    _ = raw (unitJ.{u})⁻¹ * (raw unitJ.{u} * -qj) := by rw [raw_unitJ,mul_neg,he,neg_neg,mul_one]
    _ = -qj := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

def square : C(Spin.{u},Spin.{u}) := ⟨fun a => a ^ 2,by fun_prop⟩

lemma spin_path (a b : Spin.{u}) : Nonempty (Path a b) := by
  let := spin_sc.{u}
  exact ⟨PathConnectedSpace.somePath a b⟩

end Clutch.Twist

end

noncomputable section

namespace Clutch.Twist

open scoped Quaternion unitInterval
open ContinuousMap

universe u

def bend (s : ℝ) (z : ℂ) : ℂ :=
  (1 - (s : ℂ)) + 2 * s * (z.re : ℂ) + (s : ℂ) * (1 - s) * Complex.I

def sweep (s : ℝ) (q : ℍ) : ℍ :=
  pack (leftC q ^ 2 - s * ((rightC q).re ^ 2 + (rightC q).im ^ 2 : ℝ))
    (bend s (leftC q) * rightC q)

lemma sweep_zero (q : ℍ) : sweep 0 q = pack (leftC q ^ 2) (rightC q) := by
  simp [sweep,bend]

lemma sweep_one (q : ℍ) : sweep 1 q = q ^ 2 := by
  ext <;> rw [pow_two] <;> (first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] | rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]) <;> simp [sweep,bend,pack,leftC,rightC,pow_two] <;> ring

lemma sweep_ne (t : I) (a : Spin.{u}) : sweep t (raw a) ≠ 0 := by
  by_cases h1 : (t : ℝ) = 1
  · rw [h1,sweep_one]
    exact pow_ne_zero _ (raw_ne a)
  have hb : bend t (leftC (raw a)) ≠ 0 := by
    intro he
    have hp := t.property.1
    have hlt := lt_of_le_of_ne t.property.2 h1
    have ht : (t : ℝ) = 0 := by
      by_contra hn
      have hpos := mul_pos (lt_of_le_of_ne hp (Ne.symm hn)) (sub_pos.mpr hlt)
      apply hpos.ne'
      have e := congrArg Complex.im he
      norm_num [bend,Complex.mul_im,Complex.mul_re] at e
      rcases e with e | e
      · simp [e]
      · rw [e,mul_zero]
    simp [bend,ht] at he
  intro he
  obtain ⟨hx,hy⟩ := pack_zero he
  have hw := (mul_eq_zero.mp hy).resolve_left hb
  rw [hw] at hx
  have hz : leftC (raw a) = 0 := by simpa using hx
  apply raw_ne a
  rw [← pack_pair (raw a),hz,hw]
  rfl

lemma sweep_cont : Continuous (fun p : I × Spin.{u} => sweep p.1 (raw p.2)) := by
  have hz := left_cont.comp (raw_cont.{u}.comp (continuous_snd (X := I)))
  have hw := right_cont.comp (raw_cont.{u}.comp (continuous_snd (X := I)))
  change Continuous (fun p : I × Spin.{u} => leftC (raw p.2)) at hz
  change Continuous (fun p : I × Spin.{u} => rightC (raw p.2)) at hw
  have hc : Continuous (fun p : I × Spin.{u} => (raw p.2).re) :=
    Quaternion.continuous_re.comp (raw_cont.comp continuous_snd)
  have hj : Continuous (fun p : I × Spin.{u} => (raw p.2).imJ) :=
    Quaternion.continuous_imJ.comp (raw_cont.comp continuous_snd)
  have hk : Continuous (fun p : I × Spin.{u} => (raw p.2).imK) :=
    Quaternion.continuous_imK.comp (raw_cont.comp continuous_snd)
  unfold sweep bend
  apply pack_cont <;> fun_prop

def first : C(Spin.{u},Spin.{u}) :=
  ⟨fun a => unitize _ (sweep_ne 0 a),
    unitize_cont (sweep_cont.comp (continuous_const.prodMk continuous_id)) (sweep_ne 0)⟩

lemma first_square : Homotopic first.{u} square := by
  refine ⟨{ toFun := fun p => unitize _ (sweep_ne p.1 p.2)
            continuous_toFun := unitize_cont sweep_cont (fun p => sweep_ne p.1 p.2)
            map_zero_left := fun _ => rfl
            map_one_left := fun a => unitize_raw _ ?_ }⟩
  change sweep 1 (raw a) = raw (a ^ 2)
  rw [sweep_one,map_pow]

def second : C(Spin.{u},Spin.{u}) :=
  ⟨fun a => first (a * (unitJ.{u})⁻¹) * unitJ,by fun_prop⟩

lemma second_square : Homotopic second.{u} square := by
  obtain ⟨p⟩ := spin_path unitJ.{u} 1
  refine Homotopic.trans (g := first) ?_ first_square
  exact ⟨{ toFun := fun x => first (x.2 * (p x.1)⁻¹) * p x.1
           continuous_toFun := by fun_prop
           map_zero_left := by intro a; rw [p.source]; rfl
           map_one_left := by intro a; simp }⟩

def both : C(Spin.{u},Spin.{u}) := first.comp second

lemma both_four : Homotopic both.{u} (⟨fun a => a ^ 4,by fun_prop⟩ : C(Spin,Spin)) := by
  have he : square.{u}.comp square = (⟨fun a => a ^ 4,by fun_prop⟩ : C(Spin,Spin)) := by
    apply ContinuousMap.ext
    intro a
    change (a ^ 2) ^ 2 = a ^ 4
    rw [← pow_mul]
  rw [← he]
  exact first_square.comp second_square

end Clutch.Twist

end

noncomputable section

namespace Clutch.Twist

open scoped Quaternion ComplexConjugate
open ContinuousMap

universe u

def Weights (a b : Spin.{u}) (x y : ℂ) : Prop :=
  leftC (raw a) = leftC (raw b) * x ∧ rightC (raw a) = rightC (raw b) * y

lemma Weights.unique {a b c : Spin.{u}} {x y : ℂ} (h : Weights a c x y)
    (k : Weights b c x y) : a = b := by
  apply raw_injective
  rw [← pack_pair (raw a),← pack_pair (raw b),h.1,h.2,k.1,k.2]

lemma pack_norm (z w : ℂ) : ‖pack z w‖ = Real.sqrt (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  rw [norm_eq_sqrt_real_inner,Quaternion.inner_self,Quaternion.normSq_def',
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  congr 1
  dsimp [pack]
  ring

lemma left_scale (r : ℝ) (q : ℍ) : leftC (r • q) = (r : ℂ) * leftC q := by
  apply Complex.ext <;> simp [leftC]

lemma right_scale (r : ℝ) (q : ℍ) : rightC (r • q) = (r : ℂ) * rightC q := by
  apply Complex.ext <;> simp [rightC]

lemma Weights.first_map {a b : Spin.{u}} {x y : ℂ} (h : Weights a b x y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Weights (first a) (first b) (x ^ 2) y := by
  have e (g : Spin.{u}) : raw (first g) =
      ‖pack (leftC (raw g) ^ 2) (rightC (raw g))‖⁻¹ •
        pack (leftC (raw g) ^ 2) (rightC (raw g)) := by
    change ‖sweep 0 (raw g)‖⁻¹ • sweep 0 (raw g) = _
    rw [sweep_zero]
  unfold Weights
  rw [e,e,h.1,h.2,pack_norm,pack_norm,norm_pow,norm_pow,norm_mul,norm_mul,hx,hy,
    mul_one,mul_one,left_scale,left_scale,right_scale,right_scale]
  change _ * (leftC (raw b) * x) ^ 2 = _ * (leftC (raw b) ^ 2) * x ^ 2 ∧
    _ * (rightC (raw b) * y) = _ * rightC (raw b) * y
  rw [mul_pow,← mul_assoc,← mul_assoc]
  exact ⟨rfl,rfl⟩

lemma pairs_j (q : ℍ) : leftC (q * qj) = -rightC q ∧ rightC (q * qj) = leftC q := by
  constructor <;> apply Complex.ext <;>
    simp [leftC,rightC] <;> simp [qj]

lemma pairs_neg_j (q : ℍ) :
    leftC (q * -qj) = rightC q ∧ rightC (q * -qj) = -leftC q := by
  constructor <;> apply Complex.ext <;>
    simp [leftC,rightC] <;> simp [qj]

lemma Weights.second_map {a b : Spin.{u}} {x y : ℂ} (h : Weights a b x y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : Weights (second a) (second b) x (y ^ 2) := by
  have h' : Weights (a * unitJ⁻¹) (b * unitJ⁻¹) y x := by
    unfold Weights
    rw [map_mul,map_mul,raw_unitJ_inv,(pairs_neg_j _).1,(pairs_neg_j _).1,
      (pairs_neg_j _).2,(pairs_neg_j _).2,h.1,h.2,neg_mul]
    exact ⟨rfl,rfl⟩
  have k := h'.first_map hy hx
  unfold Weights
  simp only [second,coe_mk,map_mul,raw_unitJ,(pairs_j _).1,(pairs_j _).2]
  rw [k.1,k.2,neg_mul (rightC _) x]
  exact ⟨rfl,rfl⟩

lemma phase_right (a : Spin.{u}) (z : Phase) :
    Weights (a * embed z) a z.val (conj z.val) := by
  unfold Weights
  rw [map_mul]
  change leftC (raw a * (z.val : ℍ)) = _ ∧ rightC (raw a * (z.val : ℍ)) = _
  constructor <;> apply Complex.ext <;>
    simp [leftC,rightC]

lemma phase_left (a : Spin.{u}) (z : Phase) :
    Weights (embed z * a) a z.val z.val := by
  unfold Weights
  rw [map_mul]
  change leftC ((z.val : ℍ) * raw a) = _ ∧ rightC ((z.val : ℍ) * raw a) = _
  constructor <;> apply Complex.ext <;>
    simp [leftC,rightC] <;> ring

end Clutch.Twist

end

noncomputable section

namespace Clutch.Twist

open scoped Quaternion ComplexConjugate
open ContinuousMap

universe u

lemma right_both (a : Spin.{u}) (z : Phase) : both (a * embed z) = both a * embed z ^ 2 := by
  have hz := mem_sphere_zero_iff_norm.mp z.property
  have hc : ‖conj z.val‖ = 1 := (Complex.norm_conj _).trans hz
  have k := ((phase_right a z).second_map hz hc).first_map hz (by rw [norm_pow,hc,one_pow])
  rw [← map_pow]
  apply k.unique
  have hw := phase_right (both a) (z ^ 2)
  change Weights _ _ (z.val ^ 2) (conj (z.val ^ 2)) at hw
  rw [map_pow (starRingEnd ℂ)] at hw
  exact hw

lemma twist_weights (a : Spin.{u}) (z : Phase) :
    Weights ((embed z)⁻¹ * a * embed z) a 1 (conj z.val ^ 2) := by
  have h := phase_left ((embed z)⁻¹ * a * embed z) z
  rw [← mul_assoc,mul_inv_cancel_left] at h
  have hz := mem_sphere_zero_iff_norm.mp z.property
  have hi : z.val * conj z.val = 1 := by rw [Complex.mul_conj',hz,Complex.ofReal_one,one_pow]
  have hx := congrArg (· * conj z.val) (h.1.symm.trans (phase_right a z).1)
  have hy := congrArg (· * conj z.val) (h.2.symm.trans (phase_right a z).2)
  simp only [mul_assoc,hi,mul_one] at hx hy
  rw [mul_assoc]
  exact ⟨by rw [hx,mul_one],by rw [pow_two]; exact hy⟩

lemma twist_second (a : Spin.{u}) (z : Phase) :
    second ((embed z)⁻¹ * a * embed z) = (embed z ^ 2)⁻¹ * second a * embed z ^ 2 := by
  have hz := mem_sphere_zero_iff_norm.mp z.property
  have k := (twist_weights a z).second_map norm_one (by
    rw [norm_pow,Complex.norm_conj,hz,one_pow])
  rw [← map_pow]
  apply k.unique
  have hw := twist_weights (second a) (z ^ 2)
  change Weights _ _ 1 (conj (z.val ^ 2) ^ 2) at hw
  rw [map_pow (starRingEnd ℂ)] at hw
  exact hw

def delta : Word.{u} :=
  ⟨fun p => both p.1 * second (p.1⁻¹ * p.2 * p.1) * (both p.1)⁻¹ * (second p.2)⁻¹,
    by fun_prop⟩

lemma delta_phase (a h : Spin.{u}) (z : Phase) : delta (a * embed z,h) = delta (a,h) := by
  simp only [delta,coe_mk,right_both]
  rw [show (a * embed z)⁻¹ * h * (a * embed z) =
    (embed z)⁻¹ * (a⁻¹ * h * a) * embed z by group,twist_second]
  group

lemma delta_line (a b h : Spin.{u}) (e : lineClass a = lineClass b) : delta (a,h) = delta (b,h) := by
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp e
  have he : a * embed z = b := by rw [hz,mul_inv_cancel_left]
  exact (delta_phase a h z).symm.trans (congrArg (fun c => delta (c,h)) he)

lemma first_one : first (1 : Spin.{u}) = 1 := by
  refine unitize_raw (sweep_ne 0 _) ?_
  change sweep 0 (raw (1 : Spin.{u})) = raw (1 : Spin.{u})
  rw [sweep_zero,map_one]
  change pack ((1 : ℂ) ^ 2) 0 = 1
  rw [one_pow]
  rfl

lemma second_one : second (1 : Spin.{u}) = 1 := by
  change first (1 * unitJ⁻¹) * unitJ.{u} = 1
  rw [one_mul]
  suffices first unitJ.{u}⁻¹ = unitJ⁻¹ by rw [this,inv_mul_cancel]
  refine unitize_raw (sweep_ne 0 _) ?_
  change sweep 0 (raw unitJ.{u}⁻¹) = raw unitJ.{u}⁻¹
  rw [sweep_zero,raw_unitJ_inv]
  have e : leftC (-qj) = 0 := by apply Complex.ext <;> simp [leftC] <;> simp [qj]
  rw [e,zero_pow (by decide : (2 : ℕ) ≠ 0),← e]
  rfl

lemma delta_one (h : Spin.{u}) : delta (1,h) = 1 := by
  simp [delta,both,second_one,first_one]

end Clutch.Twist

end

noncomputable section

namespace Clutch.Twist

open scoped Quaternion unitInterval
open ContinuousMap

universe u

def mirror : C(Spin.{u},Spin.{u}) :=
  ⟨fun a => pole.val * a * unitJ,(continuous_const.mul continuous_id).mul continuous_const⟩

lemma mirror_id : Homotopic mirror.{u} (ContinuousMap.id _) := by
  obtain ⟨p⟩ := spin_path (pole.val : Spin.{u}) 1
  obtain ⟨q⟩ := spin_path unitJ.{u} 1
  exact ⟨{ toFun := fun x => p x.1 * x.2 * q x.1
           continuous_toFun := by fun_prop
           map_zero_left := by intro a; rw [p.source,q.source]; rfl
           map_one_left := by intro a; simp }⟩

def flipQ (q : ℍ) : ℍ := ⟨q.re,-q.imI,q.imJ,q.imK⟩

lemma flip_twice (q : ℍ) : flipQ (flipQ q) = q := by ext <;> simp [flipQ]

lemma flip_calc (q : ℍ) (h : q.re = 0) : qi * (-q) * -qi = flipQ q := by
  have e : qi * q = (⟨-q.imI,0,-q.imK,q.imJ⟩ : ℍ) := by
    ext
    · rw [Quaternion.re_mul]; simp [qi]
    · rw [Quaternion.imI_mul]; simp [qi,h]
    · rw [Quaternion.imJ_mul]; simp [qi]
    · rw [Quaternion.imK_mul]; simp [qi]
  rw [mul_neg qi q,neg_mul_neg]
  have hh : qi * q * qi = flipQ q := by
    ext <;> (first | rw [Quaternion.re_mul] | rw [Quaternion.imI_mul] | rw [Quaternion.imJ_mul] | rw [Quaternion.imK_mul]) <;> rw [e] <;> simp [qi,flipQ,h]
  exact hh

lemma raw_pole_inv : raw (pole.val : Spin.{u})⁻¹ = -qi := by
  calc
    _ = raw (pole.val : Spin.{u})⁻¹ * (raw (pole.val : Spin.{u}) * -qi) := by
      rw [raw_pole,mul_neg,qi_sq,neg_neg,mul_one]
    _ = -qi := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

lemma vector_line (a : Spin.{u}) : vector (lineClass a) = raw a * qi * raw a⁻¹ := by
  change raw (hopfValue (QuotientGroup.mk a)) = _
  rw [hopf_mk,map_mul,map_mul,raw_pole]

lemma vector_mirror (a : Spin.{u}) :
    vector (lineClass (mirror a)) = flipQ (vector (lineClass a)) := by
  have e : qj * qi * -qj = -qi := by
    have w : qj * qi = -(qi * qj) := by
      ext
      · rw [Quaternion.re_neg,Quaternion.re_mul,Quaternion.re_mul]; norm_num [qi,qj]
      · rw [Quaternion.imI_neg,Quaternion.imI_mul,Quaternion.imI_mul]; norm_num [qi,qj]
      · rw [Quaternion.imJ_neg,Quaternion.imJ_mul,Quaternion.imJ_mul]; norm_num [qi,qj]
      · rw [Quaternion.imK_neg,Quaternion.imK_mul,Quaternion.imK_mul]; norm_num [qi,qj]
    have hw : qj * -qj = 1 := by
      rw [← raw_unitJ_inv.{u},← raw_unitJ.{u},← map_mul,mul_inv_cancel,map_one]
    rw [w,neg_mul,mul_assoc,hw,mul_one]
  rw [← flip_calc (vector (lineClass a)) (hopf_re (lineClass a)),vector_line,vector_line]
  change raw (pole.val * a * unitJ) * qi * raw (pole.val * a * unitJ)⁻¹ = _
  rw [mul_inv_rev,mul_inv_rev,map_mul,map_mul,map_mul,map_mul,raw_unitJ,raw_unitJ_inv,
    raw_pole,raw_pole_inv]
  simp only [mul_assoc]
  rw [← mul_assoc qi (-qj),← mul_assoc qj,← mul_assoc qj qi (-qj),e]
  simp only [neg_mul,mul_neg,mul_assoc]

def level (a : Spin.{u}) : ℝ := (vector (lineClass a)).imI

def upper : C(Spin.{u},Axis.{u}) where
  toFun a := if 0 ≤ level a then lineClass a else lineClass (mirror a)
  continuous_toFun := by
    apply continuous_if_le continuous_const
      (Quaternion.continuous_imI.comp (vector.continuous.comp lineClass.continuous))
      lineClass.continuous.continuousOn (lineClass.continuous.comp mirror.continuous).continuousOn
    intro a h
    apply vector_inj
    rw [Function.comp_apply,vector_mirror]
    change (0 : ℝ) = (vector (lineClass a)).imI at h
    ext <;> simp [flipQ,← h]

lemma upper_nonneg (a : Spin.{u}) : 0 ≤ (vector (upper a)).imI := by
  change 0 ≤ (vector (if 0 ≤ level a then lineClass a else lineClass (mirror a))).imI
  split
  · assumption
  · rename_i h
    rw [vector_mirror]
    exact neg_nonneg.mpr (le_of_not_ge h)

end Clutch.Twist

end

noncomputable section

namespace Clutch.Twist

open scoped Quaternion unitInterval
open ContinuousMap

universe u

def arcQ : C(I × Spin.{u},ℍ) :=
  ⟨fun p => (p.1 : ℝ) • vector (upper p.2) + qi,
    (continuous_fst.subtype_val.smul
      (vector.continuous.comp (upper.continuous.comp continuous_snd))).add continuous_const⟩

lemma arc_ne (p : I × Spin.{u}) : arcQ p ≠ 0 := by
  intro he
  have hi := congrArg (fun q : ℍ => q.imI) he
  change ((p.1 : ℝ) • vector (upper p.2) + qi).imI = 0 at hi
  rw [Quaternion.imI_add,Quaternion.imI_smul,smul_eq_mul] at hi
  exact (add_pos_of_nonneg_of_pos (mul_nonneg p.1.property.1 (upper_nonneg p.2))
    (show 0 < qi.imI from zero_lt_one)).ne' hi

def upperLift : C(Spin.{u},Spin.{u}) :=
  ⟨fun a => unitize _ (arc_ne (1,a)),
    unitize_cont (arcQ.continuous.comp (continuous_const.prodMk continuous_id))
      (fun a => arc_ne (1,a))⟩

lemma upperLift_line (a : Spin.{u}) : lineClass (upperLift a) = upper a := by
  have he : arcQ (1,a) * qi = vector (upper a) * arcQ (1,a) := by
    change ((1 : ℝ) • vector (upper a) + qi) * qi =
      vector (upper a) * ((1 : ℝ) • vector (upper a) + qi)
    rw [one_smul,add_mul,mul_add,qi_sq,vector_sq,add_comm]
  have he' : raw (upperLift a) * qi = vector (upper a) * raw (upperLift a) := by
    change (‖arcQ (1,a)‖⁻¹ • arcQ (1,a)) * qi =
      vector (upper a) * (‖arcQ (1,a)‖⁻¹ • arcQ (1,a))
    rw [smul_mul_assoc,he,mul_smul_comm]
  apply vector_inj
  rw [vector_line,he',mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

lemma const_one (c : Spin.{u}) : Homotopic (ContinuousMap.const Spin.{u} c) 1 := by
  obtain ⟨p⟩ := spin_path c 1
  exact ⟨{ toFun := fun x => p x.1
           continuous_toFun := by fun_prop
           map_zero_left := fun _ => p.source
           map_one_left := fun _ => p.target }⟩

lemma upperLift_null : Homotopic upperLift.{u} 1 := by
  refine Homotopic.trans ?_ (const_one (pole.val : Spin.{u}))
  apply Homotopic.symm
  refine ⟨{ toFun := fun p => unitize _ (arc_ne p)
            continuous_toFun := unitize_cont arcQ.continuous arc_ne
            map_zero_left := fun a => unitize_raw _ ?_
            map_one_left := fun _ => rfl }⟩
  change arcQ (0,a) = raw (pole.val : Spin.{u})
  simp [arcQ,raw_pole]

def act (f : C(Spin.{u},Spin.{u})) : Word.{u} :=
  ⟨fun p => delta (f p.1,p.2),by fun_prop⟩

lemma act_path {f g : C(Spin.{u},Spin.{u})} (h : Homotopic f g) :
    Homotopic (act f) (act g) := by
  obtain ⟨H⟩ := h
  exact ⟨{ toFun := fun p => delta (H (p.1,p.2.1),p.2.2)
           continuous_toFun := by fun_prop
           map_zero_left := by intro p; rw [H.apply_zero]; rfl
           map_one_left := by intro p; rw [H.apply_one]; rfl }⟩

lemma act_one : act.{u} 1 = 1 := ContinuousMap.ext fun p => delta_one p.2

lemma folded_identity : delta.{u} * (act upperLift)⁻¹ * act mirror = act (mirror.comp upperLift) := by
  apply ContinuousMap.ext
  rintro ⟨a,h⟩
  change delta (a,h) * (delta (upperLift a,h))⁻¹ * delta (mirror a,h) =
    delta (mirror (upperLift a),h)
  have e := upperLift_line a
  change lineClass (upperLift a) = if 0 ≤ level a then lineClass a else lineClass (mirror a) at e
  split at e
  · rw [delta_line _ _ h e,mul_inv_cancel,one_mul]
    apply delta_line
    apply vector_inj
    rw [vector_mirror,vector_mirror,e]
  · rw [delta_line _ _ h e,inv_mul_cancel_right]
    apply delta_line
    apply vector_inj
    rw [vector_mirror,e,vector_mirror,flip_twice]

lemma word_pair {f g p q : Word.{u}} (h : Homotopic f g) (k : Homotopic p q) :
    Homotopic (f*p) (g*q) :=
  (Homotopic.refl (⟨fun x => x.1 * x.2,by fun_prop⟩ : Word.{u})).comp (h.prodMk k)

lemma word_inv {f g : Word.{u}} (h : Homotopic f g) : Homotopic f⁻¹ g⁻¹ :=
  (Homotopic.refl (⟨fun x => x⁻¹,by fun_prop⟩ : C(Spin.{u},Spin.{u}))).comp h

theorem delta_square : Homotopic (delta.{u} ^ 2) 1 := by
  have h := act_path upperLift_null.{u}
  rw [act_one] at h
  have k : Homotopic (act mirror.{u}) delta := by
    have he : act (ContinuousMap.id Spin.{u}) = delta := ContinuousMap.ext fun _ => rfl
    have l := act_path mirror_id.{u}
    rw [he] at l
    exact l
  have v := word_pair (word_pair (.refl delta) (word_inv h)) k
  rw [folded_identity,inv_one,mul_one,← pow_two] at v
  have w := act_path (mirror_id.{u}.comp (.refl upperLift))
  rw [ContinuousMap.id_comp] at w
  exact v.symm.trans (w.trans h)

end Clutch.Twist

end

noncomputable section

namespace Clutch.Twist

open ContinuousMap

universe u

def reverseA : C(Spin.{u} × Spin.{u},Spin.{u} × Spin.{u}) :=
  ⟨fun p => (p.1⁻¹,p.2),by fun_prop⟩

def squareH : C(Spin.{u} × Spin.{u},Spin.{u} × Spin.{u}) :=
  ⟨fun p => (p.1,p.2 ^ 2),by fun_prop⟩

def exchange : C(Spin.{u} × Spin.{u},Spin.{u} × Spin.{u}) :=
  ⟨fun p => (p.2⁻¹,p.1⁻¹),by fun_prop⟩

lemma word_power {f g : Word.{u}} (h : Homotopic f g) (n : ℕ) :
    Homotopic (f ^ n) (g ^ n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact word_pair ih h

lemma squareH_power :
    Homotopic ((obstruction.{u} 1).comp squareH) (obstruction 1 ^ 2) := by
  have h := word_inv ((obstruction_power.{u} 2).comp (Homotopic.refl exchange))
  have e : ((obstruction.{u} 2).comp exchange)⁻¹ = (obstruction 1).comp squareH := by
    apply ContinuousMap.ext
    rintro ⟨a,b⟩
    simp only [inv_apply,comp_apply,exchange,coe_mk,obstruction,squareH]
    group
  have d : ((obstruction.{u} 1 ^ 2).comp exchange)⁻¹ = obstruction 1 ^ 2 := by
    apply ContinuousMap.ext
    rintro ⟨a,b⟩
    simp only [inv_apply,comp_apply,exchange,coe_mk,obstruction,pow_apply]
    rw [← inv_pow]
    congr 1
    group
  rw [e,d] at h
  exact h

lemma delta_commutator : Homotopic (delta.{u}.comp reverseA) ((obstruction 3).comp squareH) := by
  obtain ⟨B⟩ := both_four.{u}
  obtain ⟨F⟩ := second_square.{u}
  let K : Homotopy (delta.comp reverseA) ((obstruction 3).comp squareH) :=
    { toFun := fun p => B (p.1,p.2.1⁻¹) * F (p.1,p.2.1 * p.2.2 * p.2.1⁻¹) *
        (B (p.1,p.2.1⁻¹))⁻¹ * (F (p.1,p.2.2))⁻¹
      continuous_toFun := by fun_prop
      map_zero_left := by
        rintro ⟨a,b⟩
        simp [delta,reverseA]
      map_one_left := by
        rintro ⟨a,b⟩
        rw [F.apply_one,F.apply_one,B.apply_one]
        simp only [coe_mk,square,comp_apply,obstruction,squareH]
        rw [conj_pow]
        group }
  exact ⟨K⟩

lemma delta_six : Homotopic (delta.{u}.comp reverseA) (obstruction 1 ^ 6) := by
  have h := (obstruction_power.{u} 3).comp (Homotopic.refl squareH)
  have e : (obstruction.{u} 1 ^ 3).comp squareH = ((obstruction 1).comp squareH) ^ 3 :=
    ContinuousMap.ext fun x => by simp only [comp_apply,pow_apply]
  rw [e] at h
  have k := word_power squareH_power.{u} 3
  rw [← pow_mul] at k
  exact delta_commutator.trans (h.trans k)

theorem twelve : Homotopic (1 : Word.{u}) (obstruction 1 ^ 12) := by
  have h := delta_square.{u}.symm.comp (Homotopic.refl reverseA)
  have e : (delta.{u} ^ 2).comp reverseA = (delta.comp reverseA) ^ 2 :=
    ContinuousMap.ext fun x => by simp only [comp_apply,pow_apply]
  rw [e] at h
  have k := word_power delta_six.{u} 2
  rw [← pow_mul] at k
  exact h.trans k

theorem torsion : ∃ k : ℕ, 0 < k ∧ Homotopic (1 : Word.{u}) (obstruction 1 ^ k) :=
  ⟨12,by decide,twelve⟩

end Clutch.Twist

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95848.main) :=
  Clutch.reduction_power (k := 12) (by decide) Clutch.Twist.twelve
