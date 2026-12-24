import OMAStatements.S_mo_188318

open OMA.S_mo_188318 CategoryTheory CategoryTheory.Limits Opposite unitInterval

namespace OMA.P

variable {Q : Type} [TopologicalSpace Q]

/-! ### Further constructions, used for the results which are not part of `main` -/

section Extra

/-- `ConnMovie S A B c`: as `Movie`, but no loop is created from nothing and none disappears: the
only moves are deformation, concatenation and cutting. If `A` is a single loop, then every piece of
the surface is connected to that loop, so the surface is connected. -/
inductive ConnMovie (S : Set (ZerothHomotopy (FreeLoop Q))) :
    Multiset (FreeLoop Q) → Multiset (FreeLoop Q) → (chains Q).X 2 → Prop
  | rest (A : Multiset (FreeLoop Q)) (hA : ∀ γ ∈ A, comp γ ∈ S) : ConnMovie S A A 0
  | deform {A B c} {α β : FreeLoop Q} (P : Path α β) (hP : ∀ s, comp (P s) ∈ S)
      (m : ConnMovie S A (α ::ₘ B) c) : ConnMovie S A (β ::ₘ B) (c + annulusChain P)
  | merge {A B c} {x : Q} (a b : Path x x) (hab : comp (ofPath (a.trans b)) ∈ S)
      (m : ConnMovie S A (ofPath a ::ₘ ofPath b ::ₘ B) c) :
      ConnMovie S A (ofPath (a.trans b) ::ₘ B) (c + pantsChain a b)
  | split {A B c} {x : Q} (a b : Path x x)
      (ha : comp (ofPath a) ∈ S) (hb : comp (ofPath b) ∈ S)
      (m : ConnMovie S A (ofPath (a.trans b) ::ₘ B) c) :
      ConnMovie S A (ofPath a ::ₘ ofPath b ::ₘ B) (c - pantsChain a b)

/-- The source construction: start with one constant loop, deform, cut and concatenate through loops
of `S`, and end with one constant loop. The surface is closed by a constant disc at both ends. -/
def sourceClasses (S : Set (ZerothHomotopy (FreeLoop Q))) : Set (H₂ Q) :=
  {h | ∃ (x y : Q) (c : (chains Q).X 2),
    ConnMovie S {ofPath (Path.refl x)} {ofPath (Path.refl y)} c ∧
    IsClassOf (c - diskChain x + diskChain y) h}

/-- The cyclic convention with a single loop: start with one loop of `S`, deform, cut and concatenate,
return to the same loop, and glue the ends. A loop of loops is the case where the loop is only
deformed. -/
def singleLoopClasses (S : Set (ZerothHomotopy (FreeLoop Q))) : Set (H₂ Q) :=
  {h | ∃ (γ : FreeLoop Q) (c : (chains Q).X 2), ConnMovie S {γ} {γ} c ∧ IsClassOf c h}

/-- The reversed loop. -/
def rev (γ : FreeLoop Q) : FreeLoop Q :=
  ⟨γ.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩, by
    show γ.1 (unitInterval.symm 0) = γ.1 (unitInterval.symm 1)
    rw [unitInterval.symm_zero, unitInterval.symm_one]
    exact γ.2.symm⟩

/-- The reversible part of `S`: the classes of loops which are in `S` together with their reversal. -/
def reversiblePart (S : Set (ZerothHomotopy (FreeLoop Q))) : Set (ZerothHomotopy (FreeLoop Q)) :=
  {s | ∃ γ : FreeLoop Q, s = comp γ ∧ comp γ ∈ S ∧ comp (rev γ) ∈ S}

variable (Q) in
/-- The classes of the contractible loops. -/
def contractibleLoops : Set (ZerothHomotopy (FreeLoop Q)) :=
  {s | ∃ x : Q, s = comp (ofPath (Path.refl x))}

/-! ### Spherical classes -/

/-- The unit sphere in `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Latitude and longitude: `(s, t) ↦ (sin πs cos 2πt, sin πs sin 2πt, cos πs)`. -/
noncomputable def latLong : C(I × I, S2) where
  toFun z := ⟨!₂[Real.sin (Real.pi * z.1) * Real.cos (2 * Real.pi * z.2),
      Real.sin (Real.pi * z.1) * Real.sin (2 * Real.pi * z.2), Real.cos (Real.pi * z.1)], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (Real.sin (Real.pi * z.1)) ^ 2 *
      Real.sin_sq_add_cos_sq (2 * Real.pi * z.2) + Real.sin_sq_add_cos_sq (Real.pi * z.1)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The parallels of the sphere, from the constant loop at the north pole to the constant loop at
the south pole, mapped to `Q` by `f`. -/
noncomputable def parallels (f : C(S2, Q)) :
    Path (ofPath (Path.refl (f (latLong (0, 0))))) (ofPath (Path.refl (f (latLong (1, 0))))) where
  toFun s := ⟨⟨fun t ↦ f (latLong (s, t)), by fun_prop⟩, by
    refine congrArg f (Subtype.ext ?_)
    ext i; fin_cases i <;> simp [latLong]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun z : I × I ↦ f (latLong (z.1, z.2))
    fun_prop
  source' := by
    refine Subtype.ext (ContinuousMap.ext fun t ↦ congrArg f (Subtype.ext ?_))
    ext i; fin_cases i <;> simp [latLong]
  target' := by
    refine Subtype.ext (ContinuousMap.ext fun t ↦ congrArg f (Subtype.ext ?_))
    ext i; fin_cases i <;> simp [latLong]

/-- The image under `f : S² → Q` of the standard fundamental cycle of `S²`: the annulus swept out by
the parallels, with a constant disc at each pole. -/
noncomputable def sphereChain (f : C(S2, Q)) : (chains Q).X 2 :=
  annulusChain (parallels f) - diskChain (f (latLong (0, 0))) + diskChain (f (latLong (1, 0)))

variable (Q) in
/-- The spherical classes: images of the fundamental class of `S²` under continuous maps `S² → Q`. -/
def sphericalClasses : Set (H₂ Q) := {h | ∃ f : C(S2, Q), IsClassOf (sphereChain f) h}

/-- The image in `π₀(LQ)` of a subgroup of the fundamental group. -/
def imageOf {x₀ : Q} (G : Subgroup (FundamentalGroup Q x₀)) :
    Set (ZerothHomotopy (FreeLoop Q)) :=
  {s | ∃ a : Path x₀ x₀, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a) ∈ G ∧
    s = comp (ofPath a)}

end Extra

theorem chain_ext {n : ℕ} {A : Type} [AddCommGroup A] (f g : (chains Q).X n →ₗ[ℤ] A)
    (h : ∀ τ : C(stdSimplex ℝ (Fin (n + 1)), Q), f (simplexChain τ) = g (simplexChain τ)) :
    f = g := by
  have key : (ModuleCat.ofHom f : (chains Q).X n ⟶ ModuleCat.of ℤ A) = ModuleCat.ofHom g := by
    refine Sigma.hom_ext _ _ fun s ↦ ?_
    ext
    have := h (TopCat.toSSetObjEquiv (TopCat.of Q) (op (SimplexCategory.mk n)) s)
    rw [simplexChain, Equiv.symm_apply_apply] at this
    exact this
  exact congrArg (fun f ↦ f.hom) key

/-- An additive map into an abelian group is `ℤ`-linear for every module structure. -/
def toLin {X A : Type} [AddCommGroup X] [Module ℤ X] [AddCommGroup A] (f : X →+ A) :
    X →ₗ[ℤ] A where
  toFun := f
  map_add' := map_add f
  map_smul' m x := by simpa using map_intCast_smul f ℤ ℤ m x

theorem chain_top {n : ℕ} (M : AddSubgroup ((chains Q).X n))
    (h : ∀ τ : C(stdSimplex ℝ (Fin (n + 1)), Q), simplexChain τ ∈ M) (c) : c ∈ M := by
  let q : (chains Q).X n →ₗ[ℤ] ((chains Q).X n ⧸ M) := toLin (QuotientAddGroup.mk' M)
  have h1 : q = 0 := chain_ext q 0 (fun τ ↦ (QuotientAddGroup.eq_zero_iff _).2 (h τ))
  have h2 : q c = 0 := by rw [h1]; rfl
  exact (QuotientAddGroup.eq_zero_iff _).1 h2

noncomputable def lift {n : ℕ} {A : Type} [AddCommGroup A]
    (f : C(stdSimplex ℝ (Fin (n + 1)), Q) → A) : (chains Q).X n →ₗ[ℤ] A :=
  (Sigma.desc (fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A
    (f (TopCat.toSSetObjEquiv (TopCat.of Q) (op (SimplexCategory.mk n)) s)))) :
      (chains Q).X n ⟶ ModuleCat.of ℤ A).hom

theorem lift_simplex {n : ℕ} {A : Type} [AddCommGroup A]
    (f : C(stdSimplex ℝ (Fin (n + 1)), Q) → A) (τ) : lift f (simplexChain τ) = f τ := by
  unfold lift simplexChain
  have := congrArg (fun f ↦ f.hom (1:ℤ)) (Sigma.ι_desc (fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A
    (f (TopCat.toSSetObjEquiv (TopCat.of Q) (op (SimplexCategory.mk n)) s))))
    ((TopCat.toSSetObjEquiv (TopCat.of Q) (op (SimplexCategory.mk n))).symm τ))
  refine Eq.trans this ?_
  show (1 : ℤ) • f _ = f τ
  rw [Equiv.apply_symm_apply, one_smul]

theorem hom_sum_aux {X Y : ModuleCat.{0} ℤ} {m : ℕ} (f : Fin m → (X ⟶ Y)) (x : X) :
    (∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) • f i).hom x = ∑ i : Fin m, (-1 : ℤ) ^ (i : ℕ) • (f i).hom x := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

noncomputable def face {n : ℕ} (i : Fin (n + 2)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (n + 2))) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

theorem d_simplex {n : ℕ} (τ : C(stdSimplex ℝ (Fin (n + 2)), Q)) :
    ((chains Q).d (n + 1) n).hom (simplexChain τ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain (τ.comp (face i)) := by
  have : (chains Q).d (n + 1) n = AlgebraicTopology.AlternatingFaceMapComplex.objD
    (((SimplicialObject.whiskering _ _).obj (sigmaConst.obj (ModuleCat.of ℤ ℤ))).obj
      (TopCat.toSSet.obj (TopCat.of Q))) n :=
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ _
  rw [this]
  refine (hom_sum_aux _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  unfold simplexChain
  have := congrArg (fun f ↦ f.hom (1:ℤ)) (Sigma.ι_comp_map' (f := fun _ ↦ ModuleCat.of ℤ ℤ)
    (g := fun _ ↦ ModuleCat.of ℤ ℤ) ((TopCat.toSSet.obj (TopCat.of Q)).δ i) (fun _ ↦ 𝟙 _)
    ((TopCat.toSSetObjEquiv (TopCat.of Q) (op (SimplexCategory.mk (n+1)))).symm τ))
  refine (Eq.trans ?_ this).trans ?_
  · rfl
  · simp
    rfl


/-! ### Affine triangles in the plane -/

noncomputable def aff {n : ℕ} (v : Fin (n + 1) → ℝ × ℝ) : C(stdSimplex ℝ (Fin (n + 1)), ℝ × ℝ) :=
  ⟨fun t ↦ ∑ i, t i • v i, by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

theorem aff_face {n : ℕ} (v : Fin (n + 2) → ℝ × ℝ) (i : Fin (n + 2)) :
    (aff v).comp (face i) = aff (v ∘ i.succAbove) := by
  ext1 t
  show ∑ j, (stdSimplex.map i.succAbove t) j • v j = ∑ j, t j • v (i.succAbove j)
  have h1 : (stdSimplex.map i.succAbove t) i = 0 := by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [Fin.succAbove_ne] at hj
  have h2 : ∀ j, (stdSimplex.map i.succAbove t) (i.succAbove j) = t j := by
    intro j
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_eq_single j] <;> simp
  rw [Fin.sum_univ_succAbove _ i, h1, zero_smul, zero_add]
  simp only [h2]

noncomputable def tri (F : C(ℝ × ℝ, Q)) (u v w : ℝ × ℝ) : (chains Q).X 2 :=
  simplexChain (F.comp (aff ![u, v, w]))

variable {A : Type} [AddCommGroup A] (q : (chains Q).X 2 →+ A)

theorem tetra (hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0) (F : C(ℝ × ℝ, Q)) (u v w x : ℝ × ℝ) :
    q (tri F v w x) - q (tri F u w x) + q (tri F u v x) - q (tri F u v w) = 0 := by
  have h : q (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      simplexChain (F.comp (aff (![u, v, w, x] ∘ i.succAbove)))) = 0 := by
    have h := hB (simplexChain (F.comp (aff ![u, v, w, x])))
    rw [d_simplex] at h
    have e : ∀ i, (F.comp (aff ![u, v, w, x])).comp (face i) =
        F.comp (aff (![u, v, w, x] ∘ i.succAbove)) := fun i ↦ by
      rw [ContinuousMap.comp_assoc, aff_face]
    simp only [e] at h
    exact h
  rw [Fin.sum_univ_four] at h
  have e0 : ![u, v, w, x] ∘ (0 : Fin 4).succAbove = ![v, w, x] := by
    ext j <;> fin_cases j <;> rfl
  have e1 : ![u, v, w, x] ∘ (1 : Fin 4).succAbove = ![u, w, x] := by
    ext j <;> fin_cases j <;> rfl
  have e2 : ![u, v, w, x] ∘ (2 : Fin 4).succAbove = ![u, v, x] := by
    ext j <;> fin_cases j <;> rfl
  have e3 : ![u, v, w, x] ∘ (3 : Fin 4).succAbove = ![u, v, w] := by
    ext j <;> fin_cases j <;> rfl
  rw [e0, e1, e2, e3] at h
  have h' : q (tri F v w x - tri F u w x + tri F u v x - tri F u v w) = 0 := by
    rw [← h]
    congr 1
    simp only [tri]
    norm_num
    abel
  simpa using h'

theorem tri_congr {F F' : C(ℝ × ℝ, Q)} {u v w u' v' w' : ℝ × ℝ}
    (h : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 →
      F (a • u + b • v + c • w) = F' (a • u' + b • v' + c • w')) :
    tri F u v w = tri F' u' v' w' := by
  unfold tri
  congr 1
  ext1 t
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at hs
  have := h (t 0) (t 1) (t 2) (t.2.1 0) (t.2.1 1) (t.2.1 2) hs
  simpa [aff, Fin.sum_univ_three] using this

noncomputable def kap (F : C(ℝ × ℝ, Q)) (u v : ℝ × ℝ) : A := q (tri F 0 u v)

theorem tri_kap (hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0) (F : C(ℝ × ℝ, Q)) (u v w : ℝ × ℝ) :
    q (tri F u v w) = kap q F v w - kap q F u w + kap q F u v := by
  have := tetra q hB F 0 u v w
  unfold kap
  rw [← sub_eq_zero, ← this]
  abel

theorem tri_const (F : C(ℝ × ℝ, Q)) (u : ℝ × ℝ) : tri F u u u = diskChain (F u) := by
  unfold tri diskChain
  congr 1
  ext1 t
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at hs
  simp [aff, Fin.sum_univ_three, ← add_smul, hs]

theorem tri_uuv (hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0) (F : C(ℝ × ℝ, Q)) (u v : ℝ × ℝ) :
    q (tri F u u v) = q (diskChain (F u)) := by
  have := tetra q hB F u u u v
  rw [← tri_const, ← sub_eq_zero, ← this]
  abel

theorem tri_uvv (hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0) (F : C(ℝ × ℝ, Q)) (u v : ℝ × ℝ) :
    q (tri F u v v) = q (diskChain (F v)) := by
  have := tetra q hB F u v v v
  rw [← tri_const, ← sub_eq_zero, ← neg_eq_zero, ← this]
  abel


/-! ### Paths, homotopies, and the relations between their triangles -/

noncomputable def pl (H : C(I × I, Q)) : C(ℝ × ℝ, Q) :=
  ⟨fun z ↦ H (Set.projIcc 0 1 zero_le_one z.1, Set.projIcc 0 1 zero_le_one z.2), by
    refine H.continuous.comp ?_
    exact (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩

theorem pl_apply (H : C(I × I, Q)) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    pl H (s, t) = H (⟨s, hs⟩, ⟨t, ht⟩) := by
  show H _ = _
  simp only [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht]

noncomputable def sq (F : C(ℝ × ℝ, Q)) : (chains Q).X 2 :=
  tri F (0, 0) (0, 1) (1, 1) - tri F (0, 0) (1, 0) (1, 1)

theorem aff3 (u v w : ℝ × ℝ) (t : stdSimplex ℝ (Fin 3)) :
    aff ![u, v, w] t = t 0 • u + t 1 • v + t 2 • w := by
  simp [aff, Fin.sum_univ_three]

theorem annulus_sq {α β : FreeLoop Q} (P : Path α β) (F : C(ℝ × ℝ, Q))
    (hF : ∀ s t : I, F (s, t) = (P s).1 t) : annulusChain P = sq F := by
  unfold annulusChain sq tri
  congr 2
  · ext1 t
    have hs := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_three] at hs
    show (P (pr₂ t)).1 (pr₁₂ t) = F (aff _ t)
    rw [← hF, aff3]
    congr 1
    ext <;> simp [pr₂, pr₁₂]
    linarith
  · ext1 t
    have hs := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_three] at hs
    show (P (pr₁₂ t)).1 (pr₂ t) = F (aff _ t)
    rw [← hF, aff3]
    congr 1
    ext <;> simp [pr₂, pr₁₂]
    linarith

noncomputable def pk {x y z : Q} (a : Path x y) (b : Path y z) : (chains Q).X 2 :=
  simplexChain ⟨fun t ↦ (a.trans b) (prMid t), (a.trans b).continuous.comp prMid.continuous⟩

theorem pk_eq {x y z : Q} (a : Path x y) (b : Path y z) (F : C(ℝ × ℝ, Q)) (s₀ : ℝ)
    (h : ∀ t : I, F (s₀, t) = (a.trans b) t) :
    tri F (s₀, 0) (s₀, 1 / 2) (s₀, 1) = pk a b := by
  unfold tri pk
  congr 1
  ext1 t
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at hs
  show F (aff _ t) = (a.trans b) (prMid t)
  rw [← h, aff3]
  congr 1
  ext
  · simp
    linear_combination s₀ * hs
  · simp [prMid]
    ring

/-- The data needed on an additive map `q` on `2`-chains. -/
structure Good (S : Set (ZerothHomotopy (FreeLoop Q))) (q : (chains Q).X 2 →+ A) : Prop where
  hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0
  disk : ∀ x, q (diskChain x) = 0
  ann : ∀ {α β : FreeLoop Q} (P : Path α β), (∀ s, comp (P s) ∈ S) → q (annulusChain P) = 0
  const : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S

theorem glue_right (hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0) (hd : ∀ x, q (diskChain x) = 0)
    (F F' : C(ℝ × ℝ, Q)) (b : C(ℝ × ℝ, Q))
    (h1 : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → F (s, t / 2) = F' (s, t))
    (h2 : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → F (s, (1 + t) / 2) = b (0, t)) :
    q (tri F (0, 0) (0, 1 / 2) (0, 1)) + q (sq F) =
      q (sq F') + q (tri F (1, 0) (1, 1 / 2) (1, 1)) := by
  have e1 : tri F' (0, 0) (0, 1) (1, 1) = tri F (0, 0) (0, 1 / 2) (1, 1 / 2) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← h1 _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 2; ring
  have e2 : tri F' (0, 0) (1, 0) (1, 1) = tri F (0, 0) (1, 0) (1, 1 / 2) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← h1 _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 2; ring
  have e3 : tri F (0, 1 / 2) (0, 1) (1, 1) = tri b (0, 0) (0, 1) (0, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← h2 z _ (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 2; linarith
  have e4 : tri F (0, 1 / 2) (1, 1 / 2) (1, 1) = tri b (0, 0) (0, 0) (0, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← h2 (y + z) _ (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 2; linarith
  have e3' : q (tri F (0, 1 / 2) (0, 1) (1, 1)) = 0 := by rw [e3, tri_uvv q hB, hd]
  have e4' : q (tri F (0, 1 / 2) (1, 1 / 2) (1, 1)) = 0 := by rw [e4, tri_uuv q hB, hd]
  unfold sq
  rw [map_sub, map_sub, e1, e2]
  rw [tri_kap q hB] at e3' e4'
  simp only [tri_kap q hB]
  rw [← sub_eq_zero]
  refine Eq.trans ?_ ((congrArg₂ (· - ·) e3' e4').trans (sub_zero _))
  abel

theorem glue_left (hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0) (hd : ∀ x, q (diskChain x) = 0)
    (F F' : C(ℝ × ℝ, Q)) (b : C(ℝ × ℝ, Q))
    (h1 : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → F (s, t / 2) = b (0, t))
    (h2 : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → F (s, (1 + t) / 2) = F' (s, t)) :
    q (tri F (0, 0) (0, 1 / 2) (0, 1)) + q (sq F) =
      q (sq F') + q (tri F (1, 0) (1, 1 / 2) (1, 1)) := by
  have e1 : tri F' (0, 0) (0, 1) (1, 1) = tri F (0, 1 / 2) (0, 1) (1, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← h2 _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 2; linarith
  have e2 : tri F' (0, 0) (1, 0) (1, 1) = tri F (0, 1 / 2) (1, 1 / 2) (1, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← h2 _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 2; linarith
  have e3 : tri F (0, 0) (0, 1 / 2) (1, 1 / 2) = tri b (0, 0) (0, 1) (0, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← h1 z _ (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 2; ring
  have e4 : tri F (0, 0) (1, 0) (1, 1 / 2) = tri b (0, 0) (0, 0) (0, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [← h1 (y + z) _ (by linarith) (by linarith) (by linarith) (by linarith)]
    congr 2; ring
  have e3' : q (tri F (0, 0) (0, 1 / 2) (1, 1 / 2)) = 0 := by rw [e3, tri_uvv q hB, hd]
  have e4' : q (tri F (0, 0) (1, 0) (1, 1 / 2)) = 0 := by rw [e4, tri_uuv q hB, hd]
  unfold sq
  rw [map_sub, map_sub, e1, e2]
  rw [tri_kap q hB] at e3' e4'
  simp only [tri_kap q hB]
  rw [← sub_eq_zero]
  refine Eq.trans ?_ ((congrArg₂ (· - ·) e3' e4').trans (sub_zero _))
  abel

/-- A based homotopy of loops as a path in the free loop space. -/
def hpath {x : Q} {a b : Path x x} (H : Path.Homotopy a b) : Path (ofPath a) (ofPath b) where
  toFun s := ofPath (H.eval s)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (H.toContinuousMap.curry).continuous
  source' := by rw [H.eval_zero]
  target' := by rw [H.eval_one]

theorem comp_path {α β : FreeLoop Q} (P : Path α β) (s : I) : comp (P s) = comp α := by
  have h : Joined α (P s) := ⟨{
    toFun := fun t ↦ P (s * t)
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp }⟩
  exact (Quotient.sound h).symm

theorem comp_eq {α β : FreeLoop Q} (P : Path α β) : comp α = comp β := Quotient.sound ⟨P⟩

theorem comp_hom {x : Q} {a b : Path x x} (h : a.Homotopic b) :
    comp (ofPath a) = comp (ofPath b) := by
  obtain ⟨H⟩ := h
  exact comp_eq (hpath H)

variable {S : Set (ZerothHomotopy (FreeLoop Q))} {q}

theorem Good.sq_zero (G : Good S q) {x : Q} {a b : Path x x} (H : Path.Homotopy a b)
    (ha : a.Homotopic (Path.refl x)) : q (sq (pl H.toContinuousMap)) = 0 := by
  rw [← annulus_sq (hpath H) (pl H.toContinuousMap) (fun s t ↦ pl_apply _ s.2 t.2)]
  refine G.ann _ fun s ↦ ?_
  rw [comp_path, comp_hom ha]
  exact G.const x

variable (q) in
noncomputable def W {x y : Q} (a b : Path x y) : A := q (pk a a.symm) - q (pk b a.symm)

theorem hcomp_right_aux {x y z : Q} {a a' : Path x y} (H : Path.Homotopy a a') (b : Path y z) :
    (∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      pl (H.hcomp (Path.Homotopy.refl b)).toContinuousMap (s, t / 2) =
        pl H.toContinuousMap (s, t)) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      pl (H.hcomp (Path.Homotopy.refl b)).toContinuousMap (s, (1 + t) / 2) = b.extend t) := by
  constructor
  · intro s t hs hs' ht ht'
    have hs2 : s ∈ I := ⟨hs, hs'⟩
    have ht2 : t ∈ I := ⟨ht, ht'⟩
    have hm : t / 2 ∈ I := ⟨by linarith, by linarith⟩
    rw [pl_apply _ hs2 hm, pl_apply _ hs2 ht2]
    refine (Path.extend_apply ((H.eval ⟨s, hs2⟩).trans b) hm).symm.trans ?_
    rw [Path.extend_trans_of_le_half _ _ (by linarith)]
    rw [show 2 * (t / 2) = t by ring, Path.extend_apply _ ht2]
    rfl
  · intro s t hs hs' ht ht'
    have hs2 : s ∈ I := ⟨hs, hs'⟩
    have ht2 : t ∈ I := ⟨ht, ht'⟩
    have hm : (1 + t) / 2 ∈ I := ⟨by linarith, by linarith⟩
    rw [pl_apply _ hs2 hm]
    refine (Path.extend_apply ((H.eval ⟨s, hs2⟩).trans b) hm).symm.trans ?_
    rw [Path.extend_trans_of_half_le _ _ (by linarith)]
    congr 1; ring

theorem hcomp_left_aux {x y z : Q} (b : Path x y) {a a' : Path y z} (H : Path.Homotopy a a') :
    (∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      pl ((Path.Homotopy.refl b).hcomp H).toContinuousMap (s, t / 2) = b.extend t) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      pl ((Path.Homotopy.refl b).hcomp H).toContinuousMap (s, (1 + t) / 2) =
        pl H.toContinuousMap (s, t)) := by
  constructor
  · intro s t hs hs' ht ht'
    have hs2 : s ∈ I := ⟨hs, hs'⟩
    have ht2 : t ∈ I := ⟨ht, ht'⟩
    have hm : t / 2 ∈ I := ⟨by linarith, by linarith⟩
    rw [pl_apply _ hs2 hm]
    refine (Path.extend_apply (b.trans (H.eval ⟨s, hs2⟩)) hm).symm.trans ?_
    rw [Path.extend_trans_of_le_half _ _ (by linarith)]
    congr 1; ring
  · intro s t hs hs' ht ht'
    have hs2 : s ∈ I := ⟨hs, hs'⟩
    have ht2 : t ∈ I := ⟨ht, ht'⟩
    have hm : (1 + t) / 2 ∈ I := ⟨by linarith, by linarith⟩
    rw [pl_apply _ hs2 hm, pl_apply _ hs2 ht2]
    refine (Path.extend_apply (b.trans (H.eval ⟨s, hs2⟩)) hm).symm.trans ?_
    rw [Path.extend_trans_of_half_le _ _ (by linarith)]
    rw [show 2 * ((1 + t) / 2) - 1 = t by ring, Path.extend_apply _ ht2]
    rfl

theorem pl_zero {x y : Q} {a a' : Path x y} (H : Path.Homotopy a a') (t : I) :
    pl H.toContinuousMap (0, t) = a t :=
  (pl_apply _ (by simp) t.2).trans (H.map_zero_left t)

theorem pl_one {x y : Q} {a a' : Path x y} (H : Path.Homotopy a a') (t : I) :
    pl H.toContinuousMap (1, t) = a' t :=
  (pl_apply _ (by simp) t.2).trans (H.map_one_left t)

theorem Good.right_aux (G : Good S q) {x y z : Q} {a a' : Path x y} (H : Path.Homotopy a a')
    (b : Path y z) : q (pk a b) + q (sq (pl (H.hcomp (Path.Homotopy.refl b)).toContinuousMap)) =
      q (sq (pl H.toContinuousMap)) + q (pk a' b) := by
  rw [← pk_eq a b _ 0 (pl_zero (H.hcomp (Path.Homotopy.refl b))),
    ← pk_eq a' b _ 1 (pl_one (H.hcomp (Path.Homotopy.refl b)))]
  exact glue_right q G.hB G.disk _ _
    ⟨fun z ↦ b.extend z.2, b.continuous_extend.comp continuous_snd⟩
    (hcomp_right_aux H b).1 (hcomp_right_aux H b).2

theorem Good.left_aux (G : Good S q) {x y z : Q} (b : Path x y) {a a' : Path y z}
    (H : Path.Homotopy a a') :
    q (pk b a) + q (sq (pl ((Path.Homotopy.refl b).hcomp H).toContinuousMap)) =
      q (sq (pl H.toContinuousMap)) + q (pk b a') := by
  rw [← pk_eq b a _ 0 (pl_zero ((Path.Homotopy.refl b).hcomp H)),
    ← pk_eq b a' _ 1 (pl_one ((Path.Homotopy.refl b).hcomp H))]
  exact glue_left q G.hB G.disk _ _
    ⟨fun z ↦ b.extend z.2, b.continuous_extend.comp continuous_snd⟩
    (hcomp_left_aux b H).1 (hcomp_left_aux b H).2

theorem Good.sqH (G : Good S q) {x y : Q} {a a' : Path x y} (H : Path.Homotopy a a')
    (b : Path y x) (hb : (a.trans b).Homotopic (Path.refl x)) :
    q (sq (pl H.toContinuousMap)) = q (pk a b) - q (pk a' b) := by
  have h := G.right_aux H b
  rw [G.sq_zero _ hb, add_zero] at h
  rw [h]; abel

theorem Good.sqW (G : Good S q) {x y : Q} {a a' : Path x y} (H : Path.Homotopy a a') :
    q (sq (pl H.toContinuousMap)) = W q a a' :=
  G.sqH H a.symm (Path.Homotopic.trans_symm a)

theorem Good.W_eq (G : Good S q) {x y : Q} {a a' : Path x y} (h : a.Homotopic a')
    (b : Path y x) (hb : (a.trans b).Homotopic (Path.refl x)) :
    W q a a' = q (pk a b) - q (pk a' b) := by
  obtain ⟨H⟩ := h
  rw [← G.sqW H, G.sqH H b hb]

theorem Good.W_trans (G : Good S q) {x y : Q} {a b c : Path x y} (h : a.Homotopic b)
    (h' : b.Homotopic c) : W q a b + W q b c = W q a c := by
  rw [G.W_eq h' a.symm (((h.symm).hcomp (Path.Homotopic.refl _)).trans
    (Path.Homotopic.trans_symm a))]
  unfold W
  abel

theorem W_self {x y : Q} (a : Path x y) : W q a a = 0 := sub_self _

theorem Good.K_right (G : Good S q) {x y z : Q} {a a' : Path x y} (h : a.Homotopic a')
    (b : Path y z) : q (pk a b) + W q (a.trans b) (a'.trans b) = W q a a' + q (pk a' b) := by
  obtain ⟨H⟩ := h
  rw [← G.sqW H, ← G.sqW (H.hcomp (Path.Homotopy.refl b))]
  exact G.right_aux H b

theorem Good.K_left (G : Good S q) {x y z : Q} (b : Path x y) {a a' : Path y z}
    (h : a.Homotopic a') :
    q (pk b a) + W q (b.trans a) (b.trans a') = W q a a' + q (pk b a') := by
  obtain ⟨H⟩ := h
  rw [← G.sqW H, ← G.sqW ((Path.Homotopy.refl b).hcomp H)]
  exact G.left_aux b H

/-- The planar map contracting the square onto a triangle. -/
noncomputable def cone (u v w : ℝ × ℝ) (s t : ℝ) : ℝ × ℝ :=
  u + (min (1 - s) (min (2 * t) (2 - 2 * t))) • (v - u) +
    (t - (min (1 - s) (min (2 * t) (2 - 2 * t))) / 2) • (w - u)

/-- A triangle gives a homotopy from the concatenation of two sides to the third side. -/
noncomputable def triHom (F : C(ℝ × ℝ, Q)) (u v w : ℝ × ℝ) {x y z : Q} (a : Path x y)
    (b : Path y z) (c : Path x z) (ha : ∀ t ∈ I, F (u + t • (v - u)) = a.extend t)
    (hb : ∀ t ∈ I, F (v + t • (w - v)) = b.extend t)
    (hc : ∀ t ∈ I, F (u + t • (w - u)) = c.extend t) : Path.Homotopy (a.trans b) c where
  toFun z := F (cone u v w z.1 z.2)
  continuous_toFun := by unfold cone; fun_prop
  map_zero_left t := by
    show F (cone u v w 0 t) = (a.trans b) t
    rw [← Path.extend_apply _ t.2]
    have h0 := t.2.1
    have h1 := t.2.2
    unfold cone
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · rw [Path.extend_trans_of_le_half _ _ h, ← ha _ ⟨by linarith, by linarith⟩]
      rw [min_eq_left (a := 2 * (t : ℝ)) (by linarith), min_eq_right (by linarith)]
      congr 1; module
    · rw [Path.extend_trans_of_half_le _ _ h, ← hb _ ⟨by linarith, by linarith⟩]
      rw [min_eq_right (a := 2 * (t : ℝ)) (by linarith), min_eq_right (by linarith)]
      congr 1; module
  map_one_left t := by
    show F (cone u v w 1 t) = c t
    rw [← Path.extend_apply _ t.2, ← hc _ t.2]
    have h0 := t.2.1
    have h1 := t.2.2
    unfold cone
    rw [min_eq_left (by rw [sub_self]; exact le_min (by linarith) (by linarith))]
    congr 1; module
  prop' s t ht := by
    have h0 := s.2.1
    have h1 := s.2.2
    rcases ht with rfl | rfl
    · show F (cone u v w s 0) = (a.trans b) 0
      have := hc 0 (by simp)
      simp only [zero_smul, add_zero, Path.extend_zero] at this
      rw [Path.source, ← this]
      unfold cone
      rw [min_eq_left (a := 2 * (0 : ℝ)) (by linarith), min_eq_right (by linarith)]
      congr 1; module
    · show F (cone u v w s 1) = (a.trans b) 1
      have := hc 1 (by simp)
      simp only [one_smul, Path.extend_one] at this
      rw [Path.target, ← this]
      unfold cone
      rw [min_eq_right (a := 2 * (1 : ℝ)) (by linarith), min_eq_right (by linarith)]
      congr 1; module

theorem Good.tri_eq (G : Good S q) (F : C(ℝ × ℝ, Q)) (u v w : ℝ × ℝ) {x y z : Q} (a : Path x y)
    (b : Path y z) (c : Path x z) (ha : ∀ t ∈ I, F (u + t • (v - u)) = a.extend t)
    (hb : ∀ t ∈ I, F (v + t • (w - v)) = b.extend t)
    (hc : ∀ t ∈ I, F (u + t • (w - u)) = c.extend t) :
    q (tri F u v w) = q (pk a b) + W q (a.trans b) c := by
  have hF : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      pl (triHom F u v w a b c ha hb hc).toContinuousMap (s, t) = F (cone u v w s t) := by
    intro s t h1 h2 h3 h4
    rw [pl_apply _ ⟨h1, h2⟩ ⟨h3, h4⟩]
    rfl
  rw [← G.sqW (triHom F u v w a b c ha hb hc),
    ← pk_eq a b _ 0 (pl_zero (triHom F u v w a b c ha hb hc))]
  generalize pl (triHom F u v w a b c ha hb hc).toContinuousMap = F' at hF ⊢
  have e1 : tri F u v w = tri F' (1, 0) (0, 1 / 2) (1, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [hF _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    unfold cone
    rw [min_eq_left (by refine le_min ?_ ?_ <;> linarith)]
    obtain rfl : x = 1 - y - z := by linarith
    congr 1; module
  have e2 : tri F' (0, 0) (1, 0) (0, 1 / 2) = tri F u u v := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [hF _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    unfold cone
    rw [min_eq_left (a := 2 * (z * (1 / 2))) (by linarith), min_eq_right (by linarith)]
    obtain rfl : x = 1 - y - z := by linarith
    congr 1; module
  have e3 : tri F' (0, 1 / 2) (0, 1) (1, 1) = tri F v w w := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [hF _ _ (by linarith) (by linarith) (by linarith) (by linarith)]
    unfold cone
    rw [min_eq_right (a := 2 * (x * (1 / 2) + y + z)) (by linarith), min_eq_right (by linarith)]
    obtain rfl : x = 1 - y - z := by linarith
    congr 1; module
  have e2' : q (tri F' (0, 0) (1, 0) (0, 1 / 2)) = 0 := by rw [e2, tri_uuv q G.hB, G.disk]
  have e3' : q (tri F' (0, 1 / 2) (0, 1) (1, 1)) = 0 := by rw [e3, tri_uvv q G.hB, G.disk]
  rw [e1]
  unfold sq
  rw [map_sub]
  rw [tri_kap q G.hB] at e2' e3'
  simp only [tri_kap q G.hB]
  rw [← sub_eq_zero]
  refine Eq.trans ?_ ((congrArg₂ (· - ·) e2' e3').trans (sub_zero _))
  abel

theorem Good.assoc (G : Good S q) {x y z w : Q} (a : Path x y) (b : Path y z) (c : Path z w) :
    q (pk a b) + q (pk (a.trans b) c) =
      q (pk b c) + q (pk a (b.trans c)) + W q (a.trans (b.trans c)) ((a.trans b).trans c) := by
  let r := (a.trans b).trans c
  let F : C(ℝ × ℝ, Q) := ⟨fun z ↦ r.extend z.1, r.continuous_extend.comp continuous_fst⟩
  have r4 : ∀ t ∈ I, r.extend (t / 2) = (a.trans b).extend t := fun t ht ↦ by
    have h0 := ht.1
    have h1 := ht.2
    rw [Path.extend_trans_of_le_half _ _ (by linarith)]
    congr 1; ring
  have r1 : ∀ t ∈ I, r.extend (t / 4) = a.extend t := fun t ht ↦ by
    have h0 := ht.1
    have h1 := ht.2
    rw [show t / 4 = (t / 2) / 2 by ring, r4 _ ⟨by linarith, by linarith⟩,
      Path.extend_trans_of_le_half _ _ (by linarith)]
    congr 1; ring
  have r2 : ∀ t ∈ I, r.extend (1 / 4 + t / 4) = b.extend t := fun t ht ↦ by
    have h0 := ht.1
    have h1 := ht.2
    rw [show 1 / 4 + t / 4 = (1 / 2 + t / 2) / 2 by ring, r4 _ ⟨by linarith, by linarith⟩,
      Path.extend_trans_of_half_le _ _ (by linarith)]
    congr 1; ring
  have r3 : ∀ t ∈ I, r.extend (1 / 2 + t / 2) = c.extend t := fun t ht ↦ by
    have h0 := ht.1
    have h1 := ht.2
    rw [Path.extend_trans_of_half_le _ _ (by linarith)]
    congr 1; ring
  let c' : Path y w := {
    toFun := fun t ↦ r.extend (1 / 4 + 3 / 4 * t)
    continuous_toFun := r.continuous_extend.comp (by fun_prop)
    source' := by
      have := r2 0 (by simp)
      simpa using this
    target' := by
      show r.extend (1 / 4 + 3 / 4 * 1) = w
      norm_num }
  have rc : ∀ t ∈ I, r.extend (1 / 4 + 3 / 4 * t) = c'.extend t := fun t ht ↦
    (Path.extend_apply c' ht).symm
  have s1 : ∀ t ∈ I, F ((0, 0) + t • ((1 / 4, 0) - (0, 0))) = a.extend t := fun t ht ↦ by
    rw [← r1 t ht]
    show r.extend _ = _
    congr 1; simp; ring
  have s2 : ∀ t ∈ I, F ((1 / 4, 0) + t • ((1 / 2, 0) - (1 / 4, 0))) = b.extend t := fun t ht ↦ by
    rw [← r2 t ht]
    show r.extend _ = _
    congr 1; simp; ring
  have s3 : ∀ t ∈ I, F ((1 / 2, 0) + t • ((1, 0) - (1 / 2, 0))) = c.extend t := fun t ht ↦ by
    rw [← r3 t ht]
    show r.extend _ = _
    congr 1; simp; ring
  have s4 : ∀ t ∈ I, F ((0, 0) + t • ((1 / 2, 0) - (0, 0))) = (a.trans b).extend t :=
    fun t ht ↦ by
      rw [← r4 t ht]
      show r.extend _ = _
      congr 1; simp; ring
  have s5 : ∀ t ∈ I, F ((1 / 4, 0) + t • ((1, 0) - (1 / 4, 0))) = c'.extend t := fun t ht ↦ by
    rw [← rc t ht]
    show r.extend _ = _
    congr 1; simp; ring
  have s6 : ∀ t ∈ I, F ((0, 0) + t • ((1, 0) - (0, 0))) = r.extend t := fun t ht ↦ by
    show r.extend _ = _
    congr 1; simp
  have h1 := G.tri_eq F (0, 0) (1 / 4, 0) (1 / 2, 0) a b (a.trans b) s1 s2 s4
  have h2 := G.tri_eq F (0, 0) (1 / 2, 0) (1, 0) (a.trans b) c r s4 s3 s6
  have h3 := G.tri_eq F (1 / 4, 0) (1 / 2, 0) (1, 0) b c c' s2 s3 s5
  have h4 := G.tri_eq F (0, 0) (1 / 4, 0) (1, 0) a c' r s1 s5 s6
  have h5 := tetra q G.hB F (0, 0) (1 / 4, 0) (1 / 2, 0) (1, 0)
  have hh : (b.trans c).Homotopic c' := ⟨triHom F _ _ _ b c c' s2 s3 s5⟩
  have hh' : (a.trans c').Homotopic r := ⟨triHom F _ _ _ a c' r s1 s5 s6⟩
  have h6 := G.K_left a hh
  have h7 := G.W_trans ((Path.Homotopic.refl a).hcomp hh) hh'
  have h8 : W q (a.trans b) (a.trans b) = 0 := W_self _
  have h9 : W q ((a.trans b).trans c) r = 0 := W_self _
  show _ = _ + W q (a.trans (b.trans c)) r
  rw [h8, add_zero] at h1
  rw [h9, add_zero] at h2
  rw [← h1, ← h2, ← h7, ← sub_eq_zero]
  rw [h3, h4] at h5
  rw [← neg_eq_zero, ← h5, ← sub_eq_zero]
  have h6' := sub_eq_zero.2 h6
  rw [← h6']
  abel

variable (q) in
noncomputable def T3 {x y z : Q} (a : Path x y) (b : Path y z) (c : Path x z) : A :=
  q (pk a b) + W q (a.trans b) c

theorem Good.T3_cocycle (G : Good S q) {x y z w : Q} (a : Path x y) (b : Path y z) (c : Path z w)
    (q₁ : Path x z) (q₂ : Path y w) (r : Path x w) (h1 : (a.trans b).Homotopic q₁)
    (h2 : (b.trans c).Homotopic q₂) (h3 : (q₁.trans c).Homotopic r) :
    T3 q a b q₁ + T3 q q₁ c r = T3 q b c q₂ + T3 q a q₂ r := by
  have h1c : ((a.trans b).trans c).Homotopic (q₁.trans c) := h1.hcomp (Path.Homotopic.refl c)
  have h2a : (a.trans (b.trans c)).Homotopic (a.trans q₂) := (Path.Homotopic.refl a).hcomp h2
  have has : (a.trans (b.trans c)).Homotopic ((a.trans b).trans c) :=
    (Path.Homotopic.trans_assoc a b c).symm
  have k1 := sub_eq_zero.2 (G.K_right h1 c)
  have k2 := sub_eq_zero.2 (G.K_left a h2)
  have t1 := sub_eq_zero.2 (G.W_trans h1c h3)
  have t2 := sub_eq_zero.2 (G.W_trans h2a (h2a.symm.trans (has.trans (h1c.trans h3))))
  have t3 := sub_eq_zero.2 (G.W_trans has (h1c.trans h3))
  have as := sub_eq_zero.2 (G.assoc a b c)
  unfold T3
  rw [← sub_eq_zero]
  have key := congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) as k1) t1)
    t2) (congrArg₂ (· + ·) k2 t3)
  simp only [sub_zero, add_zero] at key
  rw [← key]
  abel

/-! ### The fundamental group -/

section Group
variable {x₀ : Q}

def cl (a : Path x₀ x₀) : FundamentalGroup Q x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)

theorem cl_eq {a b : Path x₀ x₀} : cl a = cl b ↔ a.Homotopic b := Path.Homotopic.Quotient.eq

theorem cl_mul (a b : Path x₀ x₀) : cl b * cl a = cl (a.trans b) := rfl

noncomputable def rep (g : FundamentalGroup Q x₀) : Path x₀ x₀ :=
  (Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)).choose

theorem cl_rep (g : FundamentalGroup Q x₀) : cl (rep g) = g :=
  (Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)).choose_spec

theorem rep_mul (g h : FundamentalGroup Q x₀) : ((rep h).trans (rep g)).Homotopic (rep (g * h)) := by
  rw [← cl_eq, ← cl_mul, cl_rep, cl_rep, cl_rep]

variable (q x₀) in
noncomputable def coc (g h : FundamentalGroup Q x₀) : A := T3 q (rep h) (rep g) (rep (g * h))

theorem Good.coc_cocycle (G : Good S q) (g h k : FundamentalGroup Q x₀) :
    coc q x₀ g h + coc q x₀ (g * h) k = coc q x₀ h k + coc q x₀ g (h * k) := by
  have := G.T3_cocycle (rep k) (rep h) (rep g) (rep (h * k)) (rep (g * h)) (rep (g * h * k))
    (rep_mul _ _) (rep_mul _ _) (by rw [mul_assoc]; exact rep_mul _ _)
  unfold coc
  rw [← this, mul_assoc]

theorem mk_loop (p : ∀ x, Path x₀ x) {x y : Q} (e : Path x y) :
    loopClass p e = cl (((p x).trans e).trans (p y).symm) := rfl

theorem loop_trans (p : ∀ x, Path x₀ x) {x y : Q} (e : Path x y) :
    ((rep (loopClass p e)).trans (p y)).Homotopic ((p x).trans e) := by
  have h : (rep (loopClass p e)).Homotopic (((p x).trans e).trans (p y).symm) := by
    rw [← cl_eq, cl_rep]; rfl
  refine (h.hcomp (Path.Homotopic.refl (p y))).trans ?_
  refine (Path.Homotopic.trans_assoc _ _ _).trans ?_
  refine ((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans _)).trans ?_
  exact Path.Homotopic.trans_refl _

theorem loopClass_congr (p : ∀ x, Path x₀ x) {x y : Q} {e e' : Path x y} (h : e.Homotopic e') :
    loopClass p e = loopClass p e' := by
  rw [mk_loop, mk_loop, cl_eq]
  exact ((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)

theorem loopClass_mul (p : ∀ x, Path x₀ x) {x y z : Q} (a : Path x y) (b : Path y z) (c : Path x z)
    (h : (a.trans b).Homotopic c) : loopClass p b * loopClass p a = loopClass p c := by
  rw [← loopClass_congr p h]
  show cl _ * cl _ = cl _
  rw [cl_mul, cl_eq, ← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

variable (q) in
noncomputable def vv (p : ∀ x, Path x₀ x) {x y : Q} (e : Path x y) : A :=
  T3 q (p x) e ((p x).trans e) - T3 q (rep (loopClass p e)) (p y) ((p x).trans e)

theorem Good.vv_mul (G : Good S q) (p : ∀ x, Path x₀ x) {x y z : Q} (a : Path x y) (b : Path y z)
    (c : Path x z) (h : (a.trans b).Homotopic c) :
    vv q p b + vv q p a + coc q x₀ (loopClass p b) (loopClass p a) = T3 q a b c + vv q p c := by
  have e1 := G.T3_cocycle (rep (loopClass p a)) (rep (loopClass p b)) (p z)
    (rep (loopClass p c)) ((p y).trans b) ((p x).trans c)
    (by rw [← loopClass_mul p a b c h]; exact rep_mul _ _) (loop_trans p b) (loop_trans p c)
  have hx : (((p x).trans a).trans b).Homotopic ((p x).trans c) :=
    (Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp h)
  have e2 := G.T3_cocycle (rep (loopClass p a)) (p y) b ((p x).trans a) ((p y).trans b)
    ((p x).trans c) (loop_trans p a) (Path.Homotopic.refl _) hx
  have e3 := G.T3_cocycle (p x) a b ((p x).trans a) c ((p x).trans c) (Path.Homotopic.refl _)
    h hx
  unfold vv coc
  rw [loopClass_mul p a b c h]
  have e1 := sub_eq_zero.2 e1
  have e2 := sub_eq_zero.2 e2
  have e3 := sub_eq_zero.2 e3
  rw [← sub_eq_zero]
  have key := congrArg₂ (· - ·) (congrArg₂ (· + ·) e1 e3) e2
  simp only [sub_zero, add_zero] at key
  rw [← key]
  abel

end Group

/-! ### Central extensions -/

section Algebra

/-- The central extension of `Γ` by `A` given by a cocycle. -/
structure Ext {Γ A : Type} [Group Γ] [AddCommGroup A] (c : Γ → Γ → A) where
  a : A
  g : Γ

variable {Γ : Type} [Group Γ] {c : Γ → Γ → A}

theorem Ext.ext {x y : Ext c} (ha : x.a = y.a) (hg : x.g = y.g) : x = y := by
  cases x
  cases y
  simp only [Ext.mk.injEq] at *
  exact ⟨ha, hg⟩

theorem coc_one_left (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) (g : Γ) :
    c 1 g = c 1 1 := by
  have := hc 1 1 g
  simp only [one_mul] at this
  exact (add_right_cancel this).symm

theorem coc_one_right (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) (g : Γ) :
    c g 1 = c 1 1 := by
  have := hc g 1 1
  simp only [mul_one] at this
  exact add_right_cancel this

noncomputable abbrev extGroup (hc : ∀ g h k, c g h + c (g * h) k = c h k + c g (h * k)) :
    Group (Ext c) :=
  letI : Mul (Ext c) := ⟨fun x y ↦ ⟨x.a + y.a + c x.g y.g, x.g * y.g⟩⟩
  letI : One (Ext c) := ⟨⟨- c 1 1, 1⟩⟩
  letI : Inv (Ext c) := ⟨fun x ↦ ⟨- x.a - c x.g⁻¹ x.g - c 1 1, x.g⁻¹⟩⟩
  Group.ofLeftAxioms
    (fun x y z ↦ by
      refine Ext.ext ?_ (mul_assoc _ _ _)
      show x.a + y.a + c x.g y.g + z.a + c (x.g * y.g) z.g =
        x.a + (y.a + z.a + c y.g z.g) + c x.g (y.g * z.g)
      have := sub_eq_zero.2 (hc x.g y.g z.g)
      rw [← sub_eq_zero, ← this]
      abel)
    (fun x ↦ by
      refine Ext.ext ?_ (one_mul _)
      show - c 1 1 + x.a + c 1 x.g = x.a
      rw [coc_one_left hc x.g]; abel)
    (fun x ↦ by
      refine Ext.ext ?_ (inv_mul_cancel _)
      show - x.a - c x.g⁻¹ x.g - c 1 1 + x.a + c x.g⁻¹ x.g = - c 1 1
      abel)

/-- Translation by an element of the centre. -/
def sh (a : A) (x : Ext c) : Ext c := ⟨a + x.a, x.g⟩

theorem alg {E Γ A : Type} [Group E] [Group Γ] [AddCommGroup A] (π : E →* Γ)
    (hπ : Function.Surjective π) (sh : A → E → E) (h0 : ∀ x, sh 0 x = x)
    (h1 : ∀ a x y, sh a x * y = sh a (x * y)) (h2 : ∀ a x y, x * sh a y = sh a (x * y))
    (h3 : ∀ a b x, sh a (sh b x) = sh (a + b) x) (M : Subgroup E) [hMn : M.Normal]
    (_hM : ∀ n ∈ M, π n = 1) (hker : ∀ x, π x = 1 → ∃ a, ∃ n ∈ M, x = sh a n)
    (hfree : ∀ a, sh a 1 ∈ M → a = 0) (hsh : ∀ a x, π (sh a x) = π x) :
    ∃ (u : E → A) (k : Γ → Γ → A), (∀ x y, u (x * y) = u x + u y + k (π x) (π y)) ∧
      (∀ a x, u (sh a x) = a + u x) ∧
      ∀ g h l, k g h + k (g * h) l = k h l + k g (h * l) := by
  choose t ht using hπ
  have ex : ∀ x, ∃ a, ∃ n ∈ M, x = sh a (n * t (π x)) := fun x ↦ by
    obtain ⟨a, n, hn, h⟩ := hker (x * (t (π x))⁻¹) (by simp [ht])
    refine ⟨a, n, hn, ?_⟩
    rw [← h1, ← h]; group
  have uniq : ∀ a b n m y, n ∈ M → m ∈ M → sh a (n * y) = sh b (m * y) → a = b := by
    intro a b n m y hn hm h
    rw [← h1, ← h1] at h
    have h := mul_right_cancel h
    have h4 : sh (a - b) (n * m⁻¹) = 1 := by
      have : sh (-b) (sh a n * m⁻¹) = sh (-b) (sh b m * m⁻¹) := by rw [h]
      rw [h1, h1, h3, h3, mul_inv_cancel, neg_add_cancel, h0] at this
      rw [sub_eq_neg_add, this]
    have h5 : sh (a - b) 1 * (n * m⁻¹) = 1 := by rw [h1, one_mul, h4]
    have h6 : sh (a - b) 1 ∈ M := by
      rw [eq_inv_of_mul_eq_one_left h5]
      exact M.inv_mem (M.mul_mem hn (M.inv_mem hm))
    exact sub_eq_zero.1 (hfree _ h6)
  choose u n hn hu using ex
  have hmul : ∀ x y, u (x * y) = u x + u y + u (t (π x) * t (π y)) := by
    intro x y
    have e : x * y = sh (u x + u y + u (t (π x) * t (π y)))
        ((n x * (t (π x) * n y * (t (π x))⁻¹) * n (t (π x) * t (π y))) * t (π (x * y))) := by
      have e1 := hu (t (π x) * t (π y))
      have e2 : π (t (π x) * t (π y)) = π (x * y) := by simp [ht]
      rw [e2] at e1
      calc x * y = sh (u x) (n x * t (π x)) * sh (u y) (n y * t (π y)) := by
              rw [← hu x, ← hu y]
        _ = sh (u x + u y) (n x * (t (π x) * n y * (t (π x))⁻¹) * (t (π x) * t (π y))) := by
              rw [h1, h2, h3]; congr 1; group
        _ = sh (u x + u y) (n x * (t (π x) * n y * (t (π x))⁻¹) *
              sh (u (t (π x) * t (π y))) (n (t (π x) * t (π y)) * t (π (x * y)))) := by
              rw [← e1]
        _ = _ := by rw [h2, h3, mul_assoc (n x * _)]
    refine uniq _ _ _ _ _ (hn (x * y)) ?_ ((hu (x * y)).symm.trans e)
    exact M.mul_mem (M.mul_mem (hn x) (hMn.conj_mem _ (hn y) _)) (hn _)
  refine ⟨u, fun g h ↦ u (t g * t h), hmul, ?_, ?_⟩
  · intro a x
    refine uniq _ _ (n (sh a x)) (n x) (t (π x)) (hn (sh a x)) (hn x) ?_
    have e1 := hu (sh a x)
    rw [hsh] at e1
    rw [← e1, ← h3, ← hu x]
  · intro g h l
    have e1 := hmul (t g * t h) (t l)
    have e2 := hmul (t g) (t h * t l)
    rw [hmul (t g) (t h)] at e1
    rw [hmul (t h) (t l)] at e2
    rw [mul_assoc, e2] at e1
    simp only [map_mul, ht] at e1
    have e1 := sub_eq_zero.2 e1
    rw [← sub_eq_zero, ← neg_eq_zero, ← e1]
    abel

end Algebra

/-! ### Free homotopies and conjugation -/

/-- A free loop as a based loop. -/
def lp (γ : FreeLoop Q) : Path (γ.1 0) (γ.1 0) := ⟨γ.1, rfl, γ.2.symm⟩

theorem ofPath_lp (γ : FreeLoop Q) : ofPath (lp γ) = γ := rfl

section Track
variable {α β : FreeLoop Q} (P : Path α β)

/-- The track of the base point. -/
def track : Path (α.1 0) (β.1 0) where
  toFun s := (P s).1 0
  continuous_toFun := (continuous_subtype_val.comp P.continuous).eval continuous_const
  source' := by rw [P.source]
  target' := by rw [P.target]

noncomputable def trackF : C(ℝ × ℝ, Q) :=
  pl ⟨fun z ↦ (P z.1).1 z.2,
    ((continuous_subtype_val.comp P.continuous).comp continuous_fst).eval continuous_snd⟩

theorem trackF_apply {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    trackF P (s, t) = (P ⟨s, hs⟩).1 ⟨t, ht⟩ := pl_apply _ hs ht

def diag : Path (α.1 0) (β.1 0) where
  toFun s := (P s).1 s
  continuous_toFun := (continuous_subtype_val.comp P.continuous).eval continuous_id
  source' := by rw [P.source]
  target' := by rw [P.target]; exact β.2.symm

theorem track1 : ∀ t ∈ I, trackF P ((0, 0) + t • ((0, 1) - (0, 0))) = (lp α).extend t := by
  intro t ht
  rw [show ((0, 0) + t • ((0, 1) - (0, 0)) : ℝ × ℝ) = (0, t) by ext <;> simp,
    trackF_apply P (by simp) ht, Path.extend_apply _ ht]
  show (P 0).1 _ = _
  rw [P.source]; rfl

theorem track2 : ∀ t ∈ I, trackF P ((0, 1) + t • ((1, 1) - (0, 1))) = (track P).extend t := by
  intro t ht
  rw [show ((0, 1) + t • ((1, 1) - (0, 1)) : ℝ × ℝ) = (t, 1) by ext <;> simp,
    trackF_apply P ht (by simp), Path.extend_apply _ ht]
  exact (P ⟨t, ht⟩).2.symm

theorem track3 : ∀ t ∈ I, trackF P ((0, 0) + t • ((1, 1) - (0, 0))) = (diag P).extend t := by
  intro t ht
  rw [show ((0, 0) + t • ((1, 1) - (0, 0)) : ℝ × ℝ) = (t, t) by ext <;> simp,
    trackF_apply P ht ht, Path.extend_apply _ ht]
  rfl

theorem track4 : ∀ t ∈ I, trackF P ((0, 0) + t • ((1, 0) - (0, 0))) = (track P).extend t := by
  intro t ht
  rw [show ((0, 0) + t • ((1, 0) - (0, 0)) : ℝ × ℝ) = (t, 0) by ext <;> simp,
    trackF_apply P ht (by simp), Path.extend_apply _ ht]
  rfl

theorem track5 : ∀ t ∈ I, trackF P ((1, 0) + t • ((1, 1) - (1, 0))) = (lp β).extend t := by
  intro t ht
  rw [show ((1, 0) + t • ((1, 1) - (1, 0)) : ℝ × ℝ) = (1, t) by ext <;> simp,
    trackF_apply P (by simp) ht, Path.extend_apply _ ht]
  show (P 1).1 _ = _
  rw [P.target]; rfl

theorem track_hom1 : ((lp α).trans (track P)).Homotopic (diag P) :=
  ⟨triHom (trackF P) _ _ _ _ _ _ (track1 P) (track2 P) (track3 P)⟩

theorem track_hom2 : ((track P).trans (lp β)).Homotopic (diag P) :=
  ⟨triHom (trackF P) _ _ _ _ _ _ (track4 P) (track5 P) (track3 P)⟩

theorem Good.track_eq (G : Good S q) (hP : ∀ s, comp (P s) ∈ S) :
    T3 q (lp α) (track P) (diag P) = T3 q (track P) (lp β) (diag P) := by
  have h := G.ann P hP
  rw [annulus_sq P (trackF P) (fun s t ↦ trackF_apply P s.2 t.2)] at h
  unfold sq at h
  rw [map_sub, sub_eq_zero,
    G.tri_eq (trackF P) _ _ _ _ _ _ (track1 P) (track2 P) (track3 P),
    G.tri_eq (trackF P) _ _ _ _ _ _ (track4 P) (track5 P) (track3 P)] at h
  exact h

end Track

section Conj
variable {x y : Q}

/-- The initial part of a path. -/
def part (e : Path x y) (s : I) : Path x (e s) where
  toFun t := e (s * t)
  source' := by simp
  target' := by simp

noncomputable def conjPath (e : Path x y) (a : Path x x) :
    Path (ofPath (((part e 0).symm.trans a).trans (part e 0)))
      (ofPath (((part e 1).symm.trans a).trans (part e 1))) where
  toFun s := ofPath (((part e s).symm.trans a).trans (part e s))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous ↿(part e) := by
      show Continuous fun z : I × I ↦ e (z.1 * z.2)
      fun_prop
    exact Path.trans_continuous_family _ (Path.trans_continuous_family _
      (Path.symm_continuous_family _ h1) (fun _ ↦ a) (a.continuous.comp continuous_snd)) _ h1
  source' := rfl
  target' := rfl

theorem conj_congr {y' : Q} (f : Path x y) (f' : Path x y') (h : ∀ t, f t = f' t) (a : Path x x) :
    ofPath ((f.symm.trans a).trans f) = ofPath ((f'.symm.trans a).trans f') := by
  obtain rfl : y = y' := by simpa using h 1
  obtain rfl : f = f' := by ext t; exact h t
  rfl

theorem conj_refl (a : Path x x) :
    (((Path.refl x).symm.trans a).trans (Path.refl x)).Homotopic a := by
  refine (Path.Homotopic.trans_refl _).trans ?_
  exact Path.Homotopic.refl_trans a

theorem comp_conj (e : Path x y) (a : Path x x) :
    comp (ofPath ((e.symm.trans a).trans e)) = comp (ofPath a) := by
  have h := comp_eq (conjPath e a)
  rw [conj_congr (part e 1) e (fun t ↦ by simp [part]) a,
    conj_congr (part e 0) (Path.refl x) (fun t ↦ by simp [part]) a, comp_hom (conj_refl a)] at h
  exact h.symm

end Conj

section Shat
variable {x₀ : Q}

variable (q) in
/-- The lift of a path to the central extension. -/
noncomputable def shat (p : ∀ x, Path x₀ x) {x y : Q} (e : Path x y) : Ext (coc q x₀) :=
  ⟨vv q p e, loopClass p e⟩

theorem shat_congr (p : ∀ x, Path x₀ x) {x y x' y' : Q} (e : Path x y) (e' : Path x' y')
    (h : ∀ t, e t = e' t) : shat q p e = shat q p e' := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  obtain rfl : e = e' := by ext t; exact h t
  rfl

theorem loopClass_congr' (p : ∀ x, Path x₀ x) {x y x' y' : Q} (e : Path x y) (e' : Path x' y')
    (h : ∀ t, e t = e' t) : loopClass p e = loopClass p e' := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  obtain rfl : e = e' := by ext t; exact h t
  rfl

theorem loopClass_inj (p : ∀ x, Path x₀ x) {x y : Q} {e e' : Path x y}
    (h : loopClass p e = loopClass p e') : e.Homotopic e' := by
  have h1 := (loop_trans p e).symm
  rw [h] at h1
  have h2 := h1.trans (loop_trans p e')
  have h3 := (Path.Homotopic.refl (p x).symm).hcomp h2
  have key : ∀ f : Path x y, ((p x).symm.trans ((p x).trans f)).Homotopic f := fun f ↦
    (Path.Homotopic.trans_assoc _ _ _).symm.trans
      (((Path.Homotopic.symm_trans _).hcomp (Path.Homotopic.refl f)).trans
        (Path.Homotopic.refl_trans f))
  exact (key e).symm.trans (h3.trans (key e'))

/-- Every element of the fundamental group is the class of a loop, up to the choice of `p x₀`. -/
theorem loopClass_conj (p : ∀ x, Path x₀ x) (a : Path x₀ x₀) :
    loopClass p (((p x₀).symm.trans a).trans (p x₀)) = cl a := by
  rw [mk_loop, cl_eq]
  have h1 : ((p x₀).trans (((p x₀).symm.trans a).trans (p x₀))).Homotopic (a.trans (p x₀)) := by
    refine ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_assoc _ _ _)).trans ?_
    refine (Path.Homotopic.trans_assoc _ _ _).symm.trans ?_
    exact ((Path.Homotopic.trans_symm _).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.refl_trans _)
  refine (h1.hcomp (Path.Homotopic.refl _)).trans ?_
  refine (Path.Homotopic.trans_assoc _ _ _).trans ?_
  exact ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_symm _)).trans
    (Path.Homotopic.trans_refl _)

theorem loopClass_mem (p : ∀ x, Path x₀ x) (N : Subgroup (FundamentalGroup Q x₀)) [hN : N.Normal]
    (a : Path x₀ x₀) (h : cl a ∈ N) : loopClass p a ∈ N := by
  have e : loopClass p a = cl (p x₀).symm * cl a * (cl (p x₀).symm)⁻¹ := by
    have h2 : cl (p x₀).symm * cl (p x₀) = 1 := by
      rw [cl_mul]
      exact cl_eq.2 (Path.Homotopic.trans_symm _)
    rw [← eq_inv_of_mul_eq_one_right h2, mul_assoc]
    rfl
  rw [e]
  exact hN.conj_mem _ h _

/-- The statement that the central extension splits over the loops of `S`. -/
theorem Good.main_formula (G : Good S q)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S)
    (hpk : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      q (pantsChain a b) = 0) (p : ∀ x, Path x₀ x) :
    ∃ (u : Ext (coc q x₀) → A)
      (k : (FundamentalGroup Q x₀ ⧸ generated S x₀) → (FundamentalGroup Q x₀ ⧸ generated S x₀) → A),
      (∀ g h l, k g h + k (g * h) l = k h l + k g (h * l)) ∧
      ∀ {x y z : Q} (a : Path x y) (b : Path y z) (c : Path x z), (a.trans b).Homotopic c →
        T3 q a b c = u (shat q p b) + u (shat q p a) - u (shat q p c) +
          k (loopClass p b : FundamentalGroup Q x₀) (loopClass p a : FundamentalGroup Q x₀) := by
  let _ : Group (Ext (coc q x₀)) := extGroup G.coc_cocycle
  have mul_a : ∀ x y : Ext (coc q x₀), (x * y).a = x.a + y.a + coc q x₀ x.g y.g := fun _ _ ↦ rfl
  have mul_g : ∀ x y : Ext (coc q x₀), (x * y).g = x.g * y.g := fun _ _ ↦ rfl
  let pr : Ext (coc q x₀) →* FundamentalGroup Q x₀ :=
    { toFun := Ext.g, map_one' := rfl, map_mul' := mul_g }
  have s0 : ∀ x : Ext (coc q x₀), sh 0 x = x := fun x ↦ Ext.ext (zero_add _) rfl
  have s1 : ∀ a (x y : Ext (coc q x₀)), sh a x * y = sh a (x * y) := fun a x y ↦ by
    refine Ext.ext ?_ rfl
    show a + x.a + y.a + _ = a + (x.a + y.a + _)
    simp only [sh]; abel
  have s2 : ∀ a (x y : Ext (coc q x₀)), x * sh a y = sh a (x * y) := fun a x y ↦ by
    refine Ext.ext ?_ rfl
    show x.a + (a + y.a) + _ = a + (x.a + y.a + _)
    simp only [sh]; abel
  have s3 : ∀ a b (x : Ext (coc q x₀)), sh a (sh b x) = sh (a + b) x := fun a b x ↦
    Ext.ext (add_assoc _ _ _).symm rfl
  have seq : ∀ x y : Ext (coc q x₀), x.g = y.g → x = sh (x.a - y.a) y := fun x y h ↦
    Ext.ext (sub_add_cancel _ _).symm h
  have smul : ∀ {x y z : Q} (a : Path x y) (b : Path y z) (c : Path x z),
      (a.trans b).Homotopic c → shat q p b * shat q p a = sh (T3 q a b c) (shat q p c) := by
    intro x y z a b c h
    exact Ext.ext (G.vv_mul p a b c h) (loopClass_mul p a b c h)
  have sone : ∀ x, shat q p (Path.refl x) = 1 := by
    intro x
    have h := smul (Path.refl x) (Path.refl x) (Path.refl x) (Path.Homotopic.refl_trans _)
    have h2 : T3 q (Path.refl x) (Path.refl x) (Path.refl x) = 0 := by
      unfold T3
      rw [Path.refl_trans_refl, W_self, add_zero, ← G.disk x]
      congr 1
      unfold pk diskChain
      congr 1
      ext t
      simp
    rw [h2, s0] at h
    exact mul_eq_left.1 h
  have sfree : ∀ {α β : FreeLoop Q} (P : Path α β), (∀ s, comp (P s) ∈ S) →
      shat q p (track P) * shat q p (lp α) = shat q p (lp β) * shat q p (track P) := by
    intro α β P hP
    rw [smul _ _ _ (track_hom1 P), smul _ _ _ (track_hom2 P), G.track_eq P hP]
  have shom : ∀ {x : Q} (a b : Path x x), comp (ofPath a) ∈ S → a.Homotopic b →
      shat q p a = shat q p b := by
    rintro x a b ha ⟨H⟩
    have h := sfree (hpath H) (fun s ↦ by rw [comp_path]; exact ha)
    have h1 : shat q p (track (hpath H)) = 1 := by
      rw [← sone x]
      exact shat_congr p _ _ (fun t ↦ H.source t)
    rw [h1, one_mul, mul_one] at h
    rw [← shat_congr p (lp (ofPath a)) a (fun t ↦ rfl), h]
    exact shat_congr p _ _ (fun t ↦ rfl)
  have sconj : ∀ {x y : Q} (e : Path x y) (a : Path x x), comp (ofPath a) ∈ S →
      shat q p e * shat q p a = shat q p ((e.symm.trans a).trans e) * shat q p e := by
    intro x y e a ha
    have hc0 : comp (ofPath (((part e 0).symm.trans a).trans (part e 0))) = comp (ofPath a) := by
      rw [conj_congr (part e 0) (Path.refl x) (fun t ↦ by simp [part]) a, comp_hom (conj_refl a)]
    have h := sfree (conjPath e a) (fun s ↦ by rw [comp_path, hc0]; exact ha)
    have h1 : shat q p (track (conjPath e a)) = shat q p e :=
      shat_congr p _ _ (fun t ↦ Path.source (((part e t).symm.trans a).trans (part e t)))
    have h2 : shat q p (lp (ofPath (((part e 0).symm.trans a).trans (part e 0)))) =
        shat q p a := by
      rw [conj_congr (part e 0) (Path.refl x) (fun t ↦ by simp [part]) a]
      refine (shat_congr (q := q) p (lp (ofPath (((Path.refl x).symm.trans a).trans (Path.refl x))))
        (((Path.refl x).symm.trans a).trans (Path.refl x))
        (fun t ↦ rfl)).trans ?_
      refine shom _ _ ?_ (conj_refl a)
      rw [comp_hom (conj_refl a)]; exact ha
    have h3 : shat q p (lp (ofPath (((part e 1).symm.trans a).trans (part e 1)))) =
        shat q p ((e.symm.trans a).trans e) := by
      rw [conj_congr (part e 1) e (fun t ↦ by simp [part]) a]
      exact shat_congr p _ _ (fun t ↦ rfl)
    rw [h1, h2, h3] at h
    exact h
  have smulS : ∀ {x : Q} (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      shat q p b * shat q p a = shat q p (a.trans b) := by
    intro x a b ha hb
    rw [smul a b _ (Path.Homotopic.refl _)]
    have : T3 q a b (a.trans b) = 0 := by
      unfold T3
      rw [W_self, add_zero]
      exact hpk x a b ha hb
    rw [this, s0]
  have surj : ∀ g : FundamentalGroup Q x₀, ∃ e : Path x₀ x₀, loopClass p e = g := fun g ↦
    ⟨_, (loopClass_conj p (rep g)).trans (cl_rep g)⟩
  have conj' : ∀ (z : Ext (coc q x₀)) (a : Path x₀ x₀), comp (ofPath a) ∈ S →
      ∃ b : Path x₀ x₀, comp (ofPath b) ∈ S ∧ z * shat q p a = shat q p b * z := by
    intro z a ha
    obtain ⟨e, he⟩ := surj z.g
    refine ⟨(e.symm.trans a).trans e, by rw [comp_conj]; exact ha, ?_⟩
    rw [seq z (shat q p e) he.symm, s1, s2, sconj e a ha]
  let M : Subgroup (Ext (coc q x₀)) :=
    { carrier := {z | ∃ a b : Path x₀ x₀, comp (ofPath a) ∈ S ∧ comp (ofPath b) ∈ S ∧
        z = shat q p a * (shat q p b)⁻¹}
      one_mem' := ⟨_, _, G.const x₀, G.const x₀, (mul_inv_cancel _).symm⟩
      inv_mem' := by
        rintro z ⟨a, b, ha, hb, rfl⟩
        exact ⟨b, a, hb, ha, by group⟩
      mul_mem' := by
        rintro z w ⟨a, b, ha, hb, rfl⟩ ⟨a', b', ha', hb', rfl⟩
        obtain ⟨c, hc, h⟩ := conj' (shat q p b)⁻¹ a' ha'
        refine ⟨c.trans a, b.trans b', hconc _ _ _ hc ha, hconc _ _ _ hb hb', ?_⟩
        rw [← smulS _ _ hc ha, ← smulS _ _ hb hb']
        calc _ = shat q p a * ((shat q p b)⁻¹ * shat q p a') * (shat q p b')⁻¹ := by group
          _ = _ := by rw [h]; group }
  have hMmem : ∀ z, z ∈ M ↔ ∃ a b : Path x₀ x₀, comp (ofPath a) ∈ S ∧ comp (ofPath b) ∈ S ∧
        z = shat q p a * (shat q p b)⁻¹ := fun z ↦ Iff.rfl
  have hMn : M.Normal := ⟨by
    rintro z ⟨a, b, ha, hb, rfl⟩ w
    obtain ⟨c, hc, h⟩ := conj' w a ha
    obtain ⟨d, hd, h'⟩ := conj' w b hb
    refine ⟨c, d, hc, hd, ?_⟩
    have hA : shat q p a = w⁻¹ * shat q p c * w := by rw [mul_assoc, ← h]; group
    have hB : shat q p b = w⁻¹ * shat q p d * w := by rw [mul_assoc, ← h']; group
    rw [hA, hB]; group⟩
  let π : Ext (coc q x₀) →* FundamentalGroup Q x₀ ⧸ generated S x₀ :=
    (QuotientGroup.mk' (generated S x₀)).comp pr
  have prsurj : Function.Surjective pr := fun g ↦ ⟨⟨0, g⟩, rfl⟩
  have hN : generated S x₀ ≤ M.map pr := by
    have : (M.map pr).Normal := hMn.map pr prsurj
    refine Subgroup.normalClosure_le_normal ?_
    rintro g ⟨a, ha, rfl⟩
    have hc := comp_conj (p x₀) a
    refine ⟨shat q p (((p x₀).symm.trans a).trans (p x₀)),
      ⟨_, Path.refl x₀, by rw [hc]; exact ha, G.const x₀, by rw [sone]; group⟩, ?_⟩
    exact loopClass_conj p a
  have hgen : ∀ a : Path x₀ x₀, comp (ofPath a) ∈ S → loopClass p a ∈ generated S x₀ :=
    fun a ha ↦ loopClass_mem p _ a (Subgroup.subset_normalClosure ⟨a, ha, rfl⟩)
  obtain ⟨u, k, hu, hsh, hk⟩ := alg π ((QuotientGroup.mk'_surjective _).comp prsurj) sh s0 s1 s2 s3 M
    (by
      rintro n ⟨a, b, ha, hb, rfl⟩
      refine (QuotientGroup.eq_one_iff _).2 ?_
      show pr (shat q p a * (shat q p b)⁻¹) ∈ generated S x₀
      rw [map_mul, map_inv]
      exact mul_mem (hgen a ha) (inv_mem (hgen b hb)))
    (by
      intro x hx
      have hx' : pr x ∈ generated S x₀ := (QuotientGroup.eq_one_iff _).1 hx
      obtain ⟨n, hn, h⟩ := hN hx'
      exact ⟨_, n, hn, seq x n h.symm⟩)
    (by
      rintro a ⟨b, b', hb, hb', h⟩
      have h1 : sh a (shat q p b') = shat q p b := by
        have : sh a 1 * shat q p b' = shat q p b * (shat q p b')⁻¹ * shat q p b' := by rw [h]
        rw [s1, one_mul, inv_mul_cancel_right] at this
        exact this
      have h2 : loopClass p b' = loopClass p b := congrArg Ext.g h1
      rw [← shom b' b hb' (loopClass_inj p h2)] at h1
      have h3 : a + (shat q p b').a = (shat q p b').a := congrArg Ext.a h1
      exact add_eq_right.1 h3)
    (fun a x ↦ rfl)
  refine ⟨u, k, hk, ?_⟩
  intro x y z a b c h
  have h1 := hu (shat q p b) (shat q p a)
  rw [smul a b c h, hsh] at h1
  have h2 : k (π (shat q p b)) (π (shat q p a)) =
    k (loopClass p b : FundamentalGroup Q x₀) (loopClass p a : FundamentalGroup Q x₀) := rfl
  rw [h2] at h1
  have h1 := sub_eq_zero.2 h1
  rw [← sub_eq_zero, ← h1]
  abel

end Shat

/-! ### Faces and edges of singular simplices -/

section Faces

theorem face_self {n : ℕ} (i : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))) :
    (face i t) i = 0 := by
  show (stdSimplex.map i.succAbove t) i = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp [Fin.succAbove_ne] at hj

theorem face_succAbove {n : ℕ} (i : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : (face i t) (i.succAbove j) = t j := by
  show (stdSimplex.map i.succAbove t) (i.succAbove j) = t j
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_eq_single j] <;> simp

theorem face_face (i j : Fin 4) (k l : Fin 3)
    (h : ∀ m : Fin 2, i.succAbove (k.succAbove m) = j.succAbove (l.succAbove m)) :
    (face (n := 2) i).comp (face (n := 1) k) = (face (n := 2) j).comp (face (n := 1) l) := by
  ext1 t
  show stdSimplex.map _ (stdSimplex.map _ t) = stdSimplex.map _ (stdSimplex.map _ t)
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  congr 1
  funext m
  exact h m

/-- The standard path along the interval. -/
noncomputable def s1 : C(I, stdSimplex ℝ (Fin 2)) where
  toFun t := ⟨![1 - t, t], by
    refine ⟨fun i ↦ ?_, by simp⟩
    fin_cases i
    · simpa using t.2.2
    · simpa using t.2.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · show Continuous fun t : I ↦ 1 - (t : ℝ)
      fun_prop
    · show Continuous fun t : I ↦ (t : ℝ)
      fun_prop

theorem s1_zero (t : I) : s1 t 0 = 1 - t := rfl
theorem s1_one (t : I) : s1 t 1 = t := rfl

/-- A singular `1`-simplex as a path. -/
noncomputable def lp1 (ε : C(stdSimplex ℝ (Fin 2), Q)) : Path (ε (s1 0)) (ε (s1 1)) where
  toFun t := ε (s1 t)
  source' := rfl
  target' := rfl

noncomputable def ph {x₀ : Q} (p : ∀ x, Path x₀ x) (ε : C(stdSimplex ℝ (Fin 2), Q)) :
    FundamentalGroup Q x₀ := loopClass p (lp1 ε)

/-- The map from the square to the triangle used to extend singular simplices. -/
noncomputable def rr : C(I × I, stdSimplex ℝ (Fin 3)) where
  toFun z := ⟨![1 - z.1, z.1 - min (z.1 : ℝ) z.2, min (z.1 : ℝ) z.2], by
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]⟩
    fin_cases i
    · simpa using z.1.2.2
    · simp
    · simpa using ⟨z.1.2.1, z.2.2.1⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · show Continuous fun z : I × I ↦ 1 - (z.1 : ℝ)
      fun_prop
    · show Continuous fun z : I × I ↦ (z.1 : ℝ) - min (z.1 : ℝ) z.2
      fun_prop
    · show Continuous fun z : I × I ↦ min (z.1 : ℝ) z.2
      fun_prop

theorem rr0 (z : I × I) : rr z 0 = 1 - z.1 := rfl
theorem rr1 (z : I × I) : rr z 1 = z.1 - min (z.1 : ℝ) z.2 := rfl
theorem rr2 (z : I × I) : rr z 2 = min (z.1 : ℝ) z.2 := rfl

theorem simplex_ext3 {s t : stdSimplex ℝ (Fin 3)} (h0 : s 0 = t 0) (h1 : s 1 = t 1)
    (h2 : s 2 = t 2) : s = t := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem simplex_tri (τ : C(stdSimplex ℝ (Fin 3), Q)) :
    simplexChain τ = tri (pl (τ.comp rr)) (0, 0) (1, 0) (1, 1) := by
  unfold tri
  congr 1
  ext1 t
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_three] at hs
  have h0 : 0 ≤ t 0 := t.2.1 0
  have h1 : 0 ≤ t 1 := t.2.1 1
  have h2 : 0 ≤ t 2 := t.2.1 2
  show τ t = pl (τ.comp rr) (aff ![(0, 0), (1, 0), (1, 1)] t)
  have m1 : t 1 + t 2 ∈ I := ⟨by linarith, by linarith⟩
  have m2 : t 2 ∈ I := ⟨by linarith, by linarith⟩
  rw [aff3, show (t 0 • (0, 0) + t 1 • (1, 0) + t 2 • (1, 1) : ℝ × ℝ) = (t 1 + t 2, t 2) by
    ext <;> simp, pl_apply _ m1 m2]
  show τ t = τ (rr _)
  congr 1
  have hm : min (t 1 + t 2) (t 2) = t 2 := min_eq_right (by linarith)
  refine simplex_ext3 ?_ ?_ ?_
  · rw [rr0]; show t 0 = 1 - (t 1 + t 2); linarith
  · rw [rr1]; show t 1 = (t 1 + t 2) - min (t 1 + t 2) (t 2); rw [hm]; ring
  · rw [rr2]; exact hm.symm

theorem rr_a (t : I) : rr (t, 0) = face 2 (s1 t) := by
  have h : min (t : ℝ) 0 = 0 := min_eq_right t.2.1
  refine simplex_ext3 ?_ ?_ ?_
  · rw [rr0]; exact (face_succAbove 2 (s1 t) 0).symm
  · rw [rr1]; refine Eq.trans ?_ (face_succAbove 2 (s1 t) 1).symm
    show (t : ℝ) - min (t : ℝ) 0 = t
    rw [h, sub_zero]
  · rw [rr2]; refine Eq.trans ?_ (face_self 2 (s1 t)).symm
    exact h

theorem rr_b (t : I) : rr (1, t) = face 0 (s1 t) := by
  have h : min (1 : ℝ) t = t := min_eq_right t.2.2
  refine simplex_ext3 ?_ ?_ ?_
  · rw [rr0]; refine Eq.trans ?_ (face_self 0 (s1 t)).symm
    show (1 : ℝ) - 1 = 0
    norm_num
  · rw [rr1]; refine Eq.trans ?_ (face_succAbove 0 (s1 t) 0).symm
    show (1 : ℝ) - min (1 : ℝ) t = 1 - t
    rw [h]
  · rw [rr2]; refine Eq.trans ?_ (face_succAbove 0 (s1 t) 1).symm
    exact h

theorem rr_c (t : I) : rr (t, t) = face 1 (s1 t) := by
  have h : min (t : ℝ) t = t := min_self _
  refine simplex_ext3 ?_ ?_ ?_
  · rw [rr0]; exact (face_succAbove 1 (s1 t) 0).symm
  · rw [rr1]; refine Eq.trans ?_ (face_self 1 (s1 t)).symm
    show (t : ℝ) - min (t : ℝ) t = 0
    rw [h, sub_self]
  · rw [rr2]; refine Eq.trans ?_ (face_succAbove 1 (s1 t) 1).symm
    exact h

theorem s1_0 : s1 0 = stdSimplex.vertex (S := ℝ) (0 : Fin 2) := by
  ext i; fin_cases i <;> simp [s1, stdSimplex.vertex] <;> rfl

/-- The three sides of a triangle, as paths with matching ends. -/
noncomputable def sideA : Path (rr (0, 0)) (rr (1, 0)) := ⟨⟨fun t ↦ rr (t, 0), by fun_prop⟩, rfl, rfl⟩
noncomputable def sideB : Path (rr (1, 0)) (rr (1, 1)) := ⟨⟨fun t ↦ rr (1, t), by fun_prop⟩, rfl, rfl⟩
noncomputable def sideC : Path (rr (0, 0)) (rr (1, 1)) := ⟨⟨fun t ↦ rr (t, t), by fun_prop⟩, rfl, rfl⟩

variable (τ : C(stdSimplex ℝ (Fin 3), Q))

theorem sideA_eq : ∀ t ∈ I, pl (τ.comp rr) ((0, 0) + t • ((1, 0) - (0, 0))) =
    (sideA.map τ.continuous).extend t := fun t ht ↦ by
  rw [show ((0, 0) + t • ((1, 0) - (0, 0)) : ℝ × ℝ) = (t, 0) by ext <;> simp,
    pl_apply _ ht (by simp), Path.extend_apply _ ht]
  rfl

theorem sideB_eq : ∀ t ∈ I, pl (τ.comp rr) ((1, 0) + t • ((1, 1) - (1, 0))) =
    (sideB.map τ.continuous).extend t := fun t ht ↦ by
  rw [show ((1, 0) + t • ((1, 1) - (1, 0)) : ℝ × ℝ) = (1, t) by ext <;> simp,
    pl_apply _ (by simp) ht, Path.extend_apply _ ht]
  rfl

theorem sideC_eq : ∀ t ∈ I, pl (τ.comp rr) ((0, 0) + t • ((1, 1) - (0, 0))) =
    (sideC.map τ.continuous).extend t := fun t ht ↦ by
  rw [show ((0, 0) + t • ((1, 1) - (0, 0)) : ℝ × ℝ) = (t, t) by ext <;> simp,
    pl_apply _ ht ht, Path.extend_apply _ ht]
  rfl

theorem sides_hom : ((sideA.map τ.continuous).trans (sideB.map τ.continuous)).Homotopic
    (sideC.map τ.continuous) :=
  ⟨triHom (pl (τ.comp rr)) _ _ _ _ _ _ (sideA_eq τ) (sideB_eq τ) (sideC_eq τ)⟩

theorem Good.simplex_eq (G : Good S q) : q (simplexChain τ) =
    T3 q (sideA.map τ.continuous) (sideB.map τ.continuous) (sideC.map τ.continuous) := by
  rw [simplex_tri]
  exact G.tri_eq _ _ _ _ _ _ _ (sideA_eq τ) (sideB_eq τ) (sideC_eq τ)

variable {x₀ : Q} (p : ∀ x, Path x₀ x)

theorem ph_a : loopClass p (sideA.map τ.continuous) = ph p (τ.comp (face 2)) :=
  loopClass_congr' p _ _ fun t ↦ congrArg τ (rr_a t)
theorem ph_b : loopClass p (sideB.map τ.continuous) = ph p (τ.comp (face 0)) :=
  loopClass_congr' p _ _ fun t ↦ congrArg τ (rr_b t)
theorem ph_c : loopClass p (sideC.map τ.continuous) = ph p (τ.comp (face 1)) :=
  loopClass_congr' p _ _ fun t ↦ congrArg τ (rr_c t)

theorem ph_mul : ph p (τ.comp (face 0)) * ph p (τ.comp (face 2)) = ph p (τ.comp (face 1)) := by
  rw [← ph_a, ← ph_b, ← ph_c]
  exact loopClass_mul p _ _ _ (sides_hom τ)

theorem vertex_eq0 : rr (0, 0) = stdSimplex.vertex (S := ℝ) (0 : Fin 3) := by
  refine simplex_ext3 ?_ ?_ ?_
  · rw [rr0, stdSimplex.vertex_coe]; simp
  · rw [rr1, stdSimplex.vertex_coe]; simp
  · rw [rr2, stdSimplex.vertex_coe]; simp

theorem vertex_eq1 : rr (1, 0) = stdSimplex.vertex (S := ℝ) (1 : Fin 3) := by
  refine simplex_ext3 ?_ ?_ ?_
  · rw [rr0, stdSimplex.vertex_coe]; simp
  · rw [rr1, stdSimplex.vertex_coe]; simp
  · rw [rr2, stdSimplex.vertex_coe]; simp

theorem vertex_eq2 : rr (1, 1) = stdSimplex.vertex (S := ℝ) (2 : Fin 3) := by
  refine simplex_ext3 ?_ ?_ ?_
  · rw [rr0, stdSimplex.vertex_coe]; simp
  · rw [rr1, stdSimplex.vertex_coe]; simp
  · rw [rr2, stdSimplex.vertex_coe]; simp

theorem simplex_paths {s t : stdSimplex ℝ (Fin 3)} (a b : Path s t) : a.Homotopic b := by
  have : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact SimplyConnectedSpace.paths_homotopic a b

theorem loop_edge {i j : Fin 3} {s t : stdSimplex ℝ (Fin 3)} (hs : s = stdSimplex.vertex i)
    (ht : t = stdSimplex.vertex j) (a : Path s t) :
    loopClass p (edge τ i j) = loopClass p (a.map τ.continuous) := by
  subst hs ht
  exact loopClass_congr p ((simplex_paths _ _).map τ)

variable (N : Subgroup (FundamentalGroup Q x₀)) [N.Normal]

theorem classify_simplex : (classify p N).hom (simplexChain τ) =
    Finsupp.single ((ph p (τ.comp (face 0)) : FundamentalGroup Q x₀ ⧸ N),
      (ph p (τ.comp (face 2)) : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ) := by
  rw [← ph_a, ← ph_b, ← loop_edge τ p vertex_eq0 vertex_eq1 sideA,
    ← loop_edge τ p vertex_eq1 vertex_eq2 sideB]
  unfold classify simplexChain
  have := congrArg (fun f ↦ f.hom (1 : ℤ)) (Sigma.ι_desc (fun s ↦ ModuleCat.ofHom (Finsupp.lsingle (R := ℤ) (M := ℤ)
    (((loopClass p (edge (TopCat.toSSetObjEquiv (TopCat.of Q) (op (SimplexCategory.mk 2)) s) 1 2) :
        FundamentalGroup Q x₀) : FundamentalGroup Q x₀ ⧸ N),
     ((loopClass p (edge (TopCat.toSSetObjEquiv (TopCat.of Q) (op (SimplexCategory.mk 2)) s) 0 1) :
        FundamentalGroup Q x₀) : FundamentalGroup Q x₀ ⧸ N))))
    ((TopCat.toSSetObjEquiv (TopCat.of Q) (op (SimplexCategory.mk 2))).symm τ))
  refine Eq.trans this ?_
  show Finsupp.single _ (1 : ℤ) = _
  rw [Equiv.apply_symm_apply]

/-- Boundaries of the bar complex. -/
noncomputable abbrev Rg (Γ : Type) [Group Γ] : AddSubgroup (Γ × Γ →₀ ℤ) :=
  (groupHomology.d₃₂ (Rep.trivial ℤ Γ ℤ)).hom.toAddMonoidHom.range

theorem bar_mem {Γ : Type} [Group Γ] (a b c : Γ) :
    (Finsupp.single (b, c) (1 : ℤ) - Finsupp.single (a * b, c) 1 + Finsupp.single (a, b * c) 1 -
      Finsupp.single (a, b) 1 : Γ × Γ →₀ ℤ) ∈ Rg Γ :=
  ⟨Finsupp.single (a, b, c) (1 : ℤ), by
    refine (groupHomology.d₃₂_single (A := Rep.trivial ℤ Γ ℤ) (a, b, c) (1 : ℤ)).trans ?_
    simp⟩

theorem bar_faces {Γ : Type} [Group Γ] (a b c : Γ) :
    ((-1 : ℤ) ^ 0 • Finsupp.single (a, b) (1 : ℤ) + (-1 : ℤ) ^ 1 • Finsupp.single (a, b * c) (1 : ℤ) +
      (-1 : ℤ) ^ 2 • Finsupp.single (a * b, c) (1 : ℤ) +
      (-1 : ℤ) ^ 3 • Finsupp.single (b, c) (1 : ℤ) : Γ × Γ →₀ ℤ) ∈ Rg Γ := by
  have := (Rg Γ).neg_mem (bar_mem a b c)
  convert this using 1
  simp only [pow_zero, pow_one, one_smul, neg_smul, neg_one_sq,
    show (-1 : ℤ) ^ 3 = -1 by norm_num]
  abel

theorem face_sum_mem (τ : C(stdSimplex ℝ (Fin 4), Q)) :
    (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      (Finsupp.single ((ph p (τ.comp ((face i).comp (face 0))) : FundamentalGroup Q x₀ ⧸ N),
        (ph p (τ.comp ((face i).comp (face 2))) : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ))) ∈
      Rg (FundamentalGroup Q x₀ ⧸ N) := by
  have e1 : (face (n := 2) 1).comp (face 0) = (face (n := 2) 0).comp (face 0) :=
    face_face _ _ _ _ (by decide)
  have e2 : (face (n := 2) 2).comp (face 2) = (face (n := 2) 3).comp (face 2) :=
    face_face _ _ _ _ (by decide)
  have e3 : (face (n := 2) 3).comp (face 0) = (face (n := 2) 0).comp (face 2) :=
    face_face _ _ _ _ (by decide)
  have e4 : (face (n := 2) 2).comp (face 0) = (face (n := 2) 0).comp (face 1) :=
    face_face _ _ _ _ (by decide)
  have e5 : (face (n := 2) 1).comp (face 2) = (face (n := 2) 3).comp (face 1) :=
    face_face _ _ _ _ (by decide)
  have m1 := ph_mul (τ.comp (face 0)) p
  have m2 := ph_mul (τ.comp (face 3)) p
  simp only [ContinuousMap.comp_assoc] at m1 m2
  rw [e3] at m2
  rw [Fin.sum_univ_four, e1, e2, e3, e4, e5, ← m1, ← m2, QuotientGroup.mk_mul, QuotientGroup.mk_mul]
  generalize (ph p (τ.comp ((face 0).comp (face 0))) : FundamentalGroup Q x₀ ⧸ N) = a
  generalize (ph p (τ.comp ((face 0).comp (face 2))) : FundamentalGroup Q x₀ ⧸ N) = b
  generalize (ph p (τ.comp ((face 3).comp (face 2))) : FundamentalGroup Q x₀ ⧸ N) = c
  exact bar_faces a b c

theorem classify_d_simplex (τ : C(stdSimplex ℝ (Fin 4), Q)) :
    (classify p N).hom (((chains Q).d 3 2).hom (simplexChain τ)) = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      (Finsupp.single ((ph p (τ.comp ((face i).comp (face 0))) : FundamentalGroup Q x₀ ⧸ N),
        (ph p (τ.comp ((face i).comp (face 2))) : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ)) := by
  have h1 := congrArg (classify p N).hom (d_simplex (n := 2) τ)
  refine h1.trans ((map_sum (classify p N).hom _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  refine (map_zsmul (classify p N).hom _ _).trans ?_
  exact congrArg _ (classify_simplex (τ.comp (face i)) p N)

theorem classify_boundary (c : (chains Q).X 3) :
    (classify p N).hom (((chains Q).d 3 2).hom c) ∈ Rg (FundamentalGroup Q x₀ ⧸ N) := by
  let R : AddSubgroup ((chains Q).X 3) :=
    ((Rg (FundamentalGroup Q x₀ ⧸ N)).comap (classify p N).hom.toAddMonoidHom).comap
      ((chains Q).d 3 2).hom.toAddMonoidHom
  have key : ∀ τ : C(stdSimplex ℝ (Fin (3 + 1)), Q), simplexChain τ ∈ R := by
    intro τ
    refine AddSubgroup.mem_comap.2 (AddSubgroup.mem_comap.2 ?_)
    exact Set.mem_of_eq_of_mem (classify_d_simplex p N τ) (face_sum_mem p N τ)
  exact AddSubgroup.mem_comap.1 (AddSubgroup.mem_comap.1 (chain_top R key c))

end Faces

/-- Completeness: a cycle whose image in the bar complex of the quotient group is a boundary is
killed by every admissible `q`. -/
theorem Good.complete (G : Good S q)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S)
    (hpk : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      q (pantsChain a b) = 0) {x₀ : Q} (p : ∀ x, Path x₀ x) (c : (chains Q).X 2)
    (hc : ((chains Q).d 2 1).hom c = 0)
    (hr : (classify p (generated S x₀)).hom c ∈ Rg (FundamentalGroup Q x₀ ⧸ generated S x₀)) :
    q c = 0 := by
  obtain ⟨u, k, hk, hu⟩ := G.main_formula hconc hpk p
  let U : (chains Q).X 1 →ₗ[ℤ] A := lift fun ε ↦ u (shat q p (lp1 ε))
  let K : ((FundamentalGroup Q x₀ ⧸ generated S x₀) × (FundamentalGroup Q x₀ ⧸ generated S x₀)
      →₀ ℤ) →+ A := Finsupp.liftAddHom fun z ↦ zmultiplesHom A (k z.1 z.2)
  have hK : ∀ g h, K (Finsupp.single (g, h) 1) = k g h := by
    intro g h
    simp [K]
  have key : ∀ c, q c = K ((classify p (generated S x₀)).hom c) + U (((chains Q).d 2 1).hom c) := by
    intro c
    let f : (chains Q).X 2 →+ A := q - (K.comp (classify p (generated S x₀)).hom.toAddMonoidHom +
      U.toAddMonoidHom.comp ((chains Q).d 2 1).hom.toAddMonoidHom)
    have := chain_top f.ker (fun τ ↦ by
      show q (simplexChain τ) - (K ((classify p (generated S x₀)).hom (simplexChain τ)) +
        U (((chains Q).d 2 1).hom (simplexChain τ))) = 0
      rw [sub_eq_zero, classify_simplex, hK, G.simplex_eq, hu _ _ _ (sides_hom τ), d_simplex]
      have h : U (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • simplexChain (τ.comp (face i))) =
          ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • U (simplexChain (τ.comp (face i))) := by
        exact (map_sum U _ _).trans (Finset.sum_congr rfl fun i _ ↦ map_zsmul U _ _)
      refine Eq.trans ?_ (congrArg (_ + ·) h.symm)
      rw [Fin.sum_univ_three]
      simp only [U, lift_simplex]
      rw [ph_a, ph_b, shat_congr p (sideA.map τ.continuous) (lp1 (τ.comp (face 2)))
          fun t ↦ congrArg τ (rr_a t),
        shat_congr p (sideB.map τ.continuous) (lp1 (τ.comp (face 0)))
          fun t ↦ congrArg τ (rr_b t),
        shat_congr p (sideC.map τ.continuous) (lp1 (τ.comp (face 1)))
          fun t ↦ congrArg τ (rr_c t)]
      simp
      abel) c
    exact sub_eq_zero.1 this
  rw [key, hc, map_zero, add_zero]
  obtain ⟨w, hw⟩ := hr
  rw [← hw]
  let D : ((FundamentalGroup Q x₀ ⧸ generated S x₀) × (FundamentalGroup Q x₀ ⧸ generated S x₀) ×
      (FundamentalGroup Q x₀ ⧸ generated S x₀) →₀ ℤ) →+ A :=
    K.comp (groupHomology.d₃₂ (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ generated S x₀)
      ℤ)).hom.toAddMonoidHom
  have hD : D = 0 := by
    refine Finsupp.addHom_ext fun g n ↦ ?_
    obtain ⟨g, h, l⟩ := g
    have e : (Finsupp.single (g, h, l) n : _ →₀ ℤ) = n • Finsupp.single (g, h, l) 1 := by simp
    rw [e, map_zsmul]
    have : D (Finsupp.single (g, h, l) 1) = 0 := by
      show K _ = 0
      refine (congrArg K (groupHomology.d₃₂_single (A := Rep.trivial ℤ
        (FundamentalGroup Q x₀ ⧸ generated S x₀) ℤ) (g, h, l) (1 : ℤ))).trans ?_
      have e2 : K (Finsupp.single (h, l) 1 - Finsupp.single (g * h, l) 1 +
          Finsupp.single (g, h * l) 1 - Finsupp.single (g, h) 1) = 0 := by
        simp only [map_sub, map_add, hK]
        have := sub_eq_zero.2 (hk g h l)
        rw [← neg_eq_zero, ← this]
        abel
      simpa using e2
    rw [this]; simp
  exact DFunLike.congr_fun hD w

/-! ### Movies -/

section Movies

variable (Q) in
/-- The boundaries in degree `2`. -/
noncomputable def Bd : AddSubgroup ((chains Q).X 2) :=
  ((chains Q).d 3 2).hom.toAddMonoidHom.range

theorem Bd_d (c : (chains Q).X 3) : ((chains Q).d 3 2).hom c ∈ Bd Q := ⟨c, rfl⟩

theorem d_d (c : (chains Q).X 3) : ((chains Q).d 2 1).hom (((chains Q).d 3 2).hom c) = 0 := by
  have := congrArg (fun f ↦ f.hom c) ((chains Q).d_comp_d 3 2 1)
  exact this

variable {S : Set (ZerothHomotopy (FreeLoop Q))} {A B C : Multiset (FreeLoop Q)}
  {c c' : (chains Q).X 2}

theorem movie_mem (m : Movie S A B c) : ∀ γ ∈ B, comp γ ∈ S := by
  induction m with
  | rest hA => exact hA
  | birth x hx m ih =>
    intro γ hγ
    rcases Multiset.mem_cons.1 hγ with rfl | h
    · exact hx
    · exact ih _ h
  | death x m ih => exact fun γ hγ ↦ ih _ (Multiset.mem_cons_of_mem hγ)
  | deform P hP m ih =>
    intro γ hγ
    rcases Multiset.mem_cons.1 hγ with rfl | h
    · have := hP 1
      rwa [P.target] at this
    · exact ih _ (Multiset.mem_cons_of_mem h)
  | merge a b hab m ih =>
    intro γ hγ
    rcases Multiset.mem_cons.1 hγ with rfl | h
    · exact hab
    · exact ih _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
  | split a b ha hb m ih =>
    intro γ hγ
    rcases Multiset.mem_cons.1 hγ with rfl | h
    · exact ha
    · rcases Multiset.mem_cons.1 h with rfl | h
      · exact hb
      · exact ih _ (Multiset.mem_cons_of_mem h)

theorem movie_add (hC : ∀ γ ∈ C, comp γ ∈ S) (m : Movie S A B c) :
    Movie S (A + C) (B + C) c := by
  induction m with
  | rest hA =>
    refine Movie.rest _ fun γ hγ ↦ ?_
    rcases Multiset.mem_add.1 hγ with h | h
    · exact hA _ h
    · exact hC _ h
  | birth x hx m ih =>
    rw [Multiset.cons_add]
    exact Movie.birth x hx ih
  | death x m ih =>
    rw [Multiset.cons_add] at ih
    exact Movie.death x ih
  | deform P hP m ih =>
    rw [Multiset.cons_add] at ih ⊢
    exact Movie.deform P hP ih
  | merge a b hab m ih =>
    rw [Multiset.cons_add] at ih ⊢
    rw [Multiset.cons_add] at ih
    exact Movie.merge a b hab ih
  | split a b ha hb m ih =>
    rw [Multiset.cons_add] at ih ⊢
    rw [Multiset.cons_add]
    exact Movie.split a b ha hb ih

theorem movie_trans (m' : Movie S B C c') (m : Movie S A B c) : Movie S A C (c + c') := by
  induction m' with
  | rest hA => rw [add_zero]; exact m
  | birth x hx _ ih => rw [← add_sub_assoc]; exact Movie.birth x hx ih
  | death x _ ih => rw [← add_assoc]; exact Movie.death x ih
  | deform P hP _ ih => rw [← add_assoc]; exact Movie.deform P hP ih
  | merge a b hab _ ih => rw [← add_assoc]; exact Movie.merge a b hab ih
  | split a b ha hb _ ih => rw [← add_sub_assoc]; exact Movie.split a b ha hb ih

/-- Movies up to boundaries. -/
def Mv (S : Set (ZerothHomotopy (FreeLoop Q))) (A B : Multiset (FreeLoop Q))
    (c : (chains Q).X 2) : Prop := ∃ c', Movie S A B c' ∧ c - c' ∈ Bd Q

theorem Mv.trans (m : Mv S A B c) (m' : Mv S B C c') : Mv S A C (c + c') := by
  obtain ⟨d, h, hd⟩ := m
  obtain ⟨d', h', hd'⟩ := m'
  refine ⟨d + d', movie_trans h' h, ?_⟩
  rw [add_sub_add_comm]
  exact add_mem hd hd'

theorem Mv.add (hC : ∀ γ ∈ C, comp γ ∈ S) (m : Mv S A B c) : Mv S (A + C) (B + C) c := by
  obtain ⟨d, h, hd⟩ := m
  exact ⟨d, movie_add hC h, hd⟩

theorem Mv.congr (m : Mv S A B c) (h : c = c') : Mv S A B c' := h ▸ m

theorem Mv.of (m : Movie S A B c) : Mv S A B c := ⟨c, m, by rw [sub_self]; exact zero_mem _⟩

theorem trackF_symm {α β : FreeLoop Q} (P : Path α β) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    trackF P.symm (s, t) = trackF P (1 - s, t) := by
  have hs' : 1 - s ∈ I := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [trackF_apply _ hs ht, trackF_apply _ hs' ht]
  rfl

theorem trackF_ends {α β : FreeLoop Q} (P : Path α β) {s : ℝ} (hs : s ∈ I) :
    trackF P (s, 0) = trackF P (s, 1) := by
  rw [trackF_apply _ hs (by simp), trackF_apply _ hs (by simp)]
  exact (P ⟨s, hs⟩).2

theorem annulus_symm {α β : FreeLoop Q} (P : Path α β) :
    annulusChain P.symm + annulusChain P ∈ Bd Q := by
  let q : (chains Q).X 2 →+ ((chains Q).X 2 ⧸ Bd Q) := QuotientAddGroup.mk' (Bd Q)
  have hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0 := fun c ↦
    (QuotientAddGroup.eq_zero_iff _).2 (Bd_d c)
  refine (QuotientAddGroup.eq_zero_iff _).1 ?_
  show q _ = 0
  rw [annulus_sq P (trackF P) (fun s t ↦ trackF_apply P s.2 t.2),
    annulus_sq P.symm (trackF P.symm) (fun s t ↦ trackF_apply P.symm s.2 t.2)]
  unfold sq
  have e1 : tri (trackF P.symm) (0, 0) (0, 1) (1, 1) = tri (trackF P) (1, 0) (1, 1) (0, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [trackF_symm P ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    congr 2; linarith
  have e2 : tri (trackF P.symm) (0, 0) (1, 0) (1, 1) = tri (trackF P) (1, 0) (0, 0) (0, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [trackF_symm P ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    congr 2; linarith
  have e3 : tri (trackF P) (0, 1) (1, 1) (0, 1) = tri (trackF P) (0, 0) (1, 0) (0, 0) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [trackF_ends P ⟨hy, by linarith⟩, h]
  have e4 : q (tri (trackF P) 0 (0, 1) (0, 1)) = q (tri (trackF P) 0 (0, 0) (0, 0)) := by
    rw [tri_uvv q hB, tri_uvv q hB, trackF_ends P (by simp)]
  have e3 := congrArg q e3
  rw [tri_kap q hB, tri_kap q hB] at e3
  change kap q (trackF P) _ _ = kap q (trackF P) _ _ at e4
  rw [e4] at e3
  rw [e1, e2, map_add, map_sub, map_sub]
  simp only [tri_kap q hB]
  have e3 := sub_eq_zero.2 e3
  rw [← e3]
  abel

theorem movie_rev (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S) 
    (m : Movie S A B c) : Mv S B A (-c) := by
  induction m with
  | rest hA => exact (Mv.of (Movie.rest _ hA)).congr neg_zero.symm
  | birth x hx m ih =>
    refine ((Mv.of (Movie.death x (Movie.rest _ ?_))).trans ih).congr (by abel)
    exact movie_mem (Movie.birth x hx m)
  | death x m ih =>
    refine ((Mv.of (Movie.birth x (hconst x) (Movie.rest _ ?_))).trans ih).congr (by abel)
    exact movie_mem (Movie.death x m)
  | @deform B c α β P hP m ih =>
    have h : Mv S (β ::ₘ B) (α ::ₘ B) (-annulusChain P) := by
      refine ⟨_, Movie.deform P.symm (fun s ↦ hP _)
        (Movie.rest _ (movie_mem (Movie.deform P hP m))), ?_⟩
      have := (Bd Q).neg_mem (annulus_symm P)
      convert this using 1
      abel
    exact (h.trans ih).congr (by abel)
  | merge a b hab m ih =>
    have hm := movie_mem m
    refine ((Mv.of (Movie.split a b (hm _ (by simp)) (hm _ (by simp)) (Movie.rest _ ?_))).trans
      ih).congr (by abel)
    exact movie_mem (Movie.merge a b hab m)
  | split a b ha hb m ih =>
    have hm := movie_mem m
    refine ((Mv.of (Movie.merge a b (hm _ (by simp)) (Movie.rest _ ?_))).trans
      ih).congr (by abel)
    exact movie_mem (Movie.split a b ha hb m)

variable (S) in
/-- The subgroup generated by the surface pieces with boundary in `S`, and by boundaries. -/
noncomputable def Gen : AddSubgroup ((chains Q).X 2) :=
  AddSubgroup.closure ({c | ∃ x, c = diskChain x} ∪
    {c | ∃ (α β : FreeLoop Q) (P : Path α β), (∀ s, comp (P s) ∈ S) ∧ c = annulusChain P} ∪
    {c | ∃ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S ∧ comp (ofPath b) ∈ S ∧
      c = pantsChain a b} ∪ (Bd Q : Set ((chains Q).X 2)))

theorem gen_mv (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) (hc : c ∈ Gen S) :
    ∃ A B, (∀ γ ∈ A, comp γ ∈ S) ∧ Mv S A B c := by
  induction hc using AddSubgroup.closure_induction with
  | mem c h =>
    rcases h with ((⟨x, rfl⟩ | ⟨α, β, P, hP, rfl⟩) | ⟨x, a, b, ha, hb, rfl⟩) | h
    · have h1 : ∀ γ ∈ (ofPath (Path.refl x) ::ₘ 0 : Multiset (FreeLoop Q)), comp γ ∈ S := by
        intro γ hγ
        obtain rfl : γ = _ := by simpa using hγ
        exact hconst x
      exact ⟨_, _, h1, (Mv.of (Movie.death x (Movie.rest _ h1))).congr (zero_add _)⟩
    · have h1 : ∀ γ ∈ (α ::ₘ 0 : Multiset (FreeLoop Q)), comp γ ∈ S := by
        intro γ hγ
        obtain rfl : γ = _ := by simpa using hγ
        have := hP 0
        rwa [P.source] at this
      exact ⟨_, _, h1, (Mv.of (Movie.deform P hP (Movie.rest _ h1))).congr (zero_add _)⟩
    · have h1 : ∀ γ ∈ (ofPath a ::ₘ ofPath b ::ₘ 0 : Multiset (FreeLoop Q)), comp γ ∈ S := by
        intro γ hγ
        have : γ = ofPath a ∨ γ = ofPath b := by simpa using hγ
        rcases this with rfl | rfl
        · exact ha
        · exact hb
      exact ⟨_, _, h1, (Mv.of (Movie.merge a b (hconc x a b ha hb)
        (Movie.rest _ h1))).congr (zero_add _)⟩
    · exact ⟨0, 0, by simp, 0, Movie.rest 0 (by simp), by rw [sub_zero]; exact h⟩
  | zero => exact ⟨0, 0, by simp, Mv.of (Movie.rest 0 (by simp))⟩
  | add c c' _ _ h h' =>
    obtain ⟨A, B, hA, m⟩ := h
    obtain ⟨A', B', hA', m'⟩ := h'
    have hB : ∀ γ ∈ B, comp γ ∈ S := movie_mem m.choose_spec.1
    refine ⟨A + A', B + B', fun γ hγ ↦ ?_, (m.add hA').trans ?_⟩
    · rcases Multiset.mem_add.1 hγ with h | h
      · exact hA _ h
      · exact hA' _ h
    · rw [add_comm B, add_comm B]
      exact m'.add hB
  | neg c _ h =>
    obtain ⟨A, B, hA, d, m, hd⟩ := h
    refine ⟨B, A, movie_mem m, ?_⟩
    obtain ⟨d', m', hd'⟩ := movie_rev hconst m
    refine ⟨d', m', ?_⟩
    have := sub_mem hd' hd
    convert this using 1
    abel

/-! ### Boundaries of movies -/

noncomputable def eps (γ : FreeLoop Q) : C(stdSimplex ℝ (Fin 2), Q) :=
  ⟨fun t ↦ γ.1 ⟨t 1, t.2.1 1, stdSimplex.le_one t 1⟩, γ.1.continuous.comp
    (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)⟩

theorem eps_inj {γ γ' : FreeLoop Q} (h : eps γ = eps γ') : γ = γ' := by
  ext t
  exact DFunLike.congr_fun h (s1 t)

noncomputable def chn (A : Multiset (FreeLoop Q)) : (chains Q).X 1 :=
  (A.map fun γ ↦ simplexChain (eps γ)).sum

theorem chn_cons (γ : FreeLoop Q) (A : Multiset (FreeLoop Q)) :
    chn (γ ::ₘ A) = simplexChain (eps γ) + chn A := by
  unfold chn; rw [Multiset.map_cons, Multiset.sum_cons]

theorem chn_inj {A B : Multiset (FreeLoop Q)} (h : chn A = chn B) : A = B := by
  classical
  have key : ∀ (γ : FreeLoop Q) (A : Multiset (FreeLoop Q)),
      lift (fun ε ↦ if ε = eps γ then (1 : ℤ) else 0) (chn A) = (A.count γ : ℤ) := by
    intro γ A
    induction A using Multiset.induction with
    | empty => simp [chn]
    | cons a A ih =>
      rw [chn_cons, map_add, ih, lift_simplex, Multiset.count_cons]
      by_cases h : a = γ
      · subst h; simp; ring
      · have h' : ¬ eps a = eps γ := fun e ↦ h (eps_inj e)
        have h'' : ¬ γ = a := fun e ↦ h e.symm
        simp [h', h'']
  ext γ
  have := (key γ A).symm.trans ((congrArg _ h).trans (key γ B))
  exact_mod_cast this

noncomputable def eg (F : C(ℝ × ℝ, Q)) (u v : ℝ × ℝ) : (chains Q).X 1 :=
  simplexChain (F.comp (aff ![u, v]))

theorem d_tri (F : C(ℝ × ℝ, Q)) (u v w : ℝ × ℝ) :
    ((chains Q).d 2 1).hom (tri F u v w) = eg F v w - eg F u w + eg F u v := by
  unfold tri
  have h : ((chains Q).d 2 1).hom (simplexChain (F.comp (aff ![u, v, w]))) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • simplexChain (F.comp (aff (![u, v, w] ∘ i.succAbove))) := by
    have h := d_simplex (n := 1) (F.comp (aff ![u, v, w]))
    have e : ∀ i, (F.comp (aff ![u, v, w])).comp (face i) =
        F.comp (aff (![u, v, w] ∘ i.succAbove)) := fun i ↦ by
      rw [ContinuousMap.comp_assoc, aff_face]
    simp only [e] at h
    exact h
  have e0 : ![u, v, w] ∘ (0 : Fin 3).succAbove = ![v, w] := by
    ext j <;> fin_cases j <;> rfl
  have e1 : ![u, v, w] ∘ (1 : Fin 3).succAbove = ![u, w] := by
    ext j <;> fin_cases j <;> rfl
  have e2 : ![u, v, w] ∘ (2 : Fin 3).succAbove = ![u, v] := by
    ext j <;> fin_cases j <;> rfl
  rw [h, Fin.sum_univ_three, e0, e1, e2]
  unfold eg
  norm_num
  abel

theorem aff2 (u v : ℝ × ℝ) (t : stdSimplex ℝ (Fin 2)) :
    aff ![u, v] t = t 0 • u + t 1 • v := by
  simp [aff, Fin.sum_univ_two]

theorem eg_eq (F : C(ℝ × ℝ, Q)) (u v : ℝ × ℝ) (γ : FreeLoop Q)
    (h : ∀ t : I, F ((1 - (t : ℝ)) • u + (t : ℝ) • v) = γ.1 t) : eg F u v = simplexChain (eps γ) := by
  unfold eg
  congr 1
  ext1 t
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_two] at hs
  show F (aff _ t) = γ.1 _
  rw [← h, aff2]
  congr 3
  linarith

theorem eg_congr (F : C(ℝ × ℝ, Q)) (u v u' v' : ℝ × ℝ)
    (h : ∀ t : ℝ, t ∈ I → F ((1 - t) • u + t • v) = F ((1 - t) • u' + t • v')) :
    eg F u v = eg F u' v' := by
  unfold eg
  congr 1
  ext1 t
  have hs := stdSimplex.sum_eq_one t
  rw [Fin.sum_univ_two] at hs
  show F (aff _ t) = F (aff _ t)
  rw [aff2, aff2]
  have := h (t 1) ⟨t.2.1 1, stdSimplex.le_one t 1⟩
  rwa [show 1 - t 1 = t 0 by linarith] at this

theorem d_disk (x : Q) : ((chains Q).d 2 1).hom (diskChain x) =
    simplexChain (eps (ofPath (Path.refl x))) := by
  have h := tri_const (ContinuousMap.const (ℝ × ℝ) x) 0
  rw [ContinuousMap.const_apply] at h
  rw [← h, d_tri, sub_self, zero_add]
  exact eg_eq _ _ _ _ fun t ↦ rfl

theorem d_annulus {α β : FreeLoop Q} (P : Path α β) : ((chains Q).d 2 1).hom (annulusChain P) =
    simplexChain (eps α) - simplexChain (eps β) := by
  rw [annulus_sq P (trackF P) (fun s t ↦ trackF_apply P s.2 t.2)]
  unfold sq
  rw [map_sub, d_tri, d_tri]
  have h1 : eg (trackF P) (0, 1) (1, 1) = eg (trackF P) (0, 0) (1, 0) := by
    refine eg_congr _ _ _ _ _ fun t ht ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add,
      sub_add_cancel]
    exact (trackF_ends P ht).symm
  have h2 : eg (trackF P) (0, 0) (0, 1) = simplexChain (eps α) := by
    refine eg_eq _ _ _ _ fun t ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [trackF_apply P (by simp) t.2]
    show (P 0).1 _ = _
    rw [P.source]
  have h3 : eg (trackF P) (1, 0) (1, 1) = simplexChain (eps β) := by
    refine eg_eq _ _ _ _ fun t ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add,
      sub_add_cancel]
    rw [trackF_apply P (by simp) t.2]
    show (P 1).1 _ = _
    rw [P.target]
  rw [h1, h2, h3]
  abel

/-- The plane mapped to a path through the second coordinate. -/
noncomputable def pathF {x y : Q} (a : Path x y) : C(ℝ × ℝ, Q) :=
  ⟨fun z ↦ a.extend z.2, a.continuous_extend.comp continuous_snd⟩

theorem pants_tri {x : Q} (a b : Path x x) :
    pantsChain a b = tri (pathF (a.trans b)) (0, 0) (0, 1 / 2) (0, 1) :=
  (pk_eq a b (pathF (a.trans b)) 0 fun t ↦ Path.extend_apply (a.trans b) t.2).symm

theorem pathF_left {x y z : Q} (a : Path x y) (b : Path y z) {t : ℝ} (ht : t ∈ I) :
    pathF (a.trans b) (0, t / 2) = a.extend t := by
  show (a.trans b).extend (t / 2) = _
  rw [Path.extend_trans_of_le_half _ _ (by linarith [ht.2])]
  congr 1; ring

theorem pathF_right {x y z : Q} (a : Path x y) (b : Path y z) {t : ℝ} (ht : t ∈ I) :
    pathF (a.trans b) (0, (1 + t) / 2) = b.extend t := by
  show (a.trans b).extend ((1 + t) / 2) = _
  rw [Path.extend_trans_of_half_le _ _ (by linarith [ht.1])]
  congr 1; ring

theorem d_pants {x : Q} (a b : Path x x) : ((chains Q).d 2 1).hom (pantsChain a b) =
    simplexChain (eps (ofPath a)) + simplexChain (eps (ofPath b)) -
      simplexChain (eps (ofPath (a.trans b))) := by
  rw [pants_tri, d_tri]
  have h1 : eg (pathF (a.trans b)) (0, 0) (0, 1 / 2) = simplexChain (eps (ofPath a)) := by
    refine eg_eq _ _ _ _ fun t ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
    rw [mul_one_div, pathF_left a b t.2, Path.extend_apply _ t.2]
    rfl
  have h2 : eg (pathF (a.trans b)) (0, 1 / 2) (0, 1) = simplexChain (eps (ofPath b)) := by
    refine eg_eq _ _ _ _ fun t ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
    rw [show (1 - (t : ℝ)) * (1 / 2) + t * 1 = (1 + t) / 2 by ring, pathF_right a b t.2,
      Path.extend_apply _ t.2]
    rfl
  have h3 : eg (pathF (a.trans b)) (0, 0) (0, 1) = simplexChain (eps (ofPath (a.trans b))) := by
    refine eg_eq _ _ _ _ fun t ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add, mul_one]
    exact Path.extend_apply (a.trans b) t.2
  rw [h1, h2, h3]
  abel

theorem movie_d (m : Movie S A B c) : ((chains Q).d 2 1).hom c = chn A - chn B := by
  induction m with
  | rest _ => rw [map_zero, sub_self]
  | birth x hx m ih => rw [map_sub, ih, d_disk, chn_cons]; abel
  | death x m ih => rw [map_add, ih, d_disk, chn_cons]; abel
  | deform P hP m ih => rw [map_add, ih, d_annulus, chn_cons, chn_cons]; abel
  | merge a b hab m ih => rw [map_add, ih, d_pants, chn_cons, chn_cons, chn_cons]; abel
  | split a b ha hb m ih => rw [map_sub, ih, d_pants, chn_cons, chn_cons, chn_cons]; abel

/-! ### Soundness -/

section Sound
variable {x₀ : Q} (p : ∀ x, Path x₀ x) (N : Subgroup (FundamentalGroup Q x₀)) [N.Normal]

theorem classify_tri (F : C(ℝ × ℝ, Q)) (u v w : ℝ × ℝ) {x y y' z : Q} (a : Path x y)
    (b : Path y' z) (ha : ∀ t ∈ I, F (u + t • (v - u)) = a.extend t)
    (hb : ∀ t ∈ I, F (v + t • (w - v)) = b.extend t) :
    (classify p N).hom (tri F u v w) =
      Finsupp.single ((loopClass p b : FundamentalGroup Q x₀ ⧸ N),
        (loopClass p a : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ) := by
  unfold tri
  rw [classify_simplex]
  have e0 : ![u, v, w] ∘ (0 : Fin 3).succAbove = ![v, w] := by
    ext j <;> fin_cases j <;> rfl
  have e2 : ![u, v, w] ∘ (2 : Fin 3).succAbove = ![u, v] := by
    ext j <;> fin_cases j <;> rfl
  have h0 : ph p ((F.comp (aff ![u, v, w])).comp (face 0)) = loopClass p b := by
    refine loopClass_congr' p _ _ fun t ↦ ?_
    show F (((aff ![u, v, w]).comp (face 0)) (s1 t)) = b t
    rw [aff_face, e0, aff2, s1_zero, s1_one, ← Path.extend_apply b t.2, ← hb _ t.2]
    congr 1; module
  have h2 : ph p ((F.comp (aff ![u, v, w])).comp (face 2)) = loopClass p a := by
    refine loopClass_congr' p _ _ fun t ↦ ?_
    show F (((aff ![u, v, w]).comp (face 2)) (s1 t)) = a t
    rw [aff_face, e2, aff2, s1_zero, s1_one, ← Path.extend_apply a t.2, ← ha _ t.2]
    congr 1; module
  rw [h0, h2]

theorem loopClass_refl (x : Q) : loopClass p (Path.refl x) = 1 := by
  have := loopClass_mul p (Path.refl x) (Path.refl x) (Path.refl x) (Path.Homotopic.refl_trans _)
  exact mul_eq_left.1 this

theorem classify_disk (x : Q) :
    (classify p N).hom (diskChain x) = Finsupp.single (1, 1) (1 : ℤ) := by
  have h := tri_const (ContinuousMap.const (ℝ × ℝ) x) 0
  rw [ContinuousMap.const_apply] at h
  rw [← h, classify_tri p N _ _ _ _ (Path.refl x) (Path.refl x) (fun t ht ↦ by simp)
    (fun t ht ↦ by simp), loopClass_refl]
  rfl

theorem classify_pants {x : Q} (a b : Path x x) (ha : loopClass p a ∈ N) (hb : loopClass p b ∈ N) :
    (classify p N).hom (pantsChain a b) = Finsupp.single (1, 1) (1 : ℤ) := by
  rw [pants_tri, classify_tri p N _ _ _ _ a b, (QuotientGroup.eq_one_iff _).2 ha,
    (QuotientGroup.eq_one_iff _).2 hb]
  · intro t ht
    rw [← pathF_left a b ht]
    congr 1; ext <;> simp; ring
  · intro t ht
    rw [← pathF_right a b ht]
    congr 1; ext <;> simp; ring

theorem classify_annulus {α β : FreeLoop Q} (P : Path α β) (ha : loopClass p (lp α) ∈ N)
    (hb : loopClass p (lp β) ∈ N) :
    (classify p N).hom (annulusChain P) ∈ Rg (FundamentalGroup Q x₀ ⧸ N) := by
  have h : (classify p N).hom (annulusChain P) =
      Finsupp.single ((loopClass p (track P) : FundamentalGroup Q x₀ ⧸ N), 1) (1 : ℤ) -
      Finsupp.single (1, (loopClass p (track P) : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ) := by
    rw [annulus_sq P (trackF P) (fun s t ↦ trackF_apply P s.2 t.2)]
    unfold sq
    rw [map_sub, classify_tri p N _ _ _ _ _ _ (track1 P) (track2 P),
      classify_tri p N _ _ _ _ _ _ (track4 P) (track5 P), (QuotientGroup.eq_one_iff _).2 ha,
      (QuotientGroup.eq_one_iff _).2 hb]
  rw [h]
  set t := (loopClass p (track P) : FundamentalGroup Q x₀ ⧸ N)
  have h1 := bar_mem 1 1 t
  have h2 := bar_mem t 1 1
  have := (Rg (FundamentalGroup Q x₀ ⧸ N)).neg_mem (add_mem h1 h2)
  convert this using 1
  simp only [one_mul, mul_one]
  abel

theorem sound (hS : ∀ γ : FreeLoop Q, comp γ ∈ S → loopClass p (lp γ) ∈ N)
    (m : Movie S A B c) :
    (classify p N).hom c - ((Multiset.card A : ℤ) - Multiset.card B) • Finsupp.single (1, 1) (1 : ℤ)
      ∈ Rg (FundamentalGroup Q x₀ ⧸ N) := by
  have hS' : ∀ {x : Q} (a : Path x x), comp (ofPath a) ∈ S → loopClass p a ∈ N := by
    intro x a ha
    rw [← loopClass_congr' p (lp (ofPath a)) a (fun t ↦ rfl)]
    exact hS _ ha
  induction m with
  | rest hA => rw [map_zero, sub_self, zero_smul, sub_zero]; exact zero_mem _
  | birth x hx m ih =>
    rw [map_sub, classify_disk, Multiset.card_cons]
    convert ih using 1
    push_cast
    module
  | death x m ih =>
    rw [map_add, classify_disk]
    rw [Multiset.card_cons] at ih
    convert ih using 1
    push_cast
    module
  | @deform B c α β P hP m ih =>
    have h0 := hP 0
    have h1 := hP 1
    rw [P.source] at h0
    rw [P.target] at h1
    rw [map_add]
    rw [Multiset.card_cons] at ih ⊢
    convert add_mem ih (classify_annulus p N P (hS _ h0) (hS _ h1)) using 1
    abel
  | merge a b hab m ih =>
    have hm := movie_mem m
    rw [map_add, classify_pants p N a b (hS' a (hm _ (by simp))) (hS' b (hm _ (by simp)))]
    rw [Multiset.card_cons] at ih ⊢
    rw [Multiset.card_cons] at ih
    convert ih using 1
    push_cast
    module
  | split a b ha hb m ih =>
    rw [map_sub, classify_pants p N a b (hS' a ha) (hS' b hb)]
    rw [Multiset.card_cons] at ih ⊢
    rw [Multiset.card_cons]
    convert ih using 1
    push_cast
    module

end Sound

end Movies

/-! ### Assembly -/

section Final

theorem isClass_cycle {c : (chains Q).X 2} {h : H₂ Q} (hc : IsClassOf c h) :
    ((chains Q).d 2 1).hom c = 0 := by
  obtain ⟨z, rfl, -⟩ := hc
  have := congrArg (fun f ↦ f.hom z) ((chains Q).iCycles_d 2 1)
  exact this

theorem isClass_congr {c c' : (chains Q).X 2} {h : H₂ Q} (hc : IsClassOf c h)
    (hb : c - c' ∈ Bd Q) : IsClassOf c' h := by
  obtain ⟨z, rfl, hz⟩ := hc
  obtain ⟨b, hb⟩ := hb
  have hb' : ((chains Q).d 3 2).hom b = ((chains Q).iCycles 2).hom z - c' := hb
  have h1 : ((chains Q).iCycles 2).hom (((chains Q).toCycles 3 2).hom b) =
      ((chains Q).d 3 2).hom b :=
    congrArg (fun f ↦ f.hom b) ((chains Q).toCycles_i 3 2)
  have h2 : ((chains Q).homologyπ 2).hom (((chains Q).toCycles 3 2).hom b) = 0 :=
    congrArg (fun f ↦ f.hom b) ((chains Q).toCycles_comp_homologyπ 3 2)
  refine ⟨z - ((chains Q).toCycles 3 2).hom b, ?_, ?_⟩
  · rw [map_sub, h1, hb']; abel
  · rw [map_sub, h2, sub_zero, hz]

variable {S : Set (ZerothHomotopy (FreeLoop Q))} {x₀ : Q}

theorem comp_lasso (p : ∀ x, Path x₀ x) {x : Q} (a : Path x x) :
    comp (ofPath (((p x).trans a).trans (p x).symm)) = comp (ofPath a) := by
  have := comp_conj (p x).symm a
  rwa [Path.symm_symm] at this

theorem mem_generated (p : ∀ x, Path x₀ x) (γ : FreeLoop Q) (h : comp γ ∈ S) :
    loopClass p (lp γ) ∈ generated S x₀ :=
  Subgroup.subset_normalClosure ⟨((p (γ.1 0)).trans (lp γ)).trans (p (γ.1 0)).symm, by
    rw [comp_lasso]; exact h, rfl⟩

theorem mem_gen (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) (p : ∀ x, Path x₀ x) (c : (chains Q).X 2)
    (hc : ((chains Q).d 2 1).hom c = 0)
    (hr : (classify p (generated S x₀)).hom c ∈ Rg (FundamentalGroup Q x₀ ⧸ generated S x₀)) :
    c ∈ Gen S := by
  let q : (chains Q).X 2 →+ ((chains Q).X 2 ⧸ Gen S) := QuotientAddGroup.mk' (Gen S)
  have hq : ∀ c ∈ Gen S, q c = 0 := fun c h ↦ (QuotientAddGroup.eq_zero_iff _).2 h
  have G : Good S q :=
    { hB := fun c ↦ hq _ (AddSubgroup.subset_closure (Or.inr (Bd_d c)))
      disk := fun x ↦ hq _ (AddSubgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨x, rfl⟩))))
      ann := fun P hP ↦ hq _
        (AddSubgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨_, _, P, hP, rfl⟩))))
      const := hconst }
  exact (QuotientAddGroup.eq_zero_iff _).1 (G.complete hconc (fun x a b ha hb ↦ hq _
    (AddSubgroup.subset_closure (Or.inl (Or.inr ⟨x, a, b, ha, hb, rfl⟩)))) p c hc hr)

theorem closed_eq (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) (p : ∀ x, Path x₀ x) :
    closedMovieClasses S = classifyKer p (generated S x₀) := by
  ext h
  constructor
  · rintro ⟨A, c, m, hc⟩
    have hr := sound p _ (mem_generated p) m
    rw [sub_self, zero_smul, sub_zero] at hr
    have hr' : (classify p (generated S x₀)).hom c ∈ groupHomology.boundaries₂
      (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ generated S x₀) ℤ) := hr
    exact ⟨c, hc, ⟨(classify p (generated S x₀)).hom c,
      groupHomology.boundaries₂_le_cycles₂ _ hr'⟩, rfl,
      (groupHomology.H2π_eq_zero_iff _).2 hr'⟩
  · rintro ⟨c, hc, w, hw, hw0⟩
    have hr : (classify p (generated S x₀)).hom c ∈
        Rg (FundamentalGroup Q x₀ ⧸ generated S x₀) := by
      rw [← hw]
      exact (groupHomology.H2π_eq_zero_iff _).1 hw0
    obtain ⟨A, B, hA, d, m, hd⟩ := gen_mv hconst hconc
      (mem_gen hconst hconc p c (isClass_cycle hc) hr)
    have hd' := isClass_congr hc hd
    have hAB : A = B := chn_inj (sub_eq_zero.1 ((movie_d m).symm.trans (isClass_cycle hd')))
    subst hAB
    exact ⟨A, d, m, hd'⟩

/-! ### Movies which start and end with nothing -/

theorem rev_ofPath {x : Q} (a : Path x x) : rev (ofPath a) = ofPath a.symm := rfl

theorem comp_rev {γ γ' : FreeLoop Q} (h : comp γ = comp γ') : comp (rev γ) = comp (rev γ') := by
  have h : Joined γ γ' := Quotient.exact h
  obtain ⟨P⟩ := h
  have hc : Continuous (rev (Q := Q)) :=
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _
  exact Quotient.sound ⟨P.map hc⟩

variable (S) in
/-- The classes in `S` whose reversal is in `S` too. -/
def Inv : Set (ZerothHomotopy (FreeLoop Q)) :=
  {s | s ∈ S ∧ ∀ γ, comp γ = s → comp (rev γ) ∈ S}

theorem mem_inv {γ : FreeLoop Q} : comp γ ∈ Inv S ↔ comp γ ∈ S ∧ comp (rev γ) ∈ S :=
  ⟨fun h ↦ ⟨h.1, h.2 γ rfl⟩, fun h ↦ ⟨h.1, fun γ' hγ ↦ by rw [comp_rev hγ]; exact h.2⟩⟩

theorem mem_inv_path {x : Q} {a : Path x x} :
    comp (ofPath a) ∈ Inv S ↔ comp (ofPath a) ∈ S ∧ comp (ofPath a.symm) ∈ S := mem_inv

theorem inv_const (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S) (x : Q) :
    comp (ofPath (Path.refl x)) ∈ Inv S :=
  mem_inv_path.2 ⟨hconst x, by rw [Path.refl_symm]; exact hconst x⟩

theorem inv_conc
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) (x : Q) (a b : Path x x) (ha : comp (ofPath a) ∈ Inv S)
    (hb : comp (ofPath b) ∈ Inv S) : comp (ofPath (a.trans b)) ∈ Inv S := by
  rw [mem_inv_path] at ha hb ⊢
  refine ⟨hconc _ _ _ ha.1 hb.1, ?_⟩
  rw [Path.trans_symm]
  exact hconc _ _ _ hb.2 ha.2

theorem generated_inv : generated (Inv S) x₀ = invertible S x₀ := by
  unfold generated invertible
  congr 1
  ext g
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (mem_inv_path.1 ha).1, (mem_inv_path.1 ha).2, rfl⟩
  · rintro ⟨a, ha, ha', rfl⟩
    exact ⟨a, mem_inv_path.2 ⟨ha, ha'⟩, rfl⟩

variable {A B : Multiset (FreeLoop Q)} {c : (chains Q).X 2}

theorem movie_mono {S' : Set (ZerothHomotopy (FreeLoop Q))} (hS : S' ⊆ S) (m : Movie S' A B c) :
    Movie S A B c := by
  induction m with
  | rest hA => exact Movie.rest _ fun γ h ↦ hS (hA γ h)
  | birth x hx _ ih => exact Movie.birth x (hS hx) ih
  | death x _ ih => exact Movie.death x ih
  | deform P hP _ ih => exact Movie.deform P (fun s ↦ hS (hP s)) ih
  | merge a b hab _ ih => exact Movie.merge a b (hS hab) ih
  | split a b ha hb _ ih => exact Movie.split a b (hS ha) (hS hb) ih

theorem movie_inv (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) (hA : ∀ γ ∈ A, comp γ ∈ Inv S) (m : Movie S A B c) :
    Movie (Inv S) A B c := by
  induction m with
  | rest _ => exact Movie.rest _ hA
  | birth x hx _ ih => exact Movie.birth x (inv_const hconst x) ih
  | death x _ ih => exact Movie.death x ih
  | deform P hP _ ih =>
    refine Movie.deform P (fun s ↦ ?_) ih
    rw [comp_path]
    exact movie_mem ih _ (Multiset.mem_cons_self _ _)
  | merge a b hab _ ih =>
    have h := movie_mem ih
    exact Movie.merge a b (inv_conc hconc _ a b (h _ (by simp)) (h _ (by simp))) ih
  | split a b ha hb _ ih =>
    have h := mem_inv_path.1 (movie_mem ih _ (Multiset.mem_cons_self _ _))
    have ha' : comp (ofPath a.symm) ∈ S := by
      have h1 := hconc _ _ _ hb h.2
      have h2 : (b.trans (a.trans b).symm).Homotopic a.symm := by
        rw [Path.trans_symm]
        exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
          (((Path.Homotopic.trans_symm b).hcomp (Path.Homotopic.refl _)).trans
            (Path.Homotopic.refl_trans _))
      rwa [comp_hom h2] at h1
    have hb' : comp (ofPath b.symm) ∈ S := by
      have h1 := hconc _ _ _ h.2 ha
      have h2 : ((a.trans b).symm.trans a).Homotopic b.symm := by
        rw [Path.trans_symm]
        exact (Path.Homotopic.trans_assoc _ _ _).trans
          (((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans a)).trans
            (Path.Homotopic.trans_refl _))
      rwa [comp_hom h2] at h1
    exact Movie.split a b (mem_inv_path.2 ⟨ha, ha'⟩) (mem_inv_path.2 ⟨hb, hb'⟩) ih

theorem create (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S) (A : Multiset (FreeLoop Q))
    (hA : ∀ γ ∈ A, comp γ ∈ Inv S) : ∃ A' w, Movie (Inv S) 0 (A + A') w := by
  induction A using Multiset.induction with
  | empty => exact ⟨0, 0, Movie.rest _ (by simp)⟩
  | cons γ A ih =>
    obtain ⟨A', w, m⟩ := ih fun γ h ↦ hA γ (Multiset.mem_cons_of_mem h)
    have hγ : comp (ofPath (lp γ)) ∈ Inv S := hA γ (Multiset.mem_cons_self _ _)
    have hγ' := mem_inv_path.1 hγ
    have hγ2 : comp (ofPath (lp γ).symm) ∈ Inv S :=
      mem_inv_path.2 ⟨hγ'.2, by rw [Path.symm_symm]; exact hγ'.1⟩
    obtain ⟨H⟩ := (Path.Homotopic.trans_symm (lp γ)).symm
    have m1 := Movie.birth (γ.1 0) (inv_const hconst _) m
    have m2 := Movie.deform (hpath H)
      (fun s ↦ by rw [comp_path]; exact inv_const hconst _) m1
    have m3 := Movie.split (lp γ) (lp γ).symm hγ hγ2 m2
    refine ⟨ofPath (lp γ).symm ::ₘ A',
      w - diskChain (γ.1 0) + annulusChain (hpath H) - pantsChain (lp γ) (lp γ).symm, ?_⟩
    rw [Multiset.cons_add, Multiset.add_cons]
    exact m3

theorem classifyKer_congr (p : ∀ x, Path x₀ x) {N N' : Subgroup (FundamentalGroup Q x₀)}
    [N.Normal] [N'.Normal] (h : N = N') : classifyKer p N = classifyKer p N' := by
  subst h; rfl

theorem contracted_eq (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) (p : ∀ x, Path x₀ x) :
    contractedMovieClasses S = classifyKer p (invertible S x₀) := by
  rw [← classifyKer_congr p (generated_inv (S := S) (x₀ := x₀)),
    ← closed_eq (inv_const hconst) (inv_conc hconc) p]
  ext h
  constructor
  · rintro ⟨c, m, hc⟩
    exact ⟨0, c, movie_inv hconst hconc (by simp) m, hc⟩
  · rintro ⟨A, c, m, hc⟩
    obtain ⟨A', w, mw⟩ := create hconst A (movie_mem m)
    have hA' : ∀ γ ∈ A', comp γ ∈ Inv S := fun γ hγ ↦
      movie_mem mw γ (Multiset.mem_add.2 (Or.inr hγ))
    obtain ⟨d, md, hd⟩ := (((Mv.of mw).trans (Mv.of (movie_add hA' m))).trans
      (movie_rev (inv_const hconst) mw)).congr (c' := c) (by abel)
    exact ⟨d, movie_mono (fun s hs ↦ hs.1) md, isClass_congr hc hd⟩

/-! ### Images of normal subgroups -/

variable (G : Subgroup (FundamentalGroup Q x₀)) [hG : G.Normal]

include hG in
theorem image_mem (p : ∀ x, Path x₀ x) (a : Path x₀ x₀) :
    comp (ofPath a) ∈ imageOf G ↔ cl a ∈ G := by
  constructor
  · rintro ⟨b, hb, h⟩
    rw [← comp_conj (p x₀) a] at h
    rw [← loopClass_conj p a]
    generalize ((p x₀).symm.trans a).trans (p x₀) = a' at h ⊢
    have h : Joined (ofPath a') (ofPath b) := Quotient.exact h
    obtain ⟨P⟩ := h
    have h1 := loopClass_mul p _ _ _ (track_hom1 P)
    have h2 := loopClass_mul p _ _ _ (track_hom2 P)
    have h3 : loopClass p (lp (ofPath a')) = loopClass p a' :=
      loopClass_congr' p _ _ fun t ↦ rfl
    have h4 : loopClass p (lp (ofPath b)) = loopClass p b := loopClass_congr' p _ _ fun t ↦ rfl
    rw [h3] at h1
    rw [h4] at h2
    have h5 : loopClass p a' = (loopClass p (track P))⁻¹ * loopClass p b *
        ((loopClass p (track P))⁻¹)⁻¹ := by
      rw [inv_inv, mul_assoc, h2, ← h1, inv_mul_cancel_left]
    rw [h5]
    exact hG.conj_mem _ (loopClass_mem p G b hb) _
  · exact fun h ↦ ⟨a, h, rfl⟩

include hG in
theorem image_free (p : ∀ x, Path x₀ x) {x : Q} (a : Path x x) :
    comp (ofPath a) ∈ imageOf G ↔ loopClass p a ∈ G := by
  rw [← comp_lasso p a, image_mem G p]
  rfl

include hG in
theorem image_const (p : ∀ x, Path x₀ x) (x : Q) :
    comp (ofPath (Path.refl x)) ∈ imageOf G := by
  rw [image_free G p, loopClass_refl]
  exact one_mem _

include hG in
theorem image_conc (p : ∀ x, Path x₀ x) (x : Q) (a b : Path x x)
    (ha : comp (ofPath a) ∈ imageOf G) (hb : comp (ofPath b) ∈ imageOf G) :
    comp (ofPath (a.trans b)) ∈ imageOf G := by
  rw [image_free G p] at ha hb ⊢
  rw [← loopClass_mul p a b _ (Path.Homotopic.refl _)]
  exact mul_mem hb ha

theorem cl_symm (a : Path x₀ x₀) : cl a.symm = (cl a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [cl_mul]
  exact cl_eq.2 (Path.Homotopic.trans_symm a)

include hG in
theorem generated_image (p : ∀ x, Path x₀ x) : generated (imageOf G) x₀ = G := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) fun g hg ↦ ?_
  · rintro g ⟨a, ha, rfl⟩
    exact (image_mem G p a).1 ha
  · have h : cl (rep g) ∈ G := by rw [cl_rep]; exact hg
    exact Subgroup.subset_normalClosure ⟨rep g, (image_mem G p _).2 h, (cl_rep g).symm⟩

include hG in
theorem invertible_image (p : ∀ x, Path x₀ x) : invertible (imageOf G) x₀ = G := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) fun g hg ↦ ?_
  · rintro g ⟨a, ha, -, rfl⟩
    exact (image_mem G p a).1 ha
  · have h : cl (rep g) ∈ G := by rw [cl_rep]; exact hg
    refine Subgroup.subset_normalClosure ⟨rep g, (image_mem G p _).2 h, ?_, (cl_rep g).symm⟩
    rw [image_mem G p, cl_symm]
    exact inv_mem h

end Final

end OMA.P

namespace OMA.P

/-! ### The source construction: connected movies from one constant loop to one constant loop -/

section Conn

variable {Q : Type} [TopologicalSpace Q] {S : Set (ZerothHomotopy (FreeLoop Q))}
  {A B C : Multiset (FreeLoop Q)} {c c' : (chains Q).X 2}

theorem conn_movie (m : ConnMovie S A B c) : Movie S A B c := by
  induction m with
  | rest hA => exact Movie.rest _ hA
  | deform P hP _ ih => exact Movie.deform P hP ih
  | merge a b hab _ ih => exact Movie.merge a b hab ih
  | split a b ha hb _ ih => exact Movie.split a b ha hb ih

theorem conn_src (m : ConnMovie S A B c) : ∀ γ ∈ A, comp γ ∈ S := by
  induction m with
  | rest hA => exact hA
  | deform _ _ _ ih => exact ih
  | merge _ _ _ _ ih => exact ih
  | split _ _ _ _ _ ih => exact ih

theorem conn_trans (m' : ConnMovie S B C c') (m : ConnMovie S A B c) :
    ConnMovie S A C (c + c') := by
  induction m' with
  | rest hA => rw [add_zero]; exact m
  | deform P hP _ ih => rw [← add_assoc]; exact ConnMovie.deform P hP ih
  | merge a b hab _ ih => rw [← add_assoc]; exact ConnMovie.merge a b hab ih
  | split a b ha hb _ ih => rw [← add_sub_assoc]; exact ConnMovie.split a b ha hb ih

theorem conn_add (hC : ∀ γ ∈ C, comp γ ∈ S) (m : ConnMovie S A B c) :
    ConnMovie S (A + C) (B + C) c := by
  induction m with
  | rest hA =>
    refine ConnMovie.rest _ fun γ hγ ↦ ?_
    rcases Multiset.mem_add.1 hγ with h | h
    · exact hA _ h
    · exact hC _ h
  | deform P hP m ih =>
    rw [Multiset.cons_add] at ih ⊢
    exact ConnMovie.deform P hP ih
  | merge a b hab m ih =>
    rw [Multiset.cons_add] at ih ⊢
    rw [Multiset.cons_add] at ih
    exact ConnMovie.merge a b hab ih
  | split a b ha hb m ih =>
    rw [Multiset.cons_add] at ih ⊢
    rw [Multiset.cons_add]
    exact ConnMovie.split a b ha hb ih

/-- Connected movies up to boundaries. -/
def Cv (S : Set (ZerothHomotopy (FreeLoop Q))) (A B : Multiset (FreeLoop Q))
    (c : (chains Q).X 2) : Prop := ∃ c', ConnMovie S A B c' ∧ c - c' ∈ Bd Q

theorem Cv.trans (m : Cv S A B c) (m' : Cv S B C c') : Cv S A C (c + c') := by
  obtain ⟨d, h, hd⟩ := m
  obtain ⟨d', h', hd'⟩ := m'
  refine ⟨d + d', conn_trans h' h, ?_⟩
  rw [add_sub_add_comm]
  exact add_mem hd hd'

theorem Cv.congr (m : Cv S A B c) (h : c - c' ∈ Bd Q) : Cv S A B c' := by
  obtain ⟨d, m, hd⟩ := m
  refine ⟨d, m, ?_⟩
  have := sub_mem hd h
  convert this using 1
  abel

theorem Cv.of (m : ConnMovie S A B c) : Cv S A B c :=
  ⟨c, m, by rw [sub_self]; exact zero_mem _⟩

theorem Cv.mem (m : Cv S A B c) : ∀ γ ∈ B, comp γ ∈ S :=
  movie_mem (conn_movie m.choose_spec.1)

theorem conn_rev (m : ConnMovie S A B c) : Cv S B A (-c) := by
  induction m with
  | rest hA => rw [neg_zero]; exact Cv.of (ConnMovie.rest _ hA)
  | @deform B c α β P hP m ih =>
    have h1 := movie_mem (conn_movie (ConnMovie.deform P hP m))
    refine ((Cv.of (ConnMovie.deform P.symm (fun s ↦ hP _) (ConnMovie.rest _ h1))).trans
      ih).congr ?_
    convert annulus_symm P using 1
    abel
  | merge a b hab m ih =>
    have hm := movie_mem (conn_movie m)
    have h1 := movie_mem (conn_movie (ConnMovie.merge a b hab m))
    refine ((Cv.of (ConnMovie.split a b (hm _ (by simp)) (hm _ (by simp))
      (ConnMovie.rest _ h1))).trans ih).congr ?_
    convert zero_mem (Bd Q) using 1
    try abel
  | split a b ha hb m ih =>
    have hm := movie_mem (conn_movie m)
    have h1 := movie_mem (conn_movie (ConnMovie.split a b ha hb m))
    refine ((Cv.of (ConnMovie.merge a b (hm _ (by simp)) (ConnMovie.rest _ h1))).trans
      ih).congr ?_
    convert zero_mem (Bd Q) using 1
    abel

/-- A path of constant loops. -/
def constPath {x y : Q} (e : Path x y) : Path (ofPath (Path.refl x)) (ofPath (Path.refl y)) where
  toFun s := ofPath (Path.refl (e s))
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun z : I × I ↦ e z.1
    fun_prop
  source' := by
    refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    exact e.source
  target' := by
    refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    exact e.target

theorem annulus_const {x y : Q} (e : Path x y) :
    annulusChain (constPath e) - (diskChain x - diskChain y) ∈ Bd Q := by
  let q : (chains Q).X 2 →+ ((chains Q).X 2 ⧸ Bd Q) := QuotientAddGroup.mk' (Bd Q)
  have hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0 := fun c ↦
    (QuotientAddGroup.eq_zero_iff _).2 (Bd_d c)
  refine (QuotientAddGroup.eq_zero_iff _).1 ?_
  show q _ = 0
  let F : C(ℝ × ℝ, Q) := ⟨fun z ↦ e.extend z.1, e.continuous_extend.comp continuous_fst⟩
  rw [annulus_sq (constPath e) F (fun s t ↦ Path.extend_apply e s.2)]
  unfold sq
  have e1 : tri F (0, 0) (0, 1) (1, 1) = tri F (0, 0) (0, 0) (1, 0) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    show e.extend _ = e.extend _
    congr 1
  have e2 : tri F (0, 0) (1, 0) (1, 1) = tri F (0, 0) (1, 0) (1, 0) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    show e.extend _ = e.extend _
    congr 1
  have h0 : F (0, 0) = x := by
    show e.extend 0 = x
    simp
  have h1 : F (1, 0) = y := by
    show e.extend 1 = y
    simp
  rw [e1, e2, map_sub, map_sub, map_sub, tri_uuv q hB, tri_uvv q hB, h0, h1, sub_self]

theorem pants_const (x : Q) : pantsChain (Path.refl x) (Path.refl x) = diskChain x := by
  unfold pantsChain diskChain
  congr 1
  ext1 t
  show ((Path.refl x).trans (Path.refl x)) (prMid t) = x
  rw [Path.refl_trans_refl]
  rfl

/-- The constant loop. -/
abbrev k₀ (x : Q) : FreeLoop Q := ofPath (Path.refl x)

/-- Births and deaths can be replaced by cutting off and concatenating constant loops, if there is
one constant loop to start with. -/
theorem conn_of_movie (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S) {x₀ : Q}
    (p : ∀ x, Path x₀ x) (hA : ∀ γ ∈ A, comp γ ∈ S) (m : Movie S A B c) :
    Cv S (k₀ x₀ ::ₘ A) (k₀ x₀ ::ₘ B) c := by
  have hk : ∀ B : Multiset (FreeLoop Q), (∀ γ ∈ B, comp γ ∈ S) →
      ∀ γ ∈ k₀ x₀ ::ₘ B, comp γ ∈ S := by
    intro B hB γ hγ
    rcases Multiset.mem_cons.1 hγ with rfl | h
    · exact hconst _
    · exact hB _ h
  have hrr : (Path.refl x₀).trans (Path.refl x₀) = Path.refl x₀ := Path.refl_trans_refl
  induction m with
  | rest hA => exact Cv.of (ConnMovie.rest _ (hk _ hA))
  | @birth B c x hx m ih =>
    have hB := movie_mem m
    have m0 : ConnMovie S (k₀ x₀ ::ₘ B) (ofPath ((Path.refl x₀).trans (Path.refl x₀)) ::ₘ B) 0 := by
      rw [hrr]; exact ConnMovie.rest _ (hk _ hB)
    have m1 := ConnMovie.split _ _ (hconst x₀) (hconst x₀) m0
    rw [Multiset.cons_swap] at m1
    have m2 := ConnMovie.deform (constPath (p x)) (fun s ↦ hconst _) m1
    rw [Multiset.cons_swap] at m2
    refine (ih.trans (Cv.of m2)).congr ?_
    rw [pants_const]
    convert annulus_const (p x) using 1
    abel
  | @death B c x m ih =>
    have hB := movie_mem m
    have m0 := ConnMovie.rest _ (hk _ hB)
    rw [Multiset.cons_swap] at m0
    have m0 : ConnMovie S (k₀ x₀ ::ₘ k₀ x ::ₘ B) (k₀ x ::ₘ k₀ x₀ ::ₘ B) 0 := by
      have := ConnMovie.rest _ (hk _ hB)
      rwa [Multiset.cons_swap (k₀ x₀) (k₀ x) B] at this ⊢
    have m1 := ConnMovie.deform (constPath (p x).symm) (fun s ↦ hconst _) m0
    have m2 := ConnMovie.merge _ _ (by rw [hrr]; exact hconst x₀) m1
    rw [hrr] at m2
    refine (ih.trans (Cv.of m2)).congr ?_
    rw [pants_const]
    convert annulus_const (p x).symm using 1
    abel
  | @deform B c α β P hP m ih =>
    have m1 := ConnMovie.rest (S := S) _ (hk _ (movie_mem m))
    have m2 : ConnMovie S (k₀ x₀ ::ₘ α ::ₘ B) (α ::ₘ k₀ x₀ ::ₘ B) 0 := by
      rw [Multiset.cons_swap α (k₀ x₀) B]; exact m1
    have m3 := ConnMovie.deform P hP m2
    rw [Multiset.cons_swap β (k₀ x₀) B, zero_add] at m3
    exact ih.trans (Cv.of m3)
  | @merge B c x a b hab m ih =>
    have m1 := ConnMovie.rest (S := S) _ (hk _ (movie_mem m))
    have m2 : ConnMovie S (k₀ x₀ ::ₘ ofPath a ::ₘ ofPath b ::ₘ B)
        (ofPath a ::ₘ ofPath b ::ₘ k₀ x₀ ::ₘ B) 0 := by
      rw [Multiset.cons_swap (ofPath b) (k₀ x₀) B, Multiset.cons_swap (ofPath a) (k₀ x₀)]
      exact m1
    have m3 := ConnMovie.merge a b hab m2
    rw [Multiset.cons_swap (ofPath (a.trans b)) (k₀ x₀) B, zero_add] at m3
    exact ih.trans (Cv.of m3)
  | @split B c x a b ha hb m ih =>
    have m1 := ConnMovie.rest (S := S) _ (hk _ (movie_mem m))
    have m2 : ConnMovie S (k₀ x₀ ::ₘ ofPath (a.trans b) ::ₘ B)
        (ofPath (a.trans b) ::ₘ k₀ x₀ ::ₘ B) 0 := by
      rw [Multiset.cons_swap (ofPath (a.trans b)) (k₀ x₀) B]; exact m1
    have m3 := ConnMovie.split a b ha hb m2
    rw [Multiset.cons_swap (ofPath b) (k₀ x₀) B, Multiset.cons_swap (ofPath a) (k₀ x₀),
      zero_sub] at m3
    rw [sub_eq_add_neg]
    exact ih.trans (Cv.of m3)

/-- Births, deaths and disconnected surfaces make no difference. -/
theorem source_eq_contracted (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S) {x₀ : Q}
    (p : ∀ x, Path x₀ x) : contractedMovieClasses S = sourceClasses S := by
  ext h
  constructor
  · rintro ⟨c, m, hc⟩
    obtain ⟨d, md, hd⟩ := conn_of_movie hconst p (by simp) m
    refine ⟨x₀, x₀, d, md, isClass_congr hc ?_⟩
    convert hd using 1
    abel
  · rintro ⟨x, y, c, m, hc⟩
    have m0 : Movie S 0 {k₀ x} (0 - diskChain x) :=
      Movie.birth x (hconst x) (Movie.rest 0 (by simp))
    have m1 := Movie.death y (movie_trans (conn_movie m) m0)
    refine ⟨_, m1, ?_⟩
    convert hc using 1
    abel

/-- Every finite family of loops of `S` can be obtained from a single loop of `S` by cutting. -/
theorem from_single (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) {x₀ : Q}
    (p : ∀ x, Path x₀ x) (hA : ∀ γ ∈ A, comp γ ∈ S) :
    ∃ (a : Path x₀ x₀) (u : (chains Q).X 2), ConnMovie S {ofPath a} (k₀ x₀ ::ₘ A) u := by
  induction A using Multiset.induction with
  | empty =>
    exact ⟨Path.refl x₀, 0, ConnMovie.rest _ fun γ h ↦ by
      obtain rfl := Multiset.mem_singleton.1 h
      exact hconst _⟩
  | cons δ A ih =>
    obtain ⟨a, u, m⟩ := ih fun γ h ↦ hA γ (Multiset.mem_cons_of_mem h)
    have ha : comp (ofPath a) ∈ S :=
      conn_src m _ (Multiset.mem_singleton_self _)
    have hδ : comp δ ∈ S := hA δ (Multiset.mem_cons_self _ _)
    let b := ((p (δ.1 0)).trans (lp δ)).trans (p (δ.1 0)).symm
    have hbδ : comp (ofPath b) = comp δ := comp_lasso p (lp δ)
    have hb : comp (ofPath b) ∈ S := by rw [hbδ]; exact hδ
    obtain ⟨P⟩ : Joined (ofPath b) δ := Quotient.exact hbδ
    have m0 : ConnMovie S {ofPath (a.trans b)} (ofPath (a.trans b) ::ₘ 0) 0 :=
      ConnMovie.rest _ fun γ h ↦ by
        obtain rfl := Multiset.mem_singleton.1 h
        exact hconc _ a b ha hb
    have m1 := ConnMovie.split a b ha hb m0
    rw [Multiset.cons_swap] at m1
    have m2 := ConnMovie.deform P (fun s ↦ by rw [comp_path]; exact hb) m1
    have m3 := conn_add (C := {δ}) (fun γ h ↦ by
      obtain rfl := Multiset.mem_singleton.1 h
      exact hδ) m
    have e2 : (δ ::ₘ ofPath a ::ₘ 0 : Multiset (FreeLoop Q)) = {ofPath a} + {δ} := by
      rw [add_comm]; rfl
    have e3 : k₀ x₀ ::ₘ A + {δ} = k₀ x₀ ::ₘ δ ::ₘ A := by
      rw [add_comm, Multiset.singleton_add, Multiset.cons_swap]
    rw [e2] at m2
    rw [e3] at m3
    exact ⟨a.trans b, _, conn_trans m3 m2⟩

/-- One loop returning to itself gives as much as a multiset of loops returning to itself. -/
theorem single_eq_closed (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) {x₀ : Q}
    (p : ∀ x, Path x₀ x) : singleLoopClasses S = closedMovieClasses S := by
  ext h
  constructor
  · rintro ⟨γ, c, m, hc⟩
    exact ⟨_, c, conn_movie m, hc⟩
  · rintro ⟨A, c, m, hc⟩
    have hA := movie_mem m
    obtain ⟨a, u, mu⟩ := from_single hconst hconc p hA
    obtain ⟨d, md, hd⟩ := (((Cv.of mu).trans (conn_of_movie hconst p hA m)).trans
      (conn_rev mu)).congr (c' := c) (by convert zero_mem (Bd Q) using 1; abel)
    exact ⟨_, d, md, isClass_congr hc hd⟩

theorem reversible_eq : reversiblePart S = Inv S := by
  ext s
  constructor
  · rintro ⟨γ, rfl, h⟩
    exact mem_inv.2 h
  · intro h
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep s
    exact ⟨γ, rfl, mem_inv.1 h⟩

theorem closed_mono {S' : Set (ZerothHomotopy (FreeLoop Q))} (h : S' ⊆ S) :
    closedMovieClasses S' ⊆ closedMovieClasses S := by
  rintro _ ⟨A, c, m, hc⟩
  exact ⟨A, c, movie_mono h m, hc⟩

/-- The source construction for `S` is the cyclic construction for the reversible part of `S`. -/
theorem source_eq_reversible (hconst : ∀ x : Q, comp (ofPath (Path.refl x)) ∈ S)
    (hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ S → comp (ofPath b) ∈ S →
      comp (ofPath (a.trans b)) ∈ S) {x₀ : Q}
    (p : ∀ x, Path x₀ x) : sourceClasses S = closedMovieClasses (reversiblePart S) := by
  rw [← source_eq_contracted hconst p, contracted_eq hconst hconc p, reversible_eq,
    closed_eq (inv_const hconst) (inv_conc hconc) p]
  exact (classifyKer_congr p generated_inv).symm

theorem reversible_all (hr : ∀ γ : FreeLoop Q, comp γ ∈ S → comp (rev γ) ∈ S) :
    reversiblePart S = S := by
  ext s
  constructor
  · rintro ⟨γ, rfl, h, -⟩
    exact h
  · intro h
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep s
    exact ⟨γ, rfl, h, hr γ h⟩

end Conn

end OMA.P

namespace OMA.P

/-! ### Contractible loops give the spherical classes -/

section Sphere

variable {Q : Type} [TopologicalSpace Q]

theorem trackF_trans_left {α β δ : FreeLoop Q} (P : Path α β) (R : Path β δ) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : trackF (P.trans R) (s / 2, t) = trackF P (s, t) := by
  have hm : s / 2 ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [trackF_apply _ hm ht, trackF_apply _ hs ht]
  have := Path.extend_trans_of_le_half P R (t := s / 2) (by linarith [hs.2])
  rw [show 2 * (s / 2) = s by ring, Path.extend_apply _ hm, Path.extend_apply _ hs] at this
  rw [this]

theorem trackF_trans_right {α β δ : FreeLoop Q} (P : Path α β) (R : Path β δ) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : trackF (P.trans R) ((1 + s) / 2, t) = trackF R (s, t) := by
  have hm : (1 + s) / 2 ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [trackF_apply _ hm ht, trackF_apply _ hs ht]
  have := Path.extend_trans_of_half_le P R (t := (1 + s) / 2) (by linarith [hs.1])
  rw [show 2 * ((1 + s) / 2) - 1 = s by ring, Path.extend_apply _ hm,
    Path.extend_apply _ hs] at this
  rw [this]

theorem annulus_trans {α β δ : FreeLoop Q} (P : Path α β) (R : Path β δ) :
    annulusChain (P.trans R) - (annulusChain P + annulusChain R) ∈ Bd Q := by
  let q : (chains Q).X 2 →+ ((chains Q).X 2 ⧸ Bd Q) := QuotientAddGroup.mk' (Bd Q)
  have hB : ∀ c, q (((chains Q).d 3 2).hom c) = 0 := fun c ↦
    (QuotientAddGroup.eq_zero_iff _).2 (Bd_d c)
  refine (QuotientAddGroup.eq_zero_iff _).1 ?_
  show q _ = 0
  rw [annulus_sq P (trackF P) (fun s t ↦ trackF_apply P s.2 t.2),
    annulus_sq R (trackF R) (fun s t ↦ trackF_apply R s.2 t.2),
    annulus_sq (P.trans R) (trackF (P.trans R)) (fun s t ↦ trackF_apply _ s.2 t.2)]
  unfold sq
  have e1 : tri (trackF P) (0, 0) (0, 1) (1, 1) =
      tri (trackF (P.trans R)) (0, 0) (0, 1) (1 / 2, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [← trackF_trans_left P R ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    congr 2; ring
  have e2 : tri (trackF P) (0, 0) (1, 0) (1, 1) =
      tri (trackF (P.trans R)) (0, 0) (1 / 2, 0) (1 / 2, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [← trackF_trans_left P R ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    congr 2; ring
  have e3 : tri (trackF R) (0, 0) (0, 1) (1, 1) =
      tri (trackF (P.trans R)) (1 / 2, 0) (1 / 2, 1) (1, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [← trackF_trans_right P R ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    congr 2; linarith
  have e4 : tri (trackF R) (0, 0) (1, 0) (1, 1) =
      tri (trackF (P.trans R)) (1 / 2, 0) (1, 0) (1, 1) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [← trackF_trans_right P R ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    congr 2; linarith
  have e5 : tri (trackF (P.trans R)) (0, 1) (1 / 2, 1) (1, 1) =
      tri (trackF (P.trans R)) (0, 0) (1 / 2, 0) (1, 0) := by
    refine tri_congr fun x y z hx hy hz h ↦ ?_
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero]
    rw [trackF_ends _ ⟨by linarith, by linarith⟩, h]
  have e5 := congrArg q e5
  rw [tri_kap q hB, tri_kap q hB] at e5
  rw [e1, e2, e3, e4]
  simp only [map_add, map_sub, tri_kap q hB]
  have e5 := sub_eq_zero.2 e5
  rw [← neg_eq_zero, ← e5]
  abel

/-- The chain of a sphere, given by its parallels. -/
noncomputable def sph {x y : Q} (P : Path (k₀ x) (k₀ y)) : (chains Q).X 2 :=
  annulusChain P - diskChain x + diskChain y

/-- Chains of spheres, up to boundaries, form a subgroup. -/
noncomputable def SphG {x₀ : Q} (p : ∀ x, Path x₀ x) : AddSubgroup ((chains Q).X 2) where
  carrier := {c | ∃ (x y : Q) (P : Path (k₀ x) (k₀ y)), c - sph P ∈ Bd Q}
  zero_mem' := by
    refine ⟨x₀, x₀, constPath (Path.refl x₀), ?_⟩
    convert (Bd Q).neg_mem (annulus_const (Path.refl x₀)) using 1
    unfold sph
    abel
  add_mem' := by
    rintro c c' ⟨x, y, P, h⟩ ⟨x', y', P', h'⟩
    let e : Path y x' := (p y).symm.trans (p x')
    refine ⟨x, y', (P.trans (constPath e)).trans P', ?_⟩
    have h1 := annulus_trans (P.trans (constPath e)) P'
    have h2 := annulus_trans P (constPath e)
    have h3 := annulus_const e
    convert sub_mem (add_mem h h') (add_mem (add_mem h1 h2) h3) using 1
    unfold sph
    abel
  neg_mem' := by
    rintro c ⟨x, y, P, h⟩
    refine ⟨y, x, P.symm, ?_⟩
    convert (Bd Q).neg_mem (add_mem h (annulus_symm P)) using 1
    unfold sph
    abel

section Pot

variable {x₀ : Q} (p : ∀ x, Path x₀ x)

theorem Bd_le {c : (chains Q).X 2} (h : c ∈ Bd Q) : c ∈ SphG p := by
  obtain ⟨x, y, P, h0⟩ := (SphG p).zero_mem
  refine ⟨x, y, P, ?_⟩
  convert add_mem h h0 using 1
  abel

noncomputable def rq : (chains Q).X 2 →+ ((chains Q).X 2 ⧸ SphG p) :=
  QuotientAddGroup.mk' (SphG p)

theorem rq_zero {c : (chains Q).X 2} : rq p c = 0 ↔ c ∈ SphG p := QuotientAddGroup.eq_zero_iff _

theorem rq_eq {c c' : (chains Q).X 2} (h : c - c' ∈ SphG p) : rq p c = rq p c' := by
  rw [← sub_eq_zero, ← map_sub]
  exact (rq_zero p).2 h

open Classical in
/-- The chain of a disc bounding a contractible loop, well defined up to spheres. -/
noncomputable def disc (γ : FreeLoop Q) : (chains Q).X 2 ⧸ SphG p :=
  if h : ∃ x, Nonempty (Path γ (k₀ x)) then
    rq p (annulusChain h.choose_spec.some + diskChain h.choose) else 0

theorem disc_eq {γ : FreeLoop Q} {x : Q} (P : Path γ (k₀ x)) :
    disc p γ = rq p (annulusChain P + diskChain x) := by
  have h : ∃ x, Nonempty (Path γ (k₀ x)) := ⟨x, ⟨P⟩⟩
  unfold disc
  rw [dif_pos h]
  generalize h.choose_spec.some = P'
  refine rq_eq p ⟨_, _, P.symm.trans P', ?_⟩
  convert sub_mem (Bd Q).zero_mem (add_mem (annulus_trans P.symm P') (annulus_symm P)) using 1
  unfold sph
  abel

open Classical in
noncomputable def discL : (chains Q).X 1 →ₗ[ℤ] ((chains Q).X 2 ⧸ SphG p) :=
  lift fun ε ↦ if h : ∃ γ, eps γ = ε then disc p h.choose else 0

theorem discL_eps (γ : FreeLoop Q) : discL p (simplexChain (eps γ)) = disc p γ := by
  have h : ∃ γ', eps γ' = eps γ := ⟨γ, rfl⟩
  unfold discL
  rw [lift_simplex, dif_pos h, eps_inj h.choose_spec]

/-- The difference between a chain and the discs bounding its boundary. -/
noncomputable def qd : (chains Q).X 2 →+ ((chains Q).X 2 ⧸ SphG p) :=
  rq p - (discL p).toAddMonoidHom.comp ((chains Q).d 2 1).hom.toAddMonoidHom

theorem qd_apply (c : (chains Q).X 2) :
    qd p c = rq p c - discL p (((chains Q).d 2 1).hom c) := rfl

theorem contractible_path {γ : FreeLoop Q} (h : comp γ ∈ contractibleLoops Q) :
    ∃ x, Nonempty (Path γ (k₀ x)) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, (Quotient.exact hx : Joined γ (k₀ x))⟩

theorem qd_good : Good (contractibleLoops Q) (qd p) where
  hB c := by
    rw [qd_apply, d_d, map_zero, sub_zero]
    exact (rq_zero p).2 (Bd_le p (Bd_d c))
  disk x := by
    rw [qd_apply, d_disk, discL_eps, disc_eq p (constPath (Path.refl x)), sub_eq_zero]
    refine rq_eq p (Bd_le p ?_)
    convert (Bd Q).neg_mem (annulus_const (Path.refl x)) using 1
    abel
  ann {α β} P hP := by
    have h1 := hP 1
    rw [P.target] at h1
    obtain ⟨x, ⟨R⟩⟩ := contractible_path h1
    rw [qd_apply, d_annulus, map_sub, discL_eps, discL_eps, disc_eq p R, disc_eq p (P.trans R),
      ← map_sub, ← map_sub]
    refine (rq_zero p).2 (Bd_le p ?_)
    convert (Bd Q).neg_mem (annulus_trans P R) using 1
    abel
  const x := ⟨x, rfl⟩

include p in
theorem contractible_image : contractibleLoops Q =
    imageOf (⊥ : Subgroup (FundamentalGroup Q x₀)) := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    exact image_const ⊥ p x
  · rintro ⟨a, ha, rfl⟩
    refine ⟨x₀, comp_hom (cl_eq.1 ?_)⟩
    exact Subgroup.mem_bot.1 ha

include p in
theorem contractible_hom {x : Q} {a : Path x x} (h : comp (ofPath a) ∈ contractibleLoops Q) :
    a.Homotopic (Path.refl x) := by
  rw [contractible_image p, image_free ⊥ p, Subgroup.mem_bot] at h
  exact loopClass_inj p (h.trans (loopClass_refl p x).symm)

theorem Good.W_zero {A : Type} [AddCommGroup A] {S : Set (ZerothHomotopy (FreeLoop Q))}
    {q : (chains Q).X 2 →+ A} (G : Good S q) {x : Q} {a b : Path x x} (h : a.Homotopic b)
    (ha : a.Homotopic (Path.refl x)) : W q a b = 0 := by
  obtain ⟨H⟩ := h
  rw [← G.sqW H, G.sq_zero H ha]

theorem qd_pants {x : Q} (a b : Path x x) (ha : comp (ofPath a) ∈ contractibleLoops Q)
    (hb : comp (ofPath b) ∈ contractibleLoops Q) : qd p (pantsChain a b) = 0 := by
  have G := qd_good p
  have ha := contractible_hom p ha
  have hb := contractible_hom p hb
  have r : (Path.refl x).Homotopic (Path.refl x) := Path.Homotopic.refl _
  have rr : ((Path.refl x).trans (Path.refl x)).Homotopic (Path.refl x) :=
    Path.Homotopic.refl_trans _
  have h1 := G.K_right ha b
  have h2 := G.K_left (Path.refl x) hb
  rw [G.W_zero (ha.hcomp (Path.Homotopic.refl b)) ((ha.hcomp hb).trans rr), G.W_zero ha ha] at h1
  rw [G.W_zero (r.hcomp hb) ((r.hcomp hb).trans rr), G.W_zero hb hb] at h2
  have h3 : qd p (pk (Path.refl x) (Path.refl x)) = 0 := by
    have := G.disk x
    rw [← pants_const] at this
    exact this
  rw [add_zero, zero_add] at h1 h2
  exact h1.trans (h2.trans h3)

end Pot

/-! ### Spheres as maps from the round sphere -/

theorem latLong0 (z : I × I) :
    (latLong z).1 0 = Real.sin (Real.pi * z.1) * Real.cos (2 * Real.pi * z.2) := rfl
theorem latLong1 (z : I × I) :
    (latLong z).1 1 = Real.sin (Real.pi * z.1) * Real.sin (2 * Real.pi * z.2) := rfl
theorem latLong2 (z : I × I) : (latLong z).1 2 = Real.cos (Real.pi * z.1) := rfl

theorem latLong_surj : Function.Surjective latLong := by
  intro v
  have hv : v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 v.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hpi := Real.pi_pos
  have h2 : -1 ≤ v.1 2 := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  have h2' : v.1 2 ≤ 1 := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  let z : ℂ := ⟨v.1 0, v.1 1⟩
  let s : I := ⟨Real.arccos (v.1 2) / Real.pi, div_nonneg (Real.arccos_nonneg _) hpi.le,
    (div_le_one hpi).2 (Real.arccos_le_pi _)⟩
  let t : I := ⟨Int.fract (z.arg / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hs : Real.pi * (s : ℝ) = Real.arccos (v.1 2) := by
    show Real.pi * (Real.arccos (v.1 2) / Real.pi) = _
    field_simp
  have ht : 2 * Real.pi * (t : ℝ) = z.arg - (⌊z.arg / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    show 2 * Real.pi * (Int.fract (z.arg / (2 * Real.pi))) = _
    unfold Int.fract
    field_simp
  have hz : Real.sin (Real.pi * (s : ℝ)) = ‖z‖ := by
    rw [hs, Real.sin_arccos, Complex.norm_def, Complex.normSq_apply]
    congr 1
    show _ = v.1 0 * v.1 0 + v.1 1 * v.1 1
    linarith
  refine ⟨(s, t), Subtype.ext ?_⟩
  ext i
  fin_cases i
  · refine (latLong0 (s, t)).trans ?_
    show Real.sin (Real.pi * (s : ℝ)) * Real.cos (2 * Real.pi * (t : ℝ)) = v.1 0
    rw [hz, ht, Real.cos_sub_int_mul_two_pi, Complex.norm_mul_cos_arg]
  · refine (latLong1 (s, t)).trans ?_
    show Real.sin (Real.pi * (s : ℝ)) * Real.sin (2 * Real.pi * (t : ℝ)) = v.1 1
    rw [hz, ht, Real.sin_sub_int_mul_two_pi, Complex.norm_mul_sin_arg]
  · refine (latLong2 (s, t)).trans ?_
    show Real.cos (Real.pi * (s : ℝ)) = v.1 2
    rw [hs, Real.cos_arccos h2 h2']

theorem latLong_fib {x y : Q} (P : Path (k₀ x) (k₀ y)) {z z' : I × I}
    (h : latLong z = latLong z') : (P z.1).1 z.2 = (P z'.1).1 z'.2 := by
  obtain ⟨s, t⟩ := z
  obtain ⟨s', t'⟩ := z'
  have hpi := Real.pi_pos
  have h0 : Real.sin (Real.pi * s) * Real.cos (2 * Real.pi * t) =
      Real.sin (Real.pi * s') * Real.cos (2 * Real.pi * t') := congrArg (fun v ↦ v.1 0) h
  have h1 : Real.sin (Real.pi * s) * Real.sin (2 * Real.pi * t) =
      Real.sin (Real.pi * s') * Real.sin (2 * Real.pi * t') := congrArg (fun v ↦ v.1 1) h
  have h2 : Real.cos (Real.pi * s) = Real.cos (Real.pi * s') := congrArg (fun v ↦ v.1 2) h
  have hm : ∀ s : I, Real.pi * (s : ℝ) ∈ Set.Icc 0 Real.pi := fun s ↦
    ⟨mul_nonneg hpi.le s.2.1, by nlinarith [s.2.2]⟩
  have hss : s = s' := Subtype.ext (mul_left_cancel₀ hpi.ne' (Real.injOn_cos (hm s) (hm s') h2))
  subst hss
  show (P s).1 t = (P s).1 t'
  by_cases hs0 : s = 0
  · subst hs0
    rw [P.source]; rfl
  by_cases hs1 : s = 1
  · subst hs1
    rw [P.target]; rfl
  have hs0' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun e ↦ hs0 (Subtype.ext e.symm)
  have hs1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun e ↦ hs1 (Subtype.ext e)
  have hsin : Real.sin (Real.pi * s) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hs0') (by nlinarith)).ne'
  have h0 := mul_left_cancel₀ hsin h0
  have h1 := mul_left_cancel₀ hsin h1
  have hc : Real.cos (2 * Real.pi * t - 2 * Real.pi * t') = 1 := by
    rw [Real.cos_sub, h0, h1]
    linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * t')
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
  have hn : (t : ℝ) - t' = n := by
    have : 2 * Real.pi * ((t : ℝ) - t') = 2 * Real.pi * n := by linarith
    exact mul_left_cancel₀ (by positivity) this
  have a0 := t.2.1
  have a1 := t.2.2
  have b0 := t'.2.1
  have b1 := t'.2.2
  have hn1 : (n : ℝ) ≤ 1 := by linarith
  have hn2 : (-1 : ℝ) ≤ n := by linarith
  have hn1 : n ≤ 1 := by exact_mod_cast hn1
  have hn2 : -1 ≤ n := by exact_mod_cast hn2
  have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · have e1 : t = 0 := Subtype.ext (by push_cast at hn; show (t : ℝ) = 0; linarith)
    have e2 : t' = 1 := Subtype.ext (by push_cast at hn; show (t' : ℝ) = 1; linarith)
    rw [e1, e2]; exact (P s).2
  · have e1 : t = t' := Subtype.ext (by push_cast at hn; linarith)
    rw [e1]
  · have e1 : t = 1 := Subtype.ext (by push_cast at hn; show (t : ℝ) = 1; linarith)
    have e2 : t' = 0 := Subtype.ext (by push_cast at hn; show (t' : ℝ) = 0; linarith)
    rw [e1, e2]; exact (P s).2.symm

/-- A path in the free loop space between constant loops is a map from the round sphere. -/
theorem sphere_of_path {x y : Q} (P : Path (k₀ x) (k₀ y)) :
    ∃ f : C(S2, Q), sphereChain f = sph P := by
  have hq : Topology.IsQuotientMap latLong :=
    latLong.continuous.isClosedMap.isQuotientMap latLong.continuous latLong_surj
  let F : C(I × I, Q) := ⟨fun z ↦ (P z.1).1 z.2,
    ((continuous_subtype_val.comp P.continuous).comp continuous_fst).eval continuous_snd⟩
  let f : C(S2, Q) := hq.lift F fun z z' h ↦ latLong_fib P h
  have hf : ∀ z, f (latLong z) = (P z.1).1 z.2 := fun z ↦
    DFunLike.congr_fun (hq.lift_comp F fun z z' h ↦ latLong_fib P h) z
  refine ⟨f, ?_⟩
  have h0 : f (latLong (0, 0)) = x := by
    rw [hf]; show (P 0).1 0 = x; rw [P.source]; rfl
  have h1 : f (latLong (1, 0)) = y := by
    rw [hf]; show (P 1).1 0 = y; rw [P.target]; rfl
  have h2 : annulusChain (parallels f) = annulusChain P := by
    rw [annulus_sq P (trackF P) (fun s t ↦ trackF_apply P s.2 t.2)]
    refine annulus_sq _ _ fun s t ↦ ?_
    exact (trackF_apply P s.2 t.2).trans (hf (s, t)).symm
  unfold sphereChain sph
  rw [h2, h0, h1]

theorem spherical_sub_source : sphericalClasses Q ⊆ sourceClasses (contractibleLoops Q) := by
  rintro h ⟨f, hf⟩
  have hc : ∀ s, comp (parallels f s) ∈ contractibleLoops Q := fun s ↦ by
    rw [comp_path]; exact ⟨_, rfl⟩
  have m := ConnMovie.deform (S := contractibleLoops Q) (B := 0) (parallels f) hc
    (ConnMovie.rest _ fun γ h ↦ by
      obtain rfl := Multiset.mem_singleton.1 h
      exact ⟨_, rfl⟩)
  refine ⟨_, _, _, m, ?_⟩
  rw [zero_add]
  exact hf

theorem ker_sub_spherical {x₀ : Q} (p : ∀ x, Path x₀ x) :
    classifyKer p (generated (contractibleLoops Q) x₀) ⊆ sphericalClasses Q := by
  rintro h ⟨c, hc, w, hw, hw0⟩
  have hr : (classify p (generated (contractibleLoops Q) x₀)).hom c ∈
      Rg (FundamentalGroup Q x₀ ⧸ generated (contractibleLoops Q) x₀) := by
    rw [← hw]
    exact (groupHomology.H2π_eq_zero_iff _).1 hw0
  have hconc : ∀ (x : Q) (a b : Path x x), comp (ofPath a) ∈ contractibleLoops Q →
      comp (ofPath b) ∈ contractibleLoops Q → comp (ofPath (a.trans b)) ∈ contractibleLoops Q := by
    rw [contractible_image p]
    exact image_conc ⊥ p
  have h0 := (qd_good p).complete hconc (fun x a b ↦ qd_pants p a b) p c (isClass_cycle hc) hr
  rw [qd_apply, isClass_cycle hc, map_zero, sub_zero, rq_zero] at h0
  obtain ⟨x, y, P, hP⟩ := h0
  obtain ⟨f, hf⟩ := sphere_of_path P
  exact ⟨f, isClass_congr hc (by rw [hf]; exact hP)⟩

end Sphere

end OMA.P

namespace OMA.P

/-! ### The torus: the two conventions differ -/

section Winding

theorem cov_exp : IsCoveringMap (Circle.exp : ℝ → Circle) :=
  Circle.isAddQuotientCoveringMap_exp.isCoveringMap

theorem exp_start {x y : Circle} (a : Path x y) :
    a.toContinuousMap 0 = Circle.exp (Complex.arg x) :=
  a.source.trans (Circle.exp_arg x).symm

/-- The change of angle along a path in the circle. -/
noncomputable def wd {x y : Circle} (a : Path x y) : ℝ :=
  cov_exp.liftPath a.toContinuousMap (Complex.arg x) (exp_start a) 1 - Complex.arg x

theorem wd_eq {x y : Circle} (a : Path x y) (Γ : C(I, ℝ)) (h : ∀ t, Circle.exp (Γ t) = a t) :
    wd a = Γ 1 - Γ 0 := by
  let Γ' : C(I, ℝ) := ⟨fun t ↦ Γ t + (Complex.arg x - Γ 0), by fun_prop⟩
  have h1 : Circle.exp (Complex.arg x - Γ 0) = 1 := by
    rw [Circle.exp_sub, Circle.exp_arg, h 0, a.source, div_self']
  have h2 : Γ' = cov_exp.liftPath a.toContinuousMap (Complex.arg x) (exp_start a) := by
    refine (cov_exp.eq_liftPath_iff' _).2 ⟨funext fun t ↦ ?_, ?_⟩
    · show Circle.exp (Γ t + (Complex.arg x - Γ 0)) = a t
      rw [Circle.exp_add, h1, mul_one, h]
    · show Γ 0 + (Complex.arg x - Γ 0) = _
      ring
  unfold wd
  rw [← h2]
  show Γ 1 + (Complex.arg x - Γ 0) - Complex.arg x = _
  ring

theorem exists_lift {x y : Circle} (a : Path x y) (e : ℝ) (he : Circle.exp e = x) :
    ∃ (e' : ℝ) (Γ : Path e e'), ∀ t, Circle.exp (Γ t) = a t := by
  have h0 : a.toContinuousMap 0 = Circle.exp e := a.source.trans he.symm
  refine ⟨_, ⟨cov_exp.liftPath a.toContinuousMap e h0, cov_exp.liftPath_zero _ _ _, rfl⟩,
    fun t ↦ ?_⟩
  exact congrFun (cov_exp.liftPath_lifts a.toContinuousMap e h0) t

theorem wd_congr {x y x' y' : Circle} (a : Path x y) (b : Path x' y') (h : ∀ t, a t = b t) :
    wd a = wd b := by
  obtain ⟨e', Γ, hΓ⟩ := exists_lift a _ (Circle.exp_arg x)
  rw [wd_eq a Γ.toContinuousMap hΓ, wd_eq b Γ.toContinuousMap fun t ↦ (hΓ t).trans (h t)]

theorem wd_trans {x y z : Circle} (a : Path x y) (b : Path y z) :
    wd (a.trans b) = wd a + wd b := by
  obtain ⟨e', Γ, hΓ⟩ := exists_lift a _ (Circle.exp_arg x)
  have he : Circle.exp e' = y := by
    have := hΓ 1
    rwa [Γ.target, a.target] at this
  obtain ⟨e'', Γ', hΓ'⟩ := exists_lift b e' he
  rw [wd_eq a Γ.toContinuousMap hΓ, wd_eq b Γ'.toContinuousMap hΓ',
    wd_eq (a.trans b) (Γ.trans Γ').toContinuousMap fun t ↦ by
      show Circle.exp ((Γ.trans Γ') t) = (a.trans b) t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hΓ _
      · exact hΓ' _]
  show (Γ.trans Γ') 1 - (Γ.trans Γ') 0 = Γ 1 - Γ 0 + (Γ' 1 - Γ' 0)
  simp only [Path.source, Path.target]
  ring

theorem wd_symm {x y : Circle} (a : Path x y) : wd a.symm = -wd a := by
  obtain ⟨e', Γ, hΓ⟩ := exists_lift a _ (Circle.exp_arg x)
  rw [wd_eq a Γ.toContinuousMap hΓ, wd_eq a.symm Γ.symm.toContinuousMap fun t ↦ hΓ _]
  show Γ.symm 1 - Γ.symm 0 = -(Γ 1 - Γ 0)
  simp only [Path.source, Path.target]
  ring

theorem wd_hom {x y : Circle} {a b : Path x y} (h : a.Homotopic b) : wd a = wd b := by
  unfold wd
  rw [cov_exp.liftPath_apply_one_eq_of_homotopicRel (γ₀ := a.toContinuousMap)
    (γ₁ := b.toContinuousMap) h _ (exp_start a) (exp_start b)]

theorem wd_const {x : Circle} (a : Path x x) (h : ∀ t, a t = x) : wd a = 0 := by
  rw [wd_eq a (ContinuousMap.const _ (Complex.arg x)) fun t ↦ (Circle.exp_arg x).trans (h t).symm]
  exact sub_self _

theorem wd_turn {x y : Circle} (a : Path x y) (h : ∀ t : I, a t = Circle.exp (2 * Real.pi * t)) :
    wd a = 2 * Real.pi := by
  rw [wd_eq a ⟨fun t : I ↦ 2 * Real.pi * t, by fun_prop⟩ fun t ↦ (h t).symm]
  simp

end Winding

section Torus

abbrev T2 : Type := Circle × Circle

noncomputable def w1 {x y : T2} (a : Path x y) : ℝ := wd (a.map continuous_fst)
noncomputable def w2 {x y : T2} (a : Path x y) : ℝ := wd (a.map continuous_snd)

theorem w1_trans {x y z : T2} (a : Path x y) (b : Path y z) : w1 (a.trans b) = w1 a + w1 b := by
  unfold w1; rw [Path.map_trans, wd_trans]
theorem w2_trans {x y z : T2} (a : Path x y) (b : Path y z) : w2 (a.trans b) = w2 a + w2 b := by
  unfold w2; rw [Path.map_trans, wd_trans]
theorem w1_symm {x y : T2} (a : Path x y) : w1 a.symm = -w1 a := by
  unfold w1; rw [← wd_symm]; rfl
theorem w2_symm {x y : T2} (a : Path x y) : w2 a.symm = -w2 a := by
  unfold w2; rw [← wd_symm]; rfl
theorem w1_hom {x y : T2} {a b : Path x y} (h : a.Homotopic b) : w1 a = w1 b :=
  wd_hom (h.map ⟨Prod.fst, continuous_fst⟩)
theorem w2_hom {x y : T2} {a b : Path x y} (h : a.Homotopic b) : w2 a = w2 b :=
  wd_hom (h.map ⟨Prod.snd, continuous_snd⟩)
theorem w1_congr {x y x' y' : T2} (a : Path x y) (b : Path x' y') (h : ∀ t, a t = b t) :
    w1 a = w1 b := wd_congr _ _ fun t ↦ congrArg Prod.fst (h t)
theorem w2_congr {x y x' y' : T2} (a : Path x y) (b : Path x' y') (h : ∀ t, a t = b t) :
    w2 a = w2 b := wd_congr _ _ fun t ↦ congrArg Prod.snd (h t)

theorem w1_free {γ γ' : FreeLoop T2} (h : comp γ = comp γ') : w1 (lp γ) = w1 (lp γ') := by
  obtain ⟨P⟩ : Joined γ γ' := Quotient.exact h
  have h1 := w1_hom (track_hom1 P)
  have h2 := w1_hom (track_hom2 P)
  rw [w1_trans] at h1 h2
  linarith

theorem w2_free {γ γ' : FreeLoop T2} (h : comp γ = comp γ') : w2 (lp γ) = w2 (lp γ') := by
  obtain ⟨P⟩ : Joined γ γ' := Quotient.exact h
  have h1 := w2_hom (track_hom1 P)
  have h2 := w2_hom (track_hom2 P)
  rw [w2_trans] at h1 h2
  linarith

/-- The loops of the torus which turn a non-negative number of times around the first factor and
do not turn around the second factor. -/
def ST : Set (ZerothHomotopy (FreeLoop T2)) :=
  {s | ∃ γ, s = comp γ ∧ 0 ≤ w1 (lp γ) ∧ w2 (lp γ) = 0}

theorem mem_ST {γ : FreeLoop T2} : comp γ ∈ ST ↔ 0 ≤ w1 (lp γ) ∧ w2 (lp γ) = 0 := by
  constructor
  · rintro ⟨γ', h, h1, h2⟩
    rw [w1_free h, w2_free h]
    exact ⟨h1, h2⟩
  · exact fun h ↦ ⟨γ, rfl, h⟩

theorem mem_ST_path {x : T2} {a : Path x x} : comp (ofPath a) ∈ ST ↔ 0 ≤ w1 a ∧ w2 a = 0 := by
  rw [mem_ST, w1_congr (lp (ofPath a)) a fun t ↦ rfl, w2_congr (lp (ofPath a)) a fun t ↦ rfl]

theorem ST_adm : Admissible ST := by
  constructor
  · intro x
    refine mem_ST_path.2 ⟨(wd_const _ fun _ ↦ rfl).ge, wd_const _ fun _ ↦ rfl⟩
  · intro x a b ha hb
    rw [mem_ST_path] at *
    rw [w1_trans, w2_trans]
    exact ⟨add_nonneg ha.1 hb.1, by rw [ha.2, hb.2, add_zero]⟩

/-- The loop around the first factor, at height `s`. -/
noncomputable def circ (s : ℝ) : FreeLoop T2 :=
  ⟨⟨fun t ↦ (Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * s)), by fun_prop⟩, by simp⟩

/-- The loop of loops which sweeps out the torus. -/
noncomputable def sweep : Path (circ 0) (circ 0) where
  toFun s := circ s
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    show Continuous fun z : I × I ↦
      ((Circle.exp (2 * Real.pi * z.2), Circle.exp (2 * Real.pi * z.1)) : T2)
    fun_prop
  source' := rfl
  target' := by
    refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    show ((Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * (1 : ℝ))) : T2) =
      (Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * 0))
    simp

theorem w1_circ : w1 (lp (circ 0)) = 2 * Real.pi := wd_turn _ fun t ↦ rfl
theorem w2_circ : w2 (lp (circ 0)) = 0 := wd_const _ fun _ ↦ rfl
theorem w1_sweep : w1 (track sweep) = 0 := wd_const _ fun t ↦ by
  show Circle.exp (2 * Real.pi * ((0 : I) : ℝ)) = _
  rfl
theorem w2_sweep : w2 (track sweep) = 2 * Real.pi := wd_turn _ fun t ↦ rfl

variable {Q : Type} [TopologicalSpace Q]

theorem exists_class {c : (chains Q).X 2} (hc : ((chains Q).d 2 1).hom c = 0) :
    ∃ h, IsClassOf c h := by
  have e : (ComplexShape.down ℕ).next 2 = 1 := by simp
  exact ⟨_, (chains Q).cyclesMk c 1 e hc, (chains Q).i_cyclesMk c 1 e hc, rfl⟩

/-- An additive function on chains which kills boundaries only depends on the homology class. -/
theorem class_eval {c c' : (chains Q).X 2} {h : H₂ Q} (hc : IsClassOf c h) (hc' : IsClassOf c' h)
    {M : ModuleCat.{0} ℤ} (f : (chains Q).X 2 ⟶ M) (hf : (chains Q).d 3 2 ≫ f = 0) :
    f.hom c = f.hom c' := by
  have e : (ComplexShape.down ℕ).prev 2 = 3 := by simp
  have hk : (chains Q).toCycles 3 2 ≫ ((chains Q).iCycles 2 ≫ f) = 0 := by
    rw [← Category.assoc, (chains Q).toCycles_i, hf]
  let g := ((chains Q).homologyIsCokernel 3 2 e).desc (CokernelCofork.ofπ _ hk)
  have hg : (chains Q).homologyπ 2 ≫ g = (chains Q).iCycles 2 ≫ f :=
    ((chains Q).homologyIsCokernel 3 2 e).fac (CokernelCofork.ofπ _ hk) WalkingParallelPair.one
  obtain ⟨z, rfl, hz⟩ := hc
  obtain ⟨z', rfl, hz'⟩ := hc'
  have h1 : ∀ z, f.hom (((chains Q).iCycles 2).hom z) =
      g.hom (((chains Q).homologyπ 2).hom z) := fun z ↦
    (congrArg (fun f ↦ f.hom z) hg).symm
  rw [h1, h1, hz, hz']

section Detect

variable {x₀ : T2} (p : ∀ x, Path x₀ x)

/-- The two winding numbers as homomorphisms on the fundamental group. -/
noncomputable def φ1 : FundamentalGroup T2 x₀ →* Multiplicative ℝ :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (w1 (rep g))) fun g h ↦ by
    rw [← ofAdd_add, ← w1_hom (rep_mul g h), w1_trans, add_comm]

noncomputable def φ2 : FundamentalGroup T2 x₀ →* Multiplicative ℝ :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (w2 (rep g))) fun g h ↦ by
    rw [← ofAdd_add, ← w2_hom (rep_mul g h), w2_trans, add_comm]

theorem φ1_cl (a : Path x₀ x₀) : φ1 (cl a) = Multiplicative.ofAdd (w1 a) :=
  congrArg Multiplicative.ofAdd (w1_hom (cl_eq.1 (cl_rep (cl a))))
theorem φ2_cl (a : Path x₀ x₀) : φ2 (cl a) = Multiplicative.ofAdd (w2 a) :=
  congrArg Multiplicative.ofAdd (w2_hom (cl_eq.1 (cl_rep (cl a))))

theorem φ1_loop {x : T2} (e : Path x x) :
    φ1 (loopClass p e) = Multiplicative.ofAdd (w1 e) := by
  refine (φ1_cl _).trans (congrArg Multiplicative.ofAdd ?_)
  rw [w1_trans, w1_trans, w1_symm]; ring
theorem φ2_loop {x : T2} (e : Path x x) :
    φ2 (loopClass p e) = Multiplicative.ofAdd (w2 e) := by
  refine (φ2_cl _).trans (congrArg Multiplicative.ofAdd ?_)
  rw [w2_trans, w2_trans, w2_symm]; ring

theorem inv_le1 : invertible ST x₀ ≤ (φ1 (x₀ := x₀)).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro g ⟨a, h, h', rfl⟩
  rw [mem_ST_path] at h h'
  rw [w1_symm] at h'
  refine MonoidHom.mem_ker.2 ((φ1_cl a).trans ?_)
  rw [show w1 a = 0 by linarith [h.1, h'.1]]; rfl

theorem inv_le2 : invertible ST x₀ ≤ (φ2 (x₀ := x₀)).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro g ⟨a, h, h', rfl⟩
  rw [mem_ST_path] at h
  refine MonoidHom.mem_ker.2 ((φ2_cl a).trans ?_)
  rw [h.2]; rfl

variable (x₀) in
abbrev Γq : Type := FundamentalGroup T2 x₀ ⧸ invertible ST x₀

noncomputable def ψ1 : Γq x₀ →* Multiplicative ℝ := QuotientGroup.lift _ φ1 inv_le1
noncomputable def ψ2 : Γq x₀ →* Multiplicative ℝ := QuotientGroup.lift _ φ2 inv_le2

/-- The product of the two winding numbers, a `2`-cocycle. -/
noncomputable def cup : (Γq x₀ × Γq x₀ →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom fun z ↦ zmultiplesHom ℝ ((ψ2 z.1).toAdd * (ψ1 z.2).toAdd)

theorem cup_single (g h : Γq x₀) :
    cup (Finsupp.single (g, h) 1) = (ψ2 g).toAdd * (ψ1 h).toAdd := by
  simp [cup]

theorem cup_Rg {c : Γq x₀ × Γq x₀ →₀ ℤ} (hc : c ∈ Rg (Γq x₀)) : cup c = 0 := by
  obtain ⟨w, rfl⟩ := hc
  let D : (Γq x₀ × Γq x₀ × Γq x₀ →₀ ℤ) →+ ℝ :=
    cup.comp (groupHomology.d₃₂ (Rep.trivial ℤ (Γq x₀) ℤ)).hom.toAddMonoidHom
  have hD : D = 0 := by
    refine Finsupp.addHom_ext fun g n ↦ ?_
    obtain ⟨g, h, l⟩ := g
    have e : (Finsupp.single (g, h, l) n : _ →₀ ℤ) = n • Finsupp.single (g, h, l) 1 := by simp
    rw [e, map_zsmul]
    have : D (Finsupp.single (g, h, l) 1) = 0 := by
      show cup _ = 0
      refine (congrArg cup (groupHomology.d₃₂_single (A := Rep.trivial ℤ (Γq x₀) ℤ)
        (g, h, l) (1 : ℤ))).trans ?_
      have e2 : cup (Finsupp.single (h, l) 1 - Finsupp.single (g * h, l) 1 +
          Finsupp.single (g, h * l) 1 - Finsupp.single (g, h) 1) = 0 := by
        simp only [map_sub, map_add, cup_single, map_mul, toAdd_mul]
        ring
      simpa using e2
    rw [this]; simp
  exact DFunLike.congr_fun hD w

noncomputable def ev : (chains T2).X 2 ⟶ ModuleCat.of ℤ ℝ :=
  ModuleCat.ofHom (toLin (cup.comp (classify p (invertible ST x₀)).hom.toAddMonoidHom))

theorem ev_apply (c : (chains T2).X 2) :
    (ev p).hom c = cup ((classify p (invertible ST x₀)).hom c) := rfl

theorem ev_d : (chains T2).d 3 2 ≫ ev p = 0 := by
  ext c
  exact cup_Rg (classify_boundary p (invertible ST x₀) c)

theorem ev_sweep : (ev p).hom (annulusChain sweep) = (2 * Real.pi) * (2 * Real.pi) := by
  rw [ev_apply, annulus_sq sweep (trackF sweep) (fun s t ↦ trackF_apply sweep s.2 t.2)]
  unfold sq
  rw [map_sub, classify_tri p _ _ _ _ _ _ _ (track1 sweep) (track2 sweep),
    classify_tri p _ _ _ _ _ _ _ (track4 sweep) (track5 sweep)]
  refine (map_sub cup _ _).trans ?_
  rw [cup_single, cup_single]
  have a1 : (ψ1 (x₀ := x₀) (loopClass p (lp (circ 0)) : Γq x₀)).toAdd = 2 * Real.pi :=
    (congrArg Multiplicative.toAdd (φ1_loop p _)).trans w1_circ
  have a2 : (ψ2 (x₀ := x₀) (loopClass p (lp (circ 0)) : Γq x₀)).toAdd = 0 :=
    (congrArg Multiplicative.toAdd (φ2_loop p _)).trans w2_circ
  have a3 : (ψ2 (x₀ := x₀) (loopClass p (track sweep) : Γq x₀)).toAdd = 2 * Real.pi :=
    (congrArg Multiplicative.toAdd (φ2_loop p _)).trans w2_sweep
  rw [a1, a2, a3, zero_mul, sub_zero]

end Detect

theorem torus_strict : sourceClasses ST ⊂ closedMovieClasses ST := by
  let x₀ : T2 := (1, 1)
  let p : ∀ x, Path x₀ x := fun x ↦ PathConnectedSpace.somePath x₀ x
  have hs : closedMovieClasses (reversiblePart ST) ⊆ closedMovieClasses ST := by
    rw [reversible_eq]; exact closed_mono fun s h ↦ h.1
  refine ⟨by rw [source_eq_reversible ST_adm.1 ST_adm.2 p]; exact hs, fun hsub ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_class (c := annulusChain sweep) (by rw [d_annulus, sub_self])
  have hγ : comp (circ 0) ∈ ST := by
    rw [mem_ST, w1_circ, w2_circ]
    exact ⟨by positivity, rfl⟩
  have m := Movie.deform (S := ST) (B := 0) sweep (fun s ↦ by rw [comp_path]; exact hγ)
    (Movie.rest _ fun γ h ↦ by
      obtain rfl := Multiset.mem_singleton.1 h
      exact hγ)
  rw [zero_add] at m
  have h1 : h ∈ sourceClasses ST := hsub ⟨_, _, m, hh⟩
  rw [← source_eq_contracted ST_adm.1 p, contracted_eq ST_adm.1 ST_adm.2 p] at h1
  obtain ⟨c, hc, w, hw, hw0⟩ := h1
  have hr : (classify p (invertible ST x₀)).hom c ∈ Rg (Γq x₀) := by
    rw [← hw]
    exact (groupHomology.H2π_eq_zero_iff _).1 hw0
  have h2 := class_eval hh hc (ev p) (ev_d p)
  rw [ev_sweep, ev_apply, cup_Rg hr] at h2
  have := Real.pi_pos
  exact absurd h2 (by positivity)

/-- The torus as a manifold. -/
noncomputable abbrev torusCharts : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1))) T2 :=
  letI e : ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) ≃ₜ
      EuclideanSpace ℝ (Fin (1 + 1)) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 1)).symm.toHomeomorph
  letI := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  ChartedSpace.comp _ (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) _

end Torus

end OMA.P

namespace OMA.P

/-! ### Results beyond `main` -/

section Beyond

variable {Q : Type} [TopologicalSpace Q] {S : Set (ZerothHomotopy (FreeLoop Q))}

/-- A loop of loops, i.e. a loop `P` in `LQ` based at any loop `γ` in `S`, sweeps out a cycle (a torus),
and its class is obtained by the full procedure. -/
private theorem loop_of_loops {γ : FreeLoop Q} (hγ : comp γ ∈ S) (P : Path γ γ) :
    ∃ h : H₂ Q, IsClassOf (annulusChain P) h ∧ h ∈ closedMovieClasses S := by
  have hd : ((chains Q).d 2 1).hom (annulusChain P) = 0 := (d_annulus P).trans (sub_self _)
  obtain ⟨h, hh⟩ := exists_class hd
  have m : Movie S {γ} {γ} (0 + annulusChain P) :=
    Movie.deform (B := 0) P (fun s ↦ by rw [comp_path]; exact hγ)
      (Movie.rest {γ} fun δ hδ ↦ by rw [Multiset.mem_singleton.1 hδ]; exact hγ)
  rw [zero_add] at m
  exact ⟨h, hh, {γ}, _, m, hh⟩

/-- The procedure with constant ends is the special case `A = 0` of the full procedure. -/
private theorem contracted_sub_closed : contractedMovieClasses S ⊆ closedMovieClasses S :=
  fun _ ⟨c, m, hc⟩ ↦ ⟨0, c, m, hc⟩

/-- The kernel does not depend on the representing cycle. -/
private theorem classifyKer_all {x₀ : Q} (p : ∀ x, Path x₀ x) (N : Subgroup (FundamentalGroup Q x₀))
    [N.Normal] {h : H₂ Q} (hh : h ∈ classifyKer p N) {c : (chains Q).X 2} (hc : IsClassOf c h) :
    ∃ w : groupHomology.cycles₂ (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ),
      w.1 = (classify p N).hom c ∧ (groupHomology.H2π _).hom w = 0 := by
  obtain ⟨c', hc', w, hw, hw0⟩ := hh
  let B := groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ)
  have h1 : (classify p N).hom c' ∈ B := by
    rw [← hw]
    exact (groupHomology.H2π_eq_zero_iff _).1 hw0
  have h2 := class_eval hc hc' (classify p N ≫ ModuleCat.ofHom B.mkQ) (by
    ext1
    refine LinearMap.ext fun b ↦ ?_
    exact (Submodule.Quotient.mk_eq_zero B).2 (classify_boundary p N b))
  have h3 : (classify p N).hom c ∈ B :=
    (Submodule.Quotient.mk_eq_zero B).1 (h2.trans ((Submodule.Quotient.mk_eq_zero B).2 h1))
  exact ⟨⟨(classify p N).hom c, groupHomology.boundaries₂_le_cycles₂ _ h3⟩, rfl,
    (groupHomology.H2π_eq_zero_iff _).2 h3⟩

/-- The kernel does not depend on the system of paths. -/
private theorem classifyKer_indep {x₀ : Q} (p p' : ∀ x, Path x₀ x)
    (G : Subgroup (FundamentalGroup Q x₀)) [G.Normal] : classifyKer p G = classifyKer p' G := by
  have h1 := closed_eq (S := imageOf G) (image_const G p) (image_conc G p) p
  have h2 := closed_eq (S := imageOf G) (image_const G p) (image_conc G p) p'
  rw [classifyKer_congr p (generated_image G p)] at h1
  rw [classifyKer_congr p' (generated_image G p)] at h2
  exact h1.symm.trans h2

/-- Both classifications for every system of paths, and the comparison with the literal version of the
construction with constant ends (one constant loop to one constant loop, connected surface), with
the full procedure for one starting loop, and with the reversible part of `S`. -/
private theorem classification_general (hS : Admissible S) {x₀ : Q} (p : ∀ x, Path x₀ x) :
    closedMovieClasses S = classifyKer p (generated S x₀) ∧
    contractedMovieClasses S = classifyKer p (invertible S x₀) ∧
    contractedMovieClasses S = sourceClasses S ∧
    singleLoopClasses S = closedMovieClasses S ∧
    contractedMovieClasses S = closedMovieClasses (reversiblePart S) ∧
    ((∀ γ : FreeLoop Q, comp γ ∈ S → comp (rev γ) ∈ S) →
      contractedMovieClasses S = closedMovieClasses S) := by
  have h1 := source_eq_contracted hS.1 p
  have h2 := h1.trans (source_eq_reversible hS.1 hS.2 p)
  exact ⟨closed_eq hS.1 hS.2 p, contracted_eq hS.1 hS.2 p, h1, single_eq_closed hS.1 hS.2 p, h2,
    fun hr ↦ by rw [h2, reversible_all hr]⟩

/-- The image of a normal subgroup `G` is as in the question, and both sets are the kernel for `G`. -/
private theorem normal_case {x₀ : Q} (p : ∀ x, Path x₀ x) (G : Subgroup (FundamentalGroup Q x₀))
    [G.Normal] : Admissible (imageOf G) ∧ closedMovieClasses (imageOf G) = classifyKer p G ∧
      contractedMovieClasses (imageOf G) = classifyKer p G := by
  have h : Admissible (imageOf G) := ⟨image_const G p, image_conc G p⟩
  exact ⟨h, (closed_eq h.1 h.2 p).trans (classifyKer_congr p (generated_image G p)),
    (contracted_eq h.1 h.2 p).trans (classifyKer_congr p (invertible_image G p))⟩

/-- For the contractible loops both sets consist of the spherical classes, and this is the kernel of
`H₂(Q) → H₂(π₁(Q))`. -/
private theorem contractible_case {x₀ : Q} (p : ∀ x, Path x₀ x) :
    Admissible (contractibleLoops Q) ∧
    closedMovieClasses (contractibleLoops Q) = sphericalClasses Q ∧
    contractedMovieClasses (contractibleLoops Q) = sphericalClasses Q ∧
    sphericalClasses Q = classifyKer p (⊥ : Subgroup (FundamentalGroup Q x₀)) := by
  have e := contractible_image p
  obtain ⟨h, h2, h1⟩ := normal_case p (⊥ : Subgroup (FundamentalGroup Q x₀))
  rw [← e] at h h1 h2
  have h3 : sphericalClasses Q = classifyKer p ⊥ := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [← h1, source_eq_contracted h.1 p]
      exact spherical_sub_source
    · have hg : generated (contractibleLoops Q) x₀ = ⊥ := by
        rw [e]; exact generated_image ⊥ p
      rw [← classifyKer_congr p hg]
      exact ker_sub_spherical p
  exact ⟨h, h2.trans h3.symm, h1.trans h3.symm, h3⟩

/-- There are a closed connected manifold (the torus) and an `S` as in the question for which the
procedure with constant ends gives strictly fewer classes than the full procedure. -/
private theorem readings_differ :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : CompactSpace Q)
      (_ : ConnectedSpace Q) (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q)
      (S : Set (ZerothHomotopy (FreeLoop Q))),
      Admissible S ∧ contractedMovieClasses S ⊂ closedMovieClasses S := by
  refine ⟨T2, inferInstance, inferInstance, inferInstance, inferInstance, 1 + 1, torusCharts, ST,
    ST_adm, ?_⟩
  rw [source_eq_contracted ST_adm.1 (fun x ↦ PathConnectedSpace.somePath (1, 1) x)]
  exact torus_strict

end Beyond

/-! ### Third reading: constant ends together with loops of loops -/

section Mixed

variable {Q : Type} [TopologicalSpace Q]

/-- The classes of single loops of loops: tori swept out by a loop `P` in `LQ` based at a loop `γ` of
`S`. Here `γ` need not be contractible, and its reversal need not be in `S`. -/
def loopOfLoopsClasses (S : Set (ZerothHomotopy (FreeLoop Q))) : Set (H₂ Q) :=
  {h | ∃ (γ : FreeLoop Q) (P : Path γ γ), comp γ ∈ S ∧ IsClassOf (annulusChain P) h}

/-- The third reading of the procedure: a construction with constant ends (the movie `c` from nothing to
nothing) together with a finite list of loops of loops based at loops of `S`. Inside the periodic
families nothing is cut or concatenated. Only sums are allowed here; that the negative of
a class is again obtained is a result (`mixed_closure`). -/
def mixedClasses (S : Set (ZerothHomotopy (FreeLoop Q))) : Set (H₂ Q) :=
  {h | ∃ (c : (chains Q).X 2) (L : List (Σ γ : FreeLoop Q, Path γ γ)), Movie S 0 0 c ∧
    (∀ T ∈ L, comp T.1 ∈ S) ∧ IsClassOf (c + (L.map fun T ↦ annulusChain T.2).sum) h}

/-- The classes in `H₂(π₁(Q, x₀)/N; ℤ)` of the commuting pairs in `π₁(Q, x₀)` whose first element is
in `S`: the pair of `a` and `t` gives the group cycle `(t, a) - (a, t)`. The two elements are required to
commute in `π₁(Q, x₀)` and not only in the quotient. -/
def pairClasses (S : Set (ZerothHomotopy (FreeLoop Q))) {x₀ : Q}
    (N : Subgroup (FundamentalGroup Q x₀)) [N.Normal] :
    Set (groupHomology.H2 (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ)) :=
  {k | ∃ (a t : Path x₀ x₀)
    (w : groupHomology.cycles₂ (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ)),
    comp (ofPath a) ∈ S ∧ cl a * cl t = cl t * cl a ∧
    w.1 = Finsupp.single ((cl t : FundamentalGroup Q x₀ ⧸ N), (cl a : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ) -
      Finsupp.single ((cl a : FundamentalGroup Q x₀ ⧸ N), (cl t : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ) ∧
    (groupHomology.H2π _).hom w = k}

/-- The inverse image under `H₂(Q) → H₂(π₁(Q, x₀)/N)` of a subgroup `K`. -/
def classifyPreimage {x₀ : Q} (p : ∀ x, Path x₀ x) (N : Subgroup (FundamentalGroup Q x₀)) [N.Normal]
    (K : AddSubgroup (groupHomology.H2 (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ))) :
    Set (H₂ Q) :=
  {h | ∃ c, IsClassOf c h ∧
    ∃ w : groupHomology.cycles₂ (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ),
      w.1 = (classify p N).hom c ∧ (groupHomology.H2π _).hom w ∈ K}

theorem isClass_add {c c' : (chains Q).X 2} {h h' : H₂ Q} (hc : IsClassOf c h)
    (hc' : IsClassOf c' h') : IsClassOf (c + c') (h + h') := by
  obtain ⟨z, rfl, rfl⟩ := hc
  obtain ⟨z', rfl, rfl⟩ := hc'
  exact ⟨z + z', map_add _ _ _, map_add _ _ _⟩

theorem isClass_neg {c : (chains Q).X 2} {h : H₂ Q} (hc : IsClassOf c h) :
    IsClassOf (-c) (-h) := by
  obtain ⟨z, rfl, rfl⟩ := hc
  exact ⟨-z, map_neg _ _, map_neg _ _⟩

theorem isClass_unique {c : (chains Q).X 2} {h h' : H₂ Q} (hc : IsClassOf c h)
    (hc' : IsClassOf c h') : h = h' := by
  obtain ⟨z, hz, rfl⟩ := hc
  obtain ⟨z', hz', rfl⟩ := hc'
  have : Function.Injective ((chains Q).iCycles 2).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [this (hz.trans hz'.symm)]

/-- Commuting elements give a cycle in the bar complex. -/
theorem pair_cycle {Γ : Type} [Group Γ] {g h : Γ} (e : g * h = h * g) :
    (Finsupp.single (g, h) (1 : ℤ) - Finsupp.single (h, g) (1 : ℤ) : Γ × Γ →₀ ℤ) ∈
      groupHomology.cycles₂ (Rep.trivial ℤ Γ ℤ) := by
  have h1 := groupHomology.d₂₁_single (A := Rep.trivial ℤ Γ ℤ) (g, h) (1 : ℤ)
  have h2 := groupHomology.d₂₁_single (A := Rep.trivial ℤ Γ ℤ) (h, g) (1 : ℤ)
  refine LinearMap.mem_ker.2 ?_
  refine (map_sub (groupHomology.d₂₁ (Rep.trivial ℤ Γ ℤ)).hom _ _).trans ?_
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  show ((Finsupp.single h (1 : ℤ) - Finsupp.single (g * h) (1 : ℤ) + Finsupp.single g (1 : ℤ)) -
    (Finsupp.single g (1 : ℤ) - Finsupp.single (h * g) (1 : ℤ) + Finsupp.single h (1 : ℤ)) : Γ →₀ ℤ) = 0
  rw [e]
  abel

section Classes

variable {x₀ : Q} (p : ∀ x, Path x₀ x) (N : Subgroup (FundamentalGroup Q x₀)) [N.Normal]

/-- The chain `c` is sent to a group cycle of class `k`. -/
def Sends (c : (chains Q).X 2)
    (k : groupHomology.H2 (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ)) : Prop :=
  ∃ w : groupHomology.cycles₂ (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ),
    w.1 = (classify p N).hom c ∧ (groupHomology.H2π _).hom w = k

variable {p N}

theorem Sends.add {c c' : (chains Q).X 2}
    {k k' : groupHomology.H2 (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ)}
    (h : Sends p N c k) (h' : Sends p N c' k') : Sends p N (c + c') (k + k') := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨w + w', ((congrArg₂ (· + ·) hw hw').trans (map_add (classify p N).hom c c').symm),
    map_add _ _ _⟩

theorem Sends.neg {c : (chains Q).X 2}
    {k : groupHomology.H2 (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ)}
    (h : Sends p N c k) : Sends p N (-c) (-k) := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨-w, ((congrArg Neg.neg hw).trans (map_neg (classify p N).hom c).symm), map_neg _ _⟩

theorem Sends.zero : Sends p N (0 : (chains Q).X 2) 0 :=
  ⟨0, (map_zero (classify p N).hom).symm, map_zero _⟩

variable (p N)

/-- The torus of a loop of loops goes to the class of the commuting pair which consists of the loop and
the track of its base point. -/
theorem sends_torus {S : Set (ZerothHomotopy (FreeLoop Q))} {γ : FreeLoop Q} (hγ : comp γ ∈ S)
    (P : Path γ γ) : ∃ k ∈ pairClasses S N, Sends p N (annulusChain P) k := by
  have e : loopClass p (lp γ) * loopClass p (track P) = loopClass p (track P) * loopClass p (lp γ) :=
    (loopClass_mul p _ _ _ (track_hom2 P)).trans (loopClass_mul p _ _ _ (track_hom1 P)).symm
  have e' : (loopClass p (track P) : FundamentalGroup Q x₀ ⧸ N) * (loopClass p (lp γ) : FundamentalGroup Q x₀ ⧸ N) =
      (loopClass p (lp γ) : FundamentalGroup Q x₀ ⧸ N) * (loopClass p (track P) : FundamentalGroup Q x₀ ⧸ N) := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, e]
  have h : (classify p N).hom (annulusChain P) =
      Finsupp.single ((loopClass p (track P) : FundamentalGroup Q x₀ ⧸ N),
        (loopClass p (lp γ) : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ) -
      Finsupp.single ((loopClass p (lp γ) : FundamentalGroup Q x₀ ⧸ N),
        (loopClass p (track P) : FundamentalGroup Q x₀ ⧸ N)) (1 : ℤ) := by
    rw [annulus_sq P (trackF P) (fun s t ↦ trackF_apply P s.2 t.2)]
    unfold sq
    rw [map_sub, classify_tri p N _ _ _ _ _ _ (track1 P) (track2 P),
      classify_tri p N _ _ _ _ _ _ (track4 P) (track5 P)]
  refine ⟨_, ⟨((p (γ.1 0)).trans (lp γ)).trans (p (γ.1 0)).symm,
    ((p (γ.1 0)).trans (track P)).trans (p (γ.1 0)).symm, ⟨_, pair_cycle e'⟩, ?_, e, rfl, rfl⟩,
    ⟨_, pair_cycle e'⟩, h.symm, rfl⟩
  rw [comp_lasso]
  exact hγ

/-- Every commuting pair whose first element is in `S` comes from a loop of loops. -/
theorem torus_of_pair {S : Set (ZerothHomotopy (FreeLoop Q))} (a t : Path x₀ x₀)
    (ha : comp (ofPath a) ∈ S) (e : cl a * cl t = cl t * cl a) :
    ∃ (γ : FreeLoop Q) (P : Path γ γ), comp γ ∈ S ∧ loopClass p (lp γ) = cl a ∧
      loopClass p (track P) = cl t := by
  let a' : Path (x₀) x₀ := ((p x₀).symm.trans a).trans (p x₀)
  let t' : Path (x₀) x₀ := ((p x₀).symm.trans t).trans (p x₀)
  have ea : loopClass p a' = cl a := loopClass_conj p a
  have et : loopClass p t' = cl t := loopClass_conj p t
  have hr : loopClass p ((Path.refl x₀).symm.trans a') = cl a := by
    rw [← ea]
    exact loopClass_congr p (Path.Homotopic.refl_trans a')
  have h0 : loopClass p (((Path.refl x₀).symm.trans a').trans (Path.refl x₀)) = cl a := by
    rw [← ea]
    exact loopClass_congr p (conj_refl a')
  have h1 : loopClass p ((t'.symm.trans a').trans t') = cl a := by
    rw [← loopClass_mul p (t'.symm.trans a') t' _ (Path.Homotopic.refl _),
      ← loopClass_mul p t'.symm a' _ (Path.Homotopic.refl _), ea, et]
    have h2 : loopClass p t'.symm = (cl t)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← et, loopClass_mul p t' t'.symm _ (Path.Homotopic.trans_symm t'), loopClass_refl]
    rw [h2, ← mul_assoc, ← e, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨H⟩ := loopClass_inj p (h1.trans h0.symm)
  let C : Path (ofPath (((Path.refl x₀).symm.trans a').trans (Path.refl x₀)))
      (ofPath ((t'.symm.trans a').trans t')) :=
    (conjPath t' a').cast (conj_congr (part t' 0) (Path.refl x₀) (fun t ↦ by simp [part]) a').symm
      (conj_congr (part t' 1) t' (fun t ↦ by simp [part]) a').symm
  refine ⟨_, C.trans (hpath H), ?_, ?_, ?_⟩
  · rw [comp_hom (conj_refl a'), comp_conj]
    exact ha
  · rw [← h0]
    exact loopClass_congr' p _ _ fun _ ↦ rfl
  · rw [← et, ← loopClass_congr p (Path.Homotopic.trans_refl t')]
    refine loopClass_congr' p _ _ fun s ↦ ?_
    show ((C.trans (hpath H)) s).1 0 = (t'.trans (Path.refl x₀)) s
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with hs
    · exact Path.source (((part t' _).symm.trans a').trans (part t' _))
    · exact Path.source (H.eval _)

/-- The chain of a list of loops of loops. -/
noncomputable def toriChain (L : List (Σ γ : FreeLoop Q, Path γ γ)) : (chains Q).X 2 :=
  (L.map fun T ↦ annulusChain T.2).sum

theorem d_tori (L : List (Σ γ : FreeLoop Q, Path γ γ)) :
    ((chains Q).d 2 1).hom (toriChain L) = 0 := by
  induction L with
  | nil => exact map_zero _
  | cons T L ih =>
    show ((chains Q).d 2 1).hom (annulusChain T.2 + toriChain L) = 0
    rw [map_add, ih, add_zero]
    exact (d_annulus T.2).trans (sub_self _)

theorem sends_tori {S : Set (ZerothHomotopy (FreeLoop Q))} (L : List (Σ γ : FreeLoop Q, Path γ γ))
    (hL : ∀ T ∈ L, comp T.1 ∈ S) :
    ∃ k ∈ AddSubgroup.closure (pairClasses S N), Sends p N (toriChain L) k := by
  induction L with
  | nil => exact ⟨0, zero_mem _, Sends.zero⟩
  | cons T L ih =>
    obtain ⟨k, hk, h⟩ := ih fun T' h ↦ hL T' (List.mem_cons_of_mem _ h)
    obtain ⟨k', hk', h'⟩ := sends_torus p N (hL T List.mem_cons_self) T.2
    exact ⟨k' + k, add_mem (AddSubgroup.subset_closure hk') hk, h'.add h⟩

/-- Running all loops of loops of a list backwards changes the sign of the chain up to a boundary. The
base loops stay the same, so they stay in `S`. -/
theorem tori_rev (L : List (Σ γ : FreeLoop Q, Path γ γ)) :
    toriChain (L.map fun T ↦ ⟨T.1, T.2.symm⟩) + toriChain L ∈ Bd Q := by
  induction L with
  | nil =>
    show (0 : (chains Q).X 2) + 0 ∈ Bd Q
    rw [add_zero]; exact zero_mem _
  | cons T L ih =>
    have := add_mem (annulus_symm T.2) ih
    rw [add_add_add_comm] at this
    exact this

theorem tori_append (L L' : List (Σ γ : FreeLoop Q, Path γ γ)) :
    toriChain (L ++ L') = toriChain L + toriChain L' := by
  unfold toriChain
  rw [List.map_append, List.sum_append]

theorem sends_boundary {c : (chains Q).X 2} (h : c ∈ Bd Q) : Sends p N c 0 := by
  obtain ⟨b, rfl⟩ := h
  have h3 : (classify p N).hom (((chains Q).d 3 2).hom b) ∈ groupHomology.boundaries₂
      (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ) := classify_boundary p N b
  exact ⟨⟨_, groupHomology.boundaries₂_le_cycles₂ _ h3⟩, rfl,
    (groupHomology.H2π_eq_zero_iff _).2 h3⟩

/-- Every element of the subgroup generated by the commuting pairs comes from loops of loops. -/
theorem tori_of_pairs {S : Set (ZerothHomotopy (FreeLoop Q))}
    {k : groupHomology.H2 (Rep.trivial ℤ (FundamentalGroup Q x₀ ⧸ N) ℤ)}
    (hk : k ∈ AddSubgroup.closure (pairClasses S N)) :
    ∃ L : List (Σ γ : FreeLoop Q, Path γ γ), (∀ T ∈ L, comp T.1 ∈ S) ∧
      Sends p N (toriChain L) k := by
  induction hk using AddSubgroup.closure_induction with
  | mem k hk =>
    obtain ⟨a, t, w, ha, e, hw, rfl⟩ := hk
    obtain ⟨γ, P, hγ, h1, h2⟩ := torus_of_pair p a t ha e
    refine ⟨[⟨γ, P⟩], fun T hT ↦ by rw [List.mem_singleton.1 hT]; exact hγ, w, ?_, rfl⟩
    have h : toriChain [(⟨γ, P⟩ : Σ γ : FreeLoop Q, Path γ γ)] = annulusChain P := by
      show annulusChain P + 0 = _
      rw [add_zero]
    rw [h, annulus_sq P (trackF P) (fun s t ↦ trackF_apply P s.2 t.2), hw]
    unfold sq
    rw [map_sub, classify_tri p N _ _ _ _ _ _ (track1 P) (track2 P),
      classify_tri p N _ _ _ _ _ _ (track4 P) (track5 P), h1, h2]
  | zero => exact ⟨[], fun T hT ↦ absurd hT List.not_mem_nil, Sends.zero⟩
  | add k k' _ _ ih ih' =>
    obtain ⟨L, hL, h⟩ := ih
    obtain ⟨L', hL', h'⟩ := ih'
    refine ⟨L ++ L', fun T hT ↦ (List.mem_append.1 hT).elim (hL T) (hL' T), ?_⟩
    rw [tori_append]
    exact h.add h'
  | neg k _ ih =>
    obtain ⟨L, hL, h⟩ := ih
    refine ⟨L.map fun T ↦ ⟨T.1, T.2.symm⟩, fun T hT ↦ ?_, ?_⟩
    · obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hT
      exact hL T' hT'
    · have := (sends_boundary p N (tori_rev L)).add h.neg
      rwa [add_neg_cancel_right, zero_add] at this

end Classes

variable {S : Set (ZerothHomotopy (FreeLoop Q))}

/-- **Third classification.** The classes obtained by the constructions with constant ends together with
loops of loops based at loops of `S` are the inverse image, under `H₂(Q) → H₂(π₁(Q)/N)` with `N` generated by
the loops which are in `S` together with their reversal, of the subgroup generated by the classes of
the commuting pairs in `π₁(Q)` whose first element is in `S`. -/
private theorem mixed_classification (hS : Admissible S) {x₀ : Q} (p : ∀ x, Path x₀ x) :
    mixedClasses S = classifyPreimage p (invertible S x₀)
      (AddSubgroup.closure (pairClasses S (invertible S x₀))) := by
  have hE := contracted_eq hS.1 hS.2 p
  ext h
  constructor
  · rintro ⟨c, L, m, hL, hc⟩
    obtain ⟨h₀, hh₀⟩ := exists_class (c := c) ((movie_d m).trans (sub_self _))
    have h1 : h₀ ∈ classifyKer p (invertible S x₀) := hE ▸ ⟨c, m, hh₀⟩
    obtain ⟨k, hk, hs⟩ := sends_tori p (invertible S x₀) L hL
    have h2 : Sends p (invertible S x₀) c 0 := classifyKer_all p _ h1 hh₀
    obtain ⟨w, hw, hw'⟩ := h2.add hs
    exact ⟨_, hc, w, hw, by rw [hw', zero_add]; exact hk⟩
  · rintro ⟨c, hc, w, hw, hk⟩
    obtain ⟨L, hL, hs⟩ := tori_of_pairs p (invertible S x₀) hk
    obtain ⟨h₁, hh₁⟩ := exists_class (d_tori L)
    have h2 : Sends p (invertible S x₀) (c + -toriChain L) 0 := by
      have h3 : Sends p (invertible S x₀) c _ := ⟨w, hw, rfl⟩
      have := h3.add hs.neg
      rwa [add_neg_cancel] at this
    have h4 : h + -h₁ ∈ contractedMovieClasses S := by
      rw [hE]
      exact ⟨_, isClass_add hc (isClass_neg hh₁), h2⟩
    obtain ⟨c', m, hc'⟩ := h4
    refine ⟨c', L, m, hL, ?_⟩
    have := isClass_add hc' hh₁
    rwa [neg_add_cancel_right] at this

/-- The third set is the subgroup generated by the classes with constant ends and the classes of single
loops of loops. It is already the submonoid generated by them: the negative of a loop of loops `P` is `P`
run backwards, which has the same base loop, so that `S` need not be closed under reversal. -/
private theorem mixed_closure (hS : Admissible S) {x₀ : Q} (p : ∀ x, Path x₀ x) :
    mixedClasses S = AddSubmonoid.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S) ∧
    mixedClasses S = AddSubgroup.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S) := by
  have h1 : mixedClasses S ⊆
      AddSubmonoid.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S) := by
    rintro h ⟨c, L, m, hL, hc⟩
    obtain ⟨h₀, hh₀⟩ := exists_class (c := c) ((movie_d m).trans (sub_self _))
    have key : ∀ L : List (Σ γ : FreeLoop Q, Path γ γ), (∀ T ∈ L, comp T.1 ∈ S) →
        ∃ h' ∈ AddSubmonoid.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S),
          IsClassOf (toriChain L) h' := by
      intro L
      induction L with
      | nil => exact fun _ ↦ ⟨0, zero_mem _, 0, map_zero _, map_zero _⟩
      | cons T L ih =>
        intro hL
        obtain ⟨h', hh', hc'⟩ := ih fun T' h ↦ hL T' (List.mem_cons_of_mem _ h)
        obtain ⟨h'', hc''⟩ := exists_class (c := annulusChain T.2)
          ((d_annulus T.2).trans (sub_self _))
        exact ⟨h'' + h', add_mem (AddSubmonoid.subset_closure
          (Or.inr ⟨T.1, T.2, hL T List.mem_cons_self, hc''⟩)) hh', isClass_add hc'' hc'⟩
    obtain ⟨h', hh', hc'⟩ := key L hL
    rw [isClass_unique hc (isClass_add hh₀ hc')]
    exact add_mem (AddSubmonoid.subset_closure (Or.inl ⟨c, m, hh₀⟩)) hh'
  have h2 : (AddSubmonoid.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S) : Set (H₂ Q)) ⊆
      AddSubgroup.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S) := by
    have : AddSubmonoid.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S) ≤
        (AddSubgroup.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S)).toAddSubmonoid :=
      AddSubmonoid.closure_le.2 AddSubgroup.subset_closure
    exact this
  have h3 : (AddSubgroup.closure (contractedMovieClasses S ∪ loopOfLoopsClasses S) : Set (H₂ Q)) ⊆
      mixedClasses S := by
    let K := AddSubgroup.closure (pairClasses S (invertible S x₀))
    let M : AddSubgroup (H₂ Q) :=
      { carrier := classifyPreimage p (invertible S x₀) K
        zero_mem' := ⟨0, ⟨0, map_zero _, map_zero _⟩, 0, (map_zero _).symm, by
          rw [map_zero]; exact zero_mem _⟩
        add_mem' := by
          rintro h h' ⟨c, hc, w, hw, hk⟩ ⟨c', hc', w', hw', hk'⟩
          obtain ⟨u, hu, hu'⟩ := Sends.add ⟨w, hw, rfl⟩ ⟨w', hw', rfl⟩
          exact ⟨_, isClass_add hc hc', u, hu, by rw [hu']; exact add_mem hk hk'⟩
        neg_mem' := by
          rintro h ⟨c, hc, w, hw, hk⟩
          obtain ⟨u, hu, hu'⟩ := Sends.neg ⟨w, hw, rfl⟩
          exact ⟨_, isClass_neg hc, u, hu, by rw [hu']; exact neg_mem hk⟩ }
    have hM : (M : Set (H₂ Q)) = mixedClasses S := (mixed_classification hS p).symm
    rw [← hM]
    refine (AddSubgroup.closure_le M).2 ?_
    rw [hM]
    rintro h (⟨c, m, hc⟩ | ⟨γ, P, hγ, hc⟩)
    · exact ⟨c, [], m, fun T hT ↦ absurd hT List.not_mem_nil, by
        rw [List.map_nil, List.sum_nil, add_zero]; exact hc⟩
    · exact ⟨0, [⟨γ, P⟩], Movie.rest 0 (by simp), fun T hT ↦ by
        rw [List.mem_singleton.1 hT]; exact hγ, by
        rw [List.map_singleton, List.sum_singleton, zero_add]; exact hc⟩
  exact ⟨h1.antisymm (h2.trans h3), (h1.trans h2).antisymm h3⟩

/-- The three readings are contained in each other, and they agree if `S` is closed under
reversal. -/
private theorem mixed_between (hS : Admissible S) {x₀ : Q} (p : ∀ x, Path x₀ x) :
    contractedMovieClasses S ⊆ mixedClasses S ∧ mixedClasses S ⊆ closedMovieClasses S ∧
    ((∀ γ : FreeLoop Q, comp γ ∈ S → comp (rev γ) ∈ S) →
      mixedClasses S = contractedMovieClasses S ∧ mixedClasses S = closedMovieClasses S) := by
  have h1 : contractedMovieClasses S ⊆ mixedClasses S := by
    rw [(mixed_closure hS p).1]
    exact fun h hh ↦ AddSubmonoid.subset_closure (Or.inl hh)
  have h2 : mixedClasses S ⊆ closedMovieClasses S := by
    rintro h ⟨c, L, m, hL, hc⟩
    have key : ∀ L : List (Σ γ : FreeLoop Q, Path γ γ), (∀ T ∈ L, comp T.1 ∈ S) →
        ∃ A, (∀ γ ∈ A, comp γ ∈ S) ∧ Movie S A A (toriChain L) := by
      intro L
      induction L with
      | nil => exact fun _ ↦ ⟨0, by simp, Movie.rest 0 (by simp)⟩
      | cons T L ih =>
        intro hL
        obtain ⟨A, hA, mA⟩ := ih fun T' h ↦ hL T' (List.mem_cons_of_mem _ h)
        have hT := hL T List.mem_cons_self
        have m1 := movie_add (C := {T.1})
          (fun γ hγ ↦ by rw [Multiset.mem_singleton.1 hγ]; exact hT) mA
        rw [add_comm, Multiset.singleton_add] at m1
        have m2 := Movie.deform T.2 (fun s ↦ by rw [comp_path]; exact hT) m1
        rw [add_comm] at m2
        exact ⟨T.1 ::ₘ A, movie_mem m2, m2⟩
    obtain ⟨A, hA, mA⟩ := key L hL
    have m0 := movie_add hA m
    rw [zero_add] at m0
    exact ⟨A, _, movie_trans mA m0, hc⟩
  refine ⟨h1, h2, fun hr ↦ ?_⟩
  have h3 := (classification_general hS p).2.2.2.2.2 hr
  exact ⟨(h2.trans h3.symm.subset).antisymm h1, h2.antisymm (h3.symm.subset.trans h1)⟩

/-- Loops of loops can give classes which are not obtained with constant ends: for the torus and
`S = {(n, 0) : n ≥ 0}` the third set is strictly larger than the set for constant ends. -/
private theorem mixed_strict :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : CompactSpace Q)
      (_ : ConnectedSpace Q) (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q)
      (S : Set (ZerothHomotopy (FreeLoop Q))),
      Admissible S ∧ contractedMovieClasses S ⊂ mixedClasses S := by
  refine ⟨T2, inferInstance, inferInstance, inferInstance, inferInstance, 1 + 1, torusCharts, ST,
    ST_adm, ?_⟩
  let x₀ : T2 := (1, 1)
  let p : ∀ x, Path x₀ x := fun x ↦ PathConnectedSpace.somePath x₀ x
  refine ⟨(mixed_between ST_adm p).1, fun hsub ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_class (c := annulusChain sweep) (by rw [d_annulus, sub_self])
  have hγ : comp (circ 0) ∈ ST := by
    rw [mem_ST, w1_circ, w2_circ]
    exact ⟨by positivity, rfl⟩
  have h1 : h ∈ mixedClasses ST := by
    rw [(mixed_closure ST_adm p).1]
    exact AddSubmonoid.subset_closure (Or.inr ⟨_, sweep, hγ, hh⟩)
  have h2 := hsub h1
  rw [contracted_eq ST_adm.1 ST_adm.2 p] at h2
  obtain ⟨c, hc, w, hw, hw0⟩ := h2
  have hr : (classify p (invertible ST x₀)).hom c ∈ Rg (Γq x₀) := by
    rw [← hw]
    exact (groupHomology.H2π_eq_zero_iff _).1 hw0
  have h3 := class_eval hh hc (ev p) (ev_d p)
  rw [ev_sweep, ev_apply, cup_Rg hr] at h3
  have := Real.pi_pos
  exact absurd h3 (by positivity)

end Mixed

end OMA.P

theorem OMA.solution : type_of% @OMA.S_mo_188318.main := by
  intro Q _ _ _ _ n _ x₀ S hS
  exact ⟨OMA.P.closed_eq hS.1 hS.2 _, OMA.P.contracted_eq hS.1 hS.2 _⟩
