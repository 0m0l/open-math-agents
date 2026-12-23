import OMAStatements.S_mo_500099

open OMA.S_mo_500099

namespace GenericModules

universe u

abbrev Ground := ULift.{u} ℚ

private instance : IsStrictOrderedRing Ground.{u} :=
  Function.Injective.isStrictOrderedRing (ULift.down : Ground.{u} → ℚ)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

private theorem torsionFree {V : Type*} [AddCommGroup V] [Module Ground.{u} V] :
    IsAddTorsionFree V := by
  letI : Module ℚ V := Module.compHom V (algebraMap ℚ Ground.{u})
  exact IsAddTorsionFree.of_module_rat V

abbrev Child := Fin 2

structure TreeOperators (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] where
  height : Module.End R M
  down : Child → Module.End R M
  up : Child → Module.End R M
  height_down (i) : height * down i = down i * height - down i
  height_up (i) : height * up i = up i * height + up i
  up_down (i j) : up i * down j = if i = j then up 0 * down 0 else 0
  height_proj : height * (up 0 * down 0) = height
  proj_height : (up 0 * down 0) * height = height

namespace TreeOperators

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable (G : TreeOperators R M)

def weight (z : ℤ) : Submodule R M :=
  LinearMap.ker (G.height - z • (1 : Module.End R M))

theorem mem_weight {z : ℤ} {x : M} :
    x ∈ G.weight z ↔ G.height x = z • x := by
  simp [weight, sub_eq_zero]

theorem down_weight (i : Child) {z : ℤ} {x : M} (hx : x ∈ G.weight z) :
    G.down i x ∈ G.weight (z - 1) := by
  rw [G.mem_weight] at hx ⊢
  have h := congrArg (fun f : Module.End R M => f x) (G.height_down i)
  change G.height (G.down i x) = G.down i (G.height x) - G.down i x at h
  rw [h, hx, map_zsmul, sub_zsmul, one_zsmul, sub_eq_add_neg]

theorem up_weight (i : Child) {z : ℤ} {x : M} (hx : x ∈ G.weight z) :
    G.up i x ∈ G.weight (z + 1) := by
  rw [G.mem_weight] at hx ⊢
  have h := congrArg (fun f : Module.End R M => f x) (G.height_up i)
  change G.height (G.up i x) = G.up i (G.height x) + G.up i x at h
  rw [h, hx, map_zsmul, add_zsmul, one_zsmul]

-- On the quotient by the weight spaces, both downward maps have left inverses.
-- The first map is surjective by Artinianness, and the second left inverse kills its image.
theorem weight_iSup_eq_top [IsArtinian R M] : (⨆ z : ℤ, G.weight z) = ⊤ := by
  let K := ⨆ z : ℤ, G.weight z
  have d (i : Child) : K ≤ K.comap (G.down i) := by
    apply iSup_le
    intro z x hx
    exact (le_iSup G.weight (z - 1)) (G.down_weight i hx)
  have u (i : Child) : K ≤ K.comap (G.up i) := by
    apply iSup_le
    intro z x hx
    exact (le_iSup G.weight (z + 1)) (G.up_weight i hx)
  let D (i : Child) : Module.End R (M ⧸ K) := K.mapQ K (G.down i) (d i)
  let U (i : Child) : Module.End R (M ⧸ K) := K.mapQ K (G.up i) (u i)
  have leftInv (i : Child) (y : M ⧸ K) : U i (D i y) = y := by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    change K.mkQ (G.up i (G.down i x)) = K.mkQ x
    have h := congrArg (fun f : Module.End R M => f x) (G.up_down i i)
    simp only [Module.End.mul_apply] at h
    rw [h, ← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).2
    apply le_iSup G.weight 0
    rw [G.mem_weight, zero_zsmul, map_sub]
    exact sub_eq_zero.mpr (congrArg (fun f : Module.End R M => f x) G.height_proj)
  have cross (y : M ⧸ K) : U 1 (D 0 y) = 0 := by
    obtain ⟨x, rfl⟩ := K.mkQ_surjective y
    change K.mkQ (G.up 1 (G.down 0 x)) = 0
    have h := congrArg (fun f : Module.End R M => f x) (G.up_down 1 0)
    simp only [if_neg (by decide : (1 : Child) ≠ 0), Module.End.mul_apply,
      LinearMap.zero_apply] at h
    rw [h, map_zero]
  have surj := IsArtinian.surjective_of_injective_endomorphism (D 0)
    (Function.LeftInverse.injective (leftInv 0))
  have zeroUp (y : M ⧸ K) : U 1 y = 0 := by
    obtain ⟨z, rfl⟩ := surj y
    exact cross z
  apply top_unique
  intro x _
  apply (Submodule.Quotient.mk_eq_zero _).1
  exact (leftInv 1 (K.mkQ x)).symm.trans (zeroUp _)

theorem weight_independent [IsAddTorsionFree M] : iSupIndep G.weight := by
  let H : Module.End ℤ M := G.height.restrictScalars ℤ
  have hw (z : ℤ) : (G.weight z).restrictScalars ℤ = H.eigenspace z := by
    ext x
    rw [Module.End.mem_eigenspace_iff]
    exact G.mem_weight
  intro j
  rw [← Submodule.disjoint_restrictScalars_iff (S := ℤ)]
  simpa only [Submodule.restrictScalars_iSup, hw] using H.eigenspaces_iSupIndep j

theorem weight_proj_eq_self [IsAddTorsionFree M] {z : ℤ} {x : M}
    (hz : z ≠ 0) (hx : x ∈ G.weight z) : G.up 0 (G.down 0 x) = x := by
  have h := congrArg (fun f : Module.End R M => f x) G.proj_height
  change G.up 0 (G.down 0 (G.height x)) = G.height x at h
  rw [G.mem_weight.mp hx, map_zsmul, map_zsmul] at h
  apply sub_eq_zero.mp
  apply (IsAddTorsionFree.zsmul_eq_zero_iff_right hz).mp
  exact (zsmul_sub _ _ _).trans (sub_eq_zero.mpr h)

theorem down_ne_zero [IsAddTorsionFree M] (i : Child) {z : ℤ} {x : M}
    (hz : z ≠ 0) (hx : x ∈ G.weight z) (hx0 : x ≠ 0) : G.down i x ≠ 0 := by
  intro hzero
  have h := congrArg (fun f : Module.End R M => f x) (G.up_down i i)
  simp only [if_true, Module.End.mul_apply] at h
  rw [hzero, map_zero, G.weight_proj_eq_self hz hx] at h
  exact hx0 h.symm

theorem weight_bound [IsAddTorsionFree M] [Nontrivial M] [IsNoetherian R M]
    [IsArtinian R M] :
    ∃ n : ℕ, G.weight n ≠ ⊥ ∧ ∀ z : ℤ, G.weight z ≠ ⊥ → 0 ≤ z ∧ z ≤ n := by
  classical
  let s : Finset ℤ := (Submodule.finite_ne_bot_of_iSupIndep G.weight_independent).toFinset
  have hs (z : ℤ) : z ∈ s ↔ G.weight z ≠ ⊥ := Set.Finite.mem_toFinset _
  have hn : s.Nonempty := by
    by_contra! hz
    have hbot (z : ℤ) : G.weight z = ⊥ := by
      by_contra hne
      simpa [hz] using (hs z).mpr hne
    have h := G.weight_iSup_eq_top
    simp only [hbot, iSup_const] at h
    exact bot_ne_top h
  have hmin : 0 ≤ s.min' hn := by
    by_contra! hneg
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((hs _).mp (Finset.min'_mem s hn))
    have hprev := (hs _).mpr ((Submodule.ne_bot_iff _).mpr
      ⟨G.down 0 x, G.down_weight 0 hx, G.down_ne_zero 0 (ne_of_lt hneg) hx hx0⟩)
    have hle := s.min'_le _ hprev
    omega
  have hmax := Finset.max'_mem s hn
  have hnmax := hmin.trans (s.min'_le _ hmax)
  refine ⟨(s.max' hn).toNat, ?_, ?_⟩
  · simpa only [Int.toNat_of_nonneg hnmax] using (hs _).mp hmax
  · intro z hz
    rw [Int.toNat_of_nonneg hnmax]
    exact ⟨hmin.trans (s.min'_le _ ((hs _).mpr hz)), s.le_max' _ ((hs _).mpr hz)⟩

end TreeOperators

-- The height operator grades the two downward maps and the two upward maps.
-- On nonzero weights the upward maps undo the matching downward maps.
abbrev Generators := Fin 5
abbrev Relations := (Child ⊕ Child) ⊕ ((Child × Child) ⊕ Bool)

private def hGen : Generators := 0
private def dGen (i : Child) : Generators := ⟨i.val + 1, by omega⟩
private def uGen (i : Child) : Generators := ⟨i.val + 3, by omega⟩

private def rel {B : Type*} [Ring B] (h : B) (d u : Child → B) : Relations → B
  | Sum.inl (Sum.inl i) => h * d i - (d i * h - d i)
  | Sum.inl (Sum.inr i) => h * u i - (u i * h + u i)
  | Sum.inr (Sum.inl (i, j)) => u i * d j - (if i = j then u 0 * d 0 else 0)
  | Sum.inr (Sum.inr false) => h * (u 0 * d 0) - h
  | Sum.inr (Sum.inr true) => (u 0 * d 0) * h - h

abbrev Free := FreeAlgebra Ground.{u} Generators

private def relation : Relations → Free :=
  rel (FreeAlgebra.ι Ground.{u} hGen) (FreeAlgebra.ι Ground.{u} ∘ dGen) (FreeAlgebra.ι Ground.{u} ∘ uGen)

private noncomputable def relations : Finset Free := by
  classical
  exact Finset.univ.image relation

private noncomputable def relIdeal : TwoSidedIdeal Free := TwoSidedIdeal.span (↑relations)

abbrev TreeAlgebra := relIdeal.ringCon.Quotient

private noncomputable def quotient : Free.{u} →ₐ[Ground.{u}] TreeAlgebra :=
  relIdeal.ringCon.mkₐ Ground.{u}

private theorem quotient_surjective : Function.Surjective (quotient : Free.{u} →ₐ[Ground.{u}] TreeAlgebra.{u}) :=
  RingCon.mkₐ_surjective (α := Ground.{u}) relIdeal.ringCon

private theorem rel_mem (r : Relations) : relation r ∈ relIdeal := by
  apply TwoSidedIdeal.subset_span
  change relation r ∈ relations
  classical
  exact Finset.mem_image_of_mem relation (Finset.mem_univ _)

private theorem quotient_rel (r : Relations) : quotient (relation r) = 0 := by
  apply (TwoSidedIdeal.mem_ker _).mp
  change relation r ∈ TwoSidedIdeal.ker relIdeal.ringCon.mk'
  rw [TwoSidedIdeal.ker_ringCon_mk']
  exact rel_mem r

private theorem finitelyPresented : IsFinitelyPresented Ground.{u} TreeAlgebra := by
  refine ⟨5, quotient, relations, quotient_surjective, ?_⟩
  exact TwoSidedIdeal.ker_ringCon_mk' _

private noncomputable def algebraHeight := quotient (FreeAlgebra.ι Ground.{u} hGen)
private noncomputable def algebraDown (i : Child) := quotient (FreeAlgebra.ι Ground.{u} (dGen i))
private noncomputable def algebraUp (i : Child) := quotient (FreeAlgebra.ι Ground.{u} (uGen i))

private theorem rel_zero (r : Relations) :
    rel algebraHeight algebraDown algebraUp r = 0 := by
  have h := quotient_rel r
  rcases r with ((i | i) | (⟨i, j⟩ | b))
  · simpa [relation, rel, algebraHeight, algebraDown] using h
  · simpa [relation, rel, algebraHeight, algebraUp] using h
  · by_cases hij : i = j <;> simpa [relation, rel, algebraDown, algebraUp, hij] using h
  · cases b <;> simpa [relation, rel, algebraHeight, algebraDown, algebraUp] using h

private noncomputable def algebraOps {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : TreeAlgebra.{u} →+* Module.End R M) : TreeOperators R M where
  height := f algebraHeight
  down i := f (algebraDown i)
  up i := f (algebraUp i)
  height_down i := by
    simpa only [rel, map_sub, map_mul, map_zero, sub_eq_zero] using
      congrArg f (rel_zero (.inl (.inl i)))
  height_up i := by
    simpa only [rel, map_sub, map_add, map_mul, map_zero, sub_eq_zero] using
      congrArg f (rel_zero (.inl (.inr i)))
  up_down i j := by
    have h := congrArg f (rel_zero (.inr (.inl (i, j))))
    by_cases hij : i = j <;> simpa [rel, hij, sub_eq_zero] using h
  height_proj := by
    simpa only [rel, map_sub, map_mul, map_zero, sub_eq_zero] using
      congrArg f (rel_zero (.inr (.inr false)))
  proj_height := by
    simpa only [rel, map_sub, map_mul, map_zero, sub_eq_zero] using
      congrArg f (rel_zero (.inr (.inr true)))

private noncomputable def generatorEval {M : Type*} [AddCommGroup M] [Module Ground.{u} M]
    (G : TreeOperators Ground.{u} M) : Generators → Module.End Ground.{u} M :=
  ![G.height, G.down 0, G.down 1, G.up 0, G.up 1]

private theorem eval_hGen {M : Type*} [AddCommGroup M] [Module Ground.{u} M]
    (G : TreeOperators Ground.{u} M) : generatorEval G hGen = G.height := rfl

private theorem eval_dGen {M : Type*} [AddCommGroup M] [Module Ground.{u} M]
    (G : TreeOperators Ground.{u} M) (i : Child) : generatorEval G (dGen i) = G.down i := by
  fin_cases i <;> rfl

private theorem eval_uGen {M : Type*} [AddCommGroup M] [Module Ground.{u} M]
    (G : TreeOperators Ground.{u} M) (i : Child) : generatorEval G (uGen i) = G.up i := by
  fin_cases i <;> rfl

private noncomputable def representation {M : Type*} [AddCommGroup M] [Module Ground.{u} M]
    (G : TreeOperators Ground.{u} M) : TreeAlgebra.{u} →ₐ[Ground.{u}] Module.End Ground.{u} M := by
  let f := FreeAlgebra.lift Ground.{u} (generatorEval G)
  apply relIdeal.ringCon.liftₐ f
  intro a b hab
  change f a = f b
  have hib := (relIdeal.rel_iff a b).mp hab
  have h : relIdeal ≤ TwoSidedIdeal.ker f := by
    apply TwoSidedIdeal.span_le.mpr
    intro r hr
    change r ∈ relations at hr
    classical
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hr
    apply (TwoSidedIdeal.mem_ker _).2
    rcases r with ((i | i) | (⟨i,j⟩ | b))
    · simp [f, relation, rel, eval_hGen, eval_dGen, G.height_down]
    · simp [f, relation, rel, eval_hGen, eval_uGen, G.height_up]
    · by_cases hij : i = j <;>
        simp only [f, relation, rel, Function.comp_apply, map_sub, map_mul,
          FreeAlgebra.lift_ι_apply, eval_dGen, eval_uGen, hij, if_true, if_false,
          map_zero, sub_eq_zero] <;> simpa only [hij, if_true, if_false] using G.up_down i j
    · cases b
      · simp [f, relation, rel, eval_hGen, eval_dGen, eval_uGen, G.height_proj]
      · simp [f, relation, rel, eval_hGen, eval_dGen, eval_uGen, G.proj_height]
  exact sub_eq_zero.mp (by simpa using (TwoSidedIdeal.mem_ker f).mp (h hib))

private theorem rep_gen {M : Type*} [AddCommGroup M] [Module Ground.{u} M]
    (G : TreeOperators Ground.{u} M) (i : Generators) :
    representation G (quotient (FreeAlgebra.ι Ground.{u} i)) = generatorEval G i := by
  simp [representation, quotient]

abbrev Node (n : ℕ) := {w : List Child // w.length ≤ n}

abbrev Model (n : ℕ) := Node n → Ground.{u}

private def root (n : ℕ) : Node n := ⟨[], by simp⟩

private instance (n : ℕ) : Finite (Node n) := by
  let f (w : Node n) : Σ l : Fin (n + 1), Fin l.val → Child :=
    ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, w.val.get⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  have hh := congrArg (fun a : Σ l : Fin (n + 1), Fin l.val → Child => List.ofFn a.2) h
  simpa [f] using hh

private noncomputable instance (n : ℕ) : Fintype (Node n) := Fintype.ofFinite _

private def hApply {n : ℕ} (x : Model.{u} n) (w : Node n) : Ground.{u} :=
  ((n : Ground.{u}) - (w.val.length : Ground.{u})) * x w

private def dApply {n : ℕ} (i : Child) (x : Model.{u} n) (w : Node n) : Ground.{u} :=
  match w with
  | ⟨[], _⟩ => 0
  | ⟨j :: v, h⟩ => if i = j then x ⟨v, by simpa using Nat.le_of_succ_le h⟩ else 0

private def uApply {n : ℕ} (i : Child) (x : Model.{u} n) (w : Node n) : Ground.{u} :=
  if h : (i :: w.val).length ≤ n then x ⟨i :: w.val, h⟩ else 0

private def modelHeight (n : ℕ) : Module.End Ground.{u} (Model.{u} n) where
  toFun := hApply
  map_add' x y := by ext w; exact mul_add _ _ _
  map_smul' c x := by
    funext w
    change ((n : Ground.{u}) - (w.val.length : Ground.{u})) * (c * x w) =
      c * (((n : Ground.{u}) - (w.val.length : Ground.{u})) * x w)
    ring

private def modelDown (n : ℕ) (i : Child) : Module.End Ground.{u} (Model.{u} n) where
  toFun := dApply i
  map_add' x y := by
    funext w
    rcases w with ⟨_ | ⟨j, v⟩, h⟩
    · simp [dApply]
    · by_cases hi : i = j <;> simp [dApply, hi]
  map_smul' c x := by
    funext w
    rcases w with ⟨_ | ⟨j, v⟩, h⟩
    · change 0 = c * 0
      simp
    · by_cases hi : i = j <;> simp [dApply, hi]

private def modelUp (n : ℕ) (i : Child) : Module.End Ground.{u} (Model.{u} n) where
  toFun := uApply i
  map_add' x y := by funext w; simp only [uApply, Pi.add_apply]; split <;> simp
  map_smul' c x := by
    funext w
    change uApply i (c • x) w = c * uApply i x w
    simp only [uApply]
    split
    · rfl
    · simp

private theorem u_d_apply {n : ℕ} (i j : Child) (x : Model.{u} n) (w : Node n) :
    uApply i (dApply j x) w = if i = j ∧ w.val.length < n then x w else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hw : w.val.length < n
    · simp [uApply, dApply, hw]
    · simp [uApply, hw]
  · simp [uApply, dApply, hij, Ne.symm hij]

private def modelOps (n : ℕ) : TreeOperators Ground.{u} (Model.{u} n) where
  height := modelHeight n
  down := modelDown n
  up := modelUp n
  height_down i := by
    apply LinearMap.ext
    intro x
    funext w
    change hApply (dApply i x) w = dApply i (hApply x) w - dApply i x w
    rcases w with ⟨_ | ⟨j, v⟩, h⟩
    · simp [dApply, hApply]
    · by_cases hi : i = j <;> simp [dApply, hApply, hi] <;> ring
  height_up i := by
    apply LinearMap.ext
    intro x
    funext w
    change hApply (uApply i x) w = uApply i (hApply x) w + uApply i x w
    simp only [hApply, uApply]
    split <;> simp <;> ring
  up_down i j := by
    by_cases hij : i = j
    · apply LinearMap.ext
      intro x
      funext w
      rw [if_pos hij]
      change uApply i (dApply j x) w = uApply 0 (dApply 0 x) w
      simp [u_d_apply, hij]
    · apply LinearMap.ext
      intro x
      funext w
      rw [if_neg hij]
      change uApply i (dApply j x) w = 0
      simp [u_d_apply, hij]
  height_proj := by
    apply LinearMap.ext
    intro x
    funext w
    change hApply (fun v => uApply 0 (dApply 0 x) v) w = hApply x w
    simp only [hApply, u_d_apply, true_and]
    split
    · rfl
    · have h : w.val.length = n := by have := w.property; omega
      simp [h]
  proj_height := by
    apply LinearMap.ext
    intro x
    funext w
    change uApply 0 (dApply 0 (hApply x)) w = hApply x w
    simp only [u_d_apply, true_and]
    split
    · rfl
    · have h : w.val.length = n := by have := w.property; omega
      simp [hApply, h]

private noncomputable instance (n : ℕ) : Module TreeAlgebra.{u} (Model.{u} n) :=
  Module.compHom _ (representation (modelOps n)).toRingHom

private theorem model_smul_h (n : ℕ) (x : Model.{u} n) :
    algebraHeight • x = modelHeight n x := by
  change representation (modelOps n) algebraHeight x = _
  rw [algebraHeight, rep_gen, eval_hGen]
  rfl

private theorem model_smul_d (n : ℕ) (i : Child) (x : Model.{u} n) :
    algebraDown i • x = modelDown n i x := by
  change representation (modelOps n) (algebraDown i) x = _
  rw [algebraDown, rep_gen, eval_dGen]
  rfl

private theorem model_smul_u (n : ℕ) (i : Child) (x : Model.{u} n) :
    algebraUp i • x = modelUp n i x := by
  change representation (modelOps n) (algebraUp i) x = _
  rw [algebraUp, rep_gen, eval_uGen]
  rfl

private theorem model_smul_scalar (n : ℕ) (a : Ground.{u}) (x : Model.{u} n) :
    (algebraMap Ground.{u} TreeAlgebra.{u} a) • x = a • x := by
  change (representation (modelOps n) (algebraMap Ground.{u} TreeAlgebra.{u} a)) x = _
  rw [AlgHom.commutes]
  rfl

private theorem toAdd_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module Ground.{u} M] [Module Ground.{u} N] (f : M →ₗ[Ground.{u}] N) (x : M) :
    f.toAddMonoidHom x = f x := rfl

private def toAlgebraLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module TreeAlgebra.{u} M] [Module TreeAlgebra.{u} N] (f : M →+ N)
    (hs : ∀ r : Ground.{u}, ∀ x, f ((algebraMap Ground.{u} TreeAlgebra.{u} r) • x) =
      (algebraMap Ground.{u} TreeAlgebra.{u} r) • f x)
    (hh : ∀ x, f (algebraHeight • x) = algebraHeight • f x)
    (hd : ∀ i x, f (algebraDown i • x) = algebraDown i • f x)
    (hu : ∀ i x, f (algebraUp i • x) = algebraUp i • f x) : M →ₗ[TreeAlgebra.{u}] N where
  __ := f
  map_smul' a x := by
    obtain ⟨a, rfl⟩ := quotient_surjective a
    change f (quotient a • x) = quotient a • f x
    induction a using FreeAlgebra.induction generalizing x with
    | grade0 r => rw [quotient.commutes]; exact hs r x
    | grade1 i =>
      fin_cases i
      · exact hh x
      · exact hd 0 x
      · exact hd 1 x
      · exact hu 0 x
      · exact hu 1 x
    | add a b ha hb => rw [map_add, add_smul, map_add, ha, hb, add_smul]
    | mul a b ha hb => rw [map_mul, mul_smul, ha, hb, mul_smul]

private noncomputable def delta {n : ℕ} (w : Node n) : Model.{u} n := Pi.single w 1

private theorem basis_delta (n : ℕ) (w : Node n) :
    delta w = Pi.basisFun Ground.{u} (Node n) w :=
  (Pi.basisFun_apply _ _ _).symm

private theorem delta_self {n : ℕ} (w : Node n) : delta w w = 1 := by simp [delta]

private theorem model_h_delta {n : ℕ} (w : Node n) :
    modelHeight.{u} n (delta.{u} w) = ((n : Ground.{u}) - (w.val.length : Ground.{u})) • delta.{u} w := by
  funext v
  change ((n : Ground.{u}) - (v.val.length : Ground.{u})) * delta w v = ((n : Ground.{u}) - (w.val.length : Ground.{u})) * delta w v
  by_cases h : v = w <;> simp [delta, Pi.single_apply, h]

private theorem model_d_delta {n : ℕ} (i : Child) (w : Node n) :
    modelDown n i (delta w) =
      if h : w.val.length < n then delta (⟨i :: w.val, Nat.succ_le_of_lt h⟩ : Node n) else 0 := by
  classical
  funext v
  rcases v with ⟨_ | ⟨j, v⟩, hv⟩
  · simp [modelDown, dApply, delta, Pi.single_apply]
    split <;> simp [Subtype.ext_iff]
  · by_cases hi : i = j
    · subst j
      by_cases hw : w.val.length < n
      · simp [modelDown, dApply, delta, Pi.single_apply, hw, Subtype.ext_iff]
      · simp only [dif_neg hw]
        simp only [modelDown, LinearMap.coe_mk, AddHom.coe_mk, dApply, if_pos rfl, Pi.zero_apply]
        have hne : (⟨v, Nat.le_of_succ_le hv⟩ : Node n) ≠ w := by
          intro h
          have he := congrArg (fun z : Node n => z.val.length) h
          simp at hw he hv
          omega
        simp [delta, Pi.single_apply, hne]
    · simp [modelDown, dApply, hi, delta, Pi.single_apply]
      split <;> simp [Subtype.ext_iff, Ne.symm hi]

private theorem model_u_root (n : ℕ) (i : Child) :
    modelUp n i (delta (root n)) = 0 := by
  classical
  funext w
  change uApply i (delta (root n)) w = 0
  simp only [uApply]
  split <;> simp [delta, Pi.single_apply, root, Subtype.ext_iff]

private theorem model_u_delta {n : ℕ} (i j : Child) (w : Node n) (hw : w.val.length < n) :
    modelUp n i (delta (⟨j :: w.val, Nat.succ_le_of_lt hw⟩ : Node n)) =
      if i = j then delta w else 0 := by
  classical
  funext v
  change uApply i _ v = (if i = j then delta w else 0) v
  by_cases hij : i = j
  · subst j
    by_cases hv : v.val.length < n
    · simp [uApply, hv, delta, Pi.single_apply, Subtype.ext_iff]
    · have hne : v ≠ w := fun he => hv (he.symm ▸ hw)
      simp [uApply, hv, delta, Pi.single_apply, hne]
  · simp only [if_neg hij, Pi.zero_apply, uApply]
    split <;> simp [delta, Pi.single_apply, Subtype.ext_iff, hij]

private theorem model_scalar_end (n : ℕ) (e : Module.End TreeAlgebra.{u} (Model.{u} n)) :
    ∀ x : Model.{u} n, e x = (e (delta (root n)) (root n)) • x := by
  classical
  let c := e (delta (root n)) (root n)
  have hroot : e (delta (root n)) = c • delta (root n) := by
    have h := e.map_smul algebraHeight (delta (root n))
    rw [model_smul_h, model_smul_h, model_h_delta] at h
    simp only [root, List.length_nil, Nat.cast_zero, sub_zero] at h
    rw [← model_smul_scalar, e.map_smul, model_smul_scalar] at h
    funext w
    by_cases hw : w = root n
    · subst w
      simp [c, delta_self]
    · have hwpos : 0 < w.val.length := by
        by_contra! hzero
        apply hw
        apply Subtype.ext
        exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hzero)
      have hpoint := congrFun h w
      change (n : Ground.{u}) * e (delta (root n)) w =
        ((n : Ground.{u}) - (w.val.length : Ground.{u})) * e (delta (root n)) w at hpoint
      have hp : (w.val.length : Ground.{u}) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hwpos)
      have hz : (w.val.length : Ground.{u}) * e (delta (root n)) w = 0 := by linarith
      rw [(mul_eq_zero.mp hz).resolve_left hp]
      simp [delta, hw]
  have hdelta (w : Node n) : e (delta w) = c • delta w := by
    obtain ⟨w, hw⟩ := w
    induction w with
    | nil => exact hroot
    | cons i v ih =>
      let w : Node n := ⟨v, Nat.le_of_succ_le hw⟩
      have hlt : w.val.length < n := Nat.lt_of_succ_le hw
      have hd := model_d_delta i w
      rw [dif_pos hlt] at hd
      rw [← hd, ← model_smul_d, e.map_smul, ih w.property]
      simp only [model_smul_d, map_smul]; rfl
  let eQ : Module.End Ground.{u} (Model.{u} n) :=
    { toFun := fun x => e x
      map_add' := e.map_add
      map_smul' := fun r x => by
        change e (r • x) = r • e x
        rw [← model_smul_scalar n r x, ← model_smul_scalar n r (e x)]
        exact e.map_smul (algebraMap Ground.{u} TreeAlgebra.{u} r) x }
  have heQ : eQ = c • (1 : Module.End Ground.{u} (Model.{u} n)) := by
    apply (Pi.basisFun Ground.{u} (Node n)).ext
    intro w
    rw [← basis_delta n w]; exact hdelta w
  intro x
  exact congrArg (fun f : Module.End Ground.{u} (Model.{u} n) => f x) heQ

private theorem modelIndecomp (n : ℕ) : IsIndecomposableModule (ModuleCat.of TreeAlgebra.{u} (Model.{u} n)) := by
  classical
  refine ⟨?_, ?_⟩
  · refine ⟨⟨delta (root n), 0, ?_⟩⟩
    intro h
    change delta (root n) = (0 : Model.{u} n) at h
    have hh : delta (root n) (root n) = (0 : Ground.{u}) := congrFun h (root n)
    rw [delta_self] at hh
    exact one_ne_zero hh
  change ∀ e : Module.End TreeAlgebra.{u} (Model.{u} n), e * e = e → e = 0 ∨ e = 1
  intro e he
  let c := e (delta (root n)) (root n)
  have hc : c * c = c := by
    have h := congrArg (fun f : Module.End TreeAlgebra.{u} (Model.{u} n) => f (delta (root n)) (root n)) he
    change (e (e (delta (root n)))) (root n) = c at h
    rw [model_scalar_end n e (e (delta (root n)))] at h
    exact h
  rcases eq_or_ne c 0 with hc0 | hc0
  · left
    apply LinearMap.ext
    intro x
    rw [model_scalar_end]
    change c • x = 0
    rw [hc0, zero_smul]
  · have hc1 : c = 1 := mul_left_cancel₀ hc0 (hc.trans (mul_one _).symm)
    right
    apply LinearMap.ext
    intro x
    rw [model_scalar_end]
    change c • x = x
    rw [hc1, one_smul]

private theorem modelFinite (n : ℕ) : IsFiniteDimensional Ground.{u} (ModuleCat.of TreeAlgebra.{u} (Model.{u} n)) := by
  change @Module.Finite Ground.{u} (Model.{u} n) _ _
    (Module.compHom (Model.{u} n) (algebraMap Ground.{u} TreeAlgebra.{u}))
  have hm : Module.compHom (Model.{u} n) (algebraMap Ground.{u} TreeAlgebra.{u}) =
      (inferInstance : Module Ground.{u} (Model.{u} n)) := by
    apply Module.ext
    funext r x; exact model_smul_scalar n r x
  exact (congrArg (fun m : Module Ground.{u} (Model.{u} n) => @Module.Finite Ground.{u} (Model.{u} n) _ _ m) hm).mpr
    inferInstance

private theorem model_no_high_weight {n m : ℕ} (hnm : n < m) (x : Model.{u} n)
    (hx : modelHeight n x = (m : Ground.{u}) • x) : x = 0 := by
  funext w
  have h := congrFun hx w
  change ((n : Ground.{u}) - (w.val.length : Ground.{u})) * x w = (m : Ground.{u}) * x w at h
  have hm : (n : Ground.{u}) < m := by exact_mod_cast hnm
  have hz : ((n : Ground.{u}) - (w.val.length : Ground.{u}) - (m : Ground.{u})) * x w = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left (by linarith [Nat.cast_nonneg (α := Ground.{u}) w.val.length])

private theorem model_not_equiv_of_lt {n m : ℕ} (hnm : n < m)
    (e : Model.{u} m ≃ₗ[TreeAlgebra.{u}] Model.{u} n) : False := by
  let w := root m
  have h := e.map_smul algebraHeight (delta w)
  rw [model_smul_h, model_smul_h, model_h_delta] at h
  have hwl : w.val.length = 0 := rfl
  simp only [hwl, Nat.cast_zero, sub_zero] at h
  rw [← model_smul_scalar, e.map_smul, model_smul_scalar] at h
  have hz := model_no_high_weight hnm _ h.symm
  have hd : delta w = 0 := e.injective (hz.trans e.map_zero.symm)
  have hc := congrFun hd w
  simp [delta_self, Pi.zero_apply] at hc

private noncomputable instance rationalModule (M : ModuleCat TreeAlgebra.{u}) : Module Ground.{u} M :=
  Module.compHom M (algebraMap Ground.{u} TreeAlgebra.{u})

private instance rationalComm (M : ModuleCat TreeAlgebra.{u}) : SMulCommClass TreeAlgebra.{u} Ground.{u} M where
  smul_comm a r x := by
    change a • ((algebraMap Ground.{u} TreeAlgebra.{u} r) • x) =
      (algebraMap Ground.{u} TreeAlgebra.{u} r) • (a • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

private noncomputable def ops (M : ModuleCat TreeAlgebra.{u}) : TreeOperators Ground.{u} M :=
  algebraOps (Module.toModuleEnd Ground.{u} M)

private theorem ops_h (M : ModuleCat TreeAlgebra.{u}) (x : M) :
    (ops M).height x = algebraHeight • x := rfl

private theorem ops_d (M : ModuleCat TreeAlgebra.{u}) (i : Child) (x : M) :
    (ops M).down i x = algebraDown i • x := rfl

private theorem ops_u (M : ModuleCat TreeAlgebra.{u}) (i : Child) (x : M) :
    (ops M).up i x = algebraUp i • x := rfl

private theorem spectral (M : ModuleCat TreeAlgebra.{u}) [Nontrivial M]
    (hl : IsFiniteLength (Module.End TreeAlgebra.{u} M) M) :
    (⨆ z : ℤ, (ops M).weight z) = ⊤ ∧
      ∃ n : ℕ, (ops M).weight n ≠ ⊥ ∧
        ∀ z : ℤ, (ops M).weight z ≠ ⊥ → 0 ≤ z ∧ z ≤ n := by
  letI : IsAddTorsionFree M := torsionFree
  let E := Module.End TreeAlgebra.{u} M
  letI : SMulCommClass TreeAlgebra.{u} E M := ⟨fun a e x => (e.map_smul a x).symm⟩
  let G : TreeOperators E M := algebraOps (Module.toModuleEnd E M)
  have ⟨hN, hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hl
  letI : IsNoetherian E M := hN
  letI : IsArtinian E M := hA
  have hmem (z : ℤ) (x : M) : x ∈ G.weight z ↔ x ∈ (ops M).weight z := by
    rw [G.mem_weight, (ops M).mem_weight]
    rfl
  have hne (z : ℤ) : G.weight z ≠ ⊥ ↔ (ops M).weight z ≠ ⊥ := by
    simp only [Submodule.ne_bot_iff]
    exact exists_congr fun x => and_congr_left' (hmem z x)
  refine ⟨?_, ?_⟩
  · apply top_unique
    intro x _
    have hx : x ∈ ⨆ z : ℤ, G.weight z := by rw [G.weight_iSup_eq_top]; exact Submodule.mem_top
    exact Submodule.iSup_induction G.weight
      (motive := fun y => y ∈ ⨆ z : ℤ, (ops M).weight z) hx
      (fun z y hy => (le_iSup (ops M).weight z) ((hmem z y).mp hy))
      (Submodule.zero_mem _) (fun _ _ hy hz => Submodule.add_mem _ hy hz)
  · obtain ⟨n, htop, hbounded⟩ := G.weight_bound
    exact ⟨n, (hne n).mp htop, fun z hz => hbounded z ((hne z).mpr hz)⟩

namespace TreeOperators

variable {M : Type*} [AddCommGroup M] [Module Ground.{u} M]
variable (G : TreeOperators Ground.{u} M)

def climb (G : TreeOperators Ground.{u} M) : List Child → Module.End Ground.{u} M
  | [] => 1
  | i :: w => climb G w * G.up i

def descend (G : TreeOperators Ground.{u} M) : List Child → Module.End Ground.{u} M
  | [] => 1
  | i :: w => G.down i * descend G w

theorem climb_weight (w : List Child) {z : ℤ} {x : M} (hx : x ∈ G.weight z) :
    G.climb w x ∈ G.weight (z + w.length) := by
  induction w generalizing z x with
  | nil => simpa [climb] using hx
  | cons i w ih =>
    have ht := ih (G.up_weight i hx)
    rw [show z + (((i :: w).length : ℕ) : ℤ) = (z+1) + w.length by simp; omega]
    exact ht

theorem descend_weight (w : List Child) {z : ℤ} {x : M} (hx : x ∈ G.weight z) :
    G.descend w x ∈ G.weight (z - w.length) := by
  induction w with
  | nil => simpa [descend] using hx
  | cons i w ih =>
    have ht := G.down_weight i ih
    simpa only [descend, Module.End.mul_apply, List.length_cons, Nat.cast_succ,
      sub_sub] using ht

theorem weight_ext {N : Type*} [AddCommGroup N] [Module Ground.{u} N]
    (hspan : (⨆ z : ℤ, G.weight z) = ⊤)
    (f g : M →ₗ[Ground.{u}] N) (h : ∀ z x, x ∈ G.weight z → f x = g x) : f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ ⨆ z : ℤ, G.weight z := by rw [hspan]; exact Submodule.mem_top
  exact Submodule.iSup_induction G.weight (motive := fun y => f y = g y) hx h
    (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy])

theorem outside_zero {n : ℕ}
    (hb : ∀ z : ℤ, G.weight z ≠ ⊥ → 0 ≤ z ∧ z ≤ n)
    {z : ℤ} {x : M} (hx : x ∈ G.weight z) (ho : z < 0 ∨ n < z) : x = 0 := by
  by_contra h
  have hh := hb z ((Submodule.ne_bot_iff _).mpr ⟨x, hx, h⟩)
  omega

theorem weight_rat {z : ℤ} {x : M} (hx : x ∈ G.weight z) :
    G.height x = (z : Ground.{u}) • x := by
  rw [G.mem_weight.mp hx]
  exact (Int.cast_smul_eq_zsmul Ground.{u} z x).symm

end TreeOperators

private noncomputable def treeInQ (M : ModuleCat TreeAlgebra.{u}) (n : ℕ) (x : M) :
    Model.{u} n →ₗ[Ground.{u}] M :=
  (Pi.basisFun Ground.{u} (Node n)).constr Ground.{u} (fun w => (ops M).descend w.val x)

private theorem treeIn_delta (M : ModuleCat TreeAlgebra.{u}) (n : ℕ) (x : M) (w : Node n) :
    treeInQ M n x (delta w) = (ops M).descend w.val x := by
  rw [show delta w = Pi.basisFun Ground.{u} (Node n) w from (Pi.basisFun_apply _ _ _).symm]
  exact (Pi.basisFun Ground.{u} (Node n)).constr_basis Ground.{u} _ _

set_option maxHeartbeats 450000 in
private noncomputable def treeIn (M : ModuleCat TreeAlgebra.{u}) (n : ℕ) (x : M)
    (hx : x ∈ (ops M).weight n)
    (hb : ∀ z : ℤ, (ops M).weight z ≠ ⊥ → 0 ≤ z ∧ z ≤ n) :
    Model.{u} n →ₗ[TreeAlgebra.{u}] M := by
  letI : IsAddTorsionFree M := torsionFree
  let G := ops M
  let f := treeInQ M n x
  have scalar (r : Ground.{u}) (y : Model.{u} n) : f ((algebraMap Ground.{u} TreeAlgebra.{u} r) • y) =
      (algebraMap Ground.{u} TreeAlgebra.{u} r) • f y := by
    rw [model_smul_scalar]
    exact f.map_smul r y
  apply toAlgebraLinear f.toAddMonoidHom scalar
  · have hh : f.comp (modelHeight n) = G.height.comp f := by
      apply (Pi.basisFun Ground.{u} (Node n)).ext
      intro w
      rw [← basis_delta n w]
      change f (modelHeight n (delta w)) = G.height (f (delta w))
      rw [model_h_delta, map_smul, treeIn_delta]
      rw [G.weight_rat (G.descend_weight w.val hx)]
      push_cast
      rfl
    intro y
    simpa only [LinearMap.comp_apply, toAdd_apply, model_smul_h, ops_h, G] using congrArg (fun t : Model.{u} n →ₗ[Ground.{u}] M => t y) hh
  · intro i
    have hd : f.comp (modelDown n i) = (G.down i).comp f := by
      apply (Pi.basisFun Ground.{u} (Node n)).ext
      intro w
      rw [← basis_delta n w]
      change f (modelDown n i (delta w)) = G.down i (f (delta w))
      rw [model_d_delta, treeIn_delta]
      by_cases hw : w.val.length < n
      · rw [dif_pos hw, treeIn_delta]
        rfl
      · rw [dif_neg hw, map_zero]
        exact (G.outside_zero hb (G.down_weight i (G.descend_weight w.val hx))
          (Or.inl (by omega))).symm
    intro y
    simpa only [LinearMap.comp_apply, toAdd_apply, model_smul_d, ops_d, G] using congrArg (fun t : Model.{u} n →ₗ[Ground.{u}] M => t y) hd
  · intro i
    have hu : f.comp (modelUp n i) = (G.up i).comp f := by
      apply (Pi.basisFun Ground.{u} (Node n)).ext
      intro w
      rw [← basis_delta n w]
      change f (modelUp n i (delta w)) = G.up i (f (delta w))
      rcases w with ⟨_ | ⟨j,v⟩, hw⟩
      · rw [show (⟨[],hw⟩ : Node n) = root n from rfl, model_u_root, map_zero, treeIn_delta]
        exact (G.outside_zero hb (G.up_weight i hx) (Or.inr (by omega))).symm
      · let w : Node n := ⟨v, Nat.le_of_succ_le hw⟩
        have hw' : w.val.length < n := Nat.lt_of_succ_le hw
        have hup := model_u_delta i j w hw'
        change modelUp n i (delta ⟨j :: v, hw⟩) = _ at hup
        rw [hup, treeIn_delta]
        have hcross := congrArg (fun g : Module.End Ground.{u} M => g (G.descend v x)) (G.up_down i j)
        change (G.up i) (G.down j (G.descend v x)) = _ at hcross
        change f (if i = j then delta w else 0) =
          (G.up i) (G.down j (G.descend v x))
        rw [hcross]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij, treeIn_delta, Module.End.mul_apply]
          have hvl : v.length < n := Nat.lt_of_succ_le hw
          exact (G.weight_proj_eq_self (by omega)
            (G.descend_weight v hx)).symm
        · rw [if_neg hij, if_neg hij, map_zero, LinearMap.zero_apply]
    intro y
    simpa only [LinearMap.comp_apply, toAdd_apply, model_smul_u, ops_u, G] using congrArg (fun t : Model.{u} n →ₗ[Ground.{u}] M => t y) hu

private noncomputable def treeOutQ (M : ModuleCat TreeAlgebra.{u}) (n : ℕ) (l : M →ₗ[Ground.{u}] Ground.{u}) :
    M →ₗ[Ground.{u}] Model.{u} n :=
  LinearMap.pi fun w : Node n => l.comp ((ops M).climb w.val)

private noncomputable def treeOut (M : ModuleCat TreeAlgebra.{u}) (n : ℕ)
    (hspan : (⨆ z : ℤ, (ops M).weight z) = ⊤)
    (hb : ∀ z : ℤ, (ops M).weight z ≠ ⊥ → 0 ≤ z ∧ z ≤ n)
    (l : M →ₗ[Ground.{u}] Ground.{u})
    (hl : ∀ z y, z ≠ (n : ℤ) → y ∈ (ops M).weight z → l y = 0) :
    M →ₗ[TreeAlgebra.{u}] Model.{u} n := by
  letI : IsAddTorsionFree M := torsionFree
  let G := ops M
  let f := treeOutQ M n l
  have scalar (r : Ground.{u}) (y : M) : f ((algebraMap Ground.{u} TreeAlgebra.{u} r) • y) =
      (algebraMap Ground.{u} TreeAlgebra.{u} r) • f y := by
    rw [model_smul_scalar]
    exact f.map_smul r y
  apply toAlgebraLinear f.toAddMonoidHom scalar
  · have hh : f.comp G.height = (modelHeight n).comp f := by
      apply G.weight_ext hspan
      intro z y hy
      funext w
      change l (G.climb w.val (G.height y)) =
        ((n : Ground.{u}) - (w.val.length : Ground.{u})) * l (G.climb w.val y)
      rw [G.weight_rat hy, map_smul, map_smul, smul_eq_mul]
      by_cases hz : z + (w.val.length : ℤ) = n
      · have hc : (z : Ground.{u}) = (n : Ground.{u}) - (w.val.length : Ground.{u}) := by exact_mod_cast (by omega : z = (n : ℤ) - w.val.length)
        rw [hc]
      · rw [hl _ _ hz (G.climb_weight w.val hy), mul_zero, mul_zero]
    intro y
    simpa only [LinearMap.comp_apply, toAdd_apply, model_smul_h, ops_h, G] using congrArg (fun t : M →ₗ[Ground.{u}] Model.{u} n => t y) hh
  · intro i
    have hd : f.comp (G.down i) = (modelDown n i).comp f := by
      apply G.weight_ext hspan
      intro z y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      have hz := hb z ((Submodule.ne_bot_iff _).mpr ⟨y, hy, hy0⟩)
      funext w
      change l (G.climb w.val (G.down i y)) = dApply i (f y) w
      rcases w with ⟨_ | ⟨j,v⟩, hw⟩
      · change l (G.down i y) = 0
        exact hl _ _ (by omega) (G.down_weight i hy)
      · have hdw : dApply i (f y) ⟨j :: v, hw⟩ =
            if i = j then l (G.climb v y) else 0 := rfl
        rw [hdw]
        change l (G.climb v (G.up j (G.down i y))) = _
        have hcross := congrArg (fun g : Module.End Ground.{u} M => g y) (G.up_down j i)
        change G.up j (G.down i y) = _ at hcross
        rw [hcross]
        by_cases hij : i = j
        · rw [if_pos hij, if_pos hij.symm, Module.End.mul_apply]
          by_cases hz0 : z = 0
          · have hD := G.outside_zero hb (G.down_weight 0 hy) (Or.inl (by omega))
            have hL := hl _ _ (by simp at hw; omega) (G.climb_weight v hy)
            simp [hD, hL]
          · rw [G.weight_proj_eq_self hz0 hy]
        · rw [if_neg hij, if_neg (Ne.symm hij)]
          simp
    intro y
    simpa only [LinearMap.comp_apply, toAdd_apply, model_smul_d, ops_d, G] using congrArg (fun t : M →ₗ[Ground.{u}] Model.{u} n => t y) hd
  · intro i
    have hu : f.comp (G.up i) = (modelUp n i).comp f := by
      apply G.weight_ext hspan
      intro z y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      have hz := hb z ((Submodule.ne_bot_iff _).mpr ⟨y, hy, hy0⟩)
      funext w
      change l (G.climb w.val (G.up i y)) = uApply i (f y) w
      by_cases hw : (i :: w.val).length ≤ n
      · simp only [uApply, dif_pos hw]
        rfl
      · simp only [uApply, dif_neg hw]
        exact hl _ _ (by simp at hw; omega) (G.climb_weight w.val (G.up_weight i hy))
    intro y
    simpa only [LinearMap.comp_apply, toAdd_apply, model_smul_u, ops_u, G] using congrArg (fun t : M →ₗ[Ground.{u}] Model.{u} n => t y) hu

-- A vector at the highest weight gives a copy of the finite tree module.
-- A functional on that weight space defines the retraction by climbing each path.
private theorem endofiniteIndecompFinite (M : ModuleCat TreeAlgebra.{u})
    (hM : IsIndecomposableModule M)
    (hl : IsFiniteLength (Module.End TreeAlgebra.{u} M) M) :
    IsFiniteDimensional Ground.{u} M := by
  classical
  letI : Nontrivial M := hM.1
  letI : IsAddTorsionFree M := torsionFree
  let G := ops M
  obtain ⟨hspan, n, htop, hb⟩ := spectral M hl
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot htop
  let P := ⨆ z : {z : ℤ // z ≠ (n : ℤ)}, G.weight z.val
  have hdis : Disjoint (G.weight n) P := by
    have h := G.weight_independent (n : ℤ)
    simpa only [P, iSup_subtype] using h
  have hxP : x ∉ P := fun h => hx0 ((Submodule.disjoint_def.mp hdis) x hx h)
  obtain ⟨l, hlx, hlP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxP inferInstance
  let l' : M →ₗ[Ground.{u}] Ground.{u} := (l x)⁻¹ • l
  have hl'x : l' x = 1 := inv_mul_cancel₀ hlx
  have hl' (z : ℤ) (y : M) (hz : z ≠ (n : ℤ)) (hy : y ∈ G.weight z) : l' y = 0 := by
    have hyP : y ∈ P := (le_iSup (fun z : {z : ℤ // z ≠ (n : ℤ)} => G.weight z.val) ⟨z,hz⟩) hy
    have hly : l y ∈ P.map l := Submodule.mem_map_of_mem hyP
    rw [hlP, Submodule.mem_bot] at hly
    simp [l', hly]
  let I := treeIn M n x hx hb
  let O := treeOut M n hspan hb l' hl'
  have hroot : I (delta (root n)) = x := by
    change treeInQ M n x (delta (root n)) = x
    rw [treeIn_delta]
    rfl
  have hrootOut : (O x) (root n) = 1 := hl'x
  have hOI (y : Model.{u} n) : O (I y) = y := by
    have h := model_scalar_end n (O.comp I) y
    change O (I y) = ((O (I (delta (root n)))) (root n)) • y at h
    rwa [hroot, hrootOut, one_smul] at h
  let e : Module.End TreeAlgebra.{u} M := I.comp O
  have he : e * e = e := by
    apply LinearMap.ext
    intro y
    change I (O (I (O y))) = I (O y)
    rw [hOI]
  have hex : e x = x := by
    rw [← hroot]
    change I (O (I (delta (root n)))) = I (delta (root n))
    rw [hOI]
  have he0 : e ≠ 0 := by
    intro heq
    have h := congrArg (fun g : Module.End TreeAlgebra.{u} M => g x) heq
    exact hx0 (hex.symm.trans h)
  have he1 := (hM.2 e he).resolve_left he0
  have hsurj : Function.Surjective (treeInQ M n x) := fun y =>
    ⟨O y, congrArg (fun g : Module.End TreeAlgebra.{u} M => g y) he1⟩
  exact FiniteDimensional.of_surjective _ hsurj

private theorem counterexample
    (h : ∀ (k A : Type u) [Field k] [Infinite k] [Ring A] [Algebra k A],
      IsFinitelyPresented k A →
      (∃ M : ℕ → ModuleCat.{u} A,
        (∀ i, IsFiniteDimensional k (M i) ∧ IsIndecomposableModule (M i)) ∧
        ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[A] M j)) →
      ∃ M : ModuleCat.{u} A, IsIndecomposableModule M ∧
        ¬ IsFiniteDimensional k M ∧ IsFiniteLength (Module.End A M) M) : False := by
  have hseq : ∃ M : ℕ → ModuleCat.{u} TreeAlgebra.{u},
      (∀ i, IsFiniteDimensional Ground.{u} (M i) ∧ IsIndecomposableModule (M i)) ∧
      ∀ i j, i ≠ j → IsEmpty (M i ≃ₗ[TreeAlgebra.{u}] M j) := by
    refine ⟨fun n => ModuleCat.of TreeAlgebra.{u} (Model.{u} n),
      fun n => ⟨modelFinite n, modelIndecomp n⟩, ?_⟩
    intro i j hne
    refine ⟨fun e => ?_⟩
    change Model.{u} i ≃ₗ[TreeAlgebra.{u}] Model.{u} j at e
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact model_not_equiv_of_lt hij e.symm
    · exact model_not_equiv_of_lt hji e
  obtain ⟨M, hi, hn, hl⟩ := @h Ground.{u} TreeAlgebra.{u} _ _ _ _ finitelyPresented hseq
  exact hn (endofiniteIndecompFinite M hi hl)

end GenericModules

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500099.main) :=
  GenericModules.counterexample
