import OMAStatements.S_mo_450292

open OMA.S_mo_450292
open scoped TensorProduct

namespace GSProof

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (H : BialgebraR R M) (f : M →ₗ[R] M)

def Laws (m : M →ₗ[R] M →ₗ[R] M) (D : M →ₗ[R] M ⊗[R] M) : Prop :=
  (∀ x y z, H.mul (m x y) z + m (H.mul x y) z =
    H.mul x (m y z) + m x (H.mul y z)) ∧
  (∀ x y, H.comul (m x y) + D (H.mul x y) =
    tensorMul H.mul H.mul (H.comul x) (D y) +
    tensorMul H.mul H.mul (D x) (H.comul y) +
    tensorMul m H.mul (H.comul x) (H.comul y) +
    tensorMul H.mul m (H.comul x) (H.comul y)) ∧
  (∀ x, TensorProduct.assoc R M M M
    (TensorProduct.map H.comul LinearMap.id (D x) +
      TensorProduct.map D LinearMap.id (H.comul x)) =
    TensorProduct.map LinearMap.id H.comul (D x) +
      TensorProduct.map LinearMap.id D (H.comul x))

lemma ker_iff (m : M →ₗ[R] M →ₗ[R] M) (D : M →ₗ[R] M ⊗[R] M) :
    gsDiff2 H (m, D) = 0 ↔ Laws H m D := by
  have aux (a b c d : M) : a - b + c - d = 0 ↔ d + b = a + c := by
    rw [sub_add_eq_add_sub, sub_sub, sub_eq_zero, add_comm b d, eq_comm]
  change ((hochschildDiff2 H m, mixedDiff2 H (m, D), cartierDiff2 H D) =
    (0, 0, 0)) ↔ _
  simp only [Prod.mk.injEq, LinearMap.ext_iff, LinearMap.zero_apply, hochschildDiff2,
    mixedDiff2, cartierDiff2, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Laws, aux, sub_sub,
    sub_eq_zero, add_assoc]

lemma def_iff (m : M →ₗ[R] M →ₗ[R] M) (D : M →ₗ[R] M ⊗[R] M) :
    IsFirstOrderBialgDef H m D ↔ (m, D) ∈ LinearMap.ker (gsDiff2 H) := by
  rw [LinearMap.mem_ker, ker_iff]
  simp only [IsFirstOrderBialgDef, Prod.forall, Prod.mk.injEq, map_add, LinearMap.add_apply,
    H.mul_assoc, H.comul_coassoc, H.bialg_compat, true_and, Laws, add_assoc, add_right_inj]
  constructor
  · rintro ⟨ha, hc, hb⟩
    exact ⟨fun x y z => by simpa using ha x 0 y 0 z 0,
      fun x y => by simpa using hb x 0 y 0, fun x => hc x 0⟩
  · rintro ⟨ha, hb, hc⟩
    refine ⟨?_, fun x _ => hc x, ?_⟩
    · intro x u y v z w
      rw [ha, add_left_comm]
    · intro x u y v
      rw [hb, add_left_comm]

def T : M ⊗[R] M →ₗ[R] M ⊗[R] M :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f

lemma dmul (x y : M) : (gsDiff1 H f).1 x y =
    f (H.mul x y) - H.mul x (f y) - H.mul (f x) y := rfl

lemma dcomul (x : M) : (gsDiff1 H f).2 x = T f (H.comul x) - H.comul (f x) := rfl

lemma tensor_rule (u v : M ⊗[R] M) :
    T f (tensorMul H.mul H.mul u v) =
      tensorMul H.mul H.mul u (T f v) + tensorMul H.mul H.mul (T f u) v +
      tensorMul (gsDiff1 H f).1 H.mul u v + tensorMul H.mul (gsDiff1 H f).1 u v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]; abel
    | tmul c d =>
      have pure (p q : M →ₗ[R] M →ₗ[R] M) (x y z w : M) :
          tensorMul p q (x ⊗ₜ[R] y) (z ⊗ₜ[R] w) = p x z ⊗ₜ[R] q y w := rfl
      simp only [pure, T, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_add, dmul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel

def TL : (M ⊗[R] M) ⊗[R] M →ₗ[R] (M ⊗[R] M) ⊗[R] M :=
  TensorProduct.map (T f) LinearMap.id + TensorProduct.map LinearMap.id f

def TR : M ⊗[R] (M ⊗[R] M) →ₗ[R] M ⊗[R] (M ⊗[R] M) :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id (T f)

lemma assoc_rule :
    (TensorProduct.assoc R M M M).toLinearMap.comp (TL f) =
    (TR f).comp (TensorProduct.assoc R M M M).toLinearMap := by
  apply TensorProduct.ext_threefold
  intro a b c
  simp only [TL, TR, LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, T,
    LinearMap.id_apply, TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, add_assoc]

lemma left_rule (u : M ⊗[R] M) :
    TensorProduct.map H.comul LinearMap.id (T f u) +
      TensorProduct.map (gsDiff1 H f).2 LinearMap.id u =
    TL f (TensorProduct.map H.comul LinearMap.id u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ← ha, ← hb]; abel
  | tmul a b =>
    simp only [TL, T, LinearMap.add_apply, TensorProduct.map_tmul, map_add, LinearMap.id_apply,
      dcomul, TensorProduct.sub_tmul]
    abel

lemma right_rule (u : M ⊗[R] M) :
    TensorProduct.map LinearMap.id H.comul (T f u) +
      TensorProduct.map LinearMap.id (gsDiff1 H f).2 u =
    TR f (TensorProduct.map LinearMap.id H.comul u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ← ha, ← hb]; abel
  | tmul a b =>
    simp only [TR, T, LinearMap.add_apply, TensorProduct.map_tmul, map_add, LinearMap.id_apply,
      dcomul, TensorProduct.tmul_sub]
    abel

lemma square_zero : gsDiff2 H (gsDiff1 H f) = 0 := by
  apply (ker_iff H (gsDiff1 H f).1 (gsDiff1 H f).2).2
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    simp only [dmul, map_sub, LinearMap.sub_apply, H.mul_assoc]
    abel
  · intro x y
    simp only [dmul, dcomul, map_sub, LinearMap.sub_apply, H.bialg_compat, tensor_rule]
    abel
  · intro x
    rw [dcomul, map_sub, map_sub, sub_add_eq_add_sub, sub_add_eq_add_sub,
      left_rule, right_rule, map_sub, H.comul_coassoc]
    have h := DFunLike.congr_fun (assoc_rule f)
      (TensorProduct.map H.comul LinearMap.id (H.comul x))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, H.comul_coassoc] at h
    rw [h]

lemma gauge (d e : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] M ⊗[R] M)) :
    AreGaugeEquiv H d e ↔ e - d ∈ LinearMap.range (gsDiff1 H) := by
  change _ ↔ ∃ f, gsDiff1 H f = e - d
  unfold AreGaugeEquiv
  dsimp only
  apply exists_congr
  intro g
  have aux {A : Type} [AddCommGroup A] (a b c d : A) :
      a - b = c - d ↔ d + a = b + c := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm d, add_comm b]
  simp only [Prod.forall, map_add, LinearMap.add_apply, true_and,
    Prod.ext_iff, LinearMap.ext_iff, Prod.fst_sub, Prod.snd_sub, LinearMap.sub_apply,
    dmul, dcomul, T, sub_sub, aux, add_assoc, add_right_inj]
  constructor
  · rintro ⟨hm, hc⟩
    exact ⟨fun x y => by simpa using hm x 0 y 0, fun x => hc x 0⟩
  · rintro ⟨hm, hc⟩
    refine ⟨?_, fun x _ => hc x⟩
    intro x u y v
    rw [hm, add_left_comm]

lemma classes (d e : LinearMap.ker (gsDiff2 H)) :
    (⟨(LinearMap.range (gsDiff1 H)).mkQ d.1, Submodule.mem_map_of_mem d.2⟩ :
      GSCohomology2 H) =
      ⟨(LinearMap.range (gsDiff1 H)).mkQ e.1, Submodule.mem_map_of_mem e.2⟩ ↔
    AreGaugeEquiv H d.1 e.1 := by
  unfold GSCohomology2
  rw [gauge, Subtype.mk.injEq, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]

lemma example_def (A : Type) [CommRing A] [Nontrivial A] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M) (H : BialgebraR A M)
      (D : M →ₗ[A] M ⊗[A] M),
      IsFirstOrderBialgDef H 0 D ∧ ¬ AreGaugeEquiv H (0, 0) (0, D) := by
  let B : BialgebraR A A :=
    { mul := 0
      mul_assoc := by intros; simp
      comul := 0
      comul_coassoc := by intros; simp
      bialg_compat := by intros; simp }
  let D := (TensorProduct.lid A A).symm.toLinearMap
  refine ⟨A, inferInstance, inferInstance, B, D, ?_, ?_⟩
  · simp [IsFirstOrderBialgDef, B, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
  · rw [gauge]
    rintro ⟨g, hg⟩
    have h := DFunLike.congr_fun (congrArg Prod.snd hg) (1 : A)
    simp only [dcomul, Prod.snd_sub, sub_zero] at h
    have h0 : D 1 = 0 := by simpa [B] using h.symm
    exact one_ne_zero ((TensorProduct.lid A A).symm.injective
      (h0.trans (map_zero (TensorProduct.lid A A).symm).symm))

end GSProof

open GSProof

theorem OMA.solution : type_of% @OMA.S_mo_450292.main :=
  ⟨fun _ _ _ _ _ H f => square_zero H f,
   fun _ _ _ _ _ H => def_iff H,
   fun _ _ _ _ _ H => gauge H,
   fun _ _ _ _ _ H => classes H,
   fun A _ _ => example_def A⟩
