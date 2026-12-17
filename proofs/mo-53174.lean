import OMAStatements.S_mo_53174
import Mathlib

open OMA.S_mo_53174
open scoped Matrix
noncomputable section
namespace MO53174

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

private lemma semisimple [Module.Finite F V] (A : Subalgebra F (Module.End F V))
    [IsSemisimpleModule A V] : IsSemisimpleRing A := by
  let _ : IsArtinianRing A := IsArtinianRing.of_finite F A
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply le_bot_iff.mp
  intro a ha
  change a = 0
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  exact IsSemisimpleModule.jacobson_le_ker A A A V (LinearMap.toSpanSingleton A V v) ha

variable {r : ℕ} {d m : Fin r → ℕ}

private lemma row_mul
    (Z : Π i, Matrix (Fin (d i)) (Fin (m i)) F)
    (i : Fin r) (p j : Fin (d i)) :
    (fun t => (Pi.single (M := fun t => Matrix (Fin (d t)) (Fin (d t)) F)
        i (Matrix.single p j 1) t) * Z t) =
      ∑ k, Z i j k • Pi.single (M := fun t => Matrix (Fin (d t)) (Fin (m t)) F)
        i (Matrix.single p k 1) := by
  funext t
  by_cases h : t = i
  · subst t
    ext a b
    by_cases ha : a = p
    · subst a
      simp [Finset.sum_apply, Matrix.sum_apply, Matrix.single_mul_apply_same,
        Matrix.single_apply]
    · simp [Finset.sum_apply, Matrix.sum_apply, Matrix.single_mul_apply_of_ne _ _ _ _ _ ha,
        Ne.symm ha]
  · simp [Finset.sum_apply, Pi.single_eq_of_ne h]

private lemma commLeft
    (hd : ∀ i, 0 < d i)
    (Φ : V ≃ₗ[F] (Π i, Matrix (Fin (d i)) (Fin (m i)) F))
    {A : Subalgebra F (Module.End F V)}
    (hA : ∀ T : Module.End F V, T ∈ A ↔
      ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F,
        ∀ v i, Φ (T v) i = X i * Φ v i)
    (T : Module.End F V) :
    T ∈ centralizerSubalg A ↔
      ∃ Y : Π i, Matrix (Fin (m i)) (Fin (m i)) F,
        ∀ v i, Φ (T v) i = Φ v i * Y i := by
  rw [centralizerSubalg, Subalgebra.mem_centralizer_iff]
  constructor
  · intro ht
    let p : ∀ i, Fin (d i) := fun i => ⟨0, hd i⟩
    let z (i : Fin r) (k : Fin (m i)) : V :=
      Φ.symm (Pi.single i (Matrix.single (p i) k 1))
    refine ⟨fun i => Matrix.of fun k l => Φ (T (z i k)) i (p i) l, ?_⟩
    intro v i
    ext j l
    let X : Π t, Matrix (Fin (d t)) (Fin (d t)) F :=
      Pi.single i (Matrix.single (p i) j 1)
    let L : Module.End F V :=
      { toFun := fun w => Φ.symm (fun t => X t * Φ w t)
        map_add' := by
          intro u w
          simp [Matrix.mul_add, ← Pi.add_def]
        map_smul' := by
          intro c w
          simp [Matrix.mul_smul, ← Pi.smul_def] }
    have hL (w : V) (t : Fin r) : Φ (L w) t = X t * Φ w t := by simp [L]
    have eq : L v = ∑ k, Φ v i j k • z i k := by
      change Φ.symm (fun t => X t * Φ v t) = _
      rw [show (fun t => X t * Φ v t) = _ from row_mul (Φ v) i (p i) j]
      simp [map_sum, z]
    have ht' : L (T v) = T (L v) :=
      DFunLike.congr_fun (ht L ((hA L).mpr ⟨X, hL⟩)) v
    have e := hL (T v) i
    rw [ht', eq] at e
    have e' := congrArg (fun M => M (p i) l) e
    simpa [map_sum, Finset.sum_apply, Matrix.sum_apply, X, Matrix.single_mul_apply_same,
      Matrix.mul_apply, Matrix.single_apply] using e'.symm
  · rintro ⟨Y, hY⟩ S hS
    obtain ⟨X, hX⟩ := (hA S).mp hS
    apply LinearMap.ext
    intro v
    apply Φ.injective
    funext i
    simp only [Module.End.mul_apply, hX, hY, Matrix.mul_assoc]

variable {A B : Subalgebra F (Module.End F V)}

private lemma swap (h : IsMultiplicityFreePair A B) : IsMultiplicityFreePair B A := by
  obtain ⟨r, d, m, hd, hm, Φ, hA, hB⟩ := h
  let Ψ := Φ.trans (LinearEquiv.piCongrRight fun i =>
    Matrix.transposeLinearEquiv (Fin (d i)) (Fin (m i)) F F)
  have he (v : V) (i : Fin r) : Ψ v i = (Φ v i)ᵀ := rfl
  refine ⟨r, m, d, hm, hd, Ψ, ?_, ?_⟩
  · intro T
    rw [hB]
    constructor
    · rintro ⟨Y, hY⟩
      exact ⟨fun i => (Y i)ᵀ, fun v i => by rw [he, he, hY, Matrix.transpose_mul]⟩
    · rintro ⟨X, hX⟩
      refine ⟨fun i => (X i)ᵀ, fun v i => ?_⟩
      simpa only [he, Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose (hX v i)
  · intro T
    rw [hA]
    constructor
    · rintro ⟨X, hX⟩
      exact ⟨fun i => (X i)ᵀ, fun v i => by rw [he, he, hX, Matrix.transpose_mul]⟩
    · rintro ⟨Y, hY⟩
      refine ⟨fun i => (Y i)ᵀ, fun v i => ?_⟩
      simpa only [he, Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose (hY v i)

private lemma central (h : IsMultiplicityFreePair A B) : centralizerSubalg A = B := by
  obtain ⟨r, d, m, hd, hm, Φ, hA, hB⟩ := h
  exact SetLike.ext fun T => (commLeft hd Φ hA T).trans (hB T).symm

private lemma joint (h : IsMultiplicityFreePair A B) :
    centralizerSubalg (A ⊔ B) = A ⊓ B ∧
    ∀ T U : Module.End F V, T ∈ A ⊓ B → U ∈ A ⊓ B → T * U = U * T := by
  constructor
  · unfold centralizerSubalg
    rw [Subalgebra.centralizer_coe_sup]
    exact (congrArg₂ (· ⊓ ·) (central h) (central (swap h))).trans (inf_comm _ _)
  · intro T U hT hU
    have hu : U ∈ centralizerSubalg A := (central h).symm ▸ hU.2
    exact (Subalgebra.mem_centralizer_iff F).mp hu T hT.1

section Units

variable (ρ : (Π i, Matrix (Fin (d i)) (Fin (d i)) F) →ₐ[F] Module.End F V)
    (p : ∀ i, Fin (d i))

private def unitMap (i : Fin r) (j k : Fin (d i)) : Module.End F V :=
  ρ (Pi.single i (Matrix.single j k 1))

private lemma units_mul (i : Fin r) (j k l : Fin (d i)) :
    unitMap ρ i j k * unitMap ρ i k l = unitMap ρ i j l := by
  unfold unitMap
  rw [← map_mul]
  congr 1
  funext t
  by_cases h : t = i
  · subst t
    simp [Matrix.single_mul_single_same]
  · simp [Pi.single_eq_of_ne h]

private lemma units_orth (i : Fin r) (j k l n : Fin (d i)) (h : k ≠ l) :
    unitMap ρ i j k * unitMap ρ i l n = 0 := by
  unfold unitMap
  rw [← map_mul, ← map_zero ρ]
  congr 1
  funext t
  by_cases ht : t = i
  · subst t
    simp [Matrix.single_mul_single_of_ne _ _ _ _ h]
  · simp [Pi.single_eq_of_ne ht]

private lemma blocks_orth {i t : Fin r} (h : t ≠ i) (j k : Fin (d i)) (l n : Fin (d t)) :
    unitMap ρ i j k * unitMap ρ t l n = 0 := by
  unfold unitMap
  rw [← map_mul, ← map_zero ρ]
  congr 1
  funext s
  by_cases hs : s = i
  · subst s
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp [Pi.single_eq_of_ne hs]

private lemma units_sum :
    (∑ i, ∑ j, unitMap ρ i j j) = 1 := by
  unfold unitMap
  simp only [← map_sum, ← map_one ρ]
  apply congrArg ρ
  funext i
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.sum_single_one]
  · intro t _ h
    simp [Pi.single_eq_of_ne (Ne.symm h)]
  · simp

private def space (i : Fin r) : Submodule F V :=
  LinearMap.range (unitMap ρ i (p i) (p i))

private lemma space_nontriv (hρ : Function.Injective ρ) (i : Fin r) :
    Nontrivial (space ρ p i) := by
  by_contra! h
  have hz : unitMap ρ i (p i) (p i) = 0 := by
    ext v
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨_, v, rfl⟩ : space ρ p i) 0)
  unfold unitMap at hz
  rw [← map_zero ρ] at hz
  have he := congrArg (fun x => x i (p i) (p i)) (hρ hz)
  simp at he

private def coord (i : Fin r) (j : Fin (d i)) : V →ₗ[F] space ρ p i :=
  (unitMap ρ i (p i) j).codRestrict _ fun v =>
    ⟨unitMap ρ i (p i) j v, by rw [← Module.End.mul_apply, units_mul]⟩

private lemma coord_action (X : Π i, Matrix (Fin (d i)) (Fin (d i)) F)
    (v : V) (i : Fin r) (j : Fin (d i)) :
    coord ρ p i j (ρ X v) = ∑ k, X i j k • coord ρ p i k v := by
  have he : unitMap ρ i (p i) j * ρ X = ∑ k, X i j k • unitMap ρ i (p i) k := by
    unfold unitMap
    rw [← map_mul]
    have e := congrArg ρ (row_mul X i (p i) j)
    simp only [map_sum, map_smul] at e
    exact e
  apply Subtype.ext
  rw [Submodule.coe_sum]
  change unitMap ρ i (p i) j (ρ X v) = _
  rw [← Module.End.mul_apply, he, LinearMap.sum_apply]
  rfl

private def unpack : V ≃ₗ[F] (Π i, Fin (d i) → space ρ p i) where
  toFun v i j := coord ρ p i j v
  map_add' u v := by ext i j; simp
  map_smul' c v := by ext i j; simp
  invFun x := ∑ i, ∑ j, unitMap ρ i j (p i) (x i j)
  left_inv v := by
    change (∑ i, ∑ j, unitMap ρ i j (p i) (unitMap ρ i (p i) j v)) = v
    simp only [← Module.End.mul_apply, units_mul, ← LinearMap.sum_apply, units_sum,
      Module.End.one_apply]
  right_inv x := by
    funext i j
    apply Subtype.ext
    change unitMap ρ i (p i) j (∑ t, ∑ k, unitMap ρ t k (p t) (x t k)) = (x i j : V)
    simp only [map_sum, ← Module.End.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [units_mul]
        obtain ⟨v, hv⟩ := (x i j).property
        rw [← hv, ← Module.End.mul_apply, units_mul]
      · intro k _ h
        rw [units_orth _ _ _ _ _ _ (Ne.symm h)]
        rfl
      · simp
    · intro t _ h
      simp [blocks_orth ρ h]
    · simp

private def blocks [Module.Finite F V] :
    V ≃ₗ[F] (Π i, Matrix (Fin (d i)) (Fin (Module.finrank F (space ρ p i))) F) :=
  (unpack ρ p).trans (LinearEquiv.piCongrRight fun i =>
    (LinearEquiv.piCongrRight fun _ : Fin (d i) =>
      (Module.finBasis F (space ρ p i)).equivFun).trans (Matrix.ofLinearEquiv F))

private lemma blocks_action [Module.Finite F V]
    (X : Π i, Matrix (Fin (d i)) (Fin (d i)) F) (v : V) (i : Fin r) :
    blocks ρ p (ρ X v) i = X i * blocks ρ p v i := by
  ext j l
  let b := (Module.finBasis F (space ρ p i)).equivFun
  change b (coord ρ p i j (ρ X v)) l = _
  rw [coord_action, map_sum, Finset.sum_apply, Matrix.mul_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rfl

end Units

private lemma decomp [IsAlgClosed F] [Module.Finite F V]
    (A : Subalgebra F (Module.End F V)) [IsSemisimpleModule A V] :
    IsMultiplicityFreePair A (centralizerSubalg A) := by
  have := semisimple A
  obtain ⟨r, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
  let ρ := A.val.comp e.symm.toAlgHom
  have hρ : Function.Injective ρ := Subtype.val_injective.comp e.symm.injective
  let p : ∀ i, Fin (d i) := fun i => ⟨0, Nat.pos_of_ne_zero (hd i).out⟩
  let m := fun i => Module.finrank F (space ρ p i)
  have pos : ∀ i, 0 < d i := fun i => (p i).isLt
  have hA (T : Module.End F V) : T ∈ A ↔
      ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F,
        ∀ v i, blocks ρ p (T v) i = X i * blocks ρ p v i := by
    constructor
    · intro ht
      refine ⟨e ⟨T, ht⟩, ?_⟩
      have hh : ρ (e ⟨T, ht⟩) = T := by simp [ρ]
      intro v i
      rw [← blocks_action, hh]
    · rintro ⟨X, hX⟩
      have eq : T = ρ X := by
        apply LinearMap.ext
        intro v
        apply (blocks ρ p).injective
        funext i
        rw [hX, blocks_action]
      rw [eq]
      exact (e.symm X).property
  exact ⟨r, d, m, pos, fun i => Module.finrank_pos_iff.mpr (space_nontriv ρ p hρ i),
    blocks ρ p, hA, commLeft pos _ hA⟩

section Regular

variable {G : Type} [Group G] [Fintype G]

private def coeffE (F G : Type) [Field F] [Group G] [Fintype G] :
    MonoidAlgebra F G ≃ₗ[F] (G → F) :=
  (MonoidAlgebra.coeffLinearEquiv F).trans (Finsupp.linearEquivFunOnFinite F F G)

omit [Fintype G] in
private lemma generated
    (μ : MonoidAlgebra F G →ₗ[F] Module.End F (G → F))
    (h1 : μ 1 = 1)
    (hm : ∀ a b, ∃ c, μ c = μ a * μ b)
    {S : Set (Module.End F (G → F))}
    (hS : S = Set.range (fun g => μ (MonoidAlgebra.single g 1)))
    (T : Module.End F (G → F)) :
    T ∈ Algebra.adjoin F S ↔ ∃ x, μ x = T := by
  subst S
  constructor
  · intro ht
    induction ht using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      exact ⟨_, rfl⟩
    | algebraMap c =>
      exact ⟨c • 1, by rw [map_smul, h1, Algebra.algebraMap_eq_smul_one]⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add μ x y⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact hm x y
  · rintro ⟨x, rfl⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single g c =>
      rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : F) by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul]
      apply Subalgebra.smul_mem
      apply Algebra.subset_adjoin
      exact ⟨g, rfl⟩

private lemma leftSpec (T : Module.End F (G → F)) :
    T ∈ leftRegSubalg F G ↔
      ∃ x : MonoidAlgebra F G, ∀ f,
        (coeffE F G).symm (T f) = x * (coeffE F G).symm f := by
  let e := coeffE F G
  let μ := e.conj.toLinearMap.comp (LinearMap.mul F (MonoidAlgebra F G))
  have app (a : MonoidAlgebra F G) (f : G → F) : μ a f = e (a * e.symm f) := rfl
  have h1 : μ 1 = 1 := by ext f g; simp [app]
  have hm (a b) : ∃ c, μ c = μ a * μ b := by
    refine ⟨a * b, ?_⟩
    ext f g
    simp [app, mul_assoc]
  have hS : Set.range (leftTrans (F := F) (G := G)) =
      Set.range (fun g => μ (MonoidAlgebra.single g 1)) := by
    congr 1
    funext g
    ext f t
    rw [app]
    change f (g⁻¹ * t) = (MonoidAlgebra.single g 1 * e.symm f).coeff t
    rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
    exact (congrFun (e.apply_symm_apply f) _).symm
  rw [leftRegSubalg, generated μ h1 hm hS]
  apply exists_congr
  intro x
  exact ⟨fun h f => by rw [← h, app]; exact e.symm_apply_apply _,
    fun h => LinearMap.ext fun f => (e.eq_symm_apply.mp (h f).symm)⟩

private lemma rightSpec (T : Module.End F (G → F)) :
    T ∈ rightRegSubalg F G ↔
      ∃ x : MonoidAlgebra F G, ∀ f,
        (coeffE F G).symm (T f) = (coeffE F G).symm f * x := by
  let e := coeffE F G
  let μ := e.conj.toLinearMap.comp (LinearMap.mul F (MonoidAlgebra F G)).flip
  have app (a : MonoidAlgebra F G) (f : G → F) : μ a f = e (e.symm f * a) := rfl
  have h1 : μ 1 = 1 := by ext f g; simp [app]
  have hm (a b) : ∃ c, μ c = μ a * μ b := by
    refine ⟨b * a, ?_⟩
    ext f g
    simp [app, mul_assoc]
  have ht (g : G) : μ (MonoidAlgebra.single g 1) = rightTrans (F := F) g⁻¹ := by
    ext f t
    rw [app]
    change (e.symm f * MonoidAlgebra.single g 1).coeff t = f (t * g⁻¹)
    rw [MonoidAlgebra.coeff_mul_single_apply, mul_one]
    exact congrFun (e.apply_symm_apply f) _
  have hS : Set.range (rightTrans (F := F) (G := G)) =
      Set.range (fun g => μ (MonoidAlgebra.single g 1)) := by
    ext T
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g⁻¹, by simp only [ht, inv_inv]⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g⁻¹, (ht g).symm⟩
  rw [rightRegSubalg, generated μ h1 hm hS]
  apply exists_congr
  intro x
  exact ⟨fun h f => by rw [← h, app]; exact e.symm_apply_apply _,
    fun h => LinearMap.ext fun f => (e.eq_symm_apply.mp (h f).symm)⟩

end Regular

end MO53174

open MO53174

theorem OMA.solution : type_of% @OMA.S_mo_53174.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F V _ _ _ _ _ A h
    have hp := decomp A
    exact ⟨hp, central (swap hp)⟩
  · intro F V _ _ _ A B h
    exact ⟨central h, central (swap h)⟩
  · intro F V _ _ _ A B h
    exact joint h
  · intro F G _ _ _ _ _
    have : NeZero (Nat.card G : F) := by
      rw [Nat.card_eq_fintype_card]
      exact ⟨(isUnit_of_invertible (Fintype.card G : F)).ne_zero⟩
    have : Module.Finite F (MonoidAlgebra F G) := Module.Finite.equiv (coeffE F G).symm
    obtain ⟨r, d, hd, ⟨e⟩⟩ :=
      IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F (MonoidAlgebra F G)
    let Φ := (coeffE F G).symm.trans e.toLinearEquiv
    have hL (T : Module.End F (G → F)) : T ∈ leftRegSubalg F G ↔
        ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F,
          ∀ f i, Φ (T f) i = X i * Φ f i := by
      rw [leftSpec]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨e x, fun f i => ?_⟩
        exact congrFun ((congrArg e (hx f)).trans (map_mul e _ _)) i
      · rintro ⟨X, hX⟩
        refine ⟨e.symm X, fun f => e.injective ?_⟩
        rw [map_mul, e.apply_symm_apply]
        exact funext (hX f)
    have hR (T : Module.End F (G → F)) : T ∈ rightRegSubalg F G ↔
        ∃ Y : Π i, Matrix (Fin (d i)) (Fin (d i)) F,
          ∀ f i, Φ (T f) i = Φ f i * Y i := by
      rw [rightSpec]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨e x, fun f i => ?_⟩
        exact congrFun ((congrArg e (hx f)).trans (map_mul e _ _)) i
      · rintro ⟨Y, hY⟩
        refine ⟨e.symm Y, fun f => e.injective ?_⟩
        rw [map_mul, e.apply_symm_apply]
        exact funext (hY f)
    have pos : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd i).out
    have hp : IsMultiplicityFreePair (leftRegSubalg F G) (rightRegSubalg F G) :=
      ⟨r, d, d, pos, pos, Φ, hL, hR⟩
    refine ⟨central hp, central (swap hp), r, d, pos, ?_, Φ, hL, hR⟩
    simpa [Module.finrank_pi_fintype, Module.finrank_matrix, pow_two] using
      Φ.finrank_eq.symm
