import OMAStatements.S_mo_260441
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

namespace OMA.WeightProof

open OMA.S_mo_260441
open scoped BigOperators

noncomputable section

variable {d n : ℕ} {μ : Fin n → ℕ}

private abbrev P (a : ℕ) := Equiv.Perm (Fin a)

private theorem pref_mono (μ : Fin n → ℕ) : Monotone (prefixSum μ) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hab⟩

private theorem pref_succ (μ : Fin n → ℕ) (i : Fin n) :
    prefixSum μ (i.val + 1) = prefixSum μ i.val + μ i := by
  unfold prefixSum
  rw [show (Finset.univ.filter fun j : Fin n => j.val < i.val + 1) =
      insert i (Finset.univ.filter fun j : Fin n => j.val < i.val) by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega]
  rw [Finset.sum_insert (by simp), Nat.add_comm]

private theorem pref_full (μ : Fin n → ℕ) : prefixSum μ n = ∑ i, μ i := by
  unfold prefixSum
  congr 1
  ext i
  simp

private theorem card_less (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => j.val < i.val).card = i.val := by
  trans (Finset.univ : Finset (Fin i.val)).card
  swap
  · simp
  refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
  · simp
  · intro j _ k _ h
    exact Fin.ext (congrArg (fun x : Fin i.val => x.val) h)
  · intro j _
    exact ⟨⟨j.val, j.isLt.trans i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩

private theorem canon_interval (hμ : (∑ i, μ i) = d) (t : Fin d) (i : Fin n)
    (lo : prefixSum μ i.val ≤ t.val) (hi : t.val < prefixSum μ (i.val + 1)) :
    canonWordFun μ hμ t = i := by
  apply Fin.ext
  change (Finset.univ.filter fun j : Fin n => prefixSum μ (j.val + 1) ≤ t.val).card = i.val
  rw [show (Finset.univ.filter fun j : Fin n => prefixSum μ (j.val + 1) ≤ t.val) =
      (Finset.univ.filter fun j : Fin n => j.val < i.val) by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hn
      have hh := pref_mono μ (show i.val + 1 ≤ j.val + 1 by omega)
      omega
    · intro h
      exact (pref_mono μ (show j.val + 1 ≤ i.val by omega)).trans lo]
  exact card_less i

private theorem canon_bounds (hμ : (∑ i, μ i) = d) (t : Fin d) :
    prefixSum μ (canonWordFun μ hμ t).val ≤ t.val ∧
      t.val < prefixSum μ ((canonWordFun μ hμ t).val + 1) := by
  have hex : ∃ k, t.val < prefixSum μ k := ⟨n, by rw [pref_full, hμ]; exact t.isLt⟩
  have hp := Nat.find_spec hex
  have hn : Nat.find hex ≤ n := Nat.find_min' hex (by rw [pref_full, hμ]; exact t.isLt)
  have hz : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hp
    simp [prefixSum] at hp
  let i : Fin n := ⟨Nat.find hex - 1, by omega⟩
  have hi : i.val + 1 = Nat.find hex := by dsimp [i]; omega
  have lo : prefixSum μ i.val ≤ t.val := by
    apply Nat.le_of_not_gt
    exact Nat.find_min hex (by omega)
  have hh : t.val < prefixSum μ (i.val + 1) := hi ▸ hp
  rw [canon_interval hμ t i lo hh]
  exact ⟨lo, hh⟩

private theorem canon_content (hμ : (∑ i, μ i) = d) :
    wordContent (canonWordFun μ hμ) = μ := by
  funext i
  unfold wordContent
  trans (Finset.univ : Finset (Fin (μ i))).card
  swap
  · simp
  have hi : prefixSum μ (i.val + 1) ≤ d := by
    rw [← hμ, ← pref_full]
    exact pref_mono μ i.isLt
  have hb (t : Fin d) (ht : t ∈ Finset.univ.filter fun t => canonWordFun μ hμ t = i) :
      prefixSum μ i.val ≤ t.val ∧ t.val < prefixSum μ i.val + μ i := by
    have h := canon_bounds hμ t
    rw [(Finset.mem_filter.mp ht).2, pref_succ] at h
    exact h
  refine Finset.card_bij (fun t ht => ⟨t.val - prefixSum μ i.val, by have := hb t ht; omega⟩) ?_ ?_ ?_
  · simp
  · intro t ht u hu h
    have he := congrArg Fin.val h
    have h1 := (hb t ht).1
    have h2 := (hb u hu).1
    exact Fin.ext (by dsimp at he; omega)
  · intro j _
    let t : Fin d := ⟨prefixSum μ i.val + j.val, by
      rw [pref_succ] at hi
      have := j.isLt
      omega⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, canon_interval hμ t i ?_ ?_⟩, Fin.ext (by simp [t])⟩
    · dsimp [t]; omega
    · rw [pref_succ]; exact Nat.add_lt_add_left j.isLt _

private def baseWord (hμ : (∑ i, μ i) = d) : WeightWord (d := d) μ :=
  ⟨canonWordFun μ hμ, canon_content hμ⟩

private theorem content_pos (w : WeightWord (d := d) μ) (t : Fin d) : 0 < μ (w.val t) := by
  rw [← congrFun w.property (w.val t)]
  exact Finset.card_pos.mpr ⟨t, by simp⟩

private def fiberRank (w : WeightWord (d := d) μ) (i : Fin n) :
    {t : Fin d // w.val t = i} ≃ Fin (μ i) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype]
    exact congrFun w.property i)

private def wordPerm (v w : WeightWord (d := d) μ) : P d :=
  ((Equiv.sigmaFiberEquiv w.val).symm.trans
    (Equiv.sigmaCongrRight fun i => (fiberRank w i).trans (fiberRank v i).symm)).trans
    (Equiv.sigmaFiberEquiv v.val)

private theorem wordPerm_spec (v w : WeightWord (d := d) μ) (t : Fin d) :
    v.val (wordPerm v w t) = w.val t :=
  ((fiberRank v (w.val t)).symm (fiberRank w (w.val t) ⟨t, rfl⟩)).property

private def letters (σ : WeightStab μ) : Equiv.Perm (Σ i : Fin n, Fin (μ i)) where
  toFun x := ⟨σ.val x.1, Fin.cast (σ.property x.1).symm x.2⟩
  invFun x := ⟨(σ⁻¹ : WeightStab μ).val x.1, Fin.cast ((σ⁻¹ : WeightStab μ).property x.1).symm x.2⟩
  left_inv := by
    rintro ⟨i, j⟩
    apply Sigma.ext
    · change σ.val.symm (σ.val i) = i
      simp
    · exact (Fin.heq_ext_iff (by congr 1; simp)).2 rfl
  right_inv := by
    rintro ⟨i, j⟩
    apply Sigma.ext
    · change σ.val (σ.val.symm i) = i
      simp
    · exact (Fin.heq_ext_iff (by congr 1; simp)).2 rfl

private def indexed (v : WeightWord (d := d) μ) : Fin d ≃ Σ i : Fin n, Fin (μ i) :=
  (Equiv.sigmaFiberEquiv v.val).symm.trans (Equiv.sigmaCongrRight (fiberRank v))

private theorem indexed_fst (v : WeightWord (d := d) μ) (t : Fin d) :
    (indexed v t).1 = v.val t := rfl

private def liftPerm (v : WeightWord (d := d) μ) (σ : WeightStab μ) : P d :=
  ((indexed v).trans (letters σ)).trans (indexed v).symm

private theorem lift_spec (v : WeightWord (d := d) μ) (σ : WeightStab μ) (t : Fin d) :
    v.val (liftPerm v σ t) = σ.val (v.val t) := by
  rw [← indexed_fst v (liftPerm v σ t)]
  change (indexed v ((indexed v).symm (letters σ (indexed v t)))).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem lift_one (v : WeightWord (d := d) μ) : liftPerm v 1 = 1 := by
  apply Equiv.ext
  intro t
  apply (indexed v).injective
  simp only [liftPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply Sigma.ext
  · rfl
  · exact (Fin.heq_ext_iff (by congr 1)).2 rfl

private theorem lift_mul (v : WeightWord (d := d) μ) (σ τ : WeightStab μ) :
    liftPerm v (σ * τ) = liftPerm v σ * liftPerm v τ := by
  apply Equiv.ext
  intro t
  apply (indexed v).injective
  simp only [Equiv.Perm.mul_apply, liftPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
  apply Sigma.ext
  · rfl
  · exact (Fin.heq_ext_iff (by congr 1)).2 rfl

private theorem pos_unique (v : WeightWord (d := d) μ) {σ τ : PosPartStab μ}
    (h : ∀ t, σ.val.val (v.val t) = τ.val.val (v.val t)) : σ = τ := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : μ i = 0
  · exact (σ.property i hi).trans (τ.property i hi).symm
  · have hc : 0 < wordContent v.val i := by
      rw [congrFun v.property i]
      omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hc
    have he := (Finset.mem_filter.mp ht).2
    simpa only [he] using h t

variable (hμ : (∑ i, μ i) = d)

private def projection : WreathNormalizer μ hμ →* PosPartStab μ where
  toFun g := Classical.choose g.property
  map_one' := by
    apply pos_unique (baseWord hμ)
    exact fun t => (Classical.choose_spec (1 : WreathNormalizer μ hμ).property t).symm
  map_mul' g h := by
    apply pos_unique (baseWord hμ)
    intro t
    change _ = (Classical.choose g.property).val.val ((Classical.choose h.property).val.val _)
    exact (Classical.choose_spec (g * h).property t).symm.trans
      ((Classical.choose_spec g.property (h.val t)).trans
        (congrArg (Classical.choose g.property).val.val (Classical.choose_spec h.property t)))

private theorem projection_spec (g : WreathNormalizer μ hμ) (t : Fin d) :
    canonWordFun μ hμ (g.val t) = (projection hμ g).val.val (canonWordFun μ hμ t) :=
  Classical.choose_spec g.property t

private def sectionHom : PosPartStab μ →* WreathNormalizer μ hμ where
  toFun σ := ⟨liftPerm (baseWord hμ) σ.val, ⟨σ, lift_spec (baseWord hμ) σ.val⟩⟩
  map_one' := Subtype.ext (lift_one _)
  map_mul' σ τ := Subtype.ext (lift_mul _ σ.val τ.val)

private theorem projection_section (σ : PosPartStab μ) :
    projection hμ (sectionHom hμ σ) = σ := by
  apply pos_unique (baseWord hμ)
  intro t
  exact (projection_spec hμ (sectionHom hμ σ) t).symm.trans (lift_spec (baseWord hμ) σ.val t)

private theorem projection_ker (g : WreathNormalizer μ hμ) :
    projection hμ g = 1 ↔ g.val ∈ YoungSubgroup μ hμ := by
  constructor
  · intro h t
    have ht := projection_spec hμ g t
    rw [h] at ht
    exact ht
  · intro h
    apply pos_unique (baseWord hμ)
    exact fun t => (projection_spec hμ g t).symm.trans (h t)

variable {K : Type} [Field K] {lam : Partition d}

private theorem specht_one (x : SpechtModule K lam) : spechtAct K lam 1 x = x := by
  apply Subtype.ext
  funext g
  simp [spechtAct, leftRegAct]

private theorem specht_mul (g h : P d) (x : SpechtModule K lam) :
    spechtAct K lam (g * h) x = spechtAct K lam g (spechtAct K lam h x) := by
  apply Subtype.ext
  funext t
  simp [spechtAct, leftRegAct, mul_assoc]

private def spechtLin (g : P d) : SpechtModule K lam →ₗ[K] SpechtModule K lam where
  toFun := spechtAct K lam g
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem weight_eval (φ : WeightSpace K lam μ) (g : P d)
    (x : SpechtModule K lam) (v w : WeightWord (d := d) μ)
    (h : ∀ t, v.val (g t) = w.val t) :
    φ.val (spechtAct K lam g x) v = φ.val x w := by
  rw [φ.property g x]
  apply congrArg (φ.val x)
  exact Subtype.ext (funext h)

private theorem eval_W (φ : WeightSpace K lam μ) (σ : WeightStab μ)
    (v : WeightWord (d := d) μ) (g : P d)
    (h : ∀ t, v.val (g t) = (σ⁻¹ : WeightStab μ).val (v.val t))
    (x : SpechtModule K lam) :
    (weightSpaceAct K σ φ).val x v = φ.val (spechtAct K lam g x) v := by
  symm
  exact weight_eval φ g x v _ h

private abbrev Invariant (v : WeightWord (d := d) μ) :
    Submodule K (SpechtModule K lam →ₗ[K] K) where
  carrier := {f | ∀ g : P d, (∀ t, v.val (g t) = v.val t) →
    ∀ x, f (spechtAct K lam g x) = f x}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb g hg x := by simp [ha g hg x, hb g hg x]
  smul_mem' c _ ha g hg x := by simp [ha g hg x]

private theorem reconstruct_eval (v : WeightWord (d := d) μ)
    (α : Invariant (K := K) (lam := lam) v) (w : WeightWord (d := d) μ)
    (g h : P d) (hg : ∀ t, v.val (g t) = w.val t) (hh : ∀ t, v.val (h t) = w.val t)
    (x : SpechtModule K lam) :
    α.val (spechtAct K lam g x) = α.val (spechtAct K lam h x) := by
  have hs : ∀ t, v.val ((g * h⁻¹) t) = v.val t := by
    intro t
    rw [Equiv.Perm.mul_apply, hg, ← hh]
    change v.val (h (h.symm t)) = v.val t
    rw [Equiv.apply_symm_apply]
  have he := α.property (g * h⁻¹) hs (spechtAct K lam h x)
  rw [← specht_mul, inv_mul_cancel_right] at he
  exact he

private def reconstruct (v : WeightWord (d := d) μ)
    (α : Invariant (K := K) (lam := lam) v) : WeightSpace K lam μ :=
  ⟨{ toFun := fun x w => α.val (spechtAct K lam (wordPerm v w) x)
     map_add' := fun x y => by
       funext w
       exact (α.val.comp (spechtLin (wordPerm v w))).map_add x y
     map_smul' := fun c x => by
       funext w
       exact (α.val.comp (spechtLin (wordPerm v w))).map_smul c x },
   fun g x => by
     funext w
     change α.val (spechtAct K lam (wordPerm v w) (spechtAct K lam g x)) =
       α.val (spechtAct K lam (wordPerm v _) x)
     rw [← specht_mul]
     apply reconstruct_eval v α _ _ _ _ (wordPerm_spec _ _)
     intro t
     exact wordPerm_spec v w (g t)⟩

private def evaluate (v : WeightWord (d := d) μ) :
    WeightSpace K lam μ ≃ₗ[K] Invariant (K := K) (lam := lam) v where
  toFun φ :=
    ⟨{ toFun := fun x => φ.val x v
       map_add' := fun x y => congrFun (φ.val.map_add x y) v
       map_smul' := fun c x => congrFun (φ.val.map_smul c x) v },
     fun g hg x => weight_eval φ g x v v hg⟩
  invFun := reconstruct v
  left_inv φ := by
    apply Subtype.ext
    ext x w
    exact weight_eval φ _ x v w (wordPerm_spec v w)
  right_inv α := by
    apply Subtype.ext
    ext x
    change α.val (spechtAct K lam (wordPerm v v) x) = α.val x
    exact α.property _ (wordPerm_spec v v) x
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def canonInvEquiv : Invariant (K := K) (lam := lam) (baseWord hμ) ≃ₗ[K]
    YoungInvariantDual K lam μ hμ where
  toFun f := ⟨f.val, fun g => f.property g.val g.property⟩
  invFun f := ⟨f.val, fun g hg => f.property ⟨g, hg⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def gayEquiv : WeightSpace K lam μ ≃ₗ[K] YoungInvariantDual K lam μ hμ :=
  (evaluate (baseWord hμ)).trans (canonInvEquiv hμ)

private theorem section_inv_spec (σ : PosPartStab μ) (t : Fin d) :
    canonWordFun μ hμ ((sectionHom hμ σ).val⁻¹ t) =
      (σ.val⁻¹ : WeightStab μ).val (canonWordFun μ hμ t) := by
  have h := lift_spec (baseWord hμ) σ.val ((sectionHom hμ σ).val⁻¹ t)
  change canonWordFun μ hμ ((sectionHom hμ σ).val ((sectionHom hμ σ).val⁻¹ t)) =
    σ.val.val (canonWordFun μ hμ ((sectionHom hμ σ).val⁻¹ t)) at h
  simpa using congrArg (fun i => (σ.val⁻¹ : WeightStab μ).val i) h.symm

private theorem gay_act (σ : PosPartStab μ) (φ : WeightSpace K lam μ) (x : SpechtModule K lam) :
    (gayEquiv hμ (weightSpacePosAct K σ φ)).val x =
      (gayEquiv hμ φ).val (spechtAct K lam (sectionHom hμ σ).val⁻¹ x) :=
  eval_W φ σ.val (baseWord hμ) _ (section_inv_spec hμ σ) x

variable {U : Type} [AddCommGroup U] [Module K U]
variable (R : LinearRep (PosPartStab μ) K U)

private abbrev Src := EquivLinearMap (K := K) R.act (weightSpacePosAct K (lam := lam) (μ := μ))
private abbrev Dst := EquivLinearMap (K := K) (spechtAct K lam)
  (coIndAct (R := dualInflRep (projection hμ) R))

private def curryTo (F : Src (lam := lam) R) : Dst (lam := lam) hμ R where
  toLinearMap :=
    { toFun := fun x =>
        ⟨fun g =>
          { toFun := fun u => (F.toLinearMap u).val (spechtAct K lam g x) (baseWord hμ)
            map_add' := fun u v => by rw [map_add]; rfl
            map_smul' := fun c u => by rw [map_smul]; rfl },
         fun η g => by
           ext u
           change (F.toLinearMap u).val (spechtAct K lam (η.val * g) x) (baseWord hμ) =
             (F.toLinearMap (R.act (projection hμ η)⁻¹ u)).val (spechtAct K lam g x) (baseWord hμ)
           rw [specht_mul, F.map_act]
           symm
           apply eval_W
           intro t
           change canonWordFun μ hμ (η.val t) =
             (((projection hμ η)⁻¹)⁻¹ : PosPartStab μ).val.val (canonWordFun μ hμ t)
           rw [inv_inv]
           exact projection_spec hμ η t⟩
      map_add' := fun x y => by
        apply Subtype.ext
        funext g
        ext u
        exact congrFun (((F.toLinearMap u).val.comp (spechtLin g)).map_add x y) _
      map_smul' := fun c x => by
        apply Subtype.ext
        funext g
        ext u
        exact congrFun (((F.toLinearMap u).val.comp (spechtLin g)).map_smul c x) _ }
  map_act g x := by
    apply Subtype.ext
    funext h
    ext u
    change (F.toLinearMap u).val (spechtAct K lam h (spechtAct K lam g x)) (baseWord hμ) =
      (F.toLinearMap u).val (spechtAct K lam (h * g) x) (baseWord hμ)
    rw [specht_mul]

private theorem co_at (B : Dst (lam := lam) hμ R) (g : P d)
    (x : SpechtModule K lam) (u : U) :
    (B.toLinearMap (spechtAct K lam g x)).val 1 u = (B.toLinearMap x).val g u := by
  rw [B.map_act]
  change (B.toLinearMap x).val (1 * g) u = _
  rw [one_mul]

private theorem co_cov (B : Dst (lam := lam) hμ R) (η : WreathNormalizer μ hμ)
    (x : SpechtModule K lam) (u : U) :
    (B.toLinearMap x).val η.val u =
      (B.toLinearMap x).val 1 (R.act (projection hμ η)⁻¹ u) := by
  have hh := congrArg (fun f : U →ₗ[K] K => f u) ((B.toLinearMap x).property η 1)
  rw [mul_one] at hh
  exact hh

private def uncurryCore (B : Dst (lam := lam) hμ R) :
    U →ₗ[K] YoungInvariantDual K lam μ hμ where
  toFun u :=
    ⟨{ toFun := fun x => (B.toLinearMap x).val 1 u
       map_add' := fun x y => by rw [map_add]; rfl
       map_smul' := fun c x => by rw [map_smul]; rfl },
     fun g x => by
       change (B.toLinearMap (spechtAct K lam g.val x)).val 1 u = _
       let η : WreathNormalizer μ hμ := ⟨g.val, ⟨1, g.property⟩⟩
       have hη : projection hμ η = 1 := (projection_ker hμ η).2 g.property
       rw [co_at hμ R, co_cov hμ R B η, hη, inv_one, R.act_one]
       rfl⟩
  map_add' u v := by
    apply Subtype.ext
    ext x
    exact ((B.toLinearMap x).val 1).map_add u v
  map_smul' c u := by
    apply Subtype.ext
    ext x
    exact ((B.toLinearMap x).val 1).map_smul c u

private def curryFrom (B : Dst (lam := lam) hμ R) : Src (lam := lam) R where
  toLinearMap := (gayEquiv (lam := lam) hμ).symm.toLinearMap.comp (uncurryCore hμ R B)
  map_act σ u := by
    apply (gayEquiv (lam := lam) hμ).injective
    apply Subtype.ext
    ext x
    change (gayEquiv hμ ((gayEquiv hμ).symm (uncurryCore hμ R B (R.act σ u)))).val x =
      (gayEquiv hμ (weightSpacePosAct K σ ((gayEquiv hμ).symm (uncurryCore hμ R B u)))).val x
    rw [gay_act, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    change (B.toLinearMap x).val 1 (R.act σ u) =
      (B.toLinearMap (spechtAct K lam (sectionHom hμ σ).val⁻¹ x)).val 1 u
    let η := (sectionHom hμ σ)⁻¹
    change _ = (B.toLinearMap (spechtAct K lam η.val x)).val 1 u
    rw [co_at hμ R, co_cov hμ R B η]
    change _ = (B.toLinearMap x).val 1 (R.act (projection hμ ((sectionHom hμ) σ)⁻¹)⁻¹ u)
    rw [map_inv, inv_inv, projection_section]

private theorem eqvMap_ext {G M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {a : G → M → M} {b : G → N → N}
    {f g : EquivLinearMap (K := K) a b} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f
  cases g
  cases h
  rfl

private def curryEquiv : Src (lam := lam) R ≃ Dst (lam := lam) hμ R where
  toFun := curryTo hμ R
  invFun := curryFrom hμ R
  left_inv F := by
    apply eqvMap_ext
    apply LinearMap.ext
    intro u
    apply (gayEquiv (lam := lam) hμ).injective
    apply Subtype.ext
    ext x
    change (gayEquiv hμ ((gayEquiv hμ).symm (uncurryCore hμ R (curryTo hμ R F) u))).val x = _
    rw [LinearEquiv.apply_symm_apply]
    change (F.toLinearMap u).val (spechtAct K lam 1 x) (baseWord hμ) =
      (F.toLinearMap u).val x (baseWord hμ)
    rw [specht_one]
  right_inv B := by
    apply eqvMap_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext g
    ext u
    change (gayEquiv hμ ((gayEquiv hμ).symm (uncurryCore hμ R B u))).val (spechtAct K lam g x) = _
    rw [LinearEquiv.apply_symm_apply]
    exact co_at hμ R B g x u

private theorem cast_content {m : ℕ} (a : Fin d → Fin n) (i : Fin n) :
    wordContent (fun t => Fin.castLE (Nat.le_add_right n m) (a t))
      (Fin.castLE (Nat.le_add_right n m) i) = wordContent a i := by
  unfold wordContent
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_castLE]

private def padWord (m : ℕ) (w : WeightWord (d := d) μ) :
    WeightWord (d := d) (padZero μ m) :=
  ⟨fun t => Fin.castLE (Nat.le_add_right n m) (w.val t), by
    funext i
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val, hi⟩
      have he : Fin.castLE (Nat.le_add_right n m) j = i := Fin.ext rfl
      rw [← he, cast_content, congrFun w.property j]
      simp [padZero, j, hi]
    · have he : (Finset.univ.filter fun t : Fin d =>
          Fin.castLE (Nat.le_add_right n m) (w.val t) = i) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.ext_iff, Fin.val_castLE]
        exact fun h => hi (h ▸ (w.val t).isLt)
      simp [wordContent, he, padZero, hi]⟩

private theorem padded_lt {m : ℕ} (w : WeightWord (d := d) (padZero μ m)) (t : Fin d) :
    (w.val t).val < n := by
  have hp := content_pos w t
  by_contra! h
  simp [padZero, Nat.not_lt_of_ge h] at hp

private def unpadWord (m : ℕ) (w : WeightWord (d := d) (padZero μ m)) :
    WeightWord (d := d) μ :=
  ⟨fun t => ⟨(w.val t).val, padded_lt w t⟩, by
    funext i
    rw [← cast_content (m := m)]
    change wordContent w.val (Fin.castLE (Nat.le_add_right n m) i) = μ i
    rw [congrFun w.property]
    simp [padZero, i.isLt]⟩

private def padSpace (m : ℕ) : WeightSpace K lam μ ≃ₗ[K] WeightSpace K lam (padZero μ m) where
  toFun φ :=
    ⟨{ toFun := fun x w => φ.val x (unpadWord m w)
       map_add' := fun x y => by funext w; exact congrFun (φ.val.map_add x y) _
       map_smul' := fun c x => by funext w; exact congrFun (φ.val.map_smul c x) _ },
      fun g x => by
        funext w
        exact weight_eval φ g x (unpadWord m w) _ (fun t => rfl)⟩
  invFun ψ :=
    ⟨{ toFun := fun x w => ψ.val x (padWord m w)
       map_add' := fun x y => by funext w; exact congrFun (ψ.val.map_add x y) _
       map_smul' := fun c x => by funext w; exact congrFun (ψ.val.map_smul c x) _ },
      fun g x => by
        funext w
        exact weight_eval ψ g x (padWord m w) _ (fun t => rfl)⟩
  left_inv φ := by
    apply Subtype.ext
    ext x w
    rfl
  right_inv ψ := by
    apply Subtype.ext
    ext x w
    rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem pad_act_inv (m : ℕ) (σ : PosPartStab μ) (i : Fin (n + m)) (hi : i.val < n) :
    (((padPosStab μ m σ).val⁻¹ : WeightStab (padZero μ m)).val i).val =
      (((σ.val⁻¹ : WeightStab μ).val) ⟨i.val, hi⟩).val := by
  change (if h : i.val < n then
    (⟨((σ.val.val : P n)⁻¹ ⟨i.val, h⟩).val, _⟩ : Fin (n + m)) else i).val = _
  rw [dif_pos hi]
  rfl

private theorem pad_equivariant (m : ℕ) (σ : PosPartStab μ) (φ : WeightSpace K lam μ) :
    padSpace m (weightSpacePosAct K σ φ) = weightSpacePosAct K (padPosStab μ m σ) (padSpace m φ) := by
  apply Subtype.ext
  ext x w
  apply congrArg (φ.val x)
  apply Subtype.ext
  funext t
  apply Fin.ext
  exact (pad_act_inv m σ (w.val t) (padded_lt w t)).symm

private def restrictFiber (σ : WeightStab μ) (k : ℕ) :
    Equiv.Perm {i : Fin n // μ i = k} where
  toFun i := ⟨σ.val i.val, (σ.property i.val).trans i.property⟩
  invFun i := ⟨(σ⁻¹ : WeightStab μ).val i.val, ((σ⁻¹ : WeightStab μ).property i.val).trans i.property⟩
  left_inv i := Subtype.ext (σ.val.symm_apply_apply i.val)
  right_inv i := Subtype.ext (σ.val.apply_symm_apply i.val)

private def glued (f : ∀ k : ℕ, Equiv.Perm {i : Fin n // μ i = k}) (i : Fin n) : Fin n :=
  (f (μ i) ⟨i, rfl⟩).val

private theorem glued_apply (f : ∀ k : ℕ, Equiv.Perm {i : Fin n // μ i = k})
    (k : ℕ) (i : {i : Fin n // μ i = k}) : glued f i.val = (f k i).val := by
  rcases i with ⟨i, rfl⟩
  rfl

private def joinFibers (f : ∀ k : ℕ, Equiv.Perm {i : Fin n // μ i = k}) : WeightStab μ :=
  ⟨{ toFun := glued f
     invFun := glued (fun k => (f k).symm)
     left_inv := fun i => by
       change glued (fun k => (f k).symm) (f (μ i) ⟨i, rfl⟩).val = i
       rw [glued_apply, Equiv.symm_apply_apply]
     right_inv := fun i => by
       change glued f ((f (μ i)).symm ⟨i, rfl⟩).val = i
       rw [glued_apply, Equiv.apply_symm_apply] },
   fun i => (f (μ i) ⟨i, rfl⟩).property⟩

private def fiberDecomp : WeightStab μ ≃* ∀ k : ℕ, Equiv.Perm {i : Fin n // μ i = k} where
  toFun σ := restrictFiber σ
  invFun := joinFibers
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv f := by
    funext k
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl
  map_mul' σ τ := by
    funext k
    apply Equiv.ext
    intro i
    rfl

private theorem zero_trivial (σ : ZeroPartStab μ) (φ : WeightSpace K lam μ) :
    weightSpaceAct K σ.val φ = φ := by
  apply Subtype.ext
  ext x w
  apply congrArg (φ.val x)
  apply Subtype.ext
  funext t
  exact σ⁻¹ |>.property (w.val t) (Nat.ne_of_gt (content_pos w t))

private def onesWord (hdn : d ≤ n) : WeightWord (d := d) (oneWeight d n) :=
  ⟨Fin.castLE hdn, by
    funext i
    unfold oneWeight wordContent
    split
    · rename_i hi
      have he : (Finset.univ.filter fun t : Fin d => Fin.castLE hdn t = i) =
          {⟨i.val, hi⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_castLE]
      rw [he, Finset.card_singleton]
    · rename_i hi
      have he : (Finset.univ.filter fun t : Fin d => Fin.castLE hdn t = i) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, Fin.ext_iff, Fin.val_castLE]
        exact fun h => hi (h ▸ t.isLt)
      rw [he, Finset.card_empty]⟩

private def onesDual (hdn : d ≤ n) :
    Invariant (K := K) (lam := lam) (onesWord hdn) ≃ₗ[K] (SpechtModule K lam →ₗ[K] K) where
  toFun := Subtype.val
  invFun α := ⟨α, fun g hg x => by
    have h : g = 1 := by
      apply Equiv.ext
      intro t
      exact Fin.ext (congrArg (fun i : Fin n => i.val) (hg t))
    rw [h, specht_one]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end
end OMA.WeightProof

open OMA.S_mo_260441 OMA.WeightProof

theorem OMA.solution : type_of% @OMA.S_mo_260441.main := by
  intro K _ _ d n lam μ hμ
  refine ⟨⟨fiberDecomp⟩, zero_trivial, ?_, ?_, ?_⟩
  · intro m
    exact ⟨⟨padSpace m, pad_equivariant m⟩⟩
  · refine ⟨projection hμ, sectionHom hμ, ?_, projection_ker hμ,
      projection_section hμ, ?_, ?_⟩
    · intro σ
      exact ⟨sectionHom hμ σ, projection_section hμ σ⟩
    · refine ⟨⟨gayEquiv hμ, ?_⟩⟩
      intro σ φ
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      exact gay_act hμ σ φ x
    · intro U _ _ R
      exact ⟨curryEquiv hμ R⟩
  · intro hdn
    refine ⟨⟨(evaluate (onesWord hdn)).trans (onesDual hdn), ?_⟩⟩
    intro τ φ
    apply LinearMap.ext
    intro x
    apply eval_W φ _ (onesWord hdn) τ⁻¹ _ x
    intro t
    apply Fin.ext
    change (τ⁻¹ t).val = (if h : t.val < d then
      (⟨(τ⁻¹ ⟨t.val, h⟩).val, _⟩ : Fin n) else Fin.castLE hdn t).val
    rw [dif_pos t.isLt]
