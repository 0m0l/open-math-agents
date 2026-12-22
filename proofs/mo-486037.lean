import OMAStatements.S_mo_486037
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Indicator

open OMA.S_mo_486037

namespace OMA.P_mo_486037

abbrev UI := unitInterval

section GeneralHelpers

lemma quotient_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Setoid X} {f g : C(Quotient s, Y)}
    (H : UI × X → Y) (hH : Continuous H)
    (hinv : ∀ (t : UI) (x₁ x₂ : X), s.r x₁ x₂ → H (t, x₁) = H (t, x₂))
    (h0 : ∀ x, H (0, x) = f (Quotient.mk s x))
    (h1 : ∀ x, H (1, x) = g (Quotient.mk s x)) : f.Homotopic g := by
  refine ⟨{
    toFun := fun p => Quotient.liftOn p.2 (fun x => H (p.1, x)) (fun x₁ x₂ hx => hinv p.1 x₁ x₂ hx)
    continuous_toFun := isQuotientMap_quotient_mk'.continuous_lift_prod_right hH
    map_zero_left := fun q => Quotient.inductionOn q h0
    map_one_left := fun q => Quotient.inductionOn q h1
  }⟩

noncomputable def sigmaHomotopyEquiv {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, ContinuousMap.HomotopyEquiv (X i) (Y i)) :
    ContinuousMap.HomotopyEquiv (Σ i, X i) (Σ i, Y i) where
  toFun := ⟨Sigma.map id fun i => (e i).toFun,
    continuous_sigma fun i => continuous_sigmaMk.comp (e i).toFun.continuous⟩
  invFun := ⟨Sigma.map id fun i => (e i).invFun,
    continuous_sigma fun i => continuous_sigmaMk.comp (e i).invFun.continuous⟩
  left_inv := by
    let H := fun i => Classical.choice (e i).left_inv
    let d : UI × (Σ i, X i) ≃ₜ Σ i, X i × UI :=
      (Homeomorph.prodComm UI (Σ i, X i)).trans Homeomorph.sigmaProdDistrib
    have hc : Continuous (fun q : Σ i, X i × UI => (⟨q.1, H q.1 (q.2.2, q.2.1)⟩ : Σ i, X i)) :=
      continuous_sigma fun i => continuous_sigmaMk.comp ((H i).continuous.comp continuous_swap)
    refine ⟨{
      toFun := fun p => ⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩
      continuous_toFun := hc.comp d.continuous
      map_zero_left := fun ⟨i, x⟩ => congrArg (Sigma.mk i) ((H i).map_zero_left x)
      map_one_left := fun ⟨i, x⟩ => congrArg (Sigma.mk i) ((H i).map_one_left x)
    }⟩
  right_inv := by
    let H := fun i => Classical.choice (e i).right_inv
    let d : UI × (Σ i, Y i) ≃ₜ Σ i, Y i × UI :=
      (Homeomorph.prodComm UI (Σ i, Y i)).trans Homeomorph.sigmaProdDistrib
    have hc : Continuous (fun q : Σ i, Y i × UI => (⟨q.1, H q.1 (q.2.2, q.2.1)⟩ : Σ i, Y i)) :=
      continuous_sigma fun i => continuous_sigmaMk.comp ((H i).continuous.comp continuous_swap)
    refine ⟨{
      toFun := fun p => ⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩
      continuous_toFun := hc.comp d.continuous
      map_zero_left := fun ⟨i, y⟩ => congrArg (Sigma.mk i) ((H i).map_zero_left y)
      map_one_left := fun ⟨i, y⟩ => congrArg (Sigma.mk i) ((H i).map_one_left y)
    }⟩

def quotientHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s₁ : Setoid X) (s₂ : Setoid Y) (e : X ≃ₜ Y)
    (hs₁₂ : ∀ x₁ x₂, s₁.r x₁ x₂ → s₂.r (e x₁) (e x₂))
    (hs₂₁ : ∀ y₁ y₂, s₂.r y₁ y₂ → s₁.r (e.symm y₁) (e.symm y₂)) :
    Quotient s₁ ≃ₜ Quotient s₂ where
  toFun := Quotient.lift (fun x => Quotient.mk s₂ (e x))
    (fun _ _ h => Quotient.sound (hs₁₂ _ _ h))
  invFun := Quotient.lift (fun y => Quotient.mk s₁ (e.symm y))
    (fun _ _ h => Quotient.sound (hs₂₁ _ _ h))
  left_inv q := Quotient.inductionOn q fun x => by simp
  right_inv q := Quotient.inductionOn q fun y => by simp
  continuous_toFun := continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp e.continuous)
  continuous_invFun := continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp e.symm.continuous)

def sigmaHomeomorph {ι : Type*} {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (e : ∀ i, X i ≃ₜ Y i) : (Σ i, X i) ≃ₜ (Σ i, Y i) where
  toFun := Sigma.map id fun i => e i
  invFun := Sigma.map id fun i => (e i).symm
  left_inv := fun ⟨i, x⟩ => congrArg (Sigma.mk i) ((e i).symm_apply_apply x)
  right_inv := fun ⟨i, y⟩ => congrArg (Sigma.mk i) ((e i).apply_symm_apply y)
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).symm.continuous

end GeneralHelpers

section Part1

lemma shiftFirstCoord_zero {m : ℕ} (v : Fin (m + 1) → ℝ) : shiftFirstCoord 0 v = v := by
  funext j
  by_cases h0 : j = 0 <;> simp [shiftFirstCoord, h0]

lemma shiftFirstCoord_add {m : ℕ} (a b : ℝ) (v : Fin (m + 1) → ℝ) :
    shiftFirstCoord a (shiftFirstCoord b v) = shiftFirstCoord (b + a) v := by
  funext j
  by_cases h0 : j = 0 <;> simp [shiftFirstCoord, h0]
  ring

lemma shiftFirstCoord_injective {m : ℕ} (c : ℝ) : Function.Injective (shiftFirstCoord (m := m) c) := by
  intro v w h
  funext j
  have hj := congrFun h j
  by_cases h0 : j = 0
  · subst h0; simp [shiftFirstCoord] at hj; linarith
  · simp [shiftFirstCoord, h0] at hj; exact hj

lemma segal_mk_eq {m k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (p₁ : BoundedOrderedConf m k₁) (p₂ : BoundedOrderedConf m k₂)
    (hL : p₁.val.1 = p₂.val.1)
    (e : Fin k₂ ≃ Fin k₁)
    (hp : ∀ i : Fin k₂, p₁.val.2 (e i) = p₂.val.2 i) :
    (⟨k₁, Quotient.mk (boundedPermSetoid m k₁) p₁⟩ : SegalMonoid m) =
      ⟨k₂, Quotient.mk (boundedPermSetoid m k₂) p₂⟩ := by
  subst hk
  exact congrArg (Sigma.mk k₁) (Quotient.sound ⟨hL, e, hp⟩)

lemma segalMul_assoc (m : ℕ) (a b c : SegalMonoid m) :
    segalMul (segalMul a b) c = segalMul a (segalMul b c) := by
  rcases a with ⟨k₁, qa⟩
  rcases b with ⟨k₂, qb⟩
  rcases c with ⟨k₃, qc⟩
  refine Quotient.inductionOn₃ qa qb qc fun p₁ p₂ p₃ => ?_
  dsimp only [segalMul]
  refine segal_mk_eq (Nat.add_assoc k₁ k₂ k₃) _ _ (add_assoc p₁.val.1 p₂.val.1 p₃.val.1)
    (finCongr (Nat.add_assoc k₁ k₂ k₃).symm) fun x => ?_
  refine Fin.addCases (fun i => ?_) (fun jk => ?_) x
  · have hcast : finCongr (Nat.add_assoc k₁ k₂ k₃).symm (Fin.castAdd (k₂ + k₃) i) =
        Fin.castAdd k₃ (Fin.castAdd k₂ i) := by
      ext; simp
    rw [hcast]
    dsimp only [concatBounded]
    rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) jk
    · have hcast : finCongr (Nat.add_assoc k₁ k₂ k₃).symm (Fin.natAdd k₁ (Fin.castAdd k₃ j)) =
          Fin.castAdd k₃ (Fin.natAdd k₁ j) := by
        ext; simp
      rw [hcast]
      dsimp only [concatBounded]
      rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
    · have hcast : finCongr (Nat.add_assoc k₁ k₂ k₃).symm (Fin.natAdd k₁ (Fin.natAdd k₂ k)) =
          Fin.natAdd (k₁ + k₂) k := by
        ext; simp [Nat.add_assoc]
      rw [hcast]
      dsimp only [concatBounded]
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, shiftFirstCoord_add]
      rw [add_comm p₂.val.1 p₁.val.1]

lemma segalMul_one_left (m : ℕ) (a : SegalMonoid m) :
    segalMul (segalOne m) a = a := by
  rcases a with ⟨k, q⟩
  refine Quotient.inductionOn q fun p => ?_
  dsimp only [segalMul, segalOne]
  refine segal_mk_eq (Nat.zero_add k) _ _ (zero_add p.val.1)
    (finCongr (Nat.zero_add k).symm) fun i => ?_
  have hcast : finCongr (Nat.zero_add k).symm i = Fin.natAdd 0 i := by
    ext; simp
  rw [hcast]
  dsimp only [concatBounded]
  rw [Fin.addCases_right, shiftFirstCoord_zero]

lemma segalMul_one_right (m : ℕ) (a : SegalMonoid m) :
    segalMul a (segalOne m) = a := by
  rcases a with ⟨k, q⟩
  refine Quotient.inductionOn q fun p => ?_
  dsimp only [segalMul, segalOne]
  refine segal_mk_eq (Nat.add_zero k) _ _ (add_zero p.val.1)
    (Equiv.refl (Fin k)) fun i => ?_
  have hcast : (Equiv.refl (Fin k) i) = Fin.castAdd 0 i := by
    ext; rfl
  rw [hcast]
  dsimp only [concatBounded]
  rw [Fin.addCases_left]

noncomputable def minCoord {m k : ℕ} (f : Fin (k + 1) → (Fin (m + 1) → ℝ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => f i 0)

noncomputable def maxCoord {m k : ℕ} (f : Fin (k + 1) → (Fin (m + 1) → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => f i 0)

lemma minCoord_le {m k : ℕ} (f : Fin (k + 1) → (Fin (m + 1) → ℝ)) (i : Fin (k + 1)) :
    minCoord f ≤ f i 0 :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma le_maxCoord {m k : ℕ} (f : Fin (k + 1) → (Fin (m + 1) → ℝ)) (i : Fin (k + 1)) :
    f i 0 ≤ maxCoord f :=
  Finset.le_sup' (fun j => f j 0) (Finset.mem_univ i)

lemma minCoord_le_maxCoord {m k : ℕ} (f : Fin (k + 1) → (Fin (m + 1) → ℝ)) :
    minCoord f ≤ maxCoord f :=
  le_trans (minCoord_le f 0) (le_maxCoord f 0)

lemma minCoord_perm {m k : ℕ} (f : Fin (k + 1) → (Fin (m + 1) → ℝ)) (σ : Equiv.Perm (Fin (k + 1))) :
    minCoord (fun i => f (σ i)) = minCoord f := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ fun i _ => by simpa using minCoord_le (fun j => f (σ j)) (σ.symm i)
  · exact Finset.le_inf' _ _ fun i _ => minCoord_le f (σ i)

lemma maxCoord_perm {m k : ℕ} (f : Fin (k + 1) → (Fin (m + 1) → ℝ)) (σ : Equiv.Perm (Fin (k + 1))) :
    maxCoord (fun i => f (σ i)) = maxCoord f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => le_maxCoord f (σ i)
  · exact Finset.sup'_le _ _ fun i _ => by simpa using le_maxCoord (fun j => f (σ j)) (σ.symm i)

lemma continuous_minCoord {m k : ℕ} :
    Continuous (fun f : Fin (k + 1) → (Fin (m + 1) → ℝ) => minCoord f) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
    (continuous_apply 0).comp (continuous_apply i)

lemma continuous_maxCoord {m k : ℕ} :
    Continuous (fun f : Fin (k + 1) → (Fin (m + 1) → ℝ) => maxCoord f) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ =>
    (continuous_apply 0).comp (continuous_apply i)

noncomputable def boundedHomotopyEquivUnordered (m k : ℕ) :
    ContinuousMap.HomotopyEquiv (BoundedUnorderedConf m k) (UnorderedConf (m + 1) k) := by
  cases k with
  | zero =>
    let q0 : UnorderedConf (m + 1) 0 :=
      Quotient.mk (confPermSetoid (m + 1) 0) ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    let b0 : BoundedUnorderedConf m 0 :=
      Quotient.mk (boundedPermSetoid m 0) ⟨(0, Fin.elim0), le_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    refine
      { toFun := ContinuousMap.const _ q0
        invFun := ContinuousMap.const _ b0
        left_inv := ?_
        right_inv := ?_ }
    · refine quotient_homotopic
        (fun p => Quotient.mk (boundedPermSetoid m 0)
          ⟨((p.1 : ℝ) * p.2.val.1, Fin.elim0),
            mul_nonneg p.1.2.1 p.2.property.1,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)
        ?_ ?_ ?_ ?_
      · refine continuous_quotient_mk'.comp <| Continuous.subtype_mk ?_ _
        refine Continuous.prodMk ?_ continuous_const
        exact (continuous_subtype_val.comp continuous_fst).mul
          ((continuous_fst).comp (continuous_subtype_val.comp continuous_snd))
      · intro t p₁ p₂ ⟨hL, _, _⟩
        exact Quotient.sound ⟨by simp [hL], Equiv.refl _, fun i => Fin.elim0 i⟩
      · intro p
        refine Quotient.sound ⟨by simp, Equiv.refl _, fun i => Fin.elim0 i⟩
      · intro p
        refine Quotient.sound ⟨by simp, Equiv.refl _, fun i => Fin.elim0 i⟩
    · have hsub : ∀ q : UnorderedConf (m + 1) 0, q0 = q := by
        intro q
        refine Quotient.inductionOn q fun f => Quotient.sound ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
      have heq : (ContinuousMap.const (BoundedUnorderedConf m 0) q0).comp
          (ContinuousMap.const (UnorderedConf (m + 1) 0) b0) = ContinuousMap.id _ := by
        ext q
        exact hsub q
      rw [heq]
  | succ k =>
    let toF : C(BoundedUnorderedConf m (k + 1), UnorderedConf (m + 1) (k + 1)) :=
      { toFun := Quotient.lift
          (fun p => Quotient.mk (confPermSetoid (m + 1) (k + 1)) ⟨p.val.2, p.property.2.1⟩)
          (fun p₁ p₂ ⟨_, σ, hσ⟩ => Quotient.sound ⟨σ, hσ⟩)
        continuous_toFun := continuous_coinduced_dom.mpr <|
          continuous_quotient_mk'.comp <| Continuous.subtype_mk
            ((continuous_snd).comp continuous_subtype_val) _ }
    let invF : C(UnorderedConf (m + 1) (k + 1), BoundedUnorderedConf m (k + 1)) :=
      { toFun := Quotient.lift
          (fun f => Quotient.mk (boundedPermSetoid m (k + 1))
            ⟨(maxCoord f.val - minCoord f.val + 2,
              fun i => shiftFirstCoord (1 - minCoord f.val) (f.val i)),
              by
                refine ⟨by linarith [minCoord_le_maxCoord f.val], ?_, fun i => ?_⟩
                · intro a b hab
                  exact f.property (shiftFirstCoord_injective _ hab)
                · unfold shiftFirstCoord
                  simp only [ite_true]
                  refine ⟨by linarith [minCoord_le f.val i], by linarith [le_maxCoord f.val i]⟩⟩)
          (fun f₁ f₂ ⟨σ, hσ⟩ => by
            have hf : (fun i => f₁.val (σ i)) = f₂.val := funext hσ
            have hmin : minCoord f₁.val = minCoord f₂.val := by
              rw [← hf]; exact (minCoord_perm f₁.val σ).symm
            have hmax : maxCoord f₁.val = maxCoord f₂.val := by
              rw [← hf]; exact (maxCoord_perm f₁.val σ).symm
            refine Quotient.sound ⟨by simp [hmin, hmax], σ, fun i => ?_⟩
            simp [hmin, hσ i])
        continuous_toFun := by
          refine continuous_coinduced_dom.mpr <| continuous_quotient_mk'.comp <|
            Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · exact ((continuous_maxCoord.comp continuous_subtype_val).sub
              (continuous_minCoord.comp continuous_subtype_val)).add continuous_const
          · refine continuous_pi fun i => continuous_pi fun j => ?_
            unfold shiftFirstCoord
            split_ifs
            · have h0 : Continuous (fun f : OrderedConf (m + 1) (k + 1) => f.val i 0) :=
                (continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val)
              have h1 : Continuous (fun f : OrderedConf (m + 1) (k + 1) => 1 - minCoord f.val) :=
                continuous_const.sub (continuous_minCoord.comp continuous_subtype_val)
              exact h0.add h1
            · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val) }
    refine
      { toFun := toF
        invFun := invF
        left_inv := ?_
        right_inv := ?_ }
    · refine quotient_homotopic
        (fun q => Quotient.mk (boundedPermSetoid m (k + 1))
          ⟨((q.1 : ℝ) * q.2.val.1 + (1 - (q.1 : ℝ)) * (maxCoord q.2.val.2 - minCoord q.2.val.2 + 2),
            fun i => shiftFirstCoord ((1 - (q.1 : ℝ)) * (1 - minCoord q.2.val.2)) (q.2.val.2 i)),
            by
              have hmin_pos : 0 < minCoord q.2.val.2 :=
                (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => (q.2.property.2.2 i).1
              have hmax_lt : maxCoord q.2.val.2 < q.2.val.1 :=
                (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun i _ => (q.2.property.2.2 i).2
              have ht0 : 0 ≤ (q.1 : ℝ) := q.1.2.1
              have ht1 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.2 q.1.2.2
              have hL_nonneg : 0 ≤ (q.1 : ℝ) * q.2.val.1 +
                  (1 - (q.1 : ℝ)) * (maxCoord q.2.val.2 - minCoord q.2.val.2 + 2) := by
                nlinarith [q.2.property.1, minCoord_le_maxCoord q.2.val.2]
              refine ⟨hL_nonneg, ?_, fun i => ?_⟩
              · intro a b hab
                exact q.2.property.2.1 (shiftFirstCoord_injective _ hab)
              · unfold shiftFirstCoord
                simp only [ite_true]
                have hle_min := minCoord_le q.2.val.2 i
                have hle_max := le_maxCoord q.2.val.2 i
                have h1 : 0 < (q.1 : ℝ) * minCoord q.2.val.2 + (1 - (q.1 : ℝ)) * 1 := by
                  rcases eq_or_lt_of_le ht0 with htz | htp
                  · rw [← htz]; norm_num
                  · nlinarith
                have h2 : 0 < (q.1 : ℝ) * (q.2.val.1 - maxCoord q.2.val.2) + (1 - (q.1 : ℝ)) * 1 := by
                  rcases eq_or_lt_of_le ht0 with htz | htp
                  · rw [← htz]; norm_num
                  · nlinarith
                constructor <;> nlinarith⟩)
        ?_ ?_ ?_ ?_
      · refine continuous_quotient_mk'.comp <| Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · have ht : Continuous (fun q : UI × BoundedOrderedConf m (k + 1) => (q.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hL : Continuous (fun q : UI × BoundedOrderedConf m (k + 1) => q.2.val.1) :=
            continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
          have hf : Continuous (fun q : UI × BoundedOrderedConf m (k + 1) => q.2.val.2) :=
            continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
          exact (ht.mul hL).add ((continuous_const.sub ht).mul
            (((continuous_maxCoord.comp hf).sub (continuous_minCoord.comp hf)).add continuous_const))
        · refine continuous_pi fun i => continuous_pi fun j => ?_
          have ht : Continuous (fun q : UI × BoundedOrderedConf m (k + 1) => (q.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hf : Continuous (fun q : UI × BoundedOrderedConf m (k + 1) => q.2.val.2) :=
            continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
          unfold shiftFirstCoord
          split_ifs
          · exact ((continuous_apply 0).comp ((continuous_apply i).comp hf)).add
              ((continuous_const.sub ht).mul (continuous_const.sub (continuous_minCoord.comp hf)))
          · exact (continuous_apply j).comp ((continuous_apply i).comp hf)
      · intro t p₁ p₂ ⟨hL, σ, hσ⟩
        have hf : (fun i => p₁.val.2 (σ i)) = p₂.val.2 := funext hσ
        have hmin : minCoord p₁.val.2 = minCoord p₂.val.2 := by
          rw [← hf]; exact (minCoord_perm p₁.val.2 σ).symm
        have hmax : maxCoord p₁.val.2 = maxCoord p₂.val.2 := by
          rw [← hf]; exact (maxCoord_perm p₁.val.2 σ).symm
        refine Quotient.sound ⟨by simp [hL, hmin, hmax], σ, fun i => ?_⟩
        simp [hmin, hσ i]
      · intro p
        refine Quotient.sound ⟨by simp, Equiv.refl _, fun i => by simp⟩
      · intro p
        refine Quotient.sound ⟨by simp, Equiv.refl _, fun i => by simp [shiftFirstCoord_zero]⟩
    · refine quotient_homotopic
        (fun q => Quotient.mk (confPermSetoid (m + 1) (k + 1))
          ⟨fun i => shiftFirstCoord ((1 - (q.1 : ℝ)) * (1 - minCoord q.2.val)) (q.2.val i),
            fun a b hab => q.2.property (shiftFirstCoord_injective _ hab)⟩)
        ?_ ?_ ?_ ?_
      · refine continuous_quotient_mk'.comp <| Continuous.subtype_mk ?_ _
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have ht : Continuous (fun q : UI × OrderedConf (m + 1) (k + 1) => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hf : Continuous (fun q : UI × OrderedConf (m + 1) (k + 1) => q.2.val) :=
          continuous_subtype_val.comp continuous_snd
        unfold shiftFirstCoord
        split_ifs
        · exact ((continuous_apply 0).comp ((continuous_apply i).comp hf)).add
            ((continuous_const.sub ht).mul (continuous_const.sub (continuous_minCoord.comp hf)))
        · exact (continuous_apply j).comp ((continuous_apply i).comp hf)
      · intro t f₁ f₂ ⟨σ, hσ⟩
        have hf : (fun i => f₁.val (σ i)) = f₂.val := funext hσ
        have hmin : minCoord f₁.val = minCoord f₂.val := by
          rw [← hf]; exact (minCoord_perm f₁.val σ).symm
        refine Quotient.sound ⟨σ, fun i => ?_⟩
        simp [hmin, hσ i]
      · intro f
        refine Quotient.sound ⟨Equiv.refl _, fun i => by simp⟩
      · intro f
        refine Quotient.sound ⟨Equiv.refl _, fun i => by simp [shiftFirstCoord_zero]⟩

end Part1

section Part2

def labeledOrderedEquiv (n k : ℕ) : LabeledOrderedConf n sphereZero k ≃ₜ OrderedConf n k where
  toFun p := ⟨p.val.1, p.property.1⟩
  invFun f := ⟨(f.val, fun _ => true), f.property, fun _ h => Bool.noConfusion h⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext rfl ?_)
    funext i
    have h := p.property.2 i
    cases hb : p.val.2 i <;> simp_all [sphereZero]
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.prodMk continuous_subtype_val continuous_const) _

def labeledUnorderedEquiv (n k : ℕ) : LabeledUnorderedConf n sphereZero k ≃ₜ UnorderedConf n k :=
  quotientHomeomorph (labeledPermSetoid n sphereZero k) (confPermSetoid n k)
    (labeledOrderedEquiv n k)
    (fun _ _ ⟨σ, hσ, _⟩ => ⟨σ, hσ⟩)
    (fun _ _ ⟨σ, hσ⟩ => ⟨σ, hσ, fun _ => rfl⟩)

def labeledConfEquiv (n : ℕ) : LabeledConfSpace n sphereZero ≃ₜ ConfSpace n :=
  sigmaHomeomorph (labeledUnorderedEquiv n)

def labeledBoundedOrderedEquiv (m k : ℕ) :
    LabeledBoundedOrderedConf m sphereZero k ≃ₜ BoundedOrderedConf m k where
  toFun p := ⟨(p.val.1, p.val.2.1), p.property.1, p.property.2.1, p.property.2.2.1⟩
  invFun p := ⟨(p.val.1, p.val.2, fun _ => true),
    p.property.1, p.property.2.1, p.property.2.2, fun _ h => Bool.noConfusion h⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    funext i
    have h := p.property.2.2.2 i
    cases hb : p.val.2.2 i <;> simp_all [sphereZero]
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (Continuous.prodMk (continuous_snd.comp continuous_subtype_val) continuous_const)) _

def labeledBoundedUnorderedEquiv (m k : ℕ) :
    LabeledBoundedUnorderedConf m sphereZero k ≃ₜ BoundedUnorderedConf m k :=
  quotientHomeomorph (labeledBoundedPermSetoid m sphereZero k) (boundedPermSetoid m k)
    (labeledBoundedOrderedEquiv m k)
    (fun _ _ ⟨hL, σ, hσ, _⟩ => ⟨hL, σ, hσ⟩)
    (fun _ _ ⟨hL, σ, hσ⟩ => ⟨hL, σ, hσ, fun _ => rfl⟩)

def labeledSegalEquiv (m : ℕ) : LabeledSegalMonoid m sphereZero ≃ₜ SegalMonoid m :=
  sigmaHomeomorph (labeledBoundedUnorderedEquiv m)

lemma labeledSegalEquiv_one (m : ℕ) :
    labeledSegalEquiv m (labeledSegalOne m sphereZero) = segalOne m := by
  refine congrArg (Sigma.mk 0) (Quotient.sound ⟨rfl, Equiv.refl _, fun i => Fin.elim0 i⟩)

lemma labeledSegalEquiv_mul (m : ℕ) (a b : LabeledSegalMonoid m sphereZero) :
    labeledSegalEquiv m (labeledSegalMul a b) =
      segalMul (labeledSegalEquiv m a) (labeledSegalEquiv m b) := by
  rcases a with ⟨k₁, qa⟩
  rcases b with ⟨k₂, qb⟩
  refine Quotient.inductionOn₂ qa qb fun p₁ p₂ => ?_
  refine congrArg (Sigma.mk (k₁ + k₂)) (Quotient.sound ⟨rfl, Equiv.refl _, fun i => rfl⟩)

end Part2

section Part3

noncomputable def confRank {k : ℕ} (f : Fin k → (Fin 1 → ℝ)) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun j => f j 0 < f i 0)).card

lemma confRank_lt {k : ℕ} (f : Fin k → (Fin 1 → ℝ)) (i : Fin k) : confRank f i < k := by
  have hsub : Finset.univ.filter (fun j => f j 0 < f i 0) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro h
    have hi : i ∈ Finset.univ.filter (fun j => f j 0 < f i 0) := by
      rw [h]; exact Finset.mem_univ i
    simp at hi
  simpa [confRank] using Finset.card_lt_card hsub

lemma confRank_lt_of_lt {k : ℕ} {f : Fin k → (Fin 1 → ℝ)} {a b : Fin k}
    (hab : f a 0 < f b 0) : confRank f a < confRank f b := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [hab], by simp⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_trans hj hab

lemma confRank_perm {k : ℕ} (f : Fin k → (Fin 1 → ℝ)) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    confRank (fun j => f (σ j)) i = confRank f (σ i) := by
  unfold confRank
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact σ.injective h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨σ.symm j, by simpa using hj, by simp⟩

noncomputable def confRankPerm {k : ℕ} (f : OrderedConf 1 k) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun i => ⟨confRank f.val i, confRank_lt f.val i⟩)
    (Finite.injective_iff_bijective.1 fun a b hab => by
      by_contra hne
      have h0 : f.val a 0 ≠ f.val b 0 := fun h => hne (f.property (funext fun c => by
        rw [Subsingleton.elim c 0]; exact h))
      have hval : confRank f.val a = confRank f.val b := congrArg Fin.val hab
      rcases lt_or_gt_of_ne h0 with hlt | hlt
      · exact (confRank_lt_of_lt hlt).ne hval
      · exact (confRank_lt_of_lt hlt).ne hval.symm)

lemma continuous_confRank {k : ℕ} (i : Fin k) :
    Continuous (fun f : OrderedConf 1 k => (confRank f.val i : ℝ)) := by
  have hsum : (fun f : OrderedConf 1 k => (confRank f.val i : ℝ)) =
      fun f => ∑ j : Fin k, if f.val j 0 < f.val i 0 then (1 : ℝ) else 0 := by
    funext f
    unfold confRank
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [hsum]
  refine continuous_finsetSum _ fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    simp [continuous_const]
  · have hopen1 : IsOpen {f : OrderedConf 1 k | f.val j 0 < f.val i 0} :=
      isOpen_lt ((continuous_apply 0).comp ((continuous_apply j).comp continuous_subtype_val))
        ((continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val))
    have hopen2 : IsOpen {f : OrderedConf 1 k | f.val i 0 < f.val j 0} :=
      isOpen_lt ((continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val))
        ((continuous_apply 0).comp ((continuous_apply j).comp continuous_subtype_val))
    have hcomp : ({f : OrderedConf 1 k | f.val j 0 < f.val i 0})ᶜ =
        {f : OrderedConf 1 k | f.val i 0 < f.val j 0} := by
      ext f
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt]
      have hne : f.val j 0 ≠ f.val i 0 := fun h => hji (f.property (funext fun c => by
        rw [Subsingleton.elim c 0]; exact h))
      exact ⟨fun h => lt_of_le_of_ne h hne.symm, fun h => h.le⟩
    have hclopen : IsClopen {f : OrderedConf 1 k | f.val j 0 < f.val i 0} :=
      ⟨isOpen_compl_iff.1 (hcomp ▸ hopen2), hopen1⟩
    have hind : (fun f : OrderedConf 1 k => if f.val j 0 < f.val i 0 then (1 : ℝ) else 0) =
        Set.indicator {f : OrderedConf 1 k | f.val j 0 < f.val i 0} (fun _ => (1 : ℝ)) := by
      funext f; simp [Set.indicator]
    rw [hind]
    exact hclopen.continuous_indicator continuous_const

noncomputable def unorderedConfOneHomotopyEquiv (k : ℕ) :
    ContinuousMap.HomotopyEquiv (UnorderedConf 1 k) PUnit := by
  let base : OrderedConf 1 k :=
    ⟨fun i _ => (i : ℝ), fun a b h => Fin.ext (Nat.cast_injective (congrFun h 0))⟩
  let toF : C(UnorderedConf 1 k, PUnit) := ContinuousMap.const _ PUnit.unit
  let invF : C(PUnit, UnorderedConf 1 k) :=
    ContinuousMap.const _ (Quotient.mk (confPermSetoid 1 k) base)
  refine
    { toFun := toF
      invFun := invF
      left_inv := ?_
      right_inv := ?_ }
  · refine quotient_homotopic
      (fun q => Quotient.mk (confPermSetoid 1 k)
        ⟨fun i _ => (1 - (q.1 : ℝ)) * (confRank q.2.val i : ℝ) + (q.1 : ℝ) * q.2.val i 0,
          fun a b hab => by
            by_contra hne
            have h0 : q.2.val a 0 ≠ q.2.val b 0 := fun h => hne (q.2.property (funext fun c => by
              rw [Subsingleton.elim c 0]; exact h))
            have hval := congrFun hab 0
            have ht0 : 0 ≤ (q.1 : ℝ) := q.1.2.1
            have ht1 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.2 q.1.2.2
            rcases lt_or_gt_of_ne h0 with hlt | hlt
            · have hr : (confRank q.2.val a : ℝ) < (confRank q.2.val b : ℝ) :=
                Nat.cast_lt.2 (confRank_lt_of_lt hlt)
              rcases eq_or_lt_of_le ht0 with htz | htp
              · rw [← htz] at hval; simp only [sub_zero, one_mul, zero_mul, add_zero] at hval
                linarith
              · nlinarith
            · have hr : (confRank q.2.val b : ℝ) < (confRank q.2.val a : ℝ) :=
                Nat.cast_lt.2 (confRank_lt_of_lt hlt)
              rcases eq_or_lt_of_le ht0 with htz | htp
              · rw [← htz] at hval; simp only [sub_zero, one_mul, zero_mul, add_zero] at hval
                linarith
              · nlinarith⟩)
      ?_ ?_ ?_ ?_
    · refine continuous_quotient_mk'.comp <| Continuous.subtype_mk (continuous_pi fun i =>
        continuous_pi fun _ => ?_) _
      have ht : Continuous (fun q : UI × OrderedConf 1 k => (q.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).mul ((continuous_confRank i).comp continuous_snd)).add
        (ht.mul (((continuous_apply 0).comp ((continuous_apply i).comp
          (continuous_subtype_val.comp continuous_snd)))))
    · intro t f₁ f₂ ⟨σ, hσ⟩
      have hf : (fun i => f₁.val (σ i)) = f₂.val := funext hσ
      refine Quotient.sound ⟨σ, fun i => ?_⟩
      have hr : confRank f₁.val (σ i) = confRank f₂.val i := by
        rw [← hf]; exact (confRank_perm f₁.val σ i).symm
      simp [hr, hσ i]
    · intro f
      refine Quotient.sound ⟨(confRankPerm f).symm, fun i => ?_⟩
      funext c
      dsimp only [base]
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      change ((confRankPerm f ((confRankPerm f).symm i) : Fin k) : ℝ) = (i : ℝ)
      rw [(confRankPerm f).apply_symm_apply i]
    · intro f
      refine Quotient.sound ⟨Equiv.refl _, fun i => ?_⟩
      funext c
      rw [Subsingleton.elim c 0]
      simp
  · have heq : toF.comp invF = ContinuousMap.id PUnit := by
      ext ⟨⟩
    rw [heq]

end Part3

section Part4

def vecToComplex (v : Fin 2 → ℝ) : ℂ := ⟨v 0, v 1⟩

def complexToVec (z : ℂ) : Fin 2 → ℝ := fun i => if i = 0 then z.re else z.im

lemma vecToComplex_complexToVec (z : ℂ) : vecToComplex (complexToVec z) = z := by
  apply Complex.ext <;> simp [vecToComplex, complexToVec]

lemma complexToVec_vecToComplex (v : Fin 2 → ℝ) : complexToVec (vecToComplex v) = v := by
  funext i
  fin_cases i <;> simp [vecToComplex, complexToVec]

lemma vecToComplex_injective : Function.Injective vecToComplex :=
  Function.LeftInverse.injective complexToVec_vecToComplex

lemma continuous_vecToComplex : Continuous vecToComplex := by
  have h : vecToComplex = fun v => (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
    funext v
    apply Complex.ext <;> simp [vecToComplex]
  rw [h]
  exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
    ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)

lemma continuous_complexToVec : Continuous complexToVec := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa [complexToVec] using Complex.continuous_re
  · simpa [complexToVec] using Complex.continuous_im

noncomputable def circleNormalize (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / ‖z‖
  property := mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.2 hz),
      div_self (norm_ne_zero_iff.2 hz)]

lemma conf22_diff_ne_zero (f : OrderedConf 2 2) :
    vecToComplex (f.val 0) - vecToComplex (f.val 1) ≠ 0 := by
  intro h
  have heq : f.val 0 = f.val 1 := vecToComplex_injective (sub_eq_zero.1 h)
  exact absurd (f.property heq) (by decide)

noncomputable def halfCircleOrdered (t : ℝ) : OrderedConf 2 2 :=
  ⟨fun i => complexToVec (if i = 0 then (Circle.exp (t / 2) : ℂ) else -(Circle.exp (t / 2) : ℂ)),
    fun a b hab => by
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        have hc := congrArg vecToComplex hab
        change (Circle.exp (t / 2) : ℂ) = -(Circle.exp (t / 2) : ℂ) at hc
        have h0 : (Circle.exp (t / 2) : ℂ) = 0 := by
          have : (2 : ℂ) * (Circle.exp (t / 2) : ℂ) = 0 := by linear_combination hc
          exact (mul_eq_zero.1 this).resolve_left (by norm_num)
        exact Circle.coe_ne_zero _ h0
      · exfalso
        have hc := congrArg vecToComplex hab
        change -(Circle.exp (t / 2) : ℂ) = (Circle.exp (t / 2) : ℂ) at hc
        have h0 : (Circle.exp (t / 2) : ℂ) = 0 := by
          have : (2 : ℂ) * (Circle.exp (t / 2) : ℂ) = 0 := by linear_combination -hc
          exact (mul_eq_zero.1 this).resolve_left (by norm_num)
        exact Circle.coe_ne_zero _ h0
      · rfl⟩

lemma halfCircleOrdered_add_zmultiples (t : ℝ) (m : ℤ) :
    (confPermSetoid 2 2).r (halfCircleOrdered (t + m * (2 * Real.pi))) (halfCircleOrdered t) := by
  have hexp : Circle.exp ((t + m * (2 * Real.pi)) / 2) =
      Circle.exp (t / 2) * (-1 : Circle) ^ m := by
    have hdiv : (t + m * (2 * Real.pi)) / 2 = t / 2 + m * Real.pi := by ring
    rw [hdiv, Circle.exp_add, Circle.exp_intCast_mul]
    congr 1
    have hpi : Circle.exp Real.pi = (-1 : Circle) := by
      ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    rw [hpi]
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨Equiv.refl _, fun i => ?_⟩
    have hm1 : (-1 : Circle) ^ m = 1 := by rw [hk, ← two_mul]; simp [zpow_mul]
    simp [halfCircleOrdered, hexp, hm1]
  · refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    have hm1 : (-1 : Circle) ^ m = -1 := by rw [hk]; simp [zpow_add, zpow_mul]
    fin_cases i <;> simp [halfCircleOrdered, hexp, hm1]

noncomputable def addCircleToConf22 : AddCircle (2 * Real.pi) → UnorderedConf 2 2 :=
  Quotient.lift (fun t => Quotient.mk (confPermSetoid 2 2) (halfCircleOrdered t))
    (fun t₁ t₂ h => by
      change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)) t₁ t₂ at h
      rw [QuotientAddGroup.leftRel_apply] at h
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      have ht : t₂ = t₁ + m * (2 * Real.pi) := by
        have hsub : m • (2 * Real.pi) = -t₁ + t₂ := hm
        rw [zsmul_eq_mul] at hsub
        linarith
      rw [ht]
      exact Quotient.sound ((confPermSetoid 2 2).iseqv.symm (halfCircleOrdered_add_zmultiples t₁ m)))

lemma continuous_addCircleToConf22 : Continuous addCircleToConf22 := by
  refine continuous_coinduced_dom.mpr <| continuous_quotient_mk'.comp <| Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_complexToVec.comp ?_
  fin_cases i
  · exact continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_id.div_const 2))
  · exact (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_id.div_const 2))).neg

noncomputable def conf22HomotopyPt (s : ℝ) (f : OrderedConf 2 2) (i : Fin 2) : Fin 2 → ℝ :=
  let z0 := vecToComplex (f.val 0)
  let z1 := vecToComplex (f.val 1)
  let d := z0 - z1
  let m := (z0 + z1) / 2
  let ms := s • m
  let rs := s * (1 / 2) + (1 - s) * (1 / ‖d‖)
  complexToVec (if i = 0 then ms + (rs : ℂ) * d else ms - (rs : ℂ) * d)

lemma conf22HomotopyPt_inj (s : UI) (f : OrderedConf 2 2) :
    Function.Injective (conf22HomotopyPt (s : ℝ) f) := by
  intro a b hab
  have hd : vecToComplex (f.val 0) - vecToComplex (f.val 1) ≠ 0 := conf22_diff_ne_zero f
  have hrs : 0 < (s : ℝ) * (1 / 2) + (1 - (s : ℝ)) *
      (1 / ‖vecToComplex (f.val 0) - vecToComplex (f.val 1)‖) := by
    have hdn : 0 < 1 / ‖vecToComplex (f.val 0) - vecToComplex (f.val 1)‖ :=
      one_div_pos.2 (norm_pos_iff.2 hd)
    rcases eq_or_lt_of_le s.2.1 with htz | htp
    · rw [← htz]; simpa using hdn
    · nlinarith [s.2.2]
  have h2rs : (2 : ℂ) * (((s : ℝ) * (1 / 2) + (1 - (s : ℝ)) *
      (1 / ‖vecToComplex (f.val 0) - vecToComplex (f.val 1)‖) : ℝ) : ℂ) *
      (vecToComplex (f.val 0) - vecToComplex (f.val 1)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hd
    exact Complex.ofReal_ne_zero.2 hrs.ne'
  fin_cases a <;> fin_cases b
  · rfl
  · exfalso
    have hc := congrArg vecToComplex hab
    change ((s : ℝ) • ((vecToComplex (f.val 0) + vecToComplex (f.val 1)) / 2) +
        (((s : ℝ) * (1 / 2) + (1 - (s : ℝ)) *
          (1 / ‖vecToComplex (f.val 0) - vecToComplex (f.val 1)‖) : ℝ) : ℂ) *
          (vecToComplex (f.val 0) - vecToComplex (f.val 1))) =
      ((s : ℝ) • ((vecToComplex (f.val 0) + vecToComplex (f.val 1)) / 2) -
        (((s : ℝ) * (1 / 2) + (1 - (s : ℝ)) *
          (1 / ‖vecToComplex (f.val 0) - vecToComplex (f.val 1)‖) : ℝ) : ℂ) *
          (vecToComplex (f.val 0) - vecToComplex (f.val 1))) at hc
    exact h2rs (by linear_combination hc)
  · exfalso
    have hc := congrArg vecToComplex hab
    change ((s : ℝ) • ((vecToComplex (f.val 0) + vecToComplex (f.val 1)) / 2) -
        (((s : ℝ) * (1 / 2) + (1 - (s : ℝ)) *
          (1 / ‖vecToComplex (f.val 0) - vecToComplex (f.val 1)‖) : ℝ) : ℂ) *
          (vecToComplex (f.val 0) - vecToComplex (f.val 1))) =
      ((s : ℝ) • ((vecToComplex (f.val 0) + vecToComplex (f.val 1)) / 2) +
        (((s : ℝ) * (1 / 2) + (1 - (s : ℝ)) *
          (1 / ‖vecToComplex (f.val 0) - vecToComplex (f.val 1)‖) : ℝ) : ℂ) *
          (vecToComplex (f.val 0) - vecToComplex (f.val 1))) at hc
    exact h2rs (by linear_combination -hc)
  · rfl

noncomputable def unorderedConfTwoTwoHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (UnorderedConf 2 2) Circle := by
  let toF : C(UnorderedConf 2 2, Circle) :=
    { toFun := Quotient.lift
        (fun f => (circleNormalize (vecToComplex (f.val 0) - vecToComplex (f.val 1))
          (conf22_diff_ne_zero f)) ^ 2)
        (fun f₁ f₂ ⟨σ, hσ⟩ => by
          have h01 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
            have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
            have htwo : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
            rcases htwo (σ 0) with h0 | h0 <;> rcases htwo (σ 1) with h1 | h1 <;> simp_all
          rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hdiff : vecToComplex (f₁.val 0) - vecToComplex (f₁.val 1) =
                vecToComplex (f₂.val 0) - vecToComplex (f₂.val 1) := by
              rw [← hσ 0, ← hσ 1, h0, h1]
            apply Circle.ext; simp [circleNormalize, hdiff]
          · have hdiff : vecToComplex (f₁.val 0) - vecToComplex (f₁.val 1) =
                -(vecToComplex (f₂.val 0) - vecToComplex (f₂.val 1)) := by
              rw [← hσ 0, ← hσ 1, h0, h1]; ring
            have hnorm : circleNormalize (vecToComplex (f₁.val 0) - vecToComplex (f₁.val 1))
                (conf22_diff_ne_zero f₁) =
                -(circleNormalize (vecToComplex (f₂.val 0) - vecToComplex (f₂.val 1))
                  (conf22_diff_ne_zero f₂)) := by
              apply Circle.ext
              rw [Circle.coe_neg]
              dsimp only [circleNormalize]
              rw [hdiff, norm_neg, neg_div]
            rw [hnorm, neg_sq])
      continuous_toFun := by
        refine continuous_coinduced_dom.mpr ?_
        have hd : Continuous (fun f : OrderedConf 2 2 =>
            vecToComplex (f.val 0) - vecToComplex (f.val 1)) :=
          (continuous_vecToComplex.comp ((continuous_apply 0).comp continuous_subtype_val)).sub
            (continuous_vecToComplex.comp ((continuous_apply 1).comp continuous_subtype_val))
        have hval : Continuous (fun f : OrderedConf 2 2 =>
            (circleNormalize (vecToComplex (f.val 0) - vecToComplex (f.val 1))
              (conf22_diff_ne_zero f) : ℂ)) :=
          hd.div (Complex.continuous_ofReal.comp hd.norm) fun f => by
            simp [norm_ne_zero_iff.2 (conf22_diff_ne_zero f)]
        exact Continuous.pow (Continuous.subtype_mk hval _) 2 }
  let invF : C(Circle, UnorderedConf 2 2) :=
    ⟨addCircleToConf22 ∘ AddCircle.homeomorphCircle'.symm,
      continuous_addCircleToConf22.comp AddCircle.homeomorphCircle'.symm.continuous⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := ?_
      right_inv := ?_ }
  · refine quotient_homotopic
      (fun q => Quotient.mk (confPermSetoid 2 2)
        ⟨conf22HomotopyPt (q.1 : ℝ) q.2, conf22HomotopyPt_inj q.1 q.2⟩)
      ?_ ?_ ?_ ?_
    · refine continuous_quotient_mk'.comp <| Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => continuous_complexToVec.comp ?_
      have hs : Continuous (fun q : UI × OrderedConf 2 2 => (q.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hz0 : Continuous (fun q : UI × OrderedConf 2 2 => vecToComplex (q.2.val 0)) :=
        continuous_vecToComplex.comp ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))
      have hz1 : Continuous (fun q : UI × OrderedConf 2 2 => vecToComplex (q.2.val 1)) :=
        continuous_vecToComplex.comp ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))
      have hd : Continuous (fun q : UI × OrderedConf 2 2 =>
          vecToComplex (q.2.val 0) - vecToComplex (q.2.val 1)) := hz0.sub hz1
      have hm : Continuous (fun q : UI × OrderedConf 2 2 =>
          (vecToComplex (q.2.val 0) + vecToComplex (q.2.val 1)) / 2) :=
        (hz0.add hz1).div_const 2
      have hms : Continuous (fun q : UI × OrderedConf 2 2 =>
          (q.1 : ℝ) • ((vecToComplex (q.2.val 0) + vecToComplex (q.2.val 1)) / 2)) :=
        hs.smul hm
      have hrs : Continuous (fun q : UI × OrderedConf 2 2 =>
          (q.1 : ℝ) * (1 / 2) + (1 - (q.1 : ℝ)) *
            (1 / ‖vecToComplex (q.2.val 0) - vecToComplex (q.2.val 1)‖)) :=
        (hs.mul continuous_const).add
          ((continuous_const.sub hs).mul
            (continuous_const.div hd.norm fun q => norm_ne_zero_iff.2 (conf22_diff_ne_zero q.2)))
      have hterm : Continuous (fun q : UI × OrderedConf 2 2 =>
          (((q.1 : ℝ) * (1 / 2) + (1 - (q.1 : ℝ)) *
            (1 / ‖vecToComplex (q.2.val 0) - vecToComplex (q.2.val 1)‖) : ℝ) : ℂ) *
            (vecToComplex (q.2.val 0) - vecToComplex (q.2.val 1))) :=
        (Complex.continuous_ofReal.comp hrs).mul hd
      fin_cases i
      · exact hms.add hterm
      · exact hms.sub hterm
    · intro s f₁ f₂ ⟨σ, hσ⟩
      have h01 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
        have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
        have htwo : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
        rcases htwo (σ 0) with h0 | h0 <;> rcases htwo (σ 1) with h1 | h1 <;> simp_all
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · refine Quotient.sound ⟨Equiv.refl _, fun i => ?_⟩
        have h0' : f₁.val 0 = f₂.val 0 := by simpa [h0] using hσ 0
        have h1' : f₁.val 1 = f₂.val 1 := by simpa [h1] using hσ 1
        simp [conf22HomotopyPt, h0', h1']
      · refine Quotient.sound ⟨Equiv.swap 0 1, fun i => ?_⟩
        have h0' : f₁.val 1 = f₂.val 0 := by simpa [h0] using hσ 0
        have h1' : f₁.val 0 = f₂.val 1 := by simpa [h1] using hσ 1
        have hnorm : ‖vecToComplex (f₁.val 0) - vecToComplex (f₁.val 1)‖ =
            ‖vecToComplex (f₂.val 0) - vecToComplex (f₂.val 1)‖ := by
          rw [h1', h0', norm_sub_rev]
        fin_cases i
        · change conf22HomotopyPt (s : ℝ) f₁ 1 = conf22HomotopyPt (s : ℝ) f₂ 0
          dsimp only [conf22HomotopyPt]
          congr 1
          rw [hnorm, h0', h1']
          simp only [Fin.reduceEq, ite_false, ite_true]
          ring
        · change conf22HomotopyPt (s : ℝ) f₁ 0 = conf22HomotopyPt (s : ℝ) f₂ 1
          dsimp only [conf22HomotopyPt]
          congr 1
          rw [hnorm, h0', h1']
          simp only [Fin.reduceEq, ite_false, ite_true]
          ring
    · intro f
      set u : Circle := circleNormalize (vecToComplex (f.val 0) - vecToComplex (f.val 1))
        (conf22_diff_ne_zero f)
      have htoF : toF (Quotient.mk (confPermSetoid 2 2) f) = u ^ 2 := rfl
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective
        (AddCircle.homeomorphCircle'.symm (toF (Quotient.mk (confPermSetoid 2 2) f)))
      have ha : Circle.exp t = u ^ 2 := by
        have h1 : AddCircle.homeomorphCircle' (t : AddCircle (2 * Real.pi)) =
            toF (Quotient.mk (confPermSetoid 2 2) f) := by
          rw [ht, AddCircle.homeomorphCircle'.apply_symm_apply]
        rwa [AddCircle.homeomorphCircle'_apply_mk, htoF] at h1
      have hsq : (Circle.exp (t / 2)) ^ 2 = u ^ 2 := by
        rw [← ha, ← Circle.exp_natCast_mul]
        congr 1; ring
      have hor : Circle.exp (t / 2) = u ∨ Circle.exp (t / 2) = -u :=
        (eq_or_eq_neg_of_sq_eq_sq (Circle.exp (t / 2) : ℂ) (u : ℂ)
          (by simpa [Circle.coe_pow] using congrArg Subtype.val hsq)).imp
          (fun h1 => Circle.ext h1) (fun h2 => Circle.ext h2)
      have hinv_eq : invF (toF (Quotient.mk (confPermSetoid 2 2) f)) =
          Quotient.mk (confPermSetoid 2 2) (halfCircleOrdered t) := by
        change addCircleToConf22
          (AddCircle.homeomorphCircle'.symm (toF (Quotient.mk (confPermSetoid 2 2) f))) = _
        rw [← ht]
        rfl
      change Quotient.mk (confPermSetoid 2 2)
          ⟨conf22HomotopyPt 0 f, conf22HomotopyPt_inj 0 f⟩ =
        invF (toF (Quotient.mk (confPermSetoid 2 2) f))
      rw [hinv_eq]
      rcases hor with hpos | hneg
      · refine Quotient.sound ⟨Equiv.refl _, fun i => ?_⟩
        fin_cases i
        · change conf22HomotopyPt 0 f 0 = (halfCircleOrdered t).val 0
          dsimp only [conf22HomotopyPt, halfCircleOrdered]
          congr 1
          rw [if_pos rfl, if_pos rfl, hpos]
          simp only [u, circleNormalize, zero_smul, zero_mul, sub_zero, one_mul, zero_add,
            one_div, div_eq_mul_inv]
          push_cast
          ring
        · change conf22HomotopyPt 0 f 1 = (halfCircleOrdered t).val 1
          dsimp only [conf22HomotopyPt, halfCircleOrdered]
          congr 1
          rw [if_neg (by decide), if_neg (by decide), hpos]
          simp only [u, circleNormalize, zero_smul, zero_mul, sub_zero, one_mul, zero_sub,
            one_div, div_eq_mul_inv]
          push_cast
          ring
      · refine Quotient.sound ⟨Equiv.swap 0 1, fun i => ?_⟩
        fin_cases i
        · change conf22HomotopyPt 0 f 1 = (halfCircleOrdered t).val 0
          dsimp only [conf22HomotopyPt, halfCircleOrdered]
          congr 1
          rw [if_neg (by decide), if_pos rfl, hneg, Circle.coe_neg]
          simp only [u, circleNormalize, zero_smul, zero_mul, sub_zero, one_mul, zero_sub,
            one_div, div_eq_mul_inv]
          push_cast
          ring
        · change conf22HomotopyPt 0 f 0 = (halfCircleOrdered t).val 1
          dsimp only [conf22HomotopyPt, halfCircleOrdered]
          congr 1
          rw [if_pos rfl, if_neg (by decide), hneg, Circle.coe_neg]
          simp only [u, circleNormalize, zero_smul, zero_mul, sub_zero, one_mul, zero_add,
            one_div, div_eq_mul_inv]
          push_cast
          ring
    · intro f
      refine Quotient.sound ⟨Equiv.refl _, fun i => ?_⟩
      fin_cases i
      · change conf22HomotopyPt 1 f 0 = f.val 0
        dsimp only [conf22HomotopyPt]
        simp only [ite_true, one_smul, one_mul, sub_self, zero_mul, add_zero, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_ofNat]
        have hring : (vecToComplex (f.val 0) + vecToComplex (f.val 1)) / 2 +
            1 / 2 * (vecToComplex (f.val 0) - vecToComplex (f.val 1)) =
            vecToComplex (f.val 0) := by ring
        rw [hring, complexToVec_vecToComplex]
      · change conf22HomotopyPt 1 f 1 = f.val 1
        dsimp only [conf22HomotopyPt]
        simp only [Fin.reduceEq, ite_false, one_smul, one_mul, sub_self, zero_mul, add_zero,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        have hring : (vecToComplex (f.val 0) + vecToComplex (f.val 1)) / 2 -
            1 / 2 * (vecToComplex (f.val 0) - vecToComplex (f.val 1)) =
            vecToComplex (f.val 1) := by ring
        rw [hring, complexToVec_vecToComplex]
  · have heq : toF.comp invF = ContinuousMap.id Circle := by
      refine ContinuousMap.ext fun w => ?_
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (AddCircle.homeomorphCircle'.symm w)
      have hw : w = Circle.exp t := by
        have h1 : w = AddCircle.homeomorphCircle' (AddCircle.homeomorphCircle'.symm w) :=
          (AddCircle.homeomorphCircle'.apply_symm_apply w).symm
        rw [← ht, AddCircle.homeomorphCircle'_apply_mk] at h1
        exact h1
      have hinv_w : invF w = Quotient.mk (confPermSetoid 2 2) (halfCircleOrdered t) := by
        change addCircleToConf22 (AddCircle.homeomorphCircle'.symm w) = _
        rw [← ht]
        rfl
      rw [ContinuousMap.comp_apply, hinv_w, ContinuousMap.id_apply, hw]
      change (circleNormalize (vecToComplex ((halfCircleOrdered t).val 0) -
          vecToComplex ((halfCircleOrdered t).val 1))
          (conf22_diff_ne_zero (halfCircleOrdered t))) ^ 2 = Circle.exp t
      have hdiff : vecToComplex ((halfCircleOrdered t).val 0) -
          vecToComplex ((halfCircleOrdered t).val 1) =
          2 * (Circle.exp (t / 2) : ℂ) := by
        simp only [halfCircleOrdered, Fin.isValue, ite_true, vecToComplex_complexToVec,
          Fin.reduceEq, ite_false]
        ring
      have hnorm : ‖2 * (Circle.exp (t / 2) : ℂ)‖ = 2 := by
        rw [norm_mul, Complex.norm_ofNat, Circle.norm_coe, mul_one]
      have hnorm_circ : circleNormalize (vecToComplex ((halfCircleOrdered t).val 0) -
          vecToComplex ((halfCircleOrdered t).val 1)) (conf22_diff_ne_zero (halfCircleOrdered t)) =
          Circle.exp (t / 2) := by
        ext
        simp only [circleNormalize, hdiff, hnorm, Complex.ofReal_ofNat]
        ring
      rw [hnorm_circ, ← Circle.exp_natCast_mul]
      congr 1; ring
    rw [heq]

end Part4

end OMA.P_mo_486037

theorem OMA.solution : type_of% @OMA.S_mo_486037.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    exact ⟨OMA.P_mo_486037.segalMul_assoc m,
      OMA.P_mo_486037.segalMul_one_left m,
      OMA.P_mo_486037.segalMul_one_right m,
      ⟨OMA.P_mo_486037.sigmaHomotopyEquiv (OMA.P_mo_486037.boundedHomotopyEquivUnordered m)⟩⟩
  · refine ⟨fun n => ⟨OMA.P_mo_486037.labeledConfEquiv n⟩, fun m => ?_⟩
    exact ⟨OMA.P_mo_486037.labeledSegalEquiv m,
      OMA.P_mo_486037.labeledSegalEquiv_one m,
      OMA.P_mo_486037.labeledSegalEquiv_mul m⟩
  · intro k
    exact ⟨OMA.P_mo_486037.unorderedConfOneHomotopyEquiv k⟩
  · exact ⟨OMA.P_mo_486037.unorderedConfTwoTwoHomotopyEquiv⟩
