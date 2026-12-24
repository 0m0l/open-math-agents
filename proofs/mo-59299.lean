import OMAStatements.S_mo_59299
import Mathlib

namespace OMA.H59299
open scoped TensorProduct

section
variable {k G V : Type} [CommRing k] [StarRing k] [Group G] (H : Subgroup G)
  [AddCommGroup V] [Module k V] (ρ : Representation k H V)

abbrev Qt := Quotient (QuotientGroup.rightRel H)

def qq (g : G) : Qt H := Quotient.mk (QuotientGroup.rightRel H) g

noncomputable def rep (g : G) : G := (qq H g).out

lemma qq_eq_iff (a b : G) : qq H a = qq H b ↔ b * a⁻¹ ∈ H := by
  unfold qq
  rw [Quotient.eq]
  exact QuotientGroup.rightRel_apply

lemma qq_out (q : Qt H) : qq H q.out = q := Quotient.out_eq q

lemma qq_rep (g : G) : qq H (rep H g) = qq H g := qq_out H _

lemma rep_mem (g : G) : rep H g * g⁻¹ ∈ H := by
  have := (qq_eq_iff H (rep H g) g).1 (qq_rep H g)
  have := H.inv_mem this
  simpa [mul_inv_rev] using this

lemma rep_eq_of (a b : G) (h : qq H a = qq H b) : rep H a = rep H b := by
  unfold rep; rw [h]

noncomputable def cH (g : G) : H := ⟨rep H g * g⁻¹, rep_mem H g⟩

lemma cH_coe (g : G) : ((cH H g : H) : G) = rep H g * g⁻¹ := rfl

noncomputable def Ψg (g : G) : V →ₗ[k] (Qt H →₀ V) :=
  (Finsupp.lsingle (qq H g)) ∘ₗ (ρ (cH H g))

noncomputable def T : MonoidAlgebra k G ⊗[k] V →ₗ[k] (Qt H →₀ V) :=
  TensorProduct.lift ((Finsupp.linearCombination k (Ψg H ρ)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)

lemma T_single (g : G) (c : k) (v : V) :
    T H ρ (MonoidAlgebra.single g c ⊗ₜ[k] v) = c • Finsupp.single (qq H g) (ρ (cH H g) v) := by
  simp [T, Ψg]

lemma qq_mul (h : G) (hh : h ∈ H) (g : G) : qq H (h * g) = qq H g := by
  rw [qq_eq_iff]
  have : g * (h * g)⁻¹ = h⁻¹ := by group
  rw [this]; exact H.inv_mem hh

lemma cH_mul (h : H) (g : G) : cH H ((h : G) * g) * h = cH H g := by
  apply Subtype.ext
  have e : rep H ((h : G) * g) = rep H g := rep_eq_of H _ _ (qq_mul H h h.2 g)
  simp only [Subgroup.coe_mul, cH_coe, e]
  group

lemma T_inv (h : H) :
    T H ρ ∘ₗ (Representation.tprod ((Representation.leftRegular k G).comp H.subtype) ρ) h =
      T H ρ := by
  apply TensorProduct.ext'
  intro a v
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.add_tmul, map_add] at ha hb ⊢
    rw [ha, hb]
  | single g c =>
    simp only [LinearMap.coe_comp, Function.comp_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Representation.ofMulAction_single, smul_eq_mul, T_single]
    rw [qq_mul H h h.2 g, ← cH_mul H h g, map_mul, Module.End.mul_apply]

noncomputable def Ψ : Representation.IndV H.subtype ρ →ₗ[k] (Qt H →₀ V) :=
  Representation.Coinvariants.lift _ (T H ρ) (T_inv H ρ)

lemma Ψ_mk (g : G) (v : V) :
    Ψ H ρ (Representation.IndV.mk H.subtype ρ g v) = Finsupp.single (qq H g) (ρ (cH H g) v) := by
  simp only [Ψ, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
    Representation.Coinvariants.lift_mk]
  rw [T_single, one_smul]

noncomputable def Θ : (Qt H →₀ V) →ₗ[k] Representation.IndV H.subtype ρ :=
  Finsupp.lsum k (fun q ↦ Representation.IndV.mk H.subtype ρ q.out)

lemma Θ_single (q : Qt H) (v : V) :
    Θ H ρ (Finsupp.single q v) = Representation.IndV.mk H.subtype ρ q.out v := by
  simp [Θ]

lemma mk_rel (h : H) (g : G) (v : V) :
    Representation.IndV.mk H.subtype ρ ((h : G) * g) (ρ h v) =
      Representation.IndV.mk H.subtype ρ g v := by
  show Representation.Coinvariants.mk _ (MonoidAlgebra.single ((h : G) * g) (1 : k) ⊗ₜ[k] ρ h v) =
    Representation.Coinvariants.mk _ (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] v)
  rw [← Representation.Coinvariants.mk_self_apply _ h (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] v)]
  congr 1
  simp [Representation.tprod_apply, Representation.ofMulAction_single]

lemma ΘΨ (x : Representation.IndV H.subtype ρ) : Θ H ρ (Ψ H ρ x) = x := by
  have : Θ H ρ ∘ₗ Ψ H ρ = LinearMap.id := by
    apply Representation.IndV.hom_ext
    intro g
    refine LinearMap.ext fun v ↦ ?_
    show Θ H ρ (Ψ H ρ (Representation.IndV.mk H.subtype ρ g v)) =
      Representation.IndV.mk H.subtype ρ g v
    rw [Ψ_mk, Θ_single]
    have : (qq H g).out = ((cH H g : H) : G) * g := by
      rw [cH_coe]; simp [rep]
    rw [this, mk_rel]
  exact congrArg (fun f ↦ f x) this

lemma cH_out (q : Qt H) : cH H q.out = 1 := by
  apply Subtype.ext
  rw [cH_coe]
  have : rep H q.out = q.out := by unfold rep; rw [qq_out]
  rw [this]; simp

lemma ΨΘ (f : Qt H →₀ V) : Ψ H ρ (Θ H ρ f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single q v =>
    rw [Θ_single, Ψ_mk, qq_out, cH_out, map_one, Module.End.one_apply]

lemma IV_induction {P : Representation.IndV H.subtype ρ → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hmk : ∀ g v, P (Representation.IndV.mk H.subtype ρ g v)) (x : Representation.IndV H.subtype ρ) :
    P x := by
  rw [← ΘΨ H ρ x]
  generalize Ψ H ρ x = f
  induction f using Finsupp.induction_linear with
  | zero => simpa using h0
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | single q v => rw [Θ_single]; exact hmk _ _

variable (B : V →ₗ[k] V →ₛₗ[starRingEnd k] k)

noncomputable def Bsum : (Qt H →₀ V) →ₗ[k] (Qt H →₀ V) →ₛₗ[starRingEnd k] k :=
  Finsupp.lsum k (fun q ↦ B.compl₂ (Finsupp.lapply q))

lemma Bsum_single_left (q : Qt H) (v : V) (f : Qt H →₀ V) :
    Bsum H B (Finsupp.single q v) f = B v (f q) := by
  simp [Bsum]

lemma Bsum_single_right (f : Qt H →₀ V) (q : Qt H) (w : V) :
    Bsum H B f (Finsupp.single q w) = B (f q) w := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, Finsupp.add_apply]
  | single q' v =>
    rw [Bsum_single_left]
    by_cases hq : q' = q
    · subst hq; simp
    · simp [Finsupp.single_apply, hq, Ne.symm hq]

lemma Bsum_herm (hB : ∀ v w, star (B v w) = B w v) (f f' : Qt H →₀ V) :
    star (Bsum H B f f') = Bsum H B f' f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 => simp only [map_add, LinearMap.add_apply, star_add, h1, h2]
  | single q v =>
    rw [Bsum_single_left, Bsum_single_right, hB]

noncomputable def BG : Representation.IndV H.subtype ρ →ₗ[k]
    Representation.IndV H.subtype ρ →ₛₗ[starRingEnd k] k :=
  (Bsum H B ∘ₗ Ψ H ρ).compl₂ (Ψ H ρ)

lemma BG_apply (x y : Representation.IndV H.subtype ρ) :
    BG H ρ B x y = Bsum H B (Ψ H ρ x) (Ψ H ρ y) := rfl

open Classical in
lemma BG_mk (g1 g2 : G) (v w : V) :
    BG H ρ B (Representation.IndV.mk H.subtype ρ g1 v) (Representation.IndV.mk H.subtype ρ g2 w) =
      if qq H g1 = qq H g2 then B (ρ (cH H g1) v) (ρ (cH H g2) w) else 0 := by
  rw [BG_apply, Ψ_mk, Ψ_mk, Bsum_single_left, Finsupp.single_apply]
  by_cases h : qq H g1 = qq H g2
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, map_zero]

end

end OMA.H59299

open OMA.H59299 in
theorem OMA.solution : type_of% @OMA.S_mo_59299.main := by
  intro k G V _ _ _ H _ _ ρ B hB hinv
  have hρρ : ∀ (a b : H) (v w : V), B (ρ a v) (ρ b w) = B v (ρ (a⁻¹ * b) w) := by
    intro a b v w
    rw [hinv, map_mul, Module.End.mul_apply]
  refine ⟨BG H ρ B, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [BG_apply, BG_apply]
    exact Bsum_herm H B hB _ _
  · intro g x y
    revert y
    induction x using IV_induction H ρ with
    | h0 => intro y; simp
    | hadd x1 x2 h1 h2 => intro y; simp only [map_add, LinearMap.add_apply, h1, h2]
    | hmk g1 v =>
      intro y
      induction y using IV_induction H ρ with
      | h0 => simp
      | hadd y1 y2 h1 h2 => simp only [map_add, h1, h2]
      | hmk g2 w =>
        rw [Representation.ind_mk, Representation.ind_mk, inv_inv, BG_mk, BG_mk]
        have hc : qq H (g1 * g⁻¹) = qq H g2 ↔ qq H g1 = qq H (g2 * g) := by
          rw [qq_eq_iff, qq_eq_iff]
          constructor <;> intro h <;> convert h using 1 <;> group
        by_cases h1 : qq H (g1 * g⁻¹) = qq H g2
        · have h2 := hc.1 h1
          have hel : (cH H (g1 * g⁻¹))⁻¹ * cH H g2 = (cH H g1)⁻¹ * cH H (g2 * g) := by
            apply Subtype.ext
            have e1 : rep H (g1 * g⁻¹) = rep H g2 := rep_eq_of H _ _ h1
            have e2 : rep H g1 = rep H (g2 * g) := rep_eq_of H _ _ h2
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv, cH_coe, e1, e2]
            group
          rw [if_pos h1, if_pos h2, hρρ, hρρ, hel]
        · have h2 : ¬ qq H g1 = qq H (g2 * g) := fun h ↦ h1 (hc.2 h)
          rw [if_neg h1, if_neg h2]
  · intro v w
    rw [BG_mk, if_pos rfl, hρρ, inv_mul_cancel, map_one, Module.End.one_apply]
  · intro hnd x hx
    have hz : Ψ H ρ x = 0 := by
      ext q
      apply hnd
      intro w
      rw [← Bsum_single_right H B, ← ΨΘ H ρ (Finsupp.single q w), ← BG_apply]
      exact hx _
    rw [← ΘΨ H ρ x, hz, map_zero]
