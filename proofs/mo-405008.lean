import OMAStatements.S_mo_405008
import Mathlib

open OMA.S_mo_405008

namespace MO405008

noncomputable def shift (k : ℤ) : Polynomial ℤ →+* Polynomial ℤ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C k)

lemma shift_X (k : ℤ) : shift k Polynomial.X = Polynomial.X + Polynomial.C k := by
  simp [shift]

lemma shift_zero (p : Polynomial ℤ) : shift 0 p = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | monomial n a =>
    simp only [shift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_zero, add_zero, Polynomial.C_mul_X_pow_eq_monomial]

lemma shift_add (i j : ℤ) (p : Polynomial ℤ) : shift (i + j) p = shift i (shift j p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n a =>
    simp only [shift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    congr 2
    rw [add_assoc, ← map_add]

lemma shift_injective (k : ℤ) : Function.Injective (shift k) := by
  intro p q h
  have h1 := congrArg (shift (-k)) h
  rw [← shift_add, ← shift_add, neg_add_cancel, shift_zero, shift_zero] at h1
  exact h1

abbrev FPoly := ℤ →₀ Polynomial ℤ

noncomputable def smulF (f g : FPoly) : FPoly :=
  f.sum fun i a => g.sum fun j b => Finsupp.single (i + j) (a * shift i b)

noncomputable def oneF : FPoly := Finsupp.single 0 1

lemma smulF_single (i j : ℤ) (a b : Polynomial ℤ) :
    smulF (Finsupp.single i a) (Finsupp.single j b) = Finsupp.single (i + j) (a * shift i b) := by
  unfold smulF
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    simp
  · simp

lemma smulF_add_left (f₁ f₂ g : FPoly) : smulF (f₁ + f₂) g = smulF f₁ g + smulF f₂ g := by
  unfold smulF
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a₁ a₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [add_mul, Finsupp.single_add]

lemma smulF_add_right (f g₁ g₂ : FPoly) : smulF f (g₁ + g₂) = smulF f g₁ + smulF f g₂ := by
  unfold smulF
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Finsupp.sum_add_index']
  · intro j; simp
  · intro j b₁ b₂
    rw [map_add, mul_add, Finsupp.single_add]

lemma smulF_zero_left (g : FPoly) : smulF 0 g = 0 := by
  unfold smulF; simp

lemma smulF_zero_right (f : FPoly) : smulF f 0 = 0 := by
  unfold smulF; simp

lemma smulF_one_left (f : FPoly) : smulF oneF f = f := by
  unfold smulF oneF
  rw [Finsupp.sum_single_index (by simp)]
  simp [shift_zero]

lemma smulF_one_right (f : FPoly) : smulF f oneF = f := by
  unfold smulF oneF
  refine Eq.trans (Finsupp.sum_congr fun i _ => ?_) (Finsupp.sum_single f)
  rw [Finsupp.sum_single_index (by simp)]
  simp

lemma smulF_assoc (f g h : FPoly) : smulF (smulF f g) h = smulF f (smulF g h) := by
  have h1 : ∀ (i : ℤ) (a : Polynomial ℤ) (g h : FPoly),
      smulF (smulF (Finsupp.single i a) g) h = smulF (Finsupp.single i a) (smulF g h) := by
    intro i a g h
    induction g using Finsupp.induction_linear with
    | zero => simp [smulF_zero_left, smulF_zero_right]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [smulF_add_right, smulF_add_left, ih₁, ih₂, smulF_add_left, smulF_add_right]
    | single j b =>
      induction h using Finsupp.induction_linear with
      | zero => simp [smulF_zero_right]
      | add h₁ h₂ ih₁ ih₂ =>
        rw [smulF_add_right, ih₁, ih₂, smulF_add_right, smulF_add_right]
      | single k c =>
        simp only [smulF_single, map_mul, shift_add, add_assoc, mul_assoc]
  induction f using Finsupp.induction_linear with
  | zero => simp [smulF_zero_left]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [smulF_add_left, smulF_add_left, ih₁, ih₂, smulF_add_left]
  | single i a => exact h1 i a g h

lemma smulF_apply (f g : FPoly) (k : ℤ) :
    smulF f g k = ∑ i ∈ f.support, ∑ j ∈ g.support,
      if i + j = k then f i * shift i (g j) else 0 := by
  unfold smulF
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.single_apply]

structure S where
  toF : FPoly

lemma S.ext {f g : S} (h : f.toF = g.toF) : f = g := by
  cases f; cases g; cases h; rfl

noncomputable instance instAddCommGroupS : AddCommGroup S :=
  Equiv.addCommGroup ⟨S.toF, S.mk, fun _ => rfl, fun _ => rfl⟩

noncomputable instance instRingS : Ring S where
  mul f g := ⟨smulF f.toF g.toF⟩
  one := ⟨oneF⟩
  left_distrib a b c := S.ext (smulF_add_right a.toF b.toF c.toF)
  right_distrib a b c := S.ext (smulF_add_left a.toF b.toF c.toF)
  zero_mul a := S.ext (smulF_zero_left a.toF)
  mul_zero a := S.ext (smulF_zero_right a.toF)
  mul_assoc a b c := S.ext (smulF_assoc a.toF b.toF c.toF)
  one_mul a := S.ext (smulF_one_left a.toF)
  mul_one a := S.ext (smulF_one_right a.toF)

instance instNontrivialS : Nontrivial S := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h0 : (1 : S).toF 0 = (0 : S).toF 0 := congrArg (fun f : S => f.toF 0) h
  change oneF 0 = 0 at h0
  simp [oneF] at h0

instance instNoZeroDivisorsS : NoZeroDivisors S where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro f g hfg
    by_contra h
    push Not at h
    rcases h with ⟨hf, hg⟩
    have hf' : f.toF ≠ 0 := fun h0 => hf (S.ext h0)
    have hg' : g.toF ≠ 0 := fun h0 => hg (S.ext h0)
    have hfs : f.toF.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf'
    have hgs : g.toF.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg'
    let im : ℤ := f.toF.support.max' hfs
    let jm : ℤ := g.toF.support.max' hgs
    have him : im ∈ f.toF.support := Finset.max'_mem f.toF.support hfs
    have hjm : jm ∈ g.toF.support := Finset.max'_mem g.toF.support hgs
    have hval : (f * g).toF (im + jm) = f.toF im * shift im (g.toF jm) := by
      change smulF f.toF g.toF (im + jm) = _
      rw [smulF_apply, Finset.sum_eq_single im]
      · rw [Finset.sum_eq_single jm]
        · simp
        · intro j hj _
          have hle : j ≤ jm := Finset.le_max' g.toF.support j hj
          have hlt : im + j ≠ im + jm := by omega
          simp [hlt]
        · intro hnot; exact absurd hjm hnot
      · intro i hi hne
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlei : i ≤ im := Finset.le_max' f.toF.support i hi
        have hlej : j ≤ jm := Finset.le_max' g.toF.support j hj
        have hlt : i + j ≠ im + jm := by omega
        simp [hlt]
      · intro hnot; exact absurd him hnot
    rw [hfg] at hval
    change (0 : Polynomial ℤ) = f.toF im * shift im (g.toF jm) at hval
    have hfi : f.toF im ≠ 0 := Finsupp.mem_support_iff.mp him
    have hgj : g.toF jm ≠ 0 := Finsupp.mem_support_iff.mp hjm
    have hsgj : shift im (g.toF jm) ≠ 0 := fun h0 =>
      hgj (shift_injective im (by rw [h0, map_zero]))
    exact mul_ne_zero hfi hsgj hval.symm

instance instIsDomainS : IsDomain S := {}

noncomputable def R : Subring S where
  carrier := {f : S | ∀ k : ℤ, k ≠ 0 → (f.toF k).eval 0 = 0}
  one_mem' k hk := by
    change (oneF k).eval 0 = 0
    simp [oneF, hk.symm]
  zero_mem' k _ := by
    change ((0 : FPoly) k).eval 0 = 0
    simp
  add_mem' {f g} hf hg k hk := by
    change (f.toF k + g.toF k).eval 0 = 0
    rw [Polynomial.eval_add, hf k hk, hg k hk, add_zero]
  neg_mem' {f} hf k hk := by
    change (-f.toF k).eval 0 = 0
    rw [Polynomial.eval_neg, hf k hk, neg_zero]
  mul_mem' {f g} hf hg k hk := by
    change (smulF f.toF g.toF k).eval 0 = 0
    rw [smulF_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · rw [Polynomial.eval_mul]
      by_cases hi : i = 0
      · subst hi
        have hjk : j = k := by omega
        rw [shift_zero, hjk, hg k hk, mul_zero]
      · rw [hf i hi, zero_mul]
    · simp

noncomputable def eps : R →+* ℤ where
  toFun f := (f.1.toF 0).eval 0
  map_one' := by
    change (oneF 0).eval 0 = 1
    simp [oneF]
  map_zero' := by
    change ((0 : FPoly) 0).eval 0 = 0
    simp
  map_add' f g := by
    change (f.1.toF 0 + g.1.toF 0).eval 0 = _
    rw [Polynomial.eval_add]
  map_mul' f g := by
    change (smulF f.1.toF g.1.toF 0).eval 0 = (f.1.toF 0).eval 0 * (g.1.toF 0).eval 0
    rw [smulF_apply, Polynomial.eval_finsetSum]
    have hterm : ∀ i ∈ f.1.toF.support,
        (∑ j ∈ g.1.toF.support, if i + j = 0 then f.1.toF i * shift i (g.1.toF j) else 0).eval 0 =
          if i = 0 then (f.1.toF 0).eval 0 * (g.1.toF 0).eval 0 else 0 := by
      intro i _
      rw [Polynomial.eval_finsetSum]
      by_cases hi : i = 0
      · subst hi
        rw [if_pos rfl]
        by_cases h0 : (0 : ℤ) ∈ g.1.toF.support
        · rw [Finset.sum_eq_single 0]
          · simp [shift_zero]
          · intro j _ hj0
            simp [hj0]
          · intro hnot; exact absurd h0 hnot
        · have hg0 : g.1.toF 0 = 0 := Finsupp.notMem_support_iff.mp h0
          rw [hg0, Polynomial.eval_zero, mul_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
          simp [hj0]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs
        · rw [Polynomial.eval_mul, f.2 i hi, zero_mul]
        · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases h0 : (0 : ℤ) ∈ f.1.toF.support
    · simp [h0]
    · have hf0 : f.1.toF 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp [hf0]

noncomputable def I : Ideal R := RingHom.ker eps

lemma I_ne_top : I ≠ ⊤ := by
  intro h
  have h1 : (1 : R) ∈ I := h ▸ Submodule.mem_top
  have h0 : eps 1 = 0 := h1
  rw [map_one] at h0
  exact one_ne_zero h0

noncomputable def e11 : R := ⟨⟨Finsupp.single 0 (-Polynomial.X)⟩, fun k hk => by
  simp [hk.symm]⟩

noncomputable def e12 : R := ⟨⟨Finsupp.single 1 Polynomial.X⟩, fun k _ => by
  by_cases h : (1 : ℤ) = k <;> simp [h]⟩

noncomputable def e21 : R := ⟨⟨Finsupp.single (-1) (-Polynomial.X)⟩, fun k _ => by
  by_cases h : (-1 : ℤ) = k <;> simp [h]⟩

noncomputable def e22 : R := ⟨⟨Finsupp.single 0 Polynomial.X⟩, fun k hk => by
  simp [hk.symm]⟩

lemma e_mem_I : e11 ∈ I ∧ e12 ∈ I ∧ e21 ∈ I ∧ e22 ∈ I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (change eps _ = 0; simp [eps, e11, e12, e21, e22])

lemma e_idemp_11 : e11 * e11 + e12 * e21 = e11 := by
  apply Subtype.ext; apply S.ext
  change smulF (Finsupp.single 0 (-Polynomial.X)) (Finsupp.single 0 (-Polynomial.X)) +
    smulF (Finsupp.single 1 Polynomial.X) (Finsupp.single (-1) (-Polynomial.X)) =
    Finsupp.single 0 (-Polynomial.X)
  rw [smulF_single, smulF_single, shift_zero, map_neg, shift_X]
  simp only [add_zero, add_neg_cancel]
  rw [← Finsupp.single_add]
  congr 1
  simp only [map_one]
  ring

lemma e_idemp_12 : e11 * e12 + e12 * e22 = e12 := by
  apply Subtype.ext; apply S.ext
  change smulF (Finsupp.single 0 (-Polynomial.X)) (Finsupp.single 1 Polynomial.X) +
    smulF (Finsupp.single 1 Polynomial.X) (Finsupp.single 0 Polynomial.X) =
    Finsupp.single 1 Polynomial.X
  rw [smulF_single, smulF_single, shift_zero, shift_X]
  simp only [zero_add, add_zero]
  rw [← Finsupp.single_add]
  congr 1
  simp only [map_one]
  ring

lemma e_idemp_21 : e21 * e11 + e22 * e21 = e21 := by
  apply Subtype.ext; apply S.ext
  change smulF (Finsupp.single (-1) (-Polynomial.X)) (Finsupp.single 0 (-Polynomial.X)) +
    smulF (Finsupp.single 0 Polynomial.X) (Finsupp.single (-1) (-Polynomial.X)) =
    Finsupp.single (-1) (-Polynomial.X)
  rw [smulF_single, smulF_single, shift_zero, map_neg, shift_X]
  simp only [add_zero, zero_add]
  rw [← Finsupp.single_add]
  congr 1
  simp only [map_neg, map_one]
  ring

lemma e_idemp_22 : e21 * e12 + e22 * e22 = e22 := by
  apply Subtype.ext; apply S.ext
  change smulF (Finsupp.single (-1) (-Polynomial.X)) (Finsupp.single 1 Polynomial.X) +
    smulF (Finsupp.single 0 Polynomial.X) (Finsupp.single 0 Polynomial.X) =
    Finsupp.single 0 Polynomial.X
  rw [smulF_single, smulF_single, shift_zero, shift_X]
  simp only [neg_add_cancel, add_zero]
  rw [← Finsupp.single_add]
  congr 1
  simp only [map_neg, map_one]
  ring

abbrev R2 := Rᵐᵒᵖ × Rᵐᵒᵖ

noncomputable def E : R2 →ₗ[Rᵐᵒᵖ] R2 where
  toFun p :=
    (MulOpposite.op (e11 * p.1.unop + e12 * p.2.unop),
     MulOpposite.op (e21 * p.1.unop + e22 * p.2.unop))
  map_add' p q := by
    apply Prod.ext <;> apply MulOpposite.unop_injective <;> simp [mul_add] <;> abel
  map_smul' r p := by
    apply Prod.ext <;> apply MulOpposite.unop_injective <;>
      simp [add_mul, mul_assoc]

lemma E_idemp (p : R2) : E (E p) = E p := by
  apply Prod.ext <;> apply MulOpposite.unop_injective
  · change e11 * (e11 * p.1.unop + e12 * p.2.unop) + e12 * (e21 * p.1.unop + e22 * p.2.unop) =
      e11 * p.1.unop + e12 * p.2.unop
    have h : e11 * (e11 * p.1.unop + e12 * p.2.unop) + e12 * (e21 * p.1.unop + e22 * p.2.unop) =
        (e11 * e11 + e12 * e21) * p.1.unop + (e11 * e12 + e12 * e22) * p.2.unop := by
      noncomm_ring
    rw [h, e_idemp_11, e_idemp_12]
  · change e21 * (e11 * p.1.unop + e12 * p.2.unop) + e22 * (e21 * p.1.unop + e22 * p.2.unop) =
      e21 * p.1.unop + e22 * p.2.unop
    have h : e21 * (e11 * p.1.unop + e12 * p.2.unop) + e22 * (e21 * p.1.unop + e22 * p.2.unop) =
        (e21 * e11 + e22 * e21) * p.1.unop + (e21 * e12 + e22 * e22) * p.2.unop := by
      noncomm_ring
    rw [h, e_idemp_21, e_idemp_22]

abbrev N : Type := LinearMap.range E

instance : Nontrivial N := by
  refine ⟨⟨⟨E (0, 1), ⟨(0, 1), rfl⟩⟩, 0, fun h => ?_⟩⟩
  have h2 : (E (0, 1)).2 = 0 := congrArg (fun x : N => x.1.2) h
  have he22 : e22 = 0 := by
    have h' := congrArg MulOpposite.unop h2
    simpa [E] using h'
  have hval : e22.1.toF 0 = 0 := congrArg (fun r : R => r.1.toF 0) he22
  simp [e22] at hval

lemma rightProducts_eq_top : rightProducts (N := N) I = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rcases x with ⟨p, ⟨q, rfl⟩⟩
  have hp1 : (E q).1.unop ∈ I := by
    change eps (e11 * q.1.unop + e12 * q.2.unop) = 0
    rw [map_add, map_mul, map_mul]
    have h11 : eps e11 = 0 := e_mem_I.1
    have h12 : eps e12 = 0 := e_mem_I.2.1
    rw [h11, h12]; simp
  have hp2 : (E q).2.unop ∈ I := by
    change eps (e21 * q.1.unop + e22 * q.2.unop) = 0
    rw [map_add, map_mul, map_mul]
    have h21 : eps e21 = 0 := e_mem_I.2.2.1
    have h22 : eps e22 = 0 := e_mem_I.2.2.2
    rw [h21, h22]; simp
  let v₁ : N := ⟨E (1, 0), ⟨(1, 0), rfl⟩⟩
  let v₂ : N := ⟨E (0, 1), ⟨(0, 1), rfl⟩⟩
  have hv₁ : v₁.1 = (MulOpposite.op e11, MulOpposite.op e21) := by
    apply Prod.ext <;> apply MulOpposite.unop_injective <;> simp [v₁, E]
  have hv₂ : v₂.1 = (MulOpposite.op e12, MulOpposite.op e22) := by
    apply Prod.ext <;> apply MulOpposite.unop_injective <;> simp [v₂, E]
  have hdecomp : (⟨E q, ⟨q, rfl⟩⟩ : N) =
      MulOpposite.op (E q).1.unop • v₁ + MulOpposite.op (E q).2.unop • v₂ := by
    apply Subtype.ext
    change E q = MulOpposite.op (E q).1.unop • v₁.1 + MulOpposite.op (E q).2.unop • v₂.1
    rw [hv₁, hv₂]
    conv_lhs => rw [← E_idemp q]
    apply Prod.ext <;> apply MulOpposite.unop_injective <;> simp [E]
  rw [hdecomp]
  exact AddSubgroup.add_mem _
    (AddSubgroup.subset_closure ⟨v₁, (E q).1.unop, hp1, rfl⟩)
    (AddSubgroup.subset_closure ⟨v₂, (E q).2.unop, hp2, rfl⟩)

universe u v

noncomputable instance instRingULiftR : Ring (ULift.{u} R) := Equiv.ring Equiv.ulift

def uliftRingEquiv : ULift.{u} R ≃+* R where
  toEquiv := Equiv.ulift
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance instIsDomainULiftR : IsDomain (ULift.{u} R) :=
  Function.Injective.isDomain uliftRingEquiv.toRingHom uliftRingEquiv.injective

noncomputable instance instAddCommGroupULiftN : AddCommGroup (ULift.{v} N) :=
  Equiv.addCommGroup Equiv.ulift

noncomputable instance instModuleULiftN : Module (ULift.{u} R)ᵐᵒᵖ (ULift.{v} N) where
  smul r x := ULift.up (MulOpposite.op r.unop.down • x.down)
  one_smul x := by cases x; exact congrArg ULift.up (one_smul Rᵐᵒᵖ _)
  mul_smul r₁ r₂ x := by
    cases x
    exact congrArg ULift.up (mul_smul (MulOpposite.op r₁.unop.down) (MulOpposite.op r₂.unop.down) _)
  smul_zero r := congrArg ULift.up (smul_zero _)
  smul_add r x y := by cases x; cases y; exact congrArg ULift.up (smul_add _ _ _)
  add_smul r₁ r₂ x := by
    cases x
    exact congrArg ULift.up (add_smul (MulOpposite.op r₁.unop.down) (MulOpposite.op r₂.unop.down) _)
  zero_smul x := by cases x; exact congrArg ULift.up (zero_smul Rᵐᵒᵖ _)

instance instNontrivialULiftN : Nontrivial (ULift.{v} N) :=
  Equiv.ulift.symm.injective.nontrivial

instance instProjectiveULiftN :
    @Module.Projective (ULift.{u} R)ᵐᵒᵖ _ (ULift.{v} N) _ instModuleULiftN := by
  let _ : Module (ULift.{u} R)ᵐᵒᵖ (ULift.{v} N) := instModuleULiftN
  let toR2 : (Fin 2 → (ULift.{u} R)ᵐᵒᵖ) → R2 := fun f =>
    (MulOpposite.op (f 0).unop.down, MulOpposite.op (f 1).unop.down)
  let i : ULift.{v} N →ₗ[(ULift.{u} R)ᵐᵒᵖ] (Fin 2 → (ULift.{u} R)ᵐᵒᵖ) :=
    { toFun := fun x =>
        ![MulOpposite.op (ULift.up x.down.1.1.unop), MulOpposite.op (ULift.up x.down.1.2.unop)]
      map_add' := fun x y => by
        ext k; fin_cases k <;> rfl
      map_smul' := fun r x => by
        ext k; fin_cases k <;> rfl }
  let p : (Fin 2 → (ULift.{u} R)ᵐᵒᵖ) →ₗ[(ULift.{u} R)ᵐᵒᵖ] ULift.{v} N :=
    { toFun := fun f => ULift.up ⟨E (toR2 f), ⟨toR2 f, rfl⟩⟩
      map_add' := fun f g => by
        apply congrArg ULift.up
        apply Subtype.ext
        exact E.map_add (toR2 f) (toR2 g)
      map_smul' := fun r f => by
        apply congrArg ULift.up
        apply Subtype.ext
        exact E.map_smul (MulOpposite.op r.unop.down) (toR2 f) }
  have hpi : p.comp i = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨⟨x, ⟨q, rfl⟩⟩⟩
    apply congrArg ULift.up
    apply Subtype.ext
    exact E_idemp q
  exact Module.Projective.of_split i p hpi

end MO405008

open MO405008

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405008.main) := by
  intro hmain
  let I' : Ideal (ULift R) := Ideal.comap uliftRingEquiv.toRingHom I
  have hI'ne : I' ≠ ⊤ := by
    intro h
    apply I_ne_top
    rw [eq_top_iff]
    intro r _
    have hmem : ULift.up r ∈ I' := h ▸ Submodule.mem_top
    exact hmem
  have hcontra := @hmain (ULift R) instRingULiftR instIsDomainULiftR
    (ULift N) instAddCommGroupULiftN instModuleULiftN instNontrivialULiftN instProjectiveULiftN
    I' hI'ne
  apply hcontra
  rw [eq_top_iff]
  intro x _
  have hmem : x.down ∈ rightProducts (N := N) I := by
    rw [rightProducts_eq_top]
    trivial
  have hlift : ∀ y : N, y ∈ rightProducts (N := N) I →
      ULift.up y ∈ @rightProducts (ULift R) (ULift N) instRingULiftR instAddCommGroupULiftN
        instModuleULiftN I' := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨w, r, hr, rfl⟩
      exact AddSubgroup.subset_closure ⟨ULift.up w, ULift.up r, hr, rfl⟩
    | zero => exact AddSubgroup.zero_mem _
    | add _ _ _ _ ha hb => exact AddSubgroup.add_mem _ ha hb
    | neg _ _ ha => exact AddSubgroup.neg_mem _ ha
  exact hlift x.down hmem
