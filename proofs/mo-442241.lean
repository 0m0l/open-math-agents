import OMAStatements.S_mo_442241
import Mathlib

namespace OMA_H_C
open OMA.S_mo_442241.CartierPhi
variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {S : Space k K} (P : Point S)

theorem jm (a b c d : K) : jet a b * jet c d = jet (a*c) (a*d+b*c) := rfl

theorem je {a b c d : K} : jet a b = jet c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrArg TrivSqZeroExt.fst h, congrArg TrivSqZeroExt.snd h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem qe (N : Submodule k K) (a b : K) : N.mkQ a = N.mkQ b ↔ a-b ∈ N :=
  Submodule.Quotient.eq N

theorem an (x : S.X) : P.a x ≠ 0 := (map_ne_zero P.pull).mpr (P.M.nz _)

theorem dn (x : S.X) : P.d x ≠ 0 := div_ne_zero (mul_ne_zero P.nonzero (an P x)) (P.L.nz _)

theorem compat (v : Derivation k K K) (h : S.X → K)
    (hv : ∀ x, ∀ t ∈ S.R x, v t ∈ S.R x) (hh : ∀ x, h x ∈ S.R x) :
    P.compatible v h ↔
      (v, fun x => (S.R x).toSubmodule.mkQ (h x / P.d x)) ∈ P.tangent := by
  have e (x : S.X) (b c : K) :
      jet (P.d x) (h x) * jet 1 b * jet (P.L.frame x) 0 =
        jet P.f (P.f*c) * jet (P.a x) (v (P.a x)) ↔
      b = c + v (P.a x) / P.a x - h x / P.d x := by
    have hd : P.d x * P.L.frame x = P.f * P.a x :=
      div_mul_cancel₀ _ (P.L.nz x)
    rw [jm, jm, jm, je]
    simp only [mul_one, mul_zero, zero_add, hd, true_and]
    have he : P.f * v (P.a x) + P.f*c * P.a x =
        (P.d x * (c + v (P.a x) / P.a x - h x / P.d x) + h x) * P.L.frame x := by
      have ha := an P x
      have hl := P.L.nz x
      dsimp [Point.d]
      field_simp [P.nonzero]
      <;> ring
    rw [he]
    constructor
    · intro H
      have H' := mul_right_cancel₀ (P.L.nz x) H
      exact mul_left_cancel₀ (dn P x) (add_right_cancel H')
    · intro H
      rw [H]
  constructor
  · rintro ⟨c, hc⟩
    have H (x : S.X) : c + v (P.a x) / P.a x - h x / P.d x ∈ S.R x := by
      obtain ⟨b, hb, he⟩ := hc x
      rwa [← (e x b c).mp he]
    refine ⟨⟨(v,c), hv, ?_⟩, ?_⟩
    · intro x
      have E := (S.R x).add_mem ((S.R x).mul_mem (P.effective x) (H x)) (hh x)
      change P.d x * (c + v (P.a x) / P.a x) ∈ S.R x
      change P.d x * (c + v (P.a x) / P.a x - h x / P.d x) + h x ∈ S.R x at E
      rwa [mul_sub, mul_comm (P.d x) (h x / P.d x), div_mul_cancel₀ _ (dn P x),
        sub_add_cancel] at E
    · apply Prod.ext
      · rfl
      funext x
      exact (qe _ _ _).mpr (H x)
  · rintro ⟨p, hp⟩
    have hvp : p.val.1 = v := congrArg Prod.fst hp
    refine ⟨p.val.2, fun x => ⟨_, ?_, (e x _ _).mpr rfl⟩⟩
    have E := congrFun (congrArg Prod.snd hp) x
    change (S.R x).toSubmodule.mkQ (p.val.2 + p.val.1 (P.a x) / P.a x) =
      (S.R x).toSubmodule.mkQ (h x / P.d x) at E
    rw [hvp] at E
    exact (qe _ _ _).mp E

noncomputable def zval (p : P.lifts) (q : P.Q) : K :=
  P.f * (p.val.2 * P.pull q.val + p.val.1 (P.pull q.val))

theorem zmem (p : P.lifts) (q : P.Q) : zval P p q ∈ P.L.H := by
  intro x
  let u := P.pull q.val / P.a x
  have hu : u ∈ S.R x := by
    have h := (P.localIso x _).mpr (P.sections q.property (P.θ x))
    rw [map_div₀] at h
    exact h
  have hp := p.property
  have he : P.pull q.val = P.a x * u := by
    dsimp [u]
    rw [mul_comm, div_mul_cancel₀ _ (an P x)]
  have H := (S.R x).add_mem ((S.R x).mul_mem (hp.2 x) hu)
    ((S.R x).mul_mem (P.effective x) (hp.1 x u hu))
  change zval P p q / P.L.frame x ∈ S.R x
  change P.d x * (p.val.2 + p.val.1 (P.a x) / P.a x) * u +
    P.d x * p.val.1 u ∈ S.R x at H
  convert H using 1
  unfold zval
  rw [he, Derivation.leibniz]
  simp only [smul_eq_mul]
  dsimp [Point.d]
  have ha := an P x
  have hl := P.L.nz x
  field_simp
  <;> ring

noncomputable def Z (p : P.lifts) (q : P.Q) : P.L.H := ⟨zval P p q, zmem P p q⟩

theorem inj : Function.Injective P.imageMap := by
  intro a b h
  have E : P.f * P.pull a.val = P.f * P.pull b.val := congrArg Subtype.val h
  exact Subtype.ext (P.pull.injective (mul_left_cancel₀ P.nonzero E))

noncomputable def E : P.Q ≃ₗ[k] P.W := LinearEquiv.ofInjective P.imageMap (inj P)

noncomputable def B : P.lifts →ₗ[k] (P.Q →ₗ[k] (P.L.H ⧸ P.W)) where
  toFun p := P.W.mkQ.comp ({
    toFun := Z P p
    map_add' := by
      intro q r
      apply Subtype.ext
      change zval P p (q+r) = zval P p q + zval P p r
      simp only [zval, Submodule.coe_add, map_add]
      ring
    map_smul' := by
      intro s q
      apply Subtype.ext
      change zval P p (s • q) = s • zval P p q
      simp only [zval, Submodule.coe_smul]
      rw [show P.pull (s • q.val) = s • P.pull q.val from P.pull.toLinearMap.map_smul s q.val,
        show p.val.1 (s • P.pull q.val) = s • p.val.1 (P.pull q.val) from
          p.val.1.toLinearMap.map_smul s (P.pull q.val)]
      simp only [Algebra.smul_def]
      ring } : P.Q →ₗ[k] P.L.H)
  map_add' := by
    intro p r
    ext q
    change P.W.mkQ (Z P (p+r) q) = P.W.mkQ (Z P p q) + P.W.mkQ (Z P r q)
    rw [← map_add]
    congr 1
    apply Subtype.ext
    change zval P (p+r) q = zval P p q + zval P r q
    simp only [zval, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Derivation.add_apply]
    ring
  map_smul' := by
    intro s p
    ext q
    change P.W.mkQ (Z P (s • p) q) = s • P.W.mkQ (Z P p q)
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    change zval P (s • p) q = s • zval P p q
    simp only [zval, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd,
      Derivation.smul_apply, Algebra.smul_def]
    ring

theorem kerB : P.forget.ker ≤ (B P).ker := by
  intro p hp
  have H : P.forget p = 0 := hp
  have hv : p.val.1 = 0 := congrArg Prod.fst H
  have hc (x : S.X) : p.val.2 ∈ S.R x := by
    have Hx := congrFun (congrArg Prod.snd H) x
    change (S.R x).toSubmodule.mkQ (p.val.2 + p.val.1 (P.a x) / P.a x) = 0 at Hx
    rw [hv] at Hx
    simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using Hx
  obtain ⟨s, hs⟩ := S.constants p.val.2 hc
  change B P p = 0
  ext q
  change P.W.mkQ (Z P p q) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨s • q, ?_⟩
  apply Subtype.ext
  change P.f * P.pull (s • q.val) = zval P p q
  rw [show P.pull (s • q.val) = s • P.pull q.val from P.pull.toLinearMap.map_smul s q.val]
  simp only [zval, hv, Derivation.zero_apply, add_zero, Algebra.smul_def, hs]
  <;> ring

noncomputable def C : P.tangent →ₗ[k] (P.Q →ₗ[k] (P.L.H ⧸ P.W)) :=
  (P.forget.ker.liftQ (B P) (kerB P)).comp P.forget.quotKerEquivRange.symm.toLinearMap

noncomputable def D : P.tangent →ₗ[k] (P.W →ₗ[k] (P.L.H ⧸ P.W)) where
  toFun t := (C P t).comp (E P).symm.toLinearMap
  map_add' := by intro x y; ext w; simp
  map_smul' := by intro s x; ext w; simp

theorem ev (p : P.lifts) (q : P.Q) :
    D P (P.forget.rangeRestrict p) (P.imageMap.rangeRestrict q) = P.W.mkQ (Z P p q) := by
  have h₁ : (E P).symm (P.imageMap.rangeRestrict q) = q :=
    (E P).symm_apply_apply q
  have h₂ : P.forget.quotKerEquivRange.symm (P.forget.rangeRestrict p) =
      Submodule.Quotient.mk p :=
    P.forget.quotKerEquivRange.symm_apply_eq.mpr (Subtype.ext (P.forget.quotKerEquivRange_apply_mk p).symm)
  change P.forget.ker.liftQ (B P) (kerB P)
    (P.forget.quotKerEquivRange.symm (P.forget.rangeRestrict p))
    ((E P).symm (P.imageMap.rangeRestrict q)) = _
  rw [h₁,h₂]
  rfl

theorem graph (p : P.lifts) (w : P.W) (z : P.L.H) :
    jet w.val.val z.val ∈ P.plane p ↔
      P.W.mkQ z = D P (P.forget.rangeRestrict p) w := by
  obtain ⟨q, rfl⟩ : ∃ q, P.imageMap.rangeRestrict q = w := by
    obtain ⟨q,h⟩ := w.property
    exact ⟨q, Subtype.ext h⟩
  rw [ev]
  change (∃ a b : P.Q, jet (P.f * P.pull q.val) z.val =
    jet P.f (P.f * p.val.2) * jet (P.pull a.val)
          (p.val.1 (P.pull a.val) + P.pull b.val)) ↔ _
  simp only [jm, je]
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  constructor
  · rintro ⟨a,b,ha,hb⟩
    have H : q = a := inj P (Subtype.ext ha)
    subst a
    refine ⟨b, Subtype.ext ?_⟩
    change P.f * P.pull b.val = z.val - zval P p q
    rw [hb]
    unfold zval
    ring
  · rintro ⟨b,hb⟩
    refine ⟨q,b,rfl,?_⟩
    have H : P.f * P.pull b.val = z.val - zval P p q := congrArg Subtype.val hb
    unfold zval at H
    linear_combination -H

end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_442241.main := by
  intro k K _ _ _ _ _ S P
  open OMA_H_C in
  refine ⟨compat P, D P, fun p => ⟨graph P p, fun q => ⟨Z P p q, rfl, ev P p q⟩⟩, ?_⟩
  intro δ h
  apply LinearMap.ext
  intro t
  obtain ⟨p,hp⟩ := t.property
  have ht : P.forget.rangeRestrict p = t := Subtype.ext hp
  subst t
  apply LinearMap.ext
  intro w
  obtain ⟨q,hq⟩ := w.property
  have hw : P.imageMap.rangeRestrict q = w := Subtype.ext hq
  subst w
  obtain ⟨z,hz,he⟩ := (h p).2 q
  have H : z = OMA_H_C.Z P p q := Subtype.ext hz
  rw [he, H, OMA_H_C.ev]
