import OMAStatements.S_mo_449459
import Mathlib.CategoryTheory.HomCongr

open OMA.S_mo_449459
open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_449459.main := by
  intro k G K _ _ _ _ H p hp V hs
  classical
  let q : Representation k K (V →ₗ[k] V) := Representation.linHom V.ρ V.ρ
  have hk (g : K) (hg : p g = 1) : q g = 1 := by
    obtain ⟨c, hc⟩ := hs g hg
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    change V.ρ g (f (V.ρ g⁻¹ v)) = f v
    calc
      _ = c • f (V.ρ g⁻¹ v) := hc _
      _ = f (c • V.ρ g⁻¹ v) := (map_smul f c _).symm
      _ = f (V.ρ g (V.ρ g⁻¹ v)) := congrArg f (hc _).symm
      _ = f v := by
        congr 1
        rw [← Module.End.mul_apply, ← map_mul]
        simp
  have he (a b : K) (h : p a = p b) : q a = q b := by
    have hh : p (a * b⁻¹) = 1 := by simp [h]
    calc
      q a = q ((a * b⁻¹) * b) := by simp
      _ = q (a * b⁻¹) * q b := map_mul q _ _
      _ = q b := by rw [hk _ hh, one_mul]
  let s : H → K := fun h => (hp h).choose
  have ps (h : H) : p (s h) = h := (hp h).choose_spec
  let r : Representation k H (V →ₗ[k] V) :=
    { toFun := fun h => q (s h)
      map_one' := (he _ 1 (by simp [ps])).trans (map_one q)
      map_mul' := fun a b =>
        (he _ (s a * s b) (by simp [ps])).trans (map_mul q _ _) }
  let E : Rep k H := Rep.of r
  have hr : r.comp p = q := by
    apply MonoidHom.ext
    intro g
    exact he _ _ (ps (p g))
  have hres : Rep.res p E = (Rep.ihom V).obj V := by
    change Rep.of (r.comp p) = Rep.of q
    rw [hr]
  refine ⟨E, ⟨eqToIso hres⟩, ?_⟩
  intro X
  letI : (Rep.resFunctor (k := k) p).Full := Rep.full_res p hp
  let F := Functor.FullyFaithful.ofFullyFaithful (Rep.resFunctor (k := k) p)
  let Y := Rep.res (H.subtype.comp p) X
  have hY : Rep.res p (Rep.res H.subtype X) = Y := rfl
  refine ⟨((Rep.resIndAdjunction k H).homEquiv X E).symm.trans ?_⟩
  exact F.homEquiv.trans
    ((Iso.homCongr (eqToIso hY) (eqToIso hres)).trans
      ((Rep.tensorHomEquiv V Y V).symm.trans
        (Iso.homCongr (β_ V Y) (Iso.refl V))))
