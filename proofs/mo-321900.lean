-- Credit: @zhibuzhibu
import OMAStatements.S_mo_321900

namespace OMA.Work

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def projection (T R : V →ₗ[ℂ] V) (s t : ℂ) (x : V) : V :=
  (1 / 4 : ℂ) • (x + s • R x + t • T x + (s * t) • T (R x))

lemma reflection_of_eigen (T R : V →ₗ[ℂ] V)
    (hsq : ∀ x, T (T x) = R x) {x : V} {c : ℂ}
    (hx : T x = c • x) : R x = c ^ 2 • x := by
  rw [← hsq x, hx, map_smul, hx, smul_smul, pow_two]

lemma recover (T R : V →ₗ[ℂ] V) {x u v w z : V}
    (hx : x = u + v + w + z)
    (hu : T u = u) (hv : T v = -v)
    (hw : T w = Complex.I • w) (hz : T z = (-Complex.I) • z)
    (ru : R u = u) (rv : R v = v) (rw : R w = -w) (rz : R z = -z) :
    (projection T R 1 1 x, projection T R 1 (-1) x,
      projection T R (-1) (-Complex.I) x, projection T R (-1) Complex.I x) =
      (u, v, w, z) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    dsimp only [Prod.fst, Prod.snd, projection] <;>
    rw [hx] <;>
    simp only [map_add, map_neg, map_smul, hu, hv, hw, hz, ru, rv, rw, rz] <;>
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_321900.main := by
  intro V _ _ T R hR
  constructor
  · rintro ⟨hinv, _⟩
    have hsq (x : V) : T (T x) = R x := by
      have h := congrArg R (hinv x)
      simpa only [hR] using h
    have heigen (x : V) :
        T (OMA.Work.projection T R 1 1 x) =
          (1 : ℂ) • OMA.Work.projection T R 1 1 x ∧
        T (OMA.Work.projection T R 1 (-1) x) =
          (-1 : ℂ) • OMA.Work.projection T R 1 (-1) x ∧
        T (OMA.Work.projection T R (-1) (-Complex.I) x) =
          Complex.I • OMA.Work.projection T R (-1) (-Complex.I) x ∧
        T (OMA.Work.projection T R (-1) Complex.I x) =
          (-Complex.I) • OMA.Work.projection T R (-1) Complex.I x := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        dsimp only [OMA.Work.projection] <;>
        simp only [map_smul, map_add, hsq, hR] <;>
        match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
    intro x
    obtain ⟨e₀, e₁, e₂, e₃⟩ := heigen x
    refine ⟨(OMA.Work.projection T R 1 1 x,
      OMA.Work.projection T R 1 (-1) x,
      OMA.Work.projection T R (-1) (-Complex.I) x,
      OMA.Work.projection T R (-1) Complex.I x), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, e₂, e₃, ?_, ?_, ?_, ?_⟩
      · dsimp only [OMA.Work.projection]
        match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
      · simpa only [one_smul] using e₀
      · simpa only [neg_one_smul] using e₁
      · simpa using OMA.Work.reflection_of_eigen T R hsq e₀
      · simpa using OMA.Work.reflection_of_eigen T R hsq e₁
      · simpa using OMA.Work.reflection_of_eigen T R hsq e₂
      · simpa using OMA.Work.reflection_of_eigen T R hsq e₃
    · rintro ⟨u, v, w, z⟩ ⟨hx, hu, hv, hw, hz, ru, rv, rw, rz⟩
      exact (OMA.Work.recover T R hx hu hv hw hz ru rv rw rz).symm
  · intro hdecomp
    constructor <;> intro x
    all_goals
      obtain ⟨⟨u, v, w, z⟩, hp, _⟩ := hdecomp x
      rcases hp with ⟨hx, hu, hv, hw, hz, ru, rv, rw, rz⟩
      rw [hx]
      simp only [map_add, map_neg, map_smul, hu, hv, hw, hz, ru, rv, rw, rz,
        smul_smul]
      match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]
