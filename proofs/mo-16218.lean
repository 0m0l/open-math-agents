import OMAStatements.S_mo_16218
import Mathlib

universe u

theorem OMA.solution : type_of% @OMA.S_mo_16218.main := by
  intro A _ T _ _ i m d hi hrk hext
  -- evaluation at i 1, as an End-linear map
  let ev : Module.End A T →ₗ[Module.End A T] T :=
    { toFun := fun g => g (i 1)
      map_add' := fun g h => rfl
      map_smul' := fun g h => rfl }
  have part1 : ∀ t : T, ∃ g : Module.End A T, g (i 1) = t := by
    intro t
    obtain ⟨g, hg⟩ := hext T LinearMap.id LinearMap.id rfl (LinearMap.toSpanSingleton A T t)
    refine ⟨g, ?_⟩
    have := congrArg (fun f => f 1) hg
    simpa using this
  have hsurj : Function.Surjective ev := fun t => part1 t
  have hi1 : ∀ a : A, i a = a • i 1 := fun a => by rw [← map_smul, smul_eq_mul, mul_one]
  have part2 : Module.Projective (Module.End A T) T ↔ ∃ r : T →ₗ[A] A, r.comp i = LinearMap.id := by
    constructor
    · intro hP
      obtain ⟨s, hs⟩ := Module.projective_lifting_property ev LinearMap.id hsurj
      have hs' : ∀ t, s t (i 1) = t := fun t => congrArg (fun f => f t) hs
      let φ : Module.End A T := s (i 1)
      have hφ : ∀ x, φ x ∈ LinearMap.range i := by
        intro x
        rw [hrk, LinearMap.mem_ker]
        funext k
        let dk : Module.End A T := (LinearMap.proj k).comp d
        have hdk : dk (i 1) = 0 := by
          have : i 1 ∈ LinearMap.ker d := by rw [← hrk]; exact LinearMap.mem_range_self i 1
          rw [LinearMap.mem_ker] at this
          simp [dk, this]
        have h1 : s (dk • i 1) = dk * s (i 1) := map_smul s dk (i 1)
        rw [Module.End.smul_def, hdk, map_zero] at h1
        have h2 := congrArg (fun f : Module.End A T => f x) h1
        simp only [Module.End.mul_apply, LinearMap.zero_apply] at h2
        simpa [dk] using h2.symm
      let φ' : T →ₗ[A] LinearMap.range i := φ.codRestrict (LinearMap.range i) hφ
      let r : T →ₗ[A] A := (LinearEquiv.ofInjective i hi).symm.toLinearMap.comp φ'
      refine ⟨r, LinearMap.ext_ring ?_⟩
      apply hi
      have : i (r (i 1)) = φ (i 1) := by
        simp only [r, φ', LinearMap.comp_apply, LinearEquiv.coe_coe]
        have := LinearEquiv.ofInjective_apply (f := i) (h := hi) ((LinearEquiv.ofInjective i hi).symm
          (φ.codRestrict (LinearMap.range i) hφ (i 1)))
        rw [LinearEquiv.apply_symm_apply] at this
        exact this.symm
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [this]
      exact hs' (i 1)
    · rintro ⟨r, hr⟩
      have hr' : ∀ a, r (i a) = a := fun a => congrArg (fun f => f a) hr
      let sec : T →ₗ[Module.End A T] Module.End A T :=
        { toFun := fun t => (LinearMap.toSpanSingleton A T t).comp r
          map_add' := fun t t' => by ext x; simp
          map_smul' := fun g t => by
            ext x
            simp [Module.End.smul_def] }
      refine Module.Projective.of_split sec ev ?_
      ext t
      simp [sec, ev, hr']
  refine ⟨part1, part2, ?_⟩
  rw [part2]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨1, (LinearMap.pi fun _ => i), r.comp (LinearMap.proj 0), ?_⟩
    ext
    simp [← LinearMap.comp_apply, hr]
  · rintro ⟨n, j, p, hpj⟩
    have hg : ∀ k : Fin n, ∃ g : Module.End A T, g.comp i = (LinearMap.proj k).comp j :=
      fun k => hext T LinearMap.id LinearMap.id rfl _
    choose g hg using hg
    refine ⟨p.comp (LinearMap.pi g), ?_⟩
    have : (LinearMap.pi g).comp i = j := by
      ext k
      have := congrArg (fun f => f 1) (hg k)
      simpa using this
    rw [LinearMap.comp_assoc, this, hpj]
