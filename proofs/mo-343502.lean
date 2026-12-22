import OMAStatements.S_mo_343502

open OMA.S_mo_343502

namespace OMA.P_mo_343502

variable {Z D G V : Type*} [CommGroup Z] [Group D] [Group G]
  [AddCommGroup V] [Module ℂ V] {P : Presentation Z D G}
  {ρ : G →* Module.End ℂ V} {χ : Z →* ℂˣ} {σ : D →* Module.End ℂ V}

lemma central_scalar [FiniteDimensional ℂ V] (h : IsIrrep ρ) (z : Z) :
    ∃ c : ℂ, ∀ v, ρ (P.π (z, 1)) v = c • v := by
  letI := h.1
  let f := ρ (P.π (z, 1))
  obtain ⟨c, hc⟩ := f.exists_eigenvalue
  have hinv : ∀ g : G, ∀ v ∈ f.eigenspace c, ρ g v ∈ f.eigenspace c := by
    intro g v hv
    obtain ⟨⟨a, b⟩, rfl⟩ := P.onto g
    have hcomm : f * ρ (P.π (a, b)) = ρ (P.π (a, b)) * f := by
      dsimp [f]
      simp only [← map_mul]
      congr 2
      ext <;> simp [mul_comm z a]
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change (f * ρ (P.π (a, b))) v = _
    rw [hcomm, Module.End.mul_apply, hv, map_smul]
  obtain he | he := h.2 _ hinv
  · exact (hc he).elim
  · exact ⟨c, fun v => Module.End.mem_eigenspace_iff.mp (he ▸ Submodule.mem_top (x := v))⟩

lemma irrep_of_factors (h : IsIrrep ρ) (hr : Realizes P ρ χ σ) : IsIrrep σ := by
  refine ⟨h.1, fun S hS => h.2 S ?_⟩
  intro g v hv
  obtain ⟨⟨z,d⟩, rfl⟩ := P.onto g
  exact (hr z d v).symm ▸ S.smul_mem _ (hS d v hv)

lemma descend {A B M : Type*} [Group A] [Group B] [Monoid M]
    (p : A →* B) (hp : Function.Surjective p) (f : A →* M)
    (hk : ∀ a, p a = 1 → f a = 1) : ∃ r : B →* M, ∀ a, r (p a) = f a := by
  classical
  have hf : ∀ a b, p a = p b → f a = f b := by
    intro a b hab
    have he := hk (a⁻¹ * b) (by simp [hab])
    calc
      f a = f a * f (a⁻¹ * b) := by rw [he, mul_one]
      _ = f b := by rw [← map_mul]; simp
  choose s hs using hp
  let r : B →* M :=
    { toFun := fun b => f (s b)
      map_one' := hk (s 1) (hs 1)
      map_mul' := fun b c => by
        rw [← map_mul]
        apply hf
        simp [hs] }
  exact ⟨r, fun a => hf _ _ (hs _)⟩

end OMA.P_mo_343502

open OMA.P_mo_343502

theorem OMA.solution : type_of% @OMA.S_mo_343502.main := by
  classical
  intro Z D G _ _ _ V _ _ P _
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hq hi
    letI := hi.1
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    choose c hc using fun z => central_scalar (P := P) hi z
    have cOne : c 1 = 1 := by
      have h := hc 1 v
      change ρ (P.π 1) v = c 1 • v at h
      exact smul_left_injective ℂ hv (by simpa [Module.End.one_apply] using h.symm)
    have cMul (z w : Z) : c (z * w) = c z * c w := by
      apply smul_left_injective ℂ hv
      change c (z * w) • v = (c z * c w) • v
      rw [← hc (z * w) v, mul_smul, ← hc w v, ← hc z]
      change ρ (P.π (z * w, 1)) v = (ρ (P.π (z, 1)) * ρ (P.π (w, 1))) v
      rw [← map_mul, ← map_mul]
      simp
    have cNZ (z : Z) : c z ≠ 0 := by
      intro hz
      have hh := cMul z z⁻¹
      simp [hz, cOne] at hh
    let χ : Z →* ℂˣ :=
      { toFun := fun z => Units.mk0 (c z) (cNZ z)
        map_one' := Units.ext cOne
        map_mul' := fun z w => Units.ext (cMul z w) }
    let σ : D →* Module.End ℂ V := ρ.comp (P.π.comp (MonoidHom.inr Z D))
    have hr : Realizes P ρ χ σ := by
      intro z d x
      change ρ (P.π (z, d)) x = c z • ρ (P.π (1, d)) x
      rw [← hc]
      change ρ (P.π (z, d)) x = (ρ (P.π (z, 1)) * ρ (P.π (1, d))) x
      rw [← map_mul, ← map_mul]
      simp
    refine ⟨χ, σ, ⟨?_, ?_, irrep_of_factors hi hr, ?_⟩, hr⟩
    · obtain ⟨n, a, b, hab⟩ := hq v l
      have he : (fun z => (χ z : ℂ)) =
          ∑ i : Fin n, (a i).val * algebraMap ℂ (Z → ℂ) ((b i).val 1) := by
        funext z
        simpa [χ, Finset.sum_apply, hc z v, hl] using hab z 1
      rw [he]
      exact P.rz.sum_mem fun i _ => P.rz.mul_mem (a i).property (P.rz.algebraMap_mem _)
    · intro x f
      obtain ⟨n, a, b, hab⟩ := hq x f
      have he : (fun d => f (σ d x)) =
          ∑ i : Fin n, algebraMap ℂ (D → ℂ) ((a i).val 1) * (b i).val := by
        funext d
        simpa [σ, Finset.sum_apply] using hab 1 d
      rw [he]
      exact P.rd.sum_mem fun i _ => P.rd.mul_mem (P.rd.algebraMap_mem _) (b i).property
    · intro z d hz x
      simpa [hz, Module.End.one_apply] using (hr z d x).symm
  · intro χ σ h
    obtain ⟨hχ, hσ, hi, hk⟩ := h
    let f : Z × D →* Module.End ℂ V :=
      { toFun := fun p => (χ p.1 : ℂ) • σ p.2
        map_one' := by simp
        map_mul' := by
          intro a b
          ext x
          simp [Module.End.mul_apply, mul_smul, map_smul]
          rw [← mul_smul, ← mul_smul, mul_comm (χ a.1 : ℂ) (χ b.1 : ℂ)] }
    obtain ⟨ρ, hf⟩ := descend P.π P.onto f (by
      rintro ⟨z,d⟩ hz
      ext x
      exact hk z d hz x)
    have hr : Realizes P ρ χ σ := fun z d x => LinearMap.congr_fun (hf (z,d)) x
    refine ⟨ρ, ⟨?_, ?_, hr⟩, ?_⟩
    · intro x l
      refine ⟨1, fun _ => ⟨_, hχ⟩, fun _ => ⟨_, hσ x l⟩, ?_⟩
      intro z d
      simp [hr z d x]
    · refine ⟨hi.1, fun S hS => hi.2 S ?_⟩
      intro d x hx
      have he : ρ (P.π (1,d)) x = σ d x := by simpa using hr 1 d x
      rw [← he]
      exact hS (P.π (1,d)) x hx
    · intro τ hτ
      ext g x
      obtain ⟨⟨z,d⟩, rfl⟩ := P.onto g
      exact (hτ.2.2 z d x).trans (hr z d x).symm
  · intro U _ _ _ ρ τ χ ψ σ δ hi hρ hτ e
    constructor
    · intro he
      letI := hi.1
      obtain ⟨x, hx⟩ := exists_ne (0 : V)
      refine ⟨?_, ?_⟩
      · ext z
        apply smul_left_injective ℂ hx
        apply e.injective
        simpa [hρ z 1 x, hτ z 1 (e x), Module.End.one_apply] using he (P.π (z,1)) x
      · intro d x
        simpa [hρ 1 d x, hτ 1 d (e x)] using he (P.π (1,d)) x
    · rintro ⟨rfl, he⟩ g x
      obtain ⟨⟨z,d⟩, rfl⟩ := P.onto g
      rw [hρ z d x, hτ z d (e x), map_smul, he d x]
