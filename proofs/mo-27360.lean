import OMAStatements.S_mo_27360
import Mathlib
open CategoryTheory

namespace TG
universe u
section abs
variable (A : Type u) [CommRing A] (V : ℕ → Type u) [∀ n, AddCommGroup (V n)]
  [∀ n, Module A (V n)] (d : ∀ n, V n →ₗ[A] V (n+1))

noncomputable def DD (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M] :
    (M →ₗ[A] V n) →ₗ[A] (M →ₗ[A] V (n+1)) :=
  LinearMap.llcomp A M (V n) (V (n+1)) (d n)

lemma DD_apply (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M] (h : M →ₗ[A] V n) :
    DD A V d n M h = d n ∘ₗ h := rfl

noncomputable def BD (n : ℕ) (M : Type u) [AddCommGroup M] [Module A M] :
    Submodule A (LinearMap.ker (DD A V d n M)) :=
  match n with
  | 0 => ⊥
  | m+1 => (LinearMap.range (DD A V d m M)).comap (LinearMap.ker (DD A V d (m+1) M)).subtype

lemma exists_factor {F M P : Type*} [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] (π : F →ₗ[A] M) (hπ : Function.Surjective π)
    (h : F →ₗ[A] P) (hle : LinearMap.ker π ≤ LinearMap.ker h) :
    ∃ u : M →ₗ[A] P, u ∘ₗ π = h := by
  refine ⟨((LinearMap.ker π).liftQ h hle) ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, ?_⟩
  ext x
  have : (π.quotKerEquivOfSurjective hπ).symm (π x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  simp [this]

lemma decomp (hdd : ∀ n x, d (n+1) (d n x) = 0) (hinj : ∀ n, Module.Injective A (V n))
    (n : ℕ) {F M : Type u} [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M]
    (π : F →ₗ[A] M) (hπ : Function.Surjective π) (w : F →ₗ[A] V n)
    (hc : w ∘ₗ (LinearMap.ker π).subtype ∈ LinearMap.ker (DD A V d n (LinearMap.ker π)))
    (hB : (⟨w ∘ₗ (LinearMap.ker π).subtype, hc⟩ : LinearMap.ker (DD A V d n (LinearMap.ker π)))
      ∈ BD A V d n (LinearMap.ker π)) :
    ∃ (u : M →ₗ[A] V n) (t : F →ₗ[A] V n), d n ∘ₗ t = 0 ∧ w = u ∘ₗ π + t := by
  cases n with
  | zero =>
    have h0 : w ∘ₗ (LinearMap.ker π).subtype = 0 := by
      have := hB
      simp only [BD, Submodule.mem_bot] at this
      exact congrArg Subtype.val this
    obtain ⟨u, hu⟩ := exists_factor A π hπ w (by
      intro x hx
      have := LinearMap.congr_fun h0 ⟨x, hx⟩
      simpa using this)
    exact ⟨u, 0, by simp, by simp [hu]⟩
  | succ m =>
    have hB' : w ∘ₗ (LinearMap.ker π).subtype ∈ LinearMap.range (DD A V d m (LinearMap.ker π)) := hB
    obtain ⟨e, he⟩ := hB'
    obtain ⟨e', he'⟩ := (hinj m).out (LinearMap.ker π).subtype Subtype.val_injective e
    have he'' : e' ∘ₗ (LinearMap.ker π).subtype = e := LinearMap.ext he'
    obtain ⟨u, hu⟩ := exists_factor A π hπ (w - d m ∘ₗ e') (by
      intro x hx
      have := LinearMap.congr_fun he ⟨x, hx⟩
      simp only [DD_apply, LinearMap.comp_apply, Submodule.subtype_apply] at this
      have h2 := LinearMap.congr_fun he'' ⟨x, hx⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h2
      simp [this.symm, h2])
    refine ⟨u, d m ∘ₗ e', ?_, by rw [hu]; abel⟩
    ext x
    simp [hdd]

theorem step [IsNoetherianRing A] (hinj : ∀ n, Module.Injective A (V n))
    (hdd : ∀ n x, d (n+1) (d n x) = 0)
    (hex : ∀ n x, d (n+1) x = 0 → ∃ y, d n y = x) (n : ℕ)
    (IH : ∀ (K : Type u) [AddCommGroup K] [Module A K], Module.Finite A K →
      Module.Finite A (↥(LinearMap.ker (DD A V d n K)) ⧸ BD A V d n K))
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite A (↥(LinearMap.ker (DD A V d (n+1) M)) ⧸ BD A V d (n+1) M) := by
  classical
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' A M
  let K := LinearMap.ker π
  haveI : Module.Finite A K := inferInstance
  have hK := IH K inferInstance
  let W : Submodule A ((Fin k → A) →ₗ[A] V n) :=
    LinearMap.ker ((LinearMap.lcomp A (V (n+1)) K.subtype) ∘ₗ DD A V d n (Fin k → A))
  have hW : ∀ w : (Fin k → A) →ₗ[A] V n, w ∈ W ↔ ∀ x ∈ K, d n (w x) = 0 := by
    intro w
    constructor
    · intro h x hx
      have := LinearMap.congr_fun (LinearMap.mem_ker.mp h) ⟨x, hx⟩
      simpa [DD_apply] using this
    · intro h
      apply LinearMap.mem_ker.mpr
      ext x
      simpa [DD_apply] using h x x.2
  have hcyc : ∀ w : W, (w.1 ∘ₗ K.subtype) ∈ LinearMap.ker (DD A V d n K) := by
    intro w
    apply LinearMap.mem_ker.mpr
    ext x
    have := (hW w.1).mp w.2 x x.2
    simpa [DD_apply] using this
  let ρ : W →ₗ[A] LinearMap.ker (DD A V d n K) :=
    LinearMap.codRestrict _ ((LinearMap.lcomp A (V n) K.subtype) ∘ₗ W.subtype) hcyc
  let r : W →ₗ[A] (↥(LinearMap.ker (DD A V d n K)) ⧸ BD A V d n K) :=
    (BD A V d n K).mkQ ∘ₗ ρ
  let Psi : (M →ₗ[A] V (n+1)) →ₗ[A] ((Fin k → A) →ₗ[A] V (n+1)) := LinearMap.lcomp A (V (n+1)) π
  have hPsi : Function.Injective Psi := by
    intro a b hab
    exact (LinearMap.cancel_right hπ).mp hab
  have hmem : ∀ w : W, (DD A V d n (Fin k → A)) w.1 ∈ LinearMap.range Psi := by
    intro w
    obtain ⟨u, hu⟩ := exists_factor A π hπ (DD A V d n (Fin k → A) w.1) (by
      intro x hx
      exact (by simpa [DD_apply] using (hW w.1).mp w.2 x hx))
    exact ⟨u, hu⟩
  let σ0 : W →ₗ[A] (M →ₗ[A] V (n+1)) :=
    (LinearEquiv.ofInjective Psi hPsi).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (LinearMap.range Psi) ((DD A V d n (Fin k → A)) ∘ₗ W.subtype) hmem
  have hσ0 : ∀ w : W, σ0 w ∘ₗ π = d n ∘ₗ w.1 := by
    intro w
    have := congrArg Subtype.val ((LinearEquiv.ofInjective Psi hPsi).apply_symm_apply
      ⟨(DD A V d n (Fin k → A)) w.1, hmem w⟩)
    simp only [LinearEquiv.ofInjective_apply] at this
    exact this
  have hσ1 : ∀ w : W, σ0 w ∈ LinearMap.ker (DD A V d (n+1) M) := by
    intro w
    apply LinearMap.mem_ker.mpr
    apply (LinearMap.cancel_right hπ).mp
    rw [DD_apply, LinearMap.comp_assoc, hσ0]
    ext x
    simp [hdd]
  let σ1 : W →ₗ[A] LinearMap.ker (DD A V d (n+1) M) := LinearMap.codRestrict _ σ0 hσ1
  let σ : W →ₗ[A] (↥(LinearMap.ker (DD A V d (n+1) M)) ⧸ BD A V d (n+1) M) :=
    (BD A V d (n+1) M).mkQ ∘ₗ σ1
  -- r surjective
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨h, hh⟩ := (hinj n).out K.subtype Subtype.val_injective c.1
    have hh' : h ∘ₗ K.subtype = c.1 := LinearMap.ext hh
    have hc := LinearMap.mem_ker.mp c.2
    have hhW : h ∈ W := by
      rw [hW]
      intro x hx
      have := LinearMap.congr_fun hc ⟨x, hx⟩
      have h3 := LinearMap.congr_fun hh' ⟨x, hx⟩
      simp only [DD_apply, LinearMap.comp_apply, Submodule.subtype_apply] at this h3
      simpa [h3] using this
    refine ⟨⟨h, hhW⟩, ?_⟩
    show (BD A V d n K).mkQ (ρ ⟨h, hhW⟩) = _
    congr 1
    exact Subtype.ext hh'
  -- sigma surjective
  have hs : Function.Surjective σ := by
    intro y
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ y
    have hg := LinearMap.mem_ker.mp g.2
    have hg1 : ∀ x, d (n+1) (g.1 x) = 0 := fun x => LinearMap.congr_fun hg x
    have hrange : ∀ x : Fin k → A, g.1 (π x) ∈ LinearMap.range (d n) := by
      intro x
      obtain ⟨y, hy⟩ := hex n _ (hg1 (π x))
      exact ⟨y, hy⟩
    obtain ⟨h, hh⟩ := Module.projective_lifting_property (d n).rangeRestrict
      (LinearMap.codRestrict (LinearMap.range (d n)) (g.1 ∘ₗ π) hrange)
      (LinearMap.surjective_rangeRestrict _)
    have hh2 : ∀ x, d n (h x) = g.1 (π x) := fun x => by
      have := congrArg Subtype.val (LinearMap.congr_fun hh x)
      simpa using this
    have hhW : h ∈ W := by
      rw [hW]
      intro x hx
      rw [hh2, LinearMap.mem_ker.mp hx]; simp
    refine ⟨⟨h, hhW⟩, ?_⟩
    show (BD A V d (n+1) M).mkQ (σ1 ⟨h, hhW⟩) = _
    congr 1
    apply Subtype.ext
    apply (LinearMap.cancel_right hπ).mp
    show σ0 ⟨h, hhW⟩ ∘ₗ π = g.1 ∘ₗ π
    rw [hσ0]
    ext x
    simp [hh2]
  -- kernel condition
  have hle : LinearMap.ker r ≤ LinearMap.ker σ := by
    intro w hw
    have h1 : ρ w ∈ BD A V d n K := by
      have := LinearMap.mem_ker.mp hw
      exact (Submodule.Quotient.mk_eq_zero _).mp this
    obtain ⟨u, t, ht, hut⟩ := decomp A V d hdd hinj n π hπ w.1 (hcyc w) h1
    apply LinearMap.mem_ker.mpr
    show (BD A V d (n+1) M).mkQ (σ1 w) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    show σ0 w ∈ LinearMap.range (DD A V d n M)
    refine ⟨u, ?_⟩
    apply (LinearMap.cancel_right hπ).mp
    rw [hσ0, DD_apply, LinearMap.comp_assoc, hut, LinearMap.comp_add, ht]
    simp
  let g : (↥(LinearMap.ker (DD A V d n K)) ⧸ BD A V d n K) →ₗ[A]
      (↥(LinearMap.ker (DD A V d (n+1) M)) ⧸ BD A V d (n+1) M) :=
    ((LinearMap.ker r).liftQ σ hle) ∘ₗ (r.quotKerEquivOfSurjective hr).symm.toLinearMap
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨w, rfl⟩ := hs y
    refine ⟨r w, ?_⟩
    have : (r.quotKerEquivOfSurjective hr).symm (r w) = Submodule.Quotient.mk w := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [g, this]
  exact Module.Finite.of_surjective g hg


theorem base [IsNoetherianRing A] (N0 : Type u) [AddCommGroup N0] [Module A N0]
    [Module.Finite A N0] (ι : N0 →ₗ[A] V 0) (hι : Function.Injective ι)
    (hr : LinearMap.range ι = LinearMap.ker (d 0))
    (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite A (↥(LinearMap.ker (DD A V d 0 M)) ⧸ BD A V d 0 M) := by
  classical
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' A M
  haveI : Module.Finite A ((Fin k → A) →ₗ[A] N0) := Module.Finite.linearMap A A _ _
  haveI : Module.Finite A (M →ₗ[A] N0) :=
    Module.Finite.of_injective (LinearMap.lcomp A N0 π) (fun a b hab =>
      (LinearMap.cancel_right hπ).mp hab)
  have hmem : ∀ f : M →ₗ[A] N0, ι ∘ₗ f ∈ LinearMap.ker (DD A V d 0 M) := by
    intro f
    apply LinearMap.mem_ker.mpr
    ext x
    have : ι (f x) ∈ LinearMap.ker (d 0) := hr ▸ ⟨f x, rfl⟩
    simpa [DD_apply] using this
  let Φ : (M →ₗ[A] N0) →ₗ[A] LinearMap.ker (DD A V d 0 M) :=
    LinearMap.codRestrict _ (LinearMap.llcomp A M N0 (V 0) ι) hmem
  have hΦ : Function.Surjective Φ := by
    intro z
    have hz := LinearMap.mem_ker.mp z.2
    have hz' : ∀ x, z.1 x ∈ LinearMap.range ι := by
      intro x
      rw [hr]
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hz x)
    refine ⟨(LinearEquiv.ofInjective ι hι).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (LinearMap.range ι) z.1 hz', ?_⟩
    apply Subtype.ext
    ext x
    have := congrArg Subtype.val ((LinearEquiv.ofInjective ι hι).apply_symm_apply ⟨z.1 x, hz' x⟩)
    simp only [LinearEquiv.ofInjective_apply] at this
    exact this
  haveI : Module.Finite A (LinearMap.ker (DD A V d 0 M)) := Module.Finite.of_surjective Φ hΦ
  infer_instance

theorem allfin [IsNoetherianRing A] (hinj : ∀ n, Module.Injective A (V n))
    (hdd : ∀ n x, d (n+1) (d n x) = 0)
    (hex : ∀ n x, d (n+1) x = 0 → ∃ y, d n y = x)
    (N0 : Type u) [AddCommGroup N0] [Module A N0]
    [Module.Finite A N0] (ι : N0 →ₗ[A] V 0) (hι : Function.Injective ι)
    (hr : LinearMap.range ι = LinearMap.ker (d 0)) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
    Module.Finite A (↥(LinearMap.ker (DD A V d n M)) ⧸ BD A V d n M) := by
  induction n with
  | zero => intro M _ _ _; exact base A V d N0 ι hι hr M
  | succ n ih =>
    intro M _ _ _
    exact step A V d hinj hdd hex n (fun K _ _ hK => by haveI := hK; exact ih K) M

end abs
end TG

open OMA.S_mo_27360 in
theorem OMA.solution : type_of% @OMA.S_mo_27360.main := by
  intro A _ _ M N _ _ I n
  classical
  let V : ℕ → Type _ := fun n => ↑(I.cocomplex.X n)
  let d : ∀ n, V n →ₗ[A] V (n+1) := fun n => (I.cocomplex.d n (n+1)).hom
  have hinj : ∀ n, Module.Injective A (V n) := fun n => by
    have := I.injective n
    exact Module.injective_module_of_injective_object A (V n)
  have hdd : ∀ n x, d (n+1) (d n x) = 0 := by
    intro n x
    have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (I.complex_d_comp n)) x
    simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
      LinearMap.zero_apply, d] using this
  have hex : ∀ n x, d (n+1) x = 0 → ∃ y, d n y = x := by
    intro n x hx
    exact (ShortComplex.moduleCat_exact_iff _).mp (I.exact_succ n) x hx
  have hr : LinearMap.range (I.ι.f 0).hom = LinearMap.ker (d 0) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom I.ι_f_zero_comp_complex_d) y
      exact LinearMap.mem_ker.mpr (by simpa only [ModuleCat.hom_comp, ModuleCat.hom_zero,
        LinearMap.comp_apply, LinearMap.zero_apply, d] using this)
    · intro hx
      exact (ShortComplex.moduleCat_exact_iff _).mp I.exact₀ x hx
  have hι : Function.Injective (I.ι.f 0).hom := by
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  haveI : Module.Finite A (((CochainComplex.single₀ (ModuleCat A)).obj N).X 0) :=
    inferInstanceAs (Module.Finite A N)
  have key := TG.allfin A V d hinj hdd hex
    (((CochainComplex.single₀ (ModuleCat A)).obj N).X 0) (I.ι.f 0).hom hι hr n M
  let eQ : ∀ n, (M ⟶ I.cocomplex.X n) ≃ₗ[A] (↑M →ₗ[A] V n) := fun n => ModuleCat.homLinearEquiv
  have hcomp : ∀ n f, eQ (n+1) (S_mo_27360.differential M I n (n+1) f) =
      TG.DD A V d n ↑M (eQ n f) := fun n f => rfl
  have hcz : ∀ z : ↑(LinearMap.ker (TG.DD A V d n ↑M)),
      (eQ n).symm z.1 ∈ S_mo_27360.cycles M I n := by
    intro z
    apply LinearMap.mem_ker.mpr
    apply (eQ (n+1)).injective
    rw [hcomp]
    simpa using LinearMap.mem_ker.mp z.2
  let Φ0 : ↑(LinearMap.ker (TG.DD A V d n ↑M)) →ₗ[A] ↑(S_mo_27360.cycles M I n) :=
    LinearMap.codRestrict _ ((eQ n).symm.toLinearMap ∘ₗ Submodule.subtype _) hcz
  have hΦ0 : Function.Surjective Φ0 := by
    intro c
    have hc : eQ n c.1 ∈ LinearMap.ker (TG.DD A V d n ↑M) := by
      apply LinearMap.mem_ker.mpr
      rw [← hcomp]
      have := LinearMap.mem_ker.mp c.2
      simp [this]
    refine ⟨⟨eQ n c.1, hc⟩, Subtype.ext ?_⟩
    show (eQ n).symm (eQ n c.1) = c.1
    exact (eQ n).symm_apply_apply _
  have hle : ∀ x ∈ TG.BD A V d n ↑M, (eQ n).symm x.1 ∈
      LinearMap.range (S_mo_27360.differential M I (n-1) n) := by
    intro x hx
    cases n with
    | zero =>
      have : x = 0 := by simpa [TG.BD] using hx
      subst this
      simp
    | succ m =>
      obtain ⟨u, hu⟩ := (hx : x.1 ∈ LinearMap.range (TG.DD A V d m ↑M))
      refine ⟨(eQ m).symm u, ?_⟩
      apply (eQ (m+1)).injective
      show eQ (m+1) (S_mo_27360.differential M I m (m+1) _) = _
      rw [hcomp]
      simpa using hu
  have hle2 : TG.BD A V d n ↑M ≤ (S_mo_27360.boundaries M I n).comap Φ0 := by
    intro x hx
    exact hle x hx
  have hsurj : Function.Surjective
      (Submodule.mapQ (TG.BD A V d n ↑M) (S_mo_27360.boundaries M I n) Φ0 hle2) := by
    intro y
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨z, rfl⟩ := hΦ0 c
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  exact Module.Finite.of_surjective _ hsurj
