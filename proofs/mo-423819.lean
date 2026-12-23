import OMAStatements.S_mo_423819

-- Problem: Criterion for representation-finite algebras
-- Upstream: formal-conjectures statements/mo-423819.lean:0 (declaration OMA.S_mo_423819.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof.

The counterexample is a 22-dimensional algebra over the rationals with seven vertices 0, ..., 6,
arrows 2 to 3, 1 to 3, 3 to 4, 0 to 4, 4 to 5, 2 to 5, 5 to 6, 3 to 6 and relations
2-3-4-5 = 0, 3-4-5-6 = 0, 1-3-4 = 0, 2-3-6 = 2-5-6.

* Every orbit of an indecomposable projective module under the inverse Auslander-Reiten translate
  reaches an injective module: there are 65 modules on these orbits, and the longest orbit has 16
  modules. Each step is checked with an integral contracting homotopy.
* The algebra has a one-parameter family of pairwise non-isomorphic indecomposable modules of
  dimension vector (1, 1, 2, 3, 3, 3, 2), so it is not representation-finite.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74d9f6c37e67e9f088457257f2422e83030d564d/proofs/mo-259602.lean#L388-L403 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74d9f6c37e67e9f088457257f2422e83030d564d/statements/mo-259602.lean


namespace OMA.Dis.MO259602

open CategoryTheory CategoryTheory.Abelian

open OMA.S_mo_423819

section BasicFinite

abbrev kMod (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] : Module K M :=
  Module.compHom M (algebraMap K A)

lemma isScalarTower_kMod (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] :
    @IsScalarTower K A M (Algebra.toSMul) inferInstance (kMod K A M).toSMul := by
  let _ : Module K M := kMod K A M
  refine ⟨fun c a m => ?_⟩
  change (c • a) • m = algebraMap K A c • (a • m)
  rw [Algebra.smul_def, mul_smul]

def toKLinearMap (K A : Type) [Field K] [Ring A] [Algebra K A]
    {M M' : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (f : M →ₗ[A] M') :
    letI : Module K M := kMod K A M
    letI : Module K M' := kMod K A M'
    M →ₗ[K] M' := by
  letI : Module K M := kMod K A M
  letI : Module K M' := kMod K A M'
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => by
        change f (algebraMap K A c • x) = algebraMap K A c • f x
        exact f.map_smul _ _ }

lemma finite_kMod (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    letI : Module K M := kMod K A M
    Module.Finite K M := by
  let _ : Module K M := kMod K A M
  have _ : IsScalarTower K A M := isScalarTower_kMod K A M
  exact Module.Finite.trans A M

end BasicFinite

section FittingAndLocal

lemma fitting_lemma (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : Module.End A M) :
    ∃ m : ℕ, 1 ≤ m ∧ IsCompl (LinearMap.ker (f ^ m)) (LinearMap.range (f ^ m)) := by
  let _ : Module K M := kMod K A M
  have _ : IsScalarTower K A M := isScalarTower_kMod K A M
  have _ : Module.Finite K M := finite_kMod K A M
  let d := Module.finrank K M
  have hker_mono : ∀ k, LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + 1)) := by
    intro k x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_succ', Module.End.mul_apply, hx, map_zero]
  have hker_eq : ∀ k, LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1)) →
      ∀ j, LinearMap.ker (f ^ (k + j)) = LinearMap.ker (f ^ k) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      apply le_antisymm
      · intro x hx
        have hx1 : f x ∈ LinearMap.ker (f ^ (k + j)) := by
          rw [LinearMap.mem_ker] at hx ⊢
          rw [← Module.End.mul_apply, ← pow_succ, show k + j + 1 = k + (j + 1) by omega]
          exact hx
        rw [ih] at hx1
        have hx2 : x ∈ LinearMap.ker (f ^ (k + 1)) := by
          rw [LinearMap.mem_ker] at hx1 ⊢
          rw [pow_succ, Module.End.mul_apply]
          exact hx1
        rwa [← hk] at hx2
      · intro x hx
        have : ∀ n, LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + n)) := by
          intro n; induction n with
          | zero => exact le_rfl
          | succ n ihn => exact ihn.trans (hker_mono (k + n))
        exact this (j + 1) hx
  have hker_stab : ∃ m ≤ d, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) := by
    by_contra h
    push Not at h
    have hlt : ∀ k ≤ d + 1, k ≤ Module.finrank K ((LinearMap.ker (f ^ k)).restrictScalars K) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt_sub : (LinearMap.ker (f ^ k)).restrictScalars K <
            (LinearMap.ker (f ^ (k + 1))).restrictScalars K :=
          lt_of_le_of_ne (hker_mono k)
            (fun heq => h k (by omega) (by ext x; exact SetLike.ext_iff.mp heq x))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have := ih (by omega)
        omega
    have hle := Submodule.finrank_le ((LinearMap.ker (f ^ (d + 1))).restrictScalars K)
    have := hlt (d + 1) le_rfl
    omega
  have hrng_anti : ∀ k, LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
    intro k y hy
    rcases hy with ⟨x, rfl⟩
    refine ⟨f x, ?_⟩
    rw [pow_succ, Module.End.mul_apply]
  have hrng_eq : ∀ k, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) →
      ∀ j, LinearMap.range (f ^ (k + j)) = LinearMap.range (f ^ k) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      apply le_antisymm
      · have : ∀ n, LinearMap.range (f ^ (k + n)) ≤ LinearMap.range (f ^ k) := by
          intro n; induction n with
          | zero => exact le_rfl
          | succ n ihn => exact (hrng_anti (k + n)).trans ihn
        exact this (j + 1)
      · intro y hy
        rw [← hk] at hy
        rcases hy with ⟨x, rfl⟩
        have hx : (f ^ k) x ∈ LinearMap.range (f ^ (k + j)) := by rw [ih]; exact ⟨x, rfl⟩
        rcases hx with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        rw [show k + (j + 1) = (k + j) + 1 by omega, pow_succ', Module.End.mul_apply, hz,
          ← Module.End.mul_apply, ← pow_succ']
  have hrng_stab : ∃ m ≤ d, LinearMap.range (f ^ (m + 1)) = LinearMap.range (f ^ m) := by
    by_contra h
    push Not at h
    have hgt : ∀ k ≤ d + 1, Module.finrank K ((LinearMap.range (f ^ k)).restrictScalars K) + k ≤ d := by
      intro k hk
      induction k with
      | zero => simpa using Submodule.finrank_le ((LinearMap.range (f ^ 0)).restrictScalars K)
      | succ k ih =>
        have hlt_sub : (LinearMap.range (f ^ (k + 1))).restrictScalars K <
            (LinearMap.range (f ^ k)).restrictScalars K :=
          lt_of_le_of_ne (hrng_anti k)
            (fun heq => h k (by omega) (by ext x; exact SetLike.ext_iff.mp heq x))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have := ih (by omega)
        omega
    have := hgt (d + 1) le_rfl
    omega
  obtain ⟨m₁, hm₁, hkm₁⟩ := hker_stab
  obtain ⟨m₂, hm₂, hrm₂⟩ := hrng_stab
  let m := d + 1
  refine ⟨m, by omega, ?_⟩
  have hk2 : LinearMap.ker (f ^ (m + m)) = LinearMap.ker (f ^ m) := by
    have h1 := hker_eq m₁ hkm₁ (m - m₁)
    have h2 := hker_eq m₁ hkm₁ (m + m - m₁)
    rw [show m₁ + (m - m₁) = m by omega] at h1
    rw [show m₁ + (m + m - m₁) = m + m by omega] at h2
    rw [h2, h1]
  have hr2 : LinearMap.range (f ^ (m + m)) = LinearMap.range (f ^ m) := by
    have h1 := hrng_eq m₂ hrm₂ (m - m₂)
    have h2 := hrng_eq m₂ hrm₂ (m + m - m₂)
    rw [show m₂ + (m - m₂) = m by omega] at h1
    rw [show m₂ + (m + m - m₂) = m + m by omega] at h2
    rw [h2, h1]
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hxk, hxr⟩
    rcases hxr with ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (f ^ (m + m)) := by
      change (f ^ m) y ∈ LinearMap.ker (f ^ m) at hxk
      rw [LinearMap.mem_ker] at hxk ⊢
      rw [pow_add, Module.End.mul_apply, hxk]
    rw [hk2, LinearMap.mem_ker] at hy
    simpa [Submodule.mem_bot] using hy
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hfx : (f ^ m) x ∈ LinearMap.range (f ^ (m + m)) := by
      rw [hr2]; exact ⟨x, rfl⟩
    rcases hfx with ⟨y, hy⟩
    rw [Submodule.mem_sup]
    refine ⟨x - (f ^ m) y, ?_, (f ^ m) y, ⟨y, rfl⟩, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add, hy, sub_self]

lemma isUnit_of_injective_end (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : Module.End A M) (hinj : Function.Injective f) : IsUnit f := by
  let _ : Module K M := kMod K A M
  have _ : Module.Finite K M := finite_kMod K A M
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective (f := toKLinearMap K A f)).mp hinj
  let e : M ≃ₗ[A] M := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨⟨f, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · ext x; exact e.apply_symm_apply x
  · ext x; exact e.symm_apply_apply x

lemma isUnit_one_sub_of_pow_eq_zero {R : Type*} [Ring R] {x : R} {m : ℕ} (hm : x ^ m = 0) :
    IsUnit (1 - x) := by
  let inv := ∑ i ∈ Finset.range m, x ^ i
  have htel : ∀ n : ℕ, ∑ i ∈ Finset.range n, x ^ i - ∑ i ∈ Finset.range n, x ^ (i + 1) =
      x ^ 0 - x ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        show (∑ i ∈ Finset.range k, x ^ i + x ^ k) - (∑ i ∈ Finset.range k, x ^ (i + 1) + x ^ (k + 1)) =
          (∑ i ∈ Finset.range k, x ^ i - ∑ i ∈ Finset.range k, x ^ (i + 1)) + (x ^ k - x ^ (k + 1)) by abel,
        ih]
      abel
  have hmul1 : (1 - x) * inv = 1 := by
    rw [sub_mul, one_mul]
    change ∑ i ∈ Finset.range m, x ^ i - x * ∑ i ∈ Finset.range m, x ^ i = 1
    rw [Finset.mul_sum]
    have hshift : ∑ i ∈ Finset.range m, x * x ^ i = ∑ i ∈ Finset.range m, x ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => (pow_succ' x i).symm
    rw [hshift, htel m, pow_zero, hm, sub_zero]
  have hmul2 : inv * (1 - x) = 1 := by
    rw [mul_sub, mul_one]
    change ∑ i ∈ Finset.range m, x ^ i - (∑ i ∈ Finset.range m, x ^ i) * x = 1
    rw [Finset.sum_mul]
    have hshift : ∑ i ∈ Finset.range m, x ^ i * x = ∑ i ∈ Finset.range m, x ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => (pow_succ x i).symm
    rw [hshift, htel m, pow_zero, hm, sub_zero]
  exact ⟨⟨1 - x, inv, hmul1, hmul2⟩, rfl⟩

lemma unit_or_nilpotent_of_isIndecomposable (K A : Type) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hind : IsIndecomposable A N) (f : Module.End A N) :
    IsUnit f ∨ ∃ m : ℕ, f ^ m = 0 := by
  obtain ⟨m, hm1, hcompl⟩ := fitting_lemma K A f
  rcases hind.2 _ _ hcompl with hk | hr
  · left
    have hfm : Function.Injective (f ^ m) := LinearMap.ker_eq_bot.mp hk
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hinj : Function.Injective f := fun x y hxy =>
      hfm (by rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, hxy])
    exact isUnit_of_injective_end K A f hinj
  · right
    refine ⟨m, ?_⟩
    ext x
    have hx : (f ^ m) x ∈ (⊥ : Submodule A N) := hr ▸ ⟨x, rfl⟩
    simpa using hx

lemma nonunit_mul_left (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : Module.End A N} (hf : ¬ IsUnit f) (h : Module.End A N) : ¬ IsUnit (h * f) := by
  intro hu
  rcases hu with ⟨u, hu⟩
  have hinj : Function.Injective f := fun x y hxy => by
    have h1 : (h * f) x = (h * f) y := by simp [Module.End.mul_apply, hxy]
    have h2 : (u : Module.End A N) x = (u : Module.End A N) y := by rwa [hu]
    have h3 := congrArg (fun z => ((u⁻¹ : (Module.End A N)ˣ) : Module.End A N) z) h2
    simpa [← Module.End.mul_apply] using h3
  exact hf (isUnit_of_injective_end K A f hinj)

lemma nonunit_add_nonunit (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hind : IsIndecomposable A N) {f g : Module.End A N} (hf : ¬ IsUnit f) (hg : ¬ IsUnit g) :
    ¬ IsUnit (f + g) := by
  intro hu
  rcases hu with ⟨u, hu⟩
  let uinv : Module.End A N := (u⁻¹ : (Module.End A N)ˣ)
  have hf' : ¬ IsUnit (uinv * f) := nonunit_mul_left K A hf uinv
  have hg' : ¬ IsUnit (uinv * g) := nonunit_mul_left K A hg uinv
  rcases unit_or_nilpotent_of_isIndecomposable K A hind (uinv * f) with h1 | ⟨m, hm⟩
  · exact hf' h1
  · have hsum : uinv * f + uinv * g = 1 := by
      rw [← mul_add, ← hu]; exact u.inv_mul
    have hge : uinv * g = 1 - uinv * f := eq_sub_of_add_eq' hsum
    rw [hge] at hg'
    exact hg' (isUnit_one_sub_of_pow_eq_zero hm)

end FittingAndLocal

end OMA.Dis.MO259602

namespace OMA.Dis

open OMA.S_mo_423819

section Gen

/-- The dual of the regular right module, as a left module. -/
def DA (K A : Type) [Field K] [Ring A] [Algebra K A] : Type := A →ₗ[K] K

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

instance : AddCommGroup (DA K A) := inferInstanceAs (AddCommGroup (A →ₗ[K] K))
instance : Module K (DA K A) := inferInstanceAs (Module K (A →ₗ[K] K))
instance [Module.Finite K A] : Module.Finite K (DA K A) :=
  inferInstanceAs (Module.Finite K (A →ₗ[K] K))

/-- evaluation -/
def DA.ev (φ : DA K A) : A →ₗ[K] K := φ

/-- constructor -/
def DA.mk (φ : A →ₗ[K] K) : DA K A := φ

@[simp] lemma DA.ev_mk (φ : A →ₗ[K] K) : (DA.mk φ).ev = φ := rfl
@[simp] lemma DA.ev_add (φ ψ : DA K A) (a : A) : (φ + ψ).ev a = φ.ev a + ψ.ev a := rfl
@[simp] lemma DA.ev_zero (a : A) : (0 : DA K A).ev a = 0 := rfl
@[simp] lemma DA.ev_smul (c : K) (φ : DA K A) (a : A) : (c • φ).ev a = c * φ.ev a := rfl
lemma DA.ext' {φ ψ : DA K A} (h : ∀ a, φ.ev a = ψ.ev a) : φ = ψ := LinearMap.ext h

instance : SMul A (DA K A) := ⟨fun a φ => DA.mk (φ.ev.comp (LinearMap.mulRight K a))⟩

@[simp] lemma DA.ev_act (a x : A) (φ : DA K A) : (a • φ).ev x = φ.ev (x * a) := rfl

instance : Module A (DA K A) where
  one_smul φ := DA.ext' fun x => by simp
  mul_smul a b φ := DA.ext' fun x => by simp [mul_assoc]
  smul_zero a := DA.ext' fun x => by simp
  smul_add a φ ψ := DA.ext' fun x => by simp
  add_smul a b φ := DA.ext' fun x => by simp [mul_add]
  zero_smul φ := DA.ext' fun x => by simp

instance : IsScalarTower K A (DA K A) :=
  ⟨fun c a φ => DA.ext' fun x => by simp⟩

/-- injectivity of finite powers of the dual module, in the form we need -/
lemma piDA_inj {m : Type} [Fintype m] {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module A X]
    [Module A Y] (f : X →ₗ[A] Y) (hf : Function.Injective f) (g : X →ₗ[A] (m → DA K A)) :
    ∃ h : Y →ₗ[A] (m → DA K A), ∀ x, h (f x) = g x := by
  letI : Module K X := MO259602.kMod K A X
  letI : Module K Y := MO259602.kMod K A Y
  haveI : IsScalarTower K A X := MO259602.isScalarTower_kMod K A X
  haveI : IsScalarTower K A Y := MO259602.isScalarTower_kMod K A Y
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (f.restrictScalars K)
    (LinearMap.ker_eq_bot.2 hf)
  have hr' : ∀ x, r (f x) = x := fun x => LinearMap.congr_fun hr x
  let q : m → X →ₗ[K] K := fun j =>
    { toFun := fun x => (g x j).ev 1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        have : g (c • x) = c • g x := (g.restrictScalars K).map_smul c x
        simp [this] }
  refine ⟨{ toFun := fun y j => DA.mk ((q j).comp (r.comp (LinearMap.toSpanSingleton A Y y |>.restrictScalars K)))
            map_add' := fun y z => ?_
            map_smul' := fun a y => ?_ }, fun x => ?_⟩
  · funext j; refine DA.ext' fun a => ?_
    simp
  · funext j; refine DA.ext' fun x => ?_
    simp [mul_smul]
  · funext j; refine DA.ext' fun a => ?_
    have h1 : a • f x = f (a • x) := (f.map_smul a x).symm
    simp only [LinearMap.coe_mk, AddHom.coe_mk, DA.ev_mk, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, h1, hr']
    simp [q]

lemma injective_of_retract {m : Type} [Fintype m] {X : Type} [AddCommGroup X] [Module A X]
    (u : X →ₗ[A] (m → DA K A)) (w : (m → DA K A) →ₗ[A] X) (h : ∀ x, w (u x) = x) :
    Module.Injective A X := by
  constructor
  intro Y Z _ _ _ _ f hf g
  obtain ⟨k, hk⟩ := piDA_inj f hf (u.comp g)
  exact ⟨w.comp k, fun x => by simp [hk, h]⟩

variable {m n l k : Type} [Fintype m] [Fintype n] [Fintype l] [Fintype k]

/-- a matrix over `A` acting on a column of vectors -/
def act {Y : Type} [AddCommGroup Y] [Module A Y] (M : Matrix m n A) (v : n → Y) : m → Y :=
  fun i => ∑ j, M i j • v j

/-- a row of functionals times a matrix over `A` -/
def cact {Y : Type} [AddCommGroup Y] [Module A Y] [Module K Y] (ξ : m → Y →ₗ[K] K)
    (M : Matrix m n A) : n → Y → K := fun i x => ∑ j, ξ j (M j i • x)

section act
variable {Y : Type} [AddCommGroup Y] [Module A Y] [Module K Y]

lemma act_mul (M : Matrix m n A) (M' : Matrix n l A) (v : l → Y) :
    act (M * M') v = act M (act M' v) := by
  funext i
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

lemma act_sub (M M' : Matrix m n A) (v : n → Y) : act (M - M') v = act M v - act M' v := by
  funext i; simp [act, sub_smul]

@[simp] lemma act_zero (M : Matrix m n A) : act M (0 : n → Y) = 0 := by
  funext i; simp [act]

lemma act_map {Z : Type} [AddCommGroup Z] [Module A Z] (f : Y →ₗ[A] Z) (M : Matrix m n A)
    (v : n → Y) : (fun i => f (act M v i)) = act M (fun j => f (v j)) := by
  funext i; simp [act]

lemma cact_mul (ξ : m → Y →ₗ[K] K) (M : Matrix m n A) (M' : Matrix n l A) (i : l) (x : Y) :
    cact ξ (M * M') i x = ∑ j, cact ξ M j (M' j i • x) := by
  simp only [cact, Matrix.mul_apply, Finset.sum_smul, map_sum, mul_smul]
  exact Finset.sum_comm

lemma cact_sub (ξ : m → Y →ₗ[K] K) (M M' : Matrix m n A) (i : n) (x : Y) :
    cact ξ (M - M') i x = cact ξ M i x - cact ξ M' i x := by
  simp [cact, sub_smul]

end act

/-- the presentation / copresentation data -/
structure ARData (K : Type) {A : Type} [Field K] [Ring A] [Algebra K A] {m n : Type} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n]
    (p : m → A) (b : n → A) (F : Matrix m n A) {X N : Type}
    [AddCommGroup X] [Module A X] [Module K X] [AddCommGroup N] [Module A N]
    (ξ : m → X →ₗ[K] K) (ν : n → N) : Prop where
  pp : Matrix.diagonal p * Matrix.diagonal p = Matrix.diagonal p
  bb : Matrix.diagonal b * Matrix.diagonal b = Matrix.diagonal b
  pF : Matrix.diagonal p * F = F
  Fb : F * Matrix.diagonal b = F
  bν : ∀ i, b i • ν i = ν i
  Fν : act F ν = 0
  gen : ∀ x : N, ∃ r : n → A, x = ∑ i, r i • ν i
  rel : ∀ r : n → A, ∑ i, r i • ν i = 0 → ∃ s : m → A, ∀ i, r i * b i = ∑ j, s j * F j i
  pξ : ∀ j x, ξ j (p j • x) = ξ j x
  Fξ : ∀ i x, cact ξ F i x = 0
  inj : ∀ x, (∀ j (a : A), ξ j (a • x) = 0) → x = 0
  ext : ∀ η : m → A →ₗ[K] K, (∀ j a, η j (p j * a) = η j a) →
    (∀ i a, ∑ j, η j (F j i * a) = 0) → ∃ x, ∀ j (a : A), η j a = ξ j (a • x)

end Gen

end OMA.Dis


namespace OMA.Dis

open OMA.S_mo_423819

namespace ARData

variable {K A : Type} [Field K] [Ring A] [Algebra K A] {m n : Type} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n]
    {p : m → A} {b : n → A} {F : Matrix m n A} {X N : Type}
    [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
    [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    {ξ : m → X →ₗ[K] K} {ν : n → N}

lemma act_diag {Y : Type} [AddCommGroup Y] [Module A Y] (b : n → A) (y : n → Y) :
    act (Matrix.diagonal b) y = fun i => b i • y i := by
  funext i
  simp only [act]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Matrix.diagonal_apply_ne' b hj]
  · simp

lemma cact_diag (p : m → A) (j : m) (x : X) :
    cact ξ (Matrix.diagonal p) j x = ξ j (p j • x) := by
  simp only [cact]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hj; simp [Matrix.diagonal_apply_ne p hj]
  · simp

lemma cact_pmul (h : ARData K p b F ξ ν) {l : Type} [Fintype l] (M : Matrix m l A) (i : l)
    (x : X) : cact ξ (Matrix.diagonal p * M) i x = cact ξ M i x := by
  simp only [cact, Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul, h.pξ]

lemma cact_Fmul (h : ARData K p b F ξ ν) {l : Type} [Fintype l] (M : Matrix n l A) (i : l)
    (x : X) : cact ξ (F * M) i x = 0 := by
  rw [cact_mul]
  exact Finset.sum_eq_zero fun j _ => h.Fξ _ _

/-- universal property of the cokernel -/
lemma exists_hom (h : ARData K p b F ξ ν) {Y : Type} [AddCommGroup Y] [Module A Y] (y : n → Y)
    (hb : ∀ i, b i • y i = y i) (hF : act F y = 0) : ∃ φ : N →ₗ[A] Y, ∀ i, φ (ν i) = y i := by
  let π : (n → A) →ₗ[A] N := ∑ i, (LinearMap.toSpanSingleton A N (ν i)).comp (LinearMap.proj i)
  let π' : (n → A) →ₗ[A] Y := ∑ i, (LinearMap.toSpanSingleton A Y (y i)).comp (LinearMap.proj i)
  have hπ : ∀ r, π r = ∑ i, r i • ν i := fun r => by simp [π]
  have hπ' : ∀ r, π' r = ∑ i, r i • y i := fun r => by simp [π']
  have hs : Function.Surjective π := fun x => by
    obtain ⟨r, hr⟩ := h.gen x
    exact ⟨r, by rw [hπ, hr]⟩
  have hk : LinearMap.ker π ≤ LinearMap.ker π' := by
    intro r hr
    rw [LinearMap.mem_ker, hπ] at hr
    rw [LinearMap.mem_ker, hπ']
    obtain ⟨s, hs⟩ := h.rel r hr
    have : ∀ i, r i • y i = ∑ j, s j • F j i • y i := fun i => by
      rw [← hb i, ← mul_smul, hs i, Finset.sum_smul, hb i]
      simp [mul_smul]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.smul_sum]
    have := congrFun hF j
    simp only [act, Pi.zero_apply] at this
    rw [this, smul_zero]
  let e := π.quotKerEquivOfSurjective hs
  refine ⟨((LinearMap.ker π).liftQ π' hk).comp e.symm.toLinearMap, fun i => ?_⟩
  have h1 : e.symm (ν i) = (LinearMap.ker π).mkQ (Pi.single i 1) := by
    rw [LinearEquiv.symm_apply_eq]
    change _ = π _
    rw [hπ, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h1, Submodule.mkQ_apply, Submodule.liftQ_apply,
    hπ', Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma inj' (h : ARData K p b F ξ ν) {x y : X} (hxy : ∀ j (a : A), ξ j (a • x) = ξ j (a • y)) :
    x = y := by
  rw [← sub_eq_zero]
  exact h.inj _ fun j a => by rw [smul_sub, map_sub, hxy, sub_self]

/-- universal property of the kernel -/
lemma exists_hom' (h : ARData K p b F ξ ν) {Y : Type} [AddCommGroup Y] [Module A Y] [Module K Y]
    [IsScalarTower K A Y] (η : m → Y →ₗ[K] K)
    (hp : ∀ j y, η j (p j • y) = η j y) (hF : ∀ i y, cact η F i y = 0) :
    ∃ φ : Y →ₗ[A] X, ∀ j y, ξ j (φ y) = η j y := by
  have key : ∀ y : Y, ∃ x : X, ∀ j (a : A), η j (a • y) = ξ j (a • x) := fun y => by
    obtain ⟨x, hx⟩ := h.ext
      (fun j => (η j).comp ((LinearMap.toSpanSingleton A Y y).restrictScalars K))
      (fun j a => by simp [mul_smul, hp])
      (fun i a => by
        have := hF i (a • y)
        simpa [cact, mul_smul] using this)
    exact ⟨x, fun j a => by simpa using hx j a⟩
  choose f hf using key
  refine ⟨{ toFun := f
            map_add' := fun y z => h.inj' fun j a => ?_
            map_smul' := fun c y => h.inj' fun j a => ?_ }, fun j y => ?_⟩
  · rw [← hf, smul_add, map_add, hf, hf, smul_add, map_add]
  · rw [← hf, ← mul_smul, hf, mul_smul]; rfl
  · have := hf y j 1
    simpa using this.symm

lemma hom_ext' (h : ARData K p b F ξ ν) {Y : Type} [AddCommGroup Y] [Module A Y]
    {φ ψ : Y →ₗ[A] X} (hh : ∀ j y, ξ j (φ y) = ξ j (ψ y)) : φ = ψ :=
  LinearMap.ext fun y => h.inj' fun j a => by rw [← map_smul, ← map_smul, hh]

lemma hom_ext (h : ARData K p b F ξ ν) {Y : Type} [AddCommGroup Y] [Module A Y]
    {φ ψ : N →ₗ[A] Y} (hh : ∀ i, φ (ν i) = ψ (ν i)) : φ = ψ :=
  LinearMap.ext fun y => by
    obtain ⟨r, rfl⟩ := h.gen y
    simp [hh]

/-- compatible action on both ends -/
structure Lift (F : Matrix m n A) (ξ : m → X →ₗ[K] K) (ν : n → N) (α : Matrix n n A)
    (β : Matrix m m A) (φ : N →ₗ[A] N) (φ' : X →ₗ[A] X) : Prop where
  comm : F * α = β * F
  hα : ∀ i, φ (ν i) = act α ν i
  hβ : ∀ j x, ξ j (φ' x) = cact ξ β j x

lemma lift_one (h : ARData K p b F ξ ν) :
    Lift F ξ ν (Matrix.diagonal b) (Matrix.diagonal p) 1 1 where
  comm := by rw [h.Fb, h.pF]
  hα i := by rw [act_diag ]; simp [h.bν]
  hβ j x := by
    simp only [cact, Matrix.diagonal_apply, ite_smul, zero_smul]
    rw [Finset.sum_eq_single j]
    · simp [h.pξ]
    · intro i _ hj; simp [hj]
    · simp

lemma Lift.sub {α₁ α₂ β₁ β₂ φ₁ φ₂ φ₁' φ₂'} (h₁ : Lift F ξ ν α₁ β₁ φ₁ φ₁')
    (h₂ : Lift F ξ ν α₂ β₂ φ₂ φ₂') :
    Lift F ξ ν (α₁ - α₂) (β₁ - β₂) (φ₁ - φ₂) (φ₁' - φ₂') where
  comm := by rw [Matrix.mul_sub, Matrix.sub_mul, h₁.comm, h₂.comm]
  hα i := by simp [act_sub, h₁.hα, h₂.hα]
  hβ j x := by simp [cact_sub, h₁.hβ, h₂.hβ]

lemma Lift.mul {α₁ α₂ β₁ β₂ φ₁ φ₂ φ₁' φ₂'} (h₁ : Lift F ξ ν α₁ β₁ φ₁ φ₁')
    (h₂ : Lift F ξ ν α₂ β₂ φ₂ φ₂') :
    Lift F ξ ν (α₂ * α₁) (β₂ * β₁) (φ₁ * φ₂) (φ₁' * φ₂') where
  comm := by rw [← Matrix.mul_assoc, h₂.comm, Matrix.mul_assoc, h₁.comm, Matrix.mul_assoc]
  hα i := by
    rw [act_mul, Module.End.mul_apply, h₂.hα]
    have := congrFun (act_map φ₁ α₂ ν) i
    rw [funext h₁.hα] at this
    exact this
  hβ j x := by
    rw [cact_mul, Module.End.mul_apply, h₁.hβ]
    simp only [cact]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, h₂.hβ]
    rfl

lemma Lift.pow {α β φ φ'} (h₁ : Lift F ξ ν α β φ φ') (k : ℕ) :
    ∃ α' β', Lift F ξ ν α' β' (φ ^ (k + 1)) (φ' ^ (k + 1)) := by
  induction k with
  | zero => exact ⟨α, β, by simpa using h₁⟩
  | succ k ih =>
    obtain ⟨α', β', h⟩ := ih
    exact ⟨_, _, by rw [pow_succ _ (k + 1), pow_succ _ (k + 1)]; exact h.mul h₁⟩

lemma exists_lift (h : ARData K p b F ξ ν) (φ : N →ₗ[A] N) :
    ∃ α β φ', Lift F ξ ν α β φ φ' ∧ α * Matrix.diagonal b = α := by
  choose r hr using fun i => h.gen (φ (ν i))
  let α : Matrix n n A := Matrix.diagonal b * Matrix.of r * Matrix.diagonal b
  have hα : ∀ i, φ (ν i) = act α ν i := fun i => by
    simp only [α, act_mul]
    rw [act_diag ,
      act_diag ]
    simp only [h.bν]
    have : act (Matrix.of r) ν i = φ (ν i) := by rw [hr i]; rfl
    rw [this, ← map_smul, h.bν]
  have hFα : act (F * α) ν = 0 := by
    rw [act_mul, ← funext hα, ← act_map φ F ν, h.Fν]
    funext i; simp
  have hαb : α * Matrix.diagonal b = α := by simp only [α, Matrix.mul_assoc, h.bb]
  choose s hs using fun j => h.rel ((F * α) j) (congrFun hFα j)
  have hs' : F * α = Matrix.of s * F := by
    ext j i
    have := hs j i
    have h2 : (F * α * Matrix.diagonal b) j i = (F * α) j i * b i := Matrix.mul_diagonal _ _ _ _
    rw [← h2, Matrix.mul_assoc, hαb] at this
    rw [this]; simp [Matrix.mul_apply]
  let β : Matrix m m A := Matrix.diagonal p * Matrix.of s * Matrix.diagonal p
  have hβ : F * α = β * F := by
    simp only [β, Matrix.mul_assoc]
    rw [h.pF, ← hs']
    exact ((Matrix.mul_assoc _ _ _).symm.trans (by rw [h.pF])).symm
  obtain ⟨φ', hφ'⟩ := h.exists_hom' (Y := X)
    (fun l => { toFun := cact ξ β l
                map_add' := fun x y => by simp [cact, Finset.sum_add_distrib]
                map_smul' := fun c x => by
                  simp only [cact, smul_comm _ c x, map_smul, Finset.smul_sum]; rfl })
    (fun j x => by
      change cact ξ β j (p j • x) = cact ξ β j x
      have h2 : cact ξ (β * Matrix.diagonal p) j x = cact ξ β j x := by
        simp only [β, Matrix.mul_assoc, h.pp]
      rw [← h2]
      simp only [cact, Matrix.mul_diagonal, mul_smul])
    (fun i x => by
      have := cact_mul ξ β F i x
      rw [← hβ, h.cact_Fmul] at this
      exact this.symm)
  exact ⟨α, β, φ', ⟨hβ, hα, hφ'⟩, hαb⟩

/-- an endomorphism over zero factors through an injective -/
lemma L1 (h : ARData K p b F ξ ν) {α β φ'} (hl : Lift F ξ ν α β 0 φ')
    (hαb : F * α = F * (α * Matrix.diagonal b)) :
    ∃ (u : X →ₗ[A] (m → DA K A)) (w : (m → DA K A) →ₗ[A] X), ∀ x, w (u x) = φ' x := by
  have h0 : act α ν = 0 := by funext i; rw [← hl.hα]; rfl
  choose s hs using fun i => h.rel (α i) (congrFun h0 i)
  have hs' : α * Matrix.diagonal b = Matrix.of s * F := by
    ext i k
    rw [Matrix.mul_diagonal, hs i k]; simp [Matrix.mul_apply]
  let κ : Matrix m m A := (β - F * Matrix.of s) * Matrix.diagonal p
  have hκ : κ * F = 0 := by
    simp only [κ, Matrix.mul_assoc, h.pF]
    rw [Matrix.sub_mul, ← hl.comm, hαb, hs', Matrix.mul_assoc, sub_self]
  have hκp : κ * Matrix.diagonal p = κ := by simp only [κ, Matrix.mul_assoc, h.pp]
  have hcact : ∀ l x, cact ξ κ l x = ξ l (φ' x) := fun l x => by
    simp only [κ, Matrix.sub_mul, cact_sub]
    rw [Matrix.mul_assoc, h.cact_Fmul, sub_zero]
    have h1 := hl.hβ l (p l • x)
    rw [map_smul, h.pξ] at h1
    rw [h1]
    simp only [cact, Matrix.mul_diagonal, mul_smul]
  let η : m → (m → DA K A) →ₗ[K] K := fun l =>
    { toFun := fun ζ => ∑ j, (ζ j).ev (κ j l)
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  have hη : ∀ l (a : A) ζ, η l (a • ζ) = ∑ j, (ζ j).ev (κ j l * a) := fun l a ζ => rfl
  obtain ⟨w, hw⟩ := h.exists_hom' (Y := m → DA K A) η
    (fun j ζ => by
      rw [hη]
      have : ∀ i, κ i j * p j = κ i j := fun i => by
        rw [← Matrix.mul_diagonal, hκp]
      simp only [this]; rfl)
    (fun i ζ => by
      simp only [cact, hη]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← map_sum, ← Matrix.mul_apply, hκ]
      simp)
  let u : X →ₗ[A] (m → DA K A) :=
    { toFun := fun x j => DA.mk ((ξ j).comp ((LinearMap.toSpanSingleton A X x).restrictScalars K))
      map_add' := fun x y => by funext j; refine DA.ext' fun a => ?_; simp
      map_smul' := fun a x => by
        funext j; refine DA.ext' fun a => ?_; simp [mul_smul] }
  refine ⟨u, w, fun x => ?_⟩
  have : w.comp u = φ' := h.hom_ext' fun j y => by
    rw [LinearMap.comp_apply, hw, ← hcact]
    rfl
  exact LinearMap.congr_fun this x

/-- an endomorphism over which zero lies factors through a free module -/
lemma L2 (h : ARData K p b F ξ ν) {α β φ} (hl : Lift F ξ ν α β φ 0) :
    ∃ ψ : N →ₗ[A] (n → A), ∀ x, ∑ i, ψ x i • ν i = φ x := by
  have hz : ∀ l x, cact ξ β l x = 0 := fun l x => by rw [← hl.hβ]; simp
  let T : ((n → A) × (m → A)) →ₗ[K] (m → A) :=
    { toFun := fun tc j => ∑ i, F j i * tc.1 i + (tc.2 j - p j * tc.2 j)
      map_add' := fun x y => by
        funext j; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]; abel
      map_smul' := fun c x => by
        funext j
        simp [Finset.smul_sum, smul_sub] }
  have hT : ∀ l, (fun j => β j l) ∈ LinearMap.range T := by
    intro l
    by_contra hcon
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem hcon
    have hf3 : ∀ tc, f (T tc) = 0 := fun tc => hf2 ⟨tc, rfl⟩
    let η : m → A →ₗ[K] K := fun j => f.comp (LinearMap.single K (fun _ => A) j)
    have hsum : ∀ v : m → A, f v = ∑ j, η j (v j) := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v]
      simp [η]
    obtain ⟨x, hx⟩ := h.ext η
      (fun j a => by
        have := hf3 (0, Pi.single j a)
        have h2 : T (0, Pi.single j a) = Pi.single j (a - p j * a) := by
          funext i
          by_cases hij : i = j
          · subst hij; simp [T]
          · simp [T, hij]
        rw [h2] at this
        have h3 : η j (a - p j * a) = 0 := this
        rw [map_sub, sub_eq_zero] at h3
        exact h3.symm)
      (fun i a => by
        have := hf3 (Pi.single i a, 0)
        rw [hsum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero, sub_zero, add_zero]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · simp)
    apply hf1
    rw [hsum]
    simp only [hx]
    exact hz l x
  choose tc htc using hT
  let s : Matrix n m A := Matrix.of fun i l => (tc l).1 i
  have hs : F * s = Matrix.diagonal p * β := by
    ext j l
    have h1 := congrFun (htc l) j
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [Matrix.diagonal_mul, ← h1, mul_add, mul_sub, ← mul_assoc]
    have h2 : p j * p j = p j := by
      have := congrFun (congrFun h.pp j) j
      simpa using this
    rw [h2, sub_self, add_zero, Finset.mul_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : p j * F j i = F j i := by
      rw [← Matrix.diagonal_mul, h.pF]
    rw [← mul_assoc, h3]; rfl
  let γ : Matrix n n A := Matrix.diagonal b * (α - s * F)
  have hFγ : F * γ = 0 := by
    simp only [γ, ← Matrix.mul_assoc, h.Fb]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← hl.comm, ← Matrix.mul_assoc, h.pF, sub_self]
  obtain ⟨ψ, hψ⟩ := h.exists_hom (Y := n → A) (fun i => γ i)
    (fun i => by
      have : Matrix.diagonal b * γ = γ := by simp only [γ, ← Matrix.mul_assoc, h.bb]
      funext k
      conv_rhs => rw [← this, Matrix.diagonal_mul]
      rfl)
    (by
      funext j k
      have := congrFun (congrFun hFγ j) k
      simpa [act, Matrix.mul_apply] using this)
  refine ⟨ψ, fun x => ?_⟩
  let π : (n → A) →ₗ[A] N := ∑ i, (LinearMap.toSpanSingleton A N (ν i)).comp (LinearMap.proj i)
  have hπ : ∀ r, π r = ∑ i, r i • ν i := fun r => by simp [π]
  have : π.comp ψ = φ := h.hom_ext fun i => by
    rw [LinearMap.comp_apply, hψ, hπ]
    change act γ ν i = _
    simp only [γ, act_mul, act_sub, h.Fν, act_zero, sub_zero]
    rw [act_diag ]
    simp only
    rw [← hl.hα, ← map_smul, h.bν]
  rw [← this, LinearMap.comp_apply, hπ]

end ARData

end OMA.Dis


namespace OMA.Dis

open OMA.S_mo_423819

lemma exists_theta {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A] {N : Type}
    [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N] [Module.Finite A N]
    (hind : IsIndecomposable A N) :
    ∃ θ : (N →ₗ[A] N) →ₗ[K] K, θ 1 = 1 ∧ ∀ f : Module.End A N, ¬ IsUnit f → θ f = 0 := by
  haveI := hind.1
  let S : Submodule K (N →ₗ[A] N) :=
    { carrier := {f | ¬ IsUnit (f : Module.End A N)}
      add_mem' := fun hf hg => MO259602.nonunit_add_nonunit K A hind hf hg
      zero_mem' := by
        change ¬ IsUnit (0 : Module.End A N)
        exact not_isUnit_zero
      smul_mem' := fun c f hf => by
        have := MO259602.nonunit_mul_left K A hf (c • (1 : N →ₗ[A] N))
        have h2 : (c • (1 : Module.End A N)) * f = c • f := by
          ext x; simp
        change ¬ IsUnit (c • f : Module.End A N)
        rw [← h2]; exact this }
  have h1 : (1 : N →ₗ[A] N) ∉ S := fun h => h isUnit_one
  obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem h1
  refine ⟨(f 1)⁻¹ • f, ?_, fun g hg => ?_⟩
  · simp [hf1]
  · have : f g = 0 := hf2 (show g ∈ S from hg)
    simp [this]

namespace ARData

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A] {m n : Type} [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n]
    {p : m → A} {b : n → A} {F : Matrix m n A} {X N : Type}
    [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
    [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
    {ξ : m → X →ₗ[K] K} {ν : n → N}

lemma idem_eq (h : ARData K p b F ξ ν) [Module.Finite A X] (hX : IsIndecomposable A X)
    (hXi : ¬ Module.Injective A X)
    (hC : ∀ e : N →ₗ[A] N, (∀ x, e (e x) = e x) → ∀ ψ : N →ₗ[A] (n → A),
      (∀ x, ∑ i, ψ x i • ν i = e x) → e = 0)
    (e : Module.End A N) (he : e * e = e) : e = 0 ∨ e = 1 := by
  obtain ⟨α, β, e', hl, hαb⟩ := h.exists_lift e
  have hl2 := h.lift_one.sub hl
  have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have hl3 := hl.mul hl2
  have hidem : ∀ e : Module.End A N, e * e = e → ∀ k, e ^ (k + 1) = e := fun e he k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, he]
  have hfin : ∀ (e : Module.End A N) (e' : Module.End A X) (α β), e * e = e →
      Lift F ξ ν α β e e' → ¬ IsUnit e' → e = 0 := by
    intro e e' α β he hl hu
    rcases MO259602.unit_or_nilpotent_of_isIndecomposable K A hX e' with h1 | ⟨k, hk⟩
    · exact absurd h1 hu
    · obtain ⟨α', β', hl'⟩ := hl.pow k
      rw [hidem e he k, pow_succ, hk, zero_mul] at hl'
      obtain ⟨ψ, hψ⟩ := h.L2 hl'
      exact hC e (fun x => LinearMap.congr_fun he x) ψ hψ
  by_cases hu1 : IsUnit (e' : Module.End A X)
  · by_cases hu2 : IsUnit (1 - e' : Module.End A X)
    · exfalso
      rw [hz] at hl3
      obtain ⟨u, w, huw⟩ := h.L1 hl3 (by rw [Matrix.mul_assoc _ α, hαb])
      obtain ⟨v, hv⟩ := hu1.mul hu2
      refine hXi (injective_of_retract (K := K) (u.comp (v⁻¹ : (Module.End A X)ˣ).1) w fun x => ?_)
      rw [LinearMap.comp_apply, huw]
      have : (e' * (1 - e') : Module.End A X) * (v⁻¹ : (Module.End A X)ˣ).1 = 1 := by
        rw [← hv]; exact v.mul_inv
      exact LinearMap.congr_fun this x
    · right
      have := hfin (1 - e) (1 - e') _ _ (by rw [mul_sub, sub_mul, sub_mul, he]; simp) hl2 hu2
      exact (sub_eq_zero.1 this).symm
  · left
    exact hfin e e' _ _ he hl hu1

lemma indec (h : ARData K p b F ξ ν) [Module.Finite A X] (hX : IsIndecomposable A X)
    (hXi : ¬ Module.Injective A X)
    (hC : ∀ e : N →ₗ[A] N, (∀ x, e (e x) = e x) → ∀ ψ : N →ₗ[A] (n → A),
      (∀ x, ∑ i, ψ x i • ν i = e x) → e = 0) : IsIndecomposable A N := by
  constructor
  · by_contra hN
    rw [not_nontrivial_iff_subsingleton] at hN
    have h1 := h.lift_one
    have h2 : (1 : N →ₗ[A] N) = 0 := by ext x; exact Subsingleton.elim _ _
    rw [h2] at h1
    obtain ⟨u, w, huw⟩ := h.L1 h1 (by rw [h.bb])
    exact hXi (injective_of_retract (K := K) u w huw)
  · intro N₁ N₂ hc
    let e : Module.End A N := N₁.subtype.comp (N₁.projectionOnto N₂ hc)
    have he1 : ∀ x ∈ N₁, e x = x := fun x hx => by
      simp only [e, LinearMap.comp_apply]
      have := Submodule.linearProjOfIsCompl_apply_left hc ⟨x, hx⟩
      exact congrArg Subtype.val this
    have he2 : ∀ x ∈ N₂, e x = 0 := fun x hx => by
      simp only [e, LinearMap.comp_apply]
      have := Submodule.linearProjOfIsCompl_apply_right hc ⟨x, hx⟩
      exact congrArg Subtype.val this
    have he3 : ∀ x, e x ∈ N₁ := fun x => Submodule.coe_mem _
    rcases h.idem_eq hX hXi hC e (LinearMap.ext fun x => he1 _ (he3 x)) with h0 | h0
    · left
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot, ← he1 x hx, h0]; rfl
    · right
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot, ← he2 x hx, h0]; rfl

/-- the middle term -/
def mid (p : m → A) (F : Matrix m n A) (Θ : n → N →ₗ[K] K) : Submodule A ((m → DA K A) × N) where
  carrier := {z | (∀ j a, (z.1 j).ev (p j * a) = (z.1 j).ev a) ∧
    ∀ i a, ∑ j, (z.1 j).ev (F j i * a) = Θ i (a • z.2)}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun j a => by simp [h1, h3], fun i a => ?_⟩
    simp [Finset.sum_add_distrib, h2, h4]
  zero_mem' := by refine ⟨fun j a => by simp, fun i a => by simp⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    refine ⟨fun j a => ?_, fun i a => ?_⟩
    · simp [mul_assoc, h1]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, DA.ev_act, mul_assoc, h2, mul_smul]

theorem almostSplit (h : ARData K p b F ξ ν) [Module.Finite A X] [Module.Finite A N]
    (hX : IsIndecomposable A X)
    (hN : IsIndecomposable A N)
    (hC : ∀ e : N →ₗ[A] N, (∀ x, e (e x) = e x) → ∀ ψ : N →ₗ[A] (n → A),
      (∀ x, ∑ i, ψ x i • ν i = e x) → e = 0) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module A E) (f : X →ₗ[A] E) (g : E →ₗ[A] N),
      IsAlmostSplit f g := by
  haveI := hN.1
  haveI : Module.Finite K N := Module.Finite.trans A N
  obtain ⟨θ, hθ1, hθ⟩ := exists_theta (K := K) hN
  -- extend θ
  let ι : (N →ₗ[A] N) →ₗ[K] (n → N) :=
    { toFun := fun f i => f (ν i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι : LinearMap.ker ι = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro f g hfg
    exact h.hom_ext fun i => congrFun hfg i
  obtain ⟨g₀, hg₀⟩ := LinearMap.exists_leftInverse_of_injective ι hι
  let Θ : n → N →ₗ[K] K := fun i => (θ.comp g₀).comp ((LinearMap.single K (fun _ => N) i).comp
    (LinearMap.toSpanSingleton K (N →ₗ[K] N) (Algebra.lsmul K K N (b i)) 1))
  have hΘ : ∀ i x, Θ i x = θ (g₀ (Pi.single i (b i • x))) := fun i x => by simp [Θ]
  have hbb : ∀ i, b i * b i = b i := fun i => by
    have := congrFun (congrFun h.bb i) i
    simpa using this
  have hppj : ∀ i, p i * p i = p i := fun i => by
    have := congrFun (congrFun h.pp i) i
    simpa using this
  have hpFj : ∀ j i, p j * F j i = F j i := fun j i => by rw [← Matrix.diagonal_mul, h.pF]
  have hFbj : ∀ j i, F j i * b i = F j i := fun j i => by rw [← Matrix.mul_diagonal, h.Fb]
  have hΘb : ∀ i x, Θ i (b i • x) = Θ i x := fun i x => by
    rw [hΘ, hΘ, ← mul_smul, hbb]
  have hsum : ∀ f : N →ₗ[A] N, ∑ i, Θ i (f (ν i)) = θ f := fun f => by
    simp only [hΘ, ← map_smul, h.bν]
    rw [← map_sum, ← map_sum, Finset.univ_sum_single]
    congr 1
    exact LinearMap.congr_fun hg₀ f
  let E := mid p F Θ
  let g : E →ₗ[A] N := (LinearMap.snd A (m → DA K A) N).comp E.subtype
  have key : ∀ (Y : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y] (t : Y →ₗ[A] N),
      ¬ IsSplitEpi t → ∃ t' : Y →ₗ[A] E, g.comp t' = t := by
    intro Y _ _ _ t ht
    letI : Module K Y := MO259602.kMod K A Y
    haveI : IsScalarTower K A Y := MO259602.isScalarTower_kMod K A Y
    let T : (n → Y) →ₗ[K] K := ∑ i, (Θ i).comp ((t.restrictScalars K).comp (LinearMap.proj i))
    have hT : ∀ y, T y = ∑ i, Θ i (t (y i)) := fun y => by simp [T]
    let L : (n → Y) →ₗ[K] (m → Y) :=
      { toFun := act F
        map_add' := fun x y => by funext j; simp [act, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          funext j
          simp only [act, Pi.smul_apply, smul_comm _ c, Finset.smul_sum, RingHom.id_apply] }
    have hLT : T ∈ LinearMap.range L.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro y hy
      have hy' : act F y = 0 := hy
      have h1 : act F (fun i => b i • y i) = 0 := by
        rw [← hy']; funext j; simp only [act]
        exact Finset.sum_congr rfl fun i _ => by rw [← mul_smul, hFbj]
      obtain ⟨φ, hφ⟩ := h.exists_hom (fun i => b i • y i)
        (fun i => by rw [← mul_smul, hbb]) h1
      have h2 : θ (t.comp φ) = 0 := by
        refine hθ _ fun hu => ht ?_
        obtain ⟨v, hv⟩ := hu
        refine ⟨φ.comp (v⁻¹ : (Module.End A N)ˣ).1, ?_⟩
        rw [← LinearMap.comp_assoc, ← hv]
        exact v.mul_inv
      rw [hT, ← h2, ← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : (t.comp φ) (ν i) = b i • t (y i) := by rw [LinearMap.comp_apply, hφ, map_smul]
      rw [h3, hΘb]
    obtain ⟨Ψ, hΨ⟩ := hLT
    have hΨ' : ∀ y, Ψ (act F y) = T y := fun y => LinearMap.congr_fun hΨ y
    let Ψ' : m → Y →ₗ[K] K := fun j => Ψ.comp ((LinearMap.single K (fun _ => Y) j).comp
      (Algebra.lsmul K K Y (p j)))
    have hΨ'' : ∀ j y, Ψ' j y = Ψ (Pi.single j (p j • y)) := fun j y => by simp [Ψ']
    refine ⟨LinearMap.codRestrict E
      { toFun := fun y => (fun j => DA.mk ((Ψ' j).comp
          ((LinearMap.toSpanSingleton A Y y).restrictScalars K)), t y)
        map_add' := fun x y => by
          refine Prod.ext (funext fun j => DA.ext' fun a => ?_) ?_ <;> simp
        map_smul' := fun c y => by
          refine Prod.ext (funext fun j => DA.ext' fun a => ?_) ?_ <;> simp [mul_smul] }
      (fun y => ⟨fun j a => ?_, fun i a => ?_⟩), ?_⟩
    · simp [hΨ'', ← mul_smul, ← mul_assoc, hppj]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, DA.ev_mk, LinearMap.comp_apply,
        LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, hΨ'']
      rw [← map_sum, Finset.univ_sum_single]
      have h1 : (fun j => p j • (F j i * a) • y) = act F (Pi.single i (a • y)) := by
        funext j
        simp only [act]
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, ← mul_smul, ← mul_smul, ← mul_assoc, hpFj]
        · intro k _ hk; simp [hk]
        · simp
      rw [h1, hΨ', hT, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, map_smul]
      · intro k _ hk; simp [hk]
      · simp
    · ext y; rfl
  let f : X →ₗ[A] E := LinearMap.codRestrict E
    { toFun := fun x => (fun j => DA.mk ((ξ j).comp
          ((LinearMap.toSpanSingleton A X x).restrictScalars K)), 0)
      map_add' := fun x y => by
        refine Prod.ext (funext fun j => DA.ext' fun a => ?_) ?_ <;> simp
      map_smul' := fun c y => by
        refine Prod.ext (funext fun j => DA.ext' fun a => ?_) ?_ <;> simp [mul_smul] }
    (fun x => ⟨fun j a => by simp [mul_smul, h.pξ], fun i a => by
      have := h.Fξ i (a • x)
      simpa [cact, mul_smul] using this⟩)
  have hf : ∀ x j a, ((f x).1.1 j).ev a = ξ j (a • x) := fun x j a => rfl
  haveI : Module.Finite K E := by
    have : Module.Finite K ((m → DA K A) × N) := inferInstance
    exact Module.Finite.of_injective (E.subtype.restrictScalars K) Subtype.val_injective
  refine ⟨E, inferInstance, inferInstance, f, g, ?_, ?_, ?_, ?_, hX, hN, ?_, key⟩
  · intro x y hxy
    refine h.inj' fun j a => ?_
    rw [← hf, ← hf, hxy]
  · ext z
    constructor
    · rintro ⟨x, rfl⟩; rfl
    · intro hz
      have hz : z.1.2 = 0 := hz
      obtain ⟨x, hx⟩ := h.ext (fun j => (z.1.1 j).ev) z.2.1 (fun i a => by
        have := z.2.2 i a
        rw [this, hz]; simp)
      refine ⟨x, Subtype.ext (Prod.ext (funext fun j => DA.ext' fun a => ?_) hz.symm)⟩
      rw [hf, hx]
  · intro x
    obtain ⟨t', ht'⟩ := key A (LinearMap.toSpanSingleton A N x) (by
      rintro ⟨s, hs⟩
      obtain ⟨r, hr⟩ := h.gen x
      have h1 := hC 1 (fun x => rfl)
        ((LinearMap.toSpanSingleton A (n → A) r).comp s) (fun y => by
          have := LinearMap.congr_fun hs y
          simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, LinearMap.id_apply]
            at this
          simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, Pi.smul_apply,
            smul_eq_mul, mul_smul]
          rw [← Finset.smul_sum, ← hr, this]; rfl)
      obtain ⟨y, hy⟩ := exists_ne (0 : N)
      exact hy (LinearMap.congr_fun h1 y))
    exact ⟨t' 1, by have := LinearMap.congr_fun ht' 1; simpa using this⟩
  · exact Module.Finite.of_restrictScalars_finite K A E
  · rintro ⟨s, hs⟩
    have hs' : ∀ x, (s x).1.2 = x := fun x => LinearMap.congr_fun hs x
    let Ψ : m → N →ₗ[K] K := fun j =>
      { toFun := fun x => ((s x).1.1 j).ev 1
        map_add' := fun x y => by simp
        map_smul' := fun c x => by
          have : s (c • x) = c • s x := (s.restrictScalars K).map_smul c x
          rw [this]; rfl }
    have h1 : ∀ j a x, ((s x).1.1 j).ev a = Ψ j (a • x) := fun j a x => by
      change _ = ((s (a • x)).1.1 j).ev 1
      rw [map_smul]
      change _ = ((s x).1.1 j).ev (1 * a)
      rw [one_mul]
    have h2 : ∀ i, Θ i (ν i) = ∑ j, Ψ j (F j i • ν i) := fun i => by
      have := (s (ν i)).2.2 i 1
      rw [hs', one_smul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [h1, mul_one]
    have h3 := hsum 1
    rw [hθ1] at h3
    apply one_ne_zero (α := K)
    rw [← h3]
    simp only [Module.End.one_apply, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← map_sum]
    have := congrFun h.Fν j
    simp only [act, Pi.zero_apply] at this
    rw [this, map_zero]

end ARData

end OMA.Dis


namespace OMA.Dis

open OMA.S_mo_423819

/-- support: paths from `i` to `k` -/
def S (k i : Fin 7) : Bool :=
  match k.1, i.1 with
  | 0, 0 => true | 4, 0 => true | 5, 0 => true | 6, 0 => true
  | 1, 1 => true | 3, 1 => true | 6, 1 => true
  | 2, 2 => true | 3, 2 => true | 4, 2 => true | 5, 2 => true | 6, 2 => true
  | 3, 3 => true | 4, 3 => true | 5, 3 => true | 6, 3 => true
  | 4, 4 => true | 5, 4 => true | 6, 4 => true
  | 5, 5 => true | 6, 5 => true
  | 6, 6 => true
  | _, _ => false

/-- structure constants -/
def cb (k j i : Fin 7) : Bool :=
  S k j && S j i && S k i &&
  match k.1, j.1, i.1 with
  | 5, 3, 2 => false | 5, 4, 2 => false | 6, 4, 2 => false | 6, 4, 3 => false | 6, 5, 3 => false
  | _, _, _ => true

/-- structure constants as integers -/
def c (k j i : Fin 7) : ℤ := if cb k j i then 1 else 0

lemma S_refl : ∀ i, S i i = true := by decide
lemma S_lt : ∀ i j : Fin 7, j < i → S j i = false := by decide
lemma cS : ∀ k j i, S k i = false → c k j i = 0 := by decide
lemma cS1 : ∀ k j i, S k j = false → c k j i = 0 := by decide
lemma cS2 : ∀ k j i, S j i = false → c k j i = 0 := by decide
lemma c_left : ∀ k i, S k i = true → c k k i = 1 := by decide
lemma c_right : ∀ k i, S k i = true → c k i i = 1 := by decide
lemma c_assoc : ∀ l k j i, c l j i * c l k j = c l k i * c k j i := by decide +kernel

/-- the algebra -/
def Alg : Type := {q : Fin 7 × Fin 7 // S q.1 q.2 = true} → ℚ

namespace Alg

instance : AddCommGroup Alg :=
  inferInstanceAs (AddCommGroup ({q : Fin 7 × Fin 7 // S q.1 q.2 = true} → ℚ))
instance : Module ℚ Alg :=
  inferInstanceAs (Module ℚ ({q : Fin 7 × Fin 7 // S q.1 q.2 = true} → ℚ))
instance : Module.Finite ℚ Alg :=
  inferInstanceAs (Module.Finite ℚ ({q : Fin 7 × Fin 7 // S q.1 q.2 = true} → ℚ))

/-- coordinates -/
def val (a : Alg) (k i : Fin 7) : ℚ := if h : S k i = true then a ⟨(k, i), h⟩ else 0

/-- build an element from coordinates -/
def of (f : Fin 7 → Fin 7 → ℚ) : Alg := fun q => f q.1.1 q.1.2

lemma val_of (f : Fin 7 → Fin 7 → ℚ) (k i : Fin 7) :
    (of f).val k i = if S k i = true then f k i else 0 := by
  unfold val of; split <;> rfl

lemma val_S (a : Alg) {k i : Fin 7} (h : S k i = false) : a.val k i = 0 := by simp [val, h]

lemma ext' {a b : Alg} (h : ∀ k i, a.val k i = b.val k i) : a = b := by
  funext ⟨⟨k, i⟩, hq⟩
  have := h k i
  simp only [val] at this
  have hq' : S k i = true := hq
  simpa [hq'] using this

@[simp] lemma val_add (a b : Alg) (k i : Fin 7) : (a + b).val k i = a.val k i + b.val k i := by
  unfold val; split
  · rfl
  · simp
@[simp] lemma val_zero (k i : Fin 7) : (0 : Alg).val k i = 0 := by
  unfold val; split <;> rfl
@[simp] lemma val_smul (r : ℚ) (a : Alg) (k i : Fin 7) : (r • a).val k i = r * a.val k i := by
  unfold val; split
  · rfl
  · simp

instance : Mul Alg := ⟨fun a b => of fun k i => ∑ j, (c k j i : ℚ) * (a.val k j * b.val j i)⟩
instance : One Alg := ⟨of fun k i => if k = i then 1 else 0⟩

lemma val_mul (a b : Alg) (k i : Fin 7) :
    (a * b).val k i = ∑ j, (c k j i : ℚ) * (a.val k j * b.val j i) := by
  change (of _).val k i = _
  rw [val_of]
  split
  · rfl
  · rename_i h
    have h : S k i = false := by simpa using h
    exact (Finset.sum_eq_zero fun j _ => by rw [cS _ _ _ h]; simp).symm

lemma val_one (k i : Fin 7) : (1 : Alg).val k i = if k = i then 1 else 0 := by
  change (of _).val k i = _
  rw [val_of]
  split
  · rfl
  · rename_i h
    rw [if_neg]
    rintro rfl
    exact h (S_refl _)

lemma c_left' (a : Alg) (k i : Fin 7) : (c k k i : ℚ) * a.val k i = a.val k i := by
  cases h : S k i
  · rw [val_S a h, mul_zero]
  · rw [c_left _ _ h]; simp

lemma c_right' (a : Alg) (k i : Fin 7) : (c k i i : ℚ) * a.val k i = a.val k i := by
  cases h : S k i
  · rw [val_S a h, mul_zero]
  · rw [c_right _ _ h]; simp

instance : Ring Alg :=
  { (inferInstance : AddCommGroup Alg) with
    mul := (· * ·)
    one := 1
    left_distrib := fun a b d => ext' fun k i => by
      simp only [val_mul, val_add, mul_add, Finset.sum_add_distrib]
    right_distrib := fun a b d => ext' fun k i => by
      simp only [val_mul, val_add, mul_add, add_mul, Finset.sum_add_distrib]
    zero_mul := fun a => ext' fun k i => by simp [val_mul]
    mul_zero := fun a => ext' fun k i => by simp [val_mul]
    mul_assoc := fun a b d => ext' fun l i => by
      simp only [val_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      have : (c l j i : ℚ) * c l k j = c l k i * c k j i := by exact_mod_cast c_assoc l k j i
      linear_combination (a.val l k * b.val k j * d.val j i) * this
    one_mul := fun a => ext' fun k i => by
      rw [val_mul, Finset.sum_eq_single k]
      · rw [val_one, if_pos rfl, one_mul, c_left']
      · intro j _ hj; rw [val_one, if_neg (Ne.symm hj)]; simp
      · simp
    mul_one := fun a => ext' fun k i => by
      rw [val_mul, Finset.sum_eq_single i]
      · rw [val_one, if_pos rfl, mul_one, c_right']
      · intro j _ hj; rw [val_one, if_neg hj]; simp
      · simp }

instance : Algebra ℚ Alg :=
  Algebra.ofModule
    (fun r a b => ext' fun k i => by
      simp only [val_mul, val_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)
    (fun r a b => ext' fun k i => by
      simp only [val_mul, val_smul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring)

/-- basis element -/
def bas (v w : Fin 7) : Alg := of fun k i => if k = v ∧ i = w then 1 else 0

lemma val_bas_mul (v w : Fin 7) (x : Alg) (k i : Fin 7) :
    (bas v w * x).val k i = if k = v then (c v w i : ℚ) * x.val w i else 0 := by
  rw [val_mul, Finset.sum_eq_single w]
  · rw [bas, val_of]
    by_cases hk : k = v
    · subst hk
      cases h : S k w
      · rw [cS1 _ _ _ h]; simp
      · simp
    · simp [hk]
  · intro j _ hj; rw [bas, val_of]; simp [hj]
  · simp

lemma val_mul_bas (v w : Fin 7) (x : Alg) (k i : Fin 7) :
    (x * bas v w).val k i = if i = w then (c k v w : ℚ) * x.val k v else 0 := by
  rw [val_mul, Finset.sum_eq_single v]
  · rw [bas, val_of]
    by_cases hk : i = w
    · subst hk
      cases h : S v i
      · rw [cS2 _ _ _ h]; simp
      · simp
    · simp [hk]
  · intro j _ hj; rw [bas, val_of]; simp [hj]
  · simp

lemma val_bas (v w k i : Fin 7) :
    (bas v w).val k i = if S k i = true ∧ k = v ∧ i = w then 1 else 0 := by
  rw [bas, val_of]; cases h : S k i <;> simp

/-- vertex idempotents -/
def e (i : Fin 7) : Alg := bas i i

lemma val_e (v k i : Fin 7) : (e v).val k i = if k = v ∧ i = v then 1 else 0 := by
  rw [e, val_bas]
  by_cases h : k = v ∧ i = v
  · obtain ⟨rfl, rfl⟩ := h; simp [S_refl]
  · simp [h]

lemma val_e_mul (v : Fin 7) (x : Alg) (k i : Fin 7) :
    (e v * x).val k i = if k = v then x.val v i else 0 := by
  rw [e, val_bas_mul, c_left']

lemma val_mul_e (v : Fin 7) (x : Alg) (k i : Fin 7) :
    (x * e v).val k i = if i = v then x.val k v else 0 := by
  rw [e, val_mul_bas, c_right']

lemma e_mul_e (i j : Fin 7) : e i * e j = if i = j then e i else 0 := by
  refine ext' fun k l => ?_
  rw [val_e_mul, val_e]
  by_cases h : i = j
  · subst h; simp only [if_true, val_e]; split_ifs <;> simp_all
  · simp [h]

lemma sum_e : ∑ i, e i = 1 := by
  refine ext' fun k l => ?_
  have h : ∀ s : Finset (Fin 7), (∑ i ∈ s, e i).val k l = ∑ i ∈ s, (e i).val k l := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [h, val_one]
  simp only [val_e]
  by_cases hk : k = l
  · subst hk; simp
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; rintro ⟨rfl, rfl⟩; exact hk rfl

theorem acyclic : IsAcyclicQuiverAlgebra ℚ Alg := by
  refine ⟨inferInstance, 7, e, fun i => ⟨?_, fun h => ?_⟩, fun i j hij => ?_, sum_e,
    fun i a => ⟨a.val i i, ?_⟩, fun i j hij a => ?_⟩
  · rw [IsIdempotentElem, e_mul_e, if_pos rfl]
  · have : (e i).val i i = 0 := by rw [h, val_zero]
    rw [val_e] at this; simp at this
  · rw [e_mul_e, if_neg hij]
  · refine ext' fun k l => ?_
    rw [val_mul_e, val_smul, val_e]
    simp only [val_e_mul]
    split_ifs <;> simp_all
  · refine ext' fun k l => ?_
    rw [val_mul_e, val_zero]
    simp only [val_e_mul, val_S a (S_lt i j hij)]
    simp

end Alg

end OMA.Dis


namespace OMA.Dis

open OMA.S_mo_423819

namespace Fam

/-- the underlying space of the family: coordinates
p, q, u1, u2, x1, x2, xh, s, t1, t2, y1, y2, yg, z1, z2 -/
structure M (l : ℚ) : Type where
  p : ℚ
  q : ℚ
  u1 : ℚ
  u2 : ℚ
  x1 : ℚ
  x2 : ℚ
  xh : ℚ
  s : ℚ
  t1 : ℚ
  t2 : ℚ
  y1 : ℚ
  y2 : ℚ
  yg : ℚ
  z1 : ℚ
  z2 : ℚ

variable {l : ℚ}

lemma M.ext {m m' : M l} (h_p : m.p = m'.p)
    (h_q : m.q = m'.q)
    (h_u1 : m.u1 = m'.u1)
    (h_u2 : m.u2 = m'.u2)
    (h_x1 : m.x1 = m'.x1)
    (h_x2 : m.x2 = m'.x2)
    (h_xh : m.xh = m'.xh)
    (h_s : m.s = m'.s)
    (h_t1 : m.t1 = m'.t1)
    (h_t2 : m.t2 = m'.t2)
    (h_y1 : m.y1 = m'.y1)
    (h_y2 : m.y2 = m'.y2)
    (h_yg : m.yg = m'.yg)
    (h_z1 : m.z1 = m'.z1)
    (h_z2 : m.z2 = m'.z2) : m = m' := by
  cases m; cases m'; simp_all

lemma M.ext_iff {m m' : M l} : m = m' ↔ m.p = m'.p ∧
    m.q = m'.q ∧
    m.u1 = m'.u1 ∧
    m.u2 = m'.u2 ∧
    m.x1 = m'.x1 ∧
    m.x2 = m'.x2 ∧
    m.xh = m'.xh ∧
    m.s = m'.s ∧
    m.t1 = m'.t1 ∧
    m.t2 = m'.t2 ∧
    m.y1 = m'.y1 ∧
    m.y2 = m'.y2 ∧
    m.yg = m'.yg ∧
    m.z1 = m'.z1 ∧
    m.z2 = m'.z2 :=
  ⟨fun h => by subst h; simp, fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ =>
    M.ext h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14⟩

/-- coordinates as a vector -/
def M.vec (m : M l) : Fin 15 → ℚ :=
  ![m.p, m.q, m.u1, m.u2, m.x1, m.x2, m.xh, m.s, m.t1, m.t2, m.y1, m.y2, m.yg, m.z1, m.z2]

/-- inverse of `vec` -/
def M.unvec (l : ℚ) (v : Fin 15 → ℚ) : M l :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14⟩

/-- equivalence with vectors -/
def M.equiv (l : ℚ) : M l ≃ (Fin 15 → ℚ) where
  toFun := M.vec
  invFun := M.unvec l
  left_inv m := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

instance : AddCommGroup (M l) := (M.equiv l).addCommGroup
instance : Module ℚ (M l) := (M.equiv l).module ℚ

lemma add_def (m m' : M l) : m + m' = M.unvec l (m.vec + m'.vec) := rfl
lemma zero_def : (0 : M l) = M.unvec l 0 := rfl

/-- the action -/
def smul (a : Alg) (m : M l) : M l where
  p := a.val 0 0 * m.p
  q := a.val 1 1 * m.q
  u1 := a.val 2 2 * m.u1
  u2 := a.val 2 2 * m.u2
  x1 := a.val 3 3 * m.x1 + a.val 3 2 * m.u1
  x2 := a.val 3 3 * m.x2 + a.val 3 2 * m.u2 + a.val 3 1 * m.q
  xh := a.val 3 3 * m.xh + a.val 3 1 * m.q
  s := a.val 4 4 * m.s + a.val 4 3 * (m.x2 - m.xh) + a.val 4 2 * m.u2
  t1 := a.val 4 4 * m.t1
  t2 := a.val 4 4 * m.t2 + a.val 4 0 * m.p
  y1 := a.val 5 5 * m.y1 + a.val 5 4 * (m.t1 + m.t2) + a.val 5 2 * m.u1 + a.val 5 0 * m.p
  y2 := a.val 5 5 * m.y2 + a.val 5 4 * (m.t1 + l * m.t2) + a.val 5 2 * m.u2 + a.val 5 0 * (l * m.p)
  yg := a.val 5 5 * m.yg + a.val 5 4 * m.t2 + a.val 5 0 * m.p
  z1 := a.val 6 6 * m.z1 + a.val 6 5 * m.y1 + a.val 6 4 * (m.t1 + m.t2) + a.val 6 3 * m.x1
    + a.val 6 2 * m.u1 + a.val 6 0 * m.p
  z2 := a.val 6 6 * m.z2 + a.val 6 5 * m.y2 + a.val 6 4 * (m.t1 + l * m.t2) + a.val 6 3 * m.x2
    + a.val 6 2 * m.u2 + a.val 6 1 * m.q + a.val 6 0 * (l * m.p)

lemma cval (k j i : Fin 7) : (c k j i : ℚ) = if cb k j i = true then 1 else 0 := by
  unfold c; split <;> simp

lemma mv (a b : Alg) (k i : Fin 7) : (a * b).val k i =
    ∑ j, if cb k j i = true then a.val k j * b.val j i else 0 := by
  rw [Alg.val_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cval]; split <;> simp

lemma m00 (a b : Alg) : (a * b).val 0 0 = a.val 0 0 * b.val 0 0 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m40 (a b : Alg) : (a * b).val 4 0 = a.val 4 0 * b.val 0 0 + a.val 4 4 * b.val 4 0 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m50 (a b : Alg) : (a * b).val 5 0 = a.val 5 0 * b.val 0 0 + a.val 5 4 * b.val 4 0 + a.val 5 5 * b.val 5 0 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m60 (a b : Alg) : (a * b).val 6 0 = a.val 6 0 * b.val 0 0 + a.val 6 4 * b.val 4 0 + a.val 6 5 * b.val 5 0 + a.val 6 6 * b.val 6 0 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m11 (a b : Alg) : (a * b).val 1 1 = a.val 1 1 * b.val 1 1 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m31 (a b : Alg) : (a * b).val 3 1 = a.val 3 1 * b.val 1 1 + a.val 3 3 * b.val 3 1 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m61 (a b : Alg) : (a * b).val 6 1 = a.val 6 1 * b.val 1 1 + a.val 6 3 * b.val 3 1 + a.val 6 6 * b.val 6 1 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m22 (a b : Alg) : (a * b).val 2 2 = a.val 2 2 * b.val 2 2 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m32 (a b : Alg) : (a * b).val 3 2 = a.val 3 2 * b.val 2 2 + a.val 3 3 * b.val 3 2 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m42 (a b : Alg) : (a * b).val 4 2 = a.val 4 2 * b.val 2 2 + a.val 4 3 * b.val 3 2 + a.val 4 4 * b.val 4 2 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m52 (a b : Alg) : (a * b).val 5 2 = a.val 5 2 * b.val 2 2 + a.val 5 5 * b.val 5 2 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m62 (a b : Alg) : (a * b).val 6 2 = a.val 6 2 * b.val 2 2 + a.val 6 3 * b.val 3 2 + a.val 6 5 * b.val 5 2 + a.val 6 6 * b.val 6 2 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m33 (a b : Alg) : (a * b).val 3 3 = a.val 3 3 * b.val 3 3 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m43 (a b : Alg) : (a * b).val 4 3 = a.val 4 3 * b.val 3 3 + a.val 4 4 * b.val 4 3 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m53 (a b : Alg) : (a * b).val 5 3 = a.val 5 3 * b.val 3 3 + a.val 5 4 * b.val 4 3 + a.val 5 5 * b.val 5 3 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m63 (a b : Alg) : (a * b).val 6 3 = a.val 6 3 * b.val 3 3 + a.val 6 6 * b.val 6 3 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m44 (a b : Alg) : (a * b).val 4 4 = a.val 4 4 * b.val 4 4 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m54 (a b : Alg) : (a * b).val 5 4 = a.val 5 4 * b.val 4 4 + a.val 5 5 * b.val 5 4 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m64 (a b : Alg) : (a * b).val 6 4 = a.val 6 4 * b.val 4 4 + a.val 6 5 * b.val 5 4 + a.val 6 6 * b.val 6 4 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m55 (a b : Alg) : (a * b).val 5 5 = a.val 5 5 * b.val 5 5 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m65 (a b : Alg) : (a * b).val 6 5 = a.val 6 5 * b.val 5 5 + a.val 6 6 * b.val 6 5 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]
lemma m66 (a b : Alg) : (a * b).val 6 6 = a.val 6 6 * b.val 6 6 := by
  rw [mv, Fin.sum_univ_seven]; simp [cb, S]

instance : SMul Alg (M l) := ⟨smul⟩
@[simp] lemma add_p (m m' : M l) : (m + m').p = m.p + m'.p := rfl
@[simp] lemma zero_p : (0 : M l).p = 0 := rfl
@[simp] lemma qsmul_p (r : ℚ) (m : M l) : (r • m).p = r * m.p := rfl
@[simp] lemma add_q (m m' : M l) : (m + m').q = m.q + m'.q := rfl
@[simp] lemma zero_q : (0 : M l).q = 0 := rfl
@[simp] lemma qsmul_q (r : ℚ) (m : M l) : (r • m).q = r * m.q := rfl
@[simp] lemma add_u1 (m m' : M l) : (m + m').u1 = m.u1 + m'.u1 := rfl
@[simp] lemma zero_u1 : (0 : M l).u1 = 0 := rfl
@[simp] lemma qsmul_u1 (r : ℚ) (m : M l) : (r • m).u1 = r * m.u1 := rfl
@[simp] lemma add_u2 (m m' : M l) : (m + m').u2 = m.u2 + m'.u2 := rfl
@[simp] lemma zero_u2 : (0 : M l).u2 = 0 := rfl
@[simp] lemma qsmul_u2 (r : ℚ) (m : M l) : (r • m).u2 = r * m.u2 := rfl
@[simp] lemma add_x1 (m m' : M l) : (m + m').x1 = m.x1 + m'.x1 := rfl
@[simp] lemma zero_x1 : (0 : M l).x1 = 0 := rfl
@[simp] lemma qsmul_x1 (r : ℚ) (m : M l) : (r • m).x1 = r * m.x1 := rfl
@[simp] lemma add_x2 (m m' : M l) : (m + m').x2 = m.x2 + m'.x2 := rfl
@[simp] lemma zero_x2 : (0 : M l).x2 = 0 := rfl
@[simp] lemma qsmul_x2 (r : ℚ) (m : M l) : (r • m).x2 = r * m.x2 := rfl
@[simp] lemma add_xh (m m' : M l) : (m + m').xh = m.xh + m'.xh := rfl
@[simp] lemma zero_xh : (0 : M l).xh = 0 := rfl
@[simp] lemma qsmul_xh (r : ℚ) (m : M l) : (r • m).xh = r * m.xh := rfl
@[simp] lemma add_s (m m' : M l) : (m + m').s = m.s + m'.s := rfl
@[simp] lemma zero_s : (0 : M l).s = 0 := rfl
@[simp] lemma qsmul_s (r : ℚ) (m : M l) : (r • m).s = r * m.s := rfl
@[simp] lemma add_t1 (m m' : M l) : (m + m').t1 = m.t1 + m'.t1 := rfl
@[simp] lemma zero_t1 : (0 : M l).t1 = 0 := rfl
@[simp] lemma qsmul_t1 (r : ℚ) (m : M l) : (r • m).t1 = r * m.t1 := rfl
@[simp] lemma add_t2 (m m' : M l) : (m + m').t2 = m.t2 + m'.t2 := rfl
@[simp] lemma zero_t2 : (0 : M l).t2 = 0 := rfl
@[simp] lemma qsmul_t2 (r : ℚ) (m : M l) : (r • m).t2 = r * m.t2 := rfl
@[simp] lemma add_y1 (m m' : M l) : (m + m').y1 = m.y1 + m'.y1 := rfl
@[simp] lemma zero_y1 : (0 : M l).y1 = 0 := rfl
@[simp] lemma qsmul_y1 (r : ℚ) (m : M l) : (r • m).y1 = r * m.y1 := rfl
@[simp] lemma add_y2 (m m' : M l) : (m + m').y2 = m.y2 + m'.y2 := rfl
@[simp] lemma zero_y2 : (0 : M l).y2 = 0 := rfl
@[simp] lemma qsmul_y2 (r : ℚ) (m : M l) : (r • m).y2 = r * m.y2 := rfl
@[simp] lemma add_yg (m m' : M l) : (m + m').yg = m.yg + m'.yg := rfl
@[simp] lemma zero_yg : (0 : M l).yg = 0 := rfl
@[simp] lemma qsmul_yg (r : ℚ) (m : M l) : (r • m).yg = r * m.yg := rfl
@[simp] lemma add_z1 (m m' : M l) : (m + m').z1 = m.z1 + m'.z1 := rfl
@[simp] lemma zero_z1 : (0 : M l).z1 = 0 := rfl
@[simp] lemma qsmul_z1 (r : ℚ) (m : M l) : (r • m).z1 = r * m.z1 := rfl
@[simp] lemma add_z2 (m m' : M l) : (m + m').z2 = m.z2 + m'.z2 := rfl
@[simp] lemma zero_z2 : (0 : M l).z2 = 0 := rfl
@[simp] lemma qsmul_z2 (r : ℚ) (m : M l) : (r • m).z2 = r * m.z2 := rfl
lemma smul_p (a : Alg) (m : M l) : (a • m).p = a.val 0 0 * m.p := rfl
lemma smul_q (a : Alg) (m : M l) : (a • m).q = a.val 1 1 * m.q := rfl
lemma smul_u1 (a : Alg) (m : M l) : (a • m).u1 = a.val 2 2 * m.u1 := rfl
lemma smul_u2 (a : Alg) (m : M l) : (a • m).u2 = a.val 2 2 * m.u2 := rfl
lemma smul_x1 (a : Alg) (m : M l) : (a • m).x1 = a.val 3 3 * m.x1 + a.val 3 2 * m.u1 := rfl
lemma smul_x2 (a : Alg) (m : M l) : (a • m).x2 = a.val 3 3 * m.x2 + a.val 3 2 * m.u2 + a.val 3 1 * m.q := rfl
lemma smul_xh (a : Alg) (m : M l) : (a • m).xh = a.val 3 3 * m.xh + a.val 3 1 * m.q := rfl
lemma smul_s (a : Alg) (m : M l) : (a • m).s = a.val 4 4 * m.s + a.val 4 3 * (m.x2 - m.xh) + a.val 4 2 * m.u2 := rfl
lemma smul_t1 (a : Alg) (m : M l) : (a • m).t1 = a.val 4 4 * m.t1 := rfl
lemma smul_t2 (a : Alg) (m : M l) : (a • m).t2 = a.val 4 4 * m.t2 + a.val 4 0 * m.p := rfl
lemma smul_y1 (a : Alg) (m : M l) : (a • m).y1 = a.val 5 5 * m.y1 + a.val 5 4 * (m.t1 + m.t2) + a.val 5 2 * m.u1 + a.val 5 0 * m.p := rfl
lemma smul_y2 (a : Alg) (m : M l) : (a • m).y2 = a.val 5 5 * m.y2 + a.val 5 4 * (m.t1 + l * m.t2) + a.val 5 2 * m.u2 + a.val 5 0 * (l * m.p) := rfl
lemma smul_yg (a : Alg) (m : M l) : (a • m).yg = a.val 5 5 * m.yg + a.val 5 4 * m.t2 + a.val 5 0 * m.p := rfl
lemma smul_z1 (a : Alg) (m : M l) : (a • m).z1 = a.val 6 6 * m.z1 + a.val 6 5 * m.y1 + a.val 6 4 * (m.t1 + m.t2) + a.val 6 3 * m.x1 + a.val 6 2 * m.u1 + a.val 6 0 * m.p := rfl
lemma smul_z2 (a : Alg) (m : M l) : (a • m).z2 = a.val 6 6 * m.z2 + a.val 6 5 * m.y2 + a.val 6 4 * (m.t1 + l * m.t2) + a.val 6 3 * m.x2 + a.val 6 2 * m.u2 + a.val 6 1 * m.q + a.val 6 0 * (l * m.p) := rfl

instance : Module Alg (M l) where
  one_smul m := by apply M.ext <;> simp [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, Alg.val_one]
  mul_smul a b m := by
    apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, m00, m40, m50, m60, m11, m31, m61, m22, m32, m42, m52, m62, m33, m43, m53, m63, m44, m54, m64, m55, m65, m66] <;> ring
  smul_zero a := by apply M.ext <;> simp [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2]
  smul_add a m m' := by apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, add_p, add_q, add_u1, add_u2, add_x1, add_x2, add_xh, add_s, add_t1, add_t2, add_y1, add_y2, add_yg, add_z1, add_z2] <;> ring
  add_smul a b m := by apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, add_p, add_q, add_u1, add_u2, add_x1, add_x2, add_xh, add_s, add_t1, add_t2, add_y1, add_y2, add_yg, add_z1, add_z2, Alg.val_add] <;> ring
  zero_smul m := by apply M.ext <;> simp [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2]

instance : IsScalarTower ℚ Alg (M l) :=
  ⟨fun r a m => by apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, qsmul_p, qsmul_q, qsmul_u1, qsmul_u2, qsmul_x1, qsmul_x2, qsmul_xh, qsmul_s, qsmul_t1, qsmul_t2, qsmul_y1, qsmul_y2, qsmul_yg, qsmul_z1, qsmul_z2, Alg.val_smul] <;> ring⟩

instance : Module.Finite ℚ (M l) :=
  Module.Finite.equiv ((M.equiv l).linearEquiv ℚ).symm

instance : Module.Finite Alg (M l) := Module.Finite.of_restrictScalars_finite ℚ Alg (M l)

/-- generators -/
def P (l : ℚ) : M l := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def Q (l : ℚ) : M l := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def U1 (l : ℚ) : M l := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def U2 (l : ℚ) : M l := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def T1 (l : ℚ) : M l := ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩

lemma bv {v w k i : Fin 7} : (Alg.bas v w).val k i = if S k i = true ∧ k = v ∧ i = w then 1 else 0 :=
  Alg.val_bas v w k i

lemma b00 (m : M l) : Alg.bas 0 0 • m = ⟨m.p, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b40 (m : M l) : Alg.bas 4 0 • m = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, m.p, 0, 0, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b50 (m : M l) : Alg.bas 5 0 • m = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m.p, (l * m.p), m.p, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b60 (m : M l) : Alg.bas 6 0 • m = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m.p, (l * m.p)⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b11 (m : M l) : Alg.bas 1 1 • m = ⟨0, m.q, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b31 (m : M l) : Alg.bas 3 1 • m = ⟨0, 0, 0, 0, 0, m.q, m.q, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b61 (m : M l) : Alg.bas 6 1 • m = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m.q⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b22 (m : M l) : Alg.bas 2 2 • m = ⟨0, 0, m.u1, m.u2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b32 (m : M l) : Alg.bas 3 2 • m = ⟨0, 0, 0, 0, m.u1, m.u2, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b42 (m : M l) : Alg.bas 4 2 • m = ⟨0, 0, 0, 0, 0, 0, 0, m.u2, 0, 0, 0, 0, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b52 (m : M l) : Alg.bas 5 2 • m = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m.u1, m.u2, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b62 (m : M l) : Alg.bas 6 2 • m = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, m.u1, m.u2⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b44 (m : M l) : Alg.bas 4 4 • m = ⟨0, 0, 0, 0, 0, 0, 0, m.s, m.t1, m.t2, 0, 0, 0, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]
lemma b54 (m : M l) : Alg.bas 5 4 • m = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (m.t1 + m.t2), (m.t1 + l * m.t2), m.t2, 0, 0⟩ := by
  apply M.ext <;> simp only [smul_p, smul_q, smul_u1, smul_u2, smul_x1, smul_x2, smul_xh, smul_s, smul_t1, smul_t2, smul_y1, smul_y2, smul_yg, smul_z1, smul_z2, bv] <;> simp [S]

lemma decomp (m : M l) : m =
    (m.p • Alg.bas 0 0 + m.t2 • Alg.bas 4 0 + m.yg • Alg.bas 5 0) • P l
    + (m.q • Alg.bas 1 1 + m.xh • Alg.bas 3 1) • Q l
    + (m.u1 • Alg.bas 2 2 + m.x1 • Alg.bas 3 2 + (m.y1 - m.yg) • Alg.bas 5 2
        + m.z1 • Alg.bas 6 2) • U1 l
    + (m.u2 • Alg.bas 2 2 + (m.x2 - m.xh) • Alg.bas 3 2 + (m.y2 - l * m.yg) • Alg.bas 5 2
        + m.z2 • Alg.bas 6 2 + m.s • Alg.bas 4 2) • U2 l
    + (m.t1 • Alg.bas 4 4) • T1 l := by
  simp only [add_smul, smul_assoc, b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, P, Q, U1, U2, T1]
  apply M.ext <;> simp
  ring

lemma hom_zero {N : Type} [AddCommGroup N] [Module Alg N] (φ : M l →ₗ[Alg] N) (h1 : φ (P l) = 0)
    (h2 : φ (Q l) = 0) (h3 : φ (U1 l) = 0) (h4 : φ (U2 l) = 0) (h5 : φ (T1 l) = 0) : φ = 0 := by
  ext m
  rw [decomp m]
  simp only [map_add, map_smul, h1, h2, h3, h4, h5, smul_zero, add_zero, LinearMap.zero_apply]

/-- the shape of a homomorphism -/
lemma hom_shape {m : ℚ} (φ : M l →ₗ[Alg] M m) : ∃ α ε : ℚ, α * m = α * l ∧ φ (P l) = α • P m ∧
    φ (Q l) = α • Q m ∧ φ (U1 l) = α • U1 m ∧ φ (U2 l) = α • U2 m ∧
    φ (T1 l) = α • T1 m + ε • Alg.bas 4 2 • U2 m := by
  have eP : Alg.bas 0 0 • P l = P l := by apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, P]
  have eQ : Alg.bas 1 1 • Q l = Q l := by apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, Q]
  have e1 : Alg.bas 2 2 • U1 l = U1 l := by apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, U1]
  have e2 : Alg.bas 2 2 • U2 l = U2 l := by apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, U2]
  have eT : Alg.bas 4 4 • T1 l = T1 l := by apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, T1]
  have r1 : Alg.bas 4 2 • U1 l = 0 := by apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, U1]
  have r2 : Alg.bas 6 1 • Q l = Alg.bas 6 2 • U2 l := by
    apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, U2, Q]
  have r3 : Alg.bas 5 4 • T1 l = Alg.bas 5 2 • U1 l + Alg.bas 5 2 • U2 l := by
    apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, U2, U1, T1]
  have r4 : Alg.bas 6 0 • P l = Alg.bas 6 2 • U1 l + (l • Alg.bas 6 2) • U2 l := by
    apply M.ext <;> simp [b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54, U2, U1, P]
  replace eP := congrArg φ eP
  replace eQ := congrArg φ eQ
  replace e1 := congrArg φ e1
  replace e2 := congrArg φ e2
  replace eT := congrArg φ eT
  replace r1 := congrArg φ r1
  replace r2 := congrArg φ r2
  replace r3 := congrArg φ r3
  replace r4 := congrArg φ r4
  simp only [map_smul, map_add, map_zero] at eP eQ e1 e2 eT r1 r2 r3 r4
  generalize φ (P l) = vP at *
  generalize φ (Q l) = vQ at *
  generalize φ (U1 l) = v1 at *
  generalize φ (U2 l) = v2 at *
  generalize φ (T1 l) = vT at *
  simp [M.ext_iff, b00, b40, b50, b60, b11, b31, b61, b22, b32, b42, b52, b62, b44, b54] at eP eQ e1 e2 eT r1 r2 r3 r4
  obtain ⟨r2a, r2b⟩ := r2
  obtain ⟨r3a, r3b, r3c⟩ := r3
  obtain ⟨r4a, r4b⟩ := r4
  rw [← r2a] at r3a r4a
  rw [r3c] at r3a r3b
  rw [r1] at r3b r4b
  have h1 : vT.t1 = v2.u2 := by linarith
  have h2 : v1.u1 = v2.u2 := by linarith
  have h3 : vP.p = v2.u2 := by linarith
  rw [h3] at r4b
  refine ⟨v2.u2, vT.s, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · apply M.ext <;> simp [P, ← eP, h3]
  · apply M.ext <;> simp [Q, ← eQ, r2b]
  · apply M.ext <;> simp [U1, ← e1, r1, h2]
  · apply M.ext <;> simp [U2, ← e2, ← r2a]
  · apply M.ext <;> simp [T1, U2, b42, ← eT, r3c, h1]

lemma idem_zero (φ : M l →ₗ[Alg] M l) (hφ : ∀ x, φ (φ x) = φ x) (h : φ (P l) = 0) : φ = 0 := by
  obtain ⟨α, ε, -, h1, h2, h3, h4, h5⟩ := hom_shape φ
  have hα : α = 0 := by
    rw [h] at h1
    have := congrArg M.p h1
    simpa [P] using this.symm
  subst hα
  simp only [zero_smul] at h1 h2 h3 h4 h5
  refine hom_zero φ h1 h2 h3 h4 ?_
  rw [← hφ, h5]
  have : (0 : M l) + ε • Alg.bas 4 2 • U2 l = (ε • Alg.bas 4 2) • U2 l := by
    rw [zero_add, smul_assoc]
  rw [this, map_smul, h4, smul_zero]

theorem indec (l : ℚ) : IsIndecomposable Alg (M l) := by
  constructor
  · refine ⟨P l, 0, fun h => ?_⟩
    have := congrArg M.p h
    simp [P] at this
  · intro N₁ N₂ hc
    have aux : ∀ N₁ N₂ : Submodule Alg (M l), IsCompl N₁ N₂ →
        ∃ e : M l →ₗ[Alg] M l, (∀ x ∈ N₁, e x = x) ∧ (∀ x ∈ N₂, e x = 0) ∧ ∀ x, e x ∈ N₁ := by
      intro N₁ N₂ hc
      refine ⟨N₁.subtype.comp (N₁.projectionOnto N₂ hc), fun x hx => ?_, fun x hx => ?_,
        fun x => Submodule.coe_mem _⟩
      · exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hc ⟨x, hx⟩)
      · exact congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hc ⟨x, hx⟩)
    obtain ⟨e, he1, he2, he3⟩ := aux N₁ N₂ hc
    have hi : ∀ x, e (e x) = e x := fun x => he1 _ (he3 x)
    obtain ⟨α, ε, -, h1, -⟩ := hom_shape e
    have hα : α * α = α := by
      have h2 := hi (P l)
      rw [h1] at h2
      have h3 : e (α • P l) = α • e (P l) := (e.restrictScalars ℚ).map_smul α (P l)
      rw [h3, h1] at h2
      have := congrArg M.p h2
      simpa [P] using this
    rcases mul_eq_zero.1 (show α * (α - 1) = 0 by linarith) with h | h
    · left
      have h0 := idem_zero e hi (by rw [h1, h, zero_smul])
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot, ← he1 x hx, h0]; rfl
    · right
      have h0 := idem_zero (LinearMap.id - e) (fun x => by simp [hi]) (by
        have : α = 1 := by linarith
        simp [h1, this])
      rw [eq_bot_iff]
      intro x hx
      have := LinearMap.congr_fun h0 x
      simp only [LinearMap.sub_apply, LinearMap.id_apply, he2 x hx, sub_zero,
        LinearMap.zero_apply] at this
      exact this

theorem iso_eq {l m : ℚ} (f : M l ≃ₗ[Alg] M m) : l = m := by
  obtain ⟨α, ε, h, h1, -⟩ := hom_shape f.toLinearMap
  by_cases hα : α = 0
  · exfalso
    rw [hα, zero_smul] at h1
    have h2 : f (P l) = f 0 := by rw [map_zero]; exact h1
    have := congrArg M.p (f.injective h2)
    simp [P] at this
  · exact (mul_left_cancel₀ hα h).symm

theorem not_repFinite : ¬ RepFinite Alg := by
  rintro ⟨n, X, hX⟩
  choose i hi using fun l : ℚ => hX (ModuleCat.of Alg (M l)) (inferInstanceAs (Module.Finite Alg (M l)))
    (indec l)
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite i
  obtain ⟨f⟩ := hi a
  obtain ⟨g⟩ := hi b
  rw [← h] at g
  exact hab (iso_eq (f.trans g.symm))

end Fam

end OMA.Dis


namespace OMA.Dis

open OMA.S_mo_423819

section Quot

variable {A : Type} [Ring A] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- relations of the cokernel -/
def W (b : n → A) (F : Matrix m n A) : Submodule A (n → A) :=
  Submodule.span A (Set.range (fun j => F j) ∪ Set.range (fun i => Pi.single i (1 - b i)))

lemma W_rel {b : n → A} {F : Matrix m n A} (hb : ∀ i, b i * b i = b i)
    (hF : ∀ j i, F j i * b i = F j i) {r : n → A} (hr : r ∈ W b F) :
    ∃ s : m → A, ∀ i, r i * b i = ∑ j, s j * F j i := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨Pi.single j 1, fun i => ?_⟩
      rw [Finset.sum_eq_single j]
      · simp [hF]
      · intro k _ hk; simp [hk]
      · simp
    · refine ⟨0, fun k => ?_⟩
      by_cases hk : k = i
      · subst hk; simp [sub_mul, hb]
      · simp [hk]
  | zero => exact ⟨0, fun i => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, fun i => by simp [add_mul, hs, ht, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨s, hs⟩ := hx
    exact ⟨a • s, fun i => by simp [mul_assoc, hs, Finset.mul_sum]⟩

lemma W_of_rel {b : n → A} {F : Matrix m n A} {r : n → A} {s : m → A}
    (h : ∀ i, r i * b i = ∑ j, s j * F j i) : r ∈ W b F := by
  have h1 : r = ∑ j, s j • F j + ∑ i, r i • (Pi.single i (1 - b i) : n → A) := by
    funext k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h k, Finset.sum_eq_single k]
    · simp [mul_sub]
    · intro i _ hi; simp [Pi.single_eq_of_ne' hi]
    · simp
  rw [h1]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

lemma mk_eq_sum (b : n → A) (F : Matrix m n A) (r : n → A) :
    (Submodule.Quotient.mk r : (n → A) ⧸ W b F) =
      ∑ i, r i • Submodule.Quotient.mk (Pi.single i 1) := by
  have : r = ∑ i, r i • (Pi.single i 1 : n → A) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne' hi]
    · simp
  conv_lhs => rw [this]
  change (W b F).mkQ _ = _
  rw [map_sum]
  simp only [map_smul]; rfl

end Quot

/-- presentation data -/
structure Dat where
  n : ℕ
  m : ℕ
  I : Fin n → Fin 7
  J : Fin m → Fin 7
  ph : Fin m → Fin n → ℤ

namespace Dat

open Alg

/-- the matrix over the algebra -/
def F (d : Dat) : Matrix (Fin d.m) (Fin d.n) Alg := fun j i => (d.ph j i : ℚ) • bas (d.J j) (d.I i)
/-- idempotents of the generators -/
def b (d : Dat) : Fin d.n → Alg := fun i => e (d.I i)
/-- idempotents of the relations -/
def p (d : Dat) : Fin d.m → Alg := fun j => e (d.J j)

/-- the module -/
def Mo (d : Dat) : Type := (Fin d.n → Alg) ⧸ W d.b d.F

instance (d : Dat) : AddCommGroup d.Mo := inferInstanceAs (AddCommGroup ((Fin d.n → Alg) ⧸ W d.b d.F))
instance (d : Dat) : Module Alg d.Mo := inferInstanceAs (Module Alg ((Fin d.n → Alg) ⧸ W d.b d.F))
instance (d : Dat) : Module ℚ d.Mo := inferInstanceAs (Module ℚ ((Fin d.n → Alg) ⧸ W d.b d.F))
instance (d : Dat) : IsScalarTower ℚ Alg d.Mo :=
  inferInstanceAs (IsScalarTower ℚ Alg ((Fin d.n → Alg) ⧸ W d.b d.F))
instance (d : Dat) : Module.Finite Alg d.Mo :=
  inferInstanceAs (Module.Finite Alg ((Fin d.n → Alg) ⧸ W d.b d.F))

/-- the class of a vector -/
def cl (d : Dat) : (Fin d.n → Alg) →ₗ[Alg] d.Mo := (W d.b d.F).mkQ

lemma cl_surj (d : Dat) : Function.Surjective d.cl := Submodule.mkQ_surjective _

/-- generators -/
def nu (d : Dat) (i : Fin d.n) : d.Mo := d.cl (Pi.single i 1)

lemma cl_eq (d : Dat) (r : Fin d.n → Alg) : d.cl r = ∑ i, r i • d.nu i := mk_eq_sum _ _ r

lemma ee (i : Fin 7) : e i * e i = e i := by rw [e_mul_e, if_pos rfl]

lemma bas_mul_e (k i : Fin 7) : bas k i * e i = bas k i := by
  refine ext' fun a b => ?_
  rw [val_mul_e, val_bas, val_bas]
  by_cases h : b = i
  · subst h; simp
  · simp [h]

lemma e_mul_bas (k i : Fin 7) : e k * bas k i = bas k i := by
  refine ext' fun a b => ?_
  rw [val_e_mul, val_bas, val_bas]
  by_cases h : a = k
  · subst h; simp
  · simp [h]

lemma Fb (d : Dat) (j i) : d.F j i * d.b i = d.F j i := by
  simp only [F, b, smul_mul_assoc, bas_mul_e]

lemma pF (d : Dat) (j i) : d.p j * d.F j i = d.F j i := by
  simp only [F, p, mul_smul_comm, e_mul_bas]

lemma cl_zero (d : Dat) {r : Fin d.n → Alg} (h : d.cl r = 0) :
    ∃ s : Fin d.m → Alg, ∀ i, r i * d.b i = ∑ j, s j * d.F j i :=
  W_rel (fun i => ee _) d.Fb ((Submodule.Quotient.mk_eq_zero _).1 h)

lemma cl_zero' (d : Dat) {r : Fin d.n → Alg} {s : Fin d.m → Alg}
    (h : ∀ i, r i * d.b i = ∑ j, s j * d.F j i) : d.cl r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (W_of_rel h)

lemma b_nu (d : Dat) (i : Fin d.n) : d.b i • d.nu i = d.nu i := by
  rw [nu, ← map_smul, ← sub_eq_zero, ← map_sub]
  refine d.cl_zero' (s := 0) fun k => ?_
  by_cases hk : k = i
  · subst hk; simp [sub_mul, b, ee]
  · simp [hk]

lemma F_nu (d : Dat) : act d.F d.nu = 0 := by
  funext j
  simp only [act, Pi.zero_apply]
  rw [← d.cl_eq (d.F j)]
  refine d.cl_zero' (s := Pi.single j 1) fun i => ?_
  rw [Fb, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp

lemma val_sum {ι : Type} (s : Finset ι) (f : ι → Alg) (k i : Fin 7) :
    (∑ x ∈ s, f x).val k i = ∑ x ∈ s, (f x).val k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma val_mul_F (d : Dat) (s : Alg) (j i) (k l : Fin 7) : (s * d.F j i).val k l =
    if l = d.I i then (d.ph j i : ℚ) * (c k (d.J j) (d.I i) * s.val k (d.J j)) else 0 := by
  rw [F, mul_smul_comm, val_smul, val_mul_bas]
  split <;> simp

lemma val_F_mul (d : Dat) (s : Alg) (j i) (k l : Fin 7) : (d.F j i * s).val k l =
    if k = d.J j then (d.ph j i : ℚ) * (c (d.J j) (d.I i) l * s.val (d.I i) l) else 0 := by
  rw [F, smul_mul_assoc, val_smul, val_bas_mul]
  split <;> simp

/-- functional on the free module -/
def pre (d d' : Dat) (g : Fin d'.m → Fin d.n → ℤ) (j' : Fin d'.m) : (Fin d.n → Alg) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, (g j' i : ℚ) * (x i).val (d'.J j') (d.I i)
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, val_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma pre_cl (d d' : Dat) (g : Fin d'.m → Fin d.n → ℤ)
    (h1 : ∀ j' j, ∑ i, g j' i * d.ph j i * c (d'.J j') (d.J j) (d.I i) = 0) (j' : Fin d'.m)
    (x : Fin d.n → Alg) (hx : d.cl x = 0) : pre d d' g j' x = 0 := by
  obtain ⟨s, hs⟩ := d.cl_zero hx
  have h2 : ∀ i, (x i).val (d'.J j') (d.I i) =
      ∑ j, (d.ph j i : ℚ) * (c (d'.J j') (d.J j) (d.I i) * (s j).val (d'.J j') (d.J j)) := fun i => by
    have := congrArg (fun a => Alg.val a (d'.J j') (d.I i)) (hs i)
    simp only [b, val_mul_e, if_true, val_sum, val_mul_F] at this
    exact this
  change ∑ i, (g j' i : ℚ) * (x i).val (d'.J j') (d.I i) = 0
  simp only [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h3 : (∑ i, (g j' i : ℚ) * d.ph j i * c (d'.J j') (d.J j) (d.I i)) = 0 := by
    exact_mod_cast h1 j' j
  calc _ = (∑ i, (g j' i : ℚ) * d.ph j i * c (d'.J j') (d.J j) (d.I i))
        * (s j).val (d'.J j') (d.J j) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h3, zero_mul]

/-- functional on the module -/
def xi (d d' : Dat) (g : Fin d'.m → Fin d.n → ℤ)
    (h1 : ∀ j' j, ∑ i, g j' i * d.ph j i * c (d'.J j') (d.J j) (d.I i) = 0) (j' : Fin d'.m) :
    d.Mo →ₗ[ℚ] ℚ where
  toFun := QuotientAddGroup.lift (W d.b d.F).toAddSubgroup (pre d d' g j').toAddMonoidHom
    (fun x hx => pre_cl d d' g h1 j' x ((Submodule.Quotient.mk_eq_zero _).2 hx))
  map_add' x y := map_add _ x y
  map_smul' r x := by
    obtain ⟨x, rfl⟩ := d.cl_surj x
    exact (pre d d' g j').map_smul r x

lemma xi_cl (d d' : Dat) (g : Fin d'.m → Fin d.n → ℤ) (h1) (j' : Fin d'.m) (x : Fin d.n → Alg) :
    xi d d' g h1 j' (d.cl x) = ∑ i, (g j' i : ℚ) * (x i).val (d'.J j') (d.I i) := rfl

end Dat

end OMA.Dis


namespace OMA.Dis

open OMA.S_mo_423819

namespace Dat

open Alg

/-- certificate for one step -/
structure Cert (d d' : Dat) where
  g : Fin d'.m → Fin d.n → ℤ
  h0 : Fin 7 → Fin d.m → Fin d.n → ℤ
  h1 : Fin 7 → Fin d.n → Fin d'.m → ℤ
  h2 : Fin 7 → Fin d'.m → Fin d'.n → ℤ
  Z : Fin d'.n → Fin d'.m → ℤ

variable {d d' : Dat}

/-- validity of a certificate -/
structure Cert.Ok (t : Cert d d') : Prop where
  c1 : ∀ j' j, ∑ i, t.g j' i * d.ph j i * c (d'.J j') (d.J j) (d.I i) = 0
  c2 : ∀ i' i, ∑ j', d'.ph j' i' * t.g j' i * c (d'.J j') (d'.I i') (d.I i) = 0
  c3 : ∀ v i k, S v (d.I i) = true → S v (d.I k) = true →
    ∑ j, (d.ph j i * c v (d.J j) (d.I i)) * t.h0 v j k +
      ∑ j', t.h1 v i j' * (t.g j' k * c (d'.J j') v (d.I k)) = if i = k then 1 else 0
  c4 : ∀ v j' k', S (d'.J j') v = true → S (d'.J k') v = true →
    ∑ i, (t.g j' i * c (d'.J j') v (d.I i)) * t.h1 v i k' +
      ∑ i', t.h2 v j' i' * (d'.ph k' i' * c (d'.J k') (d'.I i') v) = if j' = k' then 1 else 0
  c5 : ∀ i i0, S (d'.I i) (d'.I i0) = true →
    ∑ j, t.Z i0 j * d'.ph j i * c (d'.J j) (d'.I i) (d'.I i0) = if i = i0 then 1 else 0

lemma ha_val {η : Alg →ₗ[ℚ] ℚ} {k : Fin 7} (hp : ∀ a, η (e k * a) = η a) (a : Alg) :
    η a = ∑ v, a.val k v * η (bas k v) := by
  rw [← hp a]
  have : e k * a = ∑ v, a.val k v • bas k v := by
    refine ext' fun x y => ?_
    rw [val_e_mul, val_sum]
    simp only [val_smul, val_bas]
    by_cases hx : x = k
    · subst hx
      rw [if_pos rfl, Finset.sum_eq_single y]
      · cases h : S x y
        · simp [val_S a h]
        · simp
      · intro v _ hv; simp [Ne.symm hv]
      · simp
    · simp [hx]
  rw [this, map_sum]
  simp only [map_smul, smul_eq_mul]

lemma bas_zero {k v : Fin 7} (h : S k v = false) : bas k v = 0 := by
  refine ext' fun x y => ?_
  rw [val_bas, val_zero, if_neg]
  rintro ⟨h1, rfl, rfl⟩
  rw [h] at h1; exact absurd h1 (by decide)

lemma bas_mul_bas (k j i : Fin 7) : bas k j * bas j i = (c k j i : ℚ) • bas k i := by
  refine ext' fun x y => ?_
  rw [val_bas_mul, val_smul, val_bas, val_bas]
  by_cases hx : x = k
  · subst hx
    by_cases hy : y = i
    · subst hy
      cases h1 : S j y
      · rw [cS2 _ _ _ h1]; simp
      · cases h2 : S x y
        · rw [cS _ _ _ h2]; simp
        · simp
    · simp [hy]
  · simp [hx]

theorem Cert.Ok.arData {t : Cert d d'} (h : t.Ok) :
    ARData ℚ d'.p d'.b d'.F (xi d d' t.g h.c1) d'.nu where
  pp := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext j; exact ee _
  bb := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext j; exact ee _
  pF := by
    ext j i; rw [Matrix.diagonal_mul, pF]
  Fb := by
    ext j i; rw [Matrix.mul_diagonal, Fb]
  bν := b_nu d'
  Fν := F_nu d'
  gen x := by
    obtain ⟨r, rfl⟩ := d'.cl_surj x
    exact ⟨r, d'.cl_eq r⟩
  rel r hr := d'.cl_zero (by rw [cl_eq, hr])
  pξ j x := by
    obtain ⟨r, rfl⟩ := d.cl_surj x
    rw [← map_smul, xi_cl, xi_cl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, p, val_e_mul, if_pos rfl]
  Fξ i' x := by
    obtain ⟨r, rfl⟩ := d.cl_surj x
    simp only [cact, ← map_smul, xi_cl, Pi.smul_apply, smul_eq_mul, val_F_mul, if_true,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h3 : (∑ j', (d'.ph j' i' : ℚ) * t.g j' i * c (d'.J j') (d'.I i') (d.I i)) = 0 := by
      exact_mod_cast h.c2 i' i
    calc _ = (∑ j', (d'.ph j' i' : ℚ) * t.g j' i * c (d'.J j') (d'.I i') (d.I i))
          * (r i).val (d'.I i') (d.I i) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h3, zero_mul]
  inj x hx := by
    obtain ⟨r, rfl⟩ := d.cl_surj x
    have h1 : ∀ v j', ∑ k, (t.g j' k : ℚ) * (c (d'.J j') v (d.I k) * (r k).val v (d.I k)) = 0 := by
      intro v j'
      have := hx j' (bas (d'.J j') v)
      rw [← map_smul, xi_cl] at this
      simpa only [Pi.smul_apply, smul_eq_mul, val_bas_mul, if_true] using this
    let s : Fin d.m → Alg := fun j => Alg.of fun v w =>
      if w = d.J j then ∑ k, (t.h0 v j k : ℚ) * (r k).val v (d.I k) else 0
    refine d.cl_zero' (s := s) fun i => ext' fun v w => ?_
    rw [val_sum]
    simp only [b, val_mul_e, val_mul_F]
    by_cases hw : w = d.I i
    · subst hw
      simp only [if_true]
      cases hS : S v (d.I i)
      · rw [val_S _ hS]
        exact (Finset.sum_eq_zero fun j _ => by rw [cS _ _ _ hS]; simp).symm
      · have h2 : ∀ j, (c v (d.J j) (d.I i) : ℚ) * (s j).val v (d.J j) =
            c v (d.J j) (d.I i) * ∑ k, (t.h0 v j k : ℚ) * (r k).val v (d.I k) := fun j => by
          simp only [s, val_of]
          cases hS' : S v (d.J j)
          · rw [cS1 _ _ _ hS']; simp
          · simp
        simp only [h2]
        have h3 : ∀ k, (∑ j, ((d.ph j i : ℚ) * c v (d.J j) (d.I i)) * t.h0 v j k) *
            (r k).val v (d.I k) = (if i = k then 1 else 0) * (r k).val v (d.I k) -
              ∑ j', (t.h1 v i j' : ℚ) * ((t.g j' k : ℚ) *
                (c (d'.J j') v (d.I k) * (r k).val v (d.I k))) := fun k => by
          cases hS' : S v (d.I k)
          · rw [val_S _ hS']; simp
          · have := h.c3 v i k hS hS'
            have h4 : (∑ j, ((d.ph j i : ℚ) * c v (d.J j) (d.I i)) * t.h0 v j k) +
              ∑ j', (t.h1 v i j' : ℚ) * (t.g j' k * c (d'.J j') v (d.I k)) =
                if i = k then 1 else 0 := by exact_mod_cast this
            rw [← h4, add_mul, eq_sub_iff_add_eq]
            congr 1
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j' _ => by ring
        have h5 : ∑ j, (d.ph j i : ℚ) * (c v (d.J j) (d.I i) *
            ∑ k, (t.h0 v j k : ℚ) * (r k).val v (d.I k)) =
            ∑ k, (∑ j, ((d.ph j i : ℚ) * c v (d.J j) (d.I i)) * t.h0 v j k) *
              (r k).val v (d.I k) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j' _ => by ring
        rw [h5]
        simp only [h3]
        rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun k j' => (t.h1 v i j' : ℚ) * _)]
        simp only [← Finset.mul_sum, h1]
        simp
    · simp [hw]
  ext η hp hF := by
    have hp' : ∀ j a, η j a = ∑ v, a.val (d'.J j) v * η j (bas (d'.J j) v) := fun j a =>
      ha_val (fun a => hp j a) a
    have h1 : ∀ v i', ∑ k', (d'.ph k' i' : ℚ) * (c (d'.J k') (d'.I i') v *
        η k' (bas (d'.J k') v)) = 0 := fun v i' => by
      rw [← hF i' (bas (d'.I i') v)]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [F, smul_mul_assoc, bas_mul_bas, map_smul, map_smul]; rfl
    let r : Fin d.n → Alg := fun i => Alg.of fun v w =>
      if w = d.I i then ∑ k', (t.h1 v i k' : ℚ) * η k' (bas (d'.J k') v) else 0
    refine ⟨d.cl r, fun j' a => ?_⟩
    rw [← map_smul, xi_cl, hp']
    simp only [Pi.smul_apply, smul_eq_mul, val_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hS : S (d'.J j') v
    · simp [val_S a hS]
    · have h2 : ∀ i, (c (d'.J j') v (d.I i) : ℚ) * (r i).val v (d.I i) =
          c (d'.J j') v (d.I i) * ∑ k', (t.h1 v i k' : ℚ) * η k' (bas (d'.J k') v) := fun i => by
        simp only [r, val_of]
        cases hS' : S v (d.I i)
        · rw [cS2 _ _ _ hS']; simp
        · simp
      have h3 : ∀ k', (∑ i, ((t.g j' i : ℚ) * c (d'.J j') v (d.I i)) * t.h1 v i k') *
          η k' (bas (d'.J k') v) = (if j' = k' then 1 else 0) * η k' (bas (d'.J k') v) -
            ∑ i', (t.h2 v j' i' : ℚ) * ((d'.ph k' i' : ℚ) *
              (c (d'.J k') (d'.I i') v * η k' (bas (d'.J k') v))) := fun k' => by
        cases hS' : S (d'.J k') v
        · rw [bas_zero hS']; simp
        · have := h.c4 v j' k' hS hS'
          have h4 : (∑ i, ((t.g j' i : ℚ) * c (d'.J j') v (d.I i)) * t.h1 v i k') +
            ∑ i', (t.h2 v j' i' : ℚ) * (d'.ph k' i' * c (d'.J k') (d'.I i') v) =
              if j' = k' then 1 else 0 := by exact_mod_cast this
          rw [← h4, add_mul, eq_sub_iff_add_eq]
          congr 1
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j' _ => by ring
      have h5 : ∑ i, (t.g j' i : ℚ) * (c (d'.J j') v (d.I i) * (a.val (d'.J j') v *
          (r i).val v (d.I i))) = a.val (d'.J j') v *
          ∑ k', (∑ i, ((t.g j' i : ℚ) * c (d'.J j') v (d.I i)) * t.h1 v i k') *
            η k' (bas (d'.J k') v) := by
        calc _ = ∑ i, a.val (d'.J j') v * ((t.g j' i : ℚ) * (c (d'.J j') v (d.I i) *
              (r i).val v (d.I i))) := Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by
            rw [← Finset.mul_sum]
            congr 1
            simp only [h2, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j' _ => by ring
      rw [h5]
      congr 1
      simp only [h3]
      rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun k' i' => (t.h2 v j' i' : ℚ) * _)]
      simp only [← Finset.mul_sum, h1]
      simp

instance (t : Cert d d') : Decidable t.Ok :=
  decidable_of_iff
    ((∀ j' j, ∑ i, t.g j' i * d.ph j i * c (d'.J j') (d.J j) (d.I i) = 0) ∧
    (∀ i' i, ∑ j', d'.ph j' i' * t.g j' i * c (d'.J j') (d'.I i') (d.I i) = 0) ∧
    (∀ v i k, S v (d.I i) = true → S v (d.I k) = true →
      ∑ j, (d.ph j i * c v (d.J j) (d.I i)) * t.h0 v j k +
        ∑ j', t.h1 v i j' * (t.g j' k * c (d'.J j') v (d.I k)) = if i = k then 1 else 0) ∧
    (∀ v j' k', S (d'.J j') v = true → S (d'.J k') v = true →
      ∑ i, (t.g j' i * c (d'.J j') v (d.I i)) * t.h1 v i k' +
        ∑ i', t.h2 v j' i' * (d'.ph k' i' * c (d'.J k') (d'.I i') v) = if j' = k' then 1 else 0) ∧
    (∀ i i0, S (d'.I i) (d'.I i0) = true →
      ∑ j, t.Z i0 j * d'.ph j i * c (d'.J j) (d'.I i) (d'.I i0) = if i = i0 then 1 else 0))
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- the projective at a vertex -/
def pd (i : Fin 7) : Dat := ⟨1, 0, fun _ => i, fun j => j.elim0, fun j => j.elim0⟩

/-- vector from a list -/
def vec {n : ℕ} (L : List ℕ) : Fin n → Fin 7 := fun i => Fin.ofNat 7 (L.getD i.1 0)
/-- matrix from lists -/
def mat {m n : ℕ} (L : List (List ℤ)) : Fin m → Fin n → ℤ := fun j i => (L.getD j.1 []).getD i.1 0
/-- family of matrices from lists -/
def ten {m n : ℕ} (L : List (List (List ℤ))) : Fin 7 → Fin m → Fin n → ℤ :=
  fun v j i => ((L.getD v.1 []).getD j.1 []).getD i.1 0

/-- filtration by path length -/
def Fil (k : ℕ) (a : Alg) : Prop := ∀ v w : Fin 7, v.1 < w.1 + k → a.val v w = 0

lemma Fil.mul {k : ℕ} {a b : Alg} (ha : Fil k a) (hb : Fil 1 b) : Fil (k + 1) (a * b) := by
  intro v w hvw
  rw [val_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : v.1 < j.1 + k
  · rw [ha v j h]; simp
  · rw [hb j w (by omega)]; simp

lemma Fil.sum {k : ℕ} {ι : Type} {s : Finset ι} {f : ι → Alg} (h : ∀ i, Fil k (f i)) :
    Fil k (∑ i ∈ s, f i) := by
  intro v w hvw
  rw [val_sum]
  exact Finset.sum_eq_zero fun i _ => h i v w hvw

lemma S_le : ∀ k i : Fin 7, k.1 < i.1 → S k i = false := by decide

theorem Cert.Ok.noProj {t : Cert d d'} (h : t.Ok) (ε : d'.Mo →ₗ[Alg] d'.Mo)
    (hε : ∀ x, ε (ε x) = ε x) (ψ : d'.Mo →ₗ[Alg] (Fin d'.n → Alg))
    (hψ : ∀ x, ∑ i, ψ x i • d'.nu i = ε x) : ε = 0 := by
  have hY : ∀ i0 i, Fil 1 (ψ (d'.nu i0) i) := by
    intro i0 i v w hvw
    have h1 : e (d'.I i0) * ψ (d'.nu i0) i = ψ (d'.nu i0) i := by
      have := congrArg (fun x => ψ x i) (d'.b_nu i0)
      simpa only [map_smul, Pi.smul_apply, smul_eq_mul, b] using this
    rw [← h1, val_e_mul]
    split_ifs with hv
    · subst hv
      by_cases hw : w = d'.I i0
      · subst hw
        have h2 : ∀ j, ∑ i1, (d'.ph j i1 : ℚ) * (c (d'.J j) (d'.I i1) (d'.I i0) *
            (ψ (d'.nu i1) i).val (d'.I i1) (d'.I i0)) = 0 := fun j => by
          have h3 := congrArg (fun x => (ψ x i).val (d'.J j) (d'.I i0)) (congrFun d'.F_nu j)
          simp only [act, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            val_sum, val_F_mul, if_true, Pi.zero_apply, map_zero, val_zero] at h3
          exact h3
        have h4 : ∀ i1, (∑ j, (t.Z i0 j : ℚ) * d'.ph j i1 * c (d'.J j) (d'.I i1) (d'.I i0)) *
            (ψ (d'.nu i1) i).val (d'.I i1) (d'.I i0) = (if i1 = i0 then 1 else 0) *
            (ψ (d'.nu i1) i).val (d'.I i1) (d'.I i0) := fun i1 => by
          cases hS : S (d'.I i1) (d'.I i0)
          · rw [val_S _ hS]; simp
          · have := h.c5 i1 i0 hS
            have h4 : (∑ j, (t.Z i0 j : ℚ) * d'.ph j i1 * c (d'.J j) (d'.I i1) (d'.I i0)) =
              if i1 = i0 then 1 else 0 := by exact_mod_cast this
            rw [h4]
        have h5 : ∑ i1, (if i1 = i0 then 1 else 0) *
            (ψ (d'.nu i1) i).val (d'.I i1) (d'.I i0) = 0 := by
          simp only [← h4, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h6 := congrArg (fun x : ℚ => (t.Z i0 j : ℚ) * x) (h2 j)
          simp only [mul_zero, Finset.mul_sum] at h6
          rw [← h6]
          exact Finset.sum_congr rfl fun i1 _ => by ring
        simpa using h5
      · refine val_S _ (S_le _ _ ?_)
        have : w.1 ≠ (d'.I i0).1 := fun h => hw (Fin.ext h)
        omega
    · rfl
  have key : ∀ k i0, ∃ r : Fin d'.n → Alg, (∀ i, Fil k (r i)) ∧
      ε (d'.nu i0) = ∑ i, r i • d'.nu i := by
    intro k
    induction k with
    | zero =>
      intro i0
      refine ⟨ψ (d'.nu i0), fun i v w hvw => val_S _ (S_le _ _ (by omega)), (hψ _).symm⟩
    | succ k ih =>
      intro i0
      obtain ⟨r, hr, hr'⟩ := ih i0
      refine ⟨fun l => ∑ i, r i * ψ (d'.nu i) l, fun l => Fil.sum fun i => (hr i).mul (hY i l), ?_⟩
      have h1 : ∀ i, ε (r i • d'.nu i) = ∑ l, (r i * ψ (d'.nu i) l) • d'.nu l := fun i => by
        rw [map_smul, ← hψ, Finset.smul_sum]
        simp only [mul_smul]
      rw [← hε, hr', map_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => (Finset.sum_smul ..).symm
  refine LinearMap.ext fun x => ?_
  obtain ⟨r, rfl⟩ := d'.cl_surj x
  rw [cl_eq, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨s, hs, hs'⟩ := key 7 i
  rw [map_smul, hs']
  have : ∀ l, s l = 0 := fun l => ext' fun v w => by
    rw [val_zero]; exact hs l v w (by omega)
  simp [this]

/-- the module lies on a finite orbit -/
def Good (L : ℕ) (d : Dat) : Prop := ∀ k, L ≤ k → IsIndecomposable Alg d.Mo →
  TauInvVanishes Alg k (ModuleCat.of Alg d.Mo)

theorem good_step {t : Cert d d'} (h : t.Ok) {L : ℕ} (hg : Good L d') : Good (L + 1) d := by
  intro k hk hX
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  by_cases hi : Module.Injective Alg d.Mo
  · exact Or.inl hi
  · right
    have ha := h.arData
    have hN := ha.indec hX hi h.noProj
    obtain ⟨E, i1, i2, f, g, hfg⟩ := ha.almostSplit hX hN h.noProj
    exact ⟨ModuleCat.of Alg E, ModuleCat.of Alg d'.Mo, f, g, hfg, hg k (by omega) hN⟩

theorem good_end (hd : d.n = 0) (L : ℕ) : Good L d := by
  intro k _ hX
  exfalso
  obtain ⟨x, y, hxy⟩ := hX.1
  apply hxy
  obtain ⟨r, rfl⟩ := d.cl_surj x
  obtain ⟨s, rfl⟩ := d.cl_surj y
  congr 1
  funext i
  exact absurd i.2 (by omega)

end Dat

end OMA.Dis


namespace OMA.Dis

namespace Dat

def d0_0 : Dat := pd 0
def d0_1 : Dat := ⟨1, 1, vec [3], vec [6], mat [[1]]⟩
def d0_2 : Dat := ⟨2, 1, vec [0,2], vec [5], mat [[1,1]]⟩
def d0_3 : Dat := ⟨2, 2, vec [0,3], vec [4,6], mat [[1,-1],[0,1]]⟩
def d0_4 : Dat := ⟨1, 1, vec [2], vec [5], mat [[1]]⟩
def d0_5 : Dat := ⟨1, 1, vec [0], vec [4], mat [[1]]⟩
def d0_6 : Dat := ⟨0, 1, vec [], vec [0], mat [[]]⟩
def t0_0 : Cert d0_0 d0_1 := ⟨mat [[1]], ten [[],[],[],[],[],[],[]],
  ten [[[1]],[],[],[],[[1]],[[1]],[[1]]],
  ten [[],[[1]],[[1]],[[1]],[],[],[]], mat [[1]]⟩
lemma o0_0 : t0_0.Ok := by
  decide +kernel
def t0_1 : Cert d0_1 d0_2 := ⟨mat [[1]], ten [[],[],[],[],[],[],[[1]]],
  ten [[],[],[],[[1]],[[1]],[[1]],[]],
  ten [[[1,0]],[],[[0,1]],[],[],[],[]], mat [[1],[1]]⟩
lemma o0_1 : t0_1.Ok := by
  decide +kernel
def t0_2 : Cert d0_2 d0_3 := ⟨mat [[0,1],[-1,1]], ten [[],[],[],[],[],[[0,1]],[[0,1]]],
  ten [[[0,-1],[0,0]],[],[[0,0],[1,0]],[[0,0],[1,0]],[[0,-1],[1,0]],[[0,-1],[0,0]],[[0,-1],[0,0]]],
  ten [[[1,0],[0,0]],[[0,0],[0,1]],[[0,0],[0,1]],[[0,0],[0,1]],[],[],[]], mat [[1,0],[-1,0]]⟩
lemma o0_2 : t0_2.Ok := by
  decide +kernel
def t0_3 : Cert d0_3 d0_4 := ⟨mat [[1,1]], ten [[],[],[],[],[[0,-1],[0,0]],[[0,-1],[0,0]],[[1,0],[0,1]]],
  ten [[[1],[0]],[],[],[[0],[1]],[[1],[0]],[[1],[0]],[]],
  ten [[],[],[[1]],[],[],[],[]], mat [[1]]⟩
lemma o0_3 : t0_3.Ok := by
  decide +kernel
def t0_4 : Cert d0_4 d0_5 := ⟨mat [[1]], ten [[],[],[],[],[],[[1]],[[1]]],
  ten [[],[],[[1]],[[1]],[[1]],[],[]],
  ten [[[1]],[],[],[],[],[],[]], mat [[1]]⟩
lemma o0_4 : t0_4.Ok := by
  decide +kernel
def t0_5 : Cert d0_5 d0_6 := ⟨mat [[1]], ten [[],[],[],[],[[1]],[[1]],[[1]]],
  ten [[[1]],[],[],[],[],[],[]],
  ten [[],[],[],[],[],[],[]], mat []⟩
lemma o0_5 : t0_5.Ok := by
  decide +kernel
def d1_0 : Dat := pd 1
def d1_1 : Dat := ⟨1, 1, vec [5], vec [6], mat [[1]]⟩
def d1_2 : Dat := ⟨2, 1, vec [2,4], vec [5], mat [[1,1]]⟩
def d1_3 : Dat := ⟨3, 2, vec [0,0,3], vec [4,6], mat [[1,0,1],[0,1,1]]⟩
def d1_4 : Dat := ⟨2, 2, vec [2,3], vec [5,6], mat [[1,-1],[0,1]]⟩
def d1_5 : Dat := ⟨3, 2, vec [0,0,2], vec [4,5], mat [[1,0,-1],[0,1,1]]⟩
def d1_6 : Dat := ⟨1, 2, vec [3], vec [4,6], mat [[-1],[1]]⟩
def d1_7 : Dat := ⟨2, 1, vec [1,2], vec [3], mat [[1,1]]⟩
def d1_8 : Dat := ⟨1, 1, vec [4], vec [6], mat [[1]]⟩
def d1_9 : Dat := ⟨3, 1, vec [0,2,3], vec [5], mat [[1,1,1]]⟩
def d1_10 : Dat := ⟨6, 4, vec [0,0,2,3,3,5], vec [4,5,6,6], mat [[1,0,0,-1,0,0],[0,-1,1,0,-1,0],[0,1,0,1,0,0],[0,0,0,0,1,1]]⟩
def d1_11 : Dat := ⟨7, 5, vec [0,0,2,2,3,3,4], vec [4,5,5,6,6], mat [[1,0,0,0,1,0,0],[0,0,1,0,-1,0,0],[0,-1,0,1,0,1,0],[0,1,0,0,1,0,0],[0,0,0,0,0,1,1]]⟩
def d1_12 : Dat := ⟨8, 6, vec [0,0,0,0,2,2,3,3], vec [4,4,5,5,6,6], mat [[1,0,0,0,-1,0,0,0],[0,1,0,0,0,0,1,0],[0,0,0,0,1,0,-1,0],[0,0,1,0,0,1,0,1],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,1]]⟩
def d1_13 : Dat := ⟨6, 6, vec [0,0,2,2,3,3], vec [4,4,5,5,6,6], mat [[0,0,-1,0,0,0],[0,1,0,0,-1,0],[0,0,1,0,-1,0],[-1,0,0,1,0,-1],[1,0,0,0,1,0],[0,0,0,0,0,1]]⟩
def d1_14 : Dat := ⟨6, 5, vec [0,0,1,2,2,3], vec [3,4,5,5,6], mat [[0,0,1,-1,0,0],[1,0,0,0,0,1],[0,0,0,1,0,-1],[0,-1,0,0,1,0],[0,1,0,0,0,1]]⟩
def d1_15 : Dat := ⟨3, 4, vec [0,2,3], vec [3,4,5,6], mat [[0,-1,0],[1,0,1],[0,1,-1],[0,0,1]]⟩
def d1_16 : Dat := ⟨0, 1, vec [], vec [5], mat [[]]⟩
def t1_0 : Cert d1_0 d1_1 := ⟨mat [[1]], ten [[],[],[],[],[],[],[]],
  ten [[],[[1]],[],[[1]],[],[],[[1]]],
  ten [[[1]],[],[[1]],[],[[1]],[[1]],[]], mat [[1]]⟩
lemma o1_0 : t1_0.Ok := by
  decide +kernel
def t1_1 : Cert d1_1 d1_2 := ⟨mat [[1]], ten [[],[],[],[],[],[],[[1]]],
  ten [[],[],[],[],[],[[1]],[]],
  ten [[[0,1]],[],[[1,0]],[[0,1]],[[0,1]],[],[]], mat [[1],[1]]⟩
lemma o1_1 : t1_1.Ok := by
  decide +kernel
def t1_2 : Cert d1_2 d1_3 := ⟨mat [[1,0],[-1,1]], ten [[],[],[],[],[],[[0,1]],[[0,1]]],
  ten [[],[],[[1,0],[0,0]],[[1,0],[0,0]],[[1,0],[0,1]],[[0,-1],[0,0]],[[0,-1],[0,0]]],
  ten [[[1,0,0],[0,1,0]],[[0,0,0],[0,0,1]],[[0,0,0],[0,0,1]],[[0,0,0],[0,0,1]],[],[],[]], mat [[1,0],[0,1],[1,0]]⟩
lemma o1_2 : t1_2.Ok := by
  decide +kernel
def t1_3 : Cert d1_3 d1_4 := ⟨mat [[-1,0,1],[0,-1,1]], ten [[],[],[],[],[[0,0,1],[0,0,0]],[[0,0,1],[0,0,0]],[[1,0,0],[0,0,1]]],
  ten [[[-1,0],[0,-1],[0,0]],[],[],[[0,0],[0,0],[1,0]],[[-1,0],[0,-1],[0,0]],[[-1,0],[0,-1],[0,0]],[[0,0],[0,-1],[0,0]]],
  ten [[],[[0,0],[0,1]],[[1,0],[0,1]],[[0,0],[0,1]],[],[],[]], mat [[1,0],[-1,0]]⟩
lemma o1_3 : t1_3.Ok := by
  decide +kernel
def t1_4 : Cert d1_4 d1_5 := ⟨mat [[1,0],[1,1]], ten [[],[],[],[],[],[[0,-1],[0,0]],[[1,0],[0,1]]],
  ten [[],[],[[1,0],[0,0]],[[1,0],[0,1]],[[1,0],[0,1]],[[0,1],[0,0]],[]],
  ten [[[1,0,0],[0,1,0]],[],[[0,0,0],[0,0,1]],[],[],[],[]], mat [[1,0],[0,1],[-1,0]]⟩
lemma o1_4 : t1_4.Ok := by
  decide +kernel
def t1_5 : Cert d1_5 d1_6 := ⟨mat [[1,0,1],[0,-1,1]], ten [[],[],[],[],[[0,0,-1],[0,0,0]],[[1,0,0],[0,0,1]],[[1,0,0],[0,0,1]]],
  ten [[[1,0],[0,-1],[0,0]],[],[[0,0],[0,0],[1,0]],[[0,0],[0,0],[1,0]],[[1,0],[0,-1],[0,0]],[[0,0],[0,-1],[0,0]],[[0,0],[0,-1],[0,0]]],
  ten [[],[[0],[1]],[[0],[1]],[[0],[1]],[],[],[]], mat [[-1,0]]⟩
lemma o1_5 : t1_5.Ok := by
  decide +kernel
def t1_6 : Cert d1_6 d1_7 := ⟨mat [[1]], ten [[],[],[],[],[[-1],[0]],[[-1],[0]],[[0],[1]]],
  ten [[],[],[],[[1]],[],[],[]],
  ten [[],[[1,0]],[[0,1]],[],[],[],[]], mat [[1],[1]]⟩
lemma o1_6 : t1_6.Ok := by
  decide +kernel
def t1_7 : Cert d1_7 d1_8 := ⟨mat [[-1,1]], ten [[],[],[],[[0,1]],[[0,1]],[],[[0,1]]],
  ten [[],[[-1],[0]],[[0],[1]],[[-1],[0]],[],[[0],[1]],[[-1],[0]]],
  ten [[[1]],[],[],[],[[1]],[],[]], mat [[1]]⟩
lemma o1_7 : t1_7.Ok := by
  decide +kernel
def t1_8 : Cert d1_8 d1_9 := ⟨mat [[1]], ten [[],[],[],[],[],[],[[1]]],
  ten [[],[],[],[],[[1]],[[1]],[]],
  ten [[[1,0,0]],[],[[0,1,0]],[[0,0,1]],[],[],[]], mat [[1],[1],[1]]⟩
lemma o1_8 : t1_8.Ok := by
  decide +kernel
def t1_9 : Cert d1_9 d1_10 := ⟨mat [[0,1,0],[-1,0,1],[-1,1,0],[0,0,1]], ten [[],[],[],[],[],[[0,0,1]],[[0,1,0]]],
  ten [[[0,-1,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[1,0,0,0],[0,0,0,0]],[[0,0,0,0],[1,0,0,0],[0,1,0,0]],[[0,0,-1,0],[1,0,0,0],[0,1,-1,0]],[[0,-1,0,0],[0,-1,1,0],[0,0,0,0]],[[0,0,-1,0],[0,0,0,0],[0,0,0,1]]],
  ten [[[1,0,0,0,0,0],[0,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0]],[[0,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1]],[]], mat [[1,0,0,0],[0,-1,0,0],[0,1,0,0],[-1,0,0,0],[0,-1,0,0],[0,0,0,1]]⟩
lemma o1_9 : t1_9.Ok := by
  decide +kernel
def t1_10 : Cert d1_10 d1_11 := ⟨mat [[0,0,1,0,0,0],[1,0,0,1,0,0],[0,-1,0,0,1,0],[0,-1,-1,1,0,0],[0,0,0,0,-1,1]], ten [[],[],[],[],[[0,0,0,-1,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,-1,0,0],[0,0,0,0,-1,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,1]]],
  ten [[[0,1,0,0,0],[0,0,-1,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[],[[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,0]],[[0,1,0,0,0],[0,0,0,-1,0],[1,0,0,0,0],[0,0,0,0,0],[0,0,1,-1,0],[0,0,0,0,0]],[[0,1,0,0,0],[0,0,-1,0,0],[0,0,1,-1,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,-1,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,-1],[0,0,0,0,0]]],
  ten [[[1,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0]],[[0,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0]],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0]],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,1]],[],[]], mat [[1,0,0,0,0],[0,0,-1,0,0],[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,0],[0,0,1,0,0],[0,0,0,0,1]]⟩
lemma o1_10 : t1_10.Ok := by
  decide +kernel
def t1_11 : Cert d1_11 d1_12 := ⟨mat [[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,1,0,0],[0,1,0,0,0,1,0],[0,-1,0,-1,1,0,0],[0,0,0,0,0,-1,1]], ten [[],[],[],[],[[0,0,0,0,1,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]],[[0,0,1,0,1,0,0],[0,0,1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1]]],
  ten [[[0,0,-1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,0]],[[0,0,-1,0,0,0],[0,0,0,0,-1,0],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,1,0],[0,0,0,0,0,1]],[[0,0,-1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,0],[0,0,0,-1,-1,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,-1,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,-1],[0,0,0,0,0,0]]],
  ten [[[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],[],[],[]], mat [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,1],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0]]⟩
lemma o1_11 : t1_11.Ok := by
  decide +kernel
def t1_12 : Cert d1_12 d1_13 := ⟨mat [[1,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,-1,0,0,1,0,1,0],[0,0,-1,0,0,0,0,1],[0,0,-1,0,0,1,1,0],[0,0,0,-1,0,0,0,1]], ten [[],[],[],[],[[0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0,0],[0,0,0,0,1,0,1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]]],
  ten [[[1,0,0,0,0,0],[0,0,-1,0,0,0],[0,0,0,-1,0,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0]],[[1,0,0,0,0,0],[0,0,-1,0,0,0],[0,0,0,0,-1,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,-1,0]],[[0,0,0,0,0,0],[0,0,-1,0,0,0],[0,0,0,-1,0,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,-1,1,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,-1,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]],
  ten [[[0,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[],[],[]], mat [[0,0,0,-1,0,0],[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,-1,0,0,0,0],[0,0,0,-1,0,0]]⟩
lemma o1_12 : t1_12.Ok := by
  decide +kernel
def t1_13 : Cert d1_13 d1_14 := ⟨mat [[0,0,1,0,0,0],[0,0,0,1,0,0],[0,1,1,0,1,0],[-1,0,0,0,0,1],[-1,0,0,-1,1,0]], ten [[],[],[],[],[[0,0,-1,0,0,0],[0,0,0,0,-1,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,-1,0,-1,0],[0,0,1,0,0,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]],
  ten [[[0,0,0,-1,0],[0,0,1,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[],[[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]],[[0,0,0,0,-1],[0,0,1,0,0],[0,0,0,0,0],[0,1,0,0,0],[0,0,0,0,0],[0,0,0,1,-1]],[[0,0,0,-1,0],[0,0,1,0,0],[0,0,0,0,0],[0,0,0,1,-1],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,-1],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]]],
  ten [[[0,0,0,0,0,0],[1,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,1,0,0,0,0]],[[0,0,1,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1]],[],[],[]], mat [[0,1,0,0,0],[0,0,0,-1,0],[1,0,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0]]⟩
lemma o1_13 : t1_13.Ok := by
  decide +kernel
def t1_14 : Cert d1_14 d1_15 := ⟨mat [[0,0,1,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,0,1],[0,-1,0,0,-1,1]], ten [[],[],[],[[0,0,0,-1,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,-1,0,0],[0,0,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,1,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,0]],[[0,0,1,0,0,0],[1,0,0,0,0,0],[0,0,1,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]],
  ten [[[0,0,-1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,0,0,0],[0,1,0,0],[0,0,1,0]],[[0,0,-1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,-1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]],
  ten [[[0,0,0],[1,0,0],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,0,0],[0,0,1]],[[0,0,0],[0,0,0],[0,1,0],[0,0,1]],[[0,0,0],[0,0,0],[0,0,0],[0,0,1]],[],[],[]], mat [[0,1,0,0],[-1,0,0,0],[0,1,0,0]]⟩
lemma o1_14 : t1_14.Ok := by
  decide +kernel
def t1_15 : Cert d1_15 d1_16 := ⟨mat [[-1,1,1]], ten [[],[],[],[[0,-1,0],[0,0,0],[0,0,0],[0,0,0]],[[0,-1,0],[0,0,1],[0,0,0],[0,0,0]],[[0,0,0],[0,1,1],[0,1,0],[0,0,0]],[[0,-1,0],[1,0,0],[0,0,0],[0,0,1]]],
  ten [[[-1],[0],[0]],[],[[0],[1],[0]],[[0],[0],[1]],[[-1],[0],[0]],[[-1],[0],[0]],[]],
  ten [[],[],[],[],[],[],[]], mat []⟩
lemma o1_15 : t1_15.Ok := by
  decide +kernel
def d2_0 : Dat := pd 2
def d2_1 : Dat := ⟨3, 2, vec [0,3,4], vec [4,6], mat [[1,-1,0],[0,1,1]]⟩
def d2_2 : Dat := ⟨3, 2, vec [0,2,3], vec [5,6], mat [[0,1,1],[1,0,1]]⟩
def d2_3 : Dat := ⟨4, 3, vec [0,0,2,3], vec [4,5,6], mat [[0,1,1,0],[1,0,1,-1],[0,0,0,1]]⟩
def d2_4 : Dat := ⟨3, 3, vec [0,2,3], vec [4,5,6], mat [[0,0,-1],[1,1,0],[1,0,1]]⟩
def d2_5 : Dat := ⟨3, 2, vec [0,1,2], vec [4,6], mat [[1,0,-1],[0,1,1]]⟩
def d2_6 : Dat := ⟨2, 2, vec [2,4], vec [4,6], mat [[-1,0],[1,1]]⟩
def d2_7 : Dat := ⟨4, 2, vec [0,1,2,4], vec [5,6], mat [[0,0,1,1],[1,1,1,0]]⟩
def d2_8 : Dat := ⟨4, 3, vec [0,0,2,3], vec [4,6,6], mat [[1,0,0,1],[0,0,1,1],[0,1,0,1]]⟩
def d2_9 : Dat := ⟨5, 4, vec [0,2,2,3,4], vec [4,5,5,6], mat [[1,0,0,1,0],[0,1,0,0,1],[0,0,1,-1,0],[0,0,0,1,1]]⟩
def d2_10 : Dat := ⟨5, 4, vec [0,0,0,2,3], vec [4,4,5,6], mat [[0,1,0,0,1],[1,0,0,-1,0],[0,0,0,1,1],[0,0,1,0,1]]⟩
def d2_11 : Dat := ⟨2, 3, vec [2,3], vec [4,5,6], mat [[1,0],[1,-1],[0,1]]⟩
def d2_12 : Dat := ⟨3, 2, vec [0,1,2], vec [3,5], mat [[0,1,-1],[1,0,1]]⟩
def d2_13 : Dat := ⟨0, 1, vec [], vec [6], mat [[]]⟩
def t2_0 : Cert d2_0 d2_1 := ⟨mat [[1],[1]], ten [[],[],[],[],[],[],[]],
  ten [[],[],[[1,0]],[[1,0]],[[1,0]],[[0,1]],[[0,1]]],
  ten [[[1,0,0],[0,0,1]],[[0,0,0],[0,1,0]],[[0,0,0],[0,1,0]],[[0,0,0],[0,1,0]],[[0,0,0],[0,0,1]],[],[]], mat [[1,0],[-1,0],[0,1]]⟩
lemma o2_0 : t2_0.Ok := by
  decide +kernel
def t2_1 : Cert d2_1 d2_2 := ⟨mat [[1,1,0],[0,-1,1]], ten [[],[],[],[],[[0,-1,0],[0,0,0]],[[0,-1,0],[0,0,0]],[[1,0,0],[0,0,1]]],
  ten [[[1,0],[0,0],[0,0]],[],[],[[0,0],[1,0],[0,0]],[[1,0],[0,0],[0,1]],[[1,0],[0,0],[0,1]],[[0,0],[0,-1],[0,0]]],
  ten [[[0,0,0],[1,0,0]],[[0,0,0],[0,0,1]],[[0,1,0],[0,0,1]],[[0,0,0],[0,0,1]],[],[],[]], mat [[0,1],[1,0],[1,0]]⟩
lemma o2_1 : t2_1.Ok := by
  decide +kernel
def t2_2 : Cert d2_2 d2_3 := ⟨mat [[0,1,0],[0,-1,1],[-1,0,1]], ten [[],[],[],[],[],[[0,0,1],[0,0,0]],[[0,1,0],[0,0,1]]],
  ten [[[0,0,-1],[0,0,0],[0,0,0]],[],[[0,0,0],[1,0,0],[0,0,0]],[[0,0,0],[1,0,0],[0,1,0]],[[0,0,-1],[1,0,0],[0,1,0]],[[0,0,-1],[0,-1,0],[0,0,0]],[[0,0,-1],[0,0,0],[0,0,0]]],
  ten [[[0,1,0,0],[1,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,1]],[[0,0,0,0],[0,0,1,0],[0,0,0,1]],[[0,0,0,0],[0,0,0,0],[0,0,0,1]],[],[],[]], mat [[0,1,0],[1,0,0],[1,0,0],[0,-1,0]]⟩
lemma o2_2 : t2_2.Ok := by
  decide +kernel
def t2_3 : Cert d2_3 d2_4 := ⟨mat [[0,-1,1,0],[1,0,0,1],[-1,0,1,0]], ten [[],[],[],[],[[0,0,1,0],[0,0,0,0],[0,0,0,0]],[[0,1,0,0],[0,0,0,-1],[0,0,0,0]],[[0,1,0,0],[0,0,1,0],[0,0,0,1]]],
  ten [[[0,1,0],[-1,0,0],[0,0,0],[0,0,0]],[],[[0,0,0],[0,0,0],[1,0,0],[0,0,0]],[[0,0,0],[0,0,0],[1,0,0],[0,1,0]],[[0,0,-1],[-1,0,0],[0,0,0],[0,1,1]],[[0,1,0],[0,0,0],[0,1,1],[0,0,0]],[[0,0,-1],[0,0,0],[0,0,0],[0,0,0]]],
  ten [[[0,0,0],[0,0,0],[1,0,0]],[[0,0,0],[0,0,0],[0,0,1]],[[0,0,0],[0,1,0],[0,0,1]],[[0,0,0],[0,0,0],[0,0,1]],[],[],[]], mat [[0,1,0],[0,1,0],[-1,0,0]]⟩
lemma o2_3 : t2_3.Ok := by
  decide +kernel
def t2_4 : Cert d2_4 d2_5 := ⟨mat [[0,1,0],[-1,1,1]], ten [[],[],[],[],[[0,0,-1],[0,0,0],[0,0,0]],[[0,0,-1],[0,1,0],[0,0,0]],[[0,0,0],[0,1,0],[0,0,1]]],
  ten [[[0,-1],[0,0],[0,0]],[],[[0,0],[1,0],[0,0]],[[0,0],[1,0],[-1,1]],[[0,-1],[1,0],[0,0]],[[0,-1],[0,0],[0,0]],[[0,-1],[0,0],[0,0]]],
  ten [[[1,0,0],[0,0,0]],[[0,0,0],[0,1,0]],[[0,0,0],[0,0,1]],[],[],[],[]], mat [[1,0],[0,1],[-1,0]]⟩
lemma o2_4 : t2_4.Ok := by
  decide +kernel
def t2_5 : Cert d2_5 d2_6 := ⟨mat [[1,0,1],[0,-1,1]], ten [[],[],[],[],[[0,0,-1],[0,0,0]],[[1,0,0],[0,0,0]],[[1,0,0],[0,0,1]]],
  ten [[[1,0],[0,0],[0,0]],[[0,0],[0,-1],[0,0]],[[0,0],[0,0],[1,0]],[[0,0],[1,-1],[1,0]],[[1,0],[0,0],[0,0]],[[0,0],[0,0],[0,1]],[[0,0],[0,-1],[0,0]]],
  ten [[[0,0],[0,1]],[],[[0,0],[1,0]],[],[[0,0],[0,1]],[],[]], mat [[-1,0],[0,1]]⟩
lemma o2_5 : t2_5.Ok := by
  decide +kernel
def t2_6 : Cert d2_6 d2_7 := ⟨mat [[1,0],[-1,1]], ten [[],[],[],[],[[-1,0],[0,0]],[],[[0,0],[0,1]]],
  ten [[],[],[[1,0],[0,0]],[[0,-1],[0,0]],[[0,0],[0,1]],[[1,0],[1,1]],[[0,-1],[0,0]]],
  ten [[[0,0,0,1],[1,0,0,0]],[[0,0,0,0],[0,1,0,0]],[[0,0,0,0],[0,0,1,0]],[[0,0,0,1],[0,0,0,0]],[[0,0,0,1],[0,0,0,0]],[],[]], mat [[0,1],[0,1],[1,0],[1,0]]⟩
lemma o2_6 : t2_6.Ok := by
  decide +kernel
def t2_7 : Cert d2_7 d2_8 := ⟨mat [[0,0,1,0],[1,-1,0,0],[0,1,-1,1]], ten [[],[],[],[],[],[[0,0,0,1],[0,0,0,0]],[[0,0,0,1],[0,0,1,-1]]],
  ten [[[0,1,0],[0,0,0],[0,0,0],[0,0,0]],[[0,0,0],[0,-1,0],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[1,0,0],[0,0,0]],[[0,0,0],[0,-1,0],[1,0,0],[0,0,0]],[[0,1,0],[0,0,0],[1,0,0],[0,0,1]],[[0,1,0],[0,0,0],[0,0,-1],[0,0,0]],[[0,1,1],[0,0,1],[0,0,0],[0,0,0]]],
  ten [[[1,0,0,0],[0,0,0,0],[0,1,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,1]],[[0,0,0,0],[0,0,1,0],[0,0,-1,1]],[[0,0,0,0],[0,0,0,0],[0,0,0,1]],[],[],[]], mat [[1,0,0],[0,0,1],[-1,1,0],[1,0,0]]⟩
lemma o2_7 : t2_7.Ok := by
  decide +kernel
def t2_8 : Cert d2_8 d2_9 := ⟨mat [[0,0,1,0],[0,1,0,0],[-1,0,0,1],[0,-1,-1,1]], ten [[],[],[],[],[[0,0,0,1],[0,0,0,0],[0,0,0,0]],[[0,0,0,1],[0,0,0,0],[0,0,0,0]],[[1,0,0,0],[0,0,1,0],[0,0,-1,1]]],
  ten [[[0,0,-1,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,0,1,0]],[[0,0,-1,0],[0,1,0,0],[1,0,0,0],[0,0,0,0]],[[0,0,-1,0],[0,1,0,0],[0,-1,0,-1],[0,0,0,0]],[[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0]]],
  ten [[[1,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,1,0]],[[0,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]],[[0,0,0,0,0],[0,0,0,0,1],[0,0,0,0,0],[0,0,0,1,0]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[],[]], mat [[1,0,0,0],[0,1,0,0],[0,0,1,0],[1,0,0,0],[0,1,0,0]]⟩
lemma o2_8 : t2_8.Ok := by
  decide +kernel
def t2_9 : Cert d2_9 d2_10 := ⟨mat [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,1,0],[0,-1,0,-1,1]], ten [[],[],[],[],[[0,0,0,1,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,1,1,0],[0,0,0,0,1],[0,0,1,0,0],[0,0,0,0,0]],[[1,0,0,0,0],[0,0,0,-1,1],[0,0,1,0,0],[0,0,0,1,0]]],
  ten [[[0,0,-1,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,0]],[[0,0,-1,0],[1,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,1]],[[0,0,-1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]]],
  ten [[[0,1,0,0,0],[1,0,0,0,0],[0,0,0,0,0],[0,0,1,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[],[],[]], mat [[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,-1,0,0],[1,0,0,0]]⟩
lemma o2_9 : t2_9.Ok := by
  decide +kernel
def t2_10 : Cert d2_10 d2_11 := ⟨mat [[1,0,0,1,0],[0,-1,0,-1,1],[0,0,-1,0,1]], ten [[],[],[],[],[[0,0,0,0,1],[0,0,0,-1,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,-1,1],[1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,0]],[[0,1,0,0,0],[1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]]],
  ten [[[1,0,0],[0,-1,0],[0,0,-1],[0,0,0],[0,0,0]],[],[[0,0,0],[0,0,0],[0,0,0],[1,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,0,0],[1,0,0],[0,1,0]],[[1,0,0],[0,-1,0],[0,0,-1],[0,0,0],[0,0,0]],[[0,0,0],[0,-1,0],[0,0,-1],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,0,-1],[0,0,0],[0,0,0]]],
  ten [[],[[0,0],[0,0],[0,1]],[[0,0],[1,0],[0,1]],[[0,0],[0,0],[0,1]],[],[],[]], mat [[1,0,0],[0,-1,0]]⟩
lemma o2_10 : t2_10.Ok := by
  decide +kernel
def t2_11 : Cert d2_11 d2_12 := ⟨mat [[1,0],[1,1]], ten [[],[],[],[],[[1,0],[0,0],[0,0]],[[0,0],[0,-1],[0,0]],[[0,0],[1,0],[0,1]]],
  ten [[],[],[[1,0],[0,0]],[[1,0],[0,1]],[[0,0],[0,1]],[[0,1],[0,0]],[]],
  ten [[[0,0,0],[1,0,0]],[[0,1,0],[0,0,0]],[[0,0,0],[0,0,1]],[],[],[],[]], mat [[0,1],[1,0],[-1,0]]⟩
lemma o2_11 : t2_11.Ok := by
  decide +kernel
def t2_12 : Cert d2_12 d2_13 := ⟨mat [[-1,1,1]], ten [[],[],[],[[0,0,-1],[0,0,0]],[[0,0,-1],[0,0,0]],[[0,0,0],[0,0,1]],[[0,1,0],[0,1,1]]],
  ten [[[-1],[0],[0]],[[0],[1],[0]],[[0],[0],[1]],[[0],[1],[0]],[[-1],[0],[0]],[[-1],[0],[0]],[[-1],[0],[0]]],
  ten [[],[],[],[],[],[],[]], mat []⟩
lemma o2_12 : t2_12.Ok := by
  decide +kernel
def d3_0 : Dat := pd 3
def d3_1 : Dat := ⟨4, 2, vec [0,2,3,5], vec [5,6], mat [[1,1,-1,0],[0,0,1,1]]⟩
def d3_2 : Dat := ⟨6, 4, vec [0,0,2,3,3,4], vec [4,5,6,6], mat [[1,0,0,-1,0,0],[0,1,1,0,1,0],[0,1,0,1,0,0],[0,0,0,0,1,1]]⟩
def d3_3 : Dat := ⟨7, 5, vec [0,0,0,2,2,3,3], vec [4,5,5,6,6], mat [[1,0,0,0,0,-1,0],[0,0,0,1,0,-1,0],[0,-1,0,0,1,0,1],[0,1,0,0,0,1,0],[0,0,1,0,0,0,1]]⟩
def d3_4 : Dat := ⟨7, 6, vec [0,0,0,2,2,3,3], vec [4,4,5,5,6,6], mat [[0,0,1,-1,0,0,0],[1,0,0,0,0,1,0],[0,0,0,1,0,-1,0],[0,1,0,0,1,0,-1],[0,1,0,0,0,1,0],[0,0,0,0,0,0,1]]⟩
def d3_5 : Dat := ⟨5, 5, vec [0,0,2,2,3], vec [4,4,5,5,6], mat [[0,0,-1,0,0],[1,0,0,0,-1],[0,0,1,0,-1],[0,1,0,1,0],[0,1,0,0,1]]⟩
def d3_6 : Dat := ⟨4, 4, vec [0,1,2,3], vec [3,4,5,6], mat [[0,1,-1,0],[1,0,0,-1],[0,0,1,-1],[0,0,0,1]]⟩
def d3_7 : Dat := ⟨1, 2, vec [2], vec [3,5], mat [[-1],[1]]⟩
def d3_8 : Dat := ⟨0, 1, vec [], vec [2], mat [[]]⟩
def t3_0 : Cert d3_0 d3_1 := ⟨mat [[1],[1]], ten [[],[],[],[],[],[],[]],
  ten [[],[],[],[[1,0]],[[1,0]],[[1,0]],[[0,1]]],
  ten [[[1,0,0,0],[0,0,0,1]],[[0,0,0,0],[0,0,1,0]],[[0,1,0,0],[0,0,1,0]],[[0,0,0,0],[0,0,1,0]],[[0,0,0,0],[0,0,0,1]],[[0,0,0,0],[0,0,0,1]],[]], mat [[1,0],[1,0],[-1,0],[0,1]]⟩
lemma o3_0 : t3_0.Ok := by
  decide +kernel
def t3_1 : Cert d3_1 d3_2 := ⟨mat [[0,1,0,0],[1,0,1,0],[-1,1,0,0],[0,0,-1,1]], ten [[],[],[],[],[],[[0,0,-1,0],[0,0,0,0]],[[0,1,0,0],[0,0,0,1]]],
  ten [[[0,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,-1,0],[1,0,0,0],[0,1,1,0],[0,0,0,0]],[[0,1,0,0],[0,1,1,0],[0,0,0,0],[0,0,0,1]],[[0,0,-1,0],[0,0,0,0],[0,0,0,-1],[0,0,0,0]]],
  ten [[[1,0,0,0,0,0],[0,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0]],[[0,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1]],[],[]], mat [[1,0,0,0],[0,1,0,0],[0,1,0,0],[-1,0,0,0],[0,1,0,0],[0,0,0,1]]⟩
lemma o3_1 : t3_1.Ok := by
  decide +kernel
def t3_2 : Cert d3_2 d3_3 := ⟨mat [[0,0,1,0,0,0],[1,0,0,1,0,0],[0,-1,0,0,1,0],[0,-1,1,1,0,0],[0,0,0,0,-1,1]], ten [[],[],[],[],[[0,0,0,-1,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,1]]],
  ten [[[0,1,0,0,0],[0,0,-1,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[],[[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,0]],[[0,1,0,0,0],[0,0,0,-1,0],[1,0,0,0,0],[0,0,0,0,0],[0,0,1,-1,0],[0,0,0,0,1]],[[0,1,0,0,0],[0,0,-1,0,0],[0,0,-1,1,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,-1,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,-1],[0,0,0,0,0]]],
  ten [[[1,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0]],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[],[],[]], mat [[1,0,0,0,0],[0,0,-1,0,0],[0,0,0,0,1],[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[0,0,1,0,0]]⟩
lemma o3_2 : t3_2.Ok := by
  decide +kernel
def t3_3 : Cert d3_3 d3_4 := ⟨mat [[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,1,0],[0,1,0,0,0,0,1],[0,-1,0,0,-1,1,0],[0,0,-1,0,0,0,1]], ten [[],[],[],[],[[0,0,0,0,0,-1,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]],[[0,0,0,-1,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]]],
  ten [[[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0]],[[0,0,1,0,0,0],[0,0,0,0,-1,0],[0,0,0,0,0,-1],[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,1,0]],[[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,-1,-1,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,-1,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]]],
  ten [[[0,0,1,0,0,0,0],[1,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[],[],[]], mat [[0,1,0,0,0,0],[0,0,0,1,0,0],[1,0,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,0,-1,0,0]]⟩
lemma o3_3 : t3_3.Ok := by
  decide +kernel
def t3_4 : Cert d3_4 d3_5 := ⟨mat [[0,0,1,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,0,1,0],[0,1,0,0,0,0,1],[0,-1,0,0,1,1,0]], ten [[],[],[],[],[[0,0,0,-1,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]],[[0,0,1,0,0,0,0],[0,0,0,1,0,1,0],[0,0,0,1,0,0,0],[0,0,0,0,0,0,-1],[0,0,0,0,0,0,0],[0,0,0,0,0,0,0]],[[0,0,1,0,0,0,0],[1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]]],
  ten [[[0,0,-1,0,0],[0,0,0,1,0],[1,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]],[[0,0,-1,0,0],[0,0,0,0,-1],[1,0,0,0,0],[0,0,0,0,0],[0,1,0,0,0],[0,0,0,0,0],[0,0,0,1,1]],[[0,0,-1,0,0],[0,0,0,1,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,1,1],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,0,-1],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]]],
  ten [[[0,0,0,0,0],[1,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,1,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[],[],[]], mat [[0,1,0,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,1,0],[0,-1,0,0,0]]⟩
lemma o3_4 : t3_4.Ok := by
  decide +kernel
def t3_5 : Cert d3_5 d3_6 := ⟨mat [[0,0,1,0,0],[0,0,0,1,0],[1,0,1,0,1],[0,-1,0,1,1]], ten [[],[],[],[],[[0,0,-1,0,0],[0,0,0,0,-1],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,-1,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,0]],[[0,0,0,0,0],[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]],
  ten [[[0,0,1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0]],[[0,0,1,0],[0,0,0,-1],[0,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]]],
  ten [[[0,0,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]],[[0,0,0,0],[0,0,0,0],[0,0,1,0],[0,0,0,1]],[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]],[],[],[]], mat [[0,1,0,0],[1,0,0,0],[-1,0,0,0],[0,-1,0,0]]⟩
lemma o3_5 : t3_5.Ok := by
  decide +kernel
def t3_6 : Cert d3_6 d3_7 := ⟨mat [[0,1,1,0],[1,0,1,1]], ten [[],[],[],[[0,0,-1,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,-1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,-1,-1],[0,0,1,0],[0,0,0,0]],[[0,1,0,0],[1,0,0,0],[0,1,1,0],[0,0,0,1]]],
  ten [[[0,1],[0,0],[0,0],[0,0]],[[0,0],[1,0],[0,0],[0,0]],[[0,0],[0,0],[1,0],[0,0]],[[0,0],[1,0],[0,0],[0,1]],[[0,1],[0,0],[0,0],[0,0]],[[0,1],[0,0],[0,0],[0,0]],[]],
  ten [[],[],[[0],[1]],[],[],[],[]], mat [[-1,0]]⟩
lemma o3_6 : t3_6.Ok := by
  decide +kernel
def t3_7 : Cert d3_7 d3_8 := ⟨mat [[1]], ten [[],[],[],[[-1],[0]],[[-1],[0]],[[0],[1]],[[-1],[0]]],
  ten [[],[],[[1]],[],[],[],[]],
  ten [[],[],[],[],[],[],[]], mat []⟩
lemma o3_7 : t3_7.Ok := by
  decide +kernel
def d4_0 : Dat := pd 4
def d4_1 : Dat := ⟨2, 1, vec [0,3], vec [6], mat [[1,1]]⟩
def d4_2 : Dat := ⟨3, 2, vec [0,2,3], vec [5,6], mat [[1,1,-1],[0,0,1]]⟩
def d4_3 : Dat := ⟨4, 3, vec [0,0,2,3], vec [4,5,6], mat [[1,0,0,-1],[0,1,1,0],[0,1,0,1]]⟩
def d4_4 : Dat := ⟨3, 3, vec [0,2,3], vec [4,5,6], mat [[1,0,-1],[0,1,-1],[0,0,1]]⟩
def d4_5 : Dat := ⟨2, 2, vec [0,2], vec [4,5], mat [[1,-1],[0,1]]⟩
def d4_6 : Dat := ⟨0, 1, vec [], vec [4], mat [[]]⟩
def t4_0 : Cert d4_0 d4_1 := ⟨mat [[1]], ten [[],[],[],[],[],[],[]],
  ten [[],[],[],[],[[1]],[[1]],[[1]]],
  ten [[[1,0]],[[0,1]],[[0,1]],[[0,1]],[],[],[]], mat [[1],[1]]⟩
lemma o4_0 : t4_0.Ok := by
  decide +kernel
def t4_1 : Cert d4_1 d4_2 := ⟨mat [[0,1],[-1,1]], ten [[],[],[],[],[],[],[[0,1]]],
  ten [[[0,-1],[0,0]],[],[],[[0,0],[1,0]],[[0,-1],[1,0]],[[0,-1],[1,0]],[[0,-1],[0,0]]],
  ten [[[1,0,0],[0,0,0]],[[0,0,0],[0,0,1]],[[0,1,0],[0,0,1]],[[0,0,0],[0,0,1]],[],[],[]], mat [[1,0],[1,0],[-1,0]]⟩
lemma o4_1 : t4_1.Ok := by
  decide +kernel
def t4_2 : Cert d4_2 d4_3 := ⟨mat [[0,1,0],[1,0,1],[-1,1,0]], ten [[],[],[],[],[],[[0,0,-1],[0,0,0]],[[0,1,0],[0,0,1]]],
  ten [[[0,1,0],[0,0,0],[0,0,0]],[],[[0,0,0],[1,0,0],[0,0,0]],[[0,0,0],[1,0,0],[0,1,0]],[[0,0,-1],[1,0,0],[0,1,1]],[[0,1,0],[0,1,1],[0,0,0]],[[0,0,-1],[0,0,0],[0,0,0]]],
  ten [[[1,0,0,0],[0,0,0,0],[0,1,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,1]],[[0,0,0,0],[0,0,1,0],[0,0,0,1]],[[0,0,0,0],[0,0,0,0],[0,0,0,1]],[],[],[]], mat [[1,0,0],[0,1,0],[0,1,0],[-1,0,0]]⟩
lemma o4_2 : t4_2.Ok := by
  decide +kernel
def t4_3 : Cert d4_3 d4_4 := ⟨mat [[0,0,1,0],[1,0,0,1],[0,-1,1,1]], ten [[],[],[],[],[[0,0,0,-1],[0,0,0,0],[0,0,0,0]],[[0,0,0,-1],[0,0,1,0],[0,0,0,0]],[[1,0,0,0],[0,0,1,0],[0,0,0,1]]],
  ten [[[0,1,0],[0,0,-1],[0,0,0],[0,0,0]],[],[[0,0,0],[0,0,0],[1,0,0],[0,0,0]],[[0,0,0],[0,0,0],[1,0,0],[0,1,0]],[[0,1,0],[0,0,-1],[1,0,0],[0,0,0]],[[0,1,0],[0,0,-1],[0,0,0],[0,0,0]],[[0,0,0],[0,0,-1],[0,0,0],[0,0,0]]],
  ten [[[1,0,0],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,0,1]],[[0,0,0],[0,1,0],[0,0,1]],[[0,0,0],[0,0,0],[0,0,1]],[],[],[]], mat [[1,0,0],[0,1,0],[-1,0,0]]⟩
lemma o4_3 : t4_3.Ok := by
  decide +kernel
def t4_4 : Cert d4_4 d4_5 := ⟨mat [[0,1,0],[1,1,1]], ten [[],[],[],[],[[0,0,-1],[0,0,0],[0,0,0]],[[0,-1,-1],[0,1,0],[0,0,0]],[[1,0,0],[0,1,0],[0,0,1]]],
  ten [[[0,1],[0,0],[0,0]],[],[[0,0],[1,0],[0,0]],[[0,0],[1,0],[0,1]],[[0,1],[1,0],[0,0]],[[0,1],[0,0],[0,0]],[]],
  ten [[[1,0],[0,0]],[],[[0,0],[0,1]],[],[],[],[]], mat [[1,0],[-1,0]]⟩
lemma o4_4 : t4_4.Ok := by
  decide +kernel
def t4_5 : Cert d4_5 d4_6 := ⟨mat [[1,1]], ten [[],[],[],[],[[0,-1],[0,0]],[[1,0],[0,1]],[[1,0],[0,1]]],
  ten [[[1],[0]],[],[[0],[1]],[[0],[1]],[[1],[0]],[],[]],
  ten [[],[],[],[],[],[],[]], mat []⟩
lemma o4_5 : t4_5.Ok := by
  decide +kernel
def d5_0 : Dat := pd 5
def d5_1 : Dat := ⟨2, 1, vec [3,4], vec [6], mat [[1,1]]⟩
def d5_2 : Dat := ⟨4, 2, vec [0,0,2,3], vec [5,6], mat [[1,0,1,1],[0,1,0,1]]⟩
def d5_3 : Dat := ⟨5, 4, vec [0,0,2,3,3], vec [4,5,6,6], mat [[0,1,0,-1,0],[-1,0,1,0,-1],[1,0,0,1,0],[0,0,0,0,1]]⟩
def d5_4 : Dat := ⟨5, 4, vec [0,0,2,2,3], vec [4,5,5,6], mat [[1,0,0,0,1],[0,0,1,0,-1],[0,-1,0,1,0],[0,1,0,0,1]]⟩
def d5_5 : Dat := ⟨4, 4, vec [0,0,2,3], vec [4,4,5,6], mat [[1,0,-1,0],[0,1,0,1],[0,0,1,-1],[0,0,0,1]]⟩
def d5_6 : Dat := ⟨1, 2, vec [2], vec [4,5], mat [[-1],[1]]⟩
def d5_7 : Dat := ⟨1, 1, vec [1], vec [3], mat [[1]]⟩
def d5_8 : Dat := ⟨0, 1, vec [], vec [1], mat [[]]⟩
def t5_0 : Cert d5_0 d5_1 := ⟨mat [[1]], ten [[],[],[],[],[],[],[]],
  ten [[],[],[],[],[],[[1]],[[1]]],
  ten [[[0,1]],[[1,0]],[[1,0]],[[1,0]],[[0,1]],[],[]], mat [[1],[1]]⟩
lemma o5_0 : t5_0.Ok := by
  decide +kernel
def t5_1 : Cert d5_1 d5_2 := ⟨mat [[1,0],[-1,1]], ten [[],[],[],[],[],[],[[0,1]]],
  ten [[],[],[],[[1,0],[0,0]],[[1,0],[0,1]],[[1,0],[0,1]],[[0,-1],[0,0]]],
  ten [[[1,0,0,0],[0,1,0,0]],[[0,0,0,0],[0,0,0,1]],[[0,0,1,0],[0,0,0,1]],[[0,0,0,0],[0,0,0,1]],[],[],[]], mat [[1,0],[0,1],[1,0],[1,0]]⟩
lemma o5_1 : t5_1.Ok := by
  decide +kernel
def t5_2 : Cert d5_2 d5_3 := ⟨mat [[0,0,1,0],[-1,0,0,1],[-1,0,1,0],[0,-1,0,1]], ten [[],[],[],[],[],[[0,0,0,1],[0,0,0,0]],[[0,0,1,0],[0,0,0,1]]],
  ten [[[0,-1,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0]],[[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,-1,0]],[[0,-1,0,0],[0,0,0,-1],[0,-1,1,0],[0,0,0,0]],[[0,0,-1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0]]],
  ten [[[0,1,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]],[],[],[]], mat [[0,-1,0,0],[1,0,0,0],[0,1,0,0],[-1,0,0,0],[0,-1,0,0]]⟩
lemma o5_2 : t5_2.Ok := by
  decide +kernel
def t5_3 : Cert d5_3 d5_4 := ⟨mat [[0,0,1,0,0],[0,1,0,1,0],[-1,0,0,0,1],[-1,0,-1,1,0]], ten [[],[],[],[],[[0,0,0,-1,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,-1,0],[0,0,0,0,-1],[0,0,0,0,0],[0,0,0,0,0]],[[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]],
  ten [[[0,0,-1,0],[0,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0]],[[0,0,0,-1],[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,1,-1]],[[0,0,-1,0],[0,1,0,0],[0,0,1,-1],[0,0,0,0],[0,0,0,0]],[[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]],
  ten [[[1,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,1,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,1]],[],[],[]], mat [[1,0,0,0],[0,0,-1,0],[0,1,0,0],[0,0,1,0],[1,0,0,0]]⟩
lemma o5_3 : t5_3.Ok := by
  decide +kernel
def t5_4 : Cert d5_4 d5_5 := ⟨mat [[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,1],[0,-1,0,-1,1]], ten [[],[],[],[],[[0,0,0,0,1],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,1,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,0]],[[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]],
  ten [[[0,0,-1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0]],[[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,-1,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]]],
  ten [[[1,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]],[[0,0,0,0],[0,0,0,0],[0,0,1,0],[0,0,0,1]],[[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,1]],[],[],[]], mat [[1,0,0,0],[0,1,0,0],[-1,0,0,0],[0,1,0,0]]⟩
lemma o5_4 : t5_4.Ok := by
  decide +kernel
def t5_5 : Cert d5_5 d5_6 := ⟨mat [[1,0,1,0],[0,-1,1,1]], ten [[],[],[],[],[[0,0,-1,0],[0,0,0,1],[0,0,0,0],[0,0,0,0]],[[1,0,0,0],[0,0,1,1],[0,0,1,0],[0,0,0,0]],[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]],
  ten [[[1,0],[0,-1],[0,0],[0,0]],[],[[0,0],[0,0],[1,0],[0,0]],[[0,0],[0,0],[1,0],[0,1]],[[1,0],[0,-1],[0,0],[0,0]],[[0,0],[0,-1],[0,0],[0,0]],[]],
  ten [[],[],[[0],[1]],[],[],[],[]], mat [[-1,0]]⟩
lemma o5_5 : t5_5.Ok := by
  decide +kernel
def t5_6 : Cert d5_6 d5_7 := ⟨mat [[1]], ten [[],[],[],[],[[-1],[0]],[[0],[1]],[[0],[1]]],
  ten [[],[],[[1]],[[1]],[],[],[]],
  ten [[],[[1]],[],[],[],[],[]], mat [[1]]⟩
lemma o5_6 : t5_6.Ok := by
  decide +kernel
def t5_7 : Cert d5_7 d5_8 := ⟨mat [[1]], ten [[],[],[],[[1]],[],[],[[1]]],
  ten [[],[[1]],[],[],[],[],[]],
  ten [[],[],[],[],[],[],[]], mat []⟩
lemma o5_7 : t5_7.Ok := by
  decide +kernel
def d6_0 : Dat := pd 6
def d6_1 : Dat := ⟨2, 1, vec [3,5], vec [6], mat [[1,1]]⟩
def d6_2 : Dat := ⟨4, 2, vec [0,2,3,4], vec [5,6], mat [[1,1,1,0],[0,0,1,1]]⟩
def d6_3 : Dat := ⟨6, 4, vec [0,0,0,2,3,3], vec [4,5,6,6], mat [[1,0,0,0,-1,0],[0,-1,0,1,0,1],[0,1,0,0,1,0],[0,0,1,0,0,1]]⟩
def d6_4 : Dat := ⟨6, 5, vec [0,0,2,2,3,3], vec [4,5,5,6,6], mat [[0,1,0,0,1,0],[0,0,1,0,-1,0],[1,0,0,1,0,-1],[1,0,0,0,1,0],[0,0,0,0,0,1]]⟩
def d6_5 : Dat := ⟨6, 5, vec [0,0,0,2,2,3], vec [4,4,5,5,6], mat [[0,1,0,-1,0,0],[1,0,0,0,0,-1],[0,0,0,1,0,-1],[0,0,1,0,1,0],[0,0,1,0,0,1]]⟩
def d6_6 : Dat := ⟨3, 4, vec [0,2,3], vec [4,4,5,6], mat [[0,-1,0],[1,0,-1],[0,1,-1],[0,0,1]]⟩
def d6_7 : Dat := ⟨2, 2, vec [1,2], vec [3,5], mat [[1,-1],[0,1]]⟩
def d6_8 : Dat := ⟨0, 1, vec [], vec [3], mat [[]]⟩
def t6_0 : Cert d6_0 d6_1 := ⟨mat [[1]], ten [[],[],[],[],[],[],[]],
  ten [[],[],[],[],[],[],[[1]]],
  ten [[[0,1]],[[1,0]],[[1,0]],[[1,0]],[[0,1]],[[0,1]],[]], mat [[1],[1]]⟩
lemma o6_0 : t6_0.Ok := by
  decide +kernel
def t6_1 : Cert d6_1 d6_2 := ⟨mat [[1,0],[-1,1]], ten [[],[],[],[],[],[],[[0,1]]],
  ten [[],[],[],[[1,0],[0,0]],[[1,0],[0,0]],[[1,0],[0,1]],[[0,-1],[0,0]]],
  ten [[[1,0,0,0],[0,0,0,1]],[[0,0,0,0],[0,0,1,0]],[[0,1,0,0],[0,0,1,0]],[[0,0,0,0],[0,0,1,0]],[[0,0,0,0],[0,0,0,1]],[],[]], mat [[1,0],[1,0],[1,0],[0,1]]⟩
lemma o6_1 : t6_1.Ok := by
  decide +kernel
def t6_2 : Cert d6_2 d6_3 := ⟨mat [[0,1,0,0],[-1,0,1,0],[-1,1,0,0],[0,0,-1,1]], ten [[],[],[],[],[],[[0,0,1,0],[0,0,0,0]],[[0,1,0,0],[0,0,0,1]]],
  ten [[[0,-1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,-1,0],[1,0,0,0],[0,1,-1,0],[0,0,0,1]],[[0,-1,0,0],[0,-1,1,0],[0,0,0,0],[0,0,0,1]],[[0,0,-1,0],[0,0,0,0],[0,0,0,-1],[0,0,0,0]]],
  ten [[[1,0,0,0,0,0],[0,0,0,0,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[],[],[]], mat [[1,0,0,0],[0,-1,0,0],[0,0,0,1],[0,1,0,0],[-1,0,0,0],[0,1,0,0]]⟩
lemma o6_2 : t6_2.Ok := by
  decide +kernel
def t6_3 : Cert d6_3 d6_4 := ⟨mat [[0,0,0,1,0,0],[1,0,0,0,1,0],[0,1,0,0,0,1],[0,-1,0,-1,1,0],[0,0,-1,0,0,1]], ten [[],[],[],[],[[0,0,0,0,-1,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,-1,0],[0,0,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]],
  ten [[[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,-1],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0]],[[0,1,0,0,0],[0,0,0,-1,0],[0,0,0,0,-1],[1,0,0,0,0],[0,0,0,0,0],[0,0,1,1,0]],[[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,-1],[0,0,-1,-1,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,-1,0],[0,0,0,0,-1],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]]],
  ten [[[0,1,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[1,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[],[],[]], mat [[0,0,1,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,0],[0,0,-1,0,0]]⟩
lemma o6_3 : t6_3.Ok := by
  decide +kernel
def t6_4 : Cert d6_4 d6_5 := ⟨mat [[0,0,1,0,0,0],[0,0,0,1,0,0],[0,-1,1,0,1,0],[1,0,0,0,0,1],[-1,0,0,1,1,0]], ten [[],[],[],[],[[0,0,0,0,1,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,0,1,0,1,0],[0,0,1,0,0,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]],
  ten [[[0,0,0,1,0],[0,0,-1,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[],[[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,0],[0,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0]],[[0,0,0,0,-1],[0,0,-1,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,0,0,0],[0,0,0,1,1]],[[0,0,0,1,0],[0,0,-1,0,0],[0,0,0,0,0],[0,0,0,1,1],[0,0,0,0,0],[0,0,0,0,0]],[[0,0,0,0,-1],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]]],
  ten [[[0,1,0,0,0,0],[1,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,1,0,0,0]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]],[[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1]],[],[],[]], mat [[0,1,0,0,0],[1,0,0,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,1,0],[0,-1,0,0,0]]⟩
lemma o6_4 : t6_4.Ok := by
  decide +kernel
def t6_5 : Cert d6_5 d6_6 := ⟨mat [[0,1,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,1],[0,0,-1,0,1,1]], ten [[],[],[],[],[[0,0,0,-1,0,0],[0,0,0,0,0,-1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0]],[[0,1,0,0,0,0],[0,0,0,-1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,0]],[[0,1,0,0,0,0],[1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]]],
  ten [[[0,0,1,0],[1,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[],[[0,0,0,0],[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0]],[[0,0,1,0],[1,0,0,0],[0,0,0,-1],[0,0,0,0],[0,1,0,0],[0,0,0,0]],[[0,0,1,0],[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0]]],
  ten [[[0,0,0],[1,0,0],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,0,0],[0,0,1]],[[0,0,0],[0,0,0],[0,1,0],[0,0,1]],[[0,0,0],[0,0,0],[0,0,0],[0,0,1]],[],[],[]], mat [[0,1,0,0],[-1,0,0,0],[0,-1,0,0]]⟩
lemma o6_5 : t6_5.Ok := by
  decide +kernel
def t6_6 : Cert d6_6 d6_7 := ⟨mat [[0,1,0],[1,1,1]], ten [[],[],[],[],[[0,-1,0],[0,0,-1],[0,0,0],[0,0,0]],[[0,0,0],[0,-1,-1],[0,1,0],[0,0,0]],[[0,0,0],[1,0,0],[0,1,0],[0,0,1]]],
  ten [[[0,1],[0,0],[0,0]],[],[[0,0],[1,0],[0,0]],[[0,0],[1,0],[0,1]],[[0,1],[0,0],[0,0]],[[0,1],[0,0],[0,0]],[]],
  ten [[],[[1,0],[0,0]],[[0,0],[0,1]],[],[],[],[]], mat [[1,0],[-1,0]]⟩
lemma o6_6 : t6_6.Ok := by
  decide +kernel
def t6_7 : Cert d6_7 d6_8 := ⟨mat [[1,1]], ten [[],[],[],[[0,-1],[0,0]],[[0,-1],[0,0]],[[0,0],[0,1]],[[1,0],[1,1]]],
  ten [[],[[1],[0]],[[0],[1]],[[1],[0]],[],[],[]],
  ten [[],[],[],[],[],[],[]], mat []⟩
lemma o6_7 : t6_7.Ok := by
  decide +kernel

lemma good0 : Good 6 d0_0 :=
  good_step o0_0 (good_step o0_1 (good_step o0_2 (good_step o0_3 (good_step o0_4 (good_step o0_5 (good_end (d := d0_6) rfl 0))))))
lemma good1 : Good 16 d1_0 :=
  good_step o1_0 (good_step o1_1 (good_step o1_2 (good_step o1_3 (good_step o1_4 (good_step o1_5 (good_step o1_6 (good_step o1_7 (good_step o1_8 (good_step o1_9 (good_step o1_10 (good_step o1_11 (good_step o1_12 (good_step o1_13 (good_step o1_14 (good_step o1_15 (good_end (d := d1_16) rfl 0))))))))))))))))
lemma good2 : Good 13 d2_0 :=
  good_step o2_0 (good_step o2_1 (good_step o2_2 (good_step o2_3 (good_step o2_4 (good_step o2_5 (good_step o2_6 (good_step o2_7 (good_step o2_8 (good_step o2_9 (good_step o2_10 (good_step o2_11 (good_step o2_12 (good_end (d := d2_13) rfl 0)))))))))))))
lemma good3 : Good 8 d3_0 :=
  good_step o3_0 (good_step o3_1 (good_step o3_2 (good_step o3_3 (good_step o3_4 (good_step o3_5 (good_step o3_6 (good_step o3_7 (good_end (d := d3_8) rfl 0))))))))
lemma good4 : Good 6 d4_0 :=
  good_step o4_0 (good_step o4_1 (good_step o4_2 (good_step o4_3 (good_step o4_4 (good_step o4_5 (good_end (d := d4_6) rfl 0))))))
lemma good5 : Good 8 d5_0 :=
  good_step o5_0 (good_step o5_1 (good_step o5_2 (good_step o5_3 (good_step o5_4 (good_step o5_5 (good_step o5_6 (good_step o5_7 (good_end (d := d5_8) rfl 0))))))))
lemma good6 : Good 8 d6_0 :=
  good_step o6_0 (good_step o6_1 (good_step o6_2 (good_step o6_3 (good_step o6_4 (good_step o6_5 (good_step o6_6 (good_step o6_7 (good_end (d := d6_8) rfl 0))))))))

lemma good_pd (i : Fin 7) : Good 16 (pd i) := by
  intro k hk
  fin_cases i
  · exact good0 k (by omega)
  · exact good1 k (by omega)
  · exact good2 k (by omega)
  · exact good3 k (by omega)
  · exact good4 k (by omega)
  · exact good5 k (by omega)
  · exact good6 k (by omega)


end Dat

end OMA.Dis


namespace OMA.Dis

open OMA.S_mo_423819

lemma indec_equiv {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (f : M ≃ₗ[A] N) (h : IsIndecomposable A M) : IsIndecomposable A N := by
  haveI := h.1
  refine ⟨f.symm.toEquiv.nontrivial, fun N₁ N₂ hc => ?_⟩
  let o : Submodule A N ≃o Submodule A M := Submodule.orderIsoMapComap f.symm
  rcases h.2 (o N₁) (o N₂) (o.isCompl hc) with h1 | h1
  · left; exact (map_eq_bot_iff o).1 h1
  · right; exact (map_eq_bot_iff o).1 h1

lemma inj_equiv {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (f : M ≃ₗ[A] N) (h : Module.Injective A M) : Module.Injective A N := by
  constructor
  intro X Y _ _ _ _ i hi g
  obtain ⟨k, hk⟩ := h.out i hi (f.symm.toLinearMap.comp g)
  exact ⟨f.toLinearMap.comp k, fun x => by simp [hk]⟩

lemma tau_equiv {A : Type} [Ring A] {k : ℕ} {X Y : ModuleCat.{0} A} (f : X ≃ₗ[A] Y)
    (h : TauInvVanishes A k X) : TauInvVanishes A k Y := by
  cases k with
  | zero => exact h
  | succ k =>
    rcases h with h | ⟨E, N, i, g, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hN⟩
    · exact Or.inl (inj_equiv f h)
    · refine Or.inr ⟨E, N, i.comp f.symm.toLinearMap, g, ⟨?_, ?_, h3, h4, indec_equiv f h5, h6, h7⟩, hN⟩
      · exact h1.comp f.symm.injective
      · rw [← h2]
        exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

lemma exists_unit_of_sum {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N] (hind : IsIndecomposable A N)
    {ι : Type} (s : Finset ι) (f : ι → Module.End A N) (h : IsUnit (∑ i ∈ s, f i)) :
    ∃ i ∈ s, IsUnit (f i) := by
  classical
  haveI := hind.1
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s ha ih =>
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_insert ha] at h
    refine MO259602.nonunit_add_nonunit K A hind (hcon a (Finset.mem_insert_self _ _)) (fun h' => ?_) h
    obtain ⟨i, hi, hi'⟩ := ih h'
    exact hcon i (Finset.mem_insert_of_mem hi) hi'

namespace Dat

open Alg

/-- the generator -/
def gg (i : Fin 7) : (pd i).Mo := (pd i).nu (0 : Fin 1)

lemma e_gg (i : Fin 7) : e i • gg i = gg i := (pd i).b_nu (0 : Fin 1)

lemma gen_gg (i : Fin 7) (x : (pd i).Mo) : ∃ a : Alg, x = a • gg i := by
  obtain ⟨r, rfl⟩ := (pd i).cl_surj x
  refine ⟨r (0 : Fin 1), ?_⟩
  rw [cl_eq]
  exact Fin.sum_univ_one _

lemma hom_gg (i : Fin 7) {Y : Type} [AddCommGroup Y] [Module Alg Y] (y : Y) (hy : e i • y = y) :
    ∃ φ : (pd i).Mo →ₗ[Alg] Y, φ (gg i) = y := by
  let π : (Fin (pd i).n → Alg) →ₗ[Alg] Y :=
    (LinearMap.toSpanSingleton Alg Y y).comp (LinearMap.proj (0 : Fin 1))
  have hk : W (pd i).b (pd i).F ≤ LinearMap.ker π := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact j.elim0
    · have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst hj
      change (Pi.single (0 : Fin 1) (1 - e i) : Fin 1 → Alg) 0 • y = 0
      rw [Pi.single_eq_same, sub_smul, one_smul, hy, sub_self]
  refine ⟨(W (pd i).b (pd i).F).liftQ π hk, ?_⟩
  change (Pi.single (0 : Fin 1) 1 : Fin 1 → Alg) 0 • y = y
  rw [Pi.single_eq_same, one_smul]

lemma e_mul_mul_e (i : Fin 7) (a : Alg) : e i * a * e i = a.val i i • e i := by
  refine ext' fun k l => ?_
  rw [val_mul_e, val_smul, val_e]
  simp only [val_e_mul]
  split_ifs <;> simp_all

lemma end_gg (i : Fin 7) (φ : (pd i).Mo →ₗ[Alg] (pd i).Mo) (h : ∀ x, φ (φ x) = φ x) :
    φ = 0 ∨ φ = LinearMap.id := by
  obtain ⟨a, ha⟩ := gen_gg i (φ (gg i))
  have h1 : φ (gg i) = (a.val i i) • gg i := by
    have h2 : φ (gg i) = (e i * a * e i) • gg i := by
      rw [mul_smul, mul_smul, e_gg, ← ha, ← map_smul, e_gg]
    rw [h2, e_mul_mul_e, smul_assoc, e_gg]
  have h3 : ∀ (r : ℚ) x, φ (r • x) = r • φ x := fun r x => (φ.restrictScalars ℚ).map_smul r x
  have h4 := h (gg i)
  rw [h1, h3, h1, ← sub_eq_zero, smul_smul, ← sub_smul] at h4
  have hz : φ (gg i) = 0 → φ = 0 := fun h0 => LinearMap.ext fun x => by
    obtain ⟨b, rfl⟩ := gen_gg i x
    rw [map_smul, h0]; simp
  rcases smul_eq_zero.1 h4 with h5 | h5
  · rcases mul_eq_zero.1 (show a.val i i * (a.val i i - 1) = 0 by linarith) with h6 | h6
    · left; exact hz (by rw [h1, h6, zero_smul])
    · right
      refine LinearMap.ext fun x => ?_
      obtain ⟨b, rfl⟩ := gen_gg i x
      rw [map_smul, h1, sub_eq_zero.1 h6, one_smul]; rfl
  · left; exact hz (by rw [h1, h5, smul_zero])

theorem proj_class {P : Type} [AddCommGroup P] [Module Alg P] [Module.Finite Alg P]
    (hP : Module.Projective Alg P) (hi : IsIndecomposable Alg P) :
    ∃ i, Nonempty (P ≃ₗ[Alg] (pd i).Mo) := by
  haveI := hi.1
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Alg P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hs' : ∀ x, π (s x) = x := fun x => LinearMap.congr_fun hs x
  choose p hp using fun ki : Fin n × Fin 7 =>
    hom_gg ki.2 (e ki.2 • π (Pi.single ki.1 1)) (by rw [← mul_smul, ee])
  let q : (ki : Fin n × Fin 7) → P →ₗ[Alg] (pd ki.2).Mo := fun ki =>
    (LinearMap.toSpanSingleton Alg _ (gg ki.2)).comp ((LinearMap.proj ki.1).comp s)
  have hq : ∀ ki x, q ki x = s x ki.1 • gg ki.2 := fun ki x => rfl
  have hsum : ∑ ki : Fin n × Fin 7, ((p ki).comp (q ki) : Module.End Alg P) = 1 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, hq, map_smul, hp]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.smul_sum, ← Finset.sum_smul, sum_e, one_smul]
    rw [Module.End.one_apply]
    conv_rhs => rw [← hs' x, pi_eq_sum_univ (s x), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  obtain ⟨ki, -, u, hu⟩ := exists_unit_of_sum (K := ℚ) hi Finset.univ
    (fun ki => ((p ki).comp (q ki) : Module.End Alg P)) (by rw [hsum]; exact isUnit_one)
  let v : Module.End Alg P := (u⁻¹ : (Module.End Alg P)ˣ).1
  have hv1 : ∀ x, p ki (q ki (v x)) = x := fun x => by
    have : (u : Module.End Alg P) * v = 1 := u.mul_inv
    rw [hu] at this
    exact LinearMap.congr_fun this x
  have hv2 : ∀ x, v (p ki (q ki x)) = x := fun x => by
    have : v * (u : Module.End Alg P) = 1 := u.inv_mul
    rw [hu] at this
    exact LinearMap.congr_fun this x
  refine ⟨ki.2, ?_⟩
  rcases end_gg ki.2 ((q ki).comp (v.comp (p ki))) (fun x => by
    simp only [LinearMap.comp_apply, hv2]) with h | h
  · exfalso
    obtain ⟨x, hx⟩ := exists_ne (0 : P)
    apply hx
    have := LinearMap.congr_fun h (q ki x)
    simp only [LinearMap.comp_apply, hv2, LinearMap.zero_apply] at this
    rw [← hv2 x, this]; simp
  · refine ⟨LinearEquiv.ofBijective (q ki) ⟨fun x y hxy => ?_, fun y => ⟨v (p ki y), ?_⟩⟩⟩
    · rw [← hv2 x, hxy, hv2]
    · exact LinearMap.congr_fun h y

end Dat

end OMA.Dis

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423819.main) := by
  intro h
  refine OMA.Dis.Fam.not_repFinite ((h ℚ OMA.Dis.Alg OMA.Dis.Alg.acyclic).2 ⟨16, by norm_num, ?_⟩)
  intro P h1 h2 h3
  obtain ⟨i, ⟨f⟩⟩ := OMA.Dis.Dat.proj_class h1 h3
  exact OMA.Dis.tau_equiv (X := ModuleCat.of OMA.Dis.Alg (OMA.Dis.Dat.pd i).Mo) (Y := P) f.symm
    (OMA.Dis.Dat.good_pd i 16 le_rfl (OMA.Dis.indec_equiv f h3))
