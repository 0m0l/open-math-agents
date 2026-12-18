/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit e687360496bbce412a635287a5c1d68221972e6c).
Proof from @apullin (PR #199395, commit df2c84acb980f518dfbac9bc7cbd23c5255c9c31).
Source: https://github.com/apullin/open-math-agents/blob/df2c84acb980f518dfbac9bc7cbd23c5255c9c31/proofs/mo-381291.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_381291

/- The proposed Radon-Hurwitz symmetry, MathOverflow 381291.
   Credit: @apullin.

   For the hidden pairing construction, see K. Y. Lam, Some new results on
   composition of quadratic forms, Invent. Math. 79 (1985), 467–474,
   doi:10.1007/BF01388517, and D. Shapiro, Compositions of Quadratic Forms,
   Chapter 15, especially Propositions 15.17 and 15.19. -/

namespace OMA.RadSym
open scoped RealInnerProductSpace Matrix
open Submodule

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev L2 (X Y : Type) := WithLp 2 (X × Y)

variable {X Y Z V U : Type}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

def sq (x : V) : ℝ := ⟪x, x⟫

theorem sq_nonneg (x : V) : 0 ≤ sq x := real_inner_self_nonneg

@[simp] theorem sq_eq_zero {x : V} : sq x = 0 ↔ x = 0 := inner_self_eq_zero

theorem sq_pos {x : V} (hx : x ≠ 0) : 0 < sq x :=
  lt_of_le_of_ne (sq_nonneg x) (Ne.symm (sq_eq_zero.not.mpr hx))

theorem sq_add (x y : V) : sq (x+y) = sq x + 2 * ⟪x,y⟫ + sq y := by
  simpa only [sq, real_inner_self_eq_norm_sq] using norm_add_sq_real x y

theorem sq_sub (x y : V) : sq (x-y) = sq x - 2 * ⟪x,y⟫ + sq y := by
  simpa only [sq, real_inner_self_eq_norm_sq] using norm_sub_sq_real x y

theorem sq_smul (a : ℝ) (x : V) : sq (a • x) = a^2 * sq x := by
  unfold sq
  rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  ring

theorem sq_l2 (x : L2 X Y) : sq x = sq x.ofLp.1 + sq x.ofLp.2 :=
  WithLp.prod_inner_apply x x

def NormedPair (f : X →ₗ[ℝ] Y →ₗ[ℝ] Z) : Prop :=
  ∀ x y, sq (f x y) = sq x * sq y

def Pair (r s n : ℕ) : Prop :=
  ∃ f : E r →ₗ[ℝ] E s →ₗ[ℝ] E n, NormedPair f

theorem normedPair_injective {f : X →ₗ[ℝ] Y →ₗ[ℝ] Z} (hf : NormedPair f)
    {x : X} (hx : x ≠ 0) : Function.Injective (f x) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro y hy
  have := hf x y
  rw [LinearMap.mem_ker.mp hy] at this
  have hz : sq (0 : Z) = 0 := sq_eq_zero.mpr rfl
  rw [hz, eq_comm, mul_eq_zero, sq_eq_zero, sq_eq_zero] at this
  exact this.resolve_left hx

theorem sq_map_eq (f : X →ₗ[ℝ] Y) {c : ℝ} (hf : ∀ x, sq (f x) = c * sq x)
    (x y : X) : ⟪f x, f y⟫ = c * ⟪x, y⟫ := by
  have h := hf (x+y)
  rw [map_add, sq_add, sq_add, hf, hf] at h
  linarith

theorem exists_sq_one (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Nontrivial X] : ∃ x : X, sq x = 1 := by
  obtain ⟨x, hx⟩ := exists_norm_eq X (show (0 : ℝ) ≤ 1 from zero_le_one)
  exact ⟨x, by simp [sq, hx]⟩

theorem ne_zero_of_sq_one {x : X} (h : sq x = 1) : x ≠ 0 := by
  intro hx
  simp [hx, sq] at h

def hopf (f : X →ₗ[ℝ] Y →ₗ[ℝ] Z) :
    L2 X Y →ₗ[ℝ] L2 X Y →ₗ[ℝ] L2 ℝ Z :=
  LinearMap.mk₂ ℝ (fun v w => WithLp.toLp 2
    (⟪v.ofLp.1, w.ofLp.1⟫ - ⟪v.ofLp.2, w.ofLp.2⟫,
      f v.ofLp.1 w.ofLp.2 + f w.ofLp.1 v.ofLp.2))
    (by
      intro a b c
      apply WithLp.ofLp_injective
      apply Prod.ext <;>
        simp [inner_add_left, add_sub_add_comm, add_add_add_comm])
    (by
      intro a b c
      apply WithLp.ofLp_injective
      apply Prod.ext <;>
        simp [inner_smul_left, mul_sub, smul_add])
    (by
      intro a b c
      apply WithLp.ofLp_injective
      apply Prod.ext <;>
        simp [inner_add_right, add_sub_add_comm, add_add_add_comm])
    (by
      intro a b c
      apply WithLp.ofLp_injective
      apply Prod.ext <;>
        simp [inner_smul_right, mul_sub, smul_add])

theorem hopf_symm (f : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (v w : L2 X Y) :
    hopf f v w = hopf f w v := by
  change WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _)
  congr 1
  apply Prod.ext
  · exact congrArg₂ (· - ·) (real_inner_comm _ _) (real_inner_comm _ _)
  · exact add_comm _ _

theorem hopf_diag (f : X →ₗ[ℝ] Y →ₗ[ℝ] Z) (v : L2 X Y) :
    (hopf f v v).ofLp =
      (sq v.ofLp.1 - sq v.ofLp.2, (2 : ℝ) • f v.ofLp.1 v.ofLp.2) := by
  apply Prod.ext
  · rfl
  · exact (two_smul ℝ _).symm

theorem hopf_sq {f : X →ₗ[ℝ] Y →ₗ[ℝ] Z} (hf : NormedPair f) (v : L2 X Y) :
    sq (hopf f v v) = sq v ^ 2 := by
  rw [sq_l2, sq_l2, hopf_diag]
  dsimp only
  rw [sq_smul, hf]
  have hr (a : ℝ) : sq a = a^2 := by
    simp [sq, pow_two]
  rw [hr]
  ring

def fiberForm (B : V →ₗ[ℝ] V →ₗ[ℝ] U) (q : U) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ⟪x,y⟫ - ⟪q,B x y⟫)
    (by intros; simp [inner_add_left, inner_add_right, add_sub_add_comm])
    (by intros; simp [inner_smul_left, inner_smul_right, mul_sub])
    (by intros; simp [inner_add_right, add_sub_add_comm])
    (by intros; simp [inner_smul_right, mul_sub])

def fiber (B : V →ₗ[ℝ] V →ₗ[ℝ] U) (q : U) : Submodule ℝ V :=
  LinearMap.ker (fiberForm B q)

theorem fiber_mem {B : V →ₗ[ℝ] V →ₗ[ℝ] U} {q : U} {x : V} :
    x ∈ fiber B q ↔ ∀ y, ⟪x,y⟫ = ⟪q,B x y⟫ := by
  change fiberForm B q x = 0 ↔ _
  rw [LinearMap.ext_iff]
  simp [fiberForm, sub_eq_zero]

theorem fiberForm_nonneg {B : V →ₗ[ℝ] V →ₗ[ℝ] U} {q : U}
    (hq : sq q = 1) (hB : ∀ x, sq (B x x) = sq x ^ 2) (x : V) :
    0 ≤ fiberForm B q x x := by
  change 0 ≤ sq x - ⟪q, B x x⟫
  have hq' : ‖q‖ = 1 := by
    rw [sq, real_inner_self_eq_norm_sq] at hq
    nlinarith [norm_nonneg q]
  have hx' : ‖B x x‖ = sq x := by
    have h := hB x
    rw [sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (B x x), sq_nonneg x]
  have h := real_inner_le_norm q (B x x)
  rw [hq', hx', one_mul] at h
  linarith

theorem mem_ker_of_nonneg {F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hF : ∀ x y, F x y = F y x) (hn : ∀ x, 0 ≤ F x x) {x : V}
    (hx : F x x = 0) : x ∈ LinearMap.ker F := by
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  intro y
  change F x y = 0
  by_contra h
  let t := -(F y y + 1) / (2 * F x y)
  have ht : t * (2 * F x y) = -(F y y + 1) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)
  have hh := hn (t • x + y)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hx, hF y x] at hh
  linarith

theorem mem_fiber_iff {B : V →ₗ[ℝ] V →ₗ[ℝ] U} {q : U}
    (hq : sq q = 1) (hB : ∀ x, sq (B x x) = sq x ^ 2)
    (hs : ∀ x y, B x y = B y x) (x : V) :
    x ∈ fiber B q ↔ B x x = sq x • q := by
  constructor
  · intro hx
    have hh := fiber_mem.mp hx x
    apply sub_eq_zero.mp
    apply sq_eq_zero.mp
    rw [sq_sub, hB, sq_smul, hq, inner_smul_right, real_inner_comm q (B x x)]
    rw [← hh]
    unfold sq
    ring
  · intro hx
    apply mem_ker_of_nonneg (F := fiberForm B q) (fun a b => ?_) (fiberForm_nonneg hq hB)
    · change sq x - ⟪q,B x x⟫ = 0
      rw [hx, inner_smul_right]
      change sq x - sq x * sq q = 0
      rw [hq, mul_one, sub_self]
    · change ⟪a,b⟫ - ⟪q,B a b⟫ = ⟪b,a⟫ - ⟪q,B b a⟫
      rw [hs a b, real_inner_comm a b]

theorem hidden_sq {B : V →ₗ[ℝ] V →ₗ[ℝ] U} {q : U}
    (hq : sq q = 1) (hB : ∀ x, sq (B x x) = sq x ^ 2)
    (hs : ∀ x y, B x y = B y x) (x : fiber B q) (y : (fiber B q)ᗮ) :
    2 * sq (B x y) = sq (x : V) * (sq (y : V) - ⟪q,B y y⟫) := by
  have hh := (mem_fiber_iff hq hB hs (x : V)).mp x.property
  have ho := (Submodule.mem_orthogonal (K := fiber B q) (y : V)).mp
    y.property x x.property
  have hp := hB ((x : V) + (y : V))
  have hm := hB ((x : V) - (y : V))
  have hpB : B ((x : V) + (y : V)) ((x : V) + (y : V)) =
      (sq (x : V) • q + B y y) + (2 : ℝ) • B x y := by
    simp only [map_add, LinearMap.add_apply, hh, hs (y : V) (x : V), two_smul]
    abel
  have hmB : B ((x : V) - (y : V)) ((x : V) - (y : V)) =
      (sq (x : V) • q + B y y) - (2 : ℝ) • B x y := by
    simp only [map_sub, LinearMap.sub_apply, hh, hs (y : V) (x : V), two_smul]
    abel
  rw [hpB, sq_add (x : V), ho] at hp
  rw [hmB, sq_sub (x : V), ho] at hm
  rw [sq_add] at hp
  rw [sq_sub] at hm
  simp only [sq_add (sq (x : V) • q), sq_smul, hq, inner_smul_left,
    RCLike.conj_to_real] at hp hm
  nlinarith only [hp, hm, hB (y : V)]

theorem pair_of_finrank [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [FiniteDimensional ℝ Z] {r s n : ℕ}
    (hr : Module.finrank ℝ X = r) (hs : Module.finrank ℝ Y = s)
    (hn : Module.finrank ℝ Z = n) {f : X →ₗ[ℝ] Y →ₗ[ℝ] Z}
    (hf : NormedPair f) : Pair r s n := by
  subst r; subst s; subst n
  let ex := (stdOrthonormalBasis ℝ X).repr
  let ey := (stdOrthonormalBasis ℝ Y).repr
  let ez := (stdOrthonormalBasis ℝ Z).repr
  refine ⟨LinearMap.mk₂ ℝ (fun x y => ez (f (ex.symm x) (ey.symm y))) ?_ ?_ ?_ ?_, ?_⟩
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intro x y
    change sq (ez (f (ex.symm x) (ey.symm y))) = sq x * sq y
    simpa [sq, LinearIsometryEquiv.inner_map_map] using hf (ex.symm x) (ey.symm y)

/- Polarize the spherical quadratic map along a fiber, as in the
   hidden normed pairings of Lam and Yiu (Shapiro, Proposition 15.17). -/
theorem hiddenPair [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] U} {q : U} {n : ℕ}
    (hq : sq q = 1) (hU : Module.finrank ℝ U = n + 1)
    (hB : ∀ x, sq (B x x) = sq x ^ 2) (hs : ∀ x y, B x y = B y x)
    [Nontrivial ↥(fiber B q)] :
    Pair (Module.finrank ℝ ↥(fiber B q)) (Module.finrank ℝ ↥(fiber B q)ᗮ) n := by
  let W := fiber B q
  let T := (ℝ ∙ q)ᗮ
  obtain ⟨e, he⟩ := exists_sq_one W
  have he' : sq (e : V) = 1 := he
  let L : Wᗮ →ₗ[ℝ] U := (B e).comp Wᗮ.subtype
  have hLy (y : Wᗮ) : 2 * sq (L y) = sq (y : V) - ⟪q, B y y⟫ := by
    change 2 * sq (B (e : V) (y : V)) = _
    simpa only [he', one_mul] using hidden_sq hq hB hs e y
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hz : sq (L y) = 0 := sq_eq_zero.mpr (LinearMap.mem_ker.mp hy)
    have ht := hLy y
    rw [hz, mul_zero] at ht
    have hmem : (y : V) ∈ W := by
      apply mem_ker_of_nonneg (F := fiberForm B q) (fun a b => ?_) (fiberForm_nonneg hq hB)
      · exact ht.symm
      · change ⟪a,b⟫ - ⟪q,B a b⟫ = ⟪b,a⟫ - ⟪q,B b a⟫
        rw [hs a b, real_inner_comm a b]
    apply Subtype.ext
    apply sq_eq_zero.mp
    exact (Submodule.mem_orthogonal (K := W) (y : V)).mp y.property y hmem
  let eL := LinearEquiv.ofInjective L hL
  have hrange : Module.finrank ℝ ↥L.range = Module.finrank ℝ ↥Wᗮ := eL.finrank_eq.symm
  let : Fact (Module.finrank ℝ U = n + 1) := ⟨hU⟩
  have hT : Module.finrank ℝ T = n :=
    Submodule.finrank_orthogonal_span_singleton (ne_zero_of_sq_one hq)
  have hcod (x : W) (y : Wᗮ) : B x y ∈ T := by
    apply (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
    rw [← fiber_mem.mp x.property y]
    exact (Submodule.mem_orthogonal (K := W) (y : V)).mp y.property x x.property
  let g : W →ₗ[ℝ] L.range →ₗ[ℝ] T :=
    LinearMap.mk₂ ℝ (fun x y => ⟨B x (eL.symm y : Wᗮ), hcod x _⟩)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
  apply pair_of_finrank rfl hrange hT (f := g)
  intro x y
  change sq (B x (eL.symm y : Wᗮ)) = sq (x : V) * sq (y : U)
  have hl : L (eL.symm y) = (y : U) :=
    congrArg Subtype.val (eL.apply_symm_apply y)
  have hh := hidden_sq hq hB hs x (eL.symm y)
  rw [← hLy (eL.symm y), hl] at hh
  linarith only [hh]

def equator (c : Z) : L2 ℝ Z := WithLp.toLp 2 (0, c)

@[simp] theorem sq_equator (c : Z) : sq (equator c) = sq c := by
  rw [sq_l2]
  change sq (0 : ℝ) + sq c = _
  simp [sq]

theorem hopf_fiber_mem {f : X →ₗ[ℝ] Y →ₗ[ℝ] Z} (hf : NormedPair f) {c : Z}
    (hc : sq c = 1) (w : L2 X Y) :
    w ∈ fiber (hopf f) (equator c) ↔
      sq w.ofLp.1 = sq w.ofLp.2 ∧ f w.ofLp.1 w.ofLp.2 = sq w.ofLp.1 • c := by
  rw [mem_fiber_iff (by simpa using hc) (hopf_sq hf) (hopf_symm f)]
  constructor
  · intro hw
    have h := congrArg WithLp.ofLp hw
    rw [hopf_diag, sq_l2] at h
    have h1 : sq w.ofLp.1 - sq w.ofLp.2 = 0 := by
      simpa [equator] using congrArg Prod.fst h
    refine ⟨sub_eq_zero.mp h1, ?_⟩
    have h2 : (2 : ℝ) • f w.ofLp.1 w.ofLp.2 = (sq w.ofLp.1 + sq w.ofLp.2) • c :=
      congrArg Prod.snd h
    rw [← sub_eq_zero.mp h1, ← two_mul, mul_smul] at h2
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h2
  · rintro ⟨h1, h2⟩
    apply WithLp.ofLp_injective
    rw [hopf_diag, sq_l2]
    apply Prod.ext
    · change sq w.ofLp.1 - sq w.ofLp.2 = (sq w.ofLp.1 + sq w.ofLp.2) * 0
      rw [h1, sub_self, mul_zero]
    · change (2 : ℝ) • f w.ofLp.1 w.ofLp.2 = (sq w.ofLp.1 + sq w.ofLp.2) • c
      rw [h2, ← h1, ← two_mul, mul_smul]

theorem finrank_l2 [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] :
    Module.finrank ℝ (L2 X Y) = Module.finrank ℝ X + Module.finrank ℝ Y :=
  (WithLp.linearEquiv 2 ℝ (X × Y)).finrank_eq.trans Module.finrank_prod

theorem pair_s_le {r s n : ℕ} (hr : 0 < r) (hp : Pair r s n) : s ≤ n := by
  obtain ⟨f, hf⟩ := hp
  let x := EuclideanSpace.single (⟨0, hr⟩ : Fin r) (1 : ℝ)
  have hx : sq x = 1 := by simp [x, sq]
  simpa only [finrank_euclideanSpace_fin] using
    LinearMap.finrank_le_finrank_of_injective (normedPair_injective hf (ne_zero_of_sq_one hx))

/- For fixed total input dimension, a pairing with smallest first input has
   a common range for all nonzero first inputs. This is the compression
   argument behind Shapiro, Proposition 15.19. -/
theorem pair_compress {N n r : ℕ} (hr : 0 < r) (hrs : r ≤ N - r)
    (hp : Pair r (N-r) n) :
    ∃ a b, a + b = N ∧ 0 < a ∧ a ≤ b ∧ b ≤ n ∧ Pair a b b := by
  let P := fun a => 0 < a ∧ a ≤ N - a ∧ Pair a (N-a) n
  have hex : ∃ a, P a := ⟨r, hr, hrs, hp⟩
  classical
  let a := Nat.find hex
  let b := N - a
  obtain ⟨ha, hab, f, hf⟩ : 0 < a ∧ a ≤ b ∧ Pair a b n := Nat.find_spec hex
  have haN : a ≤ N := by omega
  have habN : a + b = N := by omega
  have hbn : b ≤ n := pair_s_le ha ⟨f, hf⟩
  let : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  obtain ⟨x₀, hx₀⟩ := exists_sq_one (E a)
  have hx₀' := ne_zero_of_sq_one hx₀
  let R := (f x₀).range
  have hR (x : E a) (hx : x ≠ 0) : Module.finrank ℝ ↥(f x).range = b := by
    simpa only [finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_of_inj (normedPair_injective hf hx)
  have hrange (x : E a) (hx : x ≠ 0) : (f x).range = R := by
    symm
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [hR x hx, hR x₀ hx₀'])
    rintro z ⟨y, rfl⟩
    by_cases hy₀ : y = 0
    · simp [hy₀]
    have hyN : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
    let y₀ := ‖y‖⁻¹ • y
    have hy : sq y₀ = 1 := by
      simp [y₀, sq, norm_smul, inv_mul_cancel₀ hyN]
    let c := f x₀ y₀
    have hc : sq c = 1 := by rw [show sq c = _ from hf x₀ y₀, hx₀, hy, one_mul]
    let q := equator c
    let W := fiber (hopf f) q
    let w₀ : L2 (E a) (E b) := WithLp.toLp 2 (x₀, y₀)
    have hw₀ : w₀ ∈ W := (hopf_fiber_mem hf hc w₀).mpr
      ⟨hx₀.trans hy.symm, by change c = sq x₀ • c; rw [hx₀, one_smul]⟩
    have hw₀' : (⟨w₀, hw₀⟩ : W) ≠ 0 := by
      intro h
      exact hx₀' (congrArg (fun w : W => (w : L2 (E a) (E b)).ofLp.1) h)
    let : Nontrivial W := nontrivial_of_ne _ _ hw₀'
    have hWp : 0 < Module.finrank ℝ W := Module.finrank_pos
    have hUV : Module.finrank ℝ (L2 (E a) (E b)) = N := by
      rw [finrank_l2, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, habN]
    have hUT : Module.finrank ℝ (L2 ℝ (E n)) = n + 1 := by
      rw [finrank_l2, Module.finrank_self, finrank_euclideanSpace_fin, Nat.add_comm]
    let p : W →ₗ[ℝ] E a :=
      (LinearMap.fst ℝ (E a) (E b)).comp
        ((WithLp.linearEquiv 2 ℝ (E a × E b)).toLinearMap.comp W.subtype)
    have hpw (w : W) : p w = (w : L2 (E a) (E b)).ofLp.1 := rfl
    have hp_inj : Function.Injective p := by
      apply LinearMap.ker_eq_bot.mp
      rw [Submodule.eq_bot_iff]
      intro w hw
      have h1 := LinearMap.mem_ker.mp hw
      rw [hpw] at h1
      have hh := (hopf_fiber_mem hf hc (w : L2 (E a) (E b))).mp w.property
      rw [h1, sq_eq_zero.mpr rfl, eq_comm, sq_eq_zero] at hh
      apply Subtype.ext
      apply WithLp.ofLp_injective
      exact Prod.ext h1 hh.1
    have hWa : Module.finrank ℝ W ≤ a := by
      simpa only [finrank_euclideanSpace_fin] using
        LinearMap.finrank_le_finrank_of_injective hp_inj
    have hWsum := W.finrank_add_finrank_orthogonal.trans hUV
    have hhidden : Pair (Module.finrank ℝ W) (N - Module.finrank ℝ W) n := by
      have hh : N - Module.finrank ℝ W = Module.finrank ℝ ↥Wᗮ := by omega
      rw [hh]
      exact hiddenPair (by simpa [q] using hc) hUT (hopf_sq hf) (hopf_symm f)
    have haW : a ≤ Module.finrank ℝ W :=
      Nat.find_min' hex ⟨hWp, by omega, hhidden⟩
    have hp_surj : Function.Surjective p :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_euclideanSpace_fin]; omega)).mp hp_inj
    obtain ⟨w, hw⟩ := hp_surj x
    have hw' := ((hopf_fiber_mem hf hc (w : L2 (E a) (E b))).mp w.property).2
    rw [← hpw, hw] at hw'
    have hcx : c ∈ (f x).range := by
      refine ⟨(sq x)⁻¹ • (w : L2 (E a) (E b)).ofLp.2, ?_⟩
      rw [map_smul, hw', smul_smul, inv_mul_cancel₀ (ne_of_gt (sq_pos hx)), one_smul]
    have hz : f x₀ y = ‖y‖ • c := by
      rw [show c = f x₀ (‖y‖⁻¹ • y) from rfl, map_smul, smul_smul,
        mul_inv_cancel₀ hyN, one_smul]
    rw [hz]
    exact Submodule.smul_mem _ _ hcx
  have hmem (x : E a) (y : E b) : f x y ∈ R := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [← hrange x hx]
      exact LinearMap.mem_range_self (f x) y
  let F : E a →ₗ[ℝ] E b →ₗ[ℝ] R :=
    LinearMap.mk₂ ℝ (fun x y => ⟨f x y, hmem x y⟩)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
  exact ⟨a, b, habN, ha, hab, hbn,
    pair_of_finrank finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      (hR x₀ hx₀') (f := F) hf⟩

/- Each commuting involution halves the dimension. Its partner exchanges
   the two eigenspaces and preserves the other splittings. -/
theorem pow_two_dvd_of_involutions (k : ℕ) :
    ∀ {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
      (A B : Fin k → Module.End ℂ D),
      (∀ i, A i * A i = 1) → (∀ i, B i * B i = 1) →
      (∀ i j, i ≠ j → A i * A j = A j * A i) →
      (∀ i j, i ≠ j → A i * B j = B j * A i) →
      (∀ i, A i * B i = -(B i * A i)) →
      2 ^ k ∣ Module.finrank ℂ D := by
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro D _ _ _ A B hA hB hAA hAB hAnti
    let a := A 0
    let b := B 0
    let P : Submodule ℂ D := LinearMap.ker (a - 1)
    let M : Submodule ℂ D := LinearMap.ker (a + 1)
    have memP (x : D) : x ∈ P ↔ a x = x := by
      change (a - 1) x = 0 ↔ _
      simp [sub_eq_zero]
    have memM (x : D) : x ∈ M ↔ a x = -x := by
      change (a + 1) x = 0 ↔ _
      simp [eq_neg_iff_add_eq_zero]
    have ha (x : D) : a (a x) = x := DFunLike.congr_fun (hA 0) x
    have hb (x : D) : b (b x) = x := DFunLike.congr_fun (hB 0) x
    have hab (x : D) : a (b x) = -b (a x) := DFunLike.congr_fun (hAnti 0) x
    have hMP (x : D) (hx : x ∈ M) : b x ∈ P := by
      rw [memP, hab, (memM x).mp hx, map_neg, neg_neg]
    have hPM (x : D) (hx : x ∈ P) : b x ∈ M := by
      rw [memM, hab, (memP x).mp hx]
    let e : M ≃ₗ[ℂ] P :=
      { toLinearMap := b.restrict hMP
        invFun := fun x => ⟨b x, hPM x x.property⟩
        left_inv := fun x => Subtype.ext (hb x)
        right_inv := fun x => Subtype.ext (hb x) }
    have hrange : LinearMap.range (a + 1) = P := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rw [memP]
        change a (a y + y) = a y + y
        rw [map_add, ha, add_comm]
      · intro hx
        have he := (memP x).mp hx
        refine ⟨(1 / 2 : ℂ) • x, ?_⟩
        change a ((1 / 2 : ℂ) • x) + (1 / 2 : ℂ) • x = x
        rw [map_smul, he, ← add_smul]
        norm_num
    have hD := (a + 1).finrank_range_add_finrank_ker
    change Module.finrank ℂ ↥(LinearMap.range (a + 1)) + Module.finrank ℂ M = _ at hD
    rw [hrange, e.finrank_eq] at hD
    have zero_ne (i : Fin k) : (0 : Fin (k + 1)) ≠ i.succ := by
      intro h
      have he := congrArg Fin.val h
      simp at he
    have succ_ne {i j : Fin k} (hij : i ≠ j) : i.succ ≠ j.succ := by
      intro h
      apply hij
      apply Fin.ext
      have he := congrArg Fin.val h
      simpa using he
    have hAP (i : Fin k) (x : D) (hx : x ∈ P) : A i.succ x ∈ P := by
      rw [memP]
      have he : a (A i.succ x) = A i.succ (a x) :=
        DFunLike.congr_fun (hAA 0 i.succ (zero_ne i)) x
      rwa [(memP x).mp hx] at he
    have hBP (i : Fin k) (x : D) (hx : x ∈ P) : B i.succ x ∈ P := by
      rw [memP]
      have he : a (B i.succ x) = B i.succ (a x) :=
        DFunLike.congr_fun (hAB 0 i.succ (zero_ne i)) x
      rwa [(memP x).mp hx] at he
    let A' (i : Fin k) : Module.End ℂ P := (A i.succ).restrict (hAP i)
    let B' (i : Fin k) : Module.End ℂ P := (B i.succ).restrict (hBP i)
    have hdiv := ih A' B'
      (fun i => LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (hA i.succ) (x : D)))
      (fun i => LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (hB i.succ) (x : D)))
      (fun i j hij => LinearMap.ext fun x =>
        Subtype.ext (DFunLike.congr_fun (hAA i.succ j.succ (succ_ne hij)) (x : D)))
      (fun i j hij => LinearMap.ext fun x =>
        Subtype.ext (DFunLike.congr_fun (hAB i.succ j.succ (succ_ne hij)) (x : D)))
      (fun i => LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun (hAnti i.succ) (x : D)))
    rw [pow_succ', ← hD, ← two_mul]
    exact Nat.mul_dvd_mul_left 2 hdiv

theorem commute_product_of_anticommute {R : Type} [Ring R] (x y z : R)
    (hy : x * y = -(y * x)) (hz : x * z = -(z * x)) :
    Commute x (y * z) := by
  change x * (y * z) = (y * z) * x
  rw [← mul_assoc, hy, neg_mul, mul_assoc, hz, mul_neg, neg_neg, mul_assoc]

/- Complexify the Clifford generators and pair them up into involutions. -/
theorem pow_two_dvd_of_clifford {D : Type} [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] (k : ℕ) (J : Fin (2*k) → Module.End ℂ D)
    (hJ : ∀ i, J i * J i = -1)
    (hanti : ∀ i j, i ≠ j → J i * J j = -(J j * J i)) :
    2 ^ k ∣ Module.finrank ℂ D := by
  let e (i : Fin k) : Fin (2*k) := ⟨2*i.val, by omega⟩
  let o (i : Fin k) : Fin (2*k) := ⟨2*i.val+1, by omega⟩
  have heo (i j : Fin k) : e i ≠ o j := by
    intro h
    have := congrArg Fin.val h
    dsimp [e, o] at this
    omega
  have hee {i j : Fin k} (h : i ≠ j) : e i ≠ e j := by
    intro h'
    apply h
    apply Fin.ext
    have := congrArg Fin.val h'
    dsimp [e] at this
    omega
  have hoo {i j : Fin k} (h : i ≠ j) : o i ≠ o j := by
    intro h'
    apply h
    apply Fin.ext
    have := congrArg Fin.val h'
    dsimp [o] at this
    omega
  let K (i : Fin k) := J (e i) * J (o i)
  have hKK (i : Fin k) : K i * K i = -1 := by
    change (J (e i) * J (o i)) * (J (e i) * J (o i)) = -1
    calc
      _ = J (e i) * (J (o i) * J (e i)) * J (o i) := by simp only [mul_assoc]
      _ = -((J (e i) * J (e i)) * (J (o i) * J (o i))) := by
        rw [hanti _ _ (heo i i).symm, mul_neg, neg_mul]; simp only [mul_assoc]
      _ = -1 := by simp [hJ]
  have hKe (i : Fin k) : K i * J (e i) = -(J (e i) * K i) := by
    change (J (e i) * J (o i)) * J (e i) = -(J (e i) * (J (e i) * J (o i)))
    rw [mul_assoc, hanti _ _ (heo i i).symm, mul_neg]
  have hKComm (l : Fin (2*k)) (j : Fin k) (he : l ≠ e j) (ho : l ≠ o j) :
      Commute (J l) (K j) :=
    commute_product_of_anticommute _ _ _ (hanti _ _ he) (hanti _ _ ho)
  let A (i : Fin k) := Complex.I • K i
  let B (i : Fin k) := Complex.I • J (e i)
  have hsmul (x y : Module.End ℂ D) :
      (Complex.I • x) * (Complex.I • y) = -(x * y) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul]
  apply pow_two_dvd_of_involutions k A B
  · intro i
    change (Complex.I • K i) * (Complex.I • K i) = 1
    rw [hsmul, hKK, neg_neg]
  · intro i
    change (Complex.I • J (e i)) * (Complex.I • J (e i)) = 1
    rw [hsmul, hJ, neg_neg]
  · intro i j hij
    change (Complex.I • K i) * (Complex.I • K j) =
      (Complex.I • K j) * (Complex.I • K i)
    have h := (hKComm (e i) j (hee hij) (heo i j)).mul_left
      (hKComm (o i) j (heo j i).symm (hoo hij))
    rw [hsmul, hsmul, show K i * K j = K j * K i from h]
  · intro i j hij
    change (Complex.I • K i) * (Complex.I • J (e j)) =
      (Complex.I • J (e j)) * (Complex.I • K i)
    rw [hsmul, hsmul, (hKComm (e j) i (hee hij.symm) (heo j i)).symm.eq]
  · intro i
    change (Complex.I • K i) * (Complex.I • J (e i)) =
      -((Complex.I • J (e i)) * (Complex.I • K i))
    rw [hsmul, hsmul, hKe]

def complexEnd (s : ℕ) : Module.End ℝ (E s) →+* Module.End ℂ (Fin s → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin s)).toRingEquiv.toRingHom.comp
    ((Complex.ofRealHom.mapMatrix).comp
      (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin s) ℝ).toBasis).symm.toRingEquiv.toRingHom)

theorem square_pair_dvd {r s k : ℕ} (hk : 2*k+1 ≤ r) (h : Pair r s s) :
    2^k ∣ s := by
  obtain ⟨f, hf⟩ := h
  let i₀ : Fin r := ⟨0, by omega⟩
  let idx (i : Fin (2*k)) : Fin r := ⟨i.val+1, by omega⟩
  let u (i : Fin r) : E r := EuclideanSpace.single i 1
  have hunit (i : Fin r) : sq (u i) = 1 := by
    simp [sq, u]
  have horth {i j : Fin r} (hij : i ≠ j) : ⟪u i, u j⟫ = 0 := by
    simp [u, EuclideanSpace.inner_single_left, hij]
  let f₀ := f (u i₀)
  have hI : Function.Injective f₀ := normedPair_injective hf (ne_zero_of_sq_one (hunit i₀))
  let iso := LinearIsometryEquiv.ofSurjective
    (f₀.isometryOfInner (fun x y => by
      rw [sq_map_eq f₀ (hf (u i₀)) x y, hunit, one_mul]))
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hI)
  let g : E r →ₗ[ℝ] Module.End ℝ (E s) :=
    LinearMap.mk₂ ℝ (fun x y => iso.symm (f x y))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have hg : NormedPair g := by
    intro x y
    change sq (iso.symm (f x y)) = _
    simpa only [sq, LinearIsometryEquiv.inner_map_map] using hf x y
  have hg₀ : g (u i₀) = 1 := by
    apply LinearMap.ext
    intro y
    exact iso.symm_apply_apply y
  have hAdj (x : E r) : (LinearMap.adjoint (g x)) * g x =
      sq x • (1 : Module.End ℝ (E s)) := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro z
    change ⟪z, (LinearMap.adjoint (g x)) (g x y)⟫ = ⟪z, sq x • y⟫
    rw [LinearMap.adjoint_inner_right, sq_map_eq (g x) (hg x), inner_smul_right]
  have hCross (x y : E r) (hxy : ⟪x,y⟫ = 0) :
      (LinearMap.adjoint (g x)) * g y + (LinearMap.adjoint (g y)) * g x = 0 := by
    have hc := hAdj (x+y)
    rw [map_add, map_add, add_mul, mul_add, mul_add, hAdj x, hAdj y,
      sq_add, hxy, mul_zero, add_zero, add_smul] at hc
    calc
      _ = ((sq x • (1 : Module.End ℝ (E s)) + LinearMap.adjoint (g x) * g y) +
          (LinearMap.adjoint (g y) * g x + sq y • 1)) - (sq x • 1 + sq y • 1) := by abel
      _ = 0 := by rw [hc, sub_self]
  let T (i : Fin (2*k)) := g (u (idx i))
  have hSkew (i : Fin (2*k)) : LinearMap.adjoint (T i) = -(T i) := by
    have hne : i₀ ≠ idx i := by
      intro h'
      have := congrArg Fin.val h'
      dsimp [i₀, idx] at this
      omega
    have h' := hCross (u i₀) (u (idx i)) (horth hne)
    rw [hg₀, show LinearMap.adjoint (1 : Module.End ℝ (E s)) = 1 from LinearMap.adjoint_id,
      one_mul, mul_one] at h'
    exact eq_neg_of_add_eq_zero_right h'
  have hT (i : Fin (2*k)) : T i * T i = -1 := by
    have h' := hAdj (u (idx i))
    change LinearMap.adjoint (T i) * T i = _ at h'
    rw [hSkew, neg_mul, hunit, one_smul] at h'
    exact neg_eq_iff_eq_neg.mp h'
  have hAnti (i j : Fin (2*k)) (hij : i ≠ j) : T i * T j = -(T j * T i) := by
    have hij' : idx i ≠ idx j := by
      intro h'
      apply hij
      apply Fin.ext
      have := congrArg Fin.val h'
      dsimp [idx] at this
      omega
    have h' := hCross (u (idx i)) (u (idx j)) (horth hij')
    change LinearMap.adjoint (T i) * T j + LinearMap.adjoint (T j) * T i = 0 at h'
    rw [hSkew, hSkew, neg_mul, neg_mul, ← neg_add, neg_eq_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'
  have h' := pow_two_dvd_of_clifford k (fun i => complexEnd s (T i))
    (fun i => by rw [← map_mul, hT, map_neg, map_one])
    (fun i j hij => by rw [← map_mul (complexEnd s), ← map_mul (complexEnd s), hAnti i j hij, map_neg])
  simpa using h'

theorem no_pair_16_16_23 : ¬ Pair 16 16 23 := by
  intro h
  obtain ⟨a, b, hsum, ha, hab, hb, hp⟩ :=
    pair_compress (N := 32) (r := 16) (by decide) (by decide) (by exact h)
  have ha9 : 2 * 4 + 1 ≤ a := by omega
  have h16 := square_pair_dvd ha9 hp
  norm_num at h16
  have hb16 : b = 16 := by
    rw [Nat.dvd_iff_mod_eq_zero] at h16
    omega
  have ha16 : a = 16 := by omega
  have h32 := square_pair_dvd (k := 5) (by omega) hp
  norm_num [hb16] at h32

open OMA.S_mo_381291

def dimensionSet (m n : ℕ) : Set ℕ :=
  {d | ∃ W : Submodule ℝ (Matrix (Fin m) (Fin n) ℝ),
    (W : Set (Matrix (Fin m) (Fin n) ℝ)) ⊆ Q m n ∧ Module.finrank ℝ W = d}

theorem dimensionSet_bdd (m n : ℕ) : BddAbove (dimensionSet m n) := by
  refine ⟨Module.finrank ℝ (Matrix (Fin m) (Fin n) ℝ), ?_⟩
  rintro d ⟨W, _, rfl⟩
  exact W.finrank_le

theorem dimensionSet_nonempty (m n : ℕ) : (dimensionSet m n).Nonempty := by
  refine ⟨0, ⊥, ?_, by simp⟩
  intro x hx
  have hx' : x = 0 := by simpa using hx
  exact ⟨0, by simp [hx']⟩

theorem sq_euclidean {n : ℕ} (x : E n) : sq x = x.ofLp ⬝ᵥ x.ofLp := by
  simp only [sq, PiLp.inner_apply, dotProduct, RCLike.inner_apply, RCLike.conj_to_real]

def matrixPair {m n : ℕ} (W : Submodule ℝ (Matrix (Fin m) (Fin n) ℝ)) :
    W →ₗ[ℝ] E m →ₗ[ℝ] E n :=
  LinearMap.mk₂ ℝ (fun w x => WithLp.toLp 2 (w.val.transpose *ᵥ x.ofLp))
    (by intros; simp [Matrix.add_mulVec])
    (by intros; simp [Matrix.smul_mulVec])
    (by intros; simp [Matrix.mulVec_add])
    (by intros; simp [Matrix.mulVec_smul])

theorem sq_matrixPair {m n : ℕ} {W : Submodule ℝ (Matrix (Fin m) (Fin n) ℝ)}
    (w : W) (x : E m) {c : ℝ}
    (hc : w.val * w.val.transpose = c • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    sq (matrixPair W w x) = c * sq x := by
  rw [sq_euclidean, sq_euclidean]
  change (w.val.transpose *ᵥ x.ofLp) ⬝ᵥ (w.val.transpose *ᵥ x.ofLp) = _
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hc,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

theorem pair_of_submodule {m n : ℕ} (hm : 0 < m)
    {W : Submodule ℝ (Matrix (Fin m) (Fin n) ℝ)}
    (hW : (W : Set (Matrix (Fin m) (Fin n) ℝ)) ⊆ Q m n) :
    Pair m (Module.finrank ℝ W) n := by
  let x₀ : E m := EuclideanSpace.single ⟨0, hm⟩ 1
  have hx₀ : sq x₀ = 1 := by simp [sq, x₀]
  let L := (matrixPair W).flip x₀
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨c, hc⟩ := hW w.property
    have he := sq_matrixPair w x₀ hc
    change sq (L w) = c * sq x₀ at he
    rw [LinearMap.mem_ker.mp hw, sq_eq_zero.mpr rfl, hx₀, mul_one] at he
    rw [← he, zero_smul] at hc
    apply Subtype.ext
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hc, Matrix.trace_zero]
  let e := LinearEquiv.ofInjective L hL
  let F : E m →ₗ[ℝ] L.range →ₗ[ℝ] E n :=
    LinearMap.mk₂ ℝ (fun x y => matrixPair W (e.symm y) x)
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  refine pair_of_finrank finrank_euclideanSpace_fin e.finrank_eq.symm finrank_euclideanSpace_fin
    (f := F) ?_
  intro x y
  let w := e.symm y
  obtain ⟨c, hc⟩ := hW w.property
  have hLy : L w = (y : E n) := congrArg Subtype.val (e.apply_symm_apply y)
  have hcy : sq (y : E n) = c := by
    have he := sq_matrixPair w x₀ hc
    change sq (L w) = c * sq x₀ at he
    rwa [hLy, hx₀, mul_one] at he
  change sq (matrixPair W w x) = sq x * sq (y : E n)
  rw [sq_matrixPair w x hc, hcy, mul_comm]

theorem pair_of_le_rho {m n d : ℕ} (hm : 0 < m) (hd : d ≤ rho m n) : Pair m d n := by
  obtain ⟨W, hW, hD⟩ := Nat.sSup_mem (dimensionSet_nonempty m n) (dimensionSet_bdd m n)
  change Module.finrank ℝ W = rho m n at hD
  have hle : Module.finrank ℝ (E d) ≤ Module.finrank ℝ W := by
    rwa [finrank_euclideanSpace_fin, hD]
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hle
  let L := W.subtype.comp f
  have hL : Function.Injective L := by
    intro x y h
    exact hf (Subtype.ext h)
  have hdim : Module.finrank ℝ ↥L.range = d := by
    simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj hL
  rw [← hdim]
  apply pair_of_submodule hm
  rintro A ⟨x, rfl⟩
  exact hW (f x).property

theorem rho_16_23_lt : rho 16 23 < 16 := by
  exact lt_of_not_ge (fun h => no_pair_16_16_23 (pair_of_le_rho (by decide) h))

/- The rows are signed permutations of a vector in dimension 16, indexed
   by the identity and eight real Clifford generators. The xor masks and
   their sign masks give a small finite certificate of the row identities. -/
def shiftMask : Fin 9 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 15]
def signMask : Fin 9 → ℕ := ![0, 1, 3, 6, 7, 4, 5, 10, 2]
def paritySign : Fin 16 → ℤ := ![1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1]

def cliffPerm (i : Fin 9) (k : Fin 16) : Fin 16 :=
  ⟨(k.val ^^^ shiftMask i) % 16, Nat.mod_lt _ (by decide)⟩

def cliffSign (i : Fin 9) (k : Fin 16) : ℤ :=
  paritySign ⟨(k.val &&& signMask i) % 16, Nat.mod_lt _ (by decide)⟩

theorem cliffPerm_invol : ∀ (i : Fin 9) (k : Fin 16), cliffPerm i (cliffPerm i k) = k := by
  decide

theorem cliffPerm_comm :
    ∀ (i j : Fin 9) (k : Fin 16), cliffPerm i (cliffPerm j k) = cliffPerm j (cliffPerm i k) := by
  decide

theorem cliffSign_sq : ∀ (i : Fin 9) (k : Fin 16), cliffSign i k * cliffSign i k = 1 := by
  decide

theorem cliffSign_anti :
    ∀ (i j : Fin 9), i ≠ j → ∀ k : Fin 16,
      cliffSign i (cliffPerm i (cliffPerm j k)) * cliffSign j (cliffPerm i (cliffPerm j k)) =
        -(cliffSign i k * cliffSign j k) := by
  decide

theorem cliffPerm_zero : ∀ k : Fin 16, cliffPerm 0 k = k := by decide

theorem cliffSign_zero : ∀ k : Fin 16, cliffSign 0 k = 1 := by decide

def cliffEquiv (i : Fin 9) : Fin 16 ≃ Fin 16 :=
  { toFun := cliffPerm i, invFun := cliffPerm i,
    left_inv := cliffPerm_invol i, right_inv := cliffPerm_invol i }

def cliffRows : (Fin 16 → ℝ) →ₗ[ℝ] Matrix (Fin 9) (Fin 16) ℝ where
  toFun x := Matrix.of (fun i j => (cliffSign i j : ℝ) * x (cliffPerm i j))
  map_add' x y := by
    ext i j
    change (cliffSign i j : ℝ) * (x (cliffPerm i j) + y (cliffPerm i j)) = _
    exact mul_add _ _ _
  map_smul' a x := by
    ext i j
    change (cliffSign i j : ℝ) * (a * x (cliffPerm i j)) =
      a * ((cliffSign i j : ℝ) * x (cliffPerm i j))
    ring

theorem cliffRows_injective : Function.Injective cliffRows := by
  intro x y h
  funext j
  have h' : (cliffSign 0 j : ℝ) * x (cliffPerm 0 j) =
      (cliffSign 0 j : ℝ) * y (cliffPerm 0 j) :=
    congrArg (fun M : Matrix (Fin 9) (Fin 16) ℝ => M 0 j) h
  simpa only [cliffSign_zero, Int.cast_one, one_mul, cliffPerm_zero] using h'

theorem cliffRows_dot_self (x : Fin 16 → ℝ) (i : Fin 9) :
    ∑ k, cliffRows x i k * cliffRows x i k = ∑ k, x k * x k := by
  calc
    _ = ∑ k, x (cliffPerm i k) * x (cliffPerm i k) := by
      apply Finset.sum_congr rfl
      intro k _
      have h : (cliffSign i k : ℝ) * (cliffSign i k : ℝ) = 1 := by
        exact_mod_cast cliffSign_sq i k
      change ((cliffSign i k : ℝ) * x (cliffPerm i k)) *
        ((cliffSign i k : ℝ) * x (cliffPerm i k)) = _
      rw [mul_mul_mul_comm, h, one_mul]
    _ = _ := (cliffEquiv i).sum_comp (fun k => x k * x k)

theorem cliffRows_dot_distinct (x : Fin 16 → ℝ) {i j : Fin 9} (hij : i ≠ j) :
    ∑ k, cliffRows x i k * cliffRows x j k = 0 := by
  let f (k : Fin 16) := cliffRows x i k * cliffRows x j k
  let t := (cliffEquiv j).trans (cliffEquiv i)
  have hp (k : Fin 16) : t k = cliffPerm i (cliffPerm j k) := rfl
  have hflip (k : Fin 16) : f (t k) = -f k := by
    have h1 : cliffPerm i (t k) = cliffPerm j k := by rw [hp, cliffPerm_invol]
    have h2 : cliffPerm j (t k) = cliffPerm i k := by
      rw [hp, cliffPerm_comm j i, cliffPerm_invol]
    have hs : (cliffSign i (t k) : ℝ) * (cliffSign j (t k) : ℝ) =
        -((cliffSign i k : ℝ) * (cliffSign j k : ℝ)) := by
      rw [hp]
      exact_mod_cast cliffSign_anti i j hij k
    change ((cliffSign i (t k) : ℝ) * x (cliffPerm i (t k))) *
        ((cliffSign j (t k) : ℝ) * x (cliffPerm j (t k))) =
      -(((cliffSign i k : ℝ) * x (cliffPerm i k)) * ((cliffSign j k : ℝ) * x (cliffPerm j k)))
    rw [h1, h2, mul_mul_mul_comm, hs]
    ring
  have hsum := t.sum_comp f
  simp only [hflip, Finset.sum_neg_distrib] at hsum
  change ∑ k, f k = 0
  linarith

theorem cliffRows_mem_Q (x : Fin 16 → ℝ) : cliffRows x ∈ Q 9 16 := by
  refine ⟨∑ k, x k * x k, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, mul_one, cliffRows_dot_self]
  · rw [if_neg h, mul_zero, cliffRows_dot_distinct x h]

theorem rho_9_16_eq : rho 9 16 = 16 := by
  apply le_antisymm
  · exact pair_s_le (by decide : 0 < 9)
      (pair_of_le_rho (by decide : 0 < 9) (le_refl (rho 9 16)))
  · change 16 ≤ sSup (dimensionSet 9 16)
    apply le_csSup (dimensionSet_bdd 9 16)
    refine ⟨cliffRows.range, ?_, ?_⟩
    · rintro A ⟨x, rfl⟩
      exact cliffRows_mem_Q x
    · rw [LinearMap.finrank_range_of_inj cliffRows_injective]
      simp

end
end OMA.RadSym

-- The first proposed reflection sends (9, 16) to (16, 23) at k = 4.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381291.main) := by
  intro h
  have he := (h 4 9 16).1 (by decide)
  change OMA.S_mo_381291.rho 9 16 = OMA.S_mo_381291.rho 16 23 at he
  rw [OMA.RadSym.rho_9_16_eq] at he
  have hn := OMA.RadSym.rho_16_23_lt
  omega
