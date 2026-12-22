import OMAStatements.S_mo_509079
import Mathlib

namespace FacPrimeCounterexample

open OMA.S_mo_509079
open scoped Matrix

private abbrev K := ZMod 2
private abbrev Mat := Matrix (Fin 3) (Fin 3) K

-- The two diagonal idempotents give a source and a target. The target carries a square-zero loop.
private def alg : Subalgebra K Mat where
  carrier := {a | a 0 1 = 0 ∧ a 0 2 = 0 ∧ a 1 2 = 0 ∧ a 2 2 = a 1 1}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha₁, ha₂, ha₃, ha₄⟩ ⟨hb₁, hb₂, hb₃, hb₄⟩
    simp [ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄]
  one_mem' := by decide
  mul_mem' := by
    rintro a b ⟨ha₁, ha₂, ha₃, ha₄⟩ ⟨hb₁, hb₂, hb₃, hb₄⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three, ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄]
  algebraMap_mem' := by
    intro a
    change (algebraMap K Mat a) 0 1 = 0 ∧ (algebraMap K Mat a) 0 2 = 0 ∧
      (algebraMap K Mat a) 1 2 = 0 ∧ (algebraMap K Mat a) 2 2 = (algebraMap K Mat a) 1 1
    simp [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def]

private abbrev A := alg

private def elem (a b c d t : K) : A := ⟨!![a, 0, 0; b, c, 0; d, t, c], by
  change (0 : K) = 0 ∧ (0 : K) = 0 ∧ (0 : K) = 0 ∧ c = c
  simp⟩

private def e : A := elem 1 0 0 0 0
private def q : A := elem 0 0 1 0 0
private def b : A := elem 0 1 0 0 0
private def t : A := elem 0 0 0 0 1
private def d : A := elem 0 0 0 1 0

private theorem decomp (a : A) :
    a = a.val 0 0 • e + a.val 1 0 • b + a.val 1 1 • q + a.val 2 0 • d + a.val 2 1 • t := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := a.property
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, b, q, d, t, elem, Matrix.cons_val', ha₁, ha₂, ha₃, ha₄]

private theorem ee : e * e = e := by decide
private theorem qq : q * q = q := by decide
private theorem eq_zero : e * q = 0 := by decide
private theorem qe_zero : q * e = 0 := by decide
private theorem e_add_q : e + q = 1 := by decide
private theorem qb : q * b = b := by decide
private theorem be : b * e = b := by decide
private theorem qt : q * t = t := by decide
private theorem tq : t * q = t := by decide
private theorem tt : t * t = 0 := by decide
private theorem tb : t * b = d := by decide

private def act {U V : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) (T : V →ₗ[K] V)
    (a : A) (z : U × V) : U × V :=
  (a.val 0 0 • z.1,
   a.val 1 0 • f z.1 + a.val 1 1 • z.2 +
     a.val 2 0 • T (f z.1) + a.val 2 1 • T z.2)

set_option maxHeartbeats 1000000 in
private abbrev action {U V : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) (T : V →ₗ[K] V)
    (hT : ∀ v, T (T v) = 0) : Module A (U × V) where
  smul := act f T
  one_smul z := by
    change act f T 1 z = z
    apply Prod.ext <;> simp [act]
  mul_smul a c z := by
    change act f T (a * c) z = act f T a (act f T c z)
    obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := a.property
    obtain ⟨hc₁, _, _, _⟩ := c.property
    apply Prod.ext <;>
      simp [act, Matrix.mul_apply, Fin.sum_univ_three, ha₁, ha₂, ha₃, ha₄,
        hc₁, add_smul, smul_add, mul_smul, hT] <;> abel
  smul_zero a := by
    change act f T a 0 = 0
    apply Prod.ext <;> simp [act]
  smul_add a x y := by
    change act f T a (x + y) = act f T a x + act f T a y
    apply Prod.ext <;> simp [act, smul_add] <;> abel
  add_smul a c x := by
    change act f T (a + c) x = act f T a x + act f T c x
    apply Prod.ext <;> simp [act, add_smul] <;> abel
  zero_smul x := by
    change act f T 0 x = 0
    apply Prod.ext <;> simp [act]

private theorem decomp' (a : A) :
    a = algebraMap K A (a.val 0 0) * e + algebraMap K A (a.val 1 0) * b +
      algebraMap K A (a.val 1 1) * q + algebraMap K A (a.val 2 0) * d +
      algebraMap K A (a.val 2 1) * t := by
  simpa only [Algebra.smul_def] using decomp a

private abbrev kron {M : Type} [AddCommGroup M] [Module A M] : Module K M :=
  Module.compHom M (algebraMap K A)

private def scalarOp {M : Type} [AddCommGroup M] [Module A M]
    (a : A) : letI := kron (M := M); M →ₗ[K] M := by
  letI := kron (M := M)
  refine { toFun := fun m => a • m, map_add' := smul_add a, map_smul' := ?_ }
  intro k m
  change a • ((algebraMap K A k) • m) = (algebraMap K A k) • (a • m)
  rw [← mul_smul, ← mul_smul, Algebra.commutes]

section Recovery

local instance (priority := 10) recoveredModule {N : Type}
    [AddCommGroup N] [Module A N] : Module K N := kron

variable {M : Type} [AddCommGroup M] [Module A M]

private abbrev source (M : Type) [AddCommGroup M] [Module A M] :=
  LinearMap.range (scalarOp e : M →ₗ[K] M)

private abbrev target (M : Type) [AddCommGroup M] [Module A M] :=
  LinearMap.range (scalarOp q : M →ₗ[K] M)

private def toU : M →ₗ[K] source M := (scalarOp e : M →ₗ[K] M).rangeRestrict

private def toV : M →ₗ[K] target M := (scalarOp q : M →ₗ[K] M).rangeRestrict

private lemma eFix (u : source M) : e • (u : M) = u := by
  obtain ⟨m, hm⟩ := u.property
  change e • m = (u : M) at hm
  rw [← hm, ← mul_smul, ee]

private lemma qFix (v : target M) : q • (v : M) = v := by
  obtain ⟨m, hm⟩ := v.property
  change q • m = (v : M) at hm
  rw [← hm, ← mul_smul, qq]

private lemma eKill (v : target M) : e • (v : M) = 0 := by
  obtain ⟨m, hm⟩ := v.property
  change q • m = (v : M) at hm
  rw [← hm, ← mul_smul, eq_zero, zero_smul]

private lemma qKill (u : source M) : q • (u : M) = 0 := by
  obtain ⟨m, hm⟩ := u.property
  change e • m = (u : M) at hm
  rw [← hm, ← mul_smul, qe_zero, zero_smul]

private def arrow : source M →ₗ[K] target M :=
  ((scalarOp b : M →ₗ[K] M).comp (source M).subtype).codRestrict _ (fun u => by
    refine ⟨b • (u : M), ?_⟩
    change q • (b • (u : M)) = b • (u : M)
    rw [← mul_smul, qb])

private def loop : target M →ₗ[K] target M :=
  ((scalarOp t : M →ₗ[K] M).comp (target M).subtype).codRestrict _ (fun v => by
    refine ⟨t • (v : M), ?_⟩
    change q • (t • (v : M)) = t • (v : M)
    rw [← mul_smul, qt])

private lemma loopSq (v : target M) : loop (loop v) = 0 := by
  apply Subtype.ext
  change t • (t • (v : M)) = 0
  rw [← mul_smul, tt, zero_smul]

private def splitEquiv : M ≃ₗ[K] source M × target M where
  toFun m := (toU m, toV m)
  invFun z := (z.1 : M) + (z.2 : M)
  left_inv m := by
    change e • m + q • m = m
    rw [← add_smul, e_add_q, one_smul]
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext
    · change e • ((z.1 : M) + (z.2 : M)) = z.1
      rw [smul_add, eFix, eKill, add_zero]
    · change q • ((z.1 : M) + (z.2 : M)) = z.2
      rw [smul_add, qKill, qFix, zero_add]
  map_add' x y := by
    change (toU (x + y), toV (x + y)) = _
    simp
  map_smul' k m := by
    change (toU (k • m), toV (k • m)) = _
    simp

private lemma is_model_smul (a : A) (m : M) :
    splitEquiv (a • m) =
      act (arrow (M := M)) (loop (M := M)) a (splitEquiv m) := by
  have hsum : (a • m : M) =
      a.val 0 0 • (e • m) + a.val 1 0 • (b • m) + a.val 1 1 • (q • m) +
        a.val 2 0 • (d • m) + a.val 2 1 • (t • m) := by
    calc
      a • m = (algebraMap K A (a.val 0 0) * e + algebraMap K A (a.val 1 0) * b +
          algebraMap K A (a.val 1 1) * q + algebraMap K A (a.val 2 0) * d +
          algebraMap K A (a.val 2 1) * t) • m := congrArg (fun c : A => c • m) (decomp' a)
      _ = _ := by simp only [add_smul, mul_smul]; rfl
  apply (splitEquiv (M := M)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change (a • m : M) = a.val 0 0 • (e • m) +
    (a.val 1 0 • (b • (e • m)) + a.val 1 1 • (q • m) +
      a.val 2 0 • (t • (b • (e • m))) + a.val 2 1 • (t • (q • m)))
  simp only [← mul_smul, be, tb, tq, hsum, add_assoc]

private def asModel :
    letI := action (arrow (M := M)) (loop (M := M)) loopSq
    M ≃ₗ[A] source M × target M := by
  letI := action (arrow (M := M)) (loop (M := M)) loopSq
  exact {
    toFun := splitEquiv
    invFun := (splitEquiv (M := M)).symm
    left_inv := (splitEquiv (M := M)).left_inv
    right_inv := (splitEquiv (M := M)).right_inv
    map_add' := (splitEquiv (M := M)).map_add
    map_smul' := is_model_smul }

end Recovery

private theorem functional {V : Type} [AddCommGroup V] [Module K V]
    (W : Submodule K V) {y : V} (hy : y ∉ W) :
    ∃ l : V →ₗ[K] K, l y = 1 ∧ ∀ w ∈ W, l w = 0 := by
  have hq : W.mkQ y ≠ 0 := fun h =>
    hy (by simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hq
  refine ⟨l.comp W.mkQ, hl, ?_⟩
  intro w hw
  change l (W.mkQ w) = 0
  rw [show W.mkQ w = 0 by simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero],
    map_zero]

private def twoProjection {V : Type} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (x : V) (l : V →ₗ[K] K) : V →ₗ[K] V :=
  (l.comp T).smulRight x + l.smulRight (T x)

private def ProjectionData {V : Type} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (W : Submodule K V) (P : V →ₗ[K] V) : Prop :=
  (∀ v, P (P v) = P v) ∧ (∀ v, P (T v) = T (P v)) ∧
    (∀ v ∈ W, P v ∈ W) ∧ P ≠ 0 ∧
    ∃ code : V → K × K, ∀ x y, code x = code y → P x = P y

private theorem twoProjection_data {V : Type} [AddCommGroup V] [Module K V]
    {T : V →ₗ[K] V} {W : Submodule K V} {x : V} {l : V →ₗ[K] K}
    (hT : ∀ v, T (T v) = 0) (hx : T x ≠ 0)
    (hlx : l x = 0) (hly : l (T x) = 1)
    (hs : ∀ v ∈ W, l (T v) • x + l v • T x ∈ W) :
    ProjectionData T W (twoProjection T x l) := by
  refine ⟨?_, ?_, hs, ?_, ⟨fun v => (l (T v), l v), ?_⟩⟩
  · intro v
    simp [twoProjection, hT, hlx, hly]
  · intro v
    simp [twoProjection, hT]
  · intro h
    have hzero := DFunLike.congr_fun h (T x)
    exact hx (by simpa [twoProjection, hT, hly] using hzero)
  · intro v w h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change l (T v) = l (T w) at h₁
    change l v = l w at h₂
    simp [twoProjection, h₁, h₂]

private theorem stable_projection {V : Type} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (W : Submodule K V) (hT : ∀ v, T (T v) = 0)
    (hV : ∃ v : V, v ≠ 0) :
    ∃ P : V →ₗ[K] V, ProjectionData T W P := by
  classical
  by_cases hzero : ∀ v, T v = 0
  · have step (y : V) (hy : y ≠ 0) (hw : y ∈ W ∨ W = ⊥) :
        ∃ P : V →ₗ[K] V, ProjectionData T W P := by
      obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hy
      refine ⟨l.smulRight y, ?_, ?_, ?_, ?_, ⟨fun v => (l v, 0), ?_⟩⟩
      · intro v
        simp [hl]
      · intro v
        simp [hzero]
      · intro v hv
        rcases hw with hw | rfl
        · exact W.smul_mem (l v) hw
        · have hv₀ : v = 0 := hv
          simp [hv₀]
      · intro h
        have hzero' := DFunLike.congr_fun h y
        exact hy (by simpa [hl] using hzero')
      · intro v w h
        have h₁ := congrArg Prod.fst h
        change l v = l w at h₁
        simp [h₁]
    by_cases hW : W = ⊥
    · obtain ⟨y, hy⟩ := hV
      exact step y hy (.inr hW)
    · obtain ⟨y, hyW, hy⟩ := (Submodule.ne_bot_iff W).mp hW
      exact step y hy (.inl hyW)
  have sep (x : V) (hx : T x ≠ 0) :
      T x ∉ Submodule.span K ({x} : Set V) := by
    intro hy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    have hzero' : c • T x = 0 := by
      have h := congrArg (fun v : V => T v) hc
      simpa [hT] using h
    have hc₀ : c = 0 := (smul_eq_zero.mp hzero').resolve_right hx
    exact hx (by simpa [hc₀] using hc.symm)
  -- Choose the Jordan block so that its projection preserves the arrow image W.
  by_cases h₁ : ∃ x ∈ W, T x ∈ W ∧ T x ≠ 0
  · obtain ⟨x, hxW, hyW, hx⟩ := h₁
    obtain ⟨l, hly, hl⟩ := functional _ (sep x hx)
    have hlx := hl x (Submodule.subset_span (Set.mem_singleton x))
    exact ⟨_, twoProjection_data hT hx hlx hly
      (fun v hv => W.add_mem (W.smul_mem _ hxW) (W.smul_mem _ hyW))⟩
  by_cases h₂ : ∃ x ∈ W, T x ≠ 0
  · obtain ⟨x, hxW, hx⟩ := h₂
    obtain ⟨l, hly, hl⟩ := functional W
      (show T x ∉ W from fun h => h₁ ⟨x, hxW, h, hx⟩)
    refine ⟨_, twoProjection_data hT hx (hl x hxW) hly ?_⟩
    intro v hv
    simpa [hl v hv] using W.smul_mem (l (T v)) hxW
  have hkill (v : V) (hv : v ∈ W) : T v = 0 := by
    by_contra h
    exact h₂ ⟨v, hv, h⟩
  by_cases h₃ : ∃ x, T x ∈ W ∧ T x ≠ 0
  · obtain ⟨x, hyW, hx⟩ := h₃
    obtain ⟨l, hly, hl⟩ := functional _ (sep x hx)
    have hlx := hl x (Submodule.subset_span (Set.mem_singleton x))
    refine ⟨_, twoProjection_data hT hx hlx hly ?_⟩
    intro v hv
    simpa [hkill v hv] using W.smul_mem (l v) hyW
  push Not at hzero
  obtain ⟨x, hx⟩ := hzero
  let L : Submodule K V := Submodule.span K ({x} : Set V)
  have hsep : T x ∉ W ⊔ L := by
    intro h
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc₀ : c • T x = 0 := by
      have he := congrArg (fun v : V => T v) huv
      simpa [hkill u hu, hT] using he
    have hc : c = 0 := (smul_eq_zero.mp hc₀).resolve_right hx
    have hy : T x = u := by simpa [hc] using huv.symm
    exact h₃ ⟨x, hy ▸ hu, hx⟩
  obtain ⟨l, hly, hl⟩ := functional _ hsep
  have hlx : l x = 0 := hl x ((show L ≤ W ⊔ L from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton x)))
  refine ⟨_, twoProjection_data hT hx hlx hly ?_⟩
  intro v hv
  simp [hkill v hv, hl v ((show W ≤ W ⊔ L from le_sup_left) hv)]

private def modelEnd {U V : Type} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (f : U →ₗ[K] V) (T : V →ₗ[K] V)
    (hT : ∀ v, T (T v) = 0)
    (P : U →ₗ[K] U) (Q : V →ₗ[K] V)
    (h₁ : ∀ u, f (P u) = Q (f u)) (h₂ : ∀ v, Q (T v) = T (Q v)) :
    letI := action f T hT
    (U × V) →ₗ[A] (U × V) := by
  letI := action f T hT
  refine {
    toFun := fun z => (P z.1, Q z.2)
    map_add' := fun x y => by simp
    map_smul' := ?_ }
  intro a z
  change (P (act f T a z).1, Q (act f T a z).2) = act f T a (P z.1, Q z.2)
  apply Prod.ext <;> simp [act, h₁, h₂]

private theorem idem_range {M : Type} [AddCommGroup M] [Module A M]
    (hM : IsIndecomposable A M) (P : M →ₗ[A] M) (hP : ∀ v, P (P v) = P v) :
    P = 0 ∨ P = LinearMap.id := by
  have hp : IsIdempotentElem P := by
    change P.comp P = P
    ext x
    exact hP x
  have hc := LinearMap.IsIdempotentElem.isCompl hp
  obtain h | h := hM.2 (LinearMap.range P) (LinearMap.ker P)
      hc.disjoint hc.sup_eq_top
  · exact .inl (LinearMap.range_eq_bot.mp h)
  · right
    ext x
    exact (LinearMap.ker_eq_bot.mp h) (hP x)

private theorem modelProj {M U V : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {f : U →ₗ[K] V} {T : V →ₗ[K] V} {hT : ∀ v, T (T v) = 0}
    (hM : IsIndecomposable A M)
    (w : letI := action f T hT; M ≃ₗ[A] (U × V))
    (P : U →ₗ[K] U) (Q : V →ₗ[K] V)
    (h₁ : ∀ u, f (P u) = Q (f u)) (h₂ : ∀ v, Q (T v) = T (Q v))
    (hP : ∀ u, P (P u) = P u) (hQ : ∀ v, Q (Q v) = Q v) :
    (P = 0 ∧ Q = 0) ∨ (P = LinearMap.id ∧ Q = LinearMap.id) := by
  letI := action f T hT
  let S := modelEnd f T hT P Q h₁ h₂
  let R : M →ₗ[A] M := w.symm.toLinearMap.comp (S.comp w.toLinearMap)
  have hR (m : M) : w (R m) = S (w m) := by
    change w (w.symm (S (w m))) = _
    simp
  have hSS (z : U × V) : S (S z) = S z := by
    change (P (P z.1), Q (Q z.2)) = (P z.1, Q z.2)
    rw [hP, hQ]
  obtain h | h := idem_range hM R (fun m => w.injective (by simp only [hR, hSS]))
  · have hS (z : U × V) : S z = 0 := by
      have hs := (hR (w.symm z)).symm
      simpa [h] using hs
    left
    constructor
    · ext u
      exact congrArg Prod.fst (hS (u, 0))
    · ext v
      exact congrArg Prod.snd (hS (0, v))
  · have hS (z : U × V) : S z = z := by
      have hs := (hR (w.symm z)).symm
      simpa [h] using hs
    right
    constructor
    · ext u
      exact congrArg Prod.fst (hS (u, 0))
    · ext v
      exact congrArg Prod.snd (hS (0, v))

private abbrev Codes := (K × K) × (K × K)

private theorem modelBound {M U V : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {f : U →ₗ[K] V} {T : V →ₗ[K] V} {hT : ∀ v, T (T v) = 0}
    (hM : IsIndecomposable A M)
    (w : letI := action f T hT; M ≃ₗ[A] (U × V)) :
    ∃ c : U × V → Codes, Function.Injective c := by
  classical
  letI := action f T hT
  by_cases hf : Function.Injective f
  · have hV : ∃ v : V, v ≠ 0 := by
      by_contra hv
      push Not at hv
      letI := hM.1
      obtain ⟨m, hm⟩ := exists_ne (0 : M)
      apply hm
      apply w.injective
      rw [map_zero]
      apply Prod.ext
      · exact hf ((hv (f (w m).1)).trans (map_zero f).symm)
      · exact hv (w m).2
    obtain ⟨Q, hQ, hcomm, hstable, hne, code, hcode⟩ :=
      stable_projection T (LinearMap.range f) hT hV
    obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    let P : U →ₗ[K] U := g.comp (Q.comp f)
    have hcompat (u : U) : f (P u) = Q (f u) := by
      obtain ⟨v, hv⟩ := hstable (f u) (LinearMap.mem_range_self f u)
      have hg' : g (f v) = v := DFunLike.congr_fun hg v
      change f (g (Q (f u))) = Q (f u)
      rw [← hv, hg']
    have hPP (u : U) : P (P u) = P u := by
      apply hf
      rw [hcompat, hcompat, hQ, ← hcompat]
    obtain h | h := modelProj hM w P Q hcompat hcomm hPP hQ
    · exact (hne h.2).elim
    · have hinj : Function.Injective code := by
        intro x y he
        simpa [h.2] using hcode x y he
      refine ⟨fun z => (code (f z.1), code z.2), ?_⟩
      intro x y he
      exact Prod.ext (hf (hinj (congrArg Prod.fst he))) (hinj (congrArg Prod.snd he))
  · have hx : ∃ x : U, f x = 0 ∧ x ≠ 0 := by
      by_contra h
      apply hf
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm ?_ bot_le
      intro u hu
      exact (not_ne_iff.mp (fun hne => h ⟨u, hu, hne⟩))
    obtain ⟨x, hx₀, hx⟩ := hx
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K hx
    let P : U →ₗ[K] U := l.smulRight x
    have hne : P ≠ 0 := by
      intro h
      apply hx
      simpa [P, hl] using DFunLike.congr_fun h x
    have hPP (u : U) : P (P u) = P u := by simp [P, hl]
    obtain h | h := modelProj hM w P 0 (fun u => by simp [P, hx₀])
      (fun v => by simp) hPP (fun v => by simp)
    · exact (hne h.1).elim
    · refine ⟨fun z => ((l z.1, 0), (0, 0)), ?_⟩
      intro u v he
      apply Prod.ext
      · have hu : P u.1 = u.1 := by simp [h.1]
        have hv : P v.1 = v.1 := by simp [h.1]
        have he' : l u.1 = l v.1 := congrArg (fun z : Codes => z.1.1) he
        calc
          u.1 = P u.1 := hu.symm
          _ = P v.1 := by change l u.1 • x = l v.1 • x; rw [he']
          _ = v.1 := hv
      · have hzero (z : V) : z = 0 := by
          simpa using (DFunLike.congr_fun h.2 z).symm
        rw [hzero u.2, hzero v.2]

private abbrev Free := Fin 16 → A

-- Every indecomposable module has at most sixteen elements and occurs among these finite quotients.
private theorem repFinite : IsRepFinite A := by
  classical
  letI : Finite (Submodule A Free) :=
    Finite.of_injective (fun S : Submodule A Free => (S : Set Free)) SetLike.coe_injective
  let E := (Finite.equivFin (Submodule A Free)).symm
  refine ⟨Nat.card (Submodule A Free), fun i => Free ⧸ E i, inferInstance, inferInstance,
    inferInstance, ?_⟩
  intro M hMadd hMact hMfin hM
  let w := asModel (M := M)
  obtain ⟨c, hc⟩ := modelBound hM w
  let j : M → Codes := c ∘ w
  have hj : Function.Injective j := hc.comp w.injective
  letI : Finite M := Finite.of_injective j hj
  letI : Fintype M := Fintype.ofFinite M
  have hn : Fintype.card M ≤ 16 := by
    have h := Fintype.card_le_of_injective j hj
    simpa [Codes, Fintype.card_prod, ZMod.card] using h
  let v : Fin 16 → M := fun i =>
    if hi : i.val < Fintype.card M then (Fintype.equivFin M).symm ⟨i.val, hi⟩ else 0
  have hv : Function.Surjective v := by
    intro m
    let i := Fintype.equivFin M m
    refine ⟨⟨i.val, i.isLt.trans_le hn⟩, ?_⟩
    simp [v, i.isLt, i]
  let l : Free →ₗ[A] M := Fintype.linearCombination A v
  have hl : Function.Surjective l := by
    intro m
    obtain ⟨i, rfl⟩ := hv m
    exact ⟨Pi.single i 1, by simp [l]⟩
  let i := E.symm (LinearMap.ker l)
  refine ⟨i, ?_⟩
  have hi : E i = LinearMap.ker l := E.apply_symm_apply _
  change Nonempty (M ≃ₗ[A] (Free ⧸ E i))
  rw [hi]
  exact ⟨(LinearMap.quotKerEquivOfSurjective l hl).symm⟩

private abbrev Plane := K × K
private abbrev Counter := Plane × Plane

private def J : Plane →ₗ[K] Plane where
  toFun v := (0, v.1)
  map_add' x y := by simp
  map_smul' a x := by simp

private lemma J_sq (v : Plane) : J (J v) = 0 := rfl

private instance counterModule : Module A Counter := action LinearMap.id J J_sq

private theorem bits (x : K) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma e_counter (z : Counter) : e • z = (z.1, 0) := by
  change act LinearMap.id J e z = (z.1, 0)
  simp [act, e, elem, Matrix.cons_val']

private lemma q_counter (z : Counter) : q • z = (0, z.2) := by
  change act LinearMap.id J q z = (0, z.2)
  simp [act, q, elem, Matrix.cons_val']

private lemma b_counter (z : Counter) : b • z = (0, z.1) := by
  change act LinearMap.id J b z = (0, z.1)
  simp [act, b, elem, Matrix.cons_val']

private lemma t_counter (z : Counter) : t • z = (0, J z.2) := by
  change act LinearMap.id J t z = (0, J z.2)
  simp [act, t, elem, Matrix.cons_val']

private def srcX : Counter := ((1, 0), 0)
private def srcY : Counter := ((0, 1), 0)
private def dstX : Counter := (0, (1, 0))
private def dstY : Counter := (0, (0, 1))

private theorem commonVector (P : Submodule A Counter) (hP : P ≠ ⊥) : dstY ∈ P := by
  obtain ⟨z, hzP, hzne⟩ := (Submodule.ne_bot_iff P).mp hP
  have step (v : Plane) (hv : v ≠ 0) (h : ((0, v) : Counter) ∈ P) : dstY ∈ P := by
    rcases bits v.1 with hx | hx
    · have hy : v.2 ≠ 0 := fun hy => hv (Prod.ext hx hy)
      have hy₁ : v.2 = 1 := (bits v.2).resolve_left hy
      simpa [dstY, show v = (0, 1) from Prod.ext hx hy₁] using h
    · have hh := P.smul_mem t h
      rwa [t_counter, show J v = (0, 1) from Prod.ext rfl hx] at hh
  by_cases h₁ : z.1 = 0
  · have h₂ : z.2 ≠ 0 := fun h => hzne (Prod.ext h₁ h)
    exact step _ h₂ (by simpa only [q_counter] using P.smul_mem q hzP)
  · exact step _ h₁ (by simpa only [b_counter] using P.smul_mem b hzP)

private theorem indecomp : IsIndecomposable A Counter := by
  refine ⟨inferInstance, ?_⟩
  intro P Q hd htop
  by_contra h
  push Not at h
  have hz : dstY ∈ P ⊓ Q := ⟨commonVector P h.1, commonVector Q h.2⟩
  have hzero : dstY = 0 := (disjoint_iff_inf_le.mp hd) hz
  exact (by decide : dstY ≠ 0) hzero

private def coordinate (j : Bool) (z : Counter) : K :=
  if j then z.1.1 else z.1.2

private def coordinateZero (j : Bool) : Submodule A Counter where
  carrier := {z | coordinate j z = 0}
  zero_mem' := by cases j <;> rfl
  add_mem' := by
    intro x y hx hy
    change coordinate j x = 0 at hx
    change coordinate j y = 0 at hy
    cases j <;> simpa [coordinate, hx, hy] using congrArg₂ (· + ·) hx hy
  smul_mem' := by
    intro a x hx
    change coordinate j x = 0 at hx
    change coordinate j (act LinearMap.id J a x) = 0
    have hmul : a.val 0 0 * coordinate j x = 0 := by rw [hx, mul_zero]
    cases j <;> exact hmul

private lemma coord_top (j : Bool) : IsCoatom (coordinateZero j) := by
  constructor
  · intro h
    have hmem : (if j then srcX else srcY) ∈ coordinateZero j := by rw [h]; simp
    cases j <;> exact (by decide : (1 : K) ≠ 0) hmem
  · intro P hP
    obtain ⟨x, hxP, hx⟩ := SetLike.exists_of_lt hP
    have hx₁ : coordinate j x = 1 := (bits (coordinate j x)).resolve_left hx
    apply top_unique
    intro z _
    rcases bits (coordinate j z) with hz | hz
    · exact hP.le hz
    · have hz' : z - x ∈ coordinateZero j := by
        change coordinate j (z - x) = 0
        cases j <;> simpa [coordinate] using congrArg₂ (· - ·) hz hx₁
      simpa only [sub_add_cancel] using P.add_mem (hP.le hz') hxP

private theorem notLocal : ¬ IsLocalModule A Counter := by
  rintro ⟨P, hP, hu⟩
  have heq : coordinateZero true = coordinateZero false :=
    (hu _ (coord_top true)).trans (hu _ (coord_top false)).symm
  have hx : srcX ∈ coordinateZero false := rfl
  have hx' : srcX ∈ coordinateZero true := heq ▸ hx
  exact (by decide : (1 : K) ≠ 0) hx'

private theorem span_four (P : Submodule A Counter)
    (h₁ : srcX ∈ P) (h₂ : srcY ∈ P) (h₃ : dstX ∈ P) (h₄ : dstY ∈ P) : P = ⊤ := by
  apply top_unique
  rintro ⟨⟨a, b₀⟩, c, d₀⟩ _
  have a_mem : (((a, 0), 0) : Counter) ∈ P := by
    rcases bits a with rfl | rfl
    · exact P.zero_mem
    · exact h₁
  have b_mem : (((0, b₀), 0) : Counter) ∈ P := by
    rcases bits b₀ with rfl | rfl
    · exact P.zero_mem
    · exact h₂
  have c_mem : ((0, (c, 0)) : Counter) ∈ P := by
    rcases bits c with rfl | rfl
    · exact P.zero_mem
    · exact h₃
  have d_mem : ((0, (0, d₀)) : Counter) ∈ P := by
    rcases bits d₀ with rfl | rfl
    · exact P.zero_mem
    · exact h₄
  simpa using P.add_mem (P.add_mem a_mem b_mem) (P.add_mem c_mem d_mem)

private def diagJ : Counter →ₗ[A] Counter :=
  modelEnd LinearMap.id J J_sq J J (fun _ => rfl) (fun _ => rfl)

-- A vector outside the first coordinate kernel and its image under diagJ generate the source.
private theorem fac_good {X : Type} [AddCommGroup X] [Module A X]
    (g : X →ₗ[A] Counter) (x : X) (hx : coordinate true (g x) ≠ 0) :
    InFac A X Counter := by
  classical
  let F : (Fin 2 → X) →ₗ[A] Counter :=
    g.comp (LinearMap.proj 0) + (diagJ.comp g).comp (LinearMap.proj 1)
  let P := LinearMap.range F
  have a_one : (g x).1.1 = 1 := (bits (g x).1.1).resolve_left hx
  have hU : (((1, (g x).1.2), 0) : Counter) ∈ P := by
    refine ⟨Pi.single 0 (e • x), ?_⟩
    have he := g.map_smul e x
    simp only [e_counter] at he
    simp [F, he]
    exact Prod.ext a_one rfl
  have hY : srcY ∈ P := by
    refine ⟨Pi.single 1 (e • x), ?_⟩
    have he := g.map_smul e x
    simp only [e_counter] at he
    have he' : diagJ (g (e • x)) = srcY := by
      rw [he]
      change (J (g x).1, J 0) = _
      simp [J, a_one, srcY]
    let v : Fin 2 → X := Pi.single 1 (e • x)
    change g (v 0) + diagJ (g (v 1)) = srcY
    unfold v
    rw [Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), Pi.single_eq_same,
      map_zero, zero_add, he']
  have hX : srcX ∈ P := by
    rcases bits (g x).1.2 with hh | hh
    · simpa [hh, srcX] using hU
    · have hs := P.sub_mem hU hY
      simpa [hh, srcX, srcY] using hs
  have hDX : dstX ∈ P := by simpa [b_counter, srcX, dstX] using P.smul_mem b hX
  have hDY : dstY ∈ P := by simpa [b_counter, srcY, dstY] using P.smul_mem b hY
  exact ⟨2, by decide, F, LinearMap.range_eq_top.mp (span_four P hX hY hDX hDY)⟩

private theorem facPrime : IsFacPrime A Counter := by
  classical
  intro X₁ hAdd₁ hMod₁ X₂ hAdd₂ hMod₂ h
  obtain ⟨n, hn, H, hH⟩ := h
  let l (i : Fin n) : X₁ →ₗ[A] Counter :=
    H.comp ((LinearMap.single A (fun _ : Fin n => X₁ × X₂) i).comp (LinearMap.inl A X₁ X₂))
  let r (i : Fin n) : X₂ →ₗ[A] Counter :=
    H.comp ((LinearMap.single A (fun _ : Fin n => X₁ × X₂) i).comp (LinearMap.inr A X₁ X₂))
  by_cases h₁ : ∃ i x, coordinate true (l i x) ≠ 0
  · obtain ⟨i, x, hx⟩ := h₁
    exact .inl (fac_good (l i) x hx)
  by_cases h₂ : ∃ i x, coordinate true (r i x) ≠ 0
  · obtain ⟨i, x, hx⟩ := h₂
    exact .inr (fac_good (r i) x hx)
  exfalso
  push Not at h₁ h₂
  obtain ⟨v, hv⟩ := hH srcX
  let P := coordinateZero true
  have hvP : H v ∈ P := by
    rw [← LinearMap.sum_single_apply (fun _ : Fin n => X₁ × X₂) v, map_sum]
    apply P.sum_mem
    intro i hi
    have hmem₁ : l i (v i).1 ∈ P := h₁ _ _
    have hmem₂ : r i (v i).2 ∈ P := h₂ _ _
    have hrew : H (Pi.single i (v i)) = l i (v i).1 + r i (v i).2 := by
      change H (Pi.single i (v i)) =
        H (Pi.single i ((v i).1, 0)) + H (Pi.single i (0, (v i).2))
      rw [← map_add]
      apply congrArg H
      let S := LinearMap.single A (fun _ : Fin n => X₁ × X₂) i
      change S (v i) = S ((v i).1, 0) + S (0, (v i).2)
      rw [← map_add]
      exact congrArg S (by simp)
    rw [hrew]
    exact P.add_mem hmem₁ hmem₂
  rw [hv] at hvP
  exact (by decide : (1 : K) ≠ 0) hvP

theorem result : ¬ (type_of% @OMA.S_mo_509079.main) := by
  intro h
  exact notLocal (h K A repFinite Counter indecomp facPrime)

end FacPrimeCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509079.main) :=
  FacPrimeCounterexample.result
