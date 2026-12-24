import OMAStatements.S_mo_355793

section MO355793TriangularExt

/-!
# Homological Dimension of Triangular `ℚ`-Algebras

Given a `ℚ`-algebra `R` equipped with complete orthogonal idempotents `e : Fin m → R` such that
`e a * r * e b = 0` for `a < b` and `e a * r * e a = scalar a r • e a`, proves:
1. `TriangularData.triangular_glDimLE`: `GlDimLE R (m - 1)` for all left `R`-modules.
2. `TriangularData.ext_chain_not_subsingleton`: if an isolated zero-relation chain
   `k₀ → k₀ + 1 → ⋯ → k₁` exists in `R`, then
   `¬ Subsingleton (Abelian.Ext.{0} (SimpleMod D k₀) (SimpleMod D k₁) (k₁ - k₀))`.
-/

namespace MO355793

open CategoryTheory OMA.S_mo_355793

/-- Triangular `ℚ`-algebra data on a ring `R` indexed by `Fin m`. -/
structure TriangularData (R : Type) [Ring R] [Algebra ℚ R] (m : ℕ) where
  e : Fin m → R
  sum_e : ∑ a : Fin m, e a = 1
  idem : ∀ a : Fin m, e a * e a = e a
  orth : ∀ a b : Fin m, a ≠ b → e a * e b = 0
  tri : ∀ a b : Fin m, a < b → ∀ r : R, e a * r * e b = 0
  scalar : Fin m → R →+* ℚ
  diag : ∀ a : Fin m, ∀ r : R, e a * r * e a = algebraMap ℚ R (scalar a r) * e a
  e_ne_zero : ∀ a : Fin m, e a ≠ 0

section ExtHelpers

variable {R : Type} [Ring R]

lemma ext_subsingleton_of_subsingleton {Z Y : ModuleCat.{0} R} [Subsingleton Z] (d : ℕ) :
    Subsingleton (Abelian.Ext.{0} Z Y d) := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ α : Abelian.Ext.{0} Z Y d, α = 0 := fun α => by
    have hid : (𝟙 Z : Z ⟶ Z) = 0 := by ext z; exact Subsingleton.elim _ _
    have h1 : (Abelian.Ext.mk₀ (𝟙 Z)).comp α (zero_add d) = α := Abelian.Ext.mk₀_id_comp α
    rw [hid, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp] at h1
    exact h1.symm
  rw [h0 x, h0 y]

lemma ext_subsingleton_of_shortExact_mid {S : ShortComplex (ModuleCat.{0} R)}
    (hS : S.ShortExact) (Y : ModuleCat.{0} R) (d : ℕ)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y d))
    (h3 : Subsingleton (Abelian.Ext.{0} S.X₃ Y d)) :
    Subsingleton (Abelian.Ext.{0} S.X₂ Y d) := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ α : Abelian.Ext.{0} S.X₂ Y d, α = 0 := fun α => by
    have hf0 : (Abelian.Ext.mk₀ S.f).comp α (zero_add d) = 0 := Subsingleton.elim _ _
    rcases Abelian.Ext.contravariant_sequence_exact₂ hS Y α hf0 with ⟨β, hβ⟩
    have hβ0 : β = 0 := Subsingleton.elim _ _
    rw [← hβ, hβ0, Abelian.Ext.comp_zero]
  rw [h0 x, h0 y]

lemma ext_subsingleton_of_shortExact_right {S : ShortComplex (ModuleCat.{0} R)}
    (hS : S.ShortExact) (Y : ModuleCat.{0} R) (d : ℕ)
    (h1 : Subsingleton (Abelian.Ext.{0} S.X₁ Y d))
    (h2 : Subsingleton (Abelian.Ext.{0} S.X₂ Y (d + 1))) :
    Subsingleton (Abelian.Ext.{0} S.X₃ Y (d + 1)) := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ α : Abelian.Ext.{0} S.X₃ Y (d + 1), α = 0 := fun α => by
    have hg0 : (Abelian.Ext.mk₀ S.g).comp α (zero_add (d + 1)) = 0 := Subsingleton.elim _ _
    rcases Abelian.Ext.contravariant_sequence_exact₃ hS Y α hg0 (by omega : 1 + d = d + 1) with ⟨β, hβ⟩
    have hβ0 : β = 0 := Subsingleton.elim _ _
    rw [← hβ, hβ0, Abelian.Ext.comp_zero]
  rw [h0 x, h0 y]

lemma ext_not_subsingleton_of_shortExact_shift {S : ShortComplex (ModuleCat.{0} R)}
    (hS : S.ShortExact) (Y : ModuleCat.{0} R) (d : ℕ)
    (h2 : Subsingleton (Abelian.Ext.{0} S.X₂ Y d))
    (h1 : ¬ Subsingleton (Abelian.Ext.{0} S.X₁ Y d)) :
    ¬ Subsingleton (Abelian.Ext.{0} S.X₃ Y (d + 1)) := by
  intro h3
  apply h1
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ α : Abelian.Ext.{0} S.X₁ Y d, α = 0 := fun α => by
    have hc0 : hS.extClass.comp α (by omega : 1 + d = d + 1) = 0 := Subsingleton.elim _ _
    rcases Abelian.Ext.contravariant_sequence_exact₁ hS Y α (by omega : 1 + d = d + 1) hc0 with ⟨β, hβ⟩
    have hβ0 : β = 0 := Subsingleton.elim _ _
    rw [← hβ, hβ0, Abelian.Ext.comp_zero]
  rw [h0 x, h0 y]

/-- Left ideal `R e` as a submodule of `R`, for an idempotent `e : R`. -/
def idemIdeal (e : R) : Submodule R R where
  carrier := {r : R | r * e = r}
  add_mem' := fun {a b} ha hb => by change (a + b) * e = a + b; rw [add_mul, ha, hb]
  zero_mem' := by change (0 : R) * e = 0; rw [zero_mul]
  smul_mem' := fun c _ hx => by change (c * _) * e = c * _; rw [mul_assoc, hx]

/-- `R`-linear map `(ι →₀ idemIdeal e) →ₗ[R] E` over a possibly noncommutative ring `R`. -/
def finsuppIdemMap {ι E : Type} [AddCommGroup E] [Module R E] (e : R) (v : ι → E) :
    (ι →₀ idemIdeal e) →ₗ[R] E where
  toFun x := x.sum fun i r => r.1 • v i
  map_add' x y := by
    refine Finsupp.sum_add_index' (fun i => zero_smul R (v i)) (fun i r₁ r₂ => add_smul r₁.1 r₂.1 (v i))
  map_smul' c x := by
    change (c • x).sum (fun i r => r.1 • v i) = c • x.sum (fun i r => r.1 • v i)
    rw [Finsupp.sum_smul_index' (fun i => zero_smul R (v i))]
    simp only [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (c * (x i).1) • v i = c • ((x i).1 • v i)
    rw [mul_smul]

lemma finsuppIdemMap_single {ι E : Type} [AddCommGroup E] [Module R E] (e : R) (v : ι → E)
    (i : ι) (r : idemIdeal e) :
    finsuppIdemMap e v (Finsupp.single i r) = r.1 • v i := by
  simp [finsuppIdemMap, Finsupp.sum_single_index]

/-- Direct sum `⨁_{i : ι} R e` is projective in `ModuleCat.{0} R` for any idempotent `e`. -/
lemma projective_finsupp_idemIdeal (e : R) (he : e * e = e) (ι : Type) :
    Projective (ModuleCat.of R (ι →₀ idemIdeal e)) := by
  refine ⟨fun {E X} f p hp => ?_⟩
  have hsurj : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).mp hp
  have hpick : ∀ i : ι, ∃ u : E, p.hom u = f.hom (Finsupp.single i ⟨e, he⟩) :=
    fun i => hsurj _
  choose u hu using hpick
  let g_lin : (ι →₀ idemIdeal e) →ₗ[R] E := finsuppIdemMap e (fun i => e • u i)
  refine ⟨ModuleCat.ofHom g_lin, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    change p.hom (g_lin (x + y)) = f.hom (x + y)
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hx hy
  | single i r =>
    change p.hom (g_lin (Finsupp.single i r)) = f.hom (Finsupp.single i r)
    rw [show g_lin (Finsupp.single i r) = r.1 • (e • u i) from finsuppIdemMap_single e _ i r]
    rw [map_smul, map_smul, hu i, ← map_smul, ← map_smul]
    congr 1
    rw [Finsupp.smul_single, Finsupp.smul_single]
    congr 1
    apply Subtype.ext
    change r.1 * (e * e) = r.1
    rw [he, r.2]

/-- A single `R e` is projective in `ModuleCat.{0} R`. -/
lemma projective_idemIdeal (e : R) (he : e * e = e) :
    Projective (ModuleCat.of R (idemIdeal e)) := by
  refine ⟨fun {E X} f p hp => ?_⟩
  rcases (ModuleCat.epi_iff_surjective p).mp hp (f.hom ⟨e, he⟩) with ⟨u, hu⟩
  refine ⟨ModuleCat.ofHom
    { toFun := fun r => r.1 • (e • u)
      map_add' := fun r₁ r₂ => add_smul r₁.1 r₂.1 (e • u)
      map_smul' := fun c r => by
        change (c * r.1) • (e • u) = c • (r.1 • (e • u))
        rw [mul_smul] }, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change p.hom (r.1 • (e • u)) = f.hom r
  rw [map_smul, map_smul, hu, ← map_smul, ← map_smul]
  congr 1
  apply Subtype.ext
  change r.1 * (e * e) = r.1
  rw [he, r.2]

end ExtHelpers

/-- Simple left `R`-module `S_a` supported at vertex `a : Fin m`, with carrier `ℚ`. -/
structure SimpleMod {R : Type} [Ring R] [Algebra ℚ R] {m : ℕ}
    (D : TriangularData R m) (a : Fin m) where
  val : ℚ

namespace SimpleMod

variable {R : Type} [Ring R] [Algebra ℚ R] {m : ℕ} (D : TriangularData R m) (a : Fin m)

lemma ext {x y : SimpleMod D a} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (SimpleMod D a) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  nsmul_zero x := ext D a (zero_nsmul x.val)
  nsmul_succ n x := ext D a (succ_nsmul x.val n)
  zsmul_zero' x := ext D a (zero_zsmul x.val)
  zsmul_succ' n x := ext D a (by
    change ((n + 1 : ℕ) : ℤ) • x.val = ((n : ℤ) • x.val) + x.val
    simp; ring)
  zsmul_neg' n x := ext D a (by
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [Int.negSucc_eq]; push_cast; simp; ring)
  add_assoc x y z := ext D a (add_assoc x.val y.val z.val)
  zero_add x := ext D a (zero_add x.val)
  add_zero x := ext D a (add_zero x.val)
  neg_add_cancel x := ext D a (neg_add_cancel x.val)
  add_comm x y := ext D a (add_comm x.val y.val)
  sub_eq_add_neg x y := ext D a (sub_eq_add_neg x.val y.val)

instance : Module R (SimpleMod D a) where
  smul r x := ⟨D.scalar a r * x.val⟩
  one_smul x := ext D a (by change D.scalar a 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul r s x := ext D a (by
    change D.scalar a (r * s) * x.val = D.scalar a r * (D.scalar a s * x.val)
    rw [map_mul, mul_assoc])
  smul_zero r := ext D a (mul_zero _)
  smul_add r x y := ext D a (mul_add _ _ _)
  add_smul r s x := ext D a (by
    change D.scalar a (r + s) * x.val = D.scalar a r * x.val + D.scalar a s * x.val
    rw [map_add, add_mul])
  zero_smul x := ext D a (by change D.scalar a 0 * x.val = 0; rw [map_zero, zero_mul])

end SimpleMod

namespace TriangularData

variable {R : Type} [Ring R] [Algebra ℚ R] {m : ℕ} (D : TriangularData R m)

lemma scalar_e_self (a : Fin m) : D.scalar a (D.e a) = 1 := by
  have h := D.diag a (D.e a)
  rw [D.idem a, D.idem a] at h
  by_contra hne
  have h1 : algebraMap ℚ R (D.scalar a (D.e a) - 1) * D.e a = 0 := by
    rw [map_sub, map_one, sub_mul, one_mul, ← h, sub_self]
  have hinv : D.scalar a (D.e a) - 1 ≠ 0 := sub_ne_zero.mpr hne
  have h2 := congrArg (fun x => algebraMap ℚ R (D.scalar a (D.e a) - 1)⁻¹ * x) h1
  rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hinv, map_one, one_mul] at h2
  exact D.e_ne_zero a h2

lemma scalar_e_ne (a b : Fin m) (hab : a ≠ b) : D.scalar a (D.e b) = 0 := by
  have h := D.diag a (D.e b)
  rw [D.orth a b hab, zero_mul] at h
  by_contra hne
  have h2 := congrArg (fun x => algebraMap ℚ R (D.scalar a (D.e b))⁻¹ * x) h.symm
  rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h2
  exact D.e_ne_zero a h2

lemma e_mul_alg_mul_e (a b : Fin m) (q : ℚ) (x : R) :
    D.e a * (algebraMap ℚ R q * (D.e b * x)) = algebraMap ℚ R q * ((D.e a * D.e b) * x) := by
  rw [← mul_assoc, ← Algebra.commutes, mul_assoc, ← mul_assoc (D.e a)]

/-- The `ℚ`-subspace `{z : Z | e t • z = z}` of any left `R`-module `Z`. -/
def vertexSub (Z : ModuleCat.{0} R) (t : Fin m) :
    @Submodule ℚ Z _ _ (Module.compHom Z (algebraMap ℚ R)) :=
  letI : Module ℚ Z := Module.compHom Z (algebraMap ℚ R)
  { carrier := {z : Z | D.e t • z = z}
    add_mem' := fun ha hb => by change D.e t • (_ + _) = _ + _; rw [smul_add, ha, hb]
    zero_mem' := by change D.e t • (0 : Z) = 0; rw [smul_zero]
    smul_mem' := fun c z hz => by
      change D.e t • (algebraMap ℚ R c • z) = algebraMap ℚ R c • z
      rw [← mul_smul, ← Algebra.commutes, mul_smul, hz] }

/-- Downward induction proving `Ext^d(Z, Y) = 0` for `Z` vanishing below `m - k` and `k ≤ d`. -/
lemma ext_vanish_of_support_ge (k : ℕ) (hk : k ≤ m) :
    ∀ (Z : ModuleCat.{0} R),
      (∀ a : Fin m, a.1 < m - k → ∀ z : Z, D.e a • z = 0) →
      ∀ (d : ℕ), k ≤ d → ∀ (Y : ModuleCat.{0} R),
        Subsingleton (Abelian.Ext.{0} Z Y d) := by
  induction k with
  | zero =>
    intro Z hZ d _ Y
    have : Subsingleton Z := by
      refine ⟨fun x y => ?_⟩
      have h0 : ∀ z : Z, z = 0 := fun z => by
        calc z = (1 : R) • z := (one_smul R z).symm
          _ = (∑ a : Fin m, D.e a) • z := by rw [D.sum_e]
          _ = ∑ a : Fin m, D.e a • z := Finset.sum_smul
          _ = ∑ _a : Fin m, (0 : Z) := Finset.sum_congr rfl fun a _ =>
              hZ a (by omega) z
          _ = 0 := Finset.sum_const_zero
      rw [h0 x, h0 y]
    exact ext_subsingleton_of_subsingleton d
  | succ k ih =>
    intro Z hZ d hd Y
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
    let t : Fin m := ⟨m - (k + 1), by omega⟩
    let _ : Module ℚ Z := Module.compHom Z (algebraMap ℚ R)
    let V := D.vertexSub Z t
    let b := Module.Basis.ofVectorSpace ℚ V
    let ι : Type := Module.Basis.ofVectorSpaceIndex ℚ V
    let P : ModuleCat.{0} R := ModuleCat.of R (ι →₀ idemIdeal (D.e t))
    have hPproj : Projective P := projective_finsupp_idemIdeal (D.e t) (D.idem t) ι
    let π_lin : (ι →₀ idemIdeal (D.e t)) →ₗ[R] Z := finsuppIdemMap (D.e t) (fun i => (b i).1)
    let K_sub : Submodule R (ι →₀ idemIdeal (D.e t)) := LinearMap.ker π_lin
    let W_sub : Submodule R Z := LinearMap.range π_lin
    let K_obj : ModuleCat.{0} R := ModuleCat.of R K_sub
    let W_obj : ModuleCat.{0} R := ModuleCat.of R W_sub
    let C_obj : ModuleCat.{0} R := ModuleCat.of R (Z ⧸ W_sub)
    -- `K_obj` vanishes on all `a < m - k`
    have hK_supp : ∀ a : Fin m, a.1 < m - k → ∀ x : K_obj, D.e a • x = 0 := by
      intro a ha ⟨x, hx⟩
      apply Subtype.ext
      change D.e a • x = 0
      by_cases hlt : a.1 < m - (k + 1)
      · ext i
        change D.e a * (x i).1 = 0
        have hat : a < t := Fin.lt_def.mpr hlt
        calc D.e a * (x i).1 = D.e a * ((x i).1 * D.e t) := by rw [(x i).2]
          _ = D.e a * (x i).1 * D.e t := by rw [mul_assoc]
          _ = 0 := D.tri a t hat (x i).1
      · have hat : a = t := Fin.ext (by dsimp [t]; omega)
        subst hat
        have hπ0 : π_lin x = 0 := hx
        have hcoeff : ∀ i : ι, D.scalar t (x i).1 = 0 := by
          have hsum0 : (∑ i ∈ x.support, D.scalar t (x i).1 • (b i)) = (0 : V) := by
            apply Subtype.ext
            have h1 : D.e t • π_lin x = 0 := by rw [hπ0, smul_zero]
            have h2 : π_lin x = ∑ i ∈ x.support, (x i).1 • (b i).1 := rfl
            rw [h2, Finset.smul_sum] at h1
            have hterm : ∀ i ∈ x.support,
                D.e t • ((x i).1 • (b i).1) = (D.scalar t (x i).1 • b i).1 := by
              intro i _
              calc D.e t • ((x i).1 • (b i).1)
                  = (D.e t * (x i).1) • (b i).1 := by rw [mul_smul]
                _ = (D.e t * ((x i).1 * D.e t)) • (b i).1 := by rw [(x i).2]
                _ = (D.e t * (x i).1 * D.e t) • (b i).1 := by rw [mul_assoc]
                _ = (algebraMap ℚ R (D.scalar t (x i).1) * D.e t) • (b i).1 := by rw [D.diag t]
                _ = algebraMap ℚ R (D.scalar t (x i).1) • (D.e t • (b i).1) := by rw [mul_smul]
                _ = algebraMap ℚ R (D.scalar t (x i).1) • (b i).1 := by rw [(b i).2]
                _ = (D.scalar t (x i).1 • b i).1 := rfl
            rw [Finset.sum_congr rfl hterm] at h1
            simpa [AddSubmonoidClass.coe_finsetSum] using h1
          intro i
          have hlin := Fintype.linearIndependent_iff.mp
            (b.linearIndependent.comp (Subtype.val : x.support → ι) Subtype.val_injective)
          by_cases hi : i ∈ x.support
          · have hsum' : ∑ j : x.support, D.scalar t (x j.1).1 • b j.1 = 0 := by
              rw [Finset.univ_eq_attach, Finset.sum_attach (s := x.support)
                (f := fun j => D.scalar t (x j).1 • b j)]
              exact hsum0
            exact hlin (fun j => D.scalar t (x j.1).1) hsum' ⟨i, hi⟩
          · have hxi : x i = 0 := Finsupp.notMem_support_iff.mp hi
            rw [hxi]; change D.scalar t 0 = 0; exact map_zero _
        ext i
        change D.e t * (x i).1 = 0
        calc D.e t * (x i).1 = D.e t * ((x i).1 * D.e t) := by rw [(x i).2]
          _ = D.e t * (x i).1 * D.e t := by rw [mul_assoc]
          _ = algebraMap ℚ R (D.scalar t (x i).1) * D.e t := D.diag t (x i).1
          _ = algebraMap ℚ R 0 * D.e t := by rw [hcoeff i]
          _ = 0 := by rw [map_zero, zero_mul]
    -- `C_obj` vanishes on all `a < m - k`
    have hC_supp : ∀ a : Fin m, a.1 < m - k → ∀ z : C_obj, D.e a • z = 0 := by
      intro a ha z
      induction z using Submodule.Quotient.induction_on with
      | H z =>
        change Submodule.Quotient.mk (D.e a • z) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        by_cases hlt : a.1 < m - (k + 1)
        · rw [hZ a hlt z]; exact W_sub.zero_mem
        · have hat : a = t := Fin.ext (by dsimp [t]; omega)
          subst hat
          have hv : D.e t • z ∈ V := by
            change D.e t • (D.e t • z) = D.e t • z
            rw [← mul_smul, D.idem t]
          let v : V := ⟨D.e t • z, hv⟩
          have hrep := b.linearCombination_repr v
          let p : ι →₀ idemIdeal (D.e t) :=
            ∑ i ∈ (b.repr v).support,
              Finsupp.single i ⟨algebraMap ℚ R (b.repr v i) * D.e t, by
                change algebraMap ℚ R (b.repr v i) * D.e t * D.e t = _
                rw [mul_assoc, D.idem t]⟩
          refine ⟨p, ?_⟩
          have hπp : π_lin p = ∑ i ∈ (b.repr v).support,
              (algebraMap ℚ R (b.repr v i) * D.e t) • (b i).1 := by
            simp only [p, map_sum, π_lin]
            refine Finset.sum_congr rfl fun i _ => finsuppIdemMap_single (D.e t) _ i _
          rw [hπp]
          have hterm : ∀ i ∈ (b.repr v).support,
              (algebraMap ℚ R (b.repr v i) * D.e t) • (b i).1 = (b.repr v i • b i).1 := by
            intro i _
            rw [mul_smul, (b i).2]; rfl
          rw [Finset.sum_congr rfl hterm]
          have hval : (∑ i ∈ (b.repr v).support, (b.repr v i • b i).1) = D.e t • z := by
            have h1 := congrArg Subtype.val hrep
            rw [Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum] at h1
            exact h1
          exact hval
    -- Short exact sequence 1: `0 → K_obj → P → W_obj → 0`
    let S₁ : ShortComplex (ModuleCat.{0} R) :=
      { X₁ := K_obj, X₂ := P, X₃ := W_obj
        f := ModuleCat.ofHom K_sub.subtype
        g := ModuleCat.ofHom π_lin.rangeRestrict
        zero := by ext ⟨x, hx⟩; exact hx }
    have hS₁ : S₁.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx =>
          ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩ }
    -- Short exact sequence 2: `0 → W_obj → Z → C_obj → 0`
    let S₂ : ShortComplex (ModuleCat.{0} R) :=
      { X₁ := W_obj, X₂ := Z, X₃ := C_obj
        f := ModuleCat.ofHom W_sub.subtype
        g := ModuleCat.ofHom W_sub.mkQ
        zero := by ext ⟨x, hx⟩; exact (Submodule.Quotient.mk_eq_zero W_sub).mpr hx }
    have hS₂ : S₂.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx =>
          ⟨⟨x, (Submodule.Quotient.mk_eq_zero W_sub).mp hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.Quotient.mk_surjective W_sub) }
    have hK_ext : Subsingleton (Abelian.Ext.{0} K_obj Y d') :=
      ih (by omega) K_obj hK_supp d' (by omega) Y
    have hP_ext : Subsingleton (Abelian.Ext.{0} P Y (d' + 1)) :=
      Abelian.Ext.subsingleton_of_projective P Y d'
    have hW_ext : Subsingleton (Abelian.Ext.{0} W_obj Y (d' + 1)) :=
      ext_subsingleton_of_shortExact_right hS₁ Y d' hK_ext hP_ext
    have hC_ext : Subsingleton (Abelian.Ext.{0} C_obj Y (d' + 1)) :=
      ih (by omega) C_obj hC_supp (d' + 1) (by omega) Y
    exact ext_subsingleton_of_shortExact_mid hS₂ Y (d' + 1) hW_ext hC_ext

/-- Any triangular `ℚ`-algebra indexed by `Fin m` (`1 ≤ m`) has global dimension `≤ m - 1`. -/
theorem triangular_glDimLE (D : TriangularData R m) (hm : 1 ≤ m) : GlDimLE R (m - 1) := by
  intro X Y
  have h := D.ext_vanish_of_support_ge m le_rfl X (fun a ha => by omega) m le_rfl Y
  have hEq : m - 1 + 1 = m := by omega
  rwa [hEq]

/-- If `Z` is supported strictly above `k₁`, then `Ext^d(Z, S_{k₁}) = 0` for all `d`. -/
lemma ext_vanish_of_support_gt (k₁ : Fin m) :
    ∀ (d : ℕ) (Z : ModuleCat.{0} R),
      (∀ a : Fin m, a ≤ k₁ → ∀ z : Z, D.e a • z = 0) →
      Subsingleton (Abelian.Ext.{0} Z (ModuleCat.of R (SimpleMod D k₁)) d) := by
  intro d
  induction d with
  | zero =>
    intro Z hZ
    refine ⟨fun x y => ?_⟩
    apply Abelian.Ext.homEquiv₀.injective
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    have hzero : ∀ (f : Z ⟶ ModuleCat.of R (SimpleMod D k₁)), f.hom z = 0 := fun f => by
      have h1 : D.e k₁ • f.hom z = f.hom (D.e k₁ • z) := (map_smul f.hom (D.e k₁) z).symm
      rw [hZ k₁ le_rfl z, map_zero] at h1
      apply SimpleMod.ext D k₁
      have hv := congrArg SimpleMod.val h1
      change D.scalar k₁ (D.e k₁) * (f.hom z).val = 0 at hv
      rw [D.scalar_e_self k₁, one_mul] at hv
      exact hv
    rw [hzero (Abelian.Ext.homEquiv₀ x), hzero (Abelian.Ext.homEquiv₀ y)]
  | succ d ih =>
    intro Z hZ
    let summand : {a : Fin m // k₁ < a} → Type := fun a => Z →₀ idemIdeal (D.e a.1)
    let P : ModuleCat.{0} R := ModuleCat.of R (∀ a : {a : Fin m // k₁ < a}, summand a)
    have hPproj : Projective P := by
      refine ⟨fun {E X} f p hp => ?_⟩
      have hsurj : Function.Surjective p.hom := (ModuleCat.epi_iff_surjective p).mp hp
      let incl : ∀ a : {a : Fin m // k₁ < a}, summand a →ₗ[R] P := fun a =>
        LinearMap.single R summand a
      have hpick : ∀ (a : {a : Fin m // k₁ < a}) (z : Z),
          ∃ u : E, p.hom u = f.hom (incl a (Finsupp.single z ⟨D.e a.1, D.idem a.1⟩)) :=
        fun a z => hsurj _
      choose u hu using hpick
      let g_part : ∀ a : {a : Fin m // k₁ < a}, summand a →ₗ[R] E := fun a =>
        finsuppIdemMap (D.e a.1) (fun z => D.e a.1 • u a z)
      let g_lin : (∀ a : {a : Fin m // k₁ < a}, summand a) →ₗ[R] E :=
        { toFun := fun x => ∑ a : {a : Fin m // k₁ < a}, g_part a (x a)
          map_add' := fun x y => by simp [map_add, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            change (∑ a, g_part a (c • x a)) = c • ∑ a, g_part a (x a)
            simp [map_smul, Finset.smul_sum] }
      refine ⟨ModuleCat.ofHom g_lin, ?_⟩
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      have hx_eq : x = ∑ a : {a : Fin m // k₁ < a}, incl a (x a) := by
        funext a
        rw [Finset.sum_apply, Finset.sum_eq_single a]
        · change x a = Pi.single (M := summand) a (x a) a; simp
        · intro b _ hba; change Pi.single (M := summand) b (x b) a = 0; simp [Pi.single_eq_of_ne (Ne.symm hba)]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      conv_rhs => rw [hx_eq, map_sum]
      change p.hom (∑ a, g_part a (x a)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      induction x a using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add]
        exact congrArg₂ (· + ·) h₁ h₂
      | single z r =>
        change p.hom (g_part a (Finsupp.single z r)) = f.hom (incl a (Finsupp.single z r))
        rw [show g_part a (Finsupp.single z r) = r.1 • (D.e a.1 • u a z) from
          finsuppIdemMap_single (D.e a.1) _ z r]
        rw [map_smul, map_smul, hu a z, ← map_smul, ← map_smul]
        congr 1
        rw [← map_smul, ← map_smul]
        congr 1
        rw [Finsupp.smul_single, Finsupp.smul_single]
        congr 1
        apply Subtype.ext
        change r.1 * (D.e a.1 * D.e a.1) = r.1
        rw [D.idem a.1, r.2]
    let π_part : ∀ a : {a : Fin m // k₁ < a}, summand a →ₗ[R] Z := fun a =>
      finsuppIdemMap (D.e a.1) (fun z => z)
    let π_lin : (∀ a : {a : Fin m // k₁ < a}, summand a) →ₗ[R] Z :=
      { toFun := fun x => ∑ a : {a : Fin m // k₁ < a}, π_part a (x a)
        map_add' := fun x y => by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          change (∑ a, π_part a (c • x a)) = c • ∑ a, π_part a (x a)
          simp [map_smul, Finset.smul_sum] }
    have hπ_surj : Function.Surjective π_lin := by
      intro z
      refine ⟨fun a => Finsupp.single z ⟨D.e a.1, D.idem a.1⟩, ?_⟩
      change ∑ a : {a : Fin m // k₁ < a}, π_part a (Finsupp.single z ⟨D.e a.1, D.idem a.1⟩) = z
      have hterm : ∀ a : {a : Fin m // k₁ < a},
          π_part a (Finsupp.single z ⟨D.e a.1, D.idem a.1⟩) = D.e a.1 • z :=
        fun a => finsuppIdemMap_single (D.e a.1) _ z _
      simp_rw [hterm]
      have hsum : (∑ a : Fin m, D.e a • z) = z := by
        rw [← Finset.sum_smul, D.sum_e, one_smul]
      conv_rhs => rw [← hsum]
      rw [← Finset.sum_subtype (Finset.univ.filter fun a : Fin m => k₁ < a)
        (fun a => by simp) (fun a => D.e a • z)]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro a _ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      exact hZ a ha z
    let K_sub : Submodule R (∀ a : {a : Fin m // k₁ < a}, summand a) := LinearMap.ker π_lin
    let K_obj : ModuleCat.{0} R := ModuleCat.of R K_sub
    have hK_supp : ∀ b : Fin m, b ≤ k₁ → ∀ x : K_obj, D.e b • x = 0 := by
      intro b hb ⟨x, _⟩
      apply Subtype.ext
      ext a z
      change D.e b * (x a z).1 = 0
      have hba : b < a.1 := lt_of_le_of_lt hb a.2
      calc D.e b * (x a z).1 = D.e b * ((x a z).1 * D.e a.1) := by rw [(x a z).2]
        _ = D.e b * (x a z).1 * D.e a.1 := by rw [mul_assoc]
        _ = 0 := D.tri b a.1 hba (x a z).1
    let S : ShortComplex (ModuleCat.{0} R) :=
      { X₁ := K_obj, X₂ := P, X₃ := Z
        f := ModuleCat.ofHom K_sub.subtype
        g := ModuleCat.ofHom π_lin
        zero := by ext ⟨x, hx⟩; exact hx }
    have hS : S.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr hπ_surj }
    exact ext_subsingleton_of_shortExact_right hS _ d (ih K_obj hK_supp)
      (Abelian.Ext.subsingleton_of_projective P _ d)

/-- Isolated zero-relation chain hypothesis from `k₀` to `k₁` in a triangular `ℚ`-algebra `R`. -/
structure ChainData (k₀ k₁ : Fin m) where
  hle : k₀ ≤ k₁
  arrow : ∀ (k : Fin m), k₀ ≤ k → k < k₁ → R
  arrow_mem : ∀ (k : Fin m) (hk₀ : k₀ ≤ k) (hk₁ : k < k₁),
    D.e ⟨k.1 + 1, by omega⟩ * arrow k hk₀ hk₁ * D.e k = arrow k hk₀ hk₁
  arrow_ne_zero : ∀ (k : Fin m) (hk₀ : k₀ ≤ k) (hk₁ : k < k₁),
    arrow k hk₀ hk₁ ≠ 0
  next_span : ∀ (k : Fin m) (hk₀ : k₀ ≤ k) (hk₁ : k < k₁) (r : R),
    ∃ c : ℚ, D.e ⟨k.1 + 1, by omega⟩ * r * D.e k = algebraMap ℚ R c * arrow k hk₀ hk₁
  skip_zero : ∀ (k : Fin m), k₀ ≤ k → k < k₁ →
    ∀ (a : Fin m), k.1 + 1 < a.1 → a ≤ k₁ → ∀ r : R, D.e a * r * D.e k = 0

/-- Dimension shifting along an isolated zero-relation chain proves `Ext^{k₁ - k₀}(S_{k₀}, S_{k₁}) ≠ 0`. -/
theorem ext_chain_not_subsingleton {k₀ k₁ : Fin m} (C : D.ChainData k₀ k₁) :
    ¬ Subsingleton (Abelian.Ext.{0}
      (ModuleCat.of R (SimpleMod D k₀))
      (ModuleCat.of R (SimpleMod D k₁)) (k₁.1 - k₀.1)) := by
  have hshift : ∀ (d : ℕ) (k : Fin m) (hk₀ : k₀ ≤ k) (hk₁ : k ≤ k₁),
      k₁.1 - k.1 = d →
      ¬ Subsingleton (Abelian.Ext.{0}
        (ModuleCat.of R (SimpleMod D k))
        (ModuleCat.of R (SimpleMod D k₁)) d) := by
    intro d
    induction d with
    | zero =>
      intro k _ hk₁ hdiff hsub
      have hkeq : k = k₁ := Fin.ext (by
        have hle : k.1 ≤ k₁.1 := Fin.le_def.mp hk₁
        omega)
      subst hkeq
      have hid0 : (𝟙 (ModuleCat.of R (SimpleMod D k)) :
          ModuleCat.of R (SimpleMod D k) ⟶ ModuleCat.of R (SimpleMod D k)) = 0 :=
        Abelian.Ext.homEquiv₀.symm.injective (@Subsingleton.elim _ hsub _ _)
      have h10 : (1 : ℚ) = 0 := by
        have := congrArg (fun f : ModuleCat.of R (SimpleMod D k) ⟶
          ModuleCat.of R (SimpleMod D k) => (f.hom ⟨1⟩).val) hid0
        exact this
      exact one_ne_zero h10
    | succ d ih =>
      intro k hk₀ hk₁ hdiff
      have hk_lt : k < k₁ := Fin.lt_def.mpr (by
        have hle : k.1 ≤ k₁.1 := Fin.le_def.mp hk₁
        omega)
      let k' : Fin m := ⟨k.1 + 1, by omega⟩
      have hk'0 : k₀ ≤ k' := Fin.le_def.mpr (by have := Fin.le_def.mp hk₀; dsimp [k']; omega)
      have hk'1 : k' ≤ k₁ := Fin.le_def.mpr (by have := Fin.lt_def.mp hk_lt; dsimp [k']; omega)
      have hih := ih k' hk'0 hk'1 (by dsimp [k']; omega)
      let P_obj : ModuleCat.{0} R := ModuleCat.of R (idemIdeal (D.e k))
      have hPproj : Projective P_obj := projective_idemIdeal (D.e k) (D.idem k)
      let N_sub : Submodule R (idemIdeal (D.e k)) :=
        { carrier := {r : idemIdeal (D.e k) | ∀ a : Fin m, a ≤ k₁ → D.e a * r.1 = 0}
          add_mem' := fun ha hb a ha1 => by
            change D.e a * (_ + _) = 0; rw [mul_add, ha a ha1, hb a ha1, add_zero]
          zero_mem' := fun a _ => by change D.e a * 0 = 0; exact mul_zero _
          smul_mem' := fun c r hr a ha1 => by
            change D.e a * (c * r.1) = 0
            calc D.e a * (c * r.1) = (D.e a * c * 1) * r.1 := by rw [mul_one, mul_assoc]
              _ = (D.e a * c * ∑ b : Fin m, D.e b) * r.1 := by rw [D.sum_e]
              _ = ∑ b : Fin m, (D.e a * c * D.e b) * r.1 := by
                  rw [Finset.mul_sum, Finset.sum_mul]
              _ = ∑ b : Fin m, (D.e a * c * D.e b) * (D.e b * r.1) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  calc (D.e a * c * D.e b) * r.1
                      = (D.e a * c * (D.e b * D.e b)) * r.1 := by rw [D.idem b]
                    _ = (D.e a * c * D.e b) * (D.e b * r.1) := by simp only [mul_assoc]
              _ = ∑ _b : Fin m, (0 : R) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  by_cases hba : a < b
                  · rw [D.tri a b hba c, zero_mul]
                  · have hbk₁ : b ≤ k₁ := le_trans (not_lt.mp hba) ha1
                    rw [hr b hbk₁, mul_zero]
              _ = 0 := Finset.sum_const_zero }
      let N_obj : ModuleCat.{0} R := ModuleCat.of R N_sub
      let Q_obj : ModuleCat.{0} R := ModuleCat.of R (idemIdeal (D.e k) ⧸ N_sub)
      have hN_supp : ∀ a : Fin m, a ≤ k₁ → ∀ x : N_obj, D.e a • x = 0 := by
        intro a ha ⟨x, hx⟩
        apply Subtype.ext; apply Subtype.ext
        exact hx a ha
      have hQ_ext : Subsingleton (Abelian.Ext.{0} Q_obj (ModuleCat.of R (SimpleMod D k₁)) d) := by
        cases d with
        | zero =>
          refine ⟨fun x y => ?_⟩
          apply Abelian.Ext.homEquiv₀.injective
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
          induction q using Submodule.Quotient.induction_on with
          | H r =>
            have hzero : ∀ f : Q_obj ⟶ ModuleCat.of R (SimpleMod D k₁),
                f.hom (Submodule.Quotient.mk r) = 0 := fun f => by
              have hr_eq : r = r.1 • ⟨D.e k, D.idem k⟩ := by
                apply Subtype.ext; change r.1 = r.1 * D.e k; exact r.2.symm
              have h1 : f.hom (Submodule.Quotient.mk r) =
                  r.1 • f.hom (Submodule.Quotient.mk ⟨D.e k, D.idem k⟩) := by
                conv_lhs => rw [hr_eq]
                exact map_smul f.hom r.1 (Submodule.Quotient.mk (p := N_sub) ⟨D.e k, D.idem k⟩)
              have h2 : f.hom (Submodule.Quotient.mk ⟨D.e k, D.idem k⟩) = 0 := by
                have hk_idem : (⟨D.e k, D.idem k⟩ : idemIdeal (D.e k)) =
                    D.e k • ⟨D.e k, D.idem k⟩ := by
                  apply Subtype.ext; change D.e k = D.e k * D.e k; exact (D.idem k).symm
                have hs := map_smul f.hom (D.e k) (Submodule.Quotient.mk (p := N_sub) ⟨D.e k, D.idem k⟩)
                rw [← Submodule.Quotient.mk_smul, ← hk_idem] at hs
                apply SimpleMod.ext D k₁
                have hv := congrArg SimpleMod.val hs
                change (f.hom _).val = D.scalar k₁ (D.e k) * (f.hom _).val at hv
                rw [D.scalar_e_ne k₁ k (ne_of_gt hk_lt), zero_mul] at hv
                exact hv
              rw [h1, h2, smul_zero]
            rw [hzero (Abelian.Ext.homEquiv₀ x), hzero (Abelian.Ext.homEquiv₀ y)]
        | succ d' =>
          let SN : ShortComplex (ModuleCat.{0} R) :=
            { X₁ := N_obj, X₂ := P_obj, X₃ := Q_obj
              f := ModuleCat.ofHom N_sub.subtype
              g := ModuleCat.ofHom N_sub.mkQ
              zero := by ext ⟨x, hx⟩; exact (Submodule.Quotient.mk_eq_zero N_sub).mpr hx }
          have hSN : SN.ShortExact :=
            { exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx =>
                ⟨⟨x, (Submodule.Quotient.mk_eq_zero N_sub).mp hx⟩, rfl⟩
              mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
              epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.Quotient.mk_surjective N_sub) }
          exact ext_subsingleton_of_shortExact_right hSN _ d'
            (D.ext_vanish_of_support_gt k₁ d' N_obj hN_supp)
            (Abelian.Ext.subsingleton_of_projective P_obj _ d')
      let α : R := C.arrow k hk₀ hk_lt
      have hα_mem : D.e k' * α * D.e k = α := C.arrow_mem k hk₀ hk_lt
      have hα_right : α * D.e k = α := by
        calc α * D.e k = (D.e k' * α * D.e k) * D.e k := by rw [hα_mem]
          _ = D.e k' * α * (D.e k * D.e k) := by rw [mul_assoc]
          _ = D.e k' * α * D.e k := by rw [D.idem k]
          _ = α := hα_mem
      have hα_left : D.e k' * α = α := by
        calc D.e k' * α = D.e k' * (D.e k' * α * D.e k) := by rw [hα_mem]
          _ = (D.e k' * D.e k') * α * D.e k := by simp only [mul_assoc]
          _ = D.e k' * α * D.e k := by rw [D.idem k']
          _ = α := hα_mem
      let incl_lin : SimpleMod D k' →ₗ[R] (idemIdeal (D.e k) ⧸ N_sub) :=
        { toFun := fun q => Submodule.Quotient.mk ⟨algebraMap ℚ R q.val * α, by
            change algebraMap ℚ R q.val * α * D.e k = algebraMap ℚ R q.val * α
            rw [mul_assoc, hα_right]⟩
          map_add' := fun q₁ q₂ => by
            rw [← Submodule.Quotient.mk_add]
            congr 1; apply Subtype.ext
            change algebraMap ℚ R (q₁.val + q₂.val) * α =
              algebraMap ℚ R q₁.val * α + algebraMap ℚ R q₂.val * α
            rw [map_add, add_mul]
          map_smul' := fun r q => by
            change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
            intro a ha1
            change D.e a * (algebraMap ℚ R (D.scalar k' r * q.val) * α -
              r * (algebraMap ℚ R q.val * α)) = 0
            have hmain : D.e a * (algebraMap ℚ R (D.scalar k' r) * α) - D.e a * (r * α) = 0 := by
              by_cases hlt : a < k'
              · have h1 : D.e a * (algebraMap ℚ R (D.scalar k' r) * α) = 0 := by
                  rw [← hα_left, D.e_mul_alg_mul_e, D.orth a k' (ne_of_lt hlt), zero_mul, mul_zero]
                have h2 : D.e a * (r * α) = 0 := by
                  rw [← hα_left, ← mul_assoc, ← mul_assoc, D.tri a k' hlt r, zero_mul]
                rw [h1, h2, sub_self]
              · by_cases heq : a = k'
                · subst a
                  have h1 : D.e k' * (algebraMap ℚ R (D.scalar k' r) * α) =
                      algebraMap ℚ R (D.scalar k' r) * α := by
                    rw [← hα_left, D.e_mul_alg_mul_e, D.idem k', hα_left]
                  have h2 : D.e k' * (r * α) = algebraMap ℚ R (D.scalar k' r) * α := by
                    calc D.e k' * (r * α)
                        = D.e k' * (r * (D.e k' * α)) := by rw [hα_left]
                      _ = (D.e k' * r * D.e k') * α := by simp only [mul_assoc]
                      _ = (algebraMap ℚ R (D.scalar k' r) * D.e k') * α := by rw [D.diag k' r]
                      _ = algebraMap ℚ R (D.scalar k' r) * (D.e k' * α) := by rw [mul_assoc]
                      _ = algebraMap ℚ R (D.scalar k' r) * α := by rw [hα_left]
                  rw [h1, h2, sub_self]
                · have hgt : k.1 + 1 < a.1 := by
                    have h1 : k'.1 ≤ a.1 := Fin.le_def.mp (not_lt.mp hlt)
                    have h2 : a.1 ≠ k'.1 := fun h => heq (Fin.ext h)
                    dsimp [k'] at h1 h2; omega
                  have h1 : D.e a * (algebraMap ℚ R (D.scalar k' r) * α) = 0 := by
                    rw [← hα_left, D.e_mul_alg_mul_e, D.orth a k' heq, zero_mul, mul_zero]
                  have h2 : D.e a * (r * α) = 0 := by
                    calc D.e a * (r * α)
                        = D.e a * (r * (α * D.e k)) := by rw [hα_right]
                      _ = D.e a * (r * α) * D.e k := by simp only [mul_assoc]
                      _ = 0 := C.skip_zero k hk₀ hk_lt a hgt ha1 (r * α)
                  rw [h1, h2, sub_self]
            have hmain2 : algebraMap ℚ R q.val *
                (D.e a * (algebraMap ℚ R (D.scalar k' r) * α) - D.e a * (r * α)) = 0 := by
              rw [hmain, mul_zero]
            rw [mul_sub] at hmain2
            rw [mul_sub, map_mul]
            have hL : D.e a * (algebraMap ℚ R (D.scalar k' r) * algebraMap ℚ R q.val * α) =
                algebraMap ℚ R q.val * (D.e a * (algebraMap ℚ R (D.scalar k' r) * α)) := by
              calc D.e a * (algebraMap ℚ R (D.scalar k' r) * algebraMap ℚ R q.val * α)
                  = D.e a * (algebraMap ℚ R q.val * (algebraMap ℚ R (D.scalar k' r) * α)) := by
                      rw [← map_mul, mul_comm (D.scalar k' r) q.val, map_mul, mul_assoc]
                _ = (D.e a * algebraMap ℚ R q.val) * (algebraMap ℚ R (D.scalar k' r) * α) := by
                      rw [mul_assoc]
                _ = (algebraMap ℚ R q.val * D.e a) * (algebraMap ℚ R (D.scalar k' r) * α) := by
                      rw [← Algebra.commutes q.val (D.e a)]
                _ = algebraMap ℚ R q.val * (D.e a * (algebraMap ℚ R (D.scalar k' r) * α)) := by
                      rw [mul_assoc]
            have hR : D.e a * (r * (algebraMap ℚ R q.val * α)) =
                algebraMap ℚ R q.val * (D.e a * (r * α)) := by
              calc D.e a * (r * (algebraMap ℚ R q.val * α))
                  = D.e a * ((r * algebraMap ℚ R q.val) * α) := by rw [mul_assoc]
                _ = D.e a * ((algebraMap ℚ R q.val * r) * α) := by rw [Algebra.commutes]
                _ = (D.e a * algebraMap ℚ R q.val) * (r * α) := by simp only [mul_assoc]
                _ = (algebraMap ℚ R q.val * D.e a) * (r * α) := by rw [Algebra.commutes]
                _ = algebraMap ℚ R q.val * (D.e a * (r * α)) := by rw [mul_assoc]
            rw [hL, hR]
            exact hmain2 }
      let proj_lin : (idemIdeal (D.e k) ⧸ N_sub) →ₗ[R] SimpleMod D k :=
        Submodule.liftQ N_sub
          { toFun := fun r => ⟨D.scalar k r.1⟩
            map_add' := fun r₁ r₂ => SimpleMod.ext D k (map_add (D.scalar k) r₁.1 r₂.1)
            map_smul' := fun c r => SimpleMod.ext D k (map_mul (D.scalar k) c r.1) }
          (by
            intro r hr
            apply SimpleMod.ext D k
            change D.scalar k r.1 = 0
            have h0 : D.e k * r.1 = 0 := hr k hk₁
            have hd := D.diag k r.1
            rw [h0, zero_mul] at hd
            by_contra hne
            have h2 := congrArg (fun x => algebraMap ℚ R (D.scalar k r.1)⁻¹ * x) hd.symm
            rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h2
            exact D.e_ne_zero k h2)
      let SQ : ShortComplex (ModuleCat.{0} R) :=
        { X₁ := ModuleCat.of R (SimpleMod D k')
          X₂ := Q_obj
          X₃ := ModuleCat.of R (SimpleMod D k)
          f := ModuleCat.ofHom incl_lin
          g := ModuleCat.ofHom proj_lin
          zero := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro q
            apply SimpleMod.ext D k
            change D.scalar k (algebraMap ℚ R q.val * α) = 0
            have h0 : D.e k * (algebraMap ℚ R q.val * α) * D.e k = 0 := by
              rw [← hα_left, D.e_mul_alg_mul_e,
                D.orth k k' (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [k']; omega))),
                zero_mul, mul_zero, zero_mul]
            rw [D.diag k] at h0
            by_contra hne
            have h2 := congrArg (fun x => algebraMap ℚ R (D.scalar k (algebraMap ℚ R q.val * α))⁻¹ * x) h0
            rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at h2
            exact D.e_ne_zero k h2 }
      have hSQ : SQ.ShortExact := by
        refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
        · rw [ShortComplex.moduleCat_exact_iff]
          intro q hq
          induction q using Submodule.Quotient.induction_on with
          | H r =>
            have hsc0 : D.scalar k r.1 = 0 := congrArg SimpleMod.val hq
            rcases C.next_span k hk₀ hk_lt r.1 with ⟨c, hc⟩
            refine ⟨⟨c⟩, ?_⟩
            change Submodule.Quotient.mk _ = Submodule.Quotient.mk r
            rw [Submodule.Quotient.eq]
            intro a ha1
            change D.e a * (algebraMap ℚ R c * α - r.1) = 0
            rw [mul_sub]
            by_cases hlt : a < k
            · have h1 : D.e a * (algebraMap ℚ R c * α) = 0 := by
                rw [← hα_left, D.e_mul_alg_mul_e,
                  D.orth a k' (Fin.ne_of_lt (lt_trans hlt (Fin.lt_def.mpr (by dsimp [k']; omega)))),
                  zero_mul, mul_zero]
              have h2 : D.e a * r.1 = 0 := by
                rw [← r.2, ← mul_assoc]; exact D.tri a k hlt r.1
              rw [h1, h2, sub_self]
            · by_cases heq : a = k
              · subst a
                have h1 : D.e k * (algebraMap ℚ R c * α) = 0 := by
                  rw [← hα_left, D.e_mul_alg_mul_e,
                    D.orth k k' (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [k']; omega))),
                    zero_mul, mul_zero]
                have h2 : D.e k * r.1 = 0 := by
                  rw [← r.2, ← mul_assoc, D.diag k r.1, hsc0, map_zero, zero_mul]
                rw [h1, h2, sub_self]
              · by_cases heq' : a = k'
                · subst a
                  rw [← hα_left, D.e_mul_alg_mul_e, D.idem k', hα_left]
                  rw [← r.2, ← mul_assoc, hc, sub_self]
                · have hgt : k.1 + 1 < a.1 := by
                    have h1 : k.1 ≤ a.1 := Fin.le_def.mp (not_lt.mp hlt)
                    have h2 : a.1 ≠ k.1 := fun h => heq (Fin.ext h)
                    have h3 : a.1 ≠ k'.1 := fun h => heq' (Fin.ext h)
                    dsimp [k'] at h3; omega
                  have h1 : D.e a * (algebraMap ℚ R c * α) = 0 := by
                    rw [← hα_left, D.e_mul_alg_mul_e, D.orth a k' heq', zero_mul, mul_zero]
                  have h2 : D.e a * r.1 = 0 := by
                    rw [← r.2, ← mul_assoc]; exact C.skip_zero k hk₀ hk_lt a hgt ha1 r.1
                  rw [h1, h2, sub_self]
        · rw [ModuleCat.mono_iff_injective]
          intro q₁ q₂ hq
          have hsub : incl_lin (q₁ - q₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hq
          have hmem : (⟨algebraMap ℚ R (q₁.val - q₂.val) * α, by
              change algebraMap ℚ R (q₁.val - q₂.val) * α * D.e k = _
              rw [mul_assoc, hα_right]⟩ : idemIdeal (D.e k)) ∈ N_sub :=
            (Submodule.Quotient.mk_eq_zero N_sub).mp hsub
          have h0 : D.e k' * (algebraMap ℚ R (q₁.val - q₂.val) * α) = 0 := hmem k' hk'1
          rw [← hα_left, D.e_mul_alg_mul_e, D.idem k', hα_left] at h0
          apply SimpleMod.ext D k'
          by_contra hne
          have hsub_ne : q₁.val - q₂.val ≠ 0 := sub_ne_zero.mpr hne
          have h2 := congrArg (fun x => algebraMap ℚ R (q₁.val - q₂.val)⁻¹ * x) h0
          rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsub_ne, map_one, one_mul] at h2
          exact C.arrow_ne_zero k hk₀ hk_lt h2
        · rw [ModuleCat.epi_iff_surjective]
          intro q
          refine ⟨Submodule.Quotient.mk ⟨algebraMap ℚ R q.val * D.e k, by
            change algebraMap ℚ R q.val * D.e k * D.e k = _
            rw [mul_assoc, D.idem k]⟩, ?_⟩
          apply SimpleMod.ext D k
          change D.scalar k (algebraMap ℚ R q.val * D.e k) = q.val
          have hdiag := D.diag k (algebraMap ℚ R q.val * D.e k)
          rw [← mul_assoc, ← Algebra.commutes, mul_assoc, mul_assoc, D.idem k, D.idem k] at hdiag
          by_contra hne
          have h1 : algebraMap ℚ R (q.val - D.scalar k (algebraMap ℚ R q.val * D.e k)) * D.e k = 0 := by
            rw [map_sub, sub_mul, ← hdiag, sub_self]
          have hsub_ne : q.val - D.scalar k (algebraMap ℚ R q.val * D.e k) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          have h2 := congrArg (fun x => algebraMap ℚ R (q.val - D.scalar k (algebraMap ℚ R q.val * D.e k))⁻¹ * x) h1
          rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsub_ne, map_one, one_mul] at h2
          exact D.e_ne_zero k h2
      exact ext_not_subsingleton_of_shortExact_shift hSQ _ d hQ_ext hih
  exact hshift (k₁.1 - k₀.1) k₀ le_rfl C.hle rfl

end TriangularData

end MO355793

end MO355793TriangularExt

section MO355793Kronecker3

/-!
# The 3-Kronecker Counterexample for MO 355793

Defines the 5-dimensional 3-Kronecker `ℚ`-algebra `K3Alg` and, for every `N ≥ 2`, the
finite-dimensional generator-cogenerator `MN N = P₁ ⊕ P₀ ⊕ X₁ ⊕ X₂ ⊕ ⋯ ⊕ X_N ⊕ I₁ ⊕ I₀`,
verifying `TriangularData (Module.End K3Alg (MN N)) (N + 4)` and `ChainData` of length `N - 1`.
-/

namespace MO355793

open CategoryTheory OMA.S_mo_355793

/-- The 5-dimensional 3-Kronecker algebra `ℚ(0 ⇛ 1)`, modeled as lower-triangular matrices
`[[x0, 0], [v, x1]]` with `x0, x1 ∈ ℚ` and `v ∈ Fin 3 → ℚ`. -/
structure K3Alg where
  x0 : ℚ
  x1 : ℚ
  v : Fin 3 → ℚ

namespace K3Alg

lemma ext {a b : K3Alg} (h0 : a.x0 = b.x0) (h1 : a.x1 = b.x1) (hv : ∀ i, a.v i = b.v i) :
    a = b := by
  cases a; cases b; congr; exact funext hv

instance : Zero K3Alg := ⟨⟨0, 0, fun _ => 0⟩⟩
instance : One K3Alg := ⟨⟨1, 1, fun _ => 0⟩⟩
instance : Add K3Alg := ⟨fun a b => ⟨a.x0 + b.x0, a.x1 + b.x1, fun i => a.v i + b.v i⟩⟩
instance : Neg K3Alg := ⟨fun a => ⟨-a.x0, -a.x1, fun i => -a.v i⟩⟩
instance : Sub K3Alg := ⟨fun a b => ⟨a.x0 - b.x0, a.x1 - b.x1, fun i => a.v i - b.v i⟩⟩
instance : Mul K3Alg :=
  ⟨fun a b => ⟨a.x0 * b.x0, a.x1 * b.x1, fun i => a.x1 * b.v i + a.v i * b.x0⟩⟩
instance : SMul ℚ K3Alg := ⟨fun c a => ⟨c * a.x0, c * a.x1, fun i => c * a.v i⟩⟩

instance : Ring K3Alg where
  add_assoc a b c := ext (add_assoc _ _ _) (add_assoc _ _ _) (fun _ => add_assoc _ _ _)
  zero_add a := ext (zero_add _) (zero_add _) (fun _ => zero_add _)
  add_zero a := ext (add_zero _) (add_zero _) (fun _ => add_zero _)
  nsmul n a := ⟨n • a.x0, n • a.x1, fun i => n • a.v i⟩
  zsmul z a := ⟨z • a.x0, z • a.x1, fun i => z • a.v i⟩
  nsmul_zero a := ext (zero_nsmul _) (zero_nsmul _) (fun _ => zero_nsmul _)
  nsmul_succ n a := ext (succ_nsmul _ _) (succ_nsmul _ _) (fun _ => succ_nsmul _ _)
  zsmul_zero' a := ext (zero_zsmul _) (zero_zsmul _) (fun _ => zero_zsmul _)
  zsmul_succ' n a := ext
    (by change ((n + 1 : ℕ) : ℤ) • a.x0 = (n : ℤ) • a.x0 + a.x0; simp; ring)
    (by change ((n + 1 : ℕ) : ℤ) • a.x1 = (n : ℤ) • a.x1 + a.x1; simp; ring)
    (fun i => by change ((n + 1 : ℕ) : ℤ) • a.v i = (n : ℤ) • a.v i + a.v i; simp; ring)
  zsmul_neg' n a := ext
    (by change Int.negSucc n • a.x0 = -(((n + 1 : ℕ) : ℤ) • a.x0); rw [Int.negSucc_eq]; push_cast; simp; ring)
    (by change Int.negSucc n • a.x1 = -(((n + 1 : ℕ) : ℤ) • a.x1); rw [Int.negSucc_eq]; push_cast; simp; ring)
    (fun i => by change Int.negSucc n • a.v i = -(((n + 1 : ℕ) : ℤ) • a.v i); rw [Int.negSucc_eq]; push_cast; simp; ring)
  neg_add_cancel a := ext (neg_add_cancel _) (neg_add_cancel _) (fun _ => neg_add_cancel _)
  add_comm a b := ext (add_comm _ _) (add_comm _ _) (fun _ => add_comm _ _)
  sub_eq_add_neg a b := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (fun _ => sub_eq_add_neg _ _)
  mul_assoc a b c := ext
    (by change a.x0 * b.x0 * c.x0 = a.x0 * (b.x0 * c.x0); ring)
    (by change a.x1 * b.x1 * c.x1 = a.x1 * (b.x1 * c.x1); ring)
    (fun i => by
      change a.x1 * b.x1 * c.v i + (a.x1 * b.v i + a.v i * b.x0) * c.x0 =
        a.x1 * (b.x1 * c.v i + b.v i * c.x0) + a.v i * (b.x0 * c.x0)
      ring)
  one_mul a := ext
    (by change 1 * a.x0 = a.x0; ring)
    (by change 1 * a.x1 = a.x1; ring)
    (fun i => by change 1 * a.v i + 0 * a.x0 = a.v i; ring)
  mul_one a := ext
    (by change a.x0 * 1 = a.x0; ring)
    (by change a.x1 * 1 = a.x1; ring)
    (fun i => by change a.x1 * 0 + a.v i * 1 = a.v i; ring)
  left_distrib a b c := ext
    (by change a.x0 * (b.x0 + c.x0) = a.x0 * b.x0 + a.x0 * c.x0; ring)
    (by change a.x1 * (b.x1 + c.x1) = a.x1 * b.x1 + a.x1 * c.x1; ring)
    (fun i => by
      change a.x1 * (b.v i + c.v i) + a.v i * (b.x0 + c.x0) =
        (a.x1 * b.v i + a.v i * b.x0) + (a.x1 * c.v i + a.v i * c.x0)
      ring)
  right_distrib a b c := ext
    (by change (a.x0 + b.x0) * c.x0 = a.x0 * c.x0 + b.x0 * c.x0; ring)
    (by change (a.x1 + b.x1) * c.x1 = a.x1 * c.x1 + b.x1 * c.x1; ring)
    (fun i => by
      change (a.x1 + b.x1) * c.v i + (a.v i + b.v i) * c.x0 =
        (a.x1 * c.v i + a.v i * c.x0) + (b.x1 * c.v i + b.v i * c.x0)
      ring)
  zero_mul a := ext
    (by change 0 * a.x0 = 0; ring)
    (by change 0 * a.x1 = 0; ring)
    (fun i => by change 0 * a.v i + 0 * a.x0 = 0; ring)
  mul_zero a := ext
    (by change a.x0 * 0 = 0; ring)
    (by change a.x1 * 0 = 0; ring)
    (fun i => by change a.x1 * 0 + a.v i * 0 = 0; ring)

instance : Algebra ℚ K3Alg where
  algebraMap :=
    { toFun := fun c => ⟨c, c, fun _ => 0⟩
      map_one' := rfl
      map_mul' := fun c₁ c₂ => ext rfl rfl (fun _ => by change (0 : ℚ) = c₁ * 0 + 0 * c₂; ring)
      map_zero' := rfl
      map_add' := fun c₁ c₂ => ext rfl rfl (fun _ => by change (0 : ℚ) = 0 + 0; ring) }
  smul := (· • ·)
  commutes' c a := ext
    (by change c * a.x0 = a.x0 * c; ring)
    (by change c * a.x1 = a.x1 * c; ring)
    (fun i => by change c * a.v i + 0 * a.x0 = a.x1 * 0 + a.v i * c; ring)
  smul_def' c a := ext rfl rfl (fun i => by change c * a.v i = c * a.v i + 0 * a.x0; ring)

instance : FiniteDimensional ℚ K3Alg := by
  let e : K3Alg ≃ₗ[ℚ] (ℚ × ℚ × (Fin 3 → ℚ)) :=
    { toFun := fun a => (a.x0, a.x1, a.v)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearEquiv.finiteDimensional e.symm

def e0 : K3Alg := ⟨1, 0, fun _ => 0⟩
def e1 : K3Alg := ⟨0, 1, fun _ => 0⟩
def arr (i : Fin 3) : K3Alg := ⟨0, 0, fun j => if j = i then 1 else 0⟩

lemma e0_add_e1 : e0 + e1 = 1 :=
  ext (by change (1 : ℚ) + 0 = 1; ring) (by change (0 : ℚ) + 1 = 1; ring)
    (fun _ => by change (0 : ℚ) + 0 = 0; ring)

lemma e0_mul (a : K3Alg) : e0 * a = algebraMap ℚ K3Alg a.x0 * e0 :=
  ext (by change 1 * a.x0 = a.x0 * 1; ring) (by change 0 * a.x1 = a.x0 * 0; ring)
    (fun i => by change 0 * a.v i + 0 * a.x0 = a.x0 * 0 + 0 * 1; ring)

lemma arr_mul (i : Fin 3) (a : K3Alg) : arr i * a = algebraMap ℚ K3Alg a.x0 * arr i :=
  ext (by change 0 * a.x0 = a.x0 * 0; ring) (by change 0 * a.x1 = a.x0 * 0; ring)
    (fun j => by
      change 0 * a.v j + (if j = i then 1 else 0) * a.x0 =
        a.x0 * (if j = i then 1 else 0) + 0 * 0
      ring)

lemma e1_mul (a : K3Alg) :
    e1 * a = algebraMap ℚ K3Alg a.x1 * e1 + ∑ i : Fin 3, algebraMap ℚ K3Alg (a.v i) * arr i := by
  have hsum : ∀ s : Finset (Fin 3),
      (∑ i ∈ s, algebraMap ℚ K3Alg (a.v i) * arr i) =
        ⟨0, 0, fun j => ∑ i ∈ s, if j = i then a.v i else 0⟩ := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      apply ext rfl rfl; intro j; simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, ih]
      apply ext
      · change a.v i * 0 + 0 = 0; ring
      · change a.v i * 0 + 0 = 0; ring
      · intro j
        change (a.v i * (if j = i then 1 else 0) + 0 * 0) +
            (∑ x ∈ s, if j = x then a.v x else 0) =
          ∑ x ∈ Finset.cons i s hi, if j = x then a.v x else 0
        rw [Finset.sum_cons]
        by_cases hji : j = i <;> simp [hji]
  rw [hsum]
  apply ext
  · change 0 * a.x0 = a.x1 * 0 + 0; ring
  · change 1 * a.x1 = a.x1 * 1 + 0; ring
  · intro j
    change 1 * a.v j + 0 * a.x0 = (a.x1 * 0 + 0 * 0) + ∑ i : Fin 3, if j = i then a.v i else 0
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj

end K3Alg

/-- A quiver representation of `0 ⇛ 1` on `(Fin d0 → ℚ)` and `(Fin d1 → ℚ)`. -/
structure K3Rep where
  d0 : ℕ
  d1 : ℕ
  T : Fin 3 → (Fin d0 → ℚ) →ₗ[ℚ] (Fin d1 → ℚ)

/-- Carrier of a `K3Rep` as a dedicated structure, avoiding `Prod` instance clashes. -/
structure K3Mod (R : K3Rep) where
  v0 : Fin R.d0 → ℚ
  v1 : Fin R.d1 → ℚ

namespace K3Mod

lemma ext {R : K3Rep} {p q : K3Mod R} (h0 : p.v0 = q.v0) (h1 : p.v1 = q.v1) : p = q := by
  cases p; cases q; congr

instance (R : K3Rep) : AddCommGroup (K3Mod R) where
  add p q := ⟨p.v0 + q.v0, p.v1 + q.v1⟩
  zero := ⟨0, 0⟩
  neg p := ⟨-p.v0, -p.v1⟩
  sub p q := ⟨p.v0 - q.v0, p.v1 - q.v1⟩
  nsmul n p := ⟨n • p.v0, n • p.v1⟩
  zsmul z p := ⟨z • p.v0, z • p.v1⟩
  nsmul_zero p := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n p := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' p := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n p := ext
    (funext fun j => by change ((n + 1 : ℕ) : ℤ) • p.v0 j = (n : ℤ) • p.v0 j + p.v0 j; simp; ring)
    (funext fun j => by change ((n + 1 : ℕ) : ℤ) • p.v1 j = (n : ℤ) • p.v1 j + p.v1 j; simp; ring)
  zsmul_neg' n p := ext
    (funext fun j => by
      change Int.negSucc n • p.v0 j = -(((n + 1 : ℕ) : ℤ) • p.v0 j)
      rw [Int.negSucc_eq]; push_cast; simp; ring)
    (funext fun j => by
      change Int.negSucc n • p.v1 j = -(((n + 1 : ℕ) : ℤ) • p.v1 j)
      rw [Int.negSucc_eq]; push_cast; simp; ring)
  add_assoc p q r := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add p := ext (zero_add _) (zero_add _)
  add_zero p := ext (add_zero _) (add_zero _)
  neg_add_cancel p := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm p q := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg p q := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance (R : K3Rep) : Module ℚ (K3Mod R) where
  smul c p := ⟨c • p.v0, c • p.v1⟩
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)

instance (R : K3Rep) : FiniteDimensional ℚ (K3Mod R) := by
  let e : K3Mod R ≃ₗ[ℚ] ((Fin R.d0 → ℚ) × (Fin R.d1 → ℚ)) :=
    { toFun := fun p => (p.v0, p.v1)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearEquiv.finiteDimensional e.symm

instance (R : K3Rep) : Module K3Alg (K3Mod R) where
  smul a p := ⟨a.x0 • p.v0, a.x1 • p.v1 + ∑ i : Fin 3, a.v i • R.T i p.v0⟩
  one_smul p := ext (one_smul _ _) (by
    change (1 : ℚ) • p.v1 + ∑ i : Fin 3, (0 : ℚ) • R.T i p.v0 = p.v1
    simp)
  mul_smul a b p := ext (mul_smul _ _ _) (by
    change (a.x1 * b.x1) • p.v1 + ∑ i : Fin 3, (a.x1 * b.v i + a.v i * b.x0) • R.T i p.v0 =
      a.x1 • (b.x1 • p.v1 + ∑ i : Fin 3, b.v i • R.T i p.v0) +
        ∑ i : Fin 3, a.v i • R.T i (b.x0 • p.v0)
    rw [smul_add, ← mul_smul, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, map_smul, mul_smul])
  smul_zero a := ext (smul_zero _) (by
    change a.x1 • (0 : Fin R.d1 → ℚ) + ∑ i : Fin 3, a.v i • R.T i 0 = 0
    simp)
  smul_add a p q := ext (smul_add _ _ _) (by
    change a.x1 • (p.v1 + q.v1) + ∑ i : Fin 3, a.v i • R.T i (p.v0 + q.v0) =
      (a.x1 • p.v1 + ∑ i : Fin 3, a.v i • R.T i p.v0) +
      (a.x1 • q.v1 + ∑ i : Fin 3, a.v i • R.T i q.v0)
    simp only [map_add, smul_add, Finset.sum_add_distrib]; abel)
  add_smul a b p := ext (add_smul _ _ _) (by
    change (a.x1 + b.x1) • p.v1 + ∑ i : Fin 3, (a.v i + b.v i) • R.T i p.v0 =
      (a.x1 • p.v1 + ∑ i : Fin 3, a.v i • R.T i p.v0) +
      (b.x1 • p.v1 + ∑ i : Fin 3, b.v i • R.T i p.v0)
    simp only [add_smul, Finset.sum_add_distrib]; abel)
  zero_smul p := ext (zero_smul _ _) (by
    change (0 : ℚ) • p.v1 + ∑ i : Fin 3, (0 : ℚ) • R.T i p.v0 = 0
    simp)

instance (R : K3Rep) : IsScalarTower ℚ K3Alg (K3Mod R) where
  smul_assoc c a p := ext (mul_smul _ _ _) (by
    change (c * a.x1) • p.v1 + ∑ i : Fin 3, (c * a.v i) • R.T i p.v0 =
      c • (a.x1 • p.v1 + ∑ i : Fin 3, a.v i • R.T i p.v0)
    rw [smul_add, Finset.smul_sum, mul_smul]
    congr 1; refine Finset.sum_congr rfl fun i _ => by rw [mul_smul])

lemma v0_sum {R : K3Rep} {ι : Type*} (s : Finset ι) (f : ι → K3Mod R) :
    (∑ i ∈ s, f i).v0 = ∑ i ∈ s, (f i).v0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih

lemma v1_sum {R : K3Rep} {ι : Type*} (s : Finset ι) (f : ι → K3Mod R) :
    (∑ i ∈ s, f i).v1 = ∑ i ∈ s, (f i).v1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih

end K3Mod

/-- Every `K3Alg`-linear map `K3Mod R →ₗ[K3Alg] K3Mod S` splits into `(φ0, φ1)` intertwining `T`. -/
lemma k3Hom_spec {R S : K3Rep} (φ : K3Mod R →ₗ[K3Alg] K3Mod S) :
    (∀ u, (φ ⟨u, 0⟩).v1 = 0) ∧
    (∀ w, (φ ⟨0, w⟩).v0 = 0) ∧
    (∀ u w, φ ⟨u, w⟩ = ⟨(φ ⟨u, 0⟩).v0, (φ ⟨0, w⟩).v1⟩) ∧
    (∀ i u, (φ ⟨0, R.T i u⟩).v1 = S.T i (φ ⟨u, 0⟩).v0) := by
  have h0 : ∀ u, (φ ⟨u, 0⟩).v1 = 0 := fun u => by
    have he : K3Alg.e0 • (⟨u, 0⟩ : K3Mod R) = ⟨u, 0⟩ :=
      K3Mod.ext (one_smul _ _) (by
        change (0 : ℚ) • (0 : Fin R.d1 → ℚ) + ∑ i, (0 : ℚ) • R.T i u = 0; simp)
    have h1 := map_smul φ K3Alg.e0 ⟨u, 0⟩
    rw [he] at h1
    have h2 := congrArg K3Mod.v1 h1
    change (φ ⟨u, 0⟩).v1 = (0 : ℚ) • (φ ⟨u, 0⟩).v1 + ∑ i, (0 : ℚ) • S.T i (φ ⟨u, 0⟩).v0 at h2
    simpa using h2
  have h1 : ∀ w, (φ ⟨0, w⟩).v0 = 0 := fun w => by
    have he : K3Alg.e1 • (⟨0, w⟩ : K3Mod R) = ⟨0, w⟩ :=
      K3Mod.ext (zero_smul _ _) (by
        change (1 : ℚ) • w + ∑ i, (0 : ℚ) • R.T i 0 = w; simp)
    have h2 := map_smul φ K3Alg.e1 ⟨0, w⟩
    rw [he] at h2
    have h3 := congrArg K3Mod.v0 h2
    change (φ ⟨0, w⟩).v0 = (0 : ℚ) • (φ ⟨0, w⟩).v0 at h3
    simpa using h3
  have hsplit : ∀ u w, φ ⟨u, w⟩ = ⟨(φ ⟨u, 0⟩).v0, (φ ⟨0, w⟩).v1⟩ := fun u w => by
    have hp : (⟨u, w⟩ : K3Mod R) = ⟨u, 0⟩ + ⟨0, w⟩ := K3Mod.ext (add_zero u).symm (zero_add w).symm
    rw [hp, map_add]
    exact K3Mod.ext
      (by change (φ ⟨u, 0⟩).v0 + (φ ⟨0, w⟩).v0 = (φ ⟨u, 0⟩).v0; rw [h1 w, add_zero])
      (by change (φ ⟨u, 0⟩).v1 + (φ ⟨0, w⟩).v1 = (φ ⟨0, w⟩).v1; rw [h0 u, zero_add])
  have hint : ∀ i u, (φ ⟨0, R.T i u⟩).v1 = S.T i (φ ⟨u, 0⟩).v0 := fun i u => by
    have ha : K3Alg.arr i • (⟨u, 0⟩ : K3Mod R) = ⟨0, R.T i u⟩ := by
      apply K3Mod.ext (zero_smul _ _)
      change (0 : ℚ) • (0 : Fin R.d1 → ℚ) +
        ∑ j : Fin 3, (if j = i then (1 : ℚ) else 0) • R.T j u = R.T i u
      rw [smul_zero, zero_add, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have h2 := map_smul φ (K3Alg.arr i) ⟨u, 0⟩
    rw [ha] at h2
    have h3 := congrArg K3Mod.v1 h2
    change (φ ⟨0, R.T i u⟩).v1 = (0 : ℚ) • (φ ⟨u, 0⟩).v1 +
      ∑ j : Fin 3, (if j = i then (1 : ℚ) else 0) • S.T j (φ ⟨u, 0⟩).v0 at h3
    rw [zero_smul, zero_add, Finset.sum_eq_single i] at h3
    · simpa using h3
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact ⟨h0, h1, hsplit, hint⟩

lemma k3Hom_smul_rat {R S : K3Rep} (φ : K3Mod R →ₗ[K3Alg] K3Mod S) (c : ℚ) (p : K3Mod R) :
    φ (c • p) = c • φ p := by
  have h := map_smul φ (algebraMap ℚ K3Alg c) p
  simp only [algebraMap_smul] at h
  exact h

/-- Construct a `K3Alg`-linear map from intertwining `ℚ`-linear maps `(φ0, φ1)`. -/
def mkK3Hom {R S : K3Rep}
    (φ0 : (Fin R.d0 → ℚ) →ₗ[ℚ] (Fin S.d0 → ℚ))
    (φ1 : (Fin R.d1 → ℚ) →ₗ[ℚ] (Fin S.d1 → ℚ))
    (hint : ∀ i u, φ1 (R.T i u) = S.T i (φ0 u)) :
    K3Mod R →ₗ[K3Alg] K3Mod S where
  toFun p := ⟨φ0 p.v0, φ1 p.v1⟩
  map_add' p q := K3Mod.ext (map_add φ0 _ _) (map_add φ1 _ _)
  map_smul' a p := K3Mod.ext (map_smul φ0 _ _) (by
    change φ1 (a.x1 • p.v1 + ∑ i : Fin 3, a.v i • R.T i p.v0) =
      a.x1 • φ1 p.v1 + ∑ i : Fin 3, a.v i • S.T i (φ0 p.v0)
    rw [map_add, map_smul, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => by rw [map_smul, hint i p.v0])

/-- Our 6 concrete representations `P1, P0, X1, Xk k (k ≥ 2), I1, I0`. -/
abbrev repP1 : K3Rep where
  d0 := 0
  d1 := 1
  T _ := 0

abbrev repP0 : K3Rep where
  d0 := 1
  d1 := 3
  T i :=
    { toFun := fun u j => if j = i then u 0 else 0
      map_add' := fun u v => by ext j; by_cases h : j = i <;> simp [h]
      map_smul' := fun c u => by ext j; by_cases h : j = i <;> simp [h] }

abbrev repX1 : K3Rep where
  d0 := 1
  d1 := 1
  T i := if i = 2 then 0 else LinearMap.id

abbrev repXk (k : ℕ) : K3Rep where
  d0 := 2
  d1 := 2
  T i :=
    if i = 0 then LinearMap.id
    else if i = 1 then
      { toFun := fun u j => if j = 0 then (k : ℚ) * u 0 else ((k : ℚ) - 1) * u 1
        map_add' := fun u v => by ext j; fin_cases j <;> simp <;> ring
        map_smul' := fun c u => by ext j; fin_cases j <;> simp <;> ring }
    else
      { toFun := fun u j => if j = 0 then 0 else u 0
        map_add' := fun u v => by ext j; fin_cases j <;> simp
        map_smul' := fun c u => by ext j; fin_cases j <;> simp }

abbrev repI1 : K3Rep where
  d0 := 3
  d1 := 1
  T i :=
    { toFun := fun u _ => u i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

abbrev repI0 : K3Rep where
  d0 := 1
  d1 := 0
  T _ := 0

/-- The `N + 4` summand representations of `M_N`: `P1 < P0 < X1 < X2 < ⋯ < X_N < I1 < I0`. -/
def summandRep (N : ℕ) (a : Fin (N + 4)) : K3Rep :=
  if a.1 = 0 then repP1
  else if a.1 = 1 then repP0
  else if a.1 = 2 then repX1
  else if a.1 < N + 2 then repXk (a.1 - 1)
  else if a.1 = N + 2 then repI1
  else repI0

/-- The generator-cogenerator `M_N` as a finite product of the `N + 4` summand modules. -/
abbrev MN (N : ℕ) : Type := ∀ a : Fin (N + 4), K3Mod (summandRep N a)

-- Hom vanishing lemmas for `a < b` (morphisms `M_b → M_a`)
lemma hom_X_to_P1 {R : K3Rep} (hd : R.d0 = R.d1)
    (hT0 : ∀ u, R.T 0 u = fun j => u ⟨j.1, by omega⟩)
    (φ : K3Mod R →ₗ[K3Alg] K3Mod repP1) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · ext j; exact Fin.elim0 j
  · rw [hsplit p.v0 p.v1]
    let u : Fin R.d0 → ℚ := fun j => p.v1 ⟨j.1, by omega⟩
    have hu : R.T 0 u = p.v1 := by rw [hT0 u]
    change (φ ⟨0, p.v1⟩).v1 = 0
    rw [← hu, hint 0 u]; rfl

lemma hom_X_to_P0 {R : K3Rep} (hd : R.d0 = R.d1)
    (hT0 : ∀ u, R.T 0 u = fun j => u ⟨j.1, by omega⟩)
    (φ : K3Mod R →ₗ[K3Alg] K3Mod repP0) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  have hφ0_zero : ∀ u, (φ ⟨u, 0⟩).v0 = 0 := fun u => by
    ext j; fin_cases j
    have h1 := congrArg (fun f : Fin 3 → ℚ => f 1) (hint 1 u)
    change (φ ⟨0, R.T 1 u⟩).v1 1 = (if (1 : Fin 3) = 1 then (φ ⟨u, 0⟩).v0 0 else 0) at h1
    simp only [↓reduceIte] at h1
    let v : Fin R.d0 → ℚ := fun i => R.T 1 u ⟨i.1, by omega⟩
    have hv : R.T 0 v = R.T 1 u := by rw [hT0 v]
    have h2 := congrArg (fun f : Fin 3 → ℚ => f 1) (hint 0 v)
    rw [hv] at h2
    change (φ ⟨0, R.T 1 u⟩).v1 1 = (if (1 : Fin 3) = 0 then (φ ⟨v, 0⟩).v0 0 else 0) at h2
    rw [if_neg (by decide)] at h2
    change (φ ⟨u, 0⟩).v0 0 = 0
    rw [← h1, h2]
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]; exact hφ0_zero p.v0
  · rw [hsplit p.v0 p.v1]
    let u : Fin R.d0 → ℚ := fun j => p.v1 ⟨j.1, by omega⟩
    have hu : R.T 0 u = p.v1 := by rw [hT0 u]
    change (φ ⟨0, p.v1⟩).v1 = 0
    rw [← hu, hint 0 u, hφ0_zero u, map_zero]

lemma hom_I0_to_X {S : K3Rep} (hd : S.d0 = S.d1)
    (hT0 : ∀ u, S.T 0 u = fun j => u ⟨j.1, by omega⟩)
    (φ : K3Mod repI0 →ₗ[K3Alg] K3Mod S) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]
    have h := hint 0 p.v0
    change (φ ⟨0, 0⟩).v1 = S.T 0 (φ ⟨p.v0, 0⟩).v0 at h
    have hz : (⟨0, 0⟩ : K3Mod repI0) = 0 := rfl
    rw [hz, map_zero, hT0] at h
    ext j
    have h' : (φ ⟨p.v0, 0⟩).v0 j = 0 := congrArg (fun f : Fin S.d1 → ℚ => f ⟨j.1, by omega⟩) h.symm
    exact h'
  · rw [hsplit p.v0 p.v1]
    have hp2 : p.v1 = 0 := funext fun j => Fin.elim0 j
    have hz : (⟨0, p.v1⟩ : K3Mod repI0) = 0 := K3Mod.ext rfl hp2
    change (φ ⟨0, p.v1⟩).v1 = 0
    rw [hz, map_zero]; rfl

lemma hom_I1_to_X {S : K3Rep} (hd : S.d0 = S.d1)
    (hT0 : ∀ u, S.T 0 u = fun j => u ⟨j.1, by omega⟩)
    (φ : K3Mod repI1 →ₗ[K3Alg] K3Mod S) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  let e1v : Fin 3 → ℚ := fun j => if j = 1 then 1 else 0
  have hT0_e1 : repI1.T 0 e1v = 0 := by ext j; change (if (0 : Fin 3) = 1 then (1 : ℚ) else 0) = 0; simp
  have hφ0_e1 : (φ ⟨e1v, 0⟩).v0 = 0 := by
    have h := hint 0 e1v
    rw [hT0_e1] at h
    have hz : (⟨0, 0⟩ : K3Mod repI1) = 0 := rfl
    rw [hz, map_zero, hT0] at h
    ext j
    have h' : (φ ⟨e1v, 0⟩).v0 j = 0 := congrArg (fun f : Fin S.d1 → ℚ => f ⟨j.1, by omega⟩) h.symm
    exact h'
  have hφ1_zero : ∀ w : Fin 1 → ℚ, (φ ⟨0, w⟩).v1 = 0 := fun w => by
    have h1 := hint 1 e1v
    rw [hφ0_e1, map_zero] at h1
    have hT1_e1 : repI1.T 1 e1v = fun _ => (1 : ℚ) := by ext j; change (if (1 : Fin 3) = 1 then (1 : ℚ) else 0) = 1; simp
    rw [hT1_e1] at h1
    have hw : (⟨0, w⟩ : K3Mod repI1) = w 0 • (⟨0, fun _ => (1 : ℚ)⟩ : K3Mod repI1) :=
      K3Mod.ext (smul_zero _).symm (funext fun j => by fin_cases j; change w 0 = w 0 * 1; ring)
    rw [hw, k3Hom_smul_rat]
    change w 0 • (φ ⟨0, fun _ => 1⟩).v1 = 0
    rw [h1, smul_zero]
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]
    have h := hint 0 p.v0
    rw [hφ1_zero (repI1.T 0 p.v0), hT0] at h
    ext j
    have h' : (φ ⟨p.v0, 0⟩).v0 j = 0 := congrArg (fun f : Fin S.d1 → ℚ => f ⟨j.1, by omega⟩) h.symm
    exact h'
  · rw [hsplit p.v0 p.v1]; exact hφ1_zero p.v1

lemma hom_P0_to_P1 (φ : K3Mod repP0 →ₗ[K3Alg] K3Mod repP1) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · ext j; exact Fin.elim0 j
  · rw [hsplit p.v0 p.v1]
    have hp2 : (⟨0, p.v1⟩ : K3Mod repP0) = ∑ i : Fin 3, p.v1 i • (⟨0, repP0.T i (fun _ => 1)⟩ : K3Mod repP0) := by
      apply K3Mod.ext
      · rw [K3Mod.v0_sum]; symm; exact Finset.sum_eq_zero fun i _ => smul_zero _
      · rw [K3Mod.v1_sum]; ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · change p.v1 j = p.v1 j * (if j = j then 1 else 0); simp
        · intro i _ hij; change p.v1 i * (if j = i then 1 else 0) = 0; simp [Ne.symm hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    change (φ ⟨0, p.v1⟩).v1 = 0
    rw [hp2, map_sum, K3Mod.v1_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [k3Hom_smul_rat]
    change p.v1 i • (φ ⟨0, repP0.T i (fun _ => 1)⟩).v1 = 0
    rw [hint i (fun _ => 1)]; exact smul_zero _

lemma hom_I0_to_I1 (φ : K3Mod repI0 →ₗ[K3Alg] K3Mod repI1) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]
    ext i
    have h := hint i p.v0
    have hz : (⟨0, repI0.T i p.v0⟩ : K3Mod repI0) = 0 := K3Mod.ext rfl rfl
    rw [hz, map_zero] at h
    exact (congrArg (fun f : Fin 1 → ℚ => f 0) h).symm
  · rw [hsplit p.v0 p.v1]
    have hp2 : p.v1 = 0 := funext fun j => Fin.elim0 j
    have hz : (⟨0, p.v1⟩ : K3Mod repI0) = 0 := K3Mod.ext rfl hp2
    change (φ ⟨0, p.v1⟩).v1 = 0
    rw [hz, map_zero]; rfl

lemma hom_I0_to_P1 (φ : K3Mod repI0 →ₗ[K3Alg] K3Mod repP1) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, _⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · ext j; exact Fin.elim0 j
  · rw [hsplit p.v0 p.v1]
    have hp2 : p.v1 = 0 := funext fun j => Fin.elim0 j
    have hz : (⟨0, p.v1⟩ : K3Mod repI0) = 0 := K3Mod.ext rfl hp2
    change (φ ⟨0, p.v1⟩).v1 = 0
    rw [hz, map_zero]; rfl

lemma hom_I0_to_P0 (φ : K3Mod repI0 →ₗ[K3Alg] K3Mod repP0) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]
    have h := hint 0 p.v0
    have hz : (⟨0, repI0.T 0 p.v0⟩ : K3Mod repI0) = 0 := K3Mod.ext rfl rfl
    rw [hz, map_zero] at h
    have h0 := congrArg (fun f : Fin 3 → ℚ => f 0) h.symm
    change (if (0 : Fin 3) = 0 then (φ ⟨p.v0, 0⟩).v0 0 else 0) = 0 at h0
    simp only [↓reduceIte] at h0
    ext j; fin_cases j; exact h0
  · rw [hsplit p.v0 p.v1]
    have hp2 : p.v1 = 0 := funext fun j => Fin.elim0 j
    have hz : (⟨0, p.v1⟩ : K3Mod repI0) = 0 := K3Mod.ext rfl hp2
    change (φ ⟨0, p.v1⟩).v1 = 0
    rw [hz, map_zero]; rfl

lemma hom_I1_to_P1 (φ : K3Mod repI1 →ₗ[K3Alg] K3Mod repP1) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · ext j; exact Fin.elim0 j
  · rw [hsplit p.v0 p.v1]
    let u : Fin 3 → ℚ := fun _ => p.v1 0
    have hu : repI1.T 0 u = p.v1 := by ext j; fin_cases j; rfl
    change (φ ⟨0, p.v1⟩).v1 = 0
    rw [← hu, hint 0 u]; rfl

lemma hom_I1_to_P0 (φ : K3Mod repI1 →ₗ[K3Alg] K3Mod repP0) : φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  have h1 : ∀ w : Fin 1 → ℚ, (φ ⟨0, w⟩).v1 = 0 := fun w => by
    let u0 : Fin 3 → ℚ := fun j => if j = 0 then w 0 else 0
    let u1 : Fin 3 → ℚ := fun j => if j = 1 then w 0 else 0
    have hu0 : repI1.T 0 u0 = w := by ext j; fin_cases j; change (if (0 : Fin 3) = 0 then w 0 else 0) = w 0; simp
    have hu1 : repI1.T 1 u1 = w := by ext j; fin_cases j; change (if (1 : Fin 3) = 1 then w 0 else 0) = w 0; simp
    have hA := hint 0 u0; rw [hu0] at hA
    have hB := hint 1 u1; rw [hu1] at hB
    ext j; fin_cases j
    · rw [hB]; change (if (0 : Fin 3) = 1 then (φ ⟨u1, 0⟩).v0 0 else 0) = 0; rw [if_neg (by decide)]
    · rw [hA]; change (if (1 : Fin 3) = 0 then (φ ⟨u0, 0⟩).v0 0 else 0) = 0; rw [if_neg (by decide)]
    · rw [hA]; change (if (2 : Fin 3) = 0 then (φ ⟨u0, 0⟩).v0 0 else 0) = 0; rw [if_neg (by decide)]
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]
    have h := hint 0 p.v0
    rw [h1] at h
    have h0 := congrArg (fun f : Fin 3 → ℚ => f 0) h.symm
    change (if (0 : Fin 3) = 0 then (φ ⟨p.v0, 0⟩).v0 0 else 0) = 0 at h0
    simp only [↓reduceIte] at h0
    ext j; fin_cases j; exact h0
  · rw [hsplit p.v0 p.v1]; exact h1 p.v1

-- Morphisms between `X1` and `Xk k` (`k ≥ 2`)
lemma hom_Xk_to_X1 (k : ℕ) (hk : 2 ≤ k) (φ : K3Mod (repXk k) →ₗ[K3Alg] K3Mod repX1) :
    φ = 0 := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  have h01 : ∀ u, (φ ⟨0, u⟩).v1 = (φ ⟨u, 0⟩).v0 := fun u => hint 0 u
  let e : Fin 2 → ℚ := ![1, 0]
  let f : Fin 2 → ℚ := ![0, 1]
  have ha : (φ ⟨e, 0⟩).v0 0 = 0 := by
    have h1 := congrArg (fun v : Fin 1 → ℚ => v 0) (hint 1 e)
    rw [h01] at h1
    have hTe : (repXk k).T 1 e = (k : ℚ) • e := by
      ext j; fin_cases j
      · change (k : ℚ) * (1 : ℚ) = (k : ℚ) * 1; rfl
      · change ((k : ℚ) - 1) * (0 : ℚ) = (k : ℚ) * 0; ring
    rw [hTe] at h1
    have hsm : (⟨(k : ℚ) • e, 0⟩ : K3Mod (repXk k)) = (k : ℚ) • ⟨e, 0⟩ :=
      K3Mod.ext rfl (smul_zero _).symm
    rw [hsm, k3Hom_smul_rat] at h1
    change (k : ℚ) * (φ ⟨e, 0⟩).v0 0 = (φ ⟨e, 0⟩).v0 0 at h1
    have hkne : (k : ℚ) ≠ 1 := by exact_mod_cast (show k ≠ 1 by omega)
    have : ((k : ℚ) - 1) * (φ ⟨e, 0⟩).v0 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hkne)
  have hb : (φ ⟨f, 0⟩).v0 0 = 0 := by
    have h2 := congrArg (fun v : Fin 1 → ℚ => v 0) (hint 2 e)
    have hT2e : (repXk k).T 2 e = f := by
      ext j; fin_cases j
      · change (0 : ℚ) = 0; rfl
      · change (1 : ℚ) = 1; rfl
    rw [hT2e, h01] at h2
    exact h2
  have hzero0 : ∀ u : Fin 2 → ℚ, (φ ⟨u, 0⟩).v0 = 0 := fun u => by
    have hu : (⟨u, 0⟩ : K3Mod (repXk k)) = u 0 • ⟨e, 0⟩ + u 1 • ⟨f, 0⟩ :=
      K3Mod.ext (funext fun r => by
        fin_cases r
        · change u 0 = u 0 * 1 + u 1 * 0; ring
        · change u 1 = u 0 * 0 + u 1 * 1; ring)
        (by change (0 : Fin 2 → ℚ) = u 0 • 0 + u 1 • 0; simp)
    rw [hu, map_add, k3Hom_smul_rat, k3Hom_smul_rat]
    ext j; fin_cases j
    change u 0 * (φ ⟨e, 0⟩).v0 0 + u 1 * (φ ⟨f, 0⟩).v0 0 = 0
    rw [ha, hb]; ring
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]; exact hzero0 p.v0
  · rw [hsplit p.v0 p.v1, h01 p.v1]; exact hzero0 p.v1

lemma hom_X1_to_Xk (k : ℕ) (hk : 2 ≤ k) (φ : K3Mod repX1 →ₗ[K3Alg] K3Mod (repXk k)) :
    (k = 2 → ∃ c : ℚ, ∀ p : K3Mod repX1,
      φ p = ⟨fun j => if j = 0 then 0 else c * p.v0 0, fun j => if j = 0 then 0 else c * p.v1 0⟩) ∧
    (2 < k → φ = 0) := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  have h01 : ∀ u, (φ ⟨0, u⟩).v1 = (φ ⟨u, 0⟩).v0 := fun u => hint 0 u
  let u0 : Fin 1 → ℚ := fun _ => 1
  have h1 := hint 1 u0
  rw [h01] at h1
  have ha : (φ ⟨u0, 0⟩).v0 0 = 0 := by
    have h0 := congrArg (fun v : Fin 2 → ℚ => v 0) h1
    change (φ ⟨u0, 0⟩).v0 0 = (k : ℚ) * (φ ⟨u0, 0⟩).v0 0 at h0
    have hkne : (k : ℚ) ≠ 1 := by exact_mod_cast (show k ≠ 1 by omega)
    have : ((k : ℚ) - 1) * (φ ⟨u0, 0⟩).v0 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hkne)
  have hb_eq : (φ ⟨u0, 0⟩).v0 1 = ((k : ℚ) - 1) * (φ ⟨u0, 0⟩).v0 1 :=
    congrArg (fun v : Fin 2 → ℚ => v 1) h1
  have hgen : ∀ u : Fin 1 → ℚ, (φ ⟨u, 0⟩).v0 = u 0 • (φ ⟨u0, 0⟩).v0 := fun u => by
    have hu : (⟨u, 0⟩ : K3Mod repX1) = u 0 • ⟨u0, 0⟩ :=
      K3Mod.ext (funext fun r => by fin_cases r; change u 0 = u 0 * 1; ring) (smul_zero _).symm
    rw [hu, k3Hom_smul_rat]; rfl
  constructor
  · intro _
    refine ⟨(φ ⟨u0, 0⟩).v0 1, fun p => ?_⟩
    rw [hsplit p.v0 p.v1, h01 p.v1, hgen p.v0, hgen p.v1]
    apply K3Mod.ext
    · ext j; fin_cases j
      · change p.v0 0 * (φ ⟨u0, 0⟩).v0 0 = 0; rw [ha, mul_zero]
      · change p.v0 0 * (φ ⟨u0, 0⟩).v0 1 = (φ ⟨u0, 0⟩).v0 1 * p.v0 0; ring
    · ext j; fin_cases j
      · change p.v1 0 * (φ ⟨u0, 0⟩).v0 0 = 0; rw [ha, mul_zero]
      · change p.v1 0 * (φ ⟨u0, 0⟩).v0 1 = (φ ⟨u0, 0⟩).v0 1 * p.v1 0; ring
  · intro hkgt
    have hb : (φ ⟨u0, 0⟩).v0 1 = 0 := by
      have hkne : (k : ℚ) - 2 ≠ 0 := by
        have : (k : ℚ) ≠ 2 := by exact_mod_cast (show k ≠ 2 by omega)
        exact sub_ne_zero.mpr this
      have : ((k : ℚ) - 2) * (φ ⟨u0, 0⟩).v0 1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hkne
    apply LinearMap.ext; intro p; apply K3Mod.ext
    · rw [hsplit p.v0 p.v1, hgen p.v0]; ext r; fin_cases r
      · change p.v0 0 * (φ ⟨u0, 0⟩).v0 0 = 0; rw [ha, mul_zero]
      · change p.v0 0 * (φ ⟨u0, 0⟩).v0 1 = 0; rw [hb, mul_zero]
    · rw [hsplit p.v0 p.v1, h01 p.v1, hgen p.v1]; ext r; fin_cases r
      · change p.v1 0 * (φ ⟨u0, 0⟩).v0 0 = 0; rw [ha, mul_zero]
      · change p.v1 0 * (φ ⟨u0, 0⟩).v0 1 = 0; rw [hb, mul_zero]

lemma hom_Xk_to_Xk (i j : ℕ) (φ : K3Mod (repXk i) →ₗ[K3Alg] K3Mod (repXk j)) :
    (i = j → ∃ c : ℚ, ∀ p : K3Mod (repXk i), φ p = ⟨c • p.v0, c • p.v1⟩) ∧
    (j = i + 1 → ∃ c : ℚ, ∀ p : K3Mod (repXk i),
      φ p = ⟨fun r => if r = 0 then 0 else c * p.v0 0, fun r => if r = 0 then 0 else c * p.v1 0⟩) ∧
    (j ≠ i → j ≠ i + 1 → φ = 0) := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  have h01 : ∀ u, (φ ⟨0, u⟩).v1 = (φ ⟨u, 0⟩).v0 := fun u => hint 0 u
  let e : Fin 2 → ℚ := ![1, 0]
  let f : Fin 2 → ℚ := ![0, 1]
  let a : ℚ := (φ ⟨e, 0⟩).v0 0
  let b : ℚ := (φ ⟨e, 0⟩).v0 1
  have hφf : (φ ⟨f, 0⟩).v0 = ![0, a] := by
    have h2 := hint 2 e
    have hT2e : (repXk i).T 2 e = f := by
      ext r; fin_cases r
      · change (0 : ℚ) = 0; rfl
      · change (1 : ℚ) = 1; rfl
    rw [hT2e, h01] at h2
    ext r; fin_cases r
    · have h20 := congrArg (fun v : Fin 2 → ℚ => v 0) h2; exact h20
    · have h21 := congrArg (fun v : Fin 2 → ℚ => v 1) h2; exact h21
  have hT1e := hint 1 e
  have hTe : (repXk i).T 1 e = (i : ℚ) • e := by
    ext r; fin_cases r
    · change (i : ℚ) * 1 = (i : ℚ) * 1; rfl
    · change ((i : ℚ) - 1) * 0 = (i : ℚ) * 0; ring
  rw [hTe, h01] at hT1e
  have hsm : (⟨(i : ℚ) • e, 0⟩ : K3Mod (repXk i)) = (i : ℚ) • ⟨e, 0⟩ :=
    K3Mod.ext rfl (smul_zero _).symm
  rw [hsm, k3Hom_smul_rat] at hT1e
  have ha_eq : (i : ℚ) * a = (j : ℚ) * a := congrArg (fun v : Fin 2 → ℚ => v 0) hT1e
  have hb_eq : (i : ℚ) * b = ((j : ℚ) - 1) * b := congrArg (fun v : Fin 2 → ℚ => v 1) hT1e
  have hgen : ∀ u : Fin 2 → ℚ, (φ ⟨u, 0⟩).v0 = ![a * u 0, b * u 0 + a * u 1] := fun u => by
    have hu : (⟨u, 0⟩ : K3Mod (repXk i)) = u 0 • ⟨e, 0⟩ + u 1 • ⟨f, 0⟩ :=
      K3Mod.ext (funext fun r => by
        fin_cases r
        · change u 0 = u 0 * 1 + u 1 * 0; ring
        · change u 1 = u 0 * 0 + u 1 * 1; ring)
        (by change (0 : Fin 2 → ℚ) = u 0 • 0 + u 1 • 0; simp)
    rw [hu, map_add, k3Hom_smul_rat, k3Hom_smul_rat]
    ext r; fin_cases r
    · change u 0 * a + u 1 * (φ ⟨f, 0⟩).v0 0 = a * u 0; rw [hφf]; simp [mul_comm]
    · change u 0 * b + u 1 * (φ ⟨f, 0⟩).v0 1 = b * u 0 + a * u 1; rw [hφf]; simp; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hij
    subst hij
    have hb0 : b = 0 := by linarith
    refine ⟨a, fun p => ?_⟩
    apply K3Mod.ext
    · rw [hsplit p.v0 p.v1, hgen p.v0]; ext r; fin_cases r <;> simp [hb0]
    · rw [hsplit p.v0 p.v1, h01 p.v1, hgen p.v1]; ext r; fin_cases r <;> simp [hb0]
  · intro hji1
    have ha0 : a = 0 := by
      have hne : (j : ℚ) - (i : ℚ) ≠ 0 := by rw [hji1]; push_cast; norm_num
      have : ((j : ℚ) - (i : ℚ)) * a = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    refine ⟨b, fun p => ?_⟩
    rw [hsplit p.v0 p.v1, h01 p.v1, hgen p.v0, hgen p.v1]
    apply K3Mod.ext <;> (ext r; fin_cases r <;> simp [ha0])
  · intro hne1 hne2
    have ha0 : a = 0 := by
      have hne : (j : ℚ) - (i : ℚ) ≠ 0 := by
        have : (j : ℚ) ≠ (i : ℚ) := by exact_mod_cast hne1
        exact sub_ne_zero.mpr this
      have : ((j : ℚ) - (i : ℚ)) * a = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    have hb0 : b = 0 := by
      have hne : (j : ℚ) - 1 - (i : ℚ) ≠ 0 := by
        have : (j : ℚ) ≠ (i : ℚ) + 1 := by exact_mod_cast hne2
        intro h; apply this; linarith
      have : ((j : ℚ) - 1 - (i : ℚ)) * b = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    apply LinearMap.ext; intro p; apply K3Mod.ext
    · rw [hsplit p.v0 p.v1, hgen p.v0]; ext r; fin_cases r
      · change a * p.v0 0 = 0; rw [ha0, zero_mul]
      · change b * p.v0 0 + a * p.v0 1 = 0; rw [ha0, hb0]; ring
    · rw [hsplit p.v0 p.v1, h01 p.v1, hgen p.v1]; ext r; fin_cases r
      · change a * p.v1 0 = 0; rw [ha0, zero_mul]
      · change b * p.v1 0 + a * p.v1 1 = 0; rw [ha0, hb0]; ring

-- Endomorphism scalar characterizations for `P1, P0, X1, I1, I0`
lemma end_P1_scalar (φ : K3Mod repP1 →ₗ[K3Alg] K3Mod repP1) :
    ∃ c : ℚ, φ = algebraMap ℚ (Module.End K3Alg (K3Mod repP1)) c := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, _⟩
  let w0 : Fin 1 → ℚ := fun _ => 1
  refine ⟨(φ ⟨0, w0⟩).v1 0, ?_⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · ext j; exact Fin.elim0 j
  · rw [hsplit p.v0 p.v1]
    have hp : (⟨0, p.v1⟩ : K3Mod repP1) = p.v1 0 • ⟨0, w0⟩ :=
      K3Mod.ext (funext fun j => Fin.elim0 j) (funext fun j => by fin_cases j; change p.v1 0 = p.v1 0 * 1; ring)
    rw [hp, k3Hom_smul_rat]
    ext j; fin_cases j
    change p.v1 0 * (φ ⟨0, w0⟩).v1 0 = (φ ⟨0, w0⟩).v1 0 * p.v1 0; ring

lemma end_P0_scalar (φ : K3Mod repP0 →ₗ[K3Alg] K3Mod repP0) :
    ∃ c : ℚ, φ = algebraMap ℚ (Module.End K3Alg (K3Mod repP0)) c := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  let u0 : Fin 1 → ℚ := fun _ => 1
  let c : ℚ := (φ ⟨u0, 0⟩).v0 0
  refine ⟨c, ?_⟩
  have hφ0 : ∀ u : Fin 1 → ℚ, (φ ⟨u, 0⟩).v0 = c • u := fun u => by
    have hu : (⟨u, 0⟩ : K3Mod repP0) = u 0 • ⟨u0, 0⟩ :=
      K3Mod.ext (funext fun r => by fin_cases r; change u 0 = u 0 * 1; ring) (smul_zero _).symm
    rw [hu, k3Hom_smul_rat]
    ext j; fin_cases j; change u 0 * c = c * u 0; ring
  have hφ1 : ∀ w : Fin 3 → ℚ, (φ ⟨0, w⟩).v1 = c • w := fun w => by
    have hw : (⟨0, w⟩ : K3Mod repP0) = ∑ i : Fin 3, w i • (⟨0, repP0.T i u0⟩ : K3Mod repP0) := by
      apply K3Mod.ext
      · rw [K3Mod.v0_sum]; symm; exact Finset.sum_eq_zero fun i _ => smul_zero _
      · rw [K3Mod.v1_sum]; ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · change w j = w j * (if j = j then 1 else 0); simp
        · intro i _ hij; change w i * (if j = i then 1 else 0) = 0; simp [Ne.symm hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hw, map_sum, K3Mod.v1_sum]
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [k3Hom_smul_rat]
      change w j * (φ ⟨0, repP0.T j u0⟩).v1 j = c * w j
      rw [hint j u0, hφ0 u0]
      change w j * (if j = j then c * 1 else 0) = c * w j; simp [mul_comm]
    · intro i _ hij
      rw [k3Hom_smul_rat]
      change w i * (φ ⟨0, repP0.T i u0⟩).v1 j = 0
      rw [hint i u0, hφ0 u0]
      change w i * (if j = i then c * 1 else 0) = 0; simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1, hφ0 p.v0]; rfl
  · rw [hsplit p.v0 p.v1, hφ1 p.v1]; rfl

lemma end_X1_scalar (φ : K3Mod repX1 →ₗ[K3Alg] K3Mod repX1) :
    ∃ c : ℚ, φ = algebraMap ℚ (Module.End K3Alg (K3Mod repX1)) c := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  have h01 : ∀ u, (φ ⟨0, u⟩).v1 = (φ ⟨u, 0⟩).v0 := fun u => hint 0 u
  let u0 : Fin 1 → ℚ := fun _ => 1
  refine ⟨(φ ⟨u0, 0⟩).v0 0, ?_⟩
  have hφ0 : ∀ u : Fin 1 → ℚ, (φ ⟨u, 0⟩).v0 = (φ ⟨u0, 0⟩).v0 0 • u := fun u => by
    have hu : (⟨u, 0⟩ : K3Mod repX1) = u 0 • ⟨u0, 0⟩ :=
      K3Mod.ext (funext fun r => by fin_cases r; change u 0 = u 0 * 1; ring) (smul_zero _).symm
    rw [hu, k3Hom_smul_rat]
    ext j; fin_cases j; change u 0 * (φ ⟨u0, 0⟩).v0 0 = (φ ⟨u0, 0⟩).v0 0 * u 0; ring
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1, hφ0 p.v0]; rfl
  · rw [hsplit p.v0 p.v1, h01 p.v1, hφ0 p.v1]; rfl

lemma end_I1_scalar (φ : K3Mod repI1 →ₗ[K3Alg] K3Mod repI1) :
    ∃ c : ℚ, φ = algebraMap ℚ (Module.End K3Alg (K3Mod repI1)) c := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, hint⟩
  let w0 : Fin 1 → ℚ := fun _ => 1
  let c : ℚ := (φ ⟨0, w0⟩).v1 0
  refine ⟨c, ?_⟩
  have hφ1 : ∀ w : Fin 1 → ℚ, (φ ⟨0, w⟩).v1 = c • w := fun w => by
    have hw : (⟨0, w⟩ : K3Mod repI1) = w 0 • ⟨0, w0⟩ :=
      K3Mod.ext (smul_zero _).symm (funext fun r => by fin_cases r; change w 0 = w 0 * 1; ring)
    rw [hw, k3Hom_smul_rat]
    ext j; fin_cases j; change w 0 * c = c * w 0; ring
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]
    ext i
    have h := congrArg (fun f : Fin 1 → ℚ => f 0) (hint i p.v0)
    rw [hφ1 (repI1.T i p.v0)] at h
    exact h.symm
  · rw [hsplit p.v0 p.v1, hφ1 p.v1]; rfl

lemma end_I0_scalar (φ : K3Mod repI0 →ₗ[K3Alg] K3Mod repI0) :
    ∃ c : ℚ, φ = algebraMap ℚ (Module.End K3Alg (K3Mod repI0)) c := by
  rcases k3Hom_spec φ with ⟨_, _, hsplit, _⟩
  let u0 : Fin 1 → ℚ := fun _ => 1
  refine ⟨(φ ⟨u0, 0⟩).v0 0, ?_⟩
  apply LinearMap.ext; intro p; apply K3Mod.ext
  · rw [hsplit p.v0 p.v1]
    have hu : (⟨p.v0, 0⟩ : K3Mod repI0) = p.v0 0 • ⟨u0, 0⟩ :=
      K3Mod.ext (funext fun r => by fin_cases r; change p.v0 0 = p.v0 0 * 1; ring)
        (funext fun j => Fin.elim0 j)
    rw [hu, k3Hom_smul_rat]
    ext j; fin_cases j
    change p.v0 0 * (φ ⟨u0, 0⟩).v0 0 = (φ ⟨u0, 0⟩).v0 0 * p.v0 0; ring
  · ext j; exact Fin.elim0 j

/-- `MN N` is a finitely generated `K3Alg`-module. -/
lemma mn_finite (N : ℕ) : Module.Finite K3Alg (MN N) := by
  have : FiniteDimensional ℚ (MN N) := inferInstance
  exact Module.Finite.of_restrictScalars_finite ℚ K3Alg (MN N)

/-- `MN N` is a generator of `K3Alg` (via `P0 × P1 ≃ K3Alg`). -/
lemma mn_isGenerator (N : ℕ) : IsGenerator K3Alg (ModuleCat.of K3Alg (MN N)) := by
  let f : (Fin 1 → MN N) →ₗ[K3Alg] K3Alg :=
    { toFun := fun g =>
        let p0 : K3Mod repP0 := g 0 ⟨1, by omega⟩
        let p1 : K3Mod repP1 := g 0 ⟨0, by omega⟩
        ⟨p0.v0 0, p1.v1 0, p0.v1⟩
      map_add' := fun _ _ => K3Alg.ext rfl rfl (fun _ => rfl)
      map_smul' := fun a g => by
        let p0 : K3Mod repP0 := g 0 ⟨1, by omega⟩
        let p1 : K3Mod repP1 := g 0 ⟨0, by omega⟩
        apply K3Alg.ext
        · rfl
        · change a.x1 * p1.v1 0 + ∑ i : Fin 3, a.v i * 0 = a.x1 * p1.v1 0
          simp
        · intro j
          change a.x1 * p0.v1 j + (∑ i : Fin 3, a.v i • repP0.T i p0.v0) j =
            a.x1 * p0.v1 j + a.v j * p0.v0 0
          congr 1
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · change a.v j * (if j = j then p0.v0 0 else 0) = _; simp
          · intro i _ hij; change a.v i * (if j = i then _ else 0) = 0; simp [Ne.symm hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj }
  refine ⟨1, f, fun a => ?_⟩
  let m : MN N := fun k =>
    if h0 : k = ⟨0, by omega⟩ then h0 ▸ (⟨Fin.elim0, fun _ => a.x1⟩ : K3Mod repP1)
    else if h1 : k = ⟨1, by omega⟩ then h1 ▸ (⟨fun _ => a.x0, a.v⟩ : K3Mod repP0)
    else 0
  refine ⟨fun _ => m, ?_⟩
  apply K3Alg.ext
  · simp [f, m]
  · simp [f, m]
  · intro j; simp [f, m]

private lemma exists_rat_linear_ne_zero {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    {v : Z} (hv : v ≠ 0) : ∃ ψ : Z →ₗ[ℚ] ℚ, ψ v ≠ 0 := by
  let b := Module.Basis.ofVectorSpace ℚ Z
  have hrep : b.repr v ≠ 0 := fun h => hv (b.repr.injective (h.trans (map_zero b.repr).symm))
  by_contra hall
  push Not at hall
  apply hrep
  ext i
  exact hall (b.coord i)

/-- Transport a `K3Mod` along an equality of representations. -/
def castK3Mod {R S : K3Rep} (h : R = S) : K3Mod R ≃ₗ[K3Alg] K3Mod S := by
  subst h; exact LinearEquiv.refl K3Alg (K3Mod R)

/-- Projection-inclusion idempotents and block projections in `End_{K3Alg}(MN N)`. -/
def blockIncl (N : ℕ) (a : Fin (N + 4)) :
    K3Mod (summandRep N a) →ₗ[K3Alg] MN N :=
  LinearMap.single K3Alg (fun b : Fin (N + 4) => K3Mod (summandRep N b)) a

def blockProj (N : ℕ) (a : Fin (N + 4)) :
    MN N →ₗ[K3Alg] K3Mod (summandRep N a) :=
  LinearMap.proj a

def blockIdem (N : ℕ) (a : Fin (N + 4)) : Module.End K3Alg (MN N) :=
  (blockIncl N a).comp (blockProj N a)

def blockEmbed (N : ℕ) {a b : Fin (N + 4)}
    (φ : K3Mod (summandRep N b) →ₗ[K3Alg] K3Mod (summandRep N a)) :
    Module.End K3Alg (MN N) :=
  (blockIncl N a).comp (φ.comp (blockProj N b))

def blockExtract (N : ℕ) (a b : Fin (N + 4)) (r : Module.End K3Alg (MN N)) :
    K3Mod (summandRep N b) →ₗ[K3Alg] K3Mod (summandRep N a) :=
  (blockProj N a).comp (r.comp (blockIncl N b))

lemma blockIncl_apply (N : ℕ) (a b : Fin (N + 4)) (x : K3Mod (summandRep N a)) :
    blockIncl N a x b = Pi.single (M := fun c => K3Mod (summandRep N c)) a x b := rfl

lemma blockIdem_mul_mul_eq (N : ℕ) (a b : Fin (N + 4)) (r : Module.End K3Alg (MN N)) :
    blockIdem N a * r * blockIdem N b = blockEmbed N (blockExtract N a b r) := by
  apply LinearMap.ext; intro m; funext c
  rfl

/-- `MN N` is a cogenerator of `K3Alg` (via explicit maps into `I0` and `I1`) for `N ≥ 2`. -/
lemma mn_isCogenerator (N : ℕ) (hN : 2 ≤ N) : IsCogenerator K3Alg (ModuleCat.of K3Alg (MN N)) := by
  intro Z _ z hz
  let _ : Module ℚ Z := Module.compHom Z (algebraMap ℚ K3Alg)
  have hsum : K3Alg.e0 • z + K3Alg.e1 • z = z := by
    rw [← add_smul, K3Alg.e0_add_e1, one_smul]
  let idxI1 : Fin (N + 4) := ⟨N + 2, by omega⟩
  let idxI0 : Fin (N + 4) := ⟨N + 3, by omega⟩
  have hrepI1 : summandRep N idxI1 = repI1 := by
    have hval : idxI1.1 = N + 2 := rfl
    unfold summandRep; rw [hval]
    have h0 : N + 2 ≠ 0 := by omega
    have h1 : N + 2 ≠ 1 := by omega
    have h2 : N + 2 ≠ 2 := by omega
    have h3 : ¬ (N + 2 < N + 2) := by omega
    simp only [h0, h1, h2, h3, ↓reduceIte]
  have hrepI0 : summandRep N idxI0 = repI0 := by
    have hval : idxI0.1 = N + 3 := rfl
    unfold summandRep; rw [hval]
    have h0 : N + 3 ≠ 0 := by omega
    have h1 : N + 3 ≠ 1 := by omega
    have h2 : N + 3 ≠ 2 := by omega
    have h3 : ¬ (N + 3 < N + 2) := by omega
    have h4 : N + 3 ≠ N + 2 := by omega
    simp only [h0, h1, h2, h3, h4, ↓reduceIte]
  by_cases h0 : K3Alg.e0 • z ≠ 0
  · obtain ⟨ψ, hψ⟩ := exists_rat_linear_ne_zero h0
    let f0 : Z →ₗ[K3Alg] K3Mod repI0 :=
      { toFun := fun y => ⟨fun _ => ψ (K3Alg.e0 • y), Fin.elim0⟩
        map_add' := fun y₁ y₂ => K3Mod.ext
          (funext fun _ => by
            change ψ (K3Alg.e0 • (y₁ + y₂)) = ψ (K3Alg.e0 • y₁) + ψ (K3Alg.e0 • y₂)
            rw [smul_add, map_add])
          (funext fun j => Fin.elim0 j)
        map_smul' := fun a y => K3Mod.ext (funext fun _ => by
            change ψ (K3Alg.e0 • (a • y)) = a.x0 * ψ (K3Alg.e0 • y)
            rw [← mul_smul, K3Alg.e0_mul, mul_smul]
            exact map_smul ψ a.x0 (K3Alg.e0 • y))
          (funext fun j => Fin.elim0 j) }
    let incl : K3Mod repI0 →ₗ[K3Alg] MN N :=
      (blockIncl N idxI0).comp (castK3Mod hrepI0.symm).toLinearMap
    refine ⟨incl.comp f0, ?_⟩
    intro heq
    have hval := congrArg (fun m : MN N => m idxI0) heq
    change Pi.single (M := fun c => K3Mod (summandRep N c)) idxI0
      (castK3Mod hrepI0.symm (f0 z)) idxI0 = 0 at hval
    rw [Pi.single_eq_same] at hval
    have hval' : f0 z = 0 := (map_eq_zero_iff (castK3Mod hrepI0.symm)
      (castK3Mod hrepI0.symm).injective).mp hval
    exact hψ (congrArg (fun p : K3Mod repI0 => p.v0 0) hval')
  · push Not at h0
    have h1 : K3Alg.e1 • z ≠ 0 := by rw [h0, zero_add] at hsum; rwa [hsum]
    obtain ⟨ψ, hψ⟩ := exists_rat_linear_ne_zero h1
    let f1 : Z →ₗ[K3Alg] K3Mod repI1 :=
      { toFun := fun y => ⟨fun i => ψ (K3Alg.arr i • y), fun _ => ψ (K3Alg.e1 • y)⟩
        map_add' := fun y₁ y₂ => K3Mod.ext
          (funext fun i => by
            change ψ (K3Alg.arr i • (y₁ + y₂)) = ψ (K3Alg.arr i • y₁) + ψ (K3Alg.arr i • y₂)
            rw [smul_add, map_add])
          (funext fun _ => by
            change ψ (K3Alg.e1 • (y₁ + y₂)) = ψ (K3Alg.e1 • y₁) + ψ (K3Alg.e1 • y₂)
            rw [smul_add, map_add])
        map_smul' := fun a y => K3Mod.ext
          (funext fun i => by
            change ψ (K3Alg.arr i • (a • y)) = a.x0 * ψ (K3Alg.arr i • y)
            rw [← mul_smul, K3Alg.arr_mul, mul_smul]
            exact map_smul ψ a.x0 (K3Alg.arr i • y))
          (funext fun _ => by
            change ψ (K3Alg.e1 • (a • y)) =
              a.x1 * ψ (K3Alg.e1 • y) + (∑ i : Fin 3, a.v i • repI1.T i (fun j => ψ (K3Alg.arr j • y))) 0
            rw [← mul_smul, K3Alg.e1_mul, add_smul, Finset.sum_smul, map_add, map_sum, mul_smul,
              Finset.sum_apply]
            congr 1
            · exact map_smul ψ a.x1 (K3Alg.e1 • y)
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_smul]; exact map_smul ψ (a.v i) (K3Alg.arr i • y)) }
    let incl : K3Mod repI1 →ₗ[K3Alg] MN N :=
      (blockIncl N idxI1).comp (castK3Mod hrepI1.symm).toLinearMap
    refine ⟨incl.comp f1, ?_⟩
    intro heq
    have hval := congrArg (fun m : MN N => m idxI1) heq
    change Pi.single (M := fun c => K3Mod (summandRep N c)) idxI1
      (castK3Mod hrepI1.symm (f1 z)) idxI1 = 0 at hval
    rw [Pi.single_eq_same] at hval
    have hval' : f1 z = 0 := (map_eq_zero_iff (castK3Mod hrepI1.symm)
      (castK3Mod hrepI1.symm).injective).mp hval
    exact hψ (congrArg (fun p : K3Mod repI1 => p.v1 0) hval')

lemma blockRep_nonempty (N : ℕ) (a : Fin (N + 4)) : Nontrivial (K3Mod (summandRep N a)) := by
  unfold summandRep
  split_ifs
  · refine ⟨⟨Fin.elim0, fun _ => 0⟩, ⟨Fin.elim0, fun _ => 1⟩, fun h => ?_⟩
    exact zero_ne_one (congrArg (fun p : K3Mod repP1 => p.v1 0) h)
  · refine ⟨⟨fun _ => 0, 0⟩, ⟨fun _ => 1, 0⟩, fun h => ?_⟩
    exact zero_ne_one (congrArg (fun p : K3Mod repP0 => p.v0 0) h)
  · refine ⟨⟨fun _ => 0, 0⟩, ⟨fun _ => 1, 0⟩, fun h => ?_⟩
    exact zero_ne_one (congrArg (fun p : K3Mod repX1 => p.v0 0) h)
  · refine ⟨⟨fun _ => 0, 0⟩, ⟨fun _ => 1, 0⟩, fun h => ?_⟩
    exact zero_ne_one (congrArg (fun p : K3Mod (repXk _) => p.v0 0) h)
  · refine ⟨⟨fun _ => 0, 0⟩, ⟨fun _ => 1, 0⟩, fun h => ?_⟩
    exact zero_ne_one (congrArg (fun p : K3Mod repI1 => p.v0 0) h)
  · refine ⟨⟨fun _ => 0, Fin.elim0⟩, ⟨fun _ => 1, Fin.elim0⟩, fun h => ?_⟩
    exact zero_ne_one (congrArg (fun p : K3Mod repI0 => p.v0 0) h)

private lemma end_scalar_of_eq {R S : K3Rep} (h : R = S)
    (hS : ∀ ψ : K3Mod S →ₗ[K3Alg] K3Mod S, ∃ c : ℚ, ψ = algebraMap ℚ (Module.End K3Alg (K3Mod S)) c)
    (φ : K3Mod R →ₗ[K3Alg] K3Mod R) :
    ∃ c : ℚ, φ = algebraMap ℚ (Module.End K3Alg (K3Mod R)) c := by
  subst h; exact hS φ

private lemma hom_zero_of_eq {R₁ R₂ S₁ S₂ : K3Rep} (hR : R₁ = R₂) (hS : S₁ = S₂)
    (h0 : ∀ ψ : K3Mod R₂ →ₗ[K3Alg] K3Mod S₂, ψ = 0)
    (φ : K3Mod R₁ →ₗ[K3Alg] K3Mod S₁) : φ = 0 := by
  subst hR; subst hS; exact h0 φ

lemma blockEnd_scalar (N : ℕ) (a : Fin (N + 4))
    (φ : K3Mod (summandRep N a) →ₗ[K3Alg] K3Mod (summandRep N a)) :
    ∃ c : ℚ, φ = algebraMap ℚ (Module.End K3Alg (K3Mod (summandRep N a))) c := by
  by_cases ha0 : a.1 = 0
  · exact end_scalar_of_eq (by unfold summandRep; rw [if_pos ha0]) end_P1_scalar φ
  · by_cases ha1 : a.1 = 1
    · exact end_scalar_of_eq (by unfold summandRep; rw [if_neg ha0, if_pos ha1]) end_P0_scalar φ
    · by_cases ha2 : a.1 = 2
      · exact end_scalar_of_eq (by unfold summandRep; rw [if_neg ha0, if_neg ha1, if_pos ha2]) end_X1_scalar φ
      · by_cases haX : a.1 < N + 2
        · have hA : summandRep N a = repXk (a.1 - 1) := by
            unfold summandRep; rw [if_neg ha0, if_neg ha1, if_neg ha2, if_pos haX]
          exact end_scalar_of_eq hA
            (fun ψ => by rcases (hom_Xk_to_Xk _ _ ψ).1 rfl with ⟨c, hc⟩; exact ⟨c, LinearMap.ext hc⟩) φ
        · by_cases haI1 : a.1 = N + 2
          · exact end_scalar_of_eq
              (by unfold summandRep; rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg haX, if_pos haI1])
              end_I1_scalar φ
          · exact end_scalar_of_eq
              (by unfold summandRep; rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg haX, if_neg haI1])
              end_I0_scalar φ

lemma blockHom_zero_of_lt (N : ℕ) {a b : Fin (N + 4)} (hab : a < b)
    (φ : K3Mod (summandRep N b) →ₗ[K3Alg] K3Mod (summandRep N a)) : φ = 0 := by
  have hlt : a.1 < b.1 := Fin.lt_def.mp hab
  by_cases ha0 : a.1 = 0
  · have hA : summandRep N a = repP1 := by unfold summandRep; rw [if_pos ha0]
    have hb0 : b.1 ≠ 0 := by omega
    by_cases hb1 : b.1 = 1
    · exact hom_zero_of_eq (by unfold summandRep; rw [if_neg hb0, if_pos hb1]) hA hom_P0_to_P1 φ
    · by_cases hb2 : b.1 = 2
      · have hB : summandRep N b = repX1 := by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_pos hb2]
        exact hom_zero_of_eq hB hA (hom_X_to_P1 (R := repX1) rfl (fun _ => rfl)) φ
      · by_cases hbX : b.1 < N + 2
        · have hB : summandRep N b = repXk (b.1 - 1) := by
            unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_pos hbX]
          exact hom_zero_of_eq hB hA (hom_X_to_P1 (R := repXk (b.1 - 1)) rfl (fun _ => rfl)) φ
        · by_cases hbI1 : b.1 = N + 2
          · exact hom_zero_of_eq
              (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_pos hbI1]) hA
              hom_I1_to_P1 φ
          · exact hom_zero_of_eq
              (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_neg hbI1]) hA
              hom_I0_to_P1 φ
  · by_cases ha1 : a.1 = 1
    · have hA : summandRep N a = repP0 := by unfold summandRep; rw [if_neg ha0, if_pos ha1]
      have hb0 : b.1 ≠ 0 := by omega
      have hb1 : b.1 ≠ 1 := by omega
      by_cases hb2 : b.1 = 2
      · have hB : summandRep N b = repX1 := by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_pos hb2]
        exact hom_zero_of_eq hB hA (hom_X_to_P0 (R := repX1) rfl (fun _ => rfl)) φ
      · by_cases hbX : b.1 < N + 2
        · have hB : summandRep N b = repXk (b.1 - 1) := by
            unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_pos hbX]
          exact hom_zero_of_eq hB hA (hom_X_to_P0 (R := repXk (b.1 - 1)) rfl (fun _ => rfl)) φ
        · by_cases hbI1 : b.1 = N + 2
          · exact hom_zero_of_eq
              (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_pos hbI1]) hA
              hom_I1_to_P0 φ
          · exact hom_zero_of_eq
              (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_neg hbI1]) hA
              hom_I0_to_P0 φ
    · by_cases ha2 : a.1 = 2
      · have hA : summandRep N a = repX1 := by unfold summandRep; rw [if_neg ha0, if_neg ha1, if_pos ha2]
        have hb0 : b.1 ≠ 0 := by omega
        have hb1 : b.1 ≠ 1 := by omega
        have hb2 : b.1 ≠ 2 := by omega
        by_cases hbX : b.1 < N + 2
        · have hB : summandRep N b = repXk (b.1 - 1) := by
            unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_pos hbX]
          exact hom_zero_of_eq hB hA (hom_Xk_to_X1 (b.1 - 1) (by omega)) φ
        · by_cases hbI1 : b.1 = N + 2
          · exact hom_zero_of_eq
              (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_pos hbI1]) hA
              (hom_I1_to_X (S := repX1) rfl (fun _ => rfl)) φ
          · exact hom_zero_of_eq
              (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_neg hbI1]) hA
              (hom_I0_to_X (S := repX1) rfl (fun _ => rfl)) φ
      · by_cases haX : a.1 < N + 2
        · have hA : summandRep N a = repXk (a.1 - 1) := by
            unfold summandRep; rw [if_neg ha0, if_neg ha1, if_neg ha2, if_pos haX]
          have hb0 : b.1 ≠ 0 := by omega
          have hb1 : b.1 ≠ 1 := by omega
          have hb2 : b.1 ≠ 2 := by omega
          by_cases hbX : b.1 < N + 2
          · have hB : summandRep N b = repXk (b.1 - 1) := by
              unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_pos hbX]
            exact hom_zero_of_eq hB hA
              (fun ψ => (hom_Xk_to_Xk (b.1 - 1) (a.1 - 1) ψ).2.2 (by omega) (by omega)) φ
          · by_cases hbI1 : b.1 = N + 2
            · exact hom_zero_of_eq
                (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_pos hbI1]) hA
                (hom_I1_to_X (S := repXk (a.1 - 1)) rfl (fun _ => rfl)) φ
            · exact hom_zero_of_eq
                (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_neg hbI1]) hA
                (hom_I0_to_X (S := repXk (a.1 - 1)) rfl (fun _ => rfl)) φ
        · by_cases haI1 : a.1 = N + 2
          · have hA : summandRep N a = repI1 := by
              unfold summandRep; rw [if_neg ha0, if_neg ha1, if_neg ha2, if_neg haX, if_pos haI1]
            have hb0 : b.1 ≠ 0 := by omega
            have hb1 : b.1 ≠ 1 := by omega
            have hb2 : b.1 ≠ 2 := by omega
            have hbX : ¬ (b.1 < N + 2) := by omega
            have hbI1 : b.1 ≠ N + 2 := by omega
            exact hom_zero_of_eq
              (by unfold summandRep; rw [if_neg hb0, if_neg hb1, if_neg hb2, if_neg hbX, if_neg hbI1]) hA
              hom_I0_to_I1 φ
          · omega

/-- The `ℚ`-algebra structure on `Module.End K3Alg (MN N)`. -/
noncomputable instance (N : ℕ) : Algebra ℚ (Module.End K3Alg (MN N)) :=
  Algebra.ofModule (fun c f g => by ext x; simp) (fun c f g => by ext x; simp)

/-- Full `TriangularData` for `End_{K3Alg}(MN N)`. -/
noncomputable def mnTriangularData (N : ℕ) :
    TriangularData (Module.End K3Alg (MN N)) (N + 4) := by
  have hsc : ∀ (a : Fin (N + 4)) (r : Module.End K3Alg (MN N)),
      ∃ c : ℚ, blockExtract N a a r = algebraMap ℚ _ c := fun a r =>
    blockEnd_scalar N a (blockExtract N a a r)
  choose scFun hscFun using hsc
  have hdiag : ∀ (a : Fin (N + 4)) (r : Module.End K3Alg (MN N)),
      blockIdem N a * r * blockIdem N a =
        algebraMap ℚ (Module.End K3Alg (MN N)) (scFun a r) * blockIdem N a := fun a r => by
    rw [blockIdem_mul_mul_eq, hscFun a r]
    apply LinearMap.ext; intro m; funext c
    by_cases hca : c = a
    · subst hca
      change Pi.single (M := fun d => K3Mod (summandRep N d)) c (scFun c r • m c) c =
        scFun c r • Pi.single (M := fun d => K3Mod (summandRep N d)) c (m c) c
      simp
    · change Pi.single (M := fun d => K3Mod (summandRep N d)) a (scFun a r • m a) c =
        scFun a r • Pi.single (M := fun d => K3Mod (summandRep N d)) a (m a) c
      simp [Pi.single_eq_of_ne hca]
  have he_ne : ∀ a : Fin (N + 4), blockIdem N a ≠ 0 := fun a h => by
    rcases blockRep_nonempty N a with ⟨x, y, hxy⟩
    have hx := congrArg (fun f : Module.End K3Alg (MN N) => f (blockIncl N a x) a) h
    have hy := congrArg (fun f : Module.End K3Alg (MN N) => f (blockIncl N a y) a) h
    change Pi.single (M := fun d => K3Mod (summandRep N d)) a
      (Pi.single (M := fun d => K3Mod (summandRep N d)) a x a) a = 0 at hx
    change Pi.single (M := fun d => K3Mod (summandRep N d)) a
      (Pi.single (M := fun d => K3Mod (summandRep N d)) a y a) a = 0 at hy
    simp only [Pi.single_eq_same] at hx hy
    exact hxy (hx.trans hy.symm)
  have htri : ∀ a b : Fin (N + 4), a < b → ∀ r : Module.End K3Alg (MN N),
      blockIdem N a * r * blockIdem N b = 0 := fun a b hab r => by
    rw [blockIdem_mul_mul_eq, blockHom_zero_of_lt N hab (blockExtract N a b r)]
    apply LinearMap.ext; intro m; funext c
    change Pi.single (M := fun d => K3Mod (summandRep N d)) a 0 c = 0
    simp
  have hidem : ∀ a : Fin (N + 4), blockIdem N a * blockIdem N a = blockIdem N a := fun a => by
    apply LinearMap.ext; intro m; funext c
    change Pi.single (M := fun d => K3Mod (summandRep N d)) a
      (Pi.single (M := fun d => K3Mod (summandRep N d)) a (m a) a) c =
      Pi.single (M := fun d => K3Mod (summandRep N d)) a (m a) c
    simp
  have horth : ∀ a b : Fin (N + 4), a ≠ b → blockIdem N a * blockIdem N b = 0 := fun a b hab => by
    apply LinearMap.ext; intro m; funext c
    change Pi.single (M := fun d => K3Mod (summandRep N d)) a
      (Pi.single (M := fun d => K3Mod (summandRep N d)) b (m b) a) c = 0
    rw [Pi.single_eq_of_ne hab]; simp
  have hsum : ∑ a : Fin (N + 4), blockIdem N a = 1 := by
    apply LinearMap.ext; intro m; funext c
    change (∑ a : Fin (N + 4), blockIdem N a) m c = m c
    rw [LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single c]
    · change Pi.single (M := fun d => K3Mod (summandRep N d)) c (m c) c = m c; simp
    · intro a _ hac
      change Pi.single (M := fun d => K3Mod (summandRep N d)) a (m a) c = 0
      exact Pi.single_eq_of_ne (Ne.symm hac) _
    · intro hc; exact absurd (Finset.mem_univ c) hc
  have hsc_unique : ∀ (a : Fin (N + 4)) (c₁ c₂ : ℚ),
      algebraMap ℚ (Module.End K3Alg (MN N)) c₁ * blockIdem N a =
        algebraMap ℚ (Module.End K3Alg (MN N)) c₂ * blockIdem N a → c₁ = c₂ := fun a c₁ c₂ h => by
    by_contra hne
    have h1 : algebraMap ℚ (Module.End K3Alg (MN N)) (c₁ - c₂) * blockIdem N a = 0 := by
      rw [map_sub, sub_mul, h, sub_self]
    have h2 := congrArg (fun x => algebraMap ℚ (Module.End K3Alg (MN N)) (c₁ - c₂)⁻¹ * x) h1
    rw [mul_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul] at h2
    exact he_ne a h2
  refine
    { e := blockIdem N
      sum_e := hsum
      idem := hidem
      orth := horth
      tri := htri
      scalar := fun a =>
        { toFun := scFun a
          map_one' := hsc_unique a _ _ (by
            rw [← hdiag a 1, mul_one, hidem a, map_one, one_mul])
          map_mul' := fun r s => hsc_unique a _ _ (by
            have hmul : blockIdem N a * (r * s) * blockIdem N a =
                (blockIdem N a * r * blockIdem N a) * (blockIdem N a * s * blockIdem N a) := by
              calc blockIdem N a * (r * s) * blockIdem N a
                  = blockIdem N a * r * 1 * s * blockIdem N a := by simp only [mul_one, mul_assoc]
                _ = blockIdem N a * r * (∑ b : Fin (N + 4), blockIdem N b) * s * blockIdem N a := by rw [hsum]
                _ = ∑ b : Fin (N + 4), (blockIdem N a * r * blockIdem N b) * (blockIdem N b * s * blockIdem N a) := by
                    simp only [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun b _ => ?_
                    calc blockIdem N a * r * blockIdem N b * s * blockIdem N a
                        = blockIdem N a * r * (blockIdem N b * blockIdem N b) * s * blockIdem N a := by rw [hidem b]
                      _ = (blockIdem N a * r * blockIdem N b) * (blockIdem N b * s * blockIdem N a) := by simp only [mul_assoc]
                _ = (blockIdem N a * r * blockIdem N a) * (blockIdem N a * s * blockIdem N a) := by
                    rw [Finset.sum_eq_single a]
                    · intro b _ hba
                      rcases lt_or_gt_of_ne hba with hlt | hgt
                      · rw [htri b a hlt s, mul_zero]
                      · rw [htri a b hgt r, zero_mul]
                    · intro ha; exact absurd (Finset.mem_univ a) ha
            rw [← hdiag a (r * s), hmul, hdiag a r, hdiag a s, map_mul]
            calc algebraMap ℚ _ (scFun a r) * blockIdem N a * (algebraMap ℚ _ (scFun a s) * blockIdem N a)
                = algebraMap ℚ _ (scFun a r) * (blockIdem N a * algebraMap ℚ _ (scFun a s)) * blockIdem N a := by
                    simp only [mul_assoc]
              _ = algebraMap ℚ _ (scFun a r) * (algebraMap ℚ _ (scFun a s) * blockIdem N a) * blockIdem N a := by
                    rw [← Algebra.commutes]
              _ = algebraMap ℚ _ (scFun a r) * algebraMap ℚ _ (scFun a s) * (blockIdem N a * blockIdem N a) := by
                    simp only [mul_assoc]
              _ = algebraMap ℚ _ (scFun a r) * algebraMap ℚ _ (scFun a s) * blockIdem N a := by
                    rw [hidem a])
          map_zero' := hsc_unique a _ _ (by
            rw [← hdiag a 0, mul_zero, zero_mul, map_zero, zero_mul])
          map_add' := fun r s => hsc_unique a _ _ (by
            rw [← hdiag a (r + s), mul_add, add_mul, hdiag a r, hdiag a s, map_add, add_mul]) }
      diag := hdiag
      e_ne_zero := he_ne }

/-- Explicit nonzero step morphism `X1 → X2`. -/
def stepHomX1 : K3Mod repX1 →ₗ[K3Alg] K3Mod (repXk 2) :=
  mkK3Hom
    { toFun := fun u r => if r = 0 then 0 else u 0
      map_add' := fun u v => by ext r; fin_cases r <;> simp
      map_smul' := fun c u => by ext r; fin_cases r <;> simp }
    { toFun := fun u r => if r = 0 then 0 else u 0
      map_add' := fun u v => by ext r; fin_cases r <;> simp
      map_smul' := fun c u => by ext r; fin_cases r <;> simp }
    (fun i u => by fin_cases i <;> (ext r; fin_cases r <;> (simp [repX1, repXk]; try ring)))

/-- Explicit nonzero step morphism `Xk k → Xk (k + 1)` (`k ≥ 2`). -/
def stepHomXk (k : ℕ) : K3Mod (repXk k) →ₗ[K3Alg] K3Mod (repXk (k + 1)) :=
  mkK3Hom
    { toFun := fun u r => if r = 0 then 0 else u 0
      map_add' := fun u v => by ext r; fin_cases r <;> simp
      map_smul' := fun c u => by ext r; fin_cases r <;> simp }
    { toFun := fun u r => if r = 0 then 0 else u 0
      map_add' := fun u v => by ext r; fin_cases r <;> simp
      map_smul' := fun c u => by ext r; fin_cases r <;> simp }
    (fun i u => by
      fin_cases i
      · ext r; fin_cases r <;> simp [repXk]
      · ext r; fin_cases r <;> simp [repXk]
      · ext r; fin_cases r <;> simp [repXk])

/-- Transport a linear map along equalities of representations. -/
def castK3Hom {R₁ R₂ S₁ S₂ : K3Rep} (hR : R₁ = R₂) (hS : S₁ = S₂)
    (φ : K3Mod R₂ →ₗ[K3Alg] K3Mod S₂) : K3Mod R₁ →ₗ[K3Alg] K3Mod S₁ := by
  subst hR; subst hS; exact φ

/-- The explicit chain `X_1 → X_2 → ⋯ → X_N` inside `End_{K3Alg}(MN N)` for `N ≥ 2`. -/
noncomputable def mnChainData (N : ℕ) (hN : 2 ≤ N) :
    (mnTriangularData N).ChainData ⟨2, by omega⟩ ⟨N + 1, by omega⟩ := by
  let k₀ : Fin (N + 4) := ⟨2, by omega⟩
  let k₁ : Fin (N + 4) := ⟨N + 1, by omega⟩
  have hrep_next : ∀ (k : Fin (N + 4)) (_ : k₀ ≤ k) (hk₁ : k < k₁),
      summandRep N ⟨k.1 + 1, by have := Fin.lt_def.mp hk₁; dsimp [k₁] at this; omega⟩ = repXk k.1 :=
    fun k hk₀ hk₁ => by
      have hk_ge : 2 ≤ k.1 := Fin.le_def.mp hk₀
      have hk_lt : k.1 < N + 1 := Fin.lt_def.mp hk₁
      unfold summandRep; dsimp
      have h2 : k.1 + 1 ≠ 1 := by omega
      have h3 : k.1 + 1 ≠ 2 := by omega
      have h4 : k.1 + 1 < N + 2 := by omega
      rw [if_neg h2, if_neg h3, if_pos h4]
  let stepHom : ∀ (k : Fin (N + 4)) (_ : k₀ ≤ k) (hk₁ : k < k₁),
      K3Mod (summandRep N k) →ₗ[K3Alg]
        K3Mod (summandRep N ⟨k.1 + 1, by have := Fin.lt_def.mp hk₁; dsimp [k₁] at this; omega⟩) :=
    fun k hk₀ hk₁ =>
      if hk2 : k.1 = 2 then
        castK3Hom (by unfold summandRep; simp [hk2]) ((hrep_next k hk₀ hk₁).trans (by rw [hk2])) stepHomX1
      else
        castK3Hom
          (by
            have hk_ge : 2 ≤ k.1 := Fin.le_def.mp hk₀
            have hk_lt : k.1 < N + 1 := Fin.lt_def.mp hk₁
            unfold summandRep
            have h0 : k.1 ≠ 0 := by omega
            have h1 : k.1 ≠ 1 := by omega
            have hlt : k.1 < N + 2 := by omega
            simp only [h0, h1, hk2, hlt, ↓reduceIte])
          ((hrep_next k hk₀ hk₁).trans (by
            have hk_ge : 2 ≤ k.1 := Fin.le_def.mp hk₀
            congr 1; omega))
          (stepHomXk (k.1 - 1))
  refine
    { hle := Fin.le_def.mpr (by dsimp [k₀, k₁]; omega)
      arrow := fun k hk₀ hk₁ => blockEmbed N (stepHom k hk₀ hk₁)
      arrow_mem := fun k hk₀ hk₁ => by
        apply LinearMap.ext; intro m; funext c
        change Pi.single (M := fun d => K3Mod (summandRep N d)) ⟨k.1 + 1, by omega⟩
          (Pi.single (M := fun d => K3Mod (summandRep N d)) ⟨k.1 + 1, by omega⟩
            (stepHom k hk₀ hk₁ (Pi.single (M := fun d => K3Mod (summandRep N d)) k (m k) k))
            ⟨k.1 + 1, by omega⟩) c =
          Pi.single (M := fun d => K3Mod (summandRep N d)) ⟨k.1 + 1, by omega⟩
            (stepHom k hk₀ hk₁ (m k)) c
        simp
      arrow_ne_zero := fun k hk₀ hk₁ hzero => by
        have hstep0 : stepHom k hk₀ hk₁ = 0 := by
          apply LinearMap.ext; intro p
          have h := congrArg (fun f : Module.End K3Alg (MN N) =>
            f (blockIncl N k p) ⟨k.1 + 1, by omega⟩) hzero
          change Pi.single (M := fun d => K3Mod (summandRep N d)) ⟨k.1 + 1, by omega⟩
            (stepHom k hk₀ hk₁ (Pi.single (M := fun d => K3Mod (summandRep N d)) k p k))
            ⟨k.1 + 1, by omega⟩ = 0 at h
          rw [Pi.single_eq_same, Pi.single_eq_same] at h
          exact h
        have hcast_inj : ∀ {R₁ R₂ S₁ S₂ : K3Rep} (hR : R₁ = R₂) (hS : S₁ = S₂)
            (φ : K3Mod R₂ →ₗ[K3Alg] K3Mod S₂), castK3Hom hR hS φ = 0 → φ = 0 := by
          intro R₁ R₂ S₁ S₂ hR hS φ h; subst hR; subst hS; exact h
        dsimp only [stepHom] at hstep0
        by_cases hk2 : k.1 = 2
        · rw [dif_pos hk2] at hstep0
          have h1 := hcast_inj _ _ stepHomX1 hstep0
          have h10 : (1 : ℚ) = 0 :=
            congrArg (fun f : K3Mod repX1 →ₗ[K3Alg] K3Mod (repXk 2) => (f ⟨fun _ => 1, 0⟩).v0 1) h1
          exact one_ne_zero h10
        · rw [dif_neg hk2] at hstep0
          have h1 := hcast_inj _ _ (stepHomXk (k.1 - 1)) hstep0
          have h10 : (1 : ℚ) = 0 :=
            congrArg (fun f : K3Mod (repXk (k.1 - 1)) →ₗ[K3Alg] K3Mod (repXk (k.1 - 1 + 1)) =>
              (f ⟨![1, 0], 0⟩).v0 1) h1
          exact one_ne_zero h10
      next_span := fun k hk₀ hk₁ r => by
        have hk_ge : 2 ≤ k.1 := Fin.le_def.mp hk₀
        have hk_lt : k.1 < N + 1 := Fin.lt_def.mp hk₁
        let φ := blockExtract N ⟨k.1 + 1, by omega⟩ k r
        have hcast_span : ∀ {R₁ R₂ S₁ S₂ : K3Rep} (hR : R₁ = R₂) (hS : S₁ = S₂)
            (ψ : K3Mod R₂ →ₗ[K3Alg] K3Mod S₂)
            (hsp : ∀ f : K3Mod R₂ →ₗ[K3Alg] K3Mod S₂, ∃ c : ℚ, f = c • ψ)
            (f : K3Mod R₁ →ₗ[K3Alg] K3Mod S₁), ∃ c : ℚ, f = c • castK3Hom hR hS ψ := by
          intro R₁ R₂ S₁ S₂ hR hS ψ hsp f; subst hR; subst hS; exact hsp f
        have hspan : ∃ c : ℚ, φ = c • stepHom k hk₀ hk₁ := by
          dsimp only [stepHom]
          by_cases hk2 : k.1 = 2
          · rw [dif_pos hk2]
            refine hcast_span _ _ stepHomX1 (fun f => ?_) φ
            rcases (hom_X1_to_Xk 2 le_rfl f).1 rfl with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            apply LinearMap.ext; intro p; rw [hc p]
            apply K3Mod.ext
            · ext j; fin_cases j
              · change (0 : ℚ) = c * 0; ring
              · change c * p.v0 0 = c * p.v0 0; rfl
            · ext j; fin_cases j
              · change (0 : ℚ) = c * 0; ring
              · change c * p.v1 0 = c * p.v1 0; rfl
          · rw [dif_neg hk2]
            refine hcast_span _ _ (stepHomXk (k.1 - 1)) (fun f => ?_) φ
            rcases (hom_Xk_to_Xk (k.1 - 1) (k.1 - 1 + 1) f).2.1 rfl with ⟨c, hc⟩
            refine ⟨c, ?_⟩
            apply LinearMap.ext; intro p; rw [hc p]
            apply K3Mod.ext
            · ext j; fin_cases j
              · change (0 : ℚ) = c * 0; ring
              · change c * p.v0 0 = c * p.v0 0; rfl
            · ext j; fin_cases j
              · change (0 : ℚ) = c * 0; ring
              · change c * p.v1 0 = c * p.v1 0; rfl
        rcases hspan with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        change blockIdem N ⟨k.1 + 1, by omega⟩ * r * blockIdem N k = _
        rw [blockIdem_mul_mul_eq]
        change blockEmbed N φ = _
        rw [hc]
        apply LinearMap.ext; intro m; funext d
        by_cases hd : d = ⟨k.1 + 1, by omega⟩
        · rw [hd]
          change Pi.single (M := fun a => K3Mod (summandRep N a)) ⟨k.1 + 1, by omega⟩
              (c • stepHom k hk₀ hk₁ (m k)) ⟨k.1 + 1, by omega⟩ =
            c • Pi.single (M := fun a => K3Mod (summandRep N a)) ⟨k.1 + 1, by omega⟩
              (stepHom k hk₀ hk₁ (m k)) ⟨k.1 + 1, by omega⟩
          simp
        · change Pi.single (M := fun a => K3Mod (summandRep N a)) ⟨k.1 + 1, by omega⟩
              (c • stepHom k hk₀ hk₁ (m k)) d =
            c • Pi.single (M := fun a => K3Mod (summandRep N a)) ⟨k.1 + 1, by omega⟩
              (stepHom k hk₀ hk₁ (m k)) d
          simp [Pi.single_eq_of_ne hd]
      skip_zero := fun k hk₀ hk₁ a hgt ha1 r => by
        have hk_ge : 2 ≤ k.1 := Fin.le_def.mp hk₀
        have hk_lt : k.1 < N + 1 := Fin.lt_def.mp hk₁
        have ha_le : a.1 ≤ N + 1 := Fin.le_def.mp ha1
        change blockIdem N a * r * blockIdem N k = 0
        rw [blockIdem_mul_mul_eq]
        have hA : summandRep N a = repXk (a.1 - 1) := by
          unfold summandRep
          have ha0 : a.1 ≠ 0 := by omega
          have ha1' : a.1 ≠ 1 := by omega
          have ha2 : a.1 ≠ 2 := by omega
          have haX : a.1 < N + 2 := by omega
          simp only [ha0, ha1', ha2, haX, ↓reduceIte]
        have hzero : blockExtract N a k r = 0 := by
          by_cases hk2 : k.1 = 2
          · have hK : summandRep N k = repX1 := by unfold summandRep; simp [hk2]
            exact hom_zero_of_eq hK hA (fun ψ => (hom_X1_to_Xk (a.1 - 1) (by omega) ψ).2 (by omega))
              (blockExtract N a k r)
          · have hK : summandRep N k = repXk (k.1 - 1) := by
              unfold summandRep
              have hk0 : k.1 ≠ 0 := by omega
              have hk1' : k.1 ≠ 1 := by omega
              have hkX : k.1 < N + 2 := by omega
              simp only [hk0, hk1', hk2, hkX, ↓reduceIte]
            exact hom_zero_of_eq hK hA
              (fun ψ => (hom_Xk_to_Xk (k.1 - 1) (a.1 - 1) ψ).2.2 (by omega) (by omega))
              (blockExtract N a k r)
        rw [hzero]
        apply LinearMap.ext; intro m; funext d
        change Pi.single (M := fun b => K3Mod (summandRep N b)) a 0 d = 0
        simp }

end MO355793

end MO355793Kronecker3

/-!
# Disproof of MathOverflow 355793

Shows that for the 5-dimensional 3-Kronecker `ℚ`-algebra `K3Alg`, the supremum of finite global
dimensions of `End_{K3Alg}(M)` over finitely generated generator-cogenerators `M` is infinite.
-/

open CategoryTheory OMA.S_mo_355793 MO355793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355793.main) := by
  intro hmain
  rcases (hmain ℚ K3Alg).1 with ⟨B, hB⟩
  let N : ℕ := B + 2
  have hN : 2 ≤ N := by dsimp [N]; omega
  let M : ModuleCat.{0} K3Alg := ModuleCat.of K3Alg (MN N)
  have hfin : Module.Finite K3Alg M := mn_finite N
  have hgen : IsGenerator K3Alg M := mn_isGenerator N
  have hcog : IsCogenerator K3Alg M := mn_isCogenerator N hN
  let D := mnTriangularData N
  have hgldim_fin : ∃ d : ℕ, GlDimLE (Module.End K3Alg M) d :=
    ⟨N + 4 - 1, D.triangular_glDimLE (by omega)⟩
  have hbound : GlDimLE (Module.End K3Alg M) B := hB M hfin hgen hcog hgldim_fin
  have hnot := D.ext_chain_not_subsingleton (mnChainData N hN)
  have hdiff : (⟨N + 1, by omega⟩ : Fin (N + 4)).1 - (⟨2, by omega⟩ : Fin (N + 4)).1 = B + 1 := by
    dsimp [N]; omega
  rw [hdiff] at hnot
  exact hnot (hbound _ _)
