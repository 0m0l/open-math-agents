import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.DFinsupp.Module
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dual Dupont Theorem for Simplicial Chain Complexes (MO 233594)

Given a simplicial chain complex `C` over a commutative ring `R` (modeling the chains `C_•(M_•; R)`
of a simplicial manifold `M_•`), we construct:
1. The fat (unnormalized) total complex `Tot2Fat C` and normalized total complex `Tot2Norm C`,
2. The fat coend `Tot1Fat C = ∫^{[q] ∈ Δ_inj} C_•(M_q) ⊗_R C_•(Δ^q)` and full coend
   `Tot1Norm C = ∫^{[q] ∈ Δ} C_•(M_q) ⊗_R C_•(Δ^q)` against the cosimplicial normalized chain
   complex `C_•(Δ^•; R)` of standard simplices,
3. The degenerate subcomplex `DegenComplex C ⊆ Tot2Fat C`.

`main` establishes:
- Exact chain isomorphisms `Tot2Fat C ≅ Tot1Fat C` and `Tot2Norm C ≅ Tot1Norm C`,
- Acyclicity of `DegenComplex C` in every degree,
- That the canonical quotient `Tot2Fat C ↠ Tot2Norm C` is a quasi-isomorphism, yielding the
  four-way homology isomorphism
  `H_n(Tot1Fat C) ≅ H_n(Tot2Fat C) ≅ H_n(Tot2Norm C) ≅ H_n(Tot1Norm C)`,
- Concrete non-degenerate realization on the simplicial circle `S¹_• = Δ¹ / ∂Δ¹` over `ℚ`:
  `H_0(Tot1Norm S¹) ≅ ℚ`, `H_1(Tot1Norm S¹) ≅ ℚ`, `H_{n+2}(Tot1Norm S¹) = 0`, and
  `DegenComplex S¹` is nontrivial in degree 1 yet acyclic.
-/

namespace OMA.S_mo_233594

universe u

open scoped BigOperators

/-! ### 1. Elementary coface and codegeneracy maps in the simplex category Δ -/

/-- The `i`-th elementary coface map `δ^i : [q] → [q + 1]` skipping `i`. -/
def coface (q : ℕ) (i : Fin (q + 2)) : Fin (q + 1) →o Fin (q + 2) where
  toFun := i.succAbove
  monotone' := i.strictMono_succAbove.monotone

/-- The `i`-th elementary codegeneracy map `σ^i : [q + 1] → [q]` collapsing `i` and `i + 1`. -/
def codegen (q : ℕ) (i : Fin (q + 1)) : Fin (q + 2) →o Fin (q + 1) where
  toFun k :=
    if h : k.val ≤ i.val then
      ⟨k.val, Nat.lt_of_le_of_lt h i.isLt⟩
    else
      ⟨k.val - 1, by omega⟩
  monotone' a b hab := by
    show (if h : a.val ≤ i.val then (⟨a.val, Nat.lt_of_le_of_lt h i.isLt⟩ : Fin (q + 1))
          else ⟨a.val - 1, by omega⟩).val ≤
         (if h : b.val ≤ i.val then (⟨b.val, Nat.lt_of_le_of_lt h i.isLt⟩ : Fin (q + 1))
          else ⟨b.val - 1, by omega⟩).val
    by_cases ha : a.val ≤ i.val <;> by_cases hb : b.val ≤ i.val
    · simp only [ha, hb, ↓reduceDIte]; exact hab
    · simp only [ha, hb, ↓reduceDIte]; omega
    · exfalso; exact ha (Nat.le_trans hab hb)
    · simp only [ha, hb, ↓reduceDIte]; omega

/-! ### 2. Non-negatively graded chain complexes and homology -/

/-- A homologically graded chain complex of `R`-modules indexed by `ℕ`. -/
structure ChainComplex (R : Type u) [CommRing R] where
  obj : ℕ → Type u
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  [module : ∀ n, Module R (obj n)]
  d : ∀ n, obj (n + 1) →ₗ[R] obj n
  d_comp_d : ∀ n, (d n).comp (d (n + 1)) = 0

instance {R : Type u} [CommRing R] (X : ChainComplex R) (n : ℕ) : AddCommGroup (X.obj n) :=
  X.addCommGroup n

instance {R : Type u} [CommRing R] (X : ChainComplex R) (n : ℕ) : Module R (X.obj n) :=
  X.module n

/-- The submodule of `n`-cycles in a chain complex `X`. -/
def ChainComplex.cycles {R : Type u} [CommRing R] (X : ChainComplex R) :
    ∀ n, Submodule R (X.obj n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (X.d n)

/-- The submodule of `n`-boundaries inside `X.cycles n`. -/
def ChainComplex.boundaries {R : Type u} [CommRing R] (X : ChainComplex R) (n : ℕ) :
    Submodule R (X.cycles n) :=
  (LinearMap.range (X.d n)).comap (X.cycles n).subtype

/-- The `n`-th homology module `H_n(X) = Z_n(X) / B_n(X)`. -/
def Homology {R : Type u} [CommRing R] (X : ChainComplex R) (n : ℕ) : Type u :=
  X.cycles n ⧸ X.boundaries n

instance {R : Type u} [CommRing R] (X : ChainComplex R) (n : ℕ) :
    AddCommGroup (Homology X n) :=
  Submodule.Quotient.addCommGroup _

instance {R : Type u} [CommRing R] (X : ChainComplex R) (n : ℕ) :
    Module R (Homology X n) :=
  Submodule.Quotient.module _

/-- A chain map between two chain complexes over `R`. -/
structure ChainMap {R : Type u} [CommRing R] (X Y : ChainComplex R) where
  f : ∀ n, X.obj n →ₗ[R] Y.obj n
  comm : ∀ n, (Y.d n).comp (f (n + 1)) = (f n).comp (X.d n)

/-- A chain isomorphism between two chain complexes over `R`. -/
structure ChainIso {R : Type u} [CommRing R] (X Y : ChainComplex R) where
  toFun : ChainMap X Y
  invFun : ChainMap Y X
  left_inv : ∀ n x, invFun.f n (toFun.f n x) = x
  right_inv : ∀ n y, toFun.f n (invFun.f n y) = y

/-- The induced map on `n`-th homology `H_n(X) → H_n(Y)`. -/
def ChainMap.homologyMap {R : Type u} [CommRing R] {X Y : ChainComplex R}
    (φ : ChainMap X Y) (n : ℕ) : Homology X n →ₗ[R] Homology Y n :=
  Submodule.mapQ (X.boundaries n) (Y.boundaries n)
    ((φ.f n).restrict fun x hx => by
      cases n with
      | zero => trivial
      | succ m =>
          change Y.d m (φ.f (m + 1) x) = 0
          have h := LinearMap.congr_fun (φ.comm m) x
          change Y.d m (φ.f (m + 1) x) = φ.f m (X.d m x) at h
          rw [h, hx, map_zero])
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      change ∃ z, Y.d n z = φ.f n x
      refine ⟨φ.f (n + 1) y, ?_⟩
      have h := LinearMap.congr_fun (φ.comm n) y
      change Y.d n (φ.f (n + 1) y) = φ.f n (X.d n y) at h
      rw [h, hy]
      rfl)

/-! ### 3. Simplicial chain complexes -/

/-- A simplicial chain complex `C_{•, •} : Δᵒᵖ → Ch_{≥0}(R)`. -/
structure SimplicialChainComplex (R : Type u) [CommRing R] where
  obj : ℕ → ℕ → Type u
  [addCommGroup : ∀ p q, AddCommGroup (obj p q)]
  [module : ∀ p q, Module R (obj p q)]
  dv : ∀ p q, obj (p + 1) q →ₗ[R] obj p q
  dv_comp_dv : ∀ p q, (dv p q).comp (dv (p + 1) q) = 0
  map : ∀ p {m n}, (Fin (m + 1) →o Fin (n + 1)) → (obj p n →ₗ[R] obj p m)
  map_id : ∀ p n, map p (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = LinearMap.id
  map_comp : ∀ p {l m n} (g : Fin (m + 1) →o Fin (n + 1)) (f : Fin (l + 1) →o Fin (m + 1)),
    map p (g.comp f) = (map p f).comp (map p g)
  dv_map : ∀ p {m n} (f : Fin (m + 1) →o Fin (n + 1)),
    (dv p m).comp (map (p + 1) f) = (map p f).comp (dv p n)

instance {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (p q : ℕ) :
    AddCommGroup (C.obj p q) :=
  C.addCommGroup p q

instance {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (p q : ℕ) :
    Module R (C.obj p q) :=
  C.module p q

/-- The `i`-th face map `∂_i : C_{p, q + 1} → C_{p, q}`. -/
def SimplicialChainComplex.face {R : Type u} [CommRing R] (C : SimplicialChainComplex R)
    (p q : ℕ) (i : Fin (q + 2)) : C.obj p (q + 1) →ₗ[R] C.obj p q :=
  C.map p (coface q i)

/-- The `i`-th degeneracy map `s_i : C_{p, q} → C_{p, q + 1}`. -/
def SimplicialChainComplex.degen {R : Type u} [CommRing R] (C : SimplicialChainComplex R)
    (p q : ℕ) (i : Fin (q + 1)) : C.obj p q →ₗ[R] C.obj p (q + 1) :=
  C.map p (codegen q i)

/-- The alternating horizontal boundary `∂_h = ∑_{i=0}^{q+1} (-1)^i ∂_i : C_{p, q + 1} → C_{p, q}`. -/
def SimplicialChainComplex.dh {R : Type u} [CommRing R] (C : SimplicialChainComplex R)
    (p q : ℕ) : C.obj p (q + 1) →ₗ[R] C.obj p q :=
  ∑ i : Fin (q + 2), ((-1 : R) ^ i.val) • C.face p q i

/-- Transport `C.obj p q₁` to `C.obj p q₂` along `h : q₁ = q₂`. -/
def SimplicialChainComplex.objCast {R : Type u} [CommRing R] (C : SimplicialChainComplex R)
    (p : ℕ) {q₁ q₂ : ℕ} (h : q₁ = q₂) : C.obj p q₁ ≃ₗ[R] C.obj p q₂ :=
  h ▸ LinearEquiv.refl R (C.obj p q₁)

/-! ### 4. Fat and Normalized Total Complexes (`Tot2Fat` and `Tot2Norm`) -/

/-- The degree-`n` module of the fat total complex `Tot2Fat(C)_n = ∏_{p + q = n} C_{p, q}`. -/
abbrev Tot2Obj {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) : Type u :=
  ∀ p : Fin (n + 1), C.obj p.val (n - p.val)

/-- The total differential `D(x)_p = d_v(x_{p+1}) + (-1)^p ∂_h(x_p)` on `Tot2Fat(C)`. -/
def tot2Diff {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) :
    Tot2Obj C (n + 1) →ₗ[R] Tot2Obj C n where
  toFun x p :=
    C.dv p.val (n - p.val) (C.objCast (p.val + 1) (Nat.succ_sub_succ n p.val) (x p.succ)) +
      ((-1 : R) ^ p.val) •
        C.dh p.val (n - p.val) (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt)) (x p.castSucc))
  map_add' x y := by
    funext p
    simp only [Pi.add_apply, map_add, smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    funext p
    simp only [Pi.smul_apply, map_smul, smul_add, RingHom.id_apply]
    rw [smul_comm]

/-- The fat (unnormalized) total complex `Tot2Fat(C)`. -/
def Tot2Fat {R : Type u} [CommRing R] (C : SimplicialChainComplex R) : ChainComplex R where
  obj := Tot2Obj C
  d := tot2Diff C
  d_comp_d n := by
    have hcoface_val : ∀ (q : ℕ) (i : Fin (q + 2)) (k : Fin (q + 1)),
        (coface q i k).val = if k.val < i.val then k.val else k.val + 1 := by
      intro q i k
      change (i.succAbove k).val = _
      unfold Fin.succAbove
      by_cases h : k.val < i.val
      · have hlt : k.castSucc < i := Fin.lt_def.mpr (by simpa using h)
        simp [hlt, h]
      · have hnlt : ¬ k.castSucc < i := fun hc => h (by simpa [Fin.lt_def] using hc)
        simp [hnlt, h]
    have hcoface_lt : ∀ {q : ℕ} {i : Fin (q + 2)} {j : Fin (q + 3)} (hij : i.val < j.val),
        (coface (q + 1) j).comp (coface q i) =
          (coface (q + 1) i.castSucc).comp (coface q (j.pred (by intro h; simp [h] at hij))) := by
      intro q i j hij
      ext k
      change (coface (q + 1) j (coface q i k)).val =
        (coface (q + 1) i.castSucc (coface q (j.pred (by intro h; simp [h] at hij)) k)).val
      simp only [hcoface_val, Fin.val_castSucc, Fin.val_pred]
      split_ifs <;> omega
    have hdh_comp_dh : ∀ p q, (C.dh p q).comp (C.dh p (q + 1)) = 0 := by
      intro p q
      ext x
      simp only [SimplicialChainComplex.dh, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul, LinearMap.zero_apply]
      have hpush :
          ∑ j : Fin (q + 3), (-1 : R) ^ j.val •
            ∑ i : Fin (q + 2), (-1 : R) ^ i.val • C.face p q i (C.face p (q + 1) j x) =
          ∑ i : Fin (q + 2), ∑ j : Fin (q + 3),
            (-1 : R) ^ (i.val + j.val) • C.face p q i (C.face p (q + 1) j x) := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, ← pow_add]
      rw [hpush]
      have hsplit :
          ∑ i : Fin (q + 2), ∑ j : Fin (q + 3),
            (-1 : R) ^ (i.val + j.val) • C.face p q i (C.face p (q + 1) j x) =
          (∑ i : Fin (q + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 3) => i.val < j.val),
            (-1 : R) ^ (i.val + j.val) • C.face p q i (C.face p (q + 1) j x)) +
          (∑ i : Fin (q + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 3) => ¬ i.val < j.val),
            (-1 : R) ^ (i.val + j.val) • C.face p q i (C.face p (q + 1) j x)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (q + 3) => i.val < j.val)]
      rw [hsplit, Finset.sum_sigma', Finset.sum_sigma']
      refine add_eq_zero_iff_eq_neg.mpr ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun s hs =>
          ⟨s.2.pred (by
            have hlt := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
            intro h; simp [h] at hlt),
           s.1.castSucc⟩)
        (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ h => ?_) (fun t ht => ?_) (fun s hs => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
          Fin.val_pred, Fin.val_castSucc] at hs ⊢
        omega
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs₁ hs₂
        have h1 := congrArg Sigma.fst h
        have h2 := congrArg Sigma.snd h
        simp only [Fin.ext_iff, Fin.val_pred, Fin.val_castSucc] at h1 h2
        refine Sigma.ext (Fin.ext h2) (heq_of_eq (Fin.ext (by omega)))
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ht
        have hle : t.2.val ≤ t.1.val := Nat.le_of_not_lt ht
        have hlt : t.2.val < q + 2 := Nat.lt_of_le_of_lt hle t.1.isLt
        refine ⟨⟨⟨t.2.val, hlt⟩, t.1.succ⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.val_succ]
          omega
        · refine Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext (by simp)))
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
        have hface : C.face p q s.1 (C.face p (q + 1) s.2 x) =
            C.face p q (s.2.pred (by intro h; simp [h] at hs)) (C.face p (q + 1) s.1.castSucc x) := by
          simp only [SimplicialChainComplex.face]
          have h1 := LinearMap.congr_fun (C.map_comp p (coface (q + 1) s.2) (coface q s.1)) x
          have h2 := LinearMap.congr_fun (C.map_comp p (coface (q + 1) s.1.castSucc)
            (coface q (s.2.pred (by intro h; simp [h] at hs)))) x
          simp only [LinearMap.comp_apply] at h1 h2
          rw [← h1, ← h2, hcoface_lt hs]
        rw [hface]
        have hval : s.1.val + s.2.val =
            (s.2.pred (by intro h; simp [h] at hs)).val + s.1.castSucc.val + 1 := by
          simp only [Fin.val_pred, Fin.val_castSucc]; omega
        rw [hval, pow_succ, mul_neg_one, neg_smul]
    have hdv_dh : ∀ p q, (C.dv p q).comp (C.dh (p + 1) q) = (C.dh p q).comp (C.dv p (q + 1)) := by
      intro p q
      ext x
      simp only [SimplicialChainComplex.dh, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact LinearMap.congr_fun (C.dv_map p (coface q i)) x
    have hcast_trans : ∀ (p : ℕ) {q₁ q₂ q₃ : ℕ} (h₁ : q₁ = q₂) (h₂ : q₂ = q₃) (x : C.obj p q₁),
        C.objCast p h₂ (C.objCast p h₁ x) = C.objCast p (h₁.trans h₂) x := by
      intro p q₁ q₂ q₃ h₁ h₂ x; subst h₁; subst h₂; rfl
    have hdv_cast : ∀ (p : ℕ) {q₁ q₂ : ℕ} (h : q₁ = q₂) (x : C.obj (p + 1) q₁),
        C.dv p q₂ (C.objCast (p + 1) h x) = C.objCast p h (C.dv p q₁ x) := by
      intro p q₁ q₂ h x; subst h; rfl
    have hdh_cast : ∀ (p : ℕ) {q₁ q₂ : ℕ} (h : q₁ = q₂) (x : C.obj p (q₁ + 1)),
        C.dh p q₂ (C.objCast p (congrArg (· + 1) h) x) = C.objCast p h (C.dh p q₁ x) := by
      intro p q₁ q₂ h x; subst h; rfl
    refine LinearMap.ext fun x => funext fun p => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, tot2Diff,
      LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul]
    have h1 : C.dv p.val (n - p.val) (C.objCast (p.val + 1) (Nat.succ_sub_succ n p.val)
        (C.dv (p.val + 1) (n + 1 - (p.val + 1))
          (C.objCast (p.val + 2) (Nat.succ_sub_succ (n + 1) (p.val + 1)) (x p.succ.succ)))) = 0 := by
      rw [← hdv_cast (p.val + 1) (Nat.succ_sub_succ n p.val)]
      have h := LinearMap.congr_fun (C.dv_comp_dv p.val (n - p.val))
        (C.objCast (p.val + 2) (Nat.succ_sub_succ n p.val)
          (C.objCast (p.val + 2) (Nat.succ_sub_succ (n + 1) (p.val + 1)) (x p.succ.succ)))
      simpa using h
    have h2 : C.dh p.val (n - p.val) (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
        (C.dh p.val (n + 1 - p.val)
          (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.castSucc.isLt)) (x p.castSucc.castSucc)))) = 0 := by
      have hcast : C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
          (C.dh p.val (n + 1 - p.val)
            (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.castSucc.isLt)) (x p.castSucc.castSucc))) =
          C.dh p.val (n - p.val + 1)
            (C.objCast p.val (by simp only [Fin.val_castSucc]; omega) (x p.castSucc.castSucc)) := by
        rw [← hdh_cast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt)), hcast_trans]
      rw [hcast]
      have h := LinearMap.congr_fun (hdh_comp_dh p.val (n - p.val))
        (C.objCast p.val (by simp only [Fin.val_castSucc]; omega) (x p.castSucc.castSucc))
      simpa using h
    have h3 :
        C.dv p.val (n - p.val) (C.objCast (p.val + 1) (Nat.succ_sub_succ n p.val)
          ((-1 : R) ^ p.succ.val • C.dh p.succ.val (n + 1 - p.succ.val)
            (C.objCast p.succ.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.succ.isLt)) (x p.succ.castSucc)))) +
        (-1 : R) ^ p.val • C.dh p.val (n - p.val) (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
          (C.dv p.val (n + 1 - p.val)
            (C.objCast (p.val + 1) (Nat.succ_sub_succ (n + 1) p.val) (x p.castSucc.succ)))) = 0 := by
      have hcomm :
          C.dv p.val (n - p.val) (C.objCast (p.val + 1) (Nat.succ_sub_succ n p.val)
            (C.dh (p.val + 1) (n + 1 - (p.val + 1))
              (C.objCast (p.val + 1) (Nat.sub_add_comm (Nat.le_of_lt_succ p.succ.isLt)) (x p.succ.castSucc)))) =
          C.dh p.val (n - p.val) (C.objCast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))
            (C.dv p.val (n + 1 - p.val)
              (C.objCast (p.val + 1) (Nat.succ_sub_succ (n + 1) p.val) (x p.castSucc.succ)))) := by
        rw [← hdh_cast (p.val + 1) (Nat.succ_sub_succ n p.val), hcast_trans]
        rw [← hdv_cast p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt)), hcast_trans]
        have hx : p.succ.castSucc = p.castSucc.succ := by ext; simp
        have harg : C.objCast (p.val + 1)
            ((Nat.sub_add_comm (Nat.le_of_lt_succ p.succ.isLt)).trans
              (congrArg (· + 1) (Nat.succ_sub_succ n p.val))) (x p.succ.castSucc) =
            C.objCast (p.val + 1)
            ((Nat.succ_sub_succ (n + 1) p.val).trans
              (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt))) (x p.castSucc.succ) := by
          cases hx; rfl
        rw [harg]
        exact LinearMap.congr_fun (hdv_dh p.val (n - p.val)) _
      simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_neg, map_smul]
      rw [hcomm, neg_add_cancel]
    simp only [Fin.val_succ, Fin.val_castSucc] at h3 ⊢
    rw [h1, zero_add, smul_add, h2, smul_zero, smul_zero, add_zero]
    simpa [map_smul] using h3

/-- The degenerate submodule of `C_{p, q}` generated by the images of all degeneracies `s_i`. -/
def degenComponent {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (p : ℕ) :
    ∀ q, Submodule R (C.obj p q)
  | 0 => ⊥
  | q + 1 => ⨆ i : Fin (q + 1), LinearMap.range (C.degen p q i)

/-- The degenerate submodule `D(C)_n ⊆ Tot2Fat(C)_n`. -/
def DegenSubmodule {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) :
    Submodule R (Tot2Obj C n) where
  carrier := { x | ∀ p : Fin (n + 1), x p ∈ degenComponent C p.val (n - p.val) }
  add_mem' hx hy p := Submodule.add_mem _ (hx p) (hy p)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' r _ hx p := Submodule.smul_mem _ r (hx p)

/-- Restriction of `tot2Diff` to the degenerate subcomplex `D(C)`. -/
def degenDiff {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) :
    DegenSubmodule C (n + 1) →ₗ[R] DegenSubmodule C n :=
  (tot2Diff C n).restrict fun x hx => by
    have hcoface_val : ∀ (q : ℕ) (i : Fin (q + 2)) (k : Fin (q + 1)),
        (coface q i k).val = if k.val < i.val then k.val else k.val + 1 := by
      intro q i k
      change (i.succAbove k).val = _
      unfold Fin.succAbove
      by_cases h : k.val < i.val
      · have hlt : k.castSucc < i := Fin.lt_def.mpr (by simpa using h)
        simp [hlt, h]
      · have hnlt : ¬ k.castSucc < i := fun hc => h (by simpa [Fin.lt_def] using hc)
        simp [hnlt, h]
    have hcodegen_val : ∀ (q : ℕ) (i : Fin (q + 1)) (k : Fin (q + 2)),
        (codegen q i k).val = if k.val ≤ i.val then k.val else k.val - 1 := by
      intro q i k
      change (if h : k.val ≤ i.val then (⟨k.val, _⟩ : Fin (q + 1)) else ⟨k.val - 1, _⟩).val = _
      split_ifs <;> rfl
    have hcg_cf_lt : ∀ {q : ℕ} {i : Fin (q + 3)} {j : Fin (q + 2)} (_ : i.val < j.val),
        (codegen (q + 1) j).comp (coface (q + 1) i) =
          (coface q ⟨i.val, by omega⟩).comp (codegen q ⟨j.val - 1, by omega⟩) := by
      intro q i j hij
      ext k
      change (codegen (q + 1) j (coface (q + 1) i k)).val =
        (coface q ⟨i.val, by omega⟩ (codegen q ⟨j.val - 1, by omega⟩ k)).val
      simp only [hcodegen_val, hcoface_val]
      split_ifs <;> omega
    have hcg_cf_left : ∀ {q : ℕ} (j : Fin (q + 1)),
        (codegen q j).comp (coface q j.castSucc) = OrderHom.id := by
      intro q j
      ext k
      change (codegen q j (coface q j.castSucc k)).val = k.val
      simp only [hcodegen_val, hcoface_val, Fin.val_castSucc]
      split_ifs <;> omega
    have hcg_cf_right : ∀ {q : ℕ} (j : Fin (q + 1)),
        (codegen q j).comp (coface q j.succ) = OrderHom.id := by
      intro q j
      ext k
      change (codegen q j (coface q j.succ k)).val = k.val
      simp only [hcodegen_val, hcoface_val, Fin.val_succ]
      split_ifs <;> omega
    have hcg_cf_gt : ∀ {q : ℕ} {i : Fin (q + 3)} {j : Fin (q + 2)} (_ : j.val + 1 < i.val),
        (codegen (q + 1) j).comp (coface (q + 1) i) =
          (coface q ⟨i.val - 1, by omega⟩).comp (codegen q ⟨j.val, by omega⟩) := by
      intro q i j hij
      ext k
      change (codegen (q + 1) j (coface (q + 1) i k)).val =
        (coface q ⟨i.val - 1, by omega⟩ (codegen q ⟨j.val, by omega⟩ k)).val
      simp only [hcodegen_val, hcoface_val]
      split_ifs <;> omega
    have hcast_degen : ∀ (p : ℕ) {q₁ q₂ : ℕ} (h : q₁ = q₂) {z : C.obj p q₁},
        z ∈ degenComponent C p q₁ → C.objCast p h z ∈ degenComponent C p q₂ := by
      intro p q₁ q₂ h z hz; subst h; exact hz
    intro p
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · have hle : degenComponent C (p.val + 1) (n - p.val) ≤
          (degenComponent C p.val (n - p.val)).comap (C.dv p.val (n - p.val)) := by
        cases hq : n - p.val with
        | zero => exact bot_le
        | succ q' =>
            refine iSup_le fun i => ?_
            rintro _ ⟨y, rfl⟩
            change C.dv p.val (q' + 1) (C.degen (p.val + 1) q' i y) ∈ degenComponent C p.val (q' + 1)
            have h := LinearMap.congr_fun (C.dv_map p.val (codegen q' i)) y
            change C.dv p.val (q' + 1) (C.degen (p.val + 1) q' i y) =
              C.degen p.val q' i (C.dv p.val q' y) at h
            rw [h]
            exact Submodule.mem_iSup_of_mem i ⟨C.dv p.val q' y, rfl⟩
      exact hle (hcast_degen (p.val + 1) (Nat.succ_sub_succ n p.val) (hx p.succ))
    · have hle : degenComponent C p.val (n - p.val + 1) ≤
          (degenComponent C p.val (n - p.val)).comap (C.dh p.val (n - p.val)) := by
        refine iSup_le fun j => ?_
        rintro _ ⟨y, rfl⟩
        change C.dh p.val (n - p.val) (C.degen p.val (n - p.val) j y) ∈
          degenComponent C p.val (n - p.val)
        generalize hq : n - p.val = q at j y ⊢
        cases q with
        | zero =>
            have hj : j = 0 := Fin.ext (by omega)
            subst hj
            simp only [SimplicialChainComplex.dh, LinearMap.sum_apply, LinearMap.smul_apply,
              SimplicialChainComplex.face, SimplicialChainComplex.degen]
            rw [Fin.sum_univ_two]
            simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
            have h0 := LinearMap.congr_fun
              (C.map_comp p.val (codegen 0 0) (coface 0 (0 : Fin 1).castSucc)) y
            have h1 := LinearMap.congr_fun
              (C.map_comp p.val (codegen 0 0) (coface 0 (0 : Fin 1).succ)) y
            rw [hcg_cf_left, C.map_id] at h0
            rw [hcg_cf_right, C.map_id] at h1
            simp only [LinearMap.comp_apply, LinearMap.id_apply] at h0 h1
            have hc0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
            have hc1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
            rw [hc0, hc1, ← h0, ← h1, add_neg_cancel]
            exact Submodule.zero_mem _
        | succ q' =>
            simp only [SimplicialChainComplex.dh, LinearMap.sum_apply, LinearMap.smul_apply]
            have hpair :
                ((-1 : R) ^ j.castSucc.val •
                  C.face p.val (q' + 1) j.castSucc (C.degen p.val (q' + 1) j y)) +
                ((-1 : R) ^ j.succ.val •
                  C.face p.val (q' + 1) j.succ (C.degen p.val (q' + 1) j y)) = 0 := by
              simp only [SimplicialChainComplex.face, SimplicialChainComplex.degen, Fin.val_castSucc,
                Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
              have h0 := LinearMap.congr_fun
                (C.map_comp p.val (codegen (q' + 1) j) (coface (q' + 1) j.castSucc)) y
              have h1 := LinearMap.congr_fun
                (C.map_comp p.val (codegen (q' + 1) j) (coface (q' + 1) j.succ)) y
              rw [hcg_cf_left, C.map_id] at h0
              rw [hcg_cf_right, C.map_id] at h1
              simp only [LinearMap.comp_apply, LinearMap.id_apply] at h0 h1
              rw [← h0, ← h1, add_neg_cancel]
            have hne : j.castSucc ≠ j.succ := by
              intro h; have := congrArg Fin.val h; simp at this
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
            rw [← add_assoc, hpair, zero_add]
            refine Submodule.sum_mem _ fun i hi => ?_
            have hi1 : i ≠ j.succ := (Finset.mem_erase.mp hi).1
            have hi2 : i ≠ j.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            refine Submodule.smul_mem _ _ ?_
            have hval1 : i.val ≠ j.val := fun h => hi2 (Fin.ext h)
            have hval2 : i.val ≠ j.val + 1 := fun h => hi1 (Fin.ext h)
            by_cases hlt : i.val < j.val
            · have hcomp := LinearMap.congr_fun
                (C.map_comp p.val (codegen (q' + 1) j) (coface (q' + 1) i)) y
              rw [hcg_cf_lt hlt, C.map_comp] at hcomp
              simp only [LinearMap.comp_apply] at hcomp
              change C.map p.val (coface (q' + 1) i) (C.map p.val (codegen (q' + 1) j) y) ∈
                degenComponent C p.val (q' + 1)
              rw [← hcomp]
              exact Submodule.mem_iSup_of_mem ⟨j.val - 1, by omega⟩ ⟨_, rfl⟩
            · have hgt : j.val + 1 < i.val := by omega
              have hcomp := LinearMap.congr_fun
                (C.map_comp p.val (codegen (q' + 1) j) (coface (q' + 1) i)) y
              rw [hcg_cf_gt hgt, C.map_comp] at hcomp
              simp only [LinearMap.comp_apply] at hcomp
              change C.map p.val (coface (q' + 1) i) (C.map p.val (codegen (q' + 1) j) y) ∈
                degenComponent C p.val (q' + 1)
              rw [← hcomp]
              exact Submodule.mem_iSup_of_mem ⟨j.val, by omega⟩ ⟨_, rfl⟩
      exact hle (hcast_degen p.val (Nat.sub_add_comm (Nat.le_of_lt_succ p.isLt)) (hx p.castSucc))

/-- The degenerate subcomplex `D(C) ⊆ Tot2Fat(C)`. -/
def DegenComplex {R : Type u} [CommRing R] (C : SimplicialChainComplex R) : ChainComplex R where
  obj n := DegenSubmodule C n
  d n := degenDiff C n
  d_comp_d n := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change tot2Diff C n (tot2Diff C (n + 1) x.1) = 0
    have h := LinearMap.congr_fun ((Tot2Fat C).d_comp_d n) x.1
    change tot2Diff C n (tot2Diff C (n + 1) x.1) = 0 at h
    exact h

/-- The normalized total complex `Tot2Norm(C) = Tot2Fat(C) / D(C)`. -/
def Tot2Norm {R : Type u} [CommRing R] (C : SimplicialChainComplex R) : ChainComplex R where
  obj n := Tot2Obj C n ⧸ DegenSubmodule C n
  d n := Submodule.mapQ (DegenSubmodule C (n + 1)) (DegenSubmodule C n) (tot2Diff C n)
    (fun x hx => (degenDiff C n ⟨x, hx⟩).2)
  d_comp_d n := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    change Submodule.Quotient.mk (tot2Diff C n (tot2Diff C (n + 1) x)) = 0
    have h := LinearMap.congr_fun ((Tot2Fat C).d_comp_d n) x
    change tot2Diff C n (tot2Diff C (n + 1) x) = 0 at h
    rw [h]
    rfl

/-- The canonical quotient chain map `Tot2Fat(C) ↠ Tot2Norm(C)`. -/
def tot2NormProj {R : Type u} [CommRing R] (C : SimplicialChainComplex R) :
    ChainMap (Tot2Fat C) (Tot2Norm C) where
  f n := Submodule.mkQ (DegenSubmodule C n)
  comm _ := rfl

/-! ### 5. Coend Complexes `Tot1Fat` and `Tot1Norm` -/

/-- Basis elements of the normalized `r`-chains `C_r(Δ^q; R)`: strictly increasing maps `[r] ↪ [q]`. -/
abbrev SimplexBasis (r q : ℕ) : Type :=
  { σ : Fin (r + 1) →o Fin (q + 1) // StrictMono σ }

/-- Index type for `PreTot1(C)_n = ⨁_{q, p + r = n} C_{p, q} ⊗_R C_r(Δ^q; R)`. -/
structure Tot1Index (n : ℕ) where
  q : ℕ
  p : ℕ
  r : ℕ
  hpr : p + r = n
  σ : SimplexBasis r q
  deriving DecidableEq

/-- The pre-coend degree-`n` module `⨁_{q, p + r = n} C_{p, q} ⊗_R C_r(Δ^q; R)`. -/
abbrev PreTot1Obj {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) : Type u :=
  Π₀ idx : Tot1Index n, C.obj idx.p idx.q

/-- Pure tensor `x ⊗ σ` in `PreTot1Obj C n`. -/
def pureTensor {R : Type u} [CommRing R] (C : SimplicialChainComplex R) {n : ℕ}
    (q p r : ℕ) (hpr : p + r = n) (σ : SimplexBasis r q) :
    C.obj p q →ₗ[R] PreTot1Obj C n :=
  DFinsupp.lsingle (R := R) (M := fun idx : Tot1Index n => C.obj idx.p idx.q) ⟨q, p, r, hpr, σ⟩

/-- Pushforward of a basis simplex `σ : [r] ↪ [q']` along a monotone map `α : [q'] → [q]` in `C_r(Δ^q)`:
returns `x ⊗ (α ∘ σ)` if `α ∘ σ` is strictly increasing, and `0` otherwise. -/
noncomputable def pushSimplex {R : Type u} [CommRing R] (C : SimplicialChainComplex R) {n : ℕ}
    {q' q : ℕ} (α : Fin (q' + 1) →o Fin (q + 1)) (p r : ℕ) (hpr : p + r = n)
    (σ : SimplexBasis r q') (x : C.obj p q) : PreTot1Obj C n :=
  by
    classical
    exact if h : StrictMono (α.comp σ.1) then pureTensor C q p r hpr ⟨α.comp σ.1, h⟩ x else 0

/-- Vertical part of the differential on `PreTot1(C)`. -/
def preTot1Dv {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) :
    PreTot1Obj C (n + 1) →ₗ[R] PreTot1Obj C n :=
  DFinsupp.lsum R fun idx =>
    match idx with
    | ⟨_, 0, _, _, _⟩ => 0
    | ⟨q, p + 1, r, hpr, σ⟩ =>
        (pureTensor C q p r (by omega) σ).comp (C.dv p q)

/-- Horizontal (simplex boundary) part of the differential on `PreTot1(C)`. -/
def preTot1Dh {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) :
    PreTot1Obj C (n + 1) →ₗ[R] PreTot1Obj C n :=
  DFinsupp.lsum R fun idx =>
    match idx with
    | ⟨_, _, 0, _, _⟩ => 0
    | ⟨q, p, r + 1, hpr, σ⟩ =>
        ((-1 : R) ^ p) •
          ∑ a : Fin (r + 2),
            ((-1 : R) ^ a.val) •
              pureTensor C q p r (by omega)
                ⟨σ.1.comp (coface r a), σ.2.comp a.strictMono_succAbove⟩

/-- Total differential `D = d_v ⊗ id + (-1)^p id ⊗ ∂_Δ` on `PreTot1(C)`. -/
def preTot1Diff {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) :
    PreTot1Obj C (n + 1) →ₗ[R] PreTot1Obj C n :=
  preTot1Dv C n + preTot1Dh C n

/-- The pre-coend chain complex `PreTot1(C)`. -/
def PreTot1 {R : Type u} [CommRing R] (C : SimplicialChainComplex R) : ChainComplex R where
  obj := PreTot1Obj C
  d := preTot1Diff C
  d_comp_d n := by
    have hcoface_val : ∀ (q : ℕ) (i : Fin (q + 2)) (k : Fin (q + 1)),
        (coface q i k).val = if k.val < i.val then k.val else k.val + 1 := by
      intro q i k
      change (i.succAbove k).val = _
      unfold Fin.succAbove
      by_cases h : k.val < i.val
      · have hlt : k.castSucc < i := Fin.lt_def.mpr (by simpa using h)
        simp [hlt, h]
      · have hnlt : ¬ k.castSucc < i := fun hc => h (by simpa [Fin.lt_def] using hc)
        simp [hnlt, h]
    have hcoface_lt : ∀ {q : ℕ} {i : Fin (q + 2)} {j : Fin (q + 3)} (hij : i.val < j.val),
        (coface (q + 1) j).comp (coface q i) =
          (coface (q + 1) i.castSucc).comp (coface q (j.pred (by intro h; simp [h] at hij))) := by
      intro q i j hij
      ext k
      change (coface (q + 1) j (coface q i k)).val =
        (coface (q + 1) i.castSucc (coface q (j.pred (by intro h; simp [h] at hij)) k)).val
      simp only [hcoface_val, Fin.val_castSucc, Fin.val_pred]
      split_ifs <;> omega
    have hdv0 : ∀ {m q r : ℕ} (hpr : 0 + r = m + 1) (σ : SimplexBasis r q) (x : C.obj 0 q),
        preTot1Dv C m (pureTensor C q 0 r hpr σ x) = 0 := by
      intro m q r hpr σ x; simp [preTot1Dv, pureTensor]
    have hdvS : ∀ {m q p r : ℕ} (hpr : (p + 1) + r = m + 1) (σ : SimplexBasis r q) (x : C.obj (p + 1) q),
        preTot1Dv C m (pureTensor C q (p + 1) r hpr σ x) =
          pureTensor C q p r (by omega) σ (C.dv p q x) := by
      intro m q p r hpr σ x; simp [preTot1Dv, pureTensor]
    have hdh0 : ∀ {m q p : ℕ} (hpr : p + 0 = m + 1) (σ : SimplexBasis 0 q) (x : C.obj p q),
        preTot1Dh C m (pureTensor C q p 0 hpr σ x) = 0 := by
      intro m q p hpr σ x; simp [preTot1Dh, pureTensor]
    have hdhS : ∀ {m q p r : ℕ} (hpr : p + (r + 1) = m + 1) (σ : SimplexBasis (r + 1) q) (x : C.obj p q),
        preTot1Dh C m (pureTensor C q p (r + 1) hpr σ x) =
          ((-1 : R) ^ p) • ∑ a : Fin (r + 2), ((-1 : R) ^ a.val) •
            pureTensor C q p r (by omega) ⟨σ.1.comp (coface r a), σ.2.comp a.strictMono_succAbove⟩ x := by
      intro m q p r hpr σ x; simp [preTot1Dh, pureTensor]
    have hdv_dv : (preTot1Dv C n).comp (preTot1Dv C (n + 1)) = 0 := by
      refine DFinsupp.lhom_ext' fun idx => LinearMap.ext fun x => ?_
      rcases idx with ⟨q, p, r, hpr, σ⟩
      change preTot1Dv C n (preTot1Dv C (n + 1) (pureTensor C q p r hpr σ x)) = 0
      cases p with
      | zero => rw [hdv0, map_zero]
      | succ p' =>
          rw [hdvS]
          cases p' with
          | zero => rw [hdv0]
          | succ p'' =>
              rw [hdvS]
              have h := LinearMap.congr_fun (C.dv_comp_dv p'' q) x
              simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
              rw [h, map_zero]
    have hdh_dh : (preTot1Dh C n).comp (preTot1Dh C (n + 1)) = 0 := by
      refine DFinsupp.lhom_ext' fun idx => LinearMap.ext fun x => ?_
      rcases idx with ⟨q, p, r, hpr, σ⟩
      change preTot1Dh C n (preTot1Dh C (n + 1) (pureTensor C q p r hpr σ x)) = 0
      cases r with
      | zero => rw [hdh0, map_zero]
      | succ r' =>
          rw [hdhS, map_smul, map_sum]
          cases r' with
          | zero =>
              have h0 : ∀ a : Fin 2, preTot1Dh C n
                  ((-1 : R) ^ a.val • pureTensor C q p 0 (by omega)
                    ⟨σ.1.comp (coface 0 a), σ.2.comp a.strictMono_succAbove⟩ x) = 0 := by
                intro a; rw [map_smul, hdh0, smul_zero]
              simp [h0]
          | succ r'' =>
              simp_rw [map_smul, hdhS]
              rw [Finset.sum_congr rfl fun a _ => smul_comm ((-1 : R) ^ a.val) ((-1 : R) ^ p) _]
              rw [← Finset.smul_sum, smul_smul]
              have hpr'' : p + r'' = n := by omega
              suffices hsum :
                  ∑ a : Fin (r'' + 3), (-1 : R) ^ a.val •
                    ∑ b : Fin (r'' + 2), (-1 : R) ^ b.val •
                      pureTensor C q p r'' hpr''
                        ⟨(σ.1.comp (coface (r'' + 1) a)).comp (coface r'' b),
                         (σ.2.comp a.strictMono_succAbove).comp b.strictMono_succAbove⟩ x = 0 by
                rw [hsum, smul_zero]
              have hpush :
                  ∑ a : Fin (r'' + 3), (-1 : R) ^ a.val •
                    ∑ b : Fin (r'' + 2), (-1 : R) ^ b.val •
                      pureTensor C q p r'' hpr''
                        ⟨(σ.1.comp (coface (r'' + 1) a)).comp (coface r'' b),
                         (σ.2.comp a.strictMono_succAbove).comp b.strictMono_succAbove⟩ x =
                  ∑ b : Fin (r'' + 2), ∑ a : Fin (r'' + 3),
                    (-1 : R) ^ (b.val + a.val) •
                      pureTensor C q p r'' hpr''
                        ⟨σ.1.comp ((coface (r'' + 1) a).comp (coface r'' b)),
                         σ.2.comp (a.strictMono_succAbove.comp b.strictMono_succAbove)⟩ x := by
                simp_rw [Finset.smul_sum, smul_smul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
                rw [mul_comm, ← pow_add]
                rfl
              rw [hpush]
              have hsplit :
                  ∑ b : Fin (r'' + 2), ∑ a : Fin (r'' + 3),
                    (-1 : R) ^ (b.val + a.val) •
                      pureTensor C q p r'' hpr''
                        ⟨σ.1.comp ((coface (r'' + 1) a).comp (coface r'' b)),
                         σ.2.comp (a.strictMono_succAbove.comp b.strictMono_succAbove)⟩ x =
                  (∑ b : Fin (r'' + 2), ∑ a ∈ Finset.univ.filter (fun a : Fin (r'' + 3) => b.val < a.val),
                    (-1 : R) ^ (b.val + a.val) •
                      pureTensor C q p r'' hpr''
                        ⟨σ.1.comp ((coface (r'' + 1) a).comp (coface r'' b)),
                         σ.2.comp (a.strictMono_succAbove.comp b.strictMono_succAbove)⟩ x) +
                  (∑ b : Fin (r'' + 2), ∑ a ∈ Finset.univ.filter (fun a : Fin (r'' + 3) => ¬ b.val < a.val),
                    (-1 : R) ^ (b.val + a.val) •
                      pureTensor C q p r'' hpr''
                        ⟨σ.1.comp ((coface (r'' + 1) a).comp (coface r'' b)),
                         σ.2.comp (a.strictMono_succAbove.comp b.strictMono_succAbove)⟩ x) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (r'' + 3) => b.val < a.val)]
              rw [hsplit, Finset.sum_sigma', Finset.sum_sigma']
              refine add_eq_zero_iff_eq_neg.mpr ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_bij
                (fun s hs =>
                  ⟨s.2.pred (by
                    have hlt := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
                    intro h; simp [h] at hlt),
                   s.1.castSucc⟩)
                (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ h => ?_) (fun t ht => ?_) (fun s hs => ?_)
              · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
                  Fin.val_pred, Fin.val_castSucc] at hs ⊢
                omega
              · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs₁ hs₂
                have h1 := congrArg Sigma.fst h
                have h2 := congrArg Sigma.snd h
                simp only [Fin.ext_iff, Fin.val_pred, Fin.val_castSucc] at h1 h2
                refine Sigma.ext (Fin.ext h2) (heq_of_eq (Fin.ext (by omega)))
              · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ht
                have hle : t.2.val ≤ t.1.val := Nat.le_of_not_lt ht
                have hlt : t.2.val < r'' + 2 := Nat.lt_of_le_of_lt hle t.1.isLt
                refine ⟨⟨⟨t.2.val, hlt⟩, t.1.succ⟩, ?_, ?_⟩
                · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, Fin.val_succ]
                  omega
                · refine Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext (by simp)))
              · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hs
                have hcoface := hcoface_lt hs
                have hsig :
                    (⟨σ.1.comp ((coface (r'' + 1) s.2).comp (coface r'' s.1)),
                      σ.2.comp (s.2.strictMono_succAbove.comp s.1.strictMono_succAbove)⟩ :
                      SimplexBasis r'' q) =
                    ⟨σ.1.comp ((coface (r'' + 1) s.1.castSucc).comp
                      (coface r'' (s.2.pred (by intro h; simp [h] at hs)))),
                     σ.2.comp (s.1.castSucc.strictMono_succAbove.comp
                      (s.2.pred (by intro h; simp [h] at hs)).strictMono_succAbove)⟩ :=
                  Subtype.ext (congrArg (OrderHom.comp σ.1) hcoface)
                rw [hsig]
                have hval : s.1.val + s.2.val =
                    (s.2.pred (by intro h; simp [h] at hs)).val + s.1.castSucc.val + 1 := by
                  simp only [Fin.val_pred, Fin.val_castSucc]; omega
                rw [hval, pow_succ, mul_neg_one, neg_smul]
    have hanti : (preTot1Dv C n).comp (preTot1Dh C (n + 1)) +
        (preTot1Dh C n).comp (preTot1Dv C (n + 1)) = 0 := by
      refine DFinsupp.lhom_ext' fun idx => LinearMap.ext fun x => ?_
      rcases idx with ⟨q, p, r, hpr, σ⟩
      change preTot1Dv C n (preTot1Dh C (n + 1) (pureTensor C q p r hpr σ x)) +
          preTot1Dh C n (preTot1Dv C (n + 1) (pureTensor C q p r hpr σ x)) = 0
      cases p with
      | zero =>
          rw [hdv0, map_zero, add_zero]
          cases r with
          | zero => rw [hdh0, map_zero]
          | succ r' =>
              rw [hdhS, map_smul, map_sum]
              have h0 : ∀ a : Fin (r' + 2), preTot1Dv C n
                  ((-1 : R) ^ a.val • pureTensor C q 0 r' (by omega)
                    ⟨σ.1.comp (coface r' a), σ.2.comp a.strictMono_succAbove⟩ x) = 0 := by
                intro a; rw [map_smul, hdv0, smul_zero]
              simp [h0]
      | succ p' =>
          rw [hdvS]
          cases r with
          | zero => rw [hdh0, map_zero, zero_add, hdh0]
          | succ r' =>
              rw [hdhS, hdhS, map_smul, map_sum]
              simp_rw [map_smul, hdvS]
              rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel]
    have h1 : (preTot1Diff C n).comp (preTot1Diff C (n + 1)) =
        (preTot1Dv C n).comp (preTot1Dv C (n + 1)) +
        (preTot1Dv C n).comp (preTot1Dh C (n + 1)) +
        (preTot1Dh C n).comp (preTot1Dv C (n + 1)) +
        (preTot1Dh C n).comp (preTot1Dh C (n + 1)) := by
      simp only [preTot1Diff, LinearMap.add_comp, LinearMap.comp_add, add_assoc]
      rw [add_left_comm ((preTot1Dh C n).comp (preTot1Dv C (n + 1)))
        ((preTot1Dv C n).comp (preTot1Dh C (n + 1)))]
    rw [h1, hdv_dv, hdh_dh, zero_add, add_zero]
    exact hanti

/-- The fat coend relation submodule in `PreTot1Obj C n`, generated by `α^*(x) ⊗ σ - x ⊗ (α ∘ σ)`
for all strictly increasing `α : [q'] ↪ [q]`. -/
def FatCoendRel {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) :
    Submodule R (PreTot1Obj C n) :=
  Submodule.span R
    { z | ∃ (q' q p r : ℕ) (hpr : p + r = n) (α : Fin (q' + 1) →o Fin (q + 1)) (hα : StrictMono α)
        (σ : SimplexBasis r q') (x : C.obj p q),
        z = pureTensor C q' p r hpr σ (C.map p α x) -
            pureTensor C q p r hpr ⟨α.comp σ.1, hα.comp σ.2⟩ x }

/-- The full coend relation submodule in `PreTot1Obj C n`, generated by `α^*(x) ⊗ σ - x ⊗ α_*(σ)`
for all monotone maps `α : [q'] → [q]`. -/
def FullCoendRel {R : Type u} [CommRing R] (C : SimplicialChainComplex R) (n : ℕ) :
    Submodule R (PreTot1Obj C n) :=
  Submodule.span R
    { z | ∃ (q' q p r : ℕ) (hpr : p + r = n) (α : Fin (q' + 1) →o Fin (q + 1))
        (σ : SimplexBasis r q') (x : C.obj p q),
        z = pureTensor C q' p r hpr σ (C.map p α x) - pushSimplex C α p r hpr σ x }

/-- The fat coend chain complex `Tot1Fat(C) = ∫^{[q] ∈ Δ_inj} C_•(M_q) ⊗_R C_•(Δ^q)`. -/
def Tot1Fat {R : Type u} [CommRing R] (C : SimplicialChainComplex R) : ChainComplex R where
  obj n := PreTot1Obj C n ⧸ FatCoendRel C n
  d n := Submodule.mapQ (FatCoendRel C (n + 1)) (FatCoendRel C n) (preTot1Diff C n) fun z hz => by
    have hdvS : ∀ {q p r : ℕ} (hpr : (p + 1) + r = n + 1) (σ : SimplexBasis r q) (x : C.obj (p + 1) q),
        preTot1Dv C n (pureTensor C q (p + 1) r hpr σ x) =
          pureTensor C q p r (by omega) σ (C.dv p q x) := by
      intro q p r hpr σ x; simp [preTot1Dv, pureTensor]
    have hdhS : ∀ {q p r : ℕ} (hpr : p + (r + 1) = n + 1) (σ : SimplexBasis (r + 1) q) (x : C.obj p q),
        preTot1Dh C n (pureTensor C q p (r + 1) hpr σ x) =
          ((-1 : R) ^ p) • ∑ a : Fin (r + 2), ((-1 : R) ^ a.val) •
            pureTensor C q p r (by omega) ⟨σ.1.comp (coface r a), σ.2.comp a.strictMono_succAbove⟩ x := by
      intro q p r hpr σ x; simp [preTot1Dh, pureTensor]
    have hle : FatCoendRel C (n + 1) ≤ (FatCoendRel C n).comap (preTot1Diff C n) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨q', q, p, r, hpr, α, hα, σ, x, rfl⟩
      change preTot1Diff C n _ ∈ FatCoendRel C n
      rw [preTot1Diff, LinearMap.add_apply, map_sub, map_sub]
      refine Submodule.add_mem _ ?_ ?_
      · cases p with
        | zero => simp [preTot1Dv, pureTensor]
        | succ p' =>
            rw [hdvS, hdvS]
            have hdv := LinearMap.congr_fun (C.dv_map p' α) x
            simp only [LinearMap.comp_apply] at hdv
            rw [hdv]
            exact Submodule.subset_span ⟨q', q, p', r, by omega, α, hα, σ, C.dv p' q x, rfl⟩
      · cases r with
        | zero => simp [preTot1Dh, pureTensor]
        | succ r' =>
            rw [hdhS, hdhS]
            rw [← smul_sub]
            refine Submodule.smul_mem _ _ ?_
            rw [← Finset.sum_sub_distrib]
            refine Submodule.sum_mem _ fun a _ => ?_
            rw [← smul_sub]
            refine Submodule.smul_mem _ _ ?_
            exact Submodule.subset_span ⟨q', q, p, r', by omega, α, hα,
              ⟨σ.1.comp (coface r' a), σ.2.comp a.strictMono_succAbove⟩, x, rfl⟩
    exact hle hz
  d_comp_d n := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    change Submodule.Quotient.mk (preTot1Diff C n (preTot1Diff C (n + 1) x)) = 0
    have h := LinearMap.congr_fun ((PreTot1 C).d_comp_d n) x
    change preTot1Diff C n (preTot1Diff C (n + 1) x) = 0 at h
    rw [h]
    rfl

/-- The full coend chain complex `Tot1Norm(C) = ∫^{[q] ∈ Δ} C_•(M_q) ⊗_R C_•(Δ^q)`. -/
def Tot1Norm {R : Type u} [CommRing R] (C : SimplicialChainComplex R) : ChainComplex R where
  obj n := PreTot1Obj C n ⧸ FullCoendRel C n
  d n := Submodule.mapQ (FullCoendRel C (n + 1)) (FullCoendRel C n) (preTot1Diff C n) fun z hz => by
    have hdvS : ∀ {q p r : ℕ} (hpr : (p + 1) + r = n + 1) (σ : SimplexBasis r q) (x : C.obj (p + 1) q),
        preTot1Dv C n (pureTensor C q (p + 1) r hpr σ x) =
          pureTensor C q p r (by omega) σ (C.dv p q x) := by
      intro q p r hpr σ x; simp [preTot1Dv, pureTensor]
    have hdhS : ∀ {q p r : ℕ} (hpr : p + (r + 1) = n + 1) (σ : SimplexBasis (r + 1) q) (x : C.obj p q),
        preTot1Dh C n (pureTensor C q p (r + 1) hpr σ x) =
          ((-1 : R) ^ p) • ∑ a : Fin (r + 2), ((-1 : R) ^ a.val) •
            pureTensor C q p r (by omega) ⟨σ.1.comp (coface r a), σ.2.comp a.strictMono_succAbove⟩ x := by
      intro q p r hpr σ x; simp [preTot1Dh, pureTensor]
    have hcoface_val : ∀ (q : ℕ) (i : Fin (q + 2)) (k : Fin (q + 1)),
        (coface q i k).val = if k.val < i.val then k.val else k.val + 1 := by
      intro q i k
      change (i.succAbove k).val = _
      unfold Fin.succAbove
      by_cases h : k.val < i.val
      · have hlt : k.castSucc < i := Fin.lt_def.mpr (by simpa using h)
        simp [hlt, h]
      · have hnlt : ¬ k.castSucc < i := fun hc => h (by simpa [Fin.lt_def] using hc)
        simp [hnlt, h]
    have hnot_sm : ∀ {r q : ℕ} (f : Fin (r + 2) →o Fin (q + 1)), ¬ StrictMono f →
        ∃ j : Fin (r + 1), f j.castSucc = f j.succ := by
      intro r q f hf
      by_contra h
      push Not at h
      apply hf
      intro a b hab
      have hstep : ∀ k : ℕ, (hk : k < r + 1) → f ⟨k, by omega⟩ < f ⟨k + 1, by omega⟩ := by
        intro k hk
        exact lt_of_le_of_ne (f.monotone (by simp [Fin.le_def])) (h ⟨k, hk⟩)
      have hind : ∀ d : ℕ, (hd : a.val + d + 1 < r + 2) → f a < f ⟨a.val + d + 1, hd⟩ := by
        intro d
        induction d with
        | zero => intro hd; exact hstep a.val (by omega)
        | succ d ih => intro hd; exact lt_trans (ih (by omega)) (hstep (a.val + d + 1) (by omega))
      have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := by ext; simp; omega
      rw [hb]
      exact hind (b.val - a.val - 1) (by omega)
    have hle : FullCoendRel C (n + 1) ≤ (FullCoendRel C n).comap (preTot1Diff C n) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨q', q, p, r, hpr, α, σ, x, rfl⟩
      change preTot1Diff C n _ ∈ FullCoendRel C n
      rw [preTot1Diff, LinearMap.add_apply, map_sub, map_sub]
      refine Submodule.add_mem _ ?_ ?_
      · cases p with
        | zero =>
            classical
            unfold pushSimplex
            split_ifs <;> simp [preTot1Dv, pureTensor]
        | succ p' =>
            classical
            have hdv := LinearMap.congr_fun (C.dv_map p' α) x
            simp only [LinearMap.comp_apply] at hdv
            have hmem : pureTensor C q' p' r (by omega) σ (C.map p' α (C.dv p' q x)) -
                pushSimplex C α p' r (by omega) σ (C.dv p' q x) ∈ FullCoendRel C n :=
              Submodule.subset_span ⟨q', q, p', r, by omega, α, σ, C.dv p' q x, rfl⟩
            unfold pushSimplex
            by_cases h : StrictMono (α.comp σ.1)
            · simp only [h, ↓reduceDIte]
              rw [hdvS, hdvS, hdv]
              convert hmem using 1
              unfold pushSimplex
              simp only [h, ↓reduceDIte]
            · simp only [h, ↓reduceDIte, map_zero]
              rw [hdvS, hdv]
              convert hmem using 1
              unfold pushSimplex
              simp only [h, ↓reduceDIte, sub_zero]
      · cases r with
        | zero =>
            classical
            unfold pushSimplex
            split_ifs <;> simp [preTot1Dh, pureTensor]
        | succ r' =>
            have hpush_dh :
                preTot1Dh C n (pushSimplex C α p (r' + 1) hpr σ x) =
                  ((-1 : R) ^ p) • ∑ a : Fin (r' + 2),
                    ((-1 : R) ^ a.val) •
                      pushSimplex C α p r' (by omega)
                        ⟨σ.1.comp (coface r' a), σ.2.comp a.strictMono_succAbove⟩ x := by
              classical
              unfold pushSimplex
              by_cases h : StrictMono (α.comp σ.1)
              · simp only [h, ↓reduceDIte]
                rw [hdhS]
                congr 1
                refine Finset.sum_congr rfl fun a _ => ?_
                have ha : StrictMono (α.comp (σ.1.comp (coface r' a))) :=
                  h.comp a.strictMono_succAbove
                simp only [ha, ↓reduceDIte]
                rfl
              · simp only [h, ↓reduceDIte, map_zero]
                symm
                have hpr' : p + r' = n := by omega
                suffices hsum :
                    ∑ a : Fin (r' + 2), ((-1 : R) ^ a.val) •
                      (if ha : StrictMono (α.comp (σ.1.comp (coface r' a))) then
                        pureTensor C q p r' hpr' ⟨α.comp (σ.1.comp (coface r' a)), ha⟩ x
                      else 0) = 0 by
                  rw [hsum, smul_zero]
                obtain ⟨j, hj⟩ := hnot_sm (α.comp σ.1) h
                have hne : j.castSucc ≠ j.succ := by
                  intro heq; have := congrArg Fin.val heq; simp at this
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
                have hrest :
                    ∑ a ∈ (Finset.univ.erase j.castSucc).erase j.succ, ((-1 : R) ^ a.val) •
                      (if ha : StrictMono (α.comp (σ.1.comp (coface r' a))) then
                        pureTensor C q p r' hpr' ⟨α.comp (σ.1.comp (coface r' a)), ha⟩ x
                      else 0) = 0 := by
                  refine Finset.sum_eq_zero fun a ha => ?_
                  have ha1 : a ≠ j.succ := (Finset.mem_erase.mp ha).1
                  have ha2 : a ≠ j.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                  have hnot : ¬ StrictMono (α.comp (σ.1.comp (coface r' a))) := by
                    intro hsm
                    have hval1 : a.val ≠ j.val := fun e => ha2 (Fin.ext e)
                    have hval2 : a.val ≠ j.val + 1 := fun e => ha1 (Fin.ext e)
                    by_cases hlt : a.val < j.val
                    · have h1 : coface r' a ⟨j.val - 1, by omega⟩ = j.castSucc := by
                        ext; simp only [hcoface_val, Fin.val_castSucc]; split_ifs <;> omega
                      have h2 : coface r' a ⟨j.val, by omega⟩ = j.succ := by
                        ext; simp only [hcoface_val, Fin.val_succ]; split_ifs <;> omega
                      have hlt' : (⟨j.val - 1, by omega⟩ : Fin (r' + 1)) < ⟨j.val, by omega⟩ := by
                        rw [Fin.lt_def]; show j.val - 1 < j.val; omega
                      have hne' := ne_of_lt (hsm hlt')
                      change (α.comp σ.1) (coface r' a ⟨j.val - 1, by omega⟩) ≠
                        (α.comp σ.1) (coface r' a ⟨j.val, by omega⟩) at hne'
                      rw [h1, h2] at hne'
                      exact hne' hj
                    · have hgt : j.val + 1 < a.val := by omega
                      have h1 : coface r' a ⟨j.val, by omega⟩ = j.castSucc := by
                        ext; simp only [hcoface_val, Fin.val_castSucc]; split_ifs <;> omega
                      have h2 : coface r' a ⟨j.val + 1, by omega⟩ = j.succ := by
                        ext; simp only [hcoface_val, Fin.val_succ]; split_ifs <;> omega
                      have hlt' : (⟨j.val, by omega⟩ : Fin (r' + 1)) < ⟨j.val + 1, by omega⟩ := by
                        rw [Fin.lt_def]; simp
                      have hne' := ne_of_lt (hsm hlt')
                      change (α.comp σ.1) (coface r' a ⟨j.val, by omega⟩) ≠
                        (α.comp σ.1) (coface r' a ⟨j.val + 1, by omega⟩) at hne'
                      rw [h1, h2] at hne'
                      exact hne' hj
                  simp only [hnot, ↓reduceDIte, smul_zero]
                rw [hrest, add_zero]
                have hcomp_eq : α.comp (σ.1.comp (coface r' j.castSucc)) =
                    α.comp (σ.1.comp (coface r' j.succ)) := by
                  ext k
                  change ((α.comp σ.1) (coface r' j.castSucc k)).val =
                    ((α.comp σ.1) (coface r' j.succ k)).val
                  by_cases hk : k.val < j.val
                  · have h1 : coface r' j.castSucc k = coface r' j.succ k := by
                      ext; simp only [hcoface_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
                    rw [h1]
                  · by_cases hkeq : k.val = j.val
                    · have h1 : coface r' j.castSucc k = j.succ := by
                        ext; simp only [hcoface_val, Fin.val_castSucc, Fin.val_succ, hkeq,
                          lt_irrefl, ↓reduceIte]
                      have h2 : coface r' j.succ k = j.castSucc := by
                        ext; simp only [hcoface_val, Fin.val_castSucc, Fin.val_succ, hkeq,
                          Nat.lt_succ_self, ↓reduceIte]
                      rw [h1, h2, hj]
                    · have h1 : coface r' j.castSucc k = coface r' j.succ k := by
                        ext; simp only [hcoface_val, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega
                      rw [h1]
                rw [hcomp_eq]
                by_cases hsm : StrictMono (α.comp (σ.1.comp (coface r' j.succ)))
                · simp only [hsm, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ, pow_succ,
                    mul_neg_one, neg_smul]
                  exact add_neg_cancel _
                · simp only [hsm, ↓reduceDIte, smul_zero, add_zero]
            rw [hpush_dh, hdhS]
            rw [← smul_sub]
            refine Submodule.smul_mem _ _ ?_
            rw [← Finset.sum_sub_distrib]
            refine Submodule.sum_mem _ fun a _ => ?_
            rw [← smul_sub]
            refine Submodule.smul_mem _ _ ?_
            exact Submodule.subset_span ⟨q', q, p, r', by omega, α,
              ⟨σ.1.comp (coface r' a), σ.2.comp a.strictMono_succAbove⟩, x, rfl⟩
    exact hle hz
  d_comp_d n := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    change Submodule.Quotient.mk (preTot1Diff C n (preTot1Diff C (n + 1) x)) = 0
    have h := LinearMap.congr_fun ((PreTot1 C).d_comp_d n) x
    change preTot1Diff C n (preTot1Diff C (n + 1) x) = 0 at h
    rw [h]
    rfl

/-! ### 6. Simplicial Circle `S¹_• = Δ¹ / ∂Δ¹` over `ℚ` -/

/-- Equivalence relation collapsing the two constant maps `[q] → [1]` in `Δ¹_q`. -/
def s1Setoid (q : ℕ) : Setoid (Fin (q + 1) →o Fin 2) where
  r a b := a = b ∨ ((∀ i j, a i = a j) ∧ (∀ i j, b i = b j))
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩),
     fun h₁ h₂ => by
       rcases h₁ with rfl | ⟨ha, hb⟩
       · exact h₂
       · rcases h₂ with rfl | ⟨_, hc⟩
         · exact Or.inr ⟨ha, hb⟩
         · exact Or.inr ⟨ha, hc⟩⟩

/-- The `q`-simplices of the simplicial circle `S¹_• = Δ¹ / ∂Δ¹`. -/
def S1Simplex (q : ℕ) : Type := Quotient (s1Setoid q)

/-- Simplicial action `f^* : S¹_n → S¹_m` for a monotone map `f : [m] → [n]`. -/
def s1Map {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) : S1Simplex n → S1Simplex m :=
  Quotient.lift (fun g => Quotient.mk (s1Setoid m) (g.comp f)) fun a b hab => by
    apply Quotient.sound
    rcases hab with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨fun i j => ha (f i) (f j), fun i j => hb (f i) (f j)⟩

/-- Object family of the simplicial circle chain complex `C_•(S¹_•; ℚ)`. -/
def s1Obj : ℕ → ℕ → Type
  | 0, q => S1Simplex q →₀ ℚ
  | _ + 1, _ => PUnit

noncomputable instance s1ObjAddCommGroup : ∀ p q, AddCommGroup (s1Obj p q)
  | 0, _ => inferInstanceAs (AddCommGroup (S1Simplex _ →₀ ℚ))
  | _ + 1, _ => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance s1ObjModule : ∀ p q, Module ℚ (s1Obj p q)
  | 0, _ => inferInstanceAs (Module ℚ (S1Simplex _ →₀ ℚ))
  | _ + 1, _ => inferInstanceAs (Module ℚ PUnit)

/-- The simplicial chain complex `C_•(S¹_•; ℚ)` concentrated in vertical degree `p = 0`. -/
noncomputable def simplicialCircle : SimplicialChainComplex ℚ where
  obj := s1Obj
  dv _ _ := 0
  dv_comp_dv _ _ := by simp
  map p {_ _} f := match p with
    | 0 => Finsupp.lmapDomain ℚ ℚ (s1Map f)
    | _ + 1 => 0
  map_id p n := by
    cases p with
    | zero =>
        change Finsupp.lmapDomain ℚ ℚ (s1Map (OrderHom.id : Fin (n + 1) →o Fin (n + 1))) = LinearMap.id
        have hid : s1Map (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = id := by
          funext g
          refine Quotient.inductionOn g fun a => ?_
          rfl
        rw [hid]
        exact Finsupp.lmapDomain_id ℚ ℚ
    | succ _ =>
        ext; rfl
  map_comp p {_ _ _} g f := by
    cases p with
    | zero =>
        change Finsupp.lmapDomain ℚ ℚ (s1Map (g.comp f)) =
          (Finsupp.lmapDomain ℚ ℚ (s1Map f)).comp (Finsupp.lmapDomain ℚ ℚ (s1Map g))
        have hcomp : s1Map (g.comp f) = s1Map f ∘ s1Map g := by
          funext h
          refine Quotient.inductionOn h fun a => ?_
          rfl
        rw [hcomp]
        exact Finsupp.lmapDomain_comp ℚ ℚ (s1Map g) (s1Map f)
    | succ _ =>
        ext; rfl
  dv_map _ _ := by simp

/-! ### 7. Main Theorem (Dual Dupont Theorem & Simplicial Circle Realization) -/

theorem main :
    (∀ {R : Type u} [CommRing R] (C : SimplicialChainComplex R),
      Nonempty (ChainIso (Tot2Fat C) (Tot1Fat C)) ∧
      Nonempty (ChainIso (Tot2Norm C) (Tot1Norm C)) ∧
      (∀ n, Subsingleton (Homology (DegenComplex C) n)) ∧
      (∀ n, Function.Bijective ((tot2NormProj C).homologyMap n)) ∧
      (∀ n, Nonempty (Homology (Tot1Fat C) n ≃ₗ[R] Homology (Tot1Norm C) n))) ∧
    (Nonempty (Homology (Tot1Norm simplicialCircle) 0 ≃ₗ[ℚ] ℚ) ∧
     Nonempty (Homology (Tot1Norm simplicialCircle) 1 ≃ₗ[ℚ] ℚ) ∧
     (∀ n, Subsingleton (Homology (Tot1Norm simplicialCircle) (n + 2))) ∧
     (∃ x : (DegenComplex simplicialCircle).obj 1, x ≠ 0)) := by
  sorry

end OMA.S_mo_233594
