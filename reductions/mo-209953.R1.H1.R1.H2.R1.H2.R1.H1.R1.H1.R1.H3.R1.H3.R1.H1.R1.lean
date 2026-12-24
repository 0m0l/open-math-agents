import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# Odd order: the pair of maximal subgroups, structure and orders

The existence of the pair `N(P) = P U W₁`, `N(Q) = Q V W₂` with its orders is cut in three parts.

* `H1`: the structure only. This is the result of the local analysis (Bender and Glauberman,
  Sections 10 to 16) and of the elimination of the other types of maximal subgroups. It has no
  claim on the orders of `P`, `Q`, `U`, `V`.
* `H2`: `(q ^ p - 1) / (q - 1) ≤ |V| * (2 p)`.
* `H3`: `(p ^ q - 1) / (p - 1) ≤ |U| * (2 q)`.

The two estimates are character theory (Peterfalvi, *Character Theory for the Odd Order Theorem*,
Section 13 and (14.6)). Proved here:

* `dim_closed`, `card_P`: `P` has order `p ^ q`. The group `U W₁` is a Frobenius group that acts on
  `P`. Over the algebraic closure, the conjugates of one weight vector of `U` are a basis,
  because the fixed space of `W₁` is a line.
* `tiP`: `P` is a trivial intersection set. This uses the uniqueness theorem for `P`.
* `norm_eq`, `card_PUW`: `N(P) = P U W₁`, it is maximal, and its order is `|P| |U| q`.
* `order_U`: `|U|` divides `N = (p ^ q - 1) / (p - 1)`. Each prime divisor of `N` is `q` or more
  than `2 q`, so the estimate gives index 1 or `q`.
* `main`: the symmetry between `p` and `q`, and the assembly.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-- Fixed vectors after extension of the field of scalars. -/
theorem ker_base {k K V : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
    (f : V →ₗ[k] V) (e : V) (h : ∀ v, f v = 0 → ∃ c : k, v = c • e) (z : TensorProduct k K V)
    (hz : f.baseChange K z = 0) : ∃ c : K, z = c • (TensorProduct.tmul k (1 : K) e) := by
  have h1 : Function.Exact (LinearMap.lTensor K (LinearMap.ker f).subtype) (LinearMap.lTensor K f) :=
    Module.Flat.lTensor_exact K f.exact_subtype_ker_map
  obtain ⟨y, rfl⟩ := (h1 z).mp hz
  clear hz
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul t x =>
    obtain ⟨c, hc⟩ := h x x.2
    refine ⟨c • t, ?_⟩
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, hc, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one, TensorProduct.smul_tmul]
  | add a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩

/-- A sum over a finite group of a nontrivial character is zero. -/
theorem char_sum {K U : Type} [Field K] [Group U] [Fintype U] (ψ : U → K)
    (hm : ∀ a b, ψ (a * b) = ψ a * ψ b) (a : U) (ha : ψ a ≠ 1) : ∑ u, ψ u = 0 := by
  have h : ψ a * ∑ u, ψ u = ∑ u, ψ u := by
    rw [Finset.mul_sum]
    simp only [← hm]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun _ => rfl
  have h2 : (ψ a - 1) * ∑ u, ψ u = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)

/-- A Frobenius group `U ⋊ ⟨w⟩` with `U` abelian and free on a space: if the fixed space of `w`
is a line, then the dimension is the order of `w`. -/
theorem dim_closed {K V U : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] [Group U] [Finite U] [Nontrivial U]
    (hUc : ∀ a b : U, a * b = b * a) (ρ : U →* Module.End K V) (hcard : (Nat.card U : K) ≠ 0)
    (hfree : ∀ u v, ρ u v = v → v ≠ 0 → u = 1) {q : ℕ} (hq : 0 < q) (w : Module.End K V)
    (hw : w ^ q = 1) (τ : MulAut U) (hτ : ∀ u v, ρ u (w v) = w (ρ (τ u) v))
    (hfix : ∀ j, 0 < j → j < q → ∀ u, (τ ^ j) u = u → u = 1) (e : V)
    (he : ∀ v, w v = v → ∃ c : K, v = c • e) : Module.finrank K V = q := by
  classical
  have : Fintype U := Fintype.ofFinite U
  have hcard' : (Fintype.card U : K) ≠ 0 := by rwa [← Nat.card_eq_fintype_card]
  -- the weight spaces span
  have hss : ∀ u, (ρ u).IsSemisimple := by
    intro u
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ (Nat.card U) - Polynomial.C 1) ?_ ?_
    · exact (Polynomial.separable_X_pow_sub_C 1 hcard one_ne_zero).squarefree
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, ← map_pow, pow_card_eq_one',
        map_one, sub_self]
  have hme : ∀ u μ, (ρ u).maxGenEigenspace μ = (ρ u).eigenspace μ := fun u μ =>
    (hss u).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have hcomm : ∀ a b, Commute (ρ a) (ρ b) := fun a b => by
    rw [commute_iff_eq, ← map_mul, hUc, map_mul]
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun u => ρ u) (fun a b _ => hcomm a b) (fun u => Module.End.iSup_maxGenEigenspace_eq_top _)
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo (fun u => ρ u)
    (fun a b φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm b a) φ)
  simp only [hme] at htop hind
  set E : (U → K) → Submodule K V := fun χ => ⨅ u, (ρ u).eigenspace (χ u) with hE
  have memE : ∀ χ v, v ∈ E χ ↔ ∀ u, ρ u v = χ u • v := by
    intro χ v
    simp [hE]
  have hmul : ∀ χ v, v ∈ E χ → v ≠ 0 → ∀ a b, χ (a * b) = χ a * χ b := by
    intro χ v hv hv0 a b
    rw [memE] at hv
    have h1 := hv (a * b)
    rw [map_mul, Module.End.mul_apply, hv b, map_smul, hv a, smul_smul] at h1
    rw [mul_comm (χ a)]
    exact (smul_left_injective K hv0 h1).symm
  have hone : ∀ χ v, v ∈ E χ → v ≠ 0 → χ 1 = 1 := by
    intro χ v hv hv0
    have h1 := (memE χ v).mp hv 1
    rw [map_one, Module.End.one_apply] at h1
    exact smul_left_injective K hv0 (by simpa using h1.symm)
  have hwi : ∀ j v, (w ^ j) v = 0 → v = 0 := by
    intro j v h
    have h1 : (w ^ (q * j)) v = v := by rw [pow_mul, hw, one_pow]; rfl
    obtain ⟨m, hm⟩ : ∃ m, q * j = m + j := ⟨q * j - j, by have := Nat.le_mul_of_pos_left j hq; omega⟩
    rw [hm, pow_add, Module.End.mul_apply, h, map_zero] at h1
    exact h1.symm
  have hwt : ∀ j χ v, v ∈ E χ → (w ^ j) v ∈ E (fun u => χ ((τ ^ j) u)) := by
    intro j
    induction j with
    | zero => intro χ v hv; simpa using hv
    | succ j ih =>
      intro χ v hv
      have h1 := (memE _ _).mp (ih χ v hv)
      rw [memE]
      intro u
      rw [pow_succ', Module.End.mul_apply, hτ, h1, map_smul]
      congr 2
  -- different powers give different weights
  have hdiff : ∀ χ v, v ∈ E χ → v ≠ 0 → ∀ j, 0 < j → j < q → ∃ a, χ ((τ ^ j) a) ≠ χ a := by
    intro χ v hv hv0 j hj0 hjq
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective (fun u : U => (τ ^ j) u * u⁻¹) := by
      intro a b hab
      have h1 : (τ ^ j) (b⁻¹ * a) = b⁻¹ * a := by
        have h2 : (τ ^ j) a * a⁻¹ = (τ ^ j) b * b⁻¹ := hab
        have h3 : (τ ^ j) a = (τ ^ j) b * b⁻¹ * a := by rw [← h2]; group
        rw [map_mul, map_inv, h3]
        try group
      have h4 := hfix j hj0 hjq _ h1
      exact (inv_mul_eq_one.mp h4).symm
    obtain ⟨u, hu⟩ := exists_ne (1 : U)
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hinj) u
    have ha' : (τ ^ j) a = u * a := by rw [← ha]; group
    have h5 := hcon a
    rw [ha', hmul χ v hv hv0] at h5
    have h6 : χ a * χ a⁻¹ = 1 := by rw [← hmul χ v hv hv0, mul_inv_cancel, hone χ v hv hv0]
    have h7 : χ u = 1 := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one h6) (by rw [h5, one_mul])
    exact hu (hfree u v (by rw [(memE χ v).mp hv, h7, one_smul]) hv0)
  have hli : ∀ χ v, v ∈ E χ → v ≠ 0 → LinearIndependent K (fun j : Fin q => (w ^ (j : ℕ)) v) := by
    intro χ v hv hv0
    have hinj : Function.Injective (fun (j : Fin q) (u : U) => χ ((τ ^ (j : ℕ)) u)) := by
      have key : ∀ i j : Fin q, i < j →
          (fun u : U => χ ((τ ^ (i : ℕ)) u)) ≠ (fun u : U => χ ((τ ^ (j : ℕ)) u)) := by
        intro i j hij heq
        have hij' : (i : ℕ) < j := hij
        obtain ⟨a, ha⟩ := hdiff χ v hv hv0 (j - i) (by omega) (by omega)
        obtain ⟨b, rfl⟩ := (τ ^ (i : ℕ)).surjective a
        apply ha
        rw [← MulAut.mul_apply, ← pow_add, Nat.sub_add_cancel hij'.le]
        exact (congrFun heq b).symm
      intro i j h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (key i j h1)
      · exact h1
      · exact absurd h.symm (key j i h1)
    exact (hind.comp hinj).linearIndependent _ (fun j => hwt j χ v hv)
      (fun j h => hv0 (hwi _ _ h))
  have hsfix : ∀ v, w (∑ j : Fin q, (w ^ (j : ℕ)) v) = ∑ j : Fin q, (w ^ (j : ℕ)) v := by
    intro v
    rw [Fin.sum_univ_eq_sum_range (fun j => (w ^ j) v), map_sum]
    have h1 := Finset.sum_range_succ (fun j => (w ^ j) v) q
    rw [Finset.sum_range_succ', hw, pow_zero] at h1
    have h2 := add_right_cancel h1
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ', Module.End.mul_apply]
  have hsne : ∀ χ v, v ∈ E χ → v ≠ 0 → ∑ j : Fin q, (w ^ (j : ℕ)) v ≠ 0 := by
    intro χ v hv hv0 h
    have := (Fintype.linearIndependent_iff.mp (hli χ v hv hv0)) (fun _ => 1) (by simpa using h)
      ⟨0, hq⟩
    exact one_ne_zero this
  -- one weight vector
  obtain ⟨χ, v, hv, hv0⟩ : ∃ χ v, v ∈ E χ ∧ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : (⨆ χ, E χ) = ⊥ := by
      rw [iSup_eq_bot]
      exact fun χ => (Submodule.eq_bot_iff _).mpr (hcon χ)
    rw [this] at htop
    exact bot_ne_top htop
  have hspan : (⊤ : Submodule K V) ≤ Submodule.span K (Set.range fun j : Fin q => (w ^ (j : ℕ)) v) := by
    rw [← htop]
    refine iSup_le fun χ' v' hv' => ?_
    by_cases hv0' : v' = 0
    · rw [hv0']; exact zero_mem _
    obtain ⟨c, hc⟩ := he _ (hsfix v')
    obtain ⟨d, hd⟩ := he _ (hsfix v)
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hsne χ v hv hv0 (by rw [hd, zero_smul])
    have hrel : ∑ j : Fin q, (w ^ (j : ℕ)) v' = (c * d⁻¹) • ∑ j : Fin q, (w ^ (j : ℕ)) v := by
      rw [hc, hd, smul_smul, mul_assoc, inv_mul_cancel₀ hd0, mul_one]
    let Q : V →ₗ[K] V := ∑ u, χ' u⁻¹ • ρ u
    have hQ : ∀ ψ y, y ∈ E ψ → Q y = (∑ u, χ' u⁻¹ * ψ u) • y := by
      intro ψ y hy
      simp only [Q, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun u _ => by rw [(memE ψ y).mp hy, smul_smul]
    have hm' := hmul χ' v' hv' hv0'
    have ho' := hone χ' v' hv' hv0'
    have h1 : Q (∑ j : Fin q, (w ^ (j : ℕ)) v') = (Fintype.card U : K) • v' := by
      rw [map_sum, Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
      · rw [hQ _ _ (hwt _ χ' v' hv')]
        simp [← hm', ho']
      · intro j _ hj
        have hj0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        obtain ⟨a, ha⟩ := hdiff χ' v' hv' hv0' j hj0 j.2
        rw [hQ _ _ (hwt _ χ' v' hv'), char_sum (fun u => χ' u⁻¹ * χ' ((τ ^ (j : ℕ)) u)) ?_ a ?_,
          zero_smul]
        · intro a b
          simp only [map_mul, mul_inv_rev, hm']
          ring
        · intro h
          apply ha
          have h6 : χ' a * χ' a⁻¹ = 1 := by rw [← hm', mul_inv_cancel, ho']
          calc χ' ((τ ^ (j : ℕ)) a) = (χ' a * χ' a⁻¹) * χ' ((τ ^ (j : ℕ)) a) := by rw [h6, one_mul]
            _ = χ' a * (χ' a⁻¹ * χ' ((τ ^ (j : ℕ)) a)) := by ring
            _ = χ' a := by rw [h, mul_one]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (Fintype.card U : K) • v' ∈
        Submodule.span K (Set.range fun j : Fin q => (w ^ (j : ℕ)) v) := by
      rw [← h1, hrel, map_smul, map_sum]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
      rw [hQ _ _ (hwt _ χ v hv)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have h3 := Submodule.smul_mem _ (Fintype.card U : K)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hcard', one_smul] at h3
  have h := finrank_span_eq_card (hli χ v hv hv0)
  rw [top_le_iff.mp hspan, finrank_top, Fintype.card_fin] at h
  exact h

/-- The same over the prime field. -/
theorem dim_prime {p : ℕ} [Fact p.Prime] {V U : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] [Nontrivial V] [Group U] [Finite U] [Nontrivial U]
    (hUc : ∀ a b : U, a * b = b * a) (ρ : U →* Module.End (ZMod p) V) (hcard : ¬ p ∣ Nat.card U)
    (hfree : ∀ u v, ρ u v = v → v ≠ 0 → u = 1) {q : ℕ} (hq : 0 < q) (w : Module.End (ZMod p) V)
    (hw : w ^ q = 1) (τ : MulAut U) (hτ : ∀ u v, ρ u (w v) = w (ρ (τ u) v))
    (hfix : ∀ j, 0 < j → j < q → ∀ u, (τ ^ j) u = u → u = 1) (e : V)
    (he : ∀ v, w v = v → ∃ c : ZMod p, v = c • e) : Nat.card V = p ^ q := by
  let K := AlgebraicClosure (ZMod p)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let ρ' : U →* Module.End K (TensorProduct (ZMod p) K V) :=
    (Module.End.baseChangeHom (ZMod p) K V).toMonoidHom.comp ρ
  have hρ' : ∀ u, ρ' u = (ρ u).baseChange K := fun _ => rfl
  have hsub : ∀ (f : Module.End (ZMod p) V) z, f.baseChange K z = z →
      (f - 1).baseChange K z = 0 := by
    intro f z h
    have : (f - 1).baseChange K = f.baseChange K - 1 := by
      rw [LinearMap.baseChange_sub]
      congr 1
      exact LinearMap.baseChange_id
    rw [this, LinearMap.sub_apply, h]
    exact sub_self z
  have h := dim_closed (K := K) (V := TensorProduct (ZMod p) K V) hUc ρ'
    (by rwa [Ne, CharP.cast_eq_zero_iff K p]) (by
      intro u z hz hz0
      by_contra hu
      obtain ⟨c, hc⟩ := ker_base (K := K) (ρ u - 1) 0 (fun v hv => ⟨0, by
        rw [smul_zero]
        by_contra hv0
        exact hu (hfree u v (sub_eq_zero.mp hv) hv0)⟩) z (hsub _ z hz)
      exact hz0 (by rw [hc, TensorProduct.tmul_zero, smul_zero]))
    hq (w.baseChange K) (by
      have h1 := congrArg (Module.End.baseChangeHom (ZMod p) K V) hw
      rw [map_pow, map_one] at h1
      exact h1) τ (by
      intro u z
      have h1 : ρ u * w = w * ρ (τ u) := LinearMap.ext (hτ u)
      have h2 := congrArg (Module.End.baseChangeHom (ZMod p) K V) h1
      rw [map_mul, map_mul] at h2
      exact LinearMap.congr_fun h2 z) hfix (TensorProduct.tmul _ 1 e) (by
      intro z hz
      exact ker_base (K := K) (w - 1) e (fun v hv => he v (sub_eq_zero.mp hv)) z (hsub _ z hz))
  rw [Module.finrank_baseChange] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), h, Nat.card_zmod]

/-- The same for an action that is given as a function. -/
theorem dim_act {p : ℕ} [Fact p.Prime] {V U N : Type} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] [Nontrivial V] [Group U] [Finite U] [Nontrivial U] [Group N]
    (hUc : ∀ a b : U, a * b = b * a) (f : N → V → V) (f1 : ∀ v, f 1 v = v)
    (fm : ∀ a b v, f (a * b) v = f a (f b v)) (fa : ∀ a v v', f a (v + v') = f a v + f a v')
    (ι : U →* N) (hcard : ¬ p ∣ Nat.card U)
    (hfree : ∀ u v, f (ι u) v = v → v ≠ 0 → u = 1) {q : ℕ} (hq : 0 < q) (w : N)
    (hw : w ^ q = 1) (τ : MulAut U) (hτ : ∀ u v, f (ι u) (f w v) = f w (f (ι (τ u)) v))
    (hfix : ∀ j, 0 < j → j < q → ∀ u, (τ ^ j) u = u → u = 1) (e : V)
    (he : ∀ v, f w v = v → ∃ c : ZMod p, v = c • e) : Nat.card V = p ^ q := by
  let act : N →* Module.End (ZMod p) V :=
    { toFun := fun g => AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' (f g) (fa g))
      map_one' := LinearMap.ext f1
      map_mul' := fun a b => LinearMap.ext (fm a b) }
  exact dim_prime hUc (act.comp ι) hcard hfree hq (act w) (by rw [← map_pow, hw, map_one]) τ hτ
    hfix e he

theorem free_card {S : Type} [Group S] [Finite S] {r : ℕ} (hr : r.Prime) (A U : Subgroup S)
    (hA : Nat.card A = r) (hn : ∀ a ∈ A, a ∈ normalizer (U : Set S))
    (hf : ∀ a ∈ A, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) :
    Nat.card U ≡ 1 [MOD r] := by
  have : Fact r.Prime := ⟨hr⟩
  let f : A →* normalizer (U : Set S) := Subgroup.inclusion hn
  let _ : MulAction A U := MulAction.compHom U ((normalizerMonoidHom U).comp f)
  have hs : ∀ (a : A) (u : U), ((a • u : U) : S) = a * u * (a : S)⁻¹ := fun _ _ => rfl
  have h := (IsPGroup.of_card (n := 1) (by rw [hA, pow_one]) : IsPGroup r A).card_modEq_card_fixedPoints
    (α := U)
  have h1 : MulAction.fixedPoints A U = {1} := by
    ext u
    rw [Set.mem_singleton_iff, MulAction.mem_fixedPoints]
    constructor
    · intro hu
      have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (hA ▸ hr.one_lt)
      obtain ⟨a, ha⟩ := exists_ne (1 : A)
      refine Subtype.ext (hf a a.2 (fun h => ha (Subtype.ext h)) u u.2 ?_)
      have := hs a u
      rw [hu a] at this
      exact (mul_inv_eq_iff_eq_mul.mp this.symm)
    · rintro rfl a
      apply Subtype.ext
      rw [hs]
      simp
  rwa [h1, Nat.card_coe_set_eq, Set.ncard_singleton] at h

/-- The order of `P`: the Frobenius group `U W` acts on `P`, `U` acts freely, and the fixed points
of `W` in `P` form a group of order `p`. -/
theorem card_P {S : Type} [Group S] [Finite S] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (P U W Z : Subgroup S) (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hPe : ∀ a ∈ P, a ^ p = 1)
    (hU : U ≠ ⊥) (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    (hUP : U ≤ normalizer (P : Set S))
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1)
    (hW : Nat.card W = q) (hWP : W ≤ normalizer (P : Set S)) (hWU : W ≤ normalizer (U : Set S))
    (hWf : ∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1)
    (hZ : Z = P ⊓ centralizer (W : Set S)) (hZc : Nat.card Z = p) : Nat.card P = p ^ q := by
  have hF : Fact p.Prime := ⟨hp⟩
  have hFq : Fact q.Prime := ⟨hq⟩
  let _ : CommGroup P :=
    { (inferInstance : Group P) with mul_comm := fun a b => Subtype.ext (hPc a a.2 b b.2) }
  let _ : Module (ZMod p) (Additive P) := AddCommGroup.zmodModule
    (fun x => Additive.toMul.injective (Subtype.ext (hPe _ (Additive.toMul x).2)))
  let act : normalizer (P : Set S) → Additive P → Additive P := fun g v =>
    Additive.ofMul (normalizerMonoidHom P g (Additive.toMul v))
  have hact : ∀ g v, ((Additive.toMul (act g v) : P) : S) = g * (Additive.toMul v : P) * (g : S)⁻¹ :=
    fun _ _ => rfl
  have hWn : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (hW ▸ hq.one_lt)
  have hZn : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp (hZc ▸ hp.one_lt)
  have hUn : Nontrivial U := (Subgroup.nontrivial_iff_ne_bot U).mpr hU
  obtain ⟨w, hw⟩ := exists_ne (1 : W)
  obtain ⟨z, hz⟩ := exists_ne (1 : Z)
  have hzP : (z : S) ∈ P := (hZ ▸ z.2 : (z : S) ∈ P ⊓ centralizer (W : Set S)).1
  have hVn : Nontrivial (Additive P) := by
    refine ⟨Additive.ofMul ⟨z, hzP⟩, 0, fun h => hz (Subtype.ext ?_)⟩
    exact congrArg (fun y : Additive P => ((Additive.toMul y : P) : S)) h
  have hwgen : ∀ x : W, x ∈ zpowers w := fun x => mem_zpowers_of_prime_card hW hw
  have hzgen : ∀ x : Z, x ∈ zpowers z := fun x => mem_zpowers_of_prime_card hZc hz
  have hwq : w ^ q = 1 := by rw [← hW]; exact pow_card_eq_one'
  have hdv : ¬ p ∣ Nat.card U := by
    intro hd
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' p hd
    have h1 := free_card hp (zpowers (u : S)) P (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hu])
      (fun a ha => hUP ((zpowers_le.mpr u.2) ha))
      (fun a ha h x hx => hfree a ((zpowers_le.mpr u.2) ha) h x hx)
    have h2 : p ∣ Nat.card P := by
      have h3 : Nat.card Z ∣ Nat.card P := Subgroup.card_dvd_of_le (hZ ▸ inf_le_left)
      rwa [hZc] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp
      (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h2))))
  let τ : MulAut U := (normalizerMonoidHom U (Subgroup.inclusion hWU w))⁻¹
  have hτ' : ∀ j u, (((τ ^ j) u : U) : S) = (w : S)⁻¹ ^ j * u * (w : S) ^ j := by
    intro j
    have h1 : τ ^ j = normalizerMonoidHom U (Subgroup.inclusion hWU (w⁻¹ ^ j)) := by
      rw [map_pow, map_pow, map_inv, map_inv]
    intro u
    rw [h1]
    change ((w⁻¹ ^ j : W) : S) * u * ((w⁻¹ ^ j : W) : S)⁻¹ = _
    simp
  have hmain := dim_act (p := p) (V := Additive P) (U := U)
    (fun a b => Subtype.ext (hUc a a.2 b b.2)) act
    (fun v => Additive.toMul.injective (Subtype.ext (by rw [hact]; simp)))
    (fun a b v => Additive.toMul.injective (Subtype.ext (by
      rw [hact, hact, hact, Subgroup.coe_mul]; group)))
    (fun a v w => Additive.toMul.injective (Subtype.ext (by
      rw [toMul_add, Subgroup.coe_mul, hact, hact, hact, toMul_add, Subgroup.coe_mul]; group)))
    (Subgroup.inclusion hUP) hdv
    (by
      intro u v huv hv
      by_contra hu
      refine hv (Additive.toMul.injective (Subtype.ext (hfree u u.2
        (fun h => hu (Subtype.ext h)) _ (Additive.toMul v).2 ?_)))
      have := hact (Subgroup.inclusion hUP u) v
      rw [huv] at this
      exact (mul_inv_eq_iff_eq_mul.mp this.symm))
    hq.pos (Subgroup.inclusion hWP w) (by rw [← map_pow, hwq, map_one]) τ
    (by
      intro u v
      refine Additive.toMul.injective (Subtype.ext ?_)
      have h1 := hτ' 1 u
      rw [pow_one, pow_one, pow_one] at h1
      change (u : S) * ((w : S) * (Additive.toMul v : P) * (w : S)⁻¹) * (u : S)⁻¹ =
        (w : S) * (((τ u : U) : S) * (Additive.toMul v : P) * ((τ u : U) : S)⁻¹) * (w : S)⁻¹
      rw [h1]
      group)
    (by
      intro j hj0 hjq u hu
      have h1 := hτ' j u
      rw [hu] at h1
      refine Subtype.ext (hWf ((w : S) ^ j) (W.pow_mem w.2 j) ?_ u u.2 ?_)
      · intro h
        have h2 : orderOf w = q := orderOf_eq_prime hwq hw
        have h3 : w ^ j = 1 := Subtype.ext h
        exact absurd (Nat.le_of_dvd hj0 (h2 ▸ orderOf_dvd_of_pow_eq_one h3)) (by omega)
      · nth_rewrite 1 [h1]
        rw [inv_pow]
        group)
    (Additive.ofMul ⟨z, hzP⟩)
    (by
      intro v hv
      have h1 := hact (Subgroup.inclusion hWP w) v
      rw [hv] at h1
      have h2 : (w : S) * (Additive.toMul v : P) = (Additive.toMul v : P) * w :=
        (mul_inv_eq_iff_eq_mul.mp h1.symm)
      have h3 : ((Additive.toMul v : P) : S) ∈ Z := by
        rw [hZ]
        refine ⟨(Additive.toMul v).2, mem_centralizer_iff.mpr ?_⟩
        intro x hx
        obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hwgen ⟨x, hx⟩)
        have h4 : x = (w : S) ^ k := by
          rw [← Subgroup.coe_zpow, hk]
        rw [h4]
        exact ((show Commute (w : S) _ from h2).zpow_left k)
      have h5 := hzgen ⟨_, h3⟩
      rw [← mem_powers_iff_mem_zpowers] at h5
      obtain ⟨k, hk⟩ := h5
      refine ⟨(k : ZMod p), Additive.toMul.injective (Subtype.ext ?_)⟩
      rw [Nat.cast_smul_eq_nsmul]
      have h6 := congrArg (Subtype.val) hk
      simp only [Subgroup.coe_pow] at h6
      rw [toMul_nsmul, Subgroup.coe_pow]
      exact h6.symm)
  exact hmain

/-- A subgroup of order `p ^ 2` through a given element. -/
theorem exists_B {S : Type} [Group S] [Finite S] {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n)
    (P : Subgroup S) (hP : Nat.card P = p ^ n) (hPe : ∀ a ∈ P, a ^ p = 1) (x : S) (hx : x ∈ P) :
    ∃ B ≤ P, x ∈ B ∧ Nat.card B = p ^ 2 := by
  have hF : Fact p.Prime := ⟨hp⟩
  let x' : P := ⟨x, hx⟩
  have hx' : x' ^ p = 1 := Subtype.ext (hPe x hx)
  have h1 : ∃ m ≤ 1, Nat.card (zpowers x') = p ^ m := by
    rw [Nat.card_zpowers]
    exact (Nat.dvd_prime_pow hp).mp (by rw [pow_one]; exact orderOf_dvd_of_pow_eq_one hx')
  obtain ⟨m, hm, hc⟩ := h1
  obtain ⟨K, hK, hle⟩ := Sylow.exists_subgroup_card_pow_prime_le p
    (show p ^ 2 ∣ Nat.card P from hP ▸ pow_dvd_pow p hn) (zpowers x') hc (by omega)
  refine ⟨K.map P.subtype, map_subtype_le K, ⟨x', hle (mem_zpowers x'), rfl⟩, ?_⟩
  rw [← hK]
  exact (Nat.card_congr (K.equivMapOfInjective _ P.subtype_injective).toEquiv).symm

/-- In a simple group a maximal subgroup that is not trivial is its own normalizer. -/
theorem norm_eq {S : Type} [Group S] [IsSimpleGroup S] {H M : Subgroup S} (hM : IsCoatom M)
    (h0 : H ≠ ⊥) (hH : H ≠ ⊤) (h : M ≤ normalizer (H : Set S)) : normalizer (H : Set S) = M := by
  rcases hM.le_iff.mp h with h1 | h1
  · have : H.Normal := normalizer_eq_top_iff.mp h1
    rcases this.eq_bot_or_eq_top with h2 | h2
    · exact absurd h2 h0
    · exact absurd h2 hH
  · exact h1

/-- **`P` is a trivial intersection set**, from the conclusion of the uniqueness theorem. -/
theorem tiP {S : Type} [Group S] [Finite S] [IsSimpleGroup S] {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (P : Subgroup S) (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hPe : ∀ a ∈ P, a ^ p = 1)
    (hP : Nat.card P = p ^ n) (hM : IsCoatom (normalizer (P : Set S)))
    (huniq : ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) :
    ∀ g, g ∉ normalizer (P : Set S) → ∀ x ∈ P, g * x * g⁻¹ ∈ P → x = 1 := by
  have hPn : P ≤ normalizer (P : Set S) := le_normalizer
  have key : ∀ x ∈ P, ∀ M : Subgroup S, IsCoatom M → P ≤ M → M = normalizer (P : Set S) := by
    intro x hx M hM' hle
    obtain ⟨B, hBP, -, hB⟩ := exists_B hp (by omega) P hP hPe x hx
    obtain ⟨N, -, hN⟩ := huniq p p P B hp hp hPc hPe (hP ▸ Nat.pow_le_pow_right hp.pos hn)
      (fun a ha b hb => hPc a (hBP ha) b (hBP hb)) (fun b hb => hPe b (hBP hb)) hB.ge
      (fun a ha => mem_centralizer_iff.mpr fun b hb => hPc b (hBP hb) a ha)
    rw [hN M ⟨hM', hBP.trans hle⟩, hN _ ⟨hM, hBP.trans hPn⟩]
  intro g hg x hx hgx
  by_contra hx1
  apply hg
  have hxc : centralizer {x} ≠ ⊤ := by
    intro h
    have h1 : x ∈ center S := by
      rw [mem_center_iff]
      intro y
      exact (mem_centralizer_singleton_iff.mp (h ▸ mem_top y : y ∈ centralizer {x}))
    have h2 : center S = ⊤ := by
      rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with h2 | h2
      · exact absurd (mem_bot.mp (h2 ▸ h1)) hx1
      · exact h2
    refine hM.1 (eq_top_iff.mpr fun y _ => ?_)
    rw [mem_normalizer_iff]
    intro z
    have h3 : y * z = z * y := (mem_center_iff.mp (h2 ▸ mem_top y : y ∈ center S) z).symm
    rw [h3, mul_inv_cancel_right]
  obtain ⟨M, hM', hle⟩ := (eq_top_or_exists_le_coatom (centralizer {x})).resolve_left hxc
  have hPx : P ≤ centralizer {x} := fun a ha => mem_centralizer_singleton_iff.mpr (hPc a ha x hx)
  have hcx : centralizer {x} ≤ normalizer (P : Set S) := key x hx M hM' (hPx.trans hle) ▸ hle
  let N' : Subgroup S := (normalizer (P : Set S)).map (MulAut.conj g).toMonoidHom
  have hN' : IsCoatom N' :=
    ((MulAut.conj g).mapSubgroup.isCoatom_iff (normalizer (P : Set S))).mpr hM
  have hPN : P ≤ N' := by
    intro a ha
    refine ⟨g⁻¹ * a * g, hcx (mem_centralizer_singleton_iff.mpr ?_), by simp; group⟩
    have h1 := hPc a ha _ hgx
    calc g⁻¹ * a * g * x = g⁻¹ * (a * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * x * g⁻¹) * a) * g := by rw [h1]
      _ = x * (g⁻¹ * a * g) := by group
  have h2 : N' = normalizer (P : Set S) := key x hx N' hN' hPN
  have h3 : g ∈ normalizer ((normalizer (P : Set S) : Subgroup S) : Set S) := by
    refine mem_normalizer_fintype fun y hy => ?_
    have : (MulAut.conj g) y ∈ N' := ⟨y, hy, rfl⟩
    rw [h2] at this
    simpa using this
  rwa [norm_eq hM (fun h => hx1 (mem_bot.mp (h ▸ hPn hx))) hM.1 le_normalizer] at h3

theorem card_sup {S : Type} [Group S] [Finite S] (A B : Subgroup S)
    (hAB : B ≤ normalizer (A : Set S)) (hd : ∀ a ∈ A, a ∈ B → a = 1) :
    Nat.card (A ⊔ B : Subgroup S) = Nat.card A * Nat.card B := by
  rw [← Nat.card_prod]
  refine (Nat.card_congr (Equiv.ofBijective (fun x : A × B =>
    (⟨x.1 * x.2, mul_mem (mem_sup_left x.1.2) (mem_sup_right x.2.2)⟩ : (A ⊔ B : Subgroup S)))
    ⟨?_, ?_⟩)).symm
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h1 : (a : S) * b = c * d := congrArg Subtype.val h
    have h2 : (c : S)⁻¹ * a = d * (b : S)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, h1, inv_mul_cancel_left]
    have h3 : (c : S)⁻¹ * a = 1 := hd _ (A.mul_mem (A.inv_mem c.2) a.2)
      (h2 ▸ B.mul_mem d.2 (B.inv_mem b.2))
    rw [h3] at h2
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp h3).symm)
      (Subtype.ext (mul_inv_eq_one.mp h2.symm).symm)
  · rintro ⟨x, hx⟩
    have h1 : x ∈ ((A ⊔ B : Subgroup S) : Set S) := hx
    rw [coe_mul_of_right_le_normalizer_left A B hAB] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩

/-- The order of the product `P U W`. -/
theorem card_PUW {S : Type} [Group S] [Finite S] {q : ℕ} (P U W : Subgroup S)
    (hP : P ≠ ⊥) (hU : U ≠ ⊥) (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    (hUP : U ≤ normalizer (P : Set S))
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1)
    (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a)
    (hW : Nat.card W = q) (hWP : W ≤ normalizer (P : Set S)) (hWU : W ≤ normalizer (U : Set S))
    (hWf : ∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) :
    Nat.card (P ⊔ U ⊔ W : Subgroup S) = Nat.card P * Nat.card U * q := by
  obtain ⟨x, hx, hx1⟩ := P.bot_or_exists_ne_one.resolve_left hP
  obtain ⟨u, hu, hu1⟩ := U.bot_or_exists_ne_one.resolve_left hU
  have hPU : ∀ a ∈ P, a ∈ U → a = 1 := by
    intro a ha haU
    by_contra h
    exact hx1 (hfree a haU h x hx (hPc a ha x hx))
  have hPUW : W ≤ normalizer ((P ⊔ U : Subgroup S) : Set S) := by
    intro w hw
    refine mem_normalizer_fintype fun y hy => ?_
    have h1 : y ∈ ((P ⊔ U : Subgroup S) : Set S) := hy
    rw [coe_mul_of_right_le_normalizer_left P U hUP] at h1
    obtain ⟨a, ha, b, hb, rfl⟩ := h1
    have h2 : w * (a * b) * w⁻¹ = (w * a * w⁻¹) * (w * b * w⁻¹) := by group
    change w * (a * b) * w⁻¹ ∈ P ⊔ U
    rw [h2]
    exact mul_mem (mem_sup_left ((mem_normalizer_iff.mp (hWP hw) a).mp ha))
      (mem_sup_right ((mem_normalizer_iff.mp (hWU hw) b).mp hb))
  rw [card_sup _ _ hPUW, card_sup _ _ hUP hPU, hW]
  -- `W` does not meet `P U`
  intro w hw hwW
  by_contra hw1
  have h1 : w ∈ ((P ⊔ U : Subgroup S) : Set S) := hw
  rw [coe_mul_of_right_le_normalizer_left P U hUP] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  change a * b = w at hab
  have h2 : w * u * w⁻¹ * u⁻¹ ∈ U :=
    U.mul_mem ((mem_normalizer_iff.mp (hWU hwW) u).mp hu) (U.inv_mem hu)
  have h3 : w * u * w⁻¹ * u⁻¹ ∈ P := by
    have h4 : w * u * w⁻¹ * u⁻¹ = a * (u * a⁻¹ * u⁻¹) := by
      have h5 := hUc b hb u hu
      calc w * u * w⁻¹ * u⁻¹ = a * (b * u) * b⁻¹ * a⁻¹ * u⁻¹ := by rw [← hab]; group
        _ = a * (u * b) * b⁻¹ * a⁻¹ * u⁻¹ := by rw [h5]
        _ = a * (u * a⁻¹ * u⁻¹) := by group
    rw [h4]
    exact P.mul_mem ha ((mem_normalizer_iff.mp (hUP hu) a⁻¹).mp (P.inv_mem ha))
  exact hu1 (hWf w hwW hw1 u hu (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (hPU _ h3 h2))))

theorem geom_mul {p : ℕ} (_ : 2 ≤ p) (q : ℕ) : (p - 1) * ((p ^ q - 1) / (p - 1)) = p ^ q - 1 :=
  Nat.mul_div_cancel' (by simpa using Nat.sub_dvd_pow_sub_pow p 1 q)

theorem geom_d {p q d : ℕ} (hp : 2 ≤ p) (hd : d ∣ p - 1) : (p ^ q - 1) / (p - 1) ≡ q [MOD d] := by
  rw [← Nat.geomSum_eq hp]
  have h1 : p ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' (by omega)).mpr hd).symm
  have : ∀ n, ∑ i ∈ Finset.range n, p ^ i ≡ n [MOD d] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (by simpa using h1.pow n)
  exact this q

theorem geom_big {p : ℕ} (hp : 3 ≤ p) {q : ℕ} (hq : 3 ≤ q) :
    (p - 1) * (2 * q) < (p ^ q - 1) / (p - 1) := by
  rw [← Nat.geomSum_eq (by omega : 2 ≤ p)]
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  induction q, hq using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    nlinarith [sq_nonneg ((r : ℤ) - 2), sq_nonneg (r - 2), Nat.mul_le_mul (show 2 ≤ r by omega) (show 2 ≤ r by omega)]
  | succ q hq ih =>
    have h1 : ∑ i ∈ Finset.range (q + 1), (r + 1) ^ i =
        (r + 1) * ∑ i ∈ Finset.range q, (r + 1) ^ i + 1 := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      simp only [pow_succ']
    rw [h1]
    have h2 : 3 * ∑ i ∈ Finset.range q, (r + 1) ^ i ≤ (r + 1) * ∑ i ∈ Finset.range q, (r + 1) ^ i :=
      Nat.mul_le_mul_right _ hp
    have h3 : r * (2 * (q + 1)) ≤ 3 * (r * (2 * q)) := by nlinarith
    omega

/-- A prime divisor of `(p ^ q - 1) / (p - 1)` is `q` (and then `q ∣ p - 1`) or more than `2 q`. -/
theorem prime_dvd_geom {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hr : r.Prime)
    (h : r ∣ (p ^ q - 1) / (p - 1)) : (r = q ∧ q ∣ p - 1) ∨ 2 * q < r := by
  have hF : Fact r.Prime := ⟨hr⟩
  have h1 : r ∣ p ^ q - 1 := geom_mul hp.two_le q ▸ h.mul_left _
  have h2 : (p : ZMod r) ^ q = 1 := by
    have h3 : ((p ^ q - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)] at h3
    push_cast at h3
    exact sub_eq_zero.mp h3
  rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one h2) with h3 | h3
  · left
    have h4 : ((p - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub hp.one_le, orderOf_eq_one_iff.mp h3]
      simp
    have h5 := (ZMod.natCast_eq_zero_iff _ _).mp h4
    have h6 : r ∣ q := (Nat.modEq_zero_iff_dvd.mp
      ((geom_d hp.two_le h5).symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))
    have h7 := (Nat.prime_dvd_prime_iff_eq hr hq).mp h6
    exact ⟨h7, h7 ▸ h5⟩
  · right
    have hp0 : (p : ZMod r) ≠ 0 := by
      intro h4
      rw [h4, zero_pow hq.ne_zero] at h2
      exact zero_ne_one h2
    have h4 : q ∣ r - 1 := h3 ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp0)
    obtain ⟨t, ht⟩ := h4
    have hr2 := hr.two_le
    have ht0 : t ≠ 0 := by rintro rfl; omega
    have ht1 : t ≠ 1 := by
      rintro rfl
      have h5 : Odd q := hq.odd_of_ne_two (by omega)
      have h6 : Odd r := hr.odd_of_ne_two (by omega)
      obtain ⟨a, ha⟩ := h5
      obtain ⟨b, hb⟩ := h6
      omega
    have : q * 2 ≤ q * t := Nat.mul_le_mul_left q (by omega)
    omega

theorem index_cases {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : 3 ≤ q) (hm : 0 < m)
    (hd : m ∣ (p ^ q - 1) / (p - 1)) (hb : (p ^ q - 1) / (p - 1) ≤ m * (2 * q))
    (hN : (p ^ q - 1) / (p - 1) ≠ 0) :
    m = (p ^ q - 1) / (p - 1) ∨ q ∣ p - 1 ∧ m * q = (p ^ q - 1) / (p - 1) := by
  obtain ⟨k, hk⟩ := hd
  have hkb : k ≤ 2 * q := Nat.le_of_mul_le_mul_left (hk ▸ hb) hm
  have hk0 : k ≠ 0 := by rintro rfl; exact hN (by simpa using hk)
  have hpr : ∀ r, r.Prime → r ∣ k → r = q ∧ q ∣ p - 1 := by
    intro r hr hrk
    rcases prime_dvd_geom hp hq hq3 hr (hk ▸ hrk.mul_left m) with h | h
    · exact h
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hrk
      omega
  by_cases hk1 : k = 1
  · left; rw [hk, hk1, mul_one]
  · right
    obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
    obtain ⟨rfl, hqp⟩ := hpr r hr hrk
    refine ⟨hqp, ?_⟩
    obtain ⟨j, rfl⟩ := hrk
    have hj : j ≤ 2 := by
      by_contra h
      have : r * 3 ≤ r * j := Nat.mul_le_mul_left r (by omega)
      omega
    interval_cases j
    · simp at hk0
    · rw [hk, mul_one]
    · have := (hpr 2 Nat.prime_two (dvd_mul_left 2 r)).1
      omega

/-- An additive map of an `𝔽_p`-space with `f ^ p = f` has an eigenvector. -/
theorem eigen {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    [Nontrivial V] (f : V → V) (fa : ∀ v w, f (v + w) = f v + f w) (hf : ∀ v, f^[p] v = f v) :
    ∃ v ≠ 0, ∃ c : ℕ, f v = c • v := by
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let F : Module.End (ZMod p) V := AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' f fa)
  have hF : ∀ v, F v = f v := fun _ => rfl
  have h1 : Polynomial.aeval F (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero]
    refine LinearMap.ext fun v => ?_
    rw [Module.End.pow_apply]
    exact hf v
  have h2 : (Polynomial.X ^ p - Polynomial.X : Polynomial (ZMod p)).Splits := by
    have := FiniteField.splits_X_pow_card_sub_X (K := ZMod p) p
    simpa using this
  have h3 : (minpoly (ZMod p) F).Splits := h2.of_dvd
    (FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (Fact.out : p.Prime).one_lt) (minpoly.dvd _ _ h1)
  obtain ⟨c, hc⟩ := h3.exists_eval_eq_zero (minpoly.degree_pos (Algebra.IsIntegral.isIntegral F)).ne'
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hc).exists_hasEigenvector
  refine ⟨v, hv.2, c.val, ?_⟩
  rw [← hF, hv.apply_eq_smul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- A group that acts freely on a group has order that divides `|X| - 1`. -/
theorem free_dvd {S : Type} [Group S] [Finite S] (U X : Subgroup S)
    (hn : U ≤ normalizer (X : Set S))
    (hf : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ X, u * x = x * u → x = 1) : Nat.card U ∣ Nat.card X - 1 := by
  classical
  have hmem : ∀ (u : U) (x : {x : X // x ≠ 1}), (u : S) * (x.1 : S) * (u : S)⁻¹ ∈ X := fun u x =>
    (mem_normalizer_iff.mp (hn u.2) _).mp x.1.2
  let _ : MulAction U {x : X // x ≠ 1} :=
    { smul := fun u x => ⟨⟨u * x.1 * (u : S)⁻¹, hmem u x⟩, fun h => x.2 (Subtype.ext (by
        have h1 : (u : S) * (x.1 : S) * (u : S)⁻¹ = 1 := congrArg Subtype.val h
        simpa using h1))⟩
      one_smul := fun x => Subtype.ext (Subtype.ext (by
        change ((1 : U) : S) * (x.1 : S) * ((1 : U) : S)⁻¹ = x.1
        simp))
      mul_smul := fun a b x => Subtype.ext (Subtype.ext (by
        change ((a * b : U) : S) * (x.1 : S) * ((a * b : U) : S)⁻¹ =
          a * (b * (x.1 : S) * (b : S)⁻¹) * (a : S)⁻¹
        rw [Subgroup.coe_mul]; group)) }
  have hstab : ∀ x : {x : X // x ≠ 1}, MulAction.stabilizer U x = ⊥ := by
    intro x
    rw [Subgroup.eq_bot_iff_forall]
    intro u hu
    by_contra hu1
    have h1 : (u : S) * (x.1 : S) * (u : S)⁻¹ = x.1 :=
      congrArg (fun y : {x : X // x ≠ 1} => (y.1 : S)) (MulAction.mem_stabilizer_iff.mp hu)
    exact x.2 (Subtype.ext (hf u u.2 (fun h => hu1 (Subtype.ext h)) _ x.1.2
      (mul_inv_eq_iff_eq_mul.mp h1)))
  have h2 := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab)
  rw [Nat.card_prod] at h2
  have h3 : Nat.card {x : X // x ≠ 1} = Nat.card X - 1 := by
    have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  rw [← h3, h2]
  exact dvd_mul_left _ _

/-- **The order of `U`** up to a factor `q`, from the estimate that its index in the group of
elements of norm one is at most `2 q`. -/
theorem order_U {S : Type} [Group S] [Finite S] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (P U W : Subgroup S)
    (hPc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hPe : ∀ a ∈ P, a ^ p = 1) (hP : Nat.card P = p ^ q)
    (hUc : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a) (hUP : U ≤ normalizer (P : Set S))
    (hfree : ∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1)
    (hW : Nat.card W = q) (hWP : W ≤ normalizer (P : Set S)) (hWU : W ≤ normalizer (U : Set S))
    (hWf : ∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1)
    (hb : (p ^ q - 1) / (p - 1) ≤ Nat.card U * (2 * q)) :
    Nat.card U = (p ^ q - 1) / (p - 1) ∨
      q ∣ p - 1 ∧ Nat.card U * q = (p ^ q - 1) / (p - 1) := by
  have hF : Fact p.Prime := ⟨hp⟩
  have hbig := geom_big hp3 hq3
  have hPn : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp
    (hP ▸ Nat.one_lt_pow hq.ne_zero hp.one_lt)
  obtain ⟨x0, hx0⟩ := exists_ne (1 : P)
  -- `P` is irreducible
  have irr : ∀ X ≤ P, U ≤ normalizer (X : Set S) → X ≠ ⊥ → X = P := by
    intro X hX hUX hX0
    obtain ⟨a, haq, ha⟩ := (Nat.dvd_prime_pow hp).mp (hP ▸ card_dvd_of_le hX)
    rcases haq.eq_or_lt with h | h
    · exact Subgroup.eq_of_le_of_card_ge hX (by rw [ha, hP, h])
    · exfalso
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [pow_zero] at ha
        exact hX0 (Subgroup.card_eq_one.mp ha)
      have h1 := free_dvd U X hUX (fun u hu h1 x hx => hfree u hu h1 x (hX hx))
      have h2 := free_dvd U P hUP hfree
      rw [ha] at h1
      rw [hP] at h2
      have h3 := Nat.dvd_gcd h1 h2
      have h4 : Nat.gcd a q = 1 := (Nat.coprime_of_lt_prime ha0 h hq).symm ▸ rfl
      rw [Nat.pow_sub_one_gcd_pow_sub_one, h4, pow_one] at h3
      have h5 := Nat.le_of_dvd (by omega) h3
      have h6 := Nat.mul_le_mul_right (2 * q) h5
      omega
  -- the order of `U` is prime to `p - 1`
  have hcop : (Nat.card U).Coprime (p - 1) := by
    refine Nat.Coprime.symm (Nat.coprime_of_dvd fun l hl hlp hlU => ?_)
    have hFl : Fact l.Prime := ⟨hl⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' l hlU
    have hu1 : u ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hu
      exact hl.one_lt.ne hu
    have hupow : u ^ p = u := by
      obtain ⟨t, ht⟩ := hlp
      have h1 : p = l * t + 1 := by have := hp.pos; omega
      rw [h1, pow_succ, pow_mul, ← hu, pow_orderOf_eq_one, one_pow, one_mul]
    have hmem : ∀ x : P, (u : S) * x * (u : S)⁻¹ ∈ P := fun x =>
      (mem_normalizer_iff.mp (hUP u.2) _).mp x.2
    obtain ⟨x, hx, c, hc⟩ : ∃ x : P, x ≠ 1 ∧ ∃ c : ℕ, (u : S) * x * (u : S)⁻¹ = (x : S) ^ c := by
      let _ : CommGroup P :=
        { (inferInstance : Group P) with mul_comm := fun a b => Subtype.ext (hPc a a.2 b b.2) }
      let _ : Module (ZMod p) (Additive P) := AddCommGroup.zmodModule
        (fun x => Additive.toMul.injective (Subtype.ext (hPe _ (Additive.toMul x).2)))
      let f : Additive P → Additive P := fun v => Additive.ofMul ⟨_, hmem (Additive.toMul v)⟩
      have hfv : ∀ v, ((Additive.toMul (f v) : P) : S) = u * (Additive.toMul v : P) * (u : S)⁻¹ :=
        fun _ => rfl
      have hit : ∀ n v, ((Additive.toMul (f^[n] v) : P) : S) =
          (u : S) ^ n * (Additive.toMul v : P) * ((u : S) ^ n)⁻¹ := by
        intro n
        induction n with
        | zero => intro v; simp
        | succ n ih =>
          intro v
          rw [Function.iterate_succ_apply', hfv, ih, pow_succ']
          group
      obtain ⟨v, hv, c, hc⟩ := eigen (p := p) f
        (fun v w => Additive.toMul.injective (Subtype.ext (by
          rw [toMul_add, Subgroup.coe_mul, hfv, hfv, hfv, toMul_add, Subgroup.coe_mul]; group)))
        (fun v => Additive.toMul.injective (Subtype.ext (by
          rw [hit, hfv, ← Subgroup.coe_pow, hupow])))
      refine ⟨Additive.toMul v, fun h => hv (Additive.toMul.injective h), c, ?_⟩
      rw [← hfv, hc, toMul_nsmul, Subgroup.coe_pow]
    -- the eigenspace is all of `P`
    let X : Subgroup S :=
      { carrier := {y | y ∈ P ∧ (u : S) * y * (u : S)⁻¹ = y ^ c}
        one_mem' := ⟨P.one_mem, by simp⟩
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨P.mul_mem ha hb, ?_⟩
          rw [(show Commute a b from hPc a ha b hb).mul_pow, ← ha', ← hb']
          group
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          refine ⟨P.inv_mem ha, ?_⟩
          rw [inv_pow, ← ha']
          group }
    have hX : ∀ y, y ∈ X ↔ y ∈ P ∧ (u : S) * y * (u : S)⁻¹ = y ^ c := fun _ => Iff.rfl
    have hXP : X = P := by
      refine irr X (fun y hy => ((hX y).mp hy).1) ?_ ?_
      · intro v hv
        refine mem_normalizer_fintype fun y hy => ?_
        obtain ⟨h1, h2⟩ := (hX y).mp hy
        refine (hX _).mpr ⟨(mem_normalizer_iff.mp (hUP hv) _).mp h1, ?_⟩
        have h3 := hUc u u.2 v hv
        rw [conj_pow, ← h2]
        calc (u : S) * (v * y * v⁻¹) * (u : S)⁻¹ = (u * v) * y * (u * v)⁻¹ := by group
          _ = (v * u) * y * (v * u)⁻¹ := by rw [h3]
          _ = v * (u * y * (u : S)⁻¹) * v⁻¹ := by group
      · intro h
        have h1 : (x : S) ∈ X := (hX _).mpr ⟨x.2, hc⟩
        rw [h] at h1
        exact hx (Subtype.ext (mem_bot.mp h1))
    -- so `u` commutes with `W`
    have hWn : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (hW ▸ hq.one_lt)
    obtain ⟨w, hw⟩ := exists_ne (1 : W)
    have hall : ∀ y ∈ P, (u : S) * y * (u : S)⁻¹ = y ^ c := fun y hy =>
      ((hX y).mp (hXP ▸ hy)).2
    have h1 : (w : S) * u * (w : S)⁻¹ ∈ U := (mem_normalizer_iff.mp (hWU w.2) _).mp u.2
    have h2 : ((w : S) * u * (w : S)⁻¹)⁻¹ * u = 1 := by
      by_contra hne
      refine hx0 (Subtype.ext (hfree _ (U.mul_mem (U.inv_mem h1) u.2) hne x0 x0.2 ?_))
      have h3 : (w : S)⁻¹ * x0 * w ∈ P := by
        have := (mem_normalizer_iff.mp (inv_mem (hWP w.2)) (x0 : S)).mp x0.2
        rwa [inv_inv] at this
      have h4 : (w : S) * u * (w : S)⁻¹ * x0 * ((w : S) * u * (w : S)⁻¹)⁻¹ = (x0 : S) ^ c := by
        calc _ = (w : S) * (u * ((w : S)⁻¹ * x0 * w) * (u : S)⁻¹) * (w : S)⁻¹ := by group
          _ = (w : S) * ((w : S)⁻¹ * x0 * w) ^ c * (w : S)⁻¹ := by rw [hall _ h3]
          _ = ((w : S) * ((w : S)⁻¹ * x0 * w) * (w : S)⁻¹) ^ c := (conj_pow).symm
          _ = (x0 : S) ^ c := by congr 1; group
      rw [← hall x0 x0.2] at h4
      calc ((w : S) * u * (w : S)⁻¹)⁻¹ * u * x0
          = ((w : S) * u * (w : S)⁻¹)⁻¹ * (u * x0 * (u : S)⁻¹) * u := by group
        _ = ((w : S) * u * (w : S)⁻¹)⁻¹ *
            ((w : S) * u * (w : S)⁻¹ * x0 * ((w : S) * u * (w : S)⁻¹)⁻¹) * u := by rw [h4]
        _ = x0 * (((w : S) * u * (w : S)⁻¹)⁻¹ * u) := by group
    have h5 : (w : S) * u = u * w := by
      have h6 := inv_mul_eq_one.mp h2
      exact mul_inv_eq_iff_eq_mul.mp h6
    exact hu1 (Subtype.ext (hWf w w.2 (fun h => hw (Subtype.ext h)) u u.2 h5))
  have hd : Nat.card U ∣ (p ^ q - 1) / (p - 1) := by
    have h2 := free_dvd U P hUP hfree
    rw [hP, ← geom_mul hp.two_le q] at h2
    exact hcop.dvd_of_dvd_mul_left h2
  exact index_cases hp hq hq3 Nat.card_pos hd hb (by omega)

/-- **The pair of maximal subgroups** in a minimal simple group of odd order that satisfies the
conclusion of the uniqueness theorem. Index `true` is for `P`, `U`, `W₁`; index `false` is for `Q`,
`V`, `W₂`. The product `P U W₁` is maximal, `P` is elementary abelian, `U` is abelian and acts
freely on `P`, `W₁` has prime order and acts freely on `U`, and `C_P(W₁) = W₂` has prime order.
Each maximal subgroup that is not conjugate to one of the pair is a Frobenius group. There is no
claim on the orders of `P` and `U`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∃ (p : Bool → ℕ) (P U W : Bool → Subgroup S), p false ≠ p true ∧
    (∀ i, (p i).Prime ∧ (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    U i ≠ ⊥ ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧ U i ≤ normalizer (P i : Set S) ∧
    (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p !i ∧ W i ≤ normalizer (P i : Set S) ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧
    W (!i) = P i ⊓ centralizer (W i : Set S) ∧ IsCoatom (P i ⊔ U i ⊔ W i) ∧
    ¬ normalizer (U i : Set S) ≤ P i ⊔ U i ⊔ W i) ∧
    (P true ⊔ U true ⊔ W true) ⊓ (P false ⊔ U false ⊔ W false) = W true ⊔ W false ∧
    ∀ M : Subgroup S, IsCoatom M →
    (∃ i g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ P i ⊔ U i ⊔ W i) ∨
    ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
      ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K

/-- **The estimate for `V`** (`q < p`): the order of `V` is at least `(q ^ p - 1) / (q - 1)`
divided by `2 p`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  ∀ (p : Bool → ℕ) (P U W : Bool → Subgroup S), p false < p true →
    (∀ i, (p i).Prime ∧ (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    Nat.card (P i) = p i ^ p !i ∧ U i ≠ ⊥ ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧
    U i ≤ normalizer (P i : Set S) ∧ (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p !i ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧
    W (!i) = P i ⊓ centralizer (W i : Set S) ∧ IsCoatom (normalizer (P i : Set S)) ∧
    normalizer (P i : Set S) = P i ⊔ U i ⊔ W i ∧
    ¬ normalizer (U i : Set S) ≤ normalizer (P i : Set S) ∧
    ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1) →
    normalizer (P true : Set S) ⊓ normalizer (P false : Set S) = W true ⊔ W false →
    (∀ M : Subgroup S, IsCoatom M →
    (∃ i g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P i : Set S)) ∨
    ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
      ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) →
    (p false ^ p true - 1) / (p false - 1) ≤ Nat.card (U false) * (2 * p true)

/-- **The estimate for `U`** (`q < p`): the order of `U` is at least `(p ^ q - 1) / (p - 1)`
divided by `2 q`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  ∀ (p : Bool → ℕ) (P U W : Bool → Subgroup S), p false < p true →
    (∀ i, (p i).Prime ∧ (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    Nat.card (P i) = p i ^ p !i ∧ U i ≠ ⊥ ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧
    U i ≤ normalizer (P i : Set S) ∧ (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p !i ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧
    W (!i) = P i ⊓ centralizer (W i : Set S) ∧ IsCoatom (normalizer (P i : Set S)) ∧
    normalizer (P i : Set S) = P i ⊔ U i ⊔ W i ∧
    ¬ normalizer (U i : Set S) ≤ normalizer (P i : Set S) ∧
    ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1) →
    normalizer (P true : Set S) ⊓ normalizer (P false : Set S) = W true ⊔ W false →
    (∀ M : Subgroup S, IsCoatom M →
    (∃ i g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P i : Set S)) ∨
    ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
      ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) →
    (p true ^ p false - 1) / (p true - 1) ≤ Nat.card (U true) * (2 * p false)

theorem main : H1 → H2 → H3 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 S _ _ _ hodd hsol hloc hx huniq
  obtain ⟨p, P, U, W, hne, hside, hinf, hM⟩ := h1 S hodd hsol hloc hx huniq
  wlog hlt : p false < p true generalizing p P U W with H
  · refine H (fun i => p !i) (fun i => P !i) (fun i => U !i) (fun i => W !i) hne.symm
      (fun i => hside !i) ?_ ?_ (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
    · change (P false ⊔ U false ⊔ W false) ⊓ (P true ⊔ U true ⊔ W true) = W false ⊔ W true
      rw [inf_comm, hinf, sup_comm]
    · intro M hMc
      rcases hM M hMc with ⟨i, g, h⟩ | h
      · refine Or.inl ⟨!i, g, ?_⟩
        simpa only [Bool.not_not] using h
      · exact Or.inr h
  have hprime : ∀ i, (p i).Prime := fun i => (hside i).1
  have hthree : ∀ i, 3 ≤ p i := by
    intro i
    obtain ⟨-, -, -, -, -, -, -, hW, -⟩ := hside !i
    rw [Bool.not_not] at hW
    have h3 : Odd (p i) := hW ▸ hodd.of_dvd_nat (card_subgroup_dvd_card (W !i))
    have h4 := (hprime i).two_le
    rcases h4.eq_or_lt with h5 | h5
    · rw [← h5] at h3; exact absurd h3 (by decide)
    · exact h5
  have key : ∀ i, Nat.card (P i) = p i ^ p !i ∧ normalizer (P i : Set S) = P i ⊔ U i ⊔ W i ∧
      Nat.card (normalizer (P i : Set S)) = Nat.card (P i) * Nat.card (U i) * p !i ∧
      ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1 := by
    intro i
    obtain ⟨hp, hPc, hPe, hU, hUc, hUP, hfree, hW, hWP, hWU, hWf, hZ, hco, -⟩ := hside i
    have hZc : Nat.card (W !i) = p i := by
      have := (hside !i).2.2.2.2.2.2.2.1
      rwa [Bool.not_not] at this
    have hc := card_P hp (hprime !i) (P i) (U i) (W i) (W !i) hPc hPe hU hUc hUP hfree hW hWP hWU
      hWf hZ hZc
    have hPb : P i ≠ ⊥ := by
      intro h
      rw [h, card_bot] at hc
      exact absurd hc (Nat.one_lt_pow (hprime !i).ne_zero hp.one_lt).ne
    have hPt : P i ≠ ⊤ := fun h => hco.1 (top_le_iff.mp (h ▸ le_sup_left.trans le_sup_left))
    have hN := norm_eq hco hPb hPt (sup_le (sup_le le_normalizer hUP) hWP)
    refine ⟨hc, hN, ?_, tiP hp (hthree !i) (P i) hPc hPe hc (hN ▸ hco) huniq⟩
    rw [hN]
    exact card_PUW (P i) (U i) (W i) hPb hU hUc hUP hfree hPc hW hWP hWU hWf
  have hinf' : normalizer (P true : Set S) ⊓ normalizer (P false : Set S) = W true ⊔ W false := by
    rw [(key true).2.1, (key false).2.1, hinf]
  have hM' : ∀ M : Subgroup S, IsCoatom M →
      (∃ i g, ∀ x, x ∈ M ↔ g * x * g⁻¹ ∈ normalizer (P i : Set S)) ∨
      ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
        ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K := by
    intro M hMc
    rcases hM M hMc with ⟨i, g, h⟩ | h
    · exact Or.inl ⟨i, g, by rw [(key i).2.1]; exact h⟩
    · exact Or.inr h
  have hE : ∀ i, (p i).Prime ∧ (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    Nat.card (P i) = p i ^ p !i ∧ U i ≠ ⊥ ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧
    U i ≤ normalizer (P i : Set S) ∧ (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p !i ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧
    W (!i) = P i ⊓ centralizer (W i : Set S) ∧ IsCoatom (normalizer (P i : Set S)) ∧
    normalizer (P i : Set S) = P i ⊔ U i ⊔ W i ∧
    ¬ normalizer (U i : Set S) ≤ normalizer (P i : Set S) ∧
    ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1 := by
    intro i
    obtain ⟨hp, hPc, hPe, hU, hUc, hUP, hfree, hW, hWP, hWU, hWf, hZ, hco, hNU⟩ := hside i
    obtain ⟨k1, k2, -, k4⟩ := key i
    exact ⟨hp, hPc, hPe, k1, hU, hUc, hUP, hfree, hW, hWU, hWf, hZ, k2 ▸ hco, k2,
      k2 ▸ hNU, k4⟩
  have bd : ∀ i, (p i ^ p (!i) - 1) / (p i - 1) ≤ Nat.card (U i) * (2 * p !i) →
      Nat.card (U i) = (p i ^ p (!i) - 1) / (p i - 1) ∨
        p (!i) ∣ p i - 1 ∧ Nat.card (U i) * p (!i) = (p i ^ p (!i) - 1) / (p i - 1) := by
    intro i hb
    obtain ⟨hp, hPc, hPe, hU, hUc, hUP, hfree, hW, hWP, hWU, hWf, -⟩ := hside i
    exact order_U hp (hprime !i) (hthree i) (hthree !i) (P i) (U i) (W i) hPc hPe (key i).1 hUc hUP
      hfree hW hWP hWU hWf hb
  have hUt := bd true (h3 S hodd hsol p P U W hlt hE hinf' hM')
  have hUf : Nat.card (U false) = (p false ^ p true - 1) / (p false - 1) := by
    rcases bd false (h2 S hodd hsol p P U W hlt hE hinf' hM') with h | ⟨h, -⟩
    · exact h
    · -- `p` does not divide `q - 1`, because `q < p`
      exfalso
      have h5 := Nat.le_of_dvd (by have := hthree false; omega) h
      simp only [Bool.not_false] at h5
      omega
  have hS : ∀ i, (∀ a ∈ P i, ∀ b ∈ P i, a * b = b * a) ∧ (∀ a ∈ P i, a ^ p i = 1) ∧
    Nat.card (P i) = p i ^ p (!i) ∧ (∀ a ∈ U i, ∀ b ∈ U i, a * b = b * a) ∧
    U i ≤ normalizer (P i : Set S) ∧ (∀ u ∈ U i, u ≠ 1 → ∀ x ∈ P i, u * x = x * u → x = 1) ∧
    Nat.card (W i) = p (!i) ∧ W i ≤ normalizer (U i : Set S) ∧
    (∀ a ∈ W i, a ≠ 1 → ∀ u ∈ U i, a * u = u * a → u = 1) ∧ W (!i) ≤ P i ∧
    IsCoatom (normalizer (P i : Set S)) ∧
    Nat.card (normalizer (P i : Set S)) = Nat.card (P i) * Nat.card (U i) * p (!i) ∧
    ¬ normalizer (U i : Set S) ≤ normalizer (P i : Set S) ∧
    ∀ g, g ∉ normalizer (P i : Set S) → ∀ x ∈ P i, g * x * g⁻¹ ∈ P i → x = 1 := by
    intro i
    obtain ⟨hp, hPc, hPe, hU, hUc, hUP, hfree, hW, hWP, hWU, hWf, hZ, hco, hNU⟩ := hside i
    obtain ⟨k1, k2, k3, k4⟩ := key i
    exact ⟨hPc, hPe, k1, hUc, hUP, hfree, hW, hWU, hWf, hZ ▸ inf_le_left, k2 ▸ hco, k3,
      k2 ▸ hNU, k4⟩
  intro N Side
  refine ⟨p true, p false, P true, U true, P false, U false, W true, W false, hprime true,
    hprime false, hlt, hS true, hS false, ?_, hinf', hUt, hUf, ?_⟩
  · intro a ha b hb
    have h4 : b ∈ P true ⊓ centralizer (W true : Set S) :=
      (hside true).2.2.2.2.2.2.2.2.2.2.2.1 ▸ hb
    exact mem_centralizer_iff.mp h4.2 a ha
  · intro M hMc
    rcases hM' M hMc with ⟨i, g, h⟩ | h
    · cases i
      · exact Or.inr (Or.inl ⟨g, h⟩)
      · exact Or.inl ⟨g, h⟩
    · exact Or.inr (Or.inr h)

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
