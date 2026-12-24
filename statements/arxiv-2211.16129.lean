import Mathlib

/-!
# Fiber characterization for Peskine sixfolds in the divisor D^{1,6,10}

Source: https://arxiv.org/abs/2211.16129 ("Rationality of Peskine varieties"),
Lemma `lemma_fiber_T` in `main.tex`.

Let $V$ be a 10-dimensional vector space with a flag $V_1 \subset V_6 \subset U_7 \subset V$
of dimensions $1, 6, 7$, and let $\sigma \in \bigwedge^3 V^\vee$ satisfy $\sigma(V_1, V_6, V) = 0$
such that $\omega := \sigma_{V_1}|_{V/V_6}$ is non-degenerate and $[V_1]$ is the unique point
with $\operatorname{rank}(\sigma_{[V_1]}) \le 4$. Let $U_7^\perp = \{x \in V \mid
\forall v_1 \in V_1, \forall u \in U_7, \sigma(v_1, u, x) = 0\}$. For any line
$l = K e \subset U_7$ with $l \not\subset V_6$, define the descended alternating bilinear forms
$\sigma_l$ on $V/l$ and $\sigma'_{U_7}(l)$ on $U_7^\perp / (l + V_1)$. Then
$\operatorname{rank}(\sigma_l) \le 6$ (equivalently, $l \in T^0_{U_7}$) if and only if
$\operatorname{rank}(\sigma'_{U_7}(l)) = 4$.

Conventions: $\sigma \in \bigwedge^3 V^\vee$ is represented as `AlternatingMap K V K (Fin 3)`,
and the rank of a bilinear form $B : W \toₗ[K] W \toₗ[K] K$ is
`Module.finrank K (LinearMap.range B)`. The paper works over $\mathbb{C}$; the statement holds
over any field $K$ (including characteristic 2).

What is not stated: the geometric identification of $T_{U_7}$ as the closure of $T^0_{U_7}$,
the cubic fourfold $\mathcal{C}$, and the rationality results for $X^\sigma_1$.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2211_16129

/-- Contraction of an alternating trilinear form with a vector `v`, giving the bilinear form
`(x, y) ↦ σ(v, x, y)`. -/
def contract {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : AlternatingMap K V K (Fin 3)) (v : V) : V →ₗ[K] V →ₗ[K] K where
  toFun x :=
    { toFun := fun y => σ ![v, x, y]
      map_add' := fun y₁ y₂ => by
        have h := σ.map_update_add ![v, x, 0] 2 y₁ y₂
        have hu : ∀ z : V, Function.update ![v, x, 0] 2 z = ![v, x, z] := fun z => by
          ext i; fin_cases i <;> rfl
        rw [hu, hu, hu] at h
        exact h
      map_smul' := fun c y => by
        have h := σ.map_update_smul ![v, x, 0] 2 c y
        have hu : ∀ z : V, Function.update ![v, x, 0] 2 z = ![v, x, z] := fun z => by
          ext i; fin_cases i <;> rfl
        rw [hu, hu] at h
        exact h }
  map_add' x₁ x₂ := by
    ext y
    have h := σ.map_update_add ![v, 0, y] 1 x₁ x₂
    have hu : ∀ z : V, Function.update ![v, 0, y] 1 z = ![v, z, y] := fun z => by
      ext i; fin_cases i <;> rfl
    rw [hu, hu, hu] at h
    exact h
  map_smul' c x := by
    ext y
    have h := σ.map_update_smul ![v, 0, y] 1 c x
    have hu : ∀ z : V, Function.update ![v, 0, y] 1 z = ![v, z, y] := fun z => by
      ext i; fin_cases i <;> rfl
    rw [hu, hu] at h
    exact h

/-- Orthogonal complement `U₇⊥ = {x ∈ V | ∀ v₁ ∈ V₁, ∀ u ∈ U₇, σ(v₁, u, x) = 0}`. -/
def perpSubmodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : AlternatingMap K V K (Fin 3)) (V₁ U₇ : Submodule K V) : Submodule K V where
  carrier := {x | ∀ v₁ ∈ V₁, ∀ u ∈ U₇, σ ![v₁, u, x] = 0}
  zero_mem' v₁ _ u _ := by
    have h := σ.map_update_smul ![v₁, u, 0] 2 (0 : K) 0
    have hu : ∀ z : V, Function.update ![v₁, u, 0] 2 z = ![v₁, u, z] := fun z => by
      ext i; fin_cases i <;> rfl
    rw [hu, hu, zero_smul, zero_smul] at h
    exact h
  add_mem' {x₁ x₂} hx₁ hx₂ v₁ hv₁ u hu := by
    have h := σ.map_update_add ![v₁, u, 0] 2 x₁ x₂
    have hu' : ∀ z : V, Function.update ![v₁, u, 0] 2 z = ![v₁, u, z] := fun z => by
      ext i; fin_cases i <;> rfl
    rw [hu', hu', hu', hx₁ v₁ hv₁ u hu, hx₂ v₁ hv₁ u hu, add_zero] at h
    exact h
  smul_mem' c {x} hx v₁ hv₁ u hu := by
    have h := σ.map_update_smul ![v₁, u, 0] 2 c x
    have hu' : ∀ z : V, Function.update ![v₁, u, 0] 2 z = ![v₁, u, z] := fun z => by
      ext i; fin_cases i <;> rfl
    rw [hu', hu', hx v₁ hv₁ u hu, smul_zero] at h
    exact h

/-- Descend a bilinear form `B` restricted to `W × W` to the quotient `(W ⧸ L')`, where `L'`
is `L.comap W.subtype`, given that `L` lies in both the left and right radicals on `W`. -/
def descendForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (W L : Submodule K V)
    (hL : ∀ u ∈ L, ∀ w ∈ W, B u w = 0 ∧ B w u = 0) :
    (W ⧸ L.comap W.subtype) →ₗ[K] (W ⧸ L.comap W.subtype) →ₗ[K] K :=
  Submodule.liftQ (L.comap W.subtype)
    { toFun := fun x =>
        Submodule.liftQ (L.comap W.subtype)
          ((B x.1).comp W.subtype)
          (fun y hy => (hL y.1 hy x.1 x.2).2)
      map_add' := fun x₁ x₂ => by
        apply Submodule.linearMap_qext
        ext y
        change (B (x₁.1 + x₂.1)) y.1 = (B x₁.1) y.1 + (B x₂.1) y.1
        simp
      map_smul' := fun c x => by
        apply Submodule.linearMap_qext
        ext y
        change (B (c • x.1)) y.1 = c • (B x.1) y.1
        simp }
    (fun x hx => by
      apply Submodule.linearMap_qext
      ext y
      exact (hL x.1 hx y.1 y.2).1)

/-- The descended alternating bilinear form `σ_l` on `V / (K e)`. -/
def sigmaL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : AlternatingMap K V K (Fin 3)) (e : V) :
    ((⊤ : Submodule K V) ⧸ (Submodule.span K ({e} : Set V)).comap (⊤ : Submodule K V).subtype) →ₗ[K]
    ((⊤ : Submodule K V) ⧸ (Submodule.span K ({e} : Set V)).comap (⊤ : Submodule K V).subtype) →ₗ[K] K :=
  descendForm (contract σ e) ⊤ (Submodule.span K {e}) (fun u hu w _ => by
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    constructor
    · change σ ![e, c • e, w] = 0
      have hsm := σ.map_update_smul ![e, 0, w] 1 c e
      have hu' : ∀ z : V, Function.update ![e, 0, w] 1 z = ![e, z, w] := fun z => by
        ext i; fin_cases i <;> rfl
      have hz : σ ![e, e, w] = 0 :=
        σ.map_eq_zero_of_eq ![e, e, w] (i := 0) (j := 1) rfl (by decide)
      rw [hu', hu', hz, smul_zero] at hsm
      exact hsm
    · change σ ![e, w, c • e] = 0
      have hsm := σ.map_update_smul ![e, w, 0] 2 c e
      have hu' : ∀ z : V, Function.update ![e, w, 0] 2 z = ![e, w, z] := fun z => by
        ext i; fin_cases i <;> rfl
      have hz : σ ![e, w, e] = 0 :=
        σ.map_eq_zero_of_eq ![e, w, e] (i := 0) (j := 2) rfl (by decide)
      rw [hu', hu', hz, smul_zero] at hsm
      exact hsm)

/-- The descended alternating bilinear form `σ'_{U₇}(l)` on `U₇⊥ / (K e + V₁)`. -/
def sigmaPrime {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (σ : AlternatingMap K V K (Fin 3)) (V₁ U₇ : Submodule K V) (e : V) (heU₇ : e ∈ U₇) :
    (perpSubmodule σ V₁ U₇ ⧸
        (Submodule.span K ({e} : Set V) ⊔ V₁).comap (perpSubmodule σ V₁ U₇).subtype) →ₗ[K]
    (perpSubmodule σ V₁ U₇ ⧸
        (Submodule.span K ({e} : Set V) ⊔ V₁).comap (perpSubmodule σ V₁ U₇).subtype) →ₗ[K] K :=
  descendForm (contract σ e) (perpSubmodule σ V₁ U₇) (Submodule.span K {e} ⊔ V₁) (fun u hu w hw => by
    have hsw : ∀ a b c : V, σ ![a, b, c] = -σ ![b, a, c] := fun a b c => by
      have h := σ.map_swap ![a, b, c] (i := 0) (j := 1) (by decide)
      have heq : ![a, b, c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b, a, c] := by
        ext i; fin_cases i <;> rfl
      rw [heq] at h
      exact by rw [h, neg_neg]
    have hsw12 : ∀ a b c : V, σ ![a, b, c] = -σ ![a, c, b] := fun a b c => by
      have h := σ.map_swap ![a, b, c] (i := 1) (j := 2) (by decide)
      have heq : ![a, b, c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a, c, b] := by
        ext i; fin_cases i <;> rfl
      rw [heq] at h
      exact by rw [h, neg_neg]
    have hleft : ∀ x ∈ Submodule.span K ({e} : Set V) ⊔ V₁, σ ![e, x, w] = 0 := by
      intro x hx
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      rw [Submodule.mem_span_singleton] at ha
      rcases ha with ⟨c, rfl⟩
      have hadd := σ.map_update_add ![e, 0, w] 1 (c • e) b
      have hu' : ∀ z : V, Function.update ![e, 0, w] 1 z = ![e, z, w] := fun z => by
        ext i; fin_cases i <;> rfl
      have h1 : σ ![e, c • e, w] = 0 := by
        have hsm := σ.map_update_smul ![e, 0, w] 1 c e
        have hz : σ ![e, e, w] = 0 :=
          σ.map_eq_zero_of_eq ![e, e, w] (i := 0) (j := 1) rfl (by decide)
        rw [hu', hu', hz, smul_zero] at hsm
        exact hsm
      have h2 : σ ![e, b, w] = 0 := by
        rw [hsw e b w, hw b hb e heU₇, neg_zero]
      rw [hu', hu', hu', h1, h2, add_zero] at hadd
      exact hadd
    exact ⟨hleft u hu, by change σ ![e, w, u] = 0; rw [hsw12 e w u, hleft u hu, neg_zero]⟩)

theorem main :
    ∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (σ : AlternatingMap K V K (Fin 3))
      (V₁ V₆ U₇ : Submodule K V)
      (_ : Module.finrank K V = 10)
      (_ : Module.finrank K V₁ = 1)
      (_ : V₁ ≤ V₆)
      (_ : Module.finrank K V₆ = 6)
      (_ : V₆ ≤ U₇)
      (_ : Module.finrank K U₇ = 7)
      (_ : ∀ v₁ ∈ V₁, ∀ v₆ ∈ V₆, ∀ v : V, σ ![v₁, v₆, v] = 0)
      (_ : ∀ v₁ ∈ V₁, v₁ ≠ 0 → ∀ x : V, (∀ y : V, σ ![v₁, x, y] = 0) → x ∈ V₆)
      (_ : ∀ v : V, v ∉ V₁ → 4 < Module.finrank K (LinearMap.range (contract σ v)))
      (e : V) (heU₇ : e ∈ U₇) (_ : e ∉ V₆),
      Module.finrank K (LinearMap.range (sigmaL σ e)) ≤ 6 ↔
        Module.finrank K (LinearMap.range (sigmaPrime σ V₁ U₇ e heU₇)) = 4 := by
  sorry

end OMA.S_arxiv_2211_16129
