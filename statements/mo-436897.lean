import Mathlib

/-!
# Projection of parabolic subgroups `W_aff^I` of affine Weyl groups to `W`

Source: https://mathoverflow.net/questions/436897 (question body citing Lusztig,
Cells in affine Weyl groups IV, 6.2-6.3, and comments noting the product case).

For an algebraic group `G` with finite Weyl group `W`, coroot lattice `L`, and
affine Weyl group `W_aff = L ⋊ W` acting on `V` by `(λ, w) · x = w x + λ`:
1. (General Lusztig 6.2-6.3 mechanism) Given any family of affine reflections
   `s_i = (c_i • α_i^\vee, r_i) ∈ W_aff` with `r_i(x) = x - α_i(x) • α_i^\vee`
   and `α_i(α_i^\vee) = 2`, if `I` is a subset such that the linear functionals
   `(α_i)_{i ∈ I}` are linearly independent over `ℝ`, then the affine reflections
   `{s_i : i ∈ I}` share a common fixed point `x₀ ∈ V`, and the projection
   `π : W_aff →* W` restricts to a group isomorphism from the subgroup
   `W_aff^I = ⟨s_i : i ∈ I⟩` onto its image `π(W_aff^I) ≤ W`.
2. (Concrete affine type `A_{n-1}`, `n ≥ 2`) On the zero-sum hyperplane
   `V_n = { x : Fin n → ℝ // ∑ i, x i = 0 }` with coroot lattice
   `L_n = { λ : Fin n → ℤ // ∑ i, λ i = 0 }` and Weyl group `S_n = Equiv.Perm (Fin n)`,
   the `n` simple affine reflections `s_0, …, s_{n-1}` satisfy:
   - for every proper subset `I ⊂ Fin n`, the projection `π : W_aff →* S_n`
     restricts injectively to `⟨s_i : i ∈ I⟩` (hence `⟨s_i : i ∈ I⟩ ≃* π(⟨s_i : i ∈ I⟩)`),
   - for the full set `I = Fin n`, `π` is not injective on `⟨s_i : i ∈ I⟩`.
3. (Product case from comment 4) For `A_1 × A_1`, taking `I = I_1 ⊔ I_2` to be a
   proper subset of `Δ_1 ⊔ Δ_2` that equals all of `Δ_1` and is empty on `Δ_2`
   gives a non-injective restriction of `π : W_aff(A_1 × A_1) →* S_2 × S_2` to
   `⟨s_i : i ∈ I⟩`, showing why each factor must be proper in the reducible case.

Conventions mapped to Mathlib:
- `Waff V L W φ` is `Multiplicative L ⋊[φ] W`, where `φ : W →* MulAut (Multiplicative L)`
  encodes the linear action of `W` on the invariant additive subgroup `L ≤ V`.
- `affAct` defines `(λ, w) · x = w x + λ`.
- `reflA` builds the concrete affine simple reflections for type `A_{n-1}`:
  for `k = 0`, `s_0(x) = swap(0, n-1)(x) + (e_0 - e_{n-1})` (reflection in
  `x_0 - x_{n-1} = 1`); for `k = i + 1` (`0 ≤ i < n - 1`),
  `s_{i+1}(x) = swap(i, i+1)(x)` (reflection in `x_i - x_{i+1} = 0`).
- `reflA1Prod` puts two copies of type `A_1` (`n = 2`) in direct product.

Honest note: we do not formalize parahoric subgroups of the loop group
`G(ℂ((t)))` or the identification of `L_P` as a Levi subgroup of `G`; we
formalize the affine Weyl group projection theorem `W_aff^I ↪ W` together with
its type `A_{n-1}` instance and the reducible `A_1 × A_1` counterexample.

Credit: @yhay81
-/

namespace OMA.S_mo_436897

/-- Action of a subgroup `W ≤ (V ≃ₗ[ℝ] V)` on a `W`-invariant additive subgroup `L ≤ V`,
packaged as a homomorphism into `MulAut (Multiplicative L)`. -/
def latticeMulAut {V : Type} [AddCommGroup V] [Module ℝ V]
    (W : Subgroup (V ≃ₗ[ℝ] V)) (L : AddSubgroup V)
    (hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L) :
    W →* MulAut (Multiplicative L) where
  toFun w :=
    { toFun := fun v => Multiplicative.ofAdd ⟨w.1 (Multiplicative.toAdd v).1,
        hL w.1 w.2 _ (Multiplicative.toAdd v).2⟩
      invFun := fun v => Multiplicative.ofAdd ⟨w.1⁻¹ (Multiplicative.toAdd v).1,
        hL w.1⁻¹ (inv_mem w.2) _ (Multiplicative.toAdd v).2⟩
      left_inv := fun v => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change (w.1⁻¹ * w.1) (Multiplicative.toAdd v).1 = (Multiplicative.toAdd v).1
        simp
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        change (w.1 * w.1⁻¹) (Multiplicative.toAdd v).1 = (Multiplicative.toAdd v).1
        simp
      map_mul' := fun u v => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        exact map_add w.1 _ _ }
  map_one' := by
    ext v
    rfl
  map_mul' w₁ w₂ := by
    ext v
    rfl

/-- Affine Weyl group `L ⋊ W` associated to a linear group `W ≤ GL(V)` preserving `L ≤ V`. -/
abbrev Waff {V : Type} [AddCommGroup V] [Module ℝ V]
    (W : Subgroup (V ≃ₗ[ℝ] V)) (L : AddSubgroup V)
    (hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L) : Type :=
  Multiplicative L ⋊[latticeMulAut W L hL] W

/-- Affine action `(λ, w) · x = w x + λ` of `Waff` on `V`. -/
def affAct {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Subgroup (V ≃ₗ[ℝ] V)} {L : AddSubgroup V}
    {hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L}
    (g : Waff W L hL) (x : V) : V :=
  g.right.1 x + (Multiplicative.toAdd g.left).1

/-- Zero-sum hyperplane `V_n = { x : Fin n → ℝ // ∑ i, x i = 0 }`. -/
abbrev Hyperplane (n : ℕ) : Type :=
  { x : Fin n → ℝ // ∑ i : Fin n, x i = 0 }

/-- `Hyperplane n` as a submodule of `Fin n → ℝ`. -/
def hyperplaneSub (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := { x | ∑ i : Fin n, x i = 0 }
  add_mem' {a b} ha hb := by
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change ∑ i, c * a i = 0
    rw [← Finset.mul_sum, ha, mul_zero]

/-- Coroot lattice `L_n` inside `Hyperplane n` (integer vectors summing to `0`). -/
def corootLatticeA (n : ℕ) : AddSubgroup (hyperplaneSub n) where
  carrier := { x | ∀ i : Fin n, ∃ z : ℤ, x.1 i = z }
  add_mem' {a b} ha hb i := by
    rcases ha i with ⟨za, hza⟩
    rcases hb i with ⟨zb, hzb⟩
    exact ⟨za + zb, by change a.1 i + b.1 i = _; rw [hza, hzb, Int.cast_add]⟩
  zero_mem' i := ⟨0, by simp⟩
  neg_mem' {a} ha i := by
    rcases ha i with ⟨za, hza⟩
    exact ⟨-za, by change -a.1 i = _; rw [hza, Int.cast_neg]⟩

/-- Permutation action of `Equiv.Perm (Fin n)` on `hyperplaneSub n`. -/
def permToLinA (n : ℕ) : Equiv.Perm (Fin n) →* (hyperplaneSub n ≃ₗ[ℝ] hyperplaneSub n) where
  toFun σ :=
    { toFun := fun x => ⟨fun i => x.1 (σ⁻¹ i), by
        change ∑ i, x.1 (σ⁻¹ i) = 0
        rw [Equiv.sum_comp σ⁻¹ x.1]; exact x.2⟩
      invFun := fun x => ⟨fun i => x.1 (σ i), by
        change ∑ i, x.1 (σ i) = 0
        rw [Equiv.sum_comp σ x.1]; exact x.2⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun x => Subtype.ext (funext fun i => by simp)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext x i; rfl
  map_mul' σ τ := by ext x i; rfl

/-- The finite Weyl group `S_n` realized inside `GL(hyperplaneSub n)`. -/
def weylGroupA (n : ℕ) : Subgroup (hyperplaneSub n ≃ₗ[ℝ] hyperplaneSub n) :=
  (permToLinA n).range

/-- Affine Weyl group of type `A_{n-1}`. -/
abbrev WaffA (n : ℕ) : Type :=
  Waff (weylGroupA n) (corootLatticeA n) (by rintro _ ⟨σ, rfl⟩ v hv i; exact hv (σ⁻¹ i))

/-- The `n` simple affine reflections of type `A_{n-1}` (`n ≥ 2`). -/
def reflA (n : ℕ) (hn : 2 ≤ n) (k : Fin n) : WaffA n :=
  if hk : k.1 = 0 then
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨n - 1, by omega⟩
    let hne : i0 ≠ i1 := fun h => by
      have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    let t : hyperplaneSub n := ⟨fun j => (if j = i0 then (1 : ℝ) else 0) - (if j = i1 then 1 else 0), by
      change ∑ j : Fin n, ((if j = i0 then (1 : ℝ) else 0) - (if j = i1 then 1 else 0)) = 0
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp⟩
    let ht : t ∈ corootLatticeA n := fun j => by
      dsimp [t]
      by_cases h0 : j = i0 <;> by_cases h1 : j = i1
      · exact (hne (h0.symm.trans h1)).elim
      · exact ⟨1, by rw [if_pos h0, if_neg h1]; norm_num⟩
      · exact ⟨-1, by rw [if_neg h0, if_pos h1]; norm_num⟩
      · exact ⟨0, by rw [if_neg h0, if_neg h1]; norm_num⟩
    ⟨Multiplicative.ofAdd ⟨t, ht⟩, ⟨permToLinA n (Equiv.swap i0 i1), ⟨Equiv.swap i0 i1, rfl⟩⟩⟩
  else
    let i0 : Fin n := ⟨k.1 - 1, by omega⟩
    let i1 : Fin n := ⟨k.1, k.2⟩
    ⟨1, ⟨permToLinA n (Equiv.swap i0 i1), ⟨Equiv.swap i0 i1, rfl⟩⟩⟩

/-- Projection `WaffA n × WaffA n →* weylGroupA n × weylGroupA n` for `A_{n-1} × A_{n-1}`. -/
def projA1Prod : WaffA 2 × WaffA 2 →* weylGroupA 2 × weylGroupA 2 :=
  MonoidHom.prodMap SemidirectProduct.rightHom SemidirectProduct.rightHom

/-- Simple affine reflections of `A_1 × A_1` indexed by `Fin 2 ⊕ Fin 2`. -/
def reflA1Prod (i : Fin 2 ⊕ Fin 2) : WaffA 2 × WaffA 2 :=
  match i with
  | Sum.inl k => (reflA 2 (by decide) k, 1)
  | Sum.inr k => (1, reflA 2 (by decide) k)

/-- Projection theorem for parabolic subgroups `W_aff^I` of affine Weyl groups:
1. For any linear group `W ≤ GL(V)`, `W`-invariant lattice `L ≤ V`, and family of
   affine reflections `s_i = (c_i • v_i, r_i) ∈ W_aff` with `r_i(x) = x - α_i(x) • v_i`
   and `α_i(v_i) = 2`, if `I` has linearly independent linear parts `(α_i)_{i ∈ I}`,
   then the reflections share a common fixed point `x₀ ∈ V` and the projection
   `π : W_aff →* W` restricts to a group isomorphism `⟨s_i : i ∈ I⟩ ≃* π(⟨s_i : i ∈ I⟩)`.
2. In affine type `A_{n-1}` (`n ≥ 2`), `π` is injective on `⟨reflA n hn k : k ∈ I⟩`
   for every proper subset `I ⊂ Fin n`, and non-injective for `I = Finset.univ`.
3. In the reducible product `A_1 × A_1`, the proper subset `I = Sum.inl '' univ` of
   `Fin 2 ⊕ Fin 2` yields a non-injective restriction of `projA1Prod`. -/
theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (W : Subgroup (V ≃ₗ[ℝ] V)) (L : AddSubgroup V)
        (hL : ∀ w ∈ W, ∀ v ∈ L, w v ∈ L)
        (ι : Type) (α : ι → Module.Dual ℝ V) (v : ι → V) (c : ι → ℝ)
        (s : ι → Waff W L hL),
        (∀ i, α i (v i) = 2) →
        (∀ i x, affAct (s i) x = x - (α i x - c i) • v i) →
        ∀ (I : Set ι), LinearIndependent ℝ (fun i : I => α i) →
          (∃ x₀ : V, ∀ i ∈ I, affAct (s i) x₀ = x₀) ∧
          let H : Subgroup (Waff W L hL) := Subgroup.closure (s '' I)
          let π : Waff W L hL →* W := SemidirectProduct.rightHom
          Function.Injective (π.comp H.subtype) ∧
          Nonempty (H ≃* H.map π)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
        (∀ (I : Finset (Fin n)), I ≠ Finset.univ →
          let H : Subgroup (WaffA n) := Subgroup.closure (reflA n hn '' (I : Set (Fin n)))
          let π : WaffA n →* weylGroupA n := SemidirectProduct.rightHom
          Function.Injective (π.comp H.subtype) ∧
          Nonempty (H ≃* H.map π)) ∧
        ¬ Function.Injective
          ((SemidirectProduct.rightHom : WaffA n →* weylGroupA n).comp
            (Subgroup.closure (reflA n hn '' Set.univ)).subtype)) ∧
    (let I : Set (Fin 2 ⊕ Fin 2) := Set.range Sum.inl
     I ≠ Set.univ ∧
     ¬ Function.Injective (projA1Prod.comp (Subgroup.closure (reflA1Prod '' I)).subtype)) := by
  sorry

end OMA.S_mo_436897
