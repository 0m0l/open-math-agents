import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Statement for `mo-500868`: Inverse Limit of Homology Groups of the Unit Group of Number Fields

Formalization of:
1. 0-th group homology `H₀(G, M) = M / I_G M` for an arbitrary `G`-module `M`, the norm map
   `N_H : M →* M^H`, its descent `normH0` to transition maps `H₀(G, M) →* H₀(G/H, M^H)`,
   and norm transitivity across towers.
2. Inverse limits `invLimit` of directed systems of abelian groups, compatibility with base
   unit-group projections `X →* U_K` (injective when `Ĥ⁻¹ = 1`), and stabilization `X ≃* A L_max`
   when the unramified pro-`p` extension is finite.
3. Explicit profinite obstruction for any prime `p`: an inverse system `towerSystem p` of finite
   abelian `p`-groups with surjective transitions whose inverse limit `X_p` is not topologically
   finitely generated (no finite subset `S` has dense image across all finite quotients).
-/

namespace OMA.S_mo_500868

/-- The augmentation subgroup `I_G M = ⟨(g • x) * x⁻¹ | g ∈ G, x ∈ M⟩` of a `G`-module `M`. -/
def augSubgroup (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M] : Subgroup M :=
  Subgroup.closure {y : M | ∃ g : G, ∃ x : M, y = (g • x) * x⁻¹}

/-- The 0-th group homology (coinvariants) `H₀(G, M) = M / I_G M`. -/
abbrev H0 (G M : Type) [Group G] [CommGroup M] [MulDistribMulAction G M] : Type :=
  M ⧸ augSubgroup G M

/-- The `H`-fixed subgroup `M^H` of a `G`-module `M`. -/
def fixedSubgroup {G : Type} [Group G] (H : Subgroup G) (M : Type)
    [CommGroup M] [MulDistribMulAction G M] : Subgroup M where
  carrier := {x : M | ∀ h ∈ H, h • x = x}
  mul_mem' := fun {a b} ha hb h hh => by
    rw [smul_mul', ha h hh, hb h hh]
  one_mem' := fun h _ => smul_one h
  inv_mem' := fun {a} ha h hh => by
    rw [smul_inv', ha h hh]

/-- Action of `G ⧸ H` on `M^H` when `H` is a normal subgroup of `G`. -/
noncomputable instance instMulDistribQuotFixed {G : Type} [Group G] (H : Subgroup G) [H.Normal]
    (M : Type) [CommGroup M] [MulDistribMulAction G M] :
    MulDistribMulAction (G ⧸ H) (fixedSubgroup H M) where
  smul q x := ⟨Quotient.out q • x.1, fun h hh => by
    have hconj : Quotient.out q * h * (Quotient.out q)⁻¹ ∈ H :=
      ‹H.Normal›.conj_mem h hh (Quotient.out q)
    calc h • (Quotient.out q • x.1)
        = (h * Quotient.out q) • x.1 := (mul_smul h (Quotient.out q) x.1).symm
      _ = (Quotient.out q * ((Quotient.out q)⁻¹ * h * Quotient.out q)) • x.1 := by
          congr 1; simp [mul_assoc]
      _ = Quotient.out q • (((Quotient.out q)⁻¹ * h * Quotient.out q) • x.1) :=
          mul_smul _ _ _
      _ = Quotient.out q • x.1 := by
          have hconj' : (Quotient.out q)⁻¹ * h * Quotient.out q ∈ H := by
            simpa [mul_assoc] using ‹H.Normal›.conj_mem h hh (Quotient.out q)⁻¹
          rw [x.2 _ hconj']⟩
  one_smul x := by
    apply Subtype.ext
    have h1 : (Quotient.out (1 : G ⧸ H)) ∈ H := by
      rw [← QuotientGroup.eq_one_iff]
      exact Quotient.out_eq (1 : G ⧸ H)
    exact x.2 _ h1
  mul_smul q₁ q₂ x := by
    apply Subtype.ext
    have hq : (Quotient.out (q₁ * q₂))⁻¹ * (Quotient.out q₁ * Quotient.out q₂) ∈ H := by
      rw [← QuotientGroup.eq_one_iff]
      simp [QuotientGroup.mk_mul, Quotient.out_eq]
    have hact := x.2 _ hq
    calc Quotient.out (q₁ * q₂) • x.1
        = Quotient.out (q₁ * q₂) • (((Quotient.out (q₁ * q₂))⁻¹ *
            (Quotient.out q₁ * Quotient.out q₂)) • x.1) := by rw [hact]
      _ = (Quotient.out q₁ * Quotient.out q₂) • x.1 := by
          rw [← mul_smul]
          congr 1
          simp
      _ = Quotient.out q₁ • (Quotient.out q₂ • x.1) := mul_smul _ _ _
  smul_mul q x y := by
    apply Subtype.ext
    exact smul_mul' (Quotient.out q) x.1 y.1
  smul_one q := by
    apply Subtype.ext
    exact smul_one (Quotient.out q)

/-- The norm homomorphism `N_H : M →* M^H` for a finite subgroup `H ≤ G`. -/
def normHom {G : Type} [Group G] (H : Subgroup G) (M : Type)
    [CommGroup M] [MulDistribMulAction G M] [Fintype H] :
    M →* fixedSubgroup H M where
  toFun x := ⟨∏ h : H, (h : G) • x, fun k hk => by
    change MulDistribMulAction.toMonoidHom M k (∏ h : H, (h : G) • x) = _
    rw [map_prod]
    refine Finset.prod_bij (fun h _ => ⟨k * h.1, H.mul_mem hk h.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Subtype.ext (mul_left_cancel (congrArg Subtype.val h)))
      (fun b _ => ⟨⟨k⁻¹ * b.1, H.mul_mem (H.inv_mem hk) b.2⟩, Finset.mem_univ _, by
        apply Subtype.ext; simp⟩)
      (fun h _ => by change k • ((h : G) • x) = (k * (h : G)) • x; rw [← mul_smul])⟩
  map_one' := by
    apply Subtype.ext
    change (∏ h : H, (h : G) • (1 : M)) = 1
    simp only [smul_one, Finset.prod_const_one]
  map_mul' x y := by
    apply Subtype.ext
    change (∏ h : H, (h : G) • (x * y)) = (∏ h : H, (h : G) • x) * (∏ h : H, (h : G) • y)
    simp only [smul_mul', Finset.prod_mul_distrib]

/-- The inverse limit `varprojlim A_i` of a directed system of abelian groups. -/
def invLimit (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
    (τ : ∀ {i j : I}, i ≤ j → A j →* A i) : Subgroup (∀ i : I, A i) where
  carrier := {x | ∀ {i j : I} (h : i ≤ j), τ h (x j) = x i}
  mul_mem' ha hb _ _ h := by
    rw [Pi.mul_apply, map_mul, ha h, hb h]; rfl
  one_mem' {_ _} h := map_one (τ h)
  inv_mem' ha _ _ h := by
    rw [Pi.inv_apply, map_inv, ha h]; rfl

/-- The finite-level group `(Fin n → Multiplicative (ZMod p))` at level `n` for prime `p`. -/
abbrev towerGroup (p n : ℕ) : Type := Fin n → Multiplicative (ZMod p)

/-- The truncation transition map `towerGroup p m →* towerGroup p n` for `n ≤ m`. -/
def towerProj (p : ℕ) {n m : ℕ} (h : n ≤ m) : towerGroup p m →* towerGroup p n where
  toFun v i := v ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/--
Main theorem for `mo-500868` (Inverse limit of homology groups of the unit group of number fields):

1. **Coinvariant factorization of the full norm**: For any finite group `G` and `G`-module `M`,
   `augSubgroup G M ≤ MonoidHom.ker (normHom (⊤ : Subgroup G) M)`, so the norm `N_G : M →* M^G`
   factors through `H₀(G, M)`.
2. **Norm-induced transition on `H₀`**: For any `G`, normal finite `H ◁ G`, and `G`-module `M`,
   `normHom H M` descends to a transition homomorphism `H₀(G, M) →* H₀(G ⧸ H, M^H)`
   compatible with `N_G` (i.e. `N_{G/H} ∘ N_H = N_G` on `M` when `G` is finite).
3. **Inverse limit base projection & finite-tower stabilization**:
   - Given any preordered system `(I, A, τ)` with compatible projections `π_i : A_i →* U_K`,
     there is a canonical homomorphism `π : invLimit I A τ →* U_K`, which is injective whenever
     every `π_i` is injective (`Ĥ⁻¹ = 1`).
   - Whenever `I` has a top element `L_max` (finite unramified pro-`p` tower), `invLimit I A τ`
     is isomorphic to `A L_max`.
4. **Profinite non-finitely-generated obstruction for arbitrary prime `p`**:
   For every prime `p` (`Nat.Prime p`):
   - Every finite level `towerGroup p n` is finite of cardinality `p ^ n`.
   - Every transition `towerProj p h` (`n ≤ m`) is surjective.
   - The inverse limit `X_p := invLimit ℕ (towerGroup p) (towerProj p)` is **not** topologically
     finitely generated: for every finite subset `S : Finset X_p`, there exists a finite level `n`
     whose projection `π_n : X_p →* towerGroup p n` is surjective while the image of
     `Subgroup.closure (S : Set X_p)` under `π_n` is a proper subgroup (`≠ ⊤`).
-/
theorem main :
    (∀ (G M : Type) [Group G] [Fintype (⊤ : Subgroup G)] [CommGroup M] [MulDistribMulAction G M],
      augSubgroup G M ≤ MonoidHom.ker (normHom (⊤ : Subgroup G) M)) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal] [Fintype H] (M : Type)
        [CommGroup M] [MulDistribMulAction G M],
      ∃ trans : H0 G M →* H0 (G ⧸ H) (fixedSubgroup H M),
        ∀ x : M, trans (QuotientGroup.mk x) = QuotientGroup.mk (normHom H M x)) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G) [H.Normal] [Fintype (⊤ : Subgroup G)]
        [Fintype H] [Fintype (⊤ : Subgroup (G ⧸ H))]
        (M : Type) [CommGroup M] [MulDistribMulAction G M] (x : M),
      ((normHom (⊤ : Subgroup (G ⧸ H)) (fixedSubgroup H M) (normHom H M x)).1 : M) =
        (normHom (⊤ : Subgroup G) M x).1) ∧
    (∀ (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
        (τ : ∀ {i j : I}, i ≤ j → A j →* A i) (U_K : Type) [CommGroup U_K]
        (π : ∀ i : I, A i →* U_K) (hcompat : ∀ {i j : I} (h : i ≤ j) (y : A j), π i (τ h y) = π j y)
        (i₀ : I) (hbot : ∀ j : I, i₀ ≤ j),
      ∃ π_lim : invLimit I A τ →* U_K,
        (∀ x : invLimit I A τ, π_lim x = π i₀ (x.1 i₀)) ∧
        ((∀ i : I, Function.Injective (π i)) → Function.Injective π_lim)) ∧
    (∀ (I : Type) [Preorder I] (A : I → Type) [∀ i, CommGroup (A i)]
        (τ : ∀ {i j : I}, i ≤ j → A j →* A i)
        (hτ_id : ∀ (i : I) (h : i ≤ i) (y : A i), τ h y = y)
        (hτ_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (y : A k),
          τ hij (τ hjk y) = τ (le_trans hij hjk) y)
        (L_max : I) (htop : ∀ i : I, i ≤ L_max),
      Nonempty (invLimit I A τ ≃* A L_max)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)],
      (∀ n : ℕ, Nat.card (towerGroup p n) = p ^ n) ∧
      (∀ {n m : ℕ} (h : n ≤ m), Function.Surjective (towerProj p h)) ∧
      (∀ S : Finset (invLimit ℕ (towerGroup p) (fun h => towerProj p h)),
        ∃ (n : ℕ) (π_n : invLimit ℕ (towerGroup p) (fun h => towerProj p h) →* towerGroup p n),
          Function.Surjective π_n ∧
          Subgroup.map π_n (Subgroup.closure (S : Set _)) ≠ ⊤)) := by
  sorry

end OMA.S_mo_500868
