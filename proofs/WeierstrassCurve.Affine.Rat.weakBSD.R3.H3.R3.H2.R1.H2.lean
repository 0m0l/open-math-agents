import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1
import Mathlib

/-!
# Quadratic-Twist Base-Change Rank Formula for Elliptic Curves over `ℚ`

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2`:
for any elliptic curve `E / ℚ` and imaginary quadratic field `K = ℚ(√d)` (`d < 0`),
`Module.rank ℤ (E.baseChange K).toAffine.Point = Module.rank ℤ E.toAffine.Point + Module.rank ℤ E^d.toAffine.Point`.

The proof combines two self-contained layers:
1. `TwistRank`: General `ℤ`-module rank decomposition `rank M = rank (fixSubgroup τ) + rank (antiFixSubgroup τ)`
   for any involution `τ : M →+ M`, plus the Galois involution `σ : K ≃ₐ[ℚ] K` sending `√d ↦ -√d`.
2. `TwistRankSolution`: Constructs explicit `AddEquiv`s `E(ℚ) ≃+ fixSubgroup τ` and
   `E^d(ℚ) ≃+ antiFixSubgroup τ` via base change and the `K`-variable change between `E` and `E^d`.
-/

namespace TwistRank

/-- If two `ℤ`-linear maps compose in both directions to multiplication by `2`,
then the domain and codomain have the same `ℤ`-rank. -/
lemma rank_le_of_comp_eq_two_smul {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] A) (hgf : ∀ a, g (f a) = (2 : ℤ) • a) :
    Module.rank ℤ A ≤ Module.rank ℤ B := by
  rw [Module.rank_def]
  apply ciSup_le
  rintro ⟨s, hs⟩
  have hs' : LinearIndependent ℤ (fun x : s ↦ x.1) := hs
  have hli : LinearIndependent ℤ (fun x : s ↦ f x.1) := by
    rw [linearIndependent_iff'] at hs' ⊢
    intro t c hc i hi
    have h0 : g (∑ j ∈ t, c j • f j.1) = 0 := by rw [hc, map_zero]
    rw [map_sum] at h0
    have h1 : ∑ j ∈ t, (c j * 2) • j.1 = 0 := by
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hgf, smul_smul]
    have h2 := hs' t (fun j ↦ c j * 2) h1 i hi
    omega
  simpa using hli.cardinal_le_rank

lemma rank_eq_of_comp_eq_two_smul {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] A)
    (hgf : ∀ a, g (f a) = (2 : ℤ) • a) (hfg : ∀ b, f (g b) = (2 : ℤ) • b) :
    Module.rank ℤ A = Module.rank ℤ B :=
  le_antisymm (rank_le_of_comp_eq_two_smul f g hgf) (rank_le_of_comp_eq_two_smul g f hfg)

/-- The `+1` eigenspace `{x : M | τ x = x}` as an `AddSubgroup`. -/
def fixSubgroup {M : Type u} [AddCommGroup M] (τ : M →+ M) : AddSubgroup M :=
  (τ - AddMonoidHom.id M).ker

/-- The `-1` eigenspace `{x : M | τ x = -x}` as an `AddSubgroup`. -/
def antiFixSubgroup {M : Type u} [AddCommGroup M] (τ : M →+ M) : AddSubgroup M :=
  (τ + AddMonoidHom.id M).ker

lemma mem_fixSubgroup {M : Type u} [AddCommGroup M] {τ : M →+ M} {x : M} :
    x ∈ fixSubgroup τ ↔ τ x = x := by
  simp [fixSubgroup, sub_eq_zero]

lemma mem_antiFixSubgroup {M : Type u} [AddCommGroup M] {τ : M →+ M} {x : M} :
    x ∈ antiFixSubgroup τ ↔ τ x = -x := by
  simp [antiFixSubgroup, add_eq_zero_iff_eq_neg]

/-- For any involution `τ` on an abelian group `M`, the `ℤ`-rank of `M` splits as
the sum of the `ℤ`-ranks of the `+1` and `-1` eigenspaces. -/
theorem rank_eq_rank_fix_add_rank_antiFix {M : Type u} [AddCommGroup M]
    (τ : M →+ M) (hτ : ∀ x, τ (τ x) = x) :
    Module.rank ℤ M =
      Module.rank ℤ (fixSubgroup τ) + Module.rank ℤ (antiFixSubgroup τ) := by
  let Mplus := fixSubgroup τ
  let Mminus := antiFixSubgroup τ
  let Φ : ↥Mplus × ↥Mminus →ₗ[ℤ] M :=
    { toFun := fun p ↦ p.1.1 + p.2.1
      map_add' := fun p q ↦ by
        show (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
        abel
      map_smul' := fun c p ↦ by
        show c • p.1.1 + c • p.2.1 = c • (p.1.1 + p.2.1)
        rw [smul_add] }
  let Ψ : M →ₗ[ℤ] ↥Mplus × ↥Mminus :=
    { toFun := fun z ↦
        (⟨z + τ z, mem_fixSubgroup.mpr (by rw [map_add, hτ, add_comm])⟩,
         ⟨z - τ z, mem_antiFixSubgroup.mpr (by rw [map_sub, hτ, neg_sub])⟩)
      map_add' := fun x y ↦ by
        apply Prod.ext <;> apply Subtype.ext
        · show (x + y) + τ (x + y) = (x + τ x) + (y + τ y)
          rw [map_add]; abel
        · show (x + y) - τ (x + y) = (x - τ x) + (y - τ y)
          rw [map_add]; abel
      map_smul' := fun c x ↦ by
        apply Prod.ext <;> apply Subtype.ext
        · show c • x + τ (c • x) = c • (x + τ x)
          rw [map_zsmul, smul_add]
        · show c • x - τ (c • x) = c • (x - τ x)
          rw [map_zsmul, smul_sub] }
  have hΦΨ : ∀ z : M, Φ (Ψ z) = (2 : ℤ) • z := fun z ↦ by
    change (z + τ z) + (z - τ z) = (2 : ℤ) • z
    rw [two_zsmul]; abel
  have hΨΦ : ∀ p : ↥Mplus × ↥Mminus, Ψ (Φ p) = (2 : ℤ) • p := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
    have hx' : τ x = x := mem_fixSubgroup.mp hx
    have hy' : τ y = -y := mem_antiFixSubgroup.mp hy
    apply Prod.ext <;> apply Subtype.ext
    · show (x + y) + τ (x + y) = (2 : ℤ) • x
      rw [map_add, hx', hy', two_zsmul]; abel
    · show (x + y) - τ (x + y) = (2 : ℤ) • y
      rw [map_add, hx', hy', two_zsmul]; abel
  have hrank : Module.rank ℤ M = Module.rank ℤ (↥Mplus × ↥Mminus) :=
    rank_eq_of_comp_eq_two_smul Ψ Φ hΦΨ hΨΦ
  have hprod : Module.rank ℤ (↥Mplus × ↥Mminus) =
      Module.rank ℤ ↥Mplus + Module.rank ℤ ↥Mminus := by
    let p := LinearMap.fst ℤ ↥Mplus ↥Mminus
    have hrn := LinearMap.rank_range_add_rank_ker p
    have hrange : Module.rank ℤ (LinearMap.range p) = Module.rank ℤ ↥Mplus := by
      have htop : LinearMap.range p = ⊤ :=
        LinearMap.range_eq_top.mpr fun x ↦ ⟨(x, 0), rfl⟩
      rw [htop, rank_top]
    have hker : Module.rank ℤ (LinearMap.ker p) = Module.rank ℤ ↥Mminus := by
      let e : ↥Mminus ≃ₗ[ℤ] LinearMap.ker p :=
        { toFun := fun y ↦ ⟨(0, y), rfl⟩
          invFun := fun z ↦ z.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
            apply Subtype.ext
            exact Prod.ext (Eq.symm hxy) rfl
          map_add' := fun _ _ ↦ by apply Subtype.ext; exact Prod.ext (by simp) rfl
          map_smul' := fun _ _ ↦ by apply Subtype.ext; exact Prod.ext (by simp) rfl }
      exact e.rank_eq.symm
    rw [← hrn, hrange, hker]
  rw [hrank, hprod]

/-- Galois involution `σ : K ≃ₐ[ℚ] K` sending `r ↦ -r` on an imaginary quadratic field
`K = ℚ(r)` with `r ^ 2 = d < 0`. -/
theorem quadField_galois_involution (d : ℤ) (hd : d < 0) (K : Type*)
    [Field K] [Algebra ℚ K] (hdeg : Module.finrank ℚ K = 2)
    (r : K) (hr : r ^ 2 = (d : K)) :
    ∃ σ : K ≃ₐ[ℚ] K,
      σ r = -r ∧
      (∀ x, σ (σ x) = x) ∧
      (∀ x, σ x = x ↔ ∃ a : ℚ, algebraMap ℚ K a = x) ∧
      (∀ x, σ x = -x ↔ ∃ b : ℚ, algebraMap ℚ K b * r = x) := by
  have hd_rat : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd
  have h2K : (2 : K) ≠ 0 := by
    have h2eq : (2 : K) = algebraMap ℚ K 2 := by simp
    rw [h2eq]
    exact (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr (by norm_num)
  have hr_eq_alg : r ^ 2 = algebraMap ℚ K (d : ℚ) := by
    simpa [map_intCast] using hr
  have hr_ne : r ≠ 0 := by
    intro h0
    have h1 : algebraMap ℚ K (d : ℚ) = 0 := by rw [← hr_eq_alg, h0, zero_pow two_ne_zero]
    have h2 : (d : ℚ) = 0 := (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp h1
    linarith
  have hr_not_rat : ∀ a : ℚ, algebraMap ℚ K a ≠ r := by
    intro a ha
    have h1 : algebraMap ℚ K (a ^ 2) = algebraMap ℚ K (d : ℚ) := by
      rw [map_pow, ha, hr_eq_alg]
    have h2 : a ^ 2 = (d : ℚ) := (algebraMap ℚ K).injective h1
    have h3 : (0 : ℚ) ≤ a ^ 2 := sq_nonneg a
    linarith
  let v : Fin 2 → K := ![1, r]
  have hv_li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : algebraMap ℚ K (c 0) + algebraMap ℚ K (c 1) * r = 0 := by
      simpa [v, Fin.sum_univ_two, Algebra.smul_def] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hrat : algebraMap ℚ K (-c 0 / c 1) = r := by
        have hmul : algebraMap ℚ K (c 1) * r = -algebraMap ℚ K (c 0) :=
          eq_neg_of_add_eq_zero_right hsum
        have hc1' : algebraMap ℚ K (c 1) ≠ 0 :=
          (map_ne_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mpr h1
        rw [map_div₀, map_neg, div_eq_iff hc1', mul_comm, hmul]
      exact hr_not_rat (-c 0 / c 1) hrat
    have hc0 : c 0 = 0 := by
      rw [hc1, map_zero, zero_mul, add_zero] at hsum
      exact (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective).mp hsum
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  let b : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp [hdeg])
  have hb0 : b 0 = 1 := by simp [b, v]
  have hb1 : b 1 = r := by simp [b, v]
  have hdecomp : ∀ x : K, x = algebraMap ℚ K (b.repr x 0) + algebraMap ℚ K (b.repr x 1) * r := by
    intro x
    have h := (b.sum_repr x).symm
    simpa [Fin.sum_univ_two, Algebra.smul_def, hb0, hb1] using h
  have huniq : ∀ (a c : ℚ),
      b.repr (algebraMap ℚ K a + algebraMap ℚ K c * r) 0 = a ∧
      b.repr (algebraMap ℚ K a + algebraMap ℚ K c * r) 1 = c := by
    intro a c
    have h0 : algebraMap ℚ K a = a • b 0 := by rw [hb0, Algebra.smul_def, mul_one]
    have h1 : algebraMap ℚ K c * r = c • b 1 := by rw [hb1, Algebra.smul_def]
    rw [h0, h1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    simp
  let σFun : K → K := fun x ↦ algebraMap ℚ K (b.repr x 0) - algebraMap ℚ K (b.repr x 1) * r
  have hσ_formula : ∀ (a c : ℚ),
      σFun (algebraMap ℚ K a + algebraMap ℚ K c * r) =
        algebraMap ℚ K a - algebraMap ℚ K c * r := by
    intro a c
    dsimp only [σFun]
    rw [(huniq a c).1, (huniq a c).2]
  have hσ_alg : ∀ a : ℚ, σFun (algebraMap ℚ K a) = algebraMap ℚ K a := by
    intro a
    have h := hσ_formula a 0
    simpa using h
  have hσ_add : ∀ x y : K, σFun (x + y) = σFun x + σFun y := by
    intro x y
    dsimp only [σFun]
    simp only [map_add, Finsupp.add_apply, map_add]
    ring
  have hσ_mul : ∀ x y : K, σFun (x * y) = σFun x * σFun y := by
    intro x y
    set a₁ := b.repr x 0
    set c₁ := b.repr x 1
    set a₂ := b.repr y 0
    set c₂ := b.repr y 1
    have hx : x = algebraMap ℚ K a₁ + algebraMap ℚ K c₁ * r := hdecomp x
    have hy : y = algebraMap ℚ K a₂ + algebraMap ℚ K c₂ * r := hdecomp y
    have hxy : x * y = algebraMap ℚ K (a₁ * a₂ + c₁ * c₂ * (d : ℚ)) +
        algebraMap ℚ K (a₁ * c₂ + c₁ * a₂) * r := by
      rw [hx, hy]
      simp only [map_add, map_mul]
      linear_combination (algebraMap ℚ K c₁ * algebraMap ℚ K c₂) * hr_eq_alg
    rw [hxy, hσ_formula]
    have hσx : σFun x = algebraMap ℚ K a₁ - algebraMap ℚ K c₁ * r := by
      rw [hx, hσ_formula]
    have hσy : σFun y = algebraMap ℚ K a₂ - algebraMap ℚ K c₂ * r := by
      rw [hy, hσ_formula]
    rw [hσx, hσy]
    simp only [map_add, map_mul]
    linear_combination -(algebraMap ℚ K c₁ * algebraMap ℚ K c₂) * hr_eq_alg
  have hσ_inv : ∀ x : K, σFun (σFun x) = x := by
    intro x
    set a := b.repr x 0
    set c := b.repr x 1
    have hx : x = algebraMap ℚ K a + algebraMap ℚ K c * r := hdecomp x
    have h1 : σFun x = algebraMap ℚ K a + algebraMap ℚ K (-c) * r := by
      rw [hx, hσ_formula, map_neg]; ring
    rw [h1, hσ_formula, map_neg]
    rw [hx]; ring
  let σ : K ≃ₐ[ℚ] K :=
    { toFun := σFun
      invFun := σFun
      left_inv := hσ_inv
      right_inv := hσ_inv
      map_mul' := hσ_mul
      map_add' := hσ_add
      commutes' := hσ_alg }
  refine ⟨σ, ?_, hσ_inv, ?_, ?_⟩
  · have h := hσ_formula 0 1
    simpa [σ] using h
  · intro x
    constructor
    · intro hfix
      set a := b.repr x 0
      set c := b.repr x 1
      refine ⟨a, ?_⟩
      have hx : x = algebraMap ℚ K a + algebraMap ℚ K c * r := hdecomp x
      have hσx : σFun x = algebraMap ℚ K a - algebraMap ℚ K c * r := rfl
      have hdiff : σFun x - x = 0 := sub_eq_zero.mpr hfix
      have hcalc : σFun x - x = -((2 : K) * algebraMap ℚ K c * r) := by
        rw [hσx, hx]; ring
      rw [hcalc, neg_eq_zero] at hdiff
      have hc0 : algebraMap ℚ K c = 0 := by
        rcases mul_eq_zero.mp hdiff with h | h
        · rcases mul_eq_zero.mp h with h2' | h'
          · exact absurd h2' h2K
          · exact h'
        · exact absurd h hr_ne
      rw [hc0, zero_mul, add_zero] at hx
      exact hx.symm
    · rintro ⟨a, rfl⟩
      exact hσ_alg a
  · intro x
    constructor
    · intro hanti
      set a := b.repr x 0
      set c := b.repr x 1
      refine ⟨c, ?_⟩
      have hx : x = algebraMap ℚ K a + algebraMap ℚ K c * r := hdecomp x
      have hσx : σFun x = algebraMap ℚ K a - algebraMap ℚ K c * r := rfl
      have hsum : σFun x + x = 0 := add_eq_zero_iff_eq_neg.mpr hanti
      have hcalc : σFun x + x = (2 : K) * algebraMap ℚ K a := by
        rw [hσx, hx]; ring
      rw [hcalc] at hsum
      have ha0 : algebraMap ℚ K a = 0 := by
        rcases mul_eq_zero.mp hsum with h2' | h'
        · exact absurd h2' h2K
        · exact h'
      rw [ha0, zero_add] at hx
      exact hx.symm
    · rintro ⟨c, rfl⟩
      have h := hσ_formula 0 c
      simpa [σ] using h

end TwistRank

/-
# Quadratic-Twist Base-Change Rank Formula for Elliptic Curves over `ℚ`

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2`:
for any elliptic curve `E / ℚ` and imaginary quadratic field `K = ℚ(√d)` (`d < 0`),
`Module.rank ℤ (E.baseChange K).toAffine.Point = Module.rank ℤ E.toAffine.Point + Module.rank ℤ E^d.toAffine.Point`.
-/

namespace TwistRankSolution

open WeierstrassCurve WeierstrassCurve.Affine TwistRank
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3

theorem baseChange_rank_eq_add_twist
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (d : ℤ) (K : Type)
    [Field K] [NumberField K] [DecidableEq K]
    (hd : d < 0) (hdeg : Module.finrank ℚ K = 2) (hr_ex : ∃ r : K, r ^ 2 = (d : K)) :
    Module.rank ℤ (E.baseChange K).toAffine.Point =
      Module.rank ℤ E.toAffine.Point +
      Module.rank ℤ (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ :
        WeierstrassCurve ℚ).toAffine.Point := by
  obtain ⟨r, hr⟩ := hr_ex
  have hd_ne : d ≠ 0 := hd.ne
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hd_ne
    have h0 : ((d : ℤ) : K) = 0 := by rw [← hr]; ring
    exact_mod_cast h0
  obtain ⟨σ, hσr, hσ_inv, hσ_fix, hσ_anti⟩ :=
    quadField_galois_involution d hd K hdeg r hr
  let D : WeierstrassCurve ℚ := ⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩
  -- Galois involution `τ` on `(E.baseChange K).toAffine.Point`
  let τ : (E.toAffine ⁄ K).Point →+ (E.toAffine ⁄ K).Point :=
    Point.map (W' := E.toAffine) σ.toAlgHom
  have hτ_inv : ∀ P : (E.toAffine ⁄ K).Point, τ (τ P) = P := by
    rintro (_ | ⟨x, y, hxy⟩)
    · rfl
    · simp only [τ, Point.map_some, Point.some.injEq]
      exact ⟨hσ_inv x, hσ_inv y⟩
  -- 1. `AddEquiv` between `E.toAffine.Point` and `fixSubgroup τ`
  let φ_raw : E.toAffine.Point →+ (E.toAffine ⁄ K).Point :=
    Point.map (W' := E.toAffine) (F := ℚ) (Algebra.ofId ℚ K)
  have hφ_mem : ∀ P : E.toAffine.Point, φ_raw P ∈ fixSubgroup τ := by
    rintro (_ | ⟨x, y, hxy⟩)
    · rw [mem_fixSubgroup]; rfl
    · rw [mem_fixSubgroup]
      have h1 : (E.toAffine ⁄ K).Nonsingular (algebraMap ℚ K x) (algebraMap ℚ K y) :=
        (E.toAffine.baseChange_nonsingular (f := Algebra.ofId ℚ K)
          (Algebra.ofId ℚ K).injective x y).mpr hxy
      change Point.map σ.toAlgHom (Point.some (algebraMap ℚ K x) (algebraMap ℚ K y) h1) =
        Point.some (algebraMap ℚ K x) (algebraMap ℚ K y) h1
      rw [Point.map_some, Point.some.injEq]
      exact ⟨σ.commutes x, σ.commutes y⟩
  let φ_hom : E.toAffine.Point →+ fixSubgroup τ :=
    φ_raw.codRestrict (fixSubgroup τ) hφ_mem
  have hφ_bij : Function.Bijective φ_hom := by
    refine ⟨?_, ?_⟩
    · intro P Q hPQ
      apply Point.map_injective (W' := E.toAffine) (Algebra.ofId ℚ K)
      exact congrArg Subtype.val hPQ
    · rintro ⟨P, hP⟩
      rw [mem_fixSubgroup] at hP
      rcases P with _ | ⟨x, y, hxy⟩
      · exact ⟨0, Subtype.ext rfl⟩
      · dsimp only [τ] at hP
        rw [Point.map_some, Point.some.injEq] at hP
        obtain ⟨x₀, rfl⟩ := (hσ_fix x).mp hP.1
        obtain ⟨y₀, rfl⟩ := (hσ_fix y).mp hP.2
        have h₀ : E.toAffine.Nonsingular x₀ y₀ :=
          (E.toAffine.baseChange_nonsingular (f := Algebra.ofId ℚ K) (Algebra.ofId ℚ K).injective x₀ y₀).mp hxy
        refine ⟨Point.some x₀ y₀ h₀, Subtype.ext ?_⟩
        exact Point.map_some (W' := E.toAffine) (Algebra.ofId ℚ K) h₀
  let e_fix : E.toAffine.Point ≃+ fixSubgroup τ := AddEquiv.ofBijective φ_hom hφ_bij
  -- 2. `AddEquiv` between `D.toAffine.Point` and `antiFixSubgroup τ`
  let C : WeierstrassCurve.VariableChange K :=
    ⟨(Units.mk0 r hr0)⁻¹, 0, -(algebraMap ℚ K E.a₁) / 2, -(algebraMap ℚ K E.a₃) / 2⟩
  have hC_eq : (D.toAffine ⁄ K) = C • (E.toAffine ⁄ K) :=
    twist_baseChange_eq E.toAffine d r hr0 hr
  obtain ⟨θ, hθ_inj, hθ_some⟩ := exists_variableChange_hom (E.toAffine ⁄ K) (D.toAffine ⁄ K) C hC_eq
  let ψ_raw : D.toAffine.Point →+ (E.toAffine ⁄ K).Point :=
    θ.comp (Point.map (W' := D.toAffine) (F := ℚ) (Algebra.ofId ℚ K))
  have hψ_mem : ∀ P : D.toAffine.Point, ψ_raw P ∈ antiFixSubgroup τ := by
    intro P
    rw [mem_antiFixSubgroup]
    dsimp only [τ, ψ_raw, AddMonoidHom.comp_apply]
    rcases P with _ | ⟨x₀, y₀, h₀⟩
    · change Point.map σ.toAlgHom (θ 0) = -(θ 0)
      rw [map_zero, map_zero, neg_zero]
    · have hK : (D.toAffine ⁄ K).Nonsingular (algebraMap ℚ K x₀) (algebraMap ℚ K y₀) :=
        (D.toAffine.baseChange_nonsingular (f := Algebra.ofId ℚ K) (Algebra.ofId ℚ K).injective x₀ y₀).mpr h₀
      obtain ⟨h', he⟩ := hθ_some (algebraMap ℚ K x₀) (algebraMap ℚ K y₀) hK
      change Point.map σ.toAlgHom (θ (Point.some (algebraMap ℚ K x₀) (algebraMap ℚ K y₀) hK)) =
        -(θ (Point.some (algebraMap ℚ K x₀) (algebraMap ℚ K y₀) hK))
      rw [he, Point.map_some, Point.neg_some, Point.some.injEq]
      have hσi : σ.toAlgHom r⁻¹ = -r⁻¹ := by
        rw [map_inv₀, show σ.toAlgHom r = -r from hσr, inv_neg]
      simp only [C, Units.val_inv_eq_inv_val, Units.val_mk0, map_add, map_mul, map_pow, map_neg,
        map_div₀, map_zero, map_ofNat, AlgHom.commutes, hσi, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃]
      constructor <;> ring
  let ψ_hom : D.toAffine.Point →+ antiFixSubgroup τ :=
    ψ_raw.codRestrict (antiFixSubgroup τ) hψ_mem
  have hψ_bij : Function.Bijective ψ_hom := by
    refine ⟨?_, ?_⟩
    · intro P Q hPQ
      exact (hθ_inj.comp (Point.map_injective (W' := D.toAffine) (Algebra.ofId ℚ K)))
        (congrArg Subtype.val hPQ)
    · rintro ⟨P, hP⟩
      rw [mem_antiFixSubgroup] at hP
      rcases P with _ | ⟨x, y, hxy⟩
      · exact ⟨0, Subtype.ext (map_zero ψ_raw)⟩
      · dsimp only [τ] at hP
        rw [Point.map_some, Point.neg_some, Point.some.injEq] at hP
        obtain ⟨hx_fix, hy_anti⟩ := hP
        obtain ⟨x₀, rfl⟩ := (hσ_fix x).mp hx_fix
        -- Define `y₁ = y + (a₁ * x + a₃) / 2`, which satisfies `σ y₁ = -y₁`.
        set y₁ : K := y + (algebraMap ℚ K E.a₁) * (algebraMap ℚ K x₀) / 2 +
          (algebraMap ℚ K E.a₃) / 2
        have hy₁_anti : σ y₁ = -y₁ := by
          dsimp only [y₁]
          simp only [map_add, map_mul, map_div₀, map_ofNat, AlgEquiv.commutes]
          have hy' : σ y = -y - algebraMap ℚ K E.a₁ * algebraMap ℚ K x₀ -
              algebraMap ℚ K E.a₃ := by
            simpa [WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange_a₁,
              WeierstrassCurve.Affine.baseChange_a₃] using hy_anti
          rw [hy']
          ring
        obtain ⟨b, hb⟩ := (hσ_anti y₁).mp hy₁_anti
        -- Preimage on `D(ℚ)`: `(x_D, y_D) = (d * x₀, d^2 * b)`.
        set x_D : ℚ := (d : ℚ) * x₀
        set y_D : ℚ := (d : ℚ) ^ 2 * b
        have hC_inv : (E.toAffine ⁄ K) = C⁻¹ • (D.toAffine ⁄ K) := by
          rw [hC_eq, inv_smul_smul]
        have hxD_eq : ((C⁻¹).u : K) ^ 2 * algebraMap ℚ K x₀ + (C⁻¹).r = algebraMap ℚ K x_D := by
          have hCu : ((C⁻¹).u : K) = r := by
            simp [C, WeierstrassCurve.VariableChange.inv_def]
          have hCr : (C⁻¹).r = 0 := by
            simp [C, WeierstrassCurve.VariableChange.inv_def]
          rw [hCu, hCr, add_zero, hr]
          simp [x_D]
        have hyD_eq : ((C⁻¹).u : K) ^ 3 * y + ((C⁻¹).u : K) ^ 2 * (C⁻¹).s * algebraMap ℚ K x₀ +
            (C⁻¹).t = algebraMap ℚ K y_D := by
          have hCu : ((C⁻¹).u : K) = r := by
            simp [C, WeierstrassCurve.VariableChange.inv_def]
          have hCs : (C⁻¹).s = r * (algebraMap ℚ K E.a₁ / 2) := by
            simp [C, WeierstrassCurve.VariableChange.inv_def]; ring
          have hCt : (C⁻¹).t = r ^ 3 * (algebraMap ℚ K E.a₃ / 2) := by
            simp [C, WeierstrassCurve.VariableChange.inv_def]; ring
          rw [hCu, hCs, hCt]
          have hy_eq : y = algebraMap ℚ K b * r -
              (algebraMap ℚ K E.a₁) * (algebraMap ℚ K x₀) / 2 -
              (algebraMap ℚ K E.a₃) / 2 := by
            dsimp only [y₁] at hb; linear_combination -hb
          rw [hy_eq]
          have hr4 : r ^ 4 = ((d : K) ^ 2) := by
            calc r ^ 4 = (r ^ 2) ^ 2 := by ring
              _ = (d : K) ^ 2 := by rw [hr]
          simp only [y_D, map_mul, map_pow, map_intCast]
          linear_combination (algebraMap ℚ K b) * hr4
        have hDK : (D.toAffine ⁄ K).Nonsingular (algebraMap ℚ K x_D) (algebraMap ℚ K y_D) := by
          rw [← hxD_eq, ← hyD_eq]
          exact vb_nonsingular (D.toAffine ⁄ K) (E.toAffine ⁄ K) C⁻¹ hC_inv hxy
        have hD₀ : D.toAffine.Nonsingular x_D y_D :=
          (D.toAffine.baseChange_nonsingular (f := Algebra.ofId ℚ K) (Algebra.ofId ℚ K).injective x_D y_D).mp hDK
        refine ⟨Point.some x_D y_D hD₀, Subtype.ext ?_⟩
        change θ (Point.some (algebraMap ℚ K x_D) (algebraMap ℚ K y_D) hDK) =
          Point.some (algebraMap ℚ K x₀) y hxy
        obtain ⟨h', he⟩ := hθ_some (algebraMap ℚ K x_D) (algebraMap ℚ K y_D) hDK
        rw [he, Point.some.injEq]
        have hy_eq : y = algebraMap ℚ K b * r -
            (algebraMap ℚ K E.a₁) * (algebraMap ℚ K x₀) / 2 -
            (algebraMap ℚ K E.a₃) / 2 := by
          dsimp only [y₁] at hb; linear_combination -hb
        simp only [C, x_D, y_D, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow,
          map_intCast, ← hr]
        constructor
        · field_simp [hr0]; ring
        · rw [hy_eq]
          field_simp [hr0]
          ring
  let e_anti : D.toAffine.Point ≃+ antiFixSubgroup τ := AddEquiv.ofBijective ψ_hom hψ_bij
  -- 3. Combine eigenspace rank decomposition with the two `AddEquiv`s
  have hdecomp := rank_eq_rank_fix_add_rank_antiFix τ hτ_inv
  rw [hdecomp, e_fix.toIntLinearEquiv.rank_eq, e_anti.toIntLinearEquiv.rank_eq]

end TwistRankSolution


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro E _ d K _ _ _ hd hdeg hr
  exact TwistRankSolution.baseChange_rank_eq_add_twist E d K hd hdeg hr
