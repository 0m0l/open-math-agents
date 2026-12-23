import OMAReductions.R_Erdos241_erdos_241_R2_H2_R1
import Mathlib

/-!
# Bose-Chowla lower bound for Erdős Problem 241 (`Erdos241.erdos_241.R2.H2.R1.H1`)

We prove that for every `k ≥ 1`, eventually `k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3`.

The proof has three self-contained parts:
1. **Bose-Chowla `B_3` construction**: for any prime `p` with `p ^ 3 ≤ N`, taking a primitive
   root `g` of `GaloisField p 3` and the discrete logarithms `a_c ∈ {1, ..., p ^ 3 - 1}` of
   `g + c` (`c ∈ ZMod p`) yields a `B_3`-subset of `Icc 1 N` of cardinality `p`, so
   `p ≤ Erdos241.f N 3`.
2. **Newman's Tauberian theorem via a rectangle contour**: for a bounded measurable function
   `f : ℝ → ℝ` whose Laplace transform extends holomorphically to an open neighborhood of
   `{z : ℂ | 0 ≤ z.re}`, `∫ u in 0..T, f u` converges as `T → ∞`. We carry out Newman's
   contour argument using rectangles `[-δ, R] × [-R, R]` and `[-R, R] × [-R, R]` via Mathlib's
   `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` and `dslope`.
3. **Prime Number Theorem (`θ x / x → 1`) and prime density in `[(k / (k + 1)) x, x]`**:
   applying Newman's theorem to `f u = ψ (exp u) / exp u - 1` using Mathlib's
   `DirichletCharacter.LFunctionTrivChar₁ 1` and `riemannZeta_ne_zero_of_one_le_re` gives
   `ψ x / x → 1`, hence `θ x / x → 1`, producing a prime `p` with
   `(k / (k + 1)) * N ^ (1 / 3) < p ≤ N ^ (1 / 3)` for all sufficiently large `N`.
-/

namespace OMA.P_Erdos241_R2_H2_R1_H1

open Filter Finset MeasureTheory Topology Complex Polynomial
open scoped Chebyshev

/-! ### Part 1: Bose-Chowla `B_3` Construction -/

section BoseChowla

private lemma aeval_generator_eq_zero_of_natDegree_le_two {p : ℕ} [hp : Fact p.Prime]
    (g : (GaloisField p 3)ˣ) (hg : ∀ u : (GaloisField p 3)ˣ, u ∈ Subgroup.zpowers g)
    {P : (ZMod p)[X]} (hdeg : P.natDegree ≤ 2)
    (heval : Polynomial.aeval (g : GaloisField p 3) P = 0) : P = 0 := by
  let K := GaloisField p 3
  letI : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 3 (by decide : 3 ≠ 0)
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpow_surj : ∀ x : K, x ≠ 0 → ∃ m : ℕ, (g : K) ^ m = x := by
    intro x hx
    have hmem : Units.mk0 x hx ∈ Subgroup.zpowers g := hg (Units.mk0 x hx)
    obtain ⟨k, hk⟩ := hmem
    have hord_pos : 0 < orderOf g := orderOf_pos g
    have hmod_nn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by positivity)
    refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
    have hzpow : g ^ ((k % (orderOf g : ℤ)).toNat : ℕ) = Units.mk0 x hx := by
      dsimp only at hk
      rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn, zpow_mod_orderOf, hk]
    simpa using congrArg Units.val hzpow
  have hP_eq : P = C (P.coeff 0) + C (P.coeff 1) * X + C (P.coeff 2) * X ^ 2 := by
    ext k
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 3)]
  have hev : algebraMap (ZMod p) K (P.coeff 0) +
      algebraMap (ZMod p) K (P.coeff 1) * (g : K) +
      algebraMap (ZMod p) K (P.coeff 2) * (g : K) ^ 2 = 0 := by
    have h := heval
    rw [hP_eq] at h
    simpa [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X] using h
  by_cases h2 : P.coeff 2 = 0
  · by_cases h1 : P.coeff 1 = 0
    · have h0 : P.coeff 0 = 0 := by
        rw [h1, h2] at hev
        simp only [map_zero, zero_mul, add_zero] at hev
        exact (algebraMap (ZMod p) K).injective (by simpa using hev)
      rw [hP_eq, h0, h1, h2]
      simp
    · -- Degree 1: `g` lies in the base field `ZMod p`, contradiction.
      exfalso
      let r : ZMod p := -P.coeff 0 / P.coeff 1
      have hg_eq : (g : K) = algebraMap (ZMod p) K r := by
        have h1K : algebraMap (ZMod p) K (P.coeff 1) ≠ 0 := by
          intro hz
          exact h1 ((algebraMap (ZMod p) K).injective (by simpa using hz))
        rw [h2, map_zero, zero_mul, add_zero] at hev
        have hmul : algebraMap (ZMod p) K (P.coeff 1) * (g : K) =
            algebraMap (ZMod p) K (-P.coeff 0) := by
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_right hev
        have hdiv : (g : K) = algebraMap (ZMod p) K (-P.coeff 0) /
            algebraMap (ZMod p) K (P.coeff 1) := eq_div_of_mul_eq h1K (by rw [mul_comm]; exact hmul)
        rw [hdiv, ← map_div₀]
      have hsurj : Function.Surjective (algebraMap (ZMod p) K) := by
        intro x
        by_cases hx : x = 0
        · exact ⟨0, by simp [hx]⟩
        · obtain ⟨m, hm⟩ := hpow_surj x hx
          exact ⟨r ^ m, by rw [map_pow, ← hg_eq, hm]⟩
      have hle : Fintype.card K ≤ Fintype.card (ZMod p) := Fintype.card_le_of_surjective _ hsurj
      rw [hcardK, ZMod.card] at hle
      have hlt : p < p ^ 3 := by
        calc p = p * 1 := (mul_one p).symm
          _ < p * (p * p) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
          _ = p ^ 3 := by ring
      omega
  · -- Degree 2: every element of `K` is `a + b * g`, contradiction (`p ^ 3 ≤ p ^ 2`).
    exfalso
    let u : ZMod p := -P.coeff 1 / P.coeff 2
    let v : ZMod p := -P.coeff 0 / P.coeff 2
    have hg2 : (g : K) ^ 2 = algebraMap (ZMod p) K v + algebraMap (ZMod p) K u * (g : K) := by
      have h2K : algebraMap (ZMod p) K (P.coeff 2) ≠ 0 := by
        intro hz
        exact h2 ((algebraMap (ZMod p) K).injective (by simpa using hz))
      have hmul : algebraMap (ZMod p) K (P.coeff 2) * (g : K) ^ 2 =
          -(algebraMap (ZMod p) K (P.coeff 0) + algebraMap (ZMod p) K (P.coeff 1) * (g : K)) :=
        eq_neg_of_add_eq_zero_right hev
      have hdiv : (g : K) ^ 2 =
          -(algebraMap (ZMod p) K (P.coeff 0) + algebraMap (ZMod p) K (P.coeff 1) * (g : K)) /
          algebraMap (ZMod p) K (P.coeff 2) :=
        eq_div_of_mul_eq h2K (by rw [mul_comm]; exact hmul)
      rw [hdiv]
      dsimp [u, v]
      simp only [map_div₀, map_neg]
      ring
    let Φ : ZMod p × ZMod p → K := fun ab =>
      algebraMap (ZMod p) K ab.1 + algebraMap (ZMod p) K ab.2 * (g : K)
    have hpow_mem : ∀ m : ℕ, ∃ ab : ZMod p × ZMod p, Φ ab = (g : K) ^ m := by
      intro m
      induction m with
      | zero => exact ⟨(1, 0), by simp [Φ]⟩
      | succ m ih =>
        obtain ⟨⟨a, b⟩, hab⟩ := ih
        refine ⟨(b * v, a + b * u), ?_⟩
        dsimp [Φ] at hab ⊢
        rw [pow_succ, ← hab, add_mul, mul_assoc, ← sq, hg2, map_mul, map_add, map_mul]
        ring
    have hsurj : Function.Surjective Φ := by
      intro x
      by_cases hx : x = 0
      · exact ⟨(0, 0), by simp [Φ, hx]⟩
      · obtain ⟨m, hm⟩ := hpow_surj x hx
        obtain ⟨ab, hab⟩ := hpow_mem m
        exact ⟨ab, hab.trans hm⟩
    have hle : Fintype.card K ≤ Fintype.card (ZMod p × ZMod p) :=
      Fintype.card_le_of_surjective Φ hsurj
    rw [hcardK, Fintype.card_prod, ZMod.card] at hle
    have hlt : p * p < p ^ 3 := by
      calc p * p = p * p * 1 := (mul_one _).symm
        _ < p * p * p := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = p ^ 3 := by ring
    omega

private lemma multiset_card_three_iff {α : Type*} [DecidableEq α] {m : Multiset α} :
    m.card = 3 ↔ ∃ a b c : α, m = {a, b, c} := by
  constructor
  · intro h
    have hm0 : m ≠ 0 := by intro hm; rw [hm] at h; simp at h
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm0
    set m1 := m.erase a
    have hm1_eq : m = a ::ₘ m1 := (Multiset.cons_erase ha).symm
    have h1 : m1.card = 2 := by rw [hm1_eq, Multiset.card_cons] at h; omega
    have hm10 : m1 ≠ 0 := by intro hm; rw [hm] at h1; simp at h1
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hm10
    set m2 := m1.erase b
    have hm2_eq : m1 = b ::ₘ m2 := (Multiset.cons_erase hb).symm
    have h2 : m2.card = 1 := by rw [hm2_eq, Multiset.card_cons] at h1; omega
    have hm20 : m2 ≠ 0 := by intro hm; rw [hm] at h2; simp at h2
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hm20
    set m3 := m2.erase c
    have hm3_eq : m2 = c ::ₘ m3 := (Multiset.cons_erase hc).symm
    have h3 : m3 = 0 := Multiset.card_eq_zero.mp (by rw [hm3_eq, Multiset.card_cons] at h2; omega)
    refine ⟨a, b, c, ?_⟩
    rw [hm1_eq, hm2_eq, hm3_eq, h3]
    rfl
  · rintro ⟨a, b, c, rfl⟩
    simp

private lemma poly_cubic_diff_natDegree_le_two {R : Type*} [CommRing R] (c₁ c₂ c₃ d₁ d₂ d₃ : R) :
    ((X + C c₁) * (X + C c₂) * (X + C c₃) -
      (X + C d₁) * (X + C d₂) * (X + C d₃) : R[X]).natDegree ≤ 2 := by
  have hexp : (X + C c₁) * (X + C c₂) * (X + C c₃) -
      (X + C d₁) * (X + C d₂) * (X + C d₃) =
      C ((c₁ + c₂ + c₃) - (d₁ + d₂ + d₃)) * X ^ 2 +
      C ((c₁ * c₂ + c₁ * c₃ + c₂ * c₃) - (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)) * X +
      C (c₁ * c₂ * c₃ - d₁ * d₂ * d₃) := by
    simp only [map_sub, map_add, map_mul]
    ring
  rw [hexp]
  have h2 : (C ((c₁ + c₂ + c₃) - (d₁ + d₂ + d₃)) * X ^ 2 : R[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)
  have h1 : (C ((c₁ * c₂ + c₁ * c₃ + c₂ * c₃) - (d₁ * d₂ + d₁ * d₃ + d₂ * d₃)) * X : R[X]).natDegree ≤ 2 :=
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by omega)
  have h0 : (C (c₁ * c₂ * c₃ - d₁ * d₂ * d₃) : R[X]).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_C]
    omega
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le h2 h1)) h0)

/-- Bose-Chowla (1962): for any prime `p` with `p ^ 3 ≤ N`, `p ≤ Erdos241.f N 3`. -/
private lemma bose_chowla_le_f {p N : ℕ} (hp : p.Prime) (hN : p ^ 3 ≤ N) :
    p ≤ Erdos241.f N 3 := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 3
  letI : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 3 (by decide : 3 ≠ 0)
  have hp2 : 2 ≤ p := hp.two_le
  have hMpos : 1 ≤ p ^ 3 - 1 := by
    have : 2 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = p ^ 3 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardK]
  have hg_pow_M : (g : K) ^ (p ^ 3 - 1) = 1 := by
    have h := pow_orderOf_eq_one g
    rw [hord] at h
    simpa using congrArg Units.val h
  have hne_add : ∀ c : ZMod p, (g : K) + algebraMap (ZMod p) K c ≠ 0 := by
    intro c hz
    have hP : (X + C c : (ZMod p)[X]) = 0 :=
      aeval_generator_eq_zero_of_natDegree_le_two g hg
        (by rw [Polynomial.natDegree_X_add_C]; omega)
        (by simpa [map_add, Polynomial.aeval_X, Polynomial.aeval_C] using hz)
    have h1 : (X + C c : (ZMod p)[X]).coeff 1 = 0 := by rw [hP]; simp
    simp at h1
  have hex_log : ∀ c : ZMod p, ∃ a : ℕ, 1 ≤ a ∧ a ≤ p ^ 3 - 1 ∧
      (g : K) ^ a = (g : K) + algebraMap (ZMod p) K c := by
    intro c
    let u : Kˣ := Units.mk0 ((g : K) + algebraMap (ZMod p) K c) (hne_add c)
    obtain ⟨k, hk⟩ := hg u
    have hord_pos : 0 < orderOf g := orderOf_pos g
    have hmod_nn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by positivity)
    let r : ℕ := (k % (orderOf g : ℤ)).toNat
    have hr_lt : r < p ^ 3 - 1 := by
      have h1 : k % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos k (by positivity)
      have h2 : r < orderOf g := by omega
      omega
    have hgr : (g : K) ^ r = (g : K) + algebraMap (ZMod p) K c := by
      have hpow : g ^ r = u := by
        dsimp only at hk
        dsimp [r]
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn, zpow_mod_orderOf, hk]
      simpa [u] using congrArg Units.val hpow
    by_cases hr0 : r = 0
    · refine ⟨p ^ 3 - 1, hMpos, le_rfl, ?_⟩
      rw [hg_pow_M, ← pow_zero (g : K), ← hr0, hgr]
    · exact ⟨r, by omega, hr_lt.le, hgr⟩
  choose φ hφ1 hφle hφeq using hex_log
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ heq
    have h1 : (g : K) + algebraMap (ZMod p) K c₁ = (g : K) + algebraMap (ZMod p) K c₂ := by
      rw [← hφeq c₁, ← hφeq c₂, heq]
    exact (algebraMap (ZMod p) K).injective (add_left_cancel h1)
  let A : Finset ℕ := Finset.univ.image φ
  have hA_card : A.card = p := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ZMod.card]
  have hA_sub : A ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨hφ1 c, (hφle c).trans (by omega)⟩
  have hA_B3 : ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = 3 → m₂.card = 3 →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ hmem₁ hmem₂ hsum
    obtain ⟨a₁, a₂, a₃, rfl⟩ := multiset_card_three_iff.mp hm₁
    obtain ⟨b₁, b₂, b₃, rfl⟩ := multiset_card_three_iff.mp hm₂
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (hmem₁ a₁ (by simp))
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (hmem₁ a₂ (by simp))
    obtain ⟨c₃, _, rfl⟩ := Finset.mem_image.mp (hmem₁ a₃ (by simp))
    obtain ⟨d₁, _, rfl⟩ := Finset.mem_image.mp (hmem₂ b₁ (by simp))
    obtain ⟨d₂, _, rfl⟩ := Finset.mem_image.mp (hmem₂ b₂ (by simp))
    obtain ⟨d₃, _, rfl⟩ := Finset.mem_image.mp (hmem₂ b₃ (by simp))
    have hsum' : φ c₁ + φ c₂ + φ c₃ = φ d₁ + φ d₂ + φ d₃ := by
      simpa [add_assoc] using hsum
    let P : (ZMod p)[X] := (X + C c₁) * (X + C c₂) * (X + C c₃)
    let Q : (ZMod p)[X] := (X + C d₁) * (X + C d₂) * (X + C d₃)
    have hevalPQ : Polynomial.aeval (g : K) (P - Q) = 0 := by
      rw [map_sub, sub_eq_zero]
      have hP : Polynomial.aeval (g : K) P = (g : K) ^ (φ c₁ + φ c₂ + φ c₃) := by
        simp only [P, map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
          ← hφeq, pow_add]
      have hQ : Polynomial.aeval (g : K) Q = (g : K) ^ (φ d₁ + φ d₂ + φ d₃) := by
        simp only [Q, map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
          ← hφeq, pow_add]
      rw [hP, hQ, hsum']
    have hdegPQ : (P - Q).natDegree ≤ 2 :=
      poly_cubic_diff_natDegree_le_two c₁ c₂ c₃ d₁ d₂ d₃
    have hPQ : P = Q := sub_eq_zero.mp (aeval_generator_eq_zero_of_natDegree_le_two g hg hdegPQ hevalPQ)
    have hroots_lin : ∀ c : ZMod p, (X + C c : (ZMod p)[X]).roots = {-c} := by
      intro c
      have h : (X + C c : (ZMod p)[X]) = X - C (-c) := by simp [sub_eq_add_neg]
      rw [h, Polynomial.roots_X_sub_C]
    have hne_lin : ∀ c : ZMod p, (X + C c : (ZMod p)[X]) ≠ 0 := fun c => by
      have h : (X + C c : (ZMod p)[X]) = X - C (-c) := by simp [sub_eq_add_neg]
      rw [h]; exact Polynomial.X_sub_C_ne_zero _
    have hroots_P : P.roots = {-c₁, -c₂, -c₃} := by
      dsimp [P]
      rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne_lin c₁) (hne_lin c₂)) (hne_lin c₃)),
        Polynomial.roots_mul (mul_ne_zero (hne_lin c₁) (hne_lin c₂)),
        hroots_lin c₁, hroots_lin c₂, hroots_lin c₃]
      simp [Multiset.insert_eq_cons]
    have hroots_Q : Q.roots = {-d₁, -d₂, -d₃} := by
      dsimp [Q]
      rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne_lin d₁) (hne_lin d₂)) (hne_lin d₃)),
        Polynomial.roots_mul (mul_ne_zero (hne_lin d₁) (hne_lin d₂)),
        hroots_lin d₁, hroots_lin d₂, hroots_lin d₃]
      simp [Multiset.insert_eq_cons]
    have hreq : ({-c₁, -c₂, -c₃} : Multiset (ZMod p)) = {-d₁, -d₂, -d₃} := by
      rw [← hroots_P, ← hroots_Q, hPQ]
    have hmap := congrArg (Multiset.map (fun x : ZMod p => φ (-x))) hreq
    simpa [neg_neg] using hmap
  -- `A` belongs to the candidate family in `Erdos241.f N 3`.
  rw [← hA_card]
  unfold Erdos241.f
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hA_sub, hA_B3⟩

end BoseChowla

/-! ### Part 2: Rectangle-Contour Newman Tauberian Theorem -/

section NewmanTauberian

/-- Integral of `x ↦ c / (x ^ 2 + c ^ 2)` on `[a, b]` is `arctan (b / c) - arctan (a / c)`. -/
private lemma intervalIntegral_const_div_sq_add_sq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ∫ x in a..b, c / (x ^ 2 + c ^ 2) = Real.arctan (b / c) - Real.arctan (a / c) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
    have h2 := (Real.hasDerivAt_arctan (x / c)).comp x h1
    refine h2.congr_deriv ?_
    have hc0 : c ≠ 0 := hc.ne'
    have hpos1 : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hpos2 : 1 + (x / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc0, hpos1, hpos2]
    ring
  have hcont : Continuous (fun x : ℝ => c / (x ^ 2 + c ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)

/-- Integral of `y ↦ y / (c ^ 2 + y ^ 2)` on `[-R, R]` is `0`. -/
private lemma intervalIntegral_id_div_sq_add_sq_symm {c : ℝ} (hc : c ≠ 0) (R : ℝ) :
    ∫ y in (-R)..R, y / (c ^ 2 + y ^ 2) = 0 := by
  have hderiv : ∀ y ∈ Set.uIcc (-R) R,
      HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (c ^ 2 + t ^ 2))
        (y / (c ^ 2 + y ^ 2)) y := by
    intro y _
    have hpos : 0 < c ^ 2 + y ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => c ^ 2 + t ^ 2) (2 * y) y := by
      have := (hasDerivAt_pow 2 y).const_add (c ^ 2)
      simpa using this
    have h2 := (h1.log hpos.ne').const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    have hne : c ^ 2 + y ^ 2 ≠ 0 := hpos.ne'
    field_simp [hne]
  have hcont : Continuous (fun y : ℝ => y / (c ^ 2 + y ^ 2)) :=
    continuous_id.div (by fun_prop) (fun y => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-R) R)]
  simp

/-- Contour integral of `z ↦ z⁻¹` around the boundary of `[a, b] × [-R, R]` (`a < 0 < b`, `0 < R`)
equals `2 * π * I`. -/
private lemma integral_boundary_rect_inv {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R) :
    (∫ x in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) - (∫ x in a..b, ((x : ℂ) + (R : ℝ) * I)⁻¹) +
      I • (∫ y in (-R)..R, ((b : ℂ) + (y : ℝ) * I)⁻¹) -
      I • (∫ y in (-R)..R, ((a : ℂ) + (y : ℝ) * I)⁻¹) = (2 * Real.pi : ℂ) * I := by
  have hinv_split : ∀ (u v : ℝ), u ^ 2 + v ^ 2 ≠ 0 →
      ((u : ℂ) + (v : ℂ) * I)⁻¹ =
        ((u / (u ^ 2 + v ^ 2) : ℝ) : ℂ) - ((v / (u ^ 2 + v ^ 2) : ℝ) : ℂ) * I := by
    intro u v huv
    have hne : (u : ℂ) + (v : ℂ) * I ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, zero_re, add_im, mul_im, zero_add, zero_im] at hre him
      rw [hre, him] at huv
      simp at huv
    refine inv_eq_of_mul_eq_one_right ?_
    push_cast
    have huvC : ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) ≠ 0 := by exact_mod_cast huv
    field_simp [huvC]
    ring_nf
    rw [I_sq]
    ring
  -- Horizontal pair: bottom minus top = `2 * I * (arctan (b / R) - arctan (a / R))`.
  have hhoriz : (∫ x in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (R : ℝ) * I)⁻¹) =
      (2 * (Real.arctan (b / R) - Real.arctan (a / R)) : ℝ) * I := by
    have hint1 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (-R : ℝ) * I)⁻¹) volume a b := by
      refine Continuous.intervalIntegrable ?_ a b
      refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
      intro h
      have him := congrArg Complex.im h
      simp at him
      linarith
    have hint2 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (R : ℝ) * I)⁻¹) volume a b := by
      refine Continuous.intervalIntegrable ?_ a b
      refine Continuous.inv₀ (by fun_prop) (fun x => ?_)
      intro h
      have him := congrArg Complex.im h
      simp at him
      linarith
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hfun : ∀ x : ℝ, ((x : ℂ) + (-R : ℝ) * I)⁻¹ - ((x : ℂ) + (R : ℝ) * I)⁻¹ =
        ((2 * (R / (x ^ 2 + R ^ 2)) : ℝ) : ℂ) * I := by
      intro x
      have hpos : x ^ 2 + R ^ 2 ≠ 0 := by positivity
      have hpos' : x ^ 2 + (-R) ^ 2 ≠ 0 := by rw [neg_sq]; positivity
      rw [hinv_split x (-R) hpos', hinv_split x R hpos]
      push_cast
      ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, intervalIntegral_const_div_sq_add_sq hR a b]
  -- Vertical integral helper for `c ≠ 0`: `∫ y in (-R)..R, (c + y * I)⁻¹ = ∫ y, c/(c^2+y^2)`.
  have hvert : ∀ {c : ℝ} (hc : c ≠ 0),
      ∫ y in (-R)..R, ((c : ℂ) + (y : ℝ) * I)⁻¹ =
        ((∫ y in (-R)..R, (c / (c ^ 2 + y ^ 2) : ℝ)) : ℂ) := by
    intro c hc
    have hfun : ∀ y : ℝ, ((c : ℂ) + (y : ℝ) * I)⁻¹ =
        ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) - ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I := fun y =>
      hinv_split c y (by positivity)
    simp_rw [hfun]
    have hcont1 : Continuous (fun y : ℝ => ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun y => by positivity))
    have hcont2 : Continuous (fun y : ℝ => ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) * I) :=
      (Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) (fun y => by positivity))).mul
        continuous_const
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, intervalIntegral_id_div_sq_add_sq_symm hc R]
    simp
  have hright : ∫ y in (-R)..R, ((b : ℂ) + (y : ℝ) * I)⁻¹ =
      ((2 * Real.arctan (R / b) : ℝ) : ℂ) := by
    rw [hvert hb.ne', intervalIntegral.integral_ofReal]
    congr 1
    have hcomm : (fun y : ℝ => b / (b ^ 2 + y ^ 2)) = (fun y : ℝ => b / (y ^ 2 + b ^ 2)) := by
      ext y; ring
    rw [hcomm, intervalIntegral_const_div_sq_add_sq hb (-R) R, neg_div, Real.arctan_neg]
    ring
  have hleft : ∫ y in (-R)..R, ((a : ℂ) + (y : ℝ) * I)⁻¹ =
      ((-2 * Real.arctan (R / (-a)) : ℝ) : ℂ) := by
    rw [hvert ha.ne, intervalIntegral.integral_ofReal]
    congr 1
    have ha' : 0 < -a := neg_pos.mpr ha
    have hcomm : (fun y : ℝ => a / (a ^ 2 + y ^ 2)) =
        (fun y : ℝ => -((-a) / (y ^ 2 + (-a) ^ 2))) := by
      ext y; ring
    rw [hcomm, intervalIntegral.integral_neg,
      intervalIntegral_const_div_sq_add_sq ha' (-R) R, neg_div, Real.arctan_neg]
    ring
  rw [hhoriz, hright, hleft]
  simp only [smul_eq_mul]
  have hat_b : Real.arctan (b / R) + Real.arctan (R / b) = Real.pi / 2 := by
    have h1 := Real.arctan_inv_of_pos (div_pos hb hR)
    rw [inv_div] at h1
    linarith
  have hat_a : Real.arctan ((-a) / R) + Real.arctan (R / (-a)) = Real.pi / 2 := by
    have h1 := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hR)
    rw [inv_div] at h1
    linarith
  have hat_neg : Real.arctan (a / R) = -Real.arctan ((-a) / R) := by
    rw [neg_div, Real.arctan_neg, neg_neg]
  have hsumR : 2 * (Real.arctan (b / R) - Real.arctan (a / R)) +
      2 * Real.arctan (R / b) - (-2 * Real.arctan (R / (-a))) = 2 * Real.pi := by
    linarith
  calc ((2 * (Real.arctan (b / R) - Real.arctan (a / R)) : ℝ) : ℂ) * I +
        I * ((2 * Real.arctan (R / b) : ℝ) : ℂ) -
        I * ((-2 * Real.arctan (R / (-a)) : ℝ) : ℂ)
      = ((2 * (Real.arctan (b / R) - Real.arctan (a / R)) +
          2 * Real.arctan (R / b) - (-2 * Real.arctan (R / (-a))) : ℝ) : ℂ) * I := by
        push_cast; ring
    _ = (2 * Real.pi : ℂ) * I := by rw [hsumR]; push_cast; rfl

/-- Cauchy's integral formula at `0` on a rectangle `[a, b] × [-R, R]` (`a < 0 < b`, `0 < R`). -/
private lemma cauchy_rect_origin {h : ℂ → ℂ} {Ω : Set ℂ} {a b R : ℝ}
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (hΩ : IsOpen Ω) (hrect : Set.uIcc a b ×ℂ Set.uIcc (-R) R ⊆ Ω)
    (hh : DifferentiableOn ℂ h Ω) :
    (2 * Real.pi : ℂ) * I * h 0 =
      (∫ x in a..b, h ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) -
      (∫ x in a..b, h ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) +
      I • (∫ y in (-R)..R, h ((b : ℂ) + (y : ℝ) * I) / ((b : ℂ) + (y : ℝ) * I)) -
      I • (∫ y in (-R)..R, h ((a : ℂ) + (y : ℝ) * I) / ((a : ℂ) + (y : ℝ) * I)) := by
  have h0_mem : (0 : ℂ) ∈ Ω := by
    apply hrect
    refine ⟨?_, ?_⟩
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by simp [ha.le], by simp [hb.le]⟩
    · rw [Set.uIcc_of_le (by linarith)]; exact ⟨by simp [hR.le], by simp [hR.le]⟩
  have hdslope : DifferentiableOn ℂ (dslope h 0) Ω :=
    (Complex.differentiableOn_dslope (hΩ.mem_nhds h0_mem)).mpr hh
  let z0 : ℂ := (a : ℂ) + (-R : ℝ) * I
  let w0 : ℂ := (b : ℂ) + (R : ℝ) * I
  have hz0_re : z0.re = a := by simp [z0]
  have hz0_im : z0.im = -R := by simp [z0]
  have hw0_re : w0.re = b := by simp [w0]
  have hw0_im : w0.im = R := by simp [w0]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope h 0) z0 w0
    (by
      rw [hz0_re, hw0_re, hz0_im, hw0_im]
      exact hdslope.mono hrect)
  rw [hz0_re, hw0_re, hz0_im, hw0_im] at hcauchy
  -- Helper: on any vertical/horizontal line avoiding `0`, `dslope h 0 ζ = h ζ / ζ - h 0 * ζ⁻¹`.
  have hds_eq : ∀ ζ : ℂ, ζ ≠ 0 → dslope h 0 ζ = h ζ / ζ - h 0 * ζ⁻¹ := by
    intro ζ hζ
    rw [dslope_of_ne h hζ, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (h 0) ζ]
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-R : ℝ) * I ≠ 0 := fun x h0 => by
    have := congrArg Complex.im h0; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + (R : ℝ) * I ≠ 0 := fun x h0 => by
    have := congrArg Complex.im h0; simp at this; linarith
  have hne_right : ∀ y : ℝ, (b : ℂ) + (y : ℝ) * I ≠ 0 := fun y h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hne_left : ∀ y : ℝ, (a : ℂ) + (y : ℝ) * I ≠ 0 := fun y h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  -- Continuity of `h ζ / ζ` and `h 0 * ζ⁻¹` on each of the 4 segments.
  have hcont_h : ContinuousOn h (Set.uIcc a b ×ℂ Set.uIcc (-R) R) :=
    hh.continuousOn.mono hrect
  have hint_bot1 : IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (hcont_h.comp (by fun_prop) (fun x hx => ⟨by simpa using hx, ?_⟩)).div
      (by fun_prop) (fun x _ => hne_bot x)
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    simp [hR.le]
  have hint_bot2 : IntervalIntegrable (fun x : ℝ => h 0 * ((x : ℂ) + (-R : ℝ) * I)⁻¹) volume a b :=
    (Continuous.mul continuous_const ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (-R : ℝ) * I).inv₀ hne_bot)).intervalIntegrable a b
  have hint_top1 : IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (hcont_h.comp (by fun_prop) (fun x hx => ⟨by simpa using hx, ?_⟩)).div
      (by fun_prop) (fun x _ => hne_top x)
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    simp [hR.le]
  have hint_top2 : IntervalIntegrable (fun x : ℝ => h 0 * ((x : ℂ) + (R : ℝ) * I)⁻¹) volume a b :=
    (Continuous.mul continuous_const ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (R : ℝ) * I).inv₀ hne_top)).intervalIntegrable a b
  have hint_right1 : IntervalIntegrable (fun y : ℝ => h ((b : ℂ) + (y : ℝ) * I) / ((b : ℂ) + (y : ℝ) * I)) volume (-R) R := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (hcont_h.comp (by fun_prop) (fun y hy => ⟨?_, by simpa using hy⟩)).div
      (by fun_prop) (fun y _ => hne_right y)
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    simp [show a ≤ b by linarith]
  have hint_right2 : IntervalIntegrable (fun y : ℝ => h 0 * ((b : ℂ) + (y : ℝ) * I)⁻¹) volume (-R) R :=
    (Continuous.mul continuous_const ((by fun_prop : Continuous fun y : ℝ => (b : ℂ) + (y : ℝ) * I).inv₀ hne_right)).intervalIntegrable (-R) R
  have hint_left1 : IntervalIntegrable (fun y : ℝ => h ((a : ℂ) + (y : ℝ) * I) / ((a : ℂ) + (y : ℝ) * I)) volume (-R) R := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (hcont_h.comp (by fun_prop) (fun y hy => ⟨?_, by simpa using hy⟩)).div
      (by fun_prop) (fun y _ => hne_left y)
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    simp [show a ≤ b by linarith]
  have hint_left2 : IntervalIntegrable (fun y : ℝ => h 0 * ((a : ℂ) + (y : ℝ) * I)⁻¹) volume (-R) R :=
    (Continuous.mul continuous_const ((by fun_prop : Continuous fun y : ℝ => (a : ℂ) + (y : ℝ) * I).inv₀ hne_left)).intervalIntegrable (-R) R
  have h1 : ∫ x in a..b, dslope h 0 ((x : ℂ) + (-R : ℝ) * I) =
      (∫ x in a..b, h ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I)) -
      h 0 * (∫ x in a..b, ((x : ℂ) + (-R : ℝ) * I)⁻¹) := by
    simp_rw [fun x => hds_eq _ (hne_bot x)]
    rw [intervalIntegral.integral_sub hint_bot1 hint_bot2, intervalIntegral.integral_const_mul]
  have h2 : ∫ x in a..b, dslope h 0 ((x : ℂ) + (R : ℝ) * I) =
      (∫ x in a..b, h ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I)) -
      h 0 * (∫ x in a..b, ((x : ℂ) + (R : ℝ) * I)⁻¹) := by
    simp_rw [fun x => hds_eq _ (hne_top x)]
    rw [intervalIntegral.integral_sub hint_top1 hint_top2, intervalIntegral.integral_const_mul]
  have h3 : ∫ y in (-R)..R, dslope h 0 ((b : ℂ) + (y : ℝ) * I) =
      (∫ y in (-R)..R, h ((b : ℂ) + (y : ℝ) * I) / ((b : ℂ) + (y : ℝ) * I)) -
      h 0 * (∫ y in (-R)..R, ((b : ℂ) + (y : ℝ) * I)⁻¹) := by
    simp_rw [fun y => hds_eq _ (hne_right y)]
    rw [intervalIntegral.integral_sub hint_right1 hint_right2, intervalIntegral.integral_const_mul]
  have h4 : ∫ y in (-R)..R, dslope h 0 ((a : ℂ) + (y : ℝ) * I) =
      (∫ y in (-R)..R, h ((a : ℂ) + (y : ℝ) * I) / ((a : ℂ) + (y : ℝ) * I)) -
      h 0 * (∫ y in (-R)..R, ((a : ℂ) + (y : ℝ) * I)⁻¹) := by
    simp_rw [fun y => hds_eq _ (hne_left y)]
    rw [intervalIntegral.integral_sub hint_left1 hint_left2, intervalIntegral.integral_const_mul]
  rw [h1, h2, h3, h4] at hcauchy
  have hinv := integral_boundary_rect_inv ha hb hR
  simp only [smul_eq_mul] at hcauchy hinv ⊢
  linear_combination -hcauchy - h 0 * hinv

/-- Elementary improper exponential integral: for `0 < s.re`,
`∫ u in Set.Ioi a, exp (-s * u) = exp (-s * a) / s`. -/
private lemma integral_Ioi_cexp_neg_mul {s : ℂ} (hs : 0 < s.re) (a : ℝ) :
    ∫ u in Set.Ioi a, Complex.exp (-s * (u : ℂ)) = Complex.exp (-s * (a : ℂ)) / s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hderiv : ∀ u ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ => -(Complex.exp (-s * (t : ℂ)) / s))
        (Complex.exp (-s * (u : ℂ))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -s * (t : ℂ)) (-s) u := by
      have := Complex.ofRealCLM.hasDerivAt (x := u)
      simpa using (this.const_mul (-s))
    have h2 := (h1.cexp.div_const s).neg
    refine h2.congr_deriv ?_
    field_simp [hs0]
  have hnorm_tend : Tendsto (fun t : ℝ => ‖-(Complex.exp (-s * (t : ℂ)) / s)‖) atTop (𝓝 0) := by
    have hrew : (fun t : ℝ => ‖-(Complex.exp (-s * (t : ℂ)) / s)‖) =
        (fun t : ℝ => Real.exp (-(s.re * t)) / ‖s‖) := by
      ext t
      rw [norm_neg, norm_div, Complex.norm_exp]
      simp [neg_mul]
    rw [hrew]
    have h0 : Tendsto (fun t : ℝ => Real.exp (-(s.re * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hs tendsto_id))
    simpa using h0.div_const ‖s‖
  have htend : Tendsto (fun t : ℝ => -(Complex.exp (-s * (t : ℂ)) / s)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  have hint : IntegrableOn (fun u : ℝ => Complex.exp (-s * (u : ℂ))) (Set.Ioi a) volume := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) a) ?_ ?_
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · filter_upwards with u
      rw [Complex.norm_exp]
      simp [neg_mul]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hftc

/-- Real exponential integral on `Ioi a`: `∫ u in Set.Ioi a, exp (-r * u) = exp (-r * a) / r`. -/
private lemma integral_Ioi_rexp_neg_mul {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∫ u in Set.Ioi a, Real.exp (-(r * u)) = Real.exp (-(r * a)) / r := by
  have hderiv : ∀ u ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ => -(Real.exp (-(r * t)) / r)) (Real.exp (-(r * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(r * t)) (-r) u := by
      simpa [neg_mul] using (hasDerivAt_id u).const_mul (-r)
    have h2 := (h1.exp.div_const r).neg
    refine h2.congr_deriv ?_
    field_simp [hr.ne']
  have htend : Tendsto (fun t : ℝ => -(Real.exp (-(r * t)) / r)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => Real.exp (-(r * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hr tendsto_id))
    simpa using (h0.div_const r).neg
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-(r * u))) (Set.Ioi a) volume := by
    have hrew : (fun u : ℝ => Real.exp (-(r * u))) = (fun u : ℝ => Real.exp (-r * u)) := by
      ext u; ring_nf
    rw [hrew]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) a
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hftc

private lemma mem_rect_of_re_im {x y a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    ((x : ℂ) + (y : ℝ) * I) ∈ Set.uIcc a b ×ℂ Set.uIcc c d := by
  refine ⟨?_, ?_⟩
  · rw [Set.uIcc_of_le hab]; simp [hx.1, hx.2]
  · rw [Set.uIcc_of_le hcd]; simp [hy.1, hy.2]

private lemma gT_differentiable {f : ℝ → ℝ} {B T : ℝ} (hB : 0 < B) (hT_pos : 0 < T)
    (hf_meas : Measurable f) (hf_bd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ B) :
    Differentiable ℂ (fun z : ℂ => ∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))) := by
  intro z0
  have hmeas_F : ∀ z : ℂ, AEStronglyMeasurable
      (fun u : ℝ => (f u : ℂ) * Complex.exp (-z * (u : ℂ)))
      (volume.restrict (Set.uIoc 0 T)) := fun z =>
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable
      (fun u : ℝ => (f u : ℂ) * (-(u : ℂ) * Complex.exp (-z0 * (u : ℂ))))
      (volume.restrict (Set.uIoc 0 T)) :=
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      ((Complex.continuous_ofReal.measurable.neg).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable)))).aestronglyMeasurable
  have hint_F : IntervalIntegrable
      (fun u : ℝ => (f u : ℂ) * Complex.exp (-z0 * (u : ℂ))) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT_pos.le]
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := B * Real.exp (|z0.re| * T)))
      (by simpa [Set.uIoc_of_le hT_pos.le] using hmeas_F z0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z0 * (u : ℂ)).re = -z0.re * u := by simp
    rw [hre]
    have hle1 : |f u| ≤ B := hf_bd u hu.1.le
    have hle2 : -z0.re * u ≤ |z0.re| * T := by
      have : -z0.re ≤ |z0.re| := neg_le_abs z0.re
      nlinarith [hu.1, hu.2, abs_nonneg z0.re]
    exact mul_le_mul hle1 (Real.exp_le_exp.mpr hle2) (Real.exp_pos _).le hB.le
  let s : Set ℂ := Metric.ball z0 1
  have hbound : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 T → ∀ z ∈ s,
      ‖(f u : ℂ) * (-(u : ℂ) * Complex.exp (-z * (u : ℂ)))‖ ≤
        B * T * Real.exp ((‖z0‖ + 1) * T) := by
    filter_upwards with u hu z hz
    rw [Set.uIoc_of_le hT_pos.le] at hu
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu.1, Complex.norm_exp]
    have hz_norm : ‖z‖ ≤ ‖z0‖ + 1 := by
      have h1 : ‖z - z0‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
      have h2 := norm_add_le (z - z0) z0
      simpa using h2.trans (by linarith)
    have hre : (-z * (u : ℂ)).re ≤ (‖z0‖ + 1) * T := by
      have h1 : (-z * (u : ℂ)).re = -z.re * u := by simp
      have h2 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
      rw [h1]
      nlinarith [hu.1, hu.2, norm_nonneg z0]
    have h1 : |f u| * u ≤ B * T := mul_le_mul (hf_bd u hu.1.le) hu.2 hu.1.le hB.le
    have h2 : Real.exp ((-z * (u : ℂ)).re) ≤ Real.exp ((‖z0‖ + 1) * T) :=
      Real.exp_le_exp.mpr hre
    calc |f u| * (u * Real.exp ((-z * (u : ℂ)).re))
        = (|f u| * u) * Real.exp ((-z * (u : ℂ)).re) := by ring
      _ ≤ (B * T) * Real.exp ((‖z0‖ + 1) * T) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  have hdiff_pt : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 T → ∀ z ∈ s,
      HasDerivAt (fun w : ℂ => (f u : ℂ) * Complex.exp (-w * (u : ℂ)))
        ((f u : ℂ) * (-(u : ℂ) * Complex.exp (-z * (u : ℂ)))) z := by
    filter_upwards with u _ z _
    have h1 : HasDerivAt (fun w : ℂ => -w * (u : ℂ)) (-(u : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (u : ℂ))
    have h2 := h1.cexp.const_mul (f u : ℂ)
    exact h2.congr_deriv (by ring)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (Filter.Eventually.of_forall hmeas_F) hint_F hmeas_F' hbound
    intervalIntegrable_const hdiff_pt
  exact hres.2.differentiableAt

private lemma newman_poly_box {R x y : ℝ} (hR_pos : 0 < R) (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ‖(1 : ℂ) + ((x : ℂ) + (y : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
  have hz_norm : ‖(x : ℂ) + (y : ℝ) * I‖ ≤ Real.sqrt 2 * R := by
    have hsq : ‖(x : ℂ) + (y : ℝ) * I‖ ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, add_im, mul_im, zero_add]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hx]
      have hy2 : y ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hy]
      nlinarith
    have hnn : 0 ≤ Real.sqrt 2 * R := by positivity
    nlinarith [norm_nonneg ((x : ℂ) + (y : ℝ) * I)]
  calc ‖(1 : ℂ) + ((x : ℂ) + (y : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖
      ≤ ‖(1 : ℂ)‖ + ‖((x : ℂ) + (y : ℝ) * I) ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖(x : ℂ) + (y : ℝ) * I‖ ^ 2 / R ^ 2 := by
        rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hR_pos]
    _ ≤ 1 + (Real.sqrt 2 * R) ^ 2 / R ^ 2 := by gcongr
    _ = 3 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [hR_pos.ne']
        ring

private lemma newman_poly_horiz {R x sgn : ℝ} (hR_pos : 0 < R) (hx : |x| ≤ R) (hsgn : sgn ^ 2 = 1) :
    ‖(1 : ℂ) + ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R := by
  have hsgn_abs : |sgn| = 1 := by
    have : |sgn| ^ 2 = 1 := by rw [sq_abs, hsgn]
    nlinarith [abs_nonneg sgn]
  have hfactor : (1 : ℂ) + ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) ^ 2 / (R : ℂ) ^ 2 =
      ((x : ℂ) / (R : ℂ) ^ 2) * ((x : ℂ) + 2 * ((sgn * R : ℝ) : ℂ) * I) := by
    have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
    push_cast
    field_simp [hR0]
    linear_combination (R : ℂ) ^ 2 * (1 - hsgnC) + ((sgn : ℂ) * (R : ℂ)) ^ 2 * (I_sq + 1)
  rw [hfactor, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR_pos]
  have h2 : ‖(x : ℂ) + 2 * ((sgn * R : ℝ) : ℂ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * ((sgn * R : ℝ) : ℂ) * I‖
        ≤ ‖(x : ℂ)‖ + ‖2 * ((sgn * R : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * R := by
          have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, hnorm2,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            hsgn_abs, one_mul, abs_of_pos hR_pos]
      _ ≤ 3 * R := by linarith
  calc |x| / R ^ 2 * ‖(x : ℂ) + 2 * ((sgn * R : ℝ) : ℂ) * I‖
      ≤ |x| / R ^ 2 * (3 * R) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 3 * |x| / R := by field_simp [hR_pos.ne']

private lemma newman_tail_pos {f : ℝ → ℝ} {B T : ℝ} (hT_pos : 0 < T)
    (hf_meas : Measurable f) (hf_bd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ B)
    {g : ℂ → ℂ}
    (hg_lap : ∀ z : ℂ, 0 < z.re →
      g z = ∫ u in Set.Ioi (0 : ℝ), (f u : ℂ) * Complex.exp (-z * (u : ℂ)))
    {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.exp ((T : ℂ) * z) *
      (g z - ∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ)))‖ ≤ B / z.re := by
  have hsub : g z - ∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ)) =
      ∫ u in Set.Ioi T, (f u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
    rw [hg_lap z hz]
    have hint_all : IntegrableOn (fun u : ℝ => (f u : ℂ) * Complex.exp (-z * (u : ℂ)))
        (Set.Ioi 0) volume := by
      refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul B)
        (((Complex.continuous_ofReal.measurable.comp hf_meas).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (u : ℂ)).re = -z.re * u := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hf_bd u hu.le) (Real.exp_pos _).le
    have hsplit := MeasureTheory.setIntegral_union (s := Set.Ioc 0 T) (t := Set.Ioi T)
      (Set.disjoint_iff.mpr fun u ⟨h1, h2⟩ => not_lt_of_ge h1.2 h2)
      measurableSet_Ioi
      (hint_all.mono_set (fun u hu => hu.1))
      (hint_all.mono_set (fun u hu => lt_trans hT_pos hu))
    have hunion : Set.Ioc (0 : ℝ) T ∪ Set.Ioi T = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hT_pos.le
    rw [hunion] at hsplit
    rw [hsplit, intervalIntegral.integral_of_le hT_pos.le]
    ring
  rw [hsub, norm_mul, Complex.norm_exp]
  have hreTz : ((T : ℂ) * z).re = T * z.re := by simp
  rw [hreTz]
  have hint_norm : ‖∫ u in Set.Ioi T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖ ≤
      B * (Real.exp (-(z.re * T)) / z.re) := by
    calc ‖∫ u in Set.Ioi T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖
        ≤ ∫ u in Set.Ioi T, ‖(f u : ℂ) * Complex.exp (-z * (u : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi T, B * Real.exp (-z.re * u) := by
          refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
          · refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul B)
              ((((Complex.continuous_ofReal.measurable.comp hf_meas).mul
                (Complex.continuous_exp.measurable.comp
                  (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable).norm) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
            have hre : (-z * (u : ℂ)).re = -z.re * u := by simp
            rw [hre]
            exact mul_le_mul_of_nonneg_right (hf_bd u (lt_trans hT_pos hu).le) (Real.exp_pos _).le
          · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul B
          · intro u hu
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
            have hre : (-z * (u : ℂ)).re = -z.re * u := by simp
            rw [hre]
            exact mul_le_mul_of_nonneg_right (hf_bd u (lt_trans hT_pos hu).le) (Real.exp_pos _).le
      _ = B * (Real.exp (-(z.re * T)) / z.re) := by
          have hrew : (fun u : ℝ => B * Real.exp (-z.re * u)) =
              (fun u : ℝ => B * Real.exp (-(z.re * u))) := by ext u; ring_nf
          rw [hrew, MeasureTheory.integral_const_mul, integral_Ioi_rexp_neg_mul hz T]
  calc Real.exp (T * z.re) * ‖∫ u in Set.Ioi T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖
      ≤ Real.exp (T * z.re) * (B * (Real.exp (-(z.re * T)) / z.re)) :=
        mul_le_mul_of_nonneg_left hint_norm (Real.exp_pos _).le
    _ = B / z.re := by
        have hexp : Real.exp (T * z.re) * Real.exp (-(z.re * T)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp (T * z.re) * (B * (Real.exp (-(z.re * T)) / z.re))
            = (Real.exp (T * z.re) * Real.exp (-(z.re * T))) * (B / z.re) := by ring
          _ = B / z.re := by rw [hexp, one_mul]

private lemma newman_tail_neg {f : ℝ → ℝ} {B T : ℝ} (hB : 0 < B) (hT_pos : 0 < T)
    (hf_meas : Measurable f) (hf_bd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ B)
    {z : ℂ} (hz : z.re < 0) :
    ‖Complex.exp ((T : ℂ) * z) *
      (∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ)))‖ ≤ B / (-z.re) := by
  rw [norm_mul, Complex.norm_exp]
  have hreTz : ((T : ℂ) * z).re = T * z.re := by simp
  rw [hreTz]
  have hint_gT : ‖∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖ ≤
      B * ((Real.exp (-(z.re * T)) - 1) / (-z.re)) := by
    rw [intervalIntegral.integral_of_le hT_pos.le]
    have hbound_int : ∫ u in Set.Ioc 0 T, B * Real.exp (-(z.re * u)) =
        B * ((Real.exp (-(z.re * T)) - 1) / (-z.re)) := by
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hT_pos.le]
      congr 1
      have hderiv : ∀ u ∈ Set.uIcc 0 T,
          HasDerivAt (fun t : ℝ => Real.exp (-(z.re * t)) / (-z.re))
            (Real.exp (-(z.re * u))) u := by
        intro u _
        have h1 : HasDerivAt (fun t : ℝ => -(z.re * t)) (-z.re) u := by
          simpa [neg_mul] using (hasDerivAt_id u).const_mul (-z.re)
        have h2 := h1.exp.div_const (-z.re)
        refine h2.congr_deriv ?_
        have hne : z.re ≠ 0 := hz.ne
        field_simp [hne]
      have hcont : Continuous (fun u : ℝ => Real.exp (-(z.re * u))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
      simp [sub_div]
    rw [← hbound_int]
    calc ‖∫ u in Set.Ioc 0 T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖
        ≤ ∫ u in Set.Ioc 0 T, ‖(f u : ℂ) * Complex.exp (-z * (u : ℂ))‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioc 0 T, B * Real.exp (-(z.re * u)) := by
          refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioc ?_
          · refine Integrable.mono'
              ((Continuous.integrableOn_Ioc (by fun_prop : Continuous fun u : ℝ => B * Real.exp (-(z.re * u)))))
              ((((Complex.continuous_ofReal.measurable.comp hf_meas).mul
                (Complex.continuous_exp.measurable.comp
                  (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable).norm) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [norm_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
            have hre : (-z * (u : ℂ)).re = -(z.re * u) := by simp
            rw [hre]
            exact mul_le_mul_of_nonneg_right (hf_bd u hu.1.le) (Real.exp_pos _).le
          · exact Continuous.integrableOn_Ioc (by fun_prop)
          · intro u hu
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
            have hre : (-z * (u : ℂ)).re = -(z.re * u) := by simp
            rw [hre]
            exact mul_le_mul_of_nonneg_right (hf_bd u hu.1.le) (Real.exp_pos _).le
  calc Real.exp (T * z.re) * ‖∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))‖
      ≤ Real.exp (T * z.re) * (B * ((Real.exp (-(z.re * T)) - 1) / (-z.re))) :=
        mul_le_mul_of_nonneg_left hint_gT (Real.exp_pos _).le
    _ ≤ Real.exp (T * z.re) * (B * (Real.exp (-(z.re * T)) / (-z.re))) := by
        have hpos : 0 < -z.re := neg_pos.mpr hz
        gcongr
        linarith
    _ = B / (-z.re) := by
        have hexp : Real.exp (T * z.re) * Real.exp (-(z.re * T)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp (T * z.re) * (B * (Real.exp (-(z.re * T)) / (-z.re)))
            = (Real.exp (T * z.re) * Real.exp (-(z.re * T))) * (B / (-z.re)) := by ring
          _ = B / (-z.re) := by rw [hexp, one_mul]

/-- Contour bound for a single `T > 0` in Newman's theorem. -/
private lemma newman_bound_T {f : ℝ → ℝ} {B R δ M T : ℝ}
    (hB : 0 < B) (hR_pos : 0 < R) (hδ_pos : 0 < δ) (hδ_le_R : δ ≤ R) (hM_pos : 0 < M) (hT_pos : 0 < T)
    (hf_meas : Measurable f) (hf_bd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ B)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hrect_δ : Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_bd : ∀ z ∈ Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R, ‖g z‖ ≤ M)
    (hg_lap : ∀ z : ℂ, 0 < z.re →
      g z = ∫ u in Set.Ioi (0 : ℝ), (f u : ℂ) * Complex.exp (-z * (u : ℂ))) :
    ‖(∫ u in (0 : ℝ)..T, (f u : ℂ)) - g 0‖ ≤
      24 * B / (2 * Real.pi * R) +
      (6 * R * M / (2 * Real.pi * δ)) * Real.exp (-(T * δ)) +
      6 * M / (2 * Real.pi * R * T) := by
  let gT : ℂ → ℂ := fun z => ∫ u in (0 : ℝ)..T, (f u : ℂ) * Complex.exp (-z * (u : ℂ))
  have hgT0 : gT 0 = ∫ u in (0 : ℝ)..T, (f u : ℂ) := by simp [gT]
  have hgT_diff : Differentiable ℂ gT := gT_differentiable hB hT_pos hf_meas hf_bd
  let W : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
  have hW0 : W 0 = 1 := by simp [W]
  have hW_diff : Differentiable ℂ W := by dsimp [W]; fun_prop
  have hC_g := cauchy_rect_origin (h := fun z => g z * W z) (Ω := U)
    (neg_lt_zero.mpr hδ_pos) hR_pos hR_pos hU hrect_δ (hg_diff.mul hW_diff.differentiableOn)
  have hC_gT := cauchy_rect_origin (h := fun z => gT z * W z) (Ω := Set.univ)
    (neg_lt_zero.mpr hR_pos) hR_pos hR_pos isOpen_univ (Set.subset_univ _)
    (hgT_diff.mul hW_diff).differentiableOn
  rw [hW0, mul_one] at hC_g hC_gT
  let φg : ℂ → ℂ := fun z => g z * W z / z
  let φT : ℂ → ℂ := fun z => gT z * W z / z
  have hcont_φg : ContinuousOn φg (Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R \ {0}) := by
    refine ((hg_diff.continuousOn.mono hrect_δ).mul hW_diff.continuous.continuousOn).mono
      Set.diff_subset |>.div continuousOn_id (fun z hz => hz.2)
  have hcont_φT : ContinuousOn φT (Set.univ \ {0}) :=
    (hgT_diff.continuous.mul hW_diff.continuous).continuousOn.mono Set.diff_subset |>.div
      continuousOn_id (fun z hz => hz.2)
  have hne_line : ∀ (x sgn : ℝ), sgn ^ 2 = 1 → (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I ≠ 0 := by
    intro x sgn hsgn h0
    have him := congrArg Complex.im h0
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, zero_im] at him
    have hsgn0 : sgn ≠ 0 := by intro h; rw [h] at hsgn; norm_num at hsgn
    exact mul_ne_zero hsgn0 hR_pos.ne' him
  have hmem_δR : ∀ (x y : ℝ), -δ ≤ x → x ≤ R → -R ≤ y → y ≤ R →
      ((x : ℂ) + (y : ℝ) * I) ∈ Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R := fun x y h1 h2 h3 h4 =>
    mem_rect_of_re_im (by linarith) (by linarith) ⟨h1, h2⟩ ⟨h3, h4⟩
  have hsplit_g_bot : ∫ x in (-δ)..R, φg ((x : ℂ) + (-R : ℝ) * I) =
      (∫ x in (-δ)..(0 : ℝ), φg ((x : ℂ) + (-R : ℝ) * I)) +
      (∫ x in (0 : ℝ)..R, φg ((x : ℂ) + (-R : ℝ) * I)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · refine (hcont_φg.comp (by fun_prop) (fun x hx => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith : -δ ≤ 0)] at hx
      exact ⟨hmem_δR x (-R) hx.1 (hx.2.trans hR_pos.le) le_rfl (by linarith),
        by simpa using hne_line x (-1) (by norm_num)⟩
    · refine (hcont_φg.comp (by fun_prop) (fun x hx => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hR_pos.le] at hx
      exact ⟨hmem_δR x (-R) (by linarith [hx.1]) hx.2 le_rfl (by linarith),
        by simpa using hne_line x (-1) (by norm_num)⟩
  have hsplit_g_top : ∫ x in (-δ)..R, φg ((x : ℂ) + (R : ℝ) * I) =
      (∫ x in (-δ)..(0 : ℝ), φg ((x : ℂ) + (R : ℝ) * I)) +
      (∫ x in (0 : ℝ)..R, φg ((x : ℂ) + (R : ℝ) * I)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · refine (hcont_φg.comp (by fun_prop) (fun x hx => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith : -δ ≤ 0)] at hx
      exact ⟨hmem_δR x R hx.1 (hx.2.trans hR_pos.le) (by linarith) le_rfl,
        by simpa using hne_line x 1 (by norm_num)⟩
    · refine (hcont_φg.comp (by fun_prop) (fun x hx => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hR_pos.le] at hx
      exact ⟨hmem_δR x R (by linarith [hx.1]) hx.2 (by linarith) le_rfl,
        by simpa using hne_line x 1 (by norm_num)⟩
  have hsplit_T_bot : ∫ x in (-R)..R, φT ((x : ℂ) + (-R : ℝ) * I) =
      (∫ x in (-R)..(0 : ℝ), φT ((x : ℂ) + (-R : ℝ) * I)) +
      (∫ x in (0 : ℝ)..R, φT ((x : ℂ) + (-R : ℝ) * I)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact (hcont_φT.comp (by fun_prop) (fun x _ => ⟨trivial, by simpa using hne_line x (-1) (by norm_num)⟩)).intervalIntegrable
    · exact (hcont_φT.comp (by fun_prop) (fun x _ => ⟨trivial, by simpa using hne_line x (-1) (by norm_num)⟩)).intervalIntegrable
  have hsplit_T_top : ∫ x in (-R)..R, φT ((x : ℂ) + (R : ℝ) * I) =
      (∫ x in (-R)..(0 : ℝ), φT ((x : ℂ) + (R : ℝ) * I)) +
      (∫ x in (0 : ℝ)..R, φT ((x : ℂ) + (R : ℝ) * I)) := by
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · exact (hcont_φT.comp (by fun_prop) (fun x _ => ⟨trivial, by simpa using hne_line x 1 (by norm_num)⟩)).intervalIntegrable
    · exact (hcont_φT.comp (by fun_prop) (fun x _ => ⟨trivial, by simpa using hne_line x 1 (by norm_num)⟩)).intervalIntegrable
  have hdiff_bot : (∫ x in (0 : ℝ)..R, φg ((x : ℂ) + (-R : ℝ) * I)) -
      (∫ x in (0 : ℝ)..R, φT ((x : ℂ) + (-R : ℝ) * I)) =
      ∫ x in (0 : ℝ)..R, (φg ((x : ℂ) + (-R : ℝ) * I) - φT ((x : ℂ) + (-R : ℝ) * I)) := by
    symm
    refine intervalIntegral.integral_sub ?_ ?_
    · refine (hcont_φg.comp (by fun_prop) (fun x hx => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hR_pos.le] at hx
      exact ⟨hmem_δR x (-R) (by linarith [hx.1]) hx.2 le_rfl (by linarith),
        by simpa using hne_line x (-1) (by norm_num)⟩
    · exact (hcont_φT.comp (by fun_prop) (fun x _ => ⟨trivial, by simpa using hne_line x (-1) (by norm_num)⟩)).intervalIntegrable
  have hdiff_top : (∫ x in (0 : ℝ)..R, φg ((x : ℂ) + (R : ℝ) * I)) -
      (∫ x in (0 : ℝ)..R, φT ((x : ℂ) + (R : ℝ) * I)) =
      ∫ x in (0 : ℝ)..R, (φg ((x : ℂ) + (R : ℝ) * I) - φT ((x : ℂ) + (R : ℝ) * I)) := by
    symm
    refine intervalIntegral.integral_sub ?_ ?_
    · refine (hcont_φg.comp (by fun_prop) (fun x hx => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le hR_pos.le] at hx
      exact ⟨hmem_δR x R (by linarith [hx.1]) hx.2 (by linarith) le_rfl,
        by simpa using hne_line x 1 (by norm_num)⟩
    · exact (hcont_φT.comp (by fun_prop) (fun x _ => ⟨trivial, by simpa using hne_line x 1 (by norm_num)⟩)).intervalIntegrable
  have hdiff_right : (∫ y in (-R)..R, φg ((R : ℂ) + (y : ℝ) * I)) -
      (∫ y in (-R)..R, φT ((R : ℂ) + (y : ℝ) * I)) =
      ∫ y in (-R)..R, (φg ((R : ℂ) + (y : ℝ) * I) - φT ((R : ℂ) + (y : ℝ) * I)) := by
    symm
    have hne_R : ∀ y : ℝ, (R : ℂ) + (y : ℝ) * I ≠ 0 := fun y h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    refine intervalIntegral.integral_sub ?_ ?_
    · refine (hcont_φg.comp (by fun_prop) (fun y hy => ?_)).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact ⟨hmem_δR R y (by linarith) le_rfl hy.1 hy.2, hne_R y⟩
    · exact (hcont_φT.comp (by fun_prop) (fun y _ => ⟨trivial, hne_R y⟩)).intervalIntegrable
  -- Piece 1 & 2: right horizontal segments.
  have hbd_rhoriz : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      ‖∫ x in (0 : ℝ)..R, (φg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) -
          φT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I))‖ ≤ 3 * B / R := by
    intro sgn hsgn
    have hpt : ∀ x ∈ Set.uIoc (0 : ℝ) R,
        ‖φg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) -
          φT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro x hx
      rw [Set.uIoc_of_le hR_pos.le] at hx
      set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have him : |z.im| = R := by
          have : z.im = sgn * R := by simp [z]
          rw [this, abs_mul, abs_of_pos hR_pos]
          have : |sgn| = 1 := by
            have : |sgn| ^ 2 = 1 := by rw [sq_abs, hsgn]
            nlinarith [abs_nonneg sgn]
          rw [this, one_mul]
        rw [← him]; exact Complex.abs_im_le_norm z
      have hrew : φg z - φT z =
          (Complex.exp ((T : ℂ) * z) * (g z - gT z)) *
            ((1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2) / z := by
        dsimp [φg, φT, W]; ring
      rw [hrew, norm_div, norm_mul]
      have h1 : ‖Complex.exp ((T : ℂ) * z) * (g z - gT z)‖ ≤ B / x := by
        simpa [gT, hz_re] using newman_tail_pos hT_pos hf_meas hf_bd hg_lap (z := z) (by rw [hz_re]; exact hx.1)
      have h2 : ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * x / R := by
        have := newman_poly_horiz hR_pos (by rw [abs_of_pos hx.1]; exact hx.2) hsgn
        simpa [z, abs_of_pos hx.1] using this
      have hnum : ‖Complex.exp ((T : ℂ) * z) * (g z - gT z)‖ *
          ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * B / R := by
        calc _ ≤ (B / x) * (3 * x / R) :=
              mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hB.le hx.1.le)
          _ = 3 * B / R := by field_simp [hx.1.ne', hR_pos.ne']
      calc _ ≤ (3 * B / R) / R := div_le_div₀ (by positivity) hnum hR_pos hz_norm
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ x in (0 : ℝ)..R, (φg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I) -
            φT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I))‖
        ≤ (3 * B / R ^ 2) * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 3 * B / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  -- Piece 3: right vertical segment.
  have hbd_rvert : ‖∫ y in (-R)..R, (φg ((R : ℂ) + (y : ℝ) * I) -
      φT ((R : ℂ) + (y : ℝ) * I))‖ ≤ 6 * B / R := by
    have hpt : ∀ y ∈ Set.uIoc (-R) R,
        ‖φg ((R : ℂ) + (y : ℝ) * I) - φT ((R : ℂ) + (y : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      set z : ℂ := (R : ℂ) + (y : ℝ) * I
      have hz_re : z.re = R := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have : |z.re| = R := by rw [hz_re, abs_of_pos hR_pos]
        rw [← this]; exact Complex.abs_re_le_norm z
      have hrew : φg z - φT z =
          (Complex.exp ((T : ℂ) * z) * (g z - gT z)) *
            ((1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2) / z := by
        dsimp [φg, φT, W]; ring
      rw [hrew, norm_div, norm_mul]
      have h1 : ‖Complex.exp ((T : ℂ) * z) * (g z - gT z)‖ ≤ B / R := by
        simpa [gT, hz_re] using newman_tail_pos hT_pos hf_meas hf_bd hg_lap (z := z) (by rw [hz_re]; exact hR_pos)
      have h2 : ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 :=
        newman_poly_box hR_pos (by rw [abs_of_pos hR_pos]) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      have hnum : ‖Complex.exp ((T : ℂ) * z) * (g z - gT z)‖ *
          ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * B / R := by
        calc _ ≤ (B / R) * 3 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 3 * B / R := by ring
      calc _ ≤ (3 * B / R) / R := div_le_div₀ (by positivity) hnum hR_pos hz_norm
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ y in (-R)..R, (φg ((R : ℂ) + (y : ℝ) * I) - φT ((R : ℂ) + (y : ℝ) * I))‖
        ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 6 * B / R := by
          rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]
          field_simp [hR_pos.ne']; ring
  -- Piece 4 & 5: left horizontal segments for `gT`.
  have hbd_lhoriz_T : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      ‖∫ x in (-R)..(0 : ℝ), φT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R := by
    intro sgn hsgn
    have hpt : ∀ x ∈ Set.uIoc (-R) (0 : ℝ),
        ‖φT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
      by_cases hx0 : x = 0
      · have hpoly0 : (1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2 = 0 := by
          have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
          have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
          dsimp [z]; rw [hx0]; push_cast; field_simp [hR0]
          linear_combination (R : ℂ) ^ 2 * (1 - hsgnC) + ((sgn : ℂ) * (R : ℂ)) ^ 2 * (I_sq + 1)
        have h0 : φT z = 0 := by dsimp [φT, W]; rw [hpoly0]; simp
        rw [h0, norm_zero]
        positivity
      · have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
        have hz_re : z.re = x := by simp [z]
        have hz_norm : R ≤ ‖z‖ := by
          have him : |z.im| = R := by
            have : z.im = sgn * R := by simp [z]
            rw [this, abs_mul, abs_of_pos hR_pos]
            have : |sgn| = 1 := by
              have : |sgn| ^ 2 = 1 := by rw [sq_abs, hsgn]
              nlinarith [abs_nonneg sgn]
            rw [this, one_mul]
          rw [← him]; exact Complex.abs_im_le_norm z
        have hrew : φT z = (Complex.exp ((T : ℂ) * z) * gT z) *
            ((1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2) / z := by
          dsimp [φT, W]; ring
        rw [hrew, norm_div, norm_mul]
        have h1 : ‖Complex.exp ((T : ℂ) * z) * gT z‖ ≤ B / (-x) := by
          simpa [gT, hz_re] using newman_tail_neg hB hT_pos hf_meas hf_bd (z := z) (by rw [hz_re]; exact hx_neg)
        have h2 : ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * (-x) / R := by
          have hax : |x| = -x := abs_of_neg hx_neg
          have := newman_poly_horiz hR_pos (by rw [hax]; linarith [hx.1]) hsgn
          simpa [z, hax] using this
        have hnum : ‖Complex.exp ((T : ℂ) * z) * gT z‖ *
            ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * B / R := by
          calc _ ≤ (B / (-x)) * (3 * (-x) / R) :=
                mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hB.le (neg_pos.mpr hx_neg).le)
            _ = 3 * B / R := by field_simp [(neg_pos.mpr hx_neg).ne', hR_pos.ne']
        calc _ ≤ (3 * B / R) / R := div_le_div₀ (by positivity) hnum hR_pos hz_norm
          _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ x in (-R)..(0 : ℝ), φT ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖
        ≤ (3 * B / R ^ 2) * |(0 : ℝ) - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 3 * B / R := by
          rw [zero_sub, neg_neg, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  -- Piece 6: left vertical segment for `gT`.
  have hbd_lvert_T : ‖∫ y in (-R)..R, φT ((-R : ℝ) + (y : ℝ) * I)‖ ≤ 6 * B / R := by
    have hpt : ∀ y ∈ Set.uIoc (-R) R,
        ‖φT ((-R : ℝ) + (y : ℝ) * I)‖ ≤ 3 * B / R ^ 2 := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      set z : ℂ := (-R : ℝ) + (y : ℝ) * I
      have hz_re : z.re = -R := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have : |z.re| = R := by rw [hz_re, abs_neg, abs_of_pos hR_pos]
        rw [← this]; exact Complex.abs_re_le_norm z
      have hrew : φT z = (Complex.exp ((T : ℂ) * z) * gT z) *
          ((1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2) / z := by
        dsimp [φT, W]; ring
      rw [hrew, norm_div, norm_mul]
      have h1 : ‖Complex.exp ((T : ℂ) * z) * gT z‖ ≤ B / R := by
        simpa [gT, hz_re, neg_neg] using newman_tail_neg hB hT_pos hf_meas hf_bd (z := z) (by rw [hz_re]; linarith)
      have h2 : ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 :=
        newman_poly_box hR_pos (by rw [abs_neg, abs_of_pos hR_pos]) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      have hnum : ‖Complex.exp ((T : ℂ) * z) * gT z‖ *
          ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * B / R := by
        calc _ ≤ (B / R) * 3 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 3 * B / R := by ring
      calc _ ≤ (3 * B / R) / R := div_le_div₀ (by positivity) hnum hR_pos hz_norm
        _ = 3 * B / R ^ 2 := by ring
    calc ‖∫ y in (-R)..R, φT ((-R : ℝ) + (y : ℝ) * I)‖
        ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = 6 * B / R := by
          rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]
          field_simp [hR_pos.ne']; ring
  -- Piece 7a: left vertical segment for `g`.
  have hbd_lvert_g : ‖∫ y in (-R)..R, φg ((-δ : ℝ) + (y : ℝ) * I)‖ ≤
      (6 * R * M / δ) * Real.exp (-(T * δ)) := by
    have hpt : ∀ y ∈ Set.uIoc (-R) R,
        ‖φg ((-δ : ℝ) + (y : ℝ) * I)‖ ≤ (3 * M / δ) * Real.exp (-(T * δ)) := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith)] at hy
      set z : ℂ := (-δ : ℝ) + (y : ℝ) * I
      have hz_re : z.re = -δ := by simp [z]
      have hz_mem : z ∈ Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R :=
        hmem_δR (-δ) y le_rfl (by linarith) hy.1.le hy.2
      have hz_norm : δ ≤ ‖z‖ := by
        have : |z.re| = δ := by rw [hz_re, abs_neg, abs_of_pos hδ_pos]
        rw [← this]; exact Complex.abs_re_le_norm z
      have hrew : φg z = g z * Complex.exp ((T : ℂ) * z) *
          ((1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2) / z := by
        dsimp [φg, W]; ring
      rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_exp]
      have hreTz : ((T : ℂ) * z).re = -(T * δ) := by simp [z]
      rw [hreTz]
      have h1 : ‖g z‖ ≤ M := hg_bd z hz_mem
      have h2 : ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 :=
        newman_poly_box hR_pos (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le_R)
          (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      have hnum : ‖g z‖ * Real.exp (-(T * δ)) * ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤
          3 * M * Real.exp (-(T * δ)) := by
        have h12 : ‖g z‖ * Real.exp (-(T * δ)) ≤ M * Real.exp (-(T * δ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        calc _ ≤ (M * Real.exp (-(T * δ))) * 3 :=
              mul_le_mul h12 h2 (norm_nonneg _) (by positivity)
          _ = 3 * M * Real.exp (-(T * δ)) := by ring
      calc _ ≤ (3 * M * Real.exp (-(T * δ))) / δ :=
            div_le_div₀ (by positivity) hnum hδ_pos hz_norm
        _ = (3 * M / δ) * Real.exp (-(T * δ)) := by ring
    calc ‖∫ y in (-R)..R, φg ((-δ : ℝ) + (y : ℝ) * I)‖
        ≤ ((3 * M / δ) * Real.exp (-(T * δ))) * |R - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ = (6 * R * M / δ) * Real.exp (-(T * δ)) := by
          rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]
          ring
  -- Piece 7b & 7c: left horizontal segments for `g`.
  have hbd_lhoriz_g : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      ‖∫ x in (-δ)..(0 : ℝ), φg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R * T) := by
    intro sgn hsgn
    have hint_exp : ∫ x in (-δ)..(0 : ℝ), (3 * M / R) * Real.exp (T * x) =
        (3 * M / R) * ((1 - Real.exp (-(T * δ))) / T) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ x ∈ Set.uIcc (-δ) (0 : ℝ),
          HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => T * t) T x := by
          simpa using (hasDerivAt_id x).const_mul T
        have h2 := h1.exp.div_const T
        refine h2.congr_deriv ?_
        field_simp [hT_pos.ne']
      have hcont : Continuous (fun x : ℝ => Real.exp (T * x)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-δ) 0)]
      simp [sub_div]
    have hle_int : ‖∫ x in (-δ)..(0 : ℝ), φg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤
        ∫ x in (-δ)..(0 : ℝ), (3 * M / R) * Real.exp (T * x) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        (Continuous.intervalIntegrable (by fun_prop) (-δ) 0)
      filter_upwards with x hx
      set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * I
      have hsgn_abs : |sgn| = 1 := by
        have : |sgn| ^ 2 = 1 := by rw [sq_abs, hsgn]
        nlinarith [abs_nonneg sgn]
      have hz_mem : z ∈ Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R := by
        have h1 : |sgn * R| = R := by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hR_pos]
        have h2 := abs_le.mp h1.le
        exact hmem_δR x (sgn * R) hx.1.le (hx.2.trans hR_pos.le) h2.1 h2.2
      have hz_norm : R ≤ ‖z‖ := by
        have him : |z.im| = R := by
          have : z.im = sgn * R := by simp [z]
          rw [this, abs_mul, hsgn_abs, one_mul, abs_of_pos hR_pos]
        rw [← him]; exact Complex.abs_im_le_norm z
      have hrew : φg z = g z * Complex.exp ((T : ℂ) * z) *
          ((1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2) / z := by
        dsimp [φg, W]; ring
      rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_exp]
      have hreTz : ((T : ℂ) * z).re = T * x := by simp [z]
      rw [hreTz]
      have h1 : ‖g z‖ ≤ M := hg_bd z hz_mem
      have h2 : ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 :=
        newman_poly_box hR_pos
          (abs_le.mpr ⟨by linarith [hx.1, hδ_le_R], hx.2.trans hR_pos.le⟩)
          (by rw [abs_mul, hsgn_abs, one_mul, abs_of_pos hR_pos])
      have hnum : ‖g z‖ * Real.exp (T * x) * ‖(1 : ℂ) + z ^ 2 / (R : ℂ) ^ 2‖ ≤
          3 * M * Real.exp (T * x) := by
        have h12 : ‖g z‖ * Real.exp (T * x) ≤ M * Real.exp (T * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        calc _ ≤ (M * Real.exp (T * x)) * 3 :=
              mul_le_mul h12 h2 (norm_nonneg _) (by positivity)
          _ = 3 * M * Real.exp (T * x) := by ring
      calc _ ≤ (3 * M * Real.exp (T * x)) / R := div_le_div₀ (by positivity) hnum hR_pos hz_norm
        _ = (3 * M / R) * Real.exp (T * x) := by ring
    calc ‖∫ x in (-δ)..(0 : ℝ), φg ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖
        ≤ (3 * M / R) * ((1 - Real.exp (-(T * δ))) / T) := hint_exp ▸ hle_int
      _ ≤ (3 * M / R) * (1 / T) := by
          gcongr
          linarith [Real.exp_pos (-(T * δ))]
      _ = 3 * M / (R * T) := by ring
  -- Combine all pieces!
  have hcomb : (2 * Real.pi : ℂ) * I * (g 0 - gT 0) =
      (∫ x in (-δ)..(0 : ℝ), φg ((x : ℂ) + (-R : ℝ) * I)) -
      (∫ x in (-δ)..(0 : ℝ), φg ((x : ℂ) + (R : ℝ) * I)) -
      I * (∫ y in (-R)..R, φg ((-δ : ℝ) + (y : ℝ) * I)) -
      (∫ x in (-R)..(0 : ℝ), φT ((x : ℂ) + (-R : ℝ) * I)) +
      (∫ x in (-R)..(0 : ℝ), φT ((x : ℂ) + (R : ℝ) * I)) +
      I * (∫ y in (-R)..R, φT ((-R : ℝ) + (y : ℝ) * I)) +
      (∫ x in (0 : ℝ)..R, (φg ((x : ℂ) + (-R : ℝ) * I) - φT ((x : ℂ) + (-R : ℝ) * I))) -
      (∫ x in (0 : ℝ)..R, (φg ((x : ℂ) + (R : ℝ) * I) - φT ((x : ℂ) + (R : ℝ) * I))) +
      I * (∫ y in (-R)..R, (φg ((R : ℂ) + (y : ℝ) * I) - φT ((R : ℂ) + (y : ℝ) * I))) := by
    simp only [smul_eq_mul] at hC_g hC_gT
    change (2 * Real.pi : ℂ) * I * g 0 =
        (∫ x in (-δ)..R, φg ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x in (-δ)..R, φg ((x : ℂ) + (R : ℝ) * I)) +
        I * (∫ y in (-R)..R, φg ((R : ℂ) + (y : ℝ) * I)) -
        I * (∫ y in (-R)..R, φg ((-δ : ℝ) + (y : ℝ) * I)) at hC_g
    change (2 * Real.pi : ℂ) * I * gT 0 =
        (∫ x in (-R)..R, φT ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x in (-R)..R, φT ((x : ℂ) + (R : ℝ) * I)) +
        I * (∫ y in (-R)..R, φT ((R : ℂ) + (y : ℝ) * I)) -
        I * (∫ y in (-R)..R, φT ((-R : ℝ) + (y : ℝ) * I)) at hC_gT
    rw [hsplit_g_bot, hsplit_g_top] at hC_g
    rw [hsplit_T_bot, hsplit_T_top] at hC_gT
    linear_combination hC_g - hC_gT + hdiff_bot - hdiff_top + I * hdiff_right
  have hnorm_comb : ‖(2 * Real.pi : ℂ) * I * (g 0 - gT 0)‖ ≤
      24 * B / R + (6 * R * M / δ) * Real.exp (-(T * δ)) + 6 * M / (R * T) := by
    rw [hcomb]
    have b1 := hbd_lhoriz_g (-1) (by norm_num)
    have b2 := hbd_lhoriz_g 1 (by norm_num)
    have b3 := hbd_lvert_g
    have b4 := hbd_lhoriz_T (-1) (by norm_num)
    have b5 := hbd_lhoriz_T 1 (by norm_num)
    have b6 := hbd_lvert_T
    have b7 := hbd_rhoriz (-1) (by norm_num)
    have b8 := hbd_rhoriz 1 (by norm_num)
    have b9 := hbd_rvert
    simp only [neg_mul, one_mul] at b1 b2 b4 b5 b7 b8
    have htri : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℂ,
        ‖a1 - a2 - a3 - a4 + a5 + a6 + a7 - a8 + a9‖ ≤
          ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ := by
      intro a1 a2 a3 a4 a5 a6 a7 a8 a9
      calc _ ≤ ‖a1 - a2 - a3 - a4 + a5 + a6 + a7 - a8‖ + ‖a9‖ := norm_add_le _ _
        _ ≤ ‖a1 - a2 - a3 - a4 + a5 + a6 + a7‖ + ‖a8‖ + ‖a9‖ := by linarith [norm_sub_le (a1 - a2 - a3 - a4 + a5 + a6 + a7) a8]
        _ ≤ ‖a1 - a2 - a3 - a4 + a5 + a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ := by linarith [norm_add_le (a1 - a2 - a3 - a4 + a5 + a6) a7]
        _ ≤ ‖a1 - a2 - a3 - a4 + a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ := by linarith [norm_add_le (a1 - a2 - a3 - a4 + a5) a6]
        _ ≤ ‖a1 - a2 - a3 - a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ := by linarith [norm_add_le (a1 - a2 - a3 - a4) a5]
        _ ≤ ‖a1 - a2 - a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ := by linarith [norm_sub_le (a1 - a2 - a3) a4]
        _ ≤ ‖a1 - a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ := by linarith [norm_sub_le (a1 - a2) a3]
        _ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ := by linarith [norm_sub_le a1 a2]
    refine (htri _ _ _ _ _ _ _ _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ 3 * M / (R * T) + 3 * M / (R * T) + 6 * R * M / δ * Real.exp (-(T * δ)) +
              3 * B / R + 3 * B / R + 6 * B / R + 3 * B / R + 3 * B / R + 6 * B / R := by
            linarith only [b1, b2, b3, b4, b5, b6, b7, b8, b9]
      _ = 24 * B / R + 6 * R * M / δ * Real.exp (-(T * δ)) + 6 * M / (R * T) := by ring
  have hnorm_lhs : ‖(2 * Real.pi : ℂ) * I * (g 0 - gT 0)‖ =
      (2 * Real.pi) * ‖(∫ u in (0 : ℝ)..T, (f u : ℂ)) - g 0‖ := by
    rw [← hgT0, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_sub_rev]
    have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h2pi]
  rw [hnorm_lhs] at hnorm_comb
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rw [← le_div_iff₀' h2pi_pos] at hnorm_comb
  calc ‖(∫ u in (0 : ℝ)..T, (f u : ℂ)) - g 0‖
      ≤ (24 * B / R + (6 * R * M / δ) * Real.exp (-(T * δ)) + 6 * M / (R * T)) /
          (2 * Real.pi) := hnorm_comb
    _ = 24 * B / (2 * Real.pi * R) +
          (6 * R * M / (2 * Real.pi * δ)) * Real.exp (-(T * δ)) +
          6 * M / (2 * Real.pi * R * T) := by ring

/-- **Newman's Analytic Tauberian Theorem** (proved via rectangle contours):
if `f : ℝ → ℝ` is measurable and bounded on `[0, ∞)` and its Laplace transform extends
holomorphically to an open set `U ⊇ {z | 0 ≤ z.re}`, then `∫ u in 0..T, (f u : ℂ)` converges
to `g 0` as `T → ∞`. -/
private lemma newman_tauberian {f : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hf_meas : Measurable f) (hf_bd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ B)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hU_half : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_lap : ∀ z : ℂ, 0 < z.re →
      g z = ∫ u in Set.Ioi (0 : ℝ), (f u : ℂ) * Complex.exp (-z * (u : ℂ))) :
    Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, (f u : ℂ)) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (48 * B / (Real.pi * ε))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_big : 24 * B / (2 * Real.pi * R) < ε / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle : 48 * B / (Real.pi * ε) ≤ R := le_max_right _ _
    have hmul : 48 * B ≤ R * (Real.pi * ε) := (div_le_iff₀ (mul_pos hpi hε)).mp hle
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ U := by
    let K : Set ℂ := Set.Icc 0 R ×ℂ Set.Icc (-R) R
    have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
    have hK_sub : K ⊆ U := fun z hz => hU_half hz.1.1
    obtain ⟨r, hr_pos, hr_sub⟩ := hK_compact.exists_thickening_subset_open hU hK_sub
    have hmin_pos : 0 < min (r / 2) R := lt_min (half_pos hr_pos) hR_pos
    refine ⟨min (r / 2) R, hmin_pos, min_le_right _ _, ?_⟩
    intro z hz
    rw [Set.uIcc_of_le (by linarith : -min (r / 2) R ≤ R),
      Set.uIcc_of_le (by linarith : -R ≤ R)] at hz
    by_cases hre : 0 ≤ z.re
    · exact hU_half hre
    · apply hr_sub
      rw [Metric.mem_thickening_iff]
      refine ⟨(0 : ℂ) + (z.im : ℂ) * I, ⟨by simp [hR_pos.le], by simp [hz.2.1, hz.2.2]⟩, ?_⟩
      have hdist : dist z ((0 : ℂ) + (z.im : ℂ) * I) = |z.re| := by
        rw [Complex.dist_eq]
        have hsub : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      rw [hdist, abs_of_neg (not_le.mp hre)]
      have h1 : -z.re ≤ min (r / 2) R := by linarith [hz.1.1]
      have h2 : min (r / 2) R ≤ r / 2 := min_le_left _ _
      linarith
  obtain ⟨δ, hδ_pos, hδ_le_R, hrect_δ⟩ := hex_δ
  have hcomp_rect : IsCompact (Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R) :=
    isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hcomp_rect.exists_bound_of_continuousOn (hg_diff.continuousOn.mono hrect_δ)
  let M : ℝ := max 1 M0
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_bd : ∀ z ∈ Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R, ‖g z‖ ≤ M := fun z hz =>
    (hM0 z hz).trans (le_max_right _ _)
  have htend_tail : Tendsto (fun T : ℝ =>
      (6 * R * M / (2 * Real.pi * δ)) * Real.exp (-(T * δ)) +
      6 * M / (2 * Real.pi * R * T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-(T * δ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.atTop_mul_const hδ_pos tendsto_id))
    have h2 : Tendsto (fun T : ℝ => 6 * M / (2 * Real.pi * R * T)) atTop (𝓝 0) := by
      have hrew : (fun T : ℝ => 6 * M / (2 * Real.pi * R * T)) =
          (fun T : ℝ => (6 * M / (2 * Real.pi * R)) * T⁻¹) := by ext T; ring
      rw [hrew]
      simpa using tendsto_inv_atTop_zero.const_mul (6 * M / (2 * Real.pi * R))
    simpa using (h1.const_mul (6 * R * M / (2 * Real.pi * δ))).add h2
  obtain ⟨T1, hT1⟩ := (Metric.tendsto_atTop.mp htend_tail) (ε / 2) (half_pos hε)
  refine ⟨max 1 T1, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left 1 T1).trans hT)
  have hT_ge1 : T1 ≤ T := (le_max_right 1 T1).trans hT
  have hsmall := hT1 T hT_ge1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  rw [Complex.dist_eq]
  linarith [newman_bound_T hB hR_pos hδ_pos hδ_le_R hM_pos hT_pos hf_meas hf_bd hU hrect_δ hg_diff
    hg_bd hg_lap]

end NewmanTauberian

/-! ### Part 3: Chebyshev `ψ`, Analytic Continuation, PNT, and Main Proof -/

section PNTAndMain

/-- Chebyshev `ψ - θ` bound: for `1 ≤ x`, `ψ x - θ x ≤ 2 * √x * log x`. -/
private lemma psi_sub_theta_le {x : ℝ} (hx : 1 ≤ x) :
    ψ x - θ x ≤ 2 * Real.sqrt x * Real.log x := by
  by_cases hx2 : x < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two hx2, Chebyshev.theta_eq_zero_of_lt_two hx2, sub_self]
    have : 0 ≤ Real.log x := Real.log_nonneg hx
    positivity
  · push Not at hx2
    have hx0 : 0 ≤ x := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    set N := ⌊Real.log x / Real.log 2⌋₊
    have hN1 : 1 ≤ N := by
      rw [Nat.one_le_floor_iff, one_le_div hlog2]
      exact Real.log_le_log (by norm_num) hx2
    have hpsi := Chebyshev.psi_eq_sum_theta hx0
    rw [hpsi]
    have hsplit : ∑ k ∈ Finset.Icc 1 N, θ (x ^ (1 / (k : ℝ))) =
        θ x + ∑ k ∈ Finset.Icc 2 N, θ (x ^ (1 / (k : ℝ))) := by
      have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have her : (Finset.Icc 1 N).erase 1 = Finset.Icc 2 N := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [her]
      simp
    rw [hsplit, add_sub_cancel_left]
    have hterm : ∀ k ∈ Finset.Icc 2 N, θ (x ^ (1 / (k : ℝ))) ≤ Real.log 4 * Real.sqrt x := by
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have hpow_le : x ^ (1 / (k : ℝ)) ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        refine Real.rpow_le_rpow_of_exponent_le hx ?_
        exact one_div_le_one_div_of_le (by norm_num) hk2
      exact (Chebyshev.theta_mono hpow_le).trans (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg x))
    calc ∑ k ∈ Finset.Icc 2 N, θ (x ^ (1 / (k : ℝ)))
        ≤ ∑ _k ∈ Finset.Icc 2 N, (Real.log 4 * Real.sqrt x) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 N).card : ℝ) * (Real.log 4 * Real.sqrt x) := by simp
      _ ≤ (N : ℝ) * (Real.log 4 * Real.sqrt x) := by
          have hcard : (Finset.Icc 2 N).card ≤ N := by rw [Nat.card_Icc]; omega
          have hcardR : ((Finset.Icc 2 N).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
          have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * Real.sqrt x) := by
          have hfl : (N : ℝ) ≤ Real.log x / Real.log 2 :=
            Nat.floor_le (div_nonneg hlogx.le hlog2.le)
          have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          exact mul_le_mul_of_nonneg_right hfl (by positivity)
      _ = 2 * Real.sqrt x * Real.log x := by
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [h4]
          field_simp [hlog2.ne']

/-- Uniform linear upper bound `ψ x ≤ 6 * x` for all `0 ≤ x`. -/
private lemma psi_le_six_mul {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ 6 * x := by
  by_cases hx1 : x < 1
  · rw [Chebyshev.psi_eq_zero_of_lt_two (by linarith)]
    linarith
  · push Not at hx1
    have h1 := psi_sub_theta_le hx1
    have h2 := Chebyshev.theta_le_log4_mul_x hx
    have hlog4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]
      linarith [Real.log_two_lt_d9]
    have hsqlog : Real.sqrt x * Real.log x ≤ 2 * x := by
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt hx]
      have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
        (Real.log_le_sub_one_of_pos hsq_pos).trans (by linarith)
      calc Real.sqrt x * Real.log x
          = 2 * (Real.sqrt x * Real.log (Real.sqrt x)) := by rw [hlog_sq]; ring
        _ ≤ 2 * (Real.sqrt x * Real.sqrt x) := by
            gcongr
        _ = 2 * x := by rw [Real.mul_self_sqrt hx]
    nlinarith

/-- Laplace transform of `u ↦ ψ (exp u) / exp u - 1` equals `L ↗Λ (z + 1) / (z + 1) - 1 / z`
for `0 < z.re`. -/
private lemma laplace_psi_eq {z : ℂ} (hz : 0 < z.re) :
    ∫ u in Set.Ioi (0 : ℝ), ((ψ (Real.exp u) / Real.exp u - 1 : ℝ) : ℂ) *
        Complex.exp (-z * (u : ℂ)) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (z + 1) / (z + 1) - 1 / z := by
  set s : ℂ := z + 1
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := by intro h; rw [h] at hs_pos; simp at hs_pos
  -- Step 1: Split into `∫ ψ (exp u) * exp (-s * u) - ∫ exp (-z * u)`.
  have hint_one : IntegrableOn (fun u : ℝ => Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) volume := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Complex.norm_exp]; simp [neg_mul]
  have hmeas_psi : Measurable (fun u : ℝ => ψ (Real.exp u)) :=
    Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable
  have hint_psi : IntegrableOn (fun u : ℝ => (ψ (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul 6)
      ((Complex.continuous_ofReal.measurable.comp hmeas_psi).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.psi_nonneg _), Complex.norm_exp]
    have hre : (-s * (u : ℂ)).re = -z.re * u - u := by simp [s]; ring
    rw [hre, Real.exp_sub]
    have hbd := psi_le_six_mul (Real.exp_pos u).le
    calc ψ (Real.exp u) * (Real.exp (-z.re * u) / Real.exp u)
        = (ψ (Real.exp u) / Real.exp u) * Real.exp (-z.re * u) := by ring
      _ ≤ 6 * Real.exp (-z.re * u) := by
          gcongr
          rw [div_le_iff₀ (Real.exp_pos u)]
          exact hbd
  have hrew : ∀ u : ℝ, ((ψ (Real.exp u) / Real.exp u - 1 : ℝ) : ℂ) *
      Complex.exp (-z * (u : ℂ)) =
      (ψ (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) - Complex.exp (-z * (u : ℂ)) := by
    intro u
    have hexp : Complex.exp (-s * (u : ℂ)) =
        Complex.exp (-z * (u : ℂ)) / (Real.exp u : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_sub]
      congr 1; dsimp [s]; ring
    rw [hexp]
    push_cast
    ring
  simp_rw [hrew]
  rw [MeasureTheory.integral_sub hint_psi hint_one]
  have hI1 : ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) = 1 / z := by
    simpa using integral_Ioi_cexp_neg_mul hz 0
  rw [hI1]
  congr 1
  -- Step 2: Evaluate `∫ u in Ioi 0, ψ (exp u) * exp (-s * u) = LSeries Λ s / s` via `integral_tsum_of_summable_integral_norm`!
  let F : ℕ → ℝ → ℂ := fun n u =>
    if n ≤ 1 then 0
    else (Set.Ici (Real.log n)).indicator
      (fun t : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ))) u
  have hsum_F : ∀ u ∈ Set.Ioi (0 : ℝ),
      ∑' n : ℕ, F n u = (ψ (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) := by
    intro u hu
    have hfin : ∑' n : ℕ, F n u = ∑ n ∈ Finset.Icc 0 ⌊Real.exp u⌋₊, F n u := by
      refine tsum_eq_sum (fun n hn => ?_)
      by_cases hn1 : n ≤ 1
      · simp [F, hn1]
      · push Not at hn1
        have hgt : ⌊Real.exp u⌋₊ < n := by
          rw [Finset.mem_Icc] at hn; omega
        have hgtR : Real.exp u < (n : ℝ) := (Nat.floor_lt (Real.exp_pos u).le).mp hgt
        have hnot : u ∉ Set.Ici (Real.log n) := by
          simp only [Set.mem_Ici, not_le]
          rw [← Real.exp_lt_exp, Real.exp_log (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)]
          exact hgtR
        simp [F, show ¬ n ≤ 1 by omega, hnot]
    rw [hfin, Chebyshev.psi_eq_sum_Icc]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hnle : (n : ℝ) ≤ Real.exp u :=
      (Nat.le_floor_iff (Real.exp_pos u).le).mp (Finset.mem_Icc.mp hn).2
    by_cases hle1 : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl <;> simp [F]
    · have hmem : u ∈ Set.Ici (Real.log n) := by
        simp only [Set.mem_Ici]
        rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)]
        exact hnle
      simp [F, hle1, hmem]
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi 0) volume := by
    intro n
    by_cases hn1 : n ≤ 1
    · simp [F, hn1]
    · have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hint_base : IntegrableOn
          (fun t : ℝ => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * Complex.exp (-s * (t : ℂ)))
          (Set.Ioi 0) volume := by
        refine Integrable.mono'
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0).const_mul (ArithmeticFunction.vonMangoldt n))
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable ?_
        filter_upwards with t
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
        simp [neg_mul]
      simpa [F, hn1] using hint_base.indicator measurableSet_Ici
  have hF_eval : ∀ n : ℕ, ∫ u in Set.Ioi (0 : ℝ), F n u =
      LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n / s := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [F]
    · by_cases hn1 : n = 1
      · subst hn1; simp [F, LSeries.term]
      · have hgt1 : ¬ n ≤ 1 := by omega
        have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) = Set.Ici (Real.log n) :=
          Set.inter_eq_right.mpr (fun t ht => lt_of_lt_of_le hlog_pos ht)
        have h1 : ∫ u in Set.Ioi (0 : ℝ), F n u =
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              ∫ u in Set.Ioi (Real.log n), Complex.exp (-s * (u : ℂ)) := by
          simp only [F, hgt1, ↓reduceIte]
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ici, hsub,
            MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul]
        rw [h1, integral_Ioi_cexp_neg_mul hs_pos (Real.log n)]
        have hcpow : Complex.exp (-s * (Real.log n : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0 : (n : ℂ) ≠ 0),
            ← Complex.exp_neg, ← Complex.ofReal_natCast n,
            ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ n)]
          congr 1; ring
        rw [hcpow, LSeries.term_of_ne_zero hn0]
        simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hF_norm_sum : Summable (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖) := by
    have hΛ_sum : LSeriesSummable (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hs_re
    have hnorm_eval : ∀ n : ℕ, ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖ =
        ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s n‖ / s.re := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0; simp [F]
      · by_cases hn1 : n = 1
        · subst hn1; simp [F, LSeries.term]
        · have hgt1 : ¬ n ≤ 1 := by omega
          have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hsub : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) = Set.Ici (Real.log n) :=
            Set.inter_eq_right.mpr (fun t ht => lt_of_lt_of_le hlog_pos ht)
          have hpt : ∀ u : ℝ, ‖F n u‖ = (Set.Ici (Real.log n)).indicator
              (fun t : ℝ => ArithmeticFunction.vonMangoldt n * Real.exp (-(s.re * t))) u := by
            intro u
            simp only [F, hgt1, ↓reduceIte]
            by_cases hu : u ∈ Set.Ici (Real.log n)
            · simp only [Set.indicator_of_mem hu, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
              simp [neg_mul]
            · simp [Set.indicator_of_notMem hu]
          simp_rw [hpt]
          rw [MeasureTheory.setIntegral_indicator measurableSet_Ici, hsub,
            MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul,
            integral_Ioi_rexp_neg_mul hs_pos (Real.log n)]
          have hrexp : Real.exp (-(s.re * Real.log n)) = (n : ℝ) ^ (-s.re) := by
            rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n)]
            congr 1; ring
          rw [hrexp, LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos (by omega : 0 < n), Real.rpow_neg (by positivity)]
          ring
    simp_rw [hnorm_eval]
    exact hΛ_sum.norm.div_const s.re
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hlhs_eq : ∫ u in Set.Ioi (0 : ℝ), (ψ (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu => (hsum_F u hu).symm)
  rw [hlhs_eq, ← htsum]
  simp_rw [hF_eval]
  rw [tsum_div_const, LSeries]

/-- Holomorphic extension of `z ↦ L ↗Λ (z + 1) / (z + 1) - 1 / z` to an open set containing
`{z : ℂ | 0 ≤ z.re}`. -/
private lemma exists_holo_laplace_psi :
    ∃ (g : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ {z : ℂ | 0 ≤ z.re} ⊆ U ∧
      DifferentiableOn ℂ g U ∧
      ∀ z : ℂ, 0 < z.re →
        g z = ∫ u in Set.Ioi (0 : ℝ), ((ψ (Real.exp u) / Real.exp u - 1 : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ)) := by
  let F : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1
  have hF_diff : Differentiable ℂ F := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hF_eq : ∀ s : ℂ, s ≠ 1 → F s = (s - 1) * riemannZeta s := by
    intro s hs
    dsimp [F, DirichletCharacter.LFunctionTrivChar₁]
    rw [Function.update_of_ne hs, DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs]
    simp
  have hF_ne_zero : ∀ s : ℂ, 1 ≤ s.re → F s ≠ 0 := by
    intro s hs
    rcases eq_or_ne s 1 with rfl | hs1
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 1
    · rw [hF_eq s hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs)
  let g : ℂ → ℂ := fun z => (-deriv F (z + 1) / F (z + 1) - 1) / (z + 1)
  let U : Set ℂ := {z : ℂ | z + 1 ≠ 0 ∧ F (z + 1) ≠ 0}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | z + 1 ≠ 0} := isOpen_ne.preimage (continuous_id.add continuous_const)
    have h2 : IsOpen {z : ℂ | F (z + 1) ≠ 0} :=
      isOpen_ne.preimage (hF_diff.continuous.comp (continuous_id.add continuous_const))
    exact h1.inter h2
  have hU_half : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    change 0 ≤ z.re at hz
    have hre : 1 ≤ (z + 1).re := by simp only [add_re, one_re]; linarith
    refine ⟨?_, hF_ne_zero (z + 1) hre⟩
    intro h0; rw [h0] at hre; simp at hre; linarith
  have hg_diff : DifferentiableOn ℂ g U := by
    intro z hz
    have hF_at : DifferentiableAt ℂ F (z + 1) := hF_diff (z + 1)
    have hF'_at : DifferentiableAt ℂ (deriv F) (z + 1) := hF_diff.deriv (z + 1)
    have hcomp1 : DifferentiableAt ℂ (fun w : ℂ => -deriv F (w + 1)) z :=
      (hF'_at.comp z ((differentiableAt_id).add_const 1)).neg
    have hcomp2 : DifferentiableAt ℂ (fun w : ℂ => F (w + 1)) z :=
      hF_at.comp z ((differentiableAt_id).add_const 1)
    have hnum : DifferentiableAt ℂ (fun w : ℂ => -deriv F (w + 1) / F (w + 1) - 1) z :=
      (hcomp1.div hcomp2 hz.2).sub_const 1
    exact (hnum.div ((differentiableAt_id).add_const 1) hz.1).differentiableWithinAt
  refine ⟨g, U, hU_open, hU_half, hg_diff, fun z hz => ?_⟩
  rw [laplace_psi_eq hz]
  set s : ℂ := z + 1
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs_re; simp at hs_re
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hzeta0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_re.le
  have hL_eq : LSeries (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  have hderivF : deriv F s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
    have h1 := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs1
    have htriv : DirichletCharacter.LFunctionTrivChar 1 =ᶠ[𝓝 s] riemannZeta := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw]
      simp
    have hd_eq : deriv (DirichletCharacter.LFunctionTrivChar 1) s = deriv riemannZeta s :=
      htriv.deriv_eq
    have hv_eq : DirichletCharacter.LFunctionTrivChar 1 s = riemannZeta s := htriv.self_of_nhds
    dsimp [F]
    rw [h1, hd_eq, hv_eq]
  have hFs : F s = (s - 1) * riemannZeta s := hF_eq s hs1
  have hlogd : -deriv F s / F s =
      LSeries (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s - 1 / (s - 1) := by
    rw [hderivF, hFs, hL_eq]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hs1', hzeta0]
    ring
  dsimp [g]
  change (-deriv F s / F s - 1) / s =
    LSeries (fun m => (ArithmeticFunction.vonMangoldt m : ℂ)) s / s - 1 / z
  rw [hlogd]
  have hsz : s - 1 = z := by dsimp [s]; ring
  rw [hsz]
  field_simp [hs0, hz0]
  dsimp [s]; ring

/-- **Prime Number Theorem** for `ψ`: `ψ x / x → 1` as `x → ∞`. -/
private lemma psi_div_tendsto_one :
    Tendsto (fun x : ℝ => ψ x / x) atTop (𝓝 1) := by
  obtain ⟨g, U, hU, hU_half, hg_diff, hg_lap⟩ := exists_holo_laplace_psi
  let f : ℝ → ℝ := fun u => ψ (Real.exp u) / Real.exp u - 1
  have hf_meas : Measurable f :=
    ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
      Real.continuous_exp.measurable).sub measurable_const
  have hf_bd : ∀ u : ℝ, 0 ≤ u → |f u| ≤ 7 := by
    intro u _
    have h0 : 0 ≤ ψ (Real.exp u) / Real.exp u :=
      div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos u).le
    have h6 : ψ (Real.exp u) / Real.exp u ≤ 6 :=
      (div_le_iff₀ (Real.exp_pos u)).mpr (psi_le_six_mul (Real.exp_pos u).le)
    rw [abs_le]
    dsimp [f]; constructor <;> linarith
  have htendC := newman_tauberian (B := 7) (by norm_num) hf_meas hf_bd hU hU_half hg_diff hg_lap
  have htendR : Tendsto (fun T : ℝ => ∫ u in (0 : ℝ)..T, f u) atTop (𝓝 (g 0).re) := by
    have hre := (Complex.continuous_re.tendsto (g 0)).comp htendC
    refine hre.congr (fun T => ?_)
    simp only [Function.comp_apply, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  -- Deduce `ψ x / x → 1` from Cauchyness of `T ↦ ∫ u in 0..T, f u` and monotonicity of `ψ`.
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := by
    intro a b
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (7 : ℝ)))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    have h0 : 0 ≤ ψ (Real.exp u) / Real.exp u :=
      div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos u).le
    have h6 : ψ (Real.exp u) / Real.exp u ≤ 6 :=
      (div_le_iff₀ (Real.exp_pos u)).mpr (psi_le_six_mul (Real.exp_pos u).le)
    rw [abs_le]; dsimp [f]; constructor <;> linarith
  have hcauchy : ∀ δ > 0, ∃ U0 : ℝ, ∀ a b : ℝ, U0 ≤ a → a ≤ b →
      |∫ u in a..b, f u| < δ := by
    intro δ hδ
    obtain ⟨U0, hU0⟩ := (Metric.tendsto_atTop.mp htendR) (δ / 2) (half_pos hδ)
    refine ⟨U0, fun a b ha hab => ?_⟩
    have h1 := hU0 a ha
    have h2 := hU0 b (ha.trans hab)
    rw [Real.dist_eq] at h1 h2
    have hdiff : ∫ u in a..b, f u = (∫ u in (0 : ℝ)..b, f u) - (∫ u in (0 : ℝ)..a, f u) := by
      have := intervalIntegral.integral_add_adjacent_intervals (hf_int 0 a) (hf_int a b)
      linarith
    rw [hdiff]
    calc |(∫ u in (0 : ℝ)..b, f u) - (∫ u in (0 : ℝ)..a, f u)|
        = |((∫ u in (0 : ℝ)..b, f u) - (g 0).re) - ((∫ u in (0 : ℝ)..a, f u) - (g 0).re)| := by
          ring_nf
      _ ≤ |(∫ u in (0 : ℝ)..b, f u) - (g 0).re| + |(∫ u in (0 : ℝ)..a, f u) - (g 0).re| :=
          abs_sub _ _
      _ < δ := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min ε (1 / 2)
  have hη_pos : 0 < η := lt_min hε (by norm_num)
  have hη_le_ε : η ≤ ε := min_le_left _ _
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  -- Upper deviation: if `ψ x ≥ (1 + η) * x`, then on `[log x, log ((1 + η / 2) * x)]`,
  -- `f u ≥ (1 + η) / (1 + η / 2) - 1 = (η / 2) / (1 + η / 2)`.
  let c1 : ℝ := ((η / 2) / (1 + η / 2)) * Real.log (1 + η / 2)
  have hc1_pos : 0 < c1 := mul_pos (by positivity) (Real.log_pos (by linarith))
  -- Lower deviation: if `ψ x ≤ (1 - η) * x`, then on `[log ((1 - η / 2) * x), log x]`,
  -- `f u ≤ (1 - η) / (1 - η / 2) - 1 = -(η / 2) / (1 - η / 2)`.
  let c2 : ℝ := ((η / 2) / (1 - η / 2)) * (-Real.log (1 - η / 2))
  have hc2_pos : 0 < c2 := by
    have hlog_neg : Real.log (1 - η / 2) < 0 := Real.log_neg (by linarith) (by linarith)
    exact mul_pos (div_pos (half_pos hη_pos) (by linarith)) (neg_pos.mpr hlog_neg)
  obtain ⟨U0, hU0⟩ := hcauchy (min c1 c2) (lt_min hc1_pos hc2_pos)
  refine ⟨max 2 (Real.exp (U0 - Real.log (1 - η / 2))), fun x hx => ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hx_big : Real.exp (U0 - Real.log (1 - η / 2)) ≤ x := (le_max_right _ _).trans hx
  have hlogx_ge : U0 - Real.log (1 - η / 2) ≤ Real.log x := by
    rw [← Real.exp_le_exp, Real.exp_log hx_pos]
    exact hx_big
  have hlog_neg : Real.log (1 - η / 2) < 0 := Real.log_neg (by linarith) (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- Prove `1 - ε < ψ x / x` by ruling out `ψ x / x ≤ 1 - η`.
    by_contra hle
    push Not at hle
    have hψ_le : ψ x ≤ (1 - η) * x := by
      have : ψ x / x ≤ 1 - η := by linarith
      exact (div_le_iff₀ hx_pos).mp this
    set a := Real.log ((1 - η / 2) * x)
    set b := Real.log x
    have ha_eq : a = Real.log (1 - η / 2) + b :=
      Real.log_mul (by linarith) hx_pos.ne'
    have hab : a ≤ b := by linarith
    have ha_ge : U0 ≤ a := by linarith
    have hpt : ∀ u ∈ Set.Icc a b, f u ≤ -((η / 2) / (1 - η / 2)) := by
      intro u hu
      have hexp_le : Real.exp u ≤ x := by
        rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hu.2
      have hexp_ge : (1 - η / 2) * x ≤ Real.exp u := by
        rw [← Real.exp_log (mul_pos (by linarith) hx_pos)]
        exact Real.exp_le_exp.mpr hu.1
      have hψu : ψ (Real.exp u) ≤ (1 - η) * x := (Chebyshev.psi_mono hexp_le).trans hψ_le
      have hdiv : ψ (Real.exp u) / Real.exp u ≤ (1 - η) / (1 - η / 2) := by
        rw [div_le_div_iff₀ (Real.exp_pos u) (by linarith)]
        calc ψ (Real.exp u) * (1 - η / 2)
            ≤ ((1 - η) * x) * (1 - η / 2) := mul_le_mul_of_nonneg_right hψu (by linarith)
          _ = (1 - η) * ((1 - η / 2) * x) := by ring
          _ ≤ (1 - η) * Real.exp u := mul_le_mul_of_nonneg_left hexp_ge (by linarith)
      dsimp [f]
      have hid : (1 - η) / (1 - η / 2) - 1 = -((η / 2) / (1 - η / 2)) := by
        have hne : 1 - η / 2 ≠ 0 := by linarith
        rw [div_sub_one hne]
        ring
      linarith
    have hint_le : ∫ u in a..b, f u ≤ -c2 := by
      have hmono := intervalIntegral.integral_mono_on hab (hf_int a b) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hba : b - a = -Real.log (1 - η / 2) := by linarith
      rw [hba] at hmono
      dsimp [c2]; linarith
    have hlt := hU0 a b ha_ge hab
    have hmin : min c1 c2 ≤ c2 := min_le_right _ _
    have habs : c2 ≤ |∫ u in a..b, f u| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  · -- Prove `ψ x / x < 1 + ε` by ruling out `1 + η ≤ ψ x / x`.
    by_contra hge
    push Not at hge
    have hψ_ge : (1 + η) * x ≤ ψ x := by
      have : 1 + η ≤ ψ x / x := by linarith
      exact (le_div_iff₀ hx_pos).mp this
    set a := Real.log x
    set b := Real.log ((1 + η / 2) * x)
    have hb_eq : b = Real.log (1 + η / 2) + a :=
      Real.log_mul (by linarith) hx_pos.ne'
    have hlog_pos : 0 < Real.log (1 + η / 2) := Real.log_pos (by linarith)
    have hab : a ≤ b := by linarith
    have ha_ge : U0 ≤ a := by linarith
    have hpt : ∀ u ∈ Set.Icc a b, (η / 2) / (1 + η / 2) ≤ f u := by
      intro u hu
      have hexp_ge : x ≤ Real.exp u := by
        rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hu.1
      have hexp_le : Real.exp u ≤ (1 + η / 2) * x := by
        rw [← Real.exp_log (mul_pos (by linarith) hx_pos)]
        exact Real.exp_le_exp.mpr hu.2
      have hψu : (1 + η) * x ≤ ψ (Real.exp u) := hψ_ge.trans (Chebyshev.psi_mono hexp_ge)
      have hdiv : (1 + η) / (1 + η / 2) ≤ ψ (Real.exp u) / Real.exp u := by
        rw [div_le_div_iff₀ (by linarith) (Real.exp_pos u)]
        calc (1 + η) * Real.exp u
            ≤ (1 + η) * ((1 + η / 2) * x) := mul_le_mul_of_nonneg_left hexp_le (by linarith)
          _ = ((1 + η) * x) * (1 + η / 2) := by ring
          _ ≤ ψ (Real.exp u) * (1 + η / 2) := mul_le_mul_of_nonneg_right hψu (by linarith)
      dsimp [f]
      have hid : (1 + η) / (1 + η / 2) - 1 = (η / 2) / (1 + η / 2) := by
        field_simp [show 1 + η / 2 ≠ 0 by linarith]; ring
      linarith
    have hint_ge : c1 ≤ ∫ u in a..b, f u := by
      have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const (hf_int a b) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hba : b - a = Real.log (1 + η / 2) := by linarith
      rw [hba] at hmono
      dsimp [c1]; linarith
    have hlt := hU0 a b ha_ge hab
    have hmin : min c1 c2 ≤ c1 := min_le_left _ _
    have habs : c1 ≤ |∫ u in a..b, f u| := le_trans hint_ge (le_abs_self _)
    linarith

/-- **Prime Number Theorem** for `θ`: `θ x / x → 1` as `x → ∞`. -/
private lemma theta_div_tendsto_one :
    Tendsto (fun x : ℝ => θ x / x) atTop (𝓝 1) := by
  have herr : Tendsto (fun x : ℝ => (ψ x - θ x) / x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ?_ (g := fun x : ℝ => 8 / Real.sqrt (Real.sqrt x))
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      refine div_nonneg ?_ (by linarith)
      have h := Chebyshev.psi_eq_sum_theta (by linarith : (0 : ℝ) ≤ x)
      by_cases hx2 : x < 2
      · rw [Chebyshev.psi_eq_zero_of_lt_two hx2, Chebyshev.theta_eq_zero_of_lt_two hx2, sub_self]
      · push Not at hx2
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hN1 : 1 ≤ ⌊Real.log x / Real.log 2⌋₊ := by
          rw [Nat.one_le_floor_iff, one_le_div hlog2]
          exact Real.log_le_log (by norm_num) hx2
        rw [h]
        have hmem : 1 ∈ Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊ :=
          Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
        have hle := Finset.single_le_sum (f := fun k : ℕ => θ (x ^ (1 / (k : ℝ))))
          (fun _ _ => Chebyshev.theta_nonneg _) hmem
        have h1 : θ x ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊, θ (x ^ (1 / (k : ℝ))) := by
          simpa only [Nat.cast_one, div_one, Real.rpow_one] using hle
        linarith
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have h1 := psi_sub_theta_le hx
      have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      have h4sq_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hsq_pos
      have hlog : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
        have hlog4 : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
          have hpow : Real.sqrt (Real.sqrt x) ^ 4 = x := by
            calc Real.sqrt (Real.sqrt x) ^ 4
                = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
              _ = Real.sqrt x ^ 2 := by rw [Real.sq_sqrt hsq_pos.le]
              _ = x := Real.sq_sqrt (by linarith)
          conv_lhs => rw [← hpow]
          rw [Real.log_pow]
          norm_num
        have hle := (Real.log_le_sub_one_of_pos h4sq_pos).trans
          (by linarith : Real.sqrt (Real.sqrt x) - 1 ≤ Real.sqrt (Real.sqrt x))
        linarith
      have hfrac : 2 * Real.sqrt x * (4 * Real.sqrt (Real.sqrt x)) / x =
          8 / Real.sqrt (Real.sqrt x) := by
        rw [div_eq_div_iff (by linarith) h4sq_pos.ne']
        calc 2 * Real.sqrt x * (4 * Real.sqrt (Real.sqrt x)) * Real.sqrt (Real.sqrt x)
            = 8 * Real.sqrt x * (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) := by ring
          _ = 8 * (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hsq_pos.le]; ring
          _ = 8 * x := by rw [Real.mul_self_sqrt (by linarith)]
      calc (ψ x - θ x) / x
          ≤ (2 * Real.sqrt x * Real.log x) / x := by gcongr
        _ ≤ (2 * Real.sqrt x * (4 * Real.sqrt (Real.sqrt x))) / x := by gcongr
        _ = 8 / Real.sqrt (Real.sqrt x) := hfrac
    · have htend_4th : Tendsto (fun x : ℝ => Real.sqrt (Real.sqrt x)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
      have := tendsto_inv_atTop_zero.comp htend_4th
      simpa [div_eq_mul_inv] using this.const_mul (8 : ℝ)
  have hrew : (fun x : ℝ => θ x / x) = (fun x : ℝ => ψ x / x - (ψ x - θ x) / x) := by
    ext x; ring
  rw [hrew]
  simpa using psi_div_tendsto_one.sub herr

/-- For every `k ≥ 1`, for all sufficiently large real `X`, there is a prime `p` with
`(k / (k + 1)) * X < p ≤ X`. -/
private lemma eventually_exists_prime_in_ratio {k : ℕ} (hk : 1 ≤ k) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∃ p : ℕ, p.Prime ∧ ((k : ℝ) / ((k : ℝ) + 1)) * X < (p : ℝ) ∧ (p : ℝ) ≤ X := by
  set α : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hα_pos : 0 < α := div_pos hk_pos (by linarith)
  have hα_lt1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  -- `θ X / X - θ (α * X) / X → 1 - α > 0`!
  have h1 : Tendsto (fun X : ℝ => θ (α * X) / X) atTop (𝓝 α) := by
    have hcomp := theta_div_tendsto_one.comp (Filter.Tendsto.const_mul_atTop hα_pos tendsto_id)
    have hmul := hcomp.const_mul α
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
    simp only [Function.comp_apply, id_eq]
    field_simp [hα_pos.ne', hX.ne']
  have hdiff : Tendsto (fun X : ℝ => θ X / X - θ (α * X) / X) atTop (𝓝 (1 - α)) :=
    theta_div_tendsto_one.sub h1
  obtain ⟨X0, hX0⟩ := (Metric.tendsto_atTop.mp hdiff) ((1 - α) / 2) (by linarith)
  refine ⟨max 2 X0, fun X hX => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hX)
  have hlt := hX0 X ((le_max_right _ _).trans hX)
  rw [Real.dist_eq] at hlt
  have hpos_diff : 0 < θ X / X - θ (α * X) / X := by
    have := (abs_lt.mp hlt).1; linarith
  have hθ_lt : θ (α * X) < θ X := by
    have hmul : 0 < (θ X / X - θ (α * X) / X) * X := mul_pos hpos_diff hX_pos
    have heq : (θ X / X - θ (α * X) / X) * X = θ X - θ (α * X) := by
      field_simp [hX_pos.ne']
    linarith
  -- Since `θ (α * X) < θ X`, there must be a prime `p` in `primesLE ⌊X⌋₊ \ primesLE ⌊α * X⌋₊`!
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE] at hθ_lt
  have hsub : Nat.primesLE ⌊α * X⌋₊ ⊆ Nat.primesLE ⌊X⌋₊ := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono (by nlinarith)), hp.2⟩
  have hex : ∃ p ∈ Nat.primesLE ⌊X⌋₊, p ∉ Nat.primesLE ⌊α * X⌋₊ := by
    by_contra hall
    push Not at hall
    have heq : Nat.primesLE ⌊X⌋₊ = Nat.primesLE ⌊α * X⌋₊ := Finset.Subset.antisymm hall hsub
    rw [heq] at hθ_lt
    exact lt_irrefl _ hθ_lt
  obtain ⟨p, hp_in, hp_not⟩ := hex
  rw [Nat.mem_primesLE] at hp_in hp_not
  have hp_prime : p.Prime := hp_in.2
  have hp_le : (p : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).mp hp_in.1
  have hp_gt : α * X < (p : ℝ) := by
    by_contra hle
    push Not at hle
    exact hp_not ⟨(Nat.le_floor_iff (mul_nonneg hα_pos.le hX_pos.le)).mpr hle, hp_prime⟩
  exact ⟨p, hp_prime, hp_gt, hp_le⟩

end PNTAndMain

end OMA.P_Erdos241_R2_H2_R1_H1

open OMA.P_Erdos241_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R2_H2_R1.H1 := by
  intro k hk
  obtain ⟨X0, hX0⟩ := eventually_exists_prime_in_ratio hk
  let M : ℕ := max 1 (Nat.ceil (max 1 X0) ^ 3)
  refine ⟨M, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := (le_max_left _ _).trans hN
    exact_mod_cast this
  set X : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hX_pow3 : X ^ 3 = (N : ℝ) := by
    dsimp [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hX_ge : X0 ≤ X := by
    have h1 : (Nat.ceil (max 1 X0) : ℝ) ^ 3 ≤ (N : ℝ) := by
      have hM : Nat.ceil (max 1 X0) ^ 3 ≤ N := (le_max_right _ _).trans hN
      exact_mod_cast hM
    have h2 : max 1 X0 ≤ X := by
      by_contra hlt
      push Not at hlt
      have hX_nn : 0 ≤ X := Real.rpow_nonneg hN_pos.le _
      have h3 : X ^ 3 < (max 1 X0) ^ 3 := pow_lt_pow_left₀ hlt hX_nn (by decide)
      have h4 : (max 1 X0) ^ 3 ≤ (Nat.ceil (max 1 X0) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 3
      linarith
    exact (le_max_right 1 X0).trans h2
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := hX0 X hX_ge
  have hp3_le_N : p ^ 3 ≤ N := by
    have hR : (p : ℝ) ^ 3 ≤ (N : ℝ) := by
      calc (p : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 3
        _ = (N : ℝ) := hX_pow3
    exact_mod_cast hR
  have hp_le_f : p ≤ Erdos241.f N 3 := bose_chowla_le_f hp_prime hp3_le_N
  have hk_mul : (k : ℝ) * X ≤ ((k : ℝ) + 1) * (p : ℝ) := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp
      (by simpa [mul_comm, div_mul_eq_mul_div] using hp_gt)
    linarith
  have hcubeR : ((k ^ 3 * N : ℕ) : ℝ) ≤ (((k + 1) ^ 3 * p ^ 3 : ℕ) : ℝ) := by
    push_cast
    calc (k : ℝ) ^ 3 * (N : ℝ)
        = ((k : ℝ) * X) ^ 3 := by rw [mul_pow, hX_pow3]
      _ ≤ (((k : ℝ) + 1) * (p : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) (Real.rpow_nonneg hN_pos.le _)) hk_mul 3
      _ = ((k : ℝ) + 1) ^ 3 * (p : ℝ) ^ 3 := by rw [mul_pow]
  have hcubeN : k ^ 3 * N ≤ (k + 1) ^ 3 * p ^ 3 := by exact_mod_cast hcubeR
  exact hcubeN.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_le_f 3))
