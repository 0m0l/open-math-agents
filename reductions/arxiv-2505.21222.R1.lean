import OMAStatements.S_arxiv_2505_21222
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for Lisi–Sabatini Conjecture A (`arxiv-2505.21222`)

We prove unconditionally:
1. Universe transfer along multiplicative equivalences (`MulEquiv`), reducing any finite
   group `G : Type u` to an isomorphic finite group in `Type 0`.
2. Normal-Sylow elimination: any normal Sylow subgroup has constant `conjugateIntersection`,
   so we filter any family of Sylow subgroups down to the non-normal ones (immediately
   closing `n = 0` and all finite nilpotent / abelian groups).
3. The `n = 1` case: every subgroup of a finite group admits an element realizing an
   inclusion-minimal `conjugateIntersection`.
4. Double-coset invariance and the `n = 2` factorization theorem: the set of minimal
   conjugators for `H` is both left- and right-invariant under `N_G(H)`, so whenever
   `N_G(H₀) * N_G(H₁) = G` (in particular, for every finite `{p₀, p₁}`-group of order
   `p₀^a * p₁^b`), there exists a simultaneous minimal conjugator.
5. Small-`n` Sylow-normalizer non-covering (`n ≤ 5`) for ALL finite groups: since
   `1/3 + 1/4 + 1/6 + 1/8 + 1/12 = 23/24 < 1`, at most 5 non-normal Sylow normalizers
   for distinct primes never cover a finite group, closing `n ≤ 5` in the TI case.

The remaining core is split into:
- `H1`: Lisi–Sabatini Conjecture A for all finite solvable groups with TI non-normal
  Sylow subgroups (for all `n`).
- `H2`: Remaining non-normal cases with `n ≥ 2` outside `n = 2` normalizer-factorizable
  groups and outside the TI cases for `n ≤ 5` or solvable groups.
-/

namespace OMA.R_arxiv_2505_21222_R1

open OMA.S_arxiv_2505_21222

/-! ### Part 0: Transport along multiplicative equivalences (universe reduction) -/

private lemma mem_conjugateIntersection_iff {G : Type*} [Group G]
    (H : Subgroup G) (g y : G) :
    y ∈ conjugateIntersection H g ↔ y ∈ H ∧ g * y * g⁻¹ ∈ H := by
  simp only [conjugateIntersection, Subgroup.mem_inf, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨hy, ⟨h, hh, rfl⟩⟩
    refine ⟨hy, ?_⟩
    simpa [mul_assoc] using hh
  · rintro ⟨hy, hgy⟩
    refine ⟨hy, ⟨g * y * g⁻¹, hgy, ?_⟩⟩
    group

private lemma conjugateIntersection_map_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (H : Subgroup G) (g : G) :
    conjugateIntersection (H.map e.toMonoidHom) (e g) =
      (conjugateIntersection H g).map e.toMonoidHom := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [mem_conjugateIntersection_iff, Subgroup.mem_map]
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_conjugateIntersection_iff]
  constructor
  · rintro ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩
    have hxa : a = x := e.injective hax
    subst hxa
    have hbg : g * a * g⁻¹ = b := by
      apply e.injective
      simpa [map_mul, map_inv] using hbx.symm
    exact ⟨a, ⟨ha, hbg ▸ hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hga⟩, hax⟩
    have hxa : a = x := e.injective hax
    subst hxa
    refine ⟨⟨a, ha, rfl⟩, ⟨g * a * g⁻¹, hga, by simp [map_mul, map_inv]⟩⟩

private lemma map_lt_map_of_mulEquiv {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') {H₁ H₂ : Subgroup G} (h : H₁ < H₂) :
    H₁.map e.toMonoidHom < H₂.map e.toMonoidHom := by
  rw [lt_iff_le_not_ge] at h ⊢
  refine ⟨Subgroup.map_mono h.1, fun hle => h.2 ?_⟩
  intro x hx
  have hmem : e x ∈ H₁.map e.toMonoidHom := hle ⟨x, hx, rfl⟩
  rcases hmem with ⟨y, hy, hyx⟩
  rwa [← e.injective hyx]

private lemma exists_minimal_of_mulEquiv {G G' : Type*} [Group G] [Group G'] [Finite G]
    (e : G ≃* G') (n : ℕ) (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (P : (i : Fin n) → Sylow (p i) G)
    (hG' : ∃ x' : G', ∀ (i : Fin n) (g' : G'),
      ¬ conjugateIntersection
          ((have : Fact (p i).Prime := ⟨hp i⟩
            (P i).mapSurjective (f := e.toMonoidHom) e.surjective).toSubgroup) g' <
        conjugateIntersection
          ((have : Fact (p i).Prime := ⟨hp i⟩
            (P i).mapSurjective (f := e.toMonoidHom) e.surjective).toSubgroup) x') :
    ∃ x : G, ∀ (i : Fin n) (g : G),
      ¬ conjugateIntersection (P i).toSubgroup g < conjugateIntersection (P i).toSubgroup x := by
  obtain ⟨x', hx'⟩ := hG'
  refine ⟨e.symm x', fun i g hlt => ?_⟩
  have : Fact (p i).Prime := ⟨hp i⟩
  have hlt' : (conjugateIntersection (P i).toSubgroup g).map e.toMonoidHom <
      (conjugateIntersection (P i).toSubgroup (e.symm x')).map e.toMonoidHom :=
    map_lt_map_of_mulEquiv e hlt
  rw [← conjugateIntersection_map_mulEquiv e (P i).toSubgroup g,
    ← conjugateIntersection_map_mulEquiv e (P i).toSubgroup (e.symm x'),
    e.apply_symm_apply x'] at hlt'
  exact hx' i (e g) hlt'

/-! ### Part (a): Normal-Sylow elimination -/

private lemma conjugateIntersection_of_normal {G : Type*} [Group G]
    (H : Subgroup G) [hN : H.Normal] (g : G) :
    conjugateIntersection H g = H := by
  ext x
  simp only [conjugateIntersection, Subgroup.mem_inf, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, ⟨g * x * g⁻¹, hN.conj_mem x hx g, ?_⟩⟩
    group

private lemma not_lt_conjugateIntersection_of_normal {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (x g : G) :
    ¬ conjugateIntersection H g < conjugateIntersection H x := by
  rw [conjugateIntersection_of_normal H g, conjugateIntersection_of_normal H x]
  exact lt_irrefl H

private lemma exists_minimal_of_filter_nonnormal {G : Type} [Group G] [Finite G]
    (n : ℕ) (p : Fin n → ℕ) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : (i : Fin n) → Sylow (p i) G)
    (hcore : ∀ (m : ℕ) (q : Fin m → ℕ), Function.Injective q → (∀ j, (q j).Prime) →
      ∀ Q : (j : Fin m) → Sylow (q j) G, (∀ j, ¬ (Q j).toSubgroup.Normal) →
        ∃ x : G, ∀ (j : Fin m) (g : G),
          ¬ conjugateIntersection (Q j).toSubgroup g <
            conjugateIntersection (Q j).toSubgroup x) :
    ∃ x : G, ∀ (i : Fin n) (g : G),
      ¬ conjugateIntersection (P i).toSubgroup g < conjugateIntersection (P i).toSubgroup x := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (P i).toSubgroup.Normal)
  let e : Fin S.card ≃ S := S.equivFin.symm
  let q : Fin S.card → ℕ := fun j => p (e j).1
  let Q : (j : Fin S.card) → Sylow (q j) G := fun j => P (e j).1
  have hq_inj : Function.Injective q := fun j₁ j₂ h =>
    e.injective (Subtype.ext (hp_inj h))
  have hq_prime : ∀ j, (q j).Prime := fun j => hp (e j).1
  have hQ_nn : ∀ j, ¬ (Q j).toSubgroup.Normal := fun j =>
    (Finset.mem_filter.mp (e j).2).2
  obtain ⟨x, hx⟩ := hcore S.card q hq_inj hq_prime Q hQ_nn
  refine ⟨x, fun i g => ?_⟩
  by_cases hN : (P i).toSubgroup.Normal
  · have : (P i).toSubgroup.Normal := hN
    exact not_lt_conjugateIntersection_of_normal (P i).toSubgroup x g
  · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hN⟩
    let j : Fin S.card := e.symm ⟨i, hiS⟩
    have hj : (e j).1 = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hiS⟩)
    have hspec := hx j g
    have hPeq : (Q j).toSubgroup = (P i).toSubgroup :=
      congrArg (fun k : Fin n => (P k).toSubgroup) hj
    rwa [hPeq] at hspec

/-! ### Part (b): The `n = 1` minimal conjugate intersection theorem -/

private lemma exists_minimal_conjugateIntersection_one {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    ∃ x : G, ∀ g : G, ¬ conjugateIntersection H g < conjugateIntersection H x := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨x, _, hx_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset G)
      (fun g => Nat.card (conjugateIntersection H g)) Finset.univ_nonempty
  refine ⟨x, fun g hlt => ?_⟩
  have hle : Nat.card (conjugateIntersection H x) ≤ Nat.card (conjugateIntersection H g) :=
    hx_min g (Finset.mem_univ g)
  have hss : (conjugateIntersection H g : Set G) ⊂ (conjugateIntersection H x : Set G) := hlt
  have hcard_lt : Nat.card (conjugateIntersection H g) < Nat.card (conjugateIntersection H x) := by
    change Nat.card (conjugateIntersection H g : Set G) <
      Nat.card (conjugateIntersection H x : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard hss (Set.toFinite _)
  omega

/-! ### Part (c): Double-coset invariance and `n = 2` normalizer factorization -/

private lemma conjugateIntersection_mul_left_normalizer {G : Type*} [Group G]
    (H : Subgroup G) {a : G} (ha : a ∈ Subgroup.normalizer (H : Set G)) (x : G) :
    conjugateIntersection H (a * x) = conjugateIntersection H x := by
  ext y
  rw [mem_conjugateIntersection_iff, mem_conjugateIntersection_iff]
  have ha' : ∀ n, n ∈ H ↔ a * n * a⁻¹ ∈ H := ha
  have hmul : (a * x) * y * (a * x)⁻¹ = a * (x * y * x⁻¹) * a⁻¹ := by group
  rw [hmul, ← ha' (x * y * x⁻¹)]

private lemma conjugateIntersection_mul_right_normalizer {G : Type*} [Group G]
    (H : Subgroup G) {b : G} (hb : b ∈ Subgroup.normalizer (H : Set G)) (x : G) :
    conjugateIntersection H (x * b) =
      (conjugateIntersection H x).map (MulAut.conj b⁻¹).toMonoidHom := by
  ext y
  rw [mem_conjugateIntersection_iff, Subgroup.mem_map]
  have hb' : ∀ n, n ∈ H ↔ b * n * b⁻¹ ∈ H := hb
  constructor
  · rintro ⟨hy, hxy⟩
    refine ⟨b * y * b⁻¹, ?_, ?_⟩
    · rw [mem_conjugateIntersection_iff]
      refine ⟨(hb' y).mp hy, ?_⟩
      have hmul : x * (b * y * b⁻¹) * x⁻¹ = (x * b) * y * (x * b)⁻¹ := by group
      rw [hmul]
      exact hxy
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      group
  · rintro ⟨z, hz, rfl⟩
    rw [mem_conjugateIntersection_iff] at hz
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    have hbz : b * (b⁻¹ * z * b) * b⁻¹ = z := by group
    refine ⟨(hb' _).mpr (by rw [hbz]; exact hz.1), ?_⟩
    have hmul : (x * b) * (b⁻¹ * z * b) * (x * b)⁻¹ = x * z * x⁻¹ := by group
    rw [hmul]
    exact hz.2

private lemma minimal_conjugateIntersection_mul_left_normalizer {G : Type*} [Group G]
    (H : Subgroup G) {a x : G} (ha : a ∈ Subgroup.normalizer (H : Set G))
    (hx : ∀ g : G, ¬ conjugateIntersection H g < conjugateIntersection H x) :
    ∀ g : G, ¬ conjugateIntersection H g < conjugateIntersection H (a * x) := by
  intro g
  rw [conjugateIntersection_mul_left_normalizer H ha x]
  exact hx g

private lemma minimal_conjugateIntersection_mul_right_normalizer {G : Type*} [Group G]
    (H : Subgroup G) {b x : G} (hb : b ∈ Subgroup.normalizer (H : Set G))
    (hx : ∀ g : G, ¬ conjugateIntersection H g < conjugateIntersection H x) :
    ∀ g : G, ¬ conjugateIntersection H g < conjugateIntersection H (x * b) := by
  intro g hlt
  have hlt' : (conjugateIntersection H g).map (MulAut.conj b).toMonoidHom <
      (conjugateIntersection H (x * b)).map (MulAut.conj b).toMonoidHom :=
    map_lt_map_of_mulEquiv (MulAut.conj b) hlt
  have hbinv : b⁻¹ ∈ Subgroup.normalizer (H : Set G) := inv_mem hb
  have hlhs : (conjugateIntersection H g).map (MulAut.conj b).toMonoidHom =
      conjugateIntersection H (g * b⁻¹) := by
    have h := conjugateIntersection_mul_right_normalizer H hbinv g
    simpa only [inv_inv] using h.symm
  have hrhs : (conjugateIntersection H (x * b)).map (MulAut.conj b).toMonoidHom =
      conjugateIntersection H x := by
    rw [conjugateIntersection_mul_right_normalizer H hb x, Subgroup.map_map]
    ext y
    simp only [Subgroup.mem_map, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [mul_assoc] using hz
    · intro hy
      exact ⟨y, hy, by group⟩
  rw [hlhs, hrhs] at hlt'
  exact hx (g * b⁻¹) hlt'

private lemma exists_minimal_two_of_normalizer_mul_eq_top {G : Type*} [Group G] [Finite G]
    (H₀ H₁ : Subgroup G)
    (hfac : ∀ g : G, ∃ a ∈ Subgroup.normalizer (H₀ : Set G),
      ∃ b ∈ Subgroup.normalizer (H₁ : Set G), g = a * b) :
    ∃ x : G,
      (∀ g : G, ¬ conjugateIntersection H₀ g < conjugateIntersection H₀ x) ∧
      (∀ g : G, ¬ conjugateIntersection H₁ g < conjugateIntersection H₁ x) := by
  obtain ⟨x₀, hx₀⟩ := exists_minimal_conjugateIntersection_one H₀
  obtain ⟨x₁, hx₁⟩ := exists_minimal_conjugateIntersection_one H₁
  obtain ⟨a, ha, b, hb, hab⟩ := hfac (x₀⁻¹ * x₁)
  refine ⟨x₀ * a, minimal_conjugateIntersection_mul_right_normalizer H₀ ha hx₀, ?_⟩
  have heq : x₀ * a = x₁ * b⁻¹ := by
    have h1 : x₀ * (a * b) = x₁ := by
      rw [← hab]
      group
    calc x₀ * a = x₀ * (a * b) * b⁻¹ := by group
      _ = x₁ * b⁻¹ := by rw [h1]
  rw [heq]
  exact minimal_conjugateIntersection_mul_right_normalizer H₁ (inv_mem hb) hx₁

/-- Every finite `{p₀, p₁}`-group (`|G| = |P₀| * |P₁|`) satisfies normalizer factorization
`N_G(P₀) * N_G(P₁) = G`. -/
lemma normalizer_mul_eq_top_of_card_eq_mul_sylow {G : Type*} [Group G] [Finite G]
    {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (P₀ : Sylow p₀ G) (P₁ : Sylow p₁ G)
    (hcard : Nat.card G = Nat.card P₀.toSubgroup * Nat.card P₁.toSubgroup) :
    ∀ g : G, ∃ a ∈ Subgroup.normalizer (P₀.toSubgroup : Set G),
      ∃ b ∈ Subgroup.normalizer (P₁.toSubgroup : Set G), g = a * b := by
  have : Fact p₀.Prime := ⟨hp₀⟩
  have : Fact p₁.Prime := ⟨hp₁⟩
  have hinf : P₀.toSubgroup ⊓ P₁.toSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₀, hx₁⟩
    obtain ⟨k₀, hk₀⟩ := P₀.isPGroup' ⟨x, hx₀⟩
    obtain ⟨k₁, hk₁⟩ := P₁.isPGroup' ⟨x, hx₁⟩
    have hord₀ : orderOf x ∣ p₀ ^ k₀ := by
      apply orderOf_dvd_of_pow_eq_one
      exact congrArg Subtype.val hk₀
    have hord₁ : orderOf x ∣ p₁ ^ k₁ := by
      apply orderOf_dvd_of_pow_eq_one
      exact congrArg Subtype.val hk₁
    have hcop : (p₀ ^ k₀).Coprime (p₁ ^ k₁) :=
      ((Nat.coprime_primes hp₀ hp₁).mpr hne).pow k₀ k₁
    have hord1 : orderOf x ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hord₀ hord₁
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hord1)
  let f : P₀.toSubgroup × P₁.toSubgroup → G := fun ab => (ab.1 : G) * (ab.2 : G)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    dsimp only [f] at heq
    have hmem : a₂⁻¹ * a₁ ∈ P₀.toSubgroup ⊓ P₁.toSubgroup := by
      refine ⟨P₀.toSubgroup.mul_mem (P₀.toSubgroup.inv_mem ha₂) ha₁, ?_⟩
      have hrel : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
        calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
          _ = a₂⁻¹ * (a₂ * b₂) * b₁⁻¹ := by rw [heq]
          _ = b₂ * b₁⁻¹ := by group
      rw [hrel]
      exact P₁.toSubgroup.mul_mem hb₂ (P₁.toSubgroup.inv_mem hb₁)
    rw [hinf, Subgroup.mem_bot] at hmem
    have ha : a₁ = a₂ := by
      calc a₁ = a₂ * (a₂⁻¹ * a₁) := by group
        _ = a₂ * 1 := by rw [hmem]
        _ = a₂ := mul_one a₂
    have hb : b₁ = b₂ := by
      rw [ha] at heq
      exact mul_left_cancel heq
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (P₀.toSubgroup × P₁.toSubgroup) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (P₀.toSubgroup × P₁.toSubgroup) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hcard]
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
  intro g
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ := hf_surj g
  exact ⟨a, Subgroup.le_normalizer ha, b, Subgroup.le_normalizer hb, hab.symm⟩

/-! ### Part (d): Small-`n` Sylow-normalizer non-covering (`n ≤ 5`) for all finite groups -/

private lemma prime_add_one_le_index_normalizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) (hnn : ¬ P.toSubgroup.Normal) :
    p + 1 ≤ (Subgroup.normalizer (P.toSubgroup : Set G)).index := by
  have : Fact p.Prime := ⟨hp⟩
  set N := Subgroup.normalizer (P.toSubgroup : Set G)
  have hN_ne_top : N ≠ ⊤ := fun h => hnn (Subgroup.normalizer_eq_top_iff.mp h)
  have hidx_ne_one : N.index ≠ 1 := fun h => hN_ne_top (Subgroup.index_eq_one.mp h)
  have hmod : N.index ≡ 1 [MOD p] := by
    have h1 := card_sylow_modEq_one p G
    have h2 : Nat.card (Sylow p G) = N.index := P.card_eq_index_normalizer
    rwa [h2] at h1
  have hmod_eq : N.index % p = 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    rw [Nat.ModEq] at hmod
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
    exact hmod
  have hdiv : p * (N.index / p) + N.index % p = N.index := Nat.div_add_mod N.index p
  have hq_pos : 1 ≤ N.index / p := by
    apply Nat.pos_of_ne_zero
    intro hq0
    rw [hq0, mul_zero, zero_add, hmod_eq] at hdiv
    exact hidx_ne_one hdiv.symm
  have hpmul : p ≤ p * (N.index / p) := by
    simpa only [mul_one] using Nat.mul_le_mul_left p hq_pos
  linarith

private lemma fifth_prime_lower_bounds {n : ℕ} (e : Fin n ↪o ℕ) (hp : ∀ j, (e j).Prime) :
    ∀ j : Fin n,
      (j.val = 0 → 2 ≤ e j) ∧
      (j.val = 1 → 3 ≤ e j) ∧
      (j.val = 2 → 5 ≤ e j) ∧
      (j.val = 3 → 7 ≤ e j) ∧
      (j.val = 4 → 11 ≤ e j) := by
  have h0 : ∀ (h : 0 < n), 2 ≤ e ⟨0, h⟩ := fun h => (hp ⟨0, h⟩).two_le
  have h1 : ∀ (h : 1 < n), 3 ≤ e ⟨1, h⟩ := by
    intro h
    have hlt : e ⟨0, by omega⟩ < e ⟨1, h⟩ := e.strictMono (by simp)
    have := h0 (by omega)
    omega
  have h2 : ∀ (h : 2 < n), 5 ≤ e ⟨2, h⟩ := by
    intro h
    have hlt : e ⟨1, by omega⟩ < e ⟨2, h⟩ := e.strictMono (by simp)
    have hge := h1 (by omega)
    have hne4 : e ⟨2, h⟩ ≠ 4 := fun heq => absurd (heq ▸ hp ⟨2, h⟩) (by decide)
    omega
  have h3 : ∀ (h : 3 < n), 7 ≤ e ⟨3, h⟩ := by
    intro h
    have hlt : e ⟨2, by omega⟩ < e ⟨3, h⟩ := e.strictMono (by simp)
    have hge := h2 (by omega)
    have hne6 : e ⟨3, h⟩ ≠ 6 := fun heq => absurd (heq ▸ hp ⟨3, h⟩) (by decide)
    omega
  have h4 : ∀ (h : 4 < n), 11 ≤ e ⟨4, h⟩ := by
    intro h
    have hlt : e ⟨3, by omega⟩ < e ⟨4, h⟩ := e.strictMono (by simp)
    have hge := h3 (by omega)
    have hne8 : e ⟨4, h⟩ ≠ 8 := fun heq => absurd (heq ▸ hp ⟨4, h⟩) (by decide)
    have hne9 : e ⟨4, h⟩ ≠ 9 := fun heq => absurd (heq ▸ hp ⟨4, h⟩) (by decide)
    have hne10 : e ⟨4, h⟩ ≠ 10 := fun heq => absurd (heq ▸ hp ⟨4, h⟩) (by decide)
    omega
  intro j
  refine ⟨fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_, fun hj => ?_⟩
  · have : j = ⟨0, by omega⟩ := Fin.ext hj
    rw [this]; exact h0 (by omega)
  · have : j = ⟨1, by omega⟩ := Fin.ext hj
    rw [this]; exact h1 (by omega)
  · have : j = ⟨2, by omega⟩ := Fin.ext hj
    rw [this]; exact h2 (by omega)
  · have : j = ⟨3, by omega⟩ := Fin.ext hj
    rw [this]; exact h3 (by omega)
  · have : j = ⟨4, by omega⟩ := Fin.ext hj
    rw [this]; exact h4 (by omega)

private lemma sum_five_bounds_lt_one (n : ℕ) (hn : n ≤ 5) :
    ∑ j : Fin n,
      (if j.val = 0 then (1 : ℚ) / 3
       else if j.val = 1 then (1 : ℚ) / 4
       else if j.val = 2 then (1 : ℚ) / 6
       else if j.val = 3 then (1 : ℚ) / 8
       else (1 : ℚ) / 12) < 1 := by
  interval_cases n <;> simp [Fin.sum_univ_succ] <;> norm_num

private lemma sum_inv_prime_add_one_lt_one_of_le_five {n : ℕ} (hn : n ≤ 5)
    (p : Fin n → ℕ) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    ∑ i : Fin n, (1 : ℚ) / ((p i : ℚ) + 1) < 1 := by
  let s : Finset ℕ := Finset.univ.image p
  have hscard : s.card = n := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  let e : Fin n ↪o ℕ := s.orderEmbOfFin hscard
  have he_prime : ∀ j : Fin n, (e j).Prime := by
    intro j
    have hmem : e j ∈ s := Finset.orderEmbOfFin_mem s hscard j
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact hi ▸ hp i
  have hsum_eq : ∑ i : Fin n, (1 : ℚ) / ((p i : ℚ) + 1) =
      ∑ j : Fin n, (1 : ℚ) / ((e j : ℚ) + 1) := by
    have h1 : ∑ i : Fin n, (1 : ℚ) / ((p i : ℚ) + 1) =
        ∑ r ∈ s, (1 : ℚ) / ((r : ℚ) + 1) := by
      symm
      exact Finset.sum_image (fun a _ b _ hab => hp_inj hab)
    rw [h1]
    have h2 : ∑ r ∈ s, (1 : ℚ) / ((r : ℚ) + 1) =
        ∑ j : Fin n, (1 : ℚ) / ((e j : ℚ) + 1) := by
      have hrange : Finset.univ.image (fun j : Fin n => e j) = s := by
        ext r
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact Set.ext_iff.mp (Finset.range_orderEmbOfFin s hscard) r
      rw [← hrange]
      exact Finset.sum_image (fun a _ b _ hab => e.injective hab)
    exact h2
  rw [hsum_eq]
  have hb := fifth_prime_lower_bounds e he_prime
  have hbound : ∀ j : Fin n, (1 : ℚ) / ((e j : ℚ) + 1) ≤
      (if j.val = 0 then (1 : ℚ) / 3
       else if j.val = 1 then (1 : ℚ) / 4
       else if j.val = 2 then (1 : ℚ) / 6
       else if j.val = 3 then (1 : ℚ) / 8
       else (1 : ℚ) / 12) := by
    intro j
    have hjlt : j.val < 5 := by omega
    have hinv_le : ∀ (c : ℕ), 0 < c → c ≤ e j →
        (1 : ℚ) / ((e j : ℚ) + 1) ≤ (1 : ℚ) / ((c : ℚ) + 1) := by
      intro c _ hce
      have hce' : (c : ℚ) + 1 ≤ (e j : ℚ) + 1 := by exact_mod_cast Nat.add_le_add_right hce 1
      have hcpos : (0 : ℚ) < (c : ℚ) + 1 := by positivity
      exact one_div_le_one_div_of_le hcpos hce'
    rcases hb j with ⟨hb0, hb1, hb2, hb3, hb4⟩
    interval_cases h : j.val
    · exact (hinv_le 2 (by omega) (hb0 rfl)).trans (by norm_num)
    · exact (hinv_le 3 (by omega) (hb1 rfl)).trans (by norm_num)
    · exact (hinv_le 5 (by omega) (hb2 rfl)).trans (by norm_num)
    · exact (hinv_le 7 (by omega) (hb3 rfl)).trans (by norm_num)
    · exact (hinv_le 11 (by omega) (hb4 rfl)).trans (by norm_num)
  have hsum_le : ∑ j : Fin n, (1 : ℚ) / ((e j : ℚ) + 1) ≤
      ∑ j : Fin n,
        (if j.val = 0 then (1 : ℚ) / 3
         else if j.val = 1 then (1 : ℚ) / 4
         else if j.val = 2 then (1 : ℚ) / 6
         else if j.val = 3 then (1 : ℚ) / 8
         else (1 : ℚ) / 12) :=
    Finset.sum_le_sum (fun j _ => hbound j)
  exact lt_of_le_of_lt hsum_le (sum_five_bounds_lt_one n hn)

private lemma exists_not_mem_normalizer_of_le_five {G : Type*} [Group G] [Finite G]
    (n : ℕ) (hn : n ≤ 5) (p : Fin n → ℕ) (hp_inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (P : (i : Fin n) → Sylow (p i) G)
    (hnn : ∀ i, ¬ (P i).toSubgroup.Normal) :
    ∃ x : G, ∀ i : Fin n, x ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hGpos : (0 : ℚ) < (Nat.card G : ℚ) := by
    exact_mod_cast (Nat.card_pos (α := G))
  have hterm : ∀ i : Fin n,
      (Nat.card (Subgroup.normalizer ((P i).toSubgroup : Set G)) : ℚ) / (Nat.card G : ℚ) ≤
        (1 : ℚ) / ((p i : ℚ) + 1) := by
    intro i
    let N := Subgroup.normalizer ((P i).toSubgroup : Set G)
    have hlag : Nat.card N * N.index = Nat.card G := Subgroup.card_mul_index N
    have hidx : p i + 1 ≤ N.index := prime_add_one_le_index_normalizer (hp i) (P i) (hnn i)
    have hidx_pos : (0 : ℚ) < (N.index : ℚ) := by
      have hppos : 0 < p i + 1 := Nat.succ_pos (p i)
      exact_mod_cast (lt_of_lt_of_le hppos hidx)
    have hlagQ : (Nat.card N : ℚ) * (N.index : ℚ) = (Nat.card G : ℚ) := by
      exact_mod_cast hlag
    have hratio : (Nat.card N : ℚ) / (Nat.card G : ℚ) = 1 / (N.index : ℚ) := by
      rw [← hlagQ]
      field_simp
    rw [hratio]
    have hp1_pos : (0 : ℚ) < (p i : ℚ) + 1 := by positivity
    have hidxQ : (p i : ℚ) + 1 ≤ (N.index : ℚ) := by exact_mod_cast hidx
    exact one_div_le_one_div_of_le hp1_pos hidxQ
  have hsum_lt :
      ∑ i : Fin n,
        (Nat.card (Subgroup.normalizer ((P i).toSubgroup : Set G)) : ℚ) / (Nat.card G : ℚ) < 1 :=
    lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => hterm i))
      (sum_inv_prime_add_one_lt_one_of_le_five hn p hp_inj hp)
  have hcard_sum_lt :
      ∑ i : Fin n, Nat.card (Subgroup.normalizer ((P i).toSubgroup : Set G)) < Nat.card G := by
    have h1 : (∑ i : Fin n,
        (Nat.card (Subgroup.normalizer ((P i).toSubgroup : Set G)) : ℚ)) / (Nat.card G : ℚ) < 1 := by
      rwa [Finset.sum_div]
    have h2 : (∑ i : Fin n,
        (Nat.card (Subgroup.normalizer ((P i).toSubgroup : Set G)) : ℚ)) < (Nat.card G : ℚ) :=
      (div_lt_one hGpos).mp h1
    exact_mod_cast h2
  let U : Finset G :=
    Finset.univ.biUnion (fun i : Fin n =>
      Finset.univ.filter (fun g : G => g ∈ Subgroup.normalizer ((P i).toSubgroup : Set G)))
  have hU_lt : U.card < (Finset.univ : Finset G).card := by
    have hfilter_card : ∀ i : Fin n,
        (Finset.univ.filter (fun g : G => g ∈ Subgroup.normalizer ((P i).toSubgroup : Set G))).card =
          Nat.card (Subgroup.normalizer ((P i).toSubgroup : Set G)) := by
      intro i
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc U.card
        ≤ ∑ i : Fin n,
            (Finset.univ.filter (fun g : G =>
              g ∈ Subgroup.normalizer ((P i).toSubgroup : Set G))).card :=
          Finset.card_biUnion_le
      _ = ∑ i : Fin n, Nat.card (Subgroup.normalizer ((P i).toSubgroup : Set G)) := by
          simp_rw [hfilter_card]
      _ < Nat.card G := hcard_sum_lt
      _ = (Finset.univ : Finset G).card := by
          rw [Nat.card_eq_fintype_card, Finset.card_univ]
  have hsdiff : ((Finset.univ : Finset G) \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset G) ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨x, hx⟩ := hsdiff
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, fun i hmem => hx.2 ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmem⟩⟩

private lemma exists_minimal_of_le_five_ti {G : Type*} [Group G] [Finite G]
    (n : ℕ) (hn : n ≤ 5) (p : Fin n → ℕ) (hp_inj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (P : (i : Fin n) → Sylow (p i) G)
    (hnn : ∀ i, ¬ (P i).toSubgroup.Normal)
    (hti : ∀ i g, g ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) →
      conjugateIntersection (P i).toSubgroup g = ⊥) :
    ∃ x : G, ∀ (i : Fin n) (g : G),
      ¬ conjugateIntersection (P i).toSubgroup g < conjugateIntersection (P i).toSubgroup x := by
  obtain ⟨x, hx⟩ := exists_not_mem_normalizer_of_le_five n hn p hp_inj hp P hnn
  refine ⟨x, fun i g => ?_⟩
  rw [hti i x (hx i)]
  exact not_lt_bot

/-! ### Part (e): Hypotheses `H1`, `H2`, and the main reduction theorem -/

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G] (n : ℕ) (p : Fin n → ℕ),
    Function.Injective p → (∀ i, (p i).Prime) →
    ∀ P : (i : Fin n) → Sylow (p i) G,
      (∀ i, ¬ (P i).toSubgroup.Normal) →
      (∀ i g, g ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) →
        conjugateIntersection (P i).toSubgroup g = ⊥) →
      ∃ x : G, ∀ (i : Fin n) (g : G),
        ¬ conjugateIntersection (P i).toSubgroup g <
          conjugateIntersection (P i).toSubgroup x

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ) (p : Fin n → ℕ) (hn : 2 ≤ n),
    Function.Injective p → (∀ i, (p i).Prime) →
    ∀ P : (i : Fin n) → Sylow (p i) G,
      (∀ i, ¬ (P i).toSubgroup.Normal) →
      (n = 2 → ¬ ∀ g : G,
        ∃ a ∈ Subgroup.normalizer ((P ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩).toSubgroup : Set G),
        ∃ b ∈ Subgroup.normalizer ((P ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩).toSubgroup : Set G),
          g = a * b) →
      ¬ ((n ≤ 5 ∨ Group.IsSolvable G) ∧
        ∀ i g, g ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) →
          conjugateIntersection (P i).toSubgroup g = ⊥) →
      ∃ x : G, ∀ (i : Fin n) (g : G),
        ¬ conjugateIntersection (P i).toSubgroup g <
          conjugateIntersection (P i).toSubgroup x

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2505_21222.main := by
  intro h1 h2 G _ _ n p hp_inj hp P
  obtain ⟨G', _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
  apply exists_minimal_of_mulEquiv e n p hp P
  let P' : (i : Fin n) → Sylow (p i) G' := fun i =>
    have : Fact (p i).Prime := ⟨hp i⟩
    (P i).mapSurjective (f := e.toMonoidHom) e.surjective
  apply exists_minimal_of_filter_nonnormal n p hp_inj hp P'
  intro m q hq_inj hq Q hQ_nn
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨1, fun i => Fin.elim0 i⟩
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨x, hx⟩ := exists_minimal_conjugateIntersection_one (Q ⟨0, Nat.zero_lt_one⟩).toSubgroup
    refine ⟨x, fun i g => ?_⟩
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    rw [hi]
    exact hx g
  have hm2 : 2 ≤ m := by omega
  by_cases hfac : m = 2 ∧ ∀ g : G',
      ∃ a ∈ Subgroup.normalizer ((Q ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm2⟩).toSubgroup : Set G'),
      ∃ b ∈ Subgroup.normalizer ((Q ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩).toSubgroup : Set G'),
        g = a * b
  · obtain ⟨x, hx0, hx1⟩ := exists_minimal_two_of_normalizer_mul_eq_top
      (Q ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm2⟩).toSubgroup
      (Q ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩).toSubgroup hfac.2
    refine ⟨x, fun i g => ?_⟩
    have h01 : i.val = 0 ∨ i.val = 1 := by omega
    rcases h01 with h0 | h1'
    · have hi : i = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm2⟩ := Fin.ext h0
      rw [hi]
      exact hx0 g
    · have hi : i = ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩ := Fin.ext h1'
      rw [hi]
      exact hx1 g
  by_cases hti_case : (m ≤ 5 ∨ Group.IsSolvable G') ∧
      ∀ i g, g ∉ Subgroup.normalizer ((Q i).toSubgroup : Set G') →
        conjugateIntersection (Q i).toSubgroup g = ⊥
  · rcases hti_case with ⟨hm5 | hsolv, hti⟩
    · exact exists_minimal_of_le_five_ti m hm5 q hq_inj hq Q hQ_nn hti
    · have : Group.IsSolvable G' := hsolv
      exact h1 G' m q hq_inj hq Q hQ_nn hti
  · exact h2 G' m q hm2 hq_inj hq Q hQ_nn (fun hm => fun hf => hfac ⟨hm, hf⟩) hti_case

end OMA.R_arxiv_2505_21222_R1
