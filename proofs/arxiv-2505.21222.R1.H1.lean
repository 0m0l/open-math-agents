import OMAReductions.R_arxiv_2505_21222_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @dynamicwebpaige

/-!
# Proof of H1 for Lisi–Sabatini Conjecture A (`arxiv-2505.21222.R1.H1`)

We prove Lisi–Sabatini's Sylow Normalizer Non-Covering Theorem for all finite solvable
groups: for any finite solvable group `G`, any injective family of primes `p : Fin n → ℕ`,
and any family of non-normal Sylow subgroups `P i : Sylow (p i) G`, there exists an
element `x : G` lying outside `N_G(P i)` for every `i : Fin n`.

When every `P i` is a TI-subgroup (`g ∉ N_G(P i) → P i ∩ (P i)^g = ⊥`), this `x`
immediately gives `conjugateIntersection (P i).toSubgroup x = ⊥`, proving `H1`.

The proof proceeds by strong induction on `Nat.card G`:
1. Extract a minimal nontrivial normal abelian subgroup `K ◁ G`, which is an elementary
   abelian `q`-group for some prime `q` (`Nat.card K = q ^ m`).
2. Partition `Fin n` into `I = {i | N_i ⊔ K ≠ ⊤}` and `J = {j | N_j ⊔ K = ⊤}`.
3. By the Frattini argument on `G ⧸ K`, the Sylow images `Q i` (`i ∈ I`) are non-normal
   with normalizer `(N_i ⊔ K) / K`, so the induction hypothesis produces a coset `K x`
   disjoint from `N_i` for every `i ∈ I`.
4. For each `j ∈ J`, `|K x ∩ N_j| ≤ |K| / [G : N_j]`, where `[G : N_j] = q ^ a_j` with
   `q ^ a_j ≡ 1 [MOD p_j]`, hence `a_j ≥ d_q(p_j) := orderOf (q : ZMod (p_j))`.
5. Prove the sharp finite-sum inequality `∑_{r ∈ S} 1 / q ^ d_q(r) < 1` for every prime
   `q` and every finite set `S` of primes distinct from `q` (cases `q = 2`, `q = 3`, and
   `q ≥ 5` via finite telescoping sums over `ℚ`), yielding an element `k * x ∈ K x`
   avoiding all `N_j` (`j ∈ J`) and all `N_i` (`i ∈ I`).
-/

namespace OMA.Proof_arxiv_2505_21222_R1_H1

open OMA.S_arxiv_2505_21222
open scoped commutatorElement Pointwise

/-! ### Section 1: Minimal normal elementary abelian `q`-subgroup -/

private lemma exists_nontrivial_normal_abelian_of_isSolvable {G : Type*} [Group G]
    [hS : Group.IsSolvable G] [Nontrivial G] :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
  classical
  have hex : ∃ k : ℕ, derivedSeries G k = ⊥ := hS.solvable
  let k := Nat.find hex
  have hk : derivedSeries G k = ⊥ := Nat.find_spec hex
  have hk_ne_zero : k ≠ 0 := by
    intro h0
    have htop : (⊤ : Subgroup G) = ⊥ := by
      simp [h0] at hk
    obtain ⟨a, b, hab⟩ := exists_pair_ne G
    have ha : a = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top a)
    have hb : b = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top b)
    exact hab (ha.trans hb.symm)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
  refine ⟨derivedSeries G r, derivedSeries_normal G r, ?_, ?_⟩
  · exact Nat.find_min hex (by omega : r < k)
  · intro x hx y hy
    have hcomm_bot : ⁅derivedSeries G r, derivedSeries G r⁆ = ⊥ := by
      simpa [hr, derivedSeries_succ] using hk
    have hmem : ⁅x, y⁆ ∈ (⊥ : Subgroup G) :=
      hcomm_bot ▸ Subgroup.commutator_mem_commutator hx hy
    rw [Subgroup.mem_bot, commutatorElement_def] at hmem
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hmem]
      _ = y * x := one_mul _

private lemma exists_normal_pGroup_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (K : Subgroup G) (q : ℕ), K.Normal ∧ K ≠ ⊥ ∧ q.Prime ∧ IsPGroup q K := by
  classical
  obtain ⟨A, hA_norm, hA_ne, hA_comm⟩ := exists_nontrivial_normal_abelian_of_isSolvable (G := G)
  have hex : ∃ m : ℕ, ∃ H : Subgroup G, H ≤ A ∧ H.Normal ∧ H ≠ ⊥ ∧ Nat.card H = m :=
    ⟨Nat.card A, A, le_rfl, hA_norm, hA_ne, rfl⟩
  let m := Nat.find hex
  obtain ⟨K, hKA, hK_norm, hK_ne, hK_card⟩ := Nat.find_spec hex
  have hK_nontriv : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne
  have hK_card_gt : 1 < Nat.card K := Finite.one_lt_card
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card K ≠ 1)
  have hK_comm : ∀ x ∈ K, ∀ y ∈ K, x * y = y * x :=
    fun x hx y hy => hA_comm x (hKA hx) y (hKA hy)
  let L : Subgroup G :=
    { carrier := {x : G | x ∈ K ∧ x ^ q = 1}
      one_mem' := ⟨K.one_mem, one_pow q⟩
      mul_mem' := by
        intro x y ⟨hxK, hxq⟩ ⟨hyK, hyq⟩
        refine ⟨K.mul_mem hxK hyK, ?_⟩
        have hcomm : Commute x y := hK_comm x hxK y hyK
        rw [hcomm.mul_pow, hxq, hyq, mul_one]
      inv_mem' := by
        intro x ⟨hxK, hxq⟩
        refine ⟨K.inv_mem hxK, ?_⟩
        rw [inv_pow, hxq, inv_one] }
  have hLK : L ≤ K := fun _ hx => hx.1
  have hL_norm : L.Normal := by
    constructor
    intro x ⟨hxK, hxq⟩ g
    refine ⟨hK_norm.conj_mem x hxK g, ?_⟩
    rw [conj_pow, hxq, mul_one, mul_inv_cancel]
  have hL_ne : L ≠ ⊥ := by
    have : Fact q.Prime := ⟨hq_prime⟩
    obtain ⟨k, hk_ord⟩ := exists_prime_orderOf_dvd_card' (G := K) q hq_dvd
    intro hbot
    have hk_pow : (k : G) ^ q = 1 := by
      have h1 : k ^ q = 1 := hk_ord ▸ pow_orderOf_eq_one k
      exact congrArg Subtype.val h1
    have hk_mem : (k : G) ∈ L := ⟨k.2, hk_pow⟩
    rw [hbot, Subgroup.mem_bot] at hk_mem
    have hk1 : k = 1 := Subtype.ext hk_mem
    rw [hk1, orderOf_one] at hk_ord
    exact hq_prime.ne_one hk_ord.symm
  have hL_eq_K : L = K := by
    have hle_card : m ≤ Nat.card L := Nat.find_min' hex ⟨L, hLK.trans hKA, hL_norm, hL_ne, rfl⟩
    have hcard_le : Nat.card L ≤ Nat.card K := by
      change Nat.card (L : Set G) ≤ Nat.card (K : Set G)
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard hLK (Set.toFinite _)
    have hcard_eq : Nat.card L = Nat.card K := le_antisymm hcard_le (hK_card ▸ hle_card)
    have hset_eq : (L : Set G) = (K : Set G) := by
      apply Set.eq_of_subset_of_ncard_le hLK _ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact hcard_eq.ge
    exact SetLike.coe_injective hset_eq
  refine ⟨K, q, hK_norm, hK_ne, hq_prime, ?_⟩
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one]
  have hxL : (x : G) ∈ L := hL_eq_K.symm ▸ x.2
  exact Subtype.ext hxL.2

/-! ### Section 2: Frattini argument on `G ⧸ K` and coset-index bounds -/

private lemma mem_smul_sylow_iff {G : Type*} [Group G] {p : ℕ} (g : G) (P : Sylow p G) (y : G) :
    y ∈ (g • P).toSubgroup ↔ g⁻¹ * y * g ∈ P.toSubgroup := by
  have h : y ∈ ((g • P : Sylow p G) : Set G) ↔ y ∈ MulAut.conj g • (P : Set G) := by
    rw [Sylow.coe_smul]
  change y ∈ ((g • P : Sylow p G) : Set G) ↔ _
  rw [h, Set.mem_smul_set]
  constructor
  · rintro ⟨x, hx, hxy⟩
    change g * x * g⁻¹ = y at hxy
    have : g⁻¹ * y * g = x := by rw [← hxy]; group
    rwa [this]
  · intro hy
    exact ⟨g⁻¹ * y * g, hy, by change g * (g⁻¹ * y * g) * g⁻¹ = y; group⟩

private lemma mem_normalizer_mapSurjective_quotient_iff {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] {p : ℕ} [Fact p.Prime] (P : Sylow p G) (g : G) :
    QuotientGroup.mk' K g ∈
        Subgroup.normalizer
          ((P.mapSurjective (QuotientGroup.mk'_surjective K)).toSubgroup : Set (G ⧸ K)) ↔
      g ∈ Subgroup.normalizer (P.toSubgroup : Set G) ⊔ K := by
  let π := QuotientGroup.mk' K
  let Q := P.mapSurjective (QuotientGroup.mk'_surjective K)
  have hQ_eq : Q.toSubgroup = P.toSubgroup.map π := rfl
  constructor
  · intro hg
    let H : Subgroup G := P.toSubgroup ⊔ K
    have hcomap : Q.toSubgroup.comap π = H := by
      rw [hQ_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    have hconj_le : (g • P).toSubgroup ≤ H := by
      intro y hy
      have hxP : g⁻¹ * y * g ∈ P.toSubgroup := (mem_smul_sylow_iff g P y).mp hy
      rw [← hcomap, Subgroup.mem_comap]
      have hπx : π (g⁻¹ * y * g) ∈ Q.toSubgroup := hQ_eq ▸ Subgroup.mem_map_of_mem π hxP
      have hπy : π g * π (g⁻¹ * y * g) * (π g)⁻¹ = π y := by
        simp only [← map_inv, ← map_mul]
        congr 1
        group
      rw [← hπy]
      exact (hg (π (g⁻¹ * y * g))).mp hπx
    let P₁ : Sylow p H := P.subtype le_sup_left
    let P₂ : Sylow p H := (g • P).subtype hconj_le
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H P₁ P₂
    have h_conj_le : ((h : G) • P).toSubgroup ≤ H := by
      intro y hy
      have hxP : (h : G)⁻¹ * y * (h : G) ∈ P.toSubgroup := (mem_smul_sylow_iff (h : G) P y).mp hy
      have hy_eq : y = (h : G) * ((h : G)⁻¹ * y * (h : G)) * (h : G)⁻¹ := by group
      rw [hy_eq]
      exact H.mul_mem (H.mul_mem h.2 (Subgroup.mem_sup_left hxP)) (H.inv_mem h.2)
    have hh_eq : ((h : G) • P).subtype h_conj_le = P₂ := by
      rw [← hh]
      apply Sylow.ext
      ext u
      change (u : G) ∈ ((h : G) • P).toSubgroup ↔ u ∈ (h • P₁).toSubgroup
      rw [mem_smul_sylow_iff, mem_smul_sylow_iff]
      rfl
    have hsmul_eq : (h : G) • P = g • P := Sylow.subtype_injective hh_eq
    have hnorm : (h : G)⁻¹ * g ∈ Subgroup.normalizer (P.toSubgroup : Set G) := by
      change (h : G)⁻¹ * g ∈ Subgroup.normalizer (P : Set G)
      rw [← Sylow.smul_eq_iff_mem_normalizer, mul_smul, ← hsmul_eq, inv_smul_smul]
    have hH_le : H ≤ Subgroup.normalizer (P.toSubgroup : Set G) ⊔ K :=
      sup_le_sup_right Subgroup.le_normalizer K
    have hprod : (h : G) * ((h : G)⁻¹ * g) ∈ Subgroup.normalizer (P.toSubgroup : Set G) ⊔ K :=
      Subgroup.mul_mem _ (hH_le h.2) (Subgroup.mem_sup_left hnorm)
    simpa [mul_inv_cancel_left] using hprod
  · intro hg
    have hmem_comap : g ∈
        (Subgroup.normalizer (Q.toSubgroup : Set (G ⧸ K))).comap π := by
      have hle : Subgroup.normalizer (P.toSubgroup : Set G) ⊔ K ≤
          (Subgroup.normalizer (Q.toSubgroup : Set (G ⧸ K))).comap π := by
        refine sup_le ?_ ?_
        · intro a ha
          change ∀ y : G ⧸ K, y ∈ Q.toSubgroup ↔ π a * y * (π a)⁻¹ ∈ Q.toSubgroup
          intro y
          obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
          rw [hQ_eq]
          simp only [Subgroup.mem_map]
          constructor
          · rintro ⟨u, huP, hux⟩
            refine ⟨a * u * a⁻¹, (ha u).mp huP, ?_⟩
            rw [map_mul, map_mul, map_inv, hux]
          · rintro ⟨u, huP, hux⟩
            have hcancel : a * (a⁻¹ * u * a) * a⁻¹ = u := by group
            have hu_conj : a⁻¹ * u * a ∈ P.toSubgroup := (ha (a⁻¹ * u * a)).mpr (hcancel.symm ▸ huP)
            refine ⟨a⁻¹ * u * a, hu_conj, ?_⟩
            have h1 : π (a⁻¹ * u * a) = (π a)⁻¹ * π u * π a := by simp [map_mul, map_inv]
            rw [h1, hux]
            group
        · intro k hk
          change ∀ y : G ⧸ K, y ∈ Q.toSubgroup ↔ π k * y * (π k)⁻¹ ∈ Q.toSubgroup
          have hk1 : π k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
          simp [hk1]
      exact hle hg
    exact hmem_comap

private lemma relIndex_eq_index_of_sup_eq_top {G : Type*} [Group G] [Finite G]
    (N K : Subgroup G) [K.Normal] (hsup : N ⊔ K = ⊤) :
    N.relIndex K = N.index := by
  have h1 : K.relIndex N = K.index := by
    rw [← Subgroup.relIndex_sup_right N K, hsup, Subgroup.relIndex_top_right]
  have h2 : Nat.card (K.subgroupOf N) * K.relIndex N = Nat.card N :=
    Subgroup.card_mul_index (K.subgroupOf N)
  have h3 : Nat.card (N.subgroupOf K) * N.relIndex K = Nat.card K :=
    Subgroup.card_mul_index (N.subgroupOf K)
  have h4 : Nat.card (K.subgroupOf N) = Nat.card (N.subgroupOf K) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have h5 : Nat.card K * K.index = Nat.card G := Subgroup.card_mul_index K
  have h6 : Nat.card N * N.index = Nat.card G := Subgroup.card_mul_index N
  have hmul : Nat.card N * N.relIndex K = Nat.card N * N.index := by
    calc Nat.card N * N.relIndex K
        = (Nat.card (K.subgroupOf N) * K.index) * N.relIndex K := by rw [← h1, h2]
      _ = (Nat.card (N.subgroupOf K) * N.relIndex K) * K.index := by rw [h4]; ring
      _ = Nat.card K * K.index := by rw [h3]
      _ = Nat.card G := h5
      _ = Nat.card N * N.index := h6.symm
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul

private lemma card_coset_inter_le_card_subgroupOf {G : Type*} [Group G]
    (K N : Subgroup G) (x : G) [Fintype K] [DecidablePred (fun k : K => (k : G) * x ∈ N)] :
    (Finset.univ.filter (fun k : K => (k : G) * x ∈ N)).card ≤ Nat.card (N.subgroupOf K) := by
  classical
  set S : Finset K := Finset.univ.filter (fun k : K => (k : G) * x ∈ N)
  rcases S.eq_empty_or_nonempty with hemp | ⟨k₀, hk₀⟩
  · rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hk₀' : (k₀ : G) * x ∈ N := (Finset.mem_filter.mp hk₀).2
    let f : S → N.subgroupOf K := fun k =>
      ⟨k.1 * k₀⁻¹, by
        have hk' : (k.1 : G) * x ∈ N := (Finset.mem_filter.mp k.2).2
        have hmem : ((k.1 : G) * x) * ((k₀ : G) * x)⁻¹ ∈ N := N.mul_mem hk' (N.inv_mem hk₀')
        have heq : ((k.1 : G) * x) * ((k₀ : G) * x)⁻¹ = (k.1 : G) * (k₀ : G)⁻¹ := by group
        simpa [Subgroup.mem_subgroupOf, heq] using hmem⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      have hval : a.1 * k₀⁻¹ = b.1 * k₀⁻¹ := congrArg Subtype.val hab
      exact Subtype.ext (mul_right_cancel hval)
    have : Fintype (N.subgroupOf K) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
    exact Fintype.card_le_of_injective f hf_inj

/-! ### Section 3: Exact prime-order sum inequality `∑ r ∈ S, 1 / q ^ d_q(r) < 1` -/

private lemma orderOf_zmod_props {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : r ≠ q) :
    1 ≤ orderOf (q : ZMod r) ∧
      r ∣ q ^ orderOf (q : ZMod r) - 1 ∧
      orderOf (q : ZMod r) ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hq_ne_zero : (q : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : r ∣ q := (ZMod.natCast_eq_zero_iff q r).mp h0
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdvd)
  have hdvd_sub : orderOf (q : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hq_ne_zero
  have hr_sub_pos : 0 < r - 1 := by
    have := hr.two_le
    omega
  have hord_pos : 1 ≤ orderOf (q : ZMod r) :=
    Nat.pos_of_dvd_of_pos hdvd_sub hr_sub_pos
  have hpow_one : ((q ^ orderOf (q : ZMod r) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
    simp [Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one]
  have hmodeq : q ^ orderOf (q : ZMod r) ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hpow_one
  have hpow_ge : 1 ≤ q ^ orderOf (q : ZMod r) := Nat.one_le_pow _ _ hq.pos
  have hdvd_pow : r ∣ q ^ orderOf (q : ZMod r) - 1 := by
    have hsub := Nat.ModEq.dvd hmodeq.symm
    have hcast : ((q ^ orderOf (q : ZMod r) - 1 : ℕ) : ℤ) =
        (q ^ orderOf (q : ZMod r) : ℤ) - 1 := Nat.cast_sub hpow_ge
    exact Int.ofNat_dvd.mp (hcast ▸ hsub)
  exact ⟨hord_pos, hdvd_pow, hdvd_sub⟩

private lemma pow_card_le_of_prime_dvd {S : Finset ℕ} {B M : ℕ} (hM : 0 < M)
    (hS : ∀ r ∈ S, r.Prime ∧ B ≤ r ∧ r ∣ M) :
    B ^ S.card ≤ M := by
  have hprod_dvd : (∏ r ∈ S, r) ∣ M := by
    have hpair : (S : Set ℕ).Pairwise (Function.onFun IsCoprime (fun x : ℕ => (x : ℤ))) := by
      intro a ha b hb hab
      have hcop : Nat.Coprime a b :=
        (Nat.coprime_primes (hS a ha).1 (hS b hb).1).mpr hab
      exact Nat.isCoprime_iff_coprime.mpr hcop
    have hdvd_int : (∏ r ∈ S, (r : ℤ)) ∣ (M : ℤ) :=
      Finset.prod_dvd_of_coprime hpair (fun r hr => Int.ofNat_dvd.mpr (hS r hr).2.2)
    have hcast : ((∏ r ∈ S, r : ℕ) : ℤ) = ∏ r ∈ S, (r : ℤ) := Nat.cast_prod _ _
    exact Int.ofNat_dvd.mp (hcast ▸ hdvd_int)
  have hprod_le : ∏ r ∈ S, r ≤ M := Nat.le_of_dvd hM hprod_dvd
  have hpow_le : B ^ S.card ≤ ∏ r ∈ S, r := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun r hr => (hS r hr).2.1)
  exact hpow_le.trans hprod_le

private lemma sum_Icc_div_two_pow_eq (D : ℕ) (hD : 5 ≤ D) :
    ∑ d ∈ Finset.Icc 6 D, (d : ℚ) / (2 : ℚ) ^ d =
      7 / 32 - ((D : ℚ) + 2) / (2 : ℚ) ^ D := by
  induction D, hD using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 6 (k + 1) = insert (k + 1) (Finset.Icc 6 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 6 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    push_cast
    rw [pow_succ]
    have hpos : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
    ring

private lemma sum_Icc_sub_one_div_three_pow_eq (D : ℕ) (hD : 2 ≤ D) :
    ∑ d ∈ Finset.Icc 3 D, ((d - 1 : ℕ) : ℚ) / (3 : ℚ) ^ d =
      5 / 36 - (2 * (D : ℚ) + 1) / (4 * (3 : ℚ) ^ D) := by
  induction D, hD using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ k hk ih =>
    have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 3 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ]
    have hpos : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
    ring

private lemma sum_Icc_one_div_two_pow_eq (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Finset.Icc 2 D, (1 : ℚ) / (2 : ℚ) ^ d =
      1 / 2 - 1 / (2 : ℚ) ^ D := by
  induction D, hD using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    rw [pow_succ]
    have hpos : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
    ring

private lemma three_mul_le_two_pow (k : ℕ) (hk : 4 ≤ k) : 3 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    omega

private lemma sq_le_three_pow (k : ℕ) : k ^ 2 ≤ 3 ^ k := by
  match k with
  | 0 => norm_num
  | 1 => norm_num
  | 2 => norm_num
  | m + 3 =>
    have ih := sq_le_three_pow (m + 2)
    have hstep : (m + 3) ^ 2 ≤ 3 * (m + 2) ^ 2 := by
      calc (m + 3) ^ 2 = m * m + 6 * m + 9 := by ring
        _ ≤ 3 * (m * m) + 12 * m + 12 := by omega
        _ = 3 * (m + 2) ^ 2 := by ring
    have hpow : 3 * 3 ^ (m + 2) = 3 ^ (m + 3) := (pow_succ' 3 (m + 2)).symm
    linarith

private lemma sum_inv_pow_orderOf_lt_one_two (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2) :
    ∑ r ∈ S, (1 : ℚ) / (2 : ℚ) ^ orderOf ((2 : ℕ) : ZMod r) < 1 := by
  classical
  let D : ℕ := max 6 (S.sup (fun r => orderOf ((2 : ℕ) : ZMod r)))
  have hD6 : 6 ≤ D := le_max_left _ _
  have hmaps : ∀ r ∈ S, orderOf ((2 : ℕ) : ZMod r) ∈ Finset.Icc 1 D := by
    intro r hr
    rw [Finset.mem_Icc]
    refine ⟨(orderOf_zmod_props Nat.prime_two (hS r hr).1 (hS r hr).2).1, ?_⟩
    exact (Finset.le_sup (f := fun x => orderOf ((2 : ℕ) : ZMod x)) hr).trans (le_max_right _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ d ∈ Finset.Icc 1 D,
      ∑ r ∈ S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = d),
        (1 : ℚ) / (2 : ℚ) ^ orderOf ((2 : ℕ) : ZMod r) =
      ((S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = d)).card : ℚ) / (2 : ℚ) ^ d := by
    intro d _
    calc ∑ r ∈ S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = d),
            (1 : ℚ) / (2 : ℚ) ^ orderOf ((2 : ℕ) : ZMod r)
        = ∑ _r ∈ S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = d),
            (1 : ℚ) / (2 : ℚ) ^ d := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [(Finset.mem_filter.mp hr).2]
      _ = ((S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = d)).card : ℚ) *
            ((1 : ℚ) / (2 : ℚ) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hfiber]
  let k : ℕ → ℕ := fun d => (S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = d)).card
  change ∑ d ∈ Finset.Icc 1 D, (k d : ℚ) / (2 : ℚ) ^ d < 1
  have hsplit : Finset.Icc 1 D = Finset.Icc 1 5 ∪ Finset.Icc 6 D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 D) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hk1 : k 1 = 0 := by
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro r hr hord
    have hdvd := (orderOf_zmod_props Nat.prime_two (hS r hr).1 (hS r hr).2).2.1
    rw [hord] at hdvd
    exact (hS r hr).1.not_dvd_one hdvd
  have hk2 : k 2 ≤ 1 := by
    have hsub : S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = 2) ⊆ {3} := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
      have hdvd := (orderOf_zmod_props Nat.prime_two (hS r hrS).1 (hS r hrS).2).2.1
      rw [hord] at hdvd
      have hr3 : r = 3 := (Nat.prime_dvd_prime_iff_eq (hS r hrS).1 (by decide)).mp hdvd
      simp [hr3]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hk3 : k 3 ≤ 1 := by
    have hsub : S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = 3) ⊆ {7} := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
      have hdvd := (orderOf_zmod_props Nat.prime_two (hS r hrS).1 (hS r hrS).2).2.1
      rw [hord] at hdvd
      have hr7 : r = 7 := (Nat.prime_dvd_prime_iff_eq (hS r hrS).1 (by decide)).mp hdvd
      simp [hr7]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hk4 : k 4 ≤ 1 := by
    have hsub : S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = 4) ⊆ {5} := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
      have hdvd := (orderOf_zmod_props Nat.prime_two (hS r hrS).1 (hS r hrS).2).2.1
      rw [hord] at hdvd
      have hdvd15 : r ∣ 3 * 5 := by simpa using hdvd
      rcases (hS r hrS).1.dvd_mul.mp hdvd15 with hr3 | hr5
      · have heq3 : r = 3 := (Nat.prime_dvd_prime_iff_eq (hS r hrS).1 (by decide)).mp hr3
        subst heq3
        have hpow2 : (((2 : ℕ) : ZMod 3) ^ 2) = 1 := by decide
        have hdvd2 : orderOf ((2 : ℕ) : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one hpow2
        rw [hord] at hdvd2
        have := Nat.le_of_dvd (by omega) hdvd2
        omega
      · have heq5 : r = 5 := (Nat.prime_dvd_prime_iff_eq (hS r hrS).1 (by decide)).mp hr5
        simp [heq5]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hk5 : k 5 ≤ 1 := by
    have hsub : S.filter (fun r => orderOf ((2 : ℕ) : ZMod r) = 5) ⊆ {31} := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
      have hdvd := (orderOf_zmod_props Nat.prime_two (hS r hrS).1 (hS r hrS).2).2.1
      rw [hord] at hdvd
      have hr31 : r = 31 := (Nat.prime_dvd_prime_iff_eq (hS r hrS).1 (by decide)).mp hdvd
      simp [hr31]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hhead : ∑ d ∈ Finset.Icc 1 5, (k d : ℚ) / (2 : ℚ) ^ d ≤ 15 / 32 := by
    have hIcc15 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [hIcc15]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    have hq1 : (k 1 : ℚ) = 0 := by exact_mod_cast hk1
    have hq2 : (k 2 : ℚ) ≤ 1 := by exact_mod_cast hk2
    have hq3 : (k 3 : ℚ) ≤ 1 := by exact_mod_cast hk3
    have hq4 : (k 4 : ℚ) ≤ 1 := by exact_mod_cast hk4
    have hq5 : (k 5 : ℚ) ≤ 1 := by exact_mod_cast hk5
    linarith
  have hkd_ge6 : ∀ d ∈ Finset.Icc 6 D, (k d : ℚ) / (2 : ℚ) ^ d ≤ (1 / 2) * ((d : ℚ) / (2 : ℚ) ^ d) := by
    intro d hd
    have hd6 : 6 ≤ d := (Finset.mem_Icc.mp hd).1
    have hpow_lt : 7 ^ k d < 2 ^ d := by
      have hM : 0 < 2 ^ d - 1 := by
        have h2d : 2 ≤ 2 ^ d := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hle : 7 ^ k d ≤ 2 ^ d - 1 := by
        apply pow_card_le_of_prime_dvd hM
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
        have hprops := orderOf_zmod_props Nat.prime_two (hS r hrS).1 (hS r hrS).2
        have hr_sub_pos : 0 < r - 1 := by have := (hS r hrS).1.two_le; omega
        have hd_le : d ≤ r - 1 := hord ▸ Nat.le_of_dvd hr_sub_pos hprops.2.2
        exact ⟨(hS r hrS).1, by omega, hord ▸ hprops.2.1⟩
      omega
    have h2k_lt : 2 * k d < d := by
      have h4le : 2 ^ (2 * k d) < 2 ^ d := by
        calc 2 ^ (2 * k d) = (2 ^ 2) ^ k d := by rw [pow_mul]
          _ = 4 ^ k d := by norm_num
          _ ≤ 7 ^ k d := Nat.pow_le_pow_left (by omega) (k d)
          _ < 2 ^ d := hpow_lt
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h4le
    have hkdQ : (k d : ℚ) ≤ (1 / 2) * (d : ℚ) := by
      have : (2 * k d : ℚ) ≤ (d : ℚ) := by exact_mod_cast (le_of_lt h2k_lt)
      linarith
    have hpos : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
    calc (k d : ℚ) / (2 : ℚ) ^ d
        ≤ ((1 / 2) * (d : ℚ)) / (2 : ℚ) ^ d := div_le_div_of_nonneg_right hkdQ hpos.le
      _ = (1 / 2) * ((d : ℚ) / (2 : ℚ) ^ d) := by ring
  have htail : ∑ d ∈ Finset.Icc 6 D, (k d : ℚ) / (2 : ℚ) ^ d ≤ 7 / 64 := by
    calc ∑ d ∈ Finset.Icc 6 D, (k d : ℚ) / (2 : ℚ) ^ d
        ≤ ∑ d ∈ Finset.Icc 6 D, (1 / 2 : ℚ) * ((d : ℚ) / (2 : ℚ) ^ d) :=
          Finset.sum_le_sum hkd_ge6
      _ = (1 / 2 : ℚ) * ∑ d ∈ Finset.Icc 6 D, (d : ℚ) / (2 : ℚ) ^ d := by
          rw [Finset.mul_sum]
      _ = (1 / 2 : ℚ) * (7 / 32 - ((D : ℚ) + 2) / (2 : ℚ) ^ D) := by
          rw [sum_Icc_div_two_pow_eq D (by omega)]
      _ ≤ (1 / 2 : ℚ) * (7 / 32) := by
          have hnn : (0 : ℚ) ≤ ((D : ℚ) + 2) / (2 : ℚ) ^ D := by positivity
          linarith
      _ = 7 / 64 := by norm_num
  linarith

private lemma sum_inv_pow_orderOf_lt_one_three (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 3) :
    ∑ r ∈ S, (1 : ℚ) / (3 : ℚ) ^ orderOf ((3 : ℕ) : ZMod r) < 1 := by
  classical
  let D : ℕ := max 3 (S.sup (fun r => orderOf ((3 : ℕ) : ZMod r)))
  have hmaps : ∀ r ∈ S, orderOf ((3 : ℕ) : ZMod r) ∈ Finset.Icc 1 D := by
    intro r hr
    rw [Finset.mem_Icc]
    refine ⟨(orderOf_zmod_props Nat.prime_three (hS r hr).1 (hS r hr).2).1, ?_⟩
    exact (Finset.le_sup (f := fun x => orderOf ((3 : ℕ) : ZMod x)) hr).trans (le_max_right _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ d ∈ Finset.Icc 1 D,
      ∑ r ∈ S.filter (fun r => orderOf ((3 : ℕ) : ZMod r) = d),
        (1 : ℚ) / (3 : ℚ) ^ orderOf ((3 : ℕ) : ZMod r) =
      ((S.filter (fun r => orderOf ((3 : ℕ) : ZMod r) = d)).card : ℚ) / (3 : ℚ) ^ d := by
    intro d _
    calc ∑ r ∈ S.filter (fun r => orderOf ((3 : ℕ) : ZMod r) = d),
            (1 : ℚ) / (3 : ℚ) ^ orderOf ((3 : ℕ) : ZMod r)
        = ∑ _r ∈ S.filter (fun r => orderOf ((3 : ℕ) : ZMod r) = d),
            (1 : ℚ) / (3 : ℚ) ^ d := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [(Finset.mem_filter.mp hr).2]
      _ = ((S.filter (fun r => orderOf ((3 : ℕ) : ZMod r) = d)).card : ℚ) *
            ((1 : ℚ) / (3 : ℚ) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hfiber]
  let k : ℕ → ℕ := fun d => (S.filter (fun r => orderOf ((3 : ℕ) : ZMod r) = d)).card
  change ∑ d ∈ Finset.Icc 1 D, (k d : ℚ) / (3 : ℚ) ^ d < 1
  have hD3 : 3 ≤ D := le_max_left _ _
  have hsplit : Finset.Icc 1 D = Finset.Icc 1 2 ∪ Finset.Icc 3 D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 2) (Finset.Icc 3 D) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hk1 : k 1 ≤ 1 := by
    have hsub : S.filter (fun r => orderOf ((3 : ℕ) : ZMod r) = 1) ⊆ {2} := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
      have hdvd := (orderOf_zmod_props Nat.prime_three (hS r hrS).1 (hS r hrS).2).2.1
      rw [hord] at hdvd
      have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq (hS r hrS).1 Nat.prime_two).mp hdvd
      simp [hr2]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hk2 : k 2 = 0 := by
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro r hrS hord
    have hdvd := (orderOf_zmod_props Nat.prime_three (hS r hrS).1 (hS r hrS).2).2.1
    rw [hord] at hdvd
    have hdvd8 : r ∣ 2 ^ 3 := by simpa using hdvd
    have hr2 : r = 2 :=
      (Nat.prime_dvd_prime_iff_eq (hS r hrS).1 Nat.prime_two).mp ((hS r hrS).1.dvd_of_dvd_pow hdvd8)
    subst hr2
    have hpow1 : (((3 : ℕ) : ZMod 2) ^ 1) = 1 := by decide
    have hdvd1 : orderOf ((3 : ℕ) : ZMod 2) ∣ 1 := orderOf_dvd_of_pow_eq_one hpow1
    rw [hord] at hdvd1
    have := Nat.le_of_dvd Nat.one_pos hdvd1
    omega
  have hhead : ∑ d ∈ Finset.Icc 1 2, (k d : ℚ) / (3 : ℚ) ^ d ≤ 1 / 3 := by
    have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc12]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true]
    have hq1 : (k 1 : ℚ) ≤ 1 := by exact_mod_cast hk1
    have hq2 : (k 2 : ℚ) = 0 := by exact_mod_cast hk2
    linarith
  have hkd_ge3 : ∀ d ∈ Finset.Icc 3 D,
      (k d : ℚ) / (3 : ℚ) ^ d ≤ ((d - 1 : ℕ) : ℚ) / (3 : ℚ) ^ d := by
    intro d hd
    have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hd).1
    have hpow_lt : 3 ^ k d < 3 ^ d := by
      have hM : 0 < 3 ^ d - 1 := by
        have h3d : 3 ≤ 3 ^ d := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hle : 3 ^ k d ≤ 3 ^ d - 1 := by
        apply pow_card_le_of_prime_dvd hM
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
        have hprops := orderOf_zmod_props Nat.prime_three (hS r hrS).1 (hS r hrS).2
        have hr_ne2 : r ≠ 2 := by
          intro hr2
          subst hr2
          have hpow1 : (((3 : ℕ) : ZMod 2) ^ 1) = 1 := by decide
          have hdvd1 : orderOf ((3 : ℕ) : ZMod 2) ∣ 1 := orderOf_dvd_of_pow_eq_one hpow1
          rw [hord] at hdvd1
          have := Nat.le_of_dvd Nat.one_pos hdvd1
          omega
        have hr_ge3 : 3 ≤ r := by have := (hS r hrS).1.two_le; omega
        exact ⟨(hS r hrS).1, hr_ge3, hord ▸ hprops.2.1⟩
      omega
    have hk_lt : k d < d := (Nat.pow_lt_pow_iff_right (by omega : 1 < 3)).mp hpow_lt
    have hk_le : k d ≤ d - 1 := by omega
    have hpos : (0 : ℚ) < (3 : ℚ) ^ d := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk_le) hpos.le
  have htail : ∑ d ∈ Finset.Icc 3 D, (k d : ℚ) / (3 : ℚ) ^ d ≤ 5 / 36 := by
    calc ∑ d ∈ Finset.Icc 3 D, (k d : ℚ) / (3 : ℚ) ^ d
        ≤ ∑ d ∈ Finset.Icc 3 D, ((d - 1 : ℕ) : ℚ) / (3 : ℚ) ^ d :=
          Finset.sum_le_sum hkd_ge3
      _ = 5 / 36 - (2 * (D : ℚ) + 1) / (4 * (3 : ℚ) ^ D) :=
          sum_Icc_sub_one_div_three_pow_eq D (by omega)
      _ ≤ 5 / 36 := by
          have hnn : (0 : ℚ) ≤ (2 * (D : ℚ) + 1) / (4 * (3 : ℚ) ^ D) := by positivity
          linarith
  linarith

private lemma sum_inv_pow_orderOf_lt_one_ge_five {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime ∧ r ≠ q) :
    ∑ r ∈ S, (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod r) < 1 := by
  classical
  let D : ℕ := max 2 (S.sup (fun r => orderOf (q : ZMod r)))
  have hD2 : 2 ≤ D := le_max_left _ _
  have hmaps : ∀ r ∈ S, orderOf (q : ZMod r) ∈ Finset.Icc 1 D := by
    intro r hr
    rw [Finset.mem_Icc]
    refine ⟨(orderOf_zmod_props hq (hS r hr).1 (hS r hr).2).1, ?_⟩
    exact (Finset.le_sup (f := fun x => orderOf (q : ZMod x)) hr).trans (le_max_right _ _)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ d ∈ Finset.Icc 1 D,
      ∑ r ∈ S.filter (fun r => orderOf (q : ZMod r) = d),
        (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod r) =
      ((S.filter (fun r => orderOf (q : ZMod r) = d)).card : ℚ) / (q : ℚ) ^ d := by
    intro d _
    calc ∑ r ∈ S.filter (fun r => orderOf (q : ZMod r) = d),
            (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod r)
        = ∑ _r ∈ S.filter (fun r => orderOf (q : ZMod r) = d),
            (1 : ℚ) / (q : ℚ) ^ d := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [(Finset.mem_filter.mp hr).2]
      _ = ((S.filter (fun r => orderOf (q : ZMod r) = d)).card : ℚ) *
            ((1 : ℚ) / (q : ℚ) ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by ring
  rw [Finset.sum_congr rfl hfiber]
  let k : ℕ → ℕ := fun d => (S.filter (fun r => orderOf (q : ZMod r) = d)).card
  change ∑ d ∈ Finset.Icc 1 D, (k d : ℚ) / (q : ℚ) ^ d < 1
  have hsplit : Finset.Icc 1 D = {1} ∪ Finset.Icc 2 D := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Icc 2 D) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_singleton] at hx1
    rw [Finset.mem_Icc] at hx2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, pow_one]
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · have hdvd : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp hdvd
      omega
    · exact h1
  have h3k1 : 3 * k 1 ≤ q := by
    by_cases hqeq5 : q = 5
    · have hsub : S.filter (fun r => orderOf (q : ZMod r) = 1) ⊆ {2} := by
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
        have hdvd := (orderOf_zmod_props hq (hS r hrS).1 (hS r hrS).2).2.1
        rw [hord, pow_one, hqeq5] at hdvd
        have hdvd4 : r ∣ 2 ^ 2 := by simpa using hdvd
        have hr2 : r = 2 :=
          (Nat.prime_dvd_prime_iff_eq (hS r hrS).1 Nat.prime_two).mp
            ((hS r hrS).1.dvd_of_dvd_pow hdvd4)
        simp [hr2]
      have hk1_le : k 1 ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      omega
    · have hq7 : 7 ≤ q := by
        have hne6 : q ≠ 6 := fun h6 => absurd (h6 ▸ hq) (by decide)
        omega
      have hpow_le : 2 ^ k 1 ≤ q - 1 := by
        apply pow_card_le_of_prime_dvd (by omega : 0 < q - 1)
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
        have hprops := orderOf_zmod_props hq (hS r hrS).1 (hS r hrS).2
        have hdvd : r ∣ q - 1 := by simpa [hord, pow_one] using hprops.2.1
        exact ⟨(hS r hrS).1, (hS r hrS).1.two_le, hdvd⟩
      by_cases hk3 : k 1 ≤ 2
      · omega
      · by_cases hkeq3 : k 1 = 3
        · rw [hkeq3] at hpow_le
          omega
        · have hk4 : 4 ≤ k 1 := by omega
          have := three_mul_le_two_pow (k 1) hk4
          omega
  have hhead : (k 1 : ℚ) / (q : ℚ) ≤ 1 / 3 := by
    have hqpos : (0 : ℚ) < (q : ℚ) := by positivity
    rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℚ) < 3)]
    have h3k1Q : (3 : ℚ) * (k 1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast h3k1
    linarith
  have hkd_ge2 : ∀ d ∈ Finset.Icc 2 D,
      (k d : ℚ) / (q : ℚ) ^ d ≤ (1 : ℚ) / (2 : ℚ) ^ d := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hpow_lt : 3 ^ k d < q ^ d := by
      have hM : 0 < q ^ d - 1 := by
        have hqd : 5 ≤ q ^ d := by
          calc 5 ≤ q := hq5
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos (by omega)
        omega
      have hle : 3 ^ k d ≤ q ^ d - 1 := by
        apply pow_card_le_of_prime_dvd hM
        intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hrS, hord⟩
        have hprops := orderOf_zmod_props hq (hS r hrS).1 (hS r hrS).2
        have hr_ne2 : r ≠ 2 := by
          intro hr2
          subst hr2
          have hq_mod : ((q : ℕ) : ZMod 2) = 1 := by
            have : q ≡ 1 [MOD 2] := hq_odd
            simpa using (ZMod.natCast_eq_natCast_iff q 1 2).mpr this
          have hpow1 : (q : ZMod 2) ^ 1 = 1 := by simp [hq_mod]
          have hdvd1 : orderOf (q : ZMod 2) ∣ 1 := orderOf_dvd_of_pow_eq_one hpow1
          rw [hord] at hdvd1
          have := Nat.le_of_dvd Nat.one_pos hdvd1
          omega
        have hr_ge3 : 3 ≤ r := by have := (hS r hrS).1.two_le; omega
        exact ⟨(hS r hrS).1, hr_ge3, hord ▸ hprops.2.1⟩
      omega
    have hk_sq : (k d) ^ 2 < q ^ d := lt_of_le_of_lt (sq_le_three_pow (k d)) hpow_lt
    have h2_sq : (2 ^ d) ^ 2 < q ^ d := by
      calc (2 ^ d) ^ 2 = (2 ^ 2) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 4 ^ d := by norm_num
        _ < q ^ d := Nat.pow_lt_pow_left (by omega : 4 < q) (by omega : d ≠ 0)
    have hprod_sq : (k d * 2 ^ d) ^ 2 < (q ^ d) ^ 2 := by
      calc (k d * 2 ^ d) ^ 2 = (k d) ^ 2 * (2 ^ d) ^ 2 := by ring
        _ < q ^ d * q ^ d := Nat.mul_lt_mul_of_lt_of_lt hk_sq h2_sq
        _ = (q ^ d) ^ 2 := by ring
    have hprod_lt : k d * 2 ^ d < q ^ d := by nlinarith
    have hqpos : (0 : ℚ) < (q : ℚ) ^ d := by positivity
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
    rw [div_le_div_iff₀ hqpos h2pos]
    have hprodQ : (k d : ℚ) * (2 : ℚ) ^ d ≤ (q : ℚ) ^ d := by
      exact_mod_cast (le_of_lt hprod_lt)
    linarith
  have htail : ∑ d ∈ Finset.Icc 2 D, (k d : ℚ) / (q : ℚ) ^ d ≤ 1 / 2 := by
    calc ∑ d ∈ Finset.Icc 2 D, (k d : ℚ) / (q : ℚ) ^ d
        ≤ ∑ d ∈ Finset.Icc 2 D, (1 : ℚ) / (2 : ℚ) ^ d := Finset.sum_le_sum hkd_ge2
      _ = 1 / 2 - 1 / (2 : ℚ) ^ D := sum_Icc_one_div_two_pow_eq D (by omega)
      _ ≤ 1 / 2 := by
          have hnn : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ D := by positivity
          linarith
  linarith

private lemma sum_inv_pow_orderOf_lt_one {q : ℕ} (hq : q.Prime) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ q) :
    ∑ r ∈ S, (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod r) < 1 := by
  by_cases hq2 : q = 2
  · subst hq2
    exact sum_inv_pow_orderOf_lt_one_two S hS
  by_cases hq3 : q = 3
  · subst hq3
    exact sum_inv_pow_orderOf_lt_one_three S hS
  have hq5 : 5 ≤ q := by
    have hge2 := hq.two_le
    have hne4 : q ≠ 4 := fun h4 => absurd (h4 ▸ hq) (by decide)
    omega
  exact sum_inv_pow_orderOf_lt_one_ge_five hq hq5 S hS

/-! ### Section 4: Sylow Normalizer Non-Covering for all finite solvable groups -/

private lemma exists_not_mem_normalizer_of_isSolvable_aux (M : ℕ) :
    ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = M →
      ∀ (n : ℕ) (p : Fin n → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
        ∀ P : (i : Fin n) → Sylow (p i) G, (∀ i, ¬ (P i).toSubgroup.Normal) →
          ∃ x : G, ∀ i : Fin n, x ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    classical
    intro G _ _ _ hcardG n p hp_inj hp P hnn
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨1, fun i => Fin.elim0 i⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hNontriv : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hnorm : (P ⟨0, hn_pos⟩).toSubgroup.Normal := by
        constructor
        intro x hx g
        have heq : g * x * g⁻¹ = x := Subsingleton.elim _ _
        rwa [heq]
      exact hnn ⟨0, hn_pos⟩ hnorm
    obtain ⟨K, q, hK_norm, hK_ne, hq_prime, hK_pgrp⟩ :=
      exists_normal_pGroup_of_isSolvable (G := G)
    have : K.Normal := hK_norm
    let π := QuotientGroup.mk' K
    let I : Finset (Fin n) :=
      Finset.univ.filter (fun i => Subgroup.normalizer ((P i).toSubgroup : Set G) ⊔ K ≠ ⊤)
    let J : Finset (Fin n) :=
      Finset.univ.filter (fun i => Subgroup.normalizer ((P i).toSubgroup : Set G) ⊔ K = ⊤)
    have hcardQ_lt : Nat.card (G ⧸ K) < M := by
      have hlag : Nat.card K * Nat.card (G ⧸ K) = Nat.card G := Subgroup.card_mul_index K
      have hK_gt : 1 < Nat.card K := by
        have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne
        exact Finite.one_lt_card
      have hQ_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
      rw [← hcardG, ← hlag]
      nlinarith
    let eI : Fin I.card ≃ I := I.equivFin.symm
    let pI : Fin I.card → ℕ := fun a => p (eI a).1
    have hpI_inj : Function.Injective pI := fun a b hab =>
      eI.injective (Subtype.ext (hp_inj hab))
    have hpI_prime : ∀ a, (pI a).Prime := fun a => hp (eI a).1
    let QI : (a : Fin I.card) → Sylow (pI a) (G ⧸ K) := fun a =>
      have : Fact (pI a).Prime := ⟨hpI_prime a⟩
      (P (eI a).1).mapSurjective (QuotientGroup.mk'_surjective K)
    have hQI_nn : ∀ a, ¬ (QI a).toSubgroup.Normal := by
      intro a hnorm
      have htop : Subgroup.normalizer ((QI a).toSubgroup : Set (G ⧸ K)) = ⊤ :=
        Subgroup.normalizer_eq_top_iff.mpr hnorm
      have hsup_top : Subgroup.normalizer ((P (eI a).1).toSubgroup : Set G) ⊔ K = ⊤ := by
        rw [eq_top_iff]
        intro g _
        have : Fact (p (eI a).1).Prime := ⟨hp (eI a).1⟩
        have hmem : π g ∈ Subgroup.normalizer ((QI a).toSubgroup : Set (G ⧸ K)) := by
          rw [htop]; trivial
        exact (mem_normalizer_mapSurjective_quotient_iff K (P (eI a).1) g).mp hmem
      exact (Finset.mem_filter.mp (eI a).2).2 hsup_top
    obtain ⟨z, hz⟩ := ih (Nat.card (G ⧸ K)) hcardQ_lt (G ⧸ K) rfl I.card pI hpI_inj hpI_prime QI hQI_nn
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective K z
    have hI_avoid : ∀ (k : K) (i : Fin n), i ∈ I →
        (k : G) * x ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) := by
      intro k i hiI hmem
      have : Fact (p i).Prime := ⟨hp i⟩
      have hmem_sup : (k : G) * x ∈ Subgroup.normalizer ((P i).toSubgroup : Set G) ⊔ K :=
        Subgroup.mem_sup_left hmem
      have hπ_mem :=
        (mem_normalizer_mapSurjective_quotient_iff K (P i) ((k : G) * x)).mpr hmem_sup
      have hk1 : π (k : G) = 1 := (QuotientGroup.eq_one_iff (k : G)).mpr k.2
      have hπ_eq : π ((k : G) * x) = z := by
        rw [map_mul, hk1, one_mul, hx]
      rw [hπ_eq] at hπ_mem
      let a : Fin I.card := eI.symm ⟨i, hiI⟩
      have ha : (eI a).1 = i := congrArg Subtype.val (eI.apply_symm_apply ⟨i, hiI⟩)
      have hQeq : (QI a).toSubgroup =
          ((P i).mapSurjective (QuotientGroup.mk'_surjective K)).toSubgroup :=
        congrArg (fun k : Fin n =>
          (have : Fact (p k).Prime := ⟨hp k⟩
           (P k).mapSurjective (QuotientGroup.mk'_surjective K)).toSubgroup) ha
      exact hz a (hQeq.symm ▸ hπ_mem)
    have : Fact q.Prime := ⟨hq_prime⟩
    obtain ⟨mK, hmK⟩ := IsPGroup.iff_card.mp hK_pgrp
    have hJ_props : ∀ j ∈ J,
        p j ≠ q ∧
        q ^ orderOf (q : ZMod (p j)) ≤
          (Subgroup.normalizer ((P j).toSubgroup : Set G)).index := by
      intro j hjJ
      have : Fact (p j).Prime := ⟨hp j⟩
      let N := Subgroup.normalizer ((P j).toSubgroup : Set G)
      have hsup : N ⊔ K = ⊤ := (Finset.mem_filter.mp hjJ).2
      have hrel : N.relIndex K = N.index := relIndex_eq_index_of_sup_eq_top N K hsup
      have hdvdK : N.index ∣ q ^ mK := by
        rw [← hmK, ← hrel]
        exact ⟨Nat.card (N.subgroupOf K), (Subgroup.card_mul_index (N.subgroupOf K)).symm.trans (mul_comm _ _)⟩
      obtain ⟨a, _, ha_eq⟩ := (Nat.dvd_prime_pow hq_prime).mp hdvdK
      have hN_ne_top : N ≠ ⊤ := fun h => hnn j (Subgroup.normalizer_eq_top_iff.mp h)
      have hidx_ne_one : N.index ≠ 1 := fun h => hN_ne_top (Subgroup.index_eq_one.mp h)
      have ha_pos : 1 ≤ a := by
        by_contra ha0
        have ha0' : a = 0 := by omega
        rw [ha0', pow_zero] at ha_eq
        exact hidx_ne_one ha_eq
      have hmod : q ^ a ≡ 1 [MOD p j] := by
        have h1 := card_sylow_modEq_one (p j) G
        have h2 : Nat.card (Sylow (p j) G) = N.index := (P j).card_eq_index_normalizer
        rwa [h2, ha_eq] at h1
      have hpow_zmod : (q : ZMod (p j)) ^ a = 1 := by
        have hcast := (ZMod.natCast_eq_natCast_iff (q ^ a) 1 (p j)).mpr hmod
        simpa [Nat.cast_pow, Nat.cast_one] using hcast
      have hp_ne_q : p j ≠ q := by
        intro heq
        have hq0 : (q : ZMod (p j)) = 0 :=
          (ZMod.natCast_eq_zero_iff q (p j)).mpr (heq ▸ dvd_refl q)
        rw [hq0, zero_pow (by omega : a ≠ 0)] at hpow_zmod
        exact zero_ne_one hpow_zmod
      have hdvd_a : orderOf (q : ZMod (p j)) ∣ a := orderOf_dvd_of_pow_eq_one hpow_zmod
      have hord_le : orderOf (q : ZMod (p j)) ≤ a := Nat.le_of_dvd (by omega) hdvd_a
      refine ⟨hp_ne_q, ?_⟩
      rw [ha_eq]
      exact Nat.pow_le_pow_right hq_prime.pos hord_le
    have : Fintype K := Fintype.ofFinite K
    have hKpos : (0 : ℚ) < (Nat.card K : ℚ) := by exact_mod_cast (Nat.card_pos (α := K))
    let bad : Fin n → Finset K := fun j =>
      Finset.univ.filter (fun k : K => (k : G) * x ∈ Subgroup.normalizer ((P j).toSubgroup : Set G))
    have hbad_le : ∀ j ∈ J,
        ((bad j).card : ℚ) / (Nat.card K : ℚ) ≤
          (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod (p j)) := by
      intro j hjJ
      let N := Subgroup.normalizer ((P j).toSubgroup : Set G)
      have hsup : N ⊔ K = ⊤ := (Finset.mem_filter.mp hjJ).2
      have hrel : N.relIndex K = N.index := relIndex_eq_index_of_sup_eq_top N K hsup
      have hlag : Nat.card (N.subgroupOf K) * N.index = Nat.card K := by
        rw [← hrel]
        exact Subgroup.card_mul_index (N.subgroupOf K)
      have hcard_le : (bad j).card ≤ Nat.card (N.subgroupOf K) :=
        card_coset_inter_le_card_subgroupOf K N x
      have hidx_ge := (hJ_props j hjJ).2
      have hpow_pos : (0 : ℚ) < (q : ℚ) ^ orderOf (q : ZMod (p j)) := by
        have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq_prime.pos
        positivity
      have hidx_pos : (0 : ℚ) < (N.index : ℚ) :=
        lt_of_lt_of_le hpow_pos (by exact_mod_cast hidx_ge)
      have hlagQ : (Nat.card (N.subgroupOf K) : ℚ) * (N.index : ℚ) = (Nat.card K : ℚ) := by
        exact_mod_cast hlag
      calc ((bad j).card : ℚ) / (Nat.card K : ℚ)
          ≤ (Nat.card (N.subgroupOf K) : ℚ) / (Nat.card K : ℚ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hKpos.le
        _ = 1 / (N.index : ℚ) := by
            rw [← hlagQ]
            field_simp
        _ ≤ 1 / (q : ℚ) ^ orderOf (q : ZMod (p j)) :=
            one_div_le_one_div_of_le hpow_pos (by exact_mod_cast hidx_ge)
    have hsum_J_lt :
        ∑ j ∈ J, ((bad j).card : ℚ) / (Nat.card K : ℚ) < 1 := by
      have h1 : ∑ j ∈ J, ((bad j).card : ℚ) / (Nat.card K : ℚ) ≤
          ∑ j ∈ J, (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod (p j)) :=
        Finset.sum_le_sum hbad_le
      have h2 : ∑ j ∈ J, (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod (p j)) =
          ∑ r ∈ J.image p, (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod r) := by
        symm
        exact Finset.sum_image (fun a _ b _ hab => hp_inj hab)
      have h3 : ∑ r ∈ J.image p, (1 : ℚ) / (q : ℚ) ^ orderOf (q : ZMod r) < 1 := by
        apply sum_inv_pow_orderOf_lt_one hq_prime
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨j, hjJ, rfl⟩
        exact ⟨hp j, (hJ_props j hjJ).1⟩
      linarith
    have hsum_card_lt : ∑ j ∈ J, (bad j).card < Nat.card K := by
      have h1 : (∑ j ∈ J, ((bad j).card : ℚ)) / (Nat.card K : ℚ) < 1 := by
        rwa [Finset.sum_div]
      have h2 : (∑ j ∈ J, ((bad j).card : ℚ)) < (Nat.card K : ℚ) :=
        (div_lt_one hKpos).mp h1
      exact_mod_cast h2
    have hU_lt : (J.biUnion bad).card < (Finset.univ : Finset K).card := by
      calc (J.biUnion bad).card
          ≤ ∑ j ∈ J, (bad j).card := Finset.card_biUnion_le
        _ < Nat.card K := hsum_card_lt
        _ = (Finset.univ : Finset K).card := by
            rw [Nat.card_eq_fintype_card, Finset.card_univ]
    have hsdiff : ((Finset.univ : Finset K) \ J.biUnion bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset K) ⊆ J.biUnion bad :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨k, hk⟩ := hsdiff
    rw [Finset.mem_sdiff] at hk
    refine ⟨(k : G) * x, fun i hmem => ?_⟩
    by_cases hiJ : Subgroup.normalizer ((P i).toSubgroup : Set G) ⊔ K = ⊤
    · have hiJ' : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ⟩
      apply hk.2
      rw [Finset.mem_biUnion]
      exact ⟨i, hiJ', Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩⟩
    · have hiI' : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ⟩
      exact hI_avoid k i hiI' hmem

theorem exists_not_mem_normalizer_of_isSolvable
    {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (n : ℕ) (p : Fin n → ℕ) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (P : (i : Fin n) → Sylow (p i) G) (hnn : ∀ i, ¬ (P i).toSubgroup.Normal) :
    ∃ x : G, ∀ i : Fin n, x ∉ Subgroup.normalizer ((P i).toSubgroup : Set G) :=
  exists_not_mem_normalizer_of_isSolvable_aux (Nat.card G) G rfl n p hp_inj hp P hnn

end OMA.Proof_arxiv_2505_21222_R1_H1

theorem OMA.solution : OMA.R_arxiv_2505_21222_R1.H1 := by
  intro G _ _ _ n p hp_inj hp P hnn hti
  obtain ⟨x, hx⟩ :=
    OMA.Proof_arxiv_2505_21222_R1_H1.exists_not_mem_normalizer_of_isSolvable n p hp_inj hp P hnn
  refine ⟨x, fun i g => ?_⟩
  rw [hti i x (hx i)]
  exact not_lt_bot
