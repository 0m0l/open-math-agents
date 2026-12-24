import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Subgroup

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2

open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1

open MulAction

theorem num_ren (r e n : ℕ) (h : r * e * n = 8 ∨ r * e * n = 4) (hr : ¬ 2 ∣ r) (he : e ∣ 6)
    (hn : n % 7 = 1) : r = 1 ∧ e = 1 ∧ n = 8 := by
  have key : ∀ r e n : Fin 9, ((r.1 * e.1 * n.1 = 8 ∨ r.1 * e.1 * n.1 = 4) ∧ ¬ 2 ∣ r.1 ∧
      e.1 ∣ 6 ∧ n.1 % 7 = 1) → r.1 = 1 ∧ e.1 = 1 ∧ n.1 = 8 := by decide +kernel
  have h8 : r * e * n ∣ 8 := by rcases h with h | h <;> rw [h]; norm_num
  have hb : ∀ d, d ∣ r * e * n → d < 9 := fun d hd =>
    Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) (hd.trans h8))
  exact key ⟨r, hb r ⟨e * n, by ring⟩⟩ ⟨e, hb e ⟨r * n, by ring⟩⟩ ⟨n, hb n ⟨r * e, by ring⟩⟩
    ⟨h, hr, he, hn⟩

/-- Sylow data in an arbitrary finite group. -/
theorem sylow_gen {A : Type*} [Group A] [Finite A] {p : ℕ} (hp : p.Prime) (x : A)
    (hx : orderOf x = p) (h2 : ¬ p ^ 2 ∣ Nat.card A) :
    ∃ e n : ℕ, e ∣ p - 1 ∧ n % p = 1 ∧ Nat.card (centralizer {x}) * e * n = Nat.card A ∧
      (e = 1 → ∃ M : Subgroup A, M.Normal ∧ Nat.card M * p = Nat.card A) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcx : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
  have hd : p ∣ Nat.card A := hx ▸ orderOf_dvd_natCard x
  have hfac : (Nat.card A).factorization p = 1 := by
    have h1 := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hd
    have h3 := mt (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h2
    omega
  let P : Sylow p A := Sylow.ofCard (zpowers x) (by rw [hcx, hfac, pow_one])
  have hP : (P : Subgroup A) = zpowers x := rfl
  have hcent : centralizer ((zpowers x : Subgroup A) : Set A) = centralizer {x} := by
    ext g
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro h; exact (h x (Subgroup.mem_zpowers x)).symm
    · rintro h y ⟨k, rfl⟩
      exact ((show Commute g x from h).zpow_right k).symm
  have hle : centralizer {x} ≤ normalizer (zpowers x : Set A) := by
    rw [← hcent]; exact Subgroup.centralizer_le_normalizer _
  refine ⟨(centralizer {x}).relIndex (normalizer (zpowers x : Set A)),
    (normalizer (zpowers x : Set A)).index, ?_, ?_, ?_, ?_⟩
  · have key := card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (zpowers x).normalizerMonoidHom)
    rw [normalizerMonoidHom_ker, ← index, ← relIndex, hcent, IsCyclic.card_mulAut, hcx,
      Nat.totient_prime hp] at key
    exact key
  · have h1 := card_sylow_modEq_one p A
    rw [P.card_eq_index_normalizer] at h1
    have h3 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    exact (show (normalizer (zpowers x : Set A)).index % p = 1 % p from h1).trans h3
  · have := Subgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hle
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at this
    rw [this, Subgroup.card_mul_index]
  · intro h
    have hNC : normalizer ((P : Subgroup A) : Set A) ≤ centralizer ((P : Subgroup A) : Set A) := by
      rw [hP, hcent]; exact Subgroup.relIndex_eq_one.mp h
    have hc := MonoidHom.ker_transferSylow_isComplement' P hNC
    refine ⟨(MonoidHom.transferSylow P hNC).ker, inferInstance, ?_⟩
    have := hc.card_mul_card
    rwa [show Nat.card (P : Subgroup A) = p from hcx] at this

/-- A finite group of order 280 or 140 with commuting elements `x` central of order 5 and `y` of
order 7 has a nontrivial 2-subgroup normalized by both. -/
theorem exists_two_group {C : Type*} [Group C] [Finite C]
    (hC : Nat.card C = 280 ∨ Nat.card C = 140) (x y : C) (hx : orderOf x = 5)
    (hy : orderOf y = 7) (hc : ∀ g : C, g * x = x * g) :
    ∃ T : Subgroup C, T ≠ ⊥ ∧ IsPGroup 2 T ∧ x ∈ normalizer (T : Set C) ∧
      y ∈ normalizer (T : Set C) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨e, n, he, hn, hcard, hM⟩ := sylow_gen (p := 7) (by norm_num) y hy
    (by rcases hC with h | h <;> rw [h] <;> norm_num)
  have h5 : 5 ∣ Nat.card (centralizer {y}) := by
    have := orderOf_dvd_natCard (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr (hc y).symm⟩ :
      centralizer {y})
    rwa [← Subgroup.orderOf_coe, hx] at this
  have h7 : 7 ∣ Nat.card (centralizer {y}) := by
    have := orderOf_dvd_natCard (⟨y, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
      centralizer {y})
    rwa [← Subgroup.orderOf_coe, hy] at this
  by_cases h2 : 2 ∣ Nat.card (centralizer {y})
  · obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {y}) 2 h2
    rw [← Subgroup.orderOf_coe] at hu
    have huy := Subgroup.mem_centralizer_singleton_iff.mp u.property
    have key : ∀ w : C, Commute w u → w ∈ normalizer (zpowers (u : C) : Set C) := by
      intro w hw
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨k, rfl⟩
      exact (hw.zpow_right k).symm
    refine ⟨zpowers (u : C), ?_, ?_, key x (hc u).symm, key y huy.symm⟩
    · intro h
      have := congrArg (fun H : Subgroup C => Nat.card H) h
      simp only [Nat.card_zpowers, hu, Subgroup.card_bot] at this
      omega
    · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hu, pow_one])
  · have h35 : 35 ∣ Nat.card (centralizer {y}) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h5 h7
    obtain ⟨r, hr⟩ := h35
    rw [hr] at hcard h2
    have he6 : e ≤ 6 := Nat.le_of_dvd (by norm_num) he
    obtain ⟨rfl, he1⟩ := num_ren r e n (by
      have h3 : 35 * r * e * n = 35 * (r * e * n) := by ring
      rw [h3] at hcard
      rcases hC with h | h <;> rw [h] at hcard
      · left; exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 35) hcard
      · right; exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 35) hcard)
      (fun h => h2 (h.mul_left 35)) he hn
    have hC2 : Nat.card C = 280 := by rw [← hcard, he1.1, he1.2]
    obtain ⟨M, hMn, hMc⟩ := hM he1.1
    have hM40 : Nat.card M = 40 := by omega
    have hxM : x ∈ M := by
      have h1 : orderOf (x : C ⧸ M) ∣ 5 := hx ▸ orderOf_map_dvd (QuotientGroup.mk' M) x
      have h2 : orderOf (x : C ⧸ M) ∣ 7 := by
        have h3 : Nat.card (C ⧸ M) = 7 := by
          have := M.card_mul_index
          rw [hM40, hC2] at this
          change M.index = 7
          omega
        rw [← h3]; exact orderOf_dvd_natCard _
      have h3 : orderOf (x : C ⧸ M) = 1 := Nat.eq_one_of_dvd_coprimes (by norm_num) h1 h2
      exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp h3)
    let D : Sylow 2 M := default
    have hD8 : Nat.card D = 8 := by
      have := D.card_eq_multiplicity
      rw [this, hM40]
      have : (40 : ℕ).factorization 2 = 3 := by
        rw [show (40 : ℕ) = 2 ^ 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.Prime.factorization_pow (by norm_num), Nat.Prime.factorization (by norm_num)]
        simp
      rw [this]; norm_num
    have hDn : (D : Subgroup M).Normal := by
      rw [← Subgroup.normalizer_eq_top_iff]
      apply Subgroup.eq_top_of_card_eq
      apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
      rw [hM40]
      have a8 : 8 ∣ Nat.card (normalizer ((D : Subgroup M) : Set M)) := by
        rw [← hD8]; exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
      have a5 : 5 ∣ Nat.card (normalizer ((D : Subgroup M) : Set M)) := by
        have hmem : (⟨x, hxM⟩ : M) ∈ normalizer ((D : Subgroup M) : Set M) := by
          apply Subgroup.centralizer_le_normalizer
          rw [Subgroup.mem_centralizer_iff]
          intro g _
          exact Subtype.ext (hc g)
        have := orderOf_dvd_natCard (⟨_, hmem⟩ : normalizer ((D : Subgroup M) : Set M))
        rwa [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hx] at this
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) a8 a5
    have hDc : (D : Subgroup M).Characteristic := D.characteristic_of_normal hDn
    have hN : ((D : Subgroup M).map M.subtype).Normal := inferInstance
    have htop := Subgroup.normalizer_eq_top_iff.mpr hN
    refine ⟨(D : Subgroup M).map M.subtype, ?_, D.isPGroup'.map _, htop ▸ Subgroup.mem_top _,
      htop ▸ Subgroup.mem_top _⟩
    intro h
    rw [Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective] at h
    have h9 : Nat.card (D : Subgroup M) = 8 := hD8
    rw [h, Subgroup.card_bot] at h9
    omega

section Main

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [IsSimpleGroup G] in
/-- An element of order 7 that fixes a Sylow 5-subgroup `Q` of order 5 centralizes it. -/
theorem le_centralizer_of_fix [Fact (Nat.Prime 5)] (y : G) (hy : orderOf y = 7) (Q : Sylow 5 G)
    (hQ : Nat.card Q = 5) (h : y • Q = Q) : (Q : Subgroup G) ≤ centralizer {y} := by
  have hyN : y ∈ normalizer ((Q : Subgroup G) : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp h
  have hcyc : IsCyclic Q := isCyclic_of_prime_card hQ
  let y' : normalizer ((Q : Subgroup G) : Set G) := ⟨y, hyN⟩
  have hy' : orderOf y' = 7 := by rw [← Subgroup.orderOf_coe]; exact hy
  have h1 : orderOf ((Q : Subgroup G).normalizerMonoidHom y') ∣ 7 := by
    rw [← hy']; exact orderOf_map_dvd _ _
  have h2 : orderOf ((Q : Subgroup G).normalizerMonoidHom y') ∣ 4 := by
    have := orderOf_dvd_natCard ((Q : Subgroup G).normalizerMonoidHom y')
    rwa [IsCyclic.card_mulAut, show Nat.card (Q : Subgroup G) = 5 from hQ,
      Nat.totient_prime (by norm_num)] at this
  have h3 : (Q : Subgroup G).normalizerMonoidHom y' = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by norm_num) h1 h2)
  have h4 : y' ∈ (Q : Subgroup G).normalizerMonoidHom.ker := h3
  rw [normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at h4
  intro q hq
  exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp h4 q hq)

/-- The Sylow 5-subgroups fixed by `y` correspond to those of the centralizer of `y`. -/
theorem card_fix (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (y : G) (hy : orderOf y = 7)
    (h5 : 5 ∣ Nat.card (centralizer {y})) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5) :
    Nat.card {Q : Sylow 5 G // y • Q = Q} = Nat.card (Sylow 5 (centralizer {y})) := by
  apply Nat.card_congr
  refine Equiv.ofBijective
    (fun Q => Q.1.subtype (le_centralizer_of_fix y hy Q.1 (hS Q.1) Q.2)) ⟨?_, ?_⟩
  · intro Q R h
    exact Subtype.ext (Sylow.subtype_injective h)
  · intro S
    have hS5 : 5 ∣ Nat.card S := S.dvd_card_of_dvd_card h5
    let K : Subgroup G := (S : Subgroup (centralizer {y})).map (centralizer {y}).subtype
    have hKp : IsPGroup 5 K := S.isPGroup'.map _
    obtain ⟨Q, hQ⟩ := hKp.exists_le_sylow
    have hcK : Nat.card K = Nat.card S :=
      Nat.card_congr (((S : Subgroup (centralizer {y})).equivMapOfInjective _
        (centralizer {y}).subtype_injective).toEquiv.symm)
    have hKQ : K = Q := by
      apply Subgroup.eq_of_le_of_card_ge hQ
      rw [hcK]
      exact (hS Q).le.trans (Nat.le_of_dvd Nat.card_pos hS5)
    have hle : (Q : Subgroup G) ≤ centralizer {y} := by
      rw [← hKQ]; exact Subgroup.map_subtype_le _
    have hfix : y • Q = Q := by
      rw [Sylow.smul_eq_iff_mem_normalizer]
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      intro q hq
      exact Subgroup.mem_centralizer_singleton_iff.mp (hle hq)
    refine ⟨⟨Q, hfix⟩, ?_⟩
    apply Sylow.ext
    change (Q : Subgroup G).subgroupOf (centralizer {y}) = S
    rw [← hKQ]
    exact Subgroup.comap_map_eq_self_of_injective (centralizer {y}).subtype_injective _

theorem num_n (e n F : ℕ) (he : e = 2 ∨ e = 4) (h : e * n ∣ 576) (hn : n % 5 = 1) (h8 : 8 ≤ n)
    (hF1 : F % 5 = 1) (hF2 : n % 7 = F % 7) (hF3 : F ∣ 20160) (hF4 : F < n) : n = 36 ∧ F = 1 := by
  have h1 : n ∣ 288 := by
    have : 2 * n ∣ 576 := (Nat.mul_dvd_mul_right (by rcases he with h | h <;> rw [h]; norm_num) n).trans h
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) this
  have hn3 : n ∈ [16, 36, 96] := by
    have key : ∀ n ∈ Nat.divisors 288, n % 5 = 1 → 8 ≤ n → n ∈ [16, 36, 96] := by decide +kernel
    exact key n (Nat.mem_divisors.mpr ⟨h1, by norm_num⟩) hn h8
  have key2 : ∀ n ∈ [16, 36, 96], ∀ F < 96, F % 5 = 1 ∧ n % 7 = F % 7 ∧ F ∣ 20160 ∧ F < n →
      n = 36 ∧ F = 1 := by decide +kernel
  refine key2 n hn3 F ?_ ⟨hF1, hF2, hF3, hF4⟩
  have : n ≤ 96 := by simp at hn3; omega
  omega

/-- The action on a transitive set with more than one point is faithful. -/
theorem faithful [Fact (Nat.Prime 5)] (hX : Nat.card (Sylow 5 G) ≠ 1) (g : G)
    (h : ∀ Q : Sylow 5 G, g • Q = Q) : g = 1 := by
  have hg : g ∈ (MulAction.toPermHom G (Sylow 5 G)).ker := by
    rw [MonoidHom.mem_ker]; ext1 Q; exact h Q
  rcases (inferInstance : (MulAction.toPermHom G (Sylow 5 G)).ker.Normal).eq_bot_or_eq_top
    with hb | ht
  · rw [hb] at hg; exact Subgroup.mem_bot.mp hg
  · exfalso
    apply hX
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun P Q => ?_⟩, inferInstance⟩
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G P Q
    have ha : a ∈ (MulAction.toPermHom G (Sylow 5 G)).ker := ht ▸ Subgroup.mem_top a
    exact (DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) P).symm

theorem no_35 (hG : Nat.card G = 20160) (t : G) : orderOf t ≠ 35 := by
  intro ht
  have hnc := not_comm hG
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨x, hxt⟩ : ∃ x, x = t ^ 7 := ⟨_, rfl⟩
  obtain ⟨y, hyt⟩ : ∃ y, y = t ^ 5 := ⟨_, rfl⟩
  have hx : orderOf x = 5 := by rw [hxt, orderOf_pow, ht]; norm_num
  have hy : orderOf y = 7 := by rw [hyt, orderOf_pow, ht]; norm_num
  have hxy : y * x = x * y := by rw [hxt, hyt, ← pow_add, ← pow_add]
  obtain ⟨e, he, he1, hn, hce, hnt⟩ := sylow_data hnc (by norm_num) x hx (by rw [hG]; norm_num)
  have hi := index_ge hG _ hnt
  have hcard := (normalizer (zpowers x : Set G)).card_mul_index
  rw [← hce, hG] at hcard
  have he2 : e = 2 ∨ e = 4 := by
    have : e ≤ 4 := Nat.le_of_dvd (by norm_num) he
    interval_cases e <;> simp_all
  have hfac : (Nat.card G).factorization 5 = 1 := by
    have h1 := (Nat.Prime.dvd_iff_one_le_factorization (p := 5) (by norm_num) Nat.card_pos.ne').mp
      (by rw [hG]; norm_num : 5 ∣ Nat.card G)
    have h3 := mt (Nat.Prime.pow_dvd_iff_le_factorization (p := 5) (k := 2) (by norm_num)
      Nat.card_pos.ne').mpr (by rw [hG]; norm_num : ¬ 5 ^ 2 ∣ Nat.card G)
    omega
  have hS : ∀ Q : Sylow 5 G, Nat.card Q = 5 := by
    intro Q; rw [Q.card_eq_multiplicity, hfac, pow_one]
  have hcx : Nat.card (zpowers x) = 5 := by rw [Nat.card_zpowers, hx]
  let P : Sylow 5 G := Sylow.ofCard (zpowers x) (by rw [hcx, hfac, pow_one])
  have hP : (P : Subgroup G) = zpowers x := rfl
  have hX : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index :=
    P.card_eq_index_normalizer
  rw [← hX] at hn hi hcard
  have hxC : x ∈ centralizer {x} := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hyC : y ∈ centralizer {x} := Subgroup.mem_centralizer_singleton_iff.mpr hxy
  have hc5 : 5 ∣ Nat.card (centralizer {x}) := by
    have := orderOf_dvd_natCard (⟨x, hxC⟩ : centralizer {x})
    rwa [← Subgroup.orderOf_coe, hx] at this
  have hc7 : 7 ∣ Nat.card (centralizer {x}) := by
    have := orderOf_dvd_natCard (⟨y, hyC⟩ : centralizer {x})
    rwa [← Subgroup.orderOf_coe, hy] at this
  obtain ⟨m, hm⟩ : 35 ∣ Nat.card (centralizer {x}) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hc5 hc7
  have hmen : m * (e * Nat.card (Sylow 5 G)) = 576 := by
    rw [hm] at hcard
    have h1 : 35 * (m * (e * Nat.card (Sylow 5 G))) = 35 * 576 := by
      rw [show 35 * (m * (e * Nat.card (Sylow 5 G))) = 35 * m * e * Nat.card (Sylow 5 G) by ring, hcard]
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
  -- the number of fixed points of `y`
  have hy5 : 5 ∣ Nat.card (centralizer {y}) := by
    have := orderOf_dvd_natCard (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hxy.symm⟩ :
      centralizer {y})
    rwa [← Subgroup.orderOf_coe, hx] at this
  have hF := card_fix hG y hy hy5 hS
  have hF1 : Nat.card {Q : Sylow 5 G // y • Q = Q} % 5 = 1 := by
    rw [hF]; exact card_sylow_modEq_one 5 _
  have hF3 : Nat.card {Q : Sylow 5 G // y • Q = Q} ∣ 20160 := by
    rw [hF, ← hG]
    exact ((default : Sylow 5 (centralizer {y})).card_dvd_index.trans
      (Subgroup.index_dvd_card _)).trans (Subgroup.card_subgroup_dvd_card _)
  have hF2 : Nat.card (Sylow 5 G) % 7 = Nat.card {Q : Sylow 5 G // y • Q = Q} % 7 := by
    have hpg : IsPGroup 7 (zpowers y) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
    have h1 := hpg.card_modEq_card_fixedPoints (Sylow 5 G)
    rw [show Nat.card {Q : Sylow 5 G // y • Q = Q} =
      Nat.card (fixedPoints (zpowers y) (Sylow 5 G)) from ?_]
    · exact h1
    · apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro Q
      constructor
      · intro h g
        exact (Subgroup.zpowers_le.mpr (show y ∈ stabilizer G Q from h)) g.property
      · intro h; exact h ⟨y, Subgroup.mem_zpowers y⟩
  have hF4 : Nat.card {Q : Sylow 5 G // y • Q = Q} < Nat.card (Sylow 5 G) := by
    refine lt_of_le_of_ne (Nat.card_le_card_of_injective _ Subtype.val_injective) fun h => ?_
    have hsurj := ((Nat.bijective_iff_injective_and_card
      (Subtype.val : {Q : Sylow 5 G // y • Q = Q} → Sylow 5 G)).mpr
      ⟨Subtype.val_injective, h⟩).2
    have h1 := faithful (by omega) y fun Q => by
      obtain ⟨R, rfl⟩ := hsurj Q; exact R.2
    rw [h1, orderOf_one] at hy; omega
  obtain ⟨h36, hF0⟩ := num_n e _ _ he2 ⟨m, by rw [← hmen]; ring⟩ hn hi hF1 hF2 hF3 hF4
  -- fixed points of `x` and `y`
  have fixx : ∀ Q : Sylow 5 G, x • Q = Q → Q = P := by
    intro Q hQ
    have hpg : IsPGroup 5 (zpowers x) := P.isPGroup'
    have h1 : zpowers x ≤ Q := by
      rw [← hpg.sylow_mem_fixedPoints_iff]
      intro g
      exact (Subgroup.zpowers_le.mpr (show x ∈ stabilizer G Q from hQ)) g.property
    apply Sylow.ext
    exact (Subgroup.eq_of_le_of_card_ge h1 (by rw [hcx]; exact (hS Q).le)).symm
  have hxP : x • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr
    (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
  have hyP : y • P = P := by
    apply fixx
    rw [smul_smul, ← hxy, ← smul_smul, hxP]
  have fixy : ∀ Q : Sylow 5 G, y • Q = Q → Q = P := by
    intro Q hQ
    have := (Nat.card_eq_one_iff_unique.mp hF0).1
    exact congrArg Subtype.val (this.elim ⟨Q, hQ⟩ ⟨P, hyP⟩)
  -- `t` is transitive on the other points
  have hstab : ∀ Q : Sylow 5 G, Q ≠ P → ∀ d : ℕ, 0 < d → d < 35 → t ^ d • Q ≠ Q := by
    intro Q hQ d h0 h35 h
    have hg : t ^ (Nat.gcd d 35) ∈ stabilizer G Q := by
      have h1 : t ^ d ∈ stabilizer G Q := h
      have h2 : t ^ 35 ∈ stabilizer G Q := by rw [← ht, pow_orderOf_eq_one]; exact one_mem _
      rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
      exact mul_mem (Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact h1) _)
        (Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact h2) _)
    have hor : Nat.gcd d 35 ∣ 7 ∨ Nat.gcd d 35 ∣ 5 := by
      interval_cases d <;> decide
    rcases hor with ⟨k, hk⟩ | ⟨k, hk⟩
    · apply hQ; apply fixx
      have := Subgroup.pow_mem _ hg k
      rw [← pow_mul, ← hk, ← hxt] at this
      exact this
    · apply hQ; apply fixy
      have := Subgroup.pow_mem _ hg k
      rw [← pow_mul, ← hk, ← hyt] at this
      exact this
  have htP : ∀ d : ℕ, t ^ d • P = P := by
    have h1 : t ∈ stabilizer G P := by
      have h2 : t = (x ^ 2)⁻¹ * y ^ 3 := by
        rw [hxt, hyt, ← pow_mul, ← pow_mul, eq_inv_mul_iff_mul_eq, ← pow_succ]
      rw [h2]
      exact mul_mem (inv_mem (Subgroup.pow_mem _ hxP 2)) (Subgroup.pow_mem _ hyP 3)
    intro d
    exact Subgroup.pow_mem _ h1 d
  have htrans : ∀ Q R : Sylow 5 G, Q ≠ P → R ≠ P → ∃ d : ℕ, t ^ d • Q = R := by
    intro Q R hQ hR
    let f : Fin 35 → {S : Sylow 5 G // S ≠ P} := fun d => ⟨t ^ d.1 • Q, fun h => hQ (by
      rw [← htP d.1] at h; exact smul_left_cancel _ h)⟩
    have hlt : ∀ i j : Fin 35, i < j → f i ≠ f j := by
      intro i j hij h
      have h1 : t ^ i.1 • Q = t ^ j.1 • Q := congrArg Subtype.val h
      have h2 : j.1 = i.1 + (j.1 - i.1) := by have := Fin.lt_def.mp hij; omega
      rw [h2, pow_add, ← smul_smul] at h1
      exact hstab Q hQ (j.1 - i.1) (by have := Fin.lt_def.mp hij; omega) (by omega)
        (smul_left_cancel _ h1).symm
    have hinj : Function.Injective f := by
      intro i j h
      rcases lt_trichotomy i j with h1 | h1 | h1
      · exact absurd h (hlt i j h1)
      · exact h1
      · exact absurd h.symm (hlt j i h1)
    have hc : Nat.card (Fin 35) = Nat.card {S : Sylow 5 G // S ≠ P} := by
      have := Fintype.ofFinite (Sylow 5 G)
      classical
      rw [Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, h36]
    obtain ⟨d, hd⟩ := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩).2 ⟨R, hR⟩
    exact ⟨d.1, congrArg Subtype.val hd⟩
  -- the 2-subgroup
  have hC : Nat.card (centralizer {x}) = 280 ∨ Nat.card (centralizer {x}) = 140 := by
    rw [h36] at hmen
    rcases he2 with rfl | rfl <;> omega
  obtain ⟨T, hT1, hT2, hTx, hTy⟩ := exists_two_group hC ⟨x, hxC⟩ ⟨y, hyC⟩
    (by rw [← Subgroup.orderOf_coe]; exact hx) (by rw [← Subgroup.orderOf_coe]; exact hy)
    (fun g => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.property))
  have hTt : ∀ d : ℕ, ∀ u ∈ T, ∃ v ∈ T, (u : G) * t ^ d = t ^ d * v := by
    intro d u hu
    let t' : centralizer {x} := (⟨x, hxC⟩ ^ 2)⁻¹ * ⟨y, hyC⟩ ^ 3
    have ht' : (t' : G) = t := by
      change (x ^ 2)⁻¹ * y ^ 3 = t
      rw [hxt, hyt, ← pow_mul, ← pow_mul, inv_mul_eq_iff_eq_mul, ← pow_succ]
    have hmem : t' ∈ normalizer (T : Set (centralizer {x})) :=
      mul_mem (inv_mem (Subgroup.pow_mem _ hTx 2)) (Subgroup.pow_mem _ hTy 3)
    have hmem2 := inv_mem (Subgroup.pow_mem _ hmem d)
    refine ⟨(t' ^ d)⁻¹ * u * (t' ^ d)⁻¹⁻¹, (Subgroup.mem_normalizer_iff.mp hmem2 u).mp hu, ?_⟩
    push_cast
    rw [ht']; group
  have hTP : ∀ u ∈ T, (u : G) • P = P := by
    intro u _
    rw [Sylow.smul_eq_iff_mem_normalizer]
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨k, rfl⟩
    have h1 : Commute (u : G) x := Subgroup.mem_centralizer_singleton_iff.mp u.property
    exact (h1.zpow_right k).symm
  let T' : Subgroup G := T.map (centralizer {x}).subtype
  have hT'2 : IsPGroup 2 T' := hT2.map _
  have hP' : P ∈ fixedPoints T' (Sylow 5 G) := by
    rintro ⟨_, u, hu, rfl⟩; exact hTP u hu
  obtain ⟨Q, hQ, hQP⟩ : ∃ Q ∈ fixedPoints T' (Sylow 5 G), Q ≠ P := by
    have h1 := hT'2.card_modEq_card_fixedPoints (Sylow 5 G)
    rw [h36] at h1
    have : Nonempty (fixedPoints T' (Sylow 5 G)) := ⟨⟨P, hP'⟩⟩
    have h2 : 0 < Nat.card (fixedPoints T' (Sylow 5 G)) := Nat.card_pos
    have h3 : 1 < Nat.card (fixedPoints T' (Sylow 5 G)) := by
      have : 36 % 2 = Nat.card (fixedPoints T' (Sylow 5 G)) % 2 := h1
      omega
    have h4 := Finite.one_lt_card_iff_nontrivial.mp h3
    obtain ⟨Q, hQ⟩ := exists_ne (⟨P, hP'⟩ : fixedPoints T' (Sylow 5 G))
    exact ⟨Q.1, Q.2, fun h => hQ (Subtype.ext h)⟩
  apply hT1
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  apply faithful (by omega)
  intro R
  by_cases hR : R = P
  · rw [hR]; exact hTP u hu
  · obtain ⟨d, rfl⟩ := htrans Q R hQP hR
    obtain ⟨v, hv, huv⟩ := hTt d u hu
    rw [smul_smul, huv, ← smul_smul]
    congr 1
    exact hQ ⟨v, v, hv, rfl⟩

end Main

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro S _ _ _ hG s
  exact OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2.no_35 hG s
