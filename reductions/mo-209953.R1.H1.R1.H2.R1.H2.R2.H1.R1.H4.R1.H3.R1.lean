import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1
import Mathlib

/-!
# Centralizer orders in a simple group of order 20160

Let `x` have order 5 and let `N` be the normalizer of its subgroup.

* Centralizer orders 90 and 180 give 56 Sylow 5-subgroups. An element of order 3 that commutes with
  `x` fixes 11, 26 or 41 of them, and this number divides the group order (`no_three`).
* Orders 40 and 80 give a subgroup of index 21 that contains `N` (`exists_index`). For orders 240
  and 480 the group `N` has index 21. The action on 21 cosets is by even permutations. So an
  involution that commutes with `x` has one fixed point, and a Sylow 2-subgroup of the centralizer
  acts freely on 20 points (`no_eight`).
* Order 30 gives an element `z` of order 3 whose subgroup has a normalizer of order 360 (`thirty`).
  An involution of the centralizer commutes with `z` (`H1`) or inverts it (`H2`).

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1

open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1 (perm_injective not_comm index_ge sylow_data)

open MulAction

section Main

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

omit [IsSimpleGroup G] in
/-- An element of order prime to 4 that fixes a Sylow 5-subgroup `Q` of order 5 centralizes it. -/
theorem le_centralizer_of_fix [Fact (Nat.Prime 5)] (y : G) (hy : (orderOf y).Coprime 4) (Q : Sylow 5 G)
    (hQ : Nat.card Q = 5) (h : y • Q = Q) : (Q : Subgroup G) ≤ centralizer {y} := by
  have hyN : y ∈ normalizer ((Q : Subgroup G) : Set G) := Sylow.smul_eq_iff_mem_normalizer.mp h
  have hcyc : IsCyclic Q := isCyclic_of_prime_card hQ
  let y' : normalizer ((Q : Subgroup G) : Set G) := ⟨y, hyN⟩
  have hy' : orderOf y' = orderOf y := by rw [← Subgroup.orderOf_coe]
  have h1 : orderOf ((Q : Subgroup G).normalizerMonoidHom y') ∣ orderOf y := by
    rw [← hy']; exact orderOf_map_dvd _ _
  have h2 : orderOf ((Q : Subgroup G).normalizerMonoidHom y') ∣ 4 := by
    have := orderOf_dvd_natCard ((Q : Subgroup G).normalizerMonoidHom y')
    rwa [IsCyclic.card_mulAut, show Nat.card (Q : Subgroup G) = 5 from hQ,
      Nat.totient_prime (by norm_num)] at this
  have h3 : (Q : Subgroup G).normalizerMonoidHom y' = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hy h1 h2)
  have h4 : y' ∈ (Q : Subgroup G).normalizerMonoidHom.ker := h3
  rw [normalizerMonoidHom_ker, Subgroup.mem_subgroupOf] at h4
  intro q hq
  exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp h4 q hq)

omit [IsSimpleGroup G] in
/-- The Sylow 5-subgroups fixed by `y` correspond to those of the centralizer of `y`. -/
theorem card_fix [Fact (Nat.Prime 5)] (y : G) (hy : (orderOf y).Coprime 4)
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


theorem setup (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) :
    ∃ e : ℕ, (e = 2 ∨ e = 4) ∧ Nat.card (Sylow 5 G) % 5 = 1 ∧ 8 ≤ Nat.card (Sylow 5 G) ∧
      Nat.card (centralizer {x}) * e * Nat.card (Sylow 5 G) = 20160 ∧
      (∀ Q : Sylow 5 G, Nat.card Q = 5) ∧
      ∃ P : Sylow 5 G, (P : Subgroup G) = zpowers x ∧ ∀ Q : Sylow 5 G, x • Q = Q → Q = P := by
  have hnc := not_comm hG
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
  have hX : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index :=
    P.card_eq_index_normalizer
  rw [← hX] at hn hi hcard
  refine ⟨e, he2, hn, hi, hcard, hS, P, rfl, ?_⟩
  intro Q hQ
  have hpg : IsPGroup 5 (zpowers x) := P.isPGroup'
  have h1 : zpowers x ≤ Q := by
    rw [← hpg.sylow_mem_fixedPoints_iff]
    intro g
    exact (Subgroup.zpowers_le.mpr (show x ∈ stabilizer G Q from hQ)) g.property
  apply Sylow.ext
  exact (Subgroup.eq_of_le_of_card_ge h1 (by rw [hcx]; exact (hS Q).le)).symm

/-- If there are 56 Sylow 5-subgroups, no element of order 3 commutes with an element of order 5. -/
theorem no_three (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x y : G) (hx : orderOf x = 5)
    (hy : orderOf y = 3) (hxy : x * y = y * x) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5) :
    Nat.card (Sylow 5 G) ≠ 56 := by
  intro h56
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hy5 : 5 ∣ Nat.card (centralizer {y}) := by
    have := orderOf_dvd_natCard (⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hxy⟩ :
      centralizer {y})
    rwa [← Subgroup.orderOf_coe, hx] at this
  have hF := card_fix y (by rw [hy]; norm_num) hy5 hS
  have hF1 : Nat.card {Q : Sylow 5 G // y • Q = Q} % 5 = 1 := by
    rw [hF]; exact card_sylow_modEq_one 5 _
  have hF3 : Nat.card {Q : Sylow 5 G // y • Q = Q} ∣ 20160 := by
    rw [hF, ← hG]
    exact ((default : Sylow 5 (centralizer {y})).card_dvd_index.trans
      (Subgroup.index_dvd_card _)).trans (Subgroup.card_subgroup_dvd_card _)
  have hF2 : Nat.card (Sylow 5 G) % 3 = Nat.card {Q : Sylow 5 G // y • Q = Q} % 3 := by
    have hpg : IsPGroup 3 (zpowers y) :=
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
  rw [h56] at hF2 hF4
  generalize Nat.card {Q : Sylow 5 G // y • Q = Q} = F at *
  have key : ∀ F : Fin 56, F.1 % 5 = 1 → 56 % 3 = F.1 % 3 → ¬ F.1 ∣ 20160 := by decide +kernel
  exact key ⟨F, hF4⟩ hF1 hF2 hF3


omit [IsSimpleGroup G] in
theorem mem_norm (D : Subgroup G) (g : G) (h : ∀ d ∈ D, g * d * g⁻¹ ∈ D) :
    g ∈ normalizer (D : Set G) := by
  have h1 : D.map (MulAut.conj g).toMonoidHom = D := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨d, hd, rfl⟩; exact h d hd
    · exact (Nat.card_congr (D.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).le
  rw [Subgroup.mem_normalizer_iff]
  intro d
  refine ⟨h d, fun hd => ?_⟩
  rw [← h1] at hd
  obtain ⟨d', hd', he⟩ := hd
  have : g * d' * g⁻¹ = g * d * g⁻¹ := he
  rwa [← mul_left_cancel (mul_right_cancel this)]

omit [IsSimpleGroup G] in
/-- On the cosets of a subgroup that contains the normalizer of `⟨x⟩`, the element `x` has only
one fixed point. -/
theorem fix_unique (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5) [Fact (Nat.Prime 5)] (x : G)
    (hx : orderOf x = 5) (H : Subgroup G) (hH : normalizer (zpowers x : Set G) ≤ H) (q : G ⧸ H)
    (hq : x • q = q) : q = ((1 : G) : G ⧸ H) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have h1 : g⁻¹ * x * g ∈ H := by
    have h2 : ((x * g : G) : G ⧸ H) = (g : G ⧸ H) := hq
    have h3 := H.inv_mem (QuotientGroup.eq.mp h2)
    simpa [mul_assoc] using h3
  have hxH : x ∈ H := hH (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
  have syl : ∀ a : H, orderOf a = 5 → ∃ Q : Sylow 5 H, (Q : Subgroup H) = zpowers a := by
    intro a ha
    have hp : IsPGroup 5 (zpowers a) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha, pow_one])
    obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
    refine ⟨Q, (Subgroup.eq_of_le_of_card_ge hQ ?_).symm⟩
    obtain ⟨R, hR⟩ := (Q.isPGroup'.map H.subtype).exists_le_sylow
    have h4 := Subgroup.card_le_of_le hR
    have h5 : Nat.card ((Q : Subgroup H).map H.subtype) = Nat.card Q :=
      (Nat.card_congr ((Q : Subgroup H).equivMapOfInjective _ H.subtype_injective).toEquiv).symm
    rw [h5] at h4
    rw [Nat.card_zpowers, ha]
    exact h4.trans (hS R).le
  obtain ⟨Q, hQ⟩ := syl ⟨x, hxH⟩ (by rw [← Subgroup.orderOf_coe]; exact hx)
  obtain ⟨R, hR⟩ := syl ⟨g⁻¹ * x * g, h1⟩ (by
    rw [← Subgroup.orderOf_coe]
    have : g⁻¹ * x * g = MulAut.conj g⁻¹ x := by simp
    change orderOf (g⁻¹ * x * g) = 5
    rw [this, MulEquiv.orderOf_eq]; exact hx)
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H R Q
  have h6 : h * ⟨g⁻¹ * x * g, h1⟩ * h⁻¹ ∈ (Q : Subgroup H) := by
    rw [← hh]
    exact ⟨⟨g⁻¹ * x * g, h1⟩, by
      change _ ∈ (R : Subgroup H)
      rw [hR]; exact Subgroup.mem_zpowers _, rfl⟩
  rw [hQ] at h6
  obtain ⟨k, hk⟩ := h6
  have h7 : x ^ k = (h * g⁻¹) * x * (h * g⁻¹)⁻¹ := by
    have := congrArg Subtype.val hk
    push_cast at this
    rw [show x ^ k = h * (g⁻¹ * x * g) * (h : G)⁻¹ from this]; group
  have h8 : (h : G) * g⁻¹ ∈ normalizer (zpowers x : Set G) := by
    apply mem_norm
    rintro _ ⟨j, rfl⟩
    refine ⟨k * j, ?_⟩
    change x ^ (k * j) = (h * g⁻¹) * x ^ j * (h * g⁻¹)⁻¹
    rw [zpow_mul, h7, conj_zpow]
  have h9 := H.mul_mem (H.inv_mem h.property) (hH h8)
  rw [inv_mul_cancel_left] at h9
  exact QuotientGroup.eq.mpr (by simpa using H.inv_mem h9)

omit [Finite G] in
/-- A finite nonabelian simple group acts on cosets by even permutations. -/
theorem sign_one (hG : Nat.card G = 20160) {Y : Type*} [Fintype Y] [DecidableEq Y] [MulAction G Y]
    (g : G) : Equiv.Perm.sign (MulAction.toPermHom G Y g) = 1 := by
  let f : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G Y)
  have hg : g ∈ f.ker := by
    rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with hb | ht
    · exfalso
      have h1 := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hb)
      rw [hG, Nat.card_eq_fintype_card, Fintype.card_units_int] at h1
      omega
    · rw [ht]; exact Subgroup.mem_top g
  exact hg

/-- The number of points moved by an even involution is a multiple of 4. -/
theorem four_dvd {Y : Type*} [Fintype Y] [DecidableEq Y] (s : Equiv.Perm Y) (h2 : orderOf s = 2)
    (hs : Equiv.Perm.sign s = 1) : 4 ∣ s.support.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := s) (by rw [h2]; norm_num)
  have h3 := Equiv.Perm.sum_cycleType s
  have h4 := Equiv.Perm.sign_of_cycleType s
  rw [hn, h2, Multiset.sum_replicate, smul_eq_mul] at h3
  rw [hn, h2, Multiset.sum_replicate, Multiset.card_replicate, hs, smul_eq_mul] at h4
  have h5 : Even ((n + 1) * 2 + (n + 1)) := by
    by_contra ho
    rw [(Nat.not_even_iff_odd.mp ho).neg_one_pow] at h4
    exact absurd h4 (by decide)
  rw [← h3]
  obtain ⟨k, hk⟩ := h5
  omega

/-- An involution that commutes with `x` moves a multiple of 4 cosets and fixes 1 modulo 5. -/
theorem inv_count (hG : Nat.card G = 20160) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5)
    [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) (H : Subgroup G)
    (hH : normalizer (zpowers x : Set G) ≤ H) (hHt : H ≠ ⊤) (w : G) (hw : orderOf w = 2)
    (hc : Commute w x) :
    ∃ m, 4 ∣ m ∧ m ≠ 0 ∧ m + Nat.card {q : G ⧸ H // w • q = q} = H.index ∧
      Nat.card {q : G ⧸ H // w • q = q} % 5 = 1 ∧ w • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
  classical
  have hYf := Fintype.ofFinite (G ⧸ H)
  have hY : Fintype.card (G ⧸ H) = H.index := by rw [← Nat.card_eq_fintype_card]; rfl
  have hinj := perm_injective H hHt
  let o : G ⧸ H := ((1 : G) : G ⧸ H)
  have hxo : x • o = o := by
    have hxH : x ∈ H := hH (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
    change ((x * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hxH)
  have hfix := fix_unique hS x hx H hH
  let s := MulAction.toPermHom G (G ⧸ H) w
  have hs : orderOf s = 2 := by rw [orderOf_injective _ hinj]; exact hw
  have h4 := four_dvd s hs (sign_one hG w)
  have hsupp : s.support.card + Nat.card {q : G ⧸ H // w • q = q} = H.index := by
    have h5 : s.support = Finset.univ.filter (fun q => ¬ w • q = q) := by
      ext q; simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    rw [h5, Nat.card_eq_fintype_card, Fintype.card_subtype, add_comm,
      Finset.card_filter_add_card_filter_not, Finset.card_univ, hY]
  let actx : MulAction (zpowers x) {q : G ⧸ H // w • q = q} :=
    { smul := fun g q => ⟨(g : G) • q.1, by
        have hcg : Commute w (g : G) := by
          obtain ⟨_, k, rfl⟩ := g; exact hc.zpow_right k
        rw [smul_smul, hcg.eq, ← smul_smul, q.2]⟩
      one_smul := fun q => Subtype.ext (one_smul G q.1)
      mul_smul := fun a b q => Subtype.ext (mul_smul (a : G) (b : G) q.1) }
  have hpg : IsPGroup 5 (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have hwo : w • o = o := by
    apply hfix; rw [smul_smul, ← hc.eq, ← smul_smul, hxo]
  have h6 := hpg.card_modEq_card_fixedPoints {q : G ⧸ H // w • q = q}
  have h7 : Nat.card (fixedPoints (zpowers x) {q : G ⧸ H // w • q = q}) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨⟨o, hwo⟩, ?_⟩⟩⟩
    · apply Subtype.ext; apply Subtype.ext
      have ha := congrArg Subtype.val (a.2 ⟨x, Subgroup.mem_zpowers x⟩)
      have hb := congrArg Subtype.val (b.2 ⟨x, Subgroup.mem_zpowers x⟩)
      exact (hfix _ ha).trans (hfix _ hb).symm
    · rintro ⟨_, k, rfl⟩
      exact Subtype.ext (Subgroup.zpow_mem (stabilizer G o) hxo k)
  rw [h7] at h6
  have h8 : Nat.card {q : G ⧸ H // w • q = q} % 5 = 1 := h6
  have h9 : s.support.card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff] at h
    rw [h, orderOf_one] at hs; omega
  exact ⟨_, h4, h9, hsupp, h8, hwo⟩

/-- If there is a subgroup of index 21 that contains the normalizer of `⟨x⟩`, then 8 does not
divide the order of the centralizer of `x`. -/
theorem no_eight (hG : Nat.card G = 20160) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5)
    [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) (H : Subgroup G)
    (hH : normalizer (zpowers x : Set G) ≤ H) (h21 : H.index = 21) :
    ¬ 8 ∣ Nat.card (centralizer {x}) := by
  classical
  intro h8
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hYf := Fintype.ofFinite (G ⧸ H)
  have hY : Fintype.card (G ⧸ H) = 21 := by rw [← Nat.card_eq_fintype_card]; exact h21
  have hHt : H ≠ ⊤ := by rintro rfl; rw [Subgroup.index_top] at h21; omega
  let o : G ⧸ H := ((1 : G) : G ⧸ H)
  have hxo : x • o = o := by
    have hxH : x ∈ H := hH (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
    change ((x * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hxH)
  have hfix := fix_unique hS x hx H hH
  -- an involution that commutes with `x` fixes only `o`
  have inv : ∀ w : G, orderOf w = 2 → Commute w x → ∀ q : G ⧸ H, w • q = q → q = o := by
    intro w hw hc q hq
    obtain ⟨m, h1, h2, h3, h4, hwo⟩ := inv_count hG hS x hx H hH hHt w hw hc
    rw [h21] at h3
    have h10 : Nat.card {q : G ⧸ H // w • q = q} = 1 := by omega
    have := (Nat.card_eq_one_iff_unique.mp h10).1
    exact congrArg Subtype.val (this.elim ⟨q, hq⟩ ⟨o, hwo⟩)
  let S : Sylow 2 (centralizer {x}) := default
  have hS8 : 2 ^ 3 ∣ Nat.card S := S.pow_dvd_card_of_pow_dvd_card h8
  have hcS : ∀ u : S, Commute ((u : centralizer {x}) : G) x := fun u =>
    Subgroup.mem_centralizer_singleton_iff.mp (u : centralizer {x}).property
  let K : Subgroup G := (S : Subgroup (centralizer {x})).map (centralizer {x}).subtype
  have hK8 : 8 ∣ Nat.card K := by
    have : Nat.card K = Nat.card S := (Nat.card_congr
      ((S : Subgroup (centralizer {x})).equivMapOfInjective _
        (centralizer {x}).subtype_injective).toEquiv).symm
    rw [this]; exact hS8
  have hKp : IsPGroup 2 K := S.isPGroup'.map _
  have hKc : ∀ u ∈ K, Commute u x := by
    rintro _ ⟨u, hu, rfl⟩; exact hcS ⟨u, hu⟩
  have hKo : ∀ u ∈ K, u • o = o := by
    intro u hu
    apply hfix; rw [smul_smul, ← (hKc u hu).eq, ← smul_smul, hxo]
  have hKf : ∀ u ∈ K, u ≠ 1 → ∀ q : G ⧸ H, u • q = q → q = o := by
    intro u hu hu1 q hq
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hKp) ⟨u, hu⟩
    rw [← Subgroup.orderOf_coe] at hk
    change orderOf u = 2 ^ k at hk
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [pow_zero, orderOf_eq_one_iff] at hk; exact hu1 hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hw : orderOf (u ^ 2 ^ j) = 2 := by
      rw [orderOf_pow_of_dvd (by positivity) (by rw [hk]; exact pow_dvd_pow 2 (Nat.le_succ j)), hk,
        Nat.succ_eq_add_one, pow_succ, Nat.mul_div_cancel_left _ (by positivity)]
    exact inv _ hw ((hKc u hu).pow_left _) q (Subgroup.pow_mem (stabilizer G q) hq _)
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (orbitRel.Quotient K (G ⧸ H))
  have hB := sum_card_fixedBy_eq_card_orbits_mul_card_group K (G ⧸ H)
  have h1 : ∀ g : K, Fintype.card (fixedBy (G ⧸ H) g) = 1 + if g = 1 then 20 else 0 := by
    intro g
    split_ifs with hg
    · subst hg
      rw [← Nat.card_eq_fintype_card, fixedBy_one_eq_univ, Nat.card_univ,
        Nat.card_eq_fintype_card, hY]
    · rw [Fintype.card_eq_one_iff]
      exact ⟨⟨o, hKo g g.2⟩, fun q => Subtype.ext
        (hKf g g.2 (fun h => hg (Subtype.ext h)) q.1 q.2)⟩
  rw [Finset.sum_congr rfl (fun g _ => h1 g), Finset.sum_add_distrib, Finset.sum_ite_eq'] at hB
  simp only [Finset.sum_const, Finset.card_univ, Finset.mem_univ, if_true, smul_eq_mul,
    mul_one] at hB
  rw [← Nat.card_eq_fintype_card (α := K)] at hB
  have h20 : Nat.card K ∣ 20 := by
    rw [← Nat.dvd_add_right (dvd_refl (Nat.card K)), hB]
    exact Dvd.intro_left _ rfl
  exact absurd (hK8.trans h20) (by norm_num)

/-- If the normalizer of `⟨x⟩` has order 160 and the centralizer order is a multiple of 8, there
is a subgroup of index 21 that contains the normalizer. -/
theorem exists_index (hG : Nat.card G = 20160) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5)
    [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5)
    (hN : Nat.card (normalizer (zpowers x : Set G)) = 160) (s : ℕ) (hs8 : 8 ≤ s)
    (hs : Nat.card (centralizer {x}) = s * 5) (hs2 : ∃ k, s = 2 ^ k) :
    ∃ H : Subgroup G, normalizer (zpowers x : Set G) ≤ H ∧ H.index = 21 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let N : Subgroup G := normalizer (zpowers x : Set G)
  let C : Subgroup G := centralizer {x}
  have hxC : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hxN : x ∈ N := Subgroup.le_normalizer (Subgroup.mem_zpowers x)
  obtain ⟨k, hk⟩ := hs2
  have hcop : Nat.Coprime s 5 := by
    rw [hk]; exact Nat.Coprime.pow_left k (by norm_num)
  let S : Sylow 2 C := default
  have hSc : Nat.card S = s := by
    apply Nat.dvd_antisymm
    · obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp S.isPGroup'
      have h1 : Nat.card S ∣ s * 5 := hs ▸ Subgroup.card_subgroup_dvd_card (S : Subgroup C)
      refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h1
      rw [show Nat.card S = 2 ^ j from hj]
      exact Nat.Coprime.pow_left j (by norm_num)
    · rw [hk]
      apply S.pow_dvd_card_of_pow_dvd_card
      rw [← hk]; exact ⟨5, hs⟩
  have hSn : (S : Subgroup C).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    rw [show Nat.card C = s * 5 from hs]
    have a8 : s ∣ Nat.card (normalizer ((S : Subgroup C) : Set C)) := by
      rw [← hSc]; exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
    have a5 : 5 ∣ Nat.card (normalizer ((S : Subgroup C) : Set C)) := by
      have hmem : (⟨x, hxC⟩ : C) ∈ normalizer ((S : Subgroup C) : Set C) := by
        apply Subgroup.centralizer_le_normalizer
        rw [Subgroup.mem_centralizer_iff]
        intro g _
        exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp g.property)
      have := orderOf_dvd_natCard (⟨_, hmem⟩ : normalizer ((S : Subgroup C) : Set C))
      rwa [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hx] at this
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop a8 a5
  let K : Subgroup G := (S : Subgroup C).map C.subtype
  have hKc : Nat.card K = s := by
    rw [← hSc]
    exact (Nat.card_congr ((S : Subgroup C).equivMapOfInjective _ C.subtype_injective).toEquiv).symm
  have hKp : IsPGroup 2 K := S.isPGroup'.map _
  have hKC : K ≤ C := Subgroup.map_subtype_le _
  have hKchar : ∀ u ∈ C, IsPGroup 2 (zpowers u) → u ∈ K := by
    intro u hu hp
    have hp' : IsPGroup 2 (zpowers (⟨u, hu⟩ : C)) := by
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hp
      apply IsPGroup.of_card (n := j)
      rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, ← Nat.card_zpowers]; exact hj
    obtain ⟨Q, hQ⟩ := hp'.exists_le_sylow
    have hQS : S = Q := by
      have h1 : (S : Subgroup C) ≤ Q := IsPGroup.le_sylow_of_normal S.isPGroup' Q
      apply Sylow.ext
      apply Subgroup.eq_of_le_of_card_ge h1
      exact (S.card_eq_multiplicity.trans Q.card_eq_multiplicity.symm).ge
    refine ⟨⟨u, hu⟩, ?_, rfl⟩
    change _ ∈ (S : Subgroup C)
    rw [hQS]; exact hQ (Subgroup.mem_zpowers _)
  have hKN : ∀ n ∈ N, ∀ u ∈ K, n * u * n⁻¹ ∈ K := by
    intro n hn u hu
    apply hKchar
    · have h1 : n⁻¹ * x * n⁻¹⁻¹ ∈ zpowers x :=
        (Subgroup.mem_normalizer_iff.mp (inv_mem hn) x).mp (Subgroup.mem_zpowers x)
      obtain ⟨j, hj⟩ := h1
      have h2 : Commute u (n⁻¹ * x * n⁻¹⁻¹) := by
        rw [← hj]
        exact (show Commute u x from
          Subgroup.mem_centralizer_singleton_iff.mp (hKC hu)).zpow_right j
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      calc n * u * n⁻¹ * x = n * (u * (n⁻¹ * x * n⁻¹⁻¹)) * n⁻¹ := by group
        _ = n * ((n⁻¹ * x * n⁻¹⁻¹) * u) * n⁻¹ := by rw [h2.eq]
        _ = x * (n * u * n⁻¹) := by group
    · obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf.mp hKp) ⟨u, hu⟩
      rw [← Subgroup.orderOf_coe] at hj
      apply IsPGroup.of_card (n := j)
      rw [Nat.card_zpowers, show n * u * n⁻¹ = MulAut.conj n u from rfl, MulEquiv.orderOf_eq]
      exact hj
  have hKleN : K ≤ N := by
    intro u hu
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact ((show Commute u x from
      Subgroup.mem_centralizer_singleton_iff.mp (hKC hu)).zpow_right j).eq.symm
  -- a Sylow 2-subgroup of the normalizer
  have hKNn : (K.subgroupOf N).Normal := ⟨fun a ha g => hKN g g.2 a ha⟩
  have hKNp : IsPGroup 2 (K.subgroupOf N) := hKp.comap_of_injective _ N.subtype_injective
  let V : Sylow 2 N := default
  have hKV : K.subgroupOf N ≤ V := IsPGroup.le_sylow_of_normal hKNp V
  let U : Subgroup G := (V : Subgroup N).map N.subtype
  have hUc : Nat.card U = 2 ^ 5 := by
    have h1 : Nat.card U = Nat.card V :=
      (Nat.card_congr ((V : Subgroup N).equivMapOfInjective _ N.subtype_injective).toEquiv).symm
    rw [h1]
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp V.isPGroup'
    have h2 : 2 ^ 5 ∣ Nat.card V := V.pow_dvd_card_of_pow_dvd_card (by
      rw [show Nat.card N = 160 from hN]; norm_num)
    have h3 : Nat.card V ∣ 2 ^ 5 * 5 := by
      have := Subgroup.card_subgroup_dvd_card (V : Subgroup N)
      rw [show Nat.card N = 160 from hN] at this
      exact this
    apply Nat.dvd_antisymm _ h2
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h3
    rw [show Nat.card V = 2 ^ j from hj]
    exact Nat.Coprime.pow_left j (by norm_num)
  have hUN : U ≤ N := Subgroup.map_subtype_le _
  have hKU : K ≤ U := fun u hu => ⟨⟨u, hKleN hu⟩, hKV hu, rfl⟩
  obtain ⟨T, hTc, hUT⟩ := Sylow.exists_subgroup_card_pow_succ (p := 2) (n := 5)
    (by rw [hG]; norm_num) hUc
  obtain ⟨t, htT, htN⟩ : ∃ t ∈ T, t ∉ N := by
    by_contra! h
    have h1 := Subgroup.card_dvd_of_le (show T ≤ N from h)
    rw [hTc, show Nat.card N = 160 from hN] at h1
    revert h1; decide
  have hi2 : (U.subgroupOf T).index = 2 := by
    have h1 := Subgroup.relIndex_mul_relIndex ⊥ U T bot_le hUT
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, hUc, hTc] at h1
    change U.relIndex T = 2
    omega
  have hUn : (U.subgroupOf T).Normal := Subgroup.normal_of_index_eq_two hi2
  have hconj : ∀ a ∈ T, ∀ u ∈ U, a * u * a⁻¹ ∈ U := fun a ha u hu =>
    hUn.conj_mem ⟨u, hUT hu⟩ hu ⟨a, ha⟩
  have htt : t * t ∈ U := Subgroup.mul_self_mem_of_index_two hi2 ⟨t, htT⟩
  let D : Subgroup G := K ⊓ K.comap (MulAut.conj t⁻¹).toMonoidHom
  have hD : ∀ d, d ∈ D ↔ d ∈ K ∧ t⁻¹ * d * t⁻¹⁻¹ ∈ K := fun d => Iff.rfl
  have hDb : D ≠ ⊥ := by
    intro hb
    let f : K × K → U := fun a => ⟨a.1 * (t * a.2 * t⁻¹),
      mul_mem (hKU a.1.2) (hconj t htT _ (hKU a.2.2))⟩
    have hf : Function.Injective f := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h1 : (a : G) * (t * b * t⁻¹) = a' * (t * b' * t⁻¹) := congrArg Subtype.val h
      have h2 : (a' : G)⁻¹ * a = t * (b' * (b : G)⁻¹) * t⁻¹ := by
        have : (a : G) = a' * (t * b' * t⁻¹) * (t * b * t⁻¹)⁻¹ := by rw [← h1]; group
        rw [this]; group
      have h3 : (a' : G)⁻¹ * a ∈ D := by
        rw [hD]
        refine ⟨mul_mem (inv_mem a'.2) a.2, ?_⟩
        rw [h2]
        have : t⁻¹ * (t * (b' * (b : G)⁻¹) * t⁻¹) * t⁻¹⁻¹ = b' * (b : G)⁻¹ := by group
        rw [this]
        exact mul_mem b'.2 (inv_mem b.2)
      rw [hb, Subgroup.mem_bot] at h3
      have h4 : (a : G) = a' := (inv_mul_eq_one.mp h3).symm
      have h5 : (b : G) = b' := by
        rw [h4] at h1
        exact mul_left_cancel (mul_right_cancel (mul_left_cancel h1))
      exact Prod.ext (Subtype.ext h4) (Subtype.ext h5)
    have h1 := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, hKc, hUc] at h1
    have := Nat.mul_le_mul hs8 hs8
    omega
  have hUD : U ≤ normalizer (D : Set G) := by
    intro u hu
    apply mem_norm
    intro d hd
    rw [hD] at hd ⊢
    refine ⟨hKN u (hUN hu) d hd.1, ?_⟩
    have h1 := hKN _ (hUN (hconj t⁻¹ (inv_mem htT) u hu)) _ hd.2
    have : t⁻¹ * u * t⁻¹⁻¹ * (t⁻¹ * d * t⁻¹⁻¹) * (t⁻¹ * u * t⁻¹⁻¹)⁻¹ =
      t⁻¹ * (u * d * u⁻¹) * t⁻¹⁻¹ := by group
    rwa [this] at h1
  have htD : t ∈ normalizer (D : Set G) := by
    apply mem_norm
    intro d hd
    rw [hD] at hd ⊢
    constructor
    · have h1 := hKN _ (hUN htt) _ hd.2
      have : t * t * (t⁻¹ * d * t⁻¹⁻¹) * (t * t)⁻¹ = t * d * t⁻¹ := by group
      rwa [this] at h1
    · have : t⁻¹ * (t * d * t⁻¹) * t⁻¹⁻¹ = d := by group
      rw [this]; exact hd.1
  have hxD : x ∈ normalizer (D : Set G) := by
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    intro d hd
    exact Subgroup.mem_centralizer_singleton_iff.mp (hKC ((hD d).mp hd).1)
  have hNH : N ≤ normalizer (D : Set G) := by
    have h1 : 2 ^ 5 ∣ Nat.card (N ⊓ normalizer (D : Set G) : Subgroup G) := by
      rw [← hUc]; exact Subgroup.card_dvd_of_le (le_inf hUN hUD)
    have h2 : 5 ∣ Nat.card (N ⊓ normalizer (D : Set G) : Subgroup G) := by
      have := orderOf_dvd_natCard
        (⟨x, hxN, hxD⟩ : (N ⊓ normalizer (D : Set G) : Subgroup G))
      rwa [← Subgroup.orderOf_coe, hx] at this
    have h3 : 2 ^ 5 * 5 ∣ Nat.card (N ⊓ normalizer (D : Set G) : Subgroup G) :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h2
    have h4 : N ⊓ normalizer (D : Set G) = N := by
      apply Subgroup.eq_of_le_of_card_ge inf_le_left
      rw [show Nat.card N = 160 from hN]
      exact Nat.le_of_dvd Nat.card_pos h3
    exact inf_eq_left.mp h4
  refine ⟨normalizer (D : Set G), hNH, ?_⟩
  have hNi : N.index = 126 := by
    have := N.card_mul_index
    rw [show Nat.card N = 160 from hN, hG] at this; omega
  have hHt : normalizer (D : Set G) ≠ ⊤ := by
    intro h
    have hn : D.Normal := Subgroup.normalizer_eq_top_iff.mp h
    rcases hn.eq_bot_or_eq_top with h | h
    · exact hDb h
    · have h1 : D ≤ N := inf_le_left.trans hKleN
      have h2 := Subgroup.card_le_of_le h1
      rw [h, Subgroup.card_top, hG, show Nat.card N = 160 from hN] at h2
      omega
  have h8 := index_ge hG _ hHt
  have hdvd : (normalizer (D : Set G)).index ∣ 126 := hNi ▸ Subgroup.index_dvd_of_le hNH
  have hne : (normalizer (D : Set G)).index ≠ 126 := by
    intro h
    apply htN
    have h1 : N = normalizer (D : Set G) := by
      apply Subgroup.eq_of_le_of_card_ge hNH
      have h2 := (normalizer (D : Set G)).card_mul_index
      have h3 := N.card_mul_index
      rw [h] at h2
      rw [hNi] at h3
      omega
    rw [h1]; exact htD
  have hmod : (normalizer (D : Set G)).index % 5 = 1 := by
    have hpg : IsPGroup 5 (zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
    have h1 := hpg.card_modEq_card_fixedPoints (G ⧸ normalizer (D : Set G))
    have hxo : x • ((1 : G) : G ⧸ normalizer (D : Set G)) = ((1 : G) : G ⧸ _) :=
      QuotientGroup.eq.mpr (by simpa using inv_mem hxD)
    have h7 : Nat.card (fixedPoints (zpowers x) (G ⧸ normalizer (D : Set G))) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => ?_⟩, ⟨⟨((1 : G) : G ⧸ _), ?_⟩⟩⟩
      · apply Subtype.ext
        exact (fix_unique hS x hx _ hNH _ (a.2 ⟨x, Subgroup.mem_zpowers x⟩)).trans
          (fix_unique hS x hx _ hNH _ (b.2 ⟨x, Subgroup.mem_zpowers x⟩)).symm
      · rintro ⟨_, k, rfl⟩
        exact Subgroup.zpow_mem (stabilizer G _) hxo k
    rw [h7] at h1
    exact h1
  have key : ∀ i ∈ Nat.divisors 126, 8 ≤ i → i ≠ 126 → i % 5 = 1 → i = 21 := by decide +kernel
  exact key _ (Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩) h8 hne hmod

omit [IsSimpleGroup G] in
/-- The index of a subgroup that contains the normalizer of `⟨x⟩` is 1 modulo 5. -/
theorem index_mod (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5) [Fact (Nat.Prime 5)] (x : G)
    (hx : orderOf x = 5) (H : Subgroup G) (hH : normalizer (zpowers x : Set G) ≤ H) :
    H.index % 5 = 1 := by
  have hpg : IsPGroup 5 (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have h1 := hpg.card_modEq_card_fixedPoints (G ⧸ H)
  have hxH : x ∈ H := hH (Subgroup.le_normalizer (Subgroup.mem_zpowers x))
  have hxo : x • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ _) :=
    QuotientGroup.eq.mpr (by simpa using inv_mem hxH)
  have h7 : Nat.card (fixedPoints (zpowers x) (G ⧸ H)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨((1 : G) : G ⧸ _), ?_⟩⟩⟩
    · apply Subtype.ext
      exact (fix_unique hS x hx _ hH _ (a.2 ⟨x, Subgroup.mem_zpowers x⟩)).trans
        (fix_unique hS x hx _ hH _ (b.2 ⟨x, Subgroup.mem_zpowers x⟩)).symm
    · rintro ⟨_, k, rfl⟩
      exact Subgroup.zpow_mem (stabilizer G _) hxo k
  rw [h7] at h1
  exact h1

/-- If the centralizer of `x` has order 30, an element `z` of order 3 in it generates a subgroup
whose normalizer has order 360 and contains the normalizer of `⟨x⟩`. -/
theorem thirty (hG : Nat.card G = 20160) (hS : ∀ Q : Sylow 5 G, Nat.card Q = 5)
    [Fact (Nat.Prime 5)] (x z w : G) (hx : orderOf x = 5) (hz : orderOf z = 3)
    (hw : orderOf w = 2) (hxz : Commute x z) (hwx : Commute w x)
    (hc : Nat.card (centralizer {x}) = 30) (hn : Nat.card (Sylow 5 G) = 336)
    (hX : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index) :
    normalizer (zpowers x : Set G) ≤ normalizer (zpowers z : Set G) ∧
      Nat.card (normalizer (zpowers z : Set G)) = 360 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let C : Subgroup G := centralizer {x}
  have hxC : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hzC : z ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr hxz.symm
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  have hchar : ∀ u ∈ C, u ^ 3 = 1 → u ∈ zpowers z := by
    intro u hu hu3
    let a : C := ⟨x * z, mul_mem hxC hzC⟩
    have ha : orderOf a = 15 := by
      rw [← Subgroup.orderOf_coe]
      change orderOf (x * z) = 15
      rw [hxz.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hz]; norm_num), hx, hz]
    have hi : (zpowers a).index = 2 := by
      have := (zpowers a).card_mul_index
      rw [Nat.card_zpowers, ha, show Nat.card C = 30 from hc] at this
      omega
    have h1 := Subgroup.mul_self_mem_of_index_two hi (⟨u, hu⟩ * ⟨u, hu⟩)
    obtain ⟨j, hj⟩ := h1
    have h2 : (x * z) ^ j = u := by
      have : (x * z) ^ j = u * u * (u * u) := congrArg Subtype.val hj
      rw [this]
      calc u * u * (u * u) = u ^ 3 * u := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = u := by rw [hu3, one_mul]
    refine ⟨j, ?_⟩
    have h3 : u ^ 10 = u := by
      calc u ^ 10 = (u ^ 3) ^ 3 * u := by group
        _ = u := by rw [hu3, one_pow, one_mul]
    have h4 : (x * z) ^ 10 = z := by
      rw [hxz.mul_pow]
      calc x ^ 10 * z ^ 10 = (x ^ 5) ^ 2 * ((z ^ 3) ^ 3 * z) := by group
        _ = z := by rw [hx5, hz3, one_pow, one_pow, one_mul, one_mul]
    change z ^ j = u
    rw [← h3, ← h2]
    conv_lhs => rw [← h4]
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hle : normalizer (zpowers x : Set G) ≤ normalizer (zpowers z : Set G) := by
    intro g hg
    have hgz : g * z * g⁻¹ ∈ zpowers z := by
      apply hchar
      · have h1 : g⁻¹ * x * g⁻¹⁻¹ ∈ zpowers x :=
          (Subgroup.mem_normalizer_iff.mp (inv_mem hg) x).mp (Subgroup.mem_zpowers x)
        obtain ⟨j, hj⟩ := h1
        have h2 : Commute z (g⁻¹ * x * g⁻¹⁻¹) := by rw [← hj]; exact hxz.symm.zpow_right j
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        calc g * z * g⁻¹ * x = g * (z * (g⁻¹ * x * g⁻¹⁻¹)) * g⁻¹ := by group
          _ = g * ((g⁻¹ * x * g⁻¹⁻¹) * z) * g⁻¹ := by rw [h2.eq]
          _ = x * (g * z * g⁻¹) := by group
      · rw [conj_pow, hz3, mul_one, mul_inv_cancel]
    apply mem_norm
    rintro _ ⟨j, rfl⟩
    change g * z ^ j * g⁻¹ ∈ _
    rw [← conj_zpow]; exact Subgroup.zpow_mem _ hgz j
  refine ⟨hle, ?_⟩
  let H : Subgroup G := normalizer (zpowers z : Set G)
  have hHt : H ≠ ⊤ := by
    intro h
    have hcz : Nat.card (zpowers z) = 3 := by rw [Nat.card_zpowers, hz]
    rcases (Subgroup.normalizer_eq_top_iff.mp h).eq_bot_or_eq_top with h | h
    · rw [h, Subgroup.card_bot] at hcz; omega
    · rw [h, Subgroup.card_top, hG] at hcz; omega
  have h9 : 3 ^ (1 + 1) ∣ Nat.card H :=
    Sylow.prime_pow_dvd_card_normalizer (by rw [hG]; norm_num)
      (by rw [Nat.card_zpowers, hz, pow_one])
  have hmul := H.card_mul_index
  rw [hG] at hmul
  have h8 := index_ge hG H hHt
  have hmod := index_mod hS x hx H hle
  have hdvd : H.index ∣ 336 := by
    rw [← hn, hX]; exact Subgroup.index_dvd_of_le hle
  have h16 : H.index ≠ 16 := by
    intro h
    obtain ⟨m, a1, a2, a3, a4, -⟩ := inv_count hG hS x hx H hle hHt w hw hwx
    rw [h] at a3; omega
  have key : ∀ i ∈ Nat.divisors 336, 8 ≤ i → i % 5 = 1 → i ≠ 16 → i = 56 ∨ i = 21 ∨ i = 336 := by
    decide +kernel
  obtain ⟨j, hj⟩ := h9
  change Nat.card H = 360
  rcases key _ (Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩) h8 hmod h16 with h | h | h <;>
    rw [h] at hmul <;> omega

/-- An element that normalizes a subgroup of order 3 centralizes or inverts it. -/
theorem fix_or_inv (z w : G) (hz : orderOf z = 3) (h : w * z * w⁻¹ ∈ zpowers z) :
    w * z = z * w ∨ w * z * w⁻¹ = z⁻¹ := by
  classical
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  obtain ⟨j, hj, hj2⟩ := (mem_zpowers_iff_mem_range_orderOf (x := z)).mp h |> Finset.mem_image.mp
  rw [Finset.mem_range, hz] at hj
  have hj3 : z ^ j = w * z * w⁻¹ := hj2
  interval_cases j
  · exfalso
    rw [pow_zero] at hj3
    have h1 : z = 1 := by
      calc z = w⁻¹ * (w * z * w⁻¹) * w := by group
        _ = 1 := by rw [← hj3]; group
    rw [h1, orderOf_one] at hz; omega
  · left
    rw [pow_one] at hj3
    calc w * z = w * z * w⁻¹ * w := by group
      _ = z * w := by rw [← hj3]
  · right
    rw [← hj3, eq_inv_iff_mul_eq_one, ← pow_succ, hz3]

end Main

/-- **Centralizer order 30, first case.** The involution commutes with the element of order 3. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    ∀ x z w : S, orderOf x = 5 → orderOf z = 3 → orderOf w = 2 → x * z = z * x → w * x = x * w →
      Nat.card (centralizer {x}) = 30 → Nat.card (normalizer (zpowers z : Set S)) = 360 →
      normalizer (zpowers x : Set S) ≤ normalizer (zpowers z : Set S) → w * z ≠ z * w

/-- **Centralizer order 30, second case.** The involution inverts the element of order 3. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Nat.card S = 20160 →
    ∀ x z w : S, orderOf x = 5 → orderOf z = 3 → orderOf w = 2 → x * z = z * x → w * x = x * w →
      Nat.card (centralizer {x}) = 30 → Nat.card (normalizer (zpowers z : Set S)) = 360 →
      normalizer (zpowers x : Set S) ≤ normalizer (zpowers z : Set S) → w * z * w⁻¹ ≠ z⁻¹

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1.H3 := by
  intro h1 h2 S _ _ _ hG x hx hmem
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨e, he, hn, hn8, hcard, hS, P, hP, hfix⟩ := setup hG x hx
  have hX : Nat.card (Sylow 5 S) = (normalizer (zpowers x : Set S)).index := by
    have h : (P : Set S) = (zpowers x : Set S) := congrArg (fun K : Subgroup S => (K : Set S)) hP
    rw [P.card_eq_index_normalizer, h]
  have hNi := (normalizer (zpowers x : Set S)).card_mul_index
  rw [← hX, hG] at hNi
  have hthree : 3 ∣ Nat.card (centralizer {x}) → ∃ y : S, orderOf y = 3 ∧ x * y = y * x := by
    intro h3
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {x}) 3 h3
    rw [← Subgroup.orderOf_coe] at hy
    exact ⟨y, hy, (Subgroup.mem_centralizer_singleton_iff.mp y.property).symm⟩
  have h56 : 3 ∣ Nat.card (centralizer {x}) → Nat.card (Sylow 5 S) ≠ 56 := by
    intro h3
    obtain ⟨y, hy, hxy⟩ := hthree h3
    exact no_three hG x y hx hy hxy hS
  have h160 : ∀ s, 8 ≤ s → (∃ k, s = 2 ^ k) → 8 ∣ s → Nat.card (centralizer {x}) = s * 5 →
      Nat.card (Sylow 5 S) ≠ 126 := by
    intro s hs8 hs2 hs hc h126
    rw [h126] at hNi
    obtain ⟨H, hH, h21⟩ := exists_index hG hS x hx (by omega) s hs8 hc hs2
    exact no_eight hG hS x hx H hH h21 (hc ▸ hs.mul_right 5)
  have h21 : Nat.card (Sylow 5 S) = 21 → ¬ 8 ∣ Nat.card (centralizer {x}) := fun h =>
    no_eight hG hS x hx _ le_rfl (hX ▸ h)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · obtain ⟨z, hz, hxz⟩ := hthree (by rw [h]; norm_num)
    obtain ⟨w', hw⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {x}) 2
      (by rw [h]; norm_num)
    rw [← Subgroup.orderOf_coe] at hw
    have hwx : (w' : S) * x = x * w' := Subgroup.mem_centralizer_singleton_iff.mp w'.property
    have h336 : Nat.card (Sylow 5 S) = 336 := by
      rw [h] at hcard; rcases he with rfl | rfl <;> omega
    obtain ⟨hle, h360⟩ := thirty hG hS x z w' hx hz hw hxz hwx h h336 hX
    have hwN : (w' : S) ∈ normalizer (zpowers x : Set S) := by
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨j, rfl⟩
      exact ((show Commute (w' : S) x from hwx).zpow_right j).eq.symm
    rcases fix_or_inv z w' hz ((Subgroup.mem_normalizer_iff.mp (hle hwN) z).mp
      (Subgroup.mem_zpowers z)) with h3 | h3
    · exact h1 S hG x z w' hx hz hw hxz hwx h h360 hle h3
    · exact h2 S hG x z w' hx hz hw hxz hwx h h360 hle h3
  · refine h160 8 (by norm_num) ⟨3, by norm_num⟩ (by norm_num) (by rw [h]) ?_
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h160 16 (by norm_num) ⟨4, by norm_num⟩ (by norm_num) (by rw [h]) ?_
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h56 (by rw [h]; norm_num) ?_
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h56 (by rw [h]; norm_num) ?_
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h21 ?_ (by rw [h]; norm_num)
    rw [h] at hcard; rcases he with rfl | rfl <;> omega
  · refine h21 ?_ (by rw [h]; norm_num)
    rw [h] at hcard; rcases he with rfl | rfl <;> omega

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1
