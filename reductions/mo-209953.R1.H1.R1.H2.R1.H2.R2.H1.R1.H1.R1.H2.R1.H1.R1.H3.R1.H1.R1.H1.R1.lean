import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
# Odd order: from the structure of one maximal subgroup to the pair

The existence of the pair of maximal subgroups `P U W₁`, `Q V W₂` is a consequence of a claim about
each maximal subgroup alone.

* `H1`: each maximal subgroup is a Frobenius group with nilpotent kernel or has the form `P U W`.
  This is the result of the local analysis (Bender and Glauberman, Sections 10 to 16) and of the
  elimination of the other types by characters.
* `H2`: for a maximal subgroup `P U W`, the normalizer of `U` is not contained in it.

Proved here:

* `all_frob`: not all maximal subgroups are Frobenius groups. If they are, each centralizer of an
  element of prime order is nilpotent, by descent on the prime.
* `T_notF`, `T_partner`: the maximal subgroup over `N(W)` is not a Frobenius group, and it is
  `Q V Z` with `Z = C_P(W)` and `C_Q(Z) = W`.
* `T_inf`: the two subgroups meet in `W Z`.
* `count`, `T_two`, `T_same`: at most two classes of maximal subgroups have the form `P U W`. The
  products of nontrivial elements of `Z` and `W` are a trivial intersection set, and its conjugates
  contain more than half of the group.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1 (card_P free_card card_sup card_PUW norm_eq)

/-- A nontrivial element of a group of prime order generates it. -/
theorem gen {G : Type*} [Group G] {r : ℕ} (hr : r.Prime) {x z : G} (hx : orderOf x = r)
    (hz : z ∈ zpowers x) (hz1 : z ≠ 1) : x ∈ zpowers z := by
  obtain ⟨n, rfl⟩ := hz
  have h1 : IsCoprime n (r : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    refine (Nat.Prime.coprime_iff_not_dvd hr).mpr fun h => hz1 ?_
    have h2 : (r : ℤ) ∣ n := Int.natCast_dvd.mpr h
    exact orderOf_dvd_iff_zpow_eq_one.mp (hx ▸ h2)
  obtain ⟨a, b, hab⟩ := h1
  refine ⟨a, ?_⟩
  change (x ^ n) ^ a = x
  rw [← zpow_mul, mul_comm, eq_sub_of_add_eq hab, zpow_sub, zpow_one, mul_comm b, zpow_mul,
    zpow_natCast, ← hx, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]

/-- Powers of `c ^ j * d` if `d` acts on `⟨c⟩` as the power `m`. -/
theorem pow_semi {G : Type*} [Group G] {c d : G} {m : ℕ} (h : d * c * d⁻¹ = c ^ m) (j n : ℕ) :
    (c ^ j * d) ^ n = c ^ (j * ∑ i ∈ Finset.range n, m ^ i) * d ^ n := by
  have h1 : ∀ n e : ℕ, d ^ n * c ^ e = c ^ (e * m ^ n) * d ^ n := by
    intro n
    induction n with
    | zero => intro e; simp
    | succ n ih =>
      intro e
      have h2 : d * c ^ e = c ^ (m * e) * d := by
        rw [pow_mul, ← h, conj_pow]; group
      rw [pow_succ, mul_assoc, h2, ← mul_assoc, ih, mul_assoc, ← pow_succ]
      congr 2; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_assoc, ← mul_assoc (d ^ n), h1, Finset.sum_range_succ, mul_assoc,
      ← pow_succ, ← mul_assoc, ← pow_add]
    congr 2; ring

/-- For an odd prime `r`, an `r`-group whose elements of order `r` lie in one subgroup of order `r`
is cyclic. -/
theorem uniq_cyc {G : Type*} [Group G] [Finite G] {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hG : IsPGroup r G) (x : G) (hxr : orderOf x = r) (hx : ∀ y : G, y ^ r = 1 → y ∈ zpowers x) :
    ∃ c : G, ∀ y, y ∈ zpowers c := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨c, hc⟩ := Finite.exists_max (fun g : G => orderOf g)
  refine ⟨c, fun y => ?_⟩
  by_contra hy
  have hlt : zpowers c < ⊤ := lt_top_iff_ne_top.mpr fun h => hy (h ▸ mem_top y)
  have hnil : Group.IsNilpotent G := hG.isNilpotent
  have hN := Group.normalizerCondition_of_isNilpotent _ hlt
  obtain ⟨d0, hd0, hd0c⟩ := SetLike.exists_of_lt hN
  -- an element `d` with `d ^ r ∈ ⟨c⟩`
  obtain ⟨d, hdN, hdc, hdr⟩ : ∃ d ∈ normalizer (zpowers c : Set G), d ∉ zpowers c ∧
      d ^ r ∈ zpowers c := by
    have hex : ∃ n, d0 ^ r ^ n ∈ zpowers c := by
      obtain ⟨k, hk⟩ := hG d0
      exact ⟨k, hk ▸ one_mem _⟩
    classical
    have h0 : Nat.find hex ≠ 0 := fun h => hd0c (by simpa [h] using Nat.find_spec hex)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨d0 ^ r ^ n, pow_mem hd0 _, Nat.find_min hex (by omega), ?_⟩
    rw [← pow_mul, ← pow_succ]
    simpa [hn] using Nat.find_spec hex
  have hfin : ∀ {z : G}, z ∈ zpowers c → ∃ n : ℕ, z = c ^ n := fun h => by
    obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.mpr h)
    exact ⟨n, hn.symm⟩
  obtain ⟨m, hm⟩ := hfin ((mem_normalizer_iff.mp hdN c).mp (mem_zpowers c))
  obtain ⟨s, hs⟩ := hfin hdr
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) c
  have hk0 : k ≠ 0 := by
    rintro rfl
    have h1 := hc d
    simp only [hk, pow_zero] at h1
    have h2 := orderOf_pos d
    exact hdc (by rw [orderOf_eq_one_iff.mp (le_antisymm h1 h2)]; exact one_mem _)
  -- `r` divides `s`
  have hrs : r ∣ s := by
    by_contra h
    have h1 : orderOf (d ^ r) = r ^ k := by
      rw [hs, Nat.Coprime.orderOf_pow, hk]
      rw [hk]; exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hr).mpr h)
    have h2 := hc d
    obtain ⟨l, hl⟩ := (IsPGroup.iff_orderOf.mp hG) d
    have h3 : l ≠ 0 := by
      rintro rfl
      rw [pow_zero, orderOf_eq_one_iff] at hl
      exact hdc (hl ▸ one_mem _)
    rw [orderOf_pow_of_dvd hr.ne_zero (hl ▸ dvd_pow_self r h3), hl] at h1
    simp only [hk, hl] at h2
    have h4 : r ^ l = r ^ k * r := by
      rw [← h1, Nat.div_mul_cancel (dvd_pow_self r h3)]
    have h5 : 0 < r ^ k := pow_pos hr.pos k
    have := hr.two_le
    nlinarith
  -- `m` is `1` modulo `r`
  have hm1 : (r : ℤ) ∣ (m : ℤ) - 1 := by
    have h1 : c ^ (m ^ r) = c := by
      have h2 : ∀ n, d ^ n * c * (d ^ n)⁻¹ = c ^ m ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ, mul_comm (m ^ n), pow_mul, ← hm, conj_pow, ← ih]; group
      rw [← h2, hs, ← pow_succ, pow_succ', mul_inv_cancel_right]
    have h3 : m ^ r ≡ 1 [MOD r ^ k] := by
      rw [← hk, ← pow_eq_pow_iff_modEq, pow_one, h1]
    have h4 : m ^ r ≡ 1 [MOD r] := h3.of_dvd (dvd_pow_self r hk0)
    have h5 : ((m : ZMod r)) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h4
      push_cast at this
      rwa [ZMod.pow_card] at this
    have h6 : (((m : ℤ) - 1 : ℤ) : ZMod r) = 0 := by push_cast; rw [h5, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h6
  -- the sum of the powers of `m` is `r` times a unit
  obtain ⟨e, he, her⟩ : ∃ e : ℕ, ∑ i ∈ Finset.range r, m ^ i = r * e ∧ e.Coprime r := by
    obtain ⟨t, ht⟩ := hm1
    have h1 : (r : ℤ) ^ 2 ∣ (∑ i ∈ Finset.range r, (m : ℤ) ^ i) - r := by
      have h2 : ∀ i : ℕ, (r : ℤ) ^ 2 ∣ (m : ℤ) ^ i - (1 + i * (r * t)) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          have h3 : (m : ℤ) ^ (i + 1) - (1 + ((i + 1 : ℕ) : ℤ) * (r * t)) =
              m * ((m : ℤ) ^ i - (1 + i * (r * t))) + r ^ 2 * (i * t * t) := by
            have : (m : ℤ) = 1 + r * t := by linarith
            rw [pow_succ, this]; push_cast; ring
          rw [h3]
          exact dvd_add (ih.mul_left _) (dvd_mul_right _ _)
      have h4 : (∑ i ∈ Finset.range r, (m : ℤ) ^ i) - r =
          ∑ i ∈ Finset.range r, ((m : ℤ) ^ i - (1 + i * (r * t))) +
            (∑ i ∈ Finset.range r, (i : ℤ)) * (r * t) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]; simp; ring
      obtain ⟨u, hu⟩ : ∃ u, r = 2 * u + 1 := hr.odd_of_ne_two hr2
      have h5 : (∑ i ∈ Finset.range r, (i : ℤ)) = r * u := by
        have h6 := Finset.sum_range_id_mul_two r
        have h7 : (∑ i ∈ Finset.range r, i) = r * u := by
          have : r - 1 = 2 * u := by omega
          rw [this] at h6; nlinarith
        rw [← Nat.cast_sum, h7, Nat.cast_mul]
      rw [h4, h5]
      exact dvd_add (Finset.dvd_sum fun i _ => h2 i) ⟨u * t, by ring⟩
    obtain ⟨w, hw⟩ := h1
    have h2 : (∑ i ∈ Finset.range r, (m : ℤ) ^ i) = r * (1 + r * w) := by linear_combination hw
    have h3 : r ∣ ∑ i ∈ Finset.range r, m ^ i := by
      have : (r : ℤ) ∣ ((∑ i ∈ Finset.range r, m ^ i : ℕ) : ℤ) := by push_cast; exact ⟨_, h2⟩
      exact_mod_cast this
    obtain ⟨e, he⟩ := h3
    refine ⟨e, he, ?_⟩
    have h4 : (r : ℤ) * e = r * (1 + r * w) := by rw [← h2]; exact_mod_cast he.symm
    have h5 : (e : ℤ) = 1 + r * w := mul_left_cancel₀ (by exact_mod_cast hr.ne_zero) h4
    refine ((Nat.Prime.coprime_iff_not_dvd hr).mpr fun h6 => ?_).symm
    have h7 : (r : ℤ) ∣ 1 := by
      have h8 : (r : ℤ) ∣ e := by exact_mod_cast h6
      rw [h5] at h8
      exact (dvd_add_left (dvd_mul_right _ _)).mp h8
    exact hr.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h7)
  -- choose `j`
  obtain ⟨s', rfl⟩ := hrs
  obtain ⟨j, hj⟩ : ∃ j : ℕ, r ^ k ∣ j * e + s' := by
    obtain ⟨j, hj⟩ := Nat.exists_mul_mod_eq_of_coprime (r ^ k * s' - s') (her.pow_right k)
      (pow_pos hr.pos k).ne'
    refine ⟨j, ?_⟩
    have h1 : e * j ≡ r ^ k * s' - s' [MOD r ^ k] := hj.2
    have h2 : s' ≤ r ^ k * s' := Nat.le_mul_of_pos_left _ (pow_pos hr.pos k)
    have h3 := h1.add_right s'
    rw [Nat.sub_add_cancel h2] at h3
    rw [mul_comm j]
    exact (Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))))
  have h1 : (c ^ j * d) ^ r = 1 := by
    rw [pow_semi hm, he, hs, ← pow_add]
    refine orderOf_dvd_iff_pow_eq_one.mp (hk ▸ (hj.mul_left r).trans (dvd_of_eq ?_))
    ring
  have h2 := hx _ h1
  -- `⟨c⟩` has an element of order `r`
  have h3 : c ^ r ^ (k - 1) ∈ zpowers x := by
    refine hx _ ?_
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0), ← hk, pow_orderOf_eq_one]
  have h4 : c ^ r ^ (k - 1) ≠ 1 := by
    intro h
    have h5 := orderOf_dvd_of_pow_eq_one h
    rw [hk] at h5
    have := (Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp h5
    omega
  have hz : c ^ j * d ∈ zpowers (c ^ r ^ (k - 1)) := zpowers_le.mpr (gen hr hxr h3 h4) h2
  have h5 := zpowers_le.mpr (pow_mem (mem_zpowers c) (r ^ (k - 1))) hz
  exact hdc ((mul_mem_cancel_left (pow_mem (mem_zpowers c) j)).mp h5)

/-- If `g` normalizes a cyclic `r`-group and centralizes an element of order `r` in it, then a
power of `g` of exponent `r ^ k` centralizes the group. -/
theorem cop {G : Type*} [Group G] [Finite G] {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (F : Subgroup G) (hF : IsPGroup r F) {x g : G} (hxF : x ∈ F) (hxr : orderOf x = r)
    (hx : ∀ y ∈ F, y ^ r = 1 → y ∈ zpowers x) (hg : g ∈ normalizer (F : Set G))
    (hgx : g * x = x * g) : ∃ k : ℕ, ∀ y ∈ F, g ^ r ^ k * y = y * g ^ r ^ k := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨⟨c, hcF⟩, hc⟩ := uniq_cyc hr hr2 hF ⟨x, hxF⟩ (by rw [Subgroup.orderOf_mk, hxr])
    (fun y hy => by
      obtain ⟨n, hn⟩ := hx y y.2 (by simpa using congrArg Subtype.val hy)
      exact ⟨n, Subtype.ext (by simpa using hn)⟩)
  have hc' : ∀ y ∈ F, ∃ n : ℕ, y = c ^ n := by
    intro y hy
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (hc ⟨y, hy⟩)
    exact ⟨n, by simpa using (congrArg Subtype.val hn).symm⟩
  obtain ⟨m, hm⟩ := hc' _ ((mem_normalizer_iff.mp hg c).mp hcF)
  obtain ⟨t, ht⟩ := hc' x hxF
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hF) ⟨c, hcF⟩
  rw [Subgroup.orderOf_mk] at hk
  have h2 : ∀ n, g ^ n * c * (g ^ n)⁻¹ = c ^ m ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, mul_comm (m ^ n), pow_mul, ← hm, conj_pow, ← ih]; group
  have h3 : x ^ m = x := by
    rw [ht, ← pow_mul, mul_comm, pow_mul, ← hm, conj_pow, ← ht, hgx]; group
  have h4 : (r : ℤ) ∣ (m : ℤ) - 1 := by
    have h5 : m ≡ 1 [MOD r] := by rw [← hxr, ← pow_eq_pow_iff_modEq, pow_one, h3]
    exact (Nat.modEq_iff_dvd.mp h5.symm)
  have h5 := dvd_sub_pow_of_dvd_sub (R := ℤ) h4 k
  have h6 : c ^ m ^ r ^ k = c := by
    have h7 : m ^ r ^ k ≡ 1 [MOD r ^ k] := by
      refine (Nat.modEq_iff_dvd.mpr ?_).symm
      push_cast
      rw [one_pow] at h5
      exact (pow_dvd_pow _ k.le_succ).trans h5
    conv_rhs => rw [← pow_one c]
    rw [pow_eq_pow_iff_modEq, hk]
    exact h7
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨n, rfl⟩ := hc' y hy
  have h8 : Commute (g ^ r ^ k) c := by
    have := h2 (r ^ k)
    rw [h6] at this
    exact mul_inv_eq_iff_eq_mul.mp this
  exact (h8.pow_right n).eq

/-- The product over the powers of `b` is fixed by `b`. -/
theorem norm_b {G V : Type*} [Group G] [CommGroup V] (ρ : G →* MulAut V) {t : ℕ} {b : G}
    (hb : b ^ t = 1) (hbf : ∀ v, ρ b v = v → v = 1) (v : V) :
    ∏ j ∈ Finset.range t, ρ (b ^ j) v = 1 := by
  apply hbf
  rw [map_prod]
  have h1 : ∀ j, ρ b (ρ (b ^ j) v) = ρ (b ^ (j + 1)) v := fun j => by
    rw [pow_succ', map_mul]; rfl
  simp_rw [h1]
  have h2 := Finset.prod_range_succ (fun j => ρ (b ^ j) v) t
  have h3 := Finset.prod_range_succ' (fun j => ρ (b ^ j) v) t
  rw [h3] at h2
  simp only [hb, pow_zero] at h2
  exact mul_right_cancel h2

/-- The product over a subgroup is trivial if one element of it acts freely. -/
theorem norm_a {G V : Type*} [Group G] [Finite G] [CommGroup V] (ρ : G →* MulAut V) {a : G}
    [Fintype (zpowers a)] (haf : ∀ v, ρ a v = v → v = 1) (v : V) :
    ∏ u : zpowers a, ρ (u : G) v = 1 := by
  apply haf
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft (⟨a, mem_zpowers a⟩ : zpowers a)) _ _ fun u => ?_
  simp [map_mul]

/-- A nonabelian group of order `r t` does not act freely. -/
theorem free_comm {G V : Type*} [Group G] [Finite G] [CommGroup V] [Nontrivial V]
    (ρ : G →* MulAut V) {r t : ℕ} (hr : r.Prime) (ht : t.Prime) {a b : G} (ha : orderOf a = r)
    (hb : orderOf b = t) (hab : b * a * b⁻¹ ∈ zpowers a) (haf : ∀ v, ρ a v = v → v = 1)
    (hbf : ∀ v, ρ b v = v → v = 1) (hV : ∀ v : V, v ^ r = 1 → v = 1) : a * b = b * a := by
  classical
  by_contra hne
  obtain ⟨v, hv⟩ := exists_ne (1 : V)
  refine hv (hV v ?_)
  have : Fintype (zpowers a) := Fintype.ofFinite _
  have hbn : ∀ j : ℕ, ∀ u ∈ zpowers a, b ^ j * u * (b ^ j)⁻¹ ∈ zpowers a := by
    have h1 : ∀ u ∈ zpowers a, b * u * b⁻¹ ∈ zpowers a := by
      rintro _ ⟨n, rfl⟩
      change b * a ^ n * b⁻¹ ∈ _
      rw [← conj_zpow]; exact zpow_mem hab n
    intro j
    induction j with
    | zero => intro u hu; simpa using hu
    | succ j ih =>
      intro u hu
      have := h1 _ (ih u hu)
      convert this using 1
      rw [pow_succ']; group
  have h1 : ∏ u : zpowers a, ∏ j ∈ Finset.range t, ρ (u * b ^ j * (u : G)⁻¹) v = 1 := by
    refine Finset.prod_eq_one fun u _ => ?_
    have h2 := norm_b ρ (hb ▸ pow_orderOf_eq_one b) hbf (ρ (u : G)⁻¹ v)
    have h3 := congrArg (ρ (u : G)) h2
    rw [map_prod, map_one] at h3
    rw [← h3]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_mul, map_mul]; rfl
  rw [Finset.prod_comm, Finset.prod_eq_single_of_mem 0 (Finset.mem_range.mpr ht.pos)] at h1
  · simp only [pow_zero, mul_one, mul_inv_cancel, map_one, MulAut.one_apply, Finset.prod_const,
      Finset.card_univ] at h1
    rwa [← Nat.card_eq_fintype_card, Nat.card_zpowers, ha] at h1
  intro j hj hj0
  have hjt : j < t := Finset.mem_range.mp hj
  rw [← norm_a ρ haf (ρ (b ^ j) v)]
  let f : zpowers a → zpowers a := fun u =>
    ⟨u * (b ^ j * (u : G)⁻¹ * (b ^ j)⁻¹), mul_mem u.2 (hbn j _ (inv_mem u.2))⟩
  have hf : Function.Injective f := by
    intro u w h
    have h2 : (u : G) * (b ^ j * (u : G)⁻¹ * (b ^ j)⁻¹) = w * (b ^ j * (w : G)⁻¹ * (b ^ j)⁻¹) :=
      congrArg Subtype.val h
    by_contra hc
    have h3 : (w : G)⁻¹ * u * b ^ j = b ^ j * ((w : G)⁻¹ * u) := by
      have h4 : (w : G)⁻¹ * ((u : G) * (b ^ j * (u : G)⁻¹ * (b ^ j)⁻¹)) * b ^ j * u =
        (w : G)⁻¹ * (w * (b ^ j * (w : G)⁻¹ * (b ^ j)⁻¹)) * b ^ j * u := by rw [h2]
      calc (w : G)⁻¹ * u * b ^ j = (w : G)⁻¹ * ((u : G) * (b ^ j * (u : G)⁻¹ * (b ^ j)⁻¹)) * b ^ j * u := by group
        _ = _ := h4
        _ = _ := by group
    have h5 : a ∈ zpowers ((w : G)⁻¹ * u) := gen hr ha (mul_mem (inv_mem w.2) u.2)
      fun h => hc (Subtype.ext (inv_mul_eq_one.mp h).symm)
    have h6 : b ∈ zpowers (b ^ j) := gen ht hb (pow_mem (mem_zpowers b) j) fun h =>
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) (hb ▸ orderOf_dvd_of_pow_eq_one h))
        (not_le.mpr hjt)
    obtain ⟨n, hn⟩ := h5
    obtain ⟨l, hl⟩ := h6
    have h7 : Commute ((w : G)⁻¹ * u) (b ^ j) := h3
    have h8 := (h7.zpow_left n).zpow_right l
    exact hne (by simpa [hn, hl] using h8.eq)
  refine Fintype.prod_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)) _ _
    fun u => ?_
  change _ = ρ (u * (b ^ j * (u : G)⁻¹ * (b ^ j)⁻¹)) (ρ (b ^ j) v)
  rw [← MulAut.mul_apply, ← map_mul]
  congr 2; group

/-- A noncyclic group of order `r ^ 2` does not act freely. -/
theorem free_sq {G V : Type*} [Group G] [Finite G] [CommGroup V] [Nontrivial V]
    (ρ : G →* MulAut V) {r : ℕ} (hr : r.Prime) {a b : G} (ha : orderOf a = r)
    (hb : b ^ r = 1) (hab : a * b = b * a) (haf : ∀ v, ρ a v = v → v = 1)
    (hbf : ∀ u ∈ zpowers a, ∀ v, ρ (u * b) v = v → v = 1) (hV : ∀ v : V, v ^ r = 1 → v = 1) :
    False := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (1 : V)
  refine hv (hV v ?_)
  have : Fintype (zpowers a) := Fintype.ofFinite _
  have hcu : ∀ u : zpowers a, Commute (u : G) b := by
    rintro ⟨_, n, rfl⟩
    exact Commute.zpow_left hab n
  have hur : ∀ u : zpowers a, (u : G) ^ r = 1 := by
    rintro ⟨_, n, rfl⟩
    change (a ^ n) ^ r = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, ← ha, pow_orderOf_eq_one, one_zpow]
  have h1 : ∏ u : zpowers a, ∏ j ∈ Finset.range r, ρ (((u : G) * b) ^ j) v = 1 := by
    refine Finset.prod_eq_one fun u _ => norm_b ρ ?_ (hbf u u.2) v
    rw [(hcu u).mul_pow, hur, hb, one_mul]
  rw [Finset.prod_comm, Finset.prod_eq_single_of_mem 0 (Finset.mem_range.mpr hr.pos)] at h1
  · simp only [pow_zero, mul_one, mul_inv_cancel, map_one, MulAut.one_apply, Finset.prod_const,
      Finset.card_univ] at h1
    rwa [← Nat.card_eq_fintype_card, Nat.card_zpowers, ha] at h1
  intro j hj hj0
  have hjr : j < r := Finset.mem_range.mp hj
  rw [← norm_a ρ haf (ρ (b ^ j) v)]
  have hf : Function.Injective (fun u : zpowers a => u ^ j) := by
    intro u w h
    have h2 : (u : G) ^ j = (w : G) ^ j := congrArg Subtype.val h
    by_contra hc
    have hcm : Commute (w : G)⁻¹ u := by
      obtain ⟨n, hn⟩ := u.2
      obtain ⟨l, hl⟩ := w.2
      have := ((Commute.refl a).zpow_left l).zpow_right n
      simp only at hn hl
      rw [← hn, ← hl]; exact this.inv_left
    have h3 : ((w : G)⁻¹ * u) ^ j = 1 := by rw [hcm.mul_pow, inv_pow, h2, inv_mul_cancel]
    have h4 : a ∈ zpowers ((w : G)⁻¹ * u) := gen hr ha (mul_mem (inv_mem w.2) u.2)
      fun h => hc (Subtype.ext (inv_mul_eq_one.mp h).symm)
    have h5 : a ^ j = 1 := by
      obtain ⟨n, hn⟩ := h4
      simp only at hn
      rw [← hn, ← zpow_natCast, zpow_comm, zpow_natCast, h3, one_zpow]
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) (ha ▸ orderOf_dvd_of_pow_eq_one h5))
      (not_le.mpr hjr)
  refine Fintype.prod_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf)) _ _
    fun u => ?_
  change _ = ρ ((u : G) ^ j) (ρ (b ^ j) v)
  rw [← MulAut.mul_apply, ← map_mul, (hcu u).mul_pow]

/-- The action of `M` on the center of the kernel `K`. -/
theorem actK {S : Type} [Group S] [Finite S] {M K : Subgroup S} (hK0 : K ≠ ⊥)
    (hKn : Group.IsNilpotent K) (hMK : M ≤ normalizer (K : Set S))
    (hC : ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) :
    ∃ (V : Type) (_ : CommGroup V) (_ : Nontrivial V) (ρ : M →* MulAut V),
      (∀ g : M, (g : S) ∉ K → ∀ v, ρ g v = v → v = 1) ∧
      ∀ r : ℕ, r.Prime → ¬ r ∣ Nat.card K → ∀ v : V, v ^ r = 1 → v = 1 := by
  have hKnt : Nontrivial K := (nontrivial_iff_ne_bot K).mpr hK0
  let ρ0 : M →* MulAut K := K.normalizerMonoidHom.comp (inclusion hMK)
  have hρ0 : ∀ (g : M) (k : K), ((ρ0 g k : K) : S) = g * k * (g : S)⁻¹ := fun g k => rfl
  have hnt : Nontrivial (center K) :=
    (nontrivial_iff_ne_bot _).mpr (Group.IsNilpotent.center_ne_bot _)
  refine ⟨center K, { (inferInstance : Group (center K)) with mul_comm := fun a b => (Subtype.ext (mem_center_iff.mp b.2 a)) }, hnt,
    MonoidHom.mk' (fun g => Subgroup.centerCongr (ρ0 g)) fun a b =>
      MulEquiv.ext fun v => Subtype.ext (by
        change ρ0 (a * b) (v : K) = ρ0 a (ρ0 b (v : K))
        rw [map_mul]; rfl), ?_, ?_⟩
  · intro g hg v hv
    by_contra hv1
    have h1 : (g : S) * (v : K) * (g : S)⁻¹ = (v : K) := by
      rw [← hρ0]; exact congrArg (fun z : center K => ((z : K) : S)) hv
    refine hg (hC ((v : K) : S) (v : K).2 (fun h => hv1 (Subtype.ext (Subtype.ext h))) ⟨?_, g.2⟩)
    exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h1)
  · intro r hr hrK v hv
    have h1 : orderOf v ∣ r := orderOf_dvd_of_pow_eq_one hv
    rcases (Nat.dvd_prime hr).mp h1 with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact absurd ((h ▸ orderOf_dvd_natCard v).trans (card_subgroup_dvd_card (center K))) hrK

/-- The kernel contains each element of prime order `r` if `r` divides its order. -/
theorem F1 {S : Type} [Group S] [Finite S] {M K : Subgroup S} (hMK : M ≤ normalizer (K : Set S))
    (hC : ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) {r : ℕ} (hr : r.Prime) {a : S} (haM : a ∈ M)
    (ha : orderOf a = r) (hrK : r ∣ Nat.card K) : a ∈ K := by
  have : Fact r.Prime := ⟨hr⟩
  let _ : MulAction (zpowers a) K := MulAction.compHom K
    (K.normalizerMonoidHom.comp (inclusion ((zpowers_le.mpr haM).trans hMK)))
  have hact : ∀ (g : zpowers a) (k : K), ((g • k : K) : S) = g * k * (g : S)⁻¹ := fun g k => rfl
  have hP : IsPGroup r (zpowers a) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha, pow_one])
  obtain ⟨k, hk, hk1⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hrK
    (a := (1 : K)) (fun g => Subtype.ext (by rw [hact]; simp))
  have h1 := congrArg Subtype.val (hk ⟨a, mem_zpowers a⟩)
  rw [hact] at h1
  refine hC (k : S) k.2 (fun h => hk1 (Subtype.ext h).symm) ⟨?_, haM⟩
  exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h1)

/-- Outside the kernel: no nonabelian subgroup of order `r t`. -/
theorem F2 {S : Type} [Group S] [Finite S] {M K : Subgroup S} (hK0 : K ≠ ⊥)
    (hKn : Group.IsNilpotent K) (hMK : M ≤ normalizer (K : Set S))
    (hC : ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) {r t : ℕ} (hr : r.Prime) (ht : t.Prime)
    {a b : S} (haM : a ∈ M) (hbM : b ∈ M) (haK : a ∉ K) (ha : orderOf a = r) (hb : orderOf b = t)
    (hab : b * a * b⁻¹ ∈ zpowers a) : a * b = b * a := by
  by_cases hbK : b ∈ K
  · have h1 : b * a * b⁻¹ * a⁻¹ ∈ K := by
      have := (mem_normalizer_iff.mp (hMK haM) b⁻¹).mp (inv_mem hbK)
      have h2 := mul_mem hbK this
      convert h2 using 1; group
    by_contra hne
    refine haK ?_
    have h2 : a ∈ zpowers (b * a * b⁻¹ * a⁻¹) := gen hr ha
      (mul_mem hab (inv_mem (mem_zpowers a))) fun h => hne ?_
    · exact zpowers_le.mpr h1 h2
    · exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)).symm
  obtain ⟨V, _, _, ρ, hρ, hV⟩ := actK hK0 hKn hMK hC
  have := free_comm ρ hr ht (a := ⟨a, haM⟩) (b := ⟨b, hbM⟩) (by rw [Subgroup.orderOf_mk, ha])
    (by rw [Subgroup.orderOf_mk, hb]) (by
      obtain ⟨n, hn⟩ := hab
      exact ⟨n, Subtype.ext (by simpa using hn)⟩) (hρ _ haK) (hρ _ hbK)
    (hV r hr fun h => haK (F1 hMK hC hr haM ha h))
  exact congrArg Subtype.val this

/-- Outside the kernel: commuting elements of order `r` generate a cyclic group. -/
theorem F3 {S : Type} [Group S] [Finite S] {M K : Subgroup S} (hK0 : K ≠ ⊥)
    (hKn : Group.IsNilpotent K) (hMK : M ≤ normalizer (K : Set S))
    (hC : ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) {r : ℕ} (hr : r.Prime)
    {a b : S} (haM : a ∈ M) (hbM : b ∈ M) (haK : a ∉ K) (ha : orderOf a = r) (hb : b ^ r = 1)
    (hab : a * b = b * a) : b ∈ zpowers a := by
  by_contra hba
  have hrK : ¬ r ∣ Nat.card K := fun h => haK (F1 hMK hC hr haM ha h)
  have key : ∀ x ∈ M, x ^ r = 1 → x ∈ K → x = 1 := by
    intro x _ hx hxK
    rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hx) with h | h
    · exact orderOf_eq_one_iff.mp h
    · exact absurd (h ▸ (Subgroup.orderOf_mk x hxK ▸ orderOf_dvd_natCard (⟨x, hxK⟩ : K))) hrK
  obtain ⟨V, _, _, ρ, hρ, hV⟩ := actK hK0 hKn hMK hC
  refine free_sq ρ hr (a := ⟨a, haM⟩) (b := ⟨b, hbM⟩) (by rw [Subgroup.orderOf_mk, ha])
    (Subtype.ext (by simpa using hb)) (Subtype.ext hab) (hρ _ haK) ?_ (hV r hr hrK)
  rintro _ ⟨n, rfl⟩
  refine hρ _ fun hK => hba ?_
  have h0 : a ^ n * b ∈ K := by simpa using hK
  have h1 : a ^ n * b = 1 := by
    refine key _ (mul_mem (zpow_mem haM n) hbM) ?_ h0
    have h2 : Commute (a ^ n) b := Commute.zpow_left hab n
    rw [h2.mul_pow, hb, mul_one, ← zpow_natCast, zpow_comm, zpow_natCast, ← ha,
      pow_orderOf_eq_one, one_zpow]
  rw [← inv_eq_of_mul_eq_one_right h1]
  exact inv_mem (zpow_mem (mem_zpowers a) n)

theorem nil_sub {S : Type} [Group S] {A B : Subgroup S} (h : A ≤ B) (hB : Group.IsNilpotent B) :
    Group.IsNilpotent A := by
  have h1 : Group.IsNilpotent (A.subgroupOf B) := inferInstance
  exact (Group.isNilpotent_congr (subgroupOfEquivOfLe h)).mp h1

/-- Elements of coprime prime power orders commute in a nilpotent group. -/
theorem nilp_comm {S : Type} [Group S] [Finite S] {A : Subgroup S} (hA : Group.IsNilpotent A)
    {r t : ℕ} (hr : r.Prime) (ht : t.Prime) (hrt : r ≠ t) {x y : S} (hx : x ∈ A) (hy : y ∈ A)
    {i j : ℕ} (hxi : x ^ r ^ i = 1) (hyj : y ^ t ^ j = 1) : x * y = y * x := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact t.Prime := ⟨ht⟩
  have key : ∀ (s : ℕ) (_ : Fact s.Prime) (z : A) (n : ℕ), z ^ s ^ n = 1 →
      ∃ P : Sylow s A, (P : Subgroup A).Normal ∧ z ∈ P := by
    intro s _ z n hz
    have h1 : IsPGroup s (zpowers z) := by
      rintro ⟨_, l, rfl⟩
      refine ⟨n, Subtype.ext ?_⟩
      change (z ^ l) ^ s ^ n = 1
      rw [← zpow_natCast, zpow_comm, zpow_natCast, hz, one_zpow]
    obtain ⟨P, hP⟩ := h1.exists_le_sylow
    exact ⟨P, ((Group.isNilpotent_of_finite_tfae (G := A)).out 0 3 rfl rfl).mp hA s inferInstance P,
      hP (mem_zpowers z)⟩
  obtain ⟨P, hP, hxP⟩ := key r inferInstance ⟨x, hx⟩ i (Subtype.ext (by simpa using hxi))
  obtain ⟨Q, hQ, hyQ⟩ := key t inferInstance ⟨y, hy⟩ j (Subtype.ext (by simpa using hyj))
  have hd : Disjoint (P : Subgroup A) Q := IsPGroup.disjoint_of_ne r t hrt _ _ P.isPGroup' Q.isPGroup'
  exact congrArg Subtype.val (Subgroup.commute_of_normal_of_disjoint _ _ hP hQ hd _ _ hxP hyQ).eq

theorem norm_z {S : Type} [Group S] {r : ℕ} (hr : r.Prime) {x n : S} (hx : orderOf x = r)
    (h : n * x * n⁻¹ ∈ zpowers x) : n ∈ normalizer (zpowers x : Set S) := by
  rw [mem_normalizer_iff]
  intro z
  constructor
  · rintro ⟨i, rfl⟩
    change n * x ^ i * n⁻¹ ∈ _
    rw [← conj_zpow]; exact zpow_mem h i
  · intro hz
    have h1 : n * x * n⁻¹ ≠ 1 := fun h1 => by
      rw [conj_eq_one_iff] at h1
      rw [h1, orderOf_one] at hx
      exact hr.one_lt.ne hx
    obtain ⟨i, hi⟩ := zpowers_le.mpr (gen hr hx h h1) hz
    refine ⟨i, ?_⟩
    change (n * x * n⁻¹) ^ i = _ at hi
    rw [conj_zpow] at hi
    exact mul_left_cancel (mul_right_cancel hi)

/-- An element outside a subgroup has a power of prime power order outside the subgroup. -/
theorem prime_part {S : Type} [Group S] [Finite S] (C : Subgroup S) {n : S} (hn : n ∉ C) :
    ∃ (t k : ℕ) (y : S), t.Prime ∧ y ∈ zpowers n ∧ y ∉ C ∧ y ^ t ∈ C ∧ y ^ t ^ k = 1 := by
  classical
  have hex : ∃ e, 0 < e ∧ n ^ e ∈ C := ⟨orderOf n, orderOf_pos n, pow_orderOf_eq_one n ▸ one_mem C⟩
  obtain ⟨he0, he⟩ := Nat.find_spec hex
  set e := Nat.find hex with hedef
  have he1 : e ≠ 1 := fun h => hn (by simpa [h] using he)
  obtain ⟨t, ht, e', he'⟩ := Nat.exists_prime_and_dvd he1
  have he'0 : 0 < e' := Nat.pos_of_ne_zero fun h => by simp [h] at he'; omega
  have h1 : n ^ e' ∉ C := fun h => by
    have h2 := Nat.find_min' hex ⟨he'0, h⟩
    have := ht.two_le
    rw [← hedef, he'] at h2
    nlinarith
  have h2 : (n ^ e') ^ t ∈ C := by rw [← pow_mul, mul_comm, ← he']; exact he
  obtain ⟨a, m, hm, ho⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (n ^ e')).ne' t ht.ne_one
  refine ⟨t, a, (n ^ e') ^ m, ht, pow_mem (pow_mem (mem_zpowers n) _) _, fun h => h1 ?_, ?_, ?_⟩
  · have hco : IsCoprime (t : ℤ) m := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact (Nat.Prime.coprime_iff_not_dvd ht).mpr hm
    obtain ⟨u, v, huv⟩ := hco
    have h3 : n ^ e' = ((n ^ e') ^ t) ^ u * ((n ^ e') ^ m) ^ v := by
      rw [← zpow_natCast _ t, ← zpow_natCast _ m, ← zpow_mul, ← zpow_mul, ← zpow_add,
        mul_comm (t : ℤ), mul_comm (m : ℤ), huv, zpow_one]
    rw [h3]; exact mul_mem (zpow_mem h2 u) (zpow_mem h v)
  · rw [← pow_mul, mul_comm, pow_mul]; exact pow_mem h2 m
  · rw [← pow_mul, mul_comm, ← ho, pow_orderOf_eq_one]

/-- For an odd prime, an `r`-group whose elements of order `r` are in one cyclic group is
commutative. -/
theorem uniq_comm {G : Type*} [Group G] [Finite G] {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (F : Subgroup G) (hF : IsPGroup r F) {x : G} (hxF : x ∈ F) (hxr : orderOf x = r)
    (hx : ∀ y ∈ F, y ^ r = 1 → y ∈ zpowers x) : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a := by
  obtain ⟨c, hc⟩ := uniq_cyc hr hr2 hF ⟨x, hxF⟩ (by rw [Subgroup.orderOf_mk, hxr])
    (fun y hy => by
      obtain ⟨n, hn⟩ := hx y y.2 (by simpa using congrArg Subtype.val hy)
      exact ⟨n, Subtype.ext (by simpa using hn)⟩)
  intro a ha b hb
  obtain ⟨i, hi⟩ := hc ⟨a, ha⟩
  obtain ⟨j, hj⟩ := hc ⟨b, hb⟩
  have h1 : (⟨a, ha⟩ : F) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ := by
    rw [← hi, ← hj]; exact ((Commute.refl c).zpow_zpow i j).eq
  exact congrArg Subtype.val h1

theorem max_over {S : Type} [Group S] [Finite S] {H : Subgroup S} (h : H ≠ ⊤) :
    ∃ M, IsCoatom M ∧ H ≤ M := (eq_top_or_exists_le_coatom H).resolve_left h

theorem cent_le_norm {S : Type} [Group S] {x : S} : centralizer {x} ≤ normalizer (zpowers x : Set S) := by
  intro g hg
  have h1 : g * x = x * g := mem_centralizer_singleton_iff.mp hg
  have hx : Commute g x := h1
  rw [mem_normalizer_iff]
  intro z
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    exact (mul_inv_eq_of_eq_mul (hx.zpow_right i).eq).symm
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have h2 := (hx.zpow_right i).eq
    change x ^ i = g * z * g⁻¹ at hi
    change x ^ i = z
    have h3 : z = g⁻¹ * (x ^ i) * g := by rw [hi]; group
    rw [h3, mul_assoc, ← h2, inv_mul_cancel_left]

/-- **Not each maximal subgroup is a Frobenius group.** If all maximal subgroups are Frobenius
groups with nilpotent kernels, then the centralizer of each element of prime order is nilpotent. -/
theorem all_frob {S : Type} [Group S] [Finite S] [IsSimpleGroup S] (hodd : Odd (Nat.card S))
    (hloc : ∀ p, p.Prime → p ∣ Nat.card S →
      ∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S))
    (hF : ∀ M : Subgroup S, IsCoatom M → ∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧
      M ≤ normalizer (K : Set S) ∧ ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) :
    ∀ r : ℕ, r.Prime → ∀ x : S, orderOf x = r → Group.IsNilpotent (centralizer {x}) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr x hx
  by_contra hnil
  have : Fact r.Prime := ⟨hr⟩
  have hrS : r ∣ Nat.card S := hx ▸ orderOf_dvd_natCard x
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact absurd (hodd.of_dvd_nat hrS) (by decide)
  have hx1 : x ≠ 1 := fun h => by rw [h, orderOf_one] at hx; exact hr.one_lt.ne hx
  have hNt : normalizer (zpowers x : Set S) ≠ ⊤ := by
    intro h
    have : (zpowers x).Normal := normalizer_eq_top_iff.mp h
    rcases this.eq_bot_or_eq_top with h2 | h2
    · exact hx1 (zpowers_eq_bot.mp h2)
    · refine hnil ?_
      have hc : ∀ a b : S, a * b = b * a := by
        intro a b
        obtain ⟨i, rfl⟩ : a ∈ zpowers x := h2 ▸ mem_top a
        obtain ⟨j, rfl⟩ : b ∈ zpowers x := h2 ▸ mem_top b
        exact ((Commute.refl x).zpow_zpow i j).eq
      let _ : CommGroup (centralizer {x}) :=
        { (inferInstance : Group (centralizer {x})) with mul_comm := fun a b => Subtype.ext (hc a b) }
      exact CommGroup.isNilpotent
  obtain ⟨M, hM, hNM⟩ := max_over hNt
  have hCM : centralizer {x} ≤ M := cent_le_norm.trans hNM
  obtain ⟨K, hKM, hK0, hKn, hMK, hC⟩ := hF M hM
  have hxM : x ∈ M := hNM (le_normalizer (mem_zpowers x))
  have hxK : x ∉ K := fun h =>
    hnil (nil_sub ((le_inf le_rfl hCM).trans (hC x h hx1)) hKn)
  -- a Sylow subgroup
  have hzp : IsPGroup r (zpowers x) := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  obtain ⟨R, hR⟩ := hzp.exists_le_sylow
  have hxR : x ∈ (R : Subgroup S) := hR (mem_zpowers x)
  have hRc : ∀ y ∈ (R : Subgroup S), y * x = x * y := by
    have : Nontrivial (R : Subgroup S) := ⟨⟨⟨x, hxR⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩
    have h1 : Nontrivial (center (R : Subgroup S)) := R.isPGroup'.center_nontrivial
    obtain ⟨n, hn0, hn⟩ := (R.isPGroup'.to_subgroup (center (R : Subgroup S))).nontrivial_iff_card.mp h1
    obtain ⟨⟨z, hz⟩, hzo⟩ := exists_prime_orderOf_dvd_card' (G := center (R : Subgroup S)) r
      (hn ▸ dvd_pow_self r hn0.ne')
    rw [Subgroup.orderOf_mk] at hzo
    have hzo' : orderOf (z : S) = r := by rw [Subgroup.orderOf_coe, hzo]
    have hzc : ∀ y ∈ (R : Subgroup S), y * z = z * y := fun y hy =>
      congrArg Subtype.val (mem_center_iff.mp hz ⟨y, hy⟩)
    have hzM : (z : S) ∈ M := hCM (mem_centralizer_singleton_iff.mpr (hzc x hxR).symm)
    have h2 := F3 hK0 hKn hMK hC hr hxM hzM hxK hx (orderOf_dvd_iff_pow_eq_one.mp hzo'.dvd) (hzc x hxR)
    obtain ⟨i, hi⟩ := gen hr hx h2 fun h => by rw [h, orderOf_one] at hzo'; exact hr.one_lt.ne hzo'
    intro y hy
    rw [← hi]
    exact ((show Commute y z from hzc y hy).zpow_right i).eq
  have hRu : ∀ y ∈ (R : Subgroup S), y ^ r = 1 → y ∈ zpowers x := fun y hy hyr =>
    F3 hK0 hKn hMK hC hr hxM (hCM (mem_centralizer_singleton_iff.mpr (hRc y hy))) hxK hx hyr
      (hRc y hy).symm
  -- an element that normalizes `⟨x⟩` and does not centralize it
  obtain ⟨n, hn, hnx⟩ : ∃ n ∈ normalizer (zpowers x : Set S), n ∉ centralizer {x} := by
    by_contra hcon
    push Not at hcon
    refine hloc r hr hrS R fun n hn => ?_
    have hnN : n ∈ normalizer (zpowers x : Set S) := by
      refine norm_z hr hx (hRu _ ((mem_normalizer_iff.mp hn x).mp hxR) ?_)
      rw [conj_pow, ← hx, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
    obtain ⟨k, hk⟩ := cop hr hr2 (R : Subgroup S) R.isPGroup' hxR hx hRu hn
      (mem_centralizer_singleton_iff.mp (hcon n hnN))
    by_contra hnc
    obtain ⟨t, l, y, ht, hyn, hyc, -, hyl⟩ := prime_part _ hnc
    have hyN : y ∈ normalizer ((R : Subgroup S) : Set S) := zpowers_le.mpr hn hyn
    by_cases htr : t = r
    · subst htr
      have h1 : IsPGroup t (zpowers y) := by
        rintro ⟨_, i, rfl⟩
        refine ⟨l, Subtype.ext ?_⟩
        change (y ^ i) ^ t ^ l = 1
        rw [← zpow_natCast, zpow_comm, zpow_natCast, hyl, one_zpow]
      have h2 := (h1.inf_normalizer_sylow R).le ⟨mem_zpowers y, hyN⟩
      exact hyc (mem_centralizer_iff.mpr fun z hz =>
        uniq_comm hr hr2 _ R.isPGroup' hxR hx hRu z hz y h2.2)
    · have hco : IsCoprime ((r ^ k : ℕ) : ℤ) ((t ^ l : ℕ) : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr ht).mpr (Ne.symm htr))
      obtain ⟨u, v, huv⟩ := hco
      obtain ⟨i, rfl⟩ := hyn
      change (n ^ i) ^ t ^ l = 1 at hyl
      refine hyc (mem_centralizer_iff.mpr fun z hz => ?_)
      have h3 : n ^ i = ((n ^ r ^ k) ^ i) ^ u := by
        calc n ^ i = (n ^ i) ^ (u * ((r ^ k : ℕ) : ℤ) + v * ((t ^ l : ℕ) : ℤ)) := by rw [huv, zpow_one]
          _ = ((n ^ i) ^ (r ^ k)) ^ u := by
            rw [zpow_add, mul_comm u, mul_comm v, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
              hyl, one_zpow, mul_one]
          _ = _ := by congr 1; rw [← zpow_natCast (n ^ i), zpow_comm, zpow_natCast]
      have h4 : Commute (n ^ r ^ k) z := hk z hz
      change z * n ^ i = n ^ i * z
      rw [h3]
      exact ((h4.zpow_left i).zpow_left u).eq.symm
  obtain ⟨t, l, y, ht, hyn, hyc, hyt, hyl⟩ := prime_part _ hnx
  have hyN : y ∈ normalizer (zpowers x : Set S) := zpowers_le.mpr hn hyn
  have hyx : y * x * y⁻¹ ∈ zpowers x := (mem_normalizer_iff.mp hyN x).mp (mem_zpowers x)
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hyx
  change x ^ m = y * x * y⁻¹ at hm
  -- `t < r`
  have htr : t < r := by
    have h2 : ∀ n, y ^ n * x * (y ^ n)⁻¹ = x ^ m ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ, mul_comm (m ^ n), pow_mul, hm, conj_pow, ← ih]; group
    have h3 : x ^ m ^ t = x ^ 1 := by
      rw [← h2, pow_one]
      exact mul_inv_eq_of_eq_mul (mem_centralizer_singleton_iff.mp hyt)
    rw [pow_eq_pow_iff_modEq, hx, ← ZMod.natCast_eq_natCast_iff] at h3
    push_cast at h3
    have h4 : (m : ZMod r) ≠ 1 := by
      intro h
      have h5 : x ^ m = x ^ 1 := by
        rw [pow_eq_pow_iff_modEq, hx, ← ZMod.natCast_eq_natCast_iff, h, Nat.cast_one]
      rw [hm, pow_one] at h5
      exact hyc (mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h5))
    have : Fact t.Prime := ⟨ht⟩
    have h6 : orderOf (m : ZMod r) = t := orderOf_eq_prime h3 h4
    have h7 : orderOf (m : ZMod r) ∣ r - 1 := by
      refine orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one fun h => ?_)
      rw [h, zero_pow ht.ne_zero] at h3
      exact zero_ne_one h3
    have h8 := Nat.le_of_dvd (by have := hr.two_le; omega) (h6 ▸ h7)
    have := hr.two_le
    omega
  -- the element of order `t`
  have : Fact t.Prime := ⟨ht⟩
  obtain ⟨k, hk⟩ : ∃ k, orderOf y = t ^ k := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow ht).mp (orderOf_dvd_of_pow_eq_one hyl)
    exact ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hk
    exact hyc (hk ▸ one_mem _)
  have hw : orderOf (y ^ t ^ (k - 1)) = t := by
    rw [orderOf_pow_of_dvd (pow_pos ht.pos _).ne' (hk ▸ pow_dvd_pow t (Nat.sub_le k 1)), hk,
      Nat.pow_div (Nat.sub_le k 1) ht.pos, Nat.sub_sub_self (Nat.pos_of_ne_zero hk0), pow_one]
  have hwN : y ^ t ^ (k - 1) ∈ normalizer (zpowers x : Set S) := pow_mem hyN _
  have hxw := F2 hK0 hKn hMK hC hr ht hxM (hNM hwN) hxK hx hw
    ((mem_normalizer_iff.mp hwN x).mp (mem_zpowers x))
  have hnw := ih t htr ht _ hw
  refine hyc (mem_centralizer_singleton_iff.mpr (nilp_comm hnw hr ht htr.ne'
    (mem_centralizer_singleton_iff.mpr hxw)
    (mem_centralizer_singleton_iff.mpr ((Commute.refl y).pow_right _).eq) (i := 1) (j := l) ?_ hyl).symm)
  rw [pow_one, ← hx, pow_orderOf_eq_one]

/-- An `r`-group in which commuting elements of order `r` generate a cyclic group has only one
subgroup of order `r`. -/
theorem uniqx {G : Type*} [Group G] [Finite G] {r : ℕ} (hr : r.Prime) (R : Subgroup G)
    (hR : IsPGroup r R) (hR0 : R ≠ ⊥)
    (h3 : ∀ a b : G, orderOf a = r → b ^ r = 1 → a * b = b * a → b ∈ zpowers a) :
    ∃ x ∈ R, orderOf x = r ∧ ∀ y ∈ R, y ^ r = 1 → y ∈ zpowers x := by
  have : Fact r.Prime := ⟨hr⟩
  have : Nontrivial R := (nontrivial_iff_ne_bot R).mpr hR0
  have h1 : Nontrivial (center R) := hR.center_nontrivial
  obtain ⟨n, hn0, hn⟩ := (hR.to_subgroup (center R)).nontrivial_iff_card.mp h1
  obtain ⟨⟨z, hz⟩, hzo⟩ := exists_prime_orderOf_dvd_card' (G := center R) r
    (hn ▸ dvd_pow_self r hn0.ne')
  rw [Subgroup.orderOf_mk] at hzo
  refine ⟨z, z.2, by rw [Subgroup.orderOf_coe, hzo], fun y hy hyr => ?_⟩
  exact h3 z y (by rw [Subgroup.orderOf_coe, hzo]) hyr
    (congrArg Subtype.val (mem_center_iff.mp hz ⟨y, hy⟩)).symm

/-- A `p`-group that meets the normalizer of `Z` only in `Z` is `Z`. -/
theorem syl_eq {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {Z X : Subgroup G}
    (hX : IsPGroup p X) (hZX : Z ≤ X) (h : ∀ a ∈ X, a ∈ normalizer (Z : Set G) → a ∈ Z) : X = Z := by
  refine le_antisymm (fun a ha => ?_) hZX
  by_contra haZ
  have hlt : Z.subgroupOf X < ⊤ := lt_top_iff_ne_top.mpr fun h1 => haZ (by
    have : (⟨a, ha⟩ : X) ∈ Z.subgroupOf X := h1 ▸ mem_top _
    exact this)
  have hnil : Group.IsNilpotent X := hX.isNilpotent
  obtain ⟨⟨d, hd⟩, hd1, hd2⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent _ hlt)
  refine hd2 (h d hd ?_)
  rw [mem_normalizer_iff] at hd1 ⊢
  intro b
  constructor
  · intro hb; exact (hd1 ⟨b, hZX hb⟩).mp hb
  · intro hb
    have hbX : b ∈ X := by
      have := mul_mem (mul_mem (inv_mem hd) (hZX hb)) hd
      convert this using 1; group
    exact (hd1 ⟨b, hbX⟩).mpr hb

/-- The group theory of the centralizer of `w` in a Frobenius complement: if `⟨z⟩ ⟨w⟩` is the
centralizer of `z`, then `z` is central. -/
theorem frob_core {G : Type*} [Group G] [Finite G] (hodd : Odd (Nat.card G)) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {z w : G} (hz : orderOf z = p)
    (hw : orderOf w = q) (hwc : ∀ a, a * w = w * a)
    (h1 : ∀ a ∈ normalizer (zpowers z : Set G), a * z = z * a)
    (h1' : ∀ a, a * z = z * a → ∃ b ∈ zpowers z, ∃ c ∈ zpowers w, a = b * c)
    (h2 : ∀ (r t : ℕ) (a b : G), r.Prime → t.Prime → orderOf a = r → orderOf b = t →
      b * a * b⁻¹ ∈ zpowers a → a * b = b * a)
    (h3 : ∀ (r : ℕ) (a b : G), r.Prime → orderOf a = r → b ^ r = 1 → a * b = b * a →
      b ∈ zpowers a) : ∀ a, a * z = z * a := by
  have hFp : Fact p.Prime := ⟨hp⟩
  have hzz : ∀ b ∈ zpowers z, b ^ p = 1 := by
    rintro _ ⟨i, rfl⟩
    change (z ^ i) ^ p = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, ← hz, pow_orderOf_eq_one, one_zpow]
  have hww : ∀ b ∈ zpowers w, b ^ q = 1 := by
    rintro _ ⟨i, rfl⟩
    change (w ^ i) ^ q = 1
    rw [← zpow_natCast, zpow_comm, zpow_natCast, ← hw, pow_orderOf_eq_one, one_zpow]
  have hwcc : ∀ c ∈ zpowers w, ∀ a, a * c = c * a := by
    rintro _ ⟨i, rfl⟩ a
    exact ((show Commute a w from hwc a).zpow_right i).eq
  -- the Sylow subgroup is `⟨z⟩`
  obtain ⟨X, hX⟩ := (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one]) :
    IsPGroup p (zpowers z)).exists_le_sylow
  have hXz : (X : Subgroup G) = zpowers z := by
    refine syl_eq X.isPGroup' hX fun a ha hn => ?_
    obtain ⟨b, hb, c, hc, rfl⟩ := h1' a (h1 a hn)
    have hcX : c ∈ (X : Subgroup G) := (mul_mem_cancel_left (hX hb)).mp ha
    obtain ⟨k, hk⟩ := X.isPGroup' ⟨c, hcX⟩
    have hk' : c ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
    have h4 : orderOf c ∣ Nat.gcd (p ^ k) q :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk') (orderOf_dvd_of_pow_eq_one (hww c hc))
    rw [Nat.Coprime.pow_left k ((Nat.coprime_primes hp hq).mpr hpq), Nat.dvd_one,
      orderOf_eq_one_iff] at h4
    rw [h4, mul_one]; exact hb
  have hB : normalizer ((X : Subgroup G) : Set G) ≤ centralizer ((X : Subgroup G) : Set G) := by
    rw [hXz]
    intro a ha
    refine mem_centralizer_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ((show Commute a z from h1 a ha).zpow_right i).eq.symm
  set F := (MonoidHom.transferSylow X hB).ker with hFdef
  have hcomp : F.IsComplement' X := MonoidHom.ker_transferSylow_isComplement' X hB
  have hpF : ¬ p ∣ Nat.card F := MonoidHom.not_dvd_card_ker_transferSylow X hB
  -- an invariant `r`-group in `F`
  have key : ∀ (r : ℕ) (R : Subgroup G), r.Prime → R ≤ F → IsPGroup r R → R ≠ ⊥ →
      z ∈ normalizer (R : Set G) → r = q ∧ ∀ a ∈ R, a * z = z * a := by
    intro r R hr hRF hR hR0 hzR
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨x, hxR, hxr, hx⟩ := uniqx hr R hR hR0 fun a b ha hb hab => h3 r a b hr ha hb hab
    have hrF : r ∣ Nat.card F := by
      have := orderOf_dvd_natCard (⟨x, hRF hxR⟩ : F)
      rwa [Subgroup.orderOf_mk, hxr] at this
    have hrp : r ≠ p := fun h => hpF (h ▸ hrF)
    have h4 : z * x * z⁻¹ ∈ zpowers x := by
      refine hx _ ((mem_normalizer_iff.mp hzR x).mp hxR) ?_
      rw [conj_pow, orderOf_dvd_iff_pow_eq_one.mp hxr.dvd, mul_one, mul_inv_cancel]
    have h5 := h2 r p x z hr hp hxr hz h4
    have hrq : r = q := by
      obtain ⟨b, hb, c, hc, hbc⟩ := h1' x h5
      have h6 : x ^ (p * q) = 1 := by
        rw [hbc, (show Commute b c from hwcc c hc b).mul_pow, pow_mul, hzz b hb, one_pow, one_mul,
          mul_comm, pow_mul, hww c hc, one_pow]
      have h7 : r ∣ p * q := hxr ▸ orderOf_dvd_of_pow_eq_one h6
      rcases (Nat.Prime.dvd_mul hr).mp h7 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp h) hrp
      · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h
    refine ⟨hrq, ?_⟩
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact absurd (hodd.of_dvd_nat (hxr ▸ orderOf_dvd_natCard x)) (by decide)
    obtain ⟨k, hk⟩ := cop hr hr2 R hR hxR hxr hx hzR h5.symm
    have h8 : z ∈ zpowers (z ^ r ^ k) := by
      refine gen hp hz (pow_mem (mem_zpowers z) _) fun h => ?_
      have h9 := orderOf_dvd_of_pow_eq_one h
      rw [hz] at h9
      exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h9)).symm
    obtain ⟨i, hi⟩ := h8
    change (z ^ r ^ k) ^ i = z at hi
    intro a ha
    have h10 : Commute (z ^ r ^ k) a := hk a ha
    have h11 := (h10.zpow_left i).eq
    rw [hi] at h11
    exact h11.symm
  -- each prime divisor of `|F|` is `q`
  have hFq : ∀ r : ℕ, r.Prime → r ∣ Nat.card F → r = q := by
    intro r hr hrF
    have : Fact r.Prime := ⟨hr⟩
    let _ : MulAction (zpowers z) (Sylow r F) := MulAction.compHom (Sylow r F)
      ((MulAut.conjNormal (H := F)).comp (zpowers z).subtype)
    have hzP : IsPGroup p (zpowers z) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one])
    obtain ⟨R, hR⟩ := hzP.nonempty_fixed_point_of_prime_not_dvd_card (Sylow r F) fun h =>
      hpF (h.trans ((Sylow.card_dvd_index (default : Sylow r F)).trans (index_dvd_card _)))
    refine (key r ((R : Subgroup F).map F.subtype) hr (map_subtype_le _) (R.isPGroup'.map _) ?_ ?_).1
    · intro h
      rw [Subgroup.map_eq_bot_iff_of_injective _ F.subtype_injective] at h
      have h4 := R.dvd_card_of_dvd_card hrF
      rw [h, card_bot] at h4
      exact hr.one_lt.ne' (Nat.dvd_one.mp h4)
    · have h5 : ∀ (g : zpowers z), ∀ a : F, a ∈ R →
          (g : G) * a * (g : G)⁻¹ ∈ (R : Subgroup F).map F.subtype := by
        intro g a ha
        have h6 : MulAut.conjNormal (H := F) (g : G) • R = R := hR g
        have h7 : MulAut.conjNormal (H := F) (g : G) a ∈ (R : Subgroup F) := by
          rw [← h6]
          exact Subgroup.smul_mem_pointwise_smul _ _ _ ha
        exact ⟨_, h7, MulAut.conjNormal_apply _ _⟩
      rw [mem_normalizer_iff]
      intro a
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact h5 ⟨z, mem_zpowers z⟩ b hb
      · rintro ⟨b, hb, hb'⟩
        have := h5 ⟨z⁻¹, inv_mem (mem_zpowers z)⟩ b hb
        change (b : G) = z * a * z⁻¹ at hb'
        convert this using 1
        change a = z⁻¹ * b * z⁻¹⁻¹
        rw [hb']; group
  have hFc : ∀ a ∈ F, a * z = z * a := by
    by_cases hF0 : F = ⊥
    · intro a ha
      rw [hF0, mem_bot] at ha
      rw [ha, one_mul, mul_one]
    · refine (key q F hq le_rfl (IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd
        Nat.card_pos.ne' fun {d} hd hdF => hFq d hd hdF)) hF0 ?_).2
      have : F.Normal := inferInstance
      rw [normalizer_eq_top_iff.mpr this]
      exact mem_top z
  have htop : F ⊔ (X : Subgroup G) ≤ centralizer {z} := by
    refine sup_le (fun a ha => mem_centralizer_singleton_iff.mpr (hFc a ha)) ?_
    rw [hXz]
    exact zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl)
  intro a
  exact mem_centralizer_singleton_iff.mp (htop (hcomp.sup_eq_top ▸ mem_top a))

theorem mem_sup' {S : Type} [Group S] {A B : Subgroup S} (h : B ≤ normalizer (A : Set S)) {x : S}
    (hx : x ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, x = a * b := by
  have h1 : x ∈ ((A ⊔ B : Subgroup S) : Set S) := hx
  rw [coe_mul_of_right_le_normalizer_left A B h] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := h1
  exact ⟨a, ha, b, hb, hab.symm⟩

theorem nconj {S : Type} [Group S] {A B : Subgroup S} (h : B ≤ normalizer (A : Set S)) {a b : S}
    (hb : b ∈ B) (ha : a ∈ A) : b * a * b⁻¹ ∈ A := (mem_normalizer_iff.mp (h hb) a).mp ha

/-- Powers of `a * b` modulo a subgroup that `b` normalizes. -/
theorem pow_dec {S : Type} [Group S] {H : Subgroup S} {a b : S} (ha : a ∈ H)
    (hb : b ∈ normalizer (H : Set S)) (n : ℕ) : ∃ c ∈ H, (a * b) ^ n = c * b ^ n := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * (b ^ n * a * (b ^ n)⁻¹), mul_mem hc
      ((mem_normalizer_iff.mp (pow_mem hb n) a).mp ha), ?_⟩
    rw [pow_succ, h, pow_succ]; group

theorem pow_one_prime {S : Type} [Group S] {W : Subgroup S} [Finite S] {q : ℕ}
    (hW : Nat.card W = q) {w : S} (hw : w ∈ W) : w ^ q = 1 := by
  have := pow_card_eq_one' (x := (⟨w, hw⟩ : W))
  rw [hW] at this
  exact congrArg Subtype.val this

theorem two_primes {S : Type} [Group S] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x : S} (h1 : x ^ p = 1) (h2 : x ^ q = 1) : x = 1 := by
  have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rwa [(Nat.coprime_primes hp hq).mpr hpq, Nat.dvd_one, orderOf_eq_one_iff] at h4

/-- Two subgroups of prime order `q` in `N` are conjugate in `N` if `q ^ 2` does not divide the
order of `N`. -/
theorem conj_syl {S : Type} [Group S] [Finite S] {N A B : Subgroup S} {q : ℕ} (hq : q.Prime)
    (hA : A ≤ N) (hB : B ≤ N) (hAc : Nat.card A = q) (hBc : Nat.card B = q)
    (hN : ¬ q ^ 2 ∣ Nat.card N) : ∃ n ∈ N, ∀ x ∈ A, n * x * n⁻¹ ∈ B := by
  have : Fact q.Prime := ⟨hq⟩
  have hf : (Nat.card N).factorization q = 1 := by
    have h1 : q ∣ Nat.card N := hAc ▸ card_dvd_of_le hA
    have h2 := (hq.dvd_iff_one_le_factorization Nat.card_pos.ne').mp h1
    have h3 : ¬ 2 ≤ (Nat.card N).factorization q := fun h =>
      hN ((hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h)
    omega
  have hc : ∀ C : Subgroup S, C ≤ N → Nat.card C = q →
      Nat.card (C.subgroupOf N) = q ^ (Nat.card N).factorization q := by
    intro C hC h
    rw [hf, pow_one, ← h]
    exact Nat.card_congr (subgroupOfEquivOfLe hC).toEquiv
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N (Sylow.ofCard _ (hc A hA hAc))
    (Sylow.ofCard _ (hc B hB hBc))
  refine ⟨g, g.2, fun x hx => ?_⟩
  have h1 : (⟨x, hA hx⟩ : N) ∈ (Sylow.ofCard _ (hc A hA hAc) : Subgroup N) := hx
  have h2 := Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) _ h1
  have h3 : g * ⟨x, hA hx⟩ * g⁻¹ ∈ (Sylow.ofCard _ (hc B hB hBc) : Subgroup N) := by
    rw [← hg]; exact h2
  exact h3

section pair

variable {S : Type} [Group S] [Finite S]
  {T : Subgroup S → Subgroup S → Subgroup S → ℕ → ℕ → Prop}
  (hT : ∀ P U W p q, T P U W p q ↔ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ P, a ^ p = 1) ∧ U ≠ ⊥ ∧
    (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) ∧ U ≤ normalizer (P : Set S) ∧
    (∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) ∧
    Nat.card W = q ∧ W ≤ normalizer (P : Set S) ∧ W ≤ normalizer (U : Set S) ∧
    (∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) ∧
    Nat.card (P ⊓ centralizer (W : Set S) : Subgroup S) = p ∧ IsCoatom (P ⊔ U ⊔ W))
include hT

theorem T_card {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) :
    Nat.card P = p ^ q ∧ P ≠ ⊥ ∧ (∀ a ∈ P, a ∈ U → a = 1) ∧
    Nat.card (P ⊔ U : Subgroup S) = Nat.card P * Nat.card U ∧
    Nat.card (P ⊔ U ⊔ W : Subgroup S) = Nat.card P * Nat.card U * q ∧
    ¬ q ∣ Nat.card P * Nat.card U ∧ W ≤ normalizer ((P ⊔ U : Subgroup S) : Set S) := by
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  have h1 := card_P hp hq P U W _ hPc hPe hU hUc hUP hf hW hWP hWU hWf rfl hZ
  have h2 : P ≠ ⊥ := by
    intro h
    rw [h, card_bot] at h1
    exact absurd h1 (Nat.one_lt_pow hq.ne_zero hp.one_lt).ne
  have h3 : ∀ a ∈ P, a ∈ U → a = 1 := by
    intro a ha haU
    by_contra h
    obtain ⟨x, hx, hx1⟩ := P.bot_or_exists_ne_one.resolve_left h2
    exact hx1 (hf a haU h x hx (hPc a ha x hx))
  refine ⟨h1, h2, h3, card_sup P U hUP h3,
    card_PUW P U W h2 hU hUc hUP hf hPc hW hWP hWU hWf, ?_, ?_⟩
  · intro h4
    rcases (Nat.Prime.dvd_mul hq).mp h4 with h5 | h5
    · rw [h1] at h5
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h5)).symm
    · have h6 := free_card hq W U hW hWU hWf
      have h7 := (Nat.modEq_zero_iff_dvd.mpr h5).symm.trans h6
      exact hq.one_lt.ne' (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp h7.symm))
  · intro w hw
    rw [mem_normalizer_iff]
    have key : ∀ w ∈ W, ∀ x ∈ P ⊔ U, w * x * w⁻¹ ∈ P ⊔ U := by
      intro w hw x hx
      obtain ⟨a, ha, u, hu, rfl⟩ := mem_sup' hUP hx
      have h5 := mul_mem (mem_sup_left (T := U) (nconj hWP hw ha))
        (mem_sup_right (S := P) (nconj hWU hw hu))
      convert h5 using 1; group
    refine fun x => ⟨key w hw x, fun hx => ?_⟩
    have := key _ (inv_mem hw) _ hx
    convert this using 1; group

theorem T_dec {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {x : S} (hx : x ∈ P ⊔ U ⊔ W) :
    ∃ a ∈ P, ∃ u ∈ U, ∃ w ∈ W, x = a * u * w := by
  obtain ⟨-, -, -, -, -, -, hn⟩ := T_card hT h
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  obtain ⟨y, hy, w, hw, rfl⟩ := mem_sup' hn hx
  obtain ⟨a, ha, u, hu, rfl⟩ := mem_sup' hUP hy
  exact ⟨a, ha, u, hu, w, hw, rfl⟩

/-- `W` meets `P U` trivially. -/
theorem T_HW {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {x : S} (hx : x ∈ P ⊔ U)
    (hxW : x ∈ W) : x = 1 := by
  obtain ⟨-, -, -, h4, -, h6, hn⟩ := T_card hT h
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one (pow_one_prime hW hxW)) with h7 | h7
  · exact orderOf_eq_one_iff.mp h7
  · have := orderOf_dvd_natCard (⟨x, hx⟩ : (P ⊔ U : Subgroup S))
    rw [Subgroup.orderOf_mk, h7, h4] at this
    exact absurd this h6

/-- An element of `M` that normalizes `W` is in `C_P(W) W`. -/
theorem T_NW {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {x : S} (hx : x ∈ P ⊔ U ⊔ W)
    (hxW : x ∈ normalizer (W : Set S)) :
    ∃ z ∈ P ⊓ centralizer (W : Set S), ∃ w ∈ W, x = z * w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hn⟩ := T_card hT h
  obtain ⟨a, ha, u, hu, w, hw, rfl⟩ := T_dec hT h hx
  have hHW : ∀ y, y ∈ P ⊔ U → y ∈ W → y = 1 := fun y => T_HW hT h
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  have hau : a * u ∈ normalizer (W : Set S) := by
    have := mul_mem hxW (inv_mem (le_normalizer (H := W) hw))
    rwa [mul_inv_cancel_right] at this
  have hH : a * u ∈ P ⊔ U := mul_mem (mem_sup_left ha) (mem_sup_right hu)
  have hc : ∀ v ∈ W, v * a * v⁻¹ = a ∧ v * u * v⁻¹ = u := by
    intro v hv
    have h7 : a * u * v * (a * u)⁻¹ * v⁻¹ = 1 := by
      refine hHW _ ?_ (mul_mem ((mem_normalizer_iff.mp hau v).mp hv) (inv_mem hv))
      have := mul_mem hH (nconj hn hv (inv_mem hH))
      convert this using 1; group
    have h8 : v * a * v⁻¹ * (v * u * v⁻¹) = a * u := by
      have : a * u = v * (a * u) * v⁻¹ := by
        rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h7
        rw [← h7, mul_inv_cancel_right]
      rw [this]; group
    have h9 : a⁻¹ * (v * a * v⁻¹) = u * (v * u * v⁻¹)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, h8, inv_mul_cancel_left]
    have h10 := h3 _ (mul_mem (inv_mem ha) (nconj hWP hv ha))
      (h9 ▸ mul_mem hu (inv_mem (nconj hWU hv hu)))
    refine ⟨(inv_mul_eq_one.mp h10).symm, ?_⟩
    rw [h9] at h10
    exact (mul_inv_eq_one.mp h10).symm
  have hu1 : u = 1 := by
    have hWb : W ≠ ⊥ := by
      rintro rfl
      rw [card_bot] at hW
      exact hq.one_lt.ne hW
    obtain ⟨v, hv, hv1⟩ := W.bot_or_exists_ne_one.resolve_left hWb
    exact hWf v hv hv1 u hu (mul_inv_eq_iff_eq_mul.mp (hc v hv).2)
  refine ⟨a, ⟨ha, mem_centralizer_iff.mpr fun v hv => mul_inv_eq_iff_eq_mul.mp (hc v hv).1⟩, w, hw, ?_⟩
  rw [hu1, mul_one]

/-- The elements of order `p` in `C_P(W) W`. -/
theorem T_tor {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {z w : S}
    (hz : z ∈ P ⊓ centralizer (W : Set S)) (hw : w ∈ W) (hzw : (z * w) ^ p = 1) : w = 1 := by
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  have h1 : Commute z w := (mem_centralizer_iff.mp hz.2 w hw).symm
  rw [h1.mul_pow, hPe z hz.1, one_mul] at hzw
  exact two_primes hp hq hpq hzw (pow_one_prime hW hw)

/-- `P U W` is the only maximal subgroup that contains `P`. -/
theorem T_max (hodd : Odd (Nat.card S))
    (huniq : ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)
    {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {M : Subgroup S} (hM : IsCoatom M)
    (hPM : P ≤ M) : M = P ⊔ U ⊔ W := by
  obtain ⟨h1, -⟩ := T_card hT h
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM'⟩ := (hT _ _ _ _ _).mp h
  have hq3 : 3 ≤ q := by
    have h3 : Odd q := hW ▸ hodd.of_dvd_nat (card_subgroup_dvd_card W)
    have h4 := hq.two_le
    rcases h4.eq_or_lt with h5 | h5
    · rw [← h5] at h3; exact absurd h3 (by decide)
    · exact h5
  obtain ⟨N, -, hN⟩ := huniq p p P P hp hp hPc hPe (h1 ▸ Nat.pow_le_pow_right hp.pos hq3) hPc hPe
    (h1 ▸ Nat.pow_le_pow_right hp.pos (by omega))
    (fun a ha => mem_centralizer_iff.mpr fun b hb => hPc b hb a ha)
  rw [hN M ⟨hM, hPM⟩, hN (P ⊔ U ⊔ W) ⟨hM', le_sup_left.trans le_sup_left⟩]

theorem T_NZ [IsSimpleGroup S] (hodd : Odd (Nat.card S))
    (huniq : ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)
    {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) :
    normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) ≤ P ⊔ U ⊔ W := by
  have hmax := fun M => T_max hT hodd huniq h (M := M)
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM'⟩ := (hT _ _ _ _ _).mp h
  have h1 : P ≤ normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) := by
    have key : ∀ x ∈ P, ∀ y ∈ P, x * y * x⁻¹ = y := fun x hx y hy => by
      rw [hPc x hx y hy, mul_inv_cancel_right]
    intro x hx
    rw [mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      have : x * y * x⁻¹ = y := key x hx y hy.1
      rw [this]; exact hy
    · intro hy
      have hyP : y ∈ P := by
        have := mul_mem (mul_mem (inv_mem hx) hy.1) hx
        convert this using 1; group
      have : x * y * x⁻¹ = y := key x hx y hyP
      rwa [this] at hy
  have h2 : normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) ≠ ⊤ := by
    intro h3
    rcases (normalizer_eq_top_iff.mp h3).eq_bot_or_eq_top with h4 | h4
    · rw [h4, card_bot] at hZ
      exact hp.one_lt.ne hZ
    · refine hM'.1 (top_le_iff.mp (h4 ▸ ?_))
      exact inf_le_left.trans (le_sup_left.trans le_sup_left)
  obtain ⟨M, hM, hle⟩ := max_over h2
  exact (hmax M hM (h1.trans hle)) ▸ hle

end pair

theorem norm_fin {S : Type} [Group S] [Finite S] {Z : Subgroup S} {g : S}
    (h : ∀ y ∈ Z, g * y * g⁻¹ ∈ Z) : g ∈ normalizer (Z : Set S) := by
  rw [mem_normalizer_iff]
  refine fun y => ⟨h y, fun hy => ?_⟩
  have h1 : Z.map (MulAut.conj g).toMonoidHom = Z := by
    refine eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    · rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
  rw [← h1] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  have h2 : g * x * g⁻¹ = g * y * g⁻¹ := hxy
  rwa [← mul_left_cancel (mul_right_cancel h2)]

theorem gen_of {S : Type} [Group S] [Finite S] {W : Subgroup S} {q : ℕ} (hq : q.Prime)
    (hW : Nat.card W = q) : ∃ w ∈ W, orderOf w = q ∧ W = zpowers w := by
  have hWb : W ≠ ⊥ := by
    rintro rfl
    rw [card_bot] at hW
    exact hq.one_lt.ne hW
  obtain ⟨w, hw, hw1⟩ := W.bot_or_exists_ne_one.resolve_left hWb
  have h1 : orderOf w = q := ((Nat.dvd_prime hq).mp
    (orderOf_dvd_of_pow_eq_one (pow_one_prime hW hw))).resolve_left fun h =>
      hw1 (orderOf_eq_one_iff.mp h)
  refine ⟨w, hw, h1, (eq_of_le_of_card_ge (zpowers_le.mpr hw) ?_).symm⟩
  rw [Nat.card_zpowers, h1, hW]

theorem cent_gen {S : Type} [Group S] {w a : S} :
    a ∈ centralizer ((zpowers w : Subgroup S) : Set S) ↔ a * w = w * a := by
  constructor
  · intro h; exact (mem_centralizer_iff.mp h w (mem_zpowers w)).symm
  · intro h
    refine mem_centralizer_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ((show Commute a w from h).zpow_right i).eq.symm

theorem cent_norm {S : Type} [Group S] {W : Subgroup S} :
    centralizer (W : Set S) ≤ normalizer (W : Set S) := by
  intro a ha
  have h : ∀ y ∈ W, a * y = y * a := fun y hy => (mem_centralizer_iff.mp ha y hy).symm
  rw [mem_normalizer_iff]
  intro y
  constructor
  · intro hy; rw [h y hy, mul_inv_cancel_right]; exact hy
  · intro hy
    have h1 := h _ hy
    have h2 : a * y * a⁻¹ = y := by
      have : a * (a * y * a⁻¹) * a⁻¹ = a * y * a⁻¹ := by rw [h1]; group
      have h3 := mul_left_cancel (mul_right_cancel this)
      exact h3
    rwa [h2] at hy

section pair2

variable {S : Type} [Group S] [Finite S]
  {T : Subgroup S → Subgroup S → Subgroup S → ℕ → ℕ → Prop}
  (hT : ∀ P U W p q, T P U W p q ↔ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ P, a ^ p = 1) ∧ U ≠ ⊥ ∧
    (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) ∧ U ≤ normalizer (P : Set S) ∧
    (∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) ∧
    Nat.card W = q ∧ W ≤ normalizer (P : Set S) ∧ W ≤ normalizer (U : Set S) ∧
    (∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) ∧
    Nat.card (P ⊓ centralizer (W : Set S) : Subgroup S) = p ∧ IsCoatom (P ⊔ U ⊔ W))
include hT

/-- The centralizer of `W` does not normalize `Z = C_P(W)`. -/
theorem T_key {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q)
    (hNZ : normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) ≤ P ⊔ U ⊔ W)
    (hloc : ∀ p, p.Prime → p ∣ Nat.card S →
      ∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) :
    ¬ centralizer (W : Set S) ≤ normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) := by
  intro hc
  have hNW := fun x => T_NW hT h (x := x)
  have htor := fun z w => T_tor hT h (z := z) (w := w)
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  have : Fact q.Prime := ⟨hq⟩
  have h1 : normalizer (W : Set S) ≤ normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) := by
    intro g hg
    refine norm_fin fun z hz => ?_
    have h2 : g * z * g⁻¹ ∈ centralizer (W : Set S) := by
      refine mem_centralizer_iff.mpr fun v hv => ?_
      have h3 := mem_centralizer_iff.mp hz.2 _
        ((mem_normalizer_iff.mp (inv_mem hg) v).mp hv)
      have h4 : v = g * (g⁻¹ * v * g⁻¹⁻¹) * g⁻¹ := by group
      calc v * (g * z * g⁻¹) = g * (g⁻¹ * v * g⁻¹⁻¹ * z) * g⁻¹ := by group
        _ = g * (z * (g⁻¹ * v * g⁻¹⁻¹)) * g⁻¹ := by rw [h3]
        _ = _ := by group
    obtain ⟨z', hz', w', hw', hzw⟩ := hNW _ (hNZ (hc h2)) (cent_norm h2)
    have h5 : (z' * w') ^ p = 1 := by
      rw [← hzw, conj_pow, hPe z hz.1, mul_one, mul_inv_cancel]
    rw [hzw, htor z' w' hz' hw' h5, mul_one]
    exact hz'
  have h2 : ∀ g ∈ normalizer (W : Set S), ∃ z ∈ P ⊓ centralizer (W : Set S), ∃ w ∈ W, g = z * w :=
    fun g hg => hNW g (hNZ (h1 hg)) hg
  obtain ⟨X, hX⟩ := (IsPGroup.of_card (n := 1) (by rw [hW, pow_one]) : IsPGroup q W).exists_le_sylow
  have hXW : (X : Subgroup S) = W := by
    refine syl_eq X.isPGroup' hX fun a ha hn => ?_
    obtain ⟨z, hz, w, hw, rfl⟩ := h2 a hn
    have hzX : z ∈ (X : Subgroup S) := (mul_mem_cancel_right (hX hw)).mp ha
    obtain ⟨k, hk⟩ := X.isPGroup' ⟨z, hzX⟩
    have hk' : z ^ q ^ k = 1 := by simpa using congrArg Subtype.val hk
    have h4 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk') (orderOf_dvd_of_pow_eq_one (hPe z hz.1))
    rw [Nat.Coprime.pow_left k ((Nat.coprime_primes hq hp).mpr hpq.symm), Nat.dvd_one,
      orderOf_eq_one_iff] at h4
    rw [h4, one_mul]; exact hw
  refine hloc q hq (hW ▸ card_subgroup_dvd_card W) X ?_
  change normalizer ((X : Subgroup S) : Set S) ≤ centralizer ((X : Subgroup S) : Set S)
  rw [hXW]
  intro g hg
  obtain ⟨z, hz, w, hw, rfl⟩ := h2 g hg
  obtain ⟨w0, hw0, -, hWg⟩ := gen_of hq hW
  refine mul_mem hz.2 (mem_centralizer_iff.mpr fun v hv => ?_)
  rw [hWg] at hw hv
  obtain ⟨i, rfl⟩ := hw
  obtain ⟨j, rfl⟩ := hv
  exact ((Commute.refl w0).zpow_zpow j i).eq

/-- A maximal subgroup over `N(W)` is not a Frobenius group. -/
theorem T_notF (hodd : Odd (Nat.card S)) {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q)
    (hNZ : normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) ≤ P ⊔ U ⊔ W)
    (hloc : ∀ p, p.Prime → p ∣ Nat.card S →
      ∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S))
    {N K : Subgroup S} (hWN : normalizer (W : Set S) ≤ N) (hK0 : K ≠ ⊥)
    (hKn : Group.IsNilpotent K) (hMK : N ≤ normalizer (K : Set S))
    (hC : ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ N ≤ K) : False := by
  have hkey := T_key hT h hNZ hloc
  have hNW := fun x => T_NW hT h (x := x)
  have htor := fun z w => T_tor hT h (z := z) (w := w)
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  set Z := P ⊓ centralizer (W : Set S) with hZdef
  have hZe : ∀ z ∈ Z, z ^ p = 1 := fun z hz => hPe z hz.1
  have hZW : Z ≤ centralizer (W : Set S) := inf_le_right
  obtain ⟨w, hw, hwo, hWw⟩ := gen_of hq hW
  obtain ⟨z, hz, hzo, hZz⟩ := gen_of hp hZ
  have hCN : centralizer (W : Set S) ≤ N := cent_norm.trans hWN
  have hdec : ∀ b ∈ centralizer (W : Set S), b ∈ normalizer (Z : Set S) →
      ∃ z' ∈ Z, ∃ w' ∈ W, b = z' * w' := fun b hb hb' => hNW b (hNZ hb') (cent_norm hb)
  have hw1 : w ≠ 1 := fun h => by rw [h, orderOf_one] at hwo; exact hq.one_lt.ne hwo
  by_cases hwK : w ∈ K
  · have hCK : centralizer (W : Set S) ≤ K := by
      refine le_trans (le_inf ?_ hCN) (hC w hwK hw1)
      intro a ha
      exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp ha w hw).symm
    have hnil : Group.IsNilpotent (centralizer (W : Set S)) := nil_sub hCK hKn
    have hlt : (normalizer (Z : Set S)).subgroupOf (centralizer (W : Set S)) < ⊤ :=
      lt_top_iff_ne_top.mpr fun h1 => hkey (subgroupOf_eq_top.mp h1)
    obtain ⟨⟨g, hg⟩, hg1, hg2⟩ :=
      SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent _ hlt)
    refine hg2 (mem_subgroupOf.mpr (norm_fin fun y hy => ?_))
    have h1 : (⟨y, hZW hy⟩ : centralizer (W : Set S)) ∈
        (normalizer (Z : Set S)).subgroupOf (centralizer (W : Set S)) :=
      mem_subgroupOf.mpr (le_normalizer hy)
    have h2 : g * y * g⁻¹ ∈ normalizer (Z : Set S) :=
      mem_subgroupOf.mp ((mem_normalizer_iff.mp hg1 _).mp h1)
    obtain ⟨z', hz', w', hw', hzw⟩ := hdec _ (mul_mem (mul_mem hg (hZW hy)) (inv_mem hg)) h2
    have h5 : (z' * w') ^ p = 1 := by
      rw [← hzw, conj_pow, hZe y hy, mul_one, mul_inv_cancel]
    rw [hzw, htor z' w' hz' hw' h5, mul_one]
    exact hz'
  · have hout : ∀ a ∈ centralizer (W : Set S), ∀ r : ℕ, r.Prime → orderOf a = r → a ∉ K := by
      intro a ha r hr har haK
      refine hwK (hC a haK (fun h => ?_) ⟨mem_centralizer_singleton_iff.mpr
        (mem_centralizer_iff.mp ha w hw), hWN (le_normalizer hw)⟩)
      rw [h, orderOf_one] at har; exact hr.one_lt.ne har
    have hzc : ∀ a ∈ centralizer (W : Set S), a ∈ normalizer (Z : Set S) → a * z = z * a := by
      intro a ha haN
      obtain ⟨z', hz', w', hw', rfl⟩ := hdec a ha haN
      have h1 : Commute z' z := hPc z' hz'.1 z hz.1
      have h2 : Commute w' z := mem_centralizer_iff.mp hz.2 w' hw'
      exact (h1.mul_left h2).eq
    have hcz : ∀ a, a * z = z * a → a ∈ normalizer (Z : Set S) := by
      intro a ha
      rw [hZz]
      exact cent_norm (cent_gen.mpr ha)
    have hwC : w ∈ centralizer (W : Set S) := by rw [hWw]; exact cent_gen.mpr rfl
    have hsub : ∀ {a b : centralizer (W : Set S)}, (b : S) ∈ zpowers (a : S) → b ∈ zpowers a := by
      rintro a b ⟨i, hi⟩
      exact ⟨i, Subtype.ext (by simpa using hi)⟩
    have hsub' : ∀ {a b : centralizer (W : Set S)}, b ∈ zpowers a → (b : S) ∈ zpowers (a : S) := by
      rintro a b ⟨i, hi⟩
      exact ⟨i, by simpa using congrArg Subtype.val hi⟩
    have hfin := frob_core (G := centralizer (W : Set S))
      (hodd.of_dvd_nat (card_subgroup_dvd_card _)) hp hq hpq
      (z := ⟨z, hZW hz⟩) (w := ⟨w, hwC⟩) (by rw [Subgroup.orderOf_mk, hzo])
      (by rw [Subgroup.orderOf_mk, hwo])
      (fun a => Subtype.ext (mem_centralizer_iff.mp a.2 w hw).symm)
      (fun a ha => Subtype.ext (hzc a a.2 (by
        have h1 := hsub' ((mem_normalizer_iff.mp ha _).mp (mem_zpowers _))
        rw [hZz]
        exact norm_z hp hzo h1)))
      (fun a ha => by
        obtain ⟨z', hz', w', hw', hzw⟩ := hdec a a.2 (hcz a (congrArg Subtype.val ha))
        have hw'C : w' ∈ centralizer (W : Set S) := by
          rw [hWw] at hw' ⊢
          obtain ⟨i, rfl⟩ := hw'
          exact cent_gen.mpr ((Commute.refl w).zpow_left i).eq
        exact ⟨⟨z', hZW hz'⟩, hsub (hZz ▸ hz'), ⟨w', hw'C⟩, hsub (hWw ▸ hw'), Subtype.ext hzw⟩)
      (fun r t a b hr ht ha hb hab => Subtype.ext
        (F2 hK0 hKn hMK hC hr ht (hCN a.2) (hCN b.2)
          (hout a a.2 r hr (by rw [Subgroup.orderOf_coe, ha]))
          (by rw [Subgroup.orderOf_coe, ha]) (by rw [Subgroup.orderOf_coe, hb]) (hsub' hab)))
      (fun r a b hr ha hb hab => hsub
        (F3 hK0 hKn hMK hC hr (hCN a.2) (hCN b.2)
          (hout a a.2 r hr (by rw [Subgroup.orderOf_coe, ha]))
          (by rw [Subgroup.orderOf_coe, ha]) (by simpa using congrArg Subtype.val hb)
          (congrArg Subtype.val hab)))
    exact hkey fun a ha => hcz a (congrArg Subtype.val (hfin ⟨a, ha⟩))

/-- An element of prime order outside `P U` has order `q`. -/
theorem T_out {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {x : S} (hx : x ∈ P ⊔ U ⊔ W)
    (hxH : x ∉ P ⊔ U) {r : ℕ} (hr : r.Prime) (hxr : orderOf x = r) : r = q := by
  obtain ⟨-, -, -, -, -, -, hn⟩ := T_card hT h
  have hHW : ∀ y, y ∈ P ⊔ U → y ∈ W → y = 1 := fun y => T_HW hT h
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  obtain ⟨a, ha, w, hw, rfl⟩ := mem_sup' hn hx
  by_contra hrq
  refine hxH ?_
  obtain ⟨c, hc, h1⟩ := pow_dec ha (hn hw) r
  rw [orderOf_dvd_iff_pow_eq_one.mp hxr.dvd] at h1
  have h2 : w ^ r = 1 := by
    refine hHW _ ?_ (pow_mem hw r)
    rw [← inv_eq_of_mul_eq_one_right h1.symm]
    exact inv_mem hc
  rw [two_primes hr hq hrq h2 (pow_one_prime hW hw), mul_one]
  exact ha

/-- The bundle is invariant under conjugation by an element of `M`. -/
theorem T_conj {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {n : S} (hn : n ∈ P ⊔ U ⊔ W) :
    T P (U.map (MulAut.conj n).toMonoidHom) (W.map (MulAut.conj n).toMonoidHom) p q ∧
    P ⊔ U.map (MulAut.conj n).toMonoidHom ⊔ W.map (MulAut.conj n).toMonoidHom = P ⊔ U ⊔ W := by
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  have hnP : n ∈ normalizer (P : Set S) := (sup_le (sup_le le_normalizer hUP) hWP) hn
  have hPm : P.map (MulAut.conj n).toMonoidHom = P := by
    refine eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (mem_normalizer_iff.mp hnP x).mp hx
    · rw [Subgroup.card_map_of_injective (MulAut.conj n).injective]
  have hMm : (P ⊔ U ⊔ W).map (MulAut.conj n).toMonoidHom = P ⊔ U ⊔ W := by
    refine eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_mem (mul_mem hn hx) (inv_mem hn)
    · rw [Subgroup.card_map_of_injective (MulAut.conj n).injective]
  have hE : P ⊔ U.map (MulAut.conj n).toMonoidHom ⊔ W.map (MulAut.conj n).toMonoidHom =
      P ⊔ U ⊔ W := by
    conv_rhs => rw [← hMm, Subgroup.map_sup, Subgroup.map_sup, hPm]
  have hcm : ∀ a b : S, n * a * n⁻¹ * (n * b * n⁻¹) = n * b * n⁻¹ * (n * a * n⁻¹) → a * b = b * a := by
    intro a b hab
    have h1 : n * (a * b) * n⁻¹ = n * (b * a) * n⁻¹ := by
      calc _ = n * a * n⁻¹ * (n * b * n⁻¹) := by group
        _ = _ := hab
        _ = _ := by group
    exact mul_left_cancel (mul_right_cancel h1)
  have hcm' : ∀ a b : S, a * b = b * a → n * a * n⁻¹ * (n * b * n⁻¹) = n * b * n⁻¹ * (n * a * n⁻¹) := by
    intro a b hab
    calc _ = n * (a * b) * n⁻¹ := by group
      _ = n * (b * a) * n⁻¹ := by rw [hab]
      _ = _ := by group
  have hPn : ∀ x ∈ P, ∃ y ∈ P, x = n * y * n⁻¹ := by
    intro x hx
    rw [← hPm] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨y, hy, hyx.symm⟩
  have hone : ∀ x : S, n * x * n⁻¹ ≠ 1 → x ≠ 1 := by
    rintro _ h rfl; exact h (by simp)
  refine ⟨(hT _ _ _ _ _).mpr ⟨hp, hq, hpq, hPc, hPe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hE ▸ hM⟩, hE⟩
  · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj n).injective]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact hcm' a b (hUc a ha b hb)
  · rintro _ ⟨a, ha, rfl⟩
    exact mul_mem (mul_mem hnP (hUP ha)) (inv_mem hnP)
  · rintro _ ⟨a, ha, rfl⟩ h1 x hx hax
    obtain ⟨y, hy, rfl⟩ := hPn x hx
    rw [hf a ha (hone a h1) y hy (hcm _ _ hax)]; simp
  · rw [Subgroup.card_map_of_injective (MulAut.conj n).injective, hW]
  · rintro _ ⟨a, ha, rfl⟩
    exact mul_mem (mul_mem hnP (hWP ha)) (inv_mem hnP)
  · rintro _ ⟨a, ha, rfl⟩
    refine norm_fin ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨a * u * a⁻¹, nconj hWU ha hu, ?_⟩
    change n * (a * u * a⁻¹) * n⁻¹ = n * a * n⁻¹ * (n * u * n⁻¹) * (n * a * n⁻¹)⁻¹
    group
  · rintro _ ⟨a, ha, rfl⟩ h1 _ ⟨u, hu, rfl⟩ hau
    have := hWf a ha (hone a h1) u hu (hcm _ _ hau)
    change n * u * n⁻¹ = 1
    rw [this]; simp
  · have h1 : P ⊓ centralizer ((W.map (MulAut.conj n).toMonoidHom : Subgroup S) : Set S) =
        (P ⊓ centralizer (W : Set S)).map (MulAut.conj n).toMonoidHom := by
      ext x
      constructor
      · rintro ⟨hx, hxc⟩
        obtain ⟨y, hy, rfl⟩ := hPn x hx
        refine ⟨y, ⟨hy, mem_centralizer_iff.mpr fun v hv => ?_⟩, rfl⟩
        exact hcm _ _ (mem_centralizer_iff.mp hxc _ ⟨v, hv, rfl⟩)
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(mem_normalizer_iff.mp hnP y).mp hy.1, mem_centralizer_iff.mpr ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        exact hcm' _ _ (mem_centralizer_iff.mp hy.2 v hv)
    rw [h1, Subgroup.card_map_of_injective (MulAut.conj n).injective, hZ]

end pair2

/-- **Counting.** Two trivial intersection sets with no common conjugate. -/
theorem count {G : Type} [Group G] [Finite G] (A B D E : Finset G)
    (hA : ∀ g, ∀ x ∈ A, g * x * g⁻¹ ∈ A → g ∈ D) (hB : ∀ g, ∀ x ∈ B, g * x * g⁻¹ ∈ B → g ∈ E)
    (hAB : ∀ g, ∀ x ∈ A, g * x * g⁻¹ ∉ B) :
    A.card * E.card + B.card * D.card ≤ D.card * E.card := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have key : ∀ A D : Finset G, (∀ g, ∀ x ∈ A, g * x * g⁻¹ ∈ A → g ∈ D) →
      Fintype.card G * A.card ≤
        D.card * ((Finset.univ ×ˢ A).image fun t : G × G => t.1 * t.2 * t.1⁻¹).card := by
    intro A D hA
    have h1 := Finset.card_le_mul_card_image (f := fun t : G × G => t.1 * t.2 * t.1⁻¹)
      (Finset.univ ×ˢ A) D.card ?_
    · rwa [Finset.card_product, Finset.card_univ] at h1
    intro y hy
    obtain ⟨⟨g0, x0⟩, h0, rfl⟩ := Finset.mem_image.mp hy
    have hx0 : x0 ∈ A := (Finset.mem_product.mp h0).2
    refine Finset.card_le_card_of_injOn (fun t : G × G => t.1⁻¹ * g0) ?_ ?_
    · rintro ⟨g, x⟩ ht
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp ht
      have hx : x ∈ A := (Finset.mem_product.mp h2).2
      change g * x * g⁻¹ = g0 * x0 * g0⁻¹ at h3
      refine hA _ x0 hx0 ?_
      have h4 : g⁻¹ * g0 * x0 * (g⁻¹ * g0)⁻¹ = x := by
        calc _ = g⁻¹ * (g0 * x0 * g0⁻¹) * g := by group
          _ = x := by rw [← h3]; group
      change g⁻¹ * g0 * x0 * (g⁻¹ * g0)⁻¹ ∈ A
      rw [h4]; exact hx
    · rintro ⟨g, x⟩ ht ⟨g', x'⟩ ht' h
      have h2 : g * x * g⁻¹ = g0 * x0 * g0⁻¹ := (Finset.mem_filter.mp ht).2
      have h3 : g' * x' * g'⁻¹ = g0 * x0 * g0⁻¹ := (Finset.mem_filter.mp ht').2
      have h4 : g = g' := inv_injective (mul_right_cancel h)
      subst h4
      exact Prod.ext rfl (mul_left_cancel (mul_right_cancel (h2.trans h3.symm)))
  have h1 := key A D hA
  have h2 := key B E hB
  have h3 : Disjoint ((Finset.univ ×ˢ A).image fun t : G × G => t.1 * t.2 * t.1⁻¹)
      ((Finset.univ ×ˢ B).image fun t : G × G => t.1 * t.2 * t.1⁻¹) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨⟨g, x⟩, h, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨g', x'⟩, h', h4⟩ := Finset.mem_image.mp hy'
    change g' * x' * g'⁻¹ = g * x * g⁻¹ at h4
    refine hAB (g'⁻¹ * g) x (Finset.mem_product.mp h).2 ?_
    have h5 : g'⁻¹ * g * x * (g'⁻¹ * g)⁻¹ = x' := by
      calc _ = g'⁻¹ * (g * x * g⁻¹) * g' := by group
        _ = x' := by rw [← h4]; group
    rw [h5]; exact (Finset.mem_product.mp h').2
  have h4 := Finset.card_union_of_disjoint h3 ▸ Finset.card_le_univ
    (((Finset.univ ×ˢ A).image fun t : G × G => t.1 * t.2 * t.1⁻¹) ∪
      ((Finset.univ ×ˢ B).image fun t : G × G => t.1 * t.2 * t.1⁻¹))
  set a := ((Finset.univ ×ˢ A).image fun t : G × G => t.1 * t.2 * t.1⁻¹).card
  set b := ((Finset.univ ×ˢ B).image fun t : G × G => t.1 * t.2 * t.1⁻¹).card
  have h5 : 0 < Fintype.card G := Fintype.card_pos
  refine Nat.le_of_mul_le_mul_left (c := Fintype.card G) ?_ h5
  calc Fintype.card G * (A.card * E.card + B.card * D.card)
      = Fintype.card G * A.card * E.card + Fintype.card G * B.card * D.card := by ring
    _ ≤ D.card * a * E.card + E.card * b * D.card :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _ h2)
    _ = (a + b) * (D.card * E.card) := by ring
    _ ≤ Fintype.card G * (D.card * E.card) := Nat.mul_le_mul_right _ h4

theorem coatom_conj {S : Type} [Group S] {M : Subgroup S} (hM : IsCoatom M) (g : S) :
    IsCoatom (M.map (MulAut.conj g).toMonoidHom) :=
  ((MulAut.conj g).mapSubgroup.isCoatom_iff M).mpr hM

theorem num {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (hpq : p ≠ q) (hp4 : p ≠ 4)
    (hq4 : q ≠ 4) : p * q < 2 * ((p - 1) * (q - 1)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h1 : 3 + a - 1 = a + 2 := by omega
  have h2 : 3 + b - 1 = b + 2 := by omega
  rw [h1, h2]
  have : 2 ≤ a + b := by omega
  nlinarith [Nat.zero_le (a * b)]

section pair3

variable {S : Type} [Group S] [Finite S]
  {T : Subgroup S → Subgroup S → Subgroup S → ℕ → ℕ → Prop}
  (hT : ∀ P U W p q, T P U W p q ↔ p.Prime ∧ q.Prime ∧ p ≠ q ∧
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ P, a ^ p = 1) ∧ U ≠ ⊥ ∧
    (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) ∧ U ≤ normalizer (P : Set S) ∧
    (∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) ∧
    Nat.card W = q ∧ W ≤ normalizer (P : Set S) ∧ W ≤ normalizer (U : Set S) ∧
    (∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) ∧
    Nat.card (P ⊓ centralizer (W : Set S) : Subgroup S) = p ∧ IsCoatom (P ⊔ U ⊔ W))
include hT

/-- An element of `P U` outside `P` is conjugate into `U`, and its centralizer in `M` is there. -/
theorem T_U {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {a u : S} (ha : a ∈ P) (hu : u ∈ U)
    (hu1 : u ≠ 1) : ∃ c ∈ P, ∀ x ∈ P ⊔ U ⊔ W, x * (a * u) = a * u * x → c⁻¹ * x * c ∈ U := by
  obtain ⟨-, -, h3, -, -, -, hn⟩ := T_card hT h
  have hdec := fun x => T_dec hT h (x := x)
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  let f : P → P := fun c => ⟨c * (u * (c : S)⁻¹ * u⁻¹), mul_mem c.2 (nconj hUP hu (inv_mem c.2))⟩
  have hfi : Function.Injective f := by
    intro c d hcd
    have h4 : (c : S) * (u * (c : S)⁻¹ * u⁻¹) = d * (u * (d : S)⁻¹ * u⁻¹) := congrArg Subtype.val hcd
    have h5 : (d : S)⁻¹ * c = u * ((d : S)⁻¹ * c) * u⁻¹ := by
      calc (d : S)⁻¹ * c = (d : S)⁻¹ * (c * (u * (c : S)⁻¹ * u⁻¹)) * (u * c * u⁻¹) := by group
        _ = (d : S)⁻¹ * (d * (u * (d : S)⁻¹ * u⁻¹)) * (u * c * u⁻¹) := by rw [h4]
        _ = _ := by group
    have h6 := hf u hu hu1 ((d : S)⁻¹ * c) (mul_mem (inv_mem d.2) c.2)
      (mul_inv_eq_iff_eq_mul.mp h5.symm)
    exact Subtype.ext (inv_mul_eq_one.mp h6).symm
  obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.mp hfi ⟨a, ha⟩
  have hca : (c : S) * (u * (c : S)⁻¹ * u⁻¹) = a := congrArg Subtype.val hc
  have hcM : (c : S) ∈ P ⊔ U ⊔ W := mem_sup_left (mem_sup_left c.2)
  refine ⟨c, c.2, fun x hx hxa => ?_⟩
  have hy : (c : S)⁻¹ * x * c * u = u * ((c : S)⁻¹ * x * c) := by
    have h4 : a * u = c * u * (c : S)⁻¹ := by rw [← hca]; group
    rw [h4] at hxa
    calc _ = (c : S)⁻¹ * (x * (c * u * (c : S)⁻¹)) * c := by group
      _ = (c : S)⁻¹ * (c * u * (c : S)⁻¹ * x) * c := by rw [hxa]
      _ = _ := by group
  obtain ⟨b, hb, v, hv, t, ht, hyd⟩ := hdec _ (mul_mem (mul_mem (inv_mem hcM) hx) hcM)
  rw [hyd] at hy ⊢
  have hu1' := nconj hWU ht hu
  set u1 := t * u * t⁻¹ with hu1def
  have h5 : b * u1 * b⁻¹ = u := by
    have h6 : v * u1 * v⁻¹ = u1 := by rw [hUc v hv u1 hu1', mul_inv_cancel_right]
    calc b * u1 * b⁻¹ = b * (v * u1 * v⁻¹) * b⁻¹ := by rw [h6]
      _ = b * v * t * u * (b * v * t)⁻¹ := by rw [hu1def]; group
      _ = u := by rw [hy]; group
  have h6 : b * (u1 * b⁻¹ * u1⁻¹) = u * u1⁻¹ := by rw [← h5]; group
  have h7 := h3 _ (mul_mem hb (nconj hUP hu1' (inv_mem hb))) (h6 ▸ mul_mem hu (inv_mem hu1'))
  have h8 : u = u1 := by rw [h6] at h7; exact mul_inv_eq_one.mp h7
  have hb1 : b = 1 := by
    refine hf u hu hu1 b hb ?_
    rw [← h8] at h5
    exact (mul_inv_eq_iff_eq_mul.mp h5).symm
  have ht1 : t = 1 := by
    by_contra h9
    exact hu1 (hWf t ht h9 u hu (mul_inv_eq_iff_eq_mul.mp (hu1def ▸ h8.symm)))
  rw [hb1, ht1, one_mul, mul_one]
  exact hv

/-- **The partner.** The maximal subgroup over `N(W)` is `Q V Z` with `Z = C_P(W)` and
`C_Q(Z) = W`. -/
theorem T_partner {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q)
    (hNZ : normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) ≤ P ⊔ U ⊔ W)
    (hloc : ∀ p, p.Prime → p ∣ Nat.card S →
      ∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S))
    {P' U' W' : Subgroup S} {p' q' : ℕ} (h' : T P' U' W' p' q')
    (hWN : normalizer (W : Set S) ≤ P' ⊔ U' ⊔ W') :
    ∃ V : Subgroup S, T P' V (P ⊓ centralizer (W : Set S)) q p ∧
      P' ⊓ centralizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) = W := by
  have hkey := T_key hT h hNZ hloc
  obtain ⟨-, -, -, -, h5', h6', hn'⟩ := T_card hT h'
  have hout := fun x => T_out hT h' (x := x)
  have hUU := fun a u => T_U hT h' (a := a) (u := u)
  have hNW' := fun x => T_NW hT h' (x := x)
  have hconj := fun n => T_conj hT h' (n := n)
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  obtain ⟨hp', hq', hpq', hPc', hPe', hU', hUc', hUP', hf', hW', hWP', hWU', hWf', hZ', hM'⟩ :=
    (hT _ _ _ _ _).mp h'
  set Z := P ⊓ centralizer (W : Set S) with hZdef
  obtain ⟨w, hw, hwo, hWw⟩ := gen_of hq hW
  obtain ⟨z, hz, hzo, hZz⟩ := gen_of hp hZ
  have hw1 : w ≠ 1 := fun h => by rw [h, orderOf_one] at hwo; exact hq.one_lt.ne hwo
  have hz1 : z ≠ 1 := fun h => by rw [h, orderOf_one] at hzo; exact hp.one_lt.ne hzo
  have hCN : centralizer (W : Set S) ≤ P' ⊔ U' ⊔ W' := cent_norm.trans hWN
  have hbad : ¬ ∀ a ∈ centralizer (W : Set S), a * z = z * a := fun h1 => hkey fun a ha => by
    rw [hZz]; exact cent_norm (cent_gen.mpr (h1 a ha))
  have hzC : z ∈ centralizer (W : Set S) := hz.2
  have hcw : ∀ a ∈ centralizer (W : Set S), a * w = w * a := fun a ha =>
    (mem_centralizer_iff.mp ha w hw).symm
  have hwN : w ∈ P' ⊔ U' ⊔ W' := hWN (le_normalizer hw)
  have hsq : ¬ q' ^ 2 ∣ Nat.card (P' ⊔ U' ⊔ W' : Subgroup S) := by
    rw [h5', pow_two]
    exact fun h1 => h6' (Nat.dvd_of_mul_dvd_mul_right hq'.pos h1)
  by_cases hwH : w ∈ P' ⊔ U'
  · obtain ⟨a, ha, u, hu, hau⟩ := mem_sup' hUP' hwH
    by_cases hu1 : u = 1
    · -- `W ≤ P'`
      have hwP : w ∈ P' := by rw [hau, hu1, mul_one]; exact ha
      have hqp : q = p' := (Nat.prime_dvd_prime_iff_eq hq hp').mp
        (hwo ▸ orderOf_dvd_of_pow_eq_one (hPe' w hwP))
      subst hqp
      have hzH : z ∉ P' ⊔ U' := by
        intro hzH
        obtain ⟨b, hb, v, hv, hbv⟩ := mem_sup' hUP' hzH
        have h1 : v * w = w * v := by
          have h2 := hcw z hzC
          rw [hbv] at h2
          have h3 : b * (v * w) = b * (w * v) := by
            calc b * (v * w) = b * v * w := by group
              _ = w * (b * v) := h2
              _ = w * b * v := by group
              _ = b * w * v := by rw [hPc' w hwP b hb]
              _ = _ := by group
          exact mul_left_cancel h3
        have hv1 : v = 1 := by
          by_contra hv1
          exact hw1 (hf' v hv hv1 w hwP h1)
        rw [hv1, mul_one] at hbv
        exact hz1 (two_primes hp hq hpq (hPe z hz.1) (hPe' z (hbv ▸ hb)))
      have hpq2 := hout z (hCN hzC) hzH hp hzo
      subst hpq2
      obtain ⟨n, hn, hnc⟩ := conj_syl hq' (le_sup_right : W' ≤ P' ⊔ U' ⊔ W')
        ((inf_le_right : Z ≤ _).trans hCN) hW' hZ hsq
      have hmap : W'.map (MulAut.conj n).toMonoidHom = Z := by
        refine eq_of_le_of_card_ge ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          exact hnc x hx
        · rw [Subgroup.card_map_of_injective (MulAut.conj n).injective, hW', hZ]
      obtain ⟨h1, -⟩ := hconj n hn
      rw [hmap] at h1
      refine ⟨_, h1, ?_⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := (hT _ _ _ _ _).mp h1
      refine (eq_of_le_of_card_ge (le_inf ?_ ?_) (by rw [h2, hW])).symm
      · rw [hWw]; exact zpowers_le.mpr hwP
      · exact fun v hv => mem_centralizer_iff.mpr fun y hy => (mem_centralizer_iff.mp hy.2 v hv).symm
    · exfalso
      obtain ⟨c, hc, hcU⟩ := hUU a u ha hu hu1
      rw [← hau] at hcU
      refine hbad fun g hg => ?_
      have h1 := hUc' _ (hcU g (hCN hg) (hcw g hg)) _ (hcU z (hCN hzC) (hcw z hzC))
      calc g * z = c * (c⁻¹ * g * c * (c⁻¹ * z * c)) * c⁻¹ := by group
        _ = c * (c⁻¹ * z * c * (c⁻¹ * g * c)) * c⁻¹ := by rw [h1]
        _ = z * g := by group
  · exfalso
    have hqq := hout w hwN hwH hq hwo
    subst hqq
    obtain ⟨n, hn, hnc⟩ := conj_syl hq (le_normalizer.trans hWN) (le_sup_right : W' ≤ P' ⊔ U' ⊔ W')
      hW hW' hsq
    have hmap : W.map (MulAut.conj n).toMonoidHom = W' := by
      refine eq_of_le_of_card_ge ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hnc x hx
      · rw [Subgroup.card_map_of_injective (MulAut.conj n).injective, hW', hW]
    have hd : ∀ g ∈ centralizer (W : Set S), ∃ z' ∈ P' ⊓ centralizer (W' : Set S), ∃ w' ∈ W',
        n * g * n⁻¹ = z' * w' := by
      intro g hg
      refine hNW' _ (mul_mem (mul_mem hn (hCN hg)) (inv_mem hn)) (cent_norm ?_)
      refine mem_centralizer_iff.mpr ?_
      rw [← hmap]
      rintro _ ⟨v, hv, rfl⟩
      change n * v * n⁻¹ * (n * g * n⁻¹) = n * g * n⁻¹ * (n * v * n⁻¹)
      calc _ = n * (v * g) * n⁻¹ := by group
        _ = n * (g * v) * n⁻¹ := by rw [mem_centralizer_iff.mp hg v hv]
        _ = _ := by group
    obtain ⟨w0, hw0, -, hWg⟩ := gen_of hq hW'
    have hWc' : ∀ a ∈ W', ∀ b ∈ W', a * b = b * a := by
      rw [hWg]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ((Commute.refl w0).zpow_zpow i j).eq
    refine hbad fun g hg => ?_
    obtain ⟨z1, hz1, w1, hw1, h1⟩ := hd g hg
    obtain ⟨z2, hz2, w2, hw2, h2⟩ := hd z hzC
    have h3 : Commute (z1 * w1) (z2 * w2) := by
      have e1 : Commute z1 z2 := hPc' z1 hz1.1 z2 hz2.1
      have e2 : Commute w1 w2 := hWc' w1 hw1 w2 hw2
      have e3 : Commute w1 z2 := mem_centralizer_iff.mp hz2.2 w1 hw1
      have e4 : Commute w2 z1 := mem_centralizer_iff.mp hz1.2 w2 hw2
      exact (e1.mul_right e4.symm).mul_left (e3.mul_right e2)
    have h4 := h3.eq
    rw [← h1, ← h2] at h4
    calc g * z = n⁻¹ * (n * g * n⁻¹ * (n * z * n⁻¹)) * n := by group
      _ = n⁻¹ * (n * z * n⁻¹ * (n * g * n⁻¹)) * n := by rw [h4]
      _ = z * g := by group

/-- If the subgroups `C_P(W)` are conjugate, then the maximal subgroups are conjugate. -/
theorem T_same {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q)
    (hmax : ∀ M : Subgroup S, IsCoatom M → P ≤ M → M = P ⊔ U ⊔ W)
    {P' U' W' : Subgroup S} {p' q' : ℕ} (h' : T P' U' W' p' q')
    (hNZ' : normalizer ((P' ⊓ centralizer (W' : Set S) : Subgroup S) : Set S) ≤ P' ⊔ U' ⊔ W')
    {g y : S} (hy : y ∈ P ⊓ centralizer (W : Set S)) (hy1 : y ≠ 1)
    (hg : g * y * g⁻¹ ∈ P' ⊓ centralizer (W' : Set S)) :
    ∃ g, ∀ x, x ∈ P' ⊔ U' ⊔ W' ↔ g * x * g⁻¹ ∈ P ⊔ U ⊔ W := by
  obtain ⟨hp, hq, hpq, hPc, -⟩ := (hT _ _ _ _ _).mp h
  obtain ⟨hp', hq', hpq', -, -, -, -, -, -, -, -, -, -, hZ', hM'⟩ := (hT _ _ _ _ _).mp h'
  obtain ⟨z, hz, hzo, hZz⟩ := gen_of hp' hZ'
  have h1 : z ∈ zpowers (g * y * g⁻¹) := gen hp' hzo (hZz ▸ hg) (fun h => hy1 (conj_eq_one_iff.mp h))
  have h2 := hmax _ (coatom_conj hM' g⁻¹) fun x hx => by
    refine ⟨g * x * g⁻¹, hNZ' ?_, ?_⟩
    · rw [hZz]
      refine cent_norm (cent_gen.mpr ?_)
      obtain ⟨i, hi⟩ := h1
      change (g * y * g⁻¹) ^ i = z at hi
      have h3 : Commute (g * x * g⁻¹) (g * y * g⁻¹) := by
        change g * x * g⁻¹ * (g * y * g⁻¹) = g * y * g⁻¹ * (g * x * g⁻¹)
        calc _ = g * (x * y) * g⁻¹ := by group
          _ = g * (y * x) * g⁻¹ := by rw [hPc x hx y hy.1]
          _ = _ := by group
      rw [← hi]
      exact (h3.zpow_right i).eq
    · change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x
      group
  refine ⟨g⁻¹, fun x => ?_⟩
  rw [← h2]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨x', hx', hxx⟩
    have h3 : g⁻¹ * x' * g⁻¹⁻¹ = g⁻¹ * x * g⁻¹⁻¹ := hxx
    rwa [← mul_left_cancel (mul_right_cancel h3)]

/-- The set of the elements `z w` with `z` and `w` not trivial. -/
theorem T_set {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q)
    (hNZ : normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) ≤ P ⊔ U ⊔ W) :
    ∃ A D : Finset S, A.card = (p - 1) * (q - 1) ∧ D.card ≤ p * q ∧
      (∀ x ∈ A, ∃ z ∈ P ⊓ centralizer (W : Set S), ∃ w ∈ W, z ≠ 1 ∧ w ≠ 1 ∧ x = z * w) ∧
      ∀ g, ∀ x ∈ A, g * x * g⁻¹ ∈ A → g ∈ D := by
  classical
  have hNW := fun x => T_NW hT h (x := x)
  have hHW : ∀ y, y ∈ P ⊔ U → y ∈ W → y = 1 := fun y => T_HW hT h
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  set Z := P ⊓ centralizer (W : Set S) with hZdef
  have : Fintype Z := Fintype.ofFinite _
  have : Fintype W := Fintype.ofFinite _
  have hinj : Function.Injective (fun t : Z × W => (t.1 : S) * t.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab
    have h1 : (a : S) * b = c * d := hab
    have h2 : (c : S)⁻¹ * a = d * (b : S)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, h1, inv_mul_cancel_left]
    have h3 : (c : S)⁻¹ * a = 1 := hHW _ (mem_sup_left (mul_mem (inv_mem c.2) a.2).1)
      (h2 ▸ mul_mem d.2 (inv_mem b.2))
    rw [h3] at h2
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp h3).symm)
      (Subtype.ext (mul_inv_eq_one.mp h2.symm).symm)
  have hA : ∀ x ∈ ((Finset.univ.erase (1 : Z)) ×ˢ (Finset.univ.erase (1 : W))).image
      (fun t : Z × W => (t.1 : S) * t.2), ∃ z ∈ Z, ∃ w ∈ W, z ≠ 1 ∧ w ≠ 1 ∧ x = z * w := by
    intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
    exact ⟨a, a.2, b, b.2, fun h => (Finset.mem_erase.mp h1).1 (Subtype.ext h),
      fun h => (Finset.mem_erase.mp h2).1 (Subtype.ext h), rfl⟩
  refine ⟨((Finset.univ.erase (1 : Z)) ×ˢ (Finset.univ.erase (1 : W))).image
      (fun t : Z × W => (t.1 : S) * t.2), (Finset.univ : Finset (Z × W)).image
      (fun t : Z × W => (t.1 : S) * t.2), ?_, ?_, hA, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hZ, hW]
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hZ, hW]
  · intro g x hx hgx
    obtain ⟨z, hz, w, hw, hz1, hw1, rfl⟩ := hA _ hx
    obtain ⟨z', hz', w', hw', hz1', hw1', h1⟩ := hA _ hgx
    have hc : Commute z w := (mem_centralizer_iff.mp hz.2 w hw).symm
    have hc' : Commute z' w' := (mem_centralizer_iff.mp hz'.2 w' hw').symm
    have h2 : ∀ n, g * (z ^ n * w ^ n) * g⁻¹ = z' ^ n * w' ^ n := fun n => by
      rw [← hc.mul_pow, ← hc'.mul_pow, ← h1, conj_pow]
    have h3 := h2 q
    have h4 := h2 p
    rw [pow_one_prime hW hw, pow_one_prime hW hw', mul_one, mul_one] at h3
    rw [hPe z hz.1, hPe z' hz'.1, one_mul, one_mul] at h4
    have hgZ : g ∈ normalizer (Z : Set S) := by
      obtain ⟨z0, hz0, hzo, hZz⟩ := gen_of hp hZ
      have h5 : z ^ q ≠ 1 := fun h => hz1 (two_primes hp hq hpq (hPe z hz.1) h)
      obtain ⟨i, hi⟩ := gen hp hzo (hZz ▸ pow_mem hz q) h5
      change (z ^ q) ^ i = z0 at hi
      rw [hZz]
      refine norm_z hp hzo ?_
      rw [← hi, ← conj_zpow, h3, hi, ← hZz]
      exact zpow_mem (pow_mem hz' q) i
    have hgW : g ∈ normalizer (W : Set S) := by
      obtain ⟨w0, hw0, hwo, hWw⟩ := gen_of hq hW
      have h5 : w ^ p ≠ 1 := fun h => hw1 (two_primes hp hq hpq h (pow_one_prime hW hw))
      obtain ⟨i, hi⟩ := gen hq hwo (hWw ▸ pow_mem hw p) h5
      change (w ^ p) ^ i = w0 at hi
      rw [hWw]
      refine norm_z hq hwo ?_
      rw [← hi, ← conj_zpow, h4, hi, ← hWw]
      exact zpow_mem (pow_mem hw' p) i
    obtain ⟨a, ha, b, hb, rfl⟩ := hNW g (hNZ hgZ) hgW
    exact Finset.mem_image.mpr ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_univ _, rfl⟩

/-- **At most two classes.** For two groups of this type, `C_P(W)` or `W` of the first has an
element conjugate to an element of `C_P(W)` of the second. -/
theorem T_two (hodd : Odd (Nat.card S)) {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q)
    (hNZ : normalizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) ≤ P ⊔ U ⊔ W)
    {P' U' W' : Subgroup S} {p' q' : ℕ} (h' : T P' U' W' p' q')
    (hNZ' : normalizer ((P' ⊓ centralizer (W' : Set S) : Subgroup S) : Set S) ≤ P' ⊔ U' ⊔ W') :
    ∃ g y, y ≠ 1 ∧ (y ∈ P ⊓ centralizer (W : Set S) ∨ y ∈ W) ∧
      g * y * g⁻¹ ∈ P' ⊓ centralizer (W' : Set S) := by
  obtain ⟨A, D, hAc, hDc, hA, hAD⟩ := T_set hT h hNZ
  obtain ⟨A', D', hAc', hDc', hA', hAD'⟩ := T_set hT h' hNZ'
  have hHW' : ∀ y, y ∈ P' ⊔ U' → y ∈ W' → y = 1 := fun y => T_HW hT h'
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  obtain ⟨hp', hq', hpq', hPc', hPe', hU', hUc', hUP', hf', hW', hWP', hWU', hWf', hZ', hM'⟩ :=
    (hT _ _ _ _ _).mp h'
  have hthree : ∀ (r : ℕ) (R : Subgroup S), r.Prime → Nat.card R = r → 3 ≤ r := by
    intro r R hr hR
    have h3 : Odd r := hR ▸ hodd.of_dvd_nat (card_subgroup_dvd_card R)
    have h4 := hr.two_le
    rcases h4.eq_or_lt with h5 | h5
    · rw [← h5] at h3; exact absurd h3 (by decide)
    · exact h5
  have hfour : ∀ r : ℕ, r.Prime → r ≠ 4 := by
    rintro r hr rfl
    exact absurd hr (by decide)
  have hn := num (hthree p _ hp hZ) (hthree q _ hq hW) hpq (hfour p hp) (hfour q hq)
  have hn' := num (hthree p' _ hp' hZ') (hthree q' _ hq' hW') hpq'
    (hfour p' hp') (hfour q' hq')
  obtain ⟨g, x, hx, hgx⟩ : ∃ g, ∃ x ∈ A, g * x * g⁻¹ ∈ A' := by
    by_contra hcon
    push Not at hcon
    have h1 := count A A' D D' hAD hAD' hcon
    rw [hAc, hAc'] at h1
    have h2 : 0 < D.card := by
      have h0 : A.Nonempty := by
        rw [← Finset.card_pos, hAc]
        by_contra h0
        have : (p - 1) * (q - 1) = 0 := by omega
        rw [this] at hn; omega
      obtain ⟨x, hx⟩ := h0
      exact Finset.card_pos.mpr ⟨1, hAD 1 x hx (by simpa using hx)⟩
    have h3 : 0 < D'.card := by
      have h0 : A'.Nonempty := by
        rw [← Finset.card_pos, hAc']
        by_contra h0
        have : (p' - 1) * (q' - 1) = 0 := by omega
        rw [this] at hn'; omega
      obtain ⟨x, hx⟩ := h0
      exact Finset.card_pos.mpr ⟨1, hAD' 1 x hx (by simpa using hx)⟩
    have h4 : D.card * D'.card < 2 * ((p - 1) * (q - 1)) * D'.card :=
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hDc hn) h3
    have h5 : D'.card * D.card < 2 * ((p' - 1) * (q' - 1)) * D.card :=
      Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hDc' hn') h2
    nlinarith
  obtain ⟨z, hz, w, hw, hz1, hw1, rfl⟩ := hA x hx
  obtain ⟨z', hz', w', hw', hz1', hw1', h1⟩ := hA' _ hgx
  have hc : Commute z w := (mem_centralizer_iff.mp hz.2 w hw).symm
  have hc' : Commute z' w' := (mem_centralizer_iff.mp hz'.2 w' hw').symm
  have h2 : ∀ n, g * (z ^ n * w ^ n) * g⁻¹ = z' ^ n * w' ^ n := fun n => by
    rw [← hc.mul_pow, ← hc'.mul_pow, ← h1, conj_pow]
  have hwq := pow_one_prime hW hw
  have hwq' := pow_one_prime hW' hw'
  have hzp := hPe z hz.1
  have hzp' := hPe' z' hz'.1
  -- the order of `w'` divides `p q`
  have h3 : w' ^ (p * q) = 1 := by
    have h4 := h2 (p * q)
    rw [pow_mul z, hzp, one_pow, one_mul, mul_comm p q, pow_mul w, hwq, one_pow, mul_one,
      mul_inv_cancel] at h4
    rw [mul_comm]
    refine hHW' _ ?_ (pow_mem hw' _)
    rw [← inv_eq_of_mul_eq_one_right h4.symm]
    exact inv_mem (pow_mem (mem_sup_left hz'.1) _)
  have ho : orderOf w' = q' := ((Nat.dvd_prime hq').mp
    (orderOf_dvd_of_pow_eq_one hwq')).resolve_left fun h => hw1' (orderOf_eq_one_iff.mp h)
  rcases (Nat.Prime.dvd_mul hq').mp (ho ▸ orderOf_dvd_of_pow_eq_one h3) with h4 | h4
  · have h5 := (Nat.prime_dvd_prime_iff_eq hq' hp).mp h4
    subst h5
    have h6 := h2 q'
    rw [hzp, one_mul, hwq', mul_one] at h6
    exact ⟨g, w ^ q', fun h => hw1 (two_primes hp hq hpq h hwq), Or.inr (pow_mem hw _),
      h6 ▸ pow_mem hz' _⟩
  · have h5 := (Nat.prime_dvd_prime_iff_eq hq' hq).mp h4
    subst h5
    have h6 := h2 q'
    rw [hwq, mul_one, hwq', mul_one] at h6
    exact ⟨g, z ^ q', fun h => hz1 (two_primes hp hq hpq hzp h), Or.inl (pow_mem hz _),
      h6 ▸ pow_mem hz' _⟩

/-- The intersection of the pair. -/
theorem T_inf {P U W : Subgroup S} {p q : ℕ} (h : T P U W p q) {Q V : Subgroup S}
    (h' : T Q V (P ⊓ centralizer (W : Set S)) q p)
    (hQ : Q ⊓ centralizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) = W) :
    (P ⊔ U ⊔ W) ⊓ (Q ⊔ V ⊔ (P ⊓ centralizer (W : Set S))) = W ⊔ (P ⊓ centralizer (W : Set S)) := by
  have hNW := fun x => T_NW hT h (x := x)
  obtain ⟨hp, hq, hpq, hPc, hPe, hU, hUc, hUP, hf, hW, hWP, hWU, hWf, hZ, hM⟩ := (hT _ _ _ _ _).mp h
  obtain ⟨-, -, -, hQc, hQe, -, -, hVQ, -, -, hZQ, -⟩ := (hT _ _ _ _ _).mp h'
  have hWQ : W ≤ Q := hQ ▸ inf_le_left
  refine le_antisymm ?_ (sup_le (le_inf le_sup_right (hWQ.trans (le_sup_left.trans le_sup_left)))
    (le_inf (inf_le_left.trans (le_sup_left.trans le_sup_left)) le_sup_right))
  rintro x ⟨hx, hx'⟩
  have h1 : x ∈ normalizer (W : Set S) := by
    refine norm_fin fun y hy => ?_
    have h2 : x * y * x⁻¹ ∈ Q := (mem_normalizer_iff.mp
      ((sup_le (sup_le le_normalizer hVQ) hZQ) hx') y).mp (hWQ hy)
    have h3 : x * y * x⁻¹ ∈ P ⊔ U ⊔ W := mul_mem (mul_mem hx (mem_sup_right hy)) (inv_mem hx)
    have h4 : x * y * x⁻¹ ∈ centralizer (W : Set S) :=
      mem_centralizer_iff.mpr fun v hv => hQc v (hWQ hv) _ h2
    obtain ⟨z, hz, w, hw, hzw⟩ := hNW _ h3 (cent_norm h4)
    have h5 := hQe _ h2
    rw [hzw, (show Commute z w from (mem_centralizer_iff.mp hz.2 w hw).symm).mul_pow,
      pow_one_prime hW hw, mul_one] at h5
    rw [hzw, two_primes hp hq hpq (hPe z hz.1) h5, one_mul]
    exact hw
  obtain ⟨z, hz, w, hw, rfl⟩ := hNW x hx h1
  exact mul_mem (mem_sup_right hz) (mem_sup_left hw)

end pair3

/-- **The structure of one maximal subgroup.** In a minimal simple group of odd order that satisfies
the conclusion of the uniqueness theorem, each maximal subgroup `M` is a Frobenius group with
nilpotent kernel, or `M = P U W`: `P` is an elementary abelian normal `p`-subgroup, `U` is abelian
and acts freely on `P`, `W` has prime order `q` and acts freely on `U`, and `C_P(W)` has order `p`.
There is no claim that a subgroup of the second type exists, and no claim on two subgroups. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
    (∀ a ∈ E, a ^ p = 1) ∧ Nat.card E = p ^ 3) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ M : Subgroup S, IsCoatom M →
    (∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
      ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) ∨
    ∃ (p q : ℕ) (P U W : Subgroup S), M = P ⊔ U ⊔ W ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ P, a ^ p = 1) ∧ U ≠ ⊥ ∧
      (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) ∧ U ≤ normalizer (P : Set S) ∧
      (∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) ∧
      Nat.card W = q ∧ W ≤ normalizer (P : Set S) ∧ W ≤ normalizer (U : Set S) ∧
      (∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) ∧
      Nat.card (P ⊓ centralizer (W : Set S) : Subgroup S) = p

/-- **The normalizer of `U`.** For a maximal subgroup `P U W` of the second type in `H1`, the
normalizer of `U` is not contained in `P U W` (the type is II, not III). -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → ∃ E : Subgroup S, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧
    (∀ a ∈ E, a ^ p = 1) ∧ Nat.card E = p ^ 3) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ (p q : ℕ) (P U W : Subgroup S), IsCoatom (P ⊔ U ⊔ W) → p.Prime → q.Prime → p ≠ q →
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) → (∀ a ∈ P, a ^ p = 1) → Nat.card P = p ^ q → U ≠ ⊥ →
    (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) → U ≤ normalizer (P : Set S) →
    (∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) →
    Nat.card W = q → W ≤ normalizer (P : Set S) → W ≤ normalizer (U : Set S) →
    (∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) →
    Nat.card (P ⊓ centralizer (W : Set S) : Subgroup S) = p →
    normalizer (P : Set S) = P ⊔ U ⊔ W → ¬ normalizer (U : Set S) ≤ P ⊔ U ⊔ W

/-- Burnside transfer: in a finite simple group that is not nilpotent, no Sylow subgroup is central
in its normalizer. -/
private theorem sylow_not_central {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hnil : ¬ Group.IsNilpotent S) {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card S) (P : Sylow p S) :
    ¬ normalizer P ≤ centralizer (P : Set S) := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have hc := MonoidHom.ker_transferSylow_isComplement' P h
  rcases (MonoidHom.normal_ker (MonoidHom.transferSylow P h)).eq_bot_or_eq_top with h1 | h1
  · rw [h1, isComplement'_bot_left] at hc
    have h2 : IsPGroup p (⊤ : Subgroup S) := hc ▸ P.isPGroup'
    exact hnil ((h2.of_equiv topEquiv).isNilpotent)
  · rw [h1, isComplement'_top_left] at hc
    exact (P.ne_bot_of_dvd_card hd) hc

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 S _ _ _ hodd hsol hloc hx huniq
  obtain ⟨T, hT⟩ : ∃ T : Subgroup S → Subgroup S → Subgroup S → ℕ → ℕ → Prop,
      ∀ P U W p q, T P U W p q ↔ p.Prime ∧ q.Prime ∧ p ≠ q ∧
        (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ P, a ^ p = 1) ∧ U ≠ ⊥ ∧
        (∀ a ∈ U, ∀ b ∈ U, a * b = b * a) ∧ U ≤ normalizer (P : Set S) ∧
        (∀ u ∈ U, u ≠ 1 → ∀ x ∈ P, u * x = x * u → x = 1) ∧
        Nat.card W = q ∧ W ≤ normalizer (P : Set S) ∧ W ≤ normalizer (U : Set S) ∧
        (∀ a ∈ W, a ≠ 1 → ∀ u ∈ U, a * u = u * a → u = 1) ∧
        Nat.card (P ⊓ centralizer (W : Set S) : Subgroup S) = p ∧ IsCoatom (P ⊔ U ⊔ W) :=
    ⟨fun P U W p q => _, fun P U W p q => Iff.rfl⟩
  have hnilS : ¬ Group.IsNilpotent S := by
    intro h
    obtain ⟨x, -, hxn⟩ := hx
    exact hxn (Subgroup.isNilpotent (centralizer {x}))
  have hloc' : ∀ p, p.Prime → p ∣ Nat.card S →
      ∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S) :=
    fun p hp hpS P => sylow_not_central hnilS hp hpS P
  have hcase : ∀ M : Subgroup S, IsCoatom M →
      (∃ K ≤ M, K ≠ ⊥ ∧ Group.IsNilpotent K ∧ M ≤ normalizer (K : Set S) ∧
        ∀ x ∈ K, x ≠ 1 → centralizer {x} ⊓ M ≤ K) ∨
      ∃ (p q : ℕ) (P U W : Subgroup S), M = P ⊔ U ⊔ W ∧ T P U W p q := by
    intro M hM
    rcases h1 S hodd hsol hloc hx huniq M hM with h | ⟨p, q, P, U, W, hMe, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨p, q, P, U, W, hMe, (hT _ _ _ _ _).mpr ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hMe ▸ hM⟩
  have hNZ := fun {P U W p q} (h : T P U W p q) => T_NZ hT hodd huniq h
  have hmax := fun {P U W p q} (h : T P U W p q) (M : Subgroup S) (hM : IsCoatom M) (hP : P ≤ M) =>
    T_max hT hodd huniq h hM hP
  -- a maximal subgroup of the second type exists
  obtain ⟨p, q, P, U, W, h⟩ : ∃ (p q : ℕ) (P U W : Subgroup S), T P U W p q := by
    by_contra hcon
    obtain ⟨x, hxp, hxn⟩ := hx
    refine hxn (all_frob hodd hloc' (fun M hM => ?_) _ hxp x rfl)
    rcases hcase M hM with h | ⟨p, q, P, U, W, -, h⟩
    · exact h
    · exact absurd ⟨p, q, P, U, W, h⟩ hcon
  -- its partner
  obtain ⟨Q, V, h', hQ⟩ : ∃ Q V : Subgroup S, T Q V (P ⊓ centralizer (W : Set S)) q p ∧
      Q ⊓ centralizer ((P ⊓ centralizer (W : Set S) : Subgroup S) : Set S) = W := by
    have hWt : normalizer (W : Set S) ≠ ⊤ := by
      obtain ⟨-, hq, -, -, -, -, -, -, -, hW, -, -, -, -, hM⟩ := (hT _ _ _ _ _).mp h
      intro h3
      rcases (normalizer_eq_top_iff.mp h3).eq_bot_or_eq_top with h4 | h4
      · rw [h4, card_bot] at hW
        exact hq.one_lt.ne hW
      · exact hM.1 (top_le_iff.mp (h4 ▸ le_sup_right))
    obtain ⟨N, hN, hWN⟩ := max_over hWt
    rcases hcase N hN with ⟨K, -, hK0, hKn, hMK, hC⟩ | ⟨p', q', P', U', W', rfl, h'⟩
    · exact (T_notF hT hodd h (hNZ h) hloc' hWN hK0 hKn hMK hC).elim
    · obtain ⟨V, h3, h4⟩ := T_partner hT h (hNZ h) hloc' h' hWN
      exact ⟨P', V, h3, h4⟩
  have hNU : ∀ {P U W p q}, T P U W p q → ¬ normalizer (U : Set S) ≤ P ⊔ U ⊔ W := by
    intro P U W p q h
    obtain ⟨c1, c2, -⟩ := T_card hT h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ :=
      (hT _ _ _ _ _).mp h
    exact h2 S hodd hsol hloc hx huniq p q P U W a15 a1 a2 a3 a4 a5 c1 a6 a7 a8 a9 a10 a11 a12 a13
      a14 (norm_eq a15 c2 (fun h => a15.1 (top_le_iff.mp (h ▸ le_sup_left.trans le_sup_left)))
        (sup_le (sup_le le_normalizer a8) a11))
  have hinf := T_inf hT h h' hQ
  have b := hNU h
  have b' := hNU h'
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := (hT _ _ _ _ _).mp h
  obtain ⟨-, -, -, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := (hT _ _ _ _ _).mp h'
  refine ⟨fun i => cond i p q, fun i => cond i P Q, fun i => cond i U V,
    fun i => cond i W (P ⊓ centralizer (W : Set S)), a3.symm, ?_, hinf, ?_⟩
  · rintro (_ | _)
    · exact ⟨a2, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, hQ.symm, d15, b'⟩
    · exact ⟨a1, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, rfl, a15, b⟩
  · intro M hM
    rcases hcase M hM with h3 | ⟨p3, q3, P3, U3, W3, rfl, h3⟩
    · exact Or.inr h3
    · left
      obtain ⟨g, y, hy1, hy, hgy⟩ := T_two hT hodd h (hNZ h) h3 (hNZ h3)
      rcases hy with hy | hy
      · exact ⟨true, T_same hT h (hmax h) h3 (hNZ h3) hy hy1 hgy⟩
      · exact ⟨false, T_same hT h' (hmax h') h3 (hNZ h3) (hQ.symm ▸ hy) hy1 hgy⟩

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
