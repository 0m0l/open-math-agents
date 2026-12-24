import OMAReductions.R_mo_46444_R2_H3_R1

/-!
# Proof of `mo-46444.R2.H3.R1.H1` (No prime fourth power satisfies `gnu(p ^ 4) = p ^ 4`)

Following Hoelder's 1893 classification of groups of order `p ^ 4`:
1. Every abelian group of order `p ^ 4` is isomorphic to one of 5 canonical models
   (`C_{p^4}`, `C_{p^3} × C_p`, `C_{p^2} × C_{p^2}`, `C_{p^2} × C_p^2`, `C_p^4`).
2. Every nonabelian group of order `p ^ 4` with an element of order `p ^ 3` satisfies a
   metacyclic presentation `HasMetaPres p k r H` (1 case for odd `p`, 4 cases for `p = 2`).
3. Every remaining nonabelian group has exponent dividing `p ^ 2` and center of order `p ^ 2` or `p`:
   - `|Z(H)| = p ^ 2`: either `Z(H)` is cyclic (1 presentation `HasC4CenterPres p H`) or
     elementary abelian (4 presentations `HasElemCenterPres p a₁ a₂ b₁ b₂ H`).
   - `|Z(H)| = p`: impossible for `p = 2` (forces an element of order 8), and for odd `p >= 3`
     reduces to at most 6 maximal-class presentations `HasMaxClassPres p s t H`.

Total canonical isomorphism classes: at most `14 < 16 = 2 ^ 4` for `p = 2` and at most
`17 < 81 <= p ^ 4` for odd `p >= 3`, yielding a contradiction with `HasGnu (p ^ 4) (p ^ 4)`
by pigeonhole.
-/

namespace OMA.P_mo_46444_R2_H3_R1_H1

open Subgroup

/-! ### Section 1: Basic finite p-group and commutator helpers -/

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private lemma pow_mul_inv_pow_eq_one {G : Type*} [Group G] (z : G) (n : ℕ) :
    z ^ n * z⁻¹ ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc z, mul_inv_cancel, one_mul, ih]

private lemma abelian_of_quotient_center_cyclic {G : Type*} [Group G]
    (hcyc : IsCyclic (G ⧸ Subgroup.center G)) :
    ∀ x y : G, x * y = y * x := by
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g₀
  have hrep : ∀ x : G, ∃ (n : ℤ) (z : G), z ∈ Subgroup.center G ∧ x = g ^ n * z := by
    intro x
    obtain ⟨n, hn⟩ := hg₀ (QuotientGroup.mk x)
    dsimp only at hn
    have hq : QuotientGroup.mk ((g ^ n)⁻¹ * x) = (1 : G ⧸ Subgroup.center G) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, hn, inv_mul_cancel]
    have hz : (g ^ n)⁻¹ * x ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp hq
    exact ⟨n, (g ^ n)⁻¹ * x, hz, by group⟩
  intro x y
  obtain ⟨m, z₁, hz₁, rfl⟩ := hrep x
  obtain ⟨n, z₂, hz₂, rfl⟩ := hrep y
  have c1 := Subgroup.mem_center_iff.mp hz₁
  have c2 := Subgroup.mem_center_iff.mp hz₂
  calc
    (g ^ m * z₁) * (g ^ n * z₂)
        = g ^ m * (z₁ * g ^ n) * z₂ := by group
    _ = g ^ m * (g ^ n * z₁) * z₂ := by rw [(c1 (g ^ n)).symm]
    _ = (g ^ m * g ^ n) * (z₁ * z₂) := by group
    _ = (g ^ n * g ^ m) * (z₂ * z₁) := by
          rw [← zpow_add, add_comm m n, zpow_add, (c1 z₂).symm]
    _ = g ^ n * (g ^ m * z₂) * z₁ := by group
    _ = g ^ n * (z₂ * g ^ m) * z₁ := by rw [c2 (g ^ m)]
    _ = (g ^ n * z₂) * (g ^ m * z₁) := by group

private lemma comm_of_card_prime_sq {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 2) : ∀ x y : G, x * y = y * x := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.out.ne_zero)
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    have h2 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
    omega
  have hnt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
  have hz_gt1 : 1 < Nat.card (Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hz_dvd : Nat.card (Subgroup.center G) ∣ p ^ 2 :=
    hcard ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  obtain ⟨e, he2, hz_card⟩ := (Nat.dvd_prime_pow hp.out).mp hz_dvd
  interval_cases e
  · rw [pow_zero] at hz_card; omega
  · rw [pow_one] at hz_card
    have hq_card : Nat.card (G ⧸ Subgroup.center G) = p := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
      rw [hcard, hz_card] at hmul
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [← hmul]; ring)
    exact abelian_of_quotient_center_cyclic (isCyclic_of_prime_card hq_card)
  · have htop : Subgroup.center G = ⊤ :=
      (Subgroup.card_eq_iff_eq_top _).mp (by rw [hz_card, hcard])
    intro x y
    exact (Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top x) y).symm

private lemma central_comm_pow_right {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) (hcomm : x * y * x⁻¹ * y⁻¹ = z) (n : ℕ) :
    x * y ^ n * x⁻¹ = y ^ n * z ^ n := by
  have hxy : x * y * x⁻¹ = y * z := by
    have hzc := (Subgroup.mem_center_iff.mp hz y).symm
    have h1 := congrArg (· * y) hcomm
    rw [mul_assoc, inv_mul_cancel, mul_one] at h1
    rw [h1, hzc]
  induction n with
  | zero => simp
  | succ n ih =>
    have hzc := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz n) y).symm
    calc
      x * y ^ (n + 1) * x⁻¹
          = (x * y ^ n * x⁻¹) * (x * y * x⁻¹) := by rw [pow_succ]; group
      _ = (y ^ n * z ^ n) * (y * z) := by rw [ih, hxy]
      _ = y ^ n * (z ^ n * y) * z := by group
      _ = y ^ n * (y * z ^ n) * z := by rw [hzc]
      _ = y ^ (n + 1) * z ^ (n + 1) := by rw [pow_succ, pow_succ]; group

private lemma central_comm_pow_left {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) (hcomm : x * y * x⁻¹ * y⁻¹ = z) (n : ℕ) :
    y * x ^ n * y⁻¹ = x ^ n * z⁻¹ ^ n := by
  have hcomm' : y * x * y⁻¹ * x⁻¹ = z⁻¹ := by
    have := congrArg Inv.inv hcomm
    simpa [mul_assoc] using this
  exact central_comm_pow_right (Subgroup.inv_mem _ hz) hcomm' n

private lemma central_comm_pow_both {G : Type*} [Group G] {x y z : G}
    (hz : z ∈ Subgroup.center G) (hcomm : x * y * x⁻¹ * y⁻¹ = z) (m n : ℕ) :
    y ^ n * x ^ m = x ^ m * y ^ n * z⁻¹ ^ (m * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := central_comm_pow_left hz hcomm m
    have h2 : y * x ^ m = x ^ m * y * z⁻¹ ^ m := by
      have hzc := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (Subgroup.inv_mem _ hz) m) y).symm
      have h' := congrArg (· * y) h1
      rw [mul_assoc, inv_mul_cancel, mul_one] at h'
      rw [h', mul_assoc, hzc, ← mul_assoc]
    have hzinv : z⁻¹ ^ (m * n) ∈ Subgroup.center G :=
      Subgroup.pow_mem _ (Subgroup.inv_mem _ hz) _
    have hzc := (Subgroup.mem_center_iff.mp hzinv y).symm
    calc
      y ^ (n + 1) * x ^ m
          = y ^ n * (y * x ^ m) := by rw [pow_succ, mul_assoc]
      _ = y ^ n * (x ^ m * y * z⁻¹ ^ m) := by rw [h2]
      _ = (y ^ n * x ^ m) * y * z⁻¹ ^ m := by group
      _ = (x ^ m * y ^ n * z⁻¹ ^ (m * n)) * y * z⁻¹ ^ m := by rw [ih]
      _ = x ^ m * y ^ n * (z⁻¹ ^ (m * n) * y) * z⁻¹ ^ m := by group
      _ = x ^ m * y ^ n * (y * z⁻¹ ^ (m * n)) * z⁻¹ ^ m := by rw [hzc]
      _ = x ^ m * y ^ (n + 1) * z⁻¹ ^ (m * (n + 1)) := by
            rw [pow_succ, Nat.mul_succ, pow_add]; group

private lemma central_mul_pow {G : Type*} [Group G] {x y c : G}
    (hc : c ∈ Subgroup.center G) (hcomm : y * x * y⁻¹ * x⁻¹ = c) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * c ^ (n.choose 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hswap : y * x ^ n = x ^ n * y * c ^ n := by
      have h1 := central_comm_pow_right hc hcomm n
      have h2 := congrArg (· * y) h1
      rw [mul_assoc, inv_mul_cancel, mul_one] at h2
      have hzc := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc n) y).symm
      rw [h2, mul_assoc, hzc, ← mul_assoc]
    have hcn := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc n) (y ^ n)).symm
    have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc
      (x * y) ^ (n + 1)
          = (x * y) * (x * y) ^ n := pow_succ' (x * y) n
      _ = (x * y) * (x ^ n * y ^ n * c ^ (n.choose 2)) := by rw [ih]
      _ = x * (y * x ^ n) * y ^ n * c ^ (n.choose 2) := by group
      _ = x * (x ^ n * y * c ^ n) * y ^ n * c ^ (n.choose 2) := by rw [hswap]
      _ = (x * x ^ n) * y * (c ^ n * y ^ n) * c ^ (n.choose 2) := by group
      _ = x ^ (n + 1) * y * (y ^ n * c ^ n) * c ^ (n.choose 2) := by rw [← pow_succ', hcn]
      _ = x ^ (n + 1) * (y * y ^ n) * (c ^ n * c ^ (n.choose 2)) := by group
      _ = x ^ (n + 1) * y ^ (n + 1) * (c ^ n * c ^ (n.choose 2)) := by rw [← pow_succ']
      _ = x ^ (n + 1) * y ^ (n + 1) * c ^ ((n + 1).choose 2) := by
            rw [← pow_add, add_comm n (n.choose 2), ← hchoose]

private lemma odd_prime_dvd_choose_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ p.choose 2 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hp_odd
  have hp1 : p - 1 = 2 * k := by omega
  have heven : 2 ∣ p * (p - 1) := ⟨p * k, by rw [hp1]; ring⟩
  have h2ch : 2 * p.choose 2 = p * (p - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' heven]
  have hcop2 : Nat.Coprime p 2 :=
    hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  exact hcop2.dvd_of_dvd_mul_left (by rw [h2ch]; exact dvd_mul_right p _)

private lemma normal_of_index_prime_pGroup {p k : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ k) (hk : 0 < k)
    (A : Subgroup G) (hA : Nat.card A = p ^ (k - 1)) : A.Normal := by
  have hidx : A.index = p := by
    have hmul := Subgroup.card_mul_index A
    rw [hcard, hA] at hmul
    have hpos : 0 < p ^ (k - 1) := pow_pos hp.out.pos (k - 1)
    have hpow : p ^ (k - 1) * p = p ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    exact Nat.eq_of_mul_eq_mul_left hpos (hmul.trans hpow.symm)
  have hmin : (Nat.card G).minFac = p := by
    rw [hcard]
    have hne1 : p ^ k ≠ 1 :=
      ne_of_gt (lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow hk.ne' p))
    have hd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
    have hpr : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
    exact (Nat.prime_dvd_prime_iff_eq hpr hp.out).mp (hpr.dvd_of_dvd_pow hd)
  exact Subgroup.normal_of_index_eq_minFac_card (hidx.trans hmin.symm)

private lemma exists_nonsquare_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ ν : ZMod p, ν ≠ 0 ∧ ¬ IsSquare ν := by
  classical
  have h2lt : 2 < p := by have := hp.out.two_le; omega
  have hne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod p) = 0 := by linear_combination -h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hnot_inj : ¬ Function.Injective (fun x : ZMod p => x ^ 2) := by
    intro hinj
    exact hne1 (hinj (by ring : (-1 : ZMod p) ^ 2 = (1 : ZMod p) ^ 2))
  have hnot_surj : ¬ Function.Surjective (fun x : ZMod p => x ^ 2) :=
    fun hsurj => hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨ν, hν⟩ := hnot_surj
  have hν0 : ν ≠ 0 := by
    rintro rfl
    exact hν 0 (by simp)
  refine ⟨ν, hν0, ?_⟩
  rintro ⟨x, hx⟩
  exact hν x (by rw [sq, hx])

private lemma zmod_square_or_nonsquare {p : ℕ} [hp : Fact p.Prime] (ν : ZMod p)
    (hν : ¬ IsSquare ν) (s : ZMod p) (hs : s ≠ 0) :
    IsSquare s ∨ IsSquare (s * ν⁻¹) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases h1 : IsSquare s
  · exact Or.inl h1
  · right
    have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by simp⟩
    have hcard_sq : (Finset.univ.filter (fun x : (ZMod p)ˣ => IsSquare (x : ZMod p))).card * 2 = p - 1 := by
      let f : (ZMod p)ˣ → (ZMod p)ˣ := fun u => u ^ 2
      have him : Finset.univ.filter (fun x : (ZMod p)ˣ => IsSquare (x : ZMod p)) = Finset.univ.image f := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨r, hr⟩
          have hr0 : r ≠ 0 := by
            rintro rfl; simp only [mul_zero] at hr; exact u.ne_zero hr
          refine ⟨Units.mk0 r hr0, ?_⟩
          ext; simp [f, sq, hr]
        · rintro ⟨v, rfl⟩
          exact ⟨(v : ZMod p), by simp [f, sq]⟩
      rw [him]
      have hfib : ∀ y ∈ Finset.univ.image f, (Finset.univ.filter (fun x : (ZMod p)ˣ => f x = y)).card = 2 := by
        intro y hy
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        have hneg_ne : -v ≠ v := by
          intro h
          have hv0 : (2 : ZMod p) * (v : ZMod p) = 0 := by
            have h1' := congrArg Units.val h
            simp only [Units.val_neg] at h1'
            linear_combination -h1'
          rcases mul_eq_zero.mp hv0 with h20 | hvz
          · have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
            have hp2' : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.out.two_le
            apply hν
            subst hp2'
            fin_cases ν
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          · exact v.ne_zero hvz
        have hset : Finset.univ.filter (fun x : (ZMod p)ˣ => f x = f v) = {v, -v} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            have h1' : ((x : ZMod p) - (v : ZMod p)) * ((x : ZMod p) + (v : ZMod p)) = 0 := by
              have hv1 := congrArg Units.val h
              simp only [f, Units.val_pow_eq_pow_val] at hv1
              linear_combination hv1
            rcases mul_eq_zero.mp h1' with hsub | hadd
            · left; ext; exact sub_eq_zero.mp hsub
            · right; ext; simp only [Units.val_neg]; exact eq_neg_of_add_eq_zero_left hadd
          · rintro (rfl | rfl)
            · rfl
            · ext; simp [f, sq]
        rw [hset, Finset.card_pair hneg_ne.symm]
      have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ.image f)
        (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
      have hu : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
        rw [Finset.card_univ, ZMod.card_units]
      omega
    -- Multiplication by ν maps squares to non-squares injectively, so every non-square is ν * square!
    let S := Finset.univ.filter (fun x : (ZMod p)ˣ => IsSquare (x : ZMod p))
    let N := Finset.univ.filter (fun x : (ZMod p)ˣ => ¬ IsSquare (x : ZMod p))
    let uν : (ZMod p)ˣ := Units.mk0 ν hν0
    let us : (ZMod p)ˣ := Units.mk0 s hs
    have hmap : S.image (fun x => uν * x) ⊆ N := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨r, hr⟩
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hx).2
      have ht0 : t ≠ 0 := by rintro rfl; simp only [mul_zero] at ht; exact x.ne_zero ht
      apply hν
      refine ⟨r * t⁻¹, ?_⟩
      have h1' : ν * (t * t) = r * r := by
        simpa [uν, ht] using hr
      calc ν = (ν * (t * t)) * (t⁻¹ * t⁻¹) := by
              rw [mul_assoc, ← mul_assoc (t * t), mul_assoc t, mul_inv_cancel₀ ht0, mul_one,
                  mul_inv_cancel₀ ht0, mul_one]
        _ = (r * r) * (t⁻¹ * t⁻¹) := by rw [h1']
        _ = (r * t⁻¹) * (r * t⁻¹) := by ring
    have hcard_eq : (S.image (fun x => uν * x)).card = N.card := by
      rw [Finset.card_image_of_injective S (mul_right_injective uν)]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)ˣ))
        (p := fun x : (ZMod p)ˣ => IsSquare (x : ZMod p))
      have hu : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
        rw [Finset.card_univ, ZMod.card_units]
      have hS2 : S.card * 2 = p - 1 := hcard_sq
      change S.card + N.card = _ at htot
      omega
    have heq_img : S.image (fun x => uν * x) = N :=
      Finset.eq_of_subset_of_card_le hmap (le_of_eq hcard_eq.symm)
    have hus_mem : us ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [us] using h1⟩
    rw [← heq_img] at hus_mem
    obtain ⟨x, hx, hux⟩ := Finset.mem_image.mp hus_mem
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨t, ?_⟩
    have hval := congrArg Units.val hux
    simp only [Units.val_mul, uν, us, Units.val_mk0] at hval
    calc s * ν⁻¹ = (ν * (x : ZMod p)) * ν⁻¹ := by rw [← hval]
      _ = (x : ZMod p) := by rw [mul_comm ν, mul_assoc, mul_inv_cancel₀ hν0, mul_one]
      _ = t * t := ht

/-! ### Section 2: Abelian groups of order `p ^ 4` (5 canonical models) -/

private lemma abelian_elem_order_p {p d : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (hcard : Nat.card H = p ^ d)
    (hcomm : ∀ x y : H, x * y = y * x)
    (hexp : ∀ g : H, g ^ p = 1) :
    Nonempty (H ≃* Multiplicative (Fin d → ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero d hp.out.ne_zero)
  let _ : CommGroup H := { ‹Group H› with mul_comm := hcomm }
  have hp_nsmul : ∀ (x : Additive H), p • x = 0 := fun x => hexp (Additive.toMul x)
  have hmod_nsmul : ∀ (m : ℕ) (x : Additive H), m • x = (m % p) • x := by
    intro m x
    have hdiv := Nat.div_add_mod m p
    conv_lhs => rw [← hdiv, add_nsmul, mul_nsmul', hp_nsmul, zero_add]
  let _ : Module (ZMod p) (Additive H) :=
    { smul := fun c x => c.val • x
      one_smul := fun x => by
        change (1 : ZMod p).val • x = x
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b x => by
        change (a * b).val • x = a.val • (b.val • x)
        rw [ZMod.val_mul, ← hmod_nsmul, mul_comm, mul_nsmul]
      smul_zero := fun a => smul_zero a.val
      smul_add := fun a x y => smul_add a.val x y
      add_smul := fun a b x => by
        change (a + b).val • x = a.val • x + b.val • x
        rw [ZMod.val_add, ← hmod_nsmul, add_nsmul]
      zero_smul := fun x => by
        change (0 : ZMod p).val • x = 0
        rw [ZMod.val_zero, zero_nsmul] }
  have hcard_add : Nat.card (Additive H) = p ^ d :=
    (Nat.card_congr Additive.toMul).trans hcard
  have hpow : p ^ Module.finrank (ZMod p) (Additive H) = p ^ d := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive H)
    rw [Nat.card_zmod, hcard_add] at h1
    exact h1.symm
  have hfr : Module.finrank (ZMod p) (Additive H) = Module.finrank (ZMod p) (Fin d → ZMod p) := by
    rw [Module.finrank_fin_fun]
    exact Nat.pow_right_injective hp.out.two_le hpow
  let eL : Additive H ≃ₗ[ZMod p] (Fin d → ZMod p) := LinearEquiv.ofFinrankEq _ _ hfr
  refine ⟨{
    toFun := fun x => Multiplicative.ofAdd (eL (Additive.ofMul x))
    invFun := fun y => Additive.toMul (eL.symm (Multiplicative.toAdd y))
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    map_mul' := fun x y => by
      change Multiplicative.ofAdd (eL (Additive.ofMul x + Additive.ofMul y)) = _
      rw [map_add, ofAdd_add] }⟩

private lemma mem_zpowers_nat_pow {G : Type*} [Group G] {a y : G} {m : ℕ}
    (hm : 0 < m) (ham : a ^ m = 1) (hy : y ∈ Subgroup.zpowers a) :
    ∃ k : ℕ, k < m ∧ a ^ k = y := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hy
  let r := (z % (m : ℤ)).toNat
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hr_nonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_pos.ne'
  have hr_lt : r < m := by
    have := Int.emod_lt_of_pos z hm_pos
    omega
  have hz_eq : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
    have h1 : (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) = z := Int.mul_ediv_add_emod z (m : ℤ)
    have h2 : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hr_nonneg
    linarith
  have hamz : a ^ (m : ℤ) = 1 := by rw [zpow_natCast, ham]
  refine ⟨r, hr_lt, ?_⟩
  rw [← hz, hz_eq, zpow_add, zpow_mul, hamz, one_zpow, one_mul, zpow_natCast]

private lemma classify_abelian_fourth {p : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (hcard : Nat.card H = p ^ 4) (hcomm : ∀ x y : H, x * y = y * x) :
    Nonempty (H ≃* Multiplicative (ZMod (p ^ 4))) ∨
    Nonempty (H ≃* (Multiplicative (ZMod (p ^ 3)) × Multiplicative (ZMod p))) ∨
    Nonempty (H ≃* (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod (p ^ 2)))) ∨
    Nonempty (H ≃* (Multiplicative (ZMod (p ^ 2)) × Multiplicative (Fin 2 → ZMod p))) ∨
    Nonempty (H ≃* Multiplicative (Fin 4 → ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.out.ne_zero⟩
  have : NeZero (p ^ 4) := ⟨pow_ne_zero 4 hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.out.ne_zero)
  let _ : CommGroup H := { ‹Group H› with mul_comm := hcomm }
  by_cases hcyc : IsCyclic H
  · exact Or.inl ⟨hcard ▸ (zmodCyclicMulEquiv hcyc).symm⟩
  by_cases hexp1 : ∀ g : H, g ^ p = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (abelian_elem_order_p hcard hcomm hexp1))))
  by_cases hex3 : ∃ a : H, orderOf a = p ^ 3
  · -- Model 2: C_{p^3} × C_p
    right; left
    obtain ⟨a, ha_ord⟩ := hex3
    let A : Subgroup H := Subgroup.zpowers a
    have hA_card : Nat.card A = p ^ 3 := by rw [Nat.card_zpowers, ha_ord]
    have hQ_card : Nat.card (H ⧸ A) = p := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      rw [hcard, hA_card] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 3) (by rw [← hmul]; ring)
    have hA_ne_top : A ≠ ⊤ := by
      intro htop
      have h1 : Nat.card A = Nat.card H := by
        rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
      rw [hA_card, hcard] at h1
      have hlt : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
      omega
    obtain ⟨b, hb⟩ : ∃ b : H, b ∉ A := by
      by_contra h; push Not at h; exact hA_ne_top (eq_top_iff.mpr fun x _ => h x)
    have hbp_mem : b ^ p ∈ A := by
      have : Fintype (H ⧸ A) := Fintype.ofFinite _
      have hq : (QuotientGroup.mk b : H ⧸ A) ^ p = 1 := by
        rw [← hQ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rw [← QuotientGroup.mk_pow] at hq
      exact (QuotientGroup.eq_one_iff (b ^ p)).mp hq
    have ha_pow : a ^ (p ^ 3) = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
    obtain ⟨k, _, hk⟩ := mem_zpowers_nat_pow (pow_pos hp.out.pos 3) ha_pow hbp_mem
    have hp_dvd_k : p ∣ k := by
      by_contra hnd
      have hb_pow3 : b ^ (p ^ 3) ≠ 1 := by
        have : b ^ (p ^ 3) = (b ^ p) ^ (p ^ 2) := by rw [← pow_mul]; ring_nf
        rw [this, ← hk, ← pow_mul]
        intro h1
        have hd : p ^ 3 ∣ k * p ^ 2 := ha_ord ▸ orderOf_dvd_of_pow_eq_one h1
        have : p * p ^ 2 ∣ k * p ^ 2 := by simpa [pow_succ'] using hd
        exact hnd ((Nat.mul_dvd_mul_iff_right (pow_pos hp.out.pos 2)).mp this)
      have hb_dvd : orderOf b ∣ p ^ 4 := by rw [← hcard]; exact orderOf_dvd_natCard b
      obtain ⟨e, he4, hb_ord⟩ := (Nat.dvd_prime_pow hp.out).mp hb_dvd
      have he4' : e = 4 := by
        by_contra hlt
        have he3 : e ≤ 3 := by omega
        have hd : orderOf b ∣ p ^ 3 := hb_ord ▸ pow_dvd_pow p he3
        exact hb_pow3 (orderOf_dvd_iff_pow_eq_one.mp hd)
      rw [he4'] at hb_ord
      apply hcyc
      rw [isCyclic_iff_exists_zpowers_eq_top]
      exact ⟨b, (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hb_ord, hcard])⟩
    obtain ⟨t, rfl⟩ := hp_dvd_k
    let b' : H := b * (a ^ t)⁻¹
    have hb'_not : b' ∉ A := by
      intro hmem; apply hb
      have : b = b' * a ^ t := by simp [b']
      rw [this]; exact A.mul_mem hmem (A.pow_mem (Subgroup.mem_zpowers a) t)
    have hb'_pow : b' ^ p = 1 := by
      dsimp [b']; rw [mul_pow, ← hk, inv_pow, ← pow_mul, mul_comm t p, mul_inv_cancel]
    have ha_mod : ∀ m : ℕ, a ^ m = a ^ (m % p ^ 3) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m (p ^ 3), pow_add, pow_mul, ha_pow, one_pow, one_mul]
    have hb'_mod : ∀ m : ℕ, b' ^ m = b' ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hb'_pow, one_pow, one_mul]
    let φ : (Multiplicative (ZMod (p ^ 3)) × Multiplicative (ZMod p)) →* H :=
      { toFun := fun uv => a ^ (Multiplicative.toAdd uv.1).val * b' ^ (Multiplicative.toAdd uv.2).val
        map_one' := by simp
        map_mul' := fun u v => by
          change a ^ (Multiplicative.toAdd u.1 + Multiplicative.toAdd v.1).val *
              b' ^ (Multiplicative.toAdd u.2 + Multiplicative.toAdd v.2).val = _
          rw [ZMod.val_add, ZMod.val_add, ← ha_mod, ← hb'_mod, pow_add, pow_add]
          ac_rfl }
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      rintro ⟨u, v⟩ huv
      change a ^ (Multiplicative.toAdd u).val * b' ^ (Multiplicative.toAdd v).val = 1 at huv
      have hv0 : (Multiplicative.toAdd v).val = 0 := by
        by_contra hv_ne
        let vz : ZMod p := Multiplicative.toAdd v
        have hvz_ne : vz ≠ 0 := fun h => hv_ne (by simp [vz, h])
        have hbv_mem : b' ^ vz.val ∈ A := by
          have : b' ^ vz.val = (a ^ (Multiplicative.toAdd u).val)⁻¹ := eq_inv_of_mul_eq_one_right huv
          rw [this]; exact A.inv_mem (A.pow_mem (Subgroup.mem_zpowers a) _)
        let c : ℕ := (vz⁻¹).val
        have hcv : (c * vz.val) % p = 1 := by
          have hval := congrArg ZMod.val (inv_mul_cancel₀ hvz_ne)
          rw [ZMod.val_mul, ZMod.val_one] at hval; exact hval
        have hb'_eq : b' = (b' ^ vz.val) ^ c := by
          rw [← pow_mul, mul_comm, hb'_mod, hcv, pow_one]
        exact hb'_not (hb'_eq ▸ A.pow_mem hbv_mem c)
      rw [hv0, pow_zero, mul_one] at huv
      have hu_dvd : p ^ 3 ∣ (Multiplicative.toAdd u).val := by
        have hd := orderOf_dvd_of_pow_eq_one huv
        rw [ha_ord] at hd; exact hd
      have hu0 : (Multiplicative.toAdd u).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hu_dvd (ZMod.val_lt _)
      ext
      · exact ZMod.val_injective (p ^ 3) (by simpa using hu0)
      · exact ZMod.val_injective p (by simpa using hv0)
    have hcard_dom : Nat.card (Multiplicative (ZMod (p ^ 3)) × Multiplicative (ZMod p)) = p ^ 4 := by
      rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod, Nat.card_zmod]; ring
    exact ⟨(MulEquiv.ofBijective φ (bijective_of_injective_of_natCard_eq hφ_inj (hcard_dom.trans hcard.symm))).symm⟩
  · -- Remaining abelian cases: ∀ g, g ^ (p ^ 2) = 1, and ∃ a of order p ^ 2
    have hexp2 : ∀ g : H, g ^ (p ^ 2) = 1 := by
      intro g
      have hd : orderOf g ∣ p ^ 4 := hcard ▸ orderOf_dvd_natCard g
      obtain ⟨e, he4, hord⟩ := (Nat.dvd_prime_pow hp.out).mp hd
      have he2 : e ≤ 2 := by
        by_contra hgt
        have h34 : e = 3 ∨ e = 4 := by omega
        rcases h34 with rfl | rfl
        · exact hex3 ⟨g, hord⟩
        · apply hcyc
          rw [isCyclic_iff_exists_zpowers_eq_top]
          exact ⟨g, (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hord, hcard])⟩
      exact orderOf_dvd_iff_pow_eq_one.mp (hord ▸ pow_dvd_pow p he2)
    push Not at hexp1
    obtain ⟨a, ha_ne⟩ := hexp1
    have ha_ord : orderOf a = p ^ 2 := by
      have hd : orderOf a ∣ p ^ 2 := orderOf_dvd_of_pow_eq_one (hexp2 a)
      obtain ⟨e, he2, hord⟩ := (Nat.dvd_prime_pow hp.out).mp hd
      interval_cases e
      · rw [pow_zero] at hord
        exact absurd (by rw [orderOf_eq_one_iff.mp hord, one_pow]) ha_ne
      · rw [pow_one] at hord
        exact absurd (by rw [← hord, pow_orderOf_eq_one]) ha_ne
      · exact hord
    let A : Subgroup H := Subgroup.zpowers a
    have hA_card : Nat.card A = p ^ 2 := by rw [Nat.card_zpowers, ha_ord]
    have hQ_card : Nat.card (H ⧸ A) = p ^ 2 := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      rw [hcard, hA_card] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) (by rw [← hmul]; ring)
    have ha_pow : a ^ (p ^ 2) = 1 := hexp2 a
    have ha_mod : ∀ m : ℕ, a ^ m = a ^ (m % p ^ 2) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m (p ^ 2), pow_add, pow_mul, ha_pow, one_pow, one_mul]
    by_cases hQcyc : IsCyclic (H ⧸ A)
    · -- Model 3: C_{p^2} × C_{p^2}
      right; right; left
      obtain ⟨qb, hqb⟩ := hQcyc.exists_generator
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective qb
      have hqb_ord : orderOf (QuotientGroup.mk b : H ⧸ A) = p ^ 2 := by
        rw [← Nat.card_zpowers]
        have htop : Subgroup.zpowers (QuotientGroup.mk b : H ⧸ A) = ⊤ :=
          eq_top_iff.mpr fun x _ => hqb x
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hQ_card]
      have hb_pow : b ^ (p ^ 2) = 1 := hexp2 b
      have hb_mod : ∀ m : ℕ, b ^ m = b ^ (m % p ^ 2) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m (p ^ 2), pow_add, pow_mul, hb_pow, one_pow, one_mul]
      let φ : (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod (p ^ 2))) →* H :=
        { toFun := fun uv => a ^ (Multiplicative.toAdd uv.1).val * b ^ (Multiplicative.toAdd uv.2).val
          map_one' := by simp
          map_mul' := fun u v => by
            change a ^ (Multiplicative.toAdd u.1 + Multiplicative.toAdd v.1).val *
                b ^ (Multiplicative.toAdd u.2 + Multiplicative.toAdd v.2).val = _
            rw [ZMod.val_add, ZMod.val_add, ← ha_mod, ← hb_mod, pow_add, pow_add]
            ac_rfl }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        rintro ⟨u, v⟩ huv
        change a ^ (Multiplicative.toAdd u).val * b ^ (Multiplicative.toAdd v).val = 1 at huv
        have hbv_mem : b ^ (Multiplicative.toAdd v).val ∈ A := by
          have : b ^ (Multiplicative.toAdd v).val = (a ^ (Multiplicative.toAdd u).val)⁻¹ :=
            eq_inv_of_mul_eq_one_right huv
          rw [this]; exact A.inv_mem (A.pow_mem (Subgroup.mem_zpowers a) _)
        have hqv1 : (QuotientGroup.mk b : H ⧸ A) ^ (Multiplicative.toAdd v).val = 1 := by
          rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hbv_mem
        have hv_dvd : p ^ 2 ∣ (Multiplicative.toAdd v).val := by
          have hd := orderOf_dvd_of_pow_eq_one hqv1
          rw [hqb_ord] at hd; exact hd
        have hv0 : (Multiplicative.toAdd v).val = 0 := Nat.eq_zero_of_dvd_of_lt hv_dvd (ZMod.val_lt _)
        rw [hv0, pow_zero, mul_one] at huv
        have hu_dvd : p ^ 2 ∣ (Multiplicative.toAdd u).val := by
          have hd := orderOf_dvd_of_pow_eq_one huv
          rw [ha_ord] at hd; exact hd
        have hu0 : (Multiplicative.toAdd u).val = 0 := Nat.eq_zero_of_dvd_of_lt hu_dvd (ZMod.val_lt _)
        ext
        · exact ZMod.val_injective (p ^ 2) (by simpa using hu0)
        · exact ZMod.val_injective (p ^ 2) (by simpa using hv0)
      have hcard_dom : Nat.card (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod (p ^ 2))) = p ^ 4 := by
        rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; ring
      exact ⟨(MulEquiv.ofBijective φ (bijective_of_injective_of_natCard_eq hφ_inj (hcard_dom.trans hcard.symm))).symm⟩
    · -- Model 4: C_{p^2} × C_p^2
      right; right; right; left
      have hQ_exp : ∀ q : H ⧸ A, q ^ p = 1 := by
        intro q
        have hd : orderOf q ∣ p ^ 2 := hQ_card ▸ orderOf_dvd_natCard q
        obtain ⟨e, he2, hord⟩ := (Nat.dvd_prime_pow hp.out).mp hd
        interval_cases e
        · rw [pow_zero] at hord; rw [orderOf_eq_one_iff.mp hord, one_pow]
        · rw [pow_one] at hord; rw [← hord, pow_orderOf_eq_one]
        · exfalso; apply hQcyc
          rw [isCyclic_iff_exists_zpowers_eq_top]
          exact ⟨q, (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hord, hQ_card])⟩
      have hQ_comm : ∀ x y : H ⧸ A, x * y = y * x := fun x y => by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm]
      obtain ⟨eQ⟩ := abelian_elem_order_p hQ_card hQ_comm hQ_exp
      let q1 : H ⧸ A := eQ.symm (Multiplicative.ofAdd ![1, 0])
      let q2 : H ⧸ A := eQ.symm (Multiplicative.ofAdd ![0, 1])
      obtain ⟨b₀, hb₀⟩ := QuotientGroup.mk_surjective q1
      obtain ⟨c₀, hc₀⟩ := QuotientGroup.mk_surjective q2
      have hlift : ∀ x : H, ∃ x' : H, x' ^ p = 1 ∧ (QuotientGroup.mk x' : H ⧸ A) = QuotientGroup.mk x := by
        intro x
        have hxp : x ^ p ∈ A := by
          have := hQ_exp (QuotientGroup.mk x)
          rw [← QuotientGroup.mk_pow] at this
          exact (QuotientGroup.eq_one_iff _).mp this
        obtain ⟨k, _, hk⟩ := mem_zpowers_nat_pow (pow_pos hp.out.pos 2) ha_pow hxp
        have hp_dvd : p ∣ k := by
          have h1 : a ^ (k * p) = 1 := by rw [pow_mul, hk, ← pow_mul, ← sq, hexp2 x]
          have hd : p ^ 2 ∣ k * p := ha_ord ▸ orderOf_dvd_of_pow_eq_one h1
          have : p * p ∣ k * p := by simpa [sq] using hd
          exact (Nat.mul_dvd_mul_iff_right hp.out.pos).mp this
        obtain ⟨t, rfl⟩ := hp_dvd
        refine ⟨x * (a ^ t)⁻¹, ?_, ?_⟩
        · rw [mul_pow, ← hk, inv_pow, ← pow_mul, mul_comm t p, mul_inv_cancel]
        · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
              (QuotientGroup.eq_one_iff (a ^ t)).mpr (A.pow_mem (Subgroup.mem_zpowers a) t),
              inv_one, mul_one]
      obtain ⟨b, hb_pow, hbq⟩ := hlift b₀
      obtain ⟨c, hc_pow, hcq⟩ := hlift c₀
      have hbq1 : (QuotientGroup.mk b : H ⧸ A) = q1 := hbq.trans hb₀
      have hcq2 : (QuotientGroup.mk c : H ⧸ A) = q2 := hcq.trans hc₀
      have hb_mod : ∀ m : ℕ, b ^ m = b ^ (m % p) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hb_pow, one_pow, one_mul]
      have hc_mod : ∀ m : ℕ, c ^ m = c ^ (m % p) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hc_pow, one_pow, one_mul]
      let φ : (Multiplicative (ZMod (p ^ 2)) × Multiplicative (Fin 2 → ZMod p)) →* H :=
        { toFun := fun uv =>
            a ^ (Multiplicative.toAdd uv.1).val *
            b ^ ((Multiplicative.toAdd uv.2) 0).val *
            c ^ ((Multiplicative.toAdd uv.2) 1).val
          map_one' := by simp
          map_mul' := fun u v => by
            change a ^ (Multiplicative.toAdd u.1 + Multiplicative.toAdd v.1).val *
                b ^ ((Multiplicative.toAdd u.2 + Multiplicative.toAdd v.2) 0).val *
                c ^ ((Multiplicative.toAdd u.2 + Multiplicative.toAdd v.2) 1).val = _
            simp only [Pi.add_apply]
            rw [ZMod.val_add, ZMod.val_add, ZMod.val_add, ← ha_mod, ← hb_mod, ← hc_mod,
                pow_add, pow_add, pow_add]
            ac_rfl }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_one]
        rintro ⟨u, v⟩ huv
        change a ^ (Multiplicative.toAdd u).val *
          b ^ ((Multiplicative.toAdd v) 0).val *
          c ^ ((Multiplicative.toAdd v) 1).val = 1 at huv
        have hq12 : q1 ^ ((Multiplicative.toAdd v) 0).val * q2 ^ ((Multiplicative.toAdd v) 1).val = 1 := by
          have hmem : b ^ ((Multiplicative.toAdd v) 0).val * c ^ ((Multiplicative.toAdd v) 1).val ∈ A := by
            have : b ^ ((Multiplicative.toAdd v) 0).val * c ^ ((Multiplicative.toAdd v) 1).val =
                (a ^ (Multiplicative.toAdd u).val)⁻¹ := by
              rw [mul_assoc] at huv
              exact eq_inv_of_mul_eq_one_right huv
            rw [this]; exact A.inv_mem (A.pow_mem (Subgroup.mem_zpowers a) _)
          have h1 := (QuotientGroup.eq_one_iff _).mpr hmem
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow, hbq1, hcq2] at h1
          exact h1
        have hv_eq : Multiplicative.toAdd v = 0 := by
          have he := congrArg eQ hq12
          rw [map_mul, map_pow, map_pow, map_one] at he
          simp only [q1, q2, MulEquiv.apply_symm_apply] at he
          have he' := congrArg Multiplicative.toAdd he
          simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one] at he'
          ext i
          fin_cases i
          · have h0 := congrFun he' 0
            simpa [Pi.add_apply, Pi.mul_apply, ZMod.natCast_zmod_val] using h0
          · have h1 := congrFun he' 1
            simpa [Pi.add_apply, Pi.mul_apply, ZMod.natCast_zmod_val] using h1
        have hv00 : ((Multiplicative.toAdd v) 0).val = 0 := by rw [hv_eq]; simp
        have hv01 : ((Multiplicative.toAdd v) 1).val = 0 := by rw [hv_eq]; simp
        rw [hv00, hv01, pow_zero, pow_zero, mul_one, mul_one] at huv
        have hu_dvd : p ^ 2 ∣ (Multiplicative.toAdd u).val := by
          have hd := orderOf_dvd_of_pow_eq_one huv
          rw [ha_ord] at hd; exact hd
        have hu0 : (Multiplicative.toAdd u).val = 0 := Nat.eq_zero_of_dvd_of_lt hu_dvd (ZMod.val_lt _)
        ext
        · exact ZMod.val_injective (p ^ 2) (by simpa using hu0)
        · exact congrFun hv_eq _
      have hcard_dom : Nat.card (Multiplicative (ZMod (p ^ 2)) × Multiplicative (Fin 2 → ZMod p)) = p ^ 4 := by
        rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
            Nat.card_zmod, Nat.card_pi]
        simp only [Nat.card_zmod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      exact ⟨(MulEquiv.ofBijective φ (bijective_of_injective_of_natCard_eq hφ_inj (hcard_dom.trans hcard.symm))).symm⟩

/-! ### Section 3: Metacyclic groups of order `p ^ 4` (`C_{p^3} ⋊ C_p`) -/

private def HasMetaPres (p : ℕ) (k r : ZMod (p ^ 3)) (H : Type) [Group H] : Prop :=
  ∃ (a b : H),
    orderOf a = p ^ 3 ∧
    b ∉ Subgroup.zpowers a ∧
    b * a * b⁻¹ = a ^ k.val ∧
    b ^ p = a ^ r.val

private lemma meta_conj_pow {G : Type*} [Group G] {a b : G} {k : ℕ}
    (hconj : b * a * b⁻¹ = a ^ k) :
    ∀ j i : ℕ, b ^ j * a ^ i = a ^ (i * k ^ j) * b ^ j := by
  have h1 : ∀ i : ℕ, b * a ^ i * b⁻¹ = a ^ (i * k) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      calc b * a ^ (i + 1) * b⁻¹ = (b * a ^ i * b⁻¹) * (b * a * b⁻¹) := by rw [pow_succ]; group
        _ = a ^ (i * k) * a ^ k := by rw [ih, hconj]
        _ = a ^ ((i + 1) * k) := by rw [← pow_add, add_mul, one_mul]
  intro j
  induction j with
  | zero => intro i; simp
  | succ j ih =>
    intro i
    have hstep : b * a ^ (i * k ^ j) = a ^ (i * k ^ j * k) * b := by
      have := congrArg (· * b) (h1 (i * k ^ j))
      simpa [mul_assoc] using this
    calc
      b ^ (j + 1) * a ^ i
          = b * (b ^ j * a ^ i) := by rw [pow_succ', mul_assoc]
      _ = b * (a ^ (i * k ^ j) * b ^ j) := by rw [ih i]
      _ = (b * a ^ (i * k ^ j)) * b ^ j := by group
      _ = (a ^ (i * k ^ j * k) * b) * b ^ j := by rw [hstep]
      _ = a ^ (i * k ^ (j + 1)) * b ^ (j + 1) := by rw [pow_succ, pow_succ', mul_assoc, mul_assoc i]

private lemma iso_of_hasMetaPres {p : ℕ} [hp : Fact p.Prime] {k r : ZMod (p ^ 3)}
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (hc₁ : Nat.card H₁ = p ^ 4) (hc₂ : Nat.card H₂ = p ^ 4)
    (h₁ : HasMetaPres p k r H₁) (h₂ : HasMetaPres p k r H₂) :
    Nonempty (H₁ ≃* H₂) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.out.ne_zero⟩
  have : Finite H₁ := Nat.finite_of_card_ne_zero (by rw [hc₁]; exact pow_ne_zero 4 hp.out.ne_zero)
  have : Finite H₂ := Nat.finite_of_card_ne_zero (by rw [hc₂]; exact pow_ne_zero 4 hp.out.ne_zero)
  let mulM : (Fin (p ^ 3) × Fin p) → (Fin (p ^ 3) × Fin p) → (Fin (p ^ 3) × Fin p) :=
    fun t₁ t₂ =>
      let qj := (t₁.2.val + t₂.2.val) / p
      let rj := (t₁.2.val + t₂.2.val) % p
      let ni := (t₁.1.val + t₂.1.val * k.val ^ t₁.2.val + qj * r.val) % p ^ 3
      (⟨ni, Nat.mod_lt _ (pow_pos hp.out.pos 3)⟩, ⟨rj, Nat.mod_lt _ hp.out.pos⟩)
  have hparam : ∀ {H : Type} [Group H] [Finite H] (hcard : Nat.card H = p ^ 4)
      (a b : H), orderOf a = p ^ 3 → b ∉ Subgroup.zpowers a →
      b * a * b⁻¹ = a ^ k.val → b ^ p = a ^ r.val →
      let eval : Fin (p ^ 3) × Fin p → H := fun t => a ^ t.1.val * b ^ t.2.val
      Function.Bijective eval ∧ ∀ t₁ t₂, eval (mulM t₁ t₂) = eval t₁ * eval t₂ := by
    intro H _ _ hcard a b hao hbnot hconj hbp
    let A : Subgroup H := Subgroup.zpowers a
    have hA_card : Nat.card A = p ^ 3 := by rw [Nat.card_zpowers, hao]
    have : A.Normal := normal_of_index_prime_pGroup hcard (by decide) A hA_card
    have hQ_card : Nat.card (H ⧸ A) = p := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      rw [hcard, hA_card] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 3) (by rw [← hmul]; ring)
    have hqb_ord : orderOf (QuotientGroup.mk b : H ⧸ A) = p := by
      have hd : orderOf (QuotientGroup.mk b : H ⧸ A) ∣ p := hQ_card ▸ orderOf_dvd_natCard _
      rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
      · exfalso; apply hbnot
        exact (QuotientGroup.eq_one_iff b).mp (orderOf_eq_one_iff.mp h1)
      · exact hp'
    have hap3 : a ^ (p ^ 3) = 1 := by rw [← hao, pow_orderOf_eq_one]
    have ha_mod : ∀ m : ℕ, a ^ m = a ^ (m % p ^ 3) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m (p ^ 3), pow_add, pow_mul, hap3, one_pow, one_mul]
    let eval : Fin (p ^ 3) × Fin p → H := fun t => a ^ t.1.val * b ^ t.2.val
    have hinj : Function.Injective eval := by
      intro t₁ t₂ ht
      dsimp [eval] at ht
      have hq : (QuotientGroup.mk b : H ⧸ A) ^ t₁.2.val = (QuotientGroup.mk b : H ⧸ A) ^ t₂.2.val := by
        have hm := congrArg (QuotientGroup.mk : H → H ⧸ A) ht
        have ha1 : (QuotientGroup.mk a : H ⧸ A) = 1 :=
          (QuotientGroup.eq_one_iff a).mpr (Subgroup.mem_zpowers a)
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow,
            QuotientGroup.mk_pow, QuotientGroup.mk_pow, ha1, one_pow, one_pow, one_mul, one_mul] at hm
        exact hm
      have hj : t₁.2 = t₂.2 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := (QuotientGroup.mk b : H ⧸ A))).mp hq
        rw [hqb_ord, Nat.ModEq, Nat.mod_eq_of_lt t₁.2.isLt, Nat.mod_eq_of_lt t₂.2.isLt] at hmod
        exact hmod)
      rw [hj] at ht
      have haeq : a ^ t₁.1.val = a ^ t₂.1.val := mul_right_cancel ht
      have hi : t₁.1 = t₂.1 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := a)).mp haeq
        rw [hao, Nat.ModEq, Nat.mod_eq_of_lt t₁.1.isLt, Nat.mod_eq_of_lt t₂.1.isLt] at hmod
        exact hmod)
      exact Prod.ext hi hj
    have hcard_dom : Nat.card (Fin (p ^ 3) × Fin p) = p ^ 4 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_fin, Fintype.card_fin]; ring
    have hbij : Function.Bijective eval :=
      bijective_of_injective_of_natCard_eq hinj (hcard_dom.trans hcard.symm)
    refine ⟨hbij, fun t₁ t₂ => ?_⟩
    dsimp [eval, mulM]
    set qj := (t₁.2.val + t₂.2.val) / p
    set rj := (t₁.2.val + t₂.2.val) % p
    have hbj : b ^ (t₁.2.val + t₂.2.val) = a ^ (qj * r.val) * b ^ rj := by
      have hdiv : t₁.2.val + t₂.2.val = p * qj + rj := (Nat.div_add_mod _ p).symm
      rw [hdiv, pow_add, pow_mul, hbp, ← pow_mul, mul_comm r.val qj]
    calc
      a ^ ((t₁.1.val + t₂.1.val * k.val ^ t₁.2.val + qj * r.val) % p ^ 3) * b ^ rj
          = a ^ (t₁.1.val + t₂.1.val * k.val ^ t₁.2.val + qj * r.val) * b ^ rj := by rw [← ha_mod]
      _ = a ^ t₁.1.val * (a ^ (t₂.1.val * k.val ^ t₁.2.val) * (a ^ (qj * r.val) * b ^ rj)) := by
            simp only [pow_add, mul_assoc]
      _ = a ^ t₁.1.val * (a ^ (t₂.1.val * k.val ^ t₁.2.val) * b ^ (t₁.2.val + t₂.2.val)) := by rw [← hbj]
      _ = a ^ t₁.1.val * ((a ^ (t₂.1.val * k.val ^ t₁.2.val) * b ^ t₁.2.val) * b ^ t₂.2.val) := by
            rw [pow_add]; group
      _ = a ^ t₁.1.val * ((b ^ t₁.2.val * a ^ t₂.1.val) * b ^ t₂.2.val) := by
            rw [← meta_conj_pow hconj t₁.2.val t₂.1.val]
      _ = (a ^ t₁.1.val * b ^ t₁.2.val) * (a ^ t₂.1.val * b ^ t₂.2.val) := by group
  obtain ⟨a₁, b₁, ha₁, hb₁, hc₁', hbp₁⟩ := h₁
  obtain ⟨a₂, b₂, ha₂, hb₂, hc₂', hbp₂⟩ := h₂
  obtain ⟨hbij₁, hmul₁⟩ := hparam hc₁ a₁ b₁ ha₁ hb₁ hc₁' hbp₁
  obtain ⟨hbij₂, hmul₂⟩ := hparam hc₂ a₂ b₂ ha₂ hb₂ hc₂' hbp₂
  let e₁ := Equiv.ofBijective _ hbij₁
  let e₂ := Equiv.ofBijective _ hbij₂
  refine ⟨{
    toEquiv := e₁.symm.trans e₂
    map_mul' := fun u v => by
      obtain ⟨t₁, rfl⟩ := e₁.surjective u
      obtain ⟨t₂, rfl⟩ := e₁.surjective v
      have h1 : e₁ t₁ * e₁ t₂ = e₁ (mulM t₁ t₂) := (hmul₁ t₁ t₂).symm
      change e₂ (e₁.symm (e₁ t₁ * e₁ t₂)) = e₂ (e₁.symm (e₁ t₁)) * e₂ (e₁.symm (e₁ t₂))
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hmul₂ t₁ t₂ }⟩

private lemma classify_meta_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {H : Type} [Group H]
    (hcard : Nat.card H = p ^ 4) (hnonab : ∃ u v : H, u * v ≠ v * u)
    (hex3 : ∃ a : H, orderOf a = p ^ 3) :
    HasMetaPres p (1 + (p ^ 2 : ZMod (p ^ 3))) 0 H := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.out.ne_zero)
  obtain ⟨a, ha_ord⟩ := hex3
  let A : Subgroup H := Subgroup.zpowers a
  have hA_card : Nat.card A = p ^ 3 := by rw [Nat.card_zpowers, ha_ord]
  have : A.Normal := normal_of_index_prime_pGroup hcard (by decide) A hA_card
  have hQ_card : Nat.card (H ⧸ A) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hcard, hA_card] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 3) (by rw [← hmul]; ring)
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    have h1 : Nat.card A = Nat.card H := by rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hA_card, hcard] at h1
    have hlt : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
    omega
  obtain ⟨b₀, hb₀⟩ : ∃ b : H, b ∉ A := by
    by_contra h; push Not at h; exact hA_ne_top (eq_top_iff.mpr fun x _ => h x)
  have hap3 : a ^ (p ^ 3) = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
  have ha_mod : ∀ m : ℕ, a ^ m = a ^ (m % p ^ 3) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m (p ^ 3), pow_add, pow_mul, hap3, one_pow, one_mul]
  have hb₀a_mem : b₀ * a * b₀⁻¹ ∈ A := Subgroup.Normal.conj_mem ‹A.Normal› a (Subgroup.mem_zpowers a) b₀
  obtain ⟨k₀, hk₀_lt, hk₀⟩ := mem_zpowers_nat_pow (pow_pos hp.out.pos 3) hap3 hb₀a_mem
  have hbp_mem : b₀ ^ p ∈ A := by
    have : Fintype (H ⧸ A) := Fintype.ofFinite _
    have hq : (QuotientGroup.mk b₀ : H ⧸ A) ^ p = 1 := by
      rw [← hQ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hq
    exact (QuotientGroup.eq_one_iff (b₀ ^ p)).mp hq
  -- k₀ ^ p ≡ 1 (mod p ^ 3), and k₀ ≠ 1 (otherwise H is abelian!)
  have hk₀_ne1 : k₀ ≠ 1 := by
    intro hk1
    rw [hk1, pow_one] at hk₀
    have hcomm_ab : b₀ * a = a * b₀ := by
      have := congrArg (· * b₀) hk₀
      simpa [mul_assoc] using this.symm
    -- Every element of H is a ^ i * b₀ ^ j, so H is abelian!
    have hqb_ord : orderOf (QuotientGroup.mk b₀ : H ⧸ A) = p := by
      have hd : orderOf (QuotientGroup.mk b₀ : H ⧸ A) ∣ p := hQ_card ▸ orderOf_dvd_natCard _
      rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
      · exact absurd ((QuotientGroup.eq_one_iff b₀).mp (orderOf_eq_one_iff.mp h1)) hb₀
      · exact hp'
    have hspan : ∀ x : H, ∃ i j : ℕ, x = a ^ i * b₀ ^ j := by
      intro x
      have htop : Subgroup.zpowers (QuotientGroup.mk b₀ : H ⧸ A) = ⊤ :=
        (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hqb_ord, hQ_card])
      have hqp : (QuotientGroup.mk b₀ : H ⧸ A) ^ p = 1 := by rw [← hqb_ord, pow_orderOf_eq_one]
      obtain ⟨j, _, hj⟩ := mem_zpowers_nat_pow hp.out.pos hqp (htop.symm ▸ Subgroup.mem_top (QuotientGroup.mk x))
      have hx_mem : x * (b₀ ^ j)⁻¹ ∈ A := by
        apply (QuotientGroup.eq_one_iff _).mp
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hj, mul_inv_cancel]
      obtain ⟨i, _, hi⟩ := mem_zpowers_nat_pow (pow_pos hp.out.pos 3) hap3 hx_mem
      exact ⟨i, j, by rw [hi]; group⟩
    obtain ⟨u, v, huv⟩ := hnonab
    obtain ⟨i₁, j₁, rfl⟩ := hspan u
    obtain ⟨i₂, j₂, rfl⟩ := hspan v
    apply huv
    have hcp : ∀ n m : ℕ, b₀ ^ n * a ^ m = a ^ m * b₀ ^ n := fun n m => by
      have h := meta_conj_pow (a := a) (b := b₀) (k := 1) (by rw [pow_one]; exact hk₀.symm) n m
      simpa using h
    calc (a ^ i₁ * b₀ ^ j₁) * (a ^ i₂ * b₀ ^ j₂)
        = a ^ i₁ * (b₀ ^ j₁ * a ^ i₂) * b₀ ^ j₂ := by group
      _ = a ^ i₁ * (a ^ i₂ * b₀ ^ j₁) * b₀ ^ j₂ := by rw [hcp]
      _ = (a ^ (i₁ + i₂)) * (b₀ ^ (j₁ + j₂)) := by rw [pow_add, pow_add]; group
      _ = (a ^ (i₂ + i₁)) * (b₀ ^ (j₂ + j₁)) := by rw [add_comm i₁, add_comm j₁]
      _ = a ^ i₂ * (a ^ i₁ * b₀ ^ j₂) * b₀ ^ j₁ := by rw [pow_add, pow_add]; group
      _ = a ^ i₂ * (b₀ ^ j₂ * a ^ i₁) * b₀ ^ j₁ := by rw [← hcp]
      _ = (a ^ i₂ * b₀ ^ j₂) * (a ^ i₁ * b₀ ^ j₁) := by group
  have hk₀_pow : k₀ ^ p ≡ 1 [MOD p ^ 3] := by
    have hconj_p : b₀ ^ p * a * (b₀ ^ p)⁻¹ = a := by
      obtain ⟨m, _, hm⟩ := mem_zpowers_nat_pow (pow_pos hp.out.pos 3) hap3 hbp_mem
      rw [← hm]; rw [← pow_succ, pow_succ', mul_inv_cancel_right]
    have h1 := meta_conj_pow hk₀.symm p 1
    rw [pow_one, one_mul] at h1
    have h2 : a ^ (k₀ ^ p) = a ^ 1 := by
      have h3 := congrArg (· * (b₀ ^ p)⁻¹) h1
      simp only [mul_inv_cancel_right] at h3
      rw [pow_one, ← h3, hconj_p]
    have hmod := (pow_eq_pow_iff_modEq (x := a)).mp h2
    rwa [ha_ord] at hmod
  have hk₀_mod : k₀ ^ p % p ^ 3 = 1 := by
    have hm := hk₀_pow
    have hlt : 1 < p ^ 3 := by
      have := Nat.pow_le_pow_left hp.out.two_le 3; omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hm
    exact hm
  -- Show p^2 ∣ (k₀ - 1) for odd prime p: first p ∣ (k₀ - 1) by Fermat, then p^2 ∣ (k₀ - 1)
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, zero_pow hp.out.ne_zero, Nat.zero_mod] at hk₀_mod
    omega
  have hp_dvd_k1 : p ∣ k₀ - 1 := by
    have hmodp : k₀ ^ p % p = 1 % p := by
      have h1 : (k₀ ^ p % p ^ 3) % p = k₀ ^ p % p := Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide))
      rw [← h1, hk₀_mod]
    have hfermat : (k₀ : ZMod p) ^ p = (k₀ : ZMod p) := ZMod.pow_card (k₀ : ZMod p)
    have hk1z : ((k₀ : ZMod p)) = 1 := by
      rw [← hfermat]
      have hcast : ((k₀ ^ p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hmodp]
      simpa using hcast
    have : ((k₀ - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hk₀_pos, hk1z, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff (k₀ - 1) p).mp this
  obtain ⟨m₁, hm₁⟩ := hp_dvd_k1
  have hk₀_eq1 : k₀ = 1 + p * m₁ := by omega
  have hp_dvd_m₁ : p ∣ m₁ := by
    -- Expand (1 + p*m₁)^p ≡ 1 + p^2 * m₁ (mod p^3) for odd p!
    have hexp : (1 + p * m₁) ^ p ≡ 1 + p ^ 2 * m₁ [MOD p ^ 3] := by
      rw [add_comm 1 (p * m₁), add_pow]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, one_pow, Nat.choose_zero_right, mul_one, Nat.cast_id]
      have hsum_mod : (∑ i ∈ Finset.range p, (p * m₁) ^ (i + 1) * p.choose (i + 1)) % p ^ 3 =
          (p ^ 2 * m₁) % p ^ 3 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.out.pos)]
        simp only [zero_add, pow_one, Nat.choose_one_right]
        have hrest : p ^ 3 ∣ ∑ i ∈ (Finset.range p).erase 0, (p * m₁) ^ (i + 1) * p.choose (i + 1) := by
          apply Finset.dvd_sum
          intro i hi
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          by_cases hi1 : i = 1
          · subst hi1
            have hch : p ∣ p.choose 2 := odd_prime_dvd_choose_two hp.out hp2
            obtain ⟨q, hq⟩ := hch
            refine ⟨m₁ ^ 2 * q, ?_⟩
            rw [hq]; ring
          · have hi2 : 3 ≤ i + 1 := by omega
            have hpow3 : p ^ 3 ∣ p ^ (i + 1) := pow_dvd_pow p hi2
            rw [mul_pow]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpow3 _) _
        obtain ⟨q, hq⟩ := hrest
        rw [hq]
        have heq : p * m₁ * p + p ^ 3 * q = p ^ 2 * m₁ + p ^ 3 * q := by ring
        rw [heq, Nat.add_mul_mod_self_left]
      rw [Nat.ModEq, Nat.add_mod, hsum_mod, ← Nat.add_mod, add_comm]
    rw [← hk₀_eq1] at hexp
    have h2 : (1 + p ^ 2 * m₁) % p ^ 3 = 1 := by
      rw [Nat.ModEq] at hexp
      rw [← hexp, hk₀_mod]
    have hd : p ^ 3 ∣ p ^ 2 * m₁ := by
      have hlt : 1 < p ^ 3 := by
        have := Nat.pow_le_pow_left hp.out.two_le 3; omega
      have hmod_eq : (1 + p ^ 2 * m₁) % p ^ 3 = (1 + (p ^ 2 * m₁) % p ^ 3) % p ^ 3 := by
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        conv_lhs => rw [Nat.add_mod]
      have hr_lt : (p ^ 2 * m₁) % p ^ 3 < p ^ 3 := Nat.mod_lt _ (by omega)
      have h0 : (p ^ 2 * m₁) % p ^ 3 = 0 := by
        set r := (p ^ 2 * m₁) % p ^ 3
        have h1r : (1 + r) % p ^ 3 = 1 := by rw [← hmod_eq, h2]
        by_cases hsum : 1 + r < p ^ 3
        · rw [Nat.mod_eq_of_lt hsum] at h1r; omega
        · have heq : 1 + r = p ^ 3 := by omega
          rw [heq, Nat.mod_self] at h1r; omega
      exact Nat.dvd_of_mod_eq_zero h0
    have : p ^ 2 * p ∣ p ^ 2 * m₁ := by simpa [pow_succ] using hd
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos 2)).mp this
  obtain ⟨c, rfl⟩ := hp_dvd_m₁
  have hk₀_eq2 : k₀ = 1 + c * p ^ 2 := by rw [hk₀_eq1]; ring
  have hc_ndvd : ¬ p ∣ c := by
    intro hpc
    obtain ⟨t, rfl⟩ := hpc
    have : k₀ = 1 + t * p ^ 3 := by rw [hk₀_eq2]; ring
    have : t = 0 := by
      by_contra ht0
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hmul : 1 * p ^ 3 ≤ t * p ^ 3 := Nat.mul_le_mul_right (p ^ 3) ht1
      omega
    subst this; omega
  -- Invert c modulo p to get b₁ = b₀ ^ u with b₁ * a * b₁⁻¹ = a ^ (1 + p ^ 2)
  let cz : ZMod p := (c : ZMod p)
  have hcz0 : cz ≠ 0 := fun h => hc_ndvd ((ZMod.natCast_eq_zero_iff c p).mp h)
  let u : ℕ := (cz⁻¹).val
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    have : cz⁻¹ = 0 := ZMod.val_injective p (by simpa [u] using hu0)
    exact inv_ne_zero hcz0 this
  have hu_lt : u < p := ZMod.val_lt _
  have huc : (u * c) % p = 1 := by
    have h1 := congrArg ZMod.val (inv_mul_cancel₀ hcz0)
    rw [ZMod.val_mul, ZMod.val_one] at h1
    simpa [u, cz] using h1
  let b₁ : H := b₀ ^ u
  have hb₁_not : b₁ ∉ A := by
    intro hmem
    have hqb_ord : orderOf (QuotientGroup.mk b₀ : H ⧸ A) = p := by
      have hd : orderOf (QuotientGroup.mk b₀ : H ⧸ A) ∣ p := hQ_card ▸ orderOf_dvd_natCard _
      rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
      · exact absurd ((QuotientGroup.eq_one_iff b₀).mp (orderOf_eq_one_iff.mp h1)) hb₀
      · exact hp'
    have hq1 : (QuotientGroup.mk b₀ : H ⧸ A) ^ u = 1 := by
      rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff b₁).mpr hmem
    have hd : p ∣ u := hqb_ord ▸ orderOf_dvd_of_pow_eq_one hq1
    have := Nat.le_of_dvd hu_pos hd
    omega
  have hk_pow_u : (1 + c * p ^ 2) ^ u % p ^ 3 = (1 + p ^ 2) % p ^ 3 := by
    have hexp : ∀ n : ℕ, (1 + c * p ^ 2) ^ n % p ^ 3 = (1 + n * c * p ^ 2) % p ^ 3 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
        have hmul : (1 + n * c * p ^ 2) * (1 + c * p ^ 2) =
            (1 + (n + 1) * c * p ^ 2) + p ^ 3 * (n * c ^ 2 * p) := by ring
        rw [hmul, Nat.add_mul_mod_self_left]
    rw [hexp u]
    have hdiv : u * c = p * (u * c / p) + 1 := by
      have := Nat.div_add_mod (u * c) p; omega
    have heq : 1 + u * c * p ^ 2 = (1 + p ^ 2) + p ^ 3 * (u * c / p) := by
      conv_lhs => rw [hdiv]
      ring
    rw [heq, Nat.add_mul_mod_self_left]
  have hb₁_conj : b₁ * a * b₁⁻¹ = a ^ (1 + p ^ 2) := by
    have h1 := meta_conj_pow hk₀.symm u 1
    rw [pow_one, one_mul] at h1
    have h2 : b₁ * a * b₁⁻¹ = a ^ (k₀ ^ u) := by
      have := congrArg (· * b₁⁻¹) h1
      simpa [b₁, mul_assoc] using this
    rw [h2, ha_mod (k₀ ^ u), hk₀_eq2, hk_pow_u, ← ha_mod]
  -- Now adjust b₁ by a power of a so b^p = 1!
  have hb₁p_mem : b₁ ^ p ∈ A := by
    have : Fintype (H ⧸ A) := Fintype.ofFinite _
    have hq : (QuotientGroup.mk b₁ : H ⧸ A) ^ p = 1 := by
      rw [← hQ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hq
    exact (QuotientGroup.eq_one_iff (b₁ ^ p)).mp hq
  obtain ⟨r, hr_lt, hr⟩ := mem_zpowers_nat_pow (pow_pos hp.out.pos 3) hap3 hb₁p_mem
  have hp_dvd_r : p ∣ r := by
    -- b₁ commutes with b₁^p = a^r, so a^(r * (1 + p^2)) = a^r, hence p^3 ∣ r * p^2!
    have hcomm_bp : b₁ * a ^ r * b₁⁻¹ = a ^ r := by
      rw [hr, ← pow_succ', pow_succ, mul_inv_cancel_right]
    have hconj_r := meta_conj_pow hb₁_conj 1 r
    rw [pow_one, pow_one] at hconj_r
    have h2 : a ^ (r * (1 + p ^ 2)) = a ^ r := by
      have := congrArg (· * b₁⁻¹) hconj_r
      simp only [mul_inv_cancel_right] at this
      rw [← this, hcomm_bp]
    have hdiff : a ^ (r * p ^ 2) = 1 := by
      have : r * (1 + p ^ 2) = r + r * p ^ 2 := by ring
      rw [this, pow_add] at h2
      exact mul_left_cancel (h2.trans (mul_one _).symm)
    have hd : p ^ 3 ∣ r * p ^ 2 := ha_ord ▸ orderOf_dvd_of_pow_eq_one hdiff
    have : p * p ^ 2 ∣ r * p ^ 2 := by simpa [pow_succ'] using hd
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.out.pos 2)).mp this
  obtain ⟨s, rfl⟩ := hp_dvd_r
  let b : H := (a ^ s)⁻¹ * b₁
  have hb_not : b ∉ A := by
    intro hmem; apply hb₁_not
    have : b₁ = a ^ s * b := by simp [b]
    rw [this]; exact A.mul_mem (A.pow_mem (Subgroup.mem_zpowers a) s) hmem
  have hb_conj : b * a * b⁻¹ = a ^ (1 + p ^ 2) := by
    calc b * a * b⁻¹ = (a ^ s)⁻¹ * (b₁ * a * b₁⁻¹) * a ^ s := by simp [b, mul_assoc]
      _ = (a ^ s)⁻¹ * a ^ (1 + p ^ 2) * a ^ s := by rw [hb₁_conj]
      _ = a ^ (1 + p ^ 2) := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
            congr 1; ring
  -- Compute b^p = 1 using central_mul_pow (commutator [b₁, (a^s)⁻¹] is a power of a^(p^2), which is central of order p!)
  have hap2_cent : a ^ (p ^ 2) ∈ Subgroup.center H := by
    have hqb_ord : orderOf (QuotientGroup.mk b₁ : H ⧸ A) = p := by
      have hd : orderOf (QuotientGroup.mk b₁ : H ⧸ A) ∣ p := hQ_card ▸ orderOf_dvd_natCard _
      rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
      · exact absurd ((QuotientGroup.eq_one_iff b₁).mp (orderOf_eq_one_iff.mp h1)) hb₁_not
      · exact hp'
    have hspan : ∀ x : H, ∃ i j : ℕ, x = a ^ i * b₁ ^ j := by
      intro x
      have htop : Subgroup.zpowers (QuotientGroup.mk b₁ : H ⧸ A) = ⊤ :=
        (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hqb_ord, hQ_card])
      have hqp : (QuotientGroup.mk b₁ : H ⧸ A) ^ p = 1 := by rw [← hqb_ord, pow_orderOf_eq_one]
      obtain ⟨j, _, hj⟩ := mem_zpowers_nat_pow hp.out.pos hqp (htop.symm ▸ Subgroup.mem_top (QuotientGroup.mk x))
      have hx_mem : x * (b₁ ^ j)⁻¹ ∈ A := by
        apply (QuotientGroup.eq_one_iff _).mp
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hj, mul_inv_cancel]
      obtain ⟨i, _, hi⟩ := mem_zpowers_nat_pow (pow_pos hp.out.pos 3) hap3 hx_mem
      exact ⟨i, j, by rw [hi]; group⟩
    have hb1_ap2 : b₁ * a ^ (p ^ 2) = a ^ (p ^ 2) * b₁ := by
      have h1 := meta_conj_pow hb₁_conj 1 (p ^ 2)
      rw [pow_one, pow_one] at h1
      have hpow : a ^ (p ^ 2 * (1 + p ^ 2)) = a ^ (p ^ 2) := by
        have : p ^ 2 * (1 + p ^ 2) = p ^ 2 + p ^ 3 * p := by ring
        rw [this, pow_add, pow_mul, hap3, one_pow, mul_one]
      rw [hpow] at h1
      exact h1
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨i, j, rfl⟩ := hspan x
    have hb1j : b₁ ^ j * a ^ (p ^ 2) = a ^ (p ^ 2) * b₁ ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        calc b₁ ^ (j + 1) * a ^ (p ^ 2) = b₁ ^ j * (b₁ * a ^ (p ^ 2)) := by rw [pow_succ, mul_assoc]
          _ = b₁ ^ j * (a ^ (p ^ 2) * b₁) := by rw [hb1_ap2]
          _ = (b₁ ^ j * a ^ (p ^ 2)) * b₁ := by group
          _ = (a ^ (p ^ 2) * b₁ ^ j) * b₁ := by rw [ih]
          _ = a ^ (p ^ 2) * b₁ ^ (j + 1) := by rw [pow_succ]; group
    calc a ^ i * b₁ ^ j * a ^ (p ^ 2) = a ^ i * (b₁ ^ j * a ^ (p ^ 2)) := by group
      _ = a ^ i * (a ^ (p ^ 2) * b₁ ^ j) := by rw [hb1j]
      _ = (a ^ i * a ^ (p ^ 2)) * b₁ ^ j := by group
      _ = (a ^ (p ^ 2) * a ^ i) * b₁ ^ j := by rw [← pow_add, add_comm, pow_add]
      _ = a ^ (p ^ 2) * (a ^ i * b₁ ^ j) := by group
  have hcomm_b1_as : b₁ * (a ^ s)⁻¹ * b₁⁻¹ * ((a ^ s)⁻¹)⁻¹ = (a ^ (p ^ 2))⁻¹ ^ s := by
    have h1 := meta_conj_pow hb₁_conj 1 s
    rw [pow_one, pow_one] at h1
    have h2 : b₁ * a ^ s * b₁⁻¹ = a ^ s * (a ^ (p ^ 2)) ^ s := by
      have := congrArg (· * b₁⁻¹) h1
      simp only [mul_inv_cancel_right] at this
      rw [this, ← pow_mul, ← pow_add]
      congr 1; ring
    have h3 := congrArg Inv.inv h2
    simp only [mul_inv_rev, inv_inv, mul_assoc] at h3
    have h4 : b₁ * (a ^ s)⁻¹ * b₁⁻¹ = ((a ^ (p ^ 2)) ^ s)⁻¹ * (a ^ s)⁻¹ := by
      simpa [mul_assoc] using h3
    rw [h4, mul_assoc, inv_inv, inv_mul_cancel, mul_one, inv_pow]
  have hbp : b ^ p = 1 := by
    have hc_mem : (a ^ (p ^ 2))⁻¹ ^ s ∈ Subgroup.center H :=
      Subgroup.pow_mem _ (Subgroup.inv_mem _ hap2_cent) s
    have hmp := central_mul_pow hc_mem hcomm_b1_as p
    dsimp [b]
    rw [hmp]
    have hch : ((a ^ (p ^ 2))⁻¹ ^ s) ^ (p.choose 2) = 1 := by
      obtain ⟨q, hq⟩ := odd_prime_dvd_choose_two hp.out hp2
      rw [hq, ← pow_mul, inv_pow, ← pow_mul,
          show p ^ 2 * (s * (p * q)) = p ^ 3 * (s * q) by ring, pow_mul, hap3, one_pow, inv_one]
    rw [hch, mul_one, ← hr, inv_pow, ← pow_mul, mul_comm s p, inv_mul_cancel]
  have hval_k : (1 + (p ^ 2 : ZMod (p ^ 3))).val = 1 + p ^ 2 := by
    have hlt : 1 + p ^ 2 < p ^ 3 := by
      have : 3 ≤ p := by have := hp.out.two_le; omega
      nlinarith
    have hcast : ((1 + p ^ 2 : ℕ) : ZMod (p ^ 3)) = 1 + (p ^ 2 : ZMod (p ^ 3)) := by push_cast; rfl
    rw [← hcast, ZMod.val_natCast_of_lt hlt]
  refine ⟨a, b, ha_ord, hb_not, ?_, ?_⟩
  · rw [hval_k]; exact hb_conj
  · rw [ZMod.val_zero, pow_zero]; exact hbp

private lemma classify_meta_two {H : Type} [Group H]
    (hcard : Nat.card H = 2 ^ 4) (hnonab : ∃ u v : H, u * v ≠ v * u)
    (hex3 : ∃ a : H, orderOf a = 2 ^ 3) :
    HasMetaPres 2 5 0 H ∨ HasMetaPres 2 7 0 H ∨ HasMetaPres 2 7 4 H ∨ HasMetaPres 2 3 0 H := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  obtain ⟨a, ha_ord⟩ := hex3
  let A : Subgroup H := Subgroup.zpowers a
  have hA_card : Nat.card A = 2 ^ 3 := by rw [Nat.card_zpowers, ha_ord]
  have : A.Normal := normal_of_index_prime_pGroup hcard (by decide) A hA_card
  have hQ_card : Nat.card (H ⧸ A) = 2 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hcard, hA_card] at hmul; omega
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    have h1 : Nat.card A = Nat.card H := by rw [htop]; exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [hA_card, hcard] at h1; omega
  obtain ⟨b, hb⟩ : ∃ b : H, b ∉ A := by
    by_contra h; push Not at h; exact hA_ne_top (eq_top_iff.mpr fun x _ => h x)
  have ha8 : a ^ 8 = 1 := by rw [← show 2 ^ 3 = 8 by decide, ← ha_ord, pow_orderOf_eq_one]
  have ha_mod : ∀ m : ℕ, a ^ m = a ^ (m % 8) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m 8, pow_add, pow_mul, ha8, one_pow, one_mul]
  have hba_mem : b * a * b⁻¹ ∈ A := Subgroup.Normal.conj_mem ‹A.Normal› a (Subgroup.mem_zpowers a) b
  obtain ⟨k, hk_lt, hk⟩ := mem_zpowers_nat_pow (by decide : 0 < 8) ha8 hba_mem
  have hb2_mem : b ^ 2 ∈ A := by
    have : Fintype (H ⧸ A) := Fintype.ofFinite _
    have hq : (QuotientGroup.mk b : H ⧸ A) ^ 2 = 1 := by
      rw [← hQ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hq
    exact (QuotientGroup.eq_one_iff (b ^ 2)).mp hq
  obtain ⟨r, hr_lt, hr⟩ := mem_zpowers_nat_pow (by decide : 0 < 8) ha8 hb2_mem
  -- k^2 ≡ 1 (mod 8), k ≠ 1, and r * k ≡ r (mod 8)
  have hk_sq : k ^ 2 % 8 = 1 := by
    have hconj2 : b ^ 2 * a * (b ^ 2)⁻¹ = a := by
      rw [← hr, ← pow_succ, pow_succ', mul_inv_cancel_right]
    have h1 := meta_conj_pow hk.symm 2 1
    rw [pow_one, one_mul] at h1
    have h2 : a ^ (k ^ 2) = a ^ 1 := by
      have h3 := congrArg (· * (b ^ 2)⁻¹) h1
      simp only [mul_inv_cancel_right] at h3
      rw [pow_one, ← h3, hconj2]
    have hmod := (pow_eq_pow_iff_modEq (x := a)).mp h2
    rw [ha_ord, show 2 ^ 3 = 8 by decide, Nat.ModEq] at hmod
    exact hmod
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    rw [hk1, pow_one] at hk
    have hqb_ord : orderOf (QuotientGroup.mk b : H ⧸ A) = 2 := by
      have hd : orderOf (QuotientGroup.mk b : H ⧸ A) ∣ 2 := hQ_card ▸ orderOf_dvd_natCard _
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
      · exact absurd ((QuotientGroup.eq_one_iff b).mp (orderOf_eq_one_iff.mp h1)) hb
      · exact h2
    have hspan : ∀ x : H, ∃ i j : ℕ, x = a ^ i * b ^ j := by
      intro x
      have htop : Subgroup.zpowers (QuotientGroup.mk b : H ⧸ A) = ⊤ :=
        (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hqb_ord, hQ_card])
      have hqp : (QuotientGroup.mk b : H ⧸ A) ^ 2 = 1 := by rw [← hqb_ord, pow_orderOf_eq_one]
      obtain ⟨j, _, hj⟩ := mem_zpowers_nat_pow (by decide : 0 < 2) hqp (htop.symm ▸ Subgroup.mem_top (QuotientGroup.mk x))
      have hx_mem : x * (b ^ j)⁻¹ ∈ A := by
        apply (QuotientGroup.eq_one_iff _).mp
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hj, mul_inv_cancel]
      obtain ⟨i, _, hi⟩ := mem_zpowers_nat_pow (by decide : 0 < 8) ha8 hx_mem
      exact ⟨i, j, by rw [hi]; group⟩
    obtain ⟨u, v, huv⟩ := hnonab
    obtain ⟨i₁, j₁, rfl⟩ := hspan u
    obtain ⟨i₂, j₂, rfl⟩ := hspan v
    apply huv
    have hcp : ∀ n m : ℕ, b ^ n * a ^ m = a ^ m * b ^ n := fun n m => by
      have h := meta_conj_pow (a := a) (b := b) (k := 1) (by rw [pow_one]; exact hk.symm) n m
      simpa using h
    calc (a ^ i₁ * b ^ j₁) * (a ^ i₂ * b ^ j₂)
        = a ^ i₁ * (b ^ j₁ * a ^ i₂) * b ^ j₂ := by group
      _ = a ^ i₁ * (a ^ i₂ * b ^ j₁) * b ^ j₂ := by rw [hcp]
      _ = a ^ (i₁ + i₂) * b ^ (j₁ + j₂) := by rw [pow_add, pow_add]; group
      _ = a ^ (i₂ + i₁) * b ^ (j₂ + j₁) := by rw [add_comm i₁, add_comm j₁]
      _ = a ^ i₂ * (a ^ i₁ * b ^ j₂) * b ^ j₁ := by rw [pow_add, pow_add]; group
      _ = a ^ i₂ * (b ^ j₂ * a ^ i₁) * b ^ j₁ := by rw [← hcp]
      _ = (a ^ i₂ * b ^ j₂) * (a ^ i₁ * b ^ j₁) := by group
  have hrk : (r * k) % 8 = r % 8 := by
    have hcomm_r : b * a ^ r * b⁻¹ = a ^ r := by
      rw [hr, ← pow_succ', pow_succ, mul_inv_cancel_right]
    have h1 := meta_conj_pow hk.symm 1 r
    rw [pow_one, pow_one] at h1
    have h2 : a ^ (r * k) = a ^ r := by
      have := congrArg (· * b⁻¹) h1
      simp only [mul_inv_cancel_right] at this
      rw [← this, hcomm_r]
    have hmod := (pow_eq_pow_iff_modEq (x := a)).mp h2
    rw [ha_ord, show 2 ^ 3 = 8 by decide, Nat.ModEq] at hmod
    exact hmod
  have hshift_not : ∀ t : ℕ, a ^ t * b ∉ A := fun t hmem => hb (by
    have : b = (a ^ t)⁻¹ * (a ^ t * b) := by group
    rw [this]; exact A.mul_mem (A.inv_mem (A.pow_mem (Subgroup.mem_zpowers a) t)) hmem)
  have hshift_conj : ∀ t : ℕ, (a ^ t * b) * a * (a ^ t * b)⁻¹ = a ^ k := fun t => by
    calc (a ^ t * b) * a * (a ^ t * b)⁻¹ = a ^ t * (b * a * b⁻¹) * (a ^ t)⁻¹ := by group
      _ = a ^ t * a ^ k * (a ^ t)⁻¹ := by rw [hk]
      _ = a ^ k := by rw [← pow_add, add_comm t k, pow_add, mul_inv_cancel_right]
  have hshift_sq : ∀ t : ℕ, (a ^ t * b) ^ 2 = a ^ ((t + t * k + r) % 8) := fun t => by
    have h1 := meta_conj_pow hk.symm 1 t
    rw [pow_one, pow_one] at h1
    calc (a ^ t * b) ^ 2 = a ^ t * (b * a ^ t) * b := by rw [sq]; group
      _ = a ^ t * (a ^ (t * k) * b) * b := by rw [h1]
      _ = a ^ t * a ^ (t * k) * b ^ 2 := by rw [sq]; group
      _ = a ^ (t + t * k + r) := by rw [← hr, pow_add, pow_add]
      _ = a ^ ((t + t * k + r) % 8) := ha_mod _
  have hv3 : (3 : ZMod (2 ^ 3)).val = 3 := by decide
  have hv5 : (5 : ZMod (2 ^ 3)).val = 5 := by decide
  have hv7 : (7 : ZMod (2 ^ 3)).val = 7 := by decide
  have hv4 : (4 : ZMod (2 ^ 3)).val = 4 := by decide
  have hv0 : (0 : ZMod (2 ^ 3)).val = 0 := by decide
  have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 := by interval_cases k <;> simp_all
  rcases hk_cases with rfl | rfl | rfl
  · -- k = 3: r ∈ {0, 4}
    right; right; right
    have hr04 : r = 0 ∨ r = 4 := by interval_cases r <;> simp_all
    rcases hr04 with rfl | rfl
    · exact ⟨a, b, ha_ord, hb, by rw [hv3]; exact hk.symm, by rw [hv0]; exact hr.symm⟩
    · exact ⟨a, a ^ 1 * b, ha_ord, hshift_not 1, by rw [hv3]; exact hshift_conj 1, by rw [hv0]; exact hshift_sq 1⟩
  · -- k = 5: r ∈ {0, 2, 4, 6}, pick t ∈ {0, 1, 2, 3} with (6*t + r) % 8 = 0
    left
    have hr_ev : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 := by interval_cases r <;> simp_all
    rcases hr_ev with rfl | rfl | rfl | rfl
    · exact ⟨a, b, ha_ord, hb, by rw [hv5]; exact hk.symm, by rw [hv0]; exact hr.symm⟩
    · exact ⟨a, a ^ 1 * b, ha_ord, hshift_not 1, by rw [hv5]; exact hshift_conj 1, by rw [hv0]; exact hshift_sq 1⟩
    · exact ⟨a, a ^ 2 * b, ha_ord, hshift_not 2, by rw [hv5]; exact hshift_conj 2, by rw [hv0]; exact hshift_sq 2⟩
    · exact ⟨a, a ^ 3 * b, ha_ord, hshift_not 3, by rw [hv5]; exact hshift_conj 3, by rw [hv0]; exact hshift_sq 3⟩
  · -- k = 7: r ∈ {0, 4}
    have hr04 : r = 0 ∨ r = 4 := by interval_cases r <;> simp_all
    rcases hr04 with rfl | rfl
    · right; left
      exact ⟨a, b, ha_ord, hb, by rw [hv7]; exact hk.symm, by rw [hv0]; exact hr.symm⟩
    · right; right; left
      exact ⟨a, b, ha_ord, hb, by rw [hv7]; exact hk.symm, by rw [hv4]; exact hr.symm⟩

/-! ### Section 4: Nonabelian groups of order `p ^ 4` with `|Z(H)| = p ^ 2` -/

private def HasC4CenterPres (p : ℕ) (H : Type) [Group H] : Prop :=
  ∃ (x y c : H),
    c ∈ Subgroup.center H ∧
    orderOf c = p ^ 2 ∧
    x * y * x⁻¹ * y⁻¹ = c ^ p ∧
    x ^ p = 1 ∧
    y ^ p = 1

private lemma iso_of_hasC4CenterPres {p : ℕ} [hp : Fact p.Prime]
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (hc₁ : Nat.card H₁ = p ^ 4) (hc₂ : Nat.card H₂ = p ^ 4)
    (h₁ : HasC4CenterPres p H₁) (h₂ : HasC4CenterPres p H₂) :
    Nonempty (H₁ ≃* H₂) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have : Finite H₁ := Nat.finite_of_card_ne_zero (by rw [hc₁]; exact pow_ne_zero 4 hp.out.ne_zero)
  have : Finite H₂ := Nat.finite_of_card_ne_zero (by rw [hc₂]; exact pow_ne_zero 4 hp.out.ne_zero)
  let mulC4 : (Fin p × Fin p × Fin (p ^ 2)) → (Fin p × Fin p × Fin (p ^ 2)) → (Fin p × Fin p × Fin (p ^ 2)) :=
    fun t₁ t₂ =>
      let ri := (t₁.1.val + t₂.1.val) % p
      let rj := (t₁.2.1.val + t₂.2.1.val) % p
      let nk := (t₁.2.2.val + t₂.2.2.val + ((-( (t₂.1.val * t₁.2.1.val : ℕ) : ZMod p)).val) * p) % p ^ 2
      (⟨ri, Nat.mod_lt _ hp.out.pos⟩, ⟨rj, Nat.mod_lt _ hp.out.pos⟩, ⟨nk, Nat.mod_lt _ (pow_pos hp.out.pos 2)⟩)
  have hparam : ∀ {H : Type} [Group H] [Finite H] (hcard : Nat.card H = p ^ 4)
      (x y c : H), c ∈ Subgroup.center H → orderOf c = p ^ 2 →
      x * y * x⁻¹ * y⁻¹ = c ^ p → x ^ p = 1 → y ^ p = 1 →
      let eval : Fin p × Fin p × Fin (p ^ 2) → H := fun t => x ^ t.1.val * y ^ t.2.1.val * c ^ t.2.2.val
      Function.Bijective eval ∧ ∀ t₁ t₂, eval (mulC4 t₁ t₂) = eval t₁ * eval t₂ := by
    intro H _ _ hcard x y c hc hoc hcomm hxp hyp
    let z : H := c ^ p
    have hz : z ∈ Subgroup.center H := Subgroup.pow_mem _ hc p
    have hoz : orderOf z = p := by
      dsimp [z]
      rw [orderOf_pow, hoc]
      have hgcd : Nat.gcd (p ^ 2) p = p := Nat.gcd_eq_right (dvd_pow_self p (by decide))
      rw [hgcd, sq, Nat.mul_div_cancel _ hp.out.pos]
    have hcp2 : c ^ (p ^ 2) = 1 := by rw [← hoc, pow_orderOf_eq_one]
    have hzp : z ^ p = 1 := by rw [← hoz, pow_orderOf_eq_one]
    have hc_mod : ∀ m : ℕ, c ^ m = c ^ (m % p ^ 2) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m (p ^ 2), pow_add, pow_mul, hcp2, one_pow, one_mul]
    have hx_mod : ∀ m : ℕ, x ^ m = x ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hxp, one_pow, one_mul]
    have hy_mod : ∀ m : ℕ, y ^ m = y ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hyp, one_pow, one_mul]
    have hcc : ∀ (g : H) (n : ℕ), c ^ n * g = g * c ^ n := fun g n =>
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hc n) g).symm
    have hzc : ∀ (g : H) (n : ℕ), z ^ n * g = g * z ^ n := fun g n =>
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz n) g).symm
    have hzc_inv : ∀ (g : H) (n : ℕ), z⁻¹ ^ n * g = g * z⁻¹ ^ n := fun g n =>
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (Subgroup.inv_mem _ hz) n) g).symm
    have hz_inv : ∀ m : ℕ, z⁻¹ ^ m = z ^ (-(m : ZMod p)).val := fun m => by
      apply mul_left_cancel (a := z ^ m)
      rw [pow_mul_inv_pow_eq_one, ← pow_add]
      have hd : p ∣ m + (-(m : ZMod p)).val := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
      obtain ⟨q, hq⟩ := hd
      rw [hq, pow_mul, hzp, one_pow]
    let eval : Fin p × Fin p × Fin (p ^ 2) → H := fun t => x ^ t.1.val * y ^ t.2.1.val * c ^ t.2.2.val
    have hinj : Function.Injective eval := by
      intro t₁ t₂ ht
      have hconj_x : ∀ t : Fin p × Fin p × Fin (p ^ 2), x * eval t * x⁻¹ = eval t * z ^ t.2.1.val := fun t => by
        dsimp [eval]
        have hc1 := central_comm_pow_right hz hcomm t.2.1.val
        have hxp' : x * x ^ t.1.val * x⁻¹ = x ^ t.1.val := by
          rw [← pow_succ', pow_succ, mul_inv_cancel_right]
        calc x * (x ^ t.1.val * y ^ t.2.1.val * c ^ t.2.2.val) * x⁻¹
            = (x * x ^ t.1.val * x⁻¹) * (x * y ^ t.2.1.val * x⁻¹) * (x * c ^ t.2.2.val * x⁻¹) := by group
          _ = x ^ t.1.val * (y ^ t.2.1.val * z ^ t.2.1.val) * (c ^ t.2.2.val * x * x⁻¹) := by
                rw [hxp', hc1, ← hcc x t.2.2.val]
          _ = x ^ t.1.val * y ^ t.2.1.val * (z ^ t.2.1.val * c ^ t.2.2.val) := by
                rw [mul_inv_cancel_right]; group
          _ = x ^ t.1.val * y ^ t.2.1.val * c ^ t.2.2.val * z ^ t.2.1.val := by
                rw [hzc (c ^ t.2.2.val) t.2.1.val]; group
      have hj_pow : z ^ t₁.2.1.val = z ^ t₂.2.1.val := by
        have h1 := hconj_x t₁; have h2 := hconj_x t₂; rw [ht] at h1
        exact mul_left_cancel (h1.symm.trans h2)
      have hj : t₁.2.1 = t₂.2.1 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hj_pow
        rw [hoz, Nat.ModEq, Nat.mod_eq_of_lt t₁.2.1.isLt, Nat.mod_eq_of_lt t₂.2.1.isLt] at hmod
        exact hmod)
      have hconj_y : ∀ t : Fin p × Fin p × Fin (p ^ 2), y * eval t * y⁻¹ = eval t * z⁻¹ ^ t.1.val := fun t => by
        dsimp [eval]
        have hc1 := central_comm_pow_left hz hcomm t.1.val
        have hyp' : y * y ^ t.2.1.val * y⁻¹ = y ^ t.2.1.val := by
          rw [← pow_succ', pow_succ, mul_inv_cancel_right]
        calc y * (x ^ t.1.val * y ^ t.2.1.val * c ^ t.2.2.val) * y⁻¹
            = (y * x ^ t.1.val * y⁻¹) * (y * y ^ t.2.1.val * y⁻¹) * (y * c ^ t.2.2.val * y⁻¹) := by group
          _ = (x ^ t.1.val * z⁻¹ ^ t.1.val) * y ^ t.2.1.val * (c ^ t.2.2.val * y * y⁻¹) := by
                rw [hc1, hyp', ← hcc y t.2.2.val]
          _ = x ^ t.1.val * (z⁻¹ ^ t.1.val * (y ^ t.2.1.val * c ^ t.2.2.val)) := by
                rw [mul_inv_cancel_right]; group
          _ = x ^ t.1.val * y ^ t.2.1.val * c ^ t.2.2.val * z⁻¹ ^ t.1.val := by
                rw [hzc_inv (y ^ t.2.1.val * c ^ t.2.2.val) t.1.val]; group
      have hi_pow : z⁻¹ ^ t₁.1.val = z⁻¹ ^ t₂.1.val := by
        have h1 := hconj_y t₁; have h2 := hconj_y t₂; rw [ht] at h1
        exact mul_left_cancel (h1.symm.trans h2)
      have hi : t₁.1 = t₂.1 := Fin.ext (by
        have hinv : z ^ t₁.1.val = z ^ t₂.1.val := by
          have := congrArg Inv.inv hi_pow; simpa [inv_pow] using this
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hinv
        rw [hoz, Nat.ModEq, Nat.mod_eq_of_lt t₁.1.isLt, Nat.mod_eq_of_lt t₂.1.isLt] at hmod
        exact hmod)
      have hk_pow : c ^ t₁.2.2.val = c ^ t₂.2.2.val := by
        dsimp [eval] at ht; rw [hi, hj] at ht; exact mul_left_cancel ht
      have hk : t₁.2.2 = t₂.2.2 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := c)).mp hk_pow
        rw [hoc, Nat.ModEq, Nat.mod_eq_of_lt t₁.2.2.isLt, Nat.mod_eq_of_lt t₂.2.2.isLt] at hmod
        exact hmod)
      exact Prod.ext hi (Prod.ext hj hk)
    have hcard_dom : Nat.card (Fin p × Fin p × Fin (p ^ 2)) = p ^ 4 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring
    have hbij := bijective_of_injective_of_natCard_eq hinj (hcard_dom.trans hcard.symm)
    refine ⟨hbij, fun t₁ t₂ => ?_⟩
    dsimp [eval, mulC4]
    set i := t₁.1.val; set j := t₁.2.1.val; set k := t₁.2.2.val
    set i' := t₂.1.val; set j' := t₂.2.1.val; set k' := t₂.2.2.val
    calc
      x ^ ((i + i') % p) * y ^ ((j + j') % p) *
          c ^ ((k + k' + (-( (i' * j : ℕ) : ZMod p)).val * p) % p ^ 2)
          = x ^ (i + i') * y ^ (j + j') * c ^ (k + k' + (-( (i' * j : ℕ) : ZMod p)).val * p) := by
              rw [← hx_mod, ← hy_mod, ← hc_mod]
      _ = x ^ (i + i') * y ^ (j + j') * (z ^ (-( (i' * j : ℕ) : ZMod p)).val * c ^ k * c ^ k') := by
            have hpow : c ^ (k + k' + (-( (i' * j : ℕ) : ZMod p)).val * p) =
                z ^ (-( (i' * j : ℕ) : ZMod p)).val * c ^ k * c ^ k' := by
              dsimp [z]
              rw [← pow_mul, mul_comm p, ← pow_add, ← pow_add]; congr 1; omega
            rw [hpow]
      _ = x ^ (i + i') * y ^ (j + j') * (z⁻¹ ^ (i' * j) * c ^ k * c ^ k') := by rw [hz_inv (i' * j)]
      _ = (x ^ i * x ^ i') * y ^ j * (y ^ j' * z⁻¹ ^ (i' * j)) * (c ^ k * c ^ k') := by
            rw [pow_add, pow_add]; group
      _ = (x ^ i * x ^ i') * y ^ j * (z⁻¹ ^ (i' * j) * y ^ j') * (c ^ k * c ^ k') := by
            rw [← hzc_inv (y ^ j') (i' * j)]
      _ = x ^ i * (x ^ i' * y ^ j * z⁻¹ ^ (i' * j)) * y ^ j' * (c ^ k * c ^ k') := by group
      _ = x ^ i * (y ^ j * x ^ i') * y ^ j' * (c ^ k * c ^ k') := by
            rw [← central_comm_pow_both hz hcomm i' j]
      _ = x ^ i * y ^ j * (c ^ k * (x ^ i' * y ^ j')) * c ^ k' := by
            rw [hcc (x ^ i' * y ^ j') k]; group
      _ = (x ^ i * y ^ j * c ^ k) * (x ^ i' * y ^ j' * c ^ k') := by group
  obtain ⟨x₁, y₁, c₁, hc₁', ho₁, hcm₁, hx₁, hy₁⟩ := h₁
  obtain ⟨x₂, y₂, c₂, hc₂', ho₂, hcm₂, hx₂, hy₂⟩ := h₂
  obtain ⟨hbij₁, hmul₁⟩ := hparam hc₁ x₁ y₁ c₁ hc₁' ho₁ hcm₁ hx₁ hy₁
  obtain ⟨hbij₂, hmul₂⟩ := hparam hc₂ x₂ y₂ c₂ hc₂' ho₂ hcm₂ hx₂ hy₂
  let e₁ := Equiv.ofBijective _ hbij₁
  let e₂ := Equiv.ofBijective _ hbij₂
  refine ⟨{
    toEquiv := e₁.symm.trans e₂
    map_mul' := fun u v => by
      obtain ⟨t₁, rfl⟩ := e₁.surjective u
      obtain ⟨t₂, rfl⟩ := e₁.surjective v
      have h1 : e₁ t₁ * e₁ t₂ = e₁ (mulC4 t₁ t₂) := (hmul₁ t₁ t₂).symm
      change e₂ (e₁.symm (e₁ t₁ * e₁ t₂)) = e₂ (e₁.symm (e₁ t₁)) * e₂ (e₁.symm (e₁ t₂))
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hmul₂ t₁ t₂ }⟩

private def HasElemCenterPres (p : ℕ) (a₁ a₂ b₁ b₂ : ZMod p) (H : Type) [Group H] : Prop :=
  ∃ (x y z w : H),
    z ∈ Subgroup.center H ∧
    w ∈ Subgroup.center H ∧
    orderOf z = p ∧
    orderOf w = p ∧
    w ∉ Subgroup.zpowers z ∧
    x * y * x⁻¹ * y⁻¹ = z ∧
    x ^ p = z ^ a₁.val * w ^ a₂.val ∧
    y ^ p = z ^ b₁.val * w ^ b₂.val

private lemma iso_of_hasElemCenterPres {p : ℕ} [hp : Fact p.Prime] {a₁ a₂ b₁ b₂ : ZMod p}
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (hc₁ : Nat.card H₁ = p ^ 4) (hc₂ : Nat.card H₂ = p ^ 4)
    (h₁ : HasElemCenterPres p a₁ a₂ b₁ b₂ H₁) (h₂ : HasElemCenterPres p a₁ a₂ b₁ b₂ H₂) :
    Nonempty (H₁ ≃* H₂) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H₁ := Nat.finite_of_card_ne_zero (by rw [hc₁]; exact pow_ne_zero 4 hp.out.ne_zero)
  have : Finite H₂ := Nat.finite_of_card_ne_zero (by rw [hc₂]; exact pow_ne_zero 4 hp.out.ne_zero)
  let mulE : (Fin p × Fin p × Fin p × Fin p) → (Fin p × Fin p × Fin p × Fin p) →
      (Fin p × Fin p × Fin p × Fin p) :=
    fun t₁ t₂ =>
      let qi := (t₁.1.val + t₂.1.val) / p
      let ri := (t₁.1.val + t₂.1.val) % p
      let qj := (t₁.2.1.val + t₂.2.1.val) / p
      let rj := (t₁.2.1.val + t₂.2.1.val) % p
      let rk : ZMod p := (qi : ZMod p) * a₁ + (qj : ZMod p) * b₁ +
        (t₁.2.2.1.val : ZMod p) + (t₂.2.2.1.val : ZMod p) - (t₂.1.val : ZMod p) * (t₁.2.1.val : ZMod p)
      let rl : ZMod p := (qi : ZMod p) * a₂ + (qj : ZMod p) * b₂ +
        (t₁.2.2.2.val : ZMod p) + (t₂.2.2.2.val : ZMod p)
      (⟨ri, Nat.mod_lt _ hp.out.pos⟩, ⟨rj, Nat.mod_lt _ hp.out.pos⟩,
       ⟨rk.val, ZMod.val_lt rk⟩, ⟨rl.val, ZMod.val_lt rl⟩)
  have hparam : ∀ {H : Type} [Group H] [Finite H] (hcard : Nat.card H = p ^ 4)
      (x y z w : H), z ∈ Subgroup.center H → w ∈ Subgroup.center H →
      orderOf z = p → orderOf w = p → w ∉ Subgroup.zpowers z →
      x * y * x⁻¹ * y⁻¹ = z → x ^ p = z ^ a₁.val * w ^ a₂.val → y ^ p = z ^ b₁.val * w ^ b₂.val →
      let eval : Fin p × Fin p × Fin p × Fin p → H :=
        fun t => x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.1.val * w ^ t.2.2.2.val
      Function.Bijective eval ∧ ∀ t₁ t₂, eval (mulE t₁ t₂) = eval t₁ * eval t₂ := by
    intro H _ _ hcard x y z w hz hw hoz how hwnot hcomm hxp hyp
    have hzp : z ^ p = 1 := by rw [← hoz, pow_orderOf_eq_one]
    have hwp : w ^ p = 1 := by rw [← how, pow_orderOf_eq_one]
    have hzc : ∀ (g : H) (n : ℕ), z ^ n * g = g * z ^ n := fun g n =>
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz n) g).symm
    have hwc : ∀ (g : H) (n : ℕ), w ^ n * g = g * w ^ n := fun g n =>
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hw n) g).symm
    have hzc_inv : ∀ (g : H) (n : ℕ), z⁻¹ ^ n * g = g * z⁻¹ ^ n := fun g n =>
      (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (Subgroup.inv_mem _ hz) n) g).symm
    have hz_mod : ∀ m : ℕ, z ^ m = z ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hzp, one_pow, one_mul]
    have hw_mod : ∀ m : ℕ, w ^ m = w ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hwp, one_pow, one_mul]
    have hz_zmod : ∀ (m : ℕ) (c : ZMod p), (m : ZMod p) = c → z ^ m = z ^ c.val := fun m c hm => by
      rw [hz_mod m]; congr 1
      have h1 := congrArg ZMod.val hm
      rw [ZMod.val_natCast] at h1; exact h1
    have hw_zmod : ∀ (m : ℕ) (c : ZMod p), (m : ZMod p) = c → w ^ m = w ^ c.val := fun m c hm => by
      rw [hw_mod m]; congr 1
      have h1 := congrArg ZMod.val hm
      rw [ZMod.val_natCast] at h1; exact h1
    have hz_inv : ∀ m : ℕ, z⁻¹ ^ m = z ^ (-(m : ZMod p)).val := fun m => by
      apply mul_left_cancel (a := z ^ m)
      rw [pow_mul_inv_pow_eq_one, ← pow_add]
      have hd : p ∣ m + (-(m : ZMod p)).val := by
        rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
      obtain ⟨q, hq⟩ := hd
      rw [hq, pow_mul, hzp, one_pow]
    let eval : Fin p × Fin p × Fin p × Fin p → H :=
      fun t => x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.1.val * w ^ t.2.2.2.val
    have hinj : Function.Injective eval := by
      intro t₁ t₂ ht
      have hconj_x : ∀ t : Fin p × Fin p × Fin p × Fin p, x * eval t * x⁻¹ = eval t * z ^ t.2.1.val := fun t => by
        dsimp [eval]
        have hc1 := central_comm_pow_right hz hcomm t.2.1.val
        have hxp' : x * x ^ t.1.val * x⁻¹ = x ^ t.1.val := by
          rw [← pow_succ', pow_succ, mul_inv_cancel_right]
        calc x * (x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.1.val * w ^ t.2.2.2.val) * x⁻¹
            = (x * x ^ t.1.val * x⁻¹) * (x * y ^ t.2.1.val * x⁻¹) *
              (x * z ^ t.2.2.1.val * x⁻¹) * (x * w ^ t.2.2.2.val * x⁻¹) := by group
          _ = x ^ t.1.val * (y ^ t.2.1.val * z ^ t.2.1.val) *
              (z ^ t.2.2.1.val * x * x⁻¹) * (w ^ t.2.2.2.val * x * x⁻¹) := by
                rw [hxp', hc1, ← hzc x t.2.2.1.val, ← hwc x t.2.2.2.val]
          _ = x ^ t.1.val * y ^ t.2.1.val * (z ^ t.2.1.val * (z ^ t.2.2.1.val * w ^ t.2.2.2.val)) := by
                rw [mul_inv_cancel_right, mul_inv_cancel_right]; group
          _ = x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.1.val * w ^ t.2.2.2.val * z ^ t.2.1.val := by
                rw [hzc (z ^ t.2.2.1.val * w ^ t.2.2.2.val) t.2.1.val]; group
      have hj_pow : z ^ t₁.2.1.val = z ^ t₂.2.1.val := by
        have h1 := hconj_x t₁; have h2 := hconj_x t₂; rw [ht] at h1
        exact mul_left_cancel (h1.symm.trans h2)
      have hj : t₁.2.1 = t₂.2.1 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hj_pow
        rw [hoz, Nat.ModEq, Nat.mod_eq_of_lt t₁.2.1.isLt, Nat.mod_eq_of_lt t₂.2.1.isLt] at hmod
        exact hmod)
      have hconj_y : ∀ t : Fin p × Fin p × Fin p × Fin p, y * eval t * y⁻¹ = eval t * z⁻¹ ^ t.1.val := fun t => by
        dsimp [eval]
        have hc1 := central_comm_pow_left hz hcomm t.1.val
        have hyp' : y * y ^ t.2.1.val * y⁻¹ = y ^ t.2.1.val := by
          rw [← pow_succ', pow_succ, mul_inv_cancel_right]
        calc y * (x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.1.val * w ^ t.2.2.2.val) * y⁻¹
            = (y * x ^ t.1.val * y⁻¹) * (y * y ^ t.2.1.val * y⁻¹) *
              (y * z ^ t.2.2.1.val * y⁻¹) * (y * w ^ t.2.2.2.val * y⁻¹) := by group
          _ = (x ^ t.1.val * z⁻¹ ^ t.1.val) * y ^ t.2.1.val *
              (z ^ t.2.2.1.val * y * y⁻¹) * (w ^ t.2.2.2.val * y * y⁻¹) := by
                rw [hc1, hyp', ← hzc y t.2.2.1.val, ← hwc y t.2.2.2.val]
          _ = x ^ t.1.val * (z⁻¹ ^ t.1.val * (y ^ t.2.1.val * z ^ t.2.2.1.val * w ^ t.2.2.2.val)) := by
                rw [mul_inv_cancel_right, mul_inv_cancel_right]; group
          _ = x ^ t.1.val * y ^ t.2.1.val * z ^ t.2.2.1.val * w ^ t.2.2.2.val * z⁻¹ ^ t.1.val := by
                rw [hzc_inv (y ^ t.2.1.val * z ^ t.2.2.1.val * w ^ t.2.2.2.val) t.1.val]; group
      have hi_pow : z⁻¹ ^ t₁.1.val = z⁻¹ ^ t₂.1.val := by
        have h1 := hconj_y t₁; have h2 := hconj_y t₂; rw [ht] at h1
        exact mul_left_cancel (h1.symm.trans h2)
      have hi : t₁.1 = t₂.1 := Fin.ext (by
        have hinv : z ^ t₁.1.val = z ^ t₂.1.val := by
          have := congrArg Inv.inv hi_pow; simpa [inv_pow] using this
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hinv
        rw [hoz, Nat.ModEq, Nat.mod_eq_of_lt t₁.1.isLt, Nat.mod_eq_of_lt t₂.1.isLt] at hmod
        exact hmod)
      have hzw : z ^ t₁.2.2.1.val * w ^ t₁.2.2.2.val = z ^ t₂.2.2.1.val * w ^ t₂.2.2.2.val := by
        dsimp [eval] at ht
        rw [hi, hj, mul_assoc (x ^ t₂.1.val * y ^ t₂.2.1.val),
            mul_assoc (x ^ t₂.1.val * y ^ t₂.2.1.val)] at ht
        exact mul_left_cancel ht
      have hl : t₁.2.2.2 = t₂.2.2.2 := Fin.ext (by
        by_contra hne
        have hdiff_mem : w ^ ((t₁.2.2.2.val : ZMod p) - (t₂.2.2.2.val : ZMod p)).val ∈ Subgroup.zpowers z := by
          let d : ZMod p := (t₁.2.2.2.val : ZMod p) - (t₂.2.2.2.val : ZMod p)
          have hd_eq : w ^ d.val = w ^ t₁.2.2.2.val * (w ^ t₂.2.2.2.val)⁻¹ := by
            apply mul_right_cancel (b := w ^ t₂.2.2.2.val)
            rw [mul_assoc, inv_mul_cancel, mul_one, ← pow_add, ← ZMod.val_natCast_of_lt t₁.2.2.2.isLt]
            exact hw_zmod _ _ (by push_cast; simp [d])
          rw [hd_eq]
          have hweq : w ^ t₁.2.2.2.val * (w ^ t₂.2.2.2.val)⁻¹ = (z ^ t₁.2.2.1.val)⁻¹ * z ^ t₂.2.2.1.val := by
            calc w ^ t₁.2.2.2.val * (w ^ t₂.2.2.2.val)⁻¹
                = (z ^ t₁.2.2.1.val)⁻¹ * (z ^ t₁.2.2.1.val * w ^ t₁.2.2.2.val) * (w ^ t₂.2.2.2.val)⁻¹ := by group
              _ = (z ^ t₁.2.2.1.val)⁻¹ * (z ^ t₂.2.2.1.val * w ^ t₂.2.2.2.val) * (w ^ t₂.2.2.2.val)⁻¹ := by rw [hzw]
              _ = (z ^ t₁.2.2.1.val)⁻¹ * z ^ t₂.2.2.1.val := by group
          rw [hweq]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _))
            (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _)
        let d : ZMod p := (t₁.2.2.2.val : ZMod p) - (t₂.2.2.2.val : ZMod p)
        have hd0 : d ≠ 0 := by
          intro h0
          have h1 : (t₁.2.2.2.val : ZMod p) = (t₂.2.2.2.val : ZMod p) := sub_eq_zero.mp h0
          have h2 := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt t₁.2.2.2.isLt, ZMod.val_natCast_of_lt t₂.2.2.2.isLt] at h2
          exact hne h2
        let c : ℕ := (d⁻¹).val
        have hcd : (c * d.val) % p = 1 := by
          have h1 := congrArg ZMod.val (inv_mul_cancel₀ hd0)
          rw [ZMod.val_mul, ZMod.val_one] at h1; exact h1
        have hw_eq : w = (w ^ d.val) ^ c := by
          rw [← pow_mul, mul_comm, hw_mod, hcd, pow_one]
        exact hwnot (hw_eq ▸ Subgroup.pow_mem _ hdiff_mem c))
      rw [hl] at hzw
      have hk_pow : z ^ t₁.2.2.1.val = z ^ t₂.2.2.1.val := mul_right_cancel hzw
      have hk : t₁.2.2.1 = t₂.2.2.1 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hk_pow
        rw [hoz, Nat.ModEq, Nat.mod_eq_of_lt t₁.2.2.1.isLt, Nat.mod_eq_of_lt t₂.2.2.1.isLt] at hmod
        exact hmod)
      exact Prod.ext hi (Prod.ext hj (Prod.ext hk hl))
    have hcard_dom : Nat.card (Fin p × Fin p × Fin p × Fin p) = p ^ 4 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring
    have hbij := bijective_of_injective_of_natCard_eq hinj (hcard_dom.trans hcard.symm)
    refine ⟨hbij, fun t₁ t₂ => ?_⟩
    dsimp [eval, mulE]
    set i := t₁.1.val; set j := t₁.2.1.val; set k := t₁.2.2.1.val; set l := t₁.2.2.2.val
    set i' := t₂.1.val; set j' := t₂.2.1.val; set k' := t₂.2.2.1.val; set l' := t₂.2.2.2.val
    set qi := (i + i') / p; set ri := (i + i') % p
    set qj := (j + j') / p; set rj := (j + j') % p
    have hzw_comm : ∀ m n : ℕ, z ^ m * w ^ n = w ^ n * z ^ m := fun m n => hzc (w ^ n) m
    have hmul_pow_zw : ∀ (u v q : ℕ), (z ^ u * w ^ v) ^ q = z ^ (q * u) * w ^ (q * v) := fun u v q => by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [pow_succ, ih]
        calc z ^ (q * u) * w ^ (q * v) * (z ^ u * w ^ v)
            = z ^ (q * u) * (w ^ (q * v) * z ^ u) * w ^ v := by group
          _ = z ^ (q * u) * (z ^ u * w ^ (q * v)) * w ^ v := by rw [← hzw_comm]
          _ = z ^ ((q + 1) * u) * w ^ ((q + 1) * v) := by
                rw [add_mul, one_mul, add_mul, one_mul, pow_add, pow_add]; group
    have hxi : x ^ (i + i') = x ^ ri * z ^ (qi * a₁.val) * w ^ (qi * a₂.val) := by
      have hdiv : i + i' = ri + p * qi := by
        have := Nat.div_add_mod (i + i') p; dsimp only [ri, qi]; omega
      rw [hdiv, pow_add, pow_mul, hxp, hmul_pow_zw, mul_assoc]
    have hyj : y ^ (j + j') = y ^ rj * z ^ (qj * b₁.val) * w ^ (qj * b₂.val) := by
      have hdiv : j + j' = rj + p * qj := by
        have := Nat.div_add_mod (j + j') p; dsimp only [rj, qj]; omega
      rw [hdiv, pow_add, pow_mul, hyp, hmul_pow_zw, mul_assoc]
    have hstep : (x ^ i * y ^ j * z ^ k * w ^ l) * (x ^ i' * y ^ j' * z ^ k' * w ^ l') =
        x ^ ri * y ^ rj *
        z ^ (qi * a₁.val + qj * b₁.val + k + k' + (-( (i' * j : ℕ) : ZMod p)).val) *
        w ^ (qi * a₂.val + qj * b₂.val + l + l') := by
      calc (x ^ i * y ^ j * z ^ k * w ^ l) * (x ^ i' * y ^ j' * z ^ k' * w ^ l')
          = x ^ i * y ^ j * z ^ k * (w ^ l * (x ^ i' * y ^ j' * z ^ k')) * w ^ l' := by group
        _ = x ^ i * y ^ j * (z ^ k * (x ^ i' * y ^ j')) * z ^ k' * (w ^ l * w ^ l') := by
              rw [hwc]; group
        _ = x ^ i * (y ^ j * x ^ i') * y ^ j' * (z ^ k * z ^ k') * (w ^ l * w ^ l') := by
              rw [hzc]; group
        _ = x ^ i * (x ^ i' * y ^ j * z⁻¹ ^ (i' * j)) * y ^ j' * (z ^ k * z ^ k') * (w ^ l * w ^ l') := by
              rw [central_comm_pow_both hz hcomm i' j]
        _ = (x ^ i * x ^ i') * y ^ j * (z⁻¹ ^ (i' * j) * y ^ j') * (z ^ k * z ^ k') * (w ^ l * w ^ l') := by group
        _ = (x ^ i * x ^ i') * y ^ j * (y ^ j' * z⁻¹ ^ (i' * j)) * (z ^ k * z ^ k') * (w ^ l * w ^ l') := by
              rw [hzc_inv (y ^ j') (i' * j)]
        _ = x ^ (i + i') * y ^ (j + j') * (z⁻¹ ^ (i' * j) * z ^ k * z ^ k') * (w ^ l * w ^ l') := by
              rw [pow_add, pow_add]; group
        _ = (x ^ ri * z ^ (qi * a₁.val) * w ^ (qi * a₂.val)) *
            (y ^ rj * z ^ (qj * b₁.val) * w ^ (qj * b₂.val)) *
            (z ^ (-( (i' * j : ℕ) : ZMod p)).val * z ^ k * z ^ k') * (w ^ l * w ^ l') := by
              rw [hxi, hyj, hz_inv (i' * j)]
        _ = x ^ ri * z ^ (qi * a₁.val) * (w ^ (qi * a₂.val) * (y ^ rj * z ^ (qj * b₁.val))) *
            w ^ (qj * b₂.val) * (z ^ (-( (i' * j : ℕ) : ZMod p)).val * z ^ k * z ^ k') * (w ^ l * w ^ l') := by group
        _ = x ^ ri * (z ^ (qi * a₁.val) * y ^ rj) * z ^ (qj * b₁.val) *
            ((w ^ (qi * a₂.val) * w ^ (qj * b₂.val)) *
              (z ^ (-( (i' * j : ℕ) : ZMod p)).val * z ^ k * z ^ k')) * (w ^ l * w ^ l') := by
              rw [hwc]; group
        _ = x ^ ri * (y ^ rj * z ^ (qi * a₁.val)) * z ^ (qj * b₁.val) *
            ((z ^ (-( (i' * j : ℕ) : ZMod p)).val * z ^ k * z ^ k') *
              (w ^ (qi * a₂.val) * w ^ (qj * b₂.val))) * (w ^ l * w ^ l') := by
              rw [hzc (y ^ rj) (qi * a₁.val), ← pow_add, hwc]
        _ = x ^ ri * y ^ rj *
            (z ^ (qi * a₁.val) * z ^ (qj * b₁.val) * z ^ k * z ^ k' * z ^ (-( (i' * j : ℕ) : ZMod p)).val) *
            (w ^ (qi * a₂.val) * w ^ (qj * b₂.val) * w ^ l * w ^ l') := by
              have hrot : z ^ (-( (i' * j : ℕ) : ZMod p)).val * z ^ k * z ^ k' =
                  z ^ k * z ^ k' * z ^ (-( (i' * j : ℕ) : ZMod p)).val := by
                rw [mul_assoc, hzc (z ^ k * z ^ k')]
              rw [hrot]; group
        _ = x ^ ri * y ^ rj *
            z ^ (qi * a₁.val + qj * b₁.val + k + k' + (-( (i' * j : ℕ) : ZMod p)).val) *
            w ^ (qi * a₂.val + qj * b₂.val + l + l') := by
              simp only [pow_add, mul_assoc]
    rw [hstep]
    have hz_eq : z ^ (qi * a₁.val + qj * b₁.val + k + k' + (-( (i' * j : ℕ) : ZMod p)).val) =
        z ^ ((qi : ZMod p) * a₁ + (qj : ZMod p) * b₁ + (k : ZMod p) + (k' : ZMod p) -
          (i' : ZMod p) * (j : ZMod p)).val := by
      apply hz_zmod; push_cast; simp only [ZMod.natCast_zmod_val]; ring
    have hw_eq : w ^ (qi * a₂.val + qj * b₂.val + l + l') =
        w ^ ((qi : ZMod p) * a₂ + (qj : ZMod p) * b₂ + (l : ZMod p) + (l' : ZMod p)).val := by
      apply hw_zmod; push_cast; simp only [ZMod.natCast_zmod_val]
    rw [hz_eq, hw_eq]
  obtain ⟨x₁, y₁, z₁, w₁, hz₁, hw₁, hoz₁, how₁, hwn₁, hcm₁, hx₁, hy₁⟩ := h₁
  obtain ⟨x₂, y₂, z₂, w₂, hz₂, hw₂, hoz₂, how₂, hwn₂, hcm₂, hx₂, hy₂⟩ := h₂
  obtain ⟨hbij₁, hmul₁⟩ := hparam hc₁ x₁ y₁ z₁ w₁ hz₁ hw₁ hoz₁ how₁ hwn₁ hcm₁ hx₁ hy₁
  obtain ⟨hbij₂, hmul₂⟩ := hparam hc₂ x₂ y₂ z₂ w₂ hz₂ hw₂ hoz₂ how₂ hwn₂ hcm₂ hx₂ hy₂
  let e₁ := Equiv.ofBijective _ hbij₁
  let e₂ := Equiv.ofBijective _ hbij₂
  refine ⟨{
    toEquiv := e₁.symm.trans e₂
    map_mul' := fun u v => by
      obtain ⟨t₁, rfl⟩ := e₁.surjective u
      obtain ⟨t₂, rfl⟩ := e₁.surjective v
      have h1 : e₁ t₁ * e₁ t₂ = e₁ (mulE t₁ t₂) := (hmul₁ t₁ t₂).symm
      change e₂ (e₁.symm (e₁ t₁ * e₁ t₂)) = e₂ (e₁.symm (e₁ t₁)) * e₂ (e₁.symm (e₁ t₂))
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hmul₂ t₁ t₂ }⟩

private lemma classify_center_p2 {p : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (hcard : Nat.card H = p ^ 4) (hnonab : ∃ u v : H, u * v ≠ v * u)
    (hexp2 : ∀ g : H, g ^ (p ^ 2) = 1) (hzcard : Nat.card (Subgroup.center H) = p ^ 2) :
    HasC4CenterPres p H ∨
    HasElemCenterPres p 0 0 0 0 H ∨
    (p ≠ 2 ∧ HasElemCenterPres p 1 0 0 0 H) ∨
    HasElemCenterPres p 0 1 0 0 H ∨
    (p ≠ 2 ∧ HasElemCenterPres p 1 0 0 1 H) ∨
    (p = 2 ∧ HasElemCenterPres p 1 0 1 0 H) ∨
    (p = 2 ∧ HasElemCenterPres p 0 1 1 0 H) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.out.ne_zero)
  let Z := Subgroup.center H
  have hQ_card : Nat.card (H ⧸ Z) = p ^ 2 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hcard, hzcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) (by rw [← hmul]; ring)
  have hnot_ab : ¬ ∀ x y : H, x * y = y * x := by
    intro h; obtain ⟨u, v, huv⟩ := hnonab; exact huv (h u v)
  have hQ_not_cyc : ¬ IsCyclic (H ⧸ Z) := fun hcyc => hnot_ab (abelian_of_quotient_center_cyclic hcyc)
  have hQ_comm : ∀ a b : H ⧸ Z, a * b = b * a := comm_of_card_prime_sq hQ_card
  have hpow_Z : ∀ g : H, g ^ p ∈ Z := by
    intro g
    have hd : orderOf (QuotientGroup.mk g : H ⧸ Z) ∣ p ^ 2 := hQ_card ▸ orderOf_dvd_natCard _
    obtain ⟨e, he2, hord⟩ := (Nat.dvd_prime_pow hp.out).mp hd
    have hqp : (QuotientGroup.mk g : H ⧸ Z) ^ p = 1 := by
      interval_cases e
      · rw [pow_zero] at hord; rw [orderOf_eq_one_iff.mp hord, one_pow]
      · rw [pow_one] at hord; rw [← hord, pow_orderOf_eq_one]
      · exfalso; apply hQ_not_cyc
        rw [isCyclic_iff_exists_zpowers_eq_top]
        exact ⟨QuotientGroup.mk g, (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hord, hQ_card])⟩
    rw [← QuotientGroup.mk_pow] at hqp
    exact (QuotientGroup.eq_one_iff (g ^ p)).mp hqp
  have hcomm_Z : ∀ x y : H, x * y * x⁻¹ * y⁻¹ ∈ Z := fun x y => by
    apply (QuotientGroup.eq_one_iff _).mp
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hQ_comm (QuotientGroup.mk x) (QuotientGroup.mk y)]; group
  have hcomm_p : ∀ x y : H, (x * y * x⁻¹ * y⁻¹) ^ p = 1 := fun x y => by
    have h1 := central_comm_pow_right (hcomm_Z x y) rfl p
    have h2 : x * y ^ p * x⁻¹ = y ^ p := by
      have hc := Subgroup.mem_center_iff.mp (hpow_Z y) x
      rw [hc, mul_inv_cancel_right]
    rw [h2] at h1
    exact (mul_left_cancel (h1.symm.trans (mul_one _).symm))
  obtain ⟨x₀, y₀, hxy₀⟩ := hnonab
  let z₀ : H := x₀ * y₀ * x₀⁻¹ * y₀⁻¹
  have hz₀_mem : z₀ ∈ Z := hcomm_Z x₀ y₀
  have hz₀_ne1 : z₀ ≠ 1 := by
    intro h1; apply hxy₀
    have h2 : x₀ * y₀ * (y₀ * x₀)⁻¹ = 1 := by simpa [z₀, mul_inv_rev, mul_assoc] using h1
    exact mul_inv_eq_one.mp h2
  have hoz₀ : orderOf z₀ = p := by
    have hd : orderOf z₀ ∣ p := orderOf_dvd_of_pow_eq_one (hcomm_p x₀ y₀)
    rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hz₀_ne1
    · exact hp'
  by_cases hZcyc : IsCyclic Z
  · -- Subcase 1: Z(H) ≃ C_{p^2} -> HasC4CenterPres p H!
    left
    obtain ⟨c₀, hc₀⟩ := hZcyc.exists_generator
    have hc₀_ord : orderOf c₀.1 = p ^ 2 := by
      have h1 : orderOf c₀ = p ^ 2 := by
        rw [← Nat.card_zpowers]
        have htop : Subgroup.zpowers c₀ = ⊤ := eq_top_iff.mpr fun u _ => hc₀ u
        rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hzcard]
      simpa using h1
    have hc₀_p2 : c₀.1 ^ (p ^ 2) = 1 := by rw [← hc₀_ord, pow_orderOf_eq_one]
    have hZ_gen : ∀ g ∈ Z, ∃ k : ℕ, k < p ^ 2 ∧ c₀.1 ^ k = g := fun g hg => by
      have hmem : (⟨g, hg⟩ : Z) ∈ Subgroup.zpowers c₀ := hc₀ ⟨g, hg⟩
      obtain ⟨k, hkt, hk⟩ := mem_zpowers_nat_pow (pow_pos hp.out.pos 2) (Subtype.ext hc₀_p2) hmem
      exact ⟨k, hkt, congrArg Subtype.val hk⟩
    have hpow_div : ∀ g : H, ∃ s : ℕ, g ^ p = c₀.1 ^ (p * s) := fun g => by
      obtain ⟨k, _, hk⟩ := hZ_gen (g ^ p) (hpow_Z g)
      have h1 : c₀.1 ^ (k * p) = 1 := by rw [pow_mul, hk, ← pow_mul, ← sq, hexp2 g]
      have hd : p ^ 2 ∣ k * p := hc₀_ord ▸ orderOf_dvd_of_pow_eq_one h1
      have : p * p ∣ k * p := by simpa [sq] using hd
      obtain ⟨s, hs⟩ := (Nat.mul_dvd_mul_iff_right hp.out.pos).mp this
      exact ⟨s, by rw [← hk, hs]⟩
    obtain ⟨sx, hsx⟩ := hpow_div x₀
    obtain ⟨sy, hsy⟩ := hpow_div y₀
    let x := x₀ * (c₀.1 ^ sx)⁻¹
    let y := y₀ * (c₀.1 ^ sy)⁻¹
    have hcx := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ c₀.2 sx))
    have hcy := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ c₀.2 sy))
    have hxp : x ^ p = 1 := by
      dsimp [x]
      rw [Commute.mul_pow (hcx x₀), hsx, inv_pow, ← pow_mul, mul_comm sx p, mul_inv_cancel]
    have hyp : y ^ p = 1 := by
      dsimp [y]
      rw [Commute.mul_pow (hcy y₀), hsy, inv_pow, ← pow_mul, mul_comm sy p, mul_inv_cancel]
    have hcomm_xy : x * y * x⁻¹ * y⁻¹ = z₀ := by
      have hx_c := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ c₀.2 sx)
      have hy_c := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ c₀.2 sy)
      have hxi_c := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ c₀.2 sx))
      have hyi_c := Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ c₀.2 sy))
      dsimp [x, y, z₀]
      calc (x₀ * (c₀.1 ^ sx)⁻¹) * (y₀ * (c₀.1 ^ sy)⁻¹) * (x₀ * (c₀.1 ^ sx)⁻¹)⁻¹ * (y₀ * (c₀.1 ^ sy)⁻¹)⁻¹
          = x₀ * ((c₀.1 ^ sx)⁻¹ * y₀) * ((c₀.1 ^ sy)⁻¹ * c₀.1 ^ sx) * x₀⁻¹ * c₀.1 ^ sy * y₀⁻¹ := by group
        _ = x₀ * (y₀ * (c₀.1 ^ sx)⁻¹) * (c₀.1 ^ sx * (c₀.1 ^ sy)⁻¹) * x₀⁻¹ * c₀.1 ^ sy * y₀⁻¹ := by
              rw [← hxi_c y₀, ← hyi_c (c₀.1 ^ sx)]
        _ = x₀ * y₀ * ((c₀.1 ^ sy)⁻¹ * x₀⁻¹) * c₀.1 ^ sy * y₀⁻¹ := by group
        _ = x₀ * y₀ * (x₀⁻¹ * (c₀.1 ^ sy)⁻¹) * c₀.1 ^ sy * y₀⁻¹ := by rw [← hyi_c x₀⁻¹]
        _ = x₀ * y₀ * x₀⁻¹ * y₀⁻¹ := by group
    -- z₀ = c₀ ^ (p * u) with p ∤ u; replace c₀ by c = c₀ ^ u!
    obtain ⟨kz, hkz_lt, hkz⟩ := hZ_gen z₀ hz₀_mem
    have hp_dvd_kz : p ∣ kz := by
      have h1 : c₀.1 ^ (kz * p) = 1 := by rw [pow_mul, hkz, ← hoz₀, pow_orderOf_eq_one]
      have hd : p ^ 2 ∣ kz * p := hc₀_ord ▸ orderOf_dvd_of_pow_eq_one h1
      have : p * p ∣ kz * p := by simpa [sq] using hd
      exact (Nat.mul_dvd_mul_iff_right hp.out.pos).mp this
    obtain ⟨u, rfl⟩ := hp_dvd_kz
    have hu_pos : 0 < u := by
      by_contra h0; have hu0 : u = 0 := by omega
      rw [hu0, mul_zero, pow_zero] at hkz; exact hz₀_ne1 hkz.symm
    have hu_lt : u < p := by nlinarith
    have hcop : Nat.Coprime (p ^ 2) u :=
      (hp.out.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hu_pos hd; omega).pow_left 2
    let c : H := c₀.1 ^ u
    have hc_ord : orderOf c = p ^ 2 := by
      dsimp [c]; rw [orderOf_pow, hc₀_ord, hcop.gcd_eq_one, Nat.div_one]
    have hcp_eq : c ^ p = z₀ := by dsimp [c]; rw [← pow_mul, mul_comm u p, hkz]
    exact ⟨x, y, c, Subgroup.pow_mem _ c₀.2 u, hc_ord, hcomm_xy.trans hcp_eq.symm, hxp, hyp⟩
  · -- Subcase 2: Z(H) ≃ C_p × C_p!
    right
    have hZ_exp : ∀ u : Z, u ^ p = 1 := by
      intro u
      have hd : orderOf u ∣ p ^ 2 := hzcard ▸ orderOf_dvd_natCard u
      obtain ⟨e, he2, hord⟩ := (Nat.dvd_prime_pow hp.out).mp hd
      interval_cases e
      · rw [pow_zero] at hord; rw [orderOf_eq_one_iff.mp hord, one_pow]
      · rw [pow_one] at hord; rw [← hord, pow_orderOf_eq_one]
      · exfalso; apply hZcyc
        rw [isCyclic_iff_exists_zpowers_eq_top]
        exact ⟨u, (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hord, hzcard])⟩
    have hZ_not_zpow : ∃ w₀ : H, w₀ ∈ Z ∧ w₀ ∉ Subgroup.zpowers z₀ := by
      by_contra hall; push Not at hall
      have hle : Z ≤ Subgroup.zpowers z₀ := fun u hu => hall u hu
      have hcard_le := Subgroup.card_le_of_le hle
      rw [hzcard, Nat.card_zpowers, hoz₀] at hcard_le
      have hlt : p < p ^ 2 := by have := hp.out.two_le; nlinarith
      omega
    obtain ⟨w₀, hw₀_mem, hw₀_not⟩ := hZ_not_zpow
    have how₀ : orderOf w₀ = p := by
      have hp1 : w₀ ^ p = 1 := congrArg Subtype.val (hZ_exp ⟨w₀, hw₀_mem⟩)
      have hd : orderOf w₀ ∣ p := orderOf_dvd_of_pow_eq_one hp1
      rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
      · exfalso; exact hw₀_not (by rw [orderOf_eq_one_iff.mp h1]; exact Subgroup.one_mem _)
      · exact hp'
    have hZ_decomp : ∀ u ∈ Z, ∃ c₁ c₂ : ZMod p, u = z₀ ^ c₁.val * w₀ ^ c₂.val := by
      let ψ : (Multiplicative (ZMod p) × Multiplicative (ZMod p)) →* Z :=
        { toFun := fun ab =>
            ⟨z₀ ^ (Multiplicative.toAdd ab.1).val * w₀ ^ (Multiplicative.toAdd ab.2).val,
             Z.mul_mem (Z.pow_mem hz₀_mem _) (Z.pow_mem hw₀_mem _)⟩
          map_one' := by ext; simp
          map_mul' := fun u v => by
            ext
            change z₀ ^ (Multiplicative.toAdd u.1 + Multiplicative.toAdd v.1).val *
                w₀ ^ (Multiplicative.toAdd u.2 + Multiplicative.toAdd v.2).val =
              (z₀ ^ (Multiplicative.toAdd u.1).val * w₀ ^ (Multiplicative.toAdd u.2).val) *
              (z₀ ^ (Multiplicative.toAdd v.1).val * w₀ ^ (Multiplicative.toAdd v.2).val)
            have hzp : z₀ ^ p = 1 := by rw [← hoz₀, pow_orderOf_eq_one]
            have hwp : w₀ ^ p = 1 := by rw [← how₀, pow_orderOf_eq_one]
            have hz_mod : ∀ m : ℕ, z₀ ^ m = z₀ ^ (m % p) := fun m => by
              conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hzp, one_pow, one_mul]
            have hw_mod : ∀ m : ℕ, w₀ ^ m = w₀ ^ (m % p) := fun m => by
              conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hwp, one_pow, one_mul]
            rw [ZMod.val_add, ZMod.val_add, ← hz_mod, ← hw_mod, pow_add, pow_add]
            have hzw := (Subgroup.mem_center_iff.mp (Z.pow_mem hw₀_mem (Multiplicative.toAdd u.2).val)
              (z₀ ^ (Multiplicative.toAdd v.1).val)).symm
            calc z₀ ^ (Multiplicative.toAdd u.1).val * z₀ ^ (Multiplicative.toAdd v.1).val *
                  (w₀ ^ (Multiplicative.toAdd u.2).val * w₀ ^ (Multiplicative.toAdd v.2).val)
                = z₀ ^ (Multiplicative.toAdd u.1).val *
                  (z₀ ^ (Multiplicative.toAdd v.1).val * w₀ ^ (Multiplicative.toAdd u.2).val) *
                  w₀ ^ (Multiplicative.toAdd v.2).val := by group
              _ = z₀ ^ (Multiplicative.toAdd u.1).val *
                  (w₀ ^ (Multiplicative.toAdd u.2).val * z₀ ^ (Multiplicative.toAdd v.1).val) *
                  w₀ ^ (Multiplicative.toAdd v.2).val := by rw [← hzw]
              _ = _ := by group }
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_one]
        rintro ⟨u, v⟩ huv
        have hv1 : z₀ ^ (Multiplicative.toAdd u).val * w₀ ^ (Multiplicative.toAdd v).val = 1 :=
          congrArg Subtype.val huv
        have hv0 : (Multiplicative.toAdd v).val = 0 := by
          by_contra hne
          let vz : ZMod p := Multiplicative.toAdd v
          have hvz0 : vz ≠ 0 := fun h => hne (by simp [vz, h])
          have hmem : w₀ ^ vz.val ∈ Subgroup.zpowers z₀ := by
            have : w₀ ^ vz.val = (z₀ ^ (Multiplicative.toAdd u).val)⁻¹ := eq_inv_of_mul_eq_one_right hv1
            rw [this]; exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers z₀) _)
          let c := (vz⁻¹).val
          have hcv : (c * vz.val) % p = 1 := by
            have h1 := congrArg ZMod.val (inv_mul_cancel₀ hvz0)
            rw [ZMod.val_mul, ZMod.val_one] at h1; exact h1
          have hwp : w₀ ^ p = 1 := by rw [← how₀, pow_orderOf_eq_one]
          have hw_mod : ∀ m : ℕ, w₀ ^ m = w₀ ^ (m % p) := fun m => by
            conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hwp, one_pow, one_mul]
          have hweq : w₀ = (w₀ ^ vz.val) ^ c := by rw [← pow_mul, mul_comm, hw_mod, hcv, pow_one]
          exact hw₀_not (hweq ▸ Subgroup.pow_mem _ hmem c)
        rw [hv0, pow_zero, mul_one] at hv1
        have hu_dvd : p ∣ (Multiplicative.toAdd u).val := by
          have hd := orderOf_dvd_of_pow_eq_one hv1
          rw [hoz₀] at hd; exact hd
        have hu0 : (Multiplicative.toAdd u).val = 0 := Nat.eq_zero_of_dvd_of_lt hu_dvd (ZMod.val_lt _)
        ext
        · exact ZMod.val_injective p (by simpa using hu0)
        · exact ZMod.val_injective p (by simpa using hv0)
      have hcard_dom : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) = p ^ 2 := by
        rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; ring
      have hsurj := (bijective_of_injective_of_natCard_eq hψ_inj (hcard_dom.trans hzcard.symm)).2
      intro u hu
      obtain ⟨⟨c₁, c₂⟩, hc⟩ := hsurj ⟨u, hu⟩
      exact ⟨Multiplicative.toAdd c₁, Multiplicative.toAdd c₂, (congrArg Subtype.val hc).symm⟩
    obtain ⟨a₁, a₂, hxp₀⟩ := hZ_decomp (x₀ ^ p) (hpow_Z x₀)
    obtain ⟨b₁, b₂, hyp₀⟩ := hZ_decomp (y₀ ^ p) (hpow_Z y₀)
    have hzp₀ : z₀ ^ p = 1 := by rw [← hoz₀, pow_orderOf_eq_one]
    have hwp₀ : w₀ ^ p = 1 := by rw [← how₀, pow_orderOf_eq_one]
    have hz_mod : ∀ m : ℕ, z₀ ^ m = z₀ ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hzp₀, one_pow, one_mul]
    have hw_mod : ∀ m : ℕ, w₀ ^ m = w₀ ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hwp₀, one_pow, one_mul]
    by_cases hp2 : p = 2
    · -- p = 2: 4 canonical cases (0,0,0,0), (0,1,0,0), (1,0,1,0), (0,1,1,0)
      subst hp2
      have hswap_xy : ∀ (c₁ c₂ d₁ d₂ : ZMod 2),
          HasElemCenterPres 2 c₁ c₂ d₁ d₂ H →
          HasElemCenterPres 2 d₁ d₂ c₁ c₂ H := fun c₁ c₂ d₁ d₂ h => by
        obtain ⟨x, y, z, w, hz, hw, hoz, how, hwn, hcm, hx, hy⟩ := h
        have hzp : z ^ 2 = 1 := by rw [← hoz, pow_orderOf_eq_one]
        have hz_inv : z⁻¹ = z := by
          apply mul_left_cancel (a := z); rw [mul_inv_cancel, ← sq, hzp]
        have hcm' : y * x * y⁻¹ * x⁻¹ = z := by
          have := congrArg Inv.inv hcm
          simpa [mul_assoc, hz_inv] using this
        exact ⟨y, x, z, w, hz, hw, hoz, how, hwn, hcm', hy, hx⟩
      have hxy_step : ∀ (c₁ c₂ d₁ d₂ : ZMod 2),
          HasElemCenterPres 2 c₁ c₂ d₁ d₂ H →
          HasElemCenterPres 2 c₁ c₂ (c₁ + d₁ + 1) (c₂ + d₂) H := fun c₁ c₂ d₁ d₂ h => by
        obtain ⟨x, y, z, w, hz, hw, hoz, how, hwn, hcm, hx, hy⟩ := h
        have hzp : z ^ 2 = 1 := by rw [← hoz, pow_orderOf_eq_one]
        have hwp : w ^ 2 = 1 := by rw [← how, pow_orderOf_eq_one]
        have hz_inv : z⁻¹ = z := by apply mul_left_cancel (a := z); rw [mul_inv_cancel, ← sq, hzp]
        have hcm_yx : y * x * y⁻¹ * x⁻¹ = z := by
          have := congrArg Inv.inv hcm; simpa [mul_assoc, hz_inv] using this
        have hcm_new : x * (x * y) * x⁻¹ * (x * y)⁻¹ = z := by
          calc x * (x * y) * x⁻¹ * (x * y)⁻¹ = x * (x * y * x⁻¹ * y⁻¹) * x⁻¹ := by group
            _ = x * z * x⁻¹ := by rw [hcm]
            _ = z := by rw [Subgroup.mem_center_iff.mp hz x, mul_inv_cancel_right]
        have hxy2 : (x * y) ^ 2 = z ^ (c₁ + d₁ + 1).val * w ^ (c₂ + d₂).val := by
          rw [central_mul_pow hz hcm_yx 2, show Nat.choose 2 2 = 1 by decide, pow_one, hx, hy]
          have hzw := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hw c₂.val) (z ^ d₁.val)).symm
          have hzw2 := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hw (c₂.val + d₂.val)) z).symm
          have hzm : ∀ m : ℕ, z ^ m = z ^ (m % 2) := fun m => by
            conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, hzp, one_pow, one_mul]
          have hwm : ∀ m : ℕ, w ^ m = w ^ (m % 2) := fun m => by
            conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, hwp, one_pow, one_mul]
          have h1 : z ^ c₁.val * w ^ c₂.val * (z ^ d₁.val * w ^ d₂.val) * z =
              z ^ (c₁.val + d₁.val + 1) * w ^ (c₂.val + d₂.val) := by
            calc z ^ c₁.val * w ^ c₂.val * (z ^ d₁.val * w ^ d₂.val) * z
                = z ^ c₁.val * (w ^ c₂.val * z ^ d₁.val) * w ^ d₂.val * z := by group
              _ = z ^ c₁.val * (z ^ d₁.val * w ^ c₂.val) * w ^ d₂.val * z := by rw [hzw]
              _ = z ^ (c₁.val + d₁.val) * (w ^ (c₂.val + d₂.val) * z) := by rw [pow_add, pow_add]; group
              _ = z ^ (c₁.val + d₁.val) * (z * w ^ (c₂.val + d₂.val)) := by rw [hzw2]
              _ = z ^ (c₁.val + d₁.val + 1) * w ^ (c₂.val + d₂.val) := by rw [pow_succ]; group
          rw [h1, hzm (c₁.val + d₁.val + 1), hwm (c₂.val + d₂.val)]
          have hz_exp : (c₁.val + d₁.val + 1) % 2 = (c₁ + d₁ + 1).val := by
            have h := congrArg ZMod.val (show ((c₁.val + d₁.val + 1 : ℕ) : ZMod 2) = c₁ + d₁ + 1 by
              push_cast; simp)
            rw [ZMod.val_natCast] at h; exact h
          have hw_exp : (c₂.val + d₂.val) % 2 = (c₂ + d₂).val := by
            have h := congrArg ZMod.val (show ((c₂.val + d₂.val : ℕ) : ZMod 2) = c₂ + d₂ by
              push_cast; simp)
            rw [ZMod.val_natCast] at h; exact h
          rw [hz_exp, hw_exp]
        exact ⟨x, x * y, z, w, hz, hw, hoz, how, hwn, hcm_new, hx, hxy2⟩
      have hzw_change : ∀ (c₁ c₂ d₁ d₂ : ZMod 2),
          HasElemCenterPres 2 c₁ c₂ d₁ d₂ H →
          HasElemCenterPres 2 (c₁ + c₂) c₂ (d₁ + d₂) d₂ H := fun c₁ c₂ d₁ d₂ h => by
        obtain ⟨x, y, z, w, hz, hw, hoz, how, hwn, hcm, hx, hy⟩ := h
        let w' := z * w
        have hw' : w' ∈ Subgroup.center H := Subgroup.mul_mem _ hz hw
        have hw'not : w' ∉ Subgroup.zpowers z := fun hm => hwn (by
          have : w = z⁻¹ * w' := by simp [w']
          rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers z)) hm)
        have hzp : z ^ 2 = 1 := by rw [← hoz, pow_orderOf_eq_one]
        have hwp : w ^ 2 = 1 := by rw [← how, pow_orderOf_eq_one]
        have how' : orderOf w' = 2 := by
          have hw'2 : w' ^ 2 = 1 := by
            dsimp [w']; rw [Commute.mul_pow (Subgroup.mem_center_iff.mp hz w).symm, hzp, hwp, mul_one]
          rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hw'2) with h1 | h2
          · exact absurd (by rw [orderOf_eq_one_iff.mp h1]; exact Subgroup.one_mem _) hw'not
          · exact h2
        have hconv : ∀ (u v : ZMod 2), z ^ u.val * w ^ v.val = z ^ (u + v).val * w' ^ v.val := fun u v => by
          have hv0 : (0 : ZMod 2).val = 0 := ZMod.val_zero
          have hv1 : (1 : ZMod 2).val = 1 := rfl
          have h11 : ((1 : ZMod 2) + 1).val = 0 := by
            rw [show (1 : ZMod 2) + 1 = 0 by rfl, ZMod.val_zero]
          have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
            fin_cases x
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases h2 u with rfl | rfl <;> rcases h2 v with rfl | rfl
          · simp [hv0]
          · simp only [zero_add, hv0, hv1, pow_zero, pow_one, one_mul]
            dsimp [w']
            rw [← mul_assoc, ← sq, hzp, one_mul]
          · simp [hv0, hv1]
          · simp only [h11, hv1, pow_zero, pow_one, one_mul]; rfl
        exact ⟨x, y, z, w', hz, hw', hoz, how', hw'not, hcm, hx.trans (hconv c₁ c₂), hy.trans (hconv d₁ d₂)⟩
      have h0 : HasElemCenterPres 2 a₁ a₂ b₁ b₂ H :=
        ⟨x₀, y₀, z₀, w₀, hz₀_mem, hw₀_mem, hoz₀, how₀, hw₀_not, rfl, hxp₀, hyp₀⟩
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inl (hswap_xy _ _ _ _ h0)))
      · exact Or.inl (hxy_step _ _ _ _ h0)
      · exact Or.inr (Or.inr (Or.inl (hzw_change _ _ _ _ (hswap_xy _ _ _ _ h0))))
      · exact Or.inr (Or.inr (Or.inl h0))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hxy_step _ _ _ _ h0⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h0⟩))))
      · exact Or.inr (Or.inr (Or.inl (hxy_step _ _ _ _ h0)))
      · exact Or.inl (hswap_xy _ _ _ _ (hxy_step _ _ _ _ (hswap_xy _ _ _ _ h0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hswap_xy _ _ _ _ h0⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h0⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hzw_change _ _ _ _ (hswap_xy _ _ _ _ h0)⟩))))
      · exact Or.inr (Or.inr (Or.inl (hzw_change _ _ _ _ h0)))
      · exact Or.inr (Or.inr (Or.inl (hzw_change _ _ _ _ (hxy_step _ _ _ _ h0))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hzw_change _ _ _ _ h0⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hzw_change _ _ _ _ (hxy_step _ _ _ _ h0)⟩))))
    · -- Odd prime p >= 3: g ↦ g ^ p is a group homomorphism H →* Z!
      have hpow_hom : ∀ u v : H, (u * v) ^ p = u ^ p * v ^ p := fun u v => by
        have hch : (v * u * v⁻¹ * u⁻¹) ^ (p.choose 2) = 1 := by
          obtain ⟨q, hq⟩ := odd_prime_dvd_choose_two hp.out hp2
          rw [hq, pow_mul, hcomm_p v u, one_pow]
        rw [central_mul_pow (hcomm_Z v u) rfl p, hch, mul_one]
      have hpow_pow : ∀ (u : H) (n : ℕ), (u ^ n) ^ p = (u ^ p) ^ n := fun u n => by
        rw [← pow_mul, mul_comm n p, pow_mul]
      have hlin_pow : ∀ (i j : ZMod p),
          (x₀ ^ i.val * y₀ ^ j.val) ^ p =
          z₀ ^ (i * a₁ + j * b₁).val * w₀ ^ (i * a₂ + j * b₂).val := fun i j => by
        rw [hpow_hom, hpow_pow, hpow_pow, hxp₀, hyp₀]
        have h1 : ∀ (c₁ c₂ : ZMod p) (m : ℕ), (z₀ ^ c₁.val * w₀ ^ c₂.val) ^ m =
            z₀ ^ (m * c₁.val) * w₀ ^ (m * c₂.val) := fun c₁ c₂ m => by
          rw [Commute.mul_pow (Subgroup.mem_center_iff.mp (Z.pow_mem hz₀_mem _) _).symm,
              ← pow_mul, ← pow_mul, mul_comm c₁.val m, mul_comm c₂.val m]
        rw [h1 a₁ a₂ i.val, h1 b₁ b₂ j.val]
        have hzw := (Subgroup.mem_center_iff.mp (Z.pow_mem hw₀_mem (i.val * a₂.val)) (z₀ ^ (j.val * b₁.val))).symm
        calc z₀ ^ (i.val * a₁.val) * w₀ ^ (i.val * a₂.val) * (z₀ ^ (j.val * b₁.val) * w₀ ^ (j.val * b₂.val))
            = z₀ ^ (i.val * a₁.val) * (w₀ ^ (i.val * a₂.val) * z₀ ^ (j.val * b₁.val)) * w₀ ^ (j.val * b₂.val) := by group
          _ = z₀ ^ (i.val * a₁.val + j.val * b₁.val) * w₀ ^ (i.val * a₂.val + j.val * b₂.val) := by
                rw [hzw, pow_add, pow_add]; group
          _ = z₀ ^ (i * a₁ + j * b₁).val * w₀ ^ (i * a₂ + j * b₂).val := by
                rw [hz_mod, hw_mod]
                congr 2
                · have h := congrArg ZMod.val (show ((i.val * a₁.val + j.val * b₁.val : ℕ) : ZMod p) =
                      i * a₁ + j * b₁ by push_cast; simp)
                  rw [ZMod.val_natCast] at h; exact h
                · have h := congrArg ZMod.val (show ((i.val * a₂.val + j.val * b₂.val : ℕ) : ZMod p) =
                      i * a₂ + j * b₂ by push_cast; simp)
                  rw [ZMod.val_natCast] at h; exact h
      have hcomm_lin : ∀ (i₁ j₁ i₂ j₂ : ZMod p),
          (x₀ ^ i₁.val * y₀ ^ j₁.val) * (x₀ ^ i₂.val * y₀ ^ j₂.val) *
          (x₀ ^ i₁.val * y₀ ^ j₁.val)⁻¹ * (x₀ ^ i₂.val * y₀ ^ j₂.val)⁻¹ =
          z₀ ^ (i₁ * j₂ - j₁ * i₂).val := by
        intro i₁ j₁ i₂ j₂
        -- Compute [x₀^i₁ y₀^j₁, x₀^i₂ y₀^j₂] = z₀^(i₁*j₂ - j₁*i₂)
        have hsw1 := central_comm_pow_both hz₀_mem (show x₀ * y₀ * x₀⁻¹ * y₀⁻¹ = z₀ from rfl) i₂.val j₁.val
        have hsw2 := central_comm_pow_both hz₀_mem (show x₀ * y₀ * x₀⁻¹ * y₀⁻¹ = z₀ from rfl) i₁.val j₂.val
        have hzc := fun (g : H) (n : ℕ) => (Subgroup.mem_center_iff.mp (Z.pow_mem hz₀_mem n) g).symm
        have hzc_i := fun (g : H) (n : ℕ) => (Subgroup.mem_center_iff.mp (Z.pow_mem (Z.inv_mem hz₀_mem) n) g).symm
        have hprod1 : (x₀ ^ i₁.val * y₀ ^ j₁.val) * (x₀ ^ i₂.val * y₀ ^ j₂.val) =
            x₀ ^ (i₁.val + i₂.val) * y₀ ^ (j₁.val + j₂.val) * z₀⁻¹ ^ (i₂.val * j₁.val) := by
          calc (x₀ ^ i₁.val * y₀ ^ j₁.val) * (x₀ ^ i₂.val * y₀ ^ j₂.val)
              = x₀ ^ i₁.val * (y₀ ^ j₁.val * x₀ ^ i₂.val) * y₀ ^ j₂.val := by group
            _ = x₀ ^ i₁.val * (x₀ ^ i₂.val * y₀ ^ j₁.val * z₀⁻¹ ^ (i₂.val * j₁.val)) * y₀ ^ j₂.val := by rw [hsw1]
            _ = (x₀ ^ i₁.val * x₀ ^ i₂.val) * y₀ ^ j₁.val * (z₀⁻¹ ^ (i₂.val * j₁.val) * y₀ ^ j₂.val) := by group
            _ = x₀ ^ (i₁.val + i₂.val) * y₀ ^ (j₁.val + j₂.val) * z₀⁻¹ ^ (i₂.val * j₁.val) := by
                  rw [hzc_i (y₀ ^ j₂.val), pow_add, pow_add]; group
        have hprod2 : (x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val) =
            x₀ ^ (i₁.val + i₂.val) * y₀ ^ (j₁.val + j₂.val) * z₀⁻¹ ^ (i₁.val * j₂.val) := by
          calc (x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val)
              = x₀ ^ i₂.val * (y₀ ^ j₂.val * x₀ ^ i₁.val) * y₀ ^ j₁.val := by group
            _ = x₀ ^ i₂.val * (x₀ ^ i₁.val * y₀ ^ j₂.val * z₀⁻¹ ^ (i₁.val * j₂.val)) * y₀ ^ j₁.val := by rw [hsw2]
            _ = (x₀ ^ i₂.val * x₀ ^ i₁.val) * y₀ ^ j₂.val * (z₀⁻¹ ^ (i₁.val * j₂.val) * y₀ ^ j₁.val) := by group
            _ = x₀ ^ (i₁.val + i₂.val) * y₀ ^ (j₁.val + j₂.val) * z₀⁻¹ ^ (i₁.val * j₂.val) := by
                  rw [hzc_i (y₀ ^ j₁.val), ← pow_add, mul_assoc (x₀ ^ (i₂.val + i₁.val)),
                      ← mul_assoc (y₀ ^ j₂.val), ← pow_add, add_comm i₂.val, add_comm j₂.val]; group
        have hrel : (x₀ ^ i₁.val * y₀ ^ j₁.val) * (x₀ ^ i₂.val * y₀ ^ j₂.val) =
            ((x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val)) *
            (z₀ ^ (i₁.val * j₂.val) * z₀⁻¹ ^ (i₂.val * j₁.val)) := by
          rw [hprod1, hprod2, mul_assoc (x₀ ^ (i₁.val + i₂.val) * y₀ ^ (j₁.val + j₂.val)),
              ← mul_assoc (z₀⁻¹ ^ (i₁.val * j₂.val)),
              show z₀⁻¹ ^ (i₁.val * j₂.val) * z₀ ^ (i₁.val * j₂.val) = 1 by
                rw [inv_pow, inv_mul_cancel], one_mul]
        have heq_comm : (x₀ ^ i₁.val * y₀ ^ j₁.val) * (x₀ ^ i₂.val * y₀ ^ j₂.val) *
            (x₀ ^ i₁.val * y₀ ^ j₁.val)⁻¹ * (x₀ ^ i₂.val * y₀ ^ j₂.val)⁻¹ =
            z₀ ^ (i₁.val * j₂.val) * z₀⁻¹ ^ (i₂.val * j₁.val) := by
          have hcent := (Subgroup.mem_center_iff.mp (Z.mul_mem (Z.pow_mem hz₀_mem (i₁.val * j₂.val))
            (Z.pow_mem (Z.inv_mem hz₀_mem) (i₂.val * j₁.val)))
            ((x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val))⁻¹).symm
          calc (x₀ ^ i₁.val * y₀ ^ j₁.val) * (x₀ ^ i₂.val * y₀ ^ j₂.val) *
                (x₀ ^ i₁.val * y₀ ^ j₁.val)⁻¹ * (x₀ ^ i₂.val * y₀ ^ j₂.val)⁻¹
              = ((x₀ ^ i₁.val * y₀ ^ j₁.val) * (x₀ ^ i₂.val * y₀ ^ j₂.val)) *
                ((x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val))⁻¹ := by group
            _ = ((x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val)) *
                ((z₀ ^ (i₁.val * j₂.val) * z₀⁻¹ ^ (i₂.val * j₁.val)) *
                ((x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val))⁻¹) := by
                  rw [hrel, mul_assoc]
            _ = ((x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val)) *
                (((x₀ ^ i₂.val * y₀ ^ j₂.val) * (x₀ ^ i₁.val * y₀ ^ j₁.val))⁻¹ *
                (z₀ ^ (i₁.val * j₂.val) * z₀⁻¹ ^ (i₂.val * j₁.val))) := by rw [hcent]
            _ = z₀ ^ (i₁.val * j₂.val) * z₀⁻¹ ^ (i₂.val * j₁.val) := by group
        rw [heq_comm]
        apply mul_right_cancel (b := z₀ ^ (i₂.val * j₁.val))
        rw [mul_assoc, show z₀⁻¹ ^ (i₂.val * j₁.val) * z₀ ^ (i₂.val * j₁.val) = 1 by
              rw [inv_pow, inv_mul_cancel], mul_one, ← pow_add,
            hz_mod (i₁.val * j₂.val), hz_mod ((i₁ * j₂ - j₁ * i₂).val + i₂.val * j₁.val)]
        congr 1
        have h := congrArg ZMod.val (show ((i₁.val * j₂.val : ℕ) : ZMod p) =
            (((i₁ * j₂ - j₁ * i₂).val + i₂.val * j₁.val : ℕ) : ZMod p) by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring)
        rw [ZMod.val_natCast, ZMod.val_natCast] at h; exact h
      -- Now classify by the 2×2 matrix M = [[a₁, a₂], [b₁, b₂]] over ZMod p!
      let det : ZMod p := a₁ * b₂ - a₂ * b₁
      by_cases h0 : a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0
      · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
        exact Or.inl ⟨x₀, y₀, z₀, w₀, hz₀_mem, hw₀_mem, hoz₀, how₀, hw₀_not, rfl, hxp₀, hyp₀⟩
      by_cases hdet : det ≠ 0
      · -- Rank 2: pick x with x^p = z₀, then scale y so [x, y] = z₀, set w = y^p!
        right; right; right; left
        refine ⟨hp2, ?_⟩
        let i₁ := b₂ * det⁻¹
        let j₁ := -a₂ * det⁻¹
        have hdet_x1 : i₁ * a₁ + j₁ * b₁ = 1 := by
          dsimp [i₁, j₁]
          have : (b₂ * a₁ + -a₂ * b₁) = det := by dsimp [det]; ring
          calc b₂ * det⁻¹ * a₁ + -a₂ * det⁻¹ * b₁ = (b₂ * a₁ + -a₂ * b₁) * det⁻¹ := by ring
            _ = det * det⁻¹ := by rw [this]
            _ = 1 := mul_inv_cancel₀ hdet
        have hdet_x2 : i₁ * a₂ + j₁ * b₂ = 0 := by dsimp [i₁, j₁]; ring
        let x := x₀ ^ i₁.val * y₀ ^ j₁.val
        have hxp : x ^ p = z₀ := by
          dsimp [x]; rw [hlin_pow, hdet_x1, hdet_x2, ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
        -- Pick (i₂, j₂) with i₁ * j₂ - j₁ * i₂ = 1: since (i₁, j₁) ≠ (0, 0), pick (0, i₁⁻¹) or (-j₁⁻¹, 0)!
        have hex_ij : ∃ i₂ j₂ : ZMod p, i₁ * j₂ - j₁ * i₂ = 1 := by
          by_cases hi1 : i₁ ≠ 0
          · exact ⟨0, i₁⁻¹, by rw [mul_zero, sub_zero, mul_inv_cancel₀ hi1]⟩
          · push Not at hi1
            have hj1 : j₁ ≠ 0 := by intro h; rw [hi1, h, zero_mul, zero_mul, add_zero] at hdet_x1; exact zero_ne_one hdet_x1
            exact ⟨-j₁⁻¹, 0, by rw [mul_zero, zero_sub, mul_neg, neg_neg, mul_inv_cancel₀ hj1]⟩
        obtain ⟨i₂, j₂, hdet1⟩ := hex_ij
        let y := x₀ ^ i₂.val * y₀ ^ j₂.val
        have hcomm_xy : x * y * x⁻¹ * y⁻¹ = z₀ := by
          dsimp [x, y]; rw [hcomm_lin, hdet1, ZMod.val_one, pow_one]
        let w := y ^ p
        have hw_mem : w ∈ Z := hpow_Z y
        have hwnot : w ∉ Subgroup.zpowers z₀ := by
          dsimp [w, y]
          rw [hlin_pow]
          have hcoef2 : i₂ * a₂ + j₂ * b₂ ≠ 0 := by
            intro h0'
            -- Then (i₁, j₁) and (i₂, j₂) both satisfy ? * a₂ + ? * b₂ = 0, with det = 1, so a₂ = b₂ = 0!
            have ha2 : a₂ = 0 := by
              have := congrArg (· * j₂) hdet_x2
              have h' := congrArg (· * j₁) h0'
              have hsub : (i₁ * j₂ - j₁ * i₂) * a₂ = 0 := by linear_combination this - h'
              rw [hdet1, one_mul] at hsub; exact hsub
            have hb2 : b₂ = 0 := by
              have := congrArg (· * i₂) hdet_x2
              have h' := congrArg (· * i₁) h0'
              have hsub : (i₁ * j₂ - j₁ * i₂) * b₂ = 0 := by linear_combination h' - this
              rw [hdet1, one_mul] at hsub; exact hsub
            apply hdet; dsimp [det]; rw [ha2, hb2]; ring
          intro hm
          have hwm : w₀ ^ (i₂ * a₂ + j₂ * b₂).val ∈ Subgroup.zpowers z₀ := by
            have : w₀ ^ (i₂ * a₂ + j₂ * b₂).val = (z₀ ^ (i₂ * a₁ + j₂ * b₁).val)⁻¹ *
                (z₀ ^ (i₂ * a₁ + j₂ * b₁).val * w₀ ^ (i₂ * a₂ + j₂ * b₂).val) := by group
            rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers z₀) _)) hm
          let c := (i₂ * a₂ + j₂ * b₂)⁻¹.val
          have hcd : (c * (i₂ * a₂ + j₂ * b₂).val) % p = 1 := by
            have h1 := congrArg ZMod.val (inv_mul_cancel₀ hcoef2)
            rw [ZMod.val_mul, ZMod.val_one] at h1; exact h1
          have hweq : w₀ = (w₀ ^ (i₂ * a₂ + j₂ * b₂).val) ^ c := by
            rw [← pow_mul, mul_comm, hw_mod, hcd, pow_one]
          exact hw₀_not (hweq ▸ Subgroup.pow_mem _ hwm c)
        have how : orderOf w = p := by
          have hp1 : w ^ p = 1 := congrArg Subtype.val (hZ_exp ⟨w, hw_mem⟩)
          rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hp1) with h1 | hp'
          · exact absurd (by rw [orderOf_eq_one_iff.mp h1]; exact Subgroup.one_mem _) hwnot
          · exact hp'
        refine ⟨x, y, z₀, w, hz₀_mem, hw_mem, hoz₀, how, hwnot, hcomm_xy, ?_, ?_⟩
        · rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]; exact hxp
        · rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul]
      · -- Rank 1: det = 0 and not all zero!
        push Not at hdet
        have hker : ∃ i₂ j₂ : ZMod p, (i₂ ≠ 0 ∨ j₂ ≠ 0) ∧ i₂ * a₁ + j₂ * b₁ = 0 ∧ i₂ * a₂ + j₂ * b₂ = 0 := by
          by_cases ha1 : a₁ ≠ 0
          · exact ⟨-b₁, a₁, Or.inr ha1, by ring, by dsimp [det] at hdet; linear_combination hdet⟩
          · push Not at ha1
            by_cases ha2 : a₂ ≠ 0
            · exact ⟨-b₂, a₂, Or.inr ha2,
                by dsimp [det] at hdet; rw [ha1, zero_mul, zero_sub, neg_eq_zero] at hdet
                   have hb1 : b₁ = 0 := (mul_eq_zero.mp hdet).resolve_left ha2
                   rw [ha1, hb1]; ring,
                by ring⟩
            · push Not at ha2
              exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha1], by simp [ha2]⟩
        obtain ⟨i₂, j₂, hnz2, hk1, hk2⟩ := hker
        have hex_i1 : ∃ i₁ j₁ : ZMod p, i₁ * j₂ - j₁ * i₂ = 1 := by
          rcases hnz2 with hi2 | hj2
          · exact ⟨0, -i₂⁻¹, by rw [zero_mul, zero_sub, neg_mul, neg_neg, inv_mul_cancel₀ hi2]⟩
          · exact ⟨j₂⁻¹, 0, by rw [zero_mul, sub_zero, inv_mul_cancel₀ hj2]⟩
        obtain ⟨i₁, j₁, hdet1⟩ := hex_i1
        let x := x₀ ^ i₁.val * y₀ ^ j₁.val
        let y := x₀ ^ i₂.val * y₀ ^ j₂.val
        have hyp : y ^ p = 1 := by
          dsimp [y]; rw [hlin_pow, hk1, hk2, ZMod.val_zero, pow_zero, pow_zero, mul_one]
        have hcomm_xy : x * y * x⁻¹ * y⁻¹ = z₀ := by
          dsimp [x, y]; rw [hcomm_lin, hdet1, ZMod.val_one, pow_one]
        let c₁ := i₁ * a₁ + j₁ * b₁
        let c₂ := i₁ * a₂ + j₁ * b₂
        have hxp : x ^ p = z₀ ^ c₁.val * w₀ ^ c₂.val := hlin_pow i₁ j₁
        have hcnz : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
          by_contra hc0; push Not at hc0
          rcases hc0 with ⟨hc1, hc2⟩
          apply h0
          have ha1' : a₁ = 0 := by
            have := congrArg (· * j₂) hc1; have h' := congrArg (· * j₁) hk1
            have hsub : (i₁ * j₂ - j₁ * i₂) * a₁ = 0 := by dsimp [c₁] at this; linear_combination this - h'
            rw [hdet1, one_mul] at hsub; exact hsub
          have hb1' : b₁ = 0 := by
            have := congrArg (· * i₂) hc1; have h' := congrArg (· * i₁) hk1
            have hsub : (i₁ * j₂ - j₁ * i₂) * b₁ = 0 := by dsimp [c₁] at this; linear_combination h' - this
            rw [hdet1, one_mul] at hsub; exact hsub
          have ha2' : a₂ = 0 := by
            have := congrArg (· * j₂) hc2; have h' := congrArg (· * j₁) hk2
            have hsub : (i₁ * j₂ - j₁ * i₂) * a₂ = 0 := by dsimp [c₂] at this; linear_combination this - h'
            rw [hdet1, one_mul] at hsub; exact hsub
          have hb2' : b₂ = 0 := by
            have := congrArg (· * i₂) hc2; have h' := congrArg (· * i₁) hk2
            have hsub : (i₁ * j₂ - j₁ * i₂) * b₂ = 0 := by dsimp [c₂] at this; linear_combination h' - this
            rw [hdet1, one_mul] at hsub; exact hsub
          exact ⟨ha1', ha2', hb1', hb2'⟩
        by_cases hc2 : c₂ = 0
        · -- x^p = z₀^c₁ with c₁ ≠ 0: scale y → y ^ c₁ so [x, y'] = z₀^c₁ = x^p!
          right; left
          refine ⟨hp2, ?_⟩
          have hc1 : c₁ ≠ 0 := hcnz.resolve_right (by simp [hc2])
          let z' := z₀ ^ c₁.val
          let y' := y ^ c₁.val
          have hz'_mem : z' ∈ Z := Z.pow_mem hz₀_mem _
          have hc1_pos : 0 < c₁.val := Nat.pos_of_ne_zero fun h => hc1 (ZMod.val_injective p (by simpa using h))
          have hcop : Nat.Coprime p c₁.val :=
            hp.out.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hc1_pos hd; have := ZMod.val_lt c₁; omega
          have hoz' : orderOf z' = p := by
            dsimp [z']; rw [orderOf_pow, hoz₀, hcop.gcd_eq_one, Nat.div_one]
          have hwnot' : w₀ ∉ Subgroup.zpowers z' := fun hm => hw₀_not (by
            have hle : Subgroup.zpowers z' ≤ Subgroup.zpowers z₀ := by
              rw [Subgroup.zpowers_le]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers z₀) _
            exact hle hm)
          have hcomm' : x * y' * x⁻¹ * y'⁻¹ = z' := by
            have h1 := central_comm_pow_right hz₀_mem hcomm_xy c₁.val
            have hzc := (Subgroup.mem_center_iff.mp (Z.pow_mem hz₀_mem c₁.val) (y ^ c₁.val)⁻¹).symm
            dsimp [y', z']
            rw [h1, mul_assoc, hzc, ← mul_assoc, mul_inv_cancel, one_mul]
          have hxp' : x ^ p = z' ^ (1 : ZMod p).val * w₀ ^ (0 : ZMod p).val := by
            rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
            rw [hxp, hc2, ZMod.val_zero, pow_zero, mul_one]
          have hyp' : y' ^ p = z' ^ (0 : ZMod p).val * w₀ ^ (0 : ZMod p).val := by
            rw [ZMod.val_zero, pow_zero, pow_zero, mul_one]
            dsimp [y']; rw [hpow_pow, hyp, one_pow]
          exact ⟨x, y', z', w₀, hz'_mem, hw₀_mem, hoz', how₀, hwnot', hcomm', hxp', hyp'⟩
        · -- c₂ ≠ 0: set w' := x^p ∉ ⟨z₀⟩, so x^p = w' and y^p = 1!
          right; right; left
          let w' := x ^ p
          have hw'_mem : w' ∈ Z := hpow_Z x
          have hwnot' : w' ∉ Subgroup.zpowers z₀ := by
            rw [show w' = z₀ ^ c₁.val * w₀ ^ c₂.val from hxp]
            intro hm
            have hwm : w₀ ^ c₂.val ∈ Subgroup.zpowers z₀ := by
              have : w₀ ^ c₂.val = (z₀ ^ c₁.val)⁻¹ * (z₀ ^ c₁.val * w₀ ^ c₂.val) := by group
              rw [this]; exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers z₀) _)) hm
            let d := c₂⁻¹.val
            have hcd : (d * c₂.val) % p = 1 := by
              have h1 := congrArg ZMod.val (inv_mul_cancel₀ hc2)
              rw [ZMod.val_mul, ZMod.val_one] at h1; exact h1
            have hweq : w₀ = (w₀ ^ c₂.val) ^ d := by rw [← pow_mul, mul_comm, hw_mod, hcd, pow_one]
            exact hw₀_not (hweq ▸ Subgroup.pow_mem _ hwm d)
          have how' : orderOf w' = p := by
            have hp1 : w' ^ p = 1 := congrArg Subtype.val (hZ_exp ⟨w', hw'_mem⟩)
            rcases (Nat.dvd_prime hp.out).mp (orderOf_dvd_of_pow_eq_one hp1) with h1 | hp'
            · exact absurd (by rw [orderOf_eq_one_iff.mp h1]; exact Subgroup.one_mem _) hwnot'
            · exact hp'
          refine ⟨x, y, z₀, w', hz₀_mem, hw'_mem, hoz₀, how', hwnot', hcomm_xy, ?_, ?_⟩
          · rw [ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, one_mul]
          · rw [ZMod.val_zero, pow_zero, pow_zero, mul_one]; exact hyp

/-! ### Section 5: Nonabelian groups of order `p ^ 4` with `|Z(H)| = p` (maximal class) -/

private def HasMaxClassPres (p : ℕ) (s t : ZMod p) (H : Type) [Group H] : Prop :=
  ∃ (a c z b : H),
    z ∈ Subgroup.center H ∧
    orderOf z = p ∧
    a * c = c * a ∧
    c ^ p = 1 ∧
    c ∉ Subgroup.zpowers z ∧
    a ^ p = z ^ s.val ∧
    a ∉ Subgroup.zpowers c ⊔ Subgroup.zpowers z ∧
    b * a * b⁻¹ = a * c ∧
    b * c * b⁻¹ = c * z ∧
    b ^ p = z ^ t.val ∧
    b ∉ Subgroup.zpowers a ⊔ Subgroup.zpowers c ⊔ Subgroup.zpowers z

private lemma maxclass_conj_c {G : Type*} [Group G] {c z b : G}
    (hz : z ∈ Subgroup.center G) (hbc : b * c * b⁻¹ = c * z) (l : ℕ) :
    b ^ l * c = c * z ^ l * b ^ l := by
  have h1 : b * c = c * z * b := by
    have := congrArg (· * b) hbc; simpa [mul_assoc] using this
  induction l with
  | zero => simp
  | succ l ih =>
    have hzc := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz l) b).symm
    have hzc1 := (Subgroup.mem_center_iff.mp hz (z ^ l)).symm
    calc b ^ (l + 1) * c = b * (b ^ l * c) := by rw [pow_succ', mul_assoc]
      _ = b * (c * z ^ l * b ^ l) := by rw [ih]
      _ = (b * c) * z ^ l * b ^ l := by group
      _ = (c * z * b) * z ^ l * b ^ l := by rw [h1]
      _ = c * z * (b * z ^ l) * b ^ l := by group
      _ = c * z * (z ^ l * b) * b ^ l := by rw [← hzc]
      _ = c * z ^ (l + 1) * b ^ (l + 1) := by rw [pow_succ', pow_succ']; group

private lemma maxclass_conj_a {G : Type*} [Group G] {a c z b : G}
    (hz : z ∈ Subgroup.center G) (_hac : a * c = c * a)
    (hba : b * a * b⁻¹ = a * c) (hbc : b * c * b⁻¹ = c * z) (l : ℕ) :
    b ^ l * a = a * c ^ l * z ^ (l.choose 2) * b ^ l := by
  have h1 : b * a = a * c * b := by
    have := congrArg (· * b) hba; simpa [mul_assoc] using this
  have h2 : b * c = c * z * b := by
    have := congrArg (· * b) hbc; simpa [mul_assoc] using this
  have hcp : ∀ n : ℕ, b * c ^ n = c ^ n * z ^ n * b := fun n => by
    have h := central_comm_pow_right hz (by rw [hbc, Subgroup.mem_center_iff.mp hz c]; group : b * c * b⁻¹ * c⁻¹ = z) n
    have h' := congrArg (· * b) h
    simpa [mul_assoc] using h'
  induction l with
  | zero => simp
  | succ l ih =>
    have hzc_b := (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz (l.choose 2)) b).symm
    have hch : (l + 1).choose 2 = l.choose 2 + l := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hcomm_c : ∀ m : ℕ, c * c ^ m = c ^ (m + 1) := fun m => (pow_succ' c m).symm
    calc b ^ (l + 1) * a = b * (b ^ l * a) := by rw [pow_succ', mul_assoc]
      _ = b * (a * c ^ l * z ^ (l.choose 2) * b ^ l) := by rw [ih]
      _ = (b * a) * c ^ l * z ^ (l.choose 2) * b ^ l := by group
      _ = (a * c * b) * c ^ l * z ^ (l.choose 2) * b ^ l := by rw [h1]
      _ = a * c * (b * c ^ l) * z ^ (l.choose 2) * b ^ l := by group
      _ = a * c * (c ^ l * z ^ l * b) * z ^ (l.choose 2) * b ^ l := by rw [hcp l]
      _ = a * (c * c ^ l) * z ^ l * (b * z ^ (l.choose 2)) * b ^ l := by group
      _ = a * c ^ (l + 1) * z ^ l * (z ^ (l.choose 2) * b) * b ^ l := by rw [hcomm_c, ← hzc_b]
      _ = a * c ^ (l + 1) * (z ^ l * z ^ (l.choose 2)) * (b * b ^ l) := by group
      _ = a * c ^ (l + 1) * z ^ ((l + 1).choose 2) * b ^ (l + 1) := by
            rw [← pow_add, add_comm l (l.choose 2), ← hch, ← pow_succ']

private lemma maxclass_conj_ac {G : Type*} [Group G] {a c z b : G}
    (hz : z ∈ Subgroup.center G) (hac : a * c = c * a)
    (hba : b * a * b⁻¹ = a * c) (hbc : b * c * b⁻¹ = c * z) (l i j : ℕ) :
    b ^ l * (a ^ i * c ^ j) = a ^ i * c ^ (j + l * i) * z ^ (l * j + i * l.choose 2) * b ^ l := by
  have hzc := fun (g : G) (n : ℕ) => (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz n) g).symm
  have hcp_ac : ∀ m n : ℕ, c ^ m * a ^ n = a ^ n * c ^ m := fun m n =>
    (Commute.pow_pow hac.symm m n)
  have hbl_c : ∀ m : ℕ, b ^ l * c ^ m = c ^ m * z ^ (l * m) * b ^ l := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      calc b ^ l * c ^ (m + 1) = (b ^ l * c ^ m) * c := by rw [pow_succ, mul_assoc]
        _ = (c ^ m * z ^ (l * m) * b ^ l) * c := by rw [ih]
        _ = c ^ m * z ^ (l * m) * (b ^ l * c) := by group
        _ = c ^ m * z ^ (l * m) * (c * z ^ l * b ^ l) := by rw [maxclass_conj_c hz hbc l]
        _ = c ^ m * (z ^ (l * m) * c) * z ^ l * b ^ l := by group
        _ = c ^ m * (c * z ^ (l * m)) * z ^ l * b ^ l := by rw [hzc c]
        _ = c ^ (m + 1) * z ^ (l * (m + 1)) * b ^ l := by
              rw [pow_succ, Nat.mul_succ, pow_add]; group
  have hbl_a : ∀ m : ℕ, b ^ l * a ^ m = a ^ m * c ^ (l * m) * z ^ (m * l.choose 2) * b ^ l := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      calc b ^ l * a ^ (m + 1) = (b ^ l * a ^ m) * a := by rw [pow_succ, mul_assoc]
        _ = (a ^ m * c ^ (l * m) * z ^ (m * l.choose 2) * b ^ l) * a := by rw [ih]
        _ = a ^ m * c ^ (l * m) * z ^ (m * l.choose 2) * (b ^ l * a) := by group
        _ = a ^ m * c ^ (l * m) * z ^ (m * l.choose 2) * (a * c ^ l * z ^ (l.choose 2) * b ^ l) := by
              rw [maxclass_conj_a hz hac hba hbc l]
        _ = a ^ m * c ^ (l * m) * (z ^ (m * l.choose 2) * (a * c ^ l)) * z ^ (l.choose 2) * b ^ l := by group
        _ = a ^ m * (c ^ (l * m) * a) * c ^ l * (z ^ (m * l.choose 2) * z ^ (l.choose 2)) * b ^ l := by
              rw [hzc (a * c ^ l)]; group
        _ = a ^ m * (a * c ^ (l * m)) * c ^ l * z ^ ((m + 1) * l.choose 2) * b ^ l := by
              have hcma : c ^ (l * m) * a = a * c ^ (l * m) := by simpa using hcp_ac (l * m) 1
              rw [hcma, ← pow_add, add_mul, one_mul]
        _ = a ^ (m + 1) * c ^ (l * (m + 1)) * z ^ ((m + 1) * l.choose 2) * b ^ l := by
              rw [pow_succ, Nat.mul_succ, pow_add]; group
  calc b ^ l * (a ^ i * c ^ j) = (b ^ l * a ^ i) * c ^ j := by group
    _ = (a ^ i * c ^ (l * i) * z ^ (i * l.choose 2) * b ^ l) * c ^ j := by rw [hbl_a i]
    _ = a ^ i * c ^ (l * i) * z ^ (i * l.choose 2) * (b ^ l * c ^ j) := by group
    _ = a ^ i * c ^ (l * i) * z ^ (i * l.choose 2) * (c ^ j * z ^ (l * j) * b ^ l) := by rw [hbl_c j]
    _ = a ^ i * c ^ (l * i) * (z ^ (i * l.choose 2) * c ^ j) * z ^ (l * j) * b ^ l := by group
    _ = a ^ i * (c ^ (l * i) * c ^ j) * (z ^ (i * l.choose 2) * z ^ (l * j)) * b ^ l := by
          rw [hzc (c ^ j)]; group
    _ = a ^ i * c ^ (j + l * i) * z ^ (l * j + i * l.choose 2) * b ^ l := by
          rw [← pow_add, ← pow_add, add_comm (l * i) j, add_comm (i * l.choose 2) (l * j)]

private lemma iso_of_hasMaxClassPres {p : ℕ} [hp : Fact p.Prime] {s t : ZMod p}
    {H₁ H₂ : Type} [Group H₁] [Group H₂]
    (hc₁ : Nat.card H₁ = p ^ 4) (hc₂ : Nat.card H₂ = p ^ 4)
    (h₁ : HasMaxClassPres p s t H₁) (h₂ : HasMaxClassPres p s t H₂) :
    Nonempty (H₁ ≃* H₂) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H₁ := Nat.finite_of_card_ne_zero (by rw [hc₁]; exact pow_ne_zero 4 hp.out.ne_zero)
  have : Finite H₂ := Nat.finite_of_card_ne_zero (by rw [hc₂]; exact pow_ne_zero 4 hp.out.ne_zero)
  let mulMC : (Fin p × Fin p × Fin p × Fin p) → (Fin p × Fin p × Fin p × Fin p) →
      (Fin p × Fin p × Fin p × Fin p) :=
    fun t₁ t₂ =>
      let i := t₁.1.val; let j := t₁.2.1.val; let k := t₁.2.2.1.val; let l := t₁.2.2.2.val
      let i' := t₂.1.val; let j' := t₂.2.1.val; let k' := t₂.2.2.1.val; let l' := t₂.2.2.2.val
      let qi := (i + i') / p; let ri := (i + i') % p
      let rj := (j + j' + l * i') % p
      let ql := (l + l') / p; let rl := (l + l') % p
      let rk : ZMod p := (qi : ZMod p) * s + (ql : ZMod p) * t +
        (k : ZMod p) + (k' : ZMod p) + (l * j' + i' * l.choose 2 : ℕ)
      (⟨ri, Nat.mod_lt _ hp.out.pos⟩, ⟨rj, Nat.mod_lt _ hp.out.pos⟩,
       ⟨rk.val, ZMod.val_lt rk⟩, ⟨rl, Nat.mod_lt _ hp.out.pos⟩)
  have hparam : ∀ {H : Type} [Group H] [Finite H] (hcard : Nat.card H = p ^ 4)
      (a c z b : H), z ∈ Subgroup.center H → orderOf z = p → a * c = c * a →
      c ^ p = 1 → c ∉ Subgroup.zpowers z → a ^ p = z ^ s.val →
      a ∉ Subgroup.zpowers c ⊔ Subgroup.zpowers z →
      b * a * b⁻¹ = a * c → b * c * b⁻¹ = c * z → b ^ p = z ^ t.val →
      b ∉ Subgroup.zpowers a ⊔ Subgroup.zpowers c ⊔ Subgroup.zpowers z →
      let eval : Fin p × Fin p × Fin p × Fin p → H :=
        fun u => a ^ u.1.val * c ^ u.2.1.val * z ^ u.2.2.1.val * b ^ u.2.2.2.val
      Function.Bijective eval ∧ ∀ u₁ u₂, eval (mulMC u₁ u₂) = eval u₁ * eval u₂ := by
    intro H _ _ hcard a c z b hz hoz hac hcp hcnot hap hanot hba hbc hbp hbnot
    have hzp : z ^ p = 1 := by rw [← hoz, pow_orderOf_eq_one]
    have hzc := fun (g : H) (n : ℕ) => (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz n) g).symm
    have hz_mod : ∀ m : ℕ, z ^ m = z ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hzp, one_pow, one_mul]
    have hc_mod : ∀ m : ℕ, c ^ m = c ^ (m % p) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hcp, one_pow, one_mul]
    have hz_zmod : ∀ (m : ℕ) (v : ZMod p), (m : ZMod p) = v → z ^ m = z ^ v.val := fun m v hm => by
      rw [hz_mod m]; congr 1
      have h1 := congrArg ZMod.val hm
      rw [ZMod.val_natCast] at h1; exact h1
    let eval : Fin p × Fin p × Fin p × Fin p → H :=
      fun u => a ^ u.1.val * c ^ u.2.1.val * z ^ u.2.2.1.val * b ^ u.2.2.2.val
    -- Prove injectivity using the subgroup chain ⟨z⟩ < ⟨c, z⟩ < ⟨a, c, z⟩ < H!
    let Z₁ : Subgroup H := Subgroup.zpowers z
    let Z₂ : Subgroup H := Subgroup.zpowers c ⊔ Z₁
    let M : Subgroup H := Subgroup.zpowers a ⊔ Z₂
    have hM_def : M = Subgroup.zpowers a ⊔ Subgroup.zpowers c ⊔ Subgroup.zpowers z := by
      dsimp [M, Z₂, Z₁]; rw [sup_assoc]
    have hM_mem : ∀ i j k : ℕ, a ^ i * c ^ j * z ^ k ∈ M := fun i j k =>
      M.mul_mem (M.mul_mem (Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) i))
        (Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) j))))
        (Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) k)))
    have hpow_not : ∀ {g : H} {K : Subgroup H} (hg : g ∉ K) (hgp : g ^ p ∈ K)
        (x y : Fin p), g ^ x.val * (g ^ y.val)⁻¹ ∈ K → x = y := by
      intro g K hg hgp x y hmem
      apply Fin.ext
      by_contra hne
      let d : ZMod p := (x.val : ZMod p) - (y.val : ZMod p)
      have hd0 : d ≠ 0 := by
        intro h0
        have h1 := congrArg ZMod.val (sub_eq_zero.mp h0)
        rw [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at h1
        exact hne h1
      have hgm : ∀ m : ℕ, g ^ m ∈ K ↔ g ^ (m % p) ∈ K := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul]
        exact K.mul_mem_cancel_left (K.pow_mem hgp _)
      have hgd : g ^ d.val ∈ K := by
        have h1 : g ^ (d.val + y.val) * (g ^ y.val)⁻¹ = g ^ d.val := by rw [pow_add, mul_inv_cancel_right]
        have hmod : (d.val + y.val) % p = x.val := by
          have h := congrArg ZMod.val (show ((d.val + y.val : ℕ) : ZMod p) = (x.val : ZMod p) by
            push_cast; simp [d])
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt x.isLt] at h; exact h
        have hq : d.val + y.val = p * ((d.val + y.val) / p) + x.val := by
          have := Nat.div_add_mod (d.val + y.val) p; omega
        rw [← h1, hq, pow_add, pow_mul, mul_assoc]
        exact K.mul_mem (K.pow_mem hgp _) hmem
      let u := (d⁻¹).val
      have hud : (u * d.val) % p = 1 := by
        have h1 := congrArg ZMod.val (inv_mul_cancel₀ hd0)
        rw [ZMod.val_mul, ZMod.val_one] at h1; exact h1
      have hg1 : g ^ 1 ∈ K := by
        rw [← hud, ← hgm (u * d.val), mul_comm, pow_mul]
        exact K.pow_mem hgd u
      rw [pow_one] at hg1
      exact hg hg1
    have hinj : Function.Injective eval := by
      intro u₁ u₂ hu
      dsimp [eval] at hu
      have hb_in_M : b ^ u₁.2.2.2.val * (b ^ u₂.2.2.2.val)⁻¹ ∈ M := by
        have h1 : b ^ u₁.2.2.2.val * (b ^ u₂.2.2.2.val)⁻¹ =
            (a ^ u₁.1.val * c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ *
            (a ^ u₂.1.val * c ^ u₂.2.1.val * z ^ u₂.2.2.1.val) := by
          calc b ^ u₁.2.2.2.val * (b ^ u₂.2.2.2.val)⁻¹
              = (a ^ u₁.1.val * c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ *
                (a ^ u₁.1.val * c ^ u₁.2.1.val * z ^ u₁.2.2.1.val * b ^ u₁.2.2.2.val) *
                (b ^ u₂.2.2.2.val)⁻¹ := by group
            _ = (a ^ u₁.1.val * c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ *
                (a ^ u₂.1.val * c ^ u₂.2.1.val * z ^ u₂.2.2.1.val * b ^ u₂.2.2.2.val) *
                (b ^ u₂.2.2.2.val)⁻¹ := by rw [hu]
            _ = _ := by group
        rw [h1]
        exact M.mul_mem (M.inv_mem (hM_mem _ _ _)) (hM_mem _ _ _)
      have hbp_M : b ^ p ∈ M := by
        rw [hbp]; exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _))
      have hl : u₁.2.2.2 = u₂.2.2.2 := hpow_not (hM_def.symm ▸ hbnot) hbp_M u₁.2.2.2 u₂.2.2.2 hb_in_M
      rw [hl] at hu
      have hM_eq : a ^ u₁.1.val * c ^ u₁.2.1.val * z ^ u₁.2.2.1.val =
          a ^ u₂.1.val * c ^ u₂.2.1.val * z ^ u₂.2.2.1.val := mul_right_cancel hu
      have ha_in_Z2 : a ^ u₁.1.val * (a ^ u₂.1.val)⁻¹ ∈ Z₂ := by
        have h1 : a ^ u₁.1.val * (a ^ u₂.1.val)⁻¹ =
            (c ^ u₂.2.1.val * z ^ u₂.2.2.1.val) * (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ := by
          have h2 : a ^ u₁.1.val * (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val) =
              a ^ u₂.1.val * (c ^ u₂.2.1.val * z ^ u₂.2.2.1.val) := by simpa [mul_assoc] using hM_eq
          have hcz_comm : ∀ g ∈ Z₂, a ^ u₂.1.val * g = g * a ^ u₂.1.val := by
            intro g hg
            have hacp : ∀ m : ℕ, a ^ u₂.1.val * c ^ m = c ^ m * a ^ u₂.1.val := fun m => Commute.pow_pow hac _ _
            have hle : Z₂ ≤ Subgroup.centralizer {a ^ u₂.1.val} := by
              rw [sup_le_iff]
              constructor
              · rw [Subgroup.zpowers_le]; intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
                simpa using hacp 1
              · rw [Subgroup.zpowers_le]; intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
                exact Subgroup.mem_center_iff.mp hz _
            exact hle hg (a ^ u₂.1.val) (Set.mem_singleton _)
          have hmem2 : c ^ u₂.2.1.val * z ^ u₂.2.2.1.val ∈ Z₂ :=
            Z₂.mul_mem (Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _))
              (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _))
          rw [hcz_comm _ hmem2] at h2
          have hmem1 : (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ ∈ Z₂ :=
            Z₂.inv_mem (Z₂.mul_mem (Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _))
              (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _)))
          have hcomm1 := hcz_comm _ hmem1
          calc a ^ u₁.1.val * (a ^ u₂.1.val)⁻¹
              = a ^ u₁.1.val * (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val) *
                  (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ * (a ^ u₂.1.val)⁻¹ := by group
            _ = c ^ u₂.2.1.val * z ^ u₂.2.2.1.val * a ^ u₂.1.val *
                  (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ * (a ^ u₂.1.val)⁻¹ := by rw [h2]
            _ = c ^ u₂.2.1.val * z ^ u₂.2.2.1.val *
                  (a ^ u₂.1.val * (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹) * (a ^ u₂.1.val)⁻¹ := by group
            _ = c ^ u₂.2.1.val * z ^ u₂.2.2.1.val *
                  ((c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ * a ^ u₂.1.val) * (a ^ u₂.1.val)⁻¹ := by rw [hcomm1]
            _ = (c ^ u₂.2.1.val * z ^ u₂.2.2.1.val) * (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val)⁻¹ := by group
        rw [h1]
        exact Z₂.mul_mem
          (Z₂.mul_mem (Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _))
            (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _)))
          (Z₂.inv_mem (Z₂.mul_mem (Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers c) _))
            (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _))))
      have hap_Z2 : a ^ p ∈ Z₂ := by rw [hap]; exact Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _)
      have hi : u₁.1 = u₂.1 := hpow_not hanot hap_Z2 u₁.1 u₂.1 ha_in_Z2
      rw [hi, mul_assoc (a ^ u₂.1.val), mul_assoc (a ^ u₂.1.val)] at hM_eq
      have hcz_eq : c ^ u₁.2.1.val * z ^ u₁.2.2.1.val = c ^ u₂.2.1.val * z ^ u₂.2.2.1.val :=
        mul_left_cancel hM_eq
      have hc_in_Z1 : c ^ u₁.2.1.val * (c ^ u₂.2.1.val)⁻¹ ∈ Z₁ := by
        have h1 : c ^ u₁.2.1.val * (c ^ u₂.2.1.val)⁻¹ = z ^ u₂.2.2.1.val * (z ^ u₁.2.2.1.val)⁻¹ := by
          have h2 := congrArg (fun g => g * (z ^ u₁.2.2.1.val)⁻¹ * (c ^ u₂.2.1.val)⁻¹) hcz_eq
          have hc_z1 := hzc (c ^ u₂.2.1.val) u₂.2.2.1.val
          calc c ^ u₁.2.1.val * (c ^ u₂.2.1.val)⁻¹
              = (c ^ u₁.2.1.val * z ^ u₁.2.2.1.val) * (z ^ u₁.2.2.1.val)⁻¹ * (c ^ u₂.2.1.val)⁻¹ := by group
            _ = (c ^ u₂.2.1.val * z ^ u₂.2.2.1.val) * (z ^ u₁.2.2.1.val)⁻¹ * (c ^ u₂.2.1.val)⁻¹ := by rw [hcz_eq]
            _ = (z ^ u₂.2.2.1.val * c ^ u₂.2.1.val) * (z ^ u₁.2.2.1.val)⁻¹ * (c ^ u₂.2.1.val)⁻¹ := by rw [← hc_z1]
            _ = z ^ u₂.2.2.1.val * (c ^ u₂.2.1.val * (z ^ u₁.2.2.1.val)⁻¹) * (c ^ u₂.2.1.val)⁻¹ := by group
            _ = z ^ u₂.2.2.1.val * ((z ^ u₁.2.2.1.val)⁻¹ * c ^ u₂.2.1.val) * (c ^ u₂.2.1.val)⁻¹ := by
                  rw [Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.pow_mem _ hz _)) (c ^ u₂.2.1.val)]
            _ = z ^ u₂.2.2.1.val * (z ^ u₁.2.2.1.val)⁻¹ := by group
        rw [h1]
        exact Z₁.mul_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _)
          (Z₁.inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) _))
      have hcp_Z1 : c ^ p ∈ Z₁ := by rw [hcp]; exact Z₁.one_mem
      have hj : u₁.2.1 = u₂.2.1 := hpow_not hcnot hcp_Z1 u₁.2.1 u₂.2.1 hc_in_Z1
      rw [hj] at hcz_eq
      have hzk : z ^ u₁.2.2.1.val = z ^ u₂.2.2.1.val := mul_left_cancel hcz_eq
      have hk : u₁.2.2.1 = u₂.2.2.1 := Fin.ext (by
        have hmod := (pow_eq_pow_iff_modEq (x := z)).mp hzk
        rw [hoz, Nat.ModEq, Nat.mod_eq_of_lt u₁.2.2.1.isLt, Nat.mod_eq_of_lt u₂.2.2.1.isLt] at hmod
        exact hmod)
      exact Prod.ext hi (Prod.ext hj (Prod.ext hk hl))
    have hcard_dom : Nat.card (Fin p × Fin p × Fin p × Fin p) = p ^ 4 := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]; ring
    have hbij := bijective_of_injective_of_natCard_eq hinj (hcard_dom.trans hcard.symm)
    refine ⟨hbij, fun u₁ u₂ => ?_⟩
    dsimp [eval, mulMC]
    set i := u₁.1.val; set j := u₁.2.1.val; set k := u₁.2.2.1.val; set l := u₁.2.2.2.val
    set i' := u₂.1.val; set j' := u₂.2.1.val; set k' := u₂.2.2.1.val; set l' := u₂.2.2.2.val
    set qi := (i + i') / p; set ri := (i + i') % p
    set ql := (l + l') / p; set rl := (l + l') % p
    have hai : a ^ (i + i') = a ^ ri * z ^ (qi * s.val) := by
      have hdiv : i + i' = ri + p * qi := by
        have := Nat.div_add_mod (i + i') p; dsimp only [ri, qi]; omega
      rw [hdiv, pow_add, pow_mul, hap, ← pow_mul, mul_comm s.val qi]
    have hbl : b ^ (l + l') = z ^ (ql * t.val) * b ^ rl := by
      have hdiv : l + l' = p * ql + rl := (Nat.div_add_mod (l + l') p).symm
      rw [hdiv, pow_add, pow_mul, hbp, ← pow_mul, mul_comm t.val ql]
    have hac_pow : ∀ m n : ℕ, c ^ m * a ^ n = a ^ n * c ^ m := fun m n => Commute.pow_pow hac.symm m n
    have hstep : (a ^ i * c ^ j * z ^ k * b ^ l) * (a ^ i' * c ^ j' * z ^ k' * b ^ l') =
        a ^ ri * c ^ ((j + j' + l * i') % p) *
        z ^ (qi * s.val + ql * t.val + k + k' + (l * j' + i' * l.choose 2)) * b ^ rl := by
      calc (a ^ i * c ^ j * z ^ k * b ^ l) * (a ^ i' * c ^ j' * z ^ k' * b ^ l')
          = a ^ i * c ^ j * (z ^ k * (b ^ l * (a ^ i' * c ^ j'))) * z ^ k' * b ^ l' := by group
        _ = a ^ i * c ^ j * ((b ^ l * (a ^ i' * c ^ j')) * z ^ k) * z ^ k' * b ^ l' := by rw [hzc]
        _ = a ^ i * c ^ j * ((a ^ i' * c ^ (j' + l * i') * z ^ (l * j' + i' * l.choose 2) * b ^ l) * z ^ k) *
              z ^ k' * b ^ l' := by rw [maxclass_conj_ac hz hac hba hbc l i' j']
        _ = a ^ i * (c ^ j * a ^ i') * c ^ (j' + l * i') * z ^ (l * j' + i' * l.choose 2) *
              (b ^ l * z ^ k * z ^ k') * b ^ l' := by group
        _ = a ^ i * (a ^ i' * c ^ j) * c ^ (j' + l * i') * z ^ (l * j' + i' * l.choose 2) *
              ((z ^ k * z ^ k') * b ^ l) * b ^ l' := by
              rw [hac_pow j i', ← hzc (b ^ l) k, mul_assoc (z ^ k), ← hzc (b ^ l) k']; group
        _ = (a ^ i * a ^ i') * (c ^ j * c ^ (j' + l * i')) *
              (z ^ (l * j' + i' * l.choose 2) * z ^ k * z ^ k') * (b ^ l * b ^ l') := by group
        _ = (a ^ ri * z ^ (qi * s.val)) * c ^ (j + j' + l * i') *
              (z ^ (l * j' + i' * l.choose 2) * z ^ k * z ^ k') * (z ^ (ql * t.val) * b ^ rl) := by
              rw [← pow_add a, ← pow_add c, ← add_assoc j j', hai, ← pow_add b, hbl]
        _ = a ^ ri * (z ^ (qi * s.val) * c ^ (j + j' + l * i')) *
              (z ^ (l * j' + i' * l.choose 2) * z ^ k * z ^ k' * z ^ (ql * t.val)) * b ^ rl := by group
        _ = a ^ ri * (c ^ (j + j' + l * i') * z ^ (qi * s.val)) *
              (z ^ (l * j' + i' * l.choose 2) * z ^ k * z ^ k' * z ^ (ql * t.val)) * b ^ rl := by
              rw [hzc (c ^ (j + j' + l * i')) (qi * s.val)]
        _ = a ^ ri * c ^ ((j + j' + l * i') % p) *
              z ^ (qi * s.val + ql * t.val + k + k' + (l * j' + i' * l.choose 2)) * b ^ rl := by
              rw [← hc_mod (j + j' + l * i')]
              have hzm : z ^ (qi * s.val) * (z ^ (l * j' + i' * l.choose 2) * z ^ k * z ^ k' * z ^ (ql * t.val)) =
                  z ^ (qi * s.val + ql * t.val + k + k' + (l * j' + i' * l.choose 2)) := by
                simp only [← pow_add]; congr 1; omega
              calc a ^ ri * (c ^ (j + j' + l * i') * z ^ (qi * s.val)) *
                    (z ^ (l * j' + i' * l.choose 2) * z ^ k * z ^ k' * z ^ (ql * t.val)) * b ^ rl
                  = a ^ ri * c ^ (j + j' + l * i') *
                    (z ^ (qi * s.val) * (z ^ (l * j' + i' * l.choose 2) * z ^ k * z ^ k' * z ^ (ql * t.val))) *
                    b ^ rl := by group
                _ = a ^ ri * c ^ (j + j' + l * i') *
                    z ^ (qi * s.val + ql * t.val + k + k' + (l * j' + i' * l.choose 2)) * b ^ rl := by rw [hzm]
    rw [hstep]
    have hz_eq : z ^ (qi * s.val + ql * t.val + k + k' + (l * j' + i' * l.choose 2)) =
        z ^ ((qi : ZMod p) * s + (ql : ZMod p) * t + (k : ZMod p) + (k' : ZMod p) +
          ((l * j' + i' * l.choose 2 : ℕ) : ZMod p)).val := by
      apply hz_zmod; push_cast; simp only [ZMod.natCast_zmod_val]
    rw [hz_eq]
  obtain ⟨a₁, c₁, z₁, b₁, hz₁, hoz₁, hac₁, hcp₁, hcn₁, hap₁, han₁, hba₁, hbc₁, hbp₁, hbn₁⟩ := h₁
  obtain ⟨a₂, c₂, z₂, b₂, hz₂, hoz₂, hac₂, hcp₂, hcn₂, hap₂, han₂, hba₂, hbc₂, hbp₂, hbn₂⟩ := h₂
  obtain ⟨hbij₁, hmul₁⟩ := hparam hc₁ a₁ c₁ z₁ b₁ hz₁ hoz₁ hac₁ hcp₁ hcn₁ hap₁ han₁ hba₁ hbc₁ hbp₁ hbn₁
  obtain ⟨hbij₂, hmul₂⟩ := hparam hc₂ a₂ c₂ z₂ b₂ hz₂ hoz₂ hac₂ hcp₂ hcn₂ hap₂ han₂ hba₂ hbc₂ hbp₂ hbn₂
  let e₁ := Equiv.ofBijective _ hbij₁
  let e₂ := Equiv.ofBijective _ hbij₂
  refine ⟨{
    toEquiv := e₁.symm.trans e₂
    map_mul' := fun u v => by
      obtain ⟨u₁, rfl⟩ := e₁.surjective u
      obtain ⟨u₂, rfl⟩ := e₁.surjective v
      have h1 : e₁ u₁ * e₁ u₂ = e₁ (mulMC u₁ u₂) := (hmul₁ u₁ u₂).symm
      change e₂ (e₁.symm (e₁ u₁ * e₁ u₂)) = e₂ (e₁.symm (e₁ u₁)) * e₂ (e₁.symm (e₁ u₂))
      rw [h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hmul₂ u₁ u₂ }⟩

-- Center of order p: impossible if p = 2 and exp <= 4; reduces to 6 presentations if p >= 3!
private lemma quotient_center_nonabelian_of_card_p {p : ℕ} [hp : Fact p.Prime]
    {H : Type} [Group H] (hcard : Nat.card H = p ^ 4)
    (hzcard : Nat.card (Subgroup.center H) = p) :
    ∃ u v : H ⧸ Subgroup.center H, u * v ≠ v * u := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.out.ne_zero)
  let Z := Subgroup.center H
  have hQ_card : Nat.card (H ⧸ Z) = p ^ 3 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hcard, hzcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [← hmul]; ring)
  by_contra hcomm_Q
  push Not at hcomm_Q
  have hcomm_Z : ∀ x y : H, x * y * x⁻¹ * y⁻¹ ∈ Z := fun x y => by
    apply (QuotientGroup.eq_one_iff _).mp
    have hcomm_Q' : ∀ u v : H ⧸ Z, u * v = v * u := hcomm_Q
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hcomm_Q' (QuotientGroup.mk x) (QuotientGroup.mk y)]; group
  have hZ_pow : ∀ u ∈ Z, u ^ p = 1 := fun u hu => by
    have hd : orderOf (⟨u, hu⟩ : Z) ∣ p := hzcard ▸ orderOf_dvd_natCard _
    have hd' : orderOf u ∣ p := by simpa using hd
    exact orderOf_dvd_iff_pow_eq_one.mp hd'
  have hpow_Z : ∀ x : H, x ^ p ∈ Z := fun x => by
    rw [Subgroup.mem_center_iff]
    intro y
    have h1 := central_comm_pow_right (hcomm_Z y x) rfl p
    rw [hZ_pow _ (hcomm_Z y x), mul_one] at h1
    have := congrArg (· * y) h1
    simpa [mul_assoc] using this
  have hQ_exp : ∀ q : H ⧸ Z, q ^ p = 1 := fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hpow_Z x)
  obtain ⟨eQ⟩ := abelian_elem_order_p hQ_card hcomm_Q hQ_exp
  -- Pick generator z of Z (order p) and lift basis e₁, e₂, e₃ of Q to g₁, g₂, g₃ ∈ H!
  have hZ_cyc : IsCyclic Z := isCyclic_of_prime_card hzcard
  obtain ⟨z₀, hz₀⟩ := hZ_cyc.exists_generator
  have hoz : orderOf z₀.1 = p := by
    have h1 : orderOf z₀ = p := by
      rw [← Nat.card_zpowers]
      have htop : Subgroup.zpowers z₀ = ⊤ := eq_top_iff.mpr fun u _ => hz₀ u
      rw [htop, Nat.card_congr Subgroup.topEquiv.toEquiv, hzcard]
    simpa using h1
  have hzp : z₀.1 ^ p = 1 := by rw [← hoz, pow_orderOf_eq_one]
  have hZ_gen : ∀ u ∈ Z, ∃ c : ZMod p, u = z₀.1 ^ c.val := fun u hu => by
    obtain ⟨k, hkt, hk⟩ := mem_zpowers_nat_pow hp.out.pos (Subtype.ext hzp) (hz₀ ⟨u, hu⟩)
    exact ⟨(k : ZMod p), by rw [ZMod.val_natCast_of_lt hkt]; exact (congrArg Subtype.val hk).symm⟩
  let q1 : H ⧸ Z := eQ.symm (Multiplicative.ofAdd ![1, 0, 0])
  let q2 : H ⧸ Z := eQ.symm (Multiplicative.ofAdd ![0, 1, 0])
  let q3 : H ⧸ Z := eQ.symm (Multiplicative.ofAdd ![0, 0, 1])
  obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective q1
  obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective q2
  obtain ⟨g₃, hg₃⟩ := QuotientGroup.mk_surjective q3
  obtain ⟨c₃, hc₃⟩ := hZ_gen (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) (hcomm_Z g₁ g₂)
  obtain ⟨c₁, hc₁⟩ := hZ_gen (g₂ * g₃ * g₂⁻¹ * g₃⁻¹) (hcomm_Z g₂ g₃)
  obtain ⟨c₂, hc₂⟩ := hZ_gen (g₃ * g₁ * g₃⁻¹ * g₁⁻¹) (hcomm_Z g₃ g₁)
  -- Every element of H is g₁^i * g₂^j * g₃^k * z (z ∈ Z), so commuting with g₁, g₂, g₃ implies ∈ Z!
  have hcent_of_comm3 : ∀ x : H, x * g₁ = g₁ * x → x * g₂ = g₂ * x → x * g₃ = g₃ * x → x ∈ Z := by
    intro x h1 h2 h3
    rw [Subgroup.mem_center_iff]
    intro y
    let v : Fin 3 → ZMod p := Multiplicative.toAdd (eQ (QuotientGroup.mk y))
    have hqy : QuotientGroup.mk y = q1 ^ (v 0).val * q2 ^ (v 1).val * q3 ^ (v 2).val := by
      apply eQ.injective
      rw [map_mul, map_mul, map_pow, map_pow, map_pow]
      simp only [q1, q2, q3, MulEquiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd]
      ext i
      fin_cases i <;>
        simp [v, Pi.add_apply, nsmul_eq_mul]
    have hy_mem : (g₁ ^ (v 0).val * g₂ ^ (v 1).val * g₃ ^ (v 2).val)⁻¹ * y ∈ Z := by
      apply (QuotientGroup.eq_one_iff _).mp
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_pow, hg₁, hg₂, hg₃, hqy, inv_mul_cancel]
    set z := (g₁ ^ (v 0).val * g₂ ^ (v 1).val * g₃ ^ (v 2).val)⁻¹ * y
    have hy_eq : y = g₁ ^ (v 0).val * g₂ ^ (v 1).val * g₃ ^ (v 2).val * z := by dsimp [z]; group
    have hcz : z * x = x * z := (Subgroup.mem_center_iff.mp hy_mem x).symm
    have hcp1 : g₁ ^ (v 0).val * x = x * g₁ ^ (v 0).val := (Commute.pow_left h1.symm _)
    have hcp2 : g₂ ^ (v 1).val * x = x * g₂ ^ (v 1).val := (Commute.pow_left h2.symm _)
    have hcp3 : g₃ ^ (v 2).val * x = x * g₃ ^ (v 2).val := (Commute.pow_left h3.symm _)
    rw [hy_eq]
    calc g₁ ^ (v 0).val * g₂ ^ (v 1).val * g₃ ^ (v 2).val * z * x
        = g₁ ^ (v 0).val * g₂ ^ (v 1).val * g₃ ^ (v 2).val * (z * x) := by group
      _ = g₁ ^ (v 0).val * g₂ ^ (v 1).val * (g₃ ^ (v 2).val * x) * z := by rw [hcz]; group
      _ = g₁ ^ (v 0).val * (g₂ ^ (v 1).val * x) * g₃ ^ (v 2).val * z := by rw [hcp3]; group
      _ = (g₁ ^ (v 0).val * x) * g₂ ^ (v 1).val * g₃ ^ (v 2).val * z := by rw [hcp2]; group
      _ = x * (g₁ ^ (v 0).val * g₂ ^ (v 1).val * g₃ ^ (v 2).val * z) := by rw [hcp1]; group
  -- Helper: [a * b, w] = [a, w] * [b, w] in class 2!
  have hcomm_mul_left : ∀ a b w : H,
      (a * b) * w * (a * b)⁻¹ * w⁻¹ = (a * w * a⁻¹ * w⁻¹) * (b * w * b⁻¹ * w⁻¹) := fun a b w => by
    have hbw : b * w * b⁻¹ = (b * w * b⁻¹ * w⁻¹) * w := by group
    have hcent := Subgroup.mem_center_iff.mp (hcomm_Z b w)
    calc (a * b) * w * (a * b)⁻¹ * w⁻¹
        = a * (b * w * b⁻¹) * a⁻¹ * w⁻¹ := by group
      _ = a * ((b * w * b⁻¹ * w⁻¹) * w) * a⁻¹ * w⁻¹ := by conv_lhs => rw [hbw]
      _ = (a * (b * w * b⁻¹ * w⁻¹)) * w * a⁻¹ * w⁻¹ := by group
      _ = ((b * w * b⁻¹ * w⁻¹) * a) * w * a⁻¹ * w⁻¹ := by rw [hcent a]
      _ = (b * w * b⁻¹ * w⁻¹) * (a * w * a⁻¹ * w⁻¹) := by group
      _ = (a * w * a⁻¹ * w⁻¹) * (b * w * b⁻¹ * w⁻¹) := (hcent _).symm
  have hcomm_pow_left : ∀ (a w : H) (n : ℕ),
      a ^ n * w * (a ^ n)⁻¹ * w⁻¹ = (a * w * a⁻¹ * w⁻¹) ^ n := fun a w n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, hcomm_mul_left, ih, pow_succ]
  have hz_mod : ∀ m : ℕ, z₀.1 ^ m = z₀.1 ^ (m % p) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hzp, one_pow, one_mul]
  have hz_inv_eq : ∀ d : ZMod p, (z₀.1 ^ d.val)⁻¹ = z₀.1 ^ (-d).val := fun d => by
    apply mul_left_cancel (a := z₀.1 ^ d.val)
    rw [mul_inv_cancel, ← pow_add]
    have hd : p ∣ d.val + (-d).val := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
    obtain ⟨q, hq⟩ := hd; rw [hq, pow_mul, hzp, one_pow]
  have hcomm_skew : ∀ a b : H, b * a * b⁻¹ * a⁻¹ = (a * b * a⁻¹ * b⁻¹)⁻¹ := fun a b => by group
  by_cases hc0 : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0
  · rcases hc0 with ⟨rfl, rfl, rfl⟩
    have hg1_Z : g₁ ∈ Z := hcent_of_comm3 g₁ rfl
      (by have : g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = 1 := by simpa using hc₃
          have := congrArg (· * g₂ * g₁) this; simpa [mul_assoc] using this)
      (by have : g₃ * g₁ * g₃⁻¹ * g₁⁻¹ = 1 := by simpa using hc₂
          have := congrArg (· * g₁ * g₃) this; simpa [mul_assoc] using this.symm)
    have hq1_eq1 : q1 = 1 := by rw [← hg₁]; exact (QuotientGroup.eq_one_iff g₁).mpr hg1_Z
    have h10 : (1 : ZMod p) = 0 := by
      have h := congrFun (congrArg (fun u => Multiplicative.toAdd (eQ u)) hq1_eq1) 0
      simp [q1] at h
    exact one_ne_zero h10
  · -- g := g₁^c₁ * g₂^c₂ * g₃^c₃ ∉ Z yet commutes with g₁, g₂, g₃!
    let g := g₁ ^ c₁.val * g₂ ^ c₂.val * g₃ ^ c₃.val
    have hcomm_g : ∀ w : H, g * w * g⁻¹ * w⁻¹ =
        (g₁ * w * g₁⁻¹ * w⁻¹) ^ c₁.val * (g₂ * w * g₂⁻¹ * w⁻¹) ^ c₂.val * (g₃ * w * g₃⁻¹ * w⁻¹) ^ c₃.val := fun w => by
      dsimp [g]; rw [hcomm_mul_left, hcomm_mul_left, hcomm_pow_left, hcomm_pow_left, hcomm_pow_left]
    have hmul_zero : ∀ u v : ZMod p, u + v = 0 → z₀.1 ^ u.val * z₀.1 ^ v.val = 1 := fun u v huv => by
      rw [← pow_add, hz_mod]
      have h0 : (u.val + v.val) % p = 0 := by
        have h := congrArg ZMod.val (show ((u.val + v.val : ℕ) : ZMod p) = 0 by push_cast; simpa using huv)
        rw [ZMod.val_natCast, ZMod.val_zero] at h; exact h
      rw [h0, pow_zero]
    have hcomm_eq_one : ∀ a b : H, a * b * a⁻¹ * b⁻¹ = 1 → a * b = b * a := fun a b h => by
      have := congrArg (· * b * a) h; simpa [mul_assoc] using this
    have hg_g1 : g * g₁ = g₁ * g := by
      apply hcomm_eq_one
      rw [hcomm_g g₁]
      have h11 : g₁ * g₁ * g₁⁻¹ * g₁⁻¹ = 1 := by group
      have h21 : g₂ * g₁ * g₂⁻¹ * g₁⁻¹ = z₀.1 ^ (-c₃).val := by rw [hcomm_skew, hc₃, hz_inv_eq]
      rw [h11, one_pow, one_mul, h21, hc₂, ← pow_mul, ← pow_mul, ← pow_add, hz_mod]
      have h0 : ((-c₃).val * c₂.val + c₂.val * c₃.val) % p = 0 := by
        have h := congrArg ZMod.val (show (((-c₃).val * c₂.val + c₂.val * c₃.val : ℕ) : ZMod p) = 0 by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring)
        rw [ZMod.val_natCast, ZMod.val_zero] at h; exact h
      rw [h0, pow_zero]
    have hg_g2 : g * g₂ = g₂ * g := by
      apply hcomm_eq_one
      rw [hcomm_g g₂]
      have h22 : g₂ * g₂ * g₂⁻¹ * g₂⁻¹ = 1 := by group
      have h32 : g₃ * g₂ * g₃⁻¹ * g₂⁻¹ = z₀.1 ^ (-c₁).val := by rw [hcomm_skew, hc₁, hz_inv_eq]
      rw [h22, one_pow, mul_one, hc₃, h32, ← pow_mul, ← pow_mul, ← pow_add, hz_mod]
      have h0 : (c₃.val * c₁.val + (-c₁).val * c₃.val) % p = 0 := by
        have h := congrArg ZMod.val (show ((c₃.val * c₁.val + (-c₁).val * c₃.val : ℕ) : ZMod p) = 0 by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring)
        rw [ZMod.val_natCast, ZMod.val_zero] at h; exact h
      rw [h0, pow_zero]
    have hg_g3 : g * g₃ = g₃ * g := by
      apply hcomm_eq_one
      rw [hcomm_g g₃]
      have h33 : g₃ * g₃ * g₃⁻¹ * g₃⁻¹ = 1 := by group
      have h13 : g₁ * g₃ * g₁⁻¹ * g₃⁻¹ = z₀.1 ^ (-c₂).val := by rw [hcomm_skew, hc₂, hz_inv_eq]
      rw [h33, one_pow, mul_one, h13, hc₁, ← pow_mul, ← pow_mul, ← pow_add, hz_mod]
      have h0 : ((-c₂).val * c₁.val + c₁.val * c₂.val) % p = 0 := by
        have h := congrArg ZMod.val (show (((-c₂).val * c₁.val + c₁.val * c₂.val : ℕ) : ZMod p) = 0 by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring)
        rw [ZMod.val_natCast, ZMod.val_zero] at h; exact h
      rw [h0, pow_zero]
    have hg_Z : g ∈ Z := hcent_of_comm3 g hg_g1 hg_g2 hg_g3
    have hqg1 : (QuotientGroup.mk g : H ⧸ Z) = 1 := (QuotientGroup.eq_one_iff g).mpr hg_Z
    have hq_exp_eq : QuotientGroup.mk g = q1 ^ c₁.val * q2 ^ c₂.val * q3 ^ c₃.val := by
      dsimp [g]
      rw [hg₁, hg₂, hg₃]
    rw [hq_exp_eq] at hqg1
    have he := congrArg eQ hqg1
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_one] at he
    have he' := congrArg Multiplicative.toAdd he
    simp only [q1, q2, q3, MulEquiv.apply_symm_apply, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_one] at he'
    apply hc0
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrFun he' 0
      simpa [Pi.add_apply, Pi.mul_apply, ZMod.natCast_zmod_val] using h0
    · have h1 := congrFun he' 1
      simpa [Pi.add_apply, Pi.mul_apply, ZMod.natCast_zmod_val] using h1
    · have h2 := congrFun he' 2
      simpa [Pi.add_apply, Pi.mul_apply, ZMod.natCast_zmod_val] using h2

private lemma classify_center_p {p : ℕ} [hp : Fact p.Prime] {H : Type} [Group H]
    (hcard : Nat.card H = p ^ 4)
    (hexp2 : ∀ g : H, g ^ (p ^ 2) = 1)
    (hzcard : Nat.card (Subgroup.center H) = p)
    (ν : ZMod p) (hν : p ≠ 2 → ¬ IsSquare ν) :
    p ≠ 2 ∧
    (HasMaxClassPres p 0 0 H ∨ HasMaxClassPres p 0 1 H ∨
     HasMaxClassPres p 1 0 H ∨ HasMaxClassPres p ν 0 H ∨
     HasMaxClassPres p 1 1 H ∨ HasMaxClassPres p ν 1 H) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.out.ne_zero)
  let Z := Subgroup.center H
  have hQ_card : Nat.card (H ⧸ Z) = p ^ 3 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hcard, hzcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [← hmul]; ring)
  have hQ_nonab := quotient_center_nonabelian_of_card_p hcard hzcard
  -- Center of Q has order p!
  have hZQ_card : Nat.card (Subgroup.center (H ⧸ Z)) = p := by
    have hpg : IsPGroup p (H ⧸ Z) := IsPGroup.of_card hQ_card
    have : Nontrivial (H ⧸ Z) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hQ_card]
      have := Nat.pow_le_pow_left hp.out.two_le 3; omega
    have hnt : Nontrivial (Subgroup.center (H ⧸ Z)) := hpg.center_nontrivial
    have hgt1 : 1 < Nat.card (Subgroup.center (H ⧸ Z)) := Finite.one_lt_card_iff_nontrivial.mpr hnt
    have hdvd : Nat.card (Subgroup.center (H ⧸ Z)) ∣ p ^ 3 :=
      hQ_card ▸ Subgroup.card_subgroup_dvd_card _
    obtain ⟨e, he3, heq⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    interval_cases e
    · rw [pow_zero] at heq; omega
    · rwa [pow_one] at heq
    · exfalso; obtain ⟨u, v, huv⟩ := hQ_nonab
      have hq2 : Nat.card ((H ⧸ Z) ⧸ Subgroup.center (H ⧸ Z)) = p := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (H ⧸ Z))
        rw [hQ_card, heq] at hmul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) (by rw [← hmul]; ring)
      exact huv (abelian_of_quotient_center_cyclic (isCyclic_of_prime_card hq2) u v)
    · exfalso; obtain ⟨u, v, huv⟩ := hQ_nonab
      have htop : Subgroup.center (H ⧸ Z) = ⊤ := (Subgroup.card_eq_iff_eq_top _).mp (by rw [heq, hQ_card])
      exact huv ((Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top u) v).symm)
  -- Preimage Z₂ of Z(H/Z) in H has order p^2 and is normal!
  let π := QuotientGroup.mk' Z
  let Z₂ : Subgroup H := Subgroup.comap π (Subgroup.center (H ⧸ Z))
  have hZ_le_Z2 : Z ≤ Z₂ := fun g hg => by
    show π g ∈ Subgroup.center (H ⧸ Z)
    have h1 : π g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [h1]; exact Subgroup.one_mem _
  have hZ2_card : Nat.card Z₂ = p ^ 2 := by
    let ψ : Z₂ →* Subgroup.center (H ⧸ Z) :=
      { toFun := fun g => ⟨π g.1, g.2⟩
        map_one' := by ext; simp [π]
        map_mul' := fun x y => by ext; simp [π] }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨⟨g, hq⟩, rfl⟩
    have hker_card : Nat.card ψ.ker = p := by
      let eK : Z ≃ ψ.ker :=
        { toFun := fun z => ⟨⟨z.1, hZ_le_Z2 z.2⟩, by ext; exact (QuotientGroup.eq_one_iff z.1).mpr z.2⟩
          invFun := fun k => ⟨k.1.1, (QuotientGroup.eq_one_iff k.1.1).mp (congrArg Subtype.val k.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_congr eK, hzcard]
    have hrange : ψ.range = ⊤ := eq_top_iff.mpr fun x _ => hψ_surj x
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    have hqeq : Nat.card (Z₂ ⧸ ψ.ker) = Nat.card (Subgroup.center (H ⧸ Z)) := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hrange,
          Nat.card_congr Subgroup.topEquiv.toEquiv]
    rw [hqeq, hZQ_card, hker_card] at hmul
    rw [hmul, sq]
  have hZ2_comm_Z : ∀ g ∈ Z₂, ∀ h : H, h * g * h⁻¹ * g⁻¹ ∈ Z := fun g hg h => by
    apply (QuotientGroup.eq_one_iff _).mp
    have hc := Subgroup.mem_center_iff.mp hg (π h)
    change π (h * g * h⁻¹ * g⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [hc]; group
  have hZ2_norm : Z₂.Normal := by
    constructor; intro g hg h
    show π (h * g * h⁻¹) ∈ Subgroup.center (H ⧸ Z)
    have hc := Subgroup.mem_center_iff.mp hg (π h)
    have : π (h * g * h⁻¹) = π g := by
      simp only [map_mul, map_inv, hc, mul_inv_cancel_right]
    rw [this]; exact hg
  have hZ2_ne_Z : Z₂ ≠ Z := by
    intro heq; rw [heq, hzcard] at hZ2_card
    have : p < p ^ 2 := by have := hp.out.two_le; nlinarith
    omega
  obtain ⟨c₀, hc₀_Z2, hc₀_notZ⟩ : ∃ c₀ ∈ Z₂, c₀ ∉ Z := by
    by_contra hall; push Not at hall
    exact hZ2_ne_Z (le_antisymm (fun g hg => hall g hg) hZ_le_Z2)
  -- Homomorphism φ : H →* Z given by h ↦ [h, c₀]; its kernel M has order p^3 and is ABELIAN!
  let φ : H →* Z :=
    { toFun := fun h => ⟨h * c₀ * h⁻¹ * c₀⁻¹, hZ2_comm_Z c₀ hc₀_Z2 h⟩
      map_one' := by ext; simp
      map_mul' := fun h₁ h₂ => by
        ext
        change (h₁ * h₂) * c₀ * (h₁ * h₂)⁻¹ * c₀⁻¹ =
          (h₁ * c₀ * h₁⁻¹ * c₀⁻¹) * (h₂ * c₀ * h₂⁻¹ * c₀⁻¹)
        have hc2 := hZ2_comm_Z c₀ hc₀_Z2 h₂
        have hcent := Subgroup.mem_center_iff.mp hc2
        have hstep : h₂ * c₀ * h₂⁻¹ = (h₂ * c₀ * h₂⁻¹ * c₀⁻¹) * c₀ := by group
        calc (h₁ * h₂) * c₀ * (h₁ * h₂)⁻¹ * c₀⁻¹
            = h₁ * (h₂ * c₀ * h₂⁻¹) * h₁⁻¹ * c₀⁻¹ := by group
          _ = h₁ * ((h₂ * c₀ * h₂⁻¹ * c₀⁻¹) * c₀) * h₁⁻¹ * c₀⁻¹ := by conv_lhs => rw [hstep]
          _ = (h₁ * (h₂ * c₀ * h₂⁻¹ * c₀⁻¹)) * c₀ * h₁⁻¹ * c₀⁻¹ := by group
          _ = ((h₂ * c₀ * h₂⁻¹ * c₀⁻¹) * h₁) * c₀ * h₁⁻¹ * c₀⁻¹ := by rw [hcent h₁]
          _ = (h₂ * c₀ * h₂⁻¹ * c₀⁻¹) * (h₁ * c₀ * h₁⁻¹ * c₀⁻¹) := by group
          _ = (h₁ * c₀ * h₁⁻¹ * c₀⁻¹) * (h₂ * c₀ * h₂⁻¹ * c₀⁻¹) := (hcent _).symm }
  let M : Subgroup H := φ.ker
  have hφ_nt : ∃ b : H, φ b ≠ 1 := by
    by_contra htriv; push Not at htriv
    apply hc₀_notZ
    rw [Subgroup.mem_center_iff]
    intro h
    have h1 : h * c₀ * h⁻¹ * c₀⁻¹ = 1 := congrArg Subtype.val (htriv h)
    have := congrArg (· * c₀ * h) h1
    simpa [mul_assoc] using this
  have hφ_range_top : φ.range = ⊤ := by
    have hd : Nat.card φ.range ∣ p := hzcard ▸ Subgroup.card_subgroup_dvd_card φ.range
    rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
    · exfalso; obtain ⟨b, hb⟩ := hφ_nt
      have : Subsingleton φ.range := (Nat.card_eq_one_iff_unique.mp h1).1
      have hsub : (⟨φ b, b, rfl⟩ : φ.range) = ⟨1, 1, map_one φ⟩ := Subsingleton.elim _ _
      exact hb (congrArg Subtype.val hsub)
    · exact (Subgroup.card_eq_iff_eq_top _).mp (by rw [hp', hzcard])
  have hM_card : Nat.card M = p ^ 3 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    have hqeq : Nat.card (H ⧸ M) = p := by
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv, hφ_range_top,
          Nat.card_congr Subgroup.topEquiv.toEquiv, hzcard]
    rw [hcard, hqeq] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [← hmul]; ring)
  have hM_norm : M.Normal := MonoidHom.normal_ker φ
  -- Show Z₂ ≤ Z(M), so M is ABELIAN!
  have hZ2_ab : ∀ x y : Z₂, x * y = y * x := comm_of_card_prime_sq hZ2_card
  have hZ2_le_M : Z₂ ≤ M := fun g hg => by
    change φ g = 1; ext
    change g * c₀ * g⁻¹ * c₀⁻¹ = 1
    have hc : g * c₀ = c₀ * g := congrArg Subtype.val (hZ2_ab ⟨g, hg⟩ ⟨c₀, hc₀_Z2⟩)
    rw [hc]; group
  have hZ2_sub_Z_M : ∀ g ∈ Z₂, ∀ m ∈ M, m * g = g * m := by
    -- Every element of Z₂ is c₀^j * z (z ∈ Z), and every m ∈ M commutes with c₀ and Z!
    have hZ2_gen : ∀ g ∈ Z₂, ∃ j : ℕ, ∃ z ∈ Z, g = c₀ ^ j * z := by
      have hcard_Z_sub : Nat.card (Z.subgroupOf Z₂) = p := by
        let e : Z ≃ Z.subgroupOf Z₂ :=
          { toFun := fun z => ⟨⟨z.1, hZ_le_Z2 z.2⟩, z.2⟩
            invFun := fun z => ⟨z.1.1, z.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Nat.card_congr e, hzcard]
      have : (Z.subgroupOf Z₂).Normal :=
        normal_of_index_prime_pGroup hZ2_card (by decide) _ (by simpa using hcard_Z_sub)
      have hqcard : Nat.card (Z₂ ⧸ Z.subgroupOf Z₂) = p := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf Z₂)
        rw [hZ2_card, hcard_Z_sub] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by rw [← hmul]; ring)
      let qc : Z₂ ⧸ Z.subgroupOf Z₂ := QuotientGroup.mk ⟨c₀, hc₀_Z2⟩
      have hqc_ord : orderOf qc = p := by
        have hd : orderOf qc ∣ p := hqcard ▸ orderOf_dvd_natCard qc
        rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
        · exact absurd ((QuotientGroup.eq_one_iff (⟨c₀, hc₀_Z2⟩ : Z₂)).mp (orderOf_eq_one_iff.mp h1)) hc₀_notZ
        · exact hp'
      have htop : Subgroup.zpowers qc = ⊤ :=
        (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hqc_ord, hqcard])
      have hqcp : qc ^ p = 1 := by rw [← hqc_ord, pow_orderOf_eq_one]
      intro g hg
      obtain ⟨j, _, hj⟩ := mem_zpowers_nat_pow hp.out.pos hqcp
        (htop.symm ▸ Subgroup.mem_top (QuotientGroup.mk (⟨g, hg⟩ : Z₂)))
      have hmem' : (⟨c₀, hc₀_Z2⟩ : Z₂)⁻¹ ^ j * ⟨g, hg⟩ ∈ Z.subgroupOf Z₂ := by
        apply (QuotientGroup.eq_one_iff _).mp
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv, inv_pow, hj, inv_mul_cancel]
      refine ⟨j, (c₀ ^ j)⁻¹ * g, ?_, by group⟩
      simpa [Subgroup.mem_subgroupOf, inv_pow] using hmem'
    intro g hg m hm
    obtain ⟨j, z, hz, rfl⟩ := hZ2_gen g hg
    have hmc0 : m * c₀ = c₀ * m := by
      have h1 : m * c₀ * m⁻¹ * c₀⁻¹ = 1 := congrArg Subtype.val hm
      have := congrArg (· * c₀ * m) h1; simpa [mul_assoc] using this
    have hmcj : m * c₀ ^ j = c₀ ^ j * m := Commute.pow_right hmc0 j
    have hmz : m * z = z * m := Subgroup.mem_center_iff.mp hz m
    calc m * (c₀ ^ j * z) = (m * c₀ ^ j) * z := by group
      _ = (c₀ ^ j * m) * z := by rw [hmcj]
      _ = c₀ ^ j * (m * z) := by group
      _ = c₀ ^ j * (z * m) := by rw [hmz]
      _ = (c₀ ^ j * z) * m := by group
  have hM_comm : ∀ x y : M, x * y = y * x := by
    have hle : Z₂.subgroupOf M ≤ Subgroup.center M := fun g hg => by
      rw [Subgroup.mem_center_iff]; intro m; ext; exact hZ2_sub_Z_M g.1 hg m.1 m.2
    have hcard_Z2M : Nat.card (Z₂.subgroupOf M) = p ^ 2 := by
      let e : Z₂ ≃ Z₂.subgroupOf M :=
        { toFun := fun g => ⟨⟨g.1, hZ2_le_M g.2⟩, g.2⟩
          invFun := fun g => ⟨g.1.1, g.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_congr e, hZ2_card]
    have hZM_dvd : Nat.card (Subgroup.center M) ∣ p ^ 3 := hM_card ▸ Subgroup.card_subgroup_dvd_card _
    have hZM_ge : p ^ 2 ≤ Nat.card (Subgroup.center M) := hcard_Z2M ▸ Subgroup.card_le_of_le hle
    obtain ⟨e, he3, heq⟩ := (Nat.dvd_prime_pow hp.out).mp hZM_dvd
    have he23 : e = 2 ∨ e = 3 := by
      have hp2 : 2 ≤ p := hp.out.two_le
      interval_cases e
      · rw [pow_zero] at heq; nlinarith
      · rw [pow_one] at heq; nlinarith
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases he23 with rfl | rfl
    · have hqM : Nat.card (M ⧸ Subgroup.center M) = p := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center M)
        rw [hM_card, heq] at hmul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) (by rw [← hmul]; ring)
      exact abelian_of_quotient_center_cyclic (isCyclic_of_prime_card hqM)
    · have htop : Subgroup.center M = ⊤ := (Subgroup.card_eq_iff_eq_top _).mp (by rw [heq, hM_card])
      intro x y
      exact (Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top x) y).symm
  -- Pick b ∈ H \ M and a ∈ M \ Z₂!
  obtain ⟨b₀, hb₀_ne⟩ := hφ_nt
  have hb₀_notM : b₀ ∉ M := hb₀_ne
  have hM_ne_Z2 : M ≠ Z₂ := by
    intro heq; rw [heq, hZ2_card] at hM_card
    have : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
    omega
  obtain ⟨a₀, ha₀_M, ha₀_notZ2⟩ : ∃ a₀ ∈ M, a₀ ∉ Z₂ := by
    by_contra hall; push Not at hall
    exact hM_ne_Z2 (le_antisymm (fun g hg => hall g hg) hZ2_le_M)
  -- Conjugation commutator T(m) = b₀ * m * b₀⁻¹ * m⁻¹ is a homomorphism M →* M with ker(T) = Z!
  let T : M →* M :=
    { toFun := fun m => ⟨b₀ * m.1 * b₀⁻¹ * m.1⁻¹,
        M.mul_mem (Subgroup.Normal.conj_mem hM_norm m.1 m.2 b₀) (M.inv_mem m.2)⟩
      map_one' := by ext; simp
      map_mul' := fun m₁ m₂ => by
        ext
        change b₀ * (m₁.1 * m₂.1) * b₀⁻¹ * (m₁.1 * m₂.1)⁻¹ =
          (b₀ * m₁.1 * b₀⁻¹ * m₁.1⁻¹) * (b₀ * m₂.1 * b₀⁻¹ * m₂.1⁻¹)
        have hcm1 : (b₀ * m₂.1 * b₀⁻¹) * m₁.1⁻¹ = m₁.1⁻¹ * (b₀ * m₂.1 * b₀⁻¹) :=
          congrArg Subtype.val (hM_comm ⟨_, Subgroup.Normal.conj_mem hM_norm m₂.1 m₂.2 b₀⟩ ⟨_, M.inv_mem m₁.2⟩)
        have hcm2 : m₂.1⁻¹ * m₁.1⁻¹ = m₁.1⁻¹ * m₂.1⁻¹ :=
          congrArg Subtype.val (hM_comm ⟨_, M.inv_mem m₂.2⟩ ⟨_, M.inv_mem m₁.2⟩)
        calc b₀ * (m₁.1 * m₂.1) * b₀⁻¹ * (m₁.1 * m₂.1)⁻¹
            = (b₀ * m₁.1 * b₀⁻¹) * (b₀ * m₂.1 * b₀⁻¹) * (m₂.1⁻¹ * m₁.1⁻¹) := by group
          _ = (b₀ * m₁.1 * b₀⁻¹) * ((b₀ * m₂.1 * b₀⁻¹) * m₁.1⁻¹) * m₂.1⁻¹ := by rw [hcm2]; group
          _ = (b₀ * m₁.1 * b₀⁻¹) * (m₁.1⁻¹ * (b₀ * m₂.1 * b₀⁻¹)) * m₂.1⁻¹ := by rw [hcm1]
          _ = (b₀ * m₁.1 * b₀⁻¹ * m₁.1⁻¹) * (b₀ * m₂.1 * b₀⁻¹ * m₂.1⁻¹) := by group }
  -- Every element of H is m * b₀^l (m ∈ M), so ker(T) = Z!
  have hQ_M_card : Nat.card (H ⧸ M) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    rw [hcard, hM_card] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 3) (by rw [← hmul]; ring)
  have hH_span_Mb : ∀ h : H, ∃ m ∈ M, ∃ l : ℕ, h = m * b₀ ^ l := by
    let qb : H ⧸ M := QuotientGroup.mk b₀
    have hqb_ord : orderOf qb = p := by
      have hd : orderOf qb ∣ p := hQ_M_card ▸ orderOf_dvd_natCard qb
      rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
      · exact absurd ((QuotientGroup.eq_one_iff b₀).mp (orderOf_eq_one_iff.mp h1)) hb₀_notM
      · exact hp'
    have htop : Subgroup.zpowers qb = ⊤ :=
      (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hqb_ord, hQ_M_card])
    have hqp : qb ^ p = 1 := by rw [← hqb_ord, pow_orderOf_eq_one]
    intro h
    obtain ⟨l, _, hl⟩ := mem_zpowers_nat_pow hp.out.pos hqp (htop.symm ▸ Subgroup.mem_top (QuotientGroup.mk h))
    have hm : h * (b₀ ^ l)⁻¹ ∈ M := by
      apply (QuotientGroup.eq_one_iff _).mp
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hl, mul_inv_cancel]
    exact ⟨h * (b₀ ^ l)⁻¹, hm, l, by group⟩
  have hkerT_iff : ∀ m : M, m ∈ T.ker ↔ m.1 ∈ Z := fun m => by
    constructor
    · intro hker
      have hmb : b₀ * m.1 = m.1 * b₀ := by
        have h1 : b₀ * m.1 * b₀⁻¹ * m.1⁻¹ = 1 := congrArg Subtype.val hker
        have := congrArg (· * m.1 * b₀) h1; simpa [mul_assoc] using this
      rw [Subgroup.mem_center_iff]
      intro h
      obtain ⟨m', hm', l, rfl⟩ := hH_span_Mb h
      have hmm : m' * m.1 = m.1 * m' := congrArg Subtype.val (hM_comm ⟨m', hm'⟩ m)
      have hbl : b₀ ^ l * m.1 = m.1 * b₀ ^ l := Commute.pow_left hmb l
      calc m' * b₀ ^ l * m.1 = m' * (b₀ ^ l * m.1) := by group
        _ = m' * (m.1 * b₀ ^ l) := by rw [hbl]
        _ = (m' * m.1) * b₀ ^ l := by group
        _ = (m.1 * m') * b₀ ^ l := by rw [hmm]
        _ = m.1 * (m' * b₀ ^ l) := by group
    · intro hmZ
      show T m = 1; ext
      change b₀ * m.1 * b₀⁻¹ * m.1⁻¹ = 1
      rw [Subgroup.mem_center_iff.mp hmZ b₀]; group
  -- Set c₁ := T(a₀) and z₁ := T(c₁)!
  let c₁ : H := (T ⟨a₀, ha₀_M⟩).1
  have hc₁_M : c₁ ∈ M := (T ⟨a₀, ha₀_M⟩).2
  have hc₁_Z2 : c₁ ∈ Z₂ := by
    -- H / Z₂ has order p^2 so it is abelian, hence [H, H] ≤ Z₂!
    have hQ2_card : Nat.card (H ⧸ Z₂) = p ^ 2 := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₂
      rw [hcard, hZ2_card] at hmul
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) (by rw [← hmul]; ring)
    have hQ2_comm := comm_of_card_prime_sq hQ2_card
    apply (QuotientGroup.eq_one_iff c₁).mp
    show QuotientGroup.mk (b₀ * a₀ * b₀⁻¹ * a₀⁻¹) = (1 : H ⧸ Z₂)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hQ2_comm (QuotientGroup.mk b₀) (QuotientGroup.mk a₀)]; group
  have hc₁_notZ : c₁ ∉ Z := by
    intro hcZ
    -- Then a₀ commutes with M AND [b₀, a₀] ∈ Z, so π a₀ ∈ Z(H/Z), contradicting a₀ ∉ Z₂!
    apply ha₀_notZ2
    show π a₀ ∈ Subgroup.center (H ⧸ Z)
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m', hm', l, rfl⟩ := hH_span_Mb h
    have hba_q : π b₀ * π a₀ = π a₀ * π b₀ := by
      have h1 : π (b₀ * a₀ * b₀⁻¹ * a₀⁻¹) = 1 := (QuotientGroup.eq_one_iff c₁).mpr hcZ
      simp only [map_mul, map_inv] at h1
      have := congrArg (· * π a₀ * π b₀) h1; simpa [mul_assoc] using this
    have hm_q : π m' * π a₀ = π a₀ * π m' := by
      have h1 : m' * a₀ = a₀ * m' := congrArg Subtype.val (hM_comm ⟨m', hm'⟩ ⟨a₀, ha₀_M⟩)
      rw [← map_mul, ← map_mul, h1]
    change π (m' * b₀ ^ l) * π a₀ = π a₀ * π (m' * b₀ ^ l)
    rw [map_mul, map_pow]
    calc π m' * π b₀ ^ l * π a₀ = π m' * (π b₀ ^ l * π a₀) := by group
      _ = π m' * (π a₀ * π b₀ ^ l) := by rw [Commute.pow_left hba_q l]
      _ = (π m' * π a₀) * π b₀ ^ l := by group
      _ = (π a₀ * π m') * π b₀ ^ l := by rw [hm_q]
      _ = π a₀ * (π m' * π b₀ ^ l) := by group
  let z₁ : H := (T ⟨c₁, hc₁_M⟩).1
  have hz₁_Z : z₁ ∈ Z := hZ2_comm_Z c₁ hc₁_Z2 b₀
  have hz₁_ne1 : z₁ ≠ 1 := fun h1 => hc₁_notZ ((hkerT_iff ⟨c₁, hc₁_M⟩).mp (Subtype.ext h1))
  have hoz₁ : orderOf z₁ = p := by
    have hd : orderOf (⟨z₁, hz₁_Z⟩ : Z) ∣ p := hzcard ▸ orderOf_dvd_natCard _
    have hd' : orderOf z₁ ∣ p := by simpa using hd
    rcases (Nat.dvd_prime hp.out).mp hd' with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hz₁_ne1
    · exact hp'
  have hz₁_p : z₁ ^ p = 1 := by rw [← hoz₁, pow_orderOf_eq_one]
  have ha₀c₁_comm : a₀ * c₁ = c₁ * a₀ := congrArg Subtype.val (hM_comm ⟨a₀, ha₀_M⟩ ⟨c₁, hc₁_M⟩)
  have hb₀a₀ : b₀ * a₀ * b₀⁻¹ = a₀ * c₁ := by
    have : c₁ = b₀ * a₀ * b₀⁻¹ * a₀⁻¹ := rfl
    have hcm : a₀ * c₁ = c₁ * a₀ := ha₀c₁_comm
    rw [hcm, this]; group
  have hb₀c₁ : b₀ * c₁ * b₀⁻¹ = c₁ * z₁ := by
    have : z₁ = b₀ * c₁ * b₀⁻¹ * c₁⁻¹ := rfl
    rw [Subgroup.mem_center_iff.mp hz₁_Z c₁, this]; group
  have hb₀p_M : b₀ ^ p ∈ M := by
    have : Fintype (H ⧸ M) := Fintype.ofFinite _
    have hq : (QuotientGroup.mk b₀ : H ⧸ M) ^ p = 1 := by
      rw [← hQ_M_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow] at hq
    exact (QuotientGroup.eq_one_iff (b₀ ^ p)).mp hq
  -- Key relation from b₀^p ∈ M (abelian): c₁^p * z₁^(p.choose 2) = 1!
  have hcp_rel : c₁ ^ p * z₁ ^ (p.choose 2) = 1 := by
    have h1 := maxclass_conj_a hz₁_Z ha₀c₁_comm hb₀a₀ hb₀c₁ p
    have hcomm_bpa : b₀ ^ p * a₀ = a₀ * b₀ ^ p := congrArg Subtype.val (hM_comm ⟨b₀ ^ p, hb₀p_M⟩ ⟨a₀, ha₀_M⟩)
    rw [hcomm_bpa] at h1
    have h2 : a₀ * (c₁ ^ p * z₁ ^ (p.choose 2)) = a₀ := by
      have := mul_right_cancel h1; simpa [mul_assoc] using this.symm
    exact mul_left_cancel (h2.trans (mul_one a₀).symm)
  -- Eliminate p = 2 immediately (forces a₀^4 = z₁ ≠ 1, contradicting hexp2)!
  have hp2 : p ≠ 2 := by
    intro hp2eq
    subst hp2eq
    rw [show Nat.choose 2 2 = 1 by decide, pow_one] at hcp_rel
    have hc1_sq : c₁ ^ 2 = z₁ := by
      have hzinv : z₁⁻¹ = z₁ := by apply mul_left_cancel (a := z₁); rw [mul_inv_cancel, ← sq, hz₁_p]
      rw [← hzinv]; exact eq_inv_of_mul_eq_one_left hcp_rel
    have hTa2 : T (⟨a₀, ha₀_M⟩ ^ 2) = T ⟨c₁, hc₁_M⟩ := by
      rw [map_pow]; ext; exact hc1_sq
    have ha2c_ker : (⟨a₀, ha₀_M⟩ ^ 2) * (⟨c₁, hc₁_M⟩)⁻¹ ∈ T.ker := by
      show T _ = 1; rw [map_mul, map_inv, hTa2, mul_inv_cancel]
    have ha2c_Z : a₀ ^ 2 * c₁⁻¹ ∈ Z := (hkerT_iff _).mp ha2c_ker
    have ha2c_sq : (a₀ ^ 2 * c₁⁻¹) ^ 2 = 1 := by
      have hd := orderOf_dvd_natCard (⟨a₀ ^ 2 * c₁⁻¹, ha2c_Z⟩ : Z)
      rw [hzcard] at hd
      exact orderOf_dvd_iff_pow_eq_one.mp (by simpa using hd)
    have hcomm_a2c : a₀ ^ 2 * c₁⁻¹ = c₁⁻¹ * a₀ ^ 2 :=
      congrArg Subtype.val (hM_comm (⟨a₀, ha₀_M⟩ ^ 2) (⟨c₁, hc₁_M⟩)⁻¹)
    have ha4 : a₀ ^ 4 = z₁ := by
      have h1 : (a₀ ^ 2) ^ 2 * (c₁⁻¹) ^ 2 = 1 := by
        rw [← Commute.mul_pow hcomm_a2c, ha2c_sq]
      have h2 : a₀ ^ 4 * (c₁ ^ 2)⁻¹ = 1 := by simpa [← pow_mul, inv_pow] using h1
      have h3 : a₀ ^ 4 = c₁ ^ 2 := mul_inv_eq_one.mp h2
      rw [h3, hc1_sq]
    have ha4_1 : a₀ ^ 4 = 1 := by simpa using hexp2 a₀
    exact hz₁_ne1 (ha4.symm.trans ha4_1)
  refine ⟨hp2, ?_⟩
  -- Now p >= 3 is ODD: p ∣ p.choose 2, so c₁^p = 1, a₀^p ∈ Z, b₀^p ∈ Z!
  have hc₁_p : c₁ ^ p = 1 := by
    obtain ⟨q, hq⟩ := odd_prime_dvd_choose_two hp.out hp2
    rw [hq, pow_mul, hz₁_p, one_pow, mul_one] at hcp_rel
    exact hcp_rel
  have ha₀p_Z : a₀ ^ p ∈ Z := by
    apply (hkerT_iff (⟨a₀, ha₀_M⟩ ^ p)).mp
    show T (⟨a₀, ha₀_M⟩ ^ p) = 1
    rw [map_pow]; ext; exact hc₁_p
  have hb₀p_Z : b₀ ^ p ∈ Z := by
    apply (hkerT_iff ⟨b₀ ^ p, hb₀p_M⟩).mp
    show T ⟨b₀ ^ p, hb₀p_M⟩ = 1
    ext; change b₀ * b₀ ^ p * b₀⁻¹ * (b₀ ^ p)⁻¹ = 1
    rw [← pow_succ', pow_succ, mul_inv_cancel_right, mul_inv_cancel]
  have hZ_gen : ∀ g ∈ Z, ∃ d : ZMod p, g = z₁ ^ d.val := fun g hg => by
    have htop : Subgroup.zpowers (⟨z₁, hz₁_Z⟩ : Z) = ⊤ :=
      (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, show orderOf (⟨z₁, hz₁_Z⟩ : Z) = p by simpa using hoz₁, hzcard])
    obtain ⟨k, hkt, hk⟩ := mem_zpowers_nat_pow hp.out.pos (Subtype.ext hz₁_p : (⟨z₁, hz₁_Z⟩ : Z) ^ p = 1)
      (htop.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : Z))
    exact ⟨(k : ZMod p), by rw [ZMod.val_natCast_of_lt hkt]; exact (congrArg Subtype.val hk).symm⟩
  obtain ⟨s₀, hs₀⟩ := hZ_gen (a₀ ^ p) ha₀p_Z
  obtain ⟨t₀, ht₀⟩ := hZ_gen (b₀ ^ p) hb₀p_Z
  -- Scaling lemma: for any u, v ∈ (ZMod p)ˣ, replacing (a₀, b₀) by (a₀^u, b₀^v) gives
  -- HasMaxClassPres p (s₀ * (v^2)⁻¹) (t₀ * (u * v)⁻¹) H!
  have hz₁_mod : ∀ m : ℕ, z₁ ^ m = z₁ ^ (m % p) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hz₁_p, one_pow, one_mul]
  have hscale : ∀ (u v : ZMod p), u ≠ 0 → v ≠ 0 →
      HasMaxClassPres p (s₀ * (v ^ 2)⁻¹) (t₀ * (u * v)⁻¹) H := by
    intro u v hu hv
    let a := a₀ ^ u.val
    let b := b₀ ^ v.val
    let c := c₁ ^ (u.val * v.val) * z₁ ^ (u.val * v.val.choose 2)
    let z := z₁ ^ (u * v ^ 2).val
    have huv2_ne : u * v ^ 2 ≠ 0 := mul_ne_zero hu (pow_ne_zero 2 hv)
    have hz_mem : z ∈ Subgroup.center H := Subgroup.pow_mem _ hz₁_Z _
    have hoz : orderOf z = p := by
      dsimp [z]
      have hpos : 0 < (u * v ^ 2).val :=
        Nat.pos_of_ne_zero fun h => huv2_ne (ZMod.val_injective p (by simpa using h))
      have hcop : Nat.Coprime p (u * v ^ 2).val :=
        hp.out.coprime_iff_not_dvd.mpr fun hd => by
          have := Nat.le_of_dvd hpos hd; have := ZMod.val_lt (u * v ^ 2); omega
      rw [orderOf_pow, hoz₁, hcop.gcd_eq_one, Nat.div_one]
    have ha_M : a ∈ M := M.pow_mem ha₀_M _
    have hc_M : c ∈ M := M.mul_mem (M.pow_mem hc₁_M _) (M.pow_mem (hZ2_le_M (hZ_le_Z2 hz₁_Z)) _)
    have hac : a * c = c * a := congrArg Subtype.val (hM_comm ⟨a, ha_M⟩ ⟨c, hc_M⟩)
    have hcp : c ^ p = 1 := by
      dsimp [c]
      rw [Commute.mul_pow (Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz₁_Z _) _),
          ← pow_mul, mul_comm (u.val * v.val) p, pow_mul, hc₁_p, one_pow, one_mul,
          ← pow_mul, mul_comm _ p, pow_mul, hz₁_p, one_pow]
    have hZ_eq_z : Subgroup.zpowers z = Z := by
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le]; exact hz_mem
      · rw [Nat.card_zpowers, hoz, hzcard]
    have hc_Z2 : c ∈ Z₂ := Z₂.mul_mem (Z₂.pow_mem hc₁_Z2 _) (Z₂.pow_mem (hZ_le_Z2 hz₁_Z) _)
    have hcnot : c ∉ Subgroup.zpowers z := by
      rw [hZ_eq_z]
      intro hcZ
      have huv_ne : u * v ≠ 0 := mul_ne_zero hu hv
      have hc1_pow_Z : c₁ ^ (u.val * v.val) ∈ Z := by
        have : c₁ ^ (u.val * v.val) = c * (z₁ ^ (u.val * v.val.choose 2))⁻¹ := by dsimp [c]; group
        rw [this]; exact Z.mul_mem hcZ (Z.inv_mem (Z.pow_mem hz₁_Z _))
      let inv_uv := (u * v)⁻¹.val
      have h1 : (inv_uv * (u.val * v.val)) % p = 1 := by
        have h := congrArg ZMod.val (show ((inv_uv * (u.val * v.val) : ℕ) : ZMod p) = 1 by
          push_cast; simp only [inv_uv, ZMod.natCast_zmod_val]; exact inv_mul_cancel₀ huv_ne)
        rw [ZMod.val_natCast, ZMod.val_one] at h; exact h
      have hc1_mod : ∀ m : ℕ, c₁ ^ m = c₁ ^ (m % p) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hc₁_p, one_pow, one_mul]
      have hc1_eq : c₁ = (c₁ ^ (u.val * v.val)) ^ inv_uv := by
        rw [← pow_mul, mul_comm, hc1_mod, h1, pow_one]
      exact hc₁_notZ (hc1_eq ▸ Z.pow_mem hc1_pow_Z inv_uv)
    have hZ2_eq : Subgroup.zpowers c ⊔ Subgroup.zpowers z = Z₂ := by
      have hle : Subgroup.zpowers c ⊔ Subgroup.zpowers z ≤ Z₂ := sup_le (Subgroup.zpowers_le.mpr hc_Z2)
        (hZ_eq_z.symm ▸ hZ_le_Z2)
      have hge : p ≤ Nat.card ↥(Subgroup.zpowers c ⊔ Subgroup.zpowers z) := by
        have := Subgroup.card_le_of_le (le_sup_right : Subgroup.zpowers z ≤ Subgroup.zpowers c ⊔ Subgroup.zpowers z)
        rwa [Nat.card_zpowers, hoz] at this
      have hdvd : Nat.card ↥(Subgroup.zpowers c ⊔ Subgroup.zpowers z) ∣ p ^ 2 :=
        hZ2_card ▸ Subgroup.card_dvd_of_le hle
      obtain ⟨e, he2, heq⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
      have he2' : e = 2 := by
        interval_cases e
        · rw [pow_zero] at heq; have := hp.out.two_le; omega
        · exfalso
          rw [pow_one] at heq
          have htop_z : Subgroup.zpowers z = Subgroup.zpowers c ⊔ Subgroup.zpowers z :=
            Subgroup.eq_of_le_of_card_ge le_sup_right (by rw [Nat.card_zpowers, hoz, heq])
          exact hcnot (htop_z.symm ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers c))
        · rfl
      rw [he2'] at heq
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [heq, hZ2_card])
    have hanot : a ∉ Subgroup.zpowers c ⊔ Subgroup.zpowers z := by
      rw [hZ2_eq]
      intro haZ2
      have hq_card2 : Nat.card (M ⧸ Z₂.subgroupOf M) = p := by
        have hcard_Z2M : Nat.card (Z₂.subgroupOf M) = p ^ 2 := by
          let e : Z₂ ≃ Z₂.subgroupOf M :=
            { toFun := fun g => ⟨⟨g.1, hZ2_le_M g.2⟩, g.2⟩
              invFun := fun g => ⟨g.1.1, g.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← Nat.card_congr e, hZ2_card]
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z₂.subgroupOf M)
        rw [hM_card, hcard_Z2M] at hmul
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) (by rw [← hmul]; ring)
      have hM_in : ∀ m : M, m ^ p ∈ Z₂.subgroupOf M := fun m => by
        have : Fintype (M ⧸ Z₂.subgroupOf M) := Fintype.ofFinite _
        have hq : (QuotientGroup.mk m : M ⧸ Z₂.subgroupOf M) ^ p = 1 := by
          rw [← hq_card2, Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rw [← QuotientGroup.mk_pow] at hq
        exact (QuotientGroup.eq_one_iff (m ^ p)).mp hq
      let iu := (u⁻¹).val
      have hiu : (iu * u.val) % p = 1 := by
        have h1 := congrArg ZMod.val (inv_mul_cancel₀ hu)
        rw [ZMod.val_mul, ZMod.val_one] at h1; exact h1
      have hdiv : iu * u.val = p * (iu * u.val / p) + 1 := by
        have := Nat.div_add_mod (iu * u.val) p; omega
      have ha_pow_Z2 : (⟨a₀, ha₀_M⟩ : M) ^ (iu * u.val) ∈ Z₂.subgroupOf M := by
        rw [mul_comm, pow_mul]; exact Subgroup.pow_mem _ haZ2 iu
      rw [hdiv, pow_add, pow_mul, pow_one] at ha_pow_Z2
      have ha0_in : (⟨a₀, ha₀_M⟩ : M) ∈ Z₂.subgroupOf M :=
        (Subgroup.mul_mem_cancel_left _ (Subgroup.pow_mem _ (hM_in ⟨a₀, ha₀_M⟩) _)).mp ha_pow_Z2
      exact ha₀_notZ2 ha0_in
    have hM_eq : Subgroup.zpowers a ⊔ Subgroup.zpowers c ⊔ Subgroup.zpowers z = M := by
      rw [sup_assoc, hZ2_eq]
      have hle : Subgroup.zpowers a ⊔ Z₂ ≤ M := sup_le (Subgroup.zpowers_le.mpr ha_M) hZ2_le_M
      have hge : p ^ 2 ≤ Nat.card ↥(Subgroup.zpowers a ⊔ Z₂) := by
        have := Subgroup.card_le_of_le (le_sup_right : Z₂ ≤ Subgroup.zpowers a ⊔ Z₂)
        rwa [hZ2_card] at this
      have hdvd : Nat.card ↥(Subgroup.zpowers a ⊔ Z₂) ∣ p ^ 3 := hM_card ▸ Subgroup.card_dvd_of_le hle
      obtain ⟨e, he3, heq⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
      have he3' : e = 3 := by
        have hp2' := hp.out.two_le
        interval_cases e
        · rw [pow_zero] at heq; nlinarith
        · rw [pow_one] at heq; nlinarith
        · exfalso
          have htop_z2 : Z₂ = Subgroup.zpowers a ⊔ Z₂ :=
            Subgroup.eq_of_le_of_card_ge le_sup_right (by rw [hZ2_card, heq])
          exact hanot (by rw [hZ2_eq, htop_z2]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers a))
        · rfl
      rw [he3'] at heq
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [heq, hM_card])
    have hbnot : b ∉ Subgroup.zpowers a ⊔ Subgroup.zpowers c ⊔ Subgroup.zpowers z := by
      rw [hM_eq]
      intro hbM
      have hqb_ord : orderOf (QuotientGroup.mk b₀ : H ⧸ M) = p := by
        have hd : orderOf (QuotientGroup.mk b₀ : H ⧸ M) ∣ p := hQ_M_card ▸ orderOf_dvd_natCard _
        rcases (Nat.dvd_prime hp.out).mp hd with h1 | hp'
        · exact absurd ((QuotientGroup.eq_one_iff b₀).mp (orderOf_eq_one_iff.mp h1)) hb₀_notM
        · exact hp'
      have hq1 : (QuotientGroup.mk b₀ : H ⧸ M) ^ v.val = 1 := by
        rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff b).mpr hbM
      have hd : p ∣ v.val := by
        have h := orderOf_dvd_of_pow_eq_one hq1
        rw [hqb_ord] at h; exact h
      have hv0 : v.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt v)
      exact hv (ZMod.val_injective p (by simpa using hv0))
    have hba : b * a * b⁻¹ = a * c := by
      have h1 := maxclass_conj_ac hz₁_Z ha₀c₁_comm hb₀a₀ hb₀c₁ v.val u.val 0
      simp only [pow_zero, mul_one, mul_zero, zero_add] at h1
      calc b * a * b⁻¹
          = (a₀ ^ u.val * c₁ ^ (v.val * u.val) * z₁ ^ (u.val * v.val.choose 2) * b₀ ^ v.val) *
              (b₀ ^ v.val)⁻¹ := by dsimp [a, b]; rw [h1]
        _ = a * c := by dsimp [a, c]; rw [mul_inv_cancel_right, mul_comm v.val u.val, mul_assoc]
    have hbc : b * c * b⁻¹ = c * z := by
      have h1 := maxclass_conj_ac hz₁_Z ha₀c₁_comm hb₀a₀ hb₀c₁ v.val 0 (u.val * v.val)
      simp only [pow_zero, one_mul, mul_zero, add_zero] at h1
      have h2 : b * c₁ ^ (u.val * v.val) * b⁻¹ = c₁ ^ (u.val * v.val) * z₁ ^ (v.val * (u.val * v.val)) := by
        have := congrArg (· * b⁻¹) h1
        simpa [b, mul_assoc] using this
      have hzc := Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ hz₁_Z (u.val * v.val.choose 2))
      have hz_eq : z₁ ^ (v.val * (u.val * v.val)) = z := by
        dsimp [z]; rw [hz₁_mod]; congr 1
        have h := congrArg ZMod.val (show ((v.val * (u.val * v.val) : ℕ) : ZMod p) = u * v ^ 2 by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring)
        rw [ZMod.val_natCast] at h; exact h
      dsimp [c]
      calc b * (c₁ ^ (u.val * v.val) * z₁ ^ (u.val * v.val.choose 2)) * b⁻¹
          = (b * c₁ ^ (u.val * v.val) * b⁻¹) * (b * z₁ ^ (u.val * v.val.choose 2) * b⁻¹) := by group
        _ = (c₁ ^ (u.val * v.val) * z₁ ^ (v.val * (u.val * v.val))) *
              (z₁ ^ (u.val * v.val.choose 2) * b * b⁻¹) := by rw [h2, hzc b]
        _ = c₁ ^ (u.val * v.val) * (z * z₁ ^ (u.val * v.val.choose 2)) := by
              rw [hz_eq, mul_inv_cancel_right]; group
        _ = c₁ ^ (u.val * v.val) * z₁ ^ (u.val * v.val.choose 2) * z := by
              rw [hzc z]; group
    have hap : a ^ p = z ^ (s₀ * (v ^ 2)⁻¹).val := by
      dsimp [a, z]
      rw [← pow_mul, mul_comm u.val p, pow_mul, hs₀, ← pow_mul, ← pow_mul,
          hz₁_mod (s₀.val * u.val), hz₁_mod ((u * v ^ 2).val * (s₀ * (v ^ 2)⁻¹).val)]
      congr 1
      have h := congrArg ZMod.val (show ((s₀.val * u.val : ℕ) : ZMod p) =
          (((u * v ^ 2).val * (s₀ * (v ^ 2)⁻¹).val : ℕ) : ZMod p) by
        push_cast; simp only [ZMod.natCast_zmod_val]
        calc s₀ * u = s₀ * u * (v ^ 2 * (v ^ 2)⁻¹) := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hv), mul_one]
          _ = u * v ^ 2 * (s₀ * (v ^ 2)⁻¹) := by ring)
      rw [ZMod.val_natCast, ZMod.val_natCast] at h; exact h
    have hbp : b ^ p = z ^ (t₀ * (u * v)⁻¹).val := by
      dsimp [b, z]
      rw [← pow_mul, mul_comm v.val p, pow_mul, ht₀, ← pow_mul, ← pow_mul,
          hz₁_mod (t₀.val * v.val), hz₁_mod ((u * v ^ 2).val * (t₀ * (u * v)⁻¹).val)]
      congr 1
      have h := congrArg ZMod.val (show ((t₀.val * v.val : ℕ) : ZMod p) =
          (((u * v ^ 2).val * (t₀ * (u * v)⁻¹).val : ℕ) : ZMod p) by
        push_cast; simp only [ZMod.natCast_zmod_val]
        calc t₀ * v = t₀ * v * ((u * v) * (u * v)⁻¹) := by rw [mul_inv_cancel₀ (mul_ne_zero hu hv), mul_one]
          _ = u * v ^ 2 * (t₀ * (u * v)⁻¹) := by ring)
      rw [ZMod.val_natCast, ZMod.val_natCast] at h; exact h
    exact ⟨a, c, z, b, hz_mem, hoz, hac, hcp, hcnot, hap, hanot, hba, hbc, hbp, hbnot⟩
  -- Reduce (s₀, t₀) into the 6 canonical pairs!
  by_cases hs : s₀ = 0
  · subst hs
    by_cases ht : t₀ = 0
    · subst ht
      have h := hscale 1 1 one_ne_zero one_ne_zero
      simp only [zero_mul] at h
      exact Or.inl h
    · right; left
      have h := hscale t₀ 1 ht one_ne_zero
      have h1 : t₀ * (t₀ * 1)⁻¹ = 1 := by rw [mul_one, mul_inv_cancel₀ ht]
      rw [zero_mul, h1] at h
      exact h
  · -- s₀ ≠ 0: either s₀ = v^2 (square) or s₀ * ν⁻¹ = v^2 (nonsquare)!
    have hsq_or := zmod_square_or_nonsquare ν (hν hp2) s₀ hs
    rcases hsq_or with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hv0 : v ≠ 0 := by rintro rfl; simp only [mul_zero] at hv; exact hs hv
      have hs1 : s₀ * (v ^ 2)⁻¹ = 1 := by rw [hv, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hv0)]
      by_cases ht : t₀ = 0
      · subst ht
        right; right; left
        have h := hscale 1 v one_ne_zero hv0
        rw [hs1, zero_mul] at h
        exact h
      · right; right; right; right; left
        have hu0 : t₀ * v⁻¹ ≠ 0 := mul_ne_zero ht (inv_ne_zero hv0)
        have h := hscale (t₀ * v⁻¹) v hu0 hv0
        have ht1 : t₀ * (t₀ * v⁻¹ * v)⁻¹ = 1 := by
          rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one, mul_inv_cancel₀ ht]
        rw [hs1, ht1] at h
        exact h
    · have hν0 : ν ≠ 0 := by rintro rfl; exact hν hp2 ⟨0, by simp⟩
      have hv0 : v ≠ 0 := by
        rintro rfl; simp only [mul_zero] at hv
        exact mul_ne_zero hs (inv_ne_zero hν0) hv
      have hsν : s₀ * (v ^ 2)⁻¹ = ν := by
        have h1 : s₀ = ν * v ^ 2 := by
          calc s₀ = (s₀ * ν⁻¹) * ν := by rw [mul_assoc, inv_mul_cancel₀ hν0, mul_one]
            _ = (v * v) * ν := by rw [hv]
            _ = ν * v ^ 2 := by ring
        rw [h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hv0), mul_one]
      by_cases ht : t₀ = 0
      · subst ht
        right; right; right; left
        have h := hscale 1 v one_ne_zero hv0
        rw [hsν, zero_mul] at h
        exact h
      · right; right; right; right; right
        have hu0 : t₀ * v⁻¹ ≠ 0 := mul_ne_zero ht (inv_ne_zero hv0)
        have h := hscale (t₀ * v⁻¹) v hu0 hv0
        have ht1 : t₀ * (t₀ * v⁻¹ * v)⁻¹ = 1 := by
          rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one, mul_inv_cancel₀ ht]
        rw [hsν, ht1] at h
        exact h

/-! ### Section 6: Final pigeonhole assembly for `p = 2` (14 classes) and odd `p >= 3` (17 classes) -/

private def MatchesTwo (t : Fin 14) (H : Type) [Group H] : Prop :=
  match t.val with
  | 0 => Nonempty (H ≃* Multiplicative (ZMod (2 ^ 4)))
  | 1 => Nonempty (H ≃* (Multiplicative (ZMod (2 ^ 3)) × Multiplicative (ZMod 2)))
  | 2 => Nonempty (H ≃* (Multiplicative (ZMod (2 ^ 2)) × Multiplicative (ZMod (2 ^ 2))))
  | 3 => Nonempty (H ≃* (Multiplicative (ZMod (2 ^ 2)) × Multiplicative (Fin 2 → ZMod 2)))
  | 4 => Nonempty (H ≃* Multiplicative (Fin 4 → ZMod 2))
  | 5 => HasMetaPres 2 5 0 H
  | 6 => HasMetaPres 2 7 0 H
  | 7 => HasMetaPres 2 7 4 H
  | 8 => HasMetaPres 2 3 0 H
  | 9 => HasC4CenterPres 2 H
  | 10 => HasElemCenterPres 2 0 0 0 0 H
  | 11 => HasElemCenterPres 2 0 1 0 0 H
  | 12 => HasElemCenterPres 2 1 0 1 0 H
  | 13 => HasElemCenterPres 2 0 1 1 0 H
  | _ => False

private lemma not_hasGnu_two_pow_four : ¬ OMA.S_mo_46444.HasGnu (2 ^ 4) (2 ^ 4) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro ⟨G, hGgrp, hGcard, hGuniq, _⟩
  let _ := hGgrp
  have htag : ∀ i : Fin (2 ^ 4), ∃ t : Fin 14, MatchesTwo t (G i) := by
    intro i
    have hc := hGcard i
    have : Finite (G i) := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
    by_cases hab : ∀ x y : G i, x * y = y * x
    · rcases classify_abelian_fourth hc hab with h0 | h1 | h2 | h3 | h4
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
      · exact ⟨4, h4⟩
    · push Not at hab
      by_cases hex3 : ∃ a : G i, orderOf a = 2 ^ 3
      · rcases classify_meta_two hc hab hex3 with h5 | h6 | h7 | h8
        · exact ⟨5, h5⟩
        · exact ⟨6, h6⟩
        · exact ⟨7, h7⟩
        · exact ⟨8, h8⟩
      · have hexp2 : ∀ g : G i, g ^ (2 ^ 2) = 1 := by
          intro g
          have hd : orderOf g ∣ 2 ^ 4 := hc ▸ orderOf_dvd_natCard g
          obtain ⟨e, he4, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
          have he2 : e ≤ 2 := by
            by_contra hgt
            have h34 : e = 3 ∨ e = 4 := by omega
            rcases h34 with rfl | rfl
            · exact hex3 ⟨g, hord⟩
            · obtain ⟨u, v, huv⟩ := hab
              have hcyc : IsCyclic (G i) := by
                rw [isCyclic_iff_exists_zpowers_eq_top]
                exact ⟨g, (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hord, hc])⟩
              obtain ⟨x, hx⟩ := hcyc.exists_generator
              obtain ⟨m, rfl⟩ := hx u; obtain ⟨n, rfl⟩ := hx v
              exact huv (by rw [← zpow_add, add_comm, zpow_add])
          exact orderOf_dvd_iff_pow_eq_one.mp (hord ▸ pow_dvd_pow 2 he2)
        have hpg : IsPGroup 2 (G i) := IsPGroup.of_card hc
        have : Nontrivial (G i) := by rw [← Finite.one_lt_card_iff_nontrivial, hc]; decide
        have hz_gt1 : 1 < Nat.card (Subgroup.center (G i)) :=
          Finite.one_lt_card_iff_nontrivial.mpr hpg.center_nontrivial
        have hz_dvd : Nat.card (Subgroup.center (G i)) ∣ 2 ^ 4 :=
          hc ▸ Subgroup.card_subgroup_dvd_card _
        obtain ⟨e, he4, hz_card⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hz_dvd
        have he12 : e = 1 ∨ e = 2 := by
          interval_cases e
          · rw [pow_zero] at hz_card; omega
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; obtain ⟨u, v, huv⟩ := hab
            have hq : Nat.card (G i ⧸ Subgroup.center (G i)) = 2 := by
              have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (G i))
              rw [hc, hz_card] at hmul; omega
            exact huv (abelian_of_quotient_center_cyclic (isCyclic_of_prime_card hq) u v)
          · exfalso; obtain ⟨u, v, huv⟩ := hab
            have htop : Subgroup.center (G i) = ⊤ :=
              (Subgroup.card_eq_iff_eq_top _).mp (by rw [hz_card, hc])
            exact huv ((Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top u) v).symm)
        rcases he12 with rfl | rfl
        · rw [pow_one] at hz_card
          exact ((classify_center_p hc hexp2 hz_card 0 (fun h => absurd rfl h)).1 rfl).elim
        · rcases classify_center_p2 hc hab hexp2 hz_card with h9 | h10 | ⟨hne, _⟩ | h11 | ⟨hne, _⟩ | ⟨_, h12⟩ | ⟨_, h13⟩
          · exact ⟨9, h9⟩
          · exact ⟨10, h10⟩
          · exact (hne rfl).elim
          · exact ⟨11, h11⟩
          · exact (hne rfl).elim
          · exact ⟨12, h12⟩
          · exact ⟨13, h13⟩
  choose f hf using htag
  have hcard_lt : Fintype.card (Fin 14) < Fintype.card (Fin (2 ^ 4)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  apply hij
  apply hGuniq i j
  have hi := hf i
  have hj := hf j
  rw [hfeq] at hi
  generalize f j = t at hi hj
  fin_cases t <;> dsimp [MatchesTwo] at hi hj
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · exact iso_of_hasMetaPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMetaPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMetaPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMetaPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasC4CenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasElemCenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasElemCenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasElemCenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasElemCenterPres (hGcard i) (hGcard j) hi hj

private def MatchesOdd (p : ℕ) (ν : ZMod p) (t : Fin 17) (H : Type) [Group H] : Prop :=
  match t.val with
  | 0 => Nonempty (H ≃* Multiplicative (ZMod (p ^ 4)))
  | 1 => Nonempty (H ≃* (Multiplicative (ZMod (p ^ 3)) × Multiplicative (ZMod p)))
  | 2 => Nonempty (H ≃* (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod (p ^ 2))))
  | 3 => Nonempty (H ≃* (Multiplicative (ZMod (p ^ 2)) × Multiplicative (Fin 2 → ZMod p)))
  | 4 => Nonempty (H ≃* Multiplicative (Fin 4 → ZMod p))
  | 5 => HasMetaPres p (1 + (p ^ 2 : ZMod (p ^ 3))) 0 H
  | 6 => HasC4CenterPres p H
  | 7 => HasElemCenterPres p 0 0 0 0 H
  | 8 => HasElemCenterPres p 1 0 0 0 H
  | 9 => HasElemCenterPres p 0 1 0 0 H
  | 10 => HasElemCenterPres p 1 0 0 1 H
  | 11 => HasMaxClassPres p 0 0 H
  | 12 => HasMaxClassPres p 0 1 H
  | 13 => HasMaxClassPres p 1 0 H
  | 14 => HasMaxClassPres p ν 0 H
  | 15 => HasMaxClassPres p 1 1 H
  | 16 => HasMaxClassPres p ν 1 H
  | _ => False

private lemma not_hasGnu_odd_pow_four (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ OMA.S_mo_46444.HasGnu (p ^ 4) (p ^ 4) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ν, _, hν⟩ := exists_nonsquare_zmod hp2
  intro ⟨G, hGgrp, hGcard, hGuniq, _⟩
  let _ := hGgrp
  have htag : ∀ i : Fin (p ^ 4), ∃ t : Fin 17, MatchesOdd p ν t (G i) := by
    intro i
    have hc := hGcard i
    have : Finite (G i) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero 4 hp.ne_zero)
    by_cases hab : ∀ x y : G i, x * y = y * x
    · rcases classify_abelian_fourth hc hab with h0 | h1 | h2 | h3 | h4
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
      · exact ⟨4, h4⟩
    · push Not at hab
      by_cases hex3 : ∃ a : G i, orderOf a = p ^ 3
      · exact ⟨5, classify_meta_odd hp2 hc hab hex3⟩
      · have hexp2 : ∀ g : G i, g ^ (p ^ 2) = 1 := by
          intro g
          have hd : orderOf g ∣ p ^ 4 := hc ▸ orderOf_dvd_natCard g
          obtain ⟨e, he4, hord⟩ := (Nat.dvd_prime_pow hp).mp hd
          have he2 : e ≤ 2 := by
            by_contra hgt
            have h34 : e = 3 ∨ e = 4 := by omega
            rcases h34 with rfl | rfl
            · exact hex3 ⟨g, hord⟩
            · obtain ⟨u, v, huv⟩ := hab
              have hcyc : IsCyclic (G i) := by
                rw [isCyclic_iff_exists_zpowers_eq_top]
                exact ⟨g, (Subgroup.card_eq_iff_eq_top _).mp (by rw [Nat.card_zpowers, hord, hc])⟩
              obtain ⟨x, hx⟩ := hcyc.exists_generator
              obtain ⟨m, rfl⟩ := hx u; obtain ⟨n, rfl⟩ := hx v
              exact huv (by rw [← zpow_add, add_comm, zpow_add])
          exact orderOf_dvd_iff_pow_eq_one.mp (hord ▸ pow_dvd_pow p he2)
        have hpg : IsPGroup p (G i) := IsPGroup.of_card hc
        have : Nontrivial (G i) := by
          rw [← Finite.one_lt_card_iff_nontrivial, hc]
          have := Nat.pow_le_pow_left hp.two_le 4; omega
        have hz_gt1 : 1 < Nat.card (Subgroup.center (G i)) :=
          Finite.one_lt_card_iff_nontrivial.mpr hpg.center_nontrivial
        have hz_dvd : Nat.card (Subgroup.center (G i)) ∣ p ^ 4 :=
          hc ▸ Subgroup.card_subgroup_dvd_card _
        obtain ⟨e, he4, hz_card⟩ := (Nat.dvd_prime_pow hp).mp hz_dvd
        have he12 : e = 1 ∨ e = 2 := by
          interval_cases e
          · rw [pow_zero] at hz_card; omega
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exfalso; obtain ⟨u, v, huv⟩ := hab
            have hq : Nat.card (G i ⧸ Subgroup.center (G i)) = p := by
              have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (G i))
              rw [hc, hz_card] at hmul
              exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) (by rw [← hmul]; ring)
            exact huv (abelian_of_quotient_center_cyclic (isCyclic_of_prime_card hq) u v)
          · exfalso; obtain ⟨u, v, huv⟩ := hab
            have htop : Subgroup.center (G i) = ⊤ :=
              (Subgroup.card_eq_iff_eq_top _).mp (by rw [hz_card, hc])
            exact huv ((Subgroup.mem_center_iff.mp (htop.symm ▸ Subgroup.mem_top u) v).symm)
        rcases he12 with rfl | rfl
        · rw [pow_one] at hz_card
          rcases (classify_center_p hc hexp2 hz_card ν (fun _ => hν)).2 with h11 | h12 | h13 | h14 | h15 | h16
          · exact ⟨11, h11⟩
          · exact ⟨12, h12⟩
          · exact ⟨13, h13⟩
          · exact ⟨14, h14⟩
          · exact ⟨15, h15⟩
          · exact ⟨16, h16⟩
        · rcases classify_center_p2 hc hab hexp2 hz_card with h6 | h7 | ⟨_, h8⟩ | h9 | ⟨_, h10⟩ | ⟨he2, _⟩ | ⟨he2, _⟩
          · exact ⟨6, h6⟩
          · exact ⟨7, h7⟩
          · exact ⟨8, h8⟩
          · exact ⟨9, h9⟩
          · exact ⟨10, h10⟩
          · exact (hp2 he2).elim
          · exact (hp2 he2).elim
  choose f hf using htag
  have hcard_lt : Fintype.card (Fin 17) < Fintype.card (Fin (p ^ 4)) := by
    simp only [Fintype.card_fin]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h81 : 3 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp3 4
    omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  apply hij
  apply hGuniq i j
  have hi := hf i
  have hj := hf j
  rw [hfeq] at hi
  generalize f j = t at hi hj
  fin_cases t <;> dsimp [MatchesOdd] at hi hj
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · obtain ⟨φ1⟩ := hi; obtain ⟨φ2⟩ := hj; exact ⟨φ1.trans φ2.symm⟩
  · exact iso_of_hasMetaPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasC4CenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasElemCenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasElemCenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasElemCenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasElemCenterPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMaxClassPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMaxClassPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMaxClassPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMaxClassPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMaxClassPres (hGcard i) (hGcard j) hi hj
  · exact iso_of_hasMaxClassPres (hGcard i) (hGcard j) hi hj

theorem main : OMA.R_mo_46444_R2_H3_R1.H1 := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2; exact not_hasGnu_two_pow_four
  · exact not_hasGnu_odd_pow_four p hp hp2

end OMA.P_mo_46444_R2_H3_R1_H1

theorem OMA.solution : OMA.R_mo_46444_R2_H3_R1.H1 :=
  OMA.P_mo_46444_R2_H3_R1_H1.main
