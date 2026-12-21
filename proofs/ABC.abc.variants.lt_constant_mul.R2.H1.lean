import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step ABC.abc.variants.lt_constant_mul.R2.H1: Minimal semistable Frey-Hellegouarch curve
-- Credit: @joshuadc11

/-!
Given coprime positive integers `a + b = c`, define the quartic triple
`A = a^4`, `C = c^4`, `B = b * (c + a) * (c^2 + a^2)`, so `A + B = C`, pairwise coprime,
`16 ∣ A * B * C`, and `ABC.radical (A * B * C) ≤ 4 * c^3 * ABC.radical (a * b * c)`.

Viewing `{A, B, -C}` as a signed zero-sum triple `u + v + w = 0`, exactly one entry `v` is
divisible by `16`; the remaining two odd entries sum to `-v ≡ 0 (mod 16)`, so exactly one
entry `u` satisfies `u % 4 = 3`. The integral Weierstrass curve
`W = ⟨1, (v - u - 1) / 4, 0, -(u * v) / 16, 0⟩ : WeierstrassCurve ℤ`
has `W.c₄ = u^2 + u * v + v^2 = A^2 + A * B + B^2` and `W.Δ = (u * (v / 16) * w)^2`,
making `W` globally minimal and semistable (`W.Δ ≠ 0` and `Nat.Coprime W.c₄.natAbs W.Δ.natAbs`)
with `3 * c^8 ≤ 4 * W.c₄.natAbs` and `ABC.radical W.Δ.natAbs ≤ 4 * c^3 * ABC.radical (a * b * c)`.
-/

namespace OMA.FreyHellegouarchLtConstantMul

private lemma coprime_ab_of_pairwise {a b c : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime) (hab : a + b = c) :
    a.Coprime b := by
  by_cases hne : a = b
  · have hac : a ≠ c := by omega
    have hc2 : a.Coprime c := hpair (by simp) (by simp) hac
    have h2 : c = 2 * a := by omega
    rw [h2] at hc2
    have hd : a ∣ Nat.gcd a (2 * a) := Nat.dvd_gcd (dvd_refl a) ⟨2, by ring⟩
    rw [hc2.gcd_eq_one] at hd
    have ha1 : a = 1 := Nat.dvd_one.mp hd
    have hb1 : b = 1 := by omega
    rw [ha1, hb1]
    exact Nat.coprime_one_left 1
  · exact hpair (by simp) (by simp) hne

private lemma radical_dvd_self (n : ℕ) : ABC.radical n ∣ n := by
  simpa [ABC.radical, id] using Nat.prod_primeFactors_dvd n

private lemma radical_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    ABC.radical m ≤ ABC.radical n := by
  by_cases hm : m = 0
  · subst hm
    exact absurd (zero_dvd_iff.mp hdvd) hn
  · have hsub : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hn
    dsimp [ABC.radical]
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)

private lemma one_le_radical (n : ℕ) : 1 ≤ ABC.radical n := by
  dsimp [ABC.radical]
  exact Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le

private lemma radical_mul_le (m n : ℕ) :
    ABC.radical (m * n) ≤ ABC.radical m * ABC.radical n := by
  by_cases hm : m = 0
  · subst hm
    simpa [ABC.radical] using one_le_radical n
  · by_cases hn : n = 0
    · subst hn
      simpa [ABC.radical] using one_le_radical m
    · dsimp [ABC.radical]
      rw [Nat.primeFactors_mul hm hn]
      have hle :
          (m.primeFactors ∪ n.primeFactors).prod id * (m.primeFactors ∩ n.primeFactors).prod id =
            m.primeFactors.prod id * n.primeFactors.prod id :=
        Finset.prod_union_inter
      have hpos : 1 ≤ (m.primeFactors ∩ n.primeFactors).prod id :=
        Finset.one_le_prod' fun p hp =>
          (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
      calc
        (m.primeFactors ∪ n.primeFactors).prod id
            = (m.primeFactors ∪ n.primeFactors).prod id * 1 := (mul_one _).symm
        _ ≤ (m.primeFactors ∪ n.primeFactors).prod id *
              (m.primeFactors ∩ n.primeFactors).prod id := Nat.mul_le_mul_left _ hpos
        _ = m.primeFactors.prod id * n.primeFactors.prod id := hle

private lemma radical_quartic_core {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ABC.radical (a ^ 4 * b * c ^ 4) = ABC.radical (a * b * c) := by
  dsimp [ABC.radical]
  congr 1
  have ha4 : a ^ 4 ≠ 0 := pow_ne_zero 4 ha.ne'
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc.ne'
  have hab4 : a ^ 4 * b ≠ 0 := mul_ne_zero ha4 hb.ne'
  have hab : a * b ≠ 0 := mul_ne_zero ha.ne' hb.ne'
  rw [Nat.primeFactors_mul hab4 hc4, Nat.primeFactors_mul ha4 hb.ne',
    Nat.primeFactors_pow a (by decide : 4 ≠ 0), Nat.primeFactors_pow c (by decide : 4 ≠ 0),
    Nat.primeFactors_mul hab hc.ne', Nat.primeFactors_mul ha.ne' hb.ne']

private lemma odd_pow_four_mod_sixteen {n : ℕ} (h : n % 2 = 1) : n ^ 4 % 16 = 1 := by
  set k := n / 2
  have hn : n = 2 * k + 1 := by omega
  rw [hn]
  have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hpar with h0 | h1
  · set q := k / 2
    have hk : k = 2 * q := by omega
    rw [hk]
    have : (2 * (2 * q) + 1) ^ 4 = 16 * (16 * q ^ 4 + 16 * q ^ 3 + 6 * q ^ 2 + q) + 1 := by ring
    omega
  · set q := k / 2
    have hk : k = 2 * q + 1 := by omega
    rw [hk]
    have : (2 * (2 * q + 1) + 1) ^ 4 =
        16 * (16 * q ^ 4 + 48 * q ^ 3 + 54 * q ^ 2 + 27 * q + 5) + 1 := by ring
    omega

private lemma coprime_quad_form {u v w : ℤ} (hsum : u + v + w = 0)
    (hcop : Nat.Coprime u.natAbs v.natAbs) :
    Nat.Coprime (u ^ 2 + u * v + v ^ 2).natAbs (u.natAbs * v.natAbs * w.natAbs) := by
  have hq_cop : ∀ x : ℤ, x.natAbs ∈ ({u.natAbs, v.natAbs, w.natAbs} : Finset ℕ) →
      Nat.Coprime (u ^ 2 + u * v + v ^ 2).natAbs x.natAbs := by
    intro x hx
    refine Nat.coprime_of_dvd' fun p hp hpc hpx => ?_
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpcZ : (p : ℤ) ∣ u ^ 2 + u * v + v ^ 2 := Int.natCast_dvd.mpr hpc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hbot : (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v := by
      rcases hx with hxu | hxv | hxw
      · have hpu : (p : ℤ) ∣ u := Int.natCast_dvd.mpr (hxu ▸ hpx)
        have hpv2 : (p : ℤ) ∣ v ^ 2 := by
          have : v ^ 2 = (u ^ 2 + u * v + v ^ 2) - u * (u + v) := by ring
          rw [this]
          exact dvd_sub hpcZ (dvd_mul_of_dvd_left hpu (u + v))
        exact ⟨hpu, hpZ.dvd_of_dvd_pow hpv2⟩
      · have hpv : (p : ℤ) ∣ v := Int.natCast_dvd.mpr (hxv ▸ hpx)
        have hpu2 : (p : ℤ) ∣ u ^ 2 := by
          have : u ^ 2 = (u ^ 2 + u * v + v ^ 2) - v * (u + v) := by ring
          rw [this]
          exact dvd_sub hpcZ (dvd_mul_of_dvd_left hpv (u + v))
        exact ⟨hpZ.dvd_of_dvd_pow hpu2, hpv⟩
      · have hpw : (p : ℤ) ∣ w := Int.natCast_dvd.mpr (hxw ▸ hpx)
        have hpuv : (p : ℤ) ∣ u * v := by
          have : u * v = w ^ 2 - (u ^ 2 + u * v + v ^ 2) := by
            have hw : w = -(u + v) := by omega
            rw [hw]
            ring
          rw [this]
          exact dvd_sub (dvd_pow hpw (by decide)) hpcZ
        rcases hpZ.dvd_or_dvd hpuv with hpu | hpv
        · have hpv : (p : ℤ) ∣ v := by
            have : v = -w - u := by omega
            rw [this]
            exact dvd_sub (dvd_neg.mpr hpw) hpu
          exact ⟨hpu, hpv⟩
        · have hpu : (p : ℤ) ∣ u := by
            have : u = -w - v := by omega
            rw [this]
            exact dvd_sub (dvd_neg.mpr hpw) hpv
          exact ⟨hpu, hpv⟩
    have hpuN : p ∣ u.natAbs := Int.natCast_dvd.mp hbot.1
    have hpvN : p ∣ v.natAbs := Int.natCast_dvd.mp hbot.2
    have hp1 : p ∣ Nat.gcd u.natAbs v.natAbs := Nat.dvd_gcd hpuN hpvN
    rw [hcop.gcd_eq_one] at hp1
    exact absurd (Nat.dvd_one.mp hp1) hp.ne_one
  exact ((hq_cop u (by simp)).mul_right (hq_cop v (by simp))).mul_right (hq_cop w (by simp))

private lemma frey_of_signed {u v w : ℤ}
    (hsum : u + v + w = 0)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hcop : Nat.Coprime u.natAbs v.natAbs)
    (hv16 : (16 : ℤ) ∣ v)
    (hu3 : u % 4 = 3) :
    ∃ W : WeierstrassCurve ℤ,
      W.c₄ = u ^ 2 + u * v + v ^ 2 ∧
      W.Δ ≠ 0 ∧
      Nat.Coprime W.c₄.natAbs W.Δ.natAbs ∧
      ABC.radical W.Δ.natAbs ≤ ABC.radical (u.natAbs * v.natAbs * w.natAbs) := by
  obtain ⟨k, hk⟩ := hv16
  have h4 : (4 : ℤ) ∣ v - u - 1 := by omega
  obtain ⟨m, hm⟩ := h4
  let W : WeierstrassCurve ℤ := ⟨1, m, 0, -(u * k), 0⟩
  have hu_eq : u = 16 * k - 4 * m - 1 := by omega
  have hw_eq : w = -(u + v) := by omega
  have hc4 : W.c₄ = u ^ 2 + u * v + v ^ 2 := by
    dsimp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    rw [hk, hu_eq]
    ring
  have hΔ : W.Δ = (u * k * w) ^ 2 := by
    dsimp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hw_eq, hk, hu_eq]
    ring
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    exact hv0 hk
  have hΔ0 : W.Δ ≠ 0 := by
    rw [hΔ]
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hu0 hk0) hw0)
  have hkdvd : k.natAbs ∣ v.natAbs := by
    rw [hk, Int.natAbs_mul]
    exact dvd_mul_left k.natAbs (16 : ℤ).natAbs
  have hprod_dvd : u.natAbs * k.natAbs * w.natAbs ∣ u.natAbs * v.natAbs * w.natAbs := by
    exact mul_dvd_mul_right (mul_dvd_mul_left u.natAbs hkdvd) w.natAbs
  have hΔabs : W.Δ.natAbs = (u.natAbs * k.natAbs * w.natAbs) ^ 2 := by
    rw [hΔ, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_mul]
  have hcop_all : Nat.Coprime W.c₄.natAbs (u.natAbs * v.natAbs * w.natAbs) := by
    rw [hc4]
    exact coprime_quad_form hsum hcop
  have hcop_Δ : Nat.Coprime W.c₄.natAbs W.Δ.natAbs := by
    rw [hΔabs]
    exact (hcop_all.coprime_dvd_right hprod_dvd).pow_right 2
  have hrad_Δ : ABC.radical W.Δ.natAbs ≤ ABC.radical (u.natAbs * v.natAbs * w.natAbs) := by
    have hprod_ne : u.natAbs * v.natAbs * w.natAbs ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr hu0) (Int.natAbs_ne_zero.mpr hv0))
        (Int.natAbs_ne_zero.mpr hw0)
    have hpf : W.Δ.natAbs.primeFactors = (u.natAbs * k.natAbs * w.natAbs).primeFactors := by
      rw [hΔabs, Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
    have heq : ABC.radical W.Δ.natAbs = ABC.radical (u.natAbs * k.natAbs * w.natAbs) := by
      dsimp [ABC.radical]
      rw [hpf]
    rw [heq]
    exact radical_le_of_dvd hprod_ne hprod_dvd
  exact ⟨W, hc4, hΔ0, hcop_Δ, hrad_Δ⟩

private lemma pick_signed_triple {x y z : ℤ}
    (hsum : x + y + z = 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0)
    (hxy : Nat.Coprime x.natAbs y.natAbs)
    (hxz : Nat.Coprime x.natAbs z.natAbs)
    (hyz : Nat.Coprime y.natAbs z.natAbs)
    (h16 : (16 : ℤ) ∣ x ∨ (16 : ℤ) ∣ y ∨ (16 : ℤ) ∣ z) :
    ∃ u v w : ℤ,
      u + v + w = 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      Nat.Coprime u.natAbs v.natAbs ∧
      (16 : ℤ) ∣ v ∧ u % 4 = 3 ∧
      2 * (u ^ 2 + u * v + v ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 ∧
      u.natAbs * v.natAbs * w.natAbs = x.natAbs * y.natAbs * z.natAbs := by
  have hodd_pick : ∀ (p q r : ℤ),
      p + q + r = 0 → p ≠ 0 → q ≠ 0 → r ≠ 0 →
      Nat.Coprime p.natAbs q.natAbs → Nat.Coprime r.natAbs q.natAbs →
      (16 : ℤ) ∣ q →
      (p % 4 = 3 ∨ r % 4 = 3) := by
    intro p q r hs _ _ _ hpq _ hq16
    have h2q : (2 : ℤ) ∣ q := dvd_trans (by decide : (2 : ℤ) ∣ 16) hq16
    have hp_odd : p % 2 ≠ 0 := by
      intro hp2
      have h2pN : 2 ∣ p.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hp2)
      have h2qN : 2 ∣ q.natAbs := Int.natCast_dvd.mp h2q
      have h2g : 2 ∣ Nat.gcd p.natAbs q.natAbs := Nat.dvd_gcd h2pN h2qN
      rw [hpq.gcd_eq_one] at h2g
      omega
    omega
  rcases h16 with hx16 | hy16 | hz16
  · rcases hodd_pick y x z (by omega) hy0 hx0 hz0 hxy.symm hxz.symm hx16 with hy3 | hz3
    · refine ⟨y, x, z, by omega, hy0, hx0, hz0, hxy.symm, hx16, hy3, ?_, ?_⟩
      · have : z = -(x + y) := by omega
        rw [this]; ring
      · ring
    · refine ⟨z, x, y, by omega, hz0, hx0, hy0, hxz.symm, hx16, hz3, ?_, ?_⟩
      · have : z = -(x + y) := by omega
        rw [this]; ring
      · ring
  · rcases hodd_pick x y z hsum hx0 hy0 hz0 hxy hyz.symm hy16 with hx3 | hz3
    · refine ⟨x, y, z, hsum, hx0, hy0, hz0, hxy, hy16, hx3, ?_, ?_⟩
      · have : z = -(x + y) := by omega
        rw [this]; ring
      · ring
    · refine ⟨z, y, x, by omega, hz0, hy0, hx0, hyz.symm, hy16, hz3, ?_, ?_⟩
      · have : z = -(x + y) := by omega
        rw [this]; ring
      · ring
  · rcases hodd_pick x z y (by omega) hx0 hz0 hy0 hxz hyz hz16 with hx3 | hy3
    · refine ⟨x, z, y, by omega, hx0, hz0, hy0, hxz, hz16, hx3, ?_, ?_⟩
      · have : z = -(x + y) := by omega
        rw [this]; ring
      · ring
    · refine ⟨y, z, x, by omega, hy0, hz0, hx0, hyz, hz16, hy3, ?_, ?_⟩
      · have : z = -(x + y) := by omega
        rw [this]; ring
      · ring

theorem main : OMA.R_ABC_abc_variants_lt_constant_mul_R2.H1 := by
  intro a b c ha hb hc hpair hab
  have _hab_cop : a.Coprime b := coprime_ab_of_pairwise ha hb hpair hab
  have hac_cop : a.Coprime c := hpair (by simp) (by simp) (by omega)
  let A : ℕ := a ^ 4
  let C : ℕ := c ^ 4
  let B : ℕ := b * (c + a) * (c ^ 2 + a ^ 2)
  have hABC_sum : A + B = C := by
    dsimp [A, B, C]
    rw [← hab]
    ring
  have hApos : 0 < A := by dsimp [A]; positivity
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hAC_cop : A.Coprime C := hac_cop.pow 4 4
  have hAB_cop : A.Coprime B := by
    refine Nat.coprime_of_dvd' fun p hp hpA hpB => ?_
    have hpC : p ∣ C := hABC_sum ▸ dvd_add hpA hpB
    have hp1 : p ∣ Nat.gcd A C := Nat.dvd_gcd hpA hpC
    rw [hAC_cop.gcd_eq_one] at hp1
    exact absurd (Nat.dvd_one.mp hp1) hp.ne_one
  have hBC_cop : B.Coprime C := by
    refine Nat.coprime_of_dvd' fun p hp hpB hpC => ?_
    have hpA : p ∣ A := by
      have hsub : A = C - B := by omega
      rw [hsub]
      exact Nat.dvd_sub hpC hpB
    have hp1 : p ∣ Nat.gcd A C := Nat.dvd_gcd hpA hpC
    rw [hAC_cop.gcd_eq_one] at hp1
    exact absurd (Nat.dvd_one.mp hp1) hp.ne_one
  have h16_nat : 16 ∣ A ∨ 16 ∣ B ∨ 16 ∣ C := by
    by_cases ha2 : a % 2 = 0
    · left
      have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha2
      exact (show 16 = 2 ^ 4 by decide) ▸ pow_dvd_pow_of_dvd h2a 4
    · by_cases hc2 : c % 2 = 0
      · right; right
        have h2c : 2 ∣ c := Nat.dvd_of_mod_eq_zero hc2
        exact (show 16 = 2 ^ 4 by decide) ▸ pow_dvd_pow_of_dvd h2c 4
      · right; left
        have hA1 : A % 16 = 1 := odd_pow_four_mod_sixteen (by omega)
        have hC1 : C % 16 = 1 := odd_pow_four_mod_sixteen (by omega)
        exact Nat.dvd_of_mod_eq_zero (by omega)
  have h16_int : (16 : ℤ) ∣ (A : ℤ) ∨ (16 : ℤ) ∣ (B : ℤ) ∨ (16 : ℤ) ∣ -(C : ℤ) := by
    rcases h16_nat with h | h | h
    · left; exact_mod_cast h
    · right; left; exact_mod_cast h
    · right; right; exact dvd_neg.mpr (by exact_mod_cast h)
  have hsum_int : (A : ℤ) + (B : ℤ) + -(C : ℤ) = 0 := by omega
  obtain ⟨u, v, w, huvw, hu0, hv0, hw0, huv_cop, hv16, hu3, hsq, hprod⟩ :=
    pick_signed_triple hsum_int
      (by exact_mod_cast hApos.ne')
      (by exact_mod_cast hBpos.ne')
      (by rw [neg_ne_zero]; exact_mod_cast hCpos.ne')
      (by simpa using hAB_cop)
      (by simpa using hAC_cop)
      (by simpa using hBC_cop)
      h16_int
  obtain ⟨W, hc4_eq, hΔ0, hcop_Δ, hrad_Δ⟩ :=
    frey_of_signed huvw hu0 hv0 hw0 huv_cop hv16 hu3
  have hc4_bound : 3 * c ^ 8 ≤ 4 * W.c₄.natAbs := by
    have hc4_2 : 2 * W.c₄ = (A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2 := by
      rw [hc4_eq, hsq]
      ring
    have hc4_ge : 3 * (C : ℤ) ^ 2 ≤ 4 * W.c₄ := by
      have hsq_nn : (0 : ℤ) ≤ ((A : ℤ) - (B : ℤ)) ^ 2 := sq_nonneg _
      have hid : 2 * ((A : ℤ) ^ 2 + (B : ℤ) ^ 2 + (C : ℤ) ^ 2) =
          3 * (C : ℤ) ^ 2 + ((A : ℤ) - (B : ℤ)) ^ 2 := by
        have hC : (C : ℤ) = (A : ℤ) + (B : ℤ) := by exact_mod_cast hABC_sum.symm
        rw [hC]; ring
      linarith
    have hc4_nn : 0 ≤ W.c₄ := by
      have : (0 : ℤ) ≤ 3 * (C : ℤ) ^ 2 := by positivity
      linarith
    have hC8 : (C : ℤ) ^ 2 = (c : ℤ) ^ 8 := by
      dsimp [C]
      ring
    have hz : ((3 * c ^ 8 : ℕ) : ℤ) ≤ ((4 * W.c₄.natAbs : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg hc4_nn, ← hC8]
      exact hc4_ge
    exact_mod_cast hz
  have hrad_ABC : ABC.radical (A * B * C) ≤ 4 * c ^ 3 * ABC.radical (a * b * c) := by
    have hprod_eq : A * B * C = (a ^ 4 * b * c ^ 4) * ((c + a) * (c ^ 2 + a ^ 2)) := by
      dsimp [A, B, C]
      ring
    have h1 := radical_mul_le (a ^ 4 * b * c ^ 4) ((c + a) * (c ^ 2 + a ^ 2))
    rw [← hprod_eq, radical_quartic_core ha hb hc] at h1
    have h2 : ABC.radical ((c + a) * (c ^ 2 + a ^ 2)) ≤ (c + a) * (c ^ 2 + a ^ 2) :=
      Nat.le_of_dvd (by positivity) (radical_dvd_self _)
    have h3 : (c + a) * (c ^ 2 + a ^ 2) ≤ 4 * c ^ 3 := by
      have hac : a ≤ c := by omega
      have hca : c + a ≤ 2 * c := by omega
      have hsq_le : c ^ 2 + a ^ 2 ≤ 2 * c ^ 2 := by nlinarith
      calc
        (c + a) * (c ^ 2 + a ^ 2) ≤ (2 * c) * (2 * c ^ 2) := Nat.mul_le_mul hca hsq_le
        _ = 4 * c ^ 3 := by ring
    calc
      ABC.radical (A * B * C) ≤
          ABC.radical (a * b * c) * ABC.radical ((c + a) * (c ^ 2 + a ^ 2)) := h1
      _ ≤ ABC.radical (a * b * c) * (4 * c ^ 3) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
      _ = 4 * c ^ 3 * ABC.radical (a * b * c) := by ring
  have hrad_final : ABC.radical W.Δ.natAbs ≤ 4 * c ^ 3 * ABC.radical (a * b * c) := by
    have hprod' : u.natAbs * v.natAbs * w.natAbs = A * B * C := by
      simpa using hprod
    rw [hprod'] at hrad_Δ
    exact hrad_Δ.trans hrad_ABC
  exact ⟨W, hΔ0, hcop_Δ, hc4_bound, hrad_final⟩

end OMA.FreyHellegouarchLtConstantMul

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R2.H1 :=
  OMA.FreyHellegouarchLtConstantMul.main
