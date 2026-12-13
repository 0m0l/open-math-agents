import OMAStatements.S_arxiv_2312_13914
import Mathlib

open OMA.S_arxiv_2312_13914

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ec33fa095066a575ed14d320eb9e77b4e89e93e/reductions/wp-erdos-mollin-walsh-conjecture.R1.H1.R1.lean#L28-L61 (via LTS Wiki)
private lemma isSquare_of_coprime_mul_eq_sq {u v z : ℕ}
    (hcop : Nat.Coprime u v) (hmul : u * v = z ^ 2) : ∃ r : ℕ, u = r ^ 2 := by
  by_cases hu0 : u = 0
  · exact ⟨0, by simp [hu0]⟩
  · set g := Nat.gcd u z
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left z (Nat.pos_of_ne_zero hu0)
    set u' := u / g
    set z' := z / g
    have hu_eq : u = g * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u z)).symm
    have hz_eq : z = g * z' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u z)).symm
    have hcop_uz : Nat.Coprime u' z' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hg2_dvd_u : g ^ 2 ∣ u := by
      have hg2_dvd_z2 : g ^ 2 ∣ u * v := by
        rw [hmul]; exact pow_dvd_pow_of_dvd (Nat.gcd_dvd_right u z) 2
      have hcop_gv : Nat.Coprime (g ^ 2) v :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_left u z)).pow_left 2
      exact hcop_gv.dvd_of_dvd_mul_right hg2_dvd_z2
    have hg_dvd_u' : g ∣ u' := by
      obtain ⟨t, ht⟩ := hg2_dvd_u
      refine ⟨t, ?_⟩
      have : g * u' = g * (g * t) := by rw [← hu_eq, ht]; ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    have hu'_dvd_g : u' ∣ g := by
      have hmul' : g * (u' * v) = g * (g * z' ^ 2) := by
        calc g * (u' * v) = (g * u') * v := by ring
          _ = u * v := by rw [← hu_eq]
          _ = z ^ 2 := hmul
          _ = (g * z') ^ 2 := by rw [hz_eq]
          _ = g * (g * z' ^ 2) := by ring
      have hcancel : u' * v = g * z' ^ 2 := Nat.eq_of_mul_eq_mul_left hg_pos hmul'
      have hdvd : u' ∣ g * z' ^ 2 := ⟨v, hcancel.symm⟩
      exact (hcop_uz.pow_right 2).dvd_of_dvd_mul_right hdvd
    have heq : u' = g := Nat.dvd_antisymm hu'_dvd_g hg_dvd_u'
    exact ⟨g, by rw [hu_eq, heq, sq]⟩

private lemma coprime_of_mul_eq_sq {x y z : ℤ} (hxyz : x * y = z ^ 2)
    (hprim : ∀ d : ℤ, d ∣ x → d ∣ y → d ∣ z → IsUnit d) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne
  have hxynz : x.gcd y ≠ 0 := by
    intro hg0
    rw [Int.gcd_eq_zero_iff] at hg0
    have hz0 : z = 0 := by
      have : z ^ 2 = 0 := by rw [← hxyz, hg0.1, zero_mul]
      exact sq_eq_zero_iff.mp this
    have hu2 : IsUnit (2 : ℤ) := hprim 2 (by simp [hg0.1]) (by simp [hg0.2]) (by simp [hz0])
    rw [Int.isUnit_iff_natAbs_eq] at hu2
    norm_num at hu2
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpx : (p : ℤ) ∣ x := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) (Int.gcd_dvd_left x y)
  have hpy : (p : ℤ) ∣ y := dvd_trans (Int.natCast_dvd_natCast.mpr hpdvd) (Int.gcd_dvd_right x y)
  have hpz_nat : p ∣ z.natAbs := by
    apply hp.dvd_of_dvd_pow (n := 2)
    have hdvd_xnat : p ∣ x.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpx)
    have hmul_nat : x.natAbs * y.natAbs = z.natAbs ^ 2 := by
      have := congrArg Int.natAbs hxyz
      simpa [Int.natAbs_mul, sq] using this
    rw [← hmul_nat]
    exact dvd_mul_of_dvd_left hdvd_xnat _
  have hpz : (p : ℤ) ∣ z := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpz_nat)
  have hup : IsUnit (p : ℤ) := hprim p hpx hpy hpz
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hup
  exact hp.ne_one hup

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_13914.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxyz hprim
    have hcop_xy : IsCoprime x y := coprime_of_mul_eq_sq hxyz hprim
    have hxy0 : 0 ≤ x * y := by rw [hxyz]; exact sq_nonneg z
    have hsign : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := mul_nonneg_iff.mp hxy0
    let ε : ℤ := if 0 ≤ x ∧ 0 ≤ y then 1 else -1
    have hε : ε = 1 ∨ ε = -1 := by dsimp [ε]; split_ifs <;> simp
    have hx_nonneg : 0 ≤ ε * x := by
      dsimp [ε]; split_ifs with h
      · simpa using h.1
      · have hle := hsign.resolve_left h; nlinarith
    have hy_nonneg : 0 ≤ ε * y := by
      dsimp [ε]; split_ifs with h
      · simpa using h.2
      · have hle := hsign.resolve_left h; nlinarith
    have hcop_eps : IsCoprime (ε * x) (ε * y) := by
      obtain ⟨a, b, hab⟩ := hcop_xy
      refine ⟨ε * a, ε * b, ?_⟩
      rcases hε with h1 | h1 <;> rw [h1] <;> linarith
    let a := (ε * x).toNat
    let b := (ε * y).toNat
    have ha : (a : ℤ) = ε * x := Int.toNat_of_nonneg hx_nonneg
    have hb : (b : ℤ) = ε * y := Int.toNat_of_nonneg hy_nonneg
    have hcop_ab : Nat.Coprime a b := by
      have : IsCoprime (a : ℤ) (b : ℤ) := by rw [ha, hb]; exact hcop_eps
      rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at this
    have hab_mul : a * b = z.natAbs ^ 2 := by
      zify
      rw [ha, hb, sq_abs]
      rcases hε with h1 | h1 <;> rw [h1] <;> nlinarith
    obtain ⟨r, hr⟩ := isSquare_of_coprime_mul_eq_sq hcop_ab hab_mul
    obtain ⟨s, hs⟩ := isSquare_of_coprime_mul_eq_sq hcop_ab.symm (by rw [mul_comm, hab_mul])
    have hcop_rs_int : IsCoprime (r : ℤ) (s : ℤ) := by
      have hcop_rs : Nat.Coprime r s := by
        have h1 : r ∣ a := by rw [hr]; exact dvd_pow_self r two_ne_zero
        have h2 : s ∣ b := by rw [hs]; exact dvd_pow_self s two_ne_zero
        exact (hcop_ab.coprime_dvd_left h1).coprime_dvd_right h2
      rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    have hx_eq : x = ε * (r : ℤ) ^ 2 := by
      have h1 : ε * x = (r : ℤ) ^ 2 := by rw [← ha, hr]; push_cast; ring
      rcases hε with h2 | h2 <;> [rw [h2] at h1 ⊢; rw [h2] at h1 ⊢] <;> linarith
    have hy_eq : y = ε * (s : ℤ) ^ 2 := by
      have h1 : ε * y = (s : ℤ) ^ 2 := by rw [← hb, hs]; push_cast; ring
      rcases hε with h2 | h2 <;> [rw [h2] at h1 ⊢; rw [h2] at h1 ⊢] <;> linarith
    have hmul_sq : ((r : ℤ) * (s : ℤ)) ^ 2 = z ^ 2 := by
      calc ((r : ℤ) * (s : ℤ)) ^ 2 = (ε * (r : ℤ) ^ 2) * (ε * (s : ℤ) ^ 2) := by
            rcases hε with h1 | h1 <;> rw [h1] <;> ring
        _ = x * y := by rw [← hx_eq, ← hy_eq]
        _ = z ^ 2 := hxyz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hmul_sq with hz1 | hz2
    · exact ⟨ε, r, s, hε, hcop_rs_int, hx_eq, hy_eq, hz1.symm⟩
    · refine ⟨ε, r, -s, hε, hcop_rs_int.neg_right, hx_eq, ?_, ?_⟩
      · rw [hy_eq]; ring
      · linarith
  · intro ε u v hε huv
    refine ⟨by rcases hε with rfl | rfl <;> ring, ?_⟩
    intro d hdx hdy _
    have hdu : d ∣ u ^ 2 := by
      rcases hε with rfl | rfl
      · simpa using hdx
      · exact (dvd_neg.mp (by simpa using hdx))
    have hdv : d ∣ v ^ 2 := by
      rcases hε with rfl | rfl
      · simpa using hdy
      · exact (dvd_neg.mp (by simpa using hdy))
    have huv2 : IsCoprime (u ^ 2) (v ^ 2) := (huv.pow_left (m := 2)).pow_right (n := 2)
    obtain ⟨a, b, hab⟩ := huv2
    apply isUnit_of_dvd_one
    have h1 : d ∣ a * u ^ 2 + b * v ^ 2 :=
      dvd_add (dvd_mul_of_dvd_right hdu a) (dvd_mul_of_dvd_right hdv b)
    rwa [hab] at h1
  · intro ε u v ε' u' v' hε hε' huv huv' hxu hyv hzu
    have heps : ε = ε' := by
      by_cases hu0 : u = 0
      · have hv_unit : IsUnit v := isCoprime_zero_left.mp (by simpa [hu0] using huv)
        have hv0 : v ≠ 0 := hv_unit.ne_zero
        have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv0
        rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> try rfl
        · linarith [sq_nonneg u', sq_nonneg v']
        · linarith [sq_nonneg u', sq_nonneg v']
      · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu0
        rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> try rfl
        · linarith [sq_nonneg u', sq_nonneg v']
        · linarith [sq_nonneg u', sq_nonneg v']
    refine ⟨heps, ?_⟩
    subst heps
    have hu_sq : u ^ 2 = u' ^ 2 := by rcases hε with rfl | rfl <;> linarith
    have hv_sq : v ^ 2 = v' ^ 2 := by rcases hε with rfl | rfl <;> linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq with hu_eq | hu_neg <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq with hv_eq | hv_neg
    · left; exact ⟨by linarith, by linarith⟩
    · rw [hu_eq, hv_neg, mul_neg] at hzu
      have hprod0 : u' * v' = 0 := by linarith
      rcases mul_eq_zero.mp hprod0 with h0 | h0
      · right; exact ⟨by linarith, by linarith⟩
      · left; exact ⟨by linarith, by linarith⟩
    · rw [hu_neg, hv_eq, neg_mul] at hzu
      have hprod0 : u' * v' = 0 := by linarith
      rcases mul_eq_zero.mp hprod0 with h0 | h0
      · left; exact ⟨by linarith, by linarith⟩
      · right; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
