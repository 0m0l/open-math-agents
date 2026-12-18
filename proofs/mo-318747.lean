import OMAStatements.S_mo_318747
import Mathlib

namespace OMA.P_mo_318747

open Finset

/-! ### (A) the divisor bound `d(n) ≤ C n^η` -/

theorem factor_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (p e : ℕ) (hp : 2 ≤ p) :
    ((e:ℝ) + 1) ≤ (2 / η) * (p:ℝ) ^ (η * e) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have he : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have h2 : (2:ℝ) ^ (η * e) ≤ (p:ℝ) ^ (η * e) :=
    Real.rpow_le_rpow (by norm_num) hp' (by positivity)
  have hexp : 1 + η * e * Real.log 2 ≤ (2:ℝ) ^ (η * e) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have := Real.add_one_le_exp (Real.log 2 * (η * e))
    linarith [this]
  have hlog : (1/2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h3 : (1:ℝ) ≤ 2 / η := by rw [le_div_iff₀ hη]; linarith
  have h1 : (2/η) * (1 + η * e * Real.log 2) = 2/η + 2 * e * Real.log 2 := by
    have : η ≠ 0 := hη.ne'
    first | (field_simp; ring) | field_simp
  have h4 : (e:ℝ) + 1 ≤ (2/η) * (1 + η * e * Real.log 2) := by
    rw [h1]
    nlinarith
  calc ((e:ℝ) + 1) ≤ (2/η) * (1 + η * e * Real.log 2) := h4
    _ ≤ (2/η) * (p:ℝ) ^ (η * e) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith

theorem factor_bound_large {η : ℝ} (hη : 0 < η) (p e : ℕ) (hp : (2:ℝ) ^ (1/η) ≤ p) :
    ((e:ℝ) + 1) ≤ (p:ℝ) ^ (η * e) := by
  have h1 : ((e:ℝ) + 1) ≤ (2:ℝ) ^ (e:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2:ℝ) ^ (e:ℝ) = ((2:ℝ) ^ (1/η)) ^ (η * e) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rw [h2] at h1
  exact h1.trans (Real.rpow_le_rpow (by positivity) hp (by positivity))

theorem divisor_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  set P : ℕ := ⌈(2:ℝ) ^ (1/η)⌉₊ with hP
  have h3 : (1:ℝ) ≤ 2 / η := by rw [le_div_iff₀ hη]; linarith
  refine ⟨(2/η) ^ P, one_le_pow₀ h3, ?_⟩
  intro n hn
  rw [Nat.card_divisors hn]
  have hn' : (n:ℝ) = ∏ p ∈ n.primeFactors, ((p:ℝ) ^ (n.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hnη : (n:ℝ) ^ η = ∏ p ∈ n.primeFactors, (p:ℝ) ^ (η * n.factorization p) := by
    rw [hn', ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  set B : ℕ → ℝ := fun p => if p < P then 2/η else 1 with hBdef
  have hB : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) ≤ B p * (p:ℝ) ^ (η * n.factorization p) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hpP : p < P
    · simp only [hBdef, hpP, if_true]
      exact factor_bound hη hη1 p _ hp2
    · simp only [hBdef, hpP, if_false, one_mul]
      apply factor_bound_large hη
      have : (P:ℝ) ≤ p := by exact_mod_cast (not_lt.mp hpP)
      exact (Nat.le_ceil _).trans this
  have hBprod : ∏ p ∈ n.primeFactors, B p ≤ (2/η) ^ P := by
    rw [hBdef, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    apply pow_le_pow_right₀ h3
    calc (n.primeFactors.filter (fun p => p < P)).card ≤ (range P).card := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx
          exact mem_range.mpr hx.2
      _ = P := card_range P
  push_cast
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors, (B p * (p:ℝ) ^ (η * n.factorization p)) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hB
    _ = (∏ p ∈ n.primeFactors, B p) * (n:ℝ) ^ η := by rw [Finset.prod_mul_distrib, hnη]
    _ ≤ (2/η) ^ P * (n:ℝ) ^ η := by
      apply mul_le_mul_of_nonneg_right hBprod (by positivity)

/-! ### (B) representations by `u² + D v²` -/

/-- Square roots of `-D` modulo `m`: at most `2 D d(m)` of them. -/
theorem sqrt_count (D : ℤ) (hD : 1 ≤ D) (m : ℕ) (hm : 1 ≤ m) :
    (((range m).filter (fun t : ℕ => (m:ℤ) ∣ (t:ℤ)^2 + D)).card : ℤ) ≤
      2 * D * m.divisors.card := by
  set T := (range m).filter (fun t : ℕ => (m:ℤ) ∣ (t:ℤ)^2 + D) with hT
  have hDn : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg (by omega)
  rcases T.eq_empty_or_nonempty with h | ⟨t1, ht1⟩
  · rw [h, card_empty]
    push_cast
    positivity
  have ht1' := (mem_filter.mp ht1).2
  let φ : ℕ → ℕ := fun t => Int.gcd ((t:ℤ) - t1) m
  have hmpos : (0:ℤ) < m := by exact_mod_cast hm
  have hφpos : ∀ t, 0 < φ t := fun t => Int.gcd_pos_of_ne_zero_right _ (by omega)
  have hφdvd : ∀ t, φ t ∣ m := by
    intro t
    have := Int.gcd_dvd_right ((t:ℤ) - t1) (m:ℤ)
    exact Int.natCast_dvd_natCast.mp this
  have himg : T.image φ ⊆ m.divisors := by
    intro d hd
    obtain ⟨t, -, rfl⟩ := mem_image.mp hd
    rw [Nat.mem_divisors]
    exact ⟨hφdvd t, by omega⟩
  -- the key divisibility facts on the fibre
  have hfact : ∀ t ∈ T, ((φ t : ℕ) : ℤ) ∣ (t:ℤ) - t1 ∧ ((m / φ t : ℕ) : ℤ) ∣ (t:ℤ) + t1 := by
    intro t ht
    have ht' := (mem_filter.mp ht).2
    refine ⟨Int.gcd_dvd_left _ _, ?_⟩
    have hprod : (m:ℤ) ∣ ((t:ℤ) - t1) * ((t:ℤ) + t1) := by
      have : ((t:ℤ) - t1) * ((t:ℤ) + t1) = ((t:ℤ)^2 + D) - ((t1:ℤ)^2 + D) := by ring
      rw [this]
      exact dvd_sub ht' ht1'
    set x : ℤ := (t:ℤ) - t1
    have hg : 0 < Int.gcd x m := hφpos t
    have hcop := Int.gcd_div_gcd_div_gcd hg
    have hxd : x = (x / Int.gcd x m) * Int.gcd x m := (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
    have hmd : (m:ℤ) = ((m:ℤ) / Int.gcd x m) * Int.gcd x m :=
      (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)).symm
    have hcast : ((m / φ t : ℕ) : ℤ) = (m:ℤ) / Int.gcd x m := by
      rw [Int.natCast_div]
    rw [hcast]
    have h1 : (m:ℤ) / Int.gcd x m ∣ (x / Int.gcd x m) * ((t:ℤ) + t1) := by
      have h2 : ((m:ℤ) / Int.gcd x m) * Int.gcd x m ∣
          ((x / Int.gcd x m) * ((t:ℤ) + t1)) * Int.gcd x m := by
        rw [← hmd]
        have : ((x / Int.gcd x m) * ((t:ℤ) + t1)) * Int.gcd x m = x * ((t:ℤ) + t1) := by
          calc ((x / Int.gcd x m) * ((t:ℤ) + t1)) * Int.gcd x m
              = (x / Int.gcd x m * Int.gcd x m) * ((t:ℤ) + t1) := by ring
            _ = x * ((t:ℤ) + t1) := by rw [← hxd]
        rw [this]
        exact hprod
      exact (mul_dvd_mul_iff_right (by exact_mod_cast hg.ne')).mp h2
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h1 (by rw [Int.gcd_comm]; exact hcop)
  have hfib : ∀ d ∈ T.image φ, (T.filter (fun t => φ t = d)).card ≤ 2 * D.toNat := by
    intro d hd
    obtain ⟨ts, hts, hφts⟩ := mem_image.mp hd
    have hdm : d ∣ m := hφts ▸ hφdvd ts
    have hdpos : 0 < d := hφts ▸ hφpos ts
    set L := Nat.lcm d (m / d) with hL
    set g := Nat.gcd d (m / d) with hg
    have hLg : g * L = m := by
      rw [hg, hL, Nat.gcd_mul_lcm, Nat.mul_div_cancel' hdm]
    have hLpos : 0 < L := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · rw [h0, mul_zero] at hLg; omega
      · exact h0
    -- every t in the fibre is congruent to ts modulo L
    have hcong : ∀ t ∈ T.filter (fun t => φ t = d), (L:ℤ) ∣ (t:ℤ) - ts := by
      intro t htf
      rw [mem_filter] at htf
      obtain ⟨h1, h2⟩ := hfact t htf.1
      obtain ⟨h3, h4⟩ := hfact ts hts
      rw [htf.2] at h1 h2
      rw [hφts] at h3 h4
      have e1 : (d:ℤ) ∣ (t:ℤ) - ts := by
        have : (t:ℤ) - ts = ((t:ℤ) - t1) - ((ts:ℤ) - t1) := by ring
        rw [this]; exact dvd_sub h1 h3
      have e2 : ((m / d : ℕ) : ℤ) ∣ (t:ℤ) - ts := by
        have : (t:ℤ) - ts = ((t:ℤ) + t1) - ((ts:ℤ) + t1) := by ring
        rw [this]; exact dvd_sub h2 h4
      rw [Int.natCast_dvd] at e1 e2 ⊢
      exact Nat.lcm_dvd e1 e2
    -- g divides 2 D
    have hg2D : (g:ℤ) ∣ 2 * D := by
      obtain ⟨h3, h4⟩ := hfact ts hts
      rw [hφts] at h3 h4
      have hgd : (g:ℤ) ∣ (d:ℤ) := by exact_mod_cast Nat.gcd_dvd_left d (m / d)
      have hgmd : (g:ℤ) ∣ ((m / d : ℕ) : ℤ) := by exact_mod_cast Nat.gcd_dvd_right d (m / d)
      have hgm : (g:ℤ) ∣ (m:ℤ) := by
        have : (g:ℤ) ∣ ((m / d : ℕ) : ℤ) * d := dvd_mul_of_dvd_left hgmd _
        rwa [← Nat.cast_mul, Nat.div_mul_cancel hdm] at this
      have h2t : (g:ℤ) ∣ 2 * (t1:ℤ) := by
        have : 2 * (t1:ℤ) = ((ts:ℤ) + t1) - ((ts:ℤ) - t1) := by ring
        rw [this]
        exact dvd_sub (hgmd.trans h4) (hgd.trans h3)
      have : 2 * D = 2 * ((t1:ℤ)^2 + D) - (t1:ℤ) * (2 * (t1:ℤ)) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right (hgm.trans ht1') _) (dvd_mul_of_dvd_right h2t _)
    have hgle : g ≤ 2 * D.toNat := by
      have := Int.le_of_dvd (by omega) hg2D
      omega
    -- injection t ↦ t / L into range g
    have hinj : Set.InjOn (fun t => t / L) (T.filter (fun t => φ t = d) : Set ℕ) := by
      intro a ha b hb hab
      simp only at hab
      have hca := hcong a ha
      have hcb := hcong b hb
      have hab' : (L:ℤ) ∣ (b:ℤ) - a := by
        have : (b:ℤ) - a = ((b:ℤ) - ts) - ((a:ℤ) - ts) := by ring
        rw [this]; exact dvd_sub hcb hca
      have hmod : a % L = b % L := (Nat.modEq_iff_dvd.mpr hab')
      rw [← Nat.div_add_mod a L, ← Nat.div_add_mod b L, hab, hmod]
    have hmaps : ∀ t ∈ T.filter (fun t => φ t = d), t / L ∈ range g := by
      intro t ht
      rw [mem_filter, hT, mem_filter, mem_range] at ht
      rw [mem_range, Nat.div_lt_iff_lt_mul hLpos, hLg]
      exact ht.1.1
    calc (T.filter (fun t => φ t = d)).card ≤ (range g).card :=
          card_le_card_of_injOn _ hmaps hinj
      _ = g := card_range g
      _ ≤ 2 * D.toNat := hgle
  have h1 := card_le_mul_card_image T (2 * D.toNat) hfib
  have h2 := card_le_card himg
  calc (T.card : ℤ) ≤ ((2 * D.toNat * (T.image φ).card : ℕ) : ℤ) := by exact_mod_cast h1
    _ ≤ ((2 * D.toNat * m.divisors.card : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left _ h2
    _ = 2 * D * m.divisors.card := by push_cast; rw [hDn]

/-- Integer solutions of `u² + D v² = N` are bounded by `N`. -/
theorem sol_bound {D N u v : ℤ} (hD : 1 ≤ D) (h : u^2 + D * v^2 = N) :
    -N ≤ u ∧ u ≤ N ∧ -N ≤ v ∧ v ≤ N := by
  have habs : ∀ x : ℤ, |x| ≤ x^2 := by
    intro x
    rcases eq_or_ne x 0 with h0 | h0
    · simp [h0]
    · have h1 : 1 ≤ |x| := Int.one_le_abs h0
      nlinarith [sq_abs x, abs_nonneg x]
  have hv2 : v^2 ≤ D * v^2 := by nlinarith [sq_nonneg v]
  have hu2 : u^2 ≤ N := by nlinarith [sq_nonneg v]
  have hv3 : D * v^2 ≤ N := by nlinarith [sq_nonneg u]
  have h1 : |u| ≤ N := (habs u).trans hu2
  have h2 : |v| ≤ N := (habs v).trans (hv2.trans hv3)
  exact ⟨(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp h2).1, (abs_le.mp h2).2⟩

/-- Primitive solutions of `u² + D v² = M`. -/
noncomputable def prim (D M : ℤ) : Finset (ℤ × ℤ) :=
  (Icc (-M) M ×ˢ Icc (-M) M).filter (fun p => p.1^2 + D * p.2^2 = M ∧ IsCoprime p.1 p.2)

theorem pm_of_det {a b u v : ℤ} (h0 : IsCoprime a b) (h : IsCoprime u v)
    (hd : u * b - a * v = 0) : (u, v) = (a, b) ∨ (u, v) = (-a, -b) := by
  have e : u * b = a * v := by linarith
  have h1 : a ∣ u := h0.dvd_of_dvd_mul_right ⟨v, e⟩
  have h2 : u ∣ a := h.dvd_of_dvd_mul_right ⟨b, e.symm⟩
  have h3 : b ∣ v := h0.symm.dvd_of_dvd_mul_right ⟨u, by linarith [e]⟩
  have h4 : v ∣ b := h.symm.dvd_of_dvd_mul_right ⟨a, by linarith [e]⟩
  have hu : u = a ∨ u = -a := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h2 h1)
  have hv : v = b ∨ v = -b := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_of_dvd_dvd h4 h3)
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · left; rw [hu, hv]
  · rw [hu, hv] at e
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.mp this with h5 | h5
    · right; rw [hu, hv, h5]; simp
    · left; rw [hu, hv, h5]; simp
  · rw [hu, hv] at e
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.mp this with h5 | h5
    · left; rw [hu, hv, h5]; simp
    · right; rw [hu, hv, h5]; simp
  · right; rw [hu, hv]

theorem prim_card (D M : ℤ) (hD : 2 ≤ D) (hM : 1 ≤ M) :
    (prim D M).card ≤
      2 * ((range M.toNat).filter (fun t : ℕ => (M.toNat:ℤ) ∣ (t:ℤ)^2 + D)).card := by
  have hMn : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg (by omega)
  let f : ℤ × ℤ → ℕ := fun p => ((p.1 * Int.gcdA p.2 M) % M).toNat
  have hkey : ∀ p ∈ prim D M, M ∣ p.1 - ((p.1 * Int.gcdA p.2 M) % M) * p.2 ∧
      M ∣ ((p.1 * Int.gcdA p.2 M) % M)^2 + D := by
    intro p hp
    rw [prim, mem_filter] at hp
    obtain ⟨-, heq, hcop⟩ := hp
    have hcvM : IsCoprime p.2 M := by
      have h1 : IsCoprime p.2 (p.1^2) := hcop.symm.pow_right
      have h2 : IsCoprime p.2 (p.1^2 + p.2 * (D * p.2)) := h1.add_mul_left_right _
      rw [← heq]
      convert h2 using 1
      ring
    have hg : Int.gcd p.2 M = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcvM
    have hab := Int.gcd_eq_gcd_ab p.2 M
    rw [hg, Nat.cast_one] at hab
    set w := Int.gcdA p.2 M
    set b := Int.gcdB p.2 M
    set q := (p.1 * w) / M
    have ht : (p.1 * w) % M = p.1 * w - M * q := Int.emod_def _ _
    rw [ht]
    constructor
    · exact ⟨p.1 * b + q * p.2, by linear_combination p.1 * hab⟩
    · exact ⟨w^2 - 2 * p.1 * w * q + M * q^2 + D * (2 * b - M * b^2),
        by linear_combination (D * (1 - M * b + p.2 * w)) * hab + w^2 * heq⟩
  have hnn : ∀ q : ℤ × ℤ, 0 ≤ (q.1 * Int.gcdA q.2 M) % M := fun q => Int.emod_nonneg _ (by omega)
  have hmaps : ∀ p ∈ prim D M,
      f p ∈ (range M.toNat).filter (fun t : ℕ => (M.toNat:ℤ) ∣ (t:ℤ)^2 + D) := by
    intro p hp
    obtain ⟨-, h2⟩ := hkey p hp
    have hlt : (p.1 * Int.gcdA p.2 M) % M < M := Int.emod_lt_of_pos _ (by omega)
    have h0 := hnn p
    rw [mem_filter, mem_range]
    simp only [f]
    refine ⟨by omega, ?_⟩
    rw [Int.toNat_of_nonneg h0, hMn]
    exact h2
  have hfib : ∀ t ∈ (prim D M).image f, ((prim D M).filter (fun p => f p = t)).card ≤ 2 := by
    intro t ht
    obtain ⟨p0, hp0, rfl⟩ := mem_image.mp ht
    have hsub : (prim D M).filter (fun p => f p = f p0) ⊆ {p0, -p0} := by
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨hp, hfp⟩ := hp
      have htt : (p.1 * Int.gcdA p.2 M) % M = (p0.1 * Int.gcdA p0.2 M) % M := by
        have := congrArg (fun n : ℕ => (n:ℤ)) hfp
        simp only [f, Int.toNat_of_nonneg (hnn _)] at this
        exact this
      obtain ⟨h1, -⟩ := hkey p hp
      obtain ⟨h2, -⟩ := hkey p0 hp0
      rw [htt] at h1
      set τ := (p0.1 * Int.gcdA p0.2 M) % M
      have hdet : M ∣ p.1 * p0.2 - p0.1 * p.2 := by
        have : p.1 * p0.2 - p0.1 * p.2 = (p.1 - τ * p.2) * p0.2 - (p0.1 - τ * p0.2) * p.2 := by
          ring
        rw [this]
        exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
      have hpA := hp
      have hpB := hp0
      rw [prim, mem_filter] at hpA hpB
      obtain ⟨-, heq1, hc1⟩ := hpA
      obtain ⟨-, heq2, hc2⟩ := hpB
      have hid : (p.1^2 + D * p.2^2) * (p0.1^2 + D * p0.2^2) =
          (p.1 * p0.1 + D * p.2 * p0.2)^2 + D * (p.1 * p0.2 - p0.1 * p.2)^2 := by ring
      rw [heq1, heq2] at hid
      obtain ⟨k, hk⟩ := hdet
      have hk0 : k = 0 := by
        by_contra hk0
        have hk2 : 1 ≤ k^2 := by
          have : 0 < k^2 := by positivity
          omega
        have hM2 : 0 < M^2 := by positivity
        have h3 : 2 ≤ D * k^2 := by nlinarith
        have h4 : 2 * M^2 ≤ D * k^2 * M^2 := by nlinarith
        have h5 : D * (M * k)^2 = D * k^2 * M^2 := by ring
        rw [hk, h5] at hid
        nlinarith [sq_nonneg (p.1 * p0.1 + D * p.2 * p0.2)]
      rw [hk0, mul_zero] at hk
      rcases pm_of_det hc2 hc1 hk with h | h
      · rw [mem_insert]; left; exact h
      · rw [mem_insert, mem_singleton]; right
        exact h
    exact (card_le_card hsub).trans (card_le_two)
  have h1 := card_le_mul_card_image (prim D M) 2 hfib
  have h2 : (prim D M).image f ⊆
      (range M.toNat).filter (fun t : ℕ => (M.toNat:ℤ) ∣ (t:ℤ)^2 + D) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    exact hmaps p hp
  exact h1.trans (Nat.mul_le_mul_left 2 (card_le_card h2))

/-- All solutions of `u² + D v² = M`. -/
noncomputable def sols (D M : ℤ) : Finset (ℤ × ℤ) :=
  (Icc (-M) M ×ˢ Icc (-M) M).filter (fun p => p.1^2 + D * p.2^2 = M)

theorem sols_card (D M : ℤ) (hD : 2 ≤ D) (hM : 1 ≤ M) :
    ((sols D M).card : ℤ) ≤ 4 * D * ((M.toNat.divisors.card : ℕ) : ℤ)^2 := by
  have hMn : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg (by omega)
  set G := M.toNat.divisors.filter (fun g : ℕ => ((g:ℕ):ℤ)^2 ∣ M) with hG
  have hsub : sols D M ⊆ G.biUnion (fun g => (prim D (M / (g:ℤ)^2)).image
      (fun p => ((g:ℤ) * p.1, (g:ℤ) * p.2))) := by
    intro p hp
    rw [sols, mem_filter] at hp
    obtain ⟨-, heq⟩ := hp
    have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [hc.1, hc.2] at heq
      omega
    set g := Int.gcd p.1 p.2 with hgdef
    have hgpos : 0 < g := by
      rcases hne with h | h
      · exact Int.gcd_pos_of_ne_zero_left _ h
      · exact Int.gcd_pos_of_ne_zero_right _ h
    have hg1 : (g:ℤ) ∣ p.1 := Int.gcd_dvd_left _ _
    have hg2 : (g:ℤ) ∣ p.2 := Int.gcd_dvd_right _ _
    have hcop0 : Int.gcd (p.1 / (g:ℤ)) (p.2 / (g:ℤ)) = 1 := Int.gcd_div_gcd_div_gcd hgpos
    obtain ⟨a, ha⟩ := hg1
    obtain ⟨b, hb⟩ := hg2
    have hgne : (g:ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hM' : M = (g:ℤ)^2 * (a^2 + D * b^2) := by rw [← heq, ha, hb]; ring
    have hdivM : (g:ℤ)^2 ∣ M := ⟨_, hM'⟩
    have hq : M / (g:ℤ)^2 = a^2 + D * b^2 := by
      rw [hM']
      exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hgne)
    rw [mem_biUnion]
    refine ⟨g, ?_, ?_⟩
    · rw [mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, by omega⟩, hdivM⟩
      have : (g:ℤ) ∣ M := (dvd_pow_self _ two_ne_zero).trans hdivM
      rw [← hMn] at this
      exact Int.natCast_dvd_natCast.mp this
    · rw [mem_image]
      refine ⟨(a, b), ?_, ?_⟩
      · rw [prim, mem_filter]
        have hcop : IsCoprime a b := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          rw [ha, hb, Int.mul_ediv_cancel_left _ hgne, Int.mul_ediv_cancel_left _ hgne] at hcop0
          exact hcop0
        obtain ⟨h1, h2, h3, h4⟩ := sol_bound (by omega) hq.symm
        exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, mem_Icc.mpr ⟨h3, h4⟩⟩, hq.symm, hcop⟩
      · simp only [Prod.ext_iff]
        exact ⟨ha.symm, hb.symm⟩
  have hterm : ∀ g ∈ G, (((prim D (M / (g:ℤ)^2)).image
      (fun p => ((g:ℤ) * p.1, (g:ℤ) * p.2))).card : ℤ) ≤
        4 * D * (M.toNat.divisors.card : ℤ) := by
    intro g hg
    rw [hG, mem_filter, Nat.mem_divisors] at hg
    obtain ⟨⟨-, -⟩, hdiv⟩ := hg
    obtain ⟨N, hN⟩ := hdiv
    have hgpos : 0 < (g:ℤ)^2 := by
      rcases eq_or_ne (g:ℤ) 0 with h | h
      · rw [h] at hN; simp at hN; omega
      · positivity
    have hNq : M / (g:ℤ)^2 = N := by rw [hN]; exact Int.mul_ediv_cancel_left _ hgpos.ne'
    have hN1 : 1 ≤ N := by
      by_contra hc
      push Not at hc
      have : (g:ℤ)^2 * N ≤ 0 := by nlinarith
      omega
    rw [hNq]
    have hc1 := card_image_le (s := prim D N) (f := fun p => ((g:ℤ) * p.1, (g:ℤ) * p.2))
    have hc2 := prim_card D N hD hN1
    have hc3 := sqrt_count D (by omega) N.toNat (by omega)
    have hNn : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg (by omega)
    rw [hNn] at hc3
    have hdvd : N.toNat ∣ M.toNat := by
      have : (N.toNat : ℤ) ∣ (M.toNat : ℤ) := by
        rw [hNn, hMn, hN]; exact dvd_mul_left _ _
      exact Int.natCast_dvd_natCast.mp this
    have hc4 : N.toNat.divisors.card ≤ M.toNat.divisors.card :=
      card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)
    have hc4' : ((N.toNat.divisors.card : ℕ) : ℤ) ≤ (M.toNat.divisors.card : ℤ) := by
      exact_mod_cast hc4
    have hc1' : (((prim D N).image (fun p => ((g:ℤ) * p.1, (g:ℤ) * p.2))).card : ℤ) ≤
        ((prim D N).card : ℤ) := by exact_mod_cast hc1
    have hc2' : ((prim D N).card : ℤ) ≤
        2 * (((range N.toNat).filter (fun t : ℕ => (N:ℤ) ∣ (t:ℤ)^2 + D)).card : ℤ) := by
      rw [hNn] at hc2
      exact_mod_cast hc2
    have hD0 : (0:ℤ) ≤ D := by omega
    nlinarith
  have hGcard : G.card ≤ M.toNat.divisors.card := card_le_card (filter_subset _ _)
  calc ((sols D M).card : ℤ)
      ≤ ((G.biUnion (fun g => (prim D (M / (g:ℤ)^2)).image
          (fun p => ((g:ℤ) * p.1, (g:ℤ) * p.2)))).card : ℤ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ g ∈ G, (((prim D (M / (g:ℤ)^2)).image
          (fun p => ((g:ℤ) * p.1, (g:ℤ) * p.2))).card : ℤ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ g ∈ G, 4 * D * (M.toNat.divisors.card : ℤ) := sum_le_sum hterm
    _ = (G.card : ℤ) * (4 * D * (M.toNat.divisors.card : ℤ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (M.toNat.divisors.card : ℤ) * (4 * D * (M.toNat.divisors.card : ℤ)) := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hGcard)
        have : (0:ℤ) ≤ D := by omega
        positivity
    _ = 4 * D * ((M.toNat.divisors.card : ℕ) : ℤ)^2 := by ring

/-! ### (C) geometry helpers -/

theorem lp_apply {d : ℕ} (n : Fin d → ℤ) (i : Fin d) :
    (OMA.S_mo_318747.latticePoint n) i = (n i : ℝ) := by
  simp [OMA.S_mo_318747.latticePoint]

theorem lp_sub {d : ℕ} (n n' : Fin d → ℤ) :
    OMA.S_mo_318747.latticePoint n - OMA.S_mo_318747.latticePoint n' =
      OMA.S_mo_318747.latticePoint (n - n') := by
  ext i
  simp [lp_apply]

theorem lp_dist_sq {d : ℕ} (n : Fin d → ℤ) (a : EuclideanSpace ℝ (Fin d)) :
    dist (OMA.S_mo_318747.latticePoint n) a ^ 2 = ∑ k, ((n k : ℝ) - a k)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Real.dist_eq, sq_abs, lp_apply]

theorem coord_le {d : ℕ} (n : Fin d → ℤ) (a : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hR : 0 ≤ R)
    (h : dist (OMA.S_mo_318747.latticePoint n) a = R) (k : Fin d) :
    |(n k : ℝ) - a k| ≤ R := by
  have h1 : ((n k : ℝ) - a k)^2 ≤ R^2 := by
    rw [← h, lp_dist_sq]
    exact Finset.single_le_sum (f := fun k => ((n k : ℝ) - a k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 := Real.abs_le_sqrt h1
  rwa [Real.sqrt_sq hR] at h2

/-- If `c1, c2 ∈ W` have a nonzero minor and `dim W ≤ 2`, every integer vector of `W` has integer
coordinates (Cramer) in terms of `c1, c2` after scaling by the minor. -/
theorem cramer_span {d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : Module.finrank ℝ W ≤ 2)
    (c1 c2 : Fin d → ℤ) (h1 : OMA.S_mo_318747.latticePoint c1 ∈ W)
    (h2 : OMA.S_mo_318747.latticePoint c2 ∈ W) (i0 j0 : Fin d)
    (hD0 : c1 i0 * c2 j0 - c1 j0 * c2 i0 ≠ 0)
    (m : Fin d → ℤ) (hm : OMA.S_mo_318747.latticePoint m ∈ W) (k : Fin d) :
    (c1 i0 * c2 j0 - c1 j0 * c2 i0) * m k =
      (m i0 * c2 j0 - m j0 * c2 i0) * c1 k + (c1 i0 * m j0 - c1 j0 * m i0) * c2 k := by
  have hD0r : ((c1 i0 : ℝ) * c2 j0 - c1 j0 * c2 i0) ≠ 0 := by exact_mod_cast hD0
  have hli : LinearIndependent ℝ ![OMA.S_mo_318747.latticePoint c1,
      OMA.S_mo_318747.latticePoint c2] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i0) hst
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v j0) hst
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lp_apply, PiLp.zero_apply] at e1 e2
    constructor
    · have : s * ((c1 i0 : ℝ) * c2 j0 - c1 j0 * c2 i0) = 0 := by
        linear_combination (c2 j0 : ℝ) * e1 - (c2 i0 : ℝ) * e2
      exact (mul_eq_zero.mp this).resolve_right hD0r
    · have : t * ((c1 i0 : ℝ) * c2 j0 - c1 j0 * c2 i0) = 0 := by
        linear_combination (c1 i0 : ℝ) * e2 - (c1 j0 : ℝ) * e1
      exact (mul_eq_zero.mp this).resolve_right hD0r
  have hle : Submodule.span ℝ (Set.range ![OMA.S_mo_318747.latticePoint c1,
      OMA.S_mo_318747.latticePoint c2]) ≤ W := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact h1
    · exact h2
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range ![OMA.S_mo_318747.latticePoint c1,
      OMA.S_mo_318747.latticePoint c2])) = 2 := by
    rw [finrank_span_eq_card hli]
    simp
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hrank]; exact hW)
  rw [← heq] at hm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  rw [Fin.sum_univ_two] at hc
  have ek : ∀ l, (m l : ℝ) = c 0 * c1 l + c 1 * c2 l := by
    intro l
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v l) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    linarith
  have hr : ((c1 i0 : ℝ) * c2 j0 - c1 j0 * c2 i0) * m k =
      ((m i0 : ℝ) * c2 j0 - m j0 * c2 i0) * c1 k + ((c1 i0 : ℝ) * m j0 - c1 j0 * m i0) * c2 k := by
    rw [ek k, ek i0, ek j0]
    ring
  exact_mod_cast hr

/-- Three distinct collinear integer points cannot lie on a common sphere. -/
theorem three_collinear {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n0 n1 n2 : Fin d → ℤ)
    (h0 : ∑ k, ((n0 k:ℝ) - a k)^2 = R^2) (h1 : ∑ k, ((n1 k:ℝ) - a k)^2 = R^2)
    (h2 : ∑ k, ((n2 k:ℝ) - a k)^2 = R^2)
    (hcol : ∀ k l, (n1 k - n0 k) * (n2 l - n0 l) = (n1 l - n0 l) * (n2 k - n0 k))
    (h01 : n0 ≠ n1) (h02 : n0 ≠ n2) (h12 : n1 ≠ n2) : False := by
  have hex : ∃ k0, n1 k0 - n0 k0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h01 (funext fun k => by have := hc k; omega)
  obtain ⟨k0, hk0⟩ := hex
  have hk0r : ((n1 k0 : ℝ) - n0 k0) ≠ 0 := by exact_mod_cast hk0
  set t : ℝ := ((n2 k0 : ℝ) - n0 k0) / ((n1 k0 : ℝ) - n0 k0) with ht
  have hm2 : ∀ l, ((n2 l : ℝ) - n0 l) = t * ((n1 l : ℝ) - n0 l) := by
    intro l
    have := hcol k0 l
    have hr : ((n1 k0 : ℝ) - n0 k0) * ((n2 l : ℝ) - n0 l) =
        ((n1 l : ℝ) - n0 l) * ((n2 k0 : ℝ) - n0 k0) := by exact_mod_cast this
    rw [ht]
    field_simp
    linarith
  set A : ℝ := ∑ k, ((n1 k : ℝ) - n0 k)^2 with hA
  set B : ℝ := ∑ k, ((n1 k : ℝ) - n0 k) * ((n0 k : ℝ) - a k) with hB
  have hApos : 0 < A := by
    have : ((n1 k0 : ℝ) - n0 k0)^2 ≤ A :=
      Finset.single_le_sum (f := fun k => ((n1 k : ℝ) - n0 k)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k0)
    have : 0 < ((n1 k0 : ℝ) - n0 k0)^2 := by positivity
    linarith
  have e1 : A + 2 * B = 0 := by
    have hpt : ∀ k, ((n1 k:ℝ) - a k)^2 = ((n1 k : ℝ) - n0 k)^2 +
        2 * (((n1 k : ℝ) - n0 k) * ((n0 k : ℝ) - a k)) + ((n0 k:ℝ) - a k)^2 := fun k => by ring
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, h0] at h1
    rw [hA, hB]
    linarith
  have e2 : t^2 * A + 2 * t * B = 0 := by
    have hpt : ∀ k, ((n2 k:ℝ) - a k)^2 = t^2 * ((n1 k : ℝ) - n0 k)^2 +
        2 * t * (((n1 k : ℝ) - n0 k) * ((n0 k : ℝ) - a k)) + ((n0 k:ℝ) - a k)^2 := by
      intro k
      have := hm2 k
      have : (n2 k : ℝ) = n0 k + t * ((n1 k : ℝ) - n0 k) := by linarith
      rw [this]
      ring
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, h0] at h2
    rw [hA, hB]
    linarith
  have ht01 : t * (t - 1) * A = 0 := by linear_combination e2 - t * e1
  rcases mul_eq_zero.mp ht01 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · apply h02
      funext l
      have := hm2 l
      rw [h, zero_mul] at this
      have : (n2 l : ℝ) = n0 l := by linarith
      exact_mod_cast this.symm
    · apply h12
      funext l
      have := hm2 l
      have ht1 : t = 1 := by linarith
      rw [ht1, one_mul] at this
      have : (n2 l : ℝ) = n1 l := by linarith
      exact_mod_cast this.symm
  · linarith

/-- Collinearity transfers from Cramer coordinates to the vectors themselves. -/
theorem minor_zero {d : ℕ} (c1 c2 : Fin d → ℤ) (D0 : ℤ) (hD0 : D0 ≠ 0) (u v : Fin d → ℤ)
    (U1 U2 V1 V2 : ℤ) (hu : ∀ k, D0 * u k = U1 * c1 k + U2 * c2 k)
    (hv : ∀ k, D0 * v k = V1 * c1 k + V2 * c2 k) (hδ : U1 * V2 - U2 * V1 = 0) (k l : Fin d) :
    u k * v l = u l * v k := by
  have h : (D0 * D0) * (u k * v l - u l * v k) = 0 := by
    have e : (D0 * D0) * (u k * v l - u l * v k) =
        (D0 * u k) * (D0 * v l) - (D0 * u l) * (D0 * v k) := by ring
    rw [e, hu k, hv l, hu l, hv k]
    linear_combination (c1 k * c2 l - c1 l * c2 k) * hδ
  have h2 : D0 * D0 ≠ 0 := mul_ne_zero hD0 hD0
  have := (mul_eq_zero.mp h).resolve_left h2
  linarith

/-- The binary quadratic form with integer coefficients. -/
def Qf (g11 g12 g22 y1 y2 : ℤ) : ℤ := g11 * y1^2 + 2 * g12 * y1 * y2 + g22 * y2^2

/-- Cramer coordinates of an integer vector with respect to `c1, c2` (scaled by the minor). -/
def Ycoord {d : ℕ} (c1 c2 : Fin d → ℤ) (i0 j0 : Fin d) (m : Fin d → ℤ) : ℤ × ℤ :=
  (m i0 * c2 j0 - m j0 * c2 i0, c1 i0 * m j0 - c1 j0 * m i0)

theorem rpow_sq {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : (x ^ t)^2 = x ^ (2 * t) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

theorem abs_mul_le' {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem qf_bound (g11 g12 g22 y1 y2 : ℤ) (Y : ℝ) (h0 : 0 ≤ g11) (h0' : 0 ≤ g22)
    (hy1 : |(y1:ℝ)| ≤ Y) (hy2 : |(y2:ℝ)| ≤ Y) :
    |((Qf g11 g12 g22 y1 y2 : ℤ) : ℝ)| ≤ ((g11:ℝ) + 2 * |(g12:ℝ)| + g22) * Y^2 := by
  have hY : 0 ≤ Y := (abs_nonneg _).trans hy1
  have hg11 : (0:ℝ) ≤ g11 := by exact_mod_cast h0
  have hg22 : (0:ℝ) ≤ g22 := by exact_mod_cast h0'
  have a1 : |(g11:ℝ) * (y1:ℝ)^2| ≤ g11 * Y^2 := by
    rw [abs_mul, abs_of_nonneg hg11, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy1 2) hg11
  have a3 : |(g22:ℝ) * (y2:ℝ)^2| ≤ g22 * Y^2 := by
    rw [abs_mul, abs_of_nonneg hg22, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy2 2) hg22
  have a2 : |2 * (g12:ℝ) * y1 * y2| ≤ 2 * |(g12:ℝ)| * Y^2 := by
    have : |2 * (g12:ℝ) * y1 * y2| = 2 * |(g12:ℝ)| * (|(y1:ℝ)| * |(y2:ℝ)|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := mul_le_mul hy1 hy2 (abs_nonneg _) hY
    rw [sq]
    exact this
  unfold Qf
  push_cast
  calc |(g11:ℝ) * (y1:ℝ)^2 + 2 * (g12:ℝ) * y1 * y2 + (g22:ℝ) * (y2:ℝ)^2|
      ≤ |(g11:ℝ) * (y1:ℝ)^2| + |2 * (g12:ℝ) * y1 * y2| + |(g22:ℝ) * (y2:ℝ)^2| :=
        abs_add_three _ _ _
    _ ≤ g11 * Y^2 + 2 * |(g12:ℝ)| * Y^2 + g22 * Y^2 := by linarith
    _ = ((g11:ℝ) + 2 * |(g12:ℝ)| + g22) * Y^2 := by ring

set_option maxHeartbeats 1000000 in
/-- The circle case: lattice points of a translate of a plane `W` on a sphere. -/
theorem circle_bound {d : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hW : Module.finrank ℝ W ≤ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : EuclideanSpace ℝ (Fin d)) (R : ℝ), 1 ≤ R →
      ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, dist (OMA.S_mo_318747.latticePoint n) a = R) →
        (∀ n ∈ S, ∀ n' ∈ S,
          OMA.S_mo_318747.latticePoint n - OMA.S_mo_318747.latticePoint n' ∈ W) →
          (S.card : ℝ) ≤ C * R ^ ε := by
  have hsph : ∀ (a : EuclideanSpace ℝ (Fin d)) (R : ℝ) (n : Fin d → ℤ),
      dist (OMA.S_mo_318747.latticePoint n) a = R → ∑ k, ((n k : ℝ) - a k)^2 = R^2 := by
    intro a R n h
    rw [← lp_dist_sq, h]
  by_cases hyes : ∃ c1 c2 : Fin d → ℤ, OMA.S_mo_318747.latticePoint c1 ∈ W ∧
      OMA.S_mo_318747.latticePoint c2 ∈ W ∧ ∃ i0 j0, c1 i0 * c2 j0 - c1 j0 * c2 i0 ≠ 0
  swap
  · refine ⟨2, by norm_num, fun a R hR S hS hSW => ?_⟩
    have hcard : S.card ≤ 2 := by
      by_contra hc
      push Not at hc
      obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hc
      push Not at hyes
      apply three_collinear a R p q r (hsph a R p (hS p hp)) (hsph a R q (hS q hq))
        (hsph a R r (hS r hr)) _ hpq hpr hqr
      intro k l
      have hq' : OMA.S_mo_318747.latticePoint (q - p) ∈ W := by
        rw [← lp_sub]; exact hSW q hq p hp
      have hr' : OMA.S_mo_318747.latticePoint (r - p) ∈ W := by
        rw [← lp_sub]; exact hSW r hr p hp
      have := hyes (q - p) (r - p) hq' hr' k l
      simp only [Pi.sub_apply] at this
      linarith
    have h1 : (1:ℝ) ≤ R ^ ε := Real.one_le_rpow hR hε.le
    calc (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
      _ ≤ 2 * R ^ ε := by linarith
  obtain ⟨c1, c2, hc1, hc2, i0, j0, hD0⟩ := hyes
  obtain ⟨D0, hD0def⟩ : ∃ D0 : ℤ, D0 = c1 i0 * c2 j0 - c1 j0 * c2 i0 := ⟨_, rfl⟩
  have hD0ne : D0 ≠ 0 := by rw [hD0def]; exact hD0
  obtain ⟨g11, hg11⟩ : ∃ g : ℤ, g = ∑ k, c1 k * c1 k := ⟨_, rfl⟩
  obtain ⟨g12, hg12⟩ : ∃ g : ℤ, g = ∑ k, c1 k * c2 k := ⟨_, rfl⟩
  obtain ⟨g22, hg22⟩ : ∃ g : ℤ, g = ∑ k, c2 k * c2 k := ⟨_, rfl⟩
  obtain ⟨Δ, hΔdef⟩ : ∃ g : ℤ, g = g11 * g22 - g12 ^ 2 := ⟨_, rfl⟩
  have hQsum : ∀ y1 y2 : ℤ, ∑ k, (y1 * c1 k + y2 * c2 k)^2 = Qf g11 g12 g22 y1 y2 := by
    intro y1 y2
    calc ∑ k, (y1 * c1 k + y2 * c2 k)^2
        = ∑ k, (y1^2 * (c1 k * c1 k) + 2 * y1 * y2 * (c1 k * c2 k) + y2^2 * (c2 k * c2 k)) :=
          Finset.sum_congr rfl (fun k _ => by ring)
      _ = y1^2 * (∑ k, c1 k * c1 k) + 2 * y1 * y2 * (∑ k, c1 k * c2 k) +
            y2^2 * (∑ k, c2 k * c2 k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
      _ = Qf g11 g12 g22 y1 y2 := by unfold Qf; rw [hg11, hg12, hg22]; ring
  have hQpos : ∀ y1 y2 : ℤ, (y1 ≠ 0 ∨ y2 ≠ 0) → 0 < Qf g11 g12 g22 y1 y2 := by
    intro y1 y2 hy
    rw [← hQsum]
    rcases (Finset.sum_nonneg (fun k _ => sq_nonneg (y1 * c1 k + y2 * c2 k))).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ k, y1 * c1 k + y2 * c2 k = 0 := by
        intro k
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => sq_nonneg (y1 * c1 k + y2 * c2 k))).mp h.symm k (Finset.mem_univ k)
        exact (pow_eq_zero_iff two_ne_zero).mp this
      have hi := hz i0
      have hj := hz j0
      have e1 : y1 * D0 = 0 := by rw [hD0def]; linear_combination c2 j0 * hi - c2 i0 * hj
      have e2 : y2 * D0 = 0 := by rw [hD0def]; linear_combination c1 i0 * hj - c1 j0 * hi
      rcases hy with hy | hy
      · exact hy ((mul_eq_zero.mp e1).resolve_right hD0ne)
      · exact hy ((mul_eq_zero.mp e2).resolve_right hD0ne)
  have hg11pos : 1 ≤ g11 := by
    have := hQpos 1 0 (Or.inl one_ne_zero)
    unfold Qf at this
    nlinarith
  have hg22nn : 0 ≤ g22 := by
    rw [hg22]
    exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  have hΔpos : 1 ≤ Δ := by
    have h := hQpos (-g12) g11 (Or.inr (by omega))
    have e : Qf g11 g12 g22 (-g12) g11 = g11 * Δ := by unfold Qf; rw [hΔdef]; ring
    rw [e] at h
    have : 0 < Δ := by
      by_contra hc
      push Not at hc
      nlinarith
    omega
  obtain ⟨cm, hcm⟩ : ∃ c : ℤ, c = ∑ k, (|c1 k| + |c2 k|) := ⟨_, rfl⟩
  have hc1le : ∀ k, |c1 k| ≤ cm := fun k => by
    have := Finset.single_le_sum (f := fun k => |c1 k| + |c2 k|) (fun k _ => by positivity)
      (Finset.mem_univ k)
    rw [hcm]
    linarith [abs_nonneg (c2 k)]
  have hc2le : ∀ k, |c2 k| ≤ cm := fun k => by
    have := Finset.single_le_sum (f := fun k => |c1 k| + |c2 k|) (fun k _ => by positivity)
      (Finset.mem_univ k)
    rw [hcm]
    linarith [abs_nonneg (c1 k)]
  have hcm0 : 0 ≤ cm := (abs_nonneg _).trans (hc1le i0)
  have hc1le' : ∀ k, |(c1 k : ℝ)| ≤ cm := fun k => by
    have := hc1le k; rw [← Int.cast_abs]; exact_mod_cast this
  have hc2le' : ∀ k, |(c2 k : ℝ)| ≤ cm := fun k => by
    have := hc2le k; rw [← Int.cast_abs]; exact_mod_cast this
  obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = 4 * cm := ⟨_, rfl⟩
  have hcmr0 : (0:ℝ) ≤ cm := by exact_mod_cast hcm0
  have hK10 : 0 ≤ K1 := by rw [hK1]; linarith
  obtain ⟨Gr, hGr⟩ : ∃ G : ℝ, G = (g11:ℝ) + 2 * |(g12:ℝ)| + g22 := ⟨_, rfl⟩
  have hGr0 : 0 ≤ Gr := by
    rw [hGr]
    have : (0:ℝ) ≤ g11 := by exact_mod_cast (by omega : (0:ℤ) ≤ g11)
    have : (0:ℝ) ≤ g22 := by exact_mod_cast hg22nn
    positivity
  obtain ⟨K3, hK3⟩ : ∃ K : ℝ,
      K = 16 * Gr^2 * K1^6 * ((Δ:ℝ) + ((g11:ℝ) + |(g12:ℝ)|)^2) := ⟨_, rfl⟩
  have hΔr : (1:ℝ) ≤ Δ := by exact_mod_cast hΔpos
  have hK30 : 0 ≤ K3 := by
    rw [hK3]
    have : (0:ℝ) ≤ Δ := by linarith
    positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (ε / 12) 1 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := by rw [hη]; exact min_le_right _ _
  have hη12 : 12 * η ≤ ε := by
    have := min_le_left (ε/12) 1
    rw [← hη] at this
    linarith
  obtain ⟨Cη, hCη1, hCη⟩ := divisor_bound hη0 hη1
  have hCpos : 0 ≤ 16 * (Δ:ℝ) * Cη^2 * (K3 + 1) ^ (2 * η) := by
    have : (0:ℝ) ≤ Δ := by linarith
    positivity
  refine ⟨2 + 16 * (Δ:ℝ) * Cη^2 * (K3 + 1) ^ (2 * η), by positivity, ?_⟩
  intro a R hR S hS hSW
  have hR0 : 0 ≤ R := by linarith
  have hRε : 1 ≤ R ^ ε := Real.one_le_rpow hR hε.le
  by_cases hsmall : S.card ≤ 2
  · calc (S.card : ℝ) ≤ 2 := by exact_mod_cast hsmall
      _ ≤ (2 + 16 * (Δ:ℝ) * Cη^2 * (K3 + 1) ^ (2 * η)) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hRε (by positivity)
  push Not at hsmall
  obtain ⟨n0, hn0⟩ : S.Nonempty := by rw [← Finset.card_pos]; omega
  -- Cramer coordinates relative to `n0`
  have hYrep : ∀ n ∈ S, ∀ k, D0 * (n k - n0 k) =
      (Ycoord c1 c2 i0 j0 (n - n0)).1 * c1 k + (Ycoord c1 c2 i0 j0 (n - n0)).2 * c2 k := by
    intro n hn k
    have hm : OMA.S_mo_318747.latticePoint (n - n0) ∈ W := by
      rw [← lp_sub]; exact hSW n hn n0 hn0
    have := cramer_span W hW c1 c2 hc1 hc2 i0 j0 hD0 (n - n0) hm k
    rw [hD0def]
    simpa [Ycoord] using this
  have hYinj : ∀ n ∈ S, ∀ n' ∈ S, Ycoord c1 c2 i0 j0 (n - n0) = Ycoord c1 c2 i0 j0 (n' - n0) →
      n = n' := by
    intro n hn n' hn' he
    funext k
    have h1 := hYrep n hn k
    have h2 := hYrep n' hn' k
    rw [he, ← h2] at h1
    have := mul_left_cancel₀ hD0ne h1
    omega
  have hYbnd : ∀ n ∈ S, |(((Ycoord c1 c2 i0 j0 (n - n0)).1 : ℤ) : ℝ)| ≤ K1 * R ∧
      |(((Ycoord c1 c2 i0 j0 (n - n0)).2 : ℤ) : ℝ)| ≤ K1 * R := by
    intro n hn
    have hm : ∀ k, |(n k : ℝ) - n0 k| ≤ 2 * R := by
      intro k
      have h1 := coord_le n a R hR0 (hS n hn) k
      have h2 := coord_le n0 a R hR0 (hS n0 hn0) k
      calc |(n k : ℝ) - n0 k| = |((n k : ℝ) - a k) - ((n0 k : ℝ) - a k)| := by ring_nf
        _ ≤ |(n k : ℝ) - a k| + |(n0 k : ℝ) - a k| := abs_sub _ _
        _ ≤ 2 * R := by linarith
    have hcmr : (0:ℝ) ≤ cm := by exact_mod_cast hcm0
    constructor
    · simp only [Ycoord, Pi.sub_apply]
      push_cast
      calc |((n i0 : ℝ) - n0 i0) * c2 j0 - ((n j0 : ℝ) - n0 j0) * c2 i0|
          ≤ |((n i0 : ℝ) - n0 i0) * c2 j0| + |((n j0 : ℝ) - n0 j0) * c2 i0| := abs_sub _ _
        _ ≤ 2 * R * cm + 2 * R * cm := add_le_add (abs_mul_le' (hm i0) (hc2le' j0))
            (abs_mul_le' (hm j0) (hc2le' i0))
        _ = K1 * R := by rw [hK1]; ring
    · simp only [Ycoord, Pi.sub_apply]
      push_cast
      calc |(c1 i0 : ℝ) * ((n j0 : ℝ) - n0 j0) - (c1 j0 : ℝ) * ((n i0 : ℝ) - n0 i0)|
          ≤ |(c1 i0 : ℝ) * ((n j0 : ℝ) - n0 j0)| + |(c1 j0 : ℝ) * ((n i0 : ℝ) - n0 i0)| :=
            abs_sub _ _
        _ ≤ cm * (2 * R) + cm * (2 * R) := add_le_add (abs_mul_le' (hc1le' i0) (hm j0))
            (abs_mul_le' (hc1le' j0) (hm i0))
        _ = K1 * R := by rw [hK1]; ring
  -- the quadratic equation in Cramer coordinates
  have hYeq : ∀ n ∈ S, ((Qf g11 g12 g22 (Ycoord c1 c2 i0 j0 (n - n0)).1
      (Ycoord c1 c2 i0 j0 (n - n0)).2 : ℤ) : ℝ) +
      (2 * (D0:ℝ) * ∑ k, (c1 k:ℝ) * ((n0 k:ℝ) - a k)) * (Ycoord c1 c2 i0 j0 (n - n0)).1 +
      (2 * (D0:ℝ) * ∑ k, (c2 k:ℝ) * ((n0 k:ℝ) - a k)) * (Ycoord c1 c2 i0 j0 (n - n0)).2 = 0 := by
    intro n hn
    obtain ⟨Y1, hY1⟩ : ∃ y : ℤ, y = (Ycoord c1 c2 i0 j0 (n - n0)).1 := ⟨_, rfl⟩
    obtain ⟨Y2, hY2⟩ : ∃ y : ℤ, y = (Ycoord c1 c2 i0 j0 (n - n0)).2 := ⟨_, rfl⟩
    rw [← hY1, ← hY2]
    have hrep : ∀ k, (D0:ℝ) * ((n k:ℝ) - n0 k) = (Y1:ℝ) * c1 k + (Y2:ℝ) * c2 k := by
      intro k
      have := hYrep n hn k
      rw [← hY1, ← hY2] at this
      exact_mod_cast this
    have h1 := hsph a R n (hS n hn)
    have h0 := hsph a R n0 (hS n0 hn0)
    have hA : ∑ k, (((n k:ℝ) - n0 k)^2 + 2 * (((n k:ℝ) - n0 k) * ((n0 k : ℝ) - a k))) = 0 := by
      have hpt : ∀ k, ((n k:ℝ) - a k)^2 = (((n k:ℝ) - n0 k)^2 +
          2 * (((n k:ℝ) - n0 k) * ((n0 k : ℝ) - a k))) + ((n0 k:ℝ) - a k)^2 := fun k => by ring
      rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, h0] at h1
      linarith
    have hB : ∑ k, ((Y1:ℝ)^2 * ((c1 k:ℝ) * c1 k) + 2 * (Y1:ℝ) * Y2 * ((c1 k:ℝ) * c2 k) +
        (Y2:ℝ)^2 * ((c2 k:ℝ) * c2 k) + (Y1:ℝ) * (2 * (D0:ℝ) * ((c1 k:ℝ) * ((n0 k:ℝ) - a k))) +
        (Y2:ℝ) * (2 * (D0:ℝ) * ((c2 k:ℝ) * ((n0 k:ℝ) - a k)))) = 0 := by
      have hpt : ∀ k, (Y1:ℝ)^2 * ((c1 k:ℝ) * c1 k) + 2 * (Y1:ℝ) * Y2 * ((c1 k:ℝ) * c2 k) +
          (Y2:ℝ)^2 * ((c2 k:ℝ) * c2 k) + (Y1:ℝ) * (2 * (D0:ℝ) * ((c1 k:ℝ) * ((n0 k:ℝ) - a k))) +
          (Y2:ℝ) * (2 * (D0:ℝ) * ((c2 k:ℝ) * ((n0 k:ℝ) - a k))) =
          (D0:ℝ)^2 * (((n k:ℝ) - n0 k)^2 + 2 * (((n k:ℝ) - n0 k) * ((n0 k : ℝ) - a k))) := by
        intro k
        have e := hrep k
        have : (D0:ℝ)^2 * (((n k:ℝ) - n0 k)^2 + 2 * (((n k:ℝ) - n0 k) * ((n0 k : ℝ) - a k))) =
            ((D0:ℝ) * ((n k:ℝ) - n0 k))^2 +
              2 * (D0:ℝ) * (((D0:ℝ) * ((n k:ℝ) - n0 k)) * ((n0 k : ℝ) - a k)) := by ring
        rw [this, e]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hpt k), ← Finset.mul_sum, hA, mul_zero]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hB
    unfold Qf
    push_cast
    rw [hg11, hg12, hg22]
    push_cast
    linear_combination hB
  -- dichotomy: two independent solutions, or all collinear
  by_cases hii : ∃ n1 ∈ S, ∃ n2 ∈ S, (Ycoord c1 c2 i0 j0 (n1 - n0)).1 *
      (Ycoord c1 c2 i0 j0 (n2 - n0)).2 -
      (Ycoord c1 c2 i0 j0 (n1 - n0)).2 * (Ycoord c1 c2 i0 j0 (n2 - n0)).1 ≠ 0
  swap
  · exfalso
    push Not at hii
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hsmall
    apply three_collinear a R p q r (hsph a R p (hS p hp)) (hsph a R q (hS q hq))
      (hsph a R r (hS r hr)) _ hpq hpr hqr
    intro k l
    have hu : ∀ k, D0 * (q - p) k = ((Ycoord c1 c2 i0 j0 (q - n0)).1 -
        (Ycoord c1 c2 i0 j0 (p - n0)).1) * c1 k + ((Ycoord c1 c2 i0 j0 (q - n0)).2 -
        (Ycoord c1 c2 i0 j0 (p - n0)).2) * c2 k := by
      intro k
      have h1 := hYrep q hq k
      have h2 := hYrep p hp k
      simp only [Pi.sub_apply]
      linear_combination h1 - h2
    have hv : ∀ k, D0 * (r - p) k = ((Ycoord c1 c2 i0 j0 (r - n0)).1 -
        (Ycoord c1 c2 i0 j0 (p - n0)).1) * c1 k + ((Ycoord c1 c2 i0 j0 (r - n0)).2 -
        (Ycoord c1 c2 i0 j0 (p - n0)).2) * c2 k := by
      intro k
      have h1 := hYrep r hr k
      have h2 := hYrep p hp k
      simp only [Pi.sub_apply]
      linear_combination h1 - h2
    have hδ := minor_zero c1 c2 D0 hD0ne (q - p) (r - p) _ _ _ _ hu hv (by
      have e1 := hii q hq r hr
      have e2 := hii q hq p hp
      have e3 := hii p hp r hr
      linear_combination e1 - e2 - e3) k l
    simp only [Pi.sub_apply] at hδ
    exact hδ
  obtain ⟨n1, hn1, n2, hn2, hδne⟩ := hii
  have eA := hYeq n1 hn1
  have eB := hYeq n2 hn2
  have bA := hYbnd n1 hn1
  have bB := hYbnd n2 hn2
  generalize hl1 : (2 * (D0:ℝ) * ∑ k, (c1 k:ℝ) * ((n0 k:ℝ) - a k)) = l1 at hYeq eA eB
  generalize hl2 : (2 * (D0:ℝ) * ∑ k, (c2 k:ℝ) * ((n0 k:ℝ) - a k)) = l2 at hYeq eA eB
  generalize hA1 : (Ycoord c1 c2 i0 j0 (n1 - n0)).1 = A1 at eA bA hδne
  generalize hA2 : (Ycoord c1 c2 i0 j0 (n1 - n0)).2 = A2 at eA bA hδne
  generalize hB1 : (Ycoord c1 c2 i0 j0 (n2 - n0)).1 = B1 at eB bB hδne
  generalize hB2 : (Ycoord c1 c2 i0 j0 (n2 - n0)).2 = B2 at eB bB hδne
  obtain ⟨δ, hδ⟩ : ∃ x : ℤ, x = A1 * B2 - A2 * B1 := ⟨_, rfl⟩
  obtain ⟨q1, hq1⟩ : ∃ x : ℤ, x = Qf g11 g12 g22 A1 A2 := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ x : ℤ, x = Qf g11 g12 g22 B1 B2 := ⟨_, rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ x : ℤ, x = -q1 * B2 + q2 * A2 := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ x : ℤ, x = -q2 * A1 + q1 * B1 := ⟨_, rfl⟩
  rw [← hq1] at eA
  rw [← hq2] at eB
  have hδne' : δ ≠ 0 := by rw [hδ]; exact hδne
  have hl1' : (δ:ℝ) * l1 = h1 := by
    rw [hδ, hh1]; push_cast
    linear_combination (B2:ℝ) * eA - (A2:ℝ) * eB
  have hl2' : (δ:ℝ) * l2 = h2 := by
    rw [hδ, hh2]; push_cast
    linear_combination (A1:ℝ) * eB - (B1:ℝ) * eA
  have hint : ∀ n ∈ S, δ * Qf g11 g12 g22 (Ycoord c1 c2 i0 j0 (n - n0)).1
      (Ycoord c1 c2 i0 j0 (n - n0)).2 + h1 * (Ycoord c1 c2 i0 j0 (n - n0)).1 +
      h2 * (Ycoord c1 c2 i0 j0 (n - n0)).2 = 0 := by
    intro n hn
    have e := hYeq n hn
    have : ((δ * Qf g11 g12 g22 (Ycoord c1 c2 i0 j0 (n - n0)).1
      (Ycoord c1 c2 i0 j0 (n - n0)).2 + h1 * (Ycoord c1 c2 i0 j0 (n - n0)).1 +
      h2 * (Ycoord c1 c2 i0 j0 (n - n0)).2 : ℤ) : ℝ) = 0 := by
      push_cast
      rw [← hl1', ← hl2']
      linear_combination (δ:ℝ) * e
    exact_mod_cast this
  -- complete the square
  obtain ⟨ee, hee⟩ : ∃ x : ℤ, x = g11 * h2 - g12 * h1 := ⟨_, rfl⟩
  obtain ⟨Mm, hMm⟩ : ∃ x : ℤ, x = Δ * h1^2 + ee^2 := ⟨_, rfl⟩
  have hsq : ∀ n ∈ S, (2 * δ * Δ * (Ycoord c1 c2 i0 j0 (n - n0)).2 + ee)^2 +
      Δ * (2 * δ * (g11 * (Ycoord c1 c2 i0 j0 (n - n0)).1 +
        g12 * (Ycoord c1 c2 i0 j0 (n - n0)).2) + h1)^2 = Mm := by
    intro n hn
    have e := hint n hn
    unfold Qf at e
    rw [hMm, hee, hΔdef]
    linear_combination (4 * δ * (g11 * g22 - g12 ^ 2) * g11) * e
  -- the injection into the solutions of `X² + 4Δ Y² = 4 Mm`
  let Φ : (Fin d → ℤ) → ℤ × ℤ := fun n =>
    (2 * (2 * δ * Δ * (Ycoord c1 c2 i0 j0 (n - n0)).2 + ee),
     2 * δ * (g11 * (Ycoord c1 c2 i0 j0 (n - n0)).1 + g12 * (Ycoord c1 c2 i0 j0 (n - n0)).2) + h1)
  have hΦinj : Set.InjOn Φ (S : Set (Fin d → ℤ)) := by
    intro n hn n' hn' he
    simp only [Φ, Prod.mk.injEq] at he
    obtain ⟨he1, he2⟩ := he
    have hΔne : Δ ≠ 0 := by omega
    have hy2 : (Ycoord c1 c2 i0 j0 (n - n0)).2 = (Ycoord c1 c2 i0 j0 (n' - n0)).2 := by
      have : (2 * δ * Δ) * (Ycoord c1 c2 i0 j0 (n - n0)).2 =
          (2 * δ * Δ) * (Ycoord c1 c2 i0 j0 (n' - n0)).2 := by linarith
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hδne') hΔne) this
    have hy1 : (Ycoord c1 c2 i0 j0 (n - n0)).1 = (Ycoord c1 c2 i0 j0 (n' - n0)).1 := by
      rw [hy2] at he2
      have : (2 * δ * g11) * (Ycoord c1 c2 i0 j0 (n - n0)).1 =
          (2 * δ * g11) * (Ycoord c1 c2 i0 j0 (n' - n0)).1 := by linarith
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hδne') (by omega)) this
    exact hYinj n hn n' hn' (Prod.ext hy1 hy2)
  have hMm0 : 0 ≤ Mm := by rw [hMm]; positivity
  have hMm1 : 1 ≤ Mm := by
    by_contra hc
    have hM0 : Mm = 0 := by omega
    have hconst : ∀ n ∈ S, Φ n = (0, 0) := by
      intro n hn
      have e := hsq n hn
      rw [hM0] at e
      simp only [Φ]
      generalize (2 * δ * Δ * (Ycoord c1 c2 i0 j0 (n - n0)).2 + ee) = X at e ⊢
      generalize (2 * δ * (g11 * (Ycoord c1 c2 i0 j0 (n - n0)).1 +
          g12 * (Ycoord c1 c2 i0 j0 (n - n0)).2) + h1) = U at e ⊢
      have hΔ0' : (0:ℤ) ≤ Δ := by omega
      have hΔ1' : (0:ℤ) ≤ Δ - 1 := by omega
      have hX2 : X^2 = 0 := by nlinarith [sq_nonneg X, mul_nonneg hΔ0' (sq_nonneg U)]
      have hU2 : U^2 = 0 := by nlinarith [sq_nonneg X, sq_nonneg U, mul_nonneg hΔ1' (sq_nonneg U)]
      rw [(pow_eq_zero_iff two_ne_zero).mp hX2, (pow_eq_zero_iff two_ne_zero).mp hU2, mul_zero]
    have : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      exact hΦinj hx hy (by rw [hconst x hx, hconst y hy])
    omega
  have hmaps : ∀ n ∈ S, Φ n ∈ sols (4 * Δ) (4 * Mm) := by
    intro n hn
    have e := hsq n hn
    have heq : (Φ n).1^2 + 4 * Δ * (Φ n).2^2 = 4 * Mm := by
      simp only [Φ]
      linear_combination 4 * e
    rw [sols, mem_filter]
    obtain ⟨b1, b2, b3, b4⟩ := sol_bound (by omega) heq
    exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨b1, b2⟩, mem_Icc.mpr ⟨b3, b4⟩⟩, heq⟩
  have hcardS : S.card ≤ (sols (4 * Δ) (4 * Mm)).card := by
    rw [← card_image_of_injOn hΦinj]
    apply card_le_card
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact hmaps n hn
  have hsols := sols_card (4 * Δ) (4 * Mm) (by omega) (by omega)
  -- size of `4 Mm`
  set Yb : ℝ := K1 * R with hYb
  have hYb0 : 0 ≤ Yb := mul_nonneg hK10 hR0
  have hg11r : (0:ℝ) ≤ g11 := by exact_mod_cast (by omega : (0:ℤ) ≤ g11)
  have hq1b : |(q1:ℝ)| ≤ Gr * Yb^2 := by
    rw [hq1, hGr]; exact qf_bound g11 g12 g22 A1 A2 Yb (by omega) hg22nn bA.1 bA.2
  have hq2b : |(q2:ℝ)| ≤ Gr * Yb^2 := by
    rw [hq2, hGr]; exact qf_bound g11 g12 g22 B1 B2 Yb (by omega) hg22nn bB.1 bB.2
  have hh1b : |(h1:ℝ)| ≤ 2 * Gr * Yb^3 := by
    rw [hh1]; push_cast
    calc |-(q1:ℝ) * B2 + q2 * A2| ≤ |-(q1:ℝ) * B2| + |(q2:ℝ) * A2| := abs_add_le _ _
      _ ≤ Gr * Yb^2 * Yb + Gr * Yb^2 * Yb := by
          apply add_le_add
          · exact abs_mul_le' (by rw [abs_neg]; exact hq1b) bB.2
          · exact abs_mul_le' hq2b bA.2
      _ = 2 * Gr * Yb^3 := by ring
  have hh2b : |(h2:ℝ)| ≤ 2 * Gr * Yb^3 := by
    rw [hh2]; push_cast
    calc |-(q2:ℝ) * A1 + q1 * B1| ≤ |-(q2:ℝ) * A1| + |(q1:ℝ) * B1| := abs_add_le _ _
      _ ≤ Gr * Yb^2 * Yb + Gr * Yb^2 * Yb := by
          apply add_le_add
          · exact abs_mul_le' (by rw [abs_neg]; exact hq2b) bA.1
          · exact abs_mul_le' hq1b bB.1
      _ = 2 * Gr * Yb^3 := by ring
  have heeb : |(ee:ℝ)| ≤ ((g11:ℝ) + |(g12:ℝ)|) * (2 * Gr * Yb^3) := by
    rw [hee]; push_cast
    calc |(g11:ℝ) * h2 - g12 * h1| ≤ |(g11:ℝ) * h2| + |(g12:ℝ) * h1| := abs_sub _ _
      _ ≤ g11 * (2 * Gr * Yb^3) + |(g12:ℝ)| * (2 * Gr * Yb^3) := by
          apply add_le_add
          · exact abs_mul_le' (by rw [abs_of_nonneg hg11r]) hh2b
          · exact abs_mul_le' le_rfl hh1b
      _ = ((g11:ℝ) + |(g12:ℝ)|) * (2 * Gr * Yb^3) := by ring
  have hMmb : ((4 * Mm : ℤ) : ℝ) ≤ K3 * R^6 := by
    have e1 : (h1:ℝ)^2 ≤ (2 * Gr * Yb^3)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh1b 2
    have e2 : (ee:ℝ)^2 ≤ (((g11:ℝ) + |(g12:ℝ)|) * (2 * Gr * Yb^3))^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) heeb 2
    have hΔ0 : (0:ℝ) ≤ Δ := by linarith
    rw [hMm, hK3]
    push_cast
    have : (4:ℝ) * ((Δ:ℝ) * (h1:ℝ)^2 + (ee:ℝ)^2) ≤
        4 * ((Δ:ℝ) * (2 * Gr * Yb^3)^2 + (((g11:ℝ) + |(g12:ℝ)|) * (2 * Gr * Yb^3))^2) := by
      have := mul_le_mul_of_nonneg_left e1 hΔ0
      linarith
    calc (4:ℝ) * ((Δ:ℝ) * (h1:ℝ)^2 + (ee:ℝ)^2) ≤
        4 * ((Δ:ℝ) * (2 * Gr * Yb^3)^2 + (((g11:ℝ) + |(g12:ℝ)|) * (2 * Gr * Yb^3))^2) := this
      _ = 16 * Gr ^ 2 * K1 ^ 6 * ((Δ:ℝ) + ((g11:ℝ) + |(g12:ℝ)|) ^ 2) * R ^ 6 := by
          rw [hYb]; ring
  -- the divisor bound
  have hN0 : (4 * Mm).toNat ≠ 0 := by omega
  have hNcast : (((4 * Mm).toNat : ℕ) : ℝ) = ((4 * Mm : ℤ) : ℝ) := by
    have : (((4 * Mm).toNat : ℕ) : ℤ) = 4 * Mm := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hd := hCη _ hN0
  rw [hNcast] at hd
  have hN1 : (1:ℝ) ≤ ((4 * Mm : ℤ) : ℝ) := by exact_mod_cast (by omega : (1:ℤ) ≤ 4 * Mm)
  have hpow : ((4 * Mm : ℤ) : ℝ) ^ η ≤ (K3 + 1) ^ η * R ^ (6 * η) := by
    calc ((4 * Mm : ℤ) : ℝ) ^ η ≤ ((K3 + 1) * R^6) ^ η := by
          apply Real.rpow_le_rpow (by linarith) _ hη0.le
          have : 0 ≤ R^6 := by positivity
          nlinarith
      _ = (K3 + 1) ^ η * R ^ (6 * η) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast R 6, ← Real.rpow_mul hR0]
          norm_num
  have hdiv : ((((4 * Mm).toNat).divisors.card : ℕ) : ℝ) ≤ Cη * ((K3 + 1) ^ η * R ^ (6 * η)) :=
    hd.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  have hsq2 : (((((4 * Mm).toNat).divisors.card : ℕ) : ℝ))^2 ≤
      Cη^2 * (K3 + 1) ^ (2 * η) * R ^ ε := by
    have h0 : (0:ℝ) ≤ ((((4 * Mm).toNat).divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (((((4 * Mm).toNat).divisors.card : ℕ) : ℝ))^2
        ≤ (Cη * ((K3 + 1) ^ η * R ^ (6 * η)))^2 := pow_le_pow_left₀ h0 hdiv 2
      _ = Cη^2 * ((K3 + 1) ^ η)^2 * (R ^ (6 * η))^2 := by ring
      _ = Cη^2 * (K3 + 1) ^ (2 * η) * R ^ (12 * η) := by
          rw [rpow_sq (by positivity), rpow_sq hR0, show 2 * (6 * η) = 12 * η by ring]
      _ ≤ Cη^2 * (K3 + 1) ^ (2 * η) * R ^ ε := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hR hη12
  have hS1 : (S.card : ℝ) ≤ ((sols (4 * Δ) (4 * Mm)).card : ℝ) := by exact_mod_cast hcardS
  have hS2 : ((sols (4 * Δ) (4 * Mm)).card : ℝ) ≤
      4 * (4 * (Δ:ℝ)) * (((((4 * Mm).toNat).divisors.card : ℕ) : ℝ))^2 := by
    have := hsols
    have h' : (((sols (4 * Δ) (4 * Mm)).card : ℤ) : ℝ) ≤
        ((4 * (4 * Δ) * ((((4 * Mm).toNat).divisors.card : ℕ) : ℤ)^2 : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    exact h'
  have hΔ0 : (0:ℝ) ≤ Δ := by linarith
  calc (S.card : ℝ) ≤ 4 * (4 * (Δ:ℝ)) * (((((4 * Mm).toNat).divisors.card : ℕ) : ℝ))^2 :=
        hS1.trans hS2
    _ ≤ 4 * (4 * (Δ:ℝ)) * (Cη^2 * (K3 + 1) ^ (2 * η) * R ^ ε) :=
        mul_le_mul_of_nonneg_left hsq2 (by positivity)
    _ = (16 * (Δ:ℝ) * Cη^2 * (K3 + 1) ^ (2 * η)) * R ^ ε := by ring
    _ ≤ (2 + 16 * (Δ:ℝ) * Cη^2 * (K3 + 1) ^ (2 * η)) * R ^ ε := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

/-! ### (D) slicing: induction on the dimension -/

/-- The uniform bound for lattice points of translates of `W` on spheres. -/
def Hk (d k : ℕ) : Prop :=
  ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ W ≤ k + 1 →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (a : EuclideanSpace ℝ (Fin d)) (R : ℝ), 1 ≤ R →
      ∀ S : Finset (Fin d → ℤ), (∀ n ∈ S, dist (OMA.S_mo_318747.latticePoint n) a = R) →
        (∀ n ∈ S, ∀ n' ∈ S,
          OMA.S_mo_318747.latticePoint n - OMA.S_mo_318747.latticePoint n' ∈ W) →
          (S.card : ℝ) ≤ C * R ^ ((k:ℝ) - 1 + ε)

theorem H1 (d : ℕ) : Hk d 1 := by
  intro W hW ε hε
  obtain ⟨C, hC, h⟩ := circle_bound W (by omega) ε hε
  refine ⟨C, hC, fun a R hR S hS hSW => ?_⟩
  have := h a R hR S hS hSW
  have e : ((1:ℕ):ℝ) - 1 + ε = ε := by push_cast; ring
  rw [e]
  exact this

theorem Hstep (d k : ℕ) (ih : Hk d k) : Hk d (k + 1) := by
  intro W hW ε hε
  by_cases hbot : W = ⊥
  · refine ⟨1, one_pos, fun a R hR S hS hSW => ?_⟩
    have hcard : S.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have h0 := hSW x hx y hy
      rw [hbot, Submodule.mem_bot, lp_sub] at h0
      funext i
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) h0
      simp only [lp_apply, PiLp.zero_apply, Pi.sub_apply] at h1
      have h2 : x i - y i = 0 := by exact_mod_cast h1
      omega
    have hexp : (0:ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 + ε := by
      push_cast
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have h1 : (1:ℝ) ≤ R ^ (((k + 1 : ℕ) : ℝ) - 1 + ε) := Real.one_le_rpow hR hexp
    calc (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      _ ≤ 1 * R ^ (((k + 1 : ℕ) : ℝ) - 1 + ε) := by linarith
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    push Not at h
    apply hw0
    ext j
    simp [h j]
  set Wi : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    W ⊓ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap with hWi
  have hlt : Wi < W := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hw' : w ∈ Wi := heq ▸ hwW
    rw [hWi, Submodule.mem_inf, LinearMap.mem_ker] at hw'
    exact hi (by simpa using hw'.2)
  have hrank : Module.finrank ℝ Wi ≤ k + 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  obtain ⟨C0, hC0, hC0b⟩ := ih Wi hrank ε hε
  refine ⟨3 * C0, by positivity, fun a R hR S hS hSW => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hslice : ∀ t ∈ S.image (fun n => n i),
      ((S.filter (fun n => n i = t)).card : ℝ) ≤ C0 * R ^ ((k:ℝ) - 1 + ε) := by
    intro t _
    apply hC0b a R hR
    · intro n hn
      exact hS n (mem_filter.mp hn).1
    · intro n hn n' hn'
      rw [mem_filter] at hn hn'
      rw [hWi, Submodule.mem_inf, LinearMap.mem_ker]
      refine ⟨hSW n hn.1 n' hn'.1, ?_⟩
      simp [lp_apply, hn.2, hn'.2]
  have himg : ((S.image (fun n => n i)).card : ℝ) ≤ 2 * R + 1 := by
    have hsub : S.image (fun n => n i) ⊆ Finset.Icc ⌈a i - R⌉ ⌊a i + R⌋ := by
      intro t ht
      obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
      have := coord_le n a R hR0 (hS n hn) i
      rw [abs_le] at this
      rw [mem_Icc]
      constructor
      · exact Int.ceil_le.mpr (by linarith)
      · exact Int.le_floor.mpr (by linarith)
    have h1 := card_le_card hsub
    rw [Int.card_Icc] at h1
    have hf := Int.floor_le (a i + R)
    have hc := Int.le_ceil (a i - R)
    have h2 : (((⌊a i + R⌋ + 1 - ⌈a i - R⌉).toNat : ℕ) : ℝ) ≤ 2 * R + 1 := by
      rcases le_or_gt 0 (⌊a i + R⌋ + 1 - ⌈a i - R⌉) with h | h
      · have e : (((⌊a i + R⌋ + 1 - ⌈a i - R⌉).toNat : ℕ) : ℝ) =
            ((⌊a i + R⌋ + 1 - ⌈a i - R⌉ : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h
        rw [e]
        push_cast
        linarith
      · rw [Int.toNat_of_nonpos h.le]
        simp only [Nat.cast_zero]
        linarith
    calc ((S.image (fun n => n i)).card : ℝ)
        ≤ (((⌊a i + R⌋ + 1 - ⌈a i - R⌉).toNat : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * R + 1 := h2
  have hpos : 0 ≤ C0 * R ^ ((k:ℝ) - 1 + ε) := by positivity
  rw [Finset.card_eq_sum_card_image (fun n => n i) S]
  push_cast
  calc ∑ t ∈ S.image (fun n => n i), ((S.filter (fun n => n i = t)).card : ℝ)
      ≤ ∑ t ∈ S.image (fun n => n i), C0 * R ^ ((k:ℝ) - 1 + ε) := sum_le_sum hslice
    _ = ((S.image (fun n => n i)).card : ℝ) * (C0 * R ^ ((k:ℝ) - 1 + ε)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * R + 1) * (C0 * R ^ ((k:ℝ) - 1 + ε)) := mul_le_mul_of_nonneg_right himg hpos
    _ ≤ (3 * R) * (C0 * R ^ ((k:ℝ) - 1 + ε)) := mul_le_mul_of_nonneg_right (by linarith) hpos
    _ = 3 * C0 * R ^ ((k:ℝ) + 1 - 1 + ε) := by
        rw [show ((k:ℝ) + 1 - 1 + ε) = ((k:ℝ) - 1 + ε) + 1 by ring,
          Real.rpow_add_one (by positivity)]
        ring

theorem Hall (d k : ℕ) (hk : 1 ≤ k) : Hk d k := by
  induction k, hk using Nat.le_induction with
  | base => exact H1 d
  | succ k _ ih => exact Hstep d k ih

end OMA.P_mo_318747

theorem OMA.solution : type_of% @OMA.S_mo_318747.main := by
  intro k d hk hkd V a ha hdim ε hε
  obtain ⟨C, hC, hb⟩ := OMA.P_mo_318747.Hall d k hk V.direction (by omega) ε hε
  refine ⟨C, fun R hR => ?_⟩
  unfold OMA.S_mo_318747.latticeCount
  have hfin : {n : Fin d → ℤ | OMA.S_mo_318747.latticePoint n ∈ V ∧
      OMA.S_mo_318747.latticePoint n ∈ Metric.sphere a R}.Finite := by
    apply Set.Finite.subset (Set.finite_Icc (fun i => ⌈a i - R⌉) (fun i => ⌊a i + R⌋))
    intro n hn
    obtain ⟨-, hs⟩ := hn
    rw [Metric.mem_sphere] at hs
    rw [Set.mem_Icc]
    constructor
    · refine Pi.le_def.mpr (fun i => ?_)
      have := OMA.P_mo_318747.coord_le n a R (by linarith) hs i
      rw [abs_le] at this
      exact Int.ceil_le.mpr (by linarith)
    · refine Pi.le_def.mpr (fun i => ?_)
      have := OMA.P_mo_318747.coord_le n a R (by linarith) hs i
      rw [abs_le] at this
      exact Int.le_floor.mpr (by linarith)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  apply hb a R hR hfin.toFinset
  · intro n hn
    rw [Set.Finite.mem_toFinset] at hn
    exact Metric.mem_sphere.mp hn.2
  · intro n hn n' hn'
    rw [Set.Finite.mem_toFinset] at hn hn'
    have := AffineSubspace.vsub_mem_direction hn.1 hn'.1
    rwa [vsub_eq_sub] at this
