import OMAStatements.S_mo_280169
import Mathlib

namespace OMA_H_S
open Real Complex OMA.S_mo_280169

lemma inv (m : ℕ) [NeZero (2 * m)] (c : ℤ → ℤ → ℂ)
    (h : ∀ (lam n r : ℤ), c (n + (m : ℤ) * lam ^ 2 + r * lam) (r + 2 * (m : ℤ) * lam) = c n r)
    (n₁ r₁ n₂ r₂ : ℤ) (hd : 4 * (m : ℤ) * n₁ - r₁ ^ 2 = 4 * (m : ℤ) * n₂ - r₂ ^ 2)
    (hr : (r₁ : ZMod (2 * m)) = (r₂ : ZMod (2 * m))) : c n₁ r₁ = c n₂ r₂ := by
  have hm : (m:ℤ) ≠ 0 := by
    have := NeZero.ne (2*m); omega
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hr
  obtain ⟨l, hl⟩ := hr
  push_cast at hl
  have h2 : r₂ = r₁ + 2 * (m:ℤ) * l := by linarith
  have h3 : n₂ = n₁ + (m:ℤ) * l^2 + r₁ * l := by
    have : 4 * (m:ℤ) * n₂ = 4 * (m:ℤ) * (n₁ + (m:ℤ) * l^2 + r₁ * l) := by
      subst h2; linear_combination -hd
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hm) this
  rw [h2, h3, h]

lemma sym (m : ℕ) [NeZero (2 * m)] (c : ℤ → ℤ → ℂ)
    (h : ∀ (lam n r : ℤ), c (n + (m : ℤ) * lam ^ 2 + r * lam) (r + 2 * (m : ℤ) * lam) = c n r)
    (w : ℕ) (hw : ∀ n r : ℤ, c n (-r) = (-1 : ℂ) ^ w * c n r) (μ : ZMod (2 * m)) (D : ℤ) :
    discCoeff c m (-μ) D = (-1 : ℂ) ^ w * discCoeff c m μ D := by
  have hm : (m:ℤ) ≠ 0 := by
    have := NeZero.ne (2*m); omega
  have hcast : (((-μ).val : ℤ) : ZMod (2*m)) = ((-(μ.val:ℤ) : ℤ) : ZMod (2*m)) := by
    push_cast; simp [ZMod.natCast_val, ZMod.cast_id]
  have hdv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcast
  obtain ⟨l, hl⟩ := hdv
  push_cast at hl
  set a : ℤ := ((-μ).val : ℤ) with ha
  set b : ℤ := (μ.val : ℤ) with hb
  have hsq : a^2 = b^2 + 4*(m:ℤ) * (b*l + (m:ℤ)*l^2) := by
    have : a = -b - 2*(m:ℤ)*l := by linarith
    rw [this]; ring
  have hmod : (D + a^2) % (4*(m:ℤ)) = (D + b^2) % (4*(m:ℤ)) := by
    rw [hsq, ← add_assoc, Int.add_mul_emod_self_left]
  unfold discCoeff
  rw [← ha, ← hb, hmod]
  split_ifs with h0
  · rw [← hw]
    have h1 := Int.mul_ediv_add_emod (D + b^2) (4*(m:ℤ))
    have h2 := Int.mul_ediv_add_emod (D + a^2) (4*(m:ℤ))
    rw [h0, add_zero] at h1
    rw [hmod, h0, add_zero] at h2
    apply inv m c h
    · rw [neg_sq]; linear_combination h2 - h1
    · exact hcast
  · simp

lemma theta (m : ℕ) [NeZero (2 * m)] (c : ℤ → ℤ → ℂ)
    (h : ∀ (lam n r : ℤ), c (n + (m : ℤ) * lam ^ 2 + r * lam) (r + 2 * (m : ℤ) * lam) = c n r)
    (hol : ∀ n r : ℤ, 4 * (m : ℤ) * n - r ^ 2 < 0 → c n r = 0) (τ z : ℂ)
    (hs : Summable (fun x : ℕ × ℤ ↦
            ‖c (x.1 : ℤ) x.2 * Complex.exp (2 * π * I * (x.1 : ℂ) * τ) *
              Complex.exp (2 * π * I * (x.2 : ℂ) * z)‖)) :
    (∑' x : ℕ × ℤ,
            c (x.1 : ℤ) x.2 * Complex.exp (2 * π * I * (x.1 : ℂ) * τ) *
              Complex.exp (2 * π * I * (x.2 : ℂ) * z)) =
          ∑ μ : ZMod (2 * m), hComp c m μ τ * thetaComp m μ τ z := by
  have hm0 : m ≠ 0 := by
    have := NeZero.ne (2*m); omega
  have hm : (m:ℤ) ≠ 0 := by exact_mod_cast hm0
  have hmpos : (0:ℤ) < m := by omega
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm0
  set F : ℕ × ℤ → ℂ := fun x => c (x.1 : ℤ) x.2 * Complex.exp (2 * π * I * (x.1 : ℂ) * τ) *
              Complex.exp (2 * π * I * (x.2 : ℂ) * z) with hF
  have hsF : Summable F := Summable.of_norm hs
  let f : ZMod (2*m) → ℕ → ℂ := fun μ D => discCoeff c m μ (D : ℤ) *
    Complex.exp (2 * π * I * ((D : ℂ) / (4 * (m : ℂ)) * τ))
  let g : ZMod (2*m) → ℤ → ℂ := fun μ t => Complex.exp (2 * π * I *
      ((((μ.val : ℤ) + 2 * (m : ℤ) * t : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ)) * τ +
        (((μ.val : ℤ) + 2 * (m : ℤ) * t : ℤ) : ℂ) * z))
  let r : ZMod (2*m) → ℤ → ℤ := fun μ t => (μ.val : ℤ) + 2 * (m : ℤ) * t
  let N : ZMod (2*m) × ℕ × ℤ → ℤ := fun p => ((p.2.1:ℤ) + (r p.1 p.2.2)^2) / (4*(m:ℤ))
  let P : ZMod (2*m) × ℕ × ℤ → Prop := fun p => ((p.2.1:ℤ) + (p.1.val:ℤ)^2) % (4*(m:ℤ)) = 0
  have hN : ∀ p, P p → 4*(m:ℤ) * N p = (p.2.1:ℤ) + (r p.1 p.2.2)^2 := by
    intro p hp
    apply Int.mul_ediv_cancel'
    have h1 : (4*(m:ℤ)) ∣ (p.2.1:ℤ) + (p.1.val:ℤ)^2 := Int.dvd_of_emod_eq_zero hp
    have h2 : (p.2.1:ℤ) + (r p.1 p.2.2)^2 = ((p.2.1:ℤ) + (p.1.val:ℤ)^2) +
        4*(m:ℤ) * ((p.1.val:ℤ) * p.2.2 + (m:ℤ) * p.2.2^2) := by
      simp only [r]; ring
    rw [h2]; exact dvd_add h1 (dvd_mul_right _ _)
  have hNnn : ∀ p, P p → 0 ≤ N p := by
    intro p hp
    have := hN p hp
    have h0 : 0 ≤ 4*(m:ℤ) * N p := by rw [this]; positivity
    exact nonneg_of_mul_nonneg_right h0 (by omega)
  have hrc : ∀ μ t, ((r μ t : ℤ) : ZMod (2*m)) = μ := by
    intro μ t
    have : ((2:ZMod (2*m)) * (m:ZMod (2*m))) = 0 := by
      exact_mod_cast ZMod.natCast_self (2*m)
    simp [r, this, ZMod.natCast_val, ZMod.cast_id]
  have hterm : ∀ p, P p → f p.1 p.2.1 * g p.1 p.2.2 = F ((N p).toNat, r p.1 p.2.2) := by
    intro p hp
    have hn : (((N p).toNat : ℕ) : ℤ) = N p := Int.toNat_of_nonneg (hNnn p hp)
    have hnc : (((N p).toNat : ℕ) : ℂ) = (N p : ℂ) := by exact_mod_cast hn
    have hcoef : discCoeff c m p.1 (p.2.1:ℤ) = c (N p) (r p.1 p.2.2) := by
      unfold discCoeff
      rw [if_pos hp]
      apply inv m c h
      · have h1 : 4*(m:ℤ) * (((p.2.1:ℤ) + (p.1.val:ℤ)^2) / (4*(m:ℤ))) = (p.2.1:ℤ) + (p.1.val:ℤ)^2 :=
          Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp)
        rw [h1, hN p hp]; ring
      · rw [hrc]; simp [ZMod.natCast_val, ZMod.cast_id]
    have hD : ((p.2.1 : ℕ) : ℂ) = 4*(m:ℂ) * (N p : ℂ) - (r p.1 p.2.2 : ℂ)^2 := by
      have := hN p hp
      have h2 : ((4*(m:ℤ) * N p : ℤ) : ℂ) = (((p.2.1:ℤ) + (r p.1 p.2.2)^2 : ℤ) : ℂ) := by rw [this]
      push_cast at h2
      linear_combination -h2
    simp only [f, g, F, hn, hcoef, hnc]
    simp only [mul_assoc, ← Complex.exp_add]
    congr 2
    rw [hD]
    simp only [r]
    push_cast
    field_simp
    ring
  have hzero : ∀ p, ¬ P p → f p.1 p.2.1 * g p.1 p.2.2 = 0 := by
    intro p hp
    have : discCoeff c m p.1 (p.2.1:ℤ) = 0 := by
      unfold discCoeff; exact if_neg hp
    simp [f, this]
  let G : ZMod (2*m) × ℕ × ℤ → ℂ := fun p => f p.1 p.2.1 * g p.1 p.2.2
  let e : Function.support G → ℕ × ℤ := fun p => ((N p.1).toNat, r p.1.1 p.1.2.2)
  have hP : ∀ p : Function.support G, P p.1 := by
    intro p
    by_contra hc
    exact p.2 (hzero _ hc)
  have einj : Function.Injective e := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hPa := hP ⟨a, ha⟩
    have hPb := hP ⟨b, hb⟩
    simp only [e, Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    have hNab : N a = N b := by
      have := hNnn a hPa; have := hNnn b hPb; omega
    have hμ : a.1 = b.1 := by
      rw [← hrc a.1 a.2.2, ← hrc b.1 b.2.2, h2]
    have hD : a.2.1 = b.2.1 := by
      have x := hN a hPa
      have y := hN b hPb
      rw [hNab, h2] at x
      omega
    have ht : a.2.2 = b.2.2 := by
      simp only [r, hμ] at h2
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hm) (add_left_cancel h2)
    exact Subtype.ext (Prod.ext hμ (Prod.ext hD ht))
  have hGF : ∀ p : Function.support G, G p.1 = F (e p) := fun p => hterm _ (hP p)
  have hrange : Function.support F ⊆ Set.range e := by
    rintro ⟨n, s⟩ hx
    have hc : c n s ≠ 0 := by
      intro h0; apply hx; simp [F, h0]
    have hD0 : 0 ≤ 4*(m:ℤ)*n - s^2 := by
      by_contra hcon
      exact hc (hol _ _ (by omega))
    set μ : ZMod (2*m) := (s : ZMod (2*m)) with hμ
    have : ((μ.val : ℤ) : ZMod (2*m)) = (s : ZMod (2*m)) := by
      simp [hμ, ZMod.natCast_val]
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
    push_cast at ht
    have hrs : r μ t = s := by simp only [r]; linarith
    set D : ℕ := (4*(m:ℤ)*n - s^2).toNat with hDdef
    have hD : (D:ℤ) = 4*(m:ℤ)*n - s^2 := Int.toNat_of_nonneg hD0
    have hPp : P (μ, D, t) := by
      show ((D:ℤ) + (μ.val:ℤ)^2) % (4*(m:ℤ)) = 0
      apply Int.emod_eq_zero_of_dvd
      refine ⟨n - ((μ.val:ℤ) * t + (m:ℤ)*t^2), ?_⟩
      rw [hD, ← hrs]; simp only [r]; ring
    have hNp : N (μ, D, t) = n := by
      have x := hN _ hPp
      simp only at x
      rw [hrs, hD] at x
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℤ) ≠ 0) hm) (by linear_combination x)
    have hmem : (μ, D, t) ∈ Function.support G := by
      show G (μ, D, t) ≠ 0
      have := hterm _ hPp
      simp only [G]
      rw [this, hNp]
      simp only [Int.toNat_natCast, hrs]
      exact hx
    refine ⟨⟨_, hmem⟩, ?_⟩
    simp only [e, hNp, hrs, Int.toNat_natCast]
  have hsG : Summable G := by
    have h2 : Summable (G ∘ (Subtype.val : Function.support G → _)) :=
      (hsF.comp_injective einj).congr (fun p => (hGF p).symm)
    have h3 := summable_subtype_iff_indicator.1 h2
    rwa [Set.indicator_support] at h3
  have htsum : ∑' p, G p = ∑' x, F x := by
    rw [← tsum_subtype_support G, tsum_congr hGF]
    exact einj.tsum_eq hrange
  rw [show (∑' x : ℕ × ℤ, F x) = ∑' p, G p from htsum.symm, hsG.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have h1 : Summable (fun q : ℕ × ℤ => G (μ, q)) := hsG.comp_injective (Prod.mk_right_injective μ)
  rw [h1.tsum_prod]
  show ∑' D, ∑' t, f μ D * g μ t = (∑' D, f μ D) * ∑' t, g μ t
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]

lemma prod (c : ℕ → ℤ → ℤ) (A K : ℕ)
      (hA : ∀ n k, |c n k| ≤ (A : ℤ) * ((n : ℤ) + 1))
      (hK : ∀ n k, c n k ≠ 0 → |k| ≤ (K : ℤ) * ((n : ℤ) + 1))
      (p q y : ℂ) (hy : ‖y‖ = 1) (hq : ‖q‖ < (1 : ℝ) / 4)
      (hp : ‖p‖ < (1 : ℝ) / (8 * ((A : ℝ) + 1))) :
        Multipliable fun x : ℕ × ℕ × ℤ ↦
          (1 - p ^ (x.1 + 1) * q ^ x.2.1 * y ^ x.2.2) ^
            (-(c ((x.1 + 1) * x.2.1) x.2.2)) := by
  set M : ℕ × ℕ → ℕ := fun x => K * ((x.1+1) * (x.2+1)) with hM
  set h : ℕ × ℕ → ℝ := fun x => 2 * (1/4)^x.1 * (1/2)^x.2 with hh
  set g : (ℕ × ℕ) × ℤ → ℝ := fun x => if x.2 ∈ Finset.Icc (-(M x.1 : ℤ)) (M x.1) then h x.1 else 0 with hg
  have g0 : ∀ x, 0 ≤ g x := by
    intro x; simp only [g, h]; split_ifs <;> positivity
  have gs : Summable g := by
    rw [summable_prod_of_nonneg g0]
    have hk : ∀ x, ∀ k ∉ Finset.Icc (-(M x : ℤ)) (M x), g (x, k) = 0 := fun x k hk => if_neg hk
    refine ⟨fun x => summable_of_ne_finset_zero (hk x), ?_⟩
    have e : ∀ x, ∑' k, g (x, k) = (2 * (M x : ℝ) + 1) * h x := by
      intro x
      rw [tsum_eq_sum (hk x), Finset.sum_congr rfl (g := fun _ => h x) (fun k hk => if_pos hk),
        Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have : ((M x : ℤ) + 1 - -(M x : ℤ)).toNat = 2 * M x + 1 := by omega
      rw [this]; push_cast; ring
    simp only [e]
    have s1 : ∀ r : ℝ, ‖r‖ < 1 → Summable (fun n : ℕ => ((n:ℝ)+1) * r^n) := by
      intro r hr
      have a := summable_pow_mul_geometric_of_norm_lt_one 1 hr
      have b := summable_geometric_of_norm_lt_one hr
      exact (a.add b).congr (fun n => by simp; ring)
    have s2 := (s1 (1/4) (by norm_num)).mul_of_nonneg (s1 (1/2) (by norm_num))
      (fun n => by positivity) (fun n => by positivity)
    refine Summable.of_nonneg_of_le (fun x => by simp only [h]; positivity) (fun x => ?_)
      (s2.mul_left (2 * (2 * (K:ℝ) + 1)))
    have h1 : (2 * (M x : ℝ) + 1) ≤ (2 * (K:ℝ) + 1) * (((x.1:ℝ)+1) * ((x.2:ℝ)+1)) := by
      simp only [M]; push_cast
      have : (1:ℝ) ≤ ((x.1:ℝ)+1) * ((x.2:ℝ)+1) := by
        have a : (0:ℝ) ≤ x.1 := Nat.cast_nonneg _
        have b : (0:ℝ) ≤ x.2 := Nat.cast_nonneg _
        nlinarith [mul_nonneg a b]
      nlinarith
    refine (mul_le_mul_of_nonneg_right h1 (by simp only [h]; positivity)).trans (le_of_eq ?_)
    simp only [h]; ring
  have gs' := (Equiv.prodAssoc ℕ ℕ ℤ).symm.summable_iff.2 gs
  have key : ∀ x : ℕ × ℕ × ℤ, ‖(1 - p ^ (x.1 + 1) * q ^ x.2.1 * y ^ x.2.2) ^
            (-(c ((x.1 + 1) * x.2.1) x.2.2)) - 1‖ ≤ g ((x.1, x.2.1), x.2.2) := by
    rintro ⟨a, b, k⟩
    dsimp only
    by_cases hc : c ((a+1)*b) k = 0
    · rw [hc]; simp; exact g0 _
    have hab : (a+1)*b+1 ≤ (a+1)*(b+1) := by
      rw [Nat.mul_add (a+1) b 1]; omega
    have habz : (((a+1)*b : ℕ) : ℤ) + 1 ≤ (((a+1)*(b+1) : ℕ) : ℤ) := by exact_mod_cast hab
    have hmem : k ∈ Finset.Icc (-(M (a,b) : ℤ)) (M (a,b)) := by
      rw [Finset.mem_Icc, ← abs_le]
      refine (hK _ _ hc).trans ?_
      have : (M (a,b) : ℤ) = (K:ℤ) * (((a+1)*(b+1) : ℕ) : ℤ) := by simp [M]
      rw [this]
      exact mul_le_mul_of_nonneg_left habz (Int.natCast_nonneg _)
    simp only [g, if_pos hmem, h]
    set u := p ^ (a + 1) * q ^ b * y ^ k with hu
    have hun : ‖u‖ = ‖p‖^(a+1) * ‖q‖^b := by
      simp [u, norm_zpow, hy]
    have hP : ‖p‖ * (8 * ((A:ℝ)+1)) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hp
    have hp0 := norm_nonneg p
    have hA0 : (0:ℝ) ≤ A := Nat.cast_nonneg _
    have hp8 : ‖p‖ ≤ 1/8 := by nlinarith [mul_nonneg hp0 hA0]
    have hAp : (A:ℝ) * ‖p‖ ≤ 1/8 := by nlinarith
    have bern : ∀ n : ℕ, (n:ℝ)+1 ≤ 2^n := by
      intro n
      have : n + 1 ≤ 2^n := Nat.lt_two_pow_self
      exact_mod_cast this
    have ha : ((a:ℝ)+1) * ‖p‖^a ≤ (1/4)^a := by
      refine (mul_le_mul (bern a) (pow_le_pow_left₀ hp0 hp8 a) (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [← mul_pow]; norm_num
    have hb : ((b:ℝ)+1) * ‖q‖^b ≤ (1/2)^b := by
      refine (mul_le_mul (bern b) (pow_le_pow_left₀ (norm_nonneg q) hq.le b) (by positivity) (by positivity)).trans (le_of_eq ?_)
      rw [← mul_pow]; norm_num
    have hu2 : ‖u‖ ≤ 1/2 := by
      rw [hun]
      have h1 : ‖p‖^(a+1) ≤ 1/8 := (pow_le_of_le_one hp0 (by linarith) (Nat.succ_ne_zero a)).trans hp8
      have h2 : ‖q‖^b ≤ 1 := pow_le_one₀ (norm_nonneg q) (by linarith)
      nlinarith [pow_nonneg hp0 (a+1), pow_nonneg (norm_nonneg q) b]
    have h1u : 1 - u ≠ 0 := by
      intro h0
      have : u = 1 := by linear_combination -h0
      rw [this] at hu2; norm_num at hu2
    have hlog : ‖Complex.log (1 - u)‖ ≤ 3/2 * ‖u‖ := by
      have := Complex.norm_log_one_add_half_le_self (z := -u) (by rwa [norm_neg])
      rwa [norm_neg, ← sub_eq_add_neg] at this
    set e := c ((a+1)*b) k with he
    set w : ℂ := ((-e : ℤ) : ℂ) * Complex.log (1 - u) with hw
    have hpow : (1 - u) ^ (-e) = Complex.exp w := by
      rw [hw, Complex.exp_int_mul, Complex.exp_log h1u]
    have hen : ‖((-e : ℤ) : ℂ)‖ ≤ (A:ℝ) * (((a:ℝ)+1) * ((b:ℝ)+1)) := by
      rw [Complex.norm_intCast]
      have : |(-e)| ≤ (A:ℤ) * (((a+1)*(b+1) : ℕ) : ℤ) := by
        rw [abs_neg]
        exact (hA _ _).trans (mul_le_mul_of_nonneg_left habz (Int.natCast_nonneg _))
      exact_mod_cast this
    have hwn : ‖w‖ ≤ 3/2 * ((A:ℝ) * ‖p‖) * ((1/4)^a * (1/2)^b) := by
      rw [hw, norm_mul]
      refine (mul_le_mul hen hlog (norm_nonneg _) (by positivity)).trans ?_
      rw [hun]
      have := mul_le_mul ha hb (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg q) b)) (by positivity)
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 3/2 * ((A:ℝ) * ‖p‖) by positivity)
      refine le_trans (le_of_eq ?_) this
      rw [pow_succ]; ring
    have hX : (0:ℝ) ≤ (1/4)^a * (1/2)^b := by positivity
    have hX1 : (1/4:ℝ)^a * (1/2)^b ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have hw2 : ‖w‖ ≤ (1/4)^a * (1/2)^b := by
      refine hwn.trans ?_
      exact mul_le_of_le_one_left hX (by linarith)
    rw [hpow]
    refine (Complex.norm_exp_sub_one_le (hw2.trans hX1)).trans ?_
    linarith
  have := multipliable_one_add_of_summable (f := fun x : ℕ × ℕ × ℤ => (1 - p ^ (x.1 + 1) * q ^ x.2.1 * y ^ x.2.2) ^
            (-(c ((x.1 + 1) * x.2.1) x.2.2)) - 1)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) key gs')
  simpa using this

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_280169.main := by
  refine ⟨fun m _ c h => ⟨OMA_H_S.inv m c h, fun hol τ z _ hs => OMA_H_S.theta m c h hol τ z hs,
    fun w hw μ D => OMA_H_S.sym m c h w hw μ D⟩, ?_, OMA_H_S.prod⟩
  intro c h w hw hs n r
  have h1 := h (-r) n r
  have e1 : n + (-r) ^ 2 + r * (-r) = n := by ring
  have e2 : r + 2 * (-r) = -r := by ring
  rw [e1, e2, hs, hw.neg_one_pow] at h1
  linear_combination (-1/2 : ℂ) * h1
