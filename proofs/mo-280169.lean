import OMAStatements.S_mo_280169
import Mathlib

section
open Real Complex OMA.S_mo_280169

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_280169.main := by
  refine ⟨fun m _ c h => ?_, fun c h w hw hs n r => ?_, fun c A K hA hK p q y hy hq hp => ?_⟩
  · have hm0 := NeZero.ne (2 * m)
    refine ⟨fun n₁ r₁ n₂ r₂ hd hr => ?_, fun hol τ z _ hs => ?_, fun w hw μ D => ?_⟩
    · obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hr
      push_cast at hl
      obtain rfl : r₂ = r₁ + 2 * m * l := by linarith
      rw [← h l n₁ r₁]
      congr 1
      exact mul_left_cancel₀ (by omega : (4 * m : ℤ) ≠ 0) (by linear_combination hd)
    · have hmc : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      set F : ℕ × ℤ → ℂ := fun x => c (x.1 : ℤ) x.2 * Complex.exp (2 * π * I * (x.1 : ℂ) * τ) *
        Complex.exp (2 * π * I * (x.2 : ℂ) * z)
      let f : ZMod (2*m) → ℕ → ℂ := fun μ D => discCoeff c m μ (D : ℤ) *
        Complex.exp (2 * π * I * ((D : ℂ) / (4 * (m : ℂ)) * τ))
      let g : ZMod (2*m) → ℤ → ℂ := fun μ t => Complex.exp (2 * π * I *
        ((((μ.val : ℤ) + 2 * (m : ℤ) * t : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ)) * τ +
          (((μ.val : ℤ) + 2 * (m : ℤ) * t : ℤ) : ℂ) * z))
      let r : ZMod (2*m) → ℤ → ℤ := fun μ t => (μ.val : ℤ) + 2 * (m : ℤ) * t
      let N : ZMod (2*m) × ℕ × ℤ → ℤ := fun p =>
        ((p.2.1:ℤ) + (p.1.val:ℤ)^2) / (4*(m:ℤ)) + (m:ℤ) * p.2.2^2 + (p.1.val:ℤ) * p.2.2
      let P : ZMod (2*m) × ℕ × ℤ → Prop := fun p => ((p.2.1:ℤ) + (p.1.val:ℤ)^2) % (4*(m:ℤ)) = 0
      have hN : ∀ p, P p → 4*(m:ℤ) * N p = (p.2.1:ℤ) + (r p.1 p.2.2)^2 := fun p hp => by
        have := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp)
        simp only [N, r]
        linear_combination this
      have hNnn : ∀ p, P p → 0 ≤ N p := fun p hp =>
        nonneg_of_mul_nonneg_right (by rw [hN p hp]; positivity) (by omega : (0:ℤ) < 4 * m)
      have hrc : ∀ μ t, ((r μ t : ℤ) : ZMod (2*m)) = μ := fun μ t => by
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
          exact (h p.2.2 _ _).symm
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
      let G : ZMod (2*m) × ℕ × ℤ → ℂ := fun p => f p.1 p.2.1 * g p.1 p.2.2
      let e : Function.support G → ℕ × ℤ := fun p => ((N p.1).toNat, r p.1.1 p.1.2.2)
      have hP : ∀ p : Function.support G, P p.1 := fun p => by
        by_contra hc
        exact p.2 (by simp [G, f, show discCoeff c m p.1.1 p.1.2.1 = 0 by unfold discCoeff; exact if_neg hc])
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
          exact mul_left_cancel₀ (by omega : (2 * m : ℤ) ≠ 0) (add_left_cancel h2)
        exact Subtype.ext (Prod.ext hμ (Prod.ext hD ht))
      have hrange : Function.support F ⊆ Set.range e := by
        rintro ⟨n, s⟩ hx
        obtain ⟨μ, t, rfl⟩ : ∃ μ t, r μ t = s :=
          ⟨s, s / (2*m), by simp only [r, ZMod.val_intCast]; push_cast; exact Int.emod_add_mul_ediv _ _⟩
        obtain ⟨D, hD⟩ : ∃ D : ℕ, (D:ℤ) = 4*m*n - r μ t ^ 2 :=
          ⟨_, Int.toNat_of_nonneg (not_lt.1 (mt (hol _ _) fun h0 => hx (by simp [F, h0])))⟩
        have hw : (D:ℤ) + μ.val^2 = 4*m*(n - (μ.val*t + m*t^2)) := by rw [hD]; simp only [r]; ring
        have hNp : N (μ, D, t) = n := by
          simp only [N]; rw [hw, Int.mul_ediv_cancel_left _ (by omega)]; ring
        refine ⟨⟨(μ, D, t), (hterm (μ, D, t) (Int.emod_eq_zero_of_dvd ⟨_, hw⟩)).trans_ne ?_⟩, ?_⟩
        · simpa [hNp] using hx
        · simp only [e, hNp, Int.toNat_natCast]
      have hsF : Summable F := hs.of_norm
      have hG := (hasSum_iff_hasSum_of_ne_zero_bij e einj hrange fun p => (hterm _ (hP p)).symm).1 hsF.hasSum
      rw [← hG.tsum_eq, hG.summable.tsum_prod, tsum_fintype]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [(hG.summable.prod_factor μ).tsum_prod]
      show ∑' D, ∑' t, f μ D * g μ t = (∑' D, f μ D) * ∑' t, g μ t
      simp_rw [tsum_mul_left]
      rw [tsum_mul_right]
    · obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
        (by push_cast; simp [ZMod.natCast_val, ZMod.cast_id] :
          (((-μ).val : ℤ) : ZMod (2*m)) = ((-(μ.val:ℤ) : ℤ) : ZMod (2*m)))
      push_cast at hl
      have hsq : D + ((-μ).val : ℤ)^2 = D + (μ.val:ℤ)^2 + 4*m*(μ.val*l + m*l^2) := by
        rw [show ((-μ).val : ℤ) = -μ.val - 2*m*l by linarith]; ring
      unfold discCoeff
      rw [hsq, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega)]
      split_ifs
      · rw [← hw]
        convert h (-l) _ _ using 2 <;> first | linear_combination hl | linear_combination -hl | ring
      · simp
  · have := h (-r) n r
    ring_nf at this
    rw [hs, hw.neg_one_pow] at this
    linear_combination (-1/2 : ℂ) * this
  · set M : ℕ × ℕ → ℕ := fun x => K * ((x.1+1) * (x.2+1))
    set h : ℕ × ℕ → ℝ := fun x => 2 * (1/4)^x.1 * (1/2)^x.2
    set g : (ℕ × ℕ) × ℤ → ℝ := fun x => if x.2 ∈ Finset.Icc (-(M x.1 : ℤ)) (M x.1) then h x.1 else 0
    have g0 : ∀ x, 0 ≤ g x := fun x => by simp only [g, h]; split_ifs <;> positivity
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
      have s1 : ∀ r : ℝ, ‖r‖ < 1 → Summable (fun n : ℕ => ((n:ℝ)+1) * r^n) := fun r hr =>
        ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
          (summable_geometric_of_norm_lt_one hr)).congr fun n => by simp; ring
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
    have key : ∀ x : ℕ × ℕ × ℤ, ‖(1 - p ^ (x.1 + 1) * q ^ x.2.1 * y ^ x.2.2) ^
        (-(c ((x.1 + 1) * x.2.1) x.2.2)) - 1‖ ≤ g ((x.1, x.2.1), x.2.2) := by
      rintro ⟨a, b, k⟩
      dsimp only
      by_cases hc : c ((a+1)*b) k = 0
      · simp [hc, g0]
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
      set u := p ^ (a + 1) * q ^ b * y ^ k
      have hun : ‖u‖ = ‖p‖^(a+1) * ‖q‖^b := by
        simp [u, norm_zpow, hy]
      have hP : ‖p‖ * (8 * ((A:ℝ)+1)) < 1 := by
        rwa [lt_div_iff₀ (by positivity)] at hp
      have hp0 := norm_nonneg p
      have hA0 : (0:ℝ) ≤ A := Nat.cast_nonneg _
      have hp8 : ‖p‖ ≤ 1/8 := by nlinarith [mul_nonneg hp0 hA0]
      have hAp : (A:ℝ) * ‖p‖ ≤ 1/8 := by nlinarith
      have bern : ∀ n : ℕ, (n:ℝ)+1 ≤ 2^n := fun n => by
        exact_mod_cast (Nat.lt_two_pow_self : n + 1 ≤ 2^n)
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
      set e := c ((a+1)*b) k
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
      have hX1 : (1/4:ℝ)^a * (1/2)^b ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
      have hw2 : ‖w‖ ≤ (1/4)^a * (1/2)^b := hwn.trans (mul_le_of_le_one_left (by positivity) (by linarith))
      rw [hpow]
      refine (Complex.norm_exp_sub_one_le (hw2.trans hX1)).trans ?_
      linarith
    have := multipliable_one_add_of_summable (R := ℂ)
      (((Equiv.prodAssoc ℕ ℕ ℤ).symm.summable_iff.2 gs).of_nonneg_of_le (fun _ => norm_nonneg _) key)
    simpa using this
end
