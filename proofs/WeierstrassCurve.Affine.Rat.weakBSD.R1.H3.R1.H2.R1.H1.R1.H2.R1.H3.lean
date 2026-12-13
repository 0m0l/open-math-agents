import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1

-- Problem: step H3 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R1
-- Credit: @yyymess (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Additive twists from multiplicative twists. Call f good if its completed L-series converges for Re s > 3/2 and has an
entire continuation bounded on the strip. Good sequences are closed under linear combinations and under n -> p n.
1. rec_mul: a(p m) = a(p) a(m) - c a(m/p) for all m, from multiplicativity and the recurrence at p.
2. base: a phi is good for phi periodic mod Q and supported on units (orthogonality of Dirichlet characters).
3. step: induction on the primes of M. Claim: a phi is good if phi has period M Q and vanishes off the integers coprime
   to Q. For period p M Q split n by p | n. If p does not divide n use the claim with Q replaced by p Q; if n = p m use
   the formula in 1 and the claim for the functions phi(p m), phi(p p m) of period M Q.
4. Take Q = 1, M the denominator of r and phi(n) = exp(2 pi i n r).
5. If a is not summable somewhere in Re s > 3/2 then it is summable nowhere: otherwise the trivial twist continues to 0,
   so all coefficients vanish, against a(1) = 1. Then the additive twist is not summable either and L = 0 works.
-/

namespace AddTw
open Complex

/-- The completed L-series of `f` converges for `Re s > 3/2` and continues to an entire function bounded on the strip. -/
def Good (f : ℕ → ℂ) : Prop :=
  (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable f s) ∧
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
    ∀ s : ℂ, 3 / 2 < s.re → L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries f s

lemma Good.congr {f g : ℕ → ℂ} (hf : Good f) (h : ∀ n, n ≠ 0 → f n = g n) : Good g := by
  obtain ⟨h1, L, h2, h3, h4⟩ := hf
  refine ⟨fun s hs => (LSeriesSummable_congr s fun hn => h _ hn).1 (h1 s hs), L, h2, h3, fun s hs => ?_⟩
  rw [h4 s hs, LSeries_congr (fun hn => h _ hn)]

lemma Good.zero : Good (fun _ => 0) := by
  refine ⟨fun s _ => ?_, fun _ => 0, differentiable_const _, ⟨0, fun s _ => by simp⟩, fun s _ => ?_⟩
  · exact (LSeriesSummable_congr (f := 0) s (fun _ => rfl)).1 LSeriesSummable_zero
  · have : LSeries (fun _ : ℕ => (0 : ℂ)) s = 0 := congrFun LSeries_zero s
    rw [this, mul_zero]

lemma Good.add {f g : ℕ → ℂ} (hf : Good f) (hg : Good g) : Good (fun n => f n + g n) := by
  obtain ⟨h1, L, h2, ⟨M, h3⟩, h4⟩ := hf
  obtain ⟨k1, K, k2, ⟨N, k3⟩, k4⟩ := hg
  refine ⟨fun s hs => (h1 s hs).add (k1 s hs), fun s => L s + K s, h2.add k2, ⟨M + N, fun s hs => ?_⟩, fun s hs => ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (h3 s hs) (k3 s hs))
  · have := LSeries_add (h1 s hs) (k1 s hs)
    beta_reduce
    rw [h4 s hs, k4 s hs, ← mul_add, ← this]
    rfl

lemma Good.smul {f : ℕ → ℂ} (c : ℂ) (hf : Good f) : Good (fun n => c * f n) := by
  obtain ⟨h1, L, h2, ⟨M, h3⟩, h4⟩ := hf
  refine ⟨fun s hs => (h1 s hs).smul c, fun s => c * L s, h2.const_mul c, ⟨‖c‖ * M, fun s hs => ?_⟩, fun s hs => ?_⟩
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h3 s hs) (norm_nonneg _)
  · have : LSeries (fun n => c * f n) s = c * LSeries f s := LSeries_smul f c s
    beta_reduce
    rw [h4 s hs, this]; ring

lemma Good.sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℂ) (h : ∀ i ∈ S, Good (f i)) : Good (fun n => ∑ i ∈ S, f i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Good.zero
  | insert i S hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr fun n _ => ?_
    rw [Finset.sum_insert hi]

/-- `sh p f` is supported on multiples of `p`. -/
def sh (p : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := if p ∣ n then f (n / p) else 0

lemma sh_term (p : ℕ) (hp : 0 < p) (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term (sh p f) s (p * n) = (p : ℂ) ^ (-s) * LSeries.term f s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero (mul_ne_zero hp.ne' hn), LSeries.term_of_ne_zero hn, sh, if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hp, Nat.cast_mul, natCast_mul_natCast_cpow, cpow_neg]
    field_simp

lemma sh_supp (p : ℕ) (f : ℕ → ℂ) (s : ℂ) (n : ℕ) (hn : n ∉ Set.range (fun m => p * m)) :
    LSeries.term (sh p f) s n = 0 := by
  have : ¬ p ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
  rw [LSeries.term_def, sh, if_neg this]; simp

lemma Good.shift {f : ℕ → ℂ} (p : ℕ) (hp : 0 < p) (hf : Good f) : Good (sh p f) := by
  obtain ⟨h1, L, h2, ⟨M, h3⟩, h4⟩ := hf
  have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b h => Nat.eq_of_mul_eq_mul_left hp h
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hs : ∀ s : ℂ, 3 / 2 < s.re → HasSum (LSeries.term (sh p f) s) ((p : ℂ) ^ (-s) * LSeries f s) := by
    intro s hs
    rw [← hinj.hasSum_iff (fun n hn => sh_supp p f s n hn)]
    have := (h1 s hs).hasSum.mul_left ((p : ℂ) ^ (-s))
    refine this.congr_fun ?_ |> fun h => h
    intro n
    exact (sh_term p hp f s n)
  refine ⟨fun s h => (hs s h).summable, fun s => (p : ℂ) ^ (-s) * L s, ?_, ⟨|M|, fun s h => ?_⟩, fun s h => ?_⟩
  · refine Differentiable.mul (fun s => ?_) h2
    exact (differentiableAt_id.neg).const_cpow (Or.inl hpc)
  · rw [norm_mul]
    have e1 : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [norm_natCast_cpow_of_pos hp, neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith [h.1])
    calc _ ≤ 1 * |M| := mul_le_mul e1 ((h3 s h).trans (le_abs_self _)) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have : LSeries (sh p f) s = (p : ℂ) ^ (-s) * LSeries f s := (hs s h).tsum_eq
    beta_reduce
    rw [this, h4 s h]; ring

end AddTw

namespace AddTw
open Complex

/-- The hypotheses on the coefficients. -/
def Struct (a : ℕ → ℤ) : Prop := a 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
    (∀ p : ℕ, p.Prime → ∃ c : ℤ, ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - c * a (p ^ k))

lemma rec_mul {a : ℕ → ℤ} (ha : Struct a) (p : ℕ) (hp : p.Prime) : ∃ c : ℤ, ∀ m : ℕ, m ≠ 0 →
    a (p * m) = a p * a m - c * (if p ∣ m then a (m / p) else 0) := by
  obtain ⟨h1, hm, hr⟩ := ha
  obtain ⟨c, hc⟩ := hr p hp
  refine ⟨c, fun m hm0 => ?_⟩
  obtain ⟨j, m', hp', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hco : ∀ i, (p ^ i).Coprime m' := fun i => Nat.Coprime.pow_left i ((Nat.Prime.coprime_iff_not_dvd hp).2 hp')
  have e1 : p * (p ^ j * m') = p ^ (j + 1) * m' := by ring
  rw [e1, hm _ _ (hco _), hm _ _ (hco _)]
  rcases j with _ | j
  · simp [hp', h1]
  · have e2 : p ^ (j + 1) * m' = p * (p ^ j * m') := by ring
    rw [if_pos (e2 ▸ dvd_mul_right _ _), e2, Nat.mul_div_cancel_left _ hp.pos, hm _ _ (hco _), hc j]
    ring

lemma base {a : ℕ → ℤ} (hχ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), Good (fun n => (a n : ℂ) * χ n))
    (Q : ℕ) (hQ : 0 < Q) (φ : ℕ → ℂ) (hper : ∀ n, φ (n + Q) = φ n) (hsup : ∀ n, n.gcd Q ≠ 1 → φ n = 0) :
    Good (fun n => (a n : ℂ) * φ n) := by
  classical
  have : NeZero Q := ⟨hQ.ne'⟩
  have hmod : ∀ n, φ (n % Q) = φ n := fun n => (Function.Periodic.map_mod_nat hper n)
  have hexp : ∀ n : ℕ, φ n = ∑ u : (ZMod Q)ˣ, ∑ χ : DirichletCharacter ℂ Q,
      ((Q.totient : ℂ)⁻¹ * φ (u : ZMod Q).val * χ (u : ZMod Q)⁻¹) * χ n := by
    intro n
    have e1 : ∀ u : (ZMod Q)ˣ, ∑ χ : DirichletCharacter ℂ Q,
        ((Q.totient : ℂ)⁻¹ * φ (u : ZMod Q).val * χ (u : ZMod Q)⁻¹) * χ n =
        if (u : ZMod Q) = n then φ n else 0 := by
      intro u
      have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (n : ZMod Q)
      have e2 : ∑ χ : DirichletCharacter ℂ Q, ((Q.totient : ℂ)⁻¹ * φ (u : ZMod Q).val * χ (u : ZMod Q)⁻¹) * χ n =
          (Q.totient : ℂ)⁻¹ * φ (u : ZMod Q).val * ∑ χ : DirichletCharacter ℂ Q, χ (u : ZMod Q)⁻¹ * χ n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by ring
      rw [e2, h]
      split_ifs with hu
      · rw [hu, ZMod.val_natCast, hmod]
        have : (Q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hQ).ne'
        field_simp
      · rw [mul_zero]
    rw [Finset.sum_congr rfl fun u _ => e1 u]
    by_cases hn : n.gcd Q = 1
    · rw [Finset.sum_eq_single (ZMod.unitOfCoprime n hn)]
      · rw [if_pos (ZMod.coe_unitOfCoprime n hn)]
      · intro u _ hu
        rw [if_neg]
        intro h
        exact hu (Units.ext (h.trans (ZMod.coe_unitOfCoprime n hn).symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hsup n hn]
      simp
  have key : Good (fun n => ∑ u : (ZMod Q)ˣ, ∑ χ : DirichletCharacter ℂ Q,
      ((Q.totient : ℂ)⁻¹ * φ (u : ZMod Q).val * χ (u : ZMod Q)⁻¹) * ((a n : ℂ) * χ n)) :=
    Good.sum _ _ fun u _ => Good.sum _ _ fun χ _ => (hχ Q χ).smul _
  refine key.congr fun n _ => ?_
  rw [hexp n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun χ _ => by ring

lemma step {a : ℕ → ℤ} (ha : Struct a)
    (hχ : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), Good (fun n => (a n : ℂ) * χ n)) (M : ℕ) :
    0 < M → ∀ (Q : ℕ), 0 < Q → ∀ (φ : ℕ → ℂ), (∀ n, φ (n + M * Q) = φ n) → (∀ n, n.gcd Q ≠ 1 → φ n = 0) →
    Good (fun n => (a n : ℂ) * φ n) := by
  induction M using induction_on_primes with
  | zero => intro h; exact absurd h (lt_irrefl _)
  | one =>
    intro _ Q hQ φ hper hsup
    exact base hχ Q hQ φ (by simpa using hper) hsup
  | prime_mul p M hp ih =>
    intro hM Q hQ φ hper hsup
    have hp0 := hp.pos
    have hM0 : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h] at hM; simp at hM
      · exact h
    obtain ⟨c, hc⟩ := rec_mul ha p hp
    have g0 : Good (fun n => (a n : ℂ) * (if p ∣ n then 0 else φ n)) := by
      refine ih hM0 (p * Q) (Nat.mul_pos hp0 hQ) _ (fun n => ?_) (fun n hn => ?_)
      · have e : n + M * (p * Q) = n + p * M * Q := by ring
        have e2 : p ∣ n + M * (p * Q) ↔ p ∣ n := by
          rw [show M * (p * Q) = p * (M * Q) by ring]
          exact (Nat.dvd_add_left (dvd_mul_right _ _))
        by_cases h : p ∣ n
        · rw [if_pos h, if_pos (e2.2 h)]
        · rw [if_neg h, if_neg (fun h2 => h (e2.1 h2)), e, hper]
      · split_ifs with h
        · rfl
        · apply hsup
          intro h1
          apply hn
          exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm h1
    have hper1 : ∀ m, φ (p * (m + M * Q)) = φ (p * m) := fun m => by
      rw [show p * (m + M * Q) = p * m + p * M * Q by ring, hper]
    have hsup1 : ∀ m, m.gcd Q ≠ 1 → φ (p * m) = 0 := fun m hm => by
      apply hsup
      intro h
      exact hm (Nat.Coprime.coprime_mul_left h)
    have g1 : Good (fun m => (a m : ℂ) * φ (p * m)) := ih hM0 Q hQ (fun m => φ (p * m)) hper1 hsup1
    have g2 : Good (fun m => (a m : ℂ) * φ (p * (p * m))) := by
      refine ih hM0 Q hQ (fun m => φ (p * (p * m))) (fun m => ?_) (fun m hm => ?_)
      · rw [show p * (p * (m + M * Q)) = p * (p * m) + p * (p * M * Q) by ring]
        exact (Function.Periodic.nat_mul (f := φ) hper p) _
      · apply hsup1
        intro h
        exact hm (Nat.Coprime.coprime_mul_left h)
    have g3 := ((g1.smul (a p : ℂ)).add ((g2.shift p hp0).smul (-(c : ℂ)))).shift p hp0
    refine (g0.add g3).congr fun n hn => ?_
    by_cases h : p ∣ n
    · obtain ⟨m, rfl⟩ := h
      have hm : m ≠ 0 := fun h => hn (by rw [h, mul_zero])
      rw [if_pos (dvd_mul_right _ _), sh, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp0, hc m hm, sh]
      by_cases h2 : p ∣ m
      · obtain ⟨k, rfl⟩ := h2
        rw [if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp0]
        push_cast; ring
      · rw [if_neg h2, if_neg h2]
        push_cast; ring
    · rw [if_neg h, sh, if_neg h]; ring

lemma nonsummable {a : ℕ → ℤ} (h1 : a 1 = 1)
    (hχ : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
      L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries (fun n => (a n : ℂ)) s)
    (s0 : ℂ) (hs0 : 3 / 2 < s0.re) (hn : ¬ LSeriesSummable (fun n => (a n : ℂ)) s0) (s1 : ℂ) :
    ¬ LSeriesSummable (fun n => (a n : ℂ)) s1 := by
  intro hs1
  obtain ⟨L, hL, hLs⟩ := hχ
  have hz : ∀ s : ℂ, 3 / 2 < s.re → s.re < s0.re → L s = 0 := by
    intro s hs hs'
    have : ¬ LSeriesSummable (fun n => (a n : ℂ)) s := fun h => hn (h.of_re_le_re hs'.le)
    rw [hLs s hs, LSeries.eq_zero_of_not_LSeriesSummable _ _ this, mul_zero]
  have hL0 : L = fun _ => 0 := by
    set z : ℂ := (((3 / 2 + s0.re) / 2 : ℝ) : ℂ) with hzd
    have hzre : z.re = (3 / 2 + s0.re) / 2 := ofReal_re _
    have hA : AnalyticOnNhd ℂ L Set.univ := fun w _ => hL.analyticAt w
    have hB : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ := fun w _ => analyticAt_const
    apply hA.eq_of_eventuallyEq hB (z₀ := z)
    have o1 : IsOpen {w : ℂ | 3 / 2 < w.re} := isOpen_lt continuous_const continuous_re
    have o2 : IsOpen {w : ℂ | w.re < s0.re} := isOpen_lt continuous_re continuous_const
    filter_upwards [o1.mem_nhds (show 3 / 2 < z.re by rw [hzre]; linarith), o2.mem_nhds (show z.re < s0.re by rw [hzre]; linarith)] with w hw1 hw2
    exact hz w hw1 hw2
  have hLS : ∀ s : ℂ, 3 / 2 < s.re → LSeries (fun n => (a n : ℂ)) s = 0 := by
    intro s hs
    have h := hLs s hs
    rw [hL0] at h
    have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hP : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) ≠ 0 := by
      rw [Complex.cpow_ne_zero_iff]
      left
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    exact (mul_eq_zero.1 h.symm).resolve_left (mul_ne_zero hP hG)
  have hev : (fun x : ℝ => LSeries (fun n => (a n : ℂ)) x) =ᶠ[Filter.atTop] 0 := by
    filter_upwards [Filter.eventually_gt_atTop (3 / 2 : ℝ)] with x hx
    exact hLS x (by simpa using hx)
  rcases LSeries_eventually_eq_zero_iff'.1 hev with h | h
  · have := h 1 one_ne_zero
    rw [h1] at this; simp at this
  · have := hs1.abscissaOfAbsConv_le
    rw [h] at this
    exact absurd this (by simp)

theorem transfer (a : ℕ → ℤ) (h1 : a 1 = 1) (h2 : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (h3 : ∀ p : ℕ, p.Prime → ∃ c : ℤ, (c = (p : ℤ) ∨ c = 0) ∧
      ∀ k : ℕ, a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - c * a (p ^ k))
    (h4 : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
        (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
        ∀ s : ℂ, 3 / 2 < s.re →
          L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            LSeries (fun n : ℕ ↦ (a n : ℂ) * (χ n : ℂ)) s)
    (r : ℚ) : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧
      ∀ s : ℂ, 3 / 2 < s.re →
        L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
          LSeries (fun n : ℕ ↦ (a n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s := by
  by_cases hsum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n => (a n : ℂ)) s
  · have hgood : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), Good (fun n => (a n : ℂ) * χ n) := by
      intro q _ χ
      refine ⟨fun s hs => ?_, h4 q χ⟩
      refine Summable.of_norm_bounded (summable_norm_iff.2 (hsum s hs)) fun n => ?_
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      split_ifs
      · exact le_rfl
      · rw [norm_mul]
        gcongr
        exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    have hst : Struct a := ⟨h1, h2, fun p hp => by
      obtain ⟨c, -, hc⟩ := h3 p hp
      exact ⟨c, hc⟩⟩
    have := step hst hgood r.den r.pos 1 one_pos
      (fun n => Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) (fun n => ?_) (fun n hn => absurd (Nat.gcd_one_right n) hn)
    · exact this.2
    · rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨r.num, ?_⟩
      have hd : ((r.den : ℂ)) * (r : ℂ) = (r.num : ℂ) := by
        have : ((r.den : ℚ)) * r = (r.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num r
        exact_mod_cast congrArg (fun z : ℚ => (z : ℂ)) this
      push_cast
      linear_combination (2 * Real.pi * Complex.I) * hd
  · push Not at hsum
    obtain ⟨s0, hs0, hn⟩ := hsum
    have hχ1 : ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re →
        L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s * LSeries (fun n => (a n : ℂ)) s := by
      obtain ⟨L, hL, -, hLs⟩ := h4 1 1
      refine ⟨L, hL, fun s hs => ?_⟩
      rw [hLs s hs]
      congr 1
      refine LSeries_congr (fun {n} _ => ?_) s
      have : ((1 : DirichletCharacter ℂ 1) (n : ZMod 1)) = 1 := by
        rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
      rw [this, mul_one]
    refine ⟨fun _ => 0, differentiable_const _, ⟨0, fun s _ => by simp⟩, fun s hs => ?_⟩
    have hns := nonsummable h1 hχ1 s0 hs0 hn s
    have : ¬ LSeriesSummable (fun n : ℕ ↦ (a n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s := by
      intro h
      apply hns
      refine Summable.of_norm_bounded (summable_norm_iff.2 h) fun n => ?_
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      split_ifs
      · exact le_rfl
      · have e : ‖Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))‖ = 1 := by
          rw [show 2 * (Real.pi : ℂ) * Complex.I * n * ((r : ℝ) : ℂ) = ((2 * Real.pi * n * r : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, e, mul_one]
    rw [LSeries.eq_zero_of_not_LSeriesSummable _ _ this, mul_zero]

end AddTw

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro a h1 h2 h3 h4 r _ _
  exact AddTw.transfer a h1 h2 h3 h4 r
