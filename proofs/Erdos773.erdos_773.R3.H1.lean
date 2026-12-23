import OMAReductions.R_Erdos773_erdos_773_R3

/-
# Proof of `Erdos773.erdos_773.R3.H1` (2,3-Adic Scaling Lift & Logarithmic Overhead Bound)

Proves both conjuncts of `OMA.R_Erdos773_erdos_773_R3.H1`:
1. Any coloring `col₀ : ℕ → Fin K` (`K ≥ 1`) of `{n ∈ [1, N] | Nat.Coprime n 6}` whose color
   classes have Sidon square images lifts to a coloring of `[1, N]` into
   `K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)` classes with Sidon square images, by factoring each
   `n ∈ [1, N]` as `n = 2 ^ a * 3 ^ b * m` with `Nat.Coprime m 6` and encoding `(col₀ m, a, b)`
   via `finProdFinEquiv`.
2. For every `ε > 0`, eventually `((Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℝ) ≤ N ^ (ε / 2)`,
   using `isLittleO_log_rpow_atTop` with exponent `ε / 4` for each logarithmic factor.
-/

namespace Erdos773R3H1

private lemma two_three_pow_dvd (n : ℕ) :
    2 ^ (n.factorization 2) * 3 ^ (n.factorization 3) ∣ n := by
  have h2 : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
  have h3 : 3 ^ (n.factorization 3) ∣ n := Nat.ordProj_dvd n 3
  have hcop : Nat.Coprime (2 ^ (n.factorization 2)) (3 ^ (n.factorization 3)) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  exact hcop.mul_dvd_of_dvd_of_dvd h2 h3

private lemma two_three_part_mul_eq (n : ℕ) :
    2 ^ (n.factorization 2) * 3 ^ (n.factorization 3) *
      (n / (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3))) = n :=
  Nat.mul_div_cancel' (two_three_pow_dvd n)

private lemma two_three_quot_pos {n : ℕ} (hn : n ≠ 0) :
    1 ≤ n / (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3)) := by
  by_contra h
  have h0 : n / (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3)) = 0 :=
    Nat.lt_one_iff.mp (Nat.not_le.mp h)
  have hmul := two_three_part_mul_eq n
  rw [h0, mul_zero] at hmul
  exact hn hmul.symm

private lemma two_three_quot_coprime_six {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (n / (2 ^ (n.factorization 2) * 3 ^ (n.factorization 3))) 6 := by
  set a := n.factorization 2
  set b := n.factorization 3
  set m := n / (2 ^ a * 3 ^ b)
  have hmul : 2 ^ a * 3 ^ b * m = n := two_three_part_mul_eq n
  have hnot2 : ¬ 2 ∣ m := by
    rintro ⟨k, hk⟩
    have hdvd : 2 ^ (a + 1) ∣ n := by
      refine ⟨3 ^ b * k, ?_⟩
      calc
        n = 2 ^ a * 3 ^ b * m := hmul.symm
        _ = 2 ^ a * 3 ^ b * (2 * k) := by rw [hk]
        _ = 2 ^ (a + 1) * (3 ^ b * k) := by rw [pow_succ]; ring
    have hle : a + 1 ≤ n.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp hdvd
    omega
  have hnot3 : ¬ 3 ∣ m := by
    rintro ⟨k, hk⟩
    have hdvd : 3 ^ (b + 1) ∣ n := by
      refine ⟨2 ^ a * k, ?_⟩
      calc
        n = 2 ^ a * 3 ^ b * m := hmul.symm
        _ = 2 ^ a * 3 ^ b * (3 * k) := by rw [hk]
        _ = 3 ^ (b + 1) * (2 ^ a * k) := by rw [pow_succ]; ring
    have hle : b + 1 ≤ n.factorization 3 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn).mp hdvd
    omega
  have hc2 : Nat.Coprime m 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2 |>.symm
  have hc3 : Nat.Coprime m 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3 |>.symm
  have hc6 : Nat.Coprime m (2 * 3) := hc2.mul_right hc3
  simpa using hc6

private lemma factorization_lt_log_succ {p N n : ℕ} (hp : 1 < p) (hn : n ∈ Finset.Icc 1 N) :
    n.factorization p < Nat.log p N + 1 := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  have hpow_le : p ^ (n.factorization p) ≤ N :=
    (Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one hn1) (Nat.ordProj_dvd n p)).trans hnN
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp hpow_le)

private lemma h1_part_a :
    ∀ N : ℕ, 1 ≤ N → ∀ K : ℕ, 1 ≤ K → ∀ col₀ : ℕ → Fin K,
      (∀ j : Fin K,
        IsSidon ((((Finset.Icc 1 N).filter (fun n => Nat.Coprime n 6 ∧ col₀ n = j)).image
          (fun n : ℕ => n ^ 2) : Finset ℕ) : Set ℕ)) →
      ∃ col : ℕ → Fin (K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)),
        ∀ j : Fin (K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)),
          IsSidon ((((Finset.Icc 1 N).filter (fun n => col n = j)).image
            (fun n : ℕ => n ^ 2) : Finset ℕ) : Set ℕ) := by
  intro N _hN1 K hK1 col₀ hcol₀
  let a : ℕ → ℕ := fun n => n.factorization 2
  let b : ℕ → ℕ := fun n => n.factorization 3
  let m : ℕ → ℕ := fun n => n / (2 ^ a n * 3 ^ b n)
  let encode : Fin K × Fin (Nat.log 2 N + 1) × Fin (Nat.log 3 N + 1) →
      Fin (K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)) :=
    fun t => finProdFinEquiv (finProdFinEquiv (t.1, t.2.1), t.2.2)
  have henc_inj : Function.Injective encode := by
    intro ⟨c₁, x₁, y₁⟩ ⟨c₂, x₂, y₂⟩ h
    have h1 := finProdFinEquiv.injective h
    have h1' := Prod.mk.inj h1
    have h2 := Prod.mk.inj (finProdFinEquiv.injective h1'.1)
    exact Prod.ext h2.1 (Prod.ext h2.2 h1'.2)
  have hKtot_pos : 0 < K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1) := by
    have hKpos : 0 < K := lt_of_lt_of_le Nat.zero_lt_one hK1
    exact Nat.mul_pos (Nat.mul_pos hKpos (Nat.succ_pos _)) (Nat.succ_pos _)
  let col : ℕ → Fin (K * (Nat.log 2 N + 1) * (Nat.log 3 N + 1)) := fun n =>
    if h : n ∈ Finset.Icc 1 N then
      encode (col₀ (m n),
        ⟨a n, factorization_lt_log_succ (by decide : 1 < 2) h⟩,
        ⟨b n, factorization_lt_log_succ (by decide : 1 < 3) h⟩)
    else
      ⟨0, hKtot_pos⟩
  refine ⟨col, ?_⟩
  intro j i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter] at hi₁ hj₁ hi₂ hj₂
  rcases hi₁ with ⟨x₁, ⟨hx₁, hcx₁⟩, rfl⟩
  rcases hj₁ with ⟨y₁, ⟨hy₁, hcy₁⟩, rfl⟩
  rcases hi₂ with ⟨x₂, ⟨hx₂, hcx₂⟩, rfl⟩
  rcases hj₂ with ⟨y₂, ⟨hy₂, hcy₂⟩, rfl⟩
  have hsame : ∀ {u v : ℕ}, u ∈ Finset.Icc 1 N → v ∈ Finset.Icc 1 N →
      col u = j → col v = j → col₀ (m u) = col₀ (m v) ∧ a u = a v ∧ b u = b v := by
    intro u v hu hv hcu hcv
    have heq : col u = col v := hcu.trans hcv.symm
    simp only [col, dif_pos hu, dif_pos hv] at heq
    have ht := henc_inj heq
    have h1 := Prod.mk.inj ht
    have h2 := Prod.mk.inj h1.2
    exact ⟨h1.1, congrArg Fin.val h2.1, congrArg Fin.val h2.2⟩
  obtain ⟨hcy₁_eq, hay₁_eq, hby₁_eq⟩ := hsame hy₁ hx₁ hcy₁ hcx₁
  obtain ⟨hcx₂_eq, hax₂_eq, hbx₂_eq⟩ := hsame hx₂ hx₁ hcx₂ hcx₁
  obtain ⟨hcy₂_eq, hay₂_eq, hby₂_eq⟩ := hsame hy₂ hx₁ hcy₂ hcx₁
  set s : ℕ := 2 ^ a x₁ * 3 ^ b x₁
  have hs_pos : 0 < s ^ 2 := by positivity
  have hsq : ∀ u : ℕ, a u = a x₁ → b u = b x₁ → u ^ 2 = s ^ 2 * (m u) ^ 2 := by
    intro u hau hbu
    have hmul : s * m u = u := by
      simpa [s, a, b, m, hau, hbu] using two_three_part_mul_eq u
    calc
      u ^ 2 = (s * m u) ^ 2 := by rw [hmul]
      _ = s ^ 2 * (m u) ^ 2 := mul_pow s (m u) 2
  have hx₁_sq : x₁ ^ 2 = s ^ 2 * (m x₁) ^ 2 := hsq x₁ rfl rfl
  have hy₁_sq : y₁ ^ 2 = s ^ 2 * (m y₁) ^ 2 := hsq y₁ hay₁_eq hby₁_eq
  have hx₂_sq : x₂ ^ 2 = s ^ 2 * (m x₂) ^ 2 := hsq x₂ hax₂_eq hbx₂_eq
  have hy₂_sq : y₂ ^ 2 = s ^ 2 * (m y₂) ^ 2 := hsq y₂ hay₂_eq hby₂_eq
  have hmsum : (m x₁) ^ 2 + (m x₂) ^ 2 = (m y₁) ^ 2 + (m y₂) ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hs_pos
    calc
      s ^ 2 * ((m x₁) ^ 2 + (m x₂) ^ 2) = x₁ ^ 2 + x₂ ^ 2 := by rw [mul_add, ← hx₁_sq, ← hx₂_sq]
      _ = y₁ ^ 2 + y₂ ^ 2 := hsum
      _ = s ^ 2 * ((m y₁) ^ 2 + (m y₂) ^ 2) := by rw [mul_add, ← hy₁_sq, ← hy₂_sq]
  have hmem_m : ∀ u : ℕ, u ∈ Finset.Icc 1 N → col₀ (m u) = col₀ (m x₁) →
      (m u) ^ 2 ∈ ((((Finset.Icc 1 N).filter (fun n => Nat.Coprime n 6 ∧ col₀ n = col₀ (m x₁))).image
        (fun n : ℕ => n ^ 2) : Finset ℕ) : Set ℕ) := by
    intro u hu hcu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have huN : u ≤ N := (Finset.mem_Icc.mp hu).2
    have hu0 : u ≠ 0 := by omega
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨m u, ⟨⟨two_three_quot_pos hu0, (Nat.div_le_self u _).trans huN⟩,
      two_three_quot_coprime_six hu0, hcu⟩, rfl⟩
  have hsid := hcol₀ (col₀ (m x₁))
    ((m x₁) ^ 2) (hmem_m x₁ hx₁ rfl)
    ((m y₁) ^ 2) (hmem_m y₁ hy₁ hcy₁_eq)
    ((m x₂) ^ 2) (hmem_m x₂ hx₂ hcx₂_eq)
    ((m y₂) ^ 2) (hmem_m y₂ hy₂ hcy₂_eq)
    hmsum
  rcases hsid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨by rw [hx₁_sq, hy₁_sq, h1], by rw [hx₂_sq, hy₂_sq, h2]⟩
  · right
    exact ⟨by rw [hx₁_sq, hy₂_sq, h1], by rw [hx₂_sq, hy₁_sq, h2]⟩

private lemma eventually_natLog_succ_le_rpow {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, ((Nat.log b N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ δ := by
  have hbR : (1 : ℝ) < (b : ℝ) := by
    have : 1 < b := by omega
    exact_mod_cast this
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hbR
  have hlittle : ∀ᶠ x : ℝ in Filter.atTop,
      ‖Real.log x‖ ≤ (Real.log (b : ℝ) / 2) * ‖x ^ δ‖ :=
    (isLittleO_log_rpow_atTop hδ).bound (by positivity : 0 < Real.log (b : ℝ) / 2)
  have hlittleN : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Real.log (N : ℝ)‖ ≤ (Real.log (b : ℝ) / 2) * ‖(N : ℝ) ^ δ‖ :=
    tendsto_natCast_atTop_atTop.eventually hlittle
  have hlargeN : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ (N : ℝ) ^ δ :=
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hδ).eventually (Filter.eventually_ge_atTop (2 : ℝ)))
  filter_upwards [Filter.eventually_ge_atTop 2, hlittleN, hlargeN] with N hN2 hlit hlarge
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := by omega
    exact_mod_cast this
  have hpow_nat : b ^ (Nat.log b N) ≤ N := Nat.pow_log_le_self b (by omega)
  have hpow_real : (b : ℝ) ^ (Nat.log b N) ≤ (N : ℝ) := by exact_mod_cast hpow_nat
  have hpow_pos : (0 : ℝ) < (b : ℝ) ^ (Nat.log b N) := pow_pos (by linarith) _
  have hlog_le : (Nat.log b N : ℝ) * Real.log (b : ℝ) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log hpow_pos hpow_real
    rwa [Real.log_pow] at h
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hrpow_nonneg : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg hNpos.le δ
  rw [Real.norm_of_nonneg hlogN_nonneg, Real.norm_of_nonneg hrpow_nonneg] at hlit
  have h1 : (Nat.log b N : ℝ) ≤ (N : ℝ) ^ δ / 2 := by
    have hmul : (Nat.log b N : ℝ) * Real.log (b : ℝ) ≤ ((N : ℝ) ^ δ / 2) * Real.log (b : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hlogb_pos
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ δ / 2 := by linarith
  push_cast
  linarith

private lemma h1_part_b :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
      (((Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ (ε / 2) := by
  intro ε hε
  have hδ : (0 : ℝ) < ε / 4 := by linarith
  have h2 := eventually_natLog_succ_le_rpow (b := 2) (by decide) hδ
  have h3 := eventually_natLog_succ_le_rpow (b := 3) (by decide) hδ
  filter_upwards [Filter.eventually_ge_atTop 1, h2, h3] with N hN1 hlog2 hlog3
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  calc
    (((Nat.log 2 N + 1) * (Nat.log 3 N + 1) : ℕ) : ℝ)
        = ((Nat.log 2 N + 1 : ℕ) : ℝ) * ((Nat.log 3 N + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4) :=
        mul_le_mul hlog2 hlog3 (Nat.cast_nonneg _) (Real.rpow_nonneg hNpos.le _)
    _ = (N : ℝ) ^ (ε / 4 + ε / 4) := (Real.rpow_add hNpos (ε / 4) (ε / 4)).symm
    _ = (N : ℝ) ^ (ε / 2) := by ring_nf

end Erdos773R3H1

theorem OMA.solution : OMA.R_Erdos773_erdos_773_R3.H1 :=
  ⟨Erdos773R3H1.h1_part_a, Erdos773R3H1.h1_part_b⟩
