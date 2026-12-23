import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2

/- References:
Szemerédi, On sets of integers containing no k elements in arithmetic progression,
Acta Arithmetica 27 (1975), 199–245. https://doi.org/10.4064/aa-27-1-199-245
Formal port of the fixed-density result, theorem Erdos142.Am.qV.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R1.H2.lean
Dirichlet simultaneous approximation.
https://en.wikipedia.org/wiki/Dirichlet%27s_approximation_theorem#The_simultaneous_version
-/

/-! Density descent through nested Bohr neighborhoods. -/

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R2.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R2.H2
-- Credit: @julianibarz

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R2

open Finset Real

/-- A density boost from exp(-t²) to exp(-t) on nested Bohr neighborhoods.
An integral shift of size at most N taking every frequency within 1/R of an
integer can move points of the inner set backwards into the outer set. The
score is charged against the entire outer set, so averaging will retain the
boost without a loss from expansion. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, 0 < D ∧
    ∀ (t : ℝ) (N : ℕ) (A : Finset ℕ),
      2 ≤ t → A ⊆ range N → t ^ D ≤ log (N : ℝ) →
      exp (-(t ^ 2)) * (N : ℝ) ≤ (A.card : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
      ∃ (r R : ℕ) (freq : Fin r → ℝ) (inner outer : Finset ℤ),
        0 < R ∧ (r : ℝ) ≤ t ^ D ∧ log (R : ℝ) ≤ t ^ D ∧ 0 < outer.card ∧
        (∀ x ∈ inner, ∀ u : ℕ, u ≤ N →
          (∀ j, ∃ z : ℤ, |freq j * (u : ℝ) - (z : ℝ)| ≤ 1 / (R : ℝ)) →
          x - (u : ℤ) ∈ outer) ∧
        exp (-t) * (outer.card : ℝ) ≤
          (((A.image fun x : ℕ => (x : ℤ)) ∩ inner).card : ℝ)

/-- A simultaneous approximation followed by averaging over starting points
transfers a nested-neighborhood score to an arithmetic progression. -/
def H2 : Prop :=
  ∀ (N m R r : ℕ), 0 < m → 0 < R → m * (R * m) ^ r ≤ N →
    ∀ (freq : Fin r → ℝ) (A inner outer : Finset ℤ), 0 < outer.card →
      (∀ x ∈ inner, ∀ u : ℕ, u ≤ N →
        (∀ j, ∃ z : ℤ, |freq j * (u : ℝ) - (z : ℝ)| ≤ 1 / (R : ℝ)) →
        x - (u : ℤ) ∈ outer) →
      ∃ (a : ℤ) (d : ℕ), 0 < d ∧
        m * (A ∩ inner).card ≤ outer.card *
          ((range m).filter (fun i : ℕ => a + (i : ℤ) * (d : ℤ) ∈ A)).card

/-- The fixed-density case of Szemerédi's theorem supplies the base scale. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ N₀ : ℕ,
    ∀ (N : ℕ) (A : Finset ℕ), N₀ ≤ N → A ⊆ range N →
      exp (-2) * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A

section

private lemma log_ceiling_exp {x : ℝ} (hx : 0 ≤ x) :
    x ≤ log (⌈exp x⌉₊ : ℝ) ∧ log (⌈exp x⌉₊ : ℝ) ≤ x + 1 := by
  have hexp : (1 : ℝ) ≤ exp x := Real.one_le_exp hx
  have hceil := Nat.le_ceil (exp x)
  have hupper : (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x := by
    linarith [Nat.ceil_lt_add_one (exp_pos x).le]
  constructor
  · simpa using Real.log_le_log (exp_pos x) hceil
  · have hpos : (0 : ℝ) < (⌈exp x⌉₊ : ℝ) := (exp_pos _).trans_le hceil
    have h := Real.log_le_log hpos hupper
    rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at h
    linarith [Real.log_two_lt_d9]

private lemma product_budget (D N m R r : ℕ) {K t : ℝ}
    (hK : 1 ≤ K) (ht : 2 ≤ t) (hR : 0 < R) (hm : 0 < m) (hN : 0 < N)
    (hr : (r : ℝ) ≤ t ^ D) (hlogR : log (R : ℝ) ≤ t ^ D)
    (hlogm : log (m : ℝ) ≤ K * t ^ (D + 3) + 1)
    (hlogN : K * (t ^ 2) ^ (D + 3) ≤ log (N : ℝ)) :
    m * (R * m) ^ r ≤ N := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have ht1 : 1 ≤ t := by linarith
  let X := t ^ D
  let Y := K * t ^ (D + 3)
  have hX : 1 ≤ X := one_le_pow₀ ht1
  have hXY : X ≤ Y := by
    calc
      X ≤ t ^ (D + 3) := pow_le_pow_right₀ ht1 (by omega)
      _ ≤ Y := le_mul_of_one_le_left (by positivity) hK
  have hY : 1 ≤ Y := hX.trans hXY
  have hlogm' : log (m : ℝ) ≤ 2 * Y := by
    change log (m : ℝ) ≤ Y + 1 at hlogm
    linarith
  have hlogRm : log ((R : ℝ) * m) ≤ 3 * Y := by
    rw [log_mul hRpos.ne' hmpos.ne']
    change log (R : ℝ) ≤ X at hlogR
    linarith
  have hRmlog : 0 ≤ log ((R : ℝ) * m) := by
    apply log_nonneg
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hR) (by exact_mod_cast hm)
  have hlogProd : log ((m : ℝ) * ((R : ℝ) * m) ^ r) ≤ 6 * X * Y := by
    rw [log_mul hmpos.ne' (by positivity), log_pow]
    change (r : ℝ) ≤ X at hr
    have hmul := mul_le_mul hr hlogRm hRmlog (by linarith : 0 ≤ X)
    nlinarith only [hlogm', hmul, mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY), hX, hY]
  have ht3 : (6 : ℝ) ≤ t ^ 3 := by
    calc
      (6 : ℝ) ≤ 2 ^ 3 := by norm_num
      _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
  have hcost : 6 * X * Y ≤ K * (t ^ 2) ^ (D + 3) := by
    calc
      6 * X * Y ≤ t ^ 3 * X * Y := by gcongr
      _ = K * (t ^ 2) ^ (D + 3) := by
        dsimp [X, Y]
        rw [← pow_mul, show 2 * (D + 3) = 3 + D + (D + 3) by omega, pow_add, pow_add]
        ring
  have hreal : (m : ℝ) * ((R : ℝ) * m) ^ r ≤ (N : ℝ) :=
    (Real.log_le_log_iff (by positivity) hNpos).mp (hlogProd.trans (hcost.trans hlogN))
  exact_mod_cast hreal

private lemma pullback_progression {k m : ℕ} {A : Finset ℕ} {a : ℤ} {d : ℕ}
    (hd : 0 < d)
    (h : ∃ b e : ℕ, 0 < e ∧ ∀ i : Fin k,
      b + i.val * e ∈ (range m).filter
        (fun j : ℕ => a + (j : ℤ) * (d : ℤ) ∈ A.image fun x : ℕ => (x : ℤ)))
    (hk : 0 < k) :
    ∃ b e : ℕ, 0 < e ∧ ∀ i : Fin k, b + i.val * e ∈ A := by
  obtain ⟨b, e, he, hp⟩ := h
  have hmem := fun i : Fin k => (mem_filter.mp (hp i)).2
  obtain ⟨b', _, hb'⟩ := mem_image.mp (hmem ⟨0, hk⟩)
  have hstart : (b' : ℤ) = a + (b : ℤ) * (d : ℤ) := by simpa using hb'
  refine ⟨b', e * d, Nat.mul_pos he hd, fun i => ?_⟩
  obtain ⟨x, hx, hval⟩ := mem_image.mp (hmem i)
  have hx' : x = b' + i.val * (e * d) := by
    have hval' : (x : ℤ) = a + ((b : ℤ) + (i.val : ℤ) * (e : ℤ)) * (d : ℤ) := by
      simpa using hval
    apply Int.ofNat_inj.mp
    push_cast
    rw [hval', hstart]
    ring
  exact hx' ▸ hx

-- The successive bounds on log inverse density are 2, 4, 16, 256, and so on.
private lemma dyadic_density_bound (bohr : H1) (transfer : H2) (base : H3)
    {k : ℕ} (hk : 5 ≤ k) :
    ∃ (K : ℝ) (B : ℕ), 1 ≤ K ∧ 0 < B ∧
      ∀ (j N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ range N →
      let t : ℝ := 2 ^ (2 ^ j : ℕ)
      K * t ^ B ≤ log (N : ℝ) →
      exp (-t) * (N : ℝ) ≤ (A.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A := by
  obtain ⟨D, hD, hbohr⟩ := bohr k hk
  obtain ⟨N₀, hbase⟩ := base k hk
  let K := 1 + log ((N₀ + 1 : ℕ) : ℝ)
  have hlogbase : 0 ≤ log ((N₀ + 1 : ℕ) : ℝ) := log_nonneg (by exact_mod_cast Nat.succ_pos N₀)
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K, D + 3, hK, by omega, ?_⟩
  intro j
  induction j with
  | zero =>
    intro N A hN hsub
    dsimp only
    intro hlog hdens
    simp only [pow_zero, pow_one] at hlog hdens
    have hklog : log ((N₀ + 1 : ℕ) : ℝ) ≤ K := by dsimp [K]; linarith
    have hKpow : K ≤ K * (2 : ℝ) ^ (D + 3) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
    have hNlarge : ((N₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
      (log_le_log_iff (by positivity) (by exact_mod_cast hN)).mp
        (hklog.trans (hKpow.trans hlog))
    have hcutoff : N₀ ≤ N := (Nat.le_succ N₀).trans (by exact_mod_cast hNlarge)
    exact hbase N A hcutoff hsub hdens
  | succ j ih =>
    intro N A hN hsub
    dsimp only
    intro hlog hdens
    by_contra hfree
    let t : ℝ := 2 ^ (2 ^ j : ℕ)
    have ht : 2 ≤ t := le_self_pow₀ (by norm_num) (by positivity)
    have ht_succ : (2 : ℝ) ^ (2 ^ (j + 1) : ℕ) = t ^ 2 := by
      rw [pow_succ (2 : ℕ) j, pow_mul]
    change K * ((2 : ℝ) ^ (2 ^ (j + 1) : ℕ)) ^ (D + 3) ≤ log (N : ℝ) at hlog
    change exp (-((2 : ℝ) ^ (2 ^ (j + 1) : ℕ))) * (N : ℝ) ≤ (A.card : ℝ) at hdens
    rw [ht_succ] at hlog hdens
    have hlog' : t ^ D ≤ log (N : ℝ) := by
      calc
        t ^ D ≤ (t ^ 2) ^ D := pow_le_pow_left₀ (by positivity)
          (le_self_pow₀ (by linarith) (by norm_num)) D
        _ ≤ (t ^ 2) ^ (D + 3) := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by omega)
        _ ≤ K * (t ^ 2) ^ (D + 3) := le_mul_of_one_le_left (by positivity) hK
        _ ≤ log (N : ℝ) := hlog
    obtain ⟨r, R, freq, inner, outer, hR, hr, hlogR, houter, hshift, hscore⟩ :=
      hbohr t N A ht hsub hlog' hdens hfree
    let m : ℕ := ⌈exp (K * t ^ (D + 3))⌉₊
    have hm : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
      exact_mod_cast this
    obtain ⟨hlogm, hlogm'⟩ := log_ceiling_exp (show 0 ≤ K * t ^ (D + 3) by positivity)
    change K * t ^ (D + 3) ≤ log (m : ℝ) at hlogm
    change log (m : ℝ) ≤ K * t ^ (D + 3) + 1 at hlogm'
    have hbudget := product_budget D N m R r hK ht hR hm hN hr hlogR hlogm' hlog
    let Z := A.image fun x : ℕ => (x : ℤ)
    obtain ⟨a, d, hd, htransfer⟩ := transfer N m R r hm hR hbudget freq Z inner outer houter hshift
    let A' := (range m).filter fun i : ℕ => a + (i : ℤ) * (d : ℤ) ∈ Z
    have htransfer' : (m : ℝ) * ((Z ∩ inner).card : ℝ) ≤ (outer.card : ℝ) * (A'.card : ℝ) := by
      exact_mod_cast htransfer
    have hscore' : exp (-t) * (outer.card : ℝ) ≤ ((Z ∩ inner).card : ℝ) := hscore
    have hA'dens : exp (-t) * (m : ℝ) ≤ (A'.card : ℝ) := by
      apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (outer.card : ℝ) by exact_mod_cast houter)
      calc
        (outer.card : ℝ) * (exp (-t) * (m : ℝ)) =
          (m : ℝ) * (exp (-t) * (outer.card : ℝ)) := by ring
        _ ≤ (m : ℝ) * ((Z ∩ inner).card : ℝ) :=
          mul_le_mul_of_nonneg_left hscore' (Nat.cast_nonneg _)
        _ ≤ (outer.card : ℝ) * (A'.card : ℝ) := htransfer'
    exact hfree (pullback_progression hd
      (ih m A' hm (filter_subset _ _) hlogm hA'dens) (by omega))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2.H2 := by
  classical
  intro h1 h2 h3 k hk
  obtain ⟨K, B, hK, hB, hforce⟩ := dyadic_density_bound h1 h2 h3 hk
  refine ⟨K, 1, 2 * B, 0, hK, by norm_num, le_rfl, by omega, ?_⟩
  intro N A hsub hApos hlog hfree
  exfalso
  have hcard : A.card ≤ N := (card_le_card hsub).trans_eq (card_range N)
  have hN : 0 < N := hApos.trans_le hcard
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hAr : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hApos
  have hratio : 1 ≤ (N : ℝ) / (A.card : ℝ) :=
    (one_le_div hAr).mpr (by exact_mod_cast hcard)
  let L := log ((N : ℝ) / (A.card : ℝ))
  have hL : 0 ≤ L := log_nonneg hratio
  let T : ℕ → ℝ := fun j => 2 ^ (2 ^ j : ℕ)
  have hTgrow : ∀ j : ℕ, (j : ℝ) ≤ T j := by
    intro j
    induction j with
    | zero => norm_num [T]
    | succ j ih =>
      have hTsq : T (j + 1) = T j ^ 2 := by dsimp [T]; rw [pow_succ (2 : ℕ) j, pow_mul]
      have hT2 : 2 ≤ T j := le_self_pow₀ (by norm_num) (by positivity)
      rw [hTsq, Nat.cast_succ]
      nlinarith only [ih, hT2, sq_nonneg (T j - 1)]
  obtain ⟨n, hn⟩ := exists_nat_ge L
  have hex : ∃ j : ℕ, L ≤ T j := ⟨n, hn.trans (hTgrow n)⟩
  let j := Nat.find hex
  have hj : L ≤ T j := Nat.find_spec hex
  have hjbound : T j ≤ (2 + L) ^ 2 := by
    cases hjcases : j with
    | zero =>
      simp [T]
      nlinarith only [hL, sq_nonneg L]
    | succ i =>
      have hi : T i ≤ L := le_of_lt (lt_of_not_ge
        (Nat.find_min hex (show i < Nat.find hex by change i < j; omega)))
      have hTi : 0 ≤ T i := by dsimp [T]; positivity
      rw [show T (i + 1) = T i ^ 2 by dsimp [T]; rw [pow_succ (2 : ℕ) i, pow_mul]]
      exact pow_le_pow_left₀ hTi (by linarith) 2
  have hbudget : K * T j ^ B ≤ log (N : ℝ) := by
    calc
      K * T j ^ B ≤ K * ((2 + L) ^ 2) ^ B := by
        gcongr
      _ = K * (2 + L) ^ (2 * B) := by rw [pow_mul]
      _ ≤ log (N : ℝ) := hlog
  have heL : exp L = (N : ℝ) / (A.card : ℝ) := exp_log (div_pos hNr hAr)
  have he : exp (-L) * (N : ℝ) = (A.card : ℝ) := by
    rw [Real.exp_neg, heL]
    field_simp
  have hd : exp (-(T j)) * (N : ℝ) ≤ (A.card : ℝ) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hj)) hNr.le
  exact hfree (hforce j N A hN hsub hbudget hd)

end

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R2
