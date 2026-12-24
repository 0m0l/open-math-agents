import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2

/-!
# One-sided prime sums on intervals of bounded ratio

The target asks for numerical witnesses to a volume comparison. We obtain
them directly from the signed remainder. Only the lower estimate on each
short increment is needed. At modulus one, two asymptotics on the sequence
16^k fix the additive constant lost on passing to increments.

The congruence on the selected units bounds their number by the size of a
single fibre. Neither the spacing condition nor a prime oracle is needed
for this analytic route.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2_H2_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical Topology

private theorem split_sum (w : ℕ → ℝ) (t y : ℝ) (hty : t ≤ y) :
    (∑ n ∈ Icc 1 ⌊y⌋₊, w n * ((n : ℝ)⁻¹ - y⁻¹)) =
      (∑ n ∈ Icc 1 ⌊t⌋₊, w n * ((n : ℝ)⁻¹ - t⁻¹)) +
      (∑ n ∈ Icc 1 ⌊t⌋₊, w n) * (t⁻¹ - y⁻¹) +
      ∑ n ∈ Ioc ⌊t⌋₊ ⌊y⌋₊, w n * ((n : ℝ)⁻¹ - y⁻¹) := by
  have hu : Icc 1 ⌊y⌋₊ = Icc 1 ⌊t⌋₊ ∪ Ioc ⌊t⌋₊ ⌊y⌋₊ := by
    have := Nat.floor_mono hty
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 ⌊t⌋₊) (Ioc ⌊t⌋₊ ⌊y⌋₊) :=
    disjoint_left.mpr fun _ h g => (not_lt.mpr (mem_Icc.mp h).2) (mem_Ioc.mp g).1
  rw [hu, sum_union hd, sum_mul, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun n _ => by ring

private theorem shrink {a : ℝ} (ha : a ≤ -(1 / 4)) {t : ℝ} (ht : 0 < t) :
    (16 * t) ^ a ≤ (1 / 2) * t ^ a := by
  have h : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [Real.mul_rpow (by norm_num) ht.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) ha).trans_eq h) (by positivity)

private theorem telescope (F : ℝ → ℝ) {a x : ℝ} (ha : a ≤ -(1 / 4)) (hx : 0 < x)
    (step : ∀ t ≥ x, ∀ y ∈ Set.Icc t (16 * t), F t - F y ≤ t ^ a)
    (y : ℝ) (hy : x ≤ y) : F x - F y ≤ 2 * x ^ a := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / x) (by norm_num : (1 : ℝ) < 16)
  have aux (k : ℕ) : ∀ t ≥ x, t ≤ y → y ≤ 16 ^ k * t → F t - F y ≤ 2 * t ^ a := by
    induction k with
    | zero =>
      intro t ht hty hyt
      simp only [pow_zero, one_mul] at hyt
      rw [le_antisymm hty hyt, sub_self]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hx.le.trans hy) _)
    | succ k ih =>
      intro t ht hty hyt
      have ht0 := hx.trans_le ht
      by_cases h : y ≤ 16 * t
      · linarith only [step t ht y ⟨hty, h⟩, Real.rpow_nonneg ht0.le a]
      have ht' : t ≤ 16 * t := by linarith
      rw [pow_succ, mul_assoc] at hyt
      linarith only [step t ht _ ⟨ht', le_rfl⟩, shrink ha ht0,
        ih (16 * t) (ht.trans ht') (le_of_not_ge h) hyt]
  exact aux n x le_rfl hy ((div_lt_iff₀ hx).mp hn).le

private theorem fibre_bound (D L : ℕ) [NeZero D] [NeZero L] (T : Finset (ZMod (D * L))ˣ)
    (hT : ∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right D L) σ = -1) : T.card ≤ L := by
  let f := fun σ : (ZMod (D * L))ˣ => (σ : ZMod (D * L)).val / D
  have residue (σ : (ZMod (D * L))ˣ) (hσ : σ ∈ T) :
      (σ : ZMod (D * L)).val % D = (-1 : ZMod D).val := by
    rw [← ZMod.val_natCast, ← ZMod.cast_eq_val, ← ZMod.unitsMap_val (dvd_mul_right D L),
      hT σ hσ]
    rfl
  refine le_trans ?_ (card_range L).le
  apply card_le_card_of_injOn f
  · intro σ _
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul (NeZero.pos D)).mpr
      ((ZMod.val_lt _).trans_eq (Nat.mul_comm D L))
  · intro σ hσ τ hτ heq
    apply Units.ext
    apply ZMod.val_injective
    change (σ : ZMod (D * L)).val / D = (τ : ZMod (D * L)).val / D at heq
    have eq := congrArg₂ (· + ·) ((residue σ hσ).trans (residue τ hτ).symm)
      (congrArg (D * ·) heq)
    simpa only [Nat.mod_add_div] using eq

private theorem budget {m r s D q B X P : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 2 * X)
    (hX : 0 < X) (hB : 2 ≤ B) (hD : 0 ≤ D) (hDq : D ≤ q) (hP : 1 ≤ P)
    (hr : r ≤ 2 * (B / X)) (hs : s ≤ 2 * (B / X)) :
    m * (D * r + q * s) ≤ 4 * (B * (P * q * B ^ 3)) := by
  have hq := hD.trans hDq
  have hB0 : 0 ≤ B := by linarith
  have hsum : D * r + q * s ≤ q * (2 * (B / X)) + q * (2 * (B / X)) :=
    add_le_add ((mul_le_mul_of_nonneg_left hr hD).trans
      (mul_le_mul_of_nonneg_right hDq (by positivity))) (mul_le_mul_of_nonneg_left hs hq)
  have hc : 2 ≤ P * B ^ 3 := by
    calc
      _ ≤ (2 : ℝ) ^ 3 := by norm_num
      _ ≤ B ^ 3 := by gcongr
      _ ≤ P * B ^ 3 := le_mul_of_one_le_left (by positivity) hP
  calc
    _ ≤ 2 * X * (q * (2 * (B / X)) + q * (2 * (B / X))) :=
      (mul_le_mul_of_nonneg_left hsum hm).trans (mul_le_mul_of_nonneg_right hm' (by positivity))
    _ = 4 * B * q * 2 := by field_simp; ring
    _ ≤ 4 * B * q * (P * B ^ 3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

section Inputs

/-- A lower bound for a tapered shell with its initial mass term.
The upper endpoint never exceeds sixteen times the lower endpoint. -/
def H1 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    ∀ ε : ℝ, 0 < ε → ε < 1 / 100 → ∀ᶠ t : ℝ in atTop,
      ∀ N : ℕ, N = M ∨ N = 1 → ∀ y ∈ Set.Icc t (16 * t),
        let χ := quadraticChar (ZMod d)
        let w := fun n : ℕ => residueClass (1 : ZMod N) n * (1 - (χ n : ℝ))
        log (y / t) / N.totient - t ^ (ε - 1 / 2) ≤
          (∑ n ∈ Icc 1 ⌊t⌋₊, w n) * (t⁻¹ - y⁻¹) +
            ∑ n ∈ Ioc ⌊t⌋₊ ⌊y⌋₊, w n * ((n : ℝ)⁻¹ - y⁻¹)

/-- Harmonic prime sum at modulus one on a geometric sequence. -/
def H2 : Prop :=
  ∀ (d : ℕ) [Fact d.Prime], 2 < d →
    let χ := quadraticChar (ZMod d)
    let w := fun n : ℕ => residueClass (1 : ZMod 1) n * (1 - (χ n : ℝ))
    Tendsto (fun k : ℕ => (∑ n ∈ Icc 1 ⌊(16 : ℝ) ^ k⌋₊, w n * (n : ℝ)⁻¹) -
      log ((16 : ℝ) ^ k)) atTop
      (𝓝 ((logDeriv (LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
        eulerMascheroniConstant))

/-- Mean of the untapered prime weights at the same endpoints. -/
def H3 : Prop :=
  ∀ (d : ℕ) [Fact d.Prime], 2 < d →
    let χ := quadraticChar (ZMod d)
    let w := fun n : ℕ => residueClass (1 : ZMod 1) n * (1 - (χ n : ℝ))
    Tendsto (fun k : ℕ => (∑ n ∈ Icc 1 ⌊(16 : ℝ) ^ k⌋₊, w n) *
      ((16 : ℝ) ^ k)⁻¹) atTop (𝓝 1)

end Inputs

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 →
    OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2.H2 := by
  intro shell harmonic mass M d _ _ hM hd ε hε he
  have hd2 : 2 < d := by
    have := Nat.le_of_dvd (by positivity) (hM.trans hd.1)
    omega
  have hε0 : 0 < ε := by linarith
  let χ := quadraticChar (ZMod d)
  let κ := (logDeriv (LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
    eulerMascheroniConstant - 1
  let w (N n : ℕ) := residueClass (1 : ZMod N) n * (1 - (χ n : ℝ))
  let F (N : ℕ) (z : ℝ) := (∑ n ∈ Icc 1 ⌊z⌋₊, w N n * ((n : ℝ)⁻¹ - z⁻¹)) -
    log z / N.totient
  have limit : Tendsto (fun k : ℕ => F 1 (16 ^ k)) atTop (𝓝 κ) := by
    apply ((harmonic d hd2).sub (mass d hd2)).congr'
    filter_upwards with k
    change (∑ n ∈ Icc 1 ⌊(16 : ℝ) ^ k⌋₊, w 1 n * (n : ℝ)⁻¹) - log ((16 : ℝ) ^ k) -
      (∑ n ∈ Icc 1 ⌊(16 : ℝ) ^ k⌋₊, w 1 n) * ((16 : ℝ) ^ k)⁻¹ = F 1 (16 ^ k)
    dsimp only [F]
    simp only [Nat.totient_one, Nat.cast_one, div_one, mul_sub, sum_sub_distrib, sum_mul]
    ring
  obtain ⟨L, hL⟩ := eventually_atTop.1 (shell M d hM hd ε hε0 he)
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hε0).eventually_ge_atTop 2] with x hLx hx hB
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let a : ℝ := ε - 1 / 2
  have ha : a ≤ -(1 / 4) := by dsimp [a]; linarith
  have step (N : ℕ) (hN : N = M ∨ N = 1) (t : ℝ) (ht : x ≤ t)
      (y : ℝ) (hy : y ∈ Set.Icc t (16 * t)) : F N t - F N y ≤ t ^ a := by
    have ht0 := hx0.trans_le ht
    have hy0 := ht0.trans_le hy.1
    have h := hL t (hLx.trans ht) N hN y hy
    change log (y / t) / N.totient - t ^ a ≤
      (∑ n ∈ Icc 1 ⌊t⌋₊, w N n) * (t⁻¹ - y⁻¹) +
        ∑ n ∈ Ioc ⌊t⌋₊ ⌊y⌋₊, w N n * ((n : ℝ)⁻¹ - y⁻¹) at h
    rw [Real.log_div hy0.ne' ht0.ne', sub_div] at h
    dsimp only [F]
    rw [split_sum (w N) t y hy.1]
    linarith only [h]
  intro e
  let s := (e + 1) * 22
  let A := 3 ^ (Nat.log 3 s + 5)
  let q := A * 2 ^ s
  let B := x ^ ε
  let J := (M.totient : ℝ) * q * B ^ 3
  dsimp only
  intro hm _ _ p T hT _ u _ hu _ _
  have hxu : x ≤ exp u := by
    rw [← Real.log_le_iff_le_exp hx0]
    linarith only [hu, Real.log_nonneg hx]
  have hfirst := telescope (F M) ha hx0 (step M (.inl rfl)) (exp u) hxu
  have hsecond : F 1 (exp u) - κ ≤ 2 * x ^ a := by
    apply le_of_tendsto (tendsto_const_nhds.sub limit)
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 16)).eventually_ge_atTop (exp u)] with k hk
    exact (telescope (F 1) ha (Real.exp_pos u)
      (fun t ht => step 1 (.inr rfl) t (hxu.trans ht)) _ hk).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 hxu (by linarith)) (by norm_num))
  have hscale : x ^ a = B / √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_sub hx0 _ _
  rw [hscale] at hfirst hsecond
  have hTq : T.card ≤ q := by
    have : NeZero A := ⟨by dsimp [A]; positivity⟩
    exact (fibre_bound (M * A) (2 ^ s) T hT).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos A))
  have hφ : 1 ≤ (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hb := budget (by positivity) hm.2 (Real.sqrt_pos.mpr hx0) hB
    (by positivity : 0 ≤ (T.card : ℝ)) (by exact_mod_cast hTq : (T.card : ℝ) ≤ q)
    hφ hfirst hsecond
  refine ⟨0, -(3 * (B * J)), 1, 0, ⟨sub_le_self _ (by positivity), le_rfl⟩,
    neg_nonpos.mpr (sq_nonneg _), ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg
      (le_add_of_nonneg_right (sq_nonneg _)))) (by positivity)
  · rw [one_mul, zero_sub]
    change -(3 * (B * J)) ≤ -_ + B * J
    linarith only [hb]
  · simp [J, B, q, A, s]

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R2_H2_R1
