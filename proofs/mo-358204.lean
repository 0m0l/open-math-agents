import OMAStatements.S_mo_358204
import Mathlib

namespace OMA.P358204

open OMA.S_mo_358204 Filter Topology

variable (N : ℕ) (τ : ℝ) (f : ℕ → ℝ)

noncomputable def L (i : ℕ) : ℝ := f 0 + (i : ℝ) * ((f N - f 0) / N)

noncomputable def e (k i : ℕ) : ℝ := iterate N τ f k i - L N f i

noncomputable def c (k i : ℕ) : ℝ :=
  τ / (1 + ((iterate N τ f k (i+1) - iterate N τ f k (i-1)) / 2) ^ 2)

theorem it_succ (k i : ℕ) : iterate N τ f (k+1) i =
    if 0 < i ∧ i < N then iterate N τ f k i + c N τ f k i *
      (iterate N τ f k (i-1) - 2 * iterate N τ f k i + iterate N τ f k (i+1)) else f i := rfl

theorem ends (hN : 0 < N) (k : ℕ) : iterate N τ f k 0 = f 0 ∧ iterate N τ f k N = f N := by
  cases k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k =>
    constructor
    · rw [it_succ, if_neg (by omega)]
    · rw [it_succ, if_neg (by omega)]

theorem e_left (hN : 0 < N) (k : ℕ) : e N τ f k 0 = 0 := by
  unfold e L
  rw [(ends N τ f hN k).1]
  simp

theorem e_right (hN : 0 < N) (k : ℕ) : e N τ f k N = 0 := by
  unfold e L
  rw [(ends N τ f hN k).2]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

theorem e_succ (k i : ℕ) (hi0 : 0 < i) (hiN : i < N) :
    e N τ f (k+1) i = (1 - 2 * c N τ f k i) * e N τ f k i + c N τ f k i * e N τ f k (i-1) +
      c N τ f k i * e N τ f k (i+1) := by
  unfold e
  rw [it_succ, if_pos ⟨hi0, hiN⟩]
  have h1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  unfold L
  rw [h1]
  push_cast
  ring

theorem c_le (k i : ℕ) (hτ : 0 < τ) : c N τ f k i ≤ τ := by
  unfold c
  apply div_le_self hτ.le
  nlinarith [sq_nonneg ((iterate N τ f k (i+1) - iterate N τ f k (i-1)) / 2)]

theorem c_pos (k i : ℕ) (hτ : 0 < τ) : 0 < c N τ f k i := by
  unfold c
  positivity

theorem step_abs {cc a b d : ℝ} (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1/2) :
    |(1 - 2 * cc) * a + cc * b + cc * d| ≤ (1 - 2 * cc) * |a| + cc * |b| + cc * |d| := by
  have h1 : 0 ≤ 1 - 2 * cc := by linarith
  calc |(1 - 2 * cc) * a + cc * b + cc * d|
      ≤ |(1 - 2 * cc) * a + cc * b| + |cc * d| := abs_add_le _ _
    _ ≤ |(1 - 2 * cc) * a| + |cc * b| + |cc * d| := by gcongr; exact abs_add_le _ _
    _ = (1 - 2 * cc) * |a| + cc * |b| + cc * |d| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg hc0]

theorem maxp (hN : 0 < N) (hτ : 0 < τ) (hτ2 : τ ≤ 1/2) (K : ℕ) (M : ℝ)
    (hK : ∀ i ≤ N, |e N τ f K i| ≤ M) : ∀ j, ∀ i ≤ N, |e N τ f (K+j) i| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hK 0 (Nat.zero_le _))
  intro j
  induction j with
  | zero => exact hK
  | succ j ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; rw [show K + (j+1) = (K + j) + 1 by ring, e_left N τ f hN]; simpa using hM
    rcases lt_or_eq_of_le hi with hlt | heq
    · rw [show K + (j+1) = (K + j) + 1 by ring, e_succ N τ f _ i h0 hlt]
      have hc0 := (c_pos N τ f (K+j) i hτ).le
      have hc1 := (c_le N τ f (K+j) i hτ).trans hτ2
      refine (step_abs hc0 hc1).trans ?_
      have a1 := ih i hi
      have a2 := ih (i-1) (by omega)
      have a3 := ih (i+1) (by omega)
      have b1 := mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ 1 - 2 * c N τ f (K+j) i)
      have b2 := mul_le_mul_of_nonneg_left a2 hc0
      have b3 := mul_le_mul_of_nonneg_left a3 hc0
      nlinarith
    · rw [heq, show K + (j+1) = (K + j) + 1 by ring, e_right N τ f hN]; simpa using hM

theorem L_bound (hN : 0 < N) (i : ℕ) (hi : i ≤ N) : |L N f i| ≤ 2 * |f 0| + |f N| := by
  unfold L
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (i : ℝ) / N ≤ 1 := by
    rw [div_le_one hNr]; exact_mod_cast hi
  have h0 : 0 ≤ (i : ℝ) / N := by positivity
  have e1 : (i : ℝ) * ((f N - f 0) / N) = ((i : ℝ) / N) * (f N - f 0) := by ring
  rw [e1]
  calc |f 0 + (i : ℝ) / N * (f N - f 0)| ≤ |f 0| + |(i : ℝ) / N * (f N - f 0)| := abs_add_le _ _
    _ = |f 0| + (i : ℝ) / N * |f N - f 0| := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |f 0| + 1 * |f N - f 0| := by gcongr
    _ ≤ 2 * |f 0| + |f N| := by
        have := abs_sub (f N) (f 0)
        linarith

end OMA.P358204

open OMA.S_mo_358204 OMA.P358204 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_358204.main := by
  intro N hN τ hτ hτ2 f
  intro u
  refine ⟨fun k => ends N τ f hN k, fun i hi => ?_⟩
  -- global bound
  set M0 : ℝ := ∑ i ∈ Finset.range (N+1), |e N τ f 0 i| with hM0
  have hM0b : ∀ i ≤ N, |e N τ f 0 i| ≤ M0 := fun i hi =>
    Finset.single_le_sum (f := fun i => |e N τ f 0 i|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hM0n : 0 ≤ M0 := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hglob : ∀ k, ∀ i ≤ N, |e N τ f k i| ≤ M0 := by
    intro k
    have := maxp N τ f hN hτ hτ2 0 M0 hM0b k
    simpa using this
  set B : ℝ := M0 + 2 * |f 0| + |f N| with hB
  have hu : ∀ k, ∀ i ≤ N, |iterate N τ f k i| ≤ B := by
    intro k i hi
    have h1 := hglob k i hi
    have h2 := L_bound N f hN i hi
    have : iterate N τ f k i = e N τ f k i + L N f i := by unfold e; ring
    rw [this]
    calc |e N τ f k i + L N f i| ≤ |e N τ f k i| + |L N f i| := abs_add_le _ _
      _ ≤ B := by rw [hB]; linarith
  set δ : ℝ := τ / (1 + B ^ 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ τ := div_le_self hτ.le (by nlinarith [sq_nonneg B])
  have hcδ : ∀ k i, 0 < i → i < N → δ ≤ c N τ f k i := by
    intro k i h0 hiN
    unfold c
    apply div_le_div_of_nonneg_left hτ.le (by positivity)
    have a1 := hu k (i+1) (by omega)
    have a2 := hu k (i-1) (by omega)
    have hs : |(iterate N τ f k (i+1) - iterate N τ f k (i-1)) / 2| ≤ B := by
      rw [abs_div, abs_two]
      have := abs_sub (iterate N τ f k (i+1)) (iterate N τ f k (i-1))
      linarith
    have hs2 : ((iterate N τ f k (i+1) - iterate N τ f k (i-1)) / 2) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    linarith
  -- contraction
  have hcon : ∀ K M, (∀ i ≤ N, |e N τ f K i| ≤ M) →
      ∀ j, ∀ i ≤ N, i ≤ j → |e N τ f (K+j) i| ≤ M * (1 - δ ^ j) := by
    intro K M hK
    have hM : 0 ≤ M := (abs_nonneg _).trans (hK 0 (Nat.zero_le _))
    have hmax := maxp N τ f hN hτ hτ2 K M hK
    intro j
    induction j with
    | zero =>
      intro i _ hi0
      have : i = 0 := by omega
      subst this
      rw [Nat.add_zero, e_left N τ f hN]
      simp
    | succ j ih =>
      intro i hi hij
      have hδj : δ ^ (j+1) ≤ 1 := pow_le_one₀ hδpos.le (by linarith)
      have hz : 0 ≤ M * (1 - δ ^ (j+1)) := mul_nonneg hM (by linarith)
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [show K + (j+1) = (K + j) + 1 by ring, e_left N τ f hN]; simpa using hz
      rcases lt_or_eq_of_le hi with hlt | heq
      · rw [show K + (j+1) = (K + j) + 1 by ring, e_succ N τ f _ i h0 hlt]
        have hc0 := (c_pos N τ f (K+j) i hτ).le
        have hc1 := (c_le N τ f (K+j) i hτ).trans hτ2
        have hcd := hcδ (K+j) i h0 hlt
        refine (step_abs hc0 hc1).trans ?_
        have a1 := hmax j i hi
        have a2 := ih (i-1) (by omega) (by omega)
        have a3 := hmax j (i+1) (by omega)
        set cc := c N τ f (K+j) i
        have b1 := mul_le_mul_of_nonneg_left a1 (by linarith : (0:ℝ) ≤ 1 - 2 * cc)
        have b2 := mul_le_mul_of_nonneg_left a2 hc0
        have b3 := mul_le_mul_of_nonneg_left a3 hc0
        have hpow : 0 ≤ M * δ ^ j := mul_nonneg hM (pow_nonneg hδpos.le j)
        have key : δ * (M * δ ^ j) ≤ cc * (M * δ ^ j) := mul_le_mul_of_nonneg_right hcd hpow
        have e1 : M * (1 - δ ^ (j+1)) = M - δ * (M * δ ^ j) := by ring
        rw [e1]
        nlinarith
      · rw [heq, show K + (j+1) = (K + j) + 1 by ring, e_right N τ f hN]; simpa using hz
  set ρ : ℝ := 1 - δ ^ N with hρ
  have hρ0 : 0 ≤ ρ := by
    have : δ ^ N ≤ 1 := pow_le_one₀ hδpos.le (by linarith)
    linarith
  have hρ1 : ρ < 1 := by
    have : 0 < δ ^ N := pow_pos hδpos N
    linarith
  have hgeo : ∀ m, ∀ i ≤ N, |e N τ f (m * N) i| ≤ M0 * ρ ^ m := by
    intro m
    induction m with
    | zero => intro i hi; simpa using hM0b i hi
    | succ m ih =>
      intro i hi
      have := hcon (m * N) (M0 * ρ ^ m) ih N i hi hi
      rw [show (m + 1) * N = m * N + N by ring, pow_succ]
      calc |e N τ f (m * N + N) i| ≤ M0 * ρ ^ m * (1 - δ ^ N) := this
        _ = M0 * (ρ ^ m * ρ) := by rw [hρ]; ring
  have hall : ∀ k, |e N τ f k i| ≤ M0 * ρ ^ (k / N) := by
    intro k
    have hk : k = k / N * N + k % N := (Nat.div_add_mod' k N).symm
    have := maxp N τ f hN hτ hτ2 (k / N * N) (M0 * ρ ^ (k / N)) (hgeo (k / N)) (k % N) i hi
    rw [← hk] at this
    exact this
  have hdiv : Tendsto (fun k : ℕ => k / N) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b => ⟨b * N, fun a ha => (Nat.le_div_iff_mul_le hN).2 ha⟩
  have hpow : Tendsto (fun k : ℕ => M0 * ρ ^ (k / N)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hdiv
    simpa using this.const_mul M0
  have he : Tendsto (fun k => e N τ f k i) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hall k) hpow
  have := he.add_const (L N f i)
  simp only [zero_add] at this
  refine this.congr fun k => ?_
  unfold e
  ring
