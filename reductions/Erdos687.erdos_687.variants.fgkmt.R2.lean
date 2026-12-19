import FormalConjectures.ErdosProblems.«687»
import Mathlib

-- Flat 4-hypothesis reduction of Erdos687.erdos_687.variants.fgkmt.
-- Assembles merged reductions R1, R1.H1.R1, R1.H1.R1.H2.R1, R1.H1.R1.H2.R1.H1.R1 and
-- merged proofs R1.H2, R1.H3, R1.H1.R1.H2.R1.H2, R1.H1.R1.H2.R1.H1.R1.H2, R1.H1.R1.H2.R1.H1.R1.H3.
-- Credits to the original authors of the merged components.

namespace OMA.R_Erdos687_erdos_687_variants_fgkmt_R2

open Filter Finset Real

def H1 : Prop :=
  ∀ c : ℝ, 0<c → ∀ᶠ x : ℕ in atTop,
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  let S := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ log X^20 < p)
  let V := (Ioc x ⌊y⌋₊).filter Nat.Prime
  let M := (V.card:ℝ)*(∏ p ∈ S,(1-1/(p:ℝ)))
  0 < ⌊y⌋₊ ∧ 1 < log X^20 ∧ exp ((log ⌊y⌋₊ / log 2)/(log X^20-1)) ≤ 1+1/128 ∧
  128 ≤ M ∧ 60*c*(X*U/log X) ≤ M ∧ M ≤ 100*c*(X*U/log X)

def H2 : Prop :=
  ∀ K : ℝ, 3≤K → ∃ D : ℝ, 0<D ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    ∀ (P V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      P.card ≤ x → U^3 < V.card → V.card ≤ x^100 → 3≤C → C≤K →
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X)) →
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) →
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) →
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2) →
      (∀ q ∈ V, ∀ r ∈ V, q<r →
        (∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => q ∈ e ∧ r ∈ e), w p e) ≤ X^(-3/5:ℝ)) →
      ∃ f : ℕ → Finset ℕ, (∀ p ∈ P, f p = ∅ ∨ f p ∈ E p) ∧
        ((V\P.biUnion f).card:ℝ) ≤ D*V.card/U

def H3 : Prop :=
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
          |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
            (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
        (∑ q ∈ (Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
          C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x))

def H4 : Prop :=
  ∀ c c₁ c₂ C d₁ : ℝ, 0 < c → 0 < c₁ → 0 < c₂ → 0 < C → 0 < d₁ →
    ∀ᶠ x : ℕ in Filter.atTop,
      let X : ℝ := x
      let L := Real.log X
      let U := Real.log L
      let y := c * X * L * Real.log U / U
      let r := ⌊L ^ (1 / 5 : ℝ)⌋₊
      let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
      let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
      let T := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
      (1 / 10 : ℝ) * X / L ≤ (P.card : ℝ) →
      ∀ (B : ℕ) (M : ℕ → ℝ) (H : Finset ℕ) (g : ℝ → ℝ),
        (B = 1 ∨ B.Prime) → (B : ℝ) ≤ Real.exp (c₁ * √L) →
        (∀ q ∈ Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
          |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
            (P.card : ℝ) / (q.totient : ℝ)| ≤ M q) →
        (∑ q ∈ (Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
          C * X * Real.exp (-c₂ * √L) →
        H.card = r → (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2) →
        Measurable g → (∀ u, 0 ≤ g u ∧ g u ≤ 1) → AntitoneOn g (Set.Ici 0) →
        (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) →
        let γ := ∫ u : ℝ, (g u) ^ 2
        let α := ∫ u : ℝ, g u
        (32 * Real.log r)⁻¹ ≤ γ →
        (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ →
        (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ →
        d₁ * Real.log r * γ ≤ α ^ 2 →
        ∃ (w : ℕ → ℤ → ℝ) (A : ℝ), X ^ (-(1 / 20 : ℝ)) ≤ A ∧
          (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ X ^ (1 / 4 : ℝ)) ∧
            |(∑ n ∈ T, w p n) - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A)) ∧
          (∀ q ∈ V,
            let M₂ := (B.totient : ℝ) / (B : ℝ) * (P.card : ℝ) * (L / 10) * (α ^ 2 / γ) * A
            |(∑ p ∈ P, ∑ h ∈ H, w p ((q : ℤ) - (h : ℤ) * p)) - M₂| ≤ (1 / U ^ 4) * M₂)

section Comp_R1
namespace FGKMT_R1
open Filter Finset
private def stepH1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ x : ℕ in atTop, ∃ a b : ℕ → ℕ,
    let y := c * x * Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)
    let z := (x : ℝ) ^ (Real.log (Real.log (Real.log x)) / (4 * Real.log (Real.log x)))
    (((Finset.Ioc x ⌊y⌋₊).filter fun q => q.Prime ∧
        (∀ s ≤ ⌊z⌋₊, s.Prime → Real.log x ^ 20 < s → ¬ (q ≡ a s [MOD s])) ∧
        (∀ p ≤ x, p.Prime → (x : ℝ) / 2 < p → ¬ (q ≡ b p [MOD p]))).card : ℝ) ≤
      C₁ * x / Real.log x
private def stepH2 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    (((Finset.Icc 1 ⌊(x : ℝ) * Real.log x⌋₊).filter fun n : ℕ => ∀ p : ℕ, p ≤ n → p.Prime → p ∣ n →
        (p : ℝ) ≤ (x : ℝ) ^ (Real.log (Real.log (Real.log x)) / (4 * Real.log (Real.log x)))).card
      : ℝ) ≤ x / Real.log x
private def stepH3 : Prop :=
  ∀ A : ℝ, ∃ C : ℕ, ∀ᶠ x : ℕ in atTop,
    A * x / Real.log x ≤ (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ)
lemma cover_of_budget {x X Y : ℕ} (hxX : x ≤ X) (α : ℕ → ℕ)
    (h : ((Icc 1 Y).filter fun m => ∀ p ≤ x, p.Prime → ¬ (m ≡ α p [MOD p])).card ≤
      ((Ioc x X).filter Nat.Prime).card) :
    Green46.IsCoveredByResidues X Y := by
  set S := (Icc 1 Y).filter fun m => ∀ p ≤ x, p.Prime → ¬ (m ≡ α p [MOD p]) with hS
  have hCard : Fintype.card ↥S ≤ ((Ioc x X).filter Nat.Prime).card := by
    simpa only [Fintype.card_coe] using h
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hCard
  have hChoose : ∀ p : ℕ, ∃ b : ℕ, ∀ m : ↥S, e m = p → (m : ℕ) ≡ b [MOD p] := by
    intro p
    by_cases hex : ∃ m : ↥S, e m = p
    · obtain ⟨n, hn⟩ := hex
      refine ⟨n, fun m hm => ?_⟩
      rw [e.injective (hm.trans hn.symm)]
    · exact ⟨0, fun m hm => (hex ⟨m, hm⟩).elim⟩
  choose β hβ using hChoose
  refine ⟨fun p => if p ≤ x then α p else β p, fun m hm => ?_⟩
  by_cases hs : m ∈ S
  · let r : ↥S := ⟨m, hs⟩
    have hp : e r ∈ (Ioc x X).filter Nat.Prime := he ⟨r, rfl⟩
    obtain ⟨hp, hpPrime⟩ := mem_filter.mp hp
    obtain ⟨hpLower, hpUpper⟩ := mem_Ioc.mp hp
    exact ⟨e r, hpUpper, hpPrime, by
      simpa only [if_neg (not_le_of_gt hpLower)] using hβ (e r) r rfl⟩
  · have hmHit : ¬ ∀ p ≤ x, p.Prime → ¬ (m ≡ α p [MOD p]) :=
      fun hAvoid => hs (mem_filter.mpr ⟨hm, hAvoid⟩)
    push Not at hmHit
    obtain ⟨p, hp, hpPrime, hCongr⟩ := hmHit
    exact ⟨p, hp.trans hxX, hpPrime, by simpa only [if_pos hp] using hCongr⟩
lemma shift_modEq {m x a p : ℕ} (hp : 1 ≤ p) (h : m + x ≡ a [MOD p]) :
    m ≡ a + x * (p - 1) [MOD p] := by
  have h1 : m + x + x * (p - 1) ≡ a + x * (p - 1) [MOD p] := Nat.ModEq.add_right _ h
  have h2 : m + x + x * (p - 1) = m + p * x := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have h3 : m + p * x ≡ m [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  rw [h2] at h1
  exact h3.symm.trans h1
lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at h
  linarith [Real.sqrt_nonneg t]
lemma covered_eventually (h1 : stepH1) (h2 : stepH2) (h3 : stepH3) : ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, 0 < D ∧
    ∀ᶠ x : ℕ in atTop, Green46.IsCoveredByResidues (D * x)
      (⌊c * x * Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)⌋₊ - x) := by
  classical
  obtain ⟨c, hc, C₁, hC₁, hev1⟩ := h1
  obtain ⟨C, hev3⟩ := h3 (C₁ + 1)
  refine ⟨c, hc, C + 1, by omega, ?_⟩
  have hx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hx
  have hl2 : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  have h20 : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ^ 20 ≤ (x : ℝ) / 4 := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 20)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [hx.eventually h, hx.eventually_ge_atTop 1] with x hb hx1
    have hlog0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg hx1
    simp only [id, norm_pow, Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (show (0 : ℝ) ≤ x by linarith)] at hb
    linarith
  filter_upwards [hev1, h2, hev3, h20, hl.eventually_ge_atTop 2,
    hl2.eventually_ge_atTop (4 * c ^ 2 + 1), hx.eventually_ge_atTop 5] with
    x hx1 hsm hpr hx20 hlx hl2x hx5
  obtain ⟨a, b, hab⟩ := hx1
  dsimp only at hab hsm
  set L2 := Real.log (Real.log (x : ℝ)) with hL2
  set L3 := Real.log L2 with hL3
  set y := c * x * Real.log x * L3 / L2 with hy
  set z := (x : ℝ) ^ (L3 / (4 * L2)) with hz
  have hxR : (5 : ℝ) ≤ x := hx5
  have hlpos : 0 < Real.log (x : ℝ) := by linarith
  have hL2pos : 0 < L2 := by nlinarith [sq_nonneg c]
  have hL3nn : 0 ≤ L3 := Real.log_nonneg (by nlinarith [sq_nonneg c])
  have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg _))
    hlpos.le) hL3nn) hL2pos.le
  have hyle : y ≤ (x : ℝ) * Real.log x := by
    have hL3le : c * L3 ≤ L2 := by
      have h1 : L3 ≤ 2 * Real.sqrt L2 := log_le_two_sqrt hL2pos
      have h2 : 2 * c ≤ Real.sqrt L2 := by
        rw [show 2 * c = Real.sqrt ((2 * c) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have h3 : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2pos.le
      nlinarith [Real.sqrt_nonneg L2]
    rw [hy, div_le_iff₀ hL2pos]
    have hxl : 0 ≤ (x : ℝ) * Real.log x := by positivity
    nlinarith
  have hzsq : z ≤ Real.sqrt x := by
    rw [hz, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have : L3 ≤ L2 := by linarith [Real.log_le_sub_one_of_pos hL2pos]
    linarith
  have hsqx : Real.sqrt x < (x : ℝ) / 2 := by
    have hs2 : 2 < Real.sqrt x := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ x by linarith)
    nlinarith
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hzx2 : z < (x : ℝ) / 2 := lt_of_le_of_lt hzsq hsqx
  have hfz : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz0
  let a' : ℕ → ℕ := fun p =>
    if p ≤ ⌊z⌋₊ ∧ Real.log x ^ 20 < p then a p else if (x : ℝ) / 2 < p then b p else 0
  apply cover_of_budget (show x ≤ (C + 1) * x by nlinarith) (fun p => a' p + x * (p - 1))
  beta_reduce
  set T := (Icc 1 (⌊y⌋₊ - x)).filter
    fun m => ∀ p ≤ x, p.Prime → ¬ (m ≡ a' p + x * (p - 1) [MOD p]) with hT
  set Sm := (Finset.Icc 1 ⌊(x : ℝ) * Real.log x⌋₊).filter fun n : ℕ => ∀ p : ℕ, p ≤ n → p.Prime → p ∣ n →
    (p : ℝ) ≤ z with hSm
  set QS := (Finset.Ioc x ⌊y⌋₊).filter fun q => q.Prime ∧
    (∀ s ≤ ⌊z⌋₊, s.Prime → Real.log x ^ 20 < s → ¬ (q ≡ a s [MOD s])) ∧
    (∀ p ≤ x, p.Prime → (x : ℝ) / 2 < p → ¬ (q ≡ b p [MOD p])) with hQS
  have hTle : T.card ≤ (Sm ∪ QS).card := by
    apply card_le_card_of_injOn (fun m => m + x)
    · intro m hm
      simp only [Finset.mem_coe] at hm ⊢
      beta_reduce
      rw [hT, mem_filter, mem_Icc] at hm
      obtain ⟨⟨hm1, hm2⟩, hmS⟩ := hm
      have hsurv : ∀ p ≤ x, p.Prime → ¬ (m + x ≡ a' p [MOD p]) :=
        fun p hp hpp hcong => hmS p hp hpp (shift_modEq hpp.one_lt.le hcong)
      have hnx : x < m + x := by omega
      have hny : m + x ≤ ⌊y⌋₊ := by omega
      have hnyR : ((m + x : ℕ) : ℝ) ≤ y := le_trans (Nat.cast_le.mpr hny) (Nat.floor_le hy0)
      by_cases hsmooth : ∀ q : ℕ, q ≤ m + x → q.Prime → q ∣ m + x → (q : ℝ) ≤ z
      · apply mem_union_left
        rw [hSm, mem_filter, mem_Icc]
        exact ⟨⟨by omega, hny.trans (Nat.floor_le_floor hyle)⟩, hsmooth⟩
      · apply mem_union_right
        push Not at hsmooth
        obtain ⟨q, hqn, hqp, hqd, hqz⟩ := hsmooth
        have hqfz : ¬ q ≤ ⌊z⌋₊ := fun h => by
          have : (q : ℝ) ≤ ⌊z⌋₊ := Nat.cast_le.mpr h
          linarith
        have hqx2 : (x : ℝ) / 2 < q := by
          by_contra hle
          push Not at hle
          have hqx : q ≤ x := by
            have : (q : ℝ) ≤ x := by linarith
            exact_mod_cast this
          have ha' : a' q = 0 := by
            simp only [a']
            rw [if_neg (fun h => hqfz h.1), if_neg (not_lt.mpr hle)]
          exact hsurv q hqx hqp (by rw [ha']; exact Nat.modEq_zero_iff_dvd.mpr hqd)
        obtain ⟨k, hk⟩ := hqd
        have hk1 : k = 1 := by
          by_contra hk1
          obtain ⟨r, hrp, hrk⟩ := Nat.exists_prime_and_dvd hk1
          have hrn : r ∣ m + x := hk ▸ Dvd.dvd.mul_left hrk q
          have hr20 : Real.log x ^ 20 < r := by
            by_contra hle
            push Not at hle
            have hrx : r ≤ x := by
              have : (r : ℝ) ≤ x := by linarith
              exact_mod_cast this
            have ha' : a' r = 0 := by
              simp only [a']
              rw [if_neg (fun h => absurd h.2 (not_lt.mpr hle)), if_neg (by
                push_neg; linarith)]
            exact hsurv r hrx hrp (by rw [ha']; exact Nat.modEq_zero_iff_dvd.mpr hrn)
          have hkpos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with h0 | h0
            · rw [h0, mul_zero] at hk; omega
            · exact h0
          have hkr : (r : ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_of_dvd hkpos hrk)
          have hnqk : ((m + x : ℕ) : ℝ) = (q : ℝ) * k := by exact_mod_cast hk
          have hbig : (x : ℝ) / 2 * Real.log x ^ 20 < (q : ℝ) * k := by
            apply mul_lt_mul'' hqx2 (by linarith) (by positivity) (by positivity)
          have hl19 : 2 ≤ Real.log x ^ 19 := by
            calc (2 : ℝ) ≤ 2 ^ 19 := by norm_num
              _ ≤ Real.log x ^ 19 := pow_le_pow_left₀ (by norm_num) hlx 19
          have hxl : (x : ℝ) * Real.log x ≤ (x : ℝ) / 2 * Real.log x ^ 20 := by
            have : (x : ℝ) / 2 * Real.log x ^ 20 = (x : ℝ) * Real.log x * (Real.log x ^ 19 / 2) := by
              ring
            rw [this]
            have h0 : 0 ≤ (x : ℝ) * Real.log x := by positivity
            nlinarith
          linarith
        rw [hk1, mul_one] at hk
        rw [hQS, mem_filter, mem_Ioc]
        refine ⟨⟨hnx, hny⟩, hk ▸ hqp, fun s hs hsp hs20 => ?_, fun p hp hpp hpx => ?_⟩
        · have hsx : s ≤ x := by
            have : (s : ℝ) ≤ x := by
              have : (s : ℝ) ≤ ⌊z⌋₊ := Nat.cast_le.mpr hs
              linarith
            exact_mod_cast this
          have ha' : a' s = a s := by
            simp only [a']
            rw [if_pos ⟨hs, hs20⟩]
          rw [← ha']
          exact hsurv s hsx hsp
        · have hpz : ¬ p ≤ ⌊z⌋₊ := fun h => by
            have : (p : ℝ) ≤ ⌊z⌋₊ := Nat.cast_le.mpr h
            linarith
          have ha' : a' p = b p := by
            simp only [a']
            rw [if_neg (fun h => hpz h.1), if_pos hpx]
          rw [← ha']
          exact hsurv p hp hpp
    · intro m _ n _ hmn
      simp only at hmn
      omega
  have hpr' : ((Finset.Ioc x (C * x)).filter Nat.Prime).card ≤
      ((Finset.Ioc x ((C + 1) * x)).filter Nat.Prime).card := by
    apply card_le_card
    intro p hp
    rw [mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (by nlinarith)⟩, hp.2⟩
  have hfinal : (T.card : ℝ) ≤ (((Finset.Ioc x ((C + 1) * x)).filter Nat.Prime).card : ℝ) := by
    have e1 : (T.card : ℝ) ≤ ((Sm ∪ QS).card : ℝ) := by exact_mod_cast hTle
    have e2 : ((Sm ∪ QS).card : ℝ) ≤ (Sm.card : ℝ) + (QS.card : ℝ) := by
      exact_mod_cast card_union_le Sm QS
    have e3 : (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ) ≤
        (((Finset.Ioc x ((C + 1) * x)).filter Nat.Prime).card : ℝ) := by exact_mod_cast hpr'
    have e4 : (C₁ + 1) * (x : ℝ) / Real.log x = C₁ * x / Real.log x + x / Real.log x := by ring
    linarith
  exact_mod_cast hfinal
lemma four_le_y {c : ℝ} (hc : 0 < c) {x : ℕ} (hx : 1 ≤ x)
    (hl : 64 / c ^ 2 ≤ Real.log (x : ℝ)) (hl' : 3 ≤ Real.log (x : ℝ))
    (hl3 : 1 ≤ Real.log (Real.log (Real.log (x : ℝ)))) :
    4 * (x : ℝ) ≤
      c * x * Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x) := by
  set L := Real.log (x : ℝ)
  set L2 := Real.log L
  set L3 := Real.log L2
  have hLpos : 0 < L := by linarith
  have hL2pos : 0 < L2 := Real.log_pos (by linarith)
  have hsq : 8 / c ≤ Real.sqrt L := by
    rw [show 8 / c = Real.sqrt ((8 / c) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [div_pow]
    have : (8 : ℝ) ^ 2 = 64 := by norm_num
    rw [this]
    exact hl
  have hL2le : L2 ≤ 2 * Real.sqrt L := log_le_two_sqrt hLpos
  have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hcs : 8 ≤ c * Real.sqrt L := by
    rw [div_le_iff₀ hc] at hsq
    linarith
  rw [le_div_iff₀ hL2pos]
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have key : 4 * L2 ≤ c * L * L3 := by
    have hcL : 0 ≤ c * L := mul_nonneg hc.le hLpos.le
    have h1 : c * L ≤ c * L * L3 := by
      calc c * L = c * L * 1 := by ring
        _ ≤ c * L * L3 := mul_le_mul_of_nonneg_left hl3 hcL
    have h2 : 4 * L2 ≤ 8 * Real.sqrt L := by linarith
    have h3 : 8 * Real.sqrt L ≤ c * Real.sqrt L * Real.sqrt L := by
      nlinarith [Real.sqrt_nonneg L]
    have h4 : c * Real.sqrt L * Real.sqrt L = c * L := by rw [mul_assoc, hss]
    linarith
  have : 4 * (x : ℝ) * L2 = (x : ℝ) * (4 * L2) := by ring
  rw [this]
  have : c * (x : ℝ) * L * L3 = (x : ℝ) * (c * L * L3) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left key hx0
lemma real_compare {c D N x LN Lx L2N L2x L3N L3x : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hN : 0 ≤ N) (hx : N / (2 * D) ≤ x) (hLN : 0 ≤ LN) (hLx : LN / 2 ≤ Lx)
    (hL3N : 0 ≤ L3N) (hL3x : L3N / 2 ≤ L3x) (hL2x : 0 < L2x) (hL2 : L2x ≤ L2N) :
    N * LN * L3N / L2N ≤ 8 * D / c * (c * x * Lx * L3x / L2x) := by
  have hL2N : 0 < L2N := lt_of_lt_of_le hL2x hL2
  have hcne := hc.ne'
  have hDne := hD.ne'
  have hL2Nne := hL2N.ne'
  have hND : 0 ≤ N / (2 * D) := div_nonneg hN (by linarith)
  have hx0 : 0 ≤ x := le_trans hND hx
  have hLx0 : 0 ≤ Lx := le_trans (by linarith) hLx
  have hL3x0 : 0 ≤ L3x := le_trans (by linarith) hL3x
  have e : N * LN * L3N / L2N = 8 * D / c * (c * (N / (2 * D)) * (LN / 2) * (L3N / 2) / L2N) := by
    field_simp
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) hc.le)
  have hnum : c * (N / (2 * D)) * (LN / 2) * (L3N / 2) ≤ c * x * Lx * L3x := by
    have h1 : c * (N / (2 * D)) ≤ c * x := mul_le_mul_of_nonneg_left hx hc.le
    have h2 : c * (N / (2 * D)) * (LN / 2) ≤ c * x * Lx :=
      mul_le_mul h1 hLx (by linarith) (mul_nonneg hc.le hx0)
    exact mul_le_mul h2 hL3x (by linarith) (mul_nonneg (mul_nonneg hc.le hx0) hLx0)
  calc c * (N / (2 * D)) * (LN / 2) * (L3N / 2) / L2N
      ≤ c * x * Lx * L3x / L2N := div_le_div_of_nonneg_right hnum hL2N.le
    _ ≤ c * x * Lx * L3x / L2x :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg hc.le hx0) hLx0) hL3x0)
          hL2x hL2
private theorem r1_main : stepH1 → stepH2 → stepH3 → type_of% @Erdos687.erdos_687.variants.fgkmt := by
  intro h1 h2 h3
  obtain ⟨c, hc, D, hD, hcov⟩ := covered_eventually h1 h2 h3
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp hcov
  have hx : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hx
  have hl2 : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  have hl3 : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl2
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp
    ((hl.eventually_ge_atTop (max (64 / c ^ 2) 3)).and (hl3.eventually_ge_atTop 1))
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  refine Asymptotics.IsBigO.of_bound (16 * D / c) ?_
  filter_upwards [eventually_ge_atTop (D * (x₀ + x₁ + 2) + 4 * D ^ 2),
    hl.eventually_ge_atTop 3, hl2.eventually_ge_atTop 2, hl3.eventually_ge_atTop 2] with
    N hN hN1 hN2 hN3
  set x := N / D with hxdef
  have hDx : D * x ≤ N := Nat.mul_div_le N D
  have hNlt : N < D * (x + 1) := by
    have h1 := Nat.div_add_mod N D
    have h2 := Nat.mod_lt N hD
    rw [Nat.mul_add, Nat.mul_one]
    generalize D * x = t at h1 ⊢
    omega
  have hxge : x₀ + x₁ + 2 ≤ x := by
    rw [hxdef, Nat.le_div_iff_mul_le hD]
    nlinarith
  have hxN : x ≤ N := Nat.div_le_self N D
  have hcovx := hx₀ x (by omega)
  set k := ⌊c * x * Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x)⌋₊ - x
    with hk
  have hcovN : Green46.IsCoveredByResidues N k := by
    obtain ⟨α, hα⟩ := hcovx
    exact ⟨α, fun m hm => by
      obtain ⟨p, hp, hpp, hpm⟩ := hα m hm
      exact ⟨p, hp.trans hDx, hpp, hpm⟩⟩
  have hkY : k ≤ Erdos687.Y N :=
    le_csSup ⟨primorial N, fun _ hh => (Erdos687.lt_primorial_of_isCoveredByResidues hh).le⟩ hcovN
  obtain ⟨hlx, hl3x⟩ := hx₁ x (by omega)
  have hx1 : 1 ≤ x := by omega
  have hy4 := four_le_y hc hx1 (le_trans (le_max_left _ _) hlx)
    (le_trans (le_max_right _ _) hlx) hl3x
  set yx := c * x * Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x) with hyx
  have hxR1 : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hkR : yx / 2 ≤ (k : ℝ) := by
    have hfl := Nat.lt_floor_add_one yx
    have hxle : x ≤ ⌊yx⌋₊ := by
      apply Nat.le_floor
      linarith
    rw [hk, Nat.cast_sub hxle]
    linarith
  have hYR : (k : ℝ) ≤ (Erdos687.Y N : ℝ) := by exact_mod_cast hkY
  have hNR : (4 * (D : ℝ) ^ 2) ≤ N := by
    have : 4 * D ^ 2 ≤ N := le_trans (Nat.le_add_left _ _) hN
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by nlinarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hxNR : (x : ℝ) ≤ N := by exact_mod_cast hxN
  have hxlow : (N : ℝ) / (2 * D) ≤ x := by
    have h1 : (N : ℝ) < D * (x + 1) := by exact_mod_cast hNlt
    rw [div_le_iff₀ (by positivity)]
    have h2 : (D : ℝ) * 2 ≤ D * x := by
      have : (2 : ℝ) ≤ x := by
        have : 2 ≤ x := by omega
        exact_mod_cast this
      nlinarith
    nlinarith
  have hsqrtN : Real.sqrt N ≤ x := by
    have h2D : 2 * (D : ℝ) ≤ Real.sqrt N := by
      rw [show 2 * (D : ℝ) = Real.sqrt ((2 * D) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hs := Real.mul_self_sqrt hNpos.le
    have hsp : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    rw [div_le_iff₀ (by positivity)] at hxlow
    nlinarith
  have hLxN : Real.log N / 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.sqrt_pos.mpr hNpos) hsqrtN
    rwa [Real.log_sqrt hNpos.le] at this
  set LN := Real.log (N : ℝ)
  set L2N := Real.log LN
  set L3N := Real.log L2N
  have hL2Npos : 0 < L2N := by linarith
  have hLNpos : 0 < LN := by linarith
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLx2pos : 0 < LN / 2 := by positivity
  have hL2x : L2N / 2 ≤ Real.log (Real.log x) := by
    have h1 := Real.log_le_log hLx2pos hLxN
    rw [Real.log_div hLNpos.ne' (by norm_num)] at h1
    linarith
  have hL2xpos : 0 < Real.log (Real.log x) := by linarith
  have hL2xle : Real.log (Real.log x) ≤ L2N := by
    apply Real.log_le_log (by linarith) (Real.log_le_log hxpos hxNR)
  have hL3x : L3N / 2 ≤ Real.log (Real.log (Real.log x)) := by
    have h1 := Real.log_le_log (by positivity) hL2x
    rw [Real.log_div hL2Npos.ne' (by norm_num)] at h1
    linarith
  have hcmp := real_compare hc hDR hNpos.le hxlow hLNpos.le hLxN (by linarith) hL3x hL2xpos
    hL2xle
  have hf0 : 0 ≤ (N : ℝ) * LN * L3N / L2N :=
    div_nonneg (mul_nonneg (mul_nonneg hNpos.le hLNpos.le) (by linarith)) hL2Npos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0,
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc (N : ℝ) * LN * L3N / L2N ≤ 8 * D / c * yx := hcmp
    _ ≤ 8 * D / c * (2 * (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) hc.le)
        linarith
    _ = 16 * D / c * (k : ℝ) := by ring
    _ ≤ 16 * D / c * (Erdos687.Y N : ℝ) :=
        mul_le_mul_of_nonneg_left hYR (div_nonneg (by positivity) hc.le)
end FGKMT_R1

end Comp_R1

section Comp_R1_H2
namespace LongGapsBetweenPrimes
noncomputable section
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, Real.log p / p) ≤ Real.log N + Real.log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * Real.log p) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then Real.log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, Real.log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (Real.log p / p) - Real.log p =
        ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith
private def eulerProduct (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹
private def natPowerHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma sum_smooth_le_eulerProduct {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ (-σ)) ≤ eulerProduct N σ := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖natPowerHom σ p‖ < 1 := by
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
  have hsum :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := natPowerHom σ) hprime (N + 1)).2
  rw [← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum
theorem tsum_succ_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hexp : -σ < -1 := neg_lt_neg hσ
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num))
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num), Nat.cast_one, Real.one_rpow,
    show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq] at htail
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hexp)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  apply add_le_add le_rfl
  simpa only [Nat.cast_add, Nat.cast_one] using htail
lemma eulerProduct_le_zeta_bound {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    eulerProduct N σ ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have ht := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-σ))
    ((N + 1).smoothNumbers) (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) hs
  have hseries := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := natPowerHom σ) (fun {p} hp => by
      change ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
        (by linarith)) (N + 1)).2
  change HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ (-σ))
    (eulerProduct N σ) at hseries
  rw [hseries.tsum_eq] at ht
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add] at ht
  simp only [Nat.cast_add, Nat.cast_one] at ht
  exact ht.trans (tsum_succ_rpow_le hσ)
lemma euler_factor_comparison {p r : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r) :
    (1 - p ^ (-(1 : ℝ)))⁻¹ ≤
      (1 - p ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hden : 0 < 1 - p ^ (-(1 + r)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hlog : 0 ≤ r * Real.log p := mul_nonneg hr (Real.log_pos hp1).le
  have hpow : 1 - p ^ (-r) ≤ r * Real.log p := by
    rw [Real.rpow_def_of_pos hp0]
    have h := Real.add_one_le_exp (Real.log p * -r)
    nlinarith
  rw [Real.rpow_neg_one, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  rw [← div_eq_inv_mul]
  calc
    (1 - p ^ (-(1 + r))) / (1 - p⁻¹) =
        1 + (1 - p ^ (-r)) / (p - 1) := by
      rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one]
      field_simp
      ring
    _ ≤ 1 + (r * Real.log p) / (p - 1) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hpow hpm.le)
    _ ≤ 1 + 2 * r * Real.log p / p := by
      apply add_le_add le_rfl
      apply (div_le_div_iff₀ hpm hp0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlog]
    _ ≤ Real.exp (2 * r * Real.log p / p) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * r * Real.log p / p)
theorem eulerProduct_comparison (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    eulerProduct N 1 ≤ eulerProduct N (1 + r) *
      Real.exp (2 * r * ∑ p ∈ N.primesLE, Real.log p / p) := by
  unfold eulerProduct
  calc
    _ ≤ ∏ p ∈ N.primesLE,
        (1 - (p : ℝ) ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
      apply Finset.prod_le_prod
      · intro p hp
        apply inv_nonneg.mpr
        apply sub_nonneg.mpr
        exact (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
          (by norm_num : -(1 : ℝ) < 0)).le
      · intro p hp
        exact euler_factor_comparison
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) hr
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
theorem eulerProduct_one_le {N : ℕ} (hN : 2 ≤ N) :
    eulerProduct N 1 ≤ Real.exp 6 * (1 + Real.log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log N := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)
  have hsum : (∑ p ∈ N.primesLE, Real.log p / p) ≤ 3 * Real.log N := by
    linarith [sum_prime_log_div_le (by omega : 1 ≤ N)]
  have hcost : 2 * (Real.log N)⁻¹ * (∑ p ∈ N.primesLE, Real.log p / p) ≤ 6 := by
    calc
      _ ≤ 2 * (Real.log N)⁻¹ * (3 * Real.log N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6 := by field_simp; norm_num
  have hzeta : eulerProduct N (1 + (Real.log N)⁻¹) ≤ 1 + Real.log N := by
    simpa using eulerProduct_le_zeta_bound
      (lt_add_of_pos_right 1 (inv_pos.mpr hlog)) N
  calc
    _ ≤ eulerProduct N (1 + (Real.log N)⁻¹) *
        Real.exp (2 * (Real.log N)⁻¹ * ∑ p ∈ N.primesLE, Real.log p / p) :=
      eulerProduct_comparison N (inv_nonneg.mpr hlog.le)
    _ ≤ (1 + Real.log N) * Real.exp 6 :=
      mul_le_mul hzeta (Real.exp_le_exp.mpr hcost) (Real.exp_nonneg _) (by positivity)
    _ = _ := mul_comm _ _
lemma eulerProduct_pos (N : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < eulerProduct N σ := by
  apply Finset.prod_pos
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)))
private def smoothEulerConstant : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
lemma smoothEulerConstant_pos : 0 < smoothEulerConstant := by
  exact inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))
lemma euler_factor_left_comparison {p t : ℝ} (hp : 2 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (1 - p ^ (-(1 - t)))⁻¹ ≤ (1 - p ^ (-(1 : ℝ)))⁻¹ *
      Real.exp (smoothEulerConstant * (p ^ t - 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpow : p ^ (-(1 - t)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ p ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)
  have hcden : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hden : 0 < 1 - p ^ (-(1 - t)) := by linarith
  have hnum : 0 ≤ p ^ t - 1 := sub_nonneg.mpr (Real.one_le_rpow hp1 ht)
  have hsplit : p ^ (-(1 - t)) = p ^ t / p := by
    rw [show -(1 - t) = t + -1 by ring, Real.rpow_add hp0, Real.rpow_neg_one,
      div_eq_mul_inv]
  have he : (1 - p⁻¹) * (1 - p ^ (-(1 - t)))⁻¹ =
      1 + ((p ^ t - 1) / p) / (1 - p ^ (-(1 - t))) := by
    have hpt : p ^ t < p := (div_lt_one hp0).mp (by rw [← hsplit]; linarith)
    rw [hsplit]
    field_simp [ne_of_gt hp0, ne_of_gt (sub_pos.mpr hpt)]
    ring
  have hratio : (1 - p⁻¹) * (1 - p ^ (-(1 - t)))⁻¹ ≤
      Real.exp (smoothEulerConstant * (p ^ t - 1) / p) := by
    rw [he]
    calc
      _ ≤ 1 + ((p ^ t - 1) / p) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
        exact add_le_add le_rfl
          (div_le_div_of_nonneg_left (div_nonneg hnum hp0.le) hcden (by linarith))
      _ = 1 + smoothEulerConstant * (p ^ t - 1) / p := by
        unfold smoothEulerConstant
        ring
      _ ≤ _ := by simpa only [add_comm] using
        Real.add_one_le_exp (smoothEulerConstant * (p ^ t - 1) / p)
  rw [Real.rpow_neg_one, inv_mul_eq_div]
  apply (le_div_iff₀ (show 0 < 1 - p⁻¹ by
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))).mpr
  simpa only [mul_comm] using hratio
lemma eulerProduct_left_comparison (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    eulerProduct N (1 - t) ≤ eulerProduct N 1 *
      Real.exp (smoothEulerConstant * ∑ p ∈ N.primesLE, ((p : ℝ) ^ t - 1) / p) := by
  unfold eulerProduct
  calc
    _ ≤ ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ *
        Real.exp (smoothEulerConstant * ((p : ℝ) ^ t - 1) / p) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)).le)
      · intro p hp
        exact euler_factor_left_comparison
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) ht ht'
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
lemma rpow_secant_log {p z t : ℝ} (hp : 1 ≤ p) (hpz : p ≤ z) (hz : 1 < z)
    (ht : 0 ≤ t) : p ^ t - 1 ≤ (Real.log p / Real.log z) * (Real.exp (t * Real.log z) - 1) := by
  rcases ht.eq_or_lt with rfl | _
  · simp
  have hlogz := Real.log_pos hz
  have hratio : Real.log p / Real.log z ≤ 1 :=
    (div_le_one hlogz).mpr (Real.log_le_log (zero_lt_one.trans_le hp) hpz)
  have h := convexOn_exp.2 (Set.mem_univ (t * Real.log z)) (Set.mem_univ 0)
    (div_nonneg (Real.log_nonneg hp) hlogz.le) (sub_nonneg.mpr hratio)
    (show Real.log p / Real.log z + (1 - Real.log p / Real.log z) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have harg : Real.log p / Real.log z * (t * Real.log z) = Real.log p * t := by
    field_simp
  rw [harg, ← Real.rpow_def_of_pos (zero_lt_one.trans_le hp)] at h
  linarith
lemma eulerProduct_left_bound {N : ℕ} {z t : ℝ} (hN : 2 ≤ N) (hNz : (N : ℝ) ≤ z)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    eulerProduct N (1 - t) ≤ eulerProduct N 1 *
      Real.exp (3 * smoothEulerConstant * Real.exp (t * Real.log z)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : 1 < z := by linarith
  have hlogz := Real.log_pos hz
  have hlogN : Real.log N ≤ Real.log z :=
    Real.log_le_log (by linarith) hNz
  have hlog4 : Real.log 4 ≤ 2 * Real.log z := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ z ^ 2 by nlinarith)
  have hlogs : (∑ p ∈ N.primesLE, Real.log p / p) ≤ 3 * Real.log z := by
    linarith [sum_prime_log_div_le (by omega : 1 ≤ N)]
  have hsum : (∑ p ∈ N.primesLE, ((p : ℝ) ^ t - 1) / p) ≤
      3 * Real.exp (t * Real.log z) := by
    calc
      _ ≤ ∑ p ∈ N.primesLE,
          (Real.log p / p) * (Real.exp (t * Real.log z) / Real.log z) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.mp hp
        calc
          _ ≤ (Real.log p / Real.log z) * (Real.exp (t * Real.log z) - 1) / p :=
            div_le_div_of_nonneg_right
              (rpow_secant_log (by exact_mod_cast hp.one_lt.le)
                ((by exact_mod_cast hpN : (p : ℝ) ≤ N).trans hNz) hz ht)
              (Nat.cast_nonneg p)
          _ ≤ (Real.log p / Real.log z) * Real.exp (t * Real.log z) / p := by
            gcongr
            exact sub_le_self _ zero_le_one
          _ = _ := by ring
      _ = (∑ p ∈ N.primesLE, Real.log p / p) *
          (Real.exp (t * Real.log z) / Real.log z) := (Finset.sum_mul ..).symm
      _ ≤ (3 * Real.log z) * (Real.exp (t * Real.log z) / Real.log z) :=
        mul_le_mul_of_nonneg_right hlogs (by positivity)
      _ = 3 * Real.exp (t * Real.log z) := by field_simp
  apply (eulerProduct_left_comparison N ht ht').trans
  apply mul_le_mul_of_nonneg_left _ (eulerProduct_pos N (by norm_num)).le
  apply Real.exp_le_exp.mpr
  simpa [mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum smoothEulerConstant_pos.le
lemma smooth_count_rankin {N H : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 H)
    (hsmooth : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (S.card : ℝ) ≤ (H : ℝ) ^ σ * eulerProduct N σ := by
  have hsum := sum_smooth_le_eulerProduct hσ S hsmooth
  have hpoint (n : ℕ) (hn : n ∈ S) : (1 : ℝ) ≤ (H : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
    have hnI := Finset.mem_Icc.mp (hS hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnH : (n : ℝ) ≤ H := by exact_mod_cast hnI.2
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hn0 σ)).mpr
      (by simpa only [one_mul] using Real.rpow_le_rpow hn0.le hnH hσ.le)
  calc
    (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ S, (H : ℝ) ^ σ * (n : ℝ) ^ (-σ) := Finset.sum_le_sum hpoint
    _ = (H : ℝ) ^ σ * ∑ n ∈ S, (n : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg H) σ)
end
end LongGapsBetweenPrimes
open Real Filter LongGapsBetweenPrimes
namespace GreenSmooth
private lemma count_at_cutoff (x : ℕ)
    (hx : 2 ≤ (x : ℝ)) (hL : 2 ≤ log x)
    (hM : 32 ≤ log (log x)) (hK : 1 ≤ log (log (log x)))
    (hslow : 8 * log (log x) ≤ log x)
    (hcost : 12 * smoothEulerConstant ≤ exp (log (log (log x)) / 8)) :
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x * log x ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          (p : ℝ) ≤ (x : ℝ) ^ (log (log (log x)) / (4 * log (log x)))}.ncard : ℝ)
      ≤ (x : ℝ) / log x := by
  classical
  let L := log x
  let M := log L
  let K := log M
  let t := (7 / 2 : ℝ) * M / L
  let z := (x : ℝ) ^ (K / (4 * M))
  let N := ⌊z⌋₊
  let H := ⌊(x : ℝ) * L⌋₊
  let S := (Finset.Icc 1 H).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z
  change 2 ≤ L at hL
  change 32 ≤ M at hM
  change 1 ≤ K at hK
  change 8 * M ≤ L at hslow
  change 12 * smoothEulerConstant ≤ exp (K / 8) at hcost
  have hx0 : 0 < (x : ℝ) := by linarith
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < M := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1/2 := by dsimp [t]; apply (div_le_iff₀ hL0).mpr; linarith
  have heL : exp M = L := exp_log hL0
  have heM : exp K = M := exp_log hM0
  have hlogz : log z = L * (K / (4 * M)) := by
    exact (log_rpow hx0 _).trans (mul_comm _ _)
  have hKle : K ≤ M := (log_le_sub_one_of_pos hM0).trans (by linarith)
  have hlogzL : log z ≤ L := by
    rw [hlogz]; apply mul_le_of_le_one_right hL0.le
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hzpos : 0 < z := rpow_pos_of_pos hx0 _
  have hz2 : 2 ≤ z := by
    have hzlog : 2 ≤ log z := by
      rw [hlogz, ← mul_div_assoc]; apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hK hL0.le]
    linarith [log_le_sub_one_of_pos hzpos]
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hz2)
  have hNz : (N : ℝ) ≤ z := Nat.floor_le hzpos.le
  have hlogN : log N ≤ L :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNz).trans hlogzL
  have hshift : t * log z = (7/8 : ℝ) * K := by
    rw [hlogz]; dsimp [t]; field_simp; ring
  have hsmall : 3 * smoothEulerConstant * exp (t * log z) ≤ M / 4 := by
    have h := mul_le_mul_of_nonneg_right hcost (exp_pos ((7/8 : ℝ) * K)).le
    rw [← exp_add, show K / 8 + (7/8 : ℝ) * K = K by ring, heM] at h
    rw [hshift]; linarith
  have hEulerOne : eulerProduct N 1 ≤ exp (5/4 * M) := by
    calc
      _ ≤ exp 6 * (1 + log N) := eulerProduct_one_le hN
      _ ≤ exp 6 * (2 * L) := by gcongr <;> linarith
      _ ≤ exp 6 * (exp 1 * exp M) := by
        rw [heL]; gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = exp (6 + (1 + M)) := by rw [exp_add, exp_add]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hEuler : eulerProduct N (1 - t) ≤ exp (3 / 2 * M) := by
    calc
      _ ≤ eulerProduct N 1 * exp (3 * smoothEulerConstant * exp (t * log z)) :=
        eulerProduct_left_bound hN hNz ht ht'
      _ ≤ exp (5 / 4 * M) * exp (M / 4) :=
        mul_le_mul hEulerOne (exp_le_exp.mpr hsmall) (exp_pos _).le (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hHx : x ≤ H := Nat.le_floor (by nlinarith : (x : ℝ) ≤ x * L)
  have hHxr : (x : ℝ) ≤ H := by exact_mod_cast hHx
  have hH0 : 0 < (H : ℝ) := hx0.trans_le hHxr
  have hHle : (H : ℝ) ≤ x * L := Nat.floor_le (by positivity)
  have hpow : (H : ℝ) ^ (1 - t) ≤ (H : ℝ) * exp (-(7 / 2) * M) := by
    rw [sub_eq_add_neg, rpow_add hH0, rpow_one]
    apply mul_le_mul_of_nonneg_left _ hH0.le
    calc
      _ ≤ (x : ℝ) ^ (-t) := rpow_le_rpow_of_nonpos hx0 hHxr (neg_nonpos.mpr ht)
      _ = _ := by
        rw [rpow_def_of_pos hx0]; congr 1
        change L * -((7 / 2 : ℝ) * M / L) = _
        field_simp
  have hcount : (S.card : ℝ) ≤ (H : ℝ) ^ (1 - t) * eulerProduct N (1 - t) := by
    apply smooth_count_rankin (by linarith) S (Finset.filter_subset ..)
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hp⟩
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    refine Nat.mem_smoothNumbers.mpr ⟨hn0, fun p h => ?_⟩
    obtain ⟨hprime, hdvd⟩ := (Nat.mem_primeFactorsList hn0).mp h
    exact Nat.lt_succ_of_le (Nat.le_floor (hp p hprime hdvd))
  have heq : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x * L ∧
      ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z} = (S : Set ℕ) := by
    ext n; simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    rw [show n ≤ H ↔ (n : ℝ) ≤ x * L from Nat.le_floor_iff (by positivity)]
    exact and_assoc.symm
  change (Set.ncard {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x * L ∧
      ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z} : ℝ) ≤ x / L
  rw [heq, Set.ncard_coe_finset]
  calc
    _ ≤ _ := hcount
    _ ≤ (H * exp (-(7 / 2) * M)) * exp (3 / 2 * M) :=
      mul_le_mul hpow hEuler (eulerProduct_pos _ (by linarith)).le (by positivity)
    _ = (H : ℝ) / L ^ 2 := by
      rw [mul_assoc, ← exp_add, show -(7 / 2) * M + 3 / 2 * M = -(2 * M) by ring,
        exp_neg, show exp (2 * M) = L ^ 2 by
          simpa only [heL, Nat.cast_ofNat] using Real.exp_nat_mul M 2, div_eq_mul_inv]
    _ ≤ (x * L) / L ^ 2 := div_le_div_of_nonneg_right hHle (sq_nonneg _)
    _ = (x : ℝ) / L := by field_simp
end GreenSmooth
theorem g46_H2 : ∀ᶠ x : ℕ in atTop,
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          (p : ℝ) ≤ (x : ℝ) ^
            (Real.log (Real.log (Real.log (x : ℝ))) / (4 * Real.log (Real.log (x : ℝ))))}.ncard : ℝ)
      ≤ (x : ℝ) / Real.log (x : ℝ) := by
  have hX := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL := tendsto_log_atTop.comp hX
  have hM := tendsto_log_atTop.comp hL
  have hK := tendsto_log_atTop.comp hM
  have hslow := hL.eventually (isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/8 by norm_num))
  have hcost := hK.eventually_ge_atTop (8 * log (12 * smoothEulerConstant))
  filter_upwards [hX.eventually_ge_atTop 2, hL.eventually_ge_atTop 2,
    hM.eventually_ge_atTop 32, hK.eventually_ge_atTop 1, hslow, hcost] with x hx hl hm hk hs hc
  change 2 ≤ log x at hl
  change 32 ≤ log (log x) at hm
  apply GreenSmooth.count_at_cutoff x hx hl hm hk
  · change ‖log (log x)‖ ≤ 1/8 * ‖log x‖ at hs
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (log x)),
      Real.norm_of_nonneg (by linarith : 0 ≤ log x)] at hs
    linarith
  · have hp : 0 < 12 * smoothEulerConstant := mul_pos (by norm_num) smoothEulerConstant_pos
    rw [← exp_log hp]; apply exp_le_exp.mpr
    change 8 * log (12 * smoothEulerConstant) ≤ log (log (log x)) at hc
    linarith
private theorem sol_r1h2 : FGKMT_R1.stepH2 := by
  filter_upwards [g46_H2] with x hx
  refine le_of_eq_of_le ?_ hx
  rw [← Set.ncard_coe_finset]
  congr 2
  ext n
  have hy : (0 : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (Nat.cast_nonneg x) (Real.log_natCast_nonneg x)
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Nat.le_floor_iff hy]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun p hp hpn => h3 p (Nat.le_of_dvd h1 hpn) hp hpn⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun p _ hp hpn => h3 p hp hpn⟩

end Comp_R1_H2

section Comp_R1_H3
namespace P4E687fgkmt
open Real Filter
lemma log_le_two_sqrt (t : ℝ) (ht : 0 < t) : log t ≤ 2 * √t := by
  have h1 : log (√t) = log t / 2 := Real.log_sqrt ht.le
  have h2 : log (√t) ≤ √t - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  linarith
lemma mul_log_le (A t : ℝ) (hA : 0 < A) (ht : (2 * A) ^ 2 ≤ t) : A * log t ≤ t := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hs : 2 * A ≤ √t := Real.le_sqrt_of_sq_le ht
  have h1 := log_le_two_sqrt t ht0
  have h2 : √t * √t = t := Real.mul_self_sqrt ht0.le
  have h3 : 0 ≤ √t := Real.sqrt_nonneg t
  nlinarith
lemma card_primes_Ioc (x n : ℕ) (h : x ≤ n) :
    ((Finset.Ioc x n).filter Nat.Prime).card + Nat.primeCounting x = Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_eq_filter_Ioc_zero,
    ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) h, Finset.filter_union, add_comm]
  refine (Finset.card_union_of_disjoint ?_).symm
  rw [Finset.disjoint_left]
  intro p hp hp'
  have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp').1).1
  omega
lemma exists_many_primes (K : ℝ) : ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ x : ℕ in atTop,
    K * (x : ℝ) / log (x : ℝ) ≤ (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ) := by
  set C : ℕ := ⌈6 * (|K| + 3)⌉₊ + 1 with hCdef
  have hC6 : 6 * (|K| + 3) ≤ (C : ℝ) := by
    have h := Nat.le_ceil (6 * (|K| + 3))
    rw [hCdef]
    push_cast
    linarith
  have hC1 : 1 ≤ C := by omega
  refine ⟨C, hC1, ?_⟩
  have hup := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  filter_upwards [hup, eventually_ge_atTop (max C 64)] with x hx hxge
  have hxC : C ≤ x := (le_max_left _ _).trans hxge
  have hx64 : 64 ≤ x := (le_max_right _ _).trans hxge
  rw [Nat.floor_natCast] at hx
  have hxR : (64 : ℝ) ≤ x := by exact_mod_cast hx64
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have hCx : (C : ℝ) ≤ x := by exact_mod_cast hxC
  have hlogx : 0 < log (x : ℝ) := Real.log_pos (by linarith)
  set u : ℝ := (x : ℝ) / log (x : ℝ) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hlogx.le
  have hul : u * log (x : ℝ) = x := div_mul_cancel₀ _ hlogx.ne'
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hpix : (Nat.primeCounting x : ℝ) ≤ 2.4 * u := by
    have h1 : (log 4 + 1) * (x : ℝ) / log (x : ℝ) = (log 4 + 1) * u := by
      rw [hu, mul_div_assoc]
    rw [h1] at hx
    have h2 : (log 4 + 1) * u ≤ 2.4 * u := by
      apply mul_le_mul_of_nonneg_right _ hu0
      rw [hlog4]
      linarith
    linarith
  have hn : ((C * x : ℕ) : ℝ) = (C : ℝ) * x := by push_cast; ring
  have hnge : (64 : ℝ) ≤ (C : ℝ) * x := by nlinarith
  have hlogn : 0 < log ((C : ℝ) * x) := Real.log_pos (by linarith)
  have hlogn2 : log ((C : ℝ) * x) ≤ 2 * log (x : ℝ) := by
    rw [Real.log_mul (by linarith) (by linarith)]
    have := Real.log_le_log (by linarith) hCx
    linarith
  have hlog1 : log ((C : ℝ) * x + 1) ≤ ((C : ℝ) * x + 1) / 4 := by
    have := mul_log_le 4 ((C : ℝ) * x + 1) (by norm_num) (by norm_num; linarith)
    linarith
  have hpin : 0.17 * (C : ℝ) * u ≤ (Nat.primeCounting (C * x) : ℝ) := by
    have h1 := Chebyshev.pi_ge (C * x)
    rw [hn] at h1
    refine le_trans ?_ h1
    rw [le_div_iff₀ hlogn]
    have h2 : 0.17 * (C : ℝ) * u * log ((C : ℝ) * x) ≤ 0.17 * (C : ℝ) * u * (2 * log (x : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogn2 (by positivity)
    have h3 : 0.17 * (C : ℝ) * u * (2 * log (x : ℝ)) = 0.34 * ((C : ℝ) * (u * log (x : ℝ))) := by
      ring
    rw [hul] at h3
    nlinarith
  have hcardeq := card_primes_Ioc x (C * x) (Nat.le_mul_of_pos_left x (by omega))
  have hcardR : (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting (C * x) : ℝ) - (Nat.primeCounting x : ℝ) := by
    have : (((Finset.Ioc x (C * x)).filter Nat.Prime).card : ℝ) + (Nat.primeCounting x : ℝ) =
        (Nat.primeCounting (C * x) : ℝ) := by exact_mod_cast hcardeq
    linarith
  rw [hcardR, mul_div_assoc, ← hu]
  have hK : K ≤ |K| := le_abs_self K
  have h5 : (K + 2.4) * u ≤ 0.17 * (C : ℝ) * u := by
    apply mul_le_mul_of_nonneg_right _ hu0
    have : 0 ≤ |K| := abs_nonneg K
    linarith
  linarith
end P4E687fgkmt
private theorem sol_r1h3 : FGKMT_R1.stepH3 := by
  intro A
  obtain ⟨C, -, hC⟩ := P4E687fgkmt.exists_many_primes A
  exact ⟨C, hC⟩

end Comp_R1_H3

section Comp_R1_H1_R1
namespace FGKMT_R2
open Finset
namespace ShiftCompression
lemma compress {α : Type*} (Q : Finset α) (hits : α → Finset ℤ) (law : PMF ℤ) :
    ∃ (T : Finset ℤ) (w : ℤ → ℝ), (∑ t ∈ T, w t)=1 ∧ (∀ t ∈ T, 0 ≤ w t) ∧
      ∀ q ∈ Q, ∑ t ∈ T.filter (· ∈ hits q), w t = ∑ t ∈ hits q, (law t).toReal := by
  classical
  let A := Q.biUnion hits
  obtain ⟨d,hd⟩ := Infinite.exists_notMem_finset A
  let v (t : ℤ) := (law t).toReal
  let rem := 1-∑ t ∈ A, v t
  let w (t : ℤ) := if t=d then rem else v t
  have upper : (∑ t ∈ A, v t) ≤ 1 := by
    have bound : (∑ t ∈ A, law t) ≤ ∑' t, law t := ENNReal.sum_le_tsum _
    rw [law.tsum_coe] at bound
    have realBound := ENNReal.toReal_mono (by simp : (1:ENNReal) ≠ ⊤) bound
    simpa [v,ENNReal.toReal_sum (fun t _ => law.apply_ne_top t)] using realBound
  have onA (t) (ht : t ∈ A) : w t = v t := if_neg (by rintro rfl; exact hd ht)
  refine ⟨insert d A,w,?_,?_,?_⟩
  · rw [sum_insert hd,sum_congr rfl onA]
    simp [w,rem]
  · intro t _
    dsimp [w]
    split <;> first | exact sub_nonneg.mpr upper | exact ENNReal.toReal_nonneg
  · intro q hq
    have sub : hits q ⊆ A := fun t ht => mem_biUnion.mpr ⟨q,hq,ht⟩
    have eq : (insert d A).filter (· ∈ hits q) = hits q := by
      ext t; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_insert_of_mem (sub h),h⟩⟩
    rw [eq]
    exact sum_congr rfl fun t ht => onA t (sub ht)
lemma shifts (Q H : Finset ℕ) (p : ℕ) (law : PMF ℤ) :
    ∃ (T : Finset ℤ) (w : ℤ → ℝ), (∑ t ∈ T,w t)=1 ∧ (∀ t ∈ T, 0 ≤ w t) ∧
      ∀ q ∈ Q, (∑ t ∈ T.filter (fun t => ∃ h ∈ H, (q:ℤ)=t+(h:ℤ)*p), w t) =
        ∑ t ∈ H.image (fun h : ℕ => (q:ℤ)-(h:ℤ)*p), (law t).toReal := by
  classical
  let hits (q : ℕ) := H.image (fun h : ℕ => (q:ℤ)-(h:ℤ)*p)
  obtain ⟨T,w,tot,pos,agree⟩ := compress Q hits law
  refine ⟨T,w,tot,pos,?_⟩
  intro q hq
  convert agree q hq using 2
  ext t
  simp only [mem_filter,hits,mem_image]
  constructor
  · rintro ⟨hT,k,hk,eq⟩
    exact ⟨hT,k,hk,by omega⟩
  · rintro ⟨hT,k,hk,eq⟩
    exact ⟨hT,k,hk,by omega⟩
end ShiftCompression
open Finset Real
open scoped Classical
namespace SievePairs
lemma residue_count {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℕ) (u v : ∀ i, Fin (p i)) :
    (univ.filter (fun a : ∀ i, Fin (p i) => (∀ i, a i ≠ u i) ∧ ∀ i, a i ≠ v i)).card =
      ∏ i, (if u i=v i then p i-1 else p i-2) := by
  classical
  let C (i : ι) := ((univ : Finset (Fin (p i))).erase (u i)).erase (v i)
  have eq : univ.filter (fun a : ∀ i, Fin (p i) => (∀ i, a i ≠ u i) ∧ ∀ i, a i ≠ v i) =
      Fintype.piFinset C := by
    ext a
    simp [C,forall_and, and_comm]
  rw [eq,Fintype.card_piFinset]
  apply prod_congr rfl
  intro i _
  by_cases h : u i=v i
  · simp [C,h]
  · have hv : v i ∈ (univ : Finset (Fin (p i))).erase (u i) := by simp [Ne.symm h]
    simp [C,h,card_erase_of_mem hv]; omega
lemma factors {d : ℕ} (hd : 0 < d) : (d.primeFactors.card:ℝ) ≤ log d / log 2 := by
  have prod : 2^d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    simpa using (prod_le_prod' (s := d.primeFactors) (f := fun _ => (2:ℕ)) (g := id)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le))
  have h := prod.trans (Nat.le_of_dvd hd d.prod_primeFactors_dvd)
  apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  have hr : (2:ℝ)^d.primeFactors.card ≤ d := by exact_mod_cast h
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hr
lemma survival {d : ℕ} (hd : 0 < d) (S : Finset ℕ) (sieve : ∀ p ∈ S, p.Prime)
    (L : ℝ) (hL : 1 < L) (cut : ∀ p ∈ S, L ≤ p) :
    (∏ p ∈ S, (1 - (if p ∣ d then 1 else 2)/(p:ℝ))) ≤
      (∏ p ∈ S, (1-1/(p:ℝ)))^2 * exp ((log d / log 2)/(L-1)) := by
  let extra (p : ℕ) : ℝ := if p ∣ d then 1/(L-1) else 0
  have unit (p : ℕ) (hp : p∈S) : (2:ℝ) ≤ p := by exact_mod_cast (sieve p hp).two_le
  have loc (p : ℕ) (hp : p∈S) :
      (1 - (if p ∣ d then 1 else 2)/(p:ℝ)) ≤ (1-1/(p:ℝ))^2 * exp (extra p) := by
    have two := unit p hp
    have pp : 0 < (p:ℝ) := by linarith
    by_cases dv : p ∣ d
    · simp only [extra,dv,if_true]
      have inv : 1/((p:ℝ)-1) ≤ 1/(L-1) := by gcongr; exact cut p hp
      have expB : 1/((p:ℝ)-1) + 1 ≤ exp (1/(L-1)) := (by linarith : 1/((p:ℝ)-1)+1 ≤ 1/(L-1)+1).trans (add_one_le_exp _)
      calc
        1-1/(p:ℝ) = (1-1/(p:ℝ))^2 * (1/((p:ℝ)-1)+1) := by
          field_simp [ne_of_gt pp, ne_of_gt (show 0 < (p:ℝ)-1 by linarith)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left expB (sq_nonneg _)
    · simp only [extra,dv,if_false,exp_zero,mul_one]
      nlinarith [sq_nonneg (1/(p:ℝ)), show 2/(p:ℝ)=2*(1/(p:ℝ)) by ring]
  have pos (p : ℕ) (hp : p∈S) : 0 ≤ 1-(if p ∣ d then 1 else 2)/(p:ℝ) := by
    have two := unit p hp
    apply sub_nonneg.mpr
    apply (div_le_one (by linarith)).mpr
    split <;> linarith
  have card : (S.filter (· ∣ d)).card ≤ d.primeFactors.card :=
    card_le_card (fun p hp => Nat.mem_primeFactors.mpr
      ⟨sieve p (mem_filter.mp hp).1,(mem_filter.mp hp).2,hd.ne'⟩)
  have total : ∑ p ∈ S, extra p ≤ (log d/log 2)/(L-1) := by
    simp only [extra,← sum_filter,sum_const,nsmul_eq_mul]
    have c : ((S.filter (· ∣ d)).card:ℝ) ≤ log d/log 2 :=
      (by exact_mod_cast card : ((S.filter (· ∣ d)).card:ℝ) ≤ d.primeFactors.card).trans (factors hd)
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right c (by linarith)
  calc
    _ ≤ _ := prod_le_prod pos loc
    _ = (∏ p ∈ S, (1-1/(p:ℝ)))^2 * exp (∑ p ∈ S,extra p) := by
      simp only [sq,prod_mul_distrib,Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr total) (sq_nonneg _)
end SievePairs
namespace SievePairs
open scoped Classical
lemma probability (S : Finset ℕ) (primes : ∀ p ∈ S,p.Prime) (u v : ℕ) (ord : u ≤ v) :
    let res (n : ℕ) (p : S) : Fin (p:ℕ) := ⟨n%p.val,Nat.mod_lt _ (primes p p.property).pos⟩
    let both := (univ : Finset (∀ p : S, Fin (p:ℕ))).filter (fun a => (∀ p,a p ≠ res u p) ∧ ∀ p,a p ≠ res v p)
    (both.card:ℝ) / Fintype.card (∀ p : S, Fin (p:ℕ)) =
      ∏ p ∈ S,(1-(if p ∣ v-u then 1 else 2)/(p:ℝ)) := by
  intro res both
  have count := residue_count (fun p : S => p.val) (res u) (res v)
  dsimp only [both]
  have eq (p : S) : res u p=res v p ↔ p.val ∣ v-u := by
    exact Fin.ext_iff.trans (Nat.modEq_iff_dvd' ord)
  have totals : Fintype.card (∀ p : S, Fin (p:ℕ)) = ∏ p : S,p.val := by simp [Fintype.card_pi]
  erw [count]
  rw [totals,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib,← prod_attach (f := fun p : ℕ =>
    1-(if p ∣ v-u then 1 else 2)/(p:ℝ))]
  apply prod_congr rfl
  intro p _
  have two := (primes p p.property).two_le
  have pos : (p.val:ℝ) ≠ 0 := by positivity
  simp only [eq]
  by_cases h : p.val ∣ v-u
  · simp [h,Nat.cast_sub (by omega : 1 ≤ p.val)]
    field_simp
  · simp [h,Nat.cast_sub two]
    field_simp
lemma secondMoment {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (D σ e : ℝ) (hD : 0 < D) (_hσ : 0 ≤ σ) (he : 0 ≤ e)
    (size : (Fintype.card α : ℝ) = D)
    (binary : ∀ a i, f a i * f a i = f a i)
    (single : ∀ i, ∑ a,f a i = D*σ)
    (pair : ∀ i j, i≠j → ∑ a,f a i*f a j ≤ D*(1+e)*σ^2) :
    let M := (Fintype.card β:ℝ)*σ
    (∑ a,((∑ i,f a i) - M)^2)/D ≤ M + e*M^2 := by
  classical
  intro M
  let T (a : α) := ∑ i,f a i
  have first : ∑ a,T a = D*M := by
    dsimp [T,M]; rw [sum_comm]; simp [single]; ring
  have fact (a : α) : T a^2 = ∑ i,∑ j,f a i*f a j := by simp [T,sq,sum_mul,mul_sum]; exact sum_comm
  have upper (i j : β) : ∑ a,f a i*f a j ≤ (if i=j then D*σ else 0) + D*(1+e)*σ^2 := by
    by_cases eq : i=j
    · subst j; simp [binary,single]; positivity
    · simpa [eq] using pair i j eq
  have second : ∑ a,T a^2 ≤ D*M+D*(1+e)*M^2 := by
    simp only [fact]; rw [sum_comm]
    calc
      _ = ∑ i,∑ j,∑ a,f a i*f a j := sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ => upper i j))
      _ = _ := by simp [sum_add_distrib,M]; ring
  have dev : (∑ a,(T a-M)^2) = (∑ a,T a^2)-2*M*(∑ a,T a)+(Fintype.card α)*M^2 := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
    rw [← Finset.mul_sum]
    ring
  change (∑ a,(T a-M)^2)/D ≤ _
  rw [dev,first,size]
  apply (div_le_iff₀ hD).mpr
  nlinarith [second]
end SievePairs
namespace SievePairs
open scoped Classical
lemma concentration {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (D σ e : ℝ) (hD : 0 < D) (hσ : 0 ≤ σ) (he : 0 ≤ e)
    (size : (Fintype.card α : ℝ) = D)
    (binary : ∀ a i, f a i * f a i = f a i)
    (single : ∀ i, ∑ a,f a i = D*σ)
    (pair : ∀ i j, i≠j → ∑ a,f a i*f a j ≤ D*(1+e)*σ^2)
    (small : e ≤ 1/128) (large : 128 ≤ (Fintype.card β:ℝ)*σ) :
    let M := (Fintype.card β:ℝ)*σ
    ((univ.filter (fun a : α => M/3 ≤ |(∑ i,f a i)-M|)).card:ℝ) ≤ D/4 := by
  classical
  intro M
  let T (a : α) := ∑ i,f a i
  let B := univ.filter (fun a : α => M/3 ≤ |T a-M|)
  have positive : 0 < M := by dsimp [M]; linarith
  have low (a : α) (ha : a∈B) : (M/3)^2 ≤ (T a-M)^2 := by
    have z := (mem_filter.mp ha).2
    calc
      _ ≤ |T a-M|^2 := pow_le_pow_left₀ (by positivity) z 2
      _ = _ := sq_abs _
  have hsum := sum_le_sum low
  have total := sum_le_sum_of_subset_of_nonneg (s := B) (t := univ)
    (subset_univ _) (fun a _ _ => sq_nonneg (T a-M))
  have high := (div_le_iff₀ hD).mp (secondMoment f D σ e hD hσ he size binary single pair)
  change (∑ a,(T a-M)^2) ≤ (M+e*M^2)*D at high
  have maxvar : M+e*M^2 ≤ M^2/64 := by
    change 128 ≤ M at large
    nlinarith [mul_nonneg (sub_nonneg.mpr large) positive.le,
      mul_nonneg (sub_nonneg.mpr small) (sq_nonneg M)]
  have h := (hsum.trans total).trans (high.trans (mul_le_mul_of_nonneg_right maxvar hD.le))
  simp only [sum_const,nsmul_eq_mul] at h
  change (B.card:ℝ) ≤ D/4
  apply le_of_mul_le_mul_right (a := M^2) _ (sq_pos_of_pos positive)
  nlinarith
end SievePairs
namespace SievePairs
open scoped Classical
lemma sieve_concentration (V S : Finset ℕ) (pr : ∀ p ∈ S,p.Prime) {Y : ℕ}
    (maxV : ∀ q ∈ V, q ≤ Y) {L : ℝ} (hL : 1 < L) (minS : ∀ p ∈ S,L ≤ p)
    (eps : exp ((log Y / log 2)/(L-1)) ≤ 1+1/128) (ypos : 0 < Y)
    (large : 128 ≤ (V.card : ℝ)*(∏ p ∈ S,(1-1/(p:ℝ)))) :
    let σ := ∏ p ∈ S,(1-1/(p:ℝ))
    let M := (V.card:ℝ)*σ
    let res (q : ℕ) (p : S) : Fin p.val := ⟨q%p.val,Nat.mod_lt _ (pr p p.property).pos⟩
    let count (a : ∀ p : S, Fin p.val) := (V.filter fun q => ∀ p, a p≠res q p).card
    ((univ.filter (fun a => M/3 ≤ |(count a:ℝ)-M|)).card:ℝ) ≤
      (Fintype.card (∀ p : S, Fin p.val):ℝ)/4 := by
  classical
  intro σ M res count
  let Ω := ∀ p : S, Fin p.val
  let D := (Fintype.card Ω:ℝ)
  let f (a : Ω) (q : V) : ℝ := if ∀ p,a p≠res q.val p then 1 else 0
  have nonempty : Nonempty Ω := ⟨res 0⟩
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  have hσ : 0 ≤ σ := prod_nonneg (fun p hp => by
    have pos : (0:ℝ)<p := by exact_mod_cast (pr p hp).pos
    have two : (2:ℝ) ≤ p := by exact_mod_cast (pr p hp).two_le
    apply sub_nonneg.mpr; apply (div_le_one pos).mpr; linarith)
  have bin (a : Ω) (q : V) : f a q*f a q=f a q := by dsimp [f]; split <;> norm_num
  have ratio (i j : V) (le : i.val ≤ j.val) :
      (∑ a, f a i*f a j)/D = ∏ p ∈ S,(1-(if p ∣ j.val-i.val then 1 else 2)/(p:ℝ)) := by
    have count' := probability S pr i.val j.val le
    change ((univ.filter (fun a : Ω => (∀ p,a p≠res i.val p) ∧ ∀ p,a p≠res j.val p)).card:ℝ)/D = _ at count'
    rw [←count']
    congr 1
    rw [← sum_boole]
    apply sum_congr rfl
    intro a _
    dsimp [f]
    split_ifs <;> simp_all
  have single (i : V) : ∑ a, f a i = D*σ := by
    have h := ratio i i le_rfl
    simp only [Nat.sub_self,dvd_zero,if_true,bin] at h
    exact (div_eq_iff hD.ne').mp h |>.trans (mul_comm ..)
  let e := exp ((log Y/log 2)/(L-1))-1
  have he : 0 ≤ e := by
    apply sub_nonneg.mpr
    apply Real.one_le_exp
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast ypos)) (by positivity)) (by linarith)
  have ordered (i j : V) (lt : i.val < j.val) : ∑ a,f a i*f a j ≤ D*(1+e)*σ^2 := by
    have diff : 0 < j.val-i.val := by omega
    have dh : j.val-i.val ≤ Y := (Nat.sub_le ..).trans (maxV j j.property)
    have prob := ratio i j lt.le
    have up := survival diff S pr L hL minS
    have expB : exp ((log (j.val-i.val : ℕ)/log 2)/(L-1)) ≤ 1+e := by
      have eq : 1+e=exp ((log Y/log 2)/(L-1)) := by dsimp [e]; ring
      rw [eq]
      gcongr
    have z := (div_le_iff₀ hD).mp (prob.le.trans (up.trans (mul_le_mul_of_nonneg_left expB (sq_nonneg _))))
    dsimp only [σ] at *
    linarith only [z]
  have pair (i j : V) (ne : i≠j) : ∑ a,f a i*f a j ≤ D*(1+e)*σ^2 := by
    have diff : i.val≠j.val := fun h => ne (Subtype.ext h)
    rcases lt_or_gt_of_ne diff with h|h
    · exact ordered i j h
    · simpa [mul_comm] using ordered j i h
  have bound := concentration f D σ e hD hσ he rfl bin single pair (by dsimp [e]; linarith) (by simpa [σ] using large)
  have point (a : Ω) : (∑ i, f a i) = count a := by
    dsimp only [f,count]
    rw [sum_coe_sort V (fun q : ℕ => if ∀ p,a p ≠ res q p then (1:ℝ) else 0), sum_boole]
  simpa only [point,Fintype.card_coe,M] using bound
end SievePairs
open Filter Finset Real
open scoped Classical
lemma ev_log (B : ℝ) : ∀ᶠ x : ℕ in atTop, B ≤ log (x : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B
lemma ev_log2 (B : ℝ) : ∀ᶠ x : ℕ in atTop, B ≤ log (log (x : ℝ)) :=
  (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop B
private lemma one_large_prime {x q r p s : ℕ} (qr : q < r) (short : 4*r < x*x)
    (pp : p.Prime) (sp : s.Prime) (lp : x < 2*p) (ls : x < 2*s)
    (dp : q ≡ r [MOD p]) (ds : q ≡ r [MOD s]) : p = s := by
  by_contra different
  have cp := (Nat.coprime_primes pp sp).mpr different
  have prod := cp.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' qr.le).mp dp)
    ((Nat.modEq_iff_dvd' qr.le).mp ds)
  have bound := (Nat.le_of_dvd (Nat.sub_pos_of_lt qr) prod).trans (Nat.sub_le r q)
  have hx : x*x < (2*p)*(2*s) := lt_of_le_of_lt
    (Nat.mul_le_mul_right x lp.le) (Nat.mul_lt_mul_of_pos_left ls (by omega))
  nlinarith
private lemma pair_weight (P : Finset ℕ) (E : ℕ → Finset (Finset ℕ))
    (w : ℕ → Finset ℕ → ℝ) {x q r : ℕ} (qr : q < r) (short : 4*r < x*x)
    (large : ∀ p ∈ P, p.Prime ∧ x < 2*p)
    (labels : ∀ p ∈ P, ∀ e ∈ E p, ∃ a : ℕ, ∀ v ∈ e, v ≡ a [MOD p])
    (pos : ∀ p ∈ P, ∀ e ∈ E p, 0 ≤ w p e)
    {ε : ℝ} (hε : 0 ≤ ε)
    (sparse : ∀ p ∈ P, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ ε) :
    (∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => q ∈ e ∧ r ∈ e), w p e) ≤ ε := by
  classical
  let J (p : ℕ) := (E p).filter (fun e => q ∈ e ∧ r ∈ e)
  change (∑ p ∈ P, ∑ e ∈ J p, w p e) ≤ ε
  have empty (p : ℕ) (hp : p ∈ P) (incompatible : ¬ q ≡ r [MOD p]) : J p = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he both
    obtain ⟨a, ha⟩ := labels p hp e he
    exact incompatible ((ha q both.1).trans (ha r both.2).symm)
  by_cases ex : ∃ p ∈ P, q ≡ r [MOD p]
  · obtain ⟨p, hp, hmod⟩ := ex
    have only : (∑ s ∈ P, ∑ e ∈ J s, w s e) = ∑ e ∈ J p, w p e := by
      apply Finset.sum_eq_single p
      · intro s hs hne
        have no : ¬ q ≡ r [MOD s] := fun h =>
          hne (one_large_prime qr short (large s hs).1 (large p hp).1
            (large s hs).2 (large p hp).2 h hmod)
        simp [empty s hs no]
      · intro h
        exact (h hp).elim
    rw [only]
    apply le_trans _ (sparse p hp)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      obtain ⟨he', hq, _⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨he', hq⟩
    · intro e he _
      exact pos p hp e (Finset.mem_filter.mp he).1
  · have zero : (∑ p ∈ P, ∑ e ∈ J p, w p e) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have no : ¬ q ≡ r [MOD p] := fun h => ex ⟨p, hp, h⟩
      simp [empty p hp no]
    simpa only [zero] using hε
private def stepH1 : Prop := ∀ c : ℝ, 0<c → ∀ᶠ x : ℕ in atTop,
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  let S := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ log X^20 < p)
  let V := (Ioc x ⌊y⌋₊).filter Nat.Prime
  let M := (V.card:ℝ)*(∏ p ∈ S,(1-1/(p:ℝ)))
  0 < ⌊y⌋₊ ∧ 1 < log X^20 ∧ exp ((log ⌊y⌋₊ / log 2)/(log X^20-1)) ≤ 1+1/128 ∧
  128 ≤ M ∧ 60*c*(X*U/log X) ≤ M ∧ M ≤ 100*c*(X*U/log X)
private def stepH2 : Prop := ∃ c K : ℝ, 0<c ∧ 3 ≤ K ∧ ∀ᶠ x : ℕ in atTop,
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  let S := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ log X^20 < p)
  let V := (Ioc x ⌊y⌋₊).filter Nat.Prime
  let Ω := ∀ p : S, Fin p.val
  ∃ G : Finset Ω, (Fintype.card Ω:ℝ)/2 ≤ G.card ∧
  ∀ a ∈ G, let Q := V.filter (fun q => ∀ p : S, (a p).val ≠ q%p.val)
    ∃ (H : Finset ℕ) (law : ℕ → PMF ℤ) (C : ℝ),
    let mass (p q : ℕ) := ∑ t ∈ H.image (fun h : ℕ => (q:ℤ)-(h:ℤ)*p), (law p t).toReal
    (H.card:ℝ) ≤ √(log X) ∧ 3 ≤ C ∧ C ≤ K ∧
    (∀ p ∈ P, ∀ q ∈ Q, mass p q ≤ X^(-3/5:ℝ)) ∧
    (((Q.filter (fun q => 1/U^2 < |(∑ p ∈ P,mass p q)-C|)).card:ℝ) ≤ X/log X)
private def stepH3 : Prop := ∀ K : ℝ, 3≤K → ∃ D : ℝ, 0<D ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    ∀ (P V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      P.card ≤ x → U^3 < V.card → V.card ≤ x^100 → 3≤C → C≤K →
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X)) →
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) →
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) →
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2) →
      (∀ q ∈ V, ∀ r ∈ V, q<r →
        (∑ p ∈ P, ∑ e ∈ (E p).filter (fun e => q ∈ e ∧ r ∈ e), w p e) ≤ X^(-3/5:ℝ)) →
      ∃ f : ℕ → Finset ℕ, (∀ p ∈ P, f p = ∅ ∨ f p ∈ E p) ∧
        ((V\P.biUnion f).card:ℝ) ≤ D*V.card/U
lemma stage1 : stepH1 → stepH2 → (∃ c K : ℝ, 0<c ∧ 3≤K ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    let y := c*X*log X*log U/U
    let z := X^(log U/(4*U))
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ a : ℕ → ℕ,
    let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
    ∃ (H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ) (C : ℝ),
      let hit (p q : ℕ) (t : ℤ) := ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p
      let mass (p q : ℕ) := ∑ t ∈ (T p).filter (hit p q), μ p t
      40*c*X*U/log X ≤ Q.card ∧ (Q.card:ℝ) ≤ K*X*U/log X ∧
      (H.card:ℝ) ≤ √(log X) ∧ 3 ≤ C ∧ C ≤ K ∧
      (∀ p ∈ P, (∑ t ∈ T p, μ p t) = 1 ∧ ∀ t ∈ T p, 0 ≤ μ p t) ∧
      (∀ p ∈ P, ∀ q ∈ Q, mass p q ≤ X^(-3/5:ℝ)) ∧
      (((Q.filter (fun q => 1/U^2 < |(∑ p ∈ P, mass p q)-C|)).card:ℝ) ≤ X/log X)) := by
  classical
  intro mean cover
  obtain ⟨c,K,hc,hK,typical⟩ := cover
  refine ⟨c,max K (200*c),hc,hK.trans (le_max_left ..),?_⟩
  filter_upwards [mean c hc,typical] with x hm hg
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  let S := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ log X^20 < p)
  let V := (Ioc x ⌊y⌋₊).filter Nat.Prime
  let Ω := ∀ p : S, Fin p.val
  let σ := ∏ p ∈ S,(1-1/(p:ℝ))
  let M := (V.card:ℝ)*σ
  let Q (a : Ω) := V.filter fun q => ∀ p : S,(a p).val ≠ q%p.val
  have spec (p : ℕ) : p∈S ↔ p.Prime ∧ p ∉ P ∧ log X^20<p ∧ (p:ℝ)≤z := by
    have hz : 0 ≤ z := Real.rpow_nonneg (by positivity : 0 ≤ (x:ℝ)) _
    simp only [S,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hz]
    tauto
  have pr (p : ℕ) (hp : p∈S) := (spec p).mp hp |>.1
  have minS (p : ℕ) (hp : p∈S) := ((spec p).mp hp).2.2.1.le
  obtain ⟨ypos,lowerL,eps,large,low,high⟩ := hm
  change 128 ≤ M at large
  change 60*c*(X*U/log X) ≤ M at low
  change M ≤ 100*c*(X*U/log X) at high
  have con := SievePairs.sieve_concentration V S pr
    (fun q hq => (mem_Ioc.mp (mem_filter.mp hq).1).2) lowerL minS eps ypos large
  let B := univ.filter (fun a : Ω => M/3 ≤ |((Q a).card:ℝ)-M|)
  have bound : (B.card:ℝ) ≤ (Fintype.card Ω:ℝ)/4 := by
    simpa only [B,Q,M,σ,Fin.ne_iff_vne] using con
  obtain ⟨G,count,good⟩ := hg
  have has : Nonempty Ω := ⟨fun p => ⟨0,(pr p p.property).pos⟩⟩
  have posD : (0:ℝ) < Fintype.card Ω := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  have lt : B.card < G.card := by
    have : (Fintype.card Ω:ℝ)/2 ≤ G.card := count
    exact_mod_cast (by linarith : (B.card:ℝ) < G.card)
  obtain ⟨a,ag,ab⟩ := exists_mem_notMem_of_card_lt_card lt
  have err : |((Q a).card:ℝ)-M| < M/3 := by simpa [B] using ab
  let lift (p : ℕ) : ℕ := if h : p∈S then (a ⟨p,h⟩).val else 0
  have equiv (q : ℕ) : (∀ p : S,(a p).val ≠ q%p.val) ↔
      (∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ)≤z → ¬q ≡ lift p [MOD p]) := by
    constructor
    · intro avoiding p hp hP hL hz eq
      have h := (spec p).mpr ⟨hp,hP,hL,hz⟩
      apply avoiding ⟨p,h⟩
      exact (by simpa [Nat.ModEq,lift,h,Nat.mod_eq_of_lt (a ⟨p,h⟩).isLt] using eq.symm)
    · intro avoiding p eq
      obtain ⟨prime,hP,hL,hz⟩ := (spec p).mp p.property
      apply avoiding _ prime hP hL hz
      simpa [Nat.ModEq,lift,p.property,Nat.mod_eq_of_lt (a p).isLt] using eq.symm
  have same : (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ,p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ lift p [MOD p]) = Q a := by
    ext q
    simp only [Q,V,mem_filter,equiv]
    tauto
  obtain ⟨H,law,C,sz,lc,uc,hit,exceptions⟩ := good a ag
  choose T w total nn agree using (fun p : ℕ => ShiftCompression.shifts (Q a) H p (law p))
  refine ⟨lift,?_⟩
  change ∃ (H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ) (C : ℝ), _
  refine ⟨H,T,w,C,?_⟩
  dsimp only
  change 40*c*X*U/log X ≤ _ ∧ _ ≤ max K (200*c)*X*U/log X ∧ _
  rw [same]
  have scale : 0 ≤ X*U/log X := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg (show 0 < 100*c by positivity) neg
    linarith
  have frac := abs_lt.mp err
  refine ⟨?_,?_,sz,lc,uc.trans (le_max_left ..),fun p _ => ⟨total p,nn p⟩,?_,?_⟩
  · rw [show 40*c*X*U/log X = 40*c*(X*U/log X) by ring]
    linarith
  · rw [show max K (200*c)*X*U/log X = max K (200*c)*(X*U/log X) by ring]
    have upper := mul_le_mul_of_nonneg_right (le_max_right K (200*c)) scale
    nlinarith only [high,low,frac.2,upper,mul_nonneg hc.le scale]
  · intro p hp q hq
    rw [agree p q hq]
    exact hit p hp q hq
  · have sameBad : (Q a).filter (fun q : ℕ => 1/U^2 <
        |(∑ p ∈ P, ∑ t ∈ (T p).filter (fun t => ∃ h ∈ H, (q:ℤ)=t+(h:ℤ)*p), w p t)-C|) =
        (Q a).filter (fun q : ℕ => 1/U^2 <
        |(∑ p ∈ P, ∑ t ∈ H.image (fun h : ℕ => (q:ℤ)-(h:ℤ)*p), (law p t).toReal)-C|) := by
      apply filter_congr
      intro q hq
      simp only [agree _ q hq]
    change (((Q a).filter _).card:ℝ) ≤ X/log X
    rw [sameBad]
    exact exceptions
lemma pushEdge : (∀ (P V H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ),
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, (∑ t ∈ T p, μ p t) = 1 ∧ ∀ t ∈ T p, 0 ≤ μ p t) →
    ∃ (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ),
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ e.card ≤ H.card ∧
        ∃ b : ℕ, ∀ q ∈ e, q ≡ b [MOD p]) ∧
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0 ≤ w p e) ∧
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) =
        ∑ t ∈ (T p).filter (fun t => ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p), μ p t)) := by
  intro P V H T μ hP hμ
  let edge : ℕ → ℤ → Finset ℕ := fun p t => V.filter (fun q => ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p)
  let w : ℕ → Finset ℕ → ℝ := fun p e => ∑ t ∈ (T p).filter (fun t => edge p t = e), μ p t
  have hfib : ∀ p (g : ℤ → ℝ), (∑ e ∈ (T p).image (edge p),
      ∑ t ∈ (T p).filter (fun t => edge p t = e), g t) = ∑ t ∈ T p, g t :=
    fun p g => Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem _ ht) g
  refine ⟨fun p => (T p).image (edge p), w, ?_, ?_, ?_⟩
  · intro p hp e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · have hsub : edge p t ⊆ H.image (fun h : ℕ => (t + (h:ℤ)*p).toNat) := by
        intro q hq
        obtain ⟨-, h, hh, hq⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_image.mpr ⟨h, hh, by rw [← hq]; simp⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · refine ⟨(t % (p:ℤ)).toNat, fun q hq => ?_⟩
      obtain ⟨-, h, hh, hq⟩ := Finset.mem_filter.mp hq
      have hp0 : (0:ℤ) < p := by exact_mod_cast hP p hp
      rw [← Int.natCast_modEq_iff]
      have e1 : (((t % (p:ℤ)).toNat : ℕ) : ℤ) = t % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
      rw [e1, hq]
      unfold Int.ModEq
      rw [Int.add_mul_emod_self_right, Int.emod_emod]
  · intro p hp
    refine ⟨?_, ?_⟩
    · simp only [w]
      rw [hfib p (μ p)]
      exact (hμ p hp).1
    · intro e he
      exact Finset.sum_nonneg fun t ht => (hμ p hp).2 t (Finset.mem_filter.mp ht).1
  · intro p hp q hq
    calc ∑ e ∈ ((T p).image (edge p)).filter (q ∈ ·), w p e
        = ∑ e ∈ (T p).image (edge p), ∑ t ∈ (T p).filter (fun t => edge p t = e),
            (if q ∈ edge p t then μ p t else 0) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro e he
          split_ifs with hqe
          · apply Finset.sum_congr rfl
            intro t ht
            rw [(Finset.mem_filter.mp ht).2, if_pos hqe]
          · symm
            apply Finset.sum_eq_zero
            intro t ht
            rw [(Finset.mem_filter.mp ht).2, if_neg hqe]
      _ = ∑ t ∈ T p, (if q ∈ edge p t then μ p t else 0) := hfib p _
      _ = _ := by
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          apply Finset.filter_congr
          intro t _
          simp [edge, hq]
lemma growth : ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    4*(c*X*log X*log U/U) < X*X ∧
      U^3 + X/log X < 40*c*X*U/log X := by
  intro c hc
  have hR : ∀ᶠ X : ℝ in atTop, 4*(c*X*log X*log (log (log X))/log (log X)) < X*X ∧
      (log (log X))^3 + X/log X < 40*c*X*log (log X)/log X := by
    have h1 : ∀ᶠ X : ℝ in atTop, log X ^ 4 ≤ X := by
      filter_upwards [(isLittleO_pow_log_id_atTop (n := 4)).bound one_pos, eventually_ge_atTop (1:ℝ)]
        with X hX hX1
      have h0 : 0 ≤ log X := log_nonneg hX1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 4), id,
        abs_of_nonneg (by linarith), one_mul] at hX
      exact hX
    have h2 : ∀ᶠ X : ℝ in atTop, log X ≤ 1/(8*c) * X := by
      filter_upwards [isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/(8*c) by positivity),
        eventually_ge_atTop (1:ℝ)] with X hX hX1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hX1), id,
        abs_of_nonneg (by linarith)] at hX
      exact hX
    have hll : Tendsto (fun X : ℝ => log (log X)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_log_atTop
    filter_upwards [h1, h2, hll.eventually_gt_atTop (1/(20*c)), hll.eventually_ge_atTop 1,
      eventually_gt_atTop (1:ℝ)] with X h1 h2 h3 h4 hX
    have hL : 0 < log X := log_pos hX
    have hX0 : 0 < X := by linarith
    set L := log X with hLdef
    set U := log L with hUdef
    have hU0 : 0 < U := by linarith
    have hUL : U ≤ L := by
      have := Real.log_le_sub_one_of_pos hL
      linarith
    constructor
    · have hlogU : log U / U < 1 := by
        rw [div_lt_one hU0]
        have := Real.log_le_sub_one_of_pos hU0
        linarith
      have hpos : 0 < c*X*L := by positivity
      calc 4*(c*X*L*log U/U) = 4*(c*X*L)*(log U/U) := by ring
        _ ≤ 4*(c*X*L)*1 := by
          apply mul_le_mul_of_nonneg_left hlogU.le (by positivity)
        _ < X*X := by
          have : 8*c*L ≤ X := by
            have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 8*c by positivity)
            rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
            linarith
          nlinarith
    · have hU3 : U^3 ≤ X/L := by
        rw [le_div_iff₀ hL]
        calc U^3 * L ≤ L^3 * L := by
              apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hU0.le hUL 3) hL.le
          _ = L^4 := by ring
          _ ≤ X := h1
      have h40 : 2 < 40*c*U := by
        have := mul_lt_mul_of_pos_left h3 (show (0:ℝ) < 40*c by positivity)
        rw [show 40*c*(1/(20*c)) = 2 by field_simp; norm_num] at this
        linarith
      have hXL : 0 < X/L := by positivity
      calc U^3 + X/L ≤ 2*(X/L) := by linarith
        _ < (40*c*U)*(X/L) := mul_lt_mul_of_pos_right h40 hXL
        _ = 40*c*X*U/L := by ring
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hR] with x hx
  exact hx
lemma stage2 : (∃ c K : ℝ, 0<c ∧ 3≤K ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    let y := c*X*log X*log U/U
    let z := X^(log U/(4*U))
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ a : ℕ → ℕ,
    let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
    ∃ (H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ) (C : ℝ),
      let hit (p q : ℕ) (t : ℤ) := ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p
      let mass (p q : ℕ) := ∑ t ∈ (T p).filter (hit p q), μ p t
      40*c*X*U/log X ≤ Q.card ∧ (Q.card:ℝ) ≤ K*X*U/log X ∧
      (H.card:ℝ) ≤ √(log X) ∧ 3 ≤ C ∧ C ≤ K ∧
      (∀ p ∈ P, (∑ t ∈ T p, μ p t) = 1 ∧ ∀ t ∈ T p, 0 ≤ μ p t) ∧
      (∀ p ∈ P, ∀ q ∈ Q, mass p q ≤ X^(-3/5:ℝ)) ∧
      (((Q.filter (fun q => 1/U^2 < |(∑ p ∈ P, mass p q)-C|)).card:ℝ) ≤ X/log X)) → (∀ (P V H : Finset ℕ) (T : ℕ → Finset ℤ) (μ : ℕ → ℤ → ℝ),
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, (∑ t ∈ T p, μ p t) = 1 ∧ ∀ t ∈ T p, 0 ≤ μ p t) →
    ∃ (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ),
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ e.card ≤ H.card ∧
        ∃ b : ℕ, ∀ q ∈ e, q ≡ b [MOD p]) ∧
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0 ≤ w p e) ∧
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) =
        ∑ t ∈ (T p).filter (fun t => ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p), μ p t)) → (∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    4*(c*X*log X*log U/U) < X*X ∧
      U^3 + X/log X < 40*c*X*U/log X) → (∃ c K : ℝ, 0<c ∧ 3≤K ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    let y := c*X*log X*log U/U
    let z := X^(log U/(4*U))
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ a : ℕ → ℕ,
    let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
    ∃ (V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      V ⊆ Q ∧ (∀ r ∈ V, 4*r < x*x) ∧ U^3 < V.card ∧ V.card ≤ x^100 ∧ (V.card:ℝ) ≤ K*X*U/log X ∧
      ((Q\V).card:ℝ) ≤ K*X/log X ∧ 3≤C ∧ C≤K ∧
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X) ∧
        ∃ b : ℕ, ∀ q ∈ e, q ≡ b [MOD p]) ∧
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) ∧
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) ∧
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2)) := by
  classical
  intro model push growth
  obtain ⟨c,K,hc,hK,model⟩ := model
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [model, growth c hc, ev_log 1, eventually_ge_atTop (1:ℕ)] with x hx hg hlog xpos
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  obtain ⟨a,H,T,μ,C,ql,qu,hs,cmin,cmax,law,sparse,exc⟩ := hx
  refine ⟨a,?_⟩
  let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
    ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
  let mass (p q : ℕ) := ∑ t ∈ (T p).filter (fun t => ∃ h ∈ H, (q : ℤ) = t + (h : ℤ)*p), μ p t
  let B := Q.filter (fun q => 1/U^2 < |(∑ p ∈ P, mass p q)-C|)
  let V := Q \ B
  have vsub : V ⊆ Q := sdiff_subset
  have bsub : B ⊆ Q := filter_subset _ _
  have partition : V.card + B.card = Q.card := card_sdiff_add_card_eq_card bsub
  have partR : (V.card : ℝ) + B.card = Q.card := by exact_mod_cast partition
  have short (q : ℕ) (hq : q ∈ V) : 4*q < x*x := by
    have hy : 0 ≤ y := by
      by_contra! h
      have upper := (mem_Ioc.mp (mem_filter.mp (vsub hq)).1).2
      change q ≤ ⌊y⌋₊ at upper
      rw [Nat.floor_of_nonpos h.le] at upper
      have lower := (mem_Ioc.mp (mem_filter.mp (vsub hq)).1).1
      omega
    have bound : (q:ℝ) ≤ y := (Nat.le_floor_iff hy).mp (mem_Ioc.mp (mem_filter.mp (vsub hq)).1).2
    have shortR : 4*(q:ℝ) < (x:ℝ)*x := (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 4)).trans_lt hg.1
    exact_mod_cast shortR
  have ids : Q \ V = B := Finset.sdiff_sdiff_eq_self bsub
  change (B.card : ℝ) ≤ X/log X at exc
  change 40*c*X*U/log X ≤ Q.card at ql
  have large := hg.2
  change U^3 + X/log X < 40*c*X*U/log X at large
  obtain ⟨E,w,edge,prob,hit⟩ := push P V H T μ
    (fun p hp => (mem_filter.mp hp).2.pos) law
  have poly : V.card ≤ x^100 := by
    calc V.card ≤ (Finset.range (x^2)).card := Finset.card_le_card (fun q hq => Finset.mem_range.mpr (by have hs := short q hq; rw [pow_two]; omega))
         _ = x^2 := Finset.card_range _
         _ ≤ x^100 := Nat.pow_le_pow_right xpos (by decide)
  refine ⟨V,E,w,C,vsub,short,by linarith,poly,
    (Nat.cast_le.mpr (card_le_card vsub)).trans qu,?_,cmin,cmax,?_,prob,?_,?_⟩
  · rw [ids]
    have h : 0 ≤ X/log X := div_nonneg (Nat.cast_nonneg _) (by linarith)
    exact exc.trans (by calc
      X/log X ≤ K*(X/log X) := le_mul_of_one_le_left h (by linarith)
      _ = K*X/log X := by ring)
  · intro p hp e he
    obtain ⟨sub,card,label⟩ := edge p hp e he
    exact ⟨sub,(Nat.cast_le.mpr card).trans hs,label⟩
  · intro p hp q hq
    rw [hit p hp q hq]
    exact sparse p hp q (vsub hq)
  · intro q hq
    have outside := (mem_sdiff.mp hq).2
    have good : |(∑ p ∈ P, mass p q)-C| ≤ 1/U^2 := by
      by_contra! bad
      exact outside (mem_filter.mpr ⟨vsub hq,bad⟩)
    have eq : (∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e) = ∑ p ∈ P, mass p q :=
      Finset.sum_congr rfl (fun p hp => hit p hp q hq)
    change |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2
    rwa [eq]
lemma stage3 : (∃ c K : ℝ, 0<c ∧ 3≤K ∧ ∀ᶠ x : ℕ in atTop,
    let X : ℝ := x
    let U := log (log X)
    let y := c*X*log X*log U/U
    let z := X^(log U/(4*U))
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ a : ℕ → ℕ,
    let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
      ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
    ∃ (V : Finset ℕ) (E : ℕ → Finset (Finset ℕ)) (w : ℕ → Finset ℕ → ℝ) (C : ℝ),
      V ⊆ Q ∧ (∀ r ∈ V, 4*r < x*x) ∧ U^3 < V.card ∧ V.card ≤ x^100 ∧ (V.card:ℝ) ≤ K*X*U/log X ∧
      ((Q\V).card:ℝ) ≤ K*X/log X ∧ 3≤C ∧ C≤K ∧
      (∀ p ∈ P, ∀ e ∈ E p, e ⊆ V ∧ (e.card:ℝ) ≤ √(log X) ∧
        ∃ b : ℕ, ∀ q ∈ e, q ≡ b [MOD p]) ∧
      (∀ p ∈ P, (∑ e ∈ E p, w p e)=1 ∧ ∀ e ∈ E p, 0≤w p e) ∧
      (∀ p ∈ P, ∀ q ∈ V, (∑ e ∈ (E p).filter (q ∈ ·), w p e) ≤ X^(-3/5:ℝ)) ∧
      (∀ q ∈ V, |(∑ p ∈ P, ∑ e ∈ (E p).filter (q ∈ ·), w p e)-C| ≤ 1/U^2)) → stepH3 → (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ᶠ x : ℕ in atTop, ∃ a : ℕ → ℕ,
    ({q : ℕ | q.Prime ∧ x < q ∧
        (q : ℝ) ≤ c * (x : ℝ) * Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) /
          Real.log (Real.log (x : ℝ)) ∧
        ∀ p : ℕ, p.Prime →
          (Real.log (x : ℝ) ^ 20 < (p : ℝ) ∧
              (p : ℝ) ≤ (x : ℝ) ^
                (Real.log (Real.log (Real.log (x : ℝ))) / (4 * Real.log (Real.log (x : ℝ)))) ∨
            x < 2 * p ∧ p ≤ x) →
          ¬ q ≡ a p [MOD p]}.ncard : ℝ) ≤ K * (x : ℝ) / Real.log (x : ℝ)) := by
  classical
  intro model rounding
  obtain ⟨c, K, hc, hK, good⟩ := model
  obtain ⟨D, hD, round⟩ := rounding K hK
  refine ⟨c, hc, K+D*K, ?_⟩
  filter_upwards [good, round, ev_log 1,
    ev_log2 1] with x hg hr hlog hlog₂
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  obtain ⟨a, V, E, w, C, _, small, big, poly, vupper, exceptional, hC, hCK, edges, prob, sparse, degrees⟩ := hg
  let Q := (Ioc x ⌊y⌋₊).filter (fun q => q.Prime ∧
    ∀ p : ℕ, p.Prime → p ∉ P → log X^20 < p → (p:ℝ) ≤ z → ¬q ≡ a p [MOD p])
  have large (p : ℕ) (hp : p ∈ P) : p.Prime ∧ x < 2*p := by
    obtain ⟨hm, pr⟩ := Finset.mem_filter.mp hp
    have lower := (Finset.mem_Ioc.mp hm).1
    exact ⟨pr, by omega⟩
  have psize : P.card ≤ x := by
    have le := Finset.card_le_card (Finset.filter_subset Nat.Prime (Ioc (x/2) x))
    simpa [P] using le.trans (show (Ioc (x/2) x).card ≤ x by simp)
  obtain ⟨f, choices, leftover⟩ := hr P V E w C psize big poly hC hCK
    (fun p hp e he => ⟨(edges p hp e he).1, (edges p hp e he).2.1⟩) prob sparse degrees
    (fun q hq r hr' qr => pair_weight P E w qr (small r hr') large
      (fun p hp e he => (edges p hp e he).2.2) (fun p hp => (prob p hp).2)
      (Real.rpow_nonneg (Nat.cast_nonneg x) _) (fun p hp => sparse p hp q hq))
  let b (p : ℕ) : ℕ := if hp : p ∈ P then
    if he : f p ∈ E p then Classical.choose ((edges p hp (f p) he).2.2) else 0 else a p
  have chosen (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ f p) : q ≡ b p [MOD p] := by
    rcases choices p hp with hem | he
    · simp [hem] at hq
    · simpa only [b, dif_pos hp, dif_pos he] using
        (Classical.choose_spec ((edges p hp (f p) he).2.2)) q hq
  refine ⟨b, ?_⟩
  let T : Set ℕ := {q | q.Prime ∧ x < q ∧ (q:ℝ) ≤ y ∧ ∀ p : ℕ, p.Prime →
    (log X^20 < p ∧ (p:ℝ) ≤ z ∨ x < 2*p ∧ p ≤ x) → ¬q ≡ b p [MOD p]}
  change (T.ncard:ℝ) ≤ (K+D*K)*X/log X
  have contained : T ⊆ (↑((Q\V) ∪ (V\P.biUnion f)) : Set ℕ) := by
    intro q hq
    obtain ⟨prime, low, high, missed⟩ := hq
    have inQ : q ∈ Q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨low, Nat.le_floor high⟩, prime, ?_⟩
      intro p pp hp lo hi hit
      apply missed p pp (Or.inl ⟨lo,hi⟩)
      simpa only [b, dif_neg hp] using hit
    by_cases hv : q ∈ V
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hv, ?_⟩))
      intro hu
      obtain ⟨p, hp, inc⟩ := Finset.mem_biUnion.mp hu
      have endp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      exact missed p (large p hp).1 (Or.inr ⟨(large p hp).2, endp⟩) (chosen p hp q inc)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨inQ,hv⟩))
  have count : T.ncard ≤ (Q\V).card + (V\P.biUnion f).card := by
    have le := Set.ncard_le_ncard contained (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at le
    exact le.trans (Finset.card_union_le _ _)
  have countR : (T.ncard:ℝ) ≤ ((Q\V).card:ℝ) + ((V\P.biUnion f).card:ℝ) := by exact_mod_cast count
  change ((Q\V).card:ℝ) ≤ K*X/log X at exceptional
  change (V.card:ℝ) ≤ K*X*U/log X at vupper
  change ((V\P.biUnion f).card:ℝ) ≤ D*V.card/U at leftover
  have hU : 0 < U := lt_of_lt_of_le zero_lt_one hlog₂
  have lx : 0 < log X := lt_of_lt_of_le zero_lt_one hlog
  calc
    (T.ncard:ℝ) ≤ K*X/log X + D*V.card/U := countR.trans (add_le_add exceptional leftover)
    _ ≤ K*X/log X + D*(K*X*U/log X)/U := by gcongr
    _ = (K+D*K)*X/log X := by field_simp
private theorem r2_main : stepH1 → stepH2 → stepH3 → FGKMT_R1.stepH1 := by
  classical
  intro h1 h2 h3
  obtain ⟨c,hc,K,h⟩ := stage3 (stage2 (stage1 h1 h2) pushEdge growth) h3
  refine ⟨c,hc,max K 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),?_⟩
  filter_upwards [h, ev_log 1] with x hx hlog
  obtain ⟨a, ha⟩ := hx
  refine ⟨a,a,?_⟩
  let X : ℝ := x
  let y := c*X*log X*log (log (log X))/log (log X)
  let z := X^(log (log (log X))/(4*log (log X)))
  let A := (Ioc x ⌊y⌋₊).filter fun q => q.Prime ∧
    (∀ s ≤ ⌊z⌋₊, s.Prime → log X ^ 20 < s → ¬q ≡ a s [MOD s]) ∧
    (∀ p ≤ x, p.Prime → X/2 < p → ¬q ≡ a p [MOD p])
  let T : Set ℕ := {q : ℕ | q.Prime ∧ x < q ∧ (q:ℝ) ≤ y ∧ ∀ p : ℕ, p.Prime →
    (log X^20 < p ∧ (p:ℝ) ≤ z ∨ x < 2*p ∧ p ≤ x) → ¬q ≡ a p [MOD p]}
  have fin : T.Finite := by
    apply (Finset.finite_toSet (Ioc x ⌊y⌋₊)).subset
    intro q hq
    exact mem_Ioc.mpr ⟨hq.2.1,Nat.le_floor hq.2.2.1⟩
  have incl : (A:Set ℕ) ⊆ T := by
    intro q hq
    obtain ⟨interval,pr,sm,lg⟩ := mem_filter.mp hq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp interval
    have ypos : 0 ≤ y := by
      by_contra! hy
      rw [Nat.floor_of_nonpos hy.le] at hi
      omega
    refine ⟨pr,lo,(Nat.le_floor_iff ypos).mp hi,?_⟩
    intro p pp hp
    rcases hp with ⟨lb,ub⟩|⟨lb,ub⟩
    · exact sm p (Nat.le_floor ub) pp lb
    · apply lg p ub pp
      have rel : (x:ℝ) < 2*(p:ℝ) := by exact_mod_cast lb
      change (x:ℝ)/2 < p
      linarith
  have bound := Set.ncard_le_ncard incl fin
  rw [Set.ncard_coe_finset] at bound
  change (A.card:ℝ) ≤ max K 1 * X / log X
  change (T.ncard:ℝ) ≤ K * X / log X at ha
  exact (Nat.cast_le.mpr bound).trans (ha.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)) (by change 0 ≤ log (x:ℝ); linarith)))
end FGKMT_R2

end Comp_R1_H1_R1

section Comp_R1_H1_R1_H2_R1
namespace FGKMT_R3
open Finset Filter Real
open scoped Classical
private lemma int_dvd_sub_of_emod_eq {a b m : ℤ} (h : a % m = b % m) : m ∣ (a - b) :=
  Int.modEq_iff_dvd.mp h.symm
private lemma prime_divisors_int_card_le {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime)
    {d : ℤ} (hd : d ≠ 0) {B : ℝ} (hB : (d.natAbs : ℝ) ≤ B) :
    ((S.filter (fun s : ℕ => (s : ℤ) ∣ d)).card : ℝ) ≤ Real.log B / Real.log 2 := by
  have hd0 : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hsub : S.filter (fun s : ℕ => (s : ℤ) ∣ d) ⊆ d.natAbs.primeFactors := by
    intro s hs
    obtain ⟨hsS, hsd⟩ := Finset.mem_filter.mp hs
    exact Nat.mem_primeFactors.mpr ⟨hS s hsS, Int.natCast_dvd.mp hsd, hd0.ne'⟩
  have hpow : 2 ^ d.natAbs.primeFactors.card ≤ d.natAbs := by
    have h1 : 2 ^ d.natAbs.primeFactors.card ≤ ∏ p ∈ d.natAbs.primeFactors, p := by
      simpa using Finset.prod_le_prod' (s := d.natAbs.primeFactors)
        (f := fun _ => (2 : ℕ)) (g := id) (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    exact h1.trans (Nat.le_of_dvd hd0 d.natAbs.prod_primeFactors_dvd)
  have hpowR : (2 : ℝ) ^ d.natAbs.primeFactors.card ≤ B :=
    (by exact_mod_cast hpow : (2 : ℝ) ^ d.natAbs.primeFactors.card ≤ d.natAbs).trans hB
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hcard : ((S.filter (fun s : ℕ => (s : ℤ) ∣ d)).card : ℝ) ≤ d.natAbs.primeFactors.card := by
    exact_mod_cast Finset.card_le_card hsub
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hl2]
  nlinarith only [hlog, hcard, hl2]
private lemma sum_ind_avoid {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime)
    (F : ∀ s : S, Finset (Fin s.val)) :
    (∑ a : ∀ s : S, Fin s.val, if ∀ s : S, a s ∉ F s then (1 : ℝ) else 0) =
      (Fintype.card (∀ s : S, Fin s.val) : ℝ) *
        ∏ s : S, (1 - ((F s).card : ℝ) / (s.val : ℝ)) := by
  have heq : (Finset.univ : Finset (∀ s : S, Fin s.val)).filter (fun a => ∀ s : S, a s ∉ F s) =
      Fintype.piFinset (fun s : S => (Finset.univ : Finset (Fin s.val)) \ F s) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_sdiff]
  have hcard : ((Finset.univ : Finset (∀ s : S, Fin s.val)).filter (fun a => ∀ s : S, a s ∉ F s)).card =
      ∏ s : S, (s.val - (F s).card) := by
    rw [heq, Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro s _
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hD : (Fintype.card (∀ s : S, Fin s.val) : ℝ) = ∏ s : S, (s.val : ℝ) := by
    simp [Fintype.card_pi]
  rw [Finset.sum_boole, hcard, hD, Nat.cast_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  have hspos : (0 : ℝ) < s.val := by exact_mod_cast (hS s.val s.property).pos
  have hle : (F s).card ≤ s.val := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (F s)
  rw [Nat.cast_sub hle]
  field_simp [hspos.ne']
private lemma mod_fin_inj {s p : ℕ} (hs : s.Prime) (hp : p.Prime) (hne : s ≠ p)
    {H : Finset ℕ} (hHs : ∀ h ∈ H, h < s) (t : ℤ) :
    Set.InjOn (fun h : ℕ =>
      (⟨((t + (h : ℤ) * (p : ℤ)) % (s : ℤ)).toNat,
        by
          have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
          have h1 := Int.emod_lt_of_pos (t + (h : ℤ) * (p : ℤ)) hs0
          have h2 := Int.emod_nonneg (t + (h : ℤ) * (p : ℤ)) hs0.ne'
          omega⟩ : Fin s)) (H : Set ℕ) := by
  intro h₁ hh₁ h₂ hh₂ heq
  have hs0 : (0 : ℤ) < s := by exact_mod_cast hs.pos
  have hv : ((t + (h₁ : ℤ) * (p : ℤ)) % (s : ℤ)).toNat =
      ((t + (h₂ : ℤ) * (p : ℤ)) % (s : ℤ)).toNat := congrArg Fin.val heq
  have hmod : (t + (h₁ : ℤ) * (p : ℤ)) % (s : ℤ) = (t + (h₂ : ℤ) * (p : ℤ)) % (s : ℤ) := by
    have ha := Int.emod_nonneg (t + (h₁ : ℤ) * (p : ℤ)) hs0.ne'
    have hb := Int.emod_nonneg (t + (h₂ : ℤ) * (p : ℤ)) hs0.ne'
    omega
  have hdvd : (s : ℤ) ∣ ((t + (h₁ : ℤ) * (p : ℤ)) - (t + (h₂ : ℤ) * (p : ℤ))) :=
    int_dvd_sub_of_emod_eq hmod
  have hdvd' : (s : ℤ) ∣ (((h₁ : ℤ) - (h₂ : ℤ)) * (p : ℤ)) := by
    convert hdvd using 1; ring
  have hnat : s ∣ ((h₁ : ℤ) - (h₂ : ℤ)).natAbs * p := by
    have := Int.natCast_dvd.mp hdvd'
    simpa [Int.natAbs_mul] using this
  have hcop : Nat.Coprime s p := (Nat.coprime_primes hs hp).mpr hne
  have hs_div : s ∣ ((h₁ : ℤ) - (h₂ : ℤ)).natAbs := hcop.dvd_of_dvd_mul_right hnat
  have hlt : ((h₁ : ℤ) - (h₂ : ℤ)).natAbs < s := by
    have h1 := hHs h₁ hh₁
    have h2 := hHs h₂ hh₂
    omega
  have hzero : ((h₁ : ℤ) - (h₂ : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hs_div hlt
  omega
private lemma sigma_r_lower {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {r : ℕ}
    (hr : ∀ s ∈ S, (2 * r : ℝ) ≤ s) :
    (∏ s ∈ S, (1 - 1 / (s : ℝ))) ^ (2 * r) ≤ ∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ)) ∧
      0 < ∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ)) := by
  have hfac : ∀ s ∈ S, 0 < 1 - (r : ℝ) / (s : ℝ) := by
    intro s hs
    have hspos : (0 : ℝ) < s := by exact_mod_cast (hS s hs).pos
    have h2r := hr s hs
    have : (r : ℝ) / s ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h2r]
    linarith only [this]
  refine ⟨?_, Finset.prod_pos hfac⟩
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro s hs
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (hS s hs).two_le
    have hnn : 0 ≤ 1 - 1 / (s : ℝ) := by
      have : 1 / (s : ℝ) ≤ 1 := (div_le_one (by linarith only [hs2])).mpr (by linarith only [hs2])
      linarith only [this]
    exact pow_nonneg hnn _
  · intro s hs
    have hspos : (0 : ℝ) < s := by exact_mod_cast (hS s hs).pos
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (hS s hs).two_le
    have h2r := hr s hs
    set u : ℝ := (r : ℝ) / s
    have hu0 : 0 ≤ u := by positivity
    have hu_half : u ≤ 1 / 2 := by
      dsimp [u]
      rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h2r]
    have hnn : 0 ≤ 1 - 1 / (s : ℝ) := by
      have : 1 / (s : ℝ) ≤ 1 := (div_le_one hspos).mpr (by linarith only [hs2])
      linarith only [this]
    have h1 : (1 - 1 / (s : ℝ)) ^ (2 * r) ≤ Real.exp (-(2 * u)) := by
      calc (1 - 1 / (s : ℝ)) ^ (2 * r)
          ≤ (Real.exp (-(1 / (s : ℝ)))) ^ (2 * r) :=
            pow_le_pow_left₀ hnn (by linarith only [Real.add_one_le_exp (-(1 / (s : ℝ)))]) _
        _ = Real.exp ((2 * r : ℕ) * -(1 / (s : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(2 * u)) := by
            congr 1; push_cast; dsimp [u]; ring
    have h2 : Real.exp (-(2 * u)) ≤ 1 - u := by
      have hexp_pos : 0 < Real.exp (2 * u) := Real.exp_pos _
      have hexp_ge : 1 + 2 * u ≤ Real.exp (2 * u) := by
        linarith only [Real.add_one_le_exp (2 * u)]
      have hmul : 1 ≤ (1 - u) * Real.exp (2 * u) := by
        have hpoly : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith only [hu0, hu_half]
        exact hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge (by linarith only [hu_half]))
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hexp_pos]
      exact hmul
    exact h1.trans h2
private lemma prod_pair_disjoint {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {r : ℕ}
    {L : ℝ} (hL : 0 < L) (minS : ∀ s ∈ S, L ≤ s) (hr : ∀ s ∈ S, (2 * r : ℝ) ≤ s)
    (c : S → ℕ) (hle : ∀ s : S, c s ≤ s.val) (Bad : Finset ℕ)
    (hge : ∀ s : S, r ≤ c s) (hgood : ∀ s : S, s.val ∉ Bad → 2 * r ≤ c s) :
    (∏ s : S, (1 - (c s : ℝ) / (s.val : ℝ))) ≤
      (∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 * Real.exp ((Bad.card : ℝ) * (2 * (r : ℝ) / L)) := by
  let extra : S → ℝ := fun s => if s.val ∈ Bad then 2 * (r : ℝ) / L else 0
  have hprod_eq : (∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 =
      ∏ s : S, (1 - (r : ℝ) / (s.val : ℝ)) ^ 2 := by
    rw [← Finset.prod_pow, Finset.prod_coe_sort S (fun s : ℕ => (1 - (r : ℝ) / (s : ℝ)) ^ 2)]
  have hloc : ∀ s : S, 1 - (c s : ℝ) / (s.val : ℝ) ≤
      (1 - (r : ℝ) / (s.val : ℝ)) ^ 2 * Real.exp (extra s) := by
    intro s
    have hspos : (0 : ℝ) < s.val := by exact_mod_cast (hS s.val s.property).pos
    have h2r := hr s.val s.property
    have hLs := minS s.val s.property
    by_cases hb : s.val ∈ Bad
    · simp only [extra, hb, if_true]
      have hgeR : (r : ℝ) ≤ c s := by exact_mod_cast hge s
      have h1 : 1 - (c s : ℝ) / (s.val : ℝ) ≤ 1 - (r : ℝ) / (s.val : ℝ) := by
        have := div_le_div_of_nonneg_right hgeR hspos.le
        linarith only [this]
      set u : ℝ := (r : ℝ) / (s.val : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu_half : u ≤ 1 / 2 := by
        dsimp [u]
        rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℝ) < 2)]
        linarith only [h2r]
      have h1mu : 0 < 1 - u := by linarith only [hu_half]
      have hinv : 1 / (1 - u) ≤ Real.exp (2 * (r : ℝ) / L) := by
        have hstep1 : 1 / (1 - u) ≤ 1 + 2 * u := by
          rw [div_le_iff₀ h1mu]; nlinarith only [hu0, hu_half]
        have hstep2 : 2 * u ≤ 2 * (r : ℝ) / L := by
          dsimp [u]
          have hdiv : (r : ℝ) / (s.val : ℝ) ≤ (r : ℝ) / L :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg r) hL hLs
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
        have hstep3 : 1 + 2 * (r : ℝ) / L ≤ Real.exp (2 * (r : ℝ) / L) := by
          linarith only [Real.add_one_le_exp (2 * (r : ℝ) / L)]
        linarith only [hstep1, hstep2, hstep3]
      calc 1 - (c s : ℝ) / (s.val : ℝ)
          ≤ 1 - u := h1
        _ = (1 - u) ^ 2 * (1 / (1 - u)) := by field_simp [h1mu.ne']
        _ ≤ (1 - u) ^ 2 * Real.exp (2 * (r : ℝ) / L) :=
            mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    · simp only [extra, hb, if_false, Real.exp_zero, mul_one]
      have h2r_le : (2 * r : ℝ) ≤ c s := by exact_mod_cast hgood s hb
      have h1 : 1 - (c s : ℝ) / (s.val : ℝ) ≤ 1 - (2 * r : ℝ) / (s.val : ℝ) := by
        have := div_le_div_of_nonneg_right h2r_le hspos.le
        linarith only [this]
      have h2 : 1 - (2 * r : ℝ) / (s.val : ℝ) ≤ (1 - (r : ℝ) / (s.val : ℝ)) ^ 2 := by
        have hsq : 0 ≤ ((r : ℝ) / (s.val : ℝ)) ^ 2 := sq_nonneg _
        have : (1 - (r : ℝ) / (s.val : ℝ)) ^ 2 =
            1 - (2 * r : ℝ) / (s.val : ℝ) + ((r : ℝ) / (s.val : ℝ)) ^ 2 := by ring
        linarith only [hsq, this]
      exact h1.trans h2
  have hnn : ∀ s : S, 0 ≤ 1 - (c s : ℝ) / (s.val : ℝ) := by
    intro s
    have hspos : (0 : ℝ) < s.val := by exact_mod_cast (hS s.val s.property).pos
    have hleR : (c s : ℝ) ≤ s.val := by exact_mod_cast hle s
    have : (c s : ℝ) / (s.val : ℝ) ≤ 1 := (div_le_one hspos).mpr hleR
    linarith only [this]
  have hsum_extra : (∑ s : S, extra s) ≤ (Bad.card : ℝ) * (2 * (r : ℝ) / L) := by
    have h1 : ∑ s : S, extra s =
        ∑ s ∈ S, (if s ∈ Bad then 2 * (r : ℝ) / L else 0) :=
      Finset.sum_coe_sort S (fun s => if s ∈ Bad then 2 * (r : ℝ) / L else 0)
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : S.filter (· ∈ Bad) ⊆ Bad := fun s hs => (Finset.mem_filter.mp hs).2
    have hc : ((S.filter (· ∈ Bad)).card : ℝ) ≤ Bad.card := by
      exact_mod_cast Finset.card_le_card hsub
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  calc (∏ s : S, (1 - (c s : ℝ) / (s.val : ℝ)))
      ≤ ∏ s : S, ((1 - (r : ℝ) / (s.val : ℝ)) ^ 2 * Real.exp (extra s)) :=
        Finset.prod_le_prod (fun s _ => hnn s) (fun s _ => hloc s)
    _ = (∏ s : S, (1 - (r : ℝ) / (s.val : ℝ)) ^ 2) * Real.exp (∑ s : S, extra s) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ = (∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 * Real.exp (∑ s : S, extra s) := by
        rw [hprod_eq]
    _ ≤ (∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 * Real.exp ((Bad.card : ℝ) * (2 * (r : ℝ) / L)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_extra) (sq_nonneg _)
private lemma prod_pair_shared {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) {r : ℕ} (hr1 : 1 ≤ r)
    {L : ℝ} (hL : 0 < L) (minS : ∀ s ∈ S, L ≤ s) (hr : ∀ s ∈ S, (2 * r : ℝ) ≤ s)
    (c : S → ℕ) (hle : ∀ s : S, c s ≤ s.val) (Bad : Finset ℕ)
    (hge : ∀ s : S, r ≤ c s) (hgood : ∀ s : S, s.val ∉ Bad → 2 * r - 1 ≤ c s) :
    (∏ s : S, (1 - (c s : ℝ) / (s.val : ℝ))) ≤
      ((∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 / (∏ s ∈ S, (1 - 1 / (s : ℝ)))) *
        Real.exp ((Bad.card : ℝ) * (2 * (r : ℝ) / L)) := by
  let extra : S → ℝ := fun s => if s.val ∈ Bad then 2 * (r : ℝ) / L else 0
  have hprod_eq : (∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 / (∏ s ∈ S, (1 - 1 / (s : ℝ))) =
      ∏ s : S, ((1 - (r : ℝ) / (s.val : ℝ)) ^ 2 / (1 - 1 / (s.val : ℝ))) := by
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib,
      Finset.prod_coe_sort S (fun s : ℕ => (1 - (r : ℝ) / (s : ℝ)) ^ 2 / (1 - 1 / (s : ℝ)))]
  have hloc : ∀ s : S, 1 - (c s : ℝ) / (s.val : ℝ) ≤
      ((1 - (r : ℝ) / (s.val : ℝ)) ^ 2 / (1 - 1 / (s.val : ℝ))) * Real.exp (extra s) := by
    intro s
    have hspos : (0 : ℝ) < s.val := by exact_mod_cast (hS s.val s.property).pos
    have hs2 : (2 : ℝ) ≤ s.val := by exact_mod_cast (hS s.val s.property).two_le
    have h2r := hr s.val s.property
    have hLs := minS s.val s.property
    have h1ms : 0 < 1 - 1 / (s.val : ℝ) := by
      have : 1 / (s.val : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hs2
      linarith only [this]
    by_cases hb : s.val ∈ Bad
    · simp only [extra, hb, if_true]
      have hgeR : (r : ℝ) ≤ c s := by exact_mod_cast hge s
      have h1 : 1 - (c s : ℝ) / (s.val : ℝ) ≤ 1 - (r : ℝ) / (s.val : ℝ) := by
        have := div_le_div_of_nonneg_right hgeR hspos.le
        linarith only [this]
      set u : ℝ := (r : ℝ) / (s.val : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu_half : u ≤ 1 / 2 := by
        dsimp [u]
        rw [div_le_div_iff₀ hspos (by norm_num : (0 : ℝ) < 2)]
        linarith only [h2r]
      have h1mu : 0 < 1 - u := by linarith only [hu_half]
      have hinv : (1 - 1 / (s.val : ℝ)) / (1 - u) ≤ Real.exp (2 * (r : ℝ) / L) := by
        have hstep0 : (1 - 1 / (s.val : ℝ)) / (1 - u) ≤ 1 / (1 - u) := by
          apply div_le_div_of_nonneg_right _ h1mu.le
          have : 0 ≤ 1 / (s.val : ℝ) := by positivity
          linarith only [this]
        have hstep1 : 1 / (1 - u) ≤ 1 + 2 * u := by
          rw [div_le_iff₀ h1mu]; nlinarith only [hu0, hu_half]
        have hstep2 : 2 * u ≤ 2 * (r : ℝ) / L := by
          dsimp [u]
          have hdiv : (r : ℝ) / (s.val : ℝ) ≤ (r : ℝ) / L :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg r) hL hLs
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
        have hstep3 : 1 + 2 * (r : ℝ) / L ≤ Real.exp (2 * (r : ℝ) / L) := by
          linarith only [Real.add_one_le_exp (2 * (r : ℝ) / L)]
        linarith only [hstep0, hstep1, hstep2, hstep3]
      have hfac_nn : 0 ≤ (1 - u) ^ 2 / (1 - 1 / (s.val : ℝ)) :=
        div_nonneg (sq_nonneg _) h1ms.le
      have hcancel : 1 - u = ((1 - u) ^ 2 / (1 - 1 / (s.val : ℝ))) *
          ((1 - 1 / (s.val : ℝ)) / (1 - u)) := by
        set v : ℝ := 1 - 1 / (s.val : ℝ)
        have hv : v ≠ 0 := h1ms.ne'
        field_simp [h1mu.ne', hv]
      calc 1 - (c s : ℝ) / (s.val : ℝ)
          ≤ 1 - u := h1
        _ = ((1 - u) ^ 2 / (1 - 1 / (s.val : ℝ))) * ((1 - 1 / (s.val : ℝ)) / (1 - u)) := hcancel
        _ ≤ ((1 - u) ^ 2 / (1 - 1 / (s.val : ℝ))) * Real.exp (2 * (r : ℝ) / L) :=
            mul_le_mul_of_nonneg_left hinv hfac_nn
    · simp only [extra, hb, if_false, Real.exp_zero, mul_one]
      have h2r1 : (2 * r - 1 : ℕ) ≤ c s := hgood s hb
      have h2r1R : (2 * (r : ℝ) - 1) ≤ c s := by
        have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
        rw [← hcast]
        exact_mod_cast h2r1
      have h1 : 1 - (c s : ℝ) / (s.val : ℝ) ≤ 1 - (2 * (r : ℝ) - 1) / (s.val : ℝ) := by
        have := div_le_div_of_nonneg_right h2r1R hspos.le
        linarith only [this]
      have h2 : 1 - (2 * (r : ℝ) - 1) / (s.val : ℝ) ≤
          (1 - (r : ℝ) / (s.val : ℝ)) ^ 2 / (1 - 1 / (s.val : ℝ)) := by
        rw [le_div_iff₀ h1ms]
        have hdiff : (1 - (r : ℝ) / (s.val : ℝ)) ^ 2 -
            (1 - (2 * (r : ℝ) - 1) / (s.val : ℝ)) * (1 - 1 / (s.val : ℝ)) =
            (((r : ℝ) - 1) / (s.val : ℝ)) ^ 2 := by
          field_simp [hspos.ne']; ring
        have hsq : 0 ≤ (((r : ℝ) - 1) / (s.val : ℝ)) ^ 2 := sq_nonneg _
        linarith only [hdiff, hsq]
      exact h1.trans h2
  have hnn : ∀ s : S, 0 ≤ 1 - (c s : ℝ) / (s.val : ℝ) := by
    intro s
    have hspos : (0 : ℝ) < s.val := by exact_mod_cast (hS s.val s.property).pos
    have hleR : (c s : ℝ) ≤ s.val := by exact_mod_cast hle s
    have : (c s : ℝ) / (s.val : ℝ) ≤ 1 := (div_le_one hspos).mpr hleR
    linarith only [this]
  have hsum_extra : (∑ s : S, extra s) ≤ (Bad.card : ℝ) * (2 * (r : ℝ) / L) := by
    have h1 : ∑ s : S, extra s =
        ∑ s ∈ S, (if s ∈ Bad then 2 * (r : ℝ) / L else 0) :=
      Finset.sum_coe_sort S (fun s => if s ∈ Bad then 2 * (r : ℝ) / L else 0)
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : S.filter (· ∈ Bad) ⊆ Bad := fun s hs => (Finset.mem_filter.mp hs).2
    have hc : ((S.filter (· ∈ Bad)).card : ℝ) ≤ Bad.card := by
      exact_mod_cast Finset.card_le_card hsub
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hratio_nn : 0 ≤ (∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 / (∏ s ∈ S, (1 - 1 / (s : ℝ))) := by
    apply div_nonneg (sq_nonneg _)
    apply Finset.prod_nonneg
    intro s hs
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (hS s hs).two_le
    have : 1 / (s : ℝ) ≤ 1 := (div_le_one (by linarith only [hs2])).mpr (by linarith only [hs2])
    linarith only [this]
  calc (∏ s : S, (1 - (c s : ℝ) / (s.val : ℝ)))
      ≤ ∏ s : S, (((1 - (r : ℝ) / (s.val : ℝ)) ^ 2 / (1 - 1 / (s.val : ℝ))) * Real.exp (extra s)) :=
        Finset.prod_le_prod (fun s _ => hnn s) (fun s _ => hloc s)
    _ = (∏ s : S, ((1 - (r : ℝ) / (s.val : ℝ)) ^ 2 / (1 - 1 / (s.val : ℝ)))) *
          Real.exp (∑ s : S, extra s) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ = ((∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 / (∏ s ∈ S, (1 - 1 / (s : ℝ)))) *
          Real.exp (∑ s : S, extra s) := by
        rw [hprod_eq]
    _ ≤ ((∏ s ∈ S, (1 - (r : ℝ) / (s : ℝ))) ^ 2 / (∏ s ∈ S, (1 - 1 / (s : ℝ)))) *
          Real.exp ((Bad.card : ℝ) * (2 * (r : ℝ) / L)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_extra) hratio_nn
private lemma pmf_of_finset_weights (T : Finset ℤ) (w : ℤ → ℝ)
    (hnn : ∀ t, 0 ≤ w t) (hsupp : ∀ t, t ∉ T → w t = 0) (hsum : ∑ t ∈ T, w t = 1) :
    ∃ law : PMF ℤ, ∀ t : ℤ, (law t).toReal = w t := by
  let f : ℤ → ENNReal := fun t => ENNReal.ofReal (w t)
  have hf : HasSum f 1 := by
    have h1 : HasSum f (∑ t ∈ T, f t) :=
      hasSum_sum_of_ne_finset_zero (fun t ht => by simp [f, hsupp t ht])
    have h2 : ∑ t ∈ T, f t = 1 := by
      dsimp [f]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hnn t), hsum, ENNReal.ofReal_one]
    rwa [h2] at h1
  exact ⟨⟨f, hf⟩, fun t => ENNReal.toReal_ofReal (hnn t)⟩
private lemma overflow_sq_bound {Z σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hgt : (1 + δ) * σ < Z) :
    Z / ((1 + δ) * σ) ≤ (Z - σ) ^ 2 / (δ ^ 2 * σ ^ 2) := by
  have h1 : 0 < (1 + δ) * σ := by positivity
  have h2 : 0 < δ ^ 2 * σ ^ 2 := by positivity
  rw [div_le_div_iff₀ h1 h2]
  have hd : 0 < (Z - σ) - δ * σ := by linarith only [hgt]
  have hdt : 0 < δ * σ := mul_pos hδ hσ
  have hZσ : 0 < Z - σ := by linarith only [hd, hdt]
  have hid : (Z - σ) ^ 2 * ((1 + δ) * σ) - Z * (δ ^ 2 * σ ^ 2) =
      ((Z - σ) - δ * σ) * (σ * ((Z - σ) + δ * σ) + (Z - σ) * (δ * σ)) := by ring
  have hpos : 0 < ((Z - σ) - δ * σ) * (σ * ((Z - σ) + δ * σ) + (Z - σ) * (δ * σ)) := by positivity
  linarith only [hid, hpos]
private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
  have h2 : (1 - t) * Real.exp t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have h3 : 0 < 1 - t := by linarith only [ht]
  have h4 : Real.exp t ≤ 1 / (1 - t) := (le_div_iff₀ h3).mpr (by linarith only [h2])
  have h5 : 1 / (1 - t) ≤ 1 + 2 * t := by
    rw [div_le_iff₀ h3]; nlinarith only [ht0, ht]
  exact h4.trans h5
private lemma asymptotic_bounds (c K : ℝ) (hc : 0 < c) (hK : 3 ≤ K) :
    ∀ᶠ x : ℕ in atTop,
      let X : ℝ := x
      let L := Real.log X
      let U := Real.log L
      let y := c * X * L * Real.log U / U
      1 < X ∧ 2 ≤ L ∧ 1 ≤ U ∧ 0 < Real.log U ∧ 0 < y ∧
      4 * K ≤ U ∧
      2 * L ^ (1 / 5 : ℝ) ≤ L ^ 20 ∧
      √L < L ^ 20 ∧
      √L < X / 2 ∧
      2 * √L * X ≤ X ^ 2 ∧
      2 * y + √L * X ≤ X ^ 2 ∧
      L ^ (1 / 5 : ℝ) ≤ √L ∧
      Real.log U ≤ 40 * U ^ 2 ∧
      L ^ (1 / 5 : ℝ) * Real.exp (2 * L ^ (1 / 5 : ℝ) * U) ≤ X ^ (1 / 15 : ℝ) ∧
      L ^ (2 / 5 : ℝ) * Real.exp (2 * L ^ (1 / 5 : ℝ) * U) * X ^ (-2 / 3 : ℝ) ≤ 1 / L ^ 10 ∧
      Real.exp ((L ^ (1 / 5 : ℝ)) ^ 2 * (Real.log (X ^ 2) / Real.log 2) *
        (2 * L ^ (1 / 5 : ℝ) / L ^ 20)) ≤ 1 + 1 / L ^ 10 ∧
      4 * U ^ 4 * (400 * c * U) * (2 * K + 4 * K ^ 2) / L ^ 10 ≤ 1 / 4 ∧
      128 * U ^ 6 * L ^ (1 / 5 : ℝ) * L / L ^ 10 ≤ 1 / 4 := by
  have hL_top : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU_top : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hX_gt1 : ∀ᶠ x : ℕ in atTop, (1 : ℝ) < (x : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 1
  have hL_large : ∀ᶠ x : ℕ in atTop,
      max (max 1000 (16 * c + 16)) (max (64 * 1600 * c * (2 * K + 4 * K ^ 2) + 100) 100000) ≤
        Real.log (x : ℝ) :=
    hL_top.eventually_ge_atTop _
  have hU_large : ∀ᶠ x : ℕ in atTop, max 2 (4 * K) ≤ Real.log (Real.log (x : ℝ)) :=
    hU_top.eventually_ge_atTop _
  have hlog_div : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ≤ (1 / (8 * c + 8)) * (x : ℝ) := by
    have hR : ∀ᶠ X : ℝ in atTop, Real.log X ≤ (1 / (8 * c + 8)) * X := by
      filter_upwards [(isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / (8 * c + 8) by positivity)),
        eventually_ge_atTop (1 : ℝ)] with X hX hX1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hX1), id,
        abs_of_nonneg (by linarith only [hX1])] at hX
      exact hX
    exact tendsto_natCast_atTop_atTop.eventually hR
  filter_upwards [hX_gt1, hL_large, hU_large, hlog_div] with x hX1 hLbig hUbig hLoverX
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  set U : ℝ := Real.log L
  set y : ℝ := c * X * L * Real.log U / U
  have hL1000 : 1000 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLbig
  have hL100k : 100000 ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hLbig
  have hLpos : 0 < L := by linarith only [hL1000]
  have hLge2 : 2 ≤ L := by linarith only [hL1000]
  have hUge2 : 2 ≤ U := le_trans (le_max_left _ _) hUbig
  have hUge4K : 4 * K ≤ U := le_trans (le_max_right _ _) hUbig
  have hUge1 : 1 ≤ U := by linarith only [hUge2]
  have hlogU_pos : 0 < Real.log U := Real.log_pos (by linarith only [hUge2])
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hU_le_rpow : U ≤ 5 * L ^ (1 / 5 : ℝ) := by
    have := Real.log_le_rpow_div hLpos.le (show (0 : ℝ) < 1 / 5 by norm_num)
    linarith only [this]
  have hL15_pos : 0 < L ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hL15_le_sqrt : L ^ (1 / 5 : ℝ) ≤ √L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hLge2]) (by norm_num)
  have hsqrt_le_L : √L ≤ L := by
    rw [Real.sqrt_le_left hLpos.le]; nlinarith only [hLge2]
  have hL15_le_L : L ^ (1 / 5 : ℝ) ≤ L := hL15_le_sqrt.trans hsqrt_le_L
  have hL_le_L20 : L ^ 2 ≤ L ^ 20 :=
    pow_le_pow_right₀ (by linarith only [hLge2]) (by norm_num)
  have h2L15 : 2 * L ^ (1 / 5 : ℝ) ≤ L ^ 20 := by nlinarith only [hL15_le_L, hLge2, hL_le_L20]
  have hsqrt_lt_L20 : √L < L ^ 20 := by nlinarith only [hsqrt_le_L, hLge2, hL_le_L20]
  have h8cL : (8 * c + 8) * L ≤ X := by
    have hmul := mul_le_mul_of_nonneg_left hLoverX (show (0 : ℝ) ≤ 8 * c + 8 by positivity)
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at hmul
    exact hmul
  have hsqrt_lt_half : √L < X / 2 := by nlinarith only [hsqrt_le_L, h8cL, hc, hLpos]
  have h2sqrtX : 2 * √L * X ≤ X ^ 2 := by nlinarith only [hsqrt_lt_half, hX1]
  have hlogU_lt_U : Real.log U < U := by
    have := Real.log_le_sub_one_of_pos (show 0 < U by linarith only [hUge1])
    linarith only [this]
  have hy_le : y ≤ c * X * L := by
    dsimp [y]
    have hdiv : Real.log U / U ≤ 1 := (div_le_one (by linarith only [hUge1])).mpr hlogU_lt_U.le
    calc c * X * L * Real.log U / U = (c * X * L) * (Real.log U / U) := by ring
      _ ≤ (c * X * L) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = c * X * L := mul_one _
  have h2y_sqrt : 2 * y + √L * X ≤ X ^ 2 := by
    nlinarith only [hy_le, h8cL, hsqrt_le_L, hX1, hc, hLpos]
  have hlogU_40 : Real.log U ≤ 40 * U ^ 2 := by nlinarith only [hlogU_lt_U, hUge1]
  have hL25_eq : L ^ (1 / 5 : ℝ) * L ^ (1 / 5 : ℝ) = L ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add hLpos]; norm_num
  have hL25_le_sqrt : L ^ (2 / 5 : ℝ) ≤ √L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hLge2]) (by norm_num)
  have h300 : 300 * √L ≤ L := by
    have hsq : (300 * √L) ^ 2 ≤ L ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hLpos.le]; nlinarith only [hL100k]
    nlinarith only [hsq, Real.sqrt_nonneg L, hLpos]
  have h14 : L ^ (1 / 5 : ℝ) * Real.exp (2 * L ^ (1 / 5 : ℝ) * U) ≤ X ^ (1 / 15 : ℝ) := by
    have hXpos : 0 < X := by linarith only [hX1]
    have hLHS_pos : 0 < L ^ (1 / 5 : ℝ) * Real.exp (2 * L ^ (1 / 5 : ℝ) * U) := by positivity
    rw [← Real.exp_log hLHS_pos, Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul hL15_pos.ne' (Real.exp_pos _).ne', Real.log_rpow hLpos, Real.log_exp]
    have hlogX : Real.log X = L := rfl
    have hlogL : Real.log L = U := rfl
    rw [hlogX, hlogL]
    have h1 : 2 * L ^ (1 / 5 : ℝ) * U ≤ 10 * L ^ (2 / 5 : ℝ) := by
      rw [← hL25_eq]; nlinarith only [hU_le_rpow, hL15_pos]
    linarith only [h1, hU_le_rpow, hL15_le_sqrt, hL25_le_sqrt, h300, hLpos]
  have h15 : L ^ (2 / 5 : ℝ) * Real.exp (2 * L ^ (1 / 5 : ℝ) * U) * X ^ (-2 / 3 : ℝ) ≤
      1 / L ^ 10 := by
    have hXpos : 0 < X := by linarith only [hX1]
    have hL25_pos : 0 < L ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hLHS_pos : 0 < L ^ (2 / 5 : ℝ) * Real.exp (2 * L ^ (1 / 5 : ℝ) * U) * X ^ (-2 / 3 : ℝ) :=
      by positivity
    have hRHS_pos : 0 < 1 / L ^ 10 := by positivity
    rw [← Real.exp_log hLHS_pos, ← Real.exp_log hRHS_pos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hXpos _).ne',
      Real.log_mul hL25_pos.ne' (Real.exp_pos _).ne',
      Real.log_rpow hLpos, Real.log_exp, Real.log_rpow hXpos,
      Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow]
    push_cast
    have hlogX : Real.log X = L := rfl
    have hlogL : Real.log L = U := rfl
    rw [hlogX, hlogL]
    have h1 : 2 * L ^ (1 / 5 : ℝ) * U ≤ 10 * L ^ (2 / 5 : ℝ) := by
      rw [← hL25_eq]; nlinarith only [hU_le_rpow, hL15_pos]
    linarith only [h1, hU_le_rpow, hL15_le_sqrt, hL25_le_sqrt, h300, hLpos]
  have h16 : Real.exp ((L ^ (1 / 5 : ℝ)) ^ 2 * (Real.log (X ^ 2) / Real.log 2) *
      (2 * L ^ (1 / 5 : ℝ) / L ^ 20)) ≤ 1 + 1 / L ^ 10 := by
    set E := (L ^ (1 / 5 : ℝ)) ^ 2 * (Real.log (X ^ 2) / Real.log 2) *
      (2 * L ^ (1 / 5 : ℝ) / L ^ 20)
    have hlog2 : 2 / 3 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlogX2 : Real.log (X ^ 2) / Real.log 2 ≤ 3 * L := by
      rw [Real.log_pow]; push_cast
      rw [div_le_iff₀ (by linarith only [hlog2])]
      nlinarith only [hlog2, hLpos]
    have hE0 : 0 ≤ E := by
      dsimp [E]
      have : 0 ≤ Real.log (X ^ 2) := Real.log_nonneg (by nlinarith only [hX1])
      have : 0 < Real.log 2 := by linarith only [hlog2]
      positivity
    have hE_le : E ≤ 1 / (2 * L ^ 10) := by
      have hL15_3 : (L ^ (1 / 5 : ℝ)) ^ 2 * L ^ (1 / 5 : ℝ) ≤ L ^ 3 := by
        have hsq : (L ^ (1 / 5 : ℝ)) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ hL15_pos.le hL15_le_L 2
        nlinarith only [hsq, hL15_le_L, hL15_pos, hLpos]
      have hE1 : E ≤ L ^ 3 * (3 * L) * (2 / L ^ 20) := by
        have hstep : E = ((L ^ (1 / 5 : ℝ)) ^ 2 * L ^ (1 / 5 : ℝ)) *
            (Real.log (X ^ 2) / Real.log 2) * (2 / L ^ 20) := by
          dsimp [E]; ring
        rw [hstep]
        have hlog_nn : 0 ≤ Real.log (X ^ 2) / Real.log 2 := by
          have : 0 ≤ Real.log (X ^ 2) := Real.log_nonneg (by nlinarith only [hX1])
          have : 0 < Real.log 2 := by linarith only [hlog2]
          positivity
        have hm1 := mul_le_mul hL15_3 hlogX2 hlog_nn (by positivity)
        exact mul_le_mul_of_nonneg_right hm1 (by positivity)
      have hE2 : L ^ 3 * (3 * L) * (2 / L ^ 20) ≤ 1 / (2 * L ^ 10) := by
        rw [le_div_iff₀ (by positivity)]
        have hL6 : 12 ≤ L ^ 6 := by
          have : (1000 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL1000 6
          norm_num at this; linarith only [this]
        have hLHS_eq : L ^ 3 * (3 * L) * (2 / L ^ 20) * (2 * L ^ 10) = 12 / L ^ 6 := by
          field_simp [hLpos.ne']; ring
        rw [hLHS_eq, div_le_one (by positivity)]
        exact hL6
      exact hE1.trans hE2
    have hE_half : E ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ L ^ 10 := one_le_pow₀ (by linarith only [hLge2])
      have : 1 / (2 * L ^ 10) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [this])
      exact hE_le.trans this
    calc Real.exp E ≤ 1 + 2 * E := exp_le_one_add_two_mul hE0 hE_half
      _ ≤ 1 + 2 * (1 / (2 * L ^ 10)) := by linarith only [hE_le]
      _ = 1 + 1 / L ^ 10 := by field_simp [hLpos.ne']
  have hU_le_2sqrt : U ≤ 2 * √L := by
    have := Real.log_le_rpow_div hLpos.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this
    linarith only [this]
  have hU5 : U ^ 5 ≤ 32 * L ^ 3 := by
    have h1 : U ^ 5 ≤ (2 * √L) ^ 5 := pow_le_pow_left₀ (by linarith only [hUge1]) hU_le_2sqrt 5
    have h2 : (2 * √L) ^ 5 = 32 * (√L ^ 2) ^ 2 * √L := by ring
    rw [h2, Real.sq_sqrt hLpos.le] at h1
    nlinarith only [h1, hsqrt_le_L, hLpos]
  have hU6 : U ^ 6 ≤ 64 * L ^ 3 := by
    have h1 : U ^ 6 ≤ (2 * √L) ^ 6 := pow_le_pow_left₀ (by linarith only [hUge1]) hU_le_2sqrt 6
    have h2 : (2 * √L) ^ 6 = 64 * (√L ^ 2) ^ 3 := by ring
    rw [h2, Real.sq_sqrt hLpos.le] at h1
    exact h1
  have h17 : 4 * U ^ 4 * (400 * c * U) * (2 * K + 4 * K ^ 2) / L ^ 10 ≤ 1 / 4 := by
    have hLcoeff : 64 * 1600 * c * (2 * K + 4 * K ^ 2) ≤ L := by
      have := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hLbig
      linarith only [this]
    rw [div_le_iff₀ (by positivity)]
    have hnum : 4 * U ^ 4 * (400 * c * U) * (2 * K + 4 * K ^ 2) =
        1600 * c * (2 * K + 4 * K ^ 2) * U ^ 5 := by ring
    rw [hnum]
    have h1 : 1600 * c * (2 * K + 4 * K ^ 2) * U ^ 5 ≤
        1600 * c * (2 * K + 4 * K ^ 2) * (32 * L ^ 3) :=
      mul_le_mul_of_nonneg_left hU5 (by positivity)
    have hL6_ge : L ^ 3 * L ≤ L ^ 10 / 2 := by
      have h2_le : 2 ≤ L ^ 6 := by
        have : (2 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hLge2 6
        norm_num at this; linarith only [this]
      have : L ^ 10 = L ^ 4 * L ^ 6 := by ring
      have : L ^ 3 * L = L ^ 4 := by ring
      nlinarith only [h2_le, this, ‹L ^ 10 = L ^ 4 * L ^ 6›, pow_pos hLpos 4]
    have h2 : 1600 * c * (2 * K + 4 * K ^ 2) * (32 * L ^ 3) * 2 =
        (64 * 1600 * c * (2 * K + 4 * K ^ 2)) * L ^ 3 := by ring
    have h3 : (64 * 1600 * c * (2 * K + 4 * K ^ 2)) * L ^ 3 ≤ L * L ^ 3 :=
      mul_le_mul_of_nonneg_right hLcoeff (by positivity)
    have h4 : L * L ^ 3 = L ^ 3 * L := by ring
    linarith only [h1, h2, h3, h4, hL6_ge]
  have h18 : 128 * U ^ 6 * L ^ (1 / 5 : ℝ) * L / L ^ 10 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 128 * U ^ 6 * L ^ (1 / 5 : ℝ) * L ≤ 128 * (64 * L ^ 3) * L * L := by
      have hm1 : 128 * U ^ 6 ≤ 128 * (64 * L ^ 3) := by linarith only [hU6]
      have hm2 : 128 * U ^ 6 * L ^ (1 / 5 : ℝ) ≤ 128 * (64 * L ^ 3) * L :=
        mul_le_mul hm1 hL15_le_L hL15_pos.le (by positivity)
      exact mul_le_mul_of_nonneg_right hm2 hLpos.le
    have hL5 : 4 * (128 * 64) ≤ L ^ 5 := by
      have : (1000 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL1000 5
      norm_num at this; linarith only [this]
    have hL10_eq : L ^ 10 = L ^ 5 * L ^ 5 := by ring
    have hRHS : 128 * (64 * L ^ 3) * L * L = (128 * 64) * L ^ 5 := by ring
    nlinarith only [h1, hL5, hL10_eq, hRHS, pow_pos hLpos 5]
  exact ⟨hX1, hLge2, hUge1, hlogU_pos, hy_pos, hUge4K, h2L15, hsqrt_lt_L20, hsqrt_lt_half,
    h2sqrtX, h2y_sqrt, hL15_le_sqrt, hlogU_40, h14, h15, h16, h17, h18⟩
private lemma Z_second_moment {S H : Finset ℕ} {T : Finset ℤ} {p : ℕ} {μ : ℤ → ℝ}
    {X L y : ℝ}
    (hX1 : 1 < X) (hLpos : 0 < L) (_hy_pos : 0 < y)
    (hS_prime : ∀ s ∈ S, s.Prime) (hS_ne : ∀ s ∈ S, s ≠ p)
    (hS_min : ∀ s ∈ S, L ^ 20 ≤ (s : ℝ))
    (hp_prime : p.Prime) (hp_le : (p : ℝ) ≤ X)
    (hr_le : (H.card : ℝ) ≤ L ^ (1 / 5 : ℝ))
    (h2r_le_S : ∀ s ∈ S, (2 * H.card : ℝ) ≤ s)
    (hH_lt_S : ∀ s ∈ S, ∀ h ∈ H, h < s)
    (hHmax : ∀ h ∈ H, (h : ℝ) ≤ √L)
    (hT_le : ∀ t ∈ T, |(t : ℝ)| ≤ y)
    (h2y_sqrt : 2 * y + √L * X ≤ X ^ 2)
    (hμ_nn : ∀ t, 0 ≤ μ t) (hμ_sum : ∑ t ∈ T, μ t = 1)
    (hμ_max : ∀ t, μ t ≤ X ^ (-2 / 3 : ℝ))
    (h16 : Real.exp ((L ^ (1 / 5 : ℝ)) ^ 2 * (Real.log (X ^ 2) / Real.log 2) *
      (2 * L ^ (1 / 5 : ℝ) / L ^ 20)) ≤ 1 + 1 / L ^ 10)
    (hdiag : (H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) / (∏ s ∈ S, (1 - (H.card : ℝ) / (s : ℝ))) ≤
      1 / L ^ 10) :
    let Ω := ∀ s : S, Fin s.val
    let resZ : ℤ → ∀ s : S, Fin s.val := fun n s =>
      ⟨(n % (s.val : ℤ)).toNat, by
        have hs0 : (0 : ℤ) < s.val := by exact_mod_cast (hS_prime s.val s.property).pos
        have h1 := Int.emod_lt_of_pos n hs0
        omega⟩
    let Good : Ω → ℤ → Prop := fun a t =>
      ∀ s : S, a s ∉ H.image (fun h : ℕ => resZ (t + (h : ℤ) * (p : ℤ)) s)
    let Z : Ω → ℝ := fun a => ∑ t ∈ T, if Good a t then μ t else 0
    let σ_r : ℝ := ∏ s ∈ S, (1 - (H.card : ℝ) / (s : ℝ))
    (∑ a : Ω, (Z a - σ_r) ^ 2) ≤ (Fintype.card Ω : ℝ) * (2 / L ^ 10) * σ_r ^ 2 := by
  intro Ω resZ Good Z σ_r
  have hXpos : 0 < X := by linarith only [hX1]
  have hL20_pos : 0 < L ^ 20 := by positivity
  have hΩ_nonempty : Nonempty Ω := ⟨fun s => ⟨0, (hS_prime s.val s.property).pos⟩⟩
  set D_Ω : ℝ := (Fintype.card Ω : ℝ)
  have hD_pos : 0 < D_Ω := by dsimp [D_Ω]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  have hσr_pos : 0 < σ_r := (sigma_r_lower hS_prime h2r_le_S).2
  let Fset : ℤ → ∀ s : S, Finset (Fin s.val) := fun t s =>
    H.image (fun h : ℕ => resZ (t + (h : ℤ) * (p : ℤ)) s)
  have hFset_card : ∀ (t : ℤ) (s : S), (Fset t s).card = H.card := fun t s =>
    Finset.card_image_of_injOn (mod_fin_inj (hS_prime s.val s.property) hp_prime
      (hS_ne s.val s.property) (hH_lt_S s.val s.property) t)
  have hsum_Good : ∀ t : ℤ, (∑ a : Ω, if Good a t then (1 : ℝ) else 0) = D_Ω * σ_r := by
    intro t
    rw [sum_ind_avoid hS_prime (Fset t)]
    congr 1
    dsimp only [σ_r]
    rw [← Finset.prod_coe_sort S (fun s : ℕ => 1 - (H.card : ℝ) / (s : ℝ))]
    apply Finset.prod_congr rfl; intro s _; rw [hFset_card t s]
  have hZ_first : ∑ a : Ω, Z a = D_Ω * σ_r := by
    dsimp [Z]
    rw [Finset.sum_comm]
    have h1 : (∑ t ∈ T, ∑ a : Ω, if Good a t then μ t else 0) =
        ∑ t ∈ T, μ t * (D_Ω * σ_r) := by
      apply Finset.sum_congr rfl; intro t _
      have hmul : (∑ a : Ω, if Good a t then μ t else 0) =
          μ t * ∑ a : Ω, if Good a t then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
      rw [hmul, hsum_Good t]
    rw [h1, ← Finset.sum_mul, hμ_sum, one_mul]
  have hZ_sq : ∑ a : Ω, (Z a) ^ 2 ≤
      D_Ω * ((H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r + (1 + 1 / L ^ 10) * σ_r ^ 2) := by
    have hexp : ∑ a : Ω, (Z a) ^ 2 =
        ∑ t₁ ∈ T, ∑ t₂ ∈ T, μ t₁ * μ t₂ *
          (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0) := by
      have hstep : ∀ a : Ω, (Z a) ^ 2 =
          ∑ t₁ ∈ T, ∑ t₂ ∈ T, (if Good a t₁ ∧ Good a t₂ then μ t₁ * μ t₂ else 0) := by
        intro a; dsimp [Z]; rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro t₁ _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t₂ _; split_ifs <;> simp_all
      simp_rw [hstep]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t₂ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
    rw [hexp]
    have hinner : ∀ t₁ ∈ T,
        (∑ t₂ ∈ T, μ t₂ * (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0)) ≤
          D_Ω * ((H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r + (1 + 1 / L ^ 10) * σ_r ^ 2) := by
      intro t₁ ht₁
      let Col : Finset ℤ := T.filter (fun t₂ =>
        ∃ h₁ ∈ H, ∃ h₂ ∈ H, t₁ - t₂ + ((h₁ : ℤ) - (h₂ : ℤ)) * p = 0)
      rw [← Finset.sum_filter_add_sum_filter_not T
        (fun t₂ => ∃ h₁ ∈ H, ∃ h₂ ∈ H, t₁ - t₂ + ((h₁ : ℤ) - (h₂ : ℤ)) * p = 0)]
      have hCol_card : (Col.card : ℝ) ≤ (H.card : ℝ) ^ 2 := by
        have hsub : Col ⊆ (H ×ˢ H).image (fun hh : ℕ × ℕ =>
            t₁ + ((hh.1 : ℤ) - (hh.2 : ℤ)) * p) := by
          intro t₂ ht₂
          obtain ⟨_, h₁, hh₁, h₂, hh₂, heq⟩ := Finset.mem_filter.mp ht₂
          exact Finset.mem_image.mpr ⟨(h₁, h₂), Finset.mem_product.mpr ⟨hh₁, hh₂⟩, by linarith⟩
        have hc : Col.card ≤ (H ×ˢ H).card := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_product] at hc
        exact_mod_cast (by simpa [sq] using hc : Col.card ≤ H.card ^ 2)
      have hpart1 : (∑ t₂ ∈ Col, μ t₂ *
          (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0)) ≤
          D_Ω * ((H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r) := by
        calc _ ≤ ∑ _t₂ ∈ Col, (X ^ (-2 / 3 : ℝ) * (D_Ω * σ_r)) := by
              apply Finset.sum_le_sum; intro t₂ _
              have hind : (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0) ≤ D_Ω * σ_r := by
                rw [← hsum_Good t₁]
                apply Finset.sum_le_sum; intro a _
                by_cases h1 : Good a t₁ <;> by_cases h2 : Good a t₂ <;> simp [h1, h2]
              exact mul_le_mul (hμ_max t₂) hind
                (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
                (Real.rpow_nonneg hXpos.le _)
          _ = (Col.card : ℝ) * (X ^ (-2 / 3 : ℝ) * (D_Ω * σ_r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (H.card : ℝ) ^ 2 * (X ^ (-2 / 3 : ℝ) * (D_Ω * σ_r)) :=
              mul_le_mul_of_nonneg_right hCol_card (by positivity)
          _ = D_Ω * ((H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r) := by ring
      have hpart2 : (∑ t₂ ∈ T.filter (fun t₂ =>
          ¬ ∃ h₁ ∈ H, ∃ h₂ ∈ H, t₁ - t₂ + ((h₁ : ℤ) - (h₂ : ℤ)) * p = 0),
          μ t₂ * (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0)) ≤
          D_Ω * ((1 + 1 / L ^ 10) * σ_r ^ 2) := by
        have hpair : ∀ t₂ ∈ T.filter (fun t₂ =>
            ¬ ∃ h₁ ∈ H, ∃ h₂ ∈ H, t₁ - t₂ + ((h₁ : ℤ) - (h₂ : ℤ)) * p = 0),
            (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0) ≤
              D_Ω * ((1 + 1 / L ^ 10) * σ_r ^ 2) := by
          intro t₂ ht₂
          obtain ⟨ht₂T, hno⟩ := Finset.mem_filter.mp ht₂
          have hsum_union : (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0) =
              D_Ω * ∏ s : S, (1 - ((Fset t₁ s ∪ Fset t₂ s).card : ℝ) / (s.val : ℝ)) := by
            have heq : (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0) =
                ∑ a : Ω, if ∀ s : S, a s ∉ Fset t₁ s ∪ Fset t₂ s then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl; intro a _
              have hiff : (Good a t₁ ∧ Good a t₂) ↔
                  (∀ s : S, a s ∉ Fset t₁ s ∪ Fset t₂ s) := by
                simp only [Good, Fset, Finset.mem_union, not_or, forall_and]
              simp [hiff]
            rw [heq]
            exact sum_ind_avoid hS_prime (fun s : S => Fset t₁ s ∪ Fset t₂ s)
          rw [hsum_union]
          let Bad : Finset ℕ := (H ×ˢ H).biUnion (fun hh : ℕ × ℕ =>
            S.filter (fun s : ℕ => (s : ℤ) ∣ (t₁ - t₂ + ((hh.1 : ℤ) - (hh.2 : ℤ)) * p)))
          have hBad_card : (Bad.card : ℝ) ≤ (H.card : ℝ) ^ 2 * (Real.log (X ^ 2) / Real.log 2) := by
            have h0 : Bad.card ≤ ∑ hh ∈ H ×ˢ H,
                (S.filter (fun s : ℕ =>
                  (s : ℤ) ∣ (t₁ - t₂ + ((hh.1 : ℤ) - (hh.2 : ℤ)) * p))).card :=
              Finset.card_biUnion_le
            have h1 : (Bad.card : ℝ) ≤ ∑ hh ∈ H ×ˢ H,
                ((S.filter (fun s : ℕ =>
                  (s : ℤ) ∣ (t₁ - t₂ + ((hh.1 : ℤ) - (hh.2 : ℤ)) * p))).card : ℝ) := by
              exact_mod_cast h0
            refine h1.trans ?_
            calc _ ≤ ∑ _hh ∈ H ×ˢ H, (Real.log (X ^ 2) / Real.log 2) := by
                  apply Finset.sum_le_sum; intro hh hhh
                  obtain ⟨hh₁, hh₂⟩ := Finset.mem_product.mp hhh
                  have hdne : t₁ - t₂ + ((hh.1 : ℤ) - (hh.2 : ℤ)) * p ≠ 0 :=
                    fun hz => hno ⟨hh.1, hh₁, hh.2, hh₂, hz⟩
                  have hd_bound : ((t₁ - t₂ + ((hh.1 : ℤ) - (hh.2 : ℤ)) * p).natAbs : ℝ) ≤ X ^ 2 := by
                    have habs : ((t₁ - t₂ + ((hh.1 : ℤ) - (hh.2 : ℤ)) * p).natAbs : ℝ) =
                        |((t₁ : ℝ) - (t₂ : ℝ)) + (((hh.1 : ℝ) - (hh.2 : ℝ)) * (p : ℝ))| := by
                      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
                    rw [habs]
                    have ht1R := hT_le t₁ ht₁
                    have ht2R := hT_le t₂ ht₂T
                    have hdiff_h : |(hh.1 : ℝ) - (hh.2 : ℝ)| ≤ √L := by
                      rw [abs_le]
                      constructor <;> linarith only [hHmax hh.1 hh₁, hHmax hh.2 hh₂,
                        Nat.cast_nonneg (α := ℝ) hh.1, Nat.cast_nonneg (α := ℝ) hh.2]
                    have htri := abs_add_le ((t₁ : ℝ) - (t₂ : ℝ)) (((hh.1 : ℝ) - (hh.2 : ℝ)) * (p : ℝ))
                    have htri2 : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ |(t₁ : ℝ)| + |(t₂ : ℝ)| := by
                      rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
                    have hmul_abs : |((hh.1 : ℝ) - (hh.2 : ℝ)) * (p : ℝ)| =
                        |(hh.1 : ℝ) - (hh.2 : ℝ)| * (p : ℝ) := by
                      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
                    have hmul_le : |(hh.1 : ℝ) - (hh.2 : ℝ)| * (p : ℝ) ≤ √L * X :=
                      mul_le_mul hdiff_h hp_le (Nat.cast_nonneg p) (Real.sqrt_nonneg L)
                    linarith only [ht1R, ht2R, htri, htri2, hmul_abs, hmul_le, h2y_sqrt]
                  exact prime_divisors_int_card_le hS_prime hdne hd_bound
              _ = ((H ×ˢ H).card : ℝ) * (Real.log (X ^ 2) / Real.log 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (H.card : ℝ) ^ 2 * (Real.log (X ^ 2) / Real.log 2) := by
                  rw [Finset.card_product]; push_cast; ring
          have hgood_disj : ∀ s : S, s.val ∉ Bad → 2 * H.card ≤ (Fset t₁ s ∪ Fset t₂ s).card := by
            intro s hsBad
            have hdisj : Disjoint (Fset t₁ s) (Fset t₂ s) := by
              rw [Finset.disjoint_left]
              intro v hv₁ hv₂
              obtain ⟨h₁, hh₁, heq₁⟩ := Finset.mem_image.mp hv₁
              obtain ⟨h₂, hh₂, heq₂⟩ := Finset.mem_image.mp hv₂
              have hs0 : (0 : ℤ) < s.val := by exact_mod_cast (hS_prime s.val s.property).pos
              have hv_eq : ((t₁ + (h₁ : ℤ) * p) % (s.val : ℤ)).toNat =
                  ((t₂ + (h₂ : ℤ) * p) % (s.val : ℤ)).toNat :=
                congrArg Fin.val (heq₁.trans heq₂.symm)
              have hmod : (t₁ + (h₁ : ℤ) * p) % (s.val : ℤ) =
                  (t₂ + (h₂ : ℤ) * p) % (s.val : ℤ) := by
                have ha := Int.emod_nonneg (t₁ + (h₁ : ℤ) * p) hs0.ne'
                have hb := Int.emod_nonneg (t₂ + (h₂ : ℤ) * p) hs0.ne'
                omega
              have hdvd : (s.val : ℤ) ∣ (t₁ - t₂ + ((h₁ : ℤ) - (h₂ : ℤ)) * p) := by
                convert int_dvd_sub_of_emod_eq hmod using 1; ring
              exact hsBad (Finset.mem_biUnion.mpr ⟨(h₁, h₂), Finset.mem_product.mpr ⟨hh₁, hh₂⟩,
                Finset.mem_filter.mpr ⟨s.property, hdvd⟩⟩)
            rw [Finset.card_union_of_disjoint hdisj, hFset_card t₁ s, hFset_card t₂ s]
            omega
          have hprod := prod_pair_disjoint hS_prime hL20_pos hS_min h2r_le_S
            (fun s : S => (Fset t₁ s ∪ Fset t₂ s).card)
            (fun s : S => by simpa [Fintype.card_fin] using Finset.card_le_univ (Fset t₁ s ∪ Fset t₂ s))
            Bad
            (fun s : S => by rw [← hFset_card t₁ s]; exact Finset.card_le_card Finset.subset_union_left)
            hgood_disj
          have hexp_le : Real.exp ((Bad.card : ℝ) * (2 * (H.card : ℝ) / L ^ 20)) ≤ 1 + 1 / L ^ 10 := by
            refine (Real.exp_le_exp.mpr ?_).trans h16
            have hlog_nn : 0 ≤ Real.log (X ^ 2) / Real.log 2 := by
              have : 0 ≤ Real.log (X ^ 2) := Real.log_nonneg (by nlinarith only [hX1])
              have : 0 < Real.log 2 := Real.log_pos (by norm_num)
              positivity
            have h1 : (Bad.card : ℝ) * (2 * (H.card : ℝ) / L ^ 20) ≤
                ((H.card : ℝ) ^ 2 * (Real.log (X ^ 2) / Real.log 2)) *
                  (2 * L ^ (1 / 5 : ℝ) / L ^ 20) :=
              mul_le_mul hBad_card (div_le_div_of_nonneg_right (by linarith only [hr_le]) hL20_pos.le)
                (by positivity) (by positivity)
            have h2 : (H.card : ℝ) ^ 2 ≤ (L ^ (1 / 5 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le 2
            have hm := mul_le_mul_of_nonneg_right h2
              (show 0 ≤ (Real.log (X ^ 2) / Real.log 2) * (2 * L ^ (1 / 5 : ℝ) / L ^ 20) by positivity)
            have hr1 : ((H.card : ℝ) ^ 2 * (Real.log (X ^ 2) / Real.log 2)) *
                (2 * L ^ (1 / 5 : ℝ) / L ^ 20) =
                (H.card : ℝ) ^ 2 * ((Real.log (X ^ 2) / Real.log 2) *
                  (2 * L ^ (1 / 5 : ℝ) / L ^ 20)) := by ring
            have hr2 : (L ^ (1 / 5 : ℝ)) ^ 2 * ((Real.log (X ^ 2) / Real.log 2) *
                (2 * L ^ (1 / 5 : ℝ) / L ^ 20)) =
                (L ^ (1 / 5 : ℝ)) ^ 2 * (Real.log (X ^ 2) / Real.log 2) *
                  (2 * L ^ (1 / 5 : ℝ) / L ^ 20) := by ring
            linarith only [h1, hm, hr1, hr2]
          have hcomb : (∏ s : S, (1 - ((Fset t₁ s ∪ Fset t₂ s).card : ℝ) / (s.val : ℝ))) ≤
              (1 + 1 / L ^ 10) * σ_r ^ 2 := by
            have := hprod.trans (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _))
            exact this.trans_eq (mul_comm _ _)
          exact mul_le_mul_of_nonneg_left hcomb hD_pos.le
        calc _ ≤ ∑ t₂ ∈ T.filter (fun t₂ =>
              ¬ ∃ h₁ ∈ H, ∃ h₂ ∈ H, t₁ - t₂ + ((h₁ : ℤ) - (h₂ : ℤ)) * p = 0),
              μ t₂ * (D_Ω * ((1 + 1 / L ^ 10) * σ_r ^ 2)) :=
              Finset.sum_le_sum (fun t₂ ht₂ => mul_le_mul_of_nonneg_left (hpair t₂ ht₂) (hμ_nn t₂))
          _ = (∑ t₂ ∈ T.filter _, μ t₂) * (D_Ω * ((1 + 1 / L ^ 10) * σ_r ^ 2)) :=
              (Finset.sum_mul ..).symm
          _ ≤ (∑ t₂ ∈ T, μ t₂) * (D_Ω * ((1 + 1 / L ^ 10) * σ_r ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun t _ _ => hμ_nn t)
          _ = D_Ω * ((1 + 1 / L ^ 10) * σ_r ^ 2) := by rw [hμ_sum, one_mul]
      linarith only [hpart1, hpart2]
    calc _ = ∑ t₁ ∈ T, μ t₁ * ∑ t₂ ∈ T, μ t₂ *
          (∑ a : Ω, if Good a t₁ ∧ Good a t₂ then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro t₁ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t₂ _; ring
      _ ≤ ∑ t₁ ∈ T, μ t₁ *
          (D_Ω * ((H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r + (1 + 1 / L ^ 10) * σ_r ^ 2)) :=
          Finset.sum_le_sum (fun t₁ ht₁ => mul_le_mul_of_nonneg_left (hinner t₁ ht₁) (hμ_nn t₁))
      _ = (∑ t₁ ∈ T, μ t₁) *
          (D_Ω * ((H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r + (1 + 1 / L ^ 10) * σ_r ^ 2)) :=
          (Finset.sum_mul ..).symm
      _ = D_Ω * ((H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r + (1 + 1 / L ^ 10) * σ_r ^ 2) := by
          rw [hμ_sum, one_mul]
  have hdev : (∑ a : Ω, (Z a - σ_r) ^ 2) =
      (∑ a : Ω, (Z a) ^ 2) - 2 * σ_r * (∑ a : Ω, Z a) + D_Ω * σ_r ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    dsimp [D_Ω]; ring
  have hdiag_mul : (H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r ≤ (1 / L ^ 10) * σ_r ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_right hdiag (sq_nonneg σ_r)
    have hLHS : (H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) / σ_r * σ_r ^ 2 =
        (H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) * σ_r := by field_simp [hσr_pos.ne']
    linarith only [h2, hLHS]
  rw [hdev, hZ_first]
  have hstep : D_Ω * ((1 / L ^ 10) * σ_r ^ 2 + (1 + 1 / L ^ 10) * σ_r ^ 2) -
      2 * σ_r * (D_Ω * σ_r) + D_Ω * σ_r ^ 2 = D_Ω * (2 / L ^ 10) * σ_r ^ 2 := by ring
  nlinarith only [hZ_sq, hdiag_mul, hD_pos, hstep]
private lemma U_second_moment {S P H : Finset ℕ} {q : ℕ} {μ : ℕ → ℤ → ℝ}
    {X L δ K : ℝ}
    (hX1 : 1 < X) (hLpos : 0 < L) (hδ_pos : 0 < δ)
    (hS_prime : ∀ s ∈ S, s.Prime) (hS_notP : ∀ s ∈ S, s ∉ P)
    (hS_min : ∀ s ∈ S, L ^ 20 ≤ (s : ℝ))
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hP_lo : ∀ p ∈ P, X / 2 < (p : ℝ)) (hP_hi : ∀ p ∈ P, (p : ℝ) ≤ X)
    (hr1 : 1 ≤ H.card) (hr_le : (H.card : ℝ) ≤ L ^ (1 / 5 : ℝ))
    (h2r_le_S : ∀ s ∈ S, (2 * H.card : ℝ) ≤ s)
    (hH_lt_S : ∀ s ∈ S, ∀ h ∈ H, h < s)
    (hHmax : ∀ h ∈ H, (h : ℝ) ≤ √L)
    (hsqrt_lt_half : √L < X / 2) (h2sqrtX : 2 * √L * X ≤ X ^ 2)
    (hμ_nn : ∀ p ∈ P, ∀ t, 0 ≤ μ p t)
    (hμ_max : ∀ p ∈ P, ∀ t, μ p t ≤ X ^ (-2 / 3 : ℝ))
    (hσ_pos : 0 < ∏ s ∈ S, (1 - 1 / (s : ℝ)))
    (hCq_hi : (∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p)) /
        ((1 + δ) * (∏ s ∈ S, (1 - 1 / (s : ℝ)))) ≤ 2 * K)
    (h16 : Real.exp ((L ^ (1 / 5 : ℝ)) ^ 2 * (Real.log (X ^ 2) / Real.log 2) *
      (2 * L ^ (1 / 5 : ℝ) / L ^ 20)) ≤ 1 + 1 / L ^ 10)
    (hdiag : (H.card : ℝ) * X ^ (-2 / 3 : ℝ) /
        ((1 + δ) * (∏ s ∈ S, (1 - (H.card : ℝ) / (s : ℝ)))) ≤ 1 / L ^ 10) :
    let Ω := ∀ s : S, Fin s.val
    let resZ : ℤ → ∀ s : S, Fin s.val := fun n s =>
      ⟨(n % (s.val : ℤ)).toNat, by
        have hs0 : (0 : ℤ) < s.val := by exact_mod_cast (hS_prime s.val s.property).pos
        have h1 := Int.emod_lt_of_pos n hs0
        omega⟩
    let Good : Ω → ℕ → ℤ → Prop := fun a p t =>
      ∀ s : S, a s ∉ H.image (fun h : ℕ => resZ (t + (h : ℤ) * (p : ℤ)) s)
    let σ : ℝ := ∏ s ∈ S, (1 - 1 / (s : ℝ))
    let σ_r : ℝ := ∏ s ∈ S, (1 - (H.card : ℝ) / (s : ℝ))
    let N_norm : ℝ := (1 + δ) * σ_r
    let Uval : Ω → ℝ := fun a =>
      ∑ p ∈ P, ∑ h ∈ H, if Good a p ((q : ℤ) - (h : ℤ) * p) then
        μ p ((q : ℤ) - (h : ℤ) * p) / N_norm else 0
    let Cq : ℝ := (∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p)) / ((1 + δ) * σ)
    (∑ a : Ω, if (∀ s : S, a s ≠ resZ (q : ℤ) s) then (Uval a - Cq) ^ 2 else 0) ≤
      (Fintype.card Ω : ℝ) * σ * (2 * K + 4 * K ^ 2) / L ^ 10 := by
  intro Ω resZ Good σ σ_r N_norm Uval Cq
  have hXpos : 0 < X := by linarith only [hX1]
  have hL20_pos : 0 < L ^ 20 := by positivity
  have h1δ_pos : 0 < 1 + δ := by linarith only [hδ_pos]
  have hΩ_nonempty : Nonempty Ω := ⟨fun s => ⟨0, (hS_prime s.val s.property).pos⟩⟩
  set D_Ω : ℝ := (Fintype.card Ω : ℝ)
  have hD_pos : 0 < D_Ω := by dsimp [D_Ω]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  have hσr_pos : 0 < σ_r := (sigma_r_lower hS_prime h2r_le_S).2
  have hN_pos : 0 < N_norm := mul_pos h1δ_pos hσr_pos
  let Aq : ℝ := ∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p)
  have hAq_nn : 0 ≤ Aq := Finset.sum_nonneg (fun p hp => Finset.sum_nonneg (fun h _ => hμ_nn p hp _))
  have hCq_nn : 0 ≤ Cq := div_nonneg hAq_nn (mul_pos h1δ_pos hσ_pos).le
  let Fset : ℕ → ℤ → ∀ s : S, Finset (Fin s.val) := fun p t s =>
    H.image (fun h : ℕ => resZ (t + (h : ℤ) * (p : ℤ)) s)
  have hFset_card : ∀ p ∈ P, ∀ (t : ℤ) (s : S), (Fset p t s).card = H.card := fun p hp t s =>
    Finset.card_image_of_injOn (mod_fin_inj (hS_prime s.val s.property) (hP_prime p hp)
      (fun heq => hS_notP s.val s.property (heq ▸ hp)) (hH_lt_S s.val s.property) t)
  have hsum_Good : ∀ p ∈ P, ∀ t : ℤ,
      (∑ a : Ω, if Good a p t then (1 : ℝ) else 0) = D_Ω * σ_r := by
    intro p hp t
    rw [sum_ind_avoid hS_prime (Fset p t)]
    congr 1
    dsimp only [σ_r]
    rw [← Finset.prod_coe_sort S (fun s : ℕ => 1 - (H.card : ℝ) / (s : ℝ))]
    apply Finset.prod_congr rfl; intro s _; rw [hFset_card p hp t s]
  have hsum_Q : (∑ a : Ω, if ∀ s : S, a s ≠ resZ (q : ℤ) s then (1 : ℝ) else 0) = D_Ω * σ := by
    have h1 := sum_ind_avoid hS_prime (fun s : S => ({resZ (q : ℤ) s} : Finset (Fin s.val)))
    have h2 : (∑ a : Ω, if ∀ s : S, a s ≠ resZ (q : ℤ) s then (1 : ℝ) else 0) =
        ∑ a : Ω, if ∀ s : S, a s ∉ ({resZ (q : ℤ) s} : Finset (Fin s.val)) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro a _; simp
    rw [h2, h1]; congr 1
    dsimp only [σ]
    rw [← Finset.prod_coe_sort S (fun s : ℕ => 1 - 1 / (s : ℝ))]
    apply Finset.prod_congr rfl; intro s _; simp
  have hU_zero : ∀ a : Ω, ¬ (∀ s : S, a s ≠ resZ (q : ℤ) s) → Uval a = 0 := by
    intro a ha
    dsimp [Uval]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro h hh
    split_ifs with hG
    · exfalso; apply ha; intro s heq
      apply hG s; refine Finset.mem_image.mpr ⟨h, hh, ?_⟩
      rw [sub_add_cancel, heq]
    · rfl
  have hdev : (∑ a : Ω, if (∀ s : S, a s ≠ resZ (q : ℤ) s) then (Uval a - Cq) ^ 2 else 0) =
      (∑ a : Ω, (Uval a) ^ 2) - 2 * Cq * (∑ a : Ω, Uval a) +
        Cq ^ 2 * (∑ a : Ω, if ∀ s : S, a s ≠ resZ (q : ℤ) s then (1 : ℝ) else 0) := by
    have hpt : ∀ a : Ω, (if (∀ s : S, a s ≠ resZ (q : ℤ) s) then (Uval a - Cq) ^ 2 else 0) =
        (Uval a) ^ 2 - (2 * Cq) * Uval a +
          Cq ^ 2 * (if ∀ s : S, a s ≠ resZ (q : ℤ) s then (1 : ℝ) else 0) := by
      intro a
      by_cases ha : ∀ s : S, a s ≠ resZ (q : ℤ) s
      · rw [if_pos ha, if_pos ha]; ring
      · rw [if_neg ha, if_neg ha, hU_zero a ha]; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hU_first : ∑ a : Ω, Uval a = D_Ω * (σ * Cq) := by
    dsimp [Uval]
    rw [Finset.sum_comm]
    have h1 : (∑ p ∈ P, ∑ a : Ω, ∑ h ∈ H,
        if Good a p ((q : ℤ) - (h : ℤ) * p) then
          μ p ((q : ℤ) - (h : ℤ) * p) / N_norm else 0) =
        ∑ p ∈ P, ∑ h ∈ H, (μ p ((q : ℤ) - (h : ℤ) * p) / N_norm) * (D_Ω * σ_r) := by
      apply Finset.sum_congr rfl; intro p hp
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro h _
      have hmul : (∑ a : Ω, if Good a p ((q : ℤ) - (h : ℤ) * p) then
            μ p ((q : ℤ) - (h : ℤ) * p) / N_norm else 0) =
          (μ p ((q : ℤ) - (h : ℤ) * p) / N_norm) *
            ∑ a : Ω, if Good a p ((q : ℤ) - (h : ℤ) * p) then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
      rw [hmul, hsum_Good p hp _]
    rw [h1]
    have h2 : (∑ p ∈ P, ∑ h ∈ H, (μ p ((q : ℤ) - (h : ℤ) * p) / N_norm) * (D_Ω * σ_r)) =
        D_Ω * (Aq / (1 + δ)) := by
      dsimp [Aq, N_norm]
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h _
      field_simp [h1δ_pos.ne', hσr_pos.ne']
    have hCq_eq : Cq = Aq / ((1 + δ) * σ) := rfl
    have hσ_pos' : 0 < σ := hσ_pos
    rw [h2, hCq_eq]
    generalize Aq = aq; generalize D_Ω = d0; generalize σ = s0 at hσ_pos' ⊢
    field_simp [hσ_pos'.ne', h1δ_pos.ne']
  have hU_sq : ∑ a : Ω, (Uval a) ^ 2 ≤
      D_Ω * ((1 / L ^ 10) * (σ * Cq) + (1 + 1 / L ^ 10) * (σ * Cq ^ 2)) := by
    have hexp : ∑ a : Ω, (Uval a) ^ 2 =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
          (μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
          (μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) *
          (∑ a : Ω, if Good a p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) ∧
            Good a p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) then (1 : ℝ) else 0) := by
      have hpt : ∀ a : Ω, (Uval a) ^ 2 =
          ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ h₁ ∈ H, ∑ h₂ ∈ H,
            if Good a p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) ∧
               Good a p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) then
              (μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
              (μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) else 0 := by
        intro a; dsimp [Uval]; rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p₁ _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p₂ _; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro h₁ _; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro h₂ _; split_ifs <;> simp_all
      simp_rw [hpt]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro p₂ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₁ _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro h₂ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
    rw [hexp]
    have hterm : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
        (∑ h₁ ∈ H, ∑ h₂ ∈ H,
          (μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
          (μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) *
          (∑ a : Ω, if Good a p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) ∧
            Good a p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) then (1 : ℝ) else 0)) ≤
        (if p₂ = p₁ then
          (∑ h₁ ∈ H, μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
            ((H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm) * (D_Ω * σ_r)
         else 0) +
        (∑ h₁ ∈ H, μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
          (∑ h₂ ∈ H, μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) *
          (D_Ω * ((1 + 1 / L ^ 10) * (σ_r ^ 2 / σ))) := by
      intro p₁ hp₁ p₂ hp₂
      by_cases hpeq : p₂ = p₁
      · rcases hpeq with rfl
        rw [if_pos rfl]
        have hdiag1 : (∑ h₁ ∈ H, ∑ h₂ ∈ H,
            (μ p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) / N_norm) *
            (μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) *
            (∑ a : Ω, if Good a p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) ∧
              Good a p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) then (1 : ℝ) else 0)) ≤
            (∑ h₁ ∈ H, μ p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) / N_norm) *
              ((H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm) * (D_Ω * σ_r) := by
          calc _ ≤ ∑ h₁ ∈ H, ∑ h₂ ∈ H,
                (μ p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) / N_norm) *
                (X ^ (-2 / 3 : ℝ) / N_norm) * (D_Ω * σ_r) := by
                  apply Finset.sum_le_sum; intro h₁ _
                  apply Finset.sum_le_sum; intro h₂ _
                  have h1 : μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm ≤
                      X ^ (-2 / 3 : ℝ) / N_norm :=
                    div_le_div_of_nonneg_right (hμ_max p₂ hp₂ _) hN_pos.le
                  have h2 : (∑ a : Ω, if Good a p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) ∧
                      Good a p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) then (1 : ℝ) else 0) ≤ D_Ω * σ_r := by
                    rw [← hsum_Good p₂ hp₂ ((q : ℤ) - (h₁ : ℤ) * p₂)]
                    apply Finset.sum_le_sum; intro a _
                    by_cases ha1 : Good a p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) <;>
                      by_cases ha2 : Good a p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) <;> simp [ha1, ha2]
                  have h3 := mul_le_mul_of_nonneg_left h1
                    (div_nonneg (hμ_nn p₂ hp₂ ((q : ℤ) - (h₁ : ℤ) * p₂)) hN_pos.le)
                  exact mul_le_mul h3 h2
                    (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
                    (mul_nonneg (div_nonneg (hμ_nn p₂ hp₂ ((q : ℤ) - (h₁ : ℤ) * p₂)) hN_pos.le)
                      (div_nonneg (Real.rpow_nonneg hXpos.le (-2 / 3 : ℝ)) hN_pos.le))
            _ = (∑ h₁ ∈ H, μ p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) / N_norm) *
                ((H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm) * (D_Ω * σ_r) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
                  ring
        have hnn2 : 0 ≤ (∑ h₁ ∈ H, μ p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) / N_norm) *
            (∑ h₂ ∈ H, μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) *
            (D_Ω * ((1 + 1 / L ^ 10) * (σ_r ^ 2 / σ))) := by
          have hs : 0 ≤ ∑ h₁ ∈ H, μ p₂ ((q : ℤ) - (h₁ : ℤ) * p₂) / N_norm :=
            Finset.sum_nonneg (fun h _ => div_nonneg (hμ_nn p₂ hp₂ _) hN_pos.le)
          positivity
        linarith only [hdiag1, hnn2]
      · rw [if_neg hpeq, zero_add]
        have hoff : ∀ h₁ ∈ H, ∀ h₂ ∈ H,
            (∑ a : Ω, if Good a p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) ∧
              Good a p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) then (1 : ℝ) else 0) ≤
              D_Ω * ((1 + 1 / L ^ 10) * (σ_r ^ 2 / σ)) := by
          intro h₁ hh₁ h₂ hh₂
          set t₁ : ℤ := (q : ℤ) - (h₁ : ℤ) * p₁
          set t₂ : ℤ := (q : ℤ) - (h₂ : ℤ) * p₂
          have hsum_union : (∑ a : Ω, if Good a p₁ t₁ ∧ Good a p₂ t₂ then (1 : ℝ) else 0) =
              D_Ω * ∏ s : S, (1 - ((Fset p₁ t₁ s ∪ Fset p₂ t₂ s).card : ℝ) / (s.val : ℝ)) := by
            have heq : (∑ a : Ω, if Good a p₁ t₁ ∧ Good a p₂ t₂ then (1 : ℝ) else 0) =
                ∑ a : Ω, if ∀ s : S, a s ∉ Fset p₁ t₁ s ∪ Fset p₂ t₂ s then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl; intro a _
              have hiff : (Good a p₁ t₁ ∧ Good a p₂ t₂) ↔
                  (∀ s : S, a s ∉ Fset p₁ t₁ s ∪ Fset p₂ t₂ s) := by
                simp only [Good, Fset, Finset.mem_union, not_or, forall_and]
              simp [hiff]
            rw [heq]
            exact sum_ind_avoid hS_prime (fun s : S => Fset p₁ t₁ s ∪ Fset p₂ t₂ s)
          rw [hsum_union]
          let Bad : Finset ℕ := ((H.erase h₁) ×ˢ (H.erase h₂)).biUnion (fun hh : ℕ × ℕ =>
            S.filter (fun s : ℕ =>
              (s : ℤ) ∣ (((hh.1 : ℤ) - (h₁ : ℤ)) * p₁ - ((hh.2 : ℤ) - (h₂ : ℤ)) * p₂)))
          have hBad_card : (Bad.card : ℝ) ≤ (H.card : ℝ) ^ 2 * (Real.log (X ^ 2) / Real.log 2) := by
            have h0 : Bad.card ≤ ∑ hh ∈ (H.erase h₁) ×ˢ (H.erase h₂),
                (S.filter (fun s : ℕ =>
                  (s : ℤ) ∣ (((hh.1 : ℤ) - (h₁ : ℤ)) * p₁ - ((hh.2 : ℤ) - (h₂ : ℤ)) * p₂))).card :=
              Finset.card_biUnion_le
            have h1 : (Bad.card : ℝ) ≤ ∑ hh ∈ (H.erase h₁) ×ˢ (H.erase h₂),
                ((S.filter (fun s : ℕ =>
                  (s : ℤ) ∣ (((hh.1 : ℤ) - (h₁ : ℤ)) * p₁ - ((hh.2 : ℤ) - (h₂ : ℤ)) * p₂))).card : ℝ) := by
              exact_mod_cast h0
            refine h1.trans ?_
            calc _ ≤ ∑ _hh ∈ (H.erase h₁) ×ˢ (H.erase h₂), (Real.log (X ^ 2) / Real.log 2) := by
                  apply Finset.sum_le_sum; intro hh hhh
                  obtain ⟨hhh₁, hhh₂⟩ := Finset.mem_product.mp hhh
                  obtain ⟨hne₁, hh₁'⟩ := Finset.mem_erase.mp hhh₁
                  obtain ⟨hne₂, hh₂'⟩ := Finset.mem_erase.mp hhh₂
                  have hdne : ((hh.1 : ℤ) - (h₁ : ℤ)) * p₁ - ((hh.2 : ℤ) - (h₂ : ℤ)) * p₂ ≠ 0 := by
                    intro hz
                    have hdiv : (p₂ : ℤ) ∣ (((hh.1 : ℤ) - (h₁ : ℤ)) * p₁) :=
                      ⟨(hh.2 : ℤ) - (h₂ : ℤ), by linarith only [hz]⟩
                    have hnat : p₂ ∣ ((hh.1 : ℤ) - (h₁ : ℤ)).natAbs * p₁ := by
                      simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdiv
                    have hcop : Nat.Coprime p₂ p₁ :=
                      (Nat.coprime_primes (hP_prime p₂ hp₂) (hP_prime p₁ hp₁)).mpr hpeq
                    have hp2_div : p₂ ∣ ((hh.1 : ℤ) - (h₁ : ℤ)).natAbs :=
                      hcop.dvd_of_dvd_mul_right hnat
                    have hlt : ((hh.1 : ℤ) - (h₁ : ℤ)).natAbs < p₂ := by
                      have hR : (((hh.1 : ℤ) - (h₁ : ℤ)).natAbs : ℝ) < (p₂ : ℝ) := by
                        have habs : (((hh.1 : ℤ) - (h₁ : ℤ)).natAbs : ℝ) = |(hh.1 : ℝ) - (h₁ : ℝ)| := by
                          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
                        rw [habs]
                        have hdif : |(hh.1 : ℝ) - (h₁ : ℝ)| ≤ √L := by
                          rw [abs_le]
                          constructor <;> linarith only [hHmax hh.1 hh₁', hHmax h₁ hh₁,
                            Nat.cast_nonneg (α := ℝ) hh.1, Nat.cast_nonneg (α := ℝ) h₁]
                        linarith only [hdif, hsqrt_lt_half, hP_lo p₂ hp₂]
                      exact_mod_cast hR
                    have hzero := Nat.eq_zero_of_dvd_of_lt hp2_div hlt
                    omega
                  have hd_bound : ((((hh.1 : ℤ) - (h₁ : ℤ)) * p₁ -
                      ((hh.2 : ℤ) - (h₂ : ℤ)) * p₂).natAbs : ℝ) ≤ X ^ 2 := by
                    have habs : ((((hh.1 : ℤ) - (h₁ : ℤ)) * p₁ -
                        ((hh.2 : ℤ) - (h₂ : ℤ)) * p₂).natAbs : ℝ) =
                        |((hh.1 : ℝ) - (h₁ : ℝ)) * (p₁ : ℝ) - ((hh.2 : ℝ) - (h₂ : ℝ)) * (p₂ : ℝ)| := by
                      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
                    rw [habs]
                    have hd1 : |(hh.1 : ℝ) - (h₁ : ℝ)| ≤ √L := by
                      rw [abs_le]
                      constructor <;> linarith only [hHmax hh.1 hh₁', hHmax h₁ hh₁,
                        Nat.cast_nonneg (α := ℝ) hh.1, Nat.cast_nonneg (α := ℝ) h₁]
                    have hd2 : |(hh.2 : ℝ) - (h₂ : ℝ)| ≤ √L := by
                      rw [abs_le]
                      constructor <;> linarith only [hHmax hh.2 hh₂', hHmax h₂ hh₂,
                        Nat.cast_nonneg (α := ℝ) hh.2, Nat.cast_nonneg (α := ℝ) h₂]
                    have htri : |((hh.1 : ℝ) - (h₁ : ℝ)) * (p₁ : ℝ) - ((hh.2 : ℝ) - (h₂ : ℝ)) * (p₂ : ℝ)| ≤
                        |((hh.1 : ℝ) - (h₁ : ℝ)) * (p₁ : ℝ)| + |((hh.2 : ℝ) - (h₂ : ℝ)) * (p₂ : ℝ)| := by
                      rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
                    have ha1 : |((hh.1 : ℝ) - (h₁ : ℝ)) * (p₁ : ℝ)| = |(hh.1 : ℝ) - (h₁ : ℝ)| * (p₁ : ℝ) := by
                      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p₁)]
                    have ha2 : |((hh.2 : ℝ) - (h₂ : ℝ)) * (p₂ : ℝ)| = |(hh.2 : ℝ) - (h₂ : ℝ)| * (p₂ : ℝ) := by
                      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p₂)]
                    have hm1 := mul_le_mul hd1 (hP_hi p₁ hp₁) (Nat.cast_nonneg p₁) (Real.sqrt_nonneg L)
                    have hm2 := mul_le_mul hd2 (hP_hi p₂ hp₂) (Nat.cast_nonneg p₂) (Real.sqrt_nonneg L)
                    linarith only [htri, ha1, ha2, hm1, hm2, h2sqrtX]
                  exact prime_divisors_int_card_le hS_prime hdne hd_bound
              _ = (((H.erase h₁) ×ˢ (H.erase h₂)).card : ℝ) * (Real.log (X ^ 2) / Real.log 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (H.card : ℝ) ^ 2 * (Real.log (X ^ 2) / Real.log 2) := by
                  apply mul_le_mul_of_nonneg_right
                  · have hc : ((H.erase h₁) ×ˢ (H.erase h₂)).card ≤ H.card ^ 2 := by
                      rw [Finset.card_product, sq]
                      exact Nat.mul_le_mul Finset.card_erase_le Finset.card_erase_le
                    exact_mod_cast hc
                  · have : 0 ≤ Real.log (X ^ 2) := Real.log_nonneg (by nlinarith only [hX1])
                    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
                    positivity
          have hgood_shared : ∀ s : S, s.val ∉ Bad →
              2 * H.card - 1 ≤ (Fset p₁ t₁ s ∪ Fset p₂ t₂ s).card := by
            intro s hsBad
            have hinter_sub : Fset p₁ t₁ s ∩ Fset p₂ t₂ s ⊆ {resZ (q : ℤ) s} := by
              intro v hv
              obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
              obtain ⟨h, hh, heq₁⟩ := Finset.mem_image.mp hv₁
              obtain ⟨h', hh', heq₂⟩ := Finset.mem_image.mp hv₂
              by_cases h1 : h = h₁
              · subst h1; rw [Finset.mem_singleton, ← heq₁]; dsimp [t₁]; rw [sub_add_cancel]
              · by_cases h2 : h' = h₂
                · subst h2; rw [Finset.mem_singleton, ← heq₂]; dsimp [t₂]; rw [sub_add_cancel]
                · exfalso
                  have hs0 : (0 : ℤ) < s.val := by exact_mod_cast (hS_prime s.val s.property).pos
                  have hv_eq : ((t₁ + (h : ℤ) * p₁) % (s.val : ℤ)).toNat =
                      ((t₂ + (h' : ℤ) * p₂) % (s.val : ℤ)).toNat :=
                    congrArg Fin.val (heq₁.trans heq₂.symm)
                  have hmod : (t₁ + (h : ℤ) * p₁) % (s.val : ℤ) =
                      (t₂ + (h' : ℤ) * p₂) % (s.val : ℤ) := by
                    have ha := Int.emod_nonneg (t₁ + (h : ℤ) * p₁) hs0.ne'
                    have hb := Int.emod_nonneg (t₂ + (h' : ℤ) * p₂) hs0.ne'
                    omega
                  have hdvd : (s.val : ℤ) ∣ (((h : ℤ) - (h₁ : ℤ)) * p₁ - ((h' : ℤ) - (h₂ : ℤ)) * p₂) := by
                    convert int_dvd_sub_of_emod_eq hmod using 1; dsimp [t₁, t₂]; ring
                  exact hsBad (Finset.mem_biUnion.mpr ⟨(h, h'),
                    Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨h1, hh⟩,
                      Finset.mem_erase.mpr ⟨h2, hh'⟩⟩,
                    Finset.mem_filter.mpr ⟨s.property, hdvd⟩⟩)
            have hinter_le : (Fset p₁ t₁ s ∩ Fset p₂ t₂ s).card ≤ 1 :=
              (Finset.card_le_card hinter_sub).trans (by simp)
            have hunion := Finset.card_union_add_card_inter (Fset p₁ t₁ s) (Fset p₂ t₂ s)
            rw [hFset_card p₁ hp₁ t₁ s, hFset_card p₂ hp₂ t₂ s] at hunion
            omega
          have hprod := prod_pair_shared hS_prime hr1 hL20_pos hS_min h2r_le_S
            (fun s : S => (Fset p₁ t₁ s ∪ Fset p₂ t₂ s).card)
            (fun s : S => by simpa [Fintype.card_fin] using Finset.card_le_univ (Fset p₁ t₁ s ∪ Fset p₂ t₂ s))
            Bad
            (fun s : S => by rw [← hFset_card p₁ hp₁ t₁ s]; exact Finset.card_le_card Finset.subset_union_left)
            hgood_shared
          have hexp_le : Real.exp ((Bad.card : ℝ) * (2 * (H.card : ℝ) / L ^ 20)) ≤ 1 + 1 / L ^ 10 := by
            refine (Real.exp_le_exp.mpr ?_).trans h16
            have hlog_nn : 0 ≤ Real.log (X ^ 2) / Real.log 2 :=
              div_nonneg (Real.log_nonneg (by nlinarith only [hX1])) (Real.log_pos (by norm_num)).le
            have h2rL_nn : 0 ≤ 2 * (H.card : ℝ) / L ^ 20 :=
              div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hL20_pos.le
            have h2L15_nn : 0 ≤ 2 * L ^ (1 / 5 : ℝ) / L ^ 20 :=
              div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _)) hL20_pos.le
            have h1 : (Bad.card : ℝ) * (2 * (H.card : ℝ) / L ^ 20) ≤
                ((H.card : ℝ) ^ 2 * (Real.log (X ^ 2) / Real.log 2)) *
                  (2 * L ^ (1 / 5 : ℝ) / L ^ 20) :=
              mul_le_mul hBad_card (div_le_div_of_nonneg_right (by linarith only [hr_le]) hL20_pos.le)
                h2rL_nn (mul_nonneg (sq_nonneg _) hlog_nn)
            have h2 : (H.card : ℝ) ^ 2 ≤ (L ^ (1 / 5 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le 2
            have hm := mul_le_mul_of_nonneg_right h2 (mul_nonneg hlog_nn h2L15_nn)
            have hr1' : ((H.card : ℝ) ^ 2 * (Real.log (X ^ 2) / Real.log 2)) *
                (2 * L ^ (1 / 5 : ℝ) / L ^ 20) =
                (H.card : ℝ) ^ 2 * ((Real.log (X ^ 2) / Real.log 2) *
                  (2 * L ^ (1 / 5 : ℝ) / L ^ 20)) := by ring
            have hr2' : (L ^ (1 / 5 : ℝ)) ^ 2 * ((Real.log (X ^ 2) / Real.log 2) *
                (2 * L ^ (1 / 5 : ℝ) / L ^ 20)) =
                (L ^ (1 / 5 : ℝ)) ^ 2 * (Real.log (X ^ 2) / Real.log 2) *
                  (2 * L ^ (1 / 5 : ℝ) / L ^ 20) := by ring
            linarith only [h1, hm, hr1', hr2']
          have hcomb : (∏ s : S, (1 - ((Fset p₁ t₁ s ∪ Fset p₂ t₂ s).card : ℝ) / (s.val : ℝ))) ≤
              (1 + 1 / L ^ 10) * (σ_r ^ 2 / σ) := by
            have := hprod.trans (mul_le_mul_of_nonneg_left hexp_le (div_nonneg (sq_nonneg _) hσ_pos.le))
            exact this.trans_eq (mul_comm _ _)
          exact mul_le_mul_of_nonneg_left hcomb hD_pos.le
        calc _ ≤ ∑ h₁ ∈ H, ∑ h₂ ∈ H,
              (μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
              (μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) *
              (D_Ω * ((1 + 1 / L ^ 10) * (σ_r ^ 2 / σ))) := by
                apply Finset.sum_le_sum; intro h₁ hh₁
                apply Finset.sum_le_sum; intro h₂ hh₂
                exact mul_le_mul_of_nonneg_left (hoff h₁ hh₁ h₂ hh₂)
                  (mul_nonneg (div_nonneg (hμ_nn p₁ hp₁ _) hN_pos.le)
                    (div_nonneg (hμ_nn p₂ hp₂ _) hN_pos.le))
          _ = (∑ h₁ ∈ H, μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
              (∑ h₂ ∈ H, μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) *
              (D_Ω * ((1 + 1 / L ^ 10) * (σ_r ^ 2 / σ))) := by
                simp only [← Finset.sum_mul, ← Finset.mul_sum]
    have htot := Finset.sum_le_sum (fun p₁ hp₁ => Finset.sum_le_sum (fun p₂ hp₂ => hterm p₁ hp₁ p₂ hp₂))
    simp only [Finset.sum_add_distrib] at htot
    have hsum_Aq : (∑ p₁ ∈ P, ∑ h₁ ∈ H, μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) = Aq / N_norm := by
      dsimp [Aq]; simp_rw [Finset.sum_div]
    have hdiag_sum : (∑ p₁ ∈ P, ∑ p₂ ∈ P, if p₂ = p₁ then
        (∑ h₁ ∈ H, μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
          ((H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm) * (D_Ω * σ_r) else 0) =
        D_Ω * (((H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm) * (σ * Cq)) := by
      have h1 : ∀ p₁ ∈ P, (∑ p₂ ∈ P, if p₂ = p₁ then
          (∑ h₁ ∈ H, μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
            ((H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm) * (D_Ω * σ_r) else 0) =
          (∑ h₁ ∈ H, μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
            ((H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm) * (D_Ω * σ_r) := by
        intro p₁ hp₁; rw [Finset.sum_ite_eq' P p₁, if_pos hp₁]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul, hsum_Aq]
      have hCq_eq : Cq = Aq / ((1 + δ) * σ) := rfl
      have hN_eq : N_norm = (1 + δ) * σ_r := rfl
      have hσ_pos' : 0 < σ := hσ_pos
      rw [hCq_eq, hN_eq]
      generalize Aq = aq; generalize D_Ω = d0; generalize (H.card : ℝ) * X ^ (-2 / 3 : ℝ) = r0
      generalize σ = s0 at hσ_pos' ⊢; generalize σ_r = sr at hσr_pos ⊢
      field_simp [h1δ_pos.ne', hσr_pos.ne', hσ_pos'.ne']
    have hoff_sum : (∑ p₁ ∈ P, ∑ p₂ ∈ P,
        (∑ h₁ ∈ H, μ p₁ ((q : ℤ) - (h₁ : ℤ) * p₁) / N_norm) *
          (∑ h₂ ∈ H, μ p₂ ((q : ℤ) - (h₂ : ℤ) * p₂) / N_norm) *
          (D_Ω * ((1 + 1 / L ^ 10) * (σ_r ^ 2 / σ)))) =
        D_Ω * ((1 + 1 / L ^ 10) * (σ * Cq ^ 2)) := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsum_Aq]
      have hCq_eq : Cq = Aq / ((1 + δ) * σ) := rfl
      have hN_eq : N_norm = (1 + δ) * σ_r := rfl
      have hσ_pos' : 0 < σ := hσ_pos
      rw [hCq_eq, hN_eq]
      generalize Aq = aq; generalize D_Ω = d0; generalize (1 + 1 / L ^ 10) = e0
      generalize σ = s0 at hσ_pos' ⊢; generalize σ_r = sr at hσr_pos ⊢
      field_simp [h1δ_pos.ne', hσr_pos.ne', hσ_pos'.ne']
    rw [hdiag_sum, hoff_sum] at htot
    have hdiag_fin : D_Ω * (((H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm) * (σ * Cq)) ≤
        D_Ω * ((1 / L ^ 10) * (σ * Cq)) := by
      apply mul_le_mul_of_nonneg_left _ hD_pos.le
      exact mul_le_mul_of_nonneg_right hdiag (mul_nonneg hσ_pos.le hCq_nn)
    linarith only [htot, hdiag_fin]
  rw [hdev, hU_first, hsum_Q]
  have hCq_sq : Cq ^ 2 ≤ 4 * K ^ 2 := by nlinarith only [hCq_nn, hCq_hi]
  have hbound : D_Ω * ((1 / L ^ 10) * (σ * Cq) + (1 / L ^ 10) * (σ * Cq ^ 2)) ≤
      D_Ω * σ * (2 * K + 4 * K ^ 2) / L ^ 10 := by
    have heq1 : D_Ω * ((1 / L ^ 10) * (σ * Cq) + (1 / L ^ 10) * (σ * Cq ^ 2)) =
        (D_Ω * σ / L ^ 10) * (Cq + Cq ^ 2) := by ring
    have heq2 : D_Ω * σ * (2 * K + 4 * K ^ 2) / L ^ 10 =
        (D_Ω * σ / L ^ 10) * (2 * K + 4 * K ^ 2) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left (by linarith only [hCq_hi, hCq_sq]) (by positivity)
  have hstep : D_Ω * ((1 / L ^ 10) * (σ * Cq) + (1 + 1 / L ^ 10) * (σ * Cq ^ 2)) -
      2 * Cq * (D_Ω * (σ * Cq)) + Cq ^ 2 * (D_Ω * σ) =
      D_Ω * ((1 / L ^ 10) * (σ * Cq) + (1 / L ^ 10) * (σ * Cq ^ 2)) := by ring
  linarith only [hU_sq, hstep, hbound]
private def stepH1 : Prop := ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in Filter.atTop,
  let X : ℝ := x
  let U := Real.log (Real.log X)
  let y := c * X * Real.log X * Real.log U / U
  let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
  let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
  let T := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
  ∃ (H : Finset ℕ) (μ : ℕ → ℤ → ℝ) (u : ℝ),
    H.Nonempty ∧ (H.card : ℝ) ≤ (Real.log X) ^ (1 / 5 : ℝ) ∧
    (∀ h ∈ H, (h : ℝ) ≤ √(Real.log X)) ∧
    c₁ * U ≤ u ∧ u ≤ c₂ * U ∧
    (∀ p ∈ P, (∀ n : ℤ, 0 ≤ μ p n) ∧ (∀ n : ℤ, n ∉ T → μ p n = 0) ∧
      (∑ n ∈ T, μ p n) = 1 ∧ (∀ n : ℤ, μ p n ≤ X ^ (-2 / 3 : ℝ))) ∧
    (∀ q ∈ V, |(∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p)) - u * X / (2 * y)| ≤
      (1 / U ^ 3) * (u * X / (2 * y)))
private def stepH2 : Prop := ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in Filter.atTop,
  let X : ℝ := x
  let U := Real.log (Real.log X)
  let y := c * X * Real.log X * Real.log U / U
  let z := X ^ (Real.log U / (4 * U))
  let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
  let S := (Finset.range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ Real.log X ^ 20 < p)
  let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
  let σ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  40 * U ^ 2 / (Real.log X * Real.log U) ≤ σ ∧
  σ ≤ 120 * U ^ 2 / (Real.log X * Real.log U) ∧
  (V.card : ℝ) * σ ≤ 400 * c * X * U / Real.log X
private theorem r3_main : stepH1 → stepH2 → FGKMT_R2.stepH2 := by
  intro hMT hDens
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hMT⟩ := hMT
  set c : ℝ := c₁ / 900 with hc_def
  set K : ℝ := 12 * c₂ / c₁ with hK_def
  have hc : 0 < c := by positivity
  have hK : 3 ≤ K := by
    dsimp [K]; rw [le_div_iff₀ hc₁]; linarith only [hc₁, hc₁₂]
  refine ⟨c, K, hc, hK, ?_⟩
  filter_upwards [hMT c hc, hDens c hc, asymptotic_bounds c K hc hK] with x hxMT hxDens hxAsym
  let X : ℝ := x
  let L : ℝ := Real.log X
  let U : ℝ := Real.log L
  let y : ℝ := c * X * L * Real.log U / U
  let z : ℝ := X ^ (Real.log U / (4 * U))
  let P : Finset ℕ := (Finset.Ioc (x / 2) x).filter Nat.Prime
  let S : Finset ℕ := (Finset.range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ L ^ 20 < p)
  let V : Finset ℕ := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
  let T : Finset ℤ := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
  let Ω := ∀ p : S, Fin p.val
  let σ : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  obtain ⟨H, μ, u, hHne, hHcard, hHmax, hu_lo, hu_hi, hμ, havg⟩ := hxMT
  obtain ⟨hσ_lo, hσ_hi, hVσ⟩ := hxDens
  obtain ⟨hX1, hLge2, hUge1, hlogU_pos, hy_pos, hUge4K, h2L15, hsqrt_lt_L20, hsqrt_lt_half,
    h2sqrtX, h2y_sqrt, hL15_le_sqrt, hlogU_40, h14, h15, h16, h17, h18⟩ := hxAsym
  have hXpos : 0 < X := by linarith only [hX1]
  have hLpos : 0 < L := by linarith only [hLge2]
  have hUpos : 0 < U := by linarith only [hUge1]
  have hS_prime : ∀ s ∈ S, s.Prime := fun s hs => (Finset.mem_filter.mp hs).2.1
  have hS_notP : ∀ s ∈ S, s ∉ P := fun s hs => (Finset.mem_filter.mp hs).2.2.1
  have hS_gt : ∀ s ∈ S, L ^ 20 < (s : ℝ) := fun s hs => (Finset.mem_filter.mp hs).2.2.2
  have hS_min : ∀ s ∈ S, L ^ 20 ≤ (s : ℝ) := fun s hs => (hS_gt s hs).le
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_lo : ∀ p ∈ P, X / 2 < (p : ℝ) := fun p hp => by
    have hlt : x / 2 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hnat : x < 2 * p := by omega
    have hR : (x : ℝ) < 2 * (p : ℝ) := by exact_mod_cast hnat
    dsimp only [X]
    linarith only [hR]
  have hP_hi : ∀ p ∈ P, (p : ℝ) ≤ X := fun p hp => by
    dsimp only [X]
    exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hr1 : 1 ≤ H.card := Finset.one_le_card.mpr hHne
  have hr_le : (H.card : ℝ) ≤ L ^ (1 / 5 : ℝ) := hHcard
  have h2r_le_S : ∀ s ∈ S, (2 * H.card : ℝ) ≤ s := fun s hs => by
    linarith only [hS_min s hs, hr_le, h2L15]
  have hH_lt_S : ∀ s ∈ S, ∀ h ∈ H, h < s := fun s hs h hh => by
    exact_mod_cast (by linarith only [hHmax h hh, hS_gt s hs, hsqrt_lt_L20] : (h : ℝ) < s)
  let σ_r : ℝ := ∏ s ∈ S, (1 - (H.card : ℝ) / (s : ℝ))
  let δ : ℝ := 1 / (4 * U ^ 2)
  let N_norm : ℝ := (1 + δ) * σ_r
  let M₀ : ℝ := u * X / (2 * y)
  let C : ℝ := M₀ / ((1 + δ) * σ)
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]
    have h1 : (1 : ℝ) ≤ U ^ 2 := one_le_pow₀ hUge1
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith only [h1]
  have h1δ_pos : 0 < 1 + δ := by linarith only [hδ_pos]
  have hσ_pos : 0 < σ := by
    have hpos : 0 < 40 * U ^ 2 / (L * Real.log U) := by positivity
    linarith only [hpos, hσ_lo]
  have hσ_ge_invL : 1 / L ≤ σ := by
    have h1 : 1 / L ≤ 40 * U ^ 2 / (L * Real.log U) := by
      rw [div_le_div_iff₀ hLpos (by positivity)]
      nlinarith only [hLpos, hlogU_40]
    exact h1.trans hσ_lo
  obtain ⟨hσr_pow, hσr_pos⟩ := sigma_r_lower hS_prime h2r_le_S
  have hN_pos : 0 < N_norm := mul_pos h1δ_pos hσr_pos
  have hσr_ge_exp : Real.exp (-(2 * L ^ (1 / 5 : ℝ) * U)) ≤ σ_r := by
    have hpow1 : (1 / L) ^ (2 * H.card) ≤ σ ^ (2 * H.card) :=
      pow_le_pow_left₀ (by positivity) hσ_ge_invL _
    have hpow2 : Real.exp (-(2 * L ^ (1 / 5 : ℝ) * U)) ≤ (1 / L) ^ (2 * H.card) := by
      have hpos : 0 < (1 / L) ^ (2 * H.card) := by positivity
      rw [← Real.exp_log hpos]
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow, Real.log_div one_ne_zero hLpos.ne', Real.log_one, zero_sub]
      push_cast
      nlinarith only [hr_le, hUpos]
    exact hpow2.trans (hpow1.trans hσr_pow)
  have hinv_σr : 1 / σ_r ≤ Real.exp (2 * L ^ (1 / 5 : ℝ) * U) := by
    rw [div_le_iff₀ hσr_pos]
    have hmul := mul_le_mul_of_nonneg_left hσr_ge_exp (Real.exp_pos (2 * L ^ (1 / 5 : ℝ) * U)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  have hM₀_eq : M₀ = u * U / (2 * c * L * Real.log U) := by
    dsimp [M₀, y]
    field_simp [hXpos.ne', hLpos.ne', hUpos.ne', hlogU_pos.ne', hc.ne']
  have hC_lo : 3 ≤ C := by
    dsimp [C]
    rw [hM₀_eq, le_div_iff₀ (mul_pos h1δ_pos hσ_pos)]
    have hnum : c₁ * U ^ 2 / (2 * c * L * Real.log U) ≤ u * U / (2 * c * L * Real.log U) := by
      have : c₁ * U ^ 2 ≤ u * U := by nlinarith only [hu_lo, hUpos]
      exact div_le_div_of_nonneg_right this (by positivity)
    have hden : 3 * ((1 + δ) * σ) ≤ 3 * ((5 / 4) * (120 * U ^ 2 / (L * Real.log U))) := by
      have h1 : (1 + δ) * σ ≤ (5 / 4) * (120 * U ^ 2 / (L * Real.log U)) :=
        mul_le_mul (by linarith only [hδ_le]) hσ_hi hσ_pos.le (by norm_num)
      linarith only [h1]
    have heq : 3 * ((5 / 4 : ℝ) * (120 * U ^ 2 / (L * Real.log U))) =
        c₁ * U ^ 2 / (2 * c * L * Real.log U) := by
      dsimp [c]; field_simp [hc₁.ne', hLpos.ne', hlogU_pos.ne']; ring
    linarith only [hnum, hden, heq]
  have hC_hi : C ≤ K := by
    dsimp [C]
    rw [hM₀_eq, div_le_iff₀ (mul_pos h1δ_pos hσ_pos)]
    have hnum : u * U / (2 * c * L * Real.log U) ≤ c₂ * U ^ 2 / (2 * c * L * Real.log U) := by
      have : u * U ≤ c₂ * U ^ 2 := by nlinarith only [hu_hi, hUpos]
      exact div_le_div_of_nonneg_right this (by positivity)
    have hden : 40 * U ^ 2 / (L * Real.log U) ≤ (1 + δ) * σ := by
      have h1 : 1 * σ ≤ (1 + δ) * σ :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) hσ_pos.le
      linarith only [h1, hσ_lo]
    have hKden : K * (40 * U ^ 2 / (L * Real.log U)) ≤ K * ((1 + δ) * σ) :=
      mul_le_mul_of_nonneg_left hden (by linarith only [hK])
    have hcomp : c₂ * U ^ 2 / (2 * c * L * Real.log U) ≤ K * (40 * U ^ 2 / (L * Real.log U)) := by
      have heq1 : c₂ * U ^ 2 / (2 * c * L * Real.log U) =
          (450 * c₂ / c₁) * (U ^ 2 / (L * Real.log U)) := by
        dsimp [c]; field_simp [hc₁.ne', hLpos.ne', hlogU_pos.ne']; ring
      have heq2 : K * (40 * U ^ 2 / (L * Real.log U)) =
          (480 * c₂ / c₁) * (U ^ 2 / (L * Real.log U)) := by
        dsimp [K]; field_simp [hc₁.ne', hLpos.ne', hlogU_pos.ne']; ring
      rw [heq1, heq2]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
      have hc21 : 0 ≤ c₂ / c₁ := by positivity
      have e1 : 450 * c₂ / c₁ = 450 * (c₂ / c₁) := by ring
      have e2 : 480 * c₂ / c₁ = 480 * (c₂ / c₁) := by ring
      linarith only [hc21, e1, e2]
    linarith only [hnum, hcomp, hKden]
  have hΩ_nonempty : Nonempty Ω := ⟨fun s => ⟨0, (hS_prime s.val s.property).pos⟩⟩
  let D_Ω : ℝ := (Fintype.card Ω : ℝ)
  have hD_pos : 0 < D_Ω := by dsimp [D_Ω]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  let resZ : ℤ → ∀ s : S, Fin s.val := fun n s =>
    ⟨(n % (s.val : ℤ)).toNat, by
      have hs0 : (0 : ℤ) < s.val := by exact_mod_cast (hS_prime s.val s.property).pos
      have h1 := Int.emod_lt_of_pos n hs0
      have h2 := Int.emod_nonneg n hs0.ne'
      omega⟩
  have hresZ_nat : ∀ (q : ℕ) (s : S), (resZ (q : ℤ) s).val = q % s.val := by
    intro q s; dsimp [resZ]; rw [← Int.natCast_emod, Int.toNat_natCast]
  let Q : Ω → Finset ℕ := fun a => V.filter (fun q => ∀ s : S, (a s).val ≠ q % s.val)
  have hmemQ : ∀ (a : Ω) (q : ℕ), q ∈ Q a ↔ q ∈ V ∧ ∀ s : S, a s ≠ resZ (q : ℤ) s := by
    intro a q; simp only [Q, Finset.mem_filter, ne_eq, Fin.ext_iff, hresZ_nat]
  let Good : Ω → ℕ → ℤ → Prop := fun a p t =>
    ∀ s : S, a s ∉ H.image (fun h : ℕ => resZ (t + (h : ℤ) * (p : ℤ)) s)
  let Z : Ω → ℕ → ℝ := fun a p => ∑ t ∈ T, if Good a p t then μ p t else 0
  let d₀ : ℤ := (⌊y⌋₊ : ℤ) + 1
  have hd₀_notT : d₀ ∉ T := by simp only [T, Finset.mem_Icc, d₀]; omega
  have hd₀_ne : ∀ q ∈ V, ∀ h ∈ H, ∀ p ∈ P, (q : ℤ) - (h : ℤ) * (p : ℤ) ≠ d₀ := by
    intro q hq h _ p _
    have hqle : q ≤ ⌊y⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    have hhp : (0 : ℤ) ≤ (h : ℤ) * (p : ℤ) := by positivity
    dsimp [d₀]; omega
  have hlaw_ex : ∀ (a : Ω) (p : ℕ), ∃ law : PMF ℤ,
      ∀ t : ℤ, p ∈ P → t ≠ d₀ →
        (law t).toReal =
          if Z a p ≤ N_norm then (if Good a p t then μ p t / N_norm else 0) else 0 := by
    intro a p
    by_cases hp : p ∈ P
    · by_cases hZ : Z a p ≤ N_norm
      · let w : ℤ → ℝ := fun t =>
          if t = d₀ then 1 - Z a p / N_norm
          else if t ∈ T ∧ Good a p t then μ p t / N_norm else 0
        have hw_nn : ∀ t, 0 ≤ w t := by
          intro t; dsimp [w]; split_ifs
          · have : Z a p / N_norm ≤ 1 := (div_le_one hN_pos).mpr hZ
            linarith only [this]
          · exact div_nonneg ((hμ p hp).1 t) hN_pos.le
          · exact le_rfl
        have hw_supp : ∀ t, t ∉ insert d₀ T → w t = 0 := by
          intro t ht; simp only [Finset.mem_insert, not_or] at ht
          dsimp [w]; rw [if_neg ht.1, if_neg (fun h => ht.2 h.1)]
        have hw_sum : ∑ t ∈ insert d₀ T, w t = 1 := by
          rw [Finset.sum_insert hd₀_notT]
          have h1 : w d₀ = 1 - Z a p / N_norm := by simp [w]
          have h2 : ∑ t ∈ T, w t = Z a p / N_norm := by
            dsimp [Z]; rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro t ht
            have hne : t ≠ d₀ := fun h => hd₀_notT (h ▸ ht)
            dsimp [w]; rw [if_neg hne]
            by_cases hG : Good a p t <;> simp [ht, hG]
          rw [h1, h2]; ring
        obtain ⟨law, hlaw⟩ := pmf_of_finset_weights (insert d₀ T) w hw_nn hw_supp hw_sum
        refine ⟨law, fun t _ ht => ?_⟩
        rw [hlaw t]; dsimp [w]; rw [if_neg ht, if_pos hZ]
        by_cases htT : t ∈ T
        · by_cases hG : Good a p t <;> simp [htT, hG]
        · have hμ0 : μ p t = 0 := (hμ p hp).2.1 t htT
          simp [htT, hμ0]
      · refine ⟨PMF.pure d₀, fun t _ ht => ?_⟩
        rw [if_neg hZ, PMF.pure_apply, if_neg ht, ENNReal.toReal_zero]
    · exact ⟨PMF.pure d₀, fun _ h => (hp h).elim⟩
  choose law hlaw using hlaw_ex
  let Uval : Ω → ℕ → ℝ := fun a q =>
    ∑ p ∈ P, ∑ h ∈ H, if Good a p ((q : ℤ) - (h : ℤ) * p) then
      μ p ((q : ℤ) - (h : ℤ) * p) / N_norm else 0
  let Eover : Ω → ℕ → ℝ := fun a q =>
    ∑ p ∈ P, if N_norm < Z a p then
      (∑ h ∈ H, if Good a p ((q : ℤ) - (h : ℤ) * p) then
        μ p ((q : ℤ) - (h : ℤ) * p) / N_norm else 0) else 0
  have hmass_eq : ∀ (a : Ω) (p : ℕ), p ∈ P → ∀ q ∈ V,
      (∑ t ∈ H.image (fun h : ℕ => (q : ℤ) - (h : ℤ) * p), (law a p t).toReal) =
        if Z a p ≤ N_norm then
          ∑ h ∈ H, (if Good a p ((q : ℤ) - (h : ℤ) * p) then
            μ p ((q : ℤ) - (h : ℤ) * p) / N_norm else 0)
        else 0 := by
    intro a p hp q hq
    have hinj : Set.InjOn (fun h : ℕ => (q : ℤ) - (h : ℤ) * p) (H : Set ℕ) := by
      intro h₁ _ h₂ _ heq
      have hp0 : (0 : ℤ) < p := by exact_mod_cast (hP_prime p hp).pos
      have : ((h₁ : ℤ) - (h₂ : ℤ)) * p = 0 := by linarith only [heq]
      rcases mul_eq_zero.mp this with h | h <;> omega
    rw [Finset.sum_image hinj]
    have hcongr : (∑ h ∈ H, (law a p ((q : ℤ) - (h : ℤ) * p)).toReal) =
        ∑ h ∈ H, (if Z a p ≤ N_norm then
          (if Good a p ((q : ℤ) - (h : ℤ) * p) then μ p ((q : ℤ) - (h : ℤ) * p) / N_norm else 0)
          else 0) :=
      Finset.sum_congr rfl (fun h hh => hlaw a p _ hp (hd₀_ne q hq h hh p hp))
    rw [hcongr]; split_ifs <;> simp
  have hsum_mass_eq : ∀ (a : Ω), ∀ q ∈ V,
      (∑ p ∈ P, ∑ t ∈ H.image (fun h : ℕ => (q : ℤ) - (h : ℤ) * p), (law a p t).toReal) =
        Uval a q - Eover a q := by
    intro a q hq; dsimp [Uval, Eover]; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p hp; rw [hmass_eq a p hp q hq]
    by_cases hZ : Z a p ≤ N_norm
    · rw [if_pos hZ, if_neg (not_lt.mpr hZ), sub_zero]
    · rw [if_neg hZ, if_pos (lt_of_not_ge hZ), sub_self]
  have hmass_sparse : ∀ (a : Ω) (p : ℕ), p ∈ P → ∀ q ∈ V,
      (∑ t ∈ H.image (fun h : ℕ => (q : ℤ) - (h : ℤ) * p), (law a p t).toReal) ≤
        X ^ (-3 / 5 : ℝ) := by
    intro a p hp q hq; rw [hmass_eq a p hp q hq]
    have hX35_nn : 0 ≤ X ^ (-3 / 5 : ℝ) := Real.rpow_nonneg hXpos.le _
    split_ifs with hZ
    · calc _ ≤ ∑ _h ∈ H, (X ^ (-2 / 3 : ℝ) / σ_r) := by
            apply Finset.sum_le_sum; intro h _; split_ifs
            · have h1 : μ p ((q : ℤ) - (h : ℤ) * p) / N_norm ≤ X ^ (-2 / 3 : ℝ) / N_norm :=
                div_le_div_of_nonneg_right ((hμ p hp).2.2.2 ((q : ℤ) - (h : ℤ) * p)) hN_pos.le
              have h2 : X ^ (-2 / 3 : ℝ) / N_norm ≤ X ^ (-2 / 3 : ℝ) / σ_r :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg hXpos.le (-2 / 3 : ℝ)) hσr_pos
                  (show σ_r ≤ N_norm by dsimp [N_norm]; nlinarith only [hδ_pos, hσr_pos])
              exact h1.trans h2
            · positivity
        _ = (H.card : ℝ) * (1 / σ_r) * X ^ (-2 / 3 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (L ^ (1 / 5 : ℝ) * Real.exp (2 * L ^ (1 / 5 : ℝ) * U)) * X ^ (-2 / 3 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXpos.le _)
            exact mul_le_mul hr_le hinv_σr (by positivity) (by positivity)
        _ ≤ X ^ (1 / 15 : ℝ) * X ^ (-2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hXpos.le _)
        _ = X ^ (-3 / 5 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    · exact hX35_nn
  have hdiagZ : (H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) / σ_r ≤ 1 / L ^ 10 := by
    have hsq : (H.card : ℝ) ^ 2 ≤ L ^ (2 / 5 : ℝ) := by
      calc (H.card : ℝ) ^ 2 ≤ (L ^ (1 / 5 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hr_le 2
        _ = L ^ (1 / 5 : ℝ) * L ^ (1 / 5 : ℝ) := sq _
        _ = L ^ (2 / 5 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
    calc (H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) / σ_r
        = (H.card : ℝ) ^ 2 * (1 / σ_r) * X ^ (-2 / 3 : ℝ) := by ring
      _ ≤ L ^ (2 / 5 : ℝ) * Real.exp (2 * L ^ (1 / 5 : ℝ) * U) * X ^ (-2 / 3 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hXpos.le _)
          exact mul_le_mul hsq hinv_σr (by positivity) (by positivity)
      _ ≤ 1 / L ^ 10 := h15
  have hT_le : ∀ t ∈ T, |(t : ℝ)| ≤ y := fun t ht => by
    have h1 := Finset.mem_Icc.mp ht
    have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_pos.le
    have ha : -(⌊y⌋₊ : ℝ) ≤ (t : ℝ) := by exact_mod_cast h1.1
    have hb : (t : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h1.2
    rw [abs_le]; constructor <;> linarith only [ha, hb, hfl]
  have hZ_var : ∀ p ∈ P, (∑ a : Ω, (Z a p - σ_r) ^ 2) ≤ D_Ω * (2 / L ^ 10) * σ_r ^ 2 := fun p hp =>
    Z_second_moment hX1 hLpos hy_pos hS_prime (fun s hs heq => hS_notP s hs (heq ▸ hp))
      hS_min (hP_prime p hp) (hP_hi p hp) hr_le h2r_le_S hH_lt_S hHmax hT_le h2y_sqrt
      (hμ p hp).1 (hμ p hp).2.2.1 (hμ p hp).2.2.2 h16 hdiagZ
  let Cq : ℕ → ℝ := fun q => (∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p)) / ((1 + δ) * σ)
  have hCq_close : ∀ q ∈ V, |Cq q - C| ≤ 1 / (4 * U ^ 2) ∧ Cq q ≤ 2 * K := by
    intro q hq
    have hAq := havg q hq
    have hdiff : |Cq q - C| ≤ C / U ^ 3 := by
      dsimp [Cq, C]
      rw [← sub_div, abs_div, abs_of_pos (mul_pos h1δ_pos hσ_pos)]
      have h1 := div_le_div_of_nonneg_right hAq (mul_pos h1δ_pos hσ_pos).le
      have h2 : 1 / U ^ 3 * M₀ / ((1 + δ) * σ) = (M₀ / ((1 + δ) * σ)) / U ^ 3 := by ring
      linarith only [h1, h2]
    have hU3 : C / U ^ 3 ≤ 1 / (4 * U ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : C * (4 * U ^ 2) ≤ K * (4 * U ^ 2) := by nlinarith only [hC_hi, sq_nonneg U]
      have h2 : K * (4 * U ^ 2) = (4 * K) * U ^ 2 := by ring
      have h3 : (4 * K) * U ^ 2 ≤ U * U ^ 2 := mul_le_mul_of_nonneg_right hUge4K (sq_nonneg U)
      have h4 : U * U ^ 2 = 1 * U ^ 3 := by ring
      linarith only [h1, h2, h3, h4]
    have h14 : 1 / (4 * U ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hUge1]
    have hCq_hi : Cq q ≤ 2 * K := by
      have hup := (abs_le.mp (hdiff.trans hU3)).2
      linarith only [hup, hC_hi, h14, hK]
    exact ⟨hdiff.trans hU3, hCq_hi⟩
  have hdiagU : (H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm ≤ 1 / L ^ 10 := by
    have hr_le_sq : (H.card : ℝ) ≤ (H.card : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ H.card := by exact_mod_cast hr1
      nlinarith only [this]
    have h1 : (H.card : ℝ) * X ^ (-2 / 3 : ℝ) / N_norm ≤ (H.card : ℝ) * X ^ (-2 / 3 : ℝ) / σ_r :=
      div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hXpos.le _))
        hσr_pos (by dsimp [N_norm]; nlinarith only [hδ_pos, hσr_pos])
    have h2 : (H.card : ℝ) * X ^ (-2 / 3 : ℝ) / σ_r ≤ (H.card : ℝ) ^ 2 * X ^ (-2 / 3 : ℝ) / σ_r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le_sq (Real.rpow_nonneg hXpos.le _))
        hσr_pos.le
    exact (h1.trans h2).trans hdiagZ
  have hU_var : ∀ q ∈ V, (∑ a : Ω, if q ∈ Q a then (Uval a q - Cq q) ^ 2 else 0) ≤
      D_Ω * σ * (2 * K + 4 * K ^ 2) / L ^ 10 := by
    intro q hq
    have hcongr : (∑ a : Ω, if q ∈ Q a then (Uval a q - Cq q) ^ 2 else 0) =
        ∑ a : Ω, if (∀ s : S, a s ≠ resZ (q : ℤ) s) then (Uval a q - Cq q) ^ 2 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      have hiff : q ∈ Q a ↔ ∀ s : S, a s ≠ resZ (q : ℤ) s := by simp [hmemQ, hq]
      simp [hiff]
    rw [hcongr]
    exact U_second_moment hX1 hLpos hδ_pos hS_prime hS_notP hS_min hP_prime hP_lo hP_hi
      hr1 hr_le h2r_le_S hH_lt_S hHmax hsqrt_lt_half h2sqrtX
      (fun p hp => (hμ p hp).1) (fun p hp => (hμ p hp).2.2.2) hσ_pos (hCq_close q hq).2 h16 hdiagU
  let BadQ : Ω → Finset ℕ := fun a =>
    (Q a).filter (fun q =>
      1 / U ^ 2 < |(∑ p ∈ P, ∑ t ∈ H.image (fun h : ℕ => (q : ℤ) - (h : ℤ) * p),
        (law a p t).toReal) - C|)
  let B₁ : Ω → Finset ℕ := fun a => (Q a).filter (fun q => 1 / (2 * U ^ 2) < |Uval a q - Cq q|)
  let B₂ : Ω → Finset ℕ := fun a => (Q a).filter (fun q => 1 / (4 * U ^ 2) < Eover a q)
  have hBadQ_sub : ∀ a : Ω, BadQ a ⊆ B₁ a ∪ B₂ a := by
    intro a q hq
    obtain ⟨hqQ, hbad⟩ := Finset.mem_filter.mp hq
    have hqV : q ∈ V := ((hmemQ a q).mp hqQ).1
    rw [hsum_mass_eq a q hqV] at hbad
    have hclose := (hCq_close q hqV).1
    have hE_nn : 0 ≤ Eover a q := Finset.sum_nonneg (fun p hp => by
      split_ifs
      · exact Finset.sum_nonneg (fun h _ => by split_ifs; exact div_nonneg ((hμ p hp).1 _) hN_pos.le; exact le_rfl)
      · exact le_rfl)
    have htri : |Uval a q - Eover a q - C| ≤ |Uval a q - Cq q| + |Cq q - C| + Eover a q := by
      have heq : Uval a q - Eover a q - C = (Uval a q - Cq q) + (Cq q - C) + (-Eover a q) := by ring
      rw [heq]
      calc |(Uval a q - Cq q) + (Cq q - C) + -Eover a q|
          ≤ |(Uval a q - Cq q) + (Cq q - C)| + |-Eover a q| := abs_add_le _ _
        _ ≤ |Uval a q - Cq q| + |Cq q - C| + |-Eover a q| := by
            linarith only [abs_add_le (Uval a q - Cq q) (Cq q - C)]
        _ = |Uval a q - Cq q| + |Cq q - C| + Eover a q := by
            rw [abs_neg, abs_of_nonneg hE_nn]
    rw [Finset.mem_union]; by_contra hneither; push Not at hneither
    have h1 : |Uval a q - Cq q| ≤ 1 / (2 * U ^ 2) := by
      by_contra! hgt; exact hneither.1 (Finset.mem_filter.mpr ⟨hqQ, hgt⟩)
    have h2 : Eover a q ≤ 1 / (4 * U ^ 2) := by
      by_contra! hgt; exact hneither.2 (Finset.mem_filter.mpr ⟨hqQ, hgt⟩)
    have hsum : 1 / (2 * U ^ 2) + 1 / (4 * U ^ 2) + 1 / (4 * U ^ 2) = 1 / U ^ 2 := by ring
    linarith only [hbad, htri, h1, hclose, h2, hsum]
  have hB₁_sum : (∑ a : Ω, ((B₁ a).card : ℝ)) ≤ D_Ω * (1 / 4) * (X / L) := by
    have hpt : ∀ a : Ω, ((B₁ a).card : ℝ) ≤
        4 * U ^ 4 * ∑ q ∈ V, if q ∈ Q a then (Uval a q - Cq q) ^ 2 else 0 := by
      intro a
      have h1 : ((B₁ a).card : ℝ) * (1 / (2 * U ^ 2)) ^ 2 ≤ ∑ q ∈ B₁ a, (Uval a q - Cq q) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum; intro q hq
        have hgt := (Finset.mem_filter.mp hq).2
        calc (1 / (2 * U ^ 2)) ^ 2 ≤ |Uval a q - Cq q| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hgt.le 2
          _ = (Uval a q - Cq q) ^ 2 := sq_abs _
      have h2 : ∑ q ∈ B₁ a, (Uval a q - Cq q) ^ 2 ≤
          ∑ q ∈ V, if q ∈ Q a then (Uval a q - Cq q) ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        have hsub : B₁ a ⊆ V.filter (· ∈ Q a) := fun q hq => by
          have hqQ := (Finset.mem_filter.mp hq).1
          exact Finset.mem_filter.mpr ⟨((hmemQ a q).mp hqQ).1, hqQ⟩
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show (0 : ℝ) ≤ 4 * U ^ 4 by positivity)
      have hcancel : 4 * U ^ 4 * (((B₁ a).card : ℝ) * (1 / (2 * U ^ 2)) ^ 2) = ((B₁ a).card : ℝ) := by
        generalize ((B₁ a).card : ℝ) = b
        field_simp [hUpos.ne']; ring
      linarith only [h3, hcancel]
    calc (∑ a : Ω, ((B₁ a).card : ℝ))
        ≤ ∑ a : Ω, 4 * U ^ 4 * ∑ q ∈ V, if q ∈ Q a then (Uval a q - Cq q) ^ 2 else 0 :=
          Finset.sum_le_sum (fun a _ => hpt a)
      _ = 4 * U ^ 4 * ∑ q ∈ V, ∑ a : Ω, if q ∈ Q a then (Uval a q - Cq q) ^ 2 else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 * U ^ 4 * ∑ _q ∈ V, (D_Ω * σ * (2 * K + 4 * K ^ 2) / L ^ 10) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum (fun q hq => hU_var q hq)
      _ = D_Ω * (4 * U ^ 4 * ((V.card : ℝ) * σ) * (2 * K + 4 * K ^ 2) / L ^ 10) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ D_Ω * (4 * U ^ 4 * (400 * c * X * U / L) * (2 * K + 4 * K ^ 2) / L ^ 10) := by
          apply mul_le_mul_of_nonneg_left _ hD_pos.le
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hVσ (by positivity)
      _ = D_Ω * (4 * U ^ 4 * (400 * c * U) * (2 * K + 4 * K ^ 2) / L ^ 10) * (X / L) := by ring
      _ ≤ D_Ω * (1 / 4) * (X / L) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left h17 hD_pos.le
  have hB₂_sum : (∑ a : Ω, ((B₂ a).card : ℝ)) ≤ D_Ω * (1 / 4) * (X / L) := by
    have hpt : ∀ a : Ω, ((B₂ a).card : ℝ) ≤
        4 * U ^ 2 * (H.card : ℝ) * ∑ p ∈ P, (Z a p - σ_r) ^ 2 / (δ ^ 2 * σ_r ^ 2) := by
      intro a
      have h1 : ((B₂ a).card : ℝ) * (1 / (4 * U ^ 2)) ≤ ∑ q ∈ B₂ a, Eover a q := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum (fun q hq => (Finset.mem_filter.mp hq).2.le)
      have h2 : ∑ q ∈ B₂ a, Eover a q ≤ ∑ q ∈ V, Eover a q := by
        have hsub : B₂ a ⊆ V := fun q hq => ((hmemQ a q).mp (Finset.mem_filter.mp hq).1).1
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => Finset.sum_nonneg (fun p hp => by
          split_ifs
          · exact Finset.sum_nonneg (fun h _ => by split_ifs; exact div_nonneg ((hμ p hp).1 _) hN_pos.le; exact le_rfl)
          · exact le_rfl))
      have h3 : ∑ q ∈ V, Eover a q ≤
          (H.card : ℝ) * ∑ p ∈ P, (Z a p - σ_r) ^ 2 / (δ ^ 2 * σ_r ^ 2) := by
        dsimp [Eover]; rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum; intro p hp
        split_ifs with hgt
        · rw [Finset.sum_comm]
          have hinner : ∀ h ∈ H,
              (∑ q ∈ V, if Good a p ((q : ℤ) - (h : ℤ) * p) then
                μ p ((q : ℤ) - (h : ℤ) * p) / N_norm else 0) ≤ Z a p / N_norm := by
            intro h _
            let f : ℤ → ℝ := fun t => if Good a p t then μ p t / N_norm else 0
            have hf_nn : ∀ t, 0 ≤ f t := fun t => by
              dsimp [f]; split_ifs; exact div_nonneg ((hμ p hp).1 t) hN_pos.le; exact le_rfl
            have hf_supp : ∀ t, t ∉ T → f t = 0 := fun t ht => by
              dsimp [f]; rw [(hμ p hp).2.1 t ht, zero_div]; split_ifs <;> rfl
            have hinj : Set.InjOn (fun q : ℕ => (q : ℤ) - (h : ℤ) * p) (V : Set ℕ) := by
              intro q₁ _ q₂ _ heq
              have hZeq : (q₁ : ℤ) = (q₂ : ℤ) := by linarith only [heq]
              exact_mod_cast hZeq
            change (∑ q ∈ V, f ((q : ℤ) - (h : ℤ) * p)) ≤ Z a p / N_norm
            rw [← Finset.sum_image hinj]
            have hTsum : ∑ t ∈ T, f t = Z a p / N_norm := by
              dsimp [Z, f]; rw [Finset.sum_div]
              apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp
            rw [← hTsum]
            have hfilt : ∑ t ∈ V.image (fun q : ℕ => (q : ℤ) - (h : ℤ) * p), f t =
                ∑ t ∈ (V.image (fun q : ℕ => (q : ℤ) - (h : ℤ) * p)).filter (· ∈ T), f t := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) (fun t ht hnot =>
                hf_supp t (fun hT => hnot (Finset.mem_filter.mpr ⟨ht, hT⟩)))
            rw [hfilt]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht => (Finset.mem_filter.mp ht).2) (fun t _ _ => hf_nn t)
          calc _ ≤ ∑ _h ∈ H, (Z a p / N_norm) := Finset.sum_le_sum hinner
            _ = (H.card : ℝ) * (Z a p / N_norm) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (H.card : ℝ) * ((Z a p - σ_r) ^ 2 / (δ ^ 2 * σ_r ^ 2)) :=
                mul_le_mul_of_nonneg_left (overflow_sq_bound hσr_pos hδ_pos hgt) (Nat.cast_nonneg _)
        · simp only [Finset.sum_const_zero]
          exact mul_nonneg (Nat.cast_nonneg _)
            (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      have h4 := mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3)
        (show (0 : ℝ) ≤ 4 * U ^ 2 by positivity)
      have hcancel : 4 * U ^ 2 * (((B₂ a).card : ℝ) * (1 / (4 * U ^ 2))) = ((B₂ a).card : ℝ) := by
        generalize ((B₂ a).card : ℝ) = b
        field_simp [hUpos.ne']
      linarith only [h4, hcancel]
    have hPcard : (P.card : ℝ) ≤ X := by
      have hsub : P ⊆ Finset.Ioc 0 x := fun p hp =>
        Finset.mem_Ioc.mpr ⟨(hP_prime p hp).pos, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩
      dsimp only [X]
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp : (Finset.Ioc 0 x).card ≤ x)
    calc (∑ a : Ω, ((B₂ a).card : ℝ))
        ≤ ∑ a : Ω, 4 * U ^ 2 * (H.card : ℝ) * ∑ p ∈ P, (Z a p - σ_r) ^ 2 / (δ ^ 2 * σ_r ^ 2) :=
          Finset.sum_le_sum (fun a _ => hpt a)
      _ = 4 * U ^ 2 * (H.card : ℝ) * ∑ p ∈ P, (∑ a : Ω, (Z a p - σ_r) ^ 2) / (δ ^ 2 * σ_r ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_div]
      _ ≤ 4 * U ^ 2 * (H.card : ℝ) * ∑ _p ∈ P, ((D_Ω * (2 / L ^ 10) * σ_r ^ 2) / (δ ^ 2 * σ_r ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg U)) (Nat.cast_nonneg _))
          exact Finset.sum_le_sum (fun p hp =>
            div_le_div_of_nonneg_right (hZ_var p hp) (mul_nonneg (sq_nonneg δ) (sq_nonneg σ_r)))
      _ = D_Ω * (4 * U ^ 2 * (H.card : ℝ) * (P.card : ℝ) * (2 / L ^ 10) / δ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hσr_pos' : 0 < σ_r := hσr_pos
          generalize D_Ω = d0; generalize (H.card : ℝ) = r0; generalize (P.card : ℝ) = p0
          generalize σ_r = sr at hσr_pos' ⊢
          field_simp [hσr_pos'.ne', hδ_pos.ne']
      _ = D_Ω * (128 * U ^ 6 * (H.card : ℝ) * (P.card : ℝ) / L ^ 10) := by
          dsimp only [δ]
          generalize D_Ω = d0; generalize (H.card : ℝ) = r0; generalize (P.card : ℝ) = p0
          field_simp [hUpos.ne', hLpos.ne']; ring
      _ ≤ D_Ω * (128 * U ^ 6 * L ^ (1 / 5 : ℝ) * X / L ^ 10) := by
          apply mul_le_mul_of_nonneg_left _ hD_pos.le
          apply div_le_div_of_nonneg_right _ (pow_nonneg hLpos.le 10)
          have hm : (H.card : ℝ) * (P.card : ℝ) ≤ L ^ (1 / 5 : ℝ) * X :=
            mul_le_mul hr_le hPcard (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _)
          have e1 : 128 * U ^ 6 * (H.card : ℝ) * (P.card : ℝ) =
              128 * U ^ 6 * ((H.card : ℝ) * (P.card : ℝ)) := by ring
          have e2 : 128 * U ^ 6 * L ^ (1 / 5 : ℝ) * X =
              128 * U ^ 6 * (L ^ (1 / 5 : ℝ) * X) := by ring
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) (pow_nonneg hUpos.le 6))
      _ = D_Ω * (128 * U ^ 6 * L ^ (1 / 5 : ℝ) * L / L ^ 10) * (X / L) := by
          generalize D_Ω = d0; generalize L ^ (1 / 5 : ℝ) = l15
          field_simp [hLpos.ne']
      _ ≤ D_Ω * (1 / 4) * (X / L) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg hXpos.le hLpos.le)
          exact mul_le_mul_of_nonneg_left h18 hD_pos.le
  have hBadQ_sum : (∑ a : Ω, ((BadQ a).card : ℝ)) ≤ D_Ω * (1 / 2) * (X / L) := by
    have hle : ∀ a : Ω, ((BadQ a).card : ℝ) ≤ ((B₁ a).card : ℝ) + ((B₂ a).card : ℝ) := fun a => by
      exact_mod_cast (Finset.card_le_card (hBadQ_sub a)).trans (Finset.card_union_le _ _)
    calc (∑ a : Ω, ((BadQ a).card : ℝ))
        ≤ ∑ a : Ω, (((B₁ a).card : ℝ) + ((B₂ a).card : ℝ)) := Finset.sum_le_sum (fun a _ => hle a)
      _ = (∑ a : Ω, ((B₁ a).card : ℝ)) + (∑ a : Ω, ((B₂ a).card : ℝ)) := Finset.sum_add_distrib
      _ ≤ D_Ω * (1 / 4) * (X / L) + D_Ω * (1 / 4) * (X / L) := add_le_add hB₁_sum hB₂_sum
      _ = D_Ω * (1 / 2) * (X / L) := by ring
  let G : Finset Ω := Finset.univ.filter (fun a : Ω => ((BadQ a).card : ℝ) ≤ X / L)
  have hG_card : D_Ω / 2 ≤ (G.card : ℝ) := by
    let Gc : Finset Ω := Finset.univ.filter (fun a : Ω => ¬ ((BadQ a).card : ℝ) ≤ X / L)
    have hGc_bound : (Gc.card : ℝ) * (X / L) ≤ D_Ω * (1 / 2) * (X / L) := by
      calc (Gc.card : ℝ) * (X / L)
          = ∑ _a ∈ Gc, (X / L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Gc, ((BadQ a).card : ℝ) :=
            Finset.sum_le_sum (fun a ha => le_of_lt (not_le.mp (Finset.mem_filter.mp ha).2))
        _ ≤ ∑ a : Ω, ((BadQ a).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ D_Ω * (1 / 2) * (X / L) := hBadQ_sum
    have hGc_le : (Gc.card : ℝ) ≤ D_Ω / 2 := by
      have hXL : 0 < X / L := by positivity
      have := le_of_mul_le_mul_right hGc_bound hXL
      linarith only [this]
    have hpart : G.card + Gc.card = Fintype.card Ω := by
      have hdisj : Disjoint G Gc := by
        rw [Finset.disjoint_left]; intro a ha hna
        exact (Finset.mem_filter.mp hna).2 (Finset.mem_filter.mp ha).2
      have hunion : G ∪ Gc = Finset.univ := by
        ext a; simp only [G, Gc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hpartR : (G.card : ℝ) + (Gc.card : ℝ) = D_Ω := by
      dsimp only [D_Ω]; exact_mod_cast hpart
    linarith only [hpartR, hGc_le]
  refine ⟨G, hG_card, fun a ha => ⟨H, law a, C, hr_le.trans hL15_le_sqrt, hC_lo, hC_hi,
    fun p hp q hq => hmass_sparse a p hp q ((hmemQ a q).mp hq).1, (Finset.mem_filter.mp ha).2⟩⟩
end FGKMT_R3

end Comp_R1_H1_R1_H2_R1

section Comp_R1_H1_R1_H2_R1_H2
namespace Erdos687H2R1H2
open Real Finset Filter
private lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _; simp
private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this
private lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith
private lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N
private lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith
private lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring
private noncomputable def primePowerConst : ℝ :=
  ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
private lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
private lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  simpa using sum_log_div_mul_sub_one_le ∅
private lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr
private lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := primePowerConst_nonneg; simp; linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp; ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr
private noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst
private lemma mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith
private lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith
private lemma sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp
private lemma recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp; ring
  · simp
private lemma abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith
private noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N
private lemma mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N
  set b := Real.log ((N + 1 : ℕ) : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast; rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]; ring
    rw [e, hstep]; field_simp; ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]; gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring
private lemma abs_mertensG_sub_le_interval {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |mertensG B - mertensG A| ≤ (mertens1Const + 1) * (1 / Real.log A - 1 / Real.log B) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n (hA.trans hn)
    calc |mertensG (n + 1) - mertensG A|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG A)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG A| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring
private lemma sum_inv_sdiff_bound {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p) -
        (Real.log (Real.log B) - Real.log (Real.log A))| ≤
      (3 * mertens1Const + 1) / Real.log A := by
  have hsub : Nat.primesLE A ⊆ Nat.primesLE B := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hAB, hp.2⟩
  have hsum_eq : (∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p) =
      (∑ p ∈ Nat.primesLE B, (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE A, (1 : ℝ) / p := by
    have := Finset.sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / p)
    linarith
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hABr : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hlA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlAB : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hABr
  have hlB : 0 < Real.log B := lt_of_lt_of_le hlA hlAB
  have hC : 0 ≤ mertens1Const := mertens1Const_nonneg
  have hG := abs_mertensG_sub_le_interval hA hAB
  have hRA := abs_sum_log_div_sub_log_le_nat A
  have hRB := abs_sum_log_div_sub_log_le_nat B
  have hident : (∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p) -
      (Real.log (Real.log B) - Real.log (Real.log A)) =
      (mertensG B - mertensG A) +
      ((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B -
      ((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A := by
    rw [hsum_eq]; unfold mertensG; ring
  rw [hident]
  have h1 : |mertensG B - mertensG A| ≤ (mertens1Const + 1) / Real.log A := by
    refine hG.trans ?_
    have h0 : 0 ≤ 1 / Real.log B := by positivity
    have : (mertens1Const + 1) * (1 / Real.log A - 1 / Real.log B) ≤
        (mertens1Const + 1) * (1 / Real.log A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    exact this.trans_eq (by ring)
  have h2 : |((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B| ≤
      mertens1Const / Real.log A := by
    rw [abs_div, abs_of_pos hlB]
    exact (div_le_div_of_nonneg_right hRB hlB.le).trans (div_le_div_of_nonneg_left hC hlA hlAB)
  have h3 : |((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A| ≤
      mertens1Const / Real.log A := by
    rw [abs_div, abs_of_pos hlA]
    exact div_le_div_of_nonneg_right hRA hlA.le
  have htri : |(mertensG B - mertensG A) +
      ((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B -
      ((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A| ≤
      |mertensG B - mertensG A| +
      |((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B| +
      |((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A| := by
    have e1 := abs_add_le
      ((mertensG B - mertensG A) +
        ((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B)
      (-(((∑ p ∈ Nat.primesLE A, Real.log p / p) - Real.log A) / Real.log A))
    have e2 := abs_add_le (mertensG B - mertensG A)
      (((∑ p ∈ Nat.primesLE B, Real.log p / p) - Real.log B) / Real.log B)
    rw [← sub_eq_add_neg, abs_neg] at e1
    linarith
  have hcomb : (mertens1Const + 1) / Real.log A + mertens1Const / Real.log A +
      mertens1Const / Real.log A = (3 * mertens1Const + 1) / Real.log A := by ring
  linarith
private lemma sum_Ioc_inv_mul_pred {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (A : ℝ) := by
  have heq : ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
      1 / (A : ℝ) - 1 / (B : ℝ) := by
    induction B, hAB using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hsub : Finset.Ioc A (n + 1) = insert (n + 1) (Finset.Ioc A n) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Ioc A n := by simp
      rw [hsub, Finset.sum_insert hnot, ih]
      have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hA.trans hn
      have hterm : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1)) =
          1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) + 1 ≠ 0 by linarith]; ring
      rw [hterm]; ring
  rw [heq]
  have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
  linarith
private lemma log_prod_sdiff_bound {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    |Real.log (∏ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 - 1 / (p : ℝ))) +
        (Real.log (Real.log B) - Real.log (Real.log A))| ≤
      (3 * mertens1Const + 2) / Real.log A := by
  let S := Nat.primesLE B \ Nat.primesLE A
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hS_ne : ∀ p ∈ S, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_prime p hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP : Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) = ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)) :=
    Real.log_prod hS_ne
  have hterm_le : ∀ p ∈ S, -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      Real.log (1 - 1 / (p : ℝ)) ∧ Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS_prime p hp).two_le
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    constructor
    · have h := Real.one_sub_inv_le_log_of_pos hpos
      have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        have : (p : ℝ) ≠ 0 := by linarith
        field_simp; ring
      linarith
    · linarith [Real.log_le_sub_one_of_pos hpos]
  have hS_sub_Ioc : S ⊆ Finset.Ioc A B := by
    intro p hp
    obtain ⟨hpB, hpA⟩ := Finset.mem_sdiff.mp hp
    have hB' := (Nat.mem_primesLE.mp hpB).1
    have hpr := (Nat.mem_primesLE.mp hpB).2
    have hA' : A < p := by
      by_contra! hle
      exact hpA (Nat.mem_primesLE.mpr ⟨hle, hpr⟩)
    exact Finset.mem_Ioc.mpr ⟨hA', hB'⟩
  have htail : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / (A : ℝ) := by
    have h1 : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hS_sub_Ioc (fun k hk _ => ?_)
      have hkA := (Finset.mem_Ioc.mp hk).1
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    exact h1.trans (sum_Ioc_inv_mul_pred hA hAB)
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hlA_pos : 0 < Real.log A := Real.log_pos (by linarith)
  have hinvA_le : 1 / (A : ℝ) ≤ 1 / Real.log A := by
    apply one_div_le_one_div_of_le hlA_pos
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < A by linarith)
    linarith
  have hdiff_sum : |Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) + ∑ p ∈ S, (1 : ℝ) / p| ≤
      1 / Real.log A := by
    rw [hlogP]
    have hlo : -∑ p ∈ S, (1 : ℝ) / p - ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)) := by
      have hs := Finset.sum_le_sum (fun p hp => (hterm_le p hp).1)
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hs
      exact hs
    have hhi : ∑ p ∈ S, Real.log (1 - 1 / (p : ℝ)) ≤ -∑ p ∈ S, (1 : ℝ) / p := by
      have hs := Finset.sum_le_sum (fun p hp => (hterm_le p hp).2)
      rwa [Finset.sum_neg_distrib] at hs
    rw [abs_le]
    constructor <;> linarith
  have hM := sum_inv_sdiff_bound hA hAB
  have htri : |Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) + (Real.log (Real.log B) - Real.log (Real.log A))| ≤
      |Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) + ∑ p ∈ S, (1 : ℝ) / p| +
      |(∑ p ∈ S, (1 : ℝ) / p) - (Real.log (Real.log B) - Real.log (Real.log A))| := by
    have heq : Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) + (Real.log (Real.log B) - Real.log (Real.log A)) =
        (Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))) + ∑ p ∈ S, (1 : ℝ) / p) +
        -((∑ p ∈ S, (1 : ℝ) / p) - (Real.log (Real.log B) - Real.log (Real.log A))) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hcomb : 1 / Real.log A + (3 * mertens1Const + 1) / Real.log A =
      (3 * mertens1Const + 2) / Real.log A := by ring
  linarith
private lemma log_log_floor_close {t : ℝ} (ht : 4 ≤ t) :
    Real.log (Real.log ⌊t⌋₊) ≤ Real.log (Real.log t) ∧
      Real.log (Real.log t) ≤ Real.log (Real.log ⌊t⌋₊) + Real.log 2 / Real.log ⌊t⌋₊ := by
  have hfl2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hflR : (2 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hfl2
  have hle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hl_fl : 0 < Real.log ⌊t⌋₊ := Real.log_pos (by linarith)
  have hl_le : Real.log ⌊t⌋₊ ≤ Real.log t := Real.log_le_log (by linarith) hle
  have hl_t : 0 < Real.log t := lt_of_lt_of_le hl_fl hl_le
  have hl_hi : Real.log t ≤ Real.log ⌊t⌋₊ + Real.log 2 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]
    exact Real.log_le_log (by linarith) (by linarith)
  constructor
  · exact Real.log_le_log hl_fl hl_le
  · have hq := Real.log_le_sub_one_of_pos (div_pos hl_t hl_fl)
    rw [Real.log_div hl_t.ne' hl_fl.ne'] at hq
    have hdiv : Real.log t / Real.log ⌊t⌋₊ - 1 ≤ Real.log 2 / Real.log ⌊t⌋₊ := by
      rw [div_sub_one hl_fl.ne']
      exact div_le_div_of_nonneg_right (by linarith) hl_fl.le
    linarith
end Erdos687H2R1H2
private theorem sol_r3h2 : FGKMT_R3.stepH2 := by
  open Real Finset Filter in
  intro c hc
  have hL_top : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU_top : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hlogU_top : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hU_top
  have hy_top : Tendsto (fun x : ℕ =>
      c * (x : ℝ) * Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) /
        Real.log (Real.log (x : ℝ))) atTop atTop := by
    have hge : ∀ᶠ x : ℕ in atTop,
        (x : ℝ) ≤ c * (x : ℝ) * Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) /
          Real.log (Real.log (x : ℝ)) := by
      filter_upwards [hL_top.eventually_ge_atTop (max 4 ((2 / c) ^ 2)),
        hlogU_top.eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)]
        with x hL hlogU hx1
      have hL4 : 4 ≤ Real.log (x : ℝ) := (le_max_left _ _).trans hL
      have hLc : (2 / c) ^ 2 ≤ Real.log (x : ℝ) := (le_max_right _ _).trans hL
      have hLpos : 0 < Real.log (x : ℝ) := by linarith
      have hUpos : 0 < Real.log (Real.log (x : ℝ)) := Real.log_pos (by linarith)
      have hU_le : Real.log (Real.log (x : ℝ)) ≤ 2 * √(Real.log (x : ℝ)) := by
        have := Real.log_le_rpow_div hLpos.le (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [← Real.sqrt_eq_rpow] at this; linarith
      have hsqrt_ge : 2 / c ≤ √(Real.log (x : ℝ)) := Real.le_sqrt_of_sq_le hLc
      have hcL : Real.log (Real.log (x : ℝ)) ≤ c * Real.log (x : ℝ) := by
        have h1 : 2 ≤ c * √(Real.log (x : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hsqrt_ge hc.le
          rwa [mul_div_cancel₀ _ hc.ne'] at this
        have h2 : 2 * √(Real.log (x : ℝ)) ≤ c * √(Real.log (x : ℝ)) * √(Real.log (x : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        rw [mul_assoc, Real.mul_self_sqrt hLpos.le] at h2
        linarith
      rw [le_div_iff₀ hUpos]
      have hmul1 : (x : ℝ) * Real.log (Real.log (x : ℝ)) ≤ (x : ℝ) * (c * Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_left hcL (by linarith)
      have hmul2 : c * (x : ℝ) * Real.log (x : ℝ) * 1 ≤
          c * (x : ℝ) * Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) :=
        mul_le_mul_of_nonneg_left hlogU (by positivity)
      linarith
    exact tendsto_atTop_mono' atTop hge tendsto_natCast_atTop_atTop
  have hCheb : ∀ᶠ x : ℕ in atTop,
      let y := c * (x : ℝ) * Real.log (x : ℝ) * Real.log (Real.log (Real.log (x : ℝ))) /
        Real.log (Real.log (x : ℝ))
      (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (Real.log 4 + 1) * y / Real.log y :=
    hy_top.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  set C_err : ℝ := 3 * Erdos687H2R1H2.mertens1Const + 4
  have hCerr_pos : 0 < C_err := by
    have := Erdos687H2R1H2.mertens1Const_nonneg; dsimp [C_err]; linarith
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [hCheb, hL_top.eventually_ge_atTop (max 16 ((2 / c) ^ 2)),
    hU_top.eventually_ge_atTop (max 4 (C_err / Real.log (3 / 2 : ℝ) + 2)),
    hlogU_top.eventually_ge_atTop 400,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 : ℝ)] with x hxCheb hLbig hUbig hlogU400 hx4
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  set U : ℝ := Real.log L
  set y : ℝ := c * X * L * Real.log U / U
  set z : ℝ := X ^ (Real.log U / (4 * U))
  let P : Finset ℕ := (Finset.Ioc (x / 2) x).filter Nat.Prime
  let S : Finset ℕ := (Finset.range (⌊z⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ L ^ 20 < p)
  let V : Finset ℕ := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
  let σ : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  have hXpos : 0 < X := by linarith
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hLbig
  have hLc : (2 / c) ^ 2 ≤ L := (le_max_right _ _).trans hLbig
  have hLpos : 0 < L := by linarith
  have hU4 : 4 ≤ U := (le_max_left _ _).trans hUbig
  have hUerr : C_err / Real.log (3 / 2 : ℝ) + 2 ≤ U := (le_max_right _ _).trans hUbig
  have hUpos : 0 < U := by linarith
  have hlogU_pos : 0 < Real.log U := by linarith
  have hlogU_lt_U : Real.log U < U := by
    have := Real.log_le_sub_one_of_pos hUpos; linarith
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hXpos _
  have hlog_z : Real.log z = (Real.log U / (4 * U)) * L := by
    dsimp [z]; rw [Real.log_rpow hXpos]
  have hz_lt_half : z < X / 2 := by
    have hlog_half : Real.log (X / 2) = L - Real.log 2 := by
      rw [Real.log_div hXpos.ne' (by norm_num)]
    have hlt : Real.log z < Real.log (X / 2) := by
      rw [hlog_z, hlog_half]
      have hfrac : Real.log U / (4 * U) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        linarith
      have h1 : (Real.log U / (4 * U)) * L ≤ (1 / 4) * L :=
        mul_le_mul_of_nonneg_right hfrac hLpos.le
      have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    exact (Real.log_lt_log_iff hz_pos (by linarith)).mp hlt
  set A : ℕ := ⌊L ^ 20⌋₊
  set B : ℕ := ⌊z⌋₊
  have hL20_ge4 : 4 ≤ L ^ 20 := by
    have : (16 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL16 20
    norm_num at this; linarith
  have hL20_le_z : L ^ 20 ≤ z := by
    rw [← Real.log_le_log_iff (by positivity) hz_pos, hlog_z, Real.log_pow]
    push_cast
    have hU_le_sqrt : U ≤ 2 * √L := by
      have := Real.log_le_rpow_div hLpos.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this; linarith
    have hU2 : U ^ 2 ≤ 4 * L := by
      have := pow_le_pow_left₀ hUpos.le hU_le_sqrt 2
      rw [mul_pow, Real.sq_sqrt hLpos.le] at this; linarith
    rw [show Real.log L = U from rfl, div_mul_eq_mul_div, le_div_iff₀ (show 0 < 4 * U by positivity)]
    have h1 : 20 * U * (4 * U) = 80 * U ^ 2 := by ring
    have h2 : 80 * U ^ 2 ≤ 320 * L := by linarith
    have h3 : 320 * L ≤ Real.log U * L := mul_le_mul_of_nonneg_right (by linarith) hLpos.le
    linarith
  have hz_ge4 : 4 ≤ z := hL20_ge4.trans hL20_le_z
  have hA2 : 2 ≤ A := Nat.le_floor (by norm_num; linarith)
  have hAB : A ≤ B := Nat.floor_mono hL20_le_z
  have hS_eq : S = Nat.primesLE B \ Nat.primesLE A := by
    ext p
    simp only [S, P, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Nat.mem_primesLE,
      Nat.lt_succ_iff, Finset.mem_Ioc]
    have hfl : L ^ 20 < (p : ℝ) ↔ A < p := (Nat.floor_lt (by positivity)).symm
    constructor
    · rintro ⟨hpB, hpPr, _, hpgt⟩
      have hAp : A < p := hfl.mp hpgt
      exact ⟨⟨hpB, hpPr⟩, fun h => by omega⟩
    · rintro ⟨⟨hpB, hpPr⟩, hnotA⟩
      have hAp : A < p := by
        by_contra! hle
        exact hnotA ⟨hle, hpPr⟩
      have hp_notP : ¬ ((x / 2 < p ∧ p ≤ x) ∧ p.Prime) := by
        rintro ⟨⟨hgt, _⟩, _⟩
        have h1 : (p : ℝ) ≤ z := (Nat.le_floor_iff hz_pos.le).mp hpB
        have h2 : x < 2 * p := by omega
        have h3 : (x : ℝ) < 2 * (p : ℝ) := by exact_mod_cast h2
        linarith
      exact ⟨hpB, hpPr, hp_notP, hfl.mpr hAp⟩
  have hprod_pos : 0 < σ := by
    dsimp [σ]
    apply Finset.prod_pos
    intro p hp
    have hpPr : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpPr.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hM := Erdos687H2R1H2.log_prod_sdiff_bound hA2 hAB
  rw [← hS_eq] at hM
  obtain ⟨hflA_lo, hflA_hi⟩ := Erdos687H2R1H2.log_log_floor_close hL20_ge4
  obtain ⟨hflB_lo, hflB_hi⟩ := Erdos687H2R1H2.log_log_floor_close hz_ge4
  have hA2R : (2 : ℝ) ≤ A := by exact_mod_cast hA2
  have hlA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hlA_le_hlB : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hAB)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hdiffB : |Real.log (Real.log (B : ℝ)) - Real.log (Real.log z)| ≤
      Real.log 2 / Real.log (A : ℝ) := by
    have h1 : Real.log 2 / Real.log (B : ℝ) ≤ Real.log 2 / Real.log (A : ℝ) :=
      div_le_div_of_nonneg_left hlog2_pos.le hlA_pos hlA_le_hlB
    rw [abs_le]; constructor <;> linarith
  have hdiffA : |Real.log (Real.log (A : ℝ)) - Real.log (Real.log (L ^ 20))| ≤
      Real.log 2 / Real.log (A : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  have hlog_ratio : -(Real.log (Real.log z) - Real.log (Real.log (L ^ 20))) =
      Real.log (80 * U ^ 2 / (L * Real.log U)) := by
    rw [hlog_z, Real.log_pow]
    push_cast
    have hlogL : Real.log L = U := rfl
    rw [hlogL]
    have hnum_pos : 0 < 20 * U := by positivity
    have hden_pos : 0 < Real.log U / (4 * U) * L := by positivity
    rw [neg_sub, ← Real.log_div hnum_pos.ne' hden_pos.ne']
    congr 1
    field_simp [hUpos.ne', hLpos.ne', hlogU_pos.ne']; ring
  have hlA_ge : C_err / Real.log (3 / 2 : ℝ) ≤ Real.log (A : ℝ) := by
    have h1 : L ^ 20 < 2 * (A : ℝ) := by
      have hlt : L ^ 20 < (A : ℝ) + 1 := Nat.lt_floor_add_one (L ^ 20)
      linarith
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at h2
    push_cast at h2
    have hlogL : Real.log L = U := rfl
    rw [hlogL] at h2
    linarith
  have hlog_err : |Real.log σ - Real.log (80 * U ^ 2 / (L * Real.log U))| ≤
      Real.log (3 / 2 : ℝ) := by
    have h1 : |Real.log σ - Real.log (80 * U ^ 2 / (L * Real.log U))| ≤
        C_err / Real.log (A : ℝ) := by
      rw [← hlog_ratio, sub_neg_eq_add]
      have hsplit : Real.log σ + (Real.log (Real.log z) - Real.log (Real.log (L ^ 20))) =
          (Real.log σ + (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))) +
          (Real.log (Real.log z) - Real.log (Real.log (B : ℝ))) +
          (Real.log (Real.log (A : ℝ)) - Real.log (Real.log (L ^ 20))) := by ring
      rw [hsplit]
      have htri1 := abs_add_le
        ((Real.log σ + (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ)))) +
          (Real.log (Real.log z) - Real.log (Real.log (B : ℝ))))
        (Real.log (Real.log (A : ℝ)) - Real.log (Real.log (L ^ 20)))
      have htri2 := abs_add_le
        (Real.log σ + (Real.log (Real.log (B : ℝ)) - Real.log (Real.log (A : ℝ))))
        (Real.log (Real.log z) - Real.log (Real.log (B : ℝ)))
      have hdiffB' : |Real.log (Real.log z) - Real.log (Real.log (B : ℝ))| ≤
          Real.log 2 / Real.log (A : ℝ) := by
        rw [abs_sub_comm]; exact hdiffB
      have h2div : 2 * Real.log 2 / Real.log (A : ℝ) ≤ 2 / Real.log (A : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hlA_pos.le
      have hcomb : (3 * Erdos687H2R1H2.mertens1Const + 2) / Real.log (A : ℝ) +
          Real.log 2 / Real.log (A : ℝ) + Real.log 2 / Real.log (A : ℝ) =
          (3 * Erdos687H2R1H2.mertens1Const + 2) / Real.log (A : ℝ) +
            2 * Real.log 2 / Real.log (A : ℝ) := by ring
      have hcomb2 : (3 * Erdos687H2R1H2.mertens1Const + 2) / Real.log (A : ℝ) +
          2 / Real.log (A : ℝ) = C_err / Real.log (A : ℝ) := by dsimp [C_err]; ring
      linarith
    have h2 : C_err / Real.log (A : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
      rw [div_le_iff₀ hlA_pos]
      have := mul_le_mul_of_nonneg_left hlA_ge hlog32_pos.le
      rwa [mul_div_cancel₀ _ hlog32_pos.ne'] at this
    exact h1.trans h2
  have htarget_pos : 0 < 80 * U ^ 2 / (L * Real.log U) := by positivity
  have hσ_lo : 40 * U ^ 2 / (L * Real.log U) ≤ σ := by
    have h1 := (abs_le.mp hlog_err).1
    have h2 : Real.log (40 * U ^ 2 / (L * Real.log U)) ≤ Real.log σ := by
      have h40_le : 40 * U ^ 2 / (L * Real.log U) ≤ (2 / 3 : ℝ) * (80 * U ^ 2 / (L * Real.log U)) := by
        have : (0 : ℝ) ≤ U ^ 2 / (L * Real.log U) := by positivity
        have e1 : 40 * U ^ 2 / (L * Real.log U) = 40 * (U ^ 2 / (L * Real.log U)) := by ring
        have e2 : (2 / 3 : ℝ) * (80 * U ^ 2 / (L * Real.log U)) = (160 / 3 : ℝ) * (U ^ 2 / (L * Real.log U)) := by ring
        linarith
      have hlog40 : Real.log (40 * U ^ 2 / (L * Real.log U)) ≤
          Real.log ((2 / 3 : ℝ) * (80 * U ^ 2 / (L * Real.log U))) :=
        Real.log_le_log (by positivity) h40_le
      rw [Real.log_mul (by norm_num) htarget_pos.ne'] at hlog40
      have hlog23 : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
        rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    exact (Real.log_le_log_iff (by positivity) hprod_pos).mp h2
  have hσ_hi : σ ≤ 120 * U ^ 2 / (L * Real.log U) := by
    have h1 := (abs_le.mp hlog_err).2
    have h2 : Real.log σ ≤ Real.log (120 * U ^ 2 / (L * Real.log U)) := by
      have heq : 120 * U ^ 2 / (L * Real.log U) = (3 / 2 : ℝ) * (80 * U ^ 2 / (L * Real.log U)) := by ring
      rw [heq, Real.log_mul (by norm_num) htarget_pos.ne']
      linarith
    exact (Real.log_le_log_iff hprod_pos (by positivity)).mp h2
  have hV_le : (V.card : ℝ) ≤ 2.4 * c * X * Real.log U / U := by
    have hV_sub : V ⊆ Nat.primesLE ⌊y⌋₊ := by
      intro q hq
      obtain ⟨hqIoc, hqPr⟩ := Finset.mem_filter.mp hq
      exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hqIoc).2, hqPr⟩
    have hV_card : (V.card : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card hV_sub
    have hX_le_y : X ≤ y := by
      have hU_le : U ≤ 2 * √L := by
        have := Real.log_le_rpow_div hLpos.le (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [← Real.sqrt_eq_rpow] at this; linarith
      have hsqrt_ge : 2 / c ≤ √L := Real.le_sqrt_of_sq_le hLc
      have hcL : U ≤ c * L := by
        have h1 : 2 ≤ c * √L := by
          have := mul_le_mul_of_nonneg_left hsqrt_ge hc.le
          rwa [mul_div_cancel₀ _ hc.ne'] at this
        have h2 : 2 * √L ≤ c * √L * √L := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        rw [mul_assoc, Real.mul_self_sqrt hLpos.le] at h2
        linarith
      dsimp [y]
      rw [le_div_iff₀ hUpos]
      have h1 : X * U ≤ X * (c * L) := mul_le_mul_of_nonneg_left hcL hXpos.le
      have h2 : c * X * L * 1 ≤ c * X * L * Real.log U :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have hy_pos : 0 < y := lt_of_lt_of_le hXpos hX_le_y
    have hL_le_logy : L ≤ Real.log y := Real.log_le_log hXpos hX_le_y
    have hlog4 : Real.log 4 + 1 ≤ 2.4 := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hCheb' : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (Real.log 4 + 1) * y / Real.log y := hxCheb
    calc (V.card : ℝ)
        ≤ (Real.log 4 + 1) * y / Real.log y := hV_card.trans hCheb'
      _ ≤ (Real.log 4 + 1) * y / L :=
          div_le_div_of_nonneg_left (by positivity) hLpos hL_le_logy
      _ ≤ 2.4 * y / L := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog4 hy_pos.le) hLpos.le
      _ = 2.4 * c * X * Real.log U / U := by dsimp [y]; field_simp [hLpos.ne', hUpos.ne']
  have hVσ : (V.card : ℝ) * σ ≤ 400 * c * X * U / L := by
    calc (V.card : ℝ) * σ
        ≤ (2.4 * c * X * Real.log U / U) * (120 * U ^ 2 / (L * Real.log U)) :=
          mul_le_mul hV_le hσ_hi hprod_pos.le (by positivity)
      _ = 288 * c * X * U / L := by field_simp [hUpos.ne', hLpos.ne', hlogU_pos.ne']; ring
      _ ≤ 400 * c * X * U / L := by
          have : (0 : ℝ) ≤ c * X * U / L := by positivity
          have e1 : 288 * c * X * U / L = 288 * (c * X * U / L) := by ring
          have e2 : 400 * c * X * U / L = 400 * (c * X * U / L) := by ring
          linarith
  exact ⟨hσ_lo, hσ_hi, hVσ⟩

end Comp_R1_H1_R1_H2_R1_H2

section Comp_R1_H1_R1_H2_R1_H1_R1
namespace FGKMT_R4
open Finset Filter Real
open scoped Classical
private lemma totient_div_bounds {B : ℕ} (hB : B = 1 ∨ B.Prime) :
    (0 : ℝ) < (B : ℝ) ∧ (1 / 2 : ℝ) ≤ (B.totient : ℝ) / (B : ℝ) ∧ (B.totient : ℝ) / (B : ℝ) ≤ 1 := by
  rcases hB with rfl | hp
  · norm_num
  · have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hp.two_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by linarith
    have htot : (B.totient : ℝ) = (B : ℝ) - 1 := by
      rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    refine ⟨hBpos, ?_, ?_⟩
    · rw [htot, le_div_iff₀ hBpos]
      linarith
    · rw [htot, div_le_iff₀ hBpos]
      linarith
private lemma tendsto_floor_log_rpow :
    Tendsto (fun x : ℕ => ⌊(Real.log (x : ℝ)) ^ (1 / 5 : ℝ)⌋₊) atTop atTop := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow : Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hlog
  exact tendsto_nat_floor_atTop.comp hrpow
private lemma asymptotic_helpers (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop,
      let X : ℝ := x
      let L := Real.log X
      let U := Real.log L
      let y := c * X * L * Real.log U / U
      let r := ⌊L ^ (1 / 5 : ℝ)⌋₊
      100 ≤ X ∧ 1024 ≤ L ∧ 10 ≤ U ∧ 1 ≤ Real.log U ∧ X ≤ y ∧
      2 ≤ r ∧ (r : ℝ) ≤ L ^ (1 / 5 : ℝ) ∧ (1 / 2 : ℝ) * L ^ (1 / 5 : ℝ) ≤ (r : ℝ) ∧
      2 * ((r : ℝ) ^ 2) ≤ √L ∧
      (1 / 10 : ℝ) * U ≤ Real.log (r : ℝ) ∧ Real.log (r : ℝ) ≤ U := by
  have hX : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hX
  have hU : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hlogU : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hU
  have hL_div_U : Tendsto (fun x : ℕ => Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => Real.log t / t) atTop (nhds 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun t : ℝ => (Real.log t / t)⁻¹) atTop atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h1, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      exact div_pos (Real.log_pos ht) (by linarith)
    have h3 : Tendsto (fun t : ℝ => t / Real.log t) atTop atTop := by
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      simp [inv_div]
    exact h3.comp hL
  have hL15 : Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hL
  filter_upwards [hX.eventually (eventually_ge_atTop (100 : ℝ)),
    hL.eventually (eventually_ge_atTop (1024 : ℝ)),
    hU.eventually (eventually_ge_atTop (10 : ℝ)),
    hlogU.eventually (eventually_ge_atTop (1 : ℝ)),
    hL_div_U.eventually (eventually_ge_atTop (1 / c)),
    hL15.eventually (eventually_ge_atTop (4 : ℝ))] with x hX100 hL1024 hU10 hlogU1 hLU hL15_4
  dsimp only
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  set U : ℝ := Real.log L
  set y : ℝ := c * X * L * Real.log U / U
  set r : ℕ := ⌊L ^ (1 / 5 : ℝ)⌋₊
  have hXpos : 0 < X := by linarith only [hX100]
  have hLpos : 0 < L := by linarith only [hL1024]
  have hUpos : 0 < U := by linarith only [hU10]
  have hy_ge_X : X ≤ y := by
    have h1 : 1 ≤ c * (L / U) := by
      have := mul_le_mul_of_nonneg_left hLU hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    have h2 : c * (L / U) * 1 ≤ c * (L / U) * Real.log U :=
      mul_le_mul_of_nonneg_left hlogU1 (by positivity)
    have h3 : X * 1 ≤ X * (c * (L / U) * Real.log U) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hXpos.le
    have hEq : X * (c * (L / U) * Real.log U) = y := by
      dsimp only [y]; ring
    linarith only [h3, hEq]
  have hr_le : (r : ℝ) ≤ L ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hr_gt : L ^ (1 / 5 : ℝ) - 1 < (r : ℝ) := by
    have := Nat.lt_floor_add_one (L ^ (1 / 5 : ℝ))
    linarith
  have hr_ge_half : (1 / 2 : ℝ) * L ^ (1 / 5 : ℝ) ≤ (r : ℝ) := by linarith
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have h2r2_le : 2 * ((r : ℝ) ^ 2) ≤ √L := by
    have hsq : (r : ℝ) ^ 2 ≤ (L ^ (1 / 5 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
    have hpow2 : (L ^ (1 / 5 : ℝ)) ^ 2 = L ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      norm_num
    have hL10 : (2 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
      have h1024 : (2 : ℝ) ^ (10 : ℕ) = 1024 := by norm_num
      have hbase : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) ≤ L ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hbase
      norm_num at hbase
      exact hbase
    have hprod : 2 * L ^ (2 / 5 : ℝ) ≤ L ^ (1 / 10 : ℝ) * L ^ (2 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right hL10 (by positivity)
    have hmul : L ^ (1 / 10 : ℝ) * L ^ (2 / 5 : ℝ) = √L := by
      rw [← Real.rpow_add hLpos, Real.sqrt_eq_rpow]
      norm_num
    linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlogr_le : Real.log (r : ℝ) ≤ U := by
    have h1 : Real.log (r : ℝ) ≤ Real.log (L ^ (1 / 5 : ℝ)) :=
      Real.log_le_log hrpos hr_le
    rw [Real.log_rpow hLpos] at h1
    linarith
  have hlogr_ge : (1 / 10 : ℝ) * U ≤ Real.log (r : ℝ) := by
    have h1 : Real.log ((1 / 2 : ℝ) * L ^ (1 / 5 : ℝ)) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by positivity) hr_ge_half
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hLpos, one_div, Real.log_inv] at h1
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  exact ⟨hX100, hL1024, hU10, hlogU1, hy_ge_X, hr2, hr_le, hr_ge_half, h2r2_le, hlogr_ge, hlogr_le⟩
private lemma ratio_error_bound {ε M₁ M₂ S₂ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
    (hM₁ : 0 < M₁) (hM₂ : 0 ≤ M₂)
    (hlo : (1 - ε) * M₂ ≤ S₂) (hhi : S₂ ≤ (1 + ε) * M₂)
    {s : ℝ} (hs_lo : S₂ / ((1 + ε) * M₁) ≤ s) (hs_hi : s ≤ S₂ / ((1 - ε) * M₁)) :
    |s - M₂ / M₁| ≤ 4 * ε * (M₂ / M₁) := by
  have h1m : (0 : ℝ) < 1 - ε := by linarith
  have h1p : (0 : ℝ) < 1 + ε := by linarith
  have hupper : s - M₂ / M₁ ≤ 4 * ε * (M₂ / M₁) := by
    have h1 : S₂ / ((1 - ε) * M₁) ≤ ((1 + ε) / (1 - ε)) * (M₂ / M₁) := by
      have heq : ((1 + ε) / (1 - ε)) * (M₂ / M₁) = ((1 + ε) * M₂) / ((1 - ε) * M₁) := by
        field_simp [h1m.ne', hM₁.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hhi (by positivity)
    have h2 : (1 + ε) / (1 - ε) ≤ 1 + 4 * ε := by
      rw [div_le_iff₀ h1m]
      nlinarith only [hε0, hε]
    have h3 : ((1 + ε) / (1 - ε)) * (M₂ / M₁) ≤ (1 + 4 * ε) * (M₂ / M₁) :=
      mul_le_mul_of_nonneg_right h2 (div_nonneg hM₂ hM₁.le)
    linarith only [hs_hi, h1, h3]
  have hlower : -(4 * ε * (M₂ / M₁)) ≤ s - M₂ / M₁ := by
    have h1 : ((1 - ε) / (1 + ε)) * (M₂ / M₁) ≤ S₂ / ((1 + ε) * M₁) := by
      have heq : ((1 - ε) / (1 + ε)) * (M₂ / M₁) = ((1 - ε) * M₂) / ((1 + ε) * M₁) := by
        field_simp [h1p.ne', hM₁.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hlo (by positivity)
    have h2 : 1 - 4 * ε ≤ (1 - ε) / (1 + ε) := by
      rw [le_div_iff₀ h1p]
      nlinarith only [hε0, hε]
    have h3 : (1 - 4 * ε) * (M₂ / M₁) ≤ ((1 - ε) / (1 + ε)) * (M₂ / M₁) :=
      mul_le_mul_of_nonneg_right h2 (div_nonneg hM₂ hM₁.le)
    linarith only [hs_lo, h1, h3]
  exact abs_le.mpr ⟨hlower, hupper⟩
private lemma rpow_pointwise_bound {X : ℝ} (hX : 1 ≤ X) :
    X ^ (1 / 4 : ℝ) / (X * X ^ (-(1 / 20 : ℝ))) ≤ X ^ (-2 / 3 : ℝ) := by
  have hXpos : 0 < X := by linarith only [hX]
  have hden : X * X ^ (-(1 / 20 : ℝ)) = X ^ (19 / 20 : ℝ) := by
    calc X * X ^ (-(1 / 20 : ℝ))
        = X ^ (1 : ℝ) * X ^ (-(1 / 20 : ℝ)) := by rw [Real.rpow_one]
      _ = X ^ ((1 : ℝ) + -(1 / 20 : ℝ)) := (Real.rpow_add hXpos _ _).symm
      _ = X ^ (19 / 20 : ℝ) := by norm_num
  have hdiv : X ^ (1 / 4 : ℝ) / X ^ (19 / 20 : ℝ) = X ^ (-(7 / 10 : ℝ)) := by
    rw [← Real.rpow_sub hXpos]
    congr 1; norm_num
  rw [hden, hdiv]
  exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
private lemma m2_div_m1_eq {a b c d e f g : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) :
    a * c * (e / 10) * g * f / (2 * d * f) = a * (c * e / (10 * b)) * g * b / (2 * d) := by
  field_simp [hb, hd, hf]
private def stepH1 : Prop :=
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∃ M : ℕ → ℝ,
        (∀ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
          |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
            (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
        (∑ q ∈ (Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
          C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x))
private def stepH2 : Prop :=
  ∀ᶠ x : ℕ in Filter.atTop,
    let X : ℝ := x
    let r := ⌊(Real.log X) ^ (1 / 5 : ℝ)⌋₊
    let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
    (∃ H : Finset ℕ, H.card = r ∧ (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2)) ∧
    (1 / 10 : ℝ) * X / Real.log X ≤ (P.card : ℝ) ∧
    (P.card : ℝ) ≤ 4 * X / Real.log X
private def stepH3 : Prop :=
  ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ ≤ d₂ ∧ ∀ᶠ r : ℕ in Filter.atTop,
    ∃ g : ℝ → ℝ,
      Measurable g ∧ (∀ u, 0 ≤ g u ∧ g u ≤ 1) ∧
      AntitoneOn g (Set.Ici 0) ∧
      (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) ∧
      let γ := ∫ u : ℝ, (g u) ^ 2
      let α := ∫ u : ℝ, g u
      (32 * Real.log r)⁻¹ ≤ γ ∧
      (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ ∧
      (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ ∧
      d₁ * Real.log r * γ ≤ α ^ 2 ∧
      α ^ 2 ≤ d₂ * Real.log r * γ
private def stepH4 : Prop :=
  ∀ c c₁ c₂ C d₁ : ℝ, 0 < c → 0 < c₁ → 0 < c₂ → 0 < C → 0 < d₁ →
    ∀ᶠ x : ℕ in Filter.atTop,
      let X : ℝ := x
      let L := Real.log X
      let U := Real.log L
      let y := c * X * L * Real.log U / U
      let r := ⌊L ^ (1 / 5 : ℝ)⌋₊
      let P := (Finset.Ioc (x / 2) x).filter Nat.Prime
      let V := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
      let T := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
      (1 / 10 : ℝ) * X / L ≤ (P.card : ℝ) →
      ∀ (B : ℕ) (M : ℕ → ℝ) (H : Finset ℕ) (g : ℝ → ℝ),
        (B = 1 ∨ B.Prime) → (B : ℝ) ≤ Real.exp (c₁ * √L) →
        (∀ q ∈ Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊, Nat.Coprime q B → ∀ a : (ZMod q)ˣ,
          |(((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
            (P.card : ℝ) / (q.totient : ℝ)| ≤ M q) →
        (∑ q ∈ (Finset.Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊).filter (fun q => Nat.Coprime q B), M q) ≤
          C * X * Real.exp (-c₂ * √L) →
        H.card = r → (∀ h ∈ H, h.Prime ∧ r < h ∧ h ≤ 2 * r ^ 2) →
        Measurable g → (∀ u, 0 ≤ g u ∧ g u ≤ 1) → AntitoneOn g (Set.Ici 0) →
        (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) →
        let γ := ∫ u : ℝ, (g u) ^ 2
        let α := ∫ u : ℝ, g u
        (32 * Real.log r)⁻¹ ≤ γ →
        (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4) * γ →
        (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ →
        d₁ * Real.log r * γ ≤ α ^ 2 →
        ∃ (w : ℕ → ℤ → ℝ) (A : ℝ), X ^ (-(1 / 20 : ℝ)) ≤ A ∧
          (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ X ^ (1 / 4 : ℝ)) ∧
            |(∑ n ∈ T, w p n) - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A)) ∧
          (∀ q ∈ V,
            let M₂ := (B.totient : ℝ) / (B : ℝ) * (P.card : ℝ) * (L / 10) * (α ^ 2 / γ) * A
            |(∑ p ∈ P, ∑ h ∈ H, w p ((q : ℤ) - (h : ℤ) * p)) - M₂| ≤ (1 / U ^ 4) * M₂)
private theorem r4_main : stepH1 → stepH2 → stepH3 → stepH4 → FGKMT_R3.stepH1 := by
  intro h1 h2 h3 h4
  obtain ⟨c₁, c₂, C, hc₁, hc₂, hC, hBV⟩ := h1
  obtain ⟨d₁, d₂, hd₁, hd₁₂, hW⟩ := h3
  refine ⟨d₁ / 2000, d₂, by positivity, by linarith, ?_⟩
  intro c hc
  have hW_x := tendsto_floor_log_rpow.eventually hW
  have hSieve := h4 c c₁ c₂ C d₁ hc hc₁ hc₂ hC hd₁
  filter_upwards [hBV, h2, hW_x, hSieve, asymptotic_helpers c hc] with x hxBV hx2 hxW hxSieve hxAsym
  obtain ⟨hX100, hL1024, hU10, hlogU1, hy_ge_X, hr2, hr_le, hr_ge_half, h2r2_le, hlogr_ge, hlogr_le⟩ := hxAsym
  let X : ℝ := x
  let L : ℝ := Real.log X
  let U : ℝ := Real.log L
  let y : ℝ := c * X * L * Real.log U / U
  let r : ℕ := ⌊L ^ (1 / 5 : ℝ)⌋₊
  let P : Finset ℕ := (Finset.Ioc (x / 2) x).filter Nat.Prime
  let V : Finset ℕ := (Finset.Ioc x ⌊y⌋₊).filter Nat.Prime
  let T : Finset ℤ := Finset.Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)
  have hXpos : 0 < X := by linarith only [hX100]
  have hLpos : 0 < L := by linarith only [hL1024]
  have hUpos : 0 < U := by linarith only [hU10]
  have hypos : 0 < y := by linarith only [hXpos, hy_ge_X]
  obtain ⟨B, hBprime, hBbound, M, hM_pt, hM_sum⟩ := hxBV
  obtain ⟨⟨H, hHcard, hHprop⟩, hP_lo, hP_hi⟩ := hx2
  obtain ⟨g, hg_meas, hg_01, hg_anti, hg_supp, hγ_lo, hμ_hi, hσ_hi, hα_lo, hα_hi⟩ := hxW
  let γ : ℝ := ∫ u : ℝ, (g u) ^ 2
  let α : ℝ := ∫ u : ℝ, g u
  have hlogr_pos : 0 < Real.log (r : ℝ) := by linarith only [hU10, hlogr_ge]
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  have hratio_lo : d₁ * Real.log (r : ℝ) ≤ α ^ 2 / γ :=
    (le_div_iff₀ hγ_pos).mpr hα_lo
  have hratio_hi : α ^ 2 / γ ≤ d₂ * Real.log (r : ℝ) :=
    (div_le_iff₀ hγ_pos).mpr hα_hi
  obtain ⟨w, A, hA_lo, hw_p, hw_q⟩ :=
    hxSieve hP_lo B M H g hBprime hBbound hM_pt hM_sum hHcard hHprop
      hg_meas hg_01 hg_anti hg_supp hγ_lo hμ_hi hσ_hi hα_lo
  obtain ⟨hBpos, hφB_lo, hφB_hi⟩ := totient_div_bounds hBprime
  have hA_pos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hA_lo
  let M₁ : ℝ := 2 * y * A
  let M₂ : ℝ := (B.totient : ℝ) / (B : ℝ) * (P.card : ℝ) * (L / 10) * (α ^ 2 / γ) * A
  let u : ℝ := (B.totient : ℝ) / (B : ℝ) * ((P.card : ℝ) * L / (10 * X)) * (α ^ 2 / γ)
  let μ : ℕ → ℤ → ℝ := fun p n => w p n / (∑ m ∈ T, w p m)
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  have hM₂_nn : 0 ≤ M₂ := by
    dsimp only [M₂]
    have h1 : 0 ≤ (B.totient : ℝ) / (B : ℝ) := by linarith only [hφB_lo]
    have h2 : 0 ≤ α ^ 2 / γ := div_nonneg (sq_nonneg α) hγ_pos.le
    positivity
  have hε_nn : (0 : ℝ) ≤ 1 / U ^ 4 := by positivity
  have hε_le : (1 / U ^ 4 : ℝ) ≤ 1 / 4 := by
    have hU4 : (10 : ℝ) ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ (by norm_num) hU10 4
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith only [hU4]
  have h4ε_le : 4 * (1 / U ^ 4 : ℝ) ≤ 1 / U ^ 3 := by
    have hU3pos : 0 < U ^ 3 := pow_pos hUpos 3
    have hU4 : 4 * U ^ 3 ≤ U ^ 4 := by
      have : U ^ 4 = U * U ^ 3 := by ring
      nlinarith only [hU10, hU3pos, this]
    rw [show 4 * (1 / U ^ 4 : ℝ) = 4 / U ^ 4 by ring,
      div_le_div_iff₀ (by positivity) hU3pos]
    linarith only [hU4]
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hHcard_le : (H.card : ℝ) ≤ L ^ (1 / 5 : ℝ) := by
    rw [hHcard]; exact hr_le
  have hHmax : ∀ h ∈ H, (h : ℝ) ≤ √L := fun h hh => by
    have hle : (h : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by exact_mod_cast (hHprop h hh).2.2
    exact hle.trans h2r2_le
  have hPL_lo : (1 / 100 : ℝ) ≤ (P.card : ℝ) * L / (10 * X) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (1 / 10 : ℝ) * X ≤ (P.card : ℝ) * L := (div_le_iff₀ hLpos).mp hP_lo
    linarith only [h1]
  have hPL_hi : (P.card : ℝ) * L / (10 * X) ≤ 2 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (P.card : ℝ) * L ≤ 4 * X := (le_div_iff₀ hLpos).mp hP_hi
    linarith only [h1]
  have hu_lo : d₁ / 2000 * U ≤ u := by
    have h1 : (1 / 2 : ℝ) * (1 / 100 : ℝ) ≤
        (B.totient : ℝ) / (B : ℝ) * ((P.card : ℝ) * L / (10 * X)) :=
      mul_le_mul hφB_lo hPL_lo (by norm_num) (by linarith only [hφB_lo])
    have h2 : d₁ * ((1 / 10 : ℝ) * U) ≤ α ^ 2 / γ :=
      (mul_le_mul_of_nonneg_left hlogr_ge hd₁.le).trans hratio_lo
    have h3 : (1 / 2 : ℝ) * (1 / 100 : ℝ) * (d₁ * ((1 / 10 : ℝ) * U)) ≤ u :=
      mul_le_mul h1 h2 (by positivity) (by linarith only [h1])
    linarith only [h3]
  have hu_hi : u ≤ d₂ * U := by
    have h1 : (B.totient : ℝ) / (B : ℝ) * ((P.card : ℝ) * L / (10 * X)) ≤ 1 * (2 / 5 : ℝ) :=
      mul_le_mul hφB_hi hPL_hi (by positivity) (by norm_num)
    have h2 : α ^ 2 / γ ≤ d₂ * U :=
      hratio_hi.trans (mul_le_mul_of_nonneg_left hlogr_le (by linarith only [hd₁, hd₁₂]))
    have h3 : u ≤ (1 * (2 / 5 : ℝ)) * (d₂ * U) :=
      mul_le_mul h1 h2 (div_nonneg (sq_nonneg α) hγ_pos.le) (by norm_num)
    have h4 : 0 ≤ d₂ * U := mul_nonneg (by linarith only [hd₁, hd₁₂]) hUpos.le
    linarith only [h3, h4]
  have hS1_bounds : ∀ p ∈ P,
      (1 - 1 / U ^ 4) * M₁ ≤ (∑ m ∈ T, w p m) ∧ (∑ m ∈ T, w p m) ≤ (1 + 1 / U ^ 4) * M₁ := by
    intro p hp
    have habs := (hw_p p hp).2.2.2
    rw [abs_le] at habs
    constructor <;> linarith only [habs.1, habs.2]
  have hS1_pos : ∀ p ∈ P, 0 < ∑ m ∈ T, w p m := by
    intro p hp
    have hlo := (hS1_bounds p hp).1
    have h1 : (1 / 2 : ℝ) * M₁ ≤ (1 - 1 / U ^ 4) * M₁ :=
      mul_le_mul_of_nonneg_right (by linarith only [hε_le]) hM₁_pos.le
    linarith only [hlo, h1, hM₁_pos]
  have hμ_props : ∀ p ∈ P, (∀ n : ℤ, 0 ≤ μ p n) ∧ (∀ n : ℤ, n ∉ T → μ p n = 0) ∧
      (∑ n ∈ T, μ p n) = 1 ∧ (∀ n : ℤ, μ p n ≤ X ^ (-2 / 3 : ℝ)) := by
    intro p hp
    obtain ⟨hw_nn, hw_supp, hw_max, _⟩ := hw_p p hp
    have hSp := hS1_pos p hp
    refine ⟨fun n => div_nonneg (hw_nn n) hSp.le,
      fun n hn => by dsimp only [μ]; rw [hw_supp n hn, zero_div], ?_, ?_⟩
    · dsimp only [μ]
      rw [← Finset.sum_div, div_self hSp.ne']
    · intro n
      dsimp only [μ]
      have hS_ge : X * X ^ (-(1 / 20 : ℝ)) ≤ ∑ m ∈ T, w p m := by
        have h1 : y * A ≤ ∑ m ∈ T, w p m := by
          have hlo := (hS1_bounds p hp).1
          have h2 : (1 / 2 : ℝ) * M₁ = y * A := by dsimp only [M₁]; ring
          have h3 : (1 / 2 : ℝ) * M₁ ≤ (1 - 1 / U ^ 4) * M₁ :=
            mul_le_mul_of_nonneg_right (by linarith only [hε_le]) hM₁_pos.le
          linarith only [hlo, h2, h3]
        have h2 : X * X ^ (-(1 / 20 : ℝ)) ≤ y * A :=
          mul_le_mul hy_ge_X hA_lo (by positivity) hypos.le
        exact h2.trans h1
      have hstep : w p n / (∑ m ∈ T, w p m) ≤ X ^ (1 / 4 : ℝ) / (X * X ^ (-(1 / 20 : ℝ))) :=
        div_le_div₀ (by positivity) (hw_max n) (by positivity) hS_ge
      exact hstep.trans (rpow_pointwise_bound (by linarith only [hX100]))
  have hM2_div_M1 : M₂ / M₁ = u * X / (2 * y) :=
    m2_div_m1_eq hXpos.ne' hypos.ne' hA_pos.ne'
  have hq_avg : ∀ q ∈ V,
      |(∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p)) - u * X / (2 * y)| ≤
        (1 / U ^ 3) * (u * X / (2 * y)) := by
    intro q hq
    set S₂ : ℝ := ∑ p ∈ P, ∑ h ∈ H, w p ((q : ℤ) - (h : ℤ) * p)
    have hS₂_abs : |S₂ - M₂| ≤ (1 / U ^ 4) * M₂ := hw_q q hq
    rw [abs_le] at hS₂_abs
    have hS₂_lo : (1 - 1 / U ^ 4) * M₂ ≤ S₂ := by linarith only [hS₂_abs.1]
    have hS₂_hi : S₂ ≤ (1 + 1 / U ^ 4) * M₂ := by linarith only [hS₂_abs.2]
    have hs_lo : S₂ / ((1 + 1 / U ^ 4) * M₁) ≤ ∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p) := by
      dsimp only [S₂, μ]
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro h _
      exact div_le_div_of_nonneg_left ((hw_p p hp).1 _) (hS1_pos p hp) (hS1_bounds p hp).2
    have hs_hi : ∑ p ∈ P, ∑ h ∈ H, μ p ((q : ℤ) - (h : ℤ) * p) ≤ S₂ / ((1 - 1 / U ^ 4) * M₁) := by
      dsimp only [S₂, μ]
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro h _
      have hden_pos : 0 < (1 - 1 / U ^ 4) * M₁ := mul_pos (by linarith only [hε_le]) hM₁_pos
      exact div_le_div_of_nonneg_left ((hw_p p hp).1 _) hden_pos (hS1_bounds p hp).1
    have hrat := ratio_error_bound hε_nn hε_le hM₁_pos hM₂_nn hS₂_lo hS₂_hi hs_lo hs_hi
    rw [hM2_div_M1] at hrat
    have huX_nn : 0 ≤ u * X / (2 * y) := by
      rw [← hM2_div_M1]; exact div_nonneg hM₂_nn hM₁_pos.le
    exact hrat.trans (mul_le_mul_of_nonneg_right h4ε_le huX_nn)
  exact ⟨H, μ, u, hHne, hHcard_le, hHmax, hu_lo, hu_hi, hμ_props, hq_avg⟩
end FGKMT_R4

end Comp_R1_H1_R1_H2_R1_H1_R1

section Comp_R1_H1_R1_H2_R1_H1_R1_H2
open Finset Real Filter
namespace P36H2
theorem centralBinom_le (n : ℕ) (n_large : 2 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
  let f : ℕ → ℕ := fun x => x ^ (Nat.centralBinom n).factorization x
  have h1 : (∏ p ∈ Finset.range (2 * n / 3 + 1), f p) *
      (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p) *
      (∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p) = Nat.centralBinom n := by
    rw [Finset.range_eq_Ico, Finset.prod_Ico_consecutive _ (by omega) (by omega),
      Finset.prod_Ico_consecutive _ (by omega) (by omega), ← Finset.range_eq_Ico]
    exact Nat.prod_pow_factorization_centralBinom n
  have h2 : ∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rw [Finset.mem_Ico] at hp
    by_cases hpp : p.Prime
    · show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large (by omega)
        (by omega), pow_zero]
    · show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_eq_zero_of_not_prime _ hpp, pow_zero]
  have h3 : ∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p ≤
      ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
    have hset : Finset.Ico (n + 1) (2 * n + 1) = Finset.Ioc n (2 * n) := by
      ext p
      simp only [Finset.mem_Ico, Finset.mem_Ioc]
      omega
    rw [hset, ← Finset.prod_filter_mul_prod_filter_not (Finset.Ioc n (2 * n)) Nat.Prime]
    have hnp : ∏ p ∈ (Finset.Ioc n (2 * n)).filter (fun p => ¬ p.Prime), f p = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp only [Finset.mem_filter] at hp
      show p ^ (Nat.centralBinom n).factorization p = 1
      rw [Nat.factorization_eq_zero_of_not_prime _ hp.2, pow_zero]
    rw [hnp, mul_one]
    apply Finset.prod_le_prod'
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    show p ^ (Nat.centralBinom n).factorization p ≤ p
    have hle : (Nat.centralBinom n).factorization p ≤ 1 := by
      unfold Nat.centralBinom
      apply Nat.factorization_choose_le_one
      have : n + 1 ≤ p := hp.1.1
      nlinarith
    calc p ^ (Nat.centralBinom n).factorization p ≤ p ^ 1 :=
          Nat.pow_le_pow_right hp.2.pos hle
      _ = p := pow_one p
  have h0 : ∏ p ∈ Finset.range (2 * n / 3 + 1), f p ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    have n_pos : 0 < n := by omega
    have n2_pos : 1 ≤ 2 * n := by omega
    let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  calc Nat.centralBinom n = (∏ p ∈ Finset.range (2 * n / 3 + 1), f p) *
      (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p) *
      (∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p) := h1.symm
    _ ≤ ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)) * 1 *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by
      rw [h2]
      exact Nat.mul_le_mul (Nat.mul_le_mul h0 le_rfl) h3
    _ = (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p := by ring
theorem card_primes_Ioc_ge (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) / 3 * Real.log 4 - Real.log n - √(2 * n) * Real.log (2 * n) ≤
      (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log (2 * n) := by
  set B := (Finset.Ioc n (2 * n)).filter Nat.Prime with hB
  set Q : ℕ := ∏ p ∈ B, p with hQ
  have hQpos : 0 < Q := Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
  have key : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * Q) :=
    lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom n hn)
      (Nat.mul_le_mul_left n (centralBinom_le n (by omega)))
  have keyR : (4 : ℝ) ^ n < (n : ℝ) * (((2 * n : ℕ) : ℝ) ^ Nat.sqrt (2 * n) *
      (4 : ℝ) ^ (2 * n / 3) * (Q : ℝ)) := by
    exact_mod_cast key
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2n0 : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hlog := Real.log_lt_log (by positivity) keyR
  rw [Real.log_pow, Real.log_mul hn0.ne' (by positivity), Real.log_mul (by positivity) hQ0.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have hlogQ : Real.log (Q : ℝ) ≤ (B.card : ℝ) * Real.log (2 * n) := by
    rw [hQ, Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (Finset.mem_filter.1 hp).2.pos
      positivity)]
    have : ∀ p ∈ B, Real.log (p : ℝ) ≤ Real.log (2 * n) := by
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      have hp1 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
      have hp2 : (p : ℝ) ≤ 2 * n := by
        have := (Finset.mem_Ioc.1 hp'.1).2
        exact_mod_cast this
      exact Real.log_le_log hp1 hp2
    calc ∑ p ∈ B, Real.log (p : ℝ) ≤ ∑ _p ∈ B, Real.log (2 * n) := Finset.sum_le_sum this
      _ = (B.card : ℝ) * Real.log (2 * n) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsqrt : (Nat.sqrt (2 * n) : ℝ) ≤ √(2 * n) := by
    have := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
    push_cast at this
    exact this
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * n / 3 := by
    have := Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3)
    push_cast at this
    exact this
  have hl2n : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have e2n : (((2 * n : ℕ) : ℝ)) = 2 * (n : ℝ) := by push_cast; ring
  rw [e2n] at hlog
  have t1 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * n) ≤ √(2 * n) * Real.log (2 * n) :=
    mul_le_mul_of_nonneg_right hsqrt hl2n
  have t2 : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ 2 * n / 3 * Real.log 4 :=
    mul_le_mul_of_nonneg_right hdiv hl4
  nlinarith
lemma log_le_four_rpow (y : ℝ) (hy : 0 < y) : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have hv : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy _
  have h4 : (y ^ (1 / 4 : ℝ)) ^ 4 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  have := Real.log_le_sub_one_of_pos hv
  have e : Real.log y = 4 * Real.log (y ^ (1 / 4 : ℝ)) := by
    conv_lhs => rw [← h4]
    rw [Real.log_pow]
    norm_num
  rw [e]
  linarith
lemma lower_real {v n x : ℝ} (hv : 32 ≤ v) (hx : x = v ^ 4) (hn1 : (x - 1) / 2 ≤ n)
    (_hn2 : 2 * n ≤ x) (hl4 : 1.386 ≤ Real.log 4) (hlogx : Real.log x ≤ 4 * v)
    (hlogn : Real.log n ≤ Real.log x) (hlog2n : Real.log (2 * n) ≤ Real.log x)
    (hsq : √(2 * n) ≤ v ^ 2) (hl2n : 0 ≤ Real.log (2 * n)) :
    x / 10 ≤ n / 3 * Real.log 4 - Real.log n - √(2 * n) * Real.log (2 * n) := by
  have hv0 : 0 < v := by linarith
  have a1 : √(2 * n) * Real.log (2 * n) ≤ 4 * v ^ 3 := by
    have hs0 : 0 ≤ √(2 * n) := Real.sqrt_nonneg _
    calc √(2 * n) * Real.log (2 * n) ≤ v ^ 2 * Real.log (2 * n) :=
          mul_le_mul_of_nonneg_right hsq hl2n
      _ ≤ v ^ 2 * (4 * v) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 4 * v ^ 3 := by ring
  have hx1 : 1 ≤ x := by
    rw [hx]
    have : (1 : ℝ) ≤ v := by linarith
    exact one_le_pow₀ this
  have hn0 : 0 ≤ n := by linarith
  have a2 : n / 3 * 1.386 ≤ n / 3 * Real.log 4 := by
    apply mul_le_mul_of_nonneg_left hl4
    linarith
  have a3 : (0.131 : ℝ) * v ^ 4 ≥ 4 * v ^ 3 + 4 * v + 1 := by
    have h1 : 4 * v ^ 3 + 4 * v + 1 ≤ 4.1 * v ^ 3 := by nlinarith
    have h2 : 4.1 * v ^ 3 ≤ 0.131 * v ^ 4 := by
      have : 0.131 * v ^ 4 - 4.1 * v ^ 3 = v ^ 3 * (0.131 * v - 4.1) := by ring
      have : 0 ≤ v ^ 3 * (0.131 * v - 4.1) := by
        apply mul_nonneg (by positivity)
        linarith
      linarith
    linarith
  linarith
lemma upper_real {v x c L : ℝ} (hv : 32 ≤ v) (hx : x = v ^ 4) (hL : 0 < L)
    (hlogx : L ≤ 4 * v) (hl4 : Real.log 4 < 1.3863)
    (hc : c ≤ Real.log 4 * x / (L / 2) + v ^ 2) :
    c ≤ 4 * x / L := by
  have hv0 : 0 < v := by linarith
  have e1 : Real.log 4 * x / (L / 2) = 2 * Real.log 4 * x / L := by
    field_simp
  rw [e1] at hc
  have key : v ^ 2 ≤ (4 - 2 * Real.log 4) * x / L := by
    rw [le_div_iff₀ hL, hx]
    have h1 : v ^ 2 * L ≤ v ^ 2 * (4 * v) := mul_le_mul_of_nonneg_left hlogx (by positivity)
    have h2 : v ^ 2 * (4 * v) ≤ (4 - 2 * Real.log 4) * v ^ 4 := by
      have : 1.2274 ≤ 4 - 2 * Real.log 4 := by linarith
      have h3 : v ^ 2 * (4 * v) ≤ 1.2274 * v ^ 4 := by
        have : 1.2274 * v ^ 4 - v ^ 2 * (4 * v) = v ^ 3 * (1.2274 * v - 4) := by ring
        have : 0 ≤ v ^ 3 * (1.2274 * v - 4) := by
          apply mul_nonneg (by positivity)
          linarith
        linarith
      have h4 : 1.2274 * v ^ 4 ≤ (4 - 2 * Real.log 4) * v ^ 4 :=
        mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    linarith
  have e2 : 4 * x / L = 2 * Real.log 4 * x / L + (4 - 2 * Real.log 4) * x / L := by
    field_simp
    ring
  rw [e2]
  linarith
lemma tuple_real {u r c : ℝ} (hu : 30 ≤ u) (hr : r = u ^ 2) (hl4 : 1.386 ≤ Real.log 4)
    (hlogr : Real.log r ≤ 2 * u) (hlog2 : Real.log (2 * r ^ 2) ≤ 4 * u + 1)
    (hlog2' : 0 < Real.log (2 * r ^ 2))
    (hsq : √(2 * r ^ 2) ≤ 1.415 * r)
    (hc : r ^ 2 / 3 * Real.log 4 - Real.log (r ^ 2) - √(2 * r ^ 2) * Real.log (2 * r ^ 2) ≤
      c * Real.log (2 * r ^ 2)) :
    r ≤ c := by
  have hu0 : 0 < u := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hlogr2 : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  rw [hlogr2] at hc
  by_contra hcr
  push Not at hcr
  have h1 : c * Real.log (2 * r ^ 2) < r * Real.log (2 * r ^ 2) :=
    mul_lt_mul_of_pos_right hcr hlog2'
  have h2 : √(2 * r ^ 2) * Real.log (2 * r ^ 2) ≤ 1.415 * r * (4 * u + 1) := by
    have : 0 ≤ √(2 * r ^ 2) := Real.sqrt_nonneg _
    calc √(2 * r ^ 2) * Real.log (2 * r ^ 2) ≤ (1.415 * r) * Real.log (2 * r ^ 2) :=
          mul_le_mul_of_nonneg_right hsq hlog2'.le
      _ ≤ 1.415 * r * (4 * u + 1) := mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have h3 : r * Real.log (2 * r ^ 2) ≤ r * (4 * u + 1) := mul_le_mul_of_nonneg_left hlog2 hr0.le
  have h4 : r ^ 2 / 3 * 1.386 ≤ r ^ 2 / 3 * Real.log 4 :=
    mul_le_mul_of_nonneg_left hl4 (by positivity)
  rw [hr] at h2 h3 h4 hlogr
  have h5 : (2.415 : ℝ) * u ^ 2 * (4 * u + 1) + 4 * u < u ^ 4 * 0.462 := by
    have : (2.415 : ℝ) * u ^ 2 * (4 * u + 1) + 4 * u ≤ 10 * u ^ 3 := by nlinarith
    have : 10 * u ^ 3 < u ^ 4 * 0.462 := by
      have e : u ^ 4 * 0.462 - 10 * u ^ 3 = u ^ 3 * (0.462 * u - 10) := by ring
      have : 0 < u ^ 3 * (0.462 * u - 10) := by
        apply mul_pos (by positivity)
        linarith
      linarith
    linarith
  rw [hr] at h1 hc
  nlinarith
lemma log4_gt : (1.386 : ℝ) ≤ Real.log 4 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  rw [h]
  linarith
lemma log4_lt : Real.log 4 < (1.3863 : ℝ) := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_lt_d9
  rw [h]
  linarith
private theorem sol_r4h2_inner : FGKMT_R4.stepH2 := by
  have hr_tend : Tendsto (fun x : ℕ => ⌊(Real.log (x : ℝ)) ^ (1 / 5 : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [hr_tend.eventually_ge_atTop 900, Filter.eventually_ge_atTop (32 ^ 4 : ℕ)]
    with x hr hx
  intro X r P
  have hrr : 900 ≤ r := hr
  have hxR : ((32 : ℝ) ^ 4) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hX : X = (x : ℝ) := rfl
  set v : ℝ := (x : ℝ) ^ (1 / 4 : ℝ) with hv_def
  have hv4 : (x : ℝ) = v ^ 4 := by
    rw [hv_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hv0 : 0 < v := Real.rpow_pos_of_pos hx0 _
  have hv32 : 32 ≤ v := by
    by_contra h
    push Not at h
    have : v ^ 4 < 32 ^ 4 := by gcongr
    linarith
  have hsqx : √(x : ℝ) = v ^ 2 := by
    rw [hv4, show v ^ 4 = (v ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlogx4 : Real.log (x : ℝ) ≤ 4 * v := log_le_four_rpow _ hx0
  have hlogx0 : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  ·
    have hm4 : 4 ≤ r ^ 2 := by nlinarith
    have hc := card_primes_Ioc_ge (r ^ 2) hm4
    set B := (Finset.Ioc (r ^ 2) (2 * r ^ 2)).filter Nat.Prime with hB
    have hrR : (900 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrr
    have hr0 : (0 : ℝ) < r := by linarith
    set u : ℝ := √(r : ℝ) with hu_def
    have hur : (r : ℝ) = u ^ 2 := by rw [hu_def, Real.sq_sqrt hr0.le]
    have hu30 : 30 ≤ u := by
      rw [hu_def]
      rw [Real.le_sqrt (by norm_num) hr0.le]
      linarith
    have hlogr : Real.log (r : ℝ) ≤ 2 * u := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
      have h2 : Real.log (r : ℝ) = 2 * Real.log u := by
        rw [hur, Real.log_pow]
        norm_num
      linarith
    have hlog2 : Real.log (2 * (r : ℝ) ^ 2) ≤ 4 * u + 1 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have hlog2' : 0 < Real.log (2 * (r : ℝ) ^ 2) := Real.log_pos (by nlinarith)
    have hsq : √(2 * (r : ℝ) ^ 2) ≤ 1.415 * r := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith
    have hc' : (r : ℝ) ^ 2 / 3 * Real.log 4 - Real.log ((r : ℝ) ^ 2) -
        √(2 * (r : ℝ) ^ 2) * Real.log (2 * (r : ℝ) ^ 2) ≤ (B.card : ℝ) * Real.log (2 * (r : ℝ) ^ 2) := by
      have := hc
      push_cast at this
      exact this
    have hcard : (r : ℝ) ≤ (B.card : ℝ) :=
      tuple_real hu30 hur log4_gt hlogr hlog2 hlog2' hsq hc'
    have hcardN : r ≤ B.card := by exact_mod_cast hcard
    obtain ⟨H, hHB, hHc⟩ := Finset.exists_subset_card_eq hcardN
    refine ⟨H, hHc, fun h hh => ?_⟩
    have hb := Finset.mem_filter.1 (hHB hh)
    have hb2 := Finset.mem_Ioc.1 hb.1
    refine ⟨hb.2, ?_, hb2.2⟩
    have : r < r ^ 2 := by nlinarith
    omega
  ·
    set n := x / 2 with hn_def
    have hn4 : 4 ≤ n := by omega
    have hc := card_primes_Ioc_ge n hn4
    have hsub : (Finset.Ioc n (2 * n)).filter Nat.Prime ⊆ P := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      show p ∈ (Finset.Ioc (x / 2) x).filter Nat.Prime
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    have hcardle : (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : ((x : ℝ) - 1) / 2 ≤ n := by
      have : x ≤ 2 * n + 1 := by omega
      have : (x : ℝ) ≤ 2 * n + 1 := by exact_mod_cast this
      linarith
    have hn2 : 2 * (n : ℝ) ≤ x := by
      have : 2 * n ≤ x := by omega
      exact_mod_cast this
    have hlogn : Real.log n ≤ Real.log x := Real.log_le_log hn0 (by linarith)
    have hlog2n : Real.log (2 * n) ≤ Real.log x := Real.log_le_log (by positivity) hn2
    have hl2n : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith)
    have hsq : √(2 * (n : ℝ)) ≤ v ^ 2 := by
      rw [← hsqx]
      exact Real.sqrt_le_sqrt hn2
    have hlow := lower_real hv32 hv4 hn1 hn2 log4_gt hlogx4 hlogn hlog2n hsq hl2n
    have hcard_log : (x : ℝ) / 10 ≤
        (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) * Real.log x := by
      have hc0 : (0 : ℝ) ≤ (((Finset.Ioc n (2 * n)).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hlog2n hc0
      linarith
    rw [hX, mul_div_assoc, show (1 / 10 : ℝ) * ((x : ℝ) / Real.log x) = (x : ℝ) / 10 / Real.log x by ring,
      div_le_iff₀ hlogx0]
    have := mul_le_mul_of_nonneg_right hcardle hlogx0.le
    linarith
  ·
    have hsub : P ⊆ Nat.primesLE x := by
      intro p hp
      have hp' : p ∈ (Finset.Ioc (x / 2) x).filter Nat.Prime := hp
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp'
      exact Nat.mem_primesLE.mpr ⟨hp'.1.2, hp'.2⟩
    have hcard : (P.card : ℝ) ≤ (Nat.primeCounting x : ℝ) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card hsub
    have hpi := Chebyshev.pi_le_log4_mul_div (x := (x : ℝ)) (by linarith)
    rw [Nat.floor_natCast, Real.log_sqrt hx0.le, hsqx] at hpi
    rw [hX]
    exact upper_real hv32 hv4 hlogx0 hlogx4 log4_lt (hcard.trans hpi)
end P36H2
private theorem sol_r4h2 : FGKMT_R4.stepH2 :=
  P36H2.sol_r4h2_inner

end Comp_R1_H1_R1_H2_R1_H1_R1_H2

section Comp_R1_H1_R1_H2_R1_H1_R1_H3
open MeasureTheory Set Real Filter
namespace P36H3
lemma pos_of_mem {A T u : ℝ} (hA : 0 < A) (hT : 0 ≤ T) (hu : u ∈ Set.uIcc 0 T) :
    0 < 1 + A * u := by
  rw [Set.uIcc_of_le hT] at hu
  have := hu.1
  positivity
lemma hasDerivAt_lin (A u : ℝ) : HasDerivAt (fun u => 1 + A * u) A u := by
  simpa using ((hasDerivAt_id u).const_mul A).const_add 1
lemma cont_inv {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ContinuousOn (fun u => (1 + A * u)⁻¹) (Set.uIcc 0 T) :=
  ContinuousOn.inv₀ (by fun_prop) (fun u hu => (pos_of_mem hA hT hu).ne')
lemma int0 {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, (1 + A * u)⁻¹ = A⁻¹ * Real.log (1 + A * T) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => A⁻¹ * Real.log (1 + A * u)) ((1 + A * u)⁻¹) u := by
    intro u hu
    have h2 := ((hasDerivAt_lin A u).log (pos_of_mem hA hT hu).ne').const_mul A⁻¹
    have hA0 : A ≠ 0 := hA.ne'
    have hp := (pos_of_mem hA hT hu).ne'
    refine h2.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((cont_inv hA hT).intervalIntegrable)]
  simp only [mul_zero, add_zero, Real.log_one]
  try ring
lemma int1 {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, ((1 + A * u)⁻¹) ^ 2 = A⁻¹ * (1 - (1 + A * T)⁻¹) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => -A⁻¹ * (1 + A * u)⁻¹) (((1 + A * u)⁻¹) ^ 2) u := by
    intro u hu
    have hp := (pos_of_mem hA hT hu).ne'
    have h2 := ((hasDerivAt_lin A u).inv hp).const_mul (-A⁻¹)
    have hA0 : A ≠ 0 := hA.ne'
    refine h2.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((cont_inv hA hT).pow 2).intervalIntegrable)]
  simp only [mul_zero, add_zero, inv_one, mul_one]
  try ring
lemma int2 {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, u * ((1 + A * u)⁻¹) ^ 2 =
      A⁻¹ ^ 2 * (Real.log (1 + A * T) + (1 + A * T)⁻¹ - 1) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => A⁻¹ ^ 2 * (Real.log (1 + A * u) + (1 + A * u)⁻¹))
        (u * ((1 + A * u)⁻¹) ^ 2) u := by
    intro u hu
    have hp := (pos_of_mem hA hT hu).ne'
    have h2 := (((hasDerivAt_lin A u).log hp).add ((hasDerivAt_lin A u).inv hp)).const_mul
      (A⁻¹ ^ 2)
    have hA0 : A ≠ 0 := hA.ne'
    refine h2.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_id.mul ((cont_inv hA hT).pow 2)).intervalIntegrable)]
  simp only [mul_zero, add_zero, inv_one, Real.log_one]
  try ring
lemma int3 {A T : ℝ} (hA : 0 < A) (hT : 0 ≤ T) :
    ∫ u in (0:ℝ)..T, u ^ 2 * ((1 + A * u)⁻¹) ^ 2 =
      A⁻¹ ^ 3 * ((1 + A * T) - 2 * Real.log (1 + A * T) - (1 + A * T)⁻¹) := by
  have hderiv : ∀ u ∈ Set.uIcc 0 T,
      HasDerivAt (fun u => A⁻¹ ^ 3 * ((1 + A * u) - 2 * Real.log (1 + A * u) - (1 + A * u)⁻¹))
        (u ^ 2 * ((1 + A * u)⁻¹) ^ 2) u := by
    intro u hu
    have hp := (pos_of_mem hA hT hu).ne'
    have h2 := (((hasDerivAt_lin A u).sub (((hasDerivAt_lin A u).log hp).const_mul 2)).sub
      ((hasDerivAt_lin A u).inv hp)).const_mul (A⁻¹ ^ 3)
    have hA0 : A ≠ 0 := hA.ne'
    refine h2.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuousOn_id.pow 2).mul ((cont_inv hA hT).pow 2)).intervalIntegrable)]
  simp only [mul_zero, add_zero, inv_one, Real.log_one]
  try ring
lemma integral_indicator_Ico (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ u, Set.indicator (Set.Ico 0 T) f u = ∫ u in (0:ℝ)..T, f u := by
  rw [integral_indicator measurableSet_Ico, intervalIntegral.integral_of_le hT,
    integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
lemma final_ineqs {a w l L s A V : ℝ} (ha : 0 < a) (haL : a * L = 1 / 8) (haA : a * A = 1)
    (hw0 : 0 < w) (hw2 : w ≤ 1 / 2) (hlL : l ≤ L) (hlL4 : L / 4 ≤ l)
    (hVle : V ≤ 2 * (A * s)) (ha32 : a ≤ 1 / 32) (hs6 : 6 ≤ s) :
    (32 * L)⁻¹ ≤ a * (1 - w) ∧
    a ^ 2 * (l + w - 1) ≤ 1 / 4 * (a * (1 - w)) ∧
    a ^ 3 * (V - 2 * l - w) ≤ s ^ 2 * (a * (1 - w)) ∧
    1 / 128 * L * (a * (1 - w)) ≤ (a * l) ^ 2 ∧
    (a * l) ^ 2 ≤ 1 / 4 * L * (a * (1 - w)) := by
  have hL : L = 1 / (8 * a) := by field_simp; linarith
  have hLpos : 0 < L := by rw [hL]; positivity
  have hl0 : 0 ≤ l := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h32 : (32 * L)⁻¹ = a / 4 := by rw [hL]; field_simp; ring
    rw [h32]
    nlinarith
  · have h1 : a ^ 2 * l ≤ a ^ 2 * L := mul_le_mul_of_nonneg_left hlL (sq_nonneg a)
    have h2 : a ^ 2 * L = a / 8 := by
      have : a ^ 2 * L = a * (a * L) := by ring
      rw [this, haL]; ring
    have h3 : a ^ 2 * (w - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (by linarith)
    have h4 : a / 8 ≤ 1 / 4 * (a * (1 - w)) := by nlinarith
    have h5 : a ^ 2 * (l + w - 1) = a ^ 2 * l + a ^ 2 * (w - 1) := by ring
    linarith
  · have h1 : a ^ 3 * (V - 2 * l - w) ≤ a ^ 3 * V := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : a ^ 3 * V ≤ a ^ 3 * (2 * (A * s)) := mul_le_mul_of_nonneg_left hVle (by positivity)
    have h3 : a ^ 3 * (2 * (A * s)) = 2 * a ^ 2 * s := by
      have : a ^ 3 * (2 * (A * s)) = 2 * a ^ 2 * s * (a * A) := by ring
      rw [this, haA]; ring
    have hb : s ^ 2 * (a / 2) ≤ s ^ 2 * (a * (1 - w)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have hc : 2 * a ^ 2 * s ≤ s ^ 2 * (a / 2) := by
      have e : s ^ 2 * (a / 2) - 2 * a ^ 2 * s = a * s * (s / 2 - 2 * a) := by ring
      have hpos : 0 ≤ a * s * (s / 2 - 2 * a) := by
        apply mul_nonneg (by positivity)
        linarith
      linarith
    linarith
  · have h1 : 1 / 128 * L * (a * (1 - w)) = 1 / 1024 * (1 - w) := by
      have : 1 / 128 * L * (a * (1 - w)) = 1 / 128 * (a * L) * (1 - w) := by ring
      rw [this, haL]; ring
    have h2 : (a * (L / 4)) ^ 2 ≤ (a * l) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left hlL4 ha.le
    have h3 : (a * (L / 4)) ^ 2 = 1 / 1024 := by
      have : (a * (L / 4)) ^ 2 = (a * L) ^ 2 / 16 := by ring
      rw [this, haL]; norm_num
    rw [h1]
    nlinarith
  · have h1 : 1 / 4 * L * (a * (1 - w)) = 1 / 32 * (1 - w) := by
      have : 1 / 4 * L * (a * (1 - w)) = 1 / 4 * (a * L) * (1 - w) := by ring
      rw [this, haL]; ring
    have h2 : (a * l) ^ 2 ≤ (a * L) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_left hlL ha.le
    rw [haL] at h2
    rw [h1]
    nlinarith
private theorem sol_r4h3_inner : FGKMT_R4.stepH3 := by
  refine ⟨1 / 128, 1 / 4, by norm_num, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1296] with r hr
  have hr1 : (1296 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  set s : ℝ := (r : ℝ) ^ (1 / 4 : ℝ) with hs_def
  set L : ℝ := Real.log r with hL_def
  set A : ℝ := 8 * L with hA_def
  have hs0 : 0 < s := Real.rpow_pos_of_pos hr0 _
  have hs4 : s ^ 4 = r := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  have hs2 : (r : ℝ) ^ (1 / 2 : ℝ) = s ^ 2 := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    norm_num
  have hs6 : 6 ≤ s := by
    by_contra h
    push Not at h
    have h4 : s ^ 4 < 6 ^ 4 := by gcongr
    rw [hs4] at h4
    norm_num at h4
    linarith
  have hLs : L = 4 * Real.log s := by
    rw [hL_def, ← hs4, Real.log_pow]
    norm_num
  have hlogs_le : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have hlogs_gt : 1 < Real.log s := by
    rw [Real.lt_log_iff_exp_lt hs0]
    have := Real.exp_one_lt_d9
    linarith
  have hL4 : 4 < L := by rw [hLs]; linarith
  have hL_le : L ≤ 4 * s := by rw [hLs]; linarith
  have hA32 : 32 < A := by rw [hA_def]; linarith
  have hApos : 0 < A := by linarith
  set V : ℝ := 1 + A * s with hV_def
  have hAs : 32 * 6 ≤ A * s := by nlinarith
  have hV_ge_s : s ≤ V := by rw [hV_def]; nlinarith
  have hV2 : 2 ≤ V := by rw [hV_def]; linarith
  have hV_le : V ≤ r := by
    rw [← hs4, hV_def, hA_def]
    have h1 : 8 * L * s ≤ 32 * s ^ 2 := by nlinarith
    nlinarith
  have hVpos : 0 < V := by linarith
  have hlogV_le : Real.log V ≤ L := Real.log_le_log hVpos hV_le
  have hlogV_ge : L / 4 ≤ Real.log V := by
    rw [hLs]
    have := Real.log_le_log hs0 hV_ge_s
    linarith
  let g : ℝ → ℝ := Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹)
  have e0 : (fun u => g u) = Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹) := rfl
  have e1 : (fun u => (g u) ^ 2) = Set.indicator (Set.Ico 0 s) (fun u => ((1 + A * u)⁻¹) ^ 2) := by
    funext u
    simp only [g, Set.indicator_apply]
    split_ifs <;> simp
  have e2 : (fun u => u * (g u) ^ 2) =
      Set.indicator (Set.Ico 0 s) (fun u => u * ((1 + A * u)⁻¹) ^ 2) := by
    funext u
    simp only [g, Set.indicator_apply]
    split_ifs <;> simp
  have e3 : (fun u => u ^ 2 * (g u) ^ 2) =
      Set.indicator (Set.Ico 0 s) (fun u => u ^ 2 * ((1 + A * u)⁻¹) ^ 2) := by
    funext u
    simp only [g, Set.indicator_apply]
    split_ifs <;> simp
  have hγ : ∫ u : ℝ, (g u) ^ 2 = A⁻¹ * (1 - V⁻¹) := by
    rw [e1, integral_indicator_Ico _ hs0.le, int1 hApos hs0.le]
  have hα : ∫ u : ℝ, g u = A⁻¹ * Real.log V := by
    rw [e0, integral_indicator_Ico _ hs0.le, int0 hApos hs0.le]
  have hM1 : ∫ u : ℝ, u * (g u) ^ 2 = A⁻¹ ^ 2 * (Real.log V + V⁻¹ - 1) := by
    rw [e2, integral_indicator_Ico _ hs0.le, int2 hApos hs0.le]
  have hM2 : ∫ u : ℝ, u ^ 2 * (g u) ^ 2 = A⁻¹ ^ 3 * (V - 2 * Real.log V - V⁻¹) := by
    rw [e3, integral_indicator_Ico _ hs0.le, int3 hApos hs0.le]
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  ·
    show Measurable (Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹))
    exact Measurable.indicator (Measurable.inv (by fun_prop)) measurableSet_Ico
  · intro u
    simp only [g, Set.indicator_apply, Set.mem_Ico]
    split_ifs with h
    · have h1 : 1 ≤ 1 + A * u := by nlinarith [h.1]
      exact ⟨by positivity, inv_le_one_of_one_le₀ h1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    show Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹) b ≤
      Set.indicator (Set.Ico 0 s) (fun u => (1 + A * u)⁻¹) a
    by_cases hbs : b < s
    · have has : a < s := lt_of_le_of_lt hab hbs
      rw [Set.indicator_of_mem (show b ∈ Set.Ico 0 s from ⟨hb, hbs⟩),
        Set.indicator_of_mem (show a ∈ Set.Ico 0 s from ⟨ha, has⟩)]
      have hpa : 0 < 1 + A * a := by have := mul_nonneg hApos.le ha; linarith
      have hab' : 1 + A * a ≤ 1 + A * b := by have := mul_le_mul_of_nonneg_left hab hApos.le; linarith
      exact inv_anti₀ hpa hab'
    · rw [Set.indicator_of_notMem (show b ∉ Set.Ico 0 s from fun h => hbs h.2)]
      exact Set.indicator_nonneg (fun u hu => by have := mul_nonneg hApos.le hu.1; positivity) a
  · intro u hu
    simp only [g, Set.indicator_apply, Set.mem_Ico]
    split_ifs with h
    · exfalso
      rcases hu with hu | hu <;> linarith [h.1, h.2]
    · rfl
  · dsimp only
    rw [hγ, hα, hM1, hM2, hs2]
    have ha : 0 < A⁻¹ := inv_pos.mpr hApos
    have haL : A⁻¹ * L = 1 / 8 := by rw [hA_def]; field_simp
    have haA : A⁻¹ * A = 1 := inv_mul_cancel₀ hApos.ne'
    have hw0 : 0 < V⁻¹ := inv_pos.mpr hVpos
    have hw2 : V⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hVpos (by norm_num)]
      linarith
    have hVle : V ≤ 2 * (A * s) := by rw [hV_def]; linarith
    have ha32 : A⁻¹ ≤ 1 / 32 := by
      rw [inv_le_comm₀ hApos (by norm_num)]
      linarith
    exact final_ineqs ha haL haA hw0 hw2 hlogV_le hlogV_ge hVle ha32 hs6
end P36H3
private theorem sol_r4h3 : FGKMT_R4.stepH3 :=
  P36H3.sol_r4h3_inner

end Comp_R1_H1_R1_H2_R1_H1_R1_H3

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos687.erdos_687.variants.fgkmt := by
  intro h1 h2 h3 h4
  have hr4 : FGKMT_R3.stepH1 := FGKMT_R4.r4_main h3 sol_r4h2 sol_r4h3 h4
  have hr3 : FGKMT_R2.stepH2 := FGKMT_R3.r3_main hr4 sol_r3h2
  have hr2 : FGKMT_R1.stepH1 := FGKMT_R2.r2_main h1 hr3 h2
  exact FGKMT_R1.r1_main hr2 sol_r1h2 sol_r1h3

end OMA.R_Erdos687_erdos_687_variants_fgkmt_R2
