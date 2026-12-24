import OMAStatements.S_peierls_odd_carbon_rings_critical_temperature
import Mathlib

namespace OMA.R_peierls_odd_carbon_rings_critical_temperature_R1
open OMA.S_peierls_odd_carbon_rings_critical_temperature

/-- The fourth-order term controls the square of the total mass. -/
theorem fourth {L : ℕ} [NeZero L] (t : ZMod L → ℝ) (s : ℝ) :
    (mass t s)^2 ≤ (L : ℝ) * ∑ i, (t i - s)^4 := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i : ZMod L => (t i - s)^2)
  simpa only [mass, Finset.card_univ, ZMod.card, ← pow_mul] using h

/-- For L > C/c the error term cannot absorb a positive fourth moment. -/
theorem rigid {L : ℕ} [NeZero L] (t : ZMod L → ℝ) (s c C : ℝ)
    (hC : 0 < C) (hL : C < L * c)
    (h : (L : ℝ)^2 * (c * ∑ i, (t i - s)^4) ≤ C * (mass t s)^2) :
    t = fun _ => s := by
  have hp : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hq := h.trans (mul_le_mul_of_nonneg_left (fourth t s) hC.le)
  have hz : ∑ i, (t i - s)^4 ≤ 0 := by
    by_contra! hh
    have hlt := mul_lt_mul_of_pos_right hL (mul_pos hp hh)
    linarith only [hlt, hq]
  funext i
  have hi : (t i - s)^4 ≤ ∑ j, (t j - s)^4 :=
    Finset.single_le_sum (f := fun j => (t j - s)^4) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm (hi.trans hz) (by positivity)))

/-- A uniform global minimiser passes the second-order test. -/
theorem necessary {L : ℕ} [NeZero L] {μ θ s : ℝ}
    (h : IsRingMin μ θ (fun _ : ZMod L => s)) : Stable μ θ L s := by
  intro v c hc
  exact ⟨1, one_pos, fun r _ hpos =>
    (h.2 _ hpos).trans (le_add_of_nonneg_right (mul_nonneg hc.le (sq_nonneg r)))⟩

/-- Only the diagonal of the residual matrix is needed to recover the
fourth powers. The correction is controlled by the far part. -/
private theorem diagonal {L : ℕ} [NeZero L] (b h : ZMod L → ℝ) (s y : ℝ)
    (hd : (∑ i, (2 * s * (b i + b (i + 1)) + (h i)^2 + (h (i + 1))^2)^2) ≤ y^2) :
    (∑ i, (h i)^4) ≤ 2 * y^2 + 32 * s^2 * (Real.sqrt (∑ i, (b i)^2))^2 := by
  let d (i : ZMod L) := 2 * s * (b i + b (i + 1)) + (h i)^2 + (h (i + 1))^2
  have point (i : ZMod L) :
      (h i)^4 ≤ 2 * (d i)^2 + 16 * s^2 * ((b i)^2 + (b (i + 1))^2) := by
    have hle := pow_le_pow_left₀ (sq_nonneg (h i))
      (le_add_of_nonneg_right (sq_nonneg (h (i + 1)))) 2
    unfold d
    linarith only [hle, sq_nonneg ((h i)^2 + (h (i + 1))^2 + 4 * s * (b i + b (i + 1))),
      sq_nonneg (s * (b i - b (i + 1)))]
  have shift : (∑ i, (b (i + 1))^2) = ∑ i, (b i)^2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun i => (b i)^2)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, shift] at hh
  rw [Real.sq_sqrt (by positivity)]
  change (∑ i, (d i)^2) ≤ y^2 at hd
  linarith only [hd, hh]

private theorem young (m C u v : ℝ) (hm : 0 < m) :
    C * u * v ≤ m / 2 * v^2 + (C^2 / m) / 2 * u^2 := by
  field_simp
  linarith only [sq_nonneg (C * u - m * v)]

private theorem absorb (l s S m C u x y z Δ : ℝ) (hm : 0 < m)
    (hs : 0 < s) (hS : s ≤ S) (hd : z ≤ 2 * y^2 + 32 * s^2 * x^2)
    (he : m * ((l * x)^2 + (l * y)^2) ≤ l^2 * Δ + C * (u^2 + u * (l * x) + u * (l * y))) :
    l^2 * (m / (2 * (2 + 32 * S^2)) * z) ≤ l^2 * Δ + (C + C^2 / m) * u^2 := by
  have hz : z ≤ (2 + 32 * S^2) * (x^2 + y^2) := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hS 2) (sq_nonneg x)
    linarith only [hd, h, sq_nonneg x, sq_nonneg (S * y)]
  have hcoef : m / (2 * (2 + 32 * S^2)) * z ≤ m / 2 * (x^2 + y^2) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hz hm.le]
  apply (mul_le_mul_of_nonneg_left hcoef (sq_nonneg l)).trans
  linarith only [he, young m C u (l * x) hm, young m C u (l * y) hm]

/-- The uniform state loses local stability exactly once. The possible
gap between global and local thresholds is at most W divided by L squared. -/
def H1 : Prop :=
    ∀ μ : ℝ, 0 < μ → ∃ (δ C : ℝ) (N : ℕ), 0 < δ ∧ 0 < C ∧ 3 ≤ N ∧
    ∀ (L : ℕ) [NeZero L], N ≤ L → Odd L → ∃ θc : ℝ, δ ≤ θc ∧
      (∀ t : ℝ, 0 < t → ∃ s : ℝ, BestRay μ t L s ∧ (Stable μ t L s ↔ θc ≤ t)) ∧
      (∀ θ : ℝ, θc + C/(L:ℝ)^2 ≤ θ → ∃ t : ZMod L → ℝ,
        IsRingMin μ θ t ∧ Uniform t ∧ ∀ u, IsRingMin μ θ u → u = t) ∧
      (∀ θ : ℝ, 0 < θ → θ < θc → ∀ t : ZMod L → ℝ, IsRingMin μ θ t → ¬ Uniform t)

/-- Any admissible configuration matching or beating a stable uniform ring
has bounded mean square deviation and is concentrated near the alternating mode. -/
def H2 : Prop := ∀ μ : ℝ, 0 < μ → ∀ δ : ℝ, 0 < δ → ∃ (K : ℝ) (N : ℕ), 0 < K ∧
  ∀ (L : ℕ) [NeZero L], N ≤ L → Odd L → ∀ θ s : ℝ, δ ≤ θ →
    BestRay μ θ L s → Stable μ θ L s → ∀ t : ZMod L → ℝ, (∀ i, 0 ≤ t i) →
      freeEnergy μ θ t ≤ freeEnergy μ θ (fun _ : ZMod L => s) →
      mass t s ≤ K * L ∧ (L : ℝ)^2 * defect t s ≤ K * mass t s

/-- In the hot region the supporting tangent already gives a quadratic bound. -/
def H3 : Prop := ∀ μ : ℝ, 0 < μ → ∃ (c : ℝ) (N : ℕ), 0 < c ∧
  ∀ (L : ℕ) [NeZero L], N ≤ L → Odd L → ∀ θ s : ℝ, 0 < θ →
    BestRay μ θ L s → Stable μ θ L s → 4 * s ≤ μ * θ →
    ∀ t : ZMod L → ℝ, (∀ i, 0 ≤ t i) →
      c * mass t s ≤ freeEnergy μ θ t - freeEnergy μ θ (fun _ : ZMod L => s)

/-- Taylor comparison outside the hot region. The cosine projection removes
the band of radius π/5 about π. The remaining vector b is the far part.
The nonnegative y bounds the diagonal norm of D(b) + T(h)² from above.
The last inequality is scaled by L² and retains both mixed terms. -/
def H4 : Prop := ∀ μ : ℝ, 0 < μ → ∀ δ : ℝ, 0 < δ → ∀ K W : ℝ, 0 < K → 0 < W →
  ∃ (m C : ℝ) (N : ℕ), 0 < m ∧ 0 < C ∧
  ∀ (L : ℕ) [NeZero L], N ≤ L → Odd L → ∀ θc θ s : ℝ, δ ≤ θc →
    (∀ u : ℝ, 0 < u → ∃ a : ℝ, BestRay μ u L a ∧ (Stable μ u L a ↔ θc ≤ u)) →
    θc ≤ θ → θ < θc + W/(L:ℝ)^2 →
    BestRay μ θ L s → Stable μ θ L s → μ * θ < 4 * s →
    s ≤ 1 + 2 / μ ∧ ∀ t : ZMod L → ℝ, (∀ i, 0 ≤ t i) →
      freeEnergy μ θ t ≤ freeEnergy μ θ (fun _ : ZMod L => s) →
      mass t s ≤ K * L → (L : ℝ)^2 * defect t s ≤ K * mass t s →
      let h := fun i => t i - s
      let b := fun i => h i - (∑ q : ZMod L,
        if 4 * L < 10 * q.val ∧ 10 * q.val < 6 * L then
          ∑ j, Real.cos (2 * Real.pi * q.val * (i - j).val / L) * h j
        else 0) / L
      let x := Real.sqrt (∑ i, (b i)^2)
      let d := fun i => 2 * s * (b i + b (i + 1)) + (h i)^2 + (h (i + 1))^2
      ∃ y : ℝ, 0 ≤ y ∧ (∑ i, (d i)^2) ≤ y^2 ∧
        m * (((L : ℝ) * x)^2 + ((L : ℝ) * y)^2) ≤
          (L : ℝ)^2 * (freeEnergy μ θ t - freeEnergy μ θ (fun _ : ZMod L => s)) +
          C * ((mass t s)^2 + mass t s * (L * x) + mass t s * (L * y))


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_peierls_odd_carbon_rings_critical_temperature.main := by
  intro window control hot compact μ hμ
  obtain ⟨δ,W,N₁,hδ,hW,hN₁,profile⟩ := window μ hμ
  obtain ⟨K,N₂,hK,band⟩ := control μ hμ δ hδ
  obtain ⟨a,N₃,ha,hot⟩ := hot μ hμ
  obtain ⟨m,C,N₄,hm,hC,near⟩ := compact μ hμ δ hδ K W hK hW
  let c := m / (2 * (2 + 32 * (1+2/μ)^2))
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((C+C^2/m)/c)
  refine ⟨N₁+N₂+N₃+N₄+N,by omega,?_⟩
  intro L inst hL ho
  obtain ⟨θc,hc₀,best,above,below⟩ := profile L (by omega) ho
  refine ⟨θc,hδ.trans_le hc₀,?_,below⟩
  intro θ ht
  rcases le_or_gt (θc+W/(L:ℝ)^2) θ with hu|hu
  · exact above θ hu
  have hf := hc₀.trans ht
  obtain ⟨s,hs,stab⟩ := best θ (hδ.trans_le hf)
  have st := stab.mpr ht
  let u : ZMod L → ℝ := fun _ => s
  have hp : ∀ i, 0 ≤ u i := fun _ => hs.1.le
  have pin (t : ZMod L → ℝ) (ht' : ∀ i, 0 ≤ t i)
      (he : freeEnergy μ θ t ≤ freeEnergy μ θ u) : t = u := by
    rcases le_or_gt (4*s) (μ*θ) with hh|hh
    · have hn := (hot L (by omega) ho θ s (hδ.trans_le hf) hs st hh t ht').trans (sub_nonpos.mpr he)
      have hz : mass t s ≤ 0 := nonpos_of_mul_nonpos_right hn ha
      funext i
      have hi : (t i-s)^2 ≤ mass t s :=
        Finset.single_le_sum (f := fun j => (t j-s)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hi.trans hz) (sq_nonneg _)))
    obtain ⟨hr,hdef⟩ := band L (by omega) ho θ s hf hs st t ht' he
    obtain ⟨hS,hband⟩ := near L (by omega) ho θc θ s hc₀ best ht hu hs st hh
    obtain ⟨y,_,hd,hineq⟩ := hband t ht' he hr hdef
    have hd' := diagonal _ (fun i => t i-s) s y hd
    have hq := absorb L s _ m C (mass t s) _ y _ _ hm hs.1 hS hd' hineq
    have hlarge : C+C^2/m < L*c := (div_lt_iff₀ hc).mp
      (hN.trans_le (Nat.cast_le.mpr (show N ≤ L by omega)))
    exact rigid t s c _ (by positivity) hlarge (hq.trans (add_le_of_nonpos_left
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr he))))
  refine ⟨u,⟨hp,?_⟩,fun _ _ => rfl,fun t h => pin t h.1 (h.2 _ hp)⟩
  intro t ht'
  exact le_of_not_gt fun h => h.ne (congrArg (freeEnergy μ θ) (pin t ht' h.le))

end OMA.R_peierls_odd_carbon_rings_critical_temperature_R1
