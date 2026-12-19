import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1

/-!
The failure to count a zero as simple and critical is controlled by the
excess multiplicity and the number of distinct off-critical zeros.
-/

-- Credit: @pRizz

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1

open ZetaZeros Set
open scoped BigOperators

-- The finiteness and analytic-order arguments specialize the existing R1 reduction.
private theorem finite_window {T : ℝ} (hT : 0 < T) :
    (nontrivialZeros riemannZeta T (2 * T)).Finite := by
  apply ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)).finite_riemannZeta_zeros).subset
  intro z ⟨hz0, hr0, hr1, hi0, hi1⟩
  refine ⟨?_, hz0⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hr0, abs_of_pos (hT.trans hi0)] at h
  linarith

private theorem order_pos {z : ℂ} (hz : z ≠ 1) (hz0 : riemannZeta z = 0) :
    1 ≤ analyticOrderNatAt riemannZeta z := by
  have hd : DifferentiableOn ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  have han : AnalyticOnNhd ℂ riemannZeta ({(1 : ℂ)}ᶜ) :=
    hd.analyticOnNhd isOpen_compl_singleton
  have hconn : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) := by
    have hdim : Module.rank ℝ ℂ = 2 := by simp [Complex.rank_real_complex]
    exact (isConnected_compl_singleton_of_one_lt_rank (by rw [hdim]; norm_num) (1 : ℂ)).isPreconnected
  have h2mem : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
  have h2ne : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hne0 : analyticOrderAt riemannZeta z ≠ 0 := (han z hz).analyticOrderAt_ne_zero.mpr hz0
  have hnetop : analyticOrderAt riemannZeta z ≠ ⊤ := by
    refine han.analyticOrderAt_ne_top_of_isPreconnected hconn h2mem hz ?_
    rw [(han 2 h2mem).analyticOrderAt_eq_zero.mpr h2ne]
    exact ENat.zero_ne_top
  have hnat : analyticOrderNatAt riemannZeta z ≠ 0 := by
    rw [analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero]
    exact not_or.mpr ⟨hne0, hnetop⟩
  omega

/-- Two pointwise bounds relating loss to repeated and off-critical zeros. -/
theorem loss_bounds {T : ℝ} (hT : 0 < T) :
    let n := N riemannZeta T (2 * T)
    let d := Nd riemannZeta T (2 * T)
    let s := Ns riemannZeta T (2 * T)
    let off := {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard
    d ≤ n ∧ s + off ≤ d ∧ n ≤ s + 2 * (n - d) + off := by
  classical
  dsimp only
  let Z := (finite_window hT).toFinset
  have hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) :=
    Set.Finite.coe_toFinset _
  let m := analyticOrderNatAt riemannZeta
  let simple (z : ℂ) := z.re = 1 / 2 ∧ analyticOrderAt riemannZeta z = 1
  let off (z : ℂ) := z.re ≠ 1 / 2
  have hN : N riemannZeta T (2 * T) = ∑ z ∈ Z, m z := by
    rw [N, Complex.zeroCountOn, ← hZ, finsum_mem_coe_finset]
  have hNd : Nd riemannZeta T (2 * T) = Z.card := by
    rw [Nd, ← hZ, Set.ncard_coe_finset]
  have hNs : Ns riemannZeta T (2 * T) = (Z.filter simple).card := by
    have hset : {z ∈ nontrivialZeros riemannZeta T (2 * T) |
        z.re = 1 / 2 ∧ analyticOrderAt riemannZeta z = 1} = (↑(Z.filter simple) : Set ℂ) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, ← hZ, simple]
    rw [Ns, hset, Set.ncard_coe_finset]
  have hOff : {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard =
      (Z.filter off).card := by
    have hset : {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2} =
        (↑(Z.filter off) : Set ℂ) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, ← hZ, off]
    rw [hset, Set.ncard_coe_finset]
  have hm (z : ℂ) (hz : z ∈ Z) : 1 ≤ m z := by
    have hz' : z ∈ nontrivialZeros riemannZeta T (2 * T) := by rwa [← hZ]
    refine order_pos ?_ hz'.1
    intro h
    have hre := hz'.2.2.1
    rw [h] at hre
    simp only [Complex.one_re, lt_self_iff_false] at hre
  have each (z : ℂ) (hz : z ∈ Z) :
      (if simple z then 1 else 0) + (if off z then 1 else 0) ≤ (1 : ℕ) ∧
      2 ≤ m z + (if simple z then 1 else 0) + (if off z then 1 else 0) := by
    have hge := hm z hz
    by_cases hline : z.re = 1 / 2
    · by_cases horder : analyticOrderAt riemannZeta z = 1
      · simp [simple, off, hline, horder]
        omega
      · have hne : m z ≠ 1 := fun h => horder ((ENat.toNat_eq_iff (n := 1) (by decide)).mp h)
        simp [simple, off, hline, horder]
        omega
    · have hnot : ¬ z.re = (2 : ℝ)⁻¹ := by simpa only [one_div] using hline
      simp [simple, off, hnot]
      omega
  have hge : (∑ z ∈ Z, (1 : ℕ)) ≤ ∑ z ∈ Z, m z := Finset.sum_le_sum hm
  rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one] at hge
  have hdisjoint := Finset.sum_le_sum fun z hz => (each z hz).1
  have hsum := Finset.sum_le_sum fun z hz => (each z hz).2
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    at hdisjoint hsum
  rw [← Finset.card_filter simple Z, ← Finset.card_filter off Z] at hdisjoint hsum
  change Z.card * 2 ≤ (∑ z ∈ Z, m z) + (Z.filter simple).card + (Z.filter off).card at hsum
  rw [hN, hNd, hNs, hOff]
  constructor
  · exact hge
  constructor
  · exact hdisjoint
  omega

/-- The excess multiplicity has density zero in dyadic windows. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ threshold : ℕ, 1 ≤ threshold ∧
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      r * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ N riemannZeta T (2 * T)

/-- The distinct off-critical zeros have density zero in dyadic windows. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ threshold : ℕ, 1 ≤ threshold ∧
    ∀ T : ℝ, (threshold : ℝ) ≤ T →
      r * {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard ≤
        N riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1.H2 := by
  intro hMultiplicity hOff k
  let r := k + 2
  obtain ⟨m₁, hm₁, h₁⟩ := hMultiplicity (3 * r) (by dsimp [r]; omega)
  obtain ⟨m₂, _, h₂⟩ := hOff (3 * r) (by dsimp [r]; omega)
  refine ⟨max m₁ m₂, hm₁.trans (le_max_left _ _), ?_⟩
  intro T hT
  have hT₁ : (m₁ : ℝ) ≤ T :=
    (Nat.cast_le.mpr (le_max_left m₁ m₂)).trans hT
  have hT₂ : (m₂ : ℝ) ≤ T :=
    (Nat.cast_le.mpr (le_max_right m₁ m₂)).trans hT
  have hpositive : (0 : ℝ) < m₁ := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, _, hcount⟩ := loss_bounds (hpositive.trans_le hT₁)
  let n := N riemannZeta T (2 * T)
  let s := Ns riemannZeta T (2 * T)
  let excess := n - Nd riemannZeta T (2 * T)
  let off := {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard
  have he : 3 * (r * excess) ≤ n := by
    rw [← Nat.mul_assoc]
    exact h₁ T hT₁
  have ho : 3 * (r * off) ≤ n := by
    rw [← Nat.mul_assoc]
    exact h₂ T hT₂
  have hr : r * n ≤ r * s + 2 * (r * excess) + r * off := by
    calc
      r * n ≤ r * (s + 2 * excess + off) := Nat.mul_le_mul_left r hcount
      _ = r * s + 2 * (r * excess) + r * off := by ring
  have hrn : r * n = (k + 1) * n + n := by
    dsimp [r]
    ring
  rw [hrn] at hr
  change (k + 1) * n ≤ r * s
  omega

private theorem loss_mul_le_total {r n s : ℕ} (h : r * n ≤ (r + 1) * s) (hs : s ≤ n) :
    r * (n - s) ≤ n := by
  rw [Nat.mul_sub_left_distrib]
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

private theorem loss_converse
    (h : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1.H2) (r : ℕ)
    (hr : 0 < r) :
    ∃ threshold : ℕ, 1 ≤ threshold ∧ ∀ T : ℝ, (threshold : ℝ) ≤ T →
      r * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ N riemannZeta T (2 * T) ∧
      r * {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard ≤
        N riemannZeta T (2 * T) := by
  obtain ⟨threshold, hpos, hall⟩ := h (r - 1)
  refine ⟨threshold, hpos, fun T hT => ?_⟩
  have hpositive : (0 : ℝ) < threshold := Nat.cast_pos.mpr (by omega)
  obtain ⟨hd, hdo, _⟩ := loss_bounds (hpositive.trans_le hT)
  let n := N riemannZeta T (2 * T)
  let d := Nd riemannZeta T (2 * T)
  let s := Ns riemannZeta T (2 * T)
  let off := {z ∈ nontrivialZeros riemannZeta T (2 * T) | z.re ≠ 1 / 2}.ncard
  change d ≤ n at hd
  change s + off ≤ d at hdo
  have hn : r * n ≤ (r + 1) * s := by
    simpa only [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega]
      using hall T hT
  have hR := loss_mul_le_total hn (by omega)
  exact ⟨(Nat.mul_le_mul_left r (by omega : n - d ≤ n - s)).trans hR,
    (Nat.mul_le_mul_left r (by omega : off ≤ n - s)).trans hR⟩

/-- Each of the two density conclusions also follows from the original target. -/
theorem iff_density_split :
    OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro r hr
      obtain ⟨m, hm, hBoth⟩ := loss_converse h r hr
      exact ⟨m, hm, fun T hT => (hBoth T hT).1⟩
    · intro r hr
      obtain ⟨m, hm, hBoth⟩ := loss_converse h r hr
      exact ⟨m, hm, fun T hT => (hBoth T hT).2⟩
  · exact fun ⟨h₁, h₂⟩ => main h₁ h₂

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1_H2_R1
