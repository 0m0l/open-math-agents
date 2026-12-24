import OMAReductions.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The cosine sum depends only on the even part of the residue counts.
An odd harmonic changes sign under translation by a half period.
The two effects leave an endpoint count difference and four-bin contrasts.
A residue strictly inside the first quarter represents each interior contrast.
The quarter-period bins have zero contrast.
-/

namespace OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mse_158293 Filter Topology Finset

/-- The bins at zero and the antipode have vanishing normalized count difference. -/
def H1 : Prop :=
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  let hits (n K : ℕ) (r : ZMod (2 ^ (n + 1))) : ℕ :=
    (((range K).filter fun k => u k % 16 = 0).filter fun k =>
      ((u k / 16 : ℕ) : ZMod (2 ^ (n + 1))) = r).card
  ∀ n : ℕ,
  Tendsto (fun K : ℕ => ((hits n K 0 : ℝ) - hits n K (half n)) / (K : ℝ)) atTop (𝓝 0)

/-- Each residue strictly inside the first quarter represents four bins. The two
reflected bins balance their antipodes in the limit. -/
def H2 : Prop :=
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  let hits (n K : ℕ) (r : ZMod (2 ^ (n + 1))) : ℕ :=
    (((range K).filter fun k => u k % 16 = 0).filter fun k =>
      ((u k / 16 : ℕ) : ZMod (2 ^ (n + 1))) = r).card
  let contrast (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    w r + w (-r) - w (r + half n) - w (-r + half n)
  ∀ (n : ℕ) (r : ZMod (2 ^ (n + 1))), 0 < r.val → 2 * r.val < 2 ^ n →
  Tendsto (fun K : ℕ => contrast n (fun t => hits n K t) r / (K : ℝ)) atTop (𝓝 0)

/-- Reflection and translation by a half period project onto the odd cosine modes. -/
def H3 : Prop :=
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  let contrast (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    w r + w (-r) - w (r + half n) - w (-r + half n)
  let wave (n q : ℕ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    Real.cos (2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1))
  ∀ (n q : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ), q % 2 = 1 →
  (∑ r : ZMod (2 ^ (n + 1)), contrast n w r * wave n q r) =
    4 * ∑ r : ZMod (2 ^ (n + 1)), w r * wave n q r

lemma half_add_half (n : ℕ) :
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  half n + half n = 0 := by
  intro half
  unfold half
  rw [← Nat.cast_add, ← two_mul, mul_comm, ← pow_succ]
  exact ZMod.natCast_self _

lemma half_val (n : ℕ) :
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  (half n).val = 2 ^ n := by
  intro half
  unfold half
  apply ZMod.val_natCast_of_lt
  rw [pow_succ]
  have : 0 < (2 : ℕ) ^ n := by positivity
  omega

lemma cos_nat_mod (M q x : ℕ) (hM : M ≠ 0) :
    Real.cos (2 * Real.pi * (q : ℝ) * ((x % M : ℕ) : ℝ) / (M : ℝ)) =
      Real.cos (2 * Real.pi * (q : ℝ) * (x : ℝ) / (M : ℝ)) := by
  have hMc : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hx : ((x % M : ℕ) : ℝ) + (M : ℝ) * ((x / M : ℕ) : ℝ) = (x : ℝ) := by
    exact_mod_cast Nat.mod_add_div x M
  have hang :
      2 * Real.pi * (q : ℝ) * (x : ℝ) / (M : ℝ) =
        2 * Real.pi * (q : ℝ) * ((x % M : ℕ) : ℝ) / (M : ℝ) +
          ((q * (x / M) : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [← hx]
    push_cast
    field_simp
  rw [hang, Real.cos_add_nat_mul_two_pi]

private lemma orbit_angle (n q k : ℕ) (hk : u k % 16 = 0) :
  let wave (n q : ℕ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    Real.cos (2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1))
  wave n q ((u k / 16 : ℕ) : ZMod (2 ^ (n + 1))) =
      Real.cos (2 * Real.pi * (q : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 5))) := by
  intro wave
  unfold wave
  rw [ZMod.val_natCast]
  have hn : (2 ^ (n + 1) : ℕ) ≠ 0 := by positivity
  have hmod := cos_nat_mod (2 ^ (n + 1)) q (u k / 16) hn
  push_cast at hmod
  rw [hmod]
  have hu : (u k : ℝ) = 16 * ((u k / 16 : ℕ) : ℝ) := by
    have hu := Nat.mod_add_div (u k) 16
    rw [hk, zero_add] at hu
    exact_mod_cast hu.symm
  have hn' : (2 : ℝ) ^ (n + 5) = 16 * (2 : ℝ) ^ (n + 1) := by ring
  congr 1
  conv_rhs => rw [hn', hu]
  ring

private lemma bin_sum (n q K : ℕ) :
  let hits (n K : ℕ) (r : ZMod (2 ^ (n + 1))) : ℕ :=
    (((range K).filter fun k => u k % 16 = 0).filter fun k =>
      ((u k / 16 : ℕ) : ZMod (2 ^ (n + 1))) = r).card
  let wave (n q : ℕ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    Real.cos (2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1))
  (∑ r : ZMod (2 ^ (n + 1)), (hits n K r : ℝ) * wave n q r) =
      ∑ k ∈ (range K).filter (fun k => u k % 16 = 0),
        Real.cos (2 * Real.pi * (q : ℝ) * ((u k : ℝ) / (2 : ℝ) ^ (n + 5))) := by
  intro hits wave
  let s := (range K).filter (fun k => u k % 16 = 0)
  let b (k : ℕ) : ZMod (2 ^ (n + 1)) := ((u k / 16 : ℕ) : ZMod (2 ^ (n + 1)))
  have hmaps (k : ℕ) (_ : k ∈ s) : b k ∈ (univ : Finset (ZMod (2 ^ (n + 1)))) := mem_univ _
  calc
    _ = ∑ k ∈ s, wave n q (b k) := by
      simpa only [hits, s, b, sum_const, nsmul_eq_mul] using
        (sum_fiberwise_of_maps_to' hmaps (wave n q))
    _ = _ := sum_congr rfl fun k hk => orbit_angle n q k (mem_filter.mp hk).2

private lemma contrast_neg (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) :
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  let contrast (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    w r + w (-r) - w (r + half n) - w (-r + half n)
  contrast n w (-r) = contrast n w r := by
  intro half contrast
  simp only [contrast, neg_neg]
  ring

private lemma contrast_half (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) :
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  let contrast (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    w r + w (-r) - w (r + half n) - w (-r + half n)
  contrast n w (r + half n) = -contrast n w r := by
  intro half contrast
  have hh : half n + half n = 0 := half_add_half n
  have hneg : -half n = half n := neg_eq_of_add_eq_zero_left hh
  simp only [contrast, neg_add_rev, hneg, add_comm (half n) (-r),
    add_assoc, hh, add_zero]
  ring

private lemma contrast_tendsto_lower (h1 : H1) (h2 : H2) (n : ℕ) (r : ZMod (2 ^ (n + 1)))
    (hrle : r.val ≤ 2 ^ n) :
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  let hits (n K : ℕ) (r : ZMod (2 ^ (n + 1))) : ℕ :=
    (((range K).filter fun k => u k % 16 = 0).filter fun k =>
      ((u k / 16 : ℕ) : ZMod (2 ^ (n + 1))) = r).card
  let contrast (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    w r + w (-r) - w (r + half n) - w (-r + half n)
  Tendsto (fun K : ℕ => contrast n (fun t => hits n K t) r / (K : ℝ)) atTop (𝓝 0) := by
  intro half hits contrast
  have hn : half n + half n = 0 := half_add_half n
  have hneg : -half n = half n := neg_eq_of_add_eq_zero_left hn
  by_cases hr : r = 0
  · subst r
    refine (show Tendsto
      (fun K : ℕ => 2 * (((hits n K 0 : ℝ) - hits n K (half n)) / (K : ℝ)))
      atTop (𝓝 0) by simpa only [mul_zero] using (h1 n).const_mul 2).congr ?_
    intro K
    simp only [contrast, neg_zero, zero_add]
    ring
  by_cases ht : r = half n
  · subst r
    refine (show Tendsto
      (fun K : ℕ => (-2) * (((hits n K 0 : ℝ) - hits n K (half n)) / (K : ℝ)))
      atTop (𝓝 0) by simpa only [mul_zero] using (h1 n).const_mul (-2)).congr ?_
    intro K
    simp only [contrast, hneg, hn]
    ring
  have hpos : 0 < r.val := ZMod.val_pos.mpr hr
  have hlt : r.val < 2 ^ n := by
    have hne : r.val ≠ 2 ^ n := fun e => ht (ZMod.val_injective _ (e.trans (half_val n).symm))
    omega
  by_cases hsmall : 2 * r.val < 2 ^ n
  · exact h2 n r hpos hsmall
  by_cases hmid : 2 * r.val = 2 ^ n
  · have hsum : r + r = half n := by
      apply ZMod.val_injective _
      rw [half_val, ZMod.val_add_of_lt]
      · omega
      · simp only [pow_succ (2 : ℕ) n]
        omega
    refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr ?_
    intro K
    let w (t : ZMod (2 ^ (n + 1))) : ℝ := hits n K t
    have hc : contrast n w (-r + half n) = -contrast n w (-r) := contrast_half n w (-r)
    have href : contrast n w (-r) = contrast n w r := contrast_neg n w r
    rw [← hsum, ← add_assoc, neg_add_cancel, zero_add, href] at hc
    have hz : contrast n w r = 0 := by linarith
    change 0 = contrast n w r / (K : ℝ)
    rw [hz, zero_div]
  have hv : (half n - r).val = 2 ^ n - r.val :=
    (ZMod.val_sub (by rw [half_val]; exact hrle)).trans (by rw [half_val])
  refine (show Tendsto
    (fun K : ℕ => -(contrast n (fun t => hits n K t) (half n - r) / (K : ℝ)))
    atTop (𝓝 0) by
      simpa only [neg_zero] using (h2 n (half n - r) (by rw [hv]; omega) (by rw [hv]; omega)).neg).congr ?_
  intro K
  let w (t : ZMod (2 ^ (n + 1))) : ℝ := hits n K t
  have hc : contrast n w (-r + half n) = -contrast n w (-r) := contrast_half n w (-r)
  have href : contrast n w (-r) = contrast n w r := contrast_neg n w r
  change -(contrast n w (half n - r) / (K : ℝ)) = contrast n w r / (K : ℝ)
  rw [sub_eq_add_neg, add_comm (half n) (-r), hc, href, neg_div, neg_neg]

private lemma contrast_tendsto (h1 : H1) (h2 : H2) (n : ℕ) (r : ZMod (2 ^ (n + 1))) :
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  let hits (n K : ℕ) (r : ZMod (2 ^ (n + 1))) : ℕ :=
    (((range K).filter fun k => u k % 16 = 0).filter fun k =>
      ((u k / 16 : ℕ) : ZMod (2 ^ (n + 1))) = r).card
  let contrast (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    w r + w (-r) - w (r + half n) - w (-r + half n)
  Tendsto (fun K : ℕ => contrast n (fun t => hits n K t) r / (K : ℝ)) atTop (𝓝 0) := by
  intro half hits contrast
  by_cases hr : r.val ≤ 2 ^ n
  · exact contrast_tendsto_lower h1 h2 n r hr
  have hn : r ≠ 0 := by
    intro he
    simp [he] at hr
  have hlt : r.val < 2 ^ n * 2 := by
    simpa only [pow_succ (2 : ℕ) n] using r.val_lt
  have hneg : (-r).val ≤ 2 ^ n := by
    rw [ZMod.neg_val, if_neg hn]
    simp only [pow_succ (2 : ℕ) n]
    omega
  have ht : Tendsto (fun K : ℕ => contrast n (fun t => hits n K t) (-r) / (K : ℝ))
      atTop (𝓝 0) := contrast_tendsto_lower h1 h2 n (-r) hneg
  refine ht.congr fun K => ?_
  exact congrArg (fun z : ℝ => z / (K : ℝ)) (contrast_neg n (fun t => hits n K t) r)

theorem main : H1 → H2 → H3 → OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 s q hs _ hq
  let half (n : ℕ) : ZMod (2 ^ (n + 1)) := ((2 ^ n : ℕ) : ZMod (2 ^ (n + 1)))
  let hits (n K : ℕ) (r : ZMod (2 ^ (n + 1))) : ℕ :=
    (((range K).filter fun k => u k % 16 = 0).filter fun k =>
      ((u k / 16 : ℕ) : ZMod (2 ^ (n + 1))) = r).card
  let contrast (n : ℕ) (w : ZMod (2 ^ (n + 1)) → ℝ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    w r + w (-r) - w (r + half n) - w (-r + half n)
  let wave (n q : ℕ) (r : ZMod (2 ^ (n + 1))) : ℝ :=
    Real.cos (2 * Real.pi * (q : ℝ) * (r.val : ℝ) / (2 : ℝ) ^ (n + 1))
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = n + 5 := ⟨s - 5, by omega⟩
  have term (r : ZMod (2 ^ (n + 1))) (_ : r ∈ (univ : Finset (ZMod (2 ^ (n + 1))))) :
      Tendsto (fun K : ℕ => (contrast n (fun t => hits n K t) r / (K : ℝ)) *
        wave n q r) atTop (𝓝 0) := by
    simpa only [zero_mul] using (contrast_tendsto h1 h2 n r).mul_const (wave n q r)
  have hsum : Tendsto (fun K : ℕ =>
      (1 / 4 : ℝ) * ∑ r : ZMod (2 ^ (n + 1)), (contrast n (fun t => hits n K t) r / (K : ℝ)) *
        wave n q r) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (univ : Finset (ZMod (2 ^ (n + 1)))) term).const_mul (1 / 4 : ℝ)
  refine hsum.congr fun K => ?_
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, h3 n q (fun t => hits n K t) hq, bin_sum]
  ring

end OMA.R_mse_158293_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
