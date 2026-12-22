import OMAStatements.S_oeis_a002312

/-!
A reduction of the Everest–Harman density conjecture for non-Størmer numbers.
Source: https://arxiv.org/abs/math/0701234
Credit: @NicholasWierenga

Split the large prime divisor of n² + 1 at p² = x³. For p ≤ 2x there
is at most one admissible root per prime, and this range has density
zero by Chebyshev's bound. The other two counts use the constants
from integrating 1/t over [1,3/2] and [3/2,2] in the prime exponent.
-/

namespace OMA.R_oeis_a002312_R1

open Filter Finset
open scoped Topology
open OMA.S_oeis_a002312

private theorem unique_large_factor {n p q : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hpn : 2 * n ≤ p) (hqn : 2 * n ≤ q)
    (hdp : p ∣ n ^ 2 + 1) (hdq : q ∣ n ^ 2 + 1) : p = q := by
  by_contra h
  have hpq := Nat.Prime.dvd_mul_of_dvd_ne h hp hq hdp hdq
  have hle := Nat.le_of_dvd (by positivity : 0 < n ^ 2 + 1) hpq
  have hmul := Nat.mul_le_mul hpn hqn
  nlinarith

private theorem unique_small_root {p a b : ℕ} (hp : p.Prime) (ha : 2 * a ≤ p)
    (hb : 2 * b ≤ p) (hda : p ∣ a ^ 2 + 1) (hdb : p ∣ b ^ 2 + 1) : a = b := by
  have ordered (u v : ℕ) (huv : u ≤ v) (hu : 2 * u ≤ p) (hv : 2 * v ≤ p)
      (hdu : p ∣ u ^ 2 + 1) (hdv : p ∣ v ^ 2 + 1) : u = v := by
    by_contra hne
    let k := v - u
    have hk : 0 < k := by dsimp [k]; omega
    have hv' : v = u + k := by dsimp [k]; omega
    have hdiff : p ∣ k * (v + u) := by
      have heq : v ^ 2 + 1 = k * (v + u) + (u ^ 2 + 1) := by rw [hv']; ring
      have hsub : v ^ 2 + 1 - (u ^ 2 + 1) = k * (v + u) := by omega
      rw [← hsub]
      exact Nat.dvd_sub hdv hdu
    rcases hp.dvd_mul.mp hdiff with h | h
    · have := Nat.le_of_dvd hk h
      dsimp [k] at this
      omega
    · have hp' := Nat.le_of_dvd (by omega : 0 < v + u) h
      omega
  rcases le_total a b with h | h
  · exact ordered a b h ha hb hda hdb
  · exact (ordered b a h hb ha hdb hda).symm

private theorem prime_density_zero :
    Tendsto (fun x : ℕ => (Nat.primeCounting (2 * x) : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hscale : Tendsto (fun x : ℕ => (2 : ℝ) * (x : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 hcast
  have hupper := hscale.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hlog := Real.tendsto_log_atTop.comp hscale
  have hlim : Tendsto (fun x : ℕ => (2 * (Real.log 4 + 1)) /
      Real.log (2 * (x : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun x => by positivity)
  · filter_upwards [hupper, eventually_ge_atTop (1 : ℕ)] with x hx hx1
    have hx0 : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hfloor : ⌊(2 : ℝ) * (x : ℝ)⌋₊ = 2 * x := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Nat.floor_natCast]
    rw [hfloor] at hx
    apply (div_le_iff₀ hx0).2
    calc
      (Nat.primeCounting (2 * x) : ℝ)
          ≤ (Real.log 4 + 1) * (2 * (x : ℝ)) / Real.log (2 * (x : ℝ)) := hx
      _ = 2 * (Real.log 4 + 1) / Real.log (2 * (x : ℝ)) * (x : ℝ) := by ring

private theorem count_filter_Icc {P : ℕ → Prop} [DecidablePred P]
    (hp : ¬ P 0) (x : ℕ) :
    Nat.count P (x + 1) = ((Icc 1 x).filter P).card := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext n
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨hn, h⟩
    have hn0 : n ≠ 0 := fun he => hp (he ▸ h)
    exact ⟨⟨by omega, by omega⟩, h⟩
  · rintro ⟨⟨hn₀, hn₁⟩, h⟩
    exact ⟨by omega, h⟩

private theorem nth_div_tendsto_of_density {P : ℕ → Prop} [DecidablePred P]
    {d : ℝ} (hd : 0 < d)
    (h : Tendsto (fun x : ℕ => (Nat.count P (x + 1) : ℝ) / (x : ℝ)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.nth P (n - 1) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / d)) := by
  have hinf : (Set.ofPred P).Infinite := by
    intro hf
    have hc : Tendsto (fun x : ℕ => (#hf.toFinset : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun x : ℕ => (Nat.count P (x + 1) : ℝ) / (x : ℝ))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
        (Eventually.of_forall (fun x => by positivity))
        (Eventually.of_forall (fun x => div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.count_le_card hf (x+1)) (by positivity)))
    exact hd.ne' (tendsto_nhds_unique h hzero)
  have hpred : Tendsto (fun n : ℕ => n - 1) atTop atTop := by
    refine tendsto_atTop.2 (fun k => ?_)
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    omega
  have hnth : Tendsto (fun n : ℕ => Nat.nth P (n - 1)) atTop atTop :=
    (Nat.nth_strictMono hinf).tendsto_atTop.comp hpred
  have hratio := h.comp hnth
  have heq : (fun i : ℕ => (Nat.count P (Nat.nth P (i - 1) + 1) : ℝ) /
      (Nat.nth P (i - 1) : ℝ)) =ᶠ[atTop]
      (fun i : ℕ => (i : ℝ) / (Nat.nth P (i - 1) : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    rw [Nat.count_nth_succ_of_infinite hinf, Nat.sub_add_cancel hi]
  have hfinal := (hratio.congr' heq).inv₀ hd.ne'
  simpa only [one_div, inv_div] using hfinal

/-- Prime roots in the range 2x < p ≤ x^(3/2). -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    ((((Icc 1 x ×ˢ Icc 1 (x ^ 2 + 1)).filter fun np =>
      np.2.Prime ∧ np.2 ∣ np.1 ^ 2 + 1 ∧ 2 * x < np.2 ∧ np.2 ^ 2 ≤ x ^ 3).card : ℕ) : ℝ) /
      (x : ℝ)) atTop (𝓝 (Real.log (3 / 2)))

/-- Prime roots in the range max(2x,x^(3/2)) < p ≤ x² + 1. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ =>
    ((((Icc 1 x ×ˢ Icc 1 (x ^ 2 + 1)).filter fun np =>
      np.2.Prime ∧ np.2 ∣ np.1 ^ 2 + 1 ∧ 2 * x < np.2 ∧ x ^ 3 < np.2 ^ 2).card : ℕ) : ℝ) /
      (x : ℝ)) atTop (𝓝 (Real.log (4 / 3)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002312.main := by
  intro hm hh
  classical
  let pairBox (x : ℕ) := Icc 1 x ×ˢ Icc 1 (x ^ 2 + 1)
  let allPairs (x : ℕ) := (pairBox x).filter fun np =>
    np.2.Prime ∧ np.2 ∣ np.1 ^ 2 + 1 ∧ 2 * np.1 ≤ np.2
  let small (x : ℕ) := (allPairs x).filter fun np => np.2 ≤ 2 * x
  let big (x : ℕ) := (allPairs x).filter fun np => 2 * x < np.2
  let middle (x : ℕ) := (pairBox x).filter fun np =>
    np.2.Prime ∧ np.2 ∣ np.1 ^ 2 + 1 ∧ 2 * x < np.2 ∧ np.2 ^ 2 ≤ x ^ 3
  let high (x : ℕ) := (pairBox x).filter fun np =>
    np.2.Prime ∧ np.2 ∣ np.1 ^ 2 + 1 ∧ 2 * x < np.2 ∧ x ^ 3 < np.2 ^ 2
  have hsmall (x : ℕ) : (small x).card ≤ Nat.primeCounting (2 * x) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro np hnp
      simp only [Finset.mem_coe, small, allPairs, mem_filter] at hnp
      exact Nat.mem_primesLE.mpr ⟨hnp.2, hnp.1.2.1⟩
    · intro np hnp mq hmq he
      simp only [Finset.mem_coe, small, allPairs, mem_filter] at hnp hmq
      apply Prod.ext _ he
      rw [← he] at hmq
      exact unique_small_root hnp.1.2.1 hnp.1.2.2.2 hmq.1.2.2.2 hnp.1.2.2.1 hmq.1.2.2.1
  have hs : Tendsto (fun x : ℕ => ((small x).card : ℝ) / x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds prime_density_zero
      (Eventually.of_forall (fun x => by positivity))
      (Eventually.of_forall (fun x => div_le_div_of_nonneg_right
        (by exact_mod_cast hsmall x) (by positivity)))
  have hsplit (x : ℕ) : (allPairs x).card = (small x).card + (big x).card := by
    simpa only [small, big, not_le] using
      (Finset.card_filter_add_card_filter_not (s := allPairs x) (fun np => np.2 ≤ 2 * x)).symm
  have hthresh (x : ℕ) (Q : ℕ × ℕ → Prop) [DecidablePred Q] :
      (big x).filter Q = (pairBox x).filter (fun np =>
        np.2.Prime ∧ np.2 ∣ np.1 ^ 2 + 1 ∧ 2 * x < np.2 ∧ Q np) := by
    ext np
    simp only [big, allPairs, mem_filter]
    constructor
    · rintro ⟨⟨⟨hbox, hp, hd, _⟩, hlarge⟩, hQ⟩
      exact ⟨hbox, hp, hd, hlarge, hQ⟩
    · rintro ⟨hbox, hp, hd, hlarge, hQ⟩
      have hx := (mem_Icc.mp (mem_product.mp hbox).1).2
      exact ⟨⟨⟨hbox, hp, hd, by omega⟩, hlarge⟩, hQ⟩
  have hmid (x : ℕ) : (big x).filter (fun np => np.2 ^ 2 ≤ x ^ 3) = middle x :=
    hthresh x _
  have hhigh (x : ℕ) : (big x).filter (fun np => ¬ np.2 ^ 2 ≤ x ^ 3) = high x := by
    refine (hthresh x (fun np => ¬ np.2 ^ 2 ≤ x ^ 3)).trans ?_
    ext np
    simp only [high, Finset.mem_filter, not_le]
  have hsplit' (x : ℕ) : (big x).card = (middle x).card + (high x).card := by
    rw [← hmid, ← hhigh]
    exact (Finset.card_filter_add_card_filter_not (s := big x) (fun np => np.2 ^ 2 ≤ x ^ 3)).symm
  have hlog : Real.log (3 / 2 : ℝ) + Real.log (4 / 3 : ℝ) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    norm_num
  have hb : Tendsto (fun x : ℕ => ((big x).card : ℝ) / x) atTop (𝓝 (Real.log 2)) := by
    rw [← hlog]
    have hsum := (show Tendsto (fun x : ℕ => ((middle x).card : ℝ) / x)
        atTop (𝓝 (Real.log (3 / 2))) from hm).add
      (show Tendsto (fun x : ℕ => ((high x).card : ℝ) / x)
        atTop (𝓝 (Real.log (4 / 3))) from hh)
    refine hsum.congr' (Eventually.of_forall (fun x => ?_))
    change ((middle x).card : ℝ) / x + ((high x).card : ℝ) / x = ((big x).card : ℝ) / x
    rw [← add_div, hsplit', Nat.cast_add]
  have ha : Tendsto (fun x : ℕ => ((allPairs x).card : ℝ) / x) atTop (𝓝 (Real.log 2)) := by
    have hsum := hs.add hb
    rw [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall (fun x => ?_))
    change ((small x).card : ℝ) / x + ((big x).card : ℝ) / x = ((allPairs x).card : ℝ) / x
    rw [← add_div, hsplit, Nat.cast_add]
  have himg (x : ℕ) : (allPairs x).image Prod.fst = (Icc 1 x).filter (fun n => ¬ IsTerm n) := by
    ext n
    simp only [mem_image, allPairs, pairBox, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨m,p⟩, ⟨hm, hpu⟩, rfl⟩
      exact ⟨hm.1, fun hterm => (not_lt_of_ge hpu.2.2) (hterm.2 p hpu.1 hpu.2.1)⟩
    · rintro ⟨hn, h⟩
      have hnpos : 0 < n := by omega
      classical
      have hex : ∃ p : ℕ, p.Prime ∧ p ∣ n ^ 2 + 1 ∧ 2 * n ≤ p := by
        by_contra! h₀
        exact h ⟨hnpos, h₀⟩
      obtain ⟨p,hp,hd,hge⟩ := hex
      exact ⟨(n,p), ⟨⟨hn, ⟨hp.one_lt.le, (Nat.le_of_dvd (by positivity) hd).trans
        (by gcongr; exact hn.2)⟩⟩, ⟨hp,hd,hge⟩⟩, rfl⟩
  have hinj (x : ℕ) : Set.InjOn Prod.fst (allPairs x : Set (ℕ × ℕ)) := by
    intro np hnp mq hmq he
    simp only [Finset.mem_coe, allPairs, pairBox, mem_filter, mem_product, mem_Icc] at hnp hmq
    apply Prod.ext he _
    rw [← he] at hmq
    exact unique_large_factor hnp.1.1.1 hnp.2.1 hmq.2.1 hnp.2.2.2 hmq.2.2.2 hnp.2.2.1 hmq.2.2.1
  have hcounts (x : ℕ) : Nat.count IsTerm (x + 1) + (allPairs x).card = x := by
    rw [count_filter_Icc (by simp [IsTerm]), ← Finset.card_image_of_injOn (hinj x), himg]
    simpa using Finset.card_filter_add_card_filter_not (s := Icc 1 x) IsTerm
  have hpos : 0 < 1 - Real.log 2 := by
    nlinarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  have hden : Tendsto (fun x : ℕ => (Nat.count IsTerm (x + 1) : ℝ) / x)
      atTop (𝓝 (1 - Real.log 2)) := by
    refine (tendsto_const_nhds.sub ha).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
    have he : (Nat.count IsTerm (x + 1) : ℝ) + ((allPairs x).card : ℝ) = (x : ℝ) := by
      exact_mod_cast hcounts x
    rw [sub_eq_iff_eq_add, ← add_div, he, div_self hx0]
  exact nth_div_tendsto_of_density hpos hden

end OMA.R_oeis_a002312_R1
