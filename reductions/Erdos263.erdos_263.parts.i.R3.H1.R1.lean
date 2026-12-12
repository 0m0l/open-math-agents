import OMAReductions.R_Erdos263_erdos_263_parts_i_R3

/-! # Cleared tails for Erdős 263

Write z n = q L n T n for the integer obtained by clearing the tail, and
d n = L n b n / L (n+1). The asymptotic T n ~ 1/a n gives d n z (n+1) ~ z n.
Hence any bounded subsequence forces eventual constancy and d n = 1.
The proof works without using the lower bound on L n in the parent branch.
-/
open Filter Finset Erdos263P1Lcm
open scoped Topology

namespace OMA.R_Erdos263_erdos_263_parts_i_R3_H1_R1


/-- Open arithmetic obstruction. A diverging sequence of positive numerators
cannot satisfy these local Euclidean division identities with small relative error. -/
def H1 : Prop :=
  ∀ (b z d : ℕ → ℕ) (q : ℕ), 0 < q → (∀ n, 0 < b n) →
    Tendsto (fun n => (((2 : ℕ) ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    (∀ n, 0 < z n) → Tendsto z atTop atTop →
    (∀ n, d n * ((range (n+1)).lcm b) = ((range n).lcm b) * b n) →
    (∀ n, b n * z n = q * ((range n).lcm b) + d n * z (n+1)) →
    Tendsto (fun n => (d n : ℝ) * z (n+1) / z n) atTop (𝓝 1) → False

/-- Discrete trapping lemma, proved below. -/
def H2 : Prop :=
  ∀ (z d : ℕ → ℕ), (∀ n, 0 < z n) → (∀ n, 0 < d n) →
    Tendsto (fun n => (d n : ℝ) * z (n+1) / z n) atTop (𝓝 1) →
    Tendsto z atTop atTop ∨ ∀ᶠ n in atTop, z (n+1) = z n ∧ d n = 1

/-- The classical Sylvester exception, isolated from all series data. -/
def H3 : Prop :=
  ∀ b : ℕ → ℕ, (∀ n, 0 < b n) →
    Tendsto (fun n => (((2 : ℕ) ^ 2 ^ n : ℕ) : ℝ) / b n) atTop (𝓝 1) →
    (∀ᶠ n in atTop, b (n+1) + b n = b n * b n + 1) → False

theorem trapping : H2 := by
  intro z d hz hd ht
  by_cases h : Tendsto z atTop atTop
  · exact Or.inl h
  right
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨K, hK⟩ := h
  have hp : (0 : ℝ) < K + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp ht) (1 / (K + 1 : ℝ)) (by positivity))
  have step (n : ℕ) (hn : N ≤ n) (hk : z n ≤ K) : d n * z (n+1) = z n := by
    have a := hN n hn
    have p : (0 : ℝ) < z n := by exact_mod_cast hz n
    simp only [Real.dist_eq] at a
    rw [div_sub_one p.ne', abs_div, abs_of_pos p, div_lt_div_iff₀ p hp] at a
    have k : (z n : ℝ) ≤ K := by exact_mod_cast hk
    have e : |(d n : ℝ) * z (n+1) - z n| < 1 := by
      apply lt_of_mul_lt_mul_right _ hp.le
      linarith
    obtain ⟨u,v⟩ := abs_lt.mp e
    have i : z n < d n * z (n+1) + 1 := by
      exact_mod_cast (show (z n : ℝ) < d n * (z (n+1) : ℝ) + 1 by linarith)
    have j : d n * z (n+1) < z n + 1 := by
      exact_mod_cast (show (d n : ℝ) * z (n+1) < z n + 1 by linarith)
    omega
  obtain ⟨m, hm, hmk⟩ := frequently_atTop.mp hK N
  have dec (n : ℕ) (hn : m ≤ n) : z n ≤ K ∧ z (n+1) ≤ z n := by
    have aux (k : ℕ) (hk : m ≤ k) (he : z k ≤ K) : z (k+1) ≤ z k := by
      calc
        _ ≤ d k * z (k+1) := Nat.le_mul_of_pos_left _ (hd k)
        _ = _ := step k (hm.trans hk) he
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hmk.le, aux m le_rfl hmk.le⟩
    | succ n hn ih =>
      exact ⟨ih.2.trans ih.1, aux _ (by omega) (ih.2.trans ih.1)⟩
  classical
  have ex : ∃ k, ∃ n ≥ m, z n = k := ⟨_, m, le_rfl, rfl⟩
  obtain ⟨r, hr, he⟩ := Nat.find_spec ex
  have fixed (n : ℕ) (hn : r ≤ n) : z n = Nat.find ex := by
    induction n, hn using Nat.le_induction with
    | base => exact he
    | succ n hn ih =>
      exact le_antisymm ((dec n (hr.trans hn)).2.trans ih.le)
        (Nat.find_min' ex ⟨_, by omega, rfl⟩)
  filter_upwards [eventually_ge_atTop r] with n hn
  have e := (fixed (n+1) (by omega)).trans (fixed n hn).symm
  refine ⟨e, Nat.eq_of_mul_eq_mul_right (hz (n+1)) ?_⟩
  rw [one_mul, step n (by omega) (dec n (by omega)).1, e]

theorem main : H1 → H2 → H3 → OMA.R_Erdos263_erdos_263_parts_i_R3.H1 := by
  intro h1 h2 h3 b hb _ hrat
  rw [Irrational]
  rintro ⟨r, hr⟩
  let q := r.den
  have hq : 0 < q := r.pos
  have hS : (∑' n : ℕ, (1:ℝ) / (b n : ℝ)) = (r.num : ℝ) / (q : ℝ) := by
    rw [← hr, Rat.cast_def]
  classical
  have hrat' : Tendsto (fun n : ℕ => (b n : ℝ) / (((2:ℕ) ^ 2 ^ n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h := hrat.inv₀ (by norm_num : (1:ℝ) ≠ 0)
    simpa [Pi.inv_def, inv_div] using h
  have hsum : Summable (fun n : ℕ => (1:ℝ) / (b n : ℝ)) :=
    Erdos263P1Lcm.summable_inv_b hb hrat'
  set L : ℕ → ℕ := fun n => (Finset.range n).lcm b with hL
  set T : ℕ → ℝ := fun n => ∑' k : ℕ, (1:ℝ) / (b (n + k) : ℝ) with hTdef
  have hdvd : ∀ k n : ℕ, k < n → b k ∣ L n := fun k n hkn => Erdos263P1Lcm.b_dvd_L hkn
  have hLpos : ∀ n : ℕ, 0 < L n := by
    intro n
    exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun x _ => (hb x).ne'))
  have hTrec : ∀ n : ℕ, T n = (1:ℝ) / (b n) + T (n + 1) := by
    intro n
    have h := Erdos263P1Lcm.tail_eq hsum n
    simpa [T, Nat.add_assoc] using h
  have hTpos : ∀ n : ℕ, 0 < T n := by
    intro n
    have hs : Summable (fun k : ℕ => (1:ℝ) / (b (n + k) : ℝ)) := by
      have h := (summable_nat_add_iff n).mpr hsum
      simpa [Nat.add_comm] using h
    refine hs.tsum_pos (fun k => by positivity) 0 ?_
    simp only [Nat.add_zero]
    exact div_pos one_pos (by exact_mod_cast hb n)
  have hS0 : T 0 = (r.num : ℝ) / (q : ℝ) := by simpa [T] using hS
  have ints (n : ℕ) : ∃ k : ℕ, (k : ℝ) = q * (L n : ℝ) * T n := by
    obtain ⟨w, hw⟩ := Erdos263Integrality.y_int (L := L) (T := T) hb hdvd hTrec hq hS0 n
    have wp := Erdos263Integrality.y_pos (L := L) hLpos hq n (hTpos n)
    rw [hw] at wp
    have hw' : (0 : ℤ) < w := by exact_mod_cast wp
    exact ⟨w.toNat, by rw [hw, ← Int.cast_natCast, Int.toNat_of_nonneg hw'.le]⟩
  choose z hz using ints
  have zp (n : ℕ) : 0 < z n := by
    have p := Erdos263Integrality.y_pos (L := L) hLpos hq n (hTpos n)
    rw [← hz] at p
    exact_mod_cast p
  have fac (n : ℕ) : ∃ k, k * L (n+1) = L n * b n := by
    have dv : L (n+1) ∣ L n * b n := by
      apply Finset.lcm_dvd
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp (mem_range.mp hi) with h | rfl
      · exact dvd_mul_of_dvd_left (hdvd i n h) _
      · exact dvd_mul_left _ _
    obtain ⟨k,hk⟩ := dv
    exact ⟨k, by rw [mul_comm, ← hk]⟩
  choose d hd using fac
  have dp (n : ℕ) : 0 < d n := by
    have p := Nat.mul_pos (hLpos n) (hb n)
    rw [← hd n] at p
    exact Nat.pos_of_mul_pos_right p
  have de (n : ℕ) : (d n : ℝ) * z (n+1) = q * (L n : ℝ) * b n * T (n+1) := by
    have e : (d n : ℝ) * L (n+1) = (L n : ℝ) * b n := by exact_mod_cast hd n
    rw [hz]
    linear_combination (q : ℝ) * T (n+1) * e
  have recu (n : ℕ) : b n * z n = q * L n + d n * z (n+1) := by
    have p : (b n : ℝ) ≠ 0 := by exact_mod_cast (hb n).ne'
    have e : (b n : ℝ) * z n = q * (L n : ℝ) + d n * (z (n+1) : ℝ) := by
      rw [de, hz, hTrec n]
      field_simp
      <;> ring
    exact_mod_cast e
  let a : ℕ → ℝ := fun n => (((2 : ℕ) ^ 2 ^ n : ℕ) : ℝ)
  have ap (n : ℕ) : 0 < a n := by unfold a; positivity
  have sq (n : ℕ) : a (n+1) = a n * a n := by
    simp only [a, a_succ, Nat.cast_mul]
  have az : Tendsto (fun n => 1 / a n) atTop (𝓝 0) :=
    summable_one_div_a.tendsto_atTop_zero
  have shift := tendsto_add_atTop_nat 1
  have top : Tendsto (fun n => a n * T n) atTop (𝓝 1) := by
    have upper : Tendsto (fun n => a n / b n + 2 * (a (n+1) / b (n+1)) * (1 / a n))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using
        hrat.add (((tendsto_const_nhds (x := (2 : ℝ))).mul (hrat.comp shift)).mul az)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrat upper ?_ ?_
    · filter_upwards with n
      change a n / b n ≤ _
      rw [hTrec, mul_add, mul_one_div]
      exact le_add_of_nonneg_right (mul_nonneg (ap n).le (hTpos _).le)
    · filter_upwards [shift.eventually (tail_bound hb hsum hrat')] with n hn
      change T (n+1) ≤ 2 / (b (n+1) : ℝ) at hn
      rw [hTrec, mul_add, mul_one_div, sq]
      apply add_le_add le_rfl
      convert mul_le_mul_of_nonneg_left hn (ap n).le using 1
      have p := ap n
      field_simp
      <;> ring
  have lim : Tendsto (fun n => (d n : ℝ) * z (n+1) / z n) atTop (𝓝 1) := by
    have t := (hrat'.mul (top.comp shift)).div top (by norm_num)
    rw [one_mul, div_one] at t
    apply t.congr'
    filter_upwards with n
    change (b n : ℝ) / a n * (a (n+1) * T (n+1)) / (a n * T n) = _
    rw [de, hz, sq]
    have p := ap n
    have l : 0 < (L n : ℝ) := by exact_mod_cast hLpos n
    have u : 0 < (q : ℝ) := by exact_mod_cast hq
    field_simp
    <;> ring
  rcases h2 z d zp dp lim with unb | stable
  · exact h1 b z d q hq hb hrat zp unb hd recu lim
  apply h3 b hb hrat
  filter_upwards [stable, shift.eventually stable] with n hn hn'
  have e := recu n
  have f := recu (n+1)
  have g := hd n
  change z (n+1+1) = z (n+1) ∧ d (n+1) = 1 at hn'
  rw [hn.1, hn.2, one_mul] at e
  rw [hn.2, one_mul] at g
  rw [hn'.1, hn'.2, one_mul, hn.1, g] at f
  apply Nat.eq_of_mul_eq_mul_right (zp n)
  calc
    _ = b (n+1) * z n + b n * z n := by ring
    _ = b n * (b n * z n) + z n := by
      rw [f]
      conv_rhs => rw [e]
      ring
    _ = _ := by ring

end OMA.R_Erdos263_erdos_263_parts_i_R3_H1_R1
