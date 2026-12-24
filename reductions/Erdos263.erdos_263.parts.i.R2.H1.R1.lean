import OMAReductions.R_Erdos263_erdos_263_parts_i_R2

/-! A nearest-integer dynamical reduction. The state is the remaining sum.
After rounding becomes exact, one rational seed determines every future digit.
The integral reciprocal case is a Sylvester orbit. -/

namespace OMA.R_Erdos263_erdos_263_parts_i_R2_H1_R1

open Filter OMA.R_Erdos263_erdos_263_parts_i_R2
open scoped Topology

/-- The reciprocal tail approaches the preceding integer relative to the digit
with vanishing absolute error. -/
def H1 : Prop :=
  let A : ℕ → ℕ := fun n => 2 ^ 2 ^ n
  let tail : (ℕ → ℕ) → ℕ → ℝ := fun b n => ∑' k, (1 : ℝ) / b (n + k)
  ∀ b : ℕ → ℕ, (∀ n : ℕ, 0 < b n) →
    Tendsto (fun n : ℕ => (A n : ℝ) / b n) atTop (𝓝 1) →
    Tendsto (fun n : ℕ => (b n : ℝ) - (tail b n)⁻¹) atTop (𝓝 1)

/-- Open orbit obstruction, restricted to seeds avoiding all unit fractions. -/
def H2 : Prop :=
  let A : ℕ → ℕ := fun n => 2 ^ 2 ^ n
  let digit : ℝ → ℕ := fun t => ⌊t⁻¹ + 3 / 2⌋₊
  let step : ℝ → ℝ := fun t => t - 1 / (digit t : ℝ)
  ∀ (r : ℚ) (m : ℕ), 0 < (r : ℝ) →
    (∀ n k : ℕ, 0 < k → step^[n] (r : ℝ) ≠ 1 / (k : ℝ)) →
    Tendsto (fun n : ℕ => (digit (step^[n] (r : ℝ)) : ℝ) -
      (step^[n] (r : ℝ))⁻¹) atTop (𝓝 1) →
    ¬ Tendsto (fun n : ℕ => (A (m + n) : ℝ) / digit (step^[n] (r : ℝ)))
      atTop (𝓝 1)

theorem gap_limit : H1 := by
  let A : ℕ → ℕ := fun n => 2 ^ 2 ^ n
  let tail : (ℕ → ℕ) → ℕ → ℝ := fun b n => ∑' k, (1 : ℝ) / b (n + k)
  intro b hb h
  have hs := OMA263G.summable_one_div_b_inline b hb (by simpa [A] using h)
  have ht : Tendsto (fun n => (A n : ℝ) * tail b n) atTop (𝓝 1) :=
    OMA263B.a_mul_T_tendsto_one b hb h hs
  have hn := ht.comp (tendsto_add_atTop_nat 1)
  have hl := (hn.div h one_ne_zero).div ht one_ne_zero
  rw [one_div, inv_one, one_div, inv_one] at hl
  refine hl.congr' ?_
  filter_upwards with n
  change (A (n+1) : ℝ) * tail b (n+1) / ((A n : ℝ) / b n) /
    ((A n : ℝ) * tail b n) = (b n : ℝ) - (tail b n)⁻¹
  have ha : A (n+1) = A n * A n := OMA263B.a_succ n
  have hp : (0 : ℝ) < A n := by exact_mod_cast OMA263B.a_pos n
  have ht0 : 0 < tail b n := OMA263G.T_pos b hb hs n
  have hb0 : (0 : ℝ) < b n := by exact_mod_cast hb n
  have he : tail b (n+1) = tail b n - 1 / (b n : ℝ) := by
    exact eq_sub_of_add_eq' (OMA263.tail_split b hs n).symm
  rw [ha, Nat.cast_mul, he]
  field_simp

theorem main : H1 → H2 → OMA.R_Erdos263_erdos_263_parts_i_R2.H1 := by
  let A : ℕ → ℕ := fun n => 2 ^ 2 ^ n
  let tail : (ℕ → ℕ) → ℕ → ℝ := fun b n => ∑' k, (1 : ℝ) / b (n + k)
  let digit : ℝ → ℕ := fun t => ⌊t⁻¹ + 3 / 2⌋₊
  let step : ℝ → ℝ := fun t => t - 1 / (digit t : ℝ)
  have unit_step (k : ℕ) (hk : 0 < k) :
      digit (1 / (k : ℝ)) = k + 1 ∧ step (1 / (k : ℝ)) = 1 / ((k * (k+1) : ℕ) : ℝ) := by
    have hd : digit (1 / (k : ℝ)) = k + 1 := by
      unfold digit
      rw [one_div, inv_inv]
      apply (Nat.floor_eq_iff (by positivity)).2
      push_cast
      constructor <;> linarith
    refine ⟨hd, ?_⟩
    unfold step
    rw [hd]
    push_cast
    field_simp
    <;> ring

  intro gap orbit b hb _ hlim hrat
  have h : Tendsto (fun n => (A n : ℝ) / b n) atTop (𝓝 1) := by
    simpa [A] using hlim
  have hs := OMA263G.summable_one_div_b_inline b hb hlim
  have hg := gap b hb h
  change Tendsto (fun n => (b n : ℝ) - (tail b n)⁻¹) atTop (𝓝 1) at hg
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((hg.eventually_lt_const (show (1 : ℝ) < 3/2 by norm_num)).and
      (hg.eventually_const_lt (show (1 : ℝ) / 2 < 1 by norm_num)))
  have hd (n : ℕ) (hn : m ≤ n) : digit (tail b n) = b n := by
    obtain ⟨hu, hl⟩ := hm n hn
    have hp : 0 < tail b n := OMA263G.T_pos b hb hs n
    unfold digit
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor <;> linarith
  have he (n : ℕ) (hn : m ≤ n) : step (tail b n) = tail b (n+1) := by
    unfold step
    rw [hd n hn]
    exact sub_eq_of_eq_add' (OMA263.tail_split b hs n)
  obtain ⟨s, hs'⟩ := hrat
  let r : ℚ := s - ∑ i ∈ Finset.range m, 1 / (b i : ℚ)
  have hr : (r : ℝ) = tail b m := by
    unfold r tail
    push_cast
    rw [hs']
    simpa only [add_comm] using (OMA263.tail_eq (fun i => (1 : ℝ) / b i) hs m).symm
  have hi (n : ℕ) : step^[n] (r : ℝ) = tail b (m+n) := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact he _ (by omega)
  have shift (j : ℕ) : Tendsto (fun n : ℕ => j+n) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat j
  refine orbit r m (hr.symm ▸ (show 0 < tail b m from OMA263G.T_pos b hb hs m)) ?_ ?_ ?_
  · intro n k hk hu
    rw [hi] at hu
    let j := m+n
    have hu' (i : ℕ) : ∃ l : ℕ, 0 < l ∧ tail b (j+i) = 1 / (l : ℝ) := by
      induction i with
      | zero => exact ⟨k, hk, hu⟩
      | succ i ih =>
        obtain ⟨l, hl, hi'⟩ := ih
        refine ⟨l*(l+1), by positivity, ?_⟩
        rw [← Nat.add_assoc, ← he _ (by unfold j; omega), hi', (unit_step l hl).2]
    have recu (i : ℕ) : b (j+(i+1)) + b (j+i) = b (j+i) * b (j+i) + 1 := by
      obtain ⟨l, hl, hi'⟩ := hu' i
      have hj : m ≤ j+i := by unfold j; omega
      rw [← Nat.add_assoc, ← hd _ (by omega : m ≤ j+i+1), ← hd _ hj,
        ← he _ hj, hi', (unit_step l hl).1, (unit_step l hl).2,
        (unit_step _ (by positivity : 0 < l*(l+1))).1]
      ring
    have hb2 : 2 ≤ b (j+0) := by
      rw [← hd _ (by unfold j; omega : m ≤ j+0), show tail b (j+0) = _ from hu,
        (unit_step k hk).1]
      omega
    apply Erdos263Lam.sylvester_not_tendsto_one_nat (fun i => A (j+i))
      (fun i => b (j+i)) (OMA263B.a_two_le _) hb2 (fun i => OMA263B.a_succ (j+i)) recu
    simpa only [Function.comp_def, inv_div, inv_one] using (h.comp (shift j)).inv₀ one_ne_zero
  · refine (hg.comp (shift m)).congr' ?_
    filter_upwards with i
    change (b (m+i) : ℝ) - (tail b (m+i))⁻¹ = (digit (step^[i] (r : ℝ)) : ℝ) - (step^[i] (r : ℝ))⁻¹
    rw [hi, hd _ (Nat.le_add_right m i)]
  · refine (h.comp (shift m)).congr' ?_
    filter_upwards with i
    change (A (m+i) : ℝ) / b (m+i) = (A (m+i) : ℝ) / digit (step^[i] (r : ℝ))
    rw [hi, hd _ (Nat.le_add_right m i)]

end OMA.R_Erdos263_erdos_263_parts_i_R2_H1_R1
