import OMAStatements.S_mo_97782

namespace OMA.Mo97782Proof

open Finset OMA.S_mo_97782

private lemma wordMean_const (n : ℕ) (c : ℝ) :
    wordMean n (fun _ => c) = c := by
  have hc : Fintype.card (Fin n → Move) = 4 ^ n := by
    simp [Fintype.card_pi]
  unfold wordMean
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (4 : ℝ)^n ≠ 0 := by positivity
  exact mul_div_cancel_left₀ c hp

private lemma wordMean_succ (n : ℕ) (f : (Fin (n + 1) → Move) → ℝ) :
    wordMean (n + 1) f =
      (∑ d : Move, wordMean n (fun v => f (Fin.cons d v))) / 4 := by
  unfold wordMean
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Move)) _
    f (fun _ => rfl), Fintype.sum_prod_type, ← Finset.sum_div, div_div, pow_succ]
  rfl

private lemma wordMean_pathHit (L : ℕ) (h : Site) (n : ℕ) (z : Site) :
    wordMean n (pathHit L h n z) = value L h n z := by
  induction n generalizing z with
  | zero =>
    simp [pathHit, value, wordMean_const]
  | succ n ih =>
    by_cases hz : trap L z
    · simp [pathHit, value, hz, wordMean_const]
    · rw [wordMean_succ]
      simp only [pathHit, value, hz, if_false, Fin.cons_zero, Fin.cons_succ, ih, average]

private lemma winding_eq (L : ℕ) (w : Site) :
    windingProbability L w = ⨆ n : ℕ, average (value L (target L w) n) (0, 0) := by
  unfold windingProbability
  congr 1
  funext n
  rw [wordMean_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, average]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  exact wordMean_pathHit L (target L w) n (advance (0, 0) d)

private lemma average_mono {f g : Site → ℝ} (h : ∀ z, f z ≤ g z) (z : Site) :
    average f z ≤ average g z :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun d _ => h (advance z d)) (by norm_num)

private lemma average_const (c : ℝ) (z : Site) : average (fun _ => c) z = c := by
  simp [average, Finset.sum_const, nsmul_eq_mul]

private lemma average_add (f g : Site → ℝ) (z : Site) :
    average (fun x => f x + g x) z = average f z + average g z := by
  simp only [average, Finset.sum_add_distrib, add_div]

private lemma average_mul (f : Site → ℝ) (c : ℝ) (z : Site) :
    average (fun x => f x * c) z = average f z * c := by
  simp only [average, ← Finset.sum_mul]
  ring

private lemma payout_bounds (h z : Site) : 0 ≤ payout h z ∧ payout h z ≤ 1 := by
  unfold payout
  split <;> norm_num

private lemma value_bounds (L : ℕ) (h : Site) (n : ℕ) (z : Site) :
    0 ≤ value L h n z ∧ value L h n z ≤ 1 := by
  induction n generalizing z with
  | zero =>
    by_cases hz : trap L z <;> simp [value, hz, payout_bounds]
  | succ n ih =>
    by_cases hz : trap L z
    · simpa [value, hz] using payout_bounds h z
    · simp only [value, hz, if_false]
      constructor
      · simpa only [average_const] using average_mono (fun x => (ih x).1) z
      · simpa only [average_const] using average_mono (fun x => (ih x).2) z

private noncomputable def survival (L : ℕ) : ℕ → Site → ℝ
  | 0, z => if trap L z then 0 else 1
  | n + 1, z => if trap L z then 0 else average (survival L n) z

private lemma survival_le_one (L n : ℕ) (z : Site) : survival L n z ≤ 1 := by
  induction n generalizing z with
  | zero =>
    by_cases hz : trap L z <;> simp [survival, hz]
  | succ n ih =>
    by_cases hz : trap L z
    · simp [survival, hz]
    · simpa only [survival, hz, if_false, average_const] using average_mono ih z

private lemma value_extension (L : ℕ) (h : Site) (n m : ℕ) (z : Site) :
    value L h n z ≤ value L h (n + m) z ∧
      value L h (n + m) z ≤ value L h n z + survival L n z := by
  induction n generalizing z with
  | zero =>
    rw [Nat.zero_add]
    by_cases hz : trap L z
    · cases m <;> simp [value, survival, hz]
    · simpa [value, survival, hz] using value_bounds L h m z
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases hz : trap L z
    · simp [value, survival, hz]
    · simp only [value, survival, hz, if_false]
      exact ⟨average_mono (fun x => (ih x).1) z,
        by simpa only [average_add] using average_mono (fun x => (ih x).2) z⟩

private lemma average_le_of_move {f : Site → ℝ} {z : Site} (d : Move) {p : ℝ}
    (h : ∀ x, f x ≤ 1) (hd : f (advance z d) ≤ 1 - p) :
    average f z ≤ 1 - p / 4 := by
  have hsum : (∑ e ∈ (univ : Finset Move).erase d, f (advance z e)) ≤ 3 := by
    calc
      _ ≤ ∑ _e ∈ (univ : Finset Move).erase d, (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => h (advance z e)
      _ = 3 := by simp [Finset.card_erase_of_mem (Finset.mem_univ d)]
  unfold average
  rw [← Finset.sum_erase_add univ _ (Finset.mem_univ d)]
  linarith

-- The two coordinate remainders give a route to the trap at (a,b).
private lemma survival_le_of_offsets (L : ℕ) {a b : ℤ} (hab : trap L (a, b))
    (n : ℕ) (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s ≤ (n : ℤ)) :
    survival L n (a + r, b + s) ≤ 1 - (1 / 4 : ℝ)^n := by
  induction n generalizing r s with
  | zero =>
    have er : r = 0 := by omega
    have es : s = 0 := by omega
    simp [er, es, survival, hab]
  | succ n ih =>
    by_cases hz : trap L (a + r, b + s)
    · rw [survival, if_pos hz]
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · rw [survival, if_neg hz, pow_succ]
      have hquarter (d : Move)
          (hd : survival L n (advance (a + r, b + s) d) ≤ 1 - (1 / 4 : ℝ)^n) :
          average (survival L n) (a + r, b + s) ≤ 1 - (1 / 4 : ℝ)^n * (1 / 4) := by
        simpa only [div_eq_mul_inv, one_mul] using
          average_le_of_move d (survival_le_one L n) hd
      by_cases hpos : 0 < r
      · apply hquarter 1
        have hstep : advance (a + r, b + s) 1 = (a + (r - 1), b + s) := by
          norm_num [advance, add_sub_assoc]
        rw [hstep]
        exact ih (r - 1) s (by omega) hs (by omega)
      · have hpos' : 0 < s := by
          by_contra hneg
          have er : r = 0 := by omega
          have es : s = 0 := by omega
          exact hz (by simpa [er, es] using hab)
        apply hquarter 3
        have hstep : advance (a + r, b + s) 3 = (a + r, b + (s - 1)) := by
          simp [advance, add_sub_assoc, show (3 : Move) ≠ 0 by decide,
            show (3 : Move) ≠ 1 by decide, show (3 : Move) ≠ 2 by decide]
        rw [hstep]
        exact ih r (s - 1) hr (by omega) (by omega)

private lemma survival_block (L : ℕ) (hL : 0 < L) (z : Site) :
    survival L (2 * L) z ≤ 1 - (1 / 4 : ℝ)^(2 * L) := by
  have hLi : 0 < (L : ℤ) := by exact_mod_cast hL
  let a := (L : ℤ) * (z.1 / (L : ℤ))
  let b := (L : ℤ) * (z.2 / (L : ℤ))
  let r := z.1 % (L : ℤ)
  let s := z.2 % (L : ℤ)
  have hab : trap L (a, b) := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  have hz : (a + r, b + s) = z := by
    apply Prod.ext
    · simpa [a, r, add_comm] using Int.emod_add_mul_ediv z.1 (L : ℤ)
    · simpa [b, s, add_comm] using Int.emod_add_mul_ediv z.2 (L : ℤ)
  rw [← hz]
  apply survival_le_of_offsets L hab
  · exact Int.emod_nonneg _ hLi.ne'
  · exact Int.emod_nonneg _ hLi.ne'
  · have hr : r < (L : ℤ) := Int.emod_lt_of_pos _ hLi
    have hs : s < (L : ℤ) := Int.emod_lt_of_pos _ hLi
    push_cast
    omega

private lemma survival_extension (L n m : ℕ) {c : ℝ}
    (hm : ∀ x, survival L m x ≤ c) (z : Site) :
    survival L (n + m) z ≤ survival L n z * c := by
  induction n generalizing z with
  | zero =>
    rw [Nat.zero_add]
    by_cases hz : trap L z
    · cases m <;> simp [survival, hz]
    · simpa [survival, hz] using hm z
  | succ n ih =>
    rw [Nat.succ_add]
    by_cases hz : trap L z
    · simp [survival, hz]
    · simpa only [survival, hz, if_false, average_mul] using average_mono ih z

private lemma survival_geometric (L : ℕ) (hL : 0 < L) (j : ℕ) (z : Site) :
    survival L (j * (2 * L)) z ≤ (1 - (1 / 4 : ℝ)^(2 * L))^j := by
  let c : ℝ := 1 - (1 / 4 : ℝ)^(2 * L)
  have hc : 0 ≤ c := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  change survival L (j * (2 * L)) z ≤ c^j
  induction j with
  | zero => simpa using survival_le_one L 0 z
  | succ j ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (survival_extension L _ _ (survival_block L hL) z).trans
      (mul_le_mul_of_nonneg_right ih hc)

end OMA.Mo97782Proof

open OMA.S_mo_97782 OMA.Mo97782Proof in
theorem OMA.solution : type_of% @OMA.S_mo_97782.main := by
  intro L hL w j
  rw [winding_eq]
  let h := target L w
  let n := j * (2 * L)
  let c : ℝ := (1 - (1 / 4 : ℝ)^(2 * L))^j
  change average (value L h n) (0, 0) ≤ (⨆ k : ℕ, average (value L h k) (0, 0)) ∧
    (⨆ k : ℕ, average (value L h k) (0, 0)) ≤ average (value L h n) (0, 0) + c
  constructor
  · refine le_ciSup (f := fun k : ℕ => average (value L h k) (0, 0)) ?_ n
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    simpa only [average_const] using average_mono (fun x => (value_bounds L h k x).2) (0, 0)
  · apply ciSup_le
    intro k
    calc
      _ ≤ average (value L h (n + k)) (0, 0) := by
        rw [Nat.add_comm n k]
        exact average_mono (fun x => (value_extension L h k n x).1) (0, 0)
      _ ≤ average (fun x => value L h n x + survival L n x) (0, 0) :=
        average_mono (fun x => (value_extension L h n k x).2) (0, 0)
      _ ≤ _ := by
        rw [average_add]
        apply add_le_add_right
        simpa only [average_const] using average_mono (survival_geometric L hL j) (0, 0)
