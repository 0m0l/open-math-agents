import OMAStatements.S_mo_496063
import Mathlib

open scoped BigOperators

namespace OMA.P_mo_496063

open OMA.S_mo_496063

variable {G : Type*} [Group G] {s : Finset G}

private theorem length_le_of_word (w : List G) (hw : ∀ a ∈ w, a ∈ s) :
    wordLength s w.prod ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl, rfl⟩

private theorem length_one : wordLength s (1 : G) = 0 :=
  Nat.eq_zero_of_le_zero (length_le_of_word [] (by simp))

private theorem length_generator {a : G} (ha : a ∈ s) : wordLength s a ≤ 1 := by
  simpa using length_le_of_word [a] (by simpa using ha)

private theorem length_word
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (x : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x ∧ w.length = wordLength s x := by
  obtain ⟨w, hw, hprod⟩ := hgen x
  let lengths : Set ℕ :=
    {n | ∃ v : List G, (∀ a ∈ v, a ∈ s) ∧ v.prod = x ∧ v.length = n}
  change sInf lengths ∈ lengths
  exact Nat.sInf_mem ⟨w.length, w, hw, hprod, rfl⟩

private theorem length_mul
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x) (x y : G) :
    wordLength s (x * y) ≤ wordLength s x + wordLength s y := by
  obtain ⟨u, hu, hup, hul⟩ := length_word hgen x
  obtain ⟨v, hv, hvp, hvl⟩ := length_word hgen y
  have hmem : ∀ a ∈ u ++ v, a ∈ s := by
    intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hu a h
    · exact hv a h
  simpa only [List.prod_append, List.length_append, hup, hvp, hul, hvl] using
    length_le_of_word (u ++ v) hmem

private theorem length_inv_le
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (hsymm : ∀ a ∈ s, a⁻¹ ∈ s) (x : G) :
    wordLength s x⁻¹ ≤ wordLength s x := by
  obtain ⟨w, hw, hprod, hlen⟩ := length_word hgen x
  have hmem : ∀ a ∈ (w.map fun a => a⁻¹).reverse, a ∈ s := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
    exact hsymm b (hw b hb)
  simpa only [← List.prod_inv_reverse, List.length_reverse, List.length_map, hprod, hlen] using
    length_le_of_word (w.map fun a => a⁻¹).reverse hmem

private theorem avg_mono {f g : G → ℝ} {x : G}
    (h : ∀ a ∈ s, f (x * a) ≤ g (x * a)) : average s f x ≤ average s g x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

private theorem avg_nonneg {f : G → ℝ} {x : G} (h : ∀ a ∈ s, 0 ≤ f (x * a)) :
    0 ≤ average s f x :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

private theorem avg_affine (hs : s.Nonempty) (c b : ℝ) (f : G → ℝ) (x : G) :
    average s (fun y => c + b * f y) x = c + b * average s f x := by
  have hd : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hs).ne'
  unfold average
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hd]

private noncomputable def survival (s : Finset G) (r : ℕ) : ℕ → G → ℝ
  | 0 => fun x => if wordLength s x < r then 1 else 0
  | n + 1 => fun x => if wordLength s x < r then average s (survival s r n) x else 0

private theorem survival_nonneg (r n : ℕ) (x : G) : 0 ≤ survival s r n x := by
  induction n generalizing x with
  | zero => simp only [survival]; split <;> norm_num
  | succ n ih =>
    simp only [survival]
    split
    · exact avg_nonneg (fun a _ => ih (x * a))
    · rfl

private theorem survival_zero_le_one (r : ℕ) (x : G) : survival s r 0 x ≤ 1 := by
  simp only [survival]
  split <;> norm_num

private theorem distance_translate (hs : s.Nonempty)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (n : ℕ) (x y : G) :
    meanDistance s n (x * y) ≤ (wordLength s x : ℝ) + meanDistance s n y := by
  induction n generalizing y with
  | zero =>
    simpa only [meanDistance, Nat.cast_add] using (Nat.cast_le (α := ℝ)).2
      (length_mul hgen x y)
  | succ n ih =>
    simp only [meanDistance]
    calc
      average s (meanDistance s n) (x * y) ≤
          average s (fun z => (wordLength s x : ℝ) + 1 * meanDistance s n z) y := by
        unfold average
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro a ha
        simpa only [mul_assoc, one_mul] using ih (y * a)
      _ = _ := by rw [avg_affine hs, one_mul]

-- The distance at the first exit is exactly r. After exiting, the remaining
-- displacement has mean at most M, the largest mean at earlier times.
private theorem distance_le_exit (hs : s.Nonempty)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    {r N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hmax : ∀ n ≤ N, meanDistance s n (1 : G) ≤ M) :
    ∀ n ≤ N, ∀ x : G, wordLength s x ≤ r →
      meanDistance s n x ≤ r + (1 - survival s r n x) * M := by
  intro n
  induction n with
  | zero =>
    intro hn x hx
    have hx' : (wordLength s x : ℝ) ≤ r := by exact_mod_cast hx
    simp only [meanDistance, survival]
    split <;> linarith
  | succ n ih =>
    intro hn x hx
    by_cases hi : wordLength s x < r
    · simp only [meanDistance, survival, if_pos hi]
      calc
        average s (meanDistance s n) x ≤
            average s (fun y => (r : ℝ) + M + (-M) * survival s r n y) x := by
          apply avg_mono
          intro a ha
          have hnext := length_mul hgen x a
          have ha' := length_generator ha
          have h := ih (by omega) (x * a) (by omega)
          linarith
        _ = _ := by rw [avg_affine hs]; ring
    · simp only [survival, if_neg hi]
      have h := distance_translate hs hgen (n + 1) x 1
      rw [mul_one] at h
      have hx' : (wordLength s x : ℝ) ≤ r := by exact_mod_cast hx
      linarith [hmax (n + 1) hn]

private theorem survival_translate
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (hsymm : ∀ a ∈ s, a⁻¹ ∈ s)
    {r : ℕ} {x : G} (hx : wordLength s x < r) (n : ℕ) (y : G) :
    survival s r n (x * y) ≤ survival s (2 * r) n y := by
  have hinside (z : G) (h : wordLength s (x * z) < r) : wordLength s z < 2 * r := by
    have hz := length_mul hgen x⁻¹ (x * z)
    rw [inv_mul_cancel_left] at hz
    have hi := length_inv_le hgen hsymm x
    omega
  induction n generalizing y with
  | zero =>
    simp only [survival]
    split
    · rename_i h
      rw [if_pos (hinside y h)]
    · split <;> norm_num
  | succ n ih =>
    simp only [survival]
    split
    · rename_i h
      rw [if_pos (hinside y h)]
      unfold average
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro a ha
      simpa only [mul_assoc] using ih (y * a)
    · split
      · exact avg_nonneg (fun a _ => survival_nonneg _ _ _)
      · rfl

private theorem truncated_add_bound (hs : s.Nonempty) {r m : ℕ} {C : ℝ}
    (h : ∀ x : G, truncatedTime s r m x ≤ C * survival s r 0 x)
    (n : ℕ) (x : G) :
    truncatedTime s r (m + n) x ≤ (n : ℝ) * survival s r 0 x + C * survival s r n x := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    simp only [Nat.add_succ, truncatedTime, survival]
    by_cases hi : wordLength s x < r
    · simp only [if_pos hi]
      have hmean :
          average s (truncatedTime s r (m + n)) x ≤
            average s (fun y => (n : ℝ) + C * survival s r n y) x := by
        apply avg_mono
        intro a ha
        have hfirst : (n : ℝ) * survival s r 0 (x * a) ≤ n := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (survival_zero_le_one r (x * a)) (Nat.cast_nonneg n)
        linarith [ih (x * a)]
      rw [avg_affine hs] at hmean
      simp only [Nat.cast_succ, mul_one]
      change 1 + average s (truncatedTime s r (m + n)) x ≤
        (n : ℝ) + 1 + C * average s (survival s r n) x
      linarith only [hmean]
    · simp [hi]

private theorem hitting_le_of_survival (hs : s.Nonempty) {r n : ℕ} (hn : 0 < n)
    (h : ∀ x : G, survival s r n x ≤ (1 / 2 : ℝ) * survival s r 0 x) :
    meanHittingTime s r ≤ ENNReal.ofReal (2 * (n : ℝ)) := by
  have htrunc (m : ℕ) (x : G) : truncatedTime s r m x ≤ (2 * (n : ℝ)) * survival s r 0 x := by
    induction m using Nat.strong_induction_on generalizing x with
    | h m ih =>
      by_cases hm : m ≤ n
      · have hu := truncated_add_bound hs (r := r) (m := 0) (C := 0) (by simp [truncatedTime]) m x
        have hle : (m : ℝ) ≤ n := by exact_mod_cast hm
        have hnonneg : 0 ≤ survival s r 0 x := survival_nonneg r 0 x
        have hmul := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 2 * (n : ℝ) by linarith) hnonneg
        exact (by simpa using hu : truncatedTime s r m x ≤ (m : ℝ) * survival s r 0 x).trans hmul
      · have hsub : m - n < m := by omega
        have heq : m - n + n = m := by omega
        have hu := truncated_add_bound hs (r := r) (m := m - n) (C := 2 * (n : ℝ))
          (fun y => ih (m - n) hsub y) n x
        rw [heq] at hu
        have hmul := mul_le_mul_of_nonneg_left (h x) (show 0 ≤ 2 * (n : ℝ) by positivity)
        linarith
  unfold meanHittingTime
  refine iSup_le fun m => ENNReal.ofReal_le_ofReal ?_
  calc
    truncatedTime s r m (1 : G) ≤ (2 * (n : ℝ)) * survival s r 0 1 := htrunc m 1
    _ ≤ 2 * (n : ℝ) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (survival_zero_le_one r (1 : G)) (by positivity : 0 ≤ 2 * (n : ℝ))

private theorem hitting_le_of_distance (hs : s.Nonempty)
    (hgen : ∀ x : G, ∃ w : List G, (∀ a ∈ w, a ∈ s) ∧ w.prod = x)
    (hsymm : ∀ a ∈ s, a⁻¹ ∈ s) {r N : ℕ}
    (hfast : 4 * (r : ℝ) < meanDistance s N (1 : G)) :
    meanHittingTime s r ≤ ENNReal.ofReal (2 * (N : ℝ)) := by
  let times := Finset.range (N + 1)
  have ht : times.Nonempty := ⟨0, by simp [times]⟩
  let M := times.sup' ht (fun n => meanDistance s n (1 : G))
  have hm (n : ℕ) (hn : n ≤ N) : meanDistance s n (1 : G) ≤ M := by
    have hmem : n ∈ times := Finset.mem_range.2 (Nat.lt_succ_of_le hn)
    exact Finset.le_sup' (fun k : ℕ => meanDistance s k (1 : G)) hmem
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup' ht (fun n => meanDistance s n (1 : G))
  have hm_le : m ≤ N := by simpa [times] using hm_mem
  have hMpos : 0 < M := by linarith [hm N le_rfl, Nat.cast_nonneg (α := ℝ) r]
  have hm_pos : 0 < m := by
    by_contra! h
    have he : m = 0 := by omega
    change M = meanDistance s m 1 at hm_eq
    simp only [he, meanDistance, length_one, Nat.cast_zero] at hm_eq
    linarith
  have hbound : M ≤ ((2 * r : ℕ) : ℝ) + (1 - survival s (2 * r) m (1 : G)) * M := by
    have h := distance_le_exit hs hgen hMpos.le hm m hm_le (1 : G)
      (by rw [length_one]; exact Nat.zero_le _ : wordLength s (1 : G) ≤ 2 * r)
    change M = meanDistance s m 1 at hm_eq
    rwa [← hm_eq] at h
  have hhalf : survival s (2 * r) m (1 : G) ≤ 1 / 2 := by
    have hx : (4 * (r : ℝ)) < M := hfast.trans_le (hm N le_rfl)
    push_cast at hbound
    by_contra! h
    have := mul_pos (show 0 < survival s (2 * r) m (1 : G) - 1 / 2 by linarith) hMpos
    nlinarith
  have huniform (x : G) : survival s r m x ≤ (1 / 2 : ℝ) * survival s r 0 x := by
    by_cases hx : wordLength s x < r
    · have hz := survival_translate hgen hsymm hx m (1 : G)
      rw [mul_one] at hz
      simpa [survival, hx] using hz.trans hhalf
    · have hm' : m = (m - 1) + 1 := by omega
      rw [hm']
      simp [survival, hx]
  exact (hitting_le_of_survival hs hm_pos huniform).trans
    (ENNReal.ofReal_le_ofReal (by exact_mod_cast (Nat.mul_le_mul_left 2 hm_le)))

end OMA.P_mo_496063

open OMA.S_mo_496063 OMA.P_mo_496063

theorem OMA.solution : type_of% @OMA.S_mo_496063.main := by
  intro G _ _ s hs _ hsymm hgen β hβ hgrowth
  obtain ⟨c, _, hc, _, N, hgrowth⟩ := hgrowth
  let D : ℝ := (5 / c) ^ (1 / β)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨2 * ((N : ℝ) + D + 1), by positivity, 1, ?_⟩
  intro r hr
  let u : ℝ := (r : ℝ) ^ (1 / β)
  have hru : 1 ≤ u := by
    have hle : (1 : ℝ) ≤ r := by exact_mod_cast hr
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hle (by positivity : 0 ≤ 1 / β)
  let t : ℝ := D * u
  have ht : 0 ≤ t := mul_nonneg hD.le (zero_le_one.trans hru)
  let n : ℕ := max N ⌈t⌉₊
  have hn : N ≤ n := le_max_left _ _
  have htn : t ≤ (n : ℝ) :=
    (Nat.le_ceil t).trans (by exact_mod_cast (le_max_right N ⌈t⌉₊))
  have hp : t ^ β ≤ (n : ℝ) ^ β := Real.rpow_le_rpow ht htn hβ.le
  have htp : t ^ β = (5 / c) * (r : ℝ) := by
    dsimp [t, D, u]
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [one_div, Real.rpow_inv_rpow (by positivity) hβ.ne', Real.rpow_inv_rpow (by positivity) hβ.ne']
  have hfast : 4 * (r : ℝ) < meanDistance s n (1 : G) := by
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hh := mul_le_mul_of_nonneg_left hp hc.le
    rw [htp] at hh
    have hcancel : c * (5 / c * (r : ℝ)) = 5 * (r : ℝ) := by field_simp
    rw [hcancel] at hh
    linarith [(hgrowth n hn).1]
  have htime := hitting_le_of_distance hs hgen hsymm hfast
  refine htime.trans (ENNReal.ofReal_le_ofReal ?_)
  have hceil := (Nat.ceil_lt_add_one ht).le
  have hnle : (n : ℝ) ≤ (N : ℝ) + t + 1 := by
    dsimp [n]
    rw [Nat.cast_max]
    apply max_le
    · linarith
    · linarith
  have hcomp := mul_le_mul_of_nonneg_left hru (show 0 ≤ (N : ℝ) + 1 by positivity)
  dsimp [t] at hnle
  change 2 * (n : ℝ) ≤ 2 * ((N : ℝ) + D + 1) * u
  nlinarith
