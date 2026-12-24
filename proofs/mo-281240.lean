import OMAStatements.S_mo_281240
import Mathlib

open OMA.S_mo_281240

namespace OMA.P_mo_281240

open Filter Topology Finset

lemma ps_eq (x : ℕ → ℝ) (n : ℕ) : partialSum x n = ∑ i ∈ range n, x i := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp [partialSum, Finset.sum_range_succ, ih]

lemma hss_iff (x : ℕ → ℝ) (s : ℝ) :
    HasSeriesSum x s ↔ Tendsto (fun n => ∑ i ∈ range n, x i) atTop (𝓝 s) := by
  rw [Metric.tendsto_atTop]
  simp only [HasSeriesSum, ps_eq, Real.dist_eq, gt_iff_lt, ge_iff_le]

lemma psum_le {x : ℕ → ℝ} (hpos : ∀ n, 0 < x n) {s : ℝ} (hs : HasSeriesSum x s) (m : ℕ) :
    ∑ i ∈ range m, x i ≤ s :=
  ge_of_tendsto ((hss_iff x s).1 hs) (Filter.eventually_atTop.2 ⟨m, fun n hn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i _ _ => (hpos i).le)⟩)

lemma psum_lt {x : ℕ → ℝ} (hpos : ∀ n, 0 < x n) {s : ℝ} (hs : HasSeriesSum x s) (m : ℕ) :
    ∑ i ∈ range m, x i < s := by
  have h := psum_le hpos hs (m + 1)
  rw [Finset.sum_range_succ] at h
  linarith [hpos m]

lemma hss_div {x : ℕ → ℝ} {s : ℝ} (c : ℝ) (hs : HasSeriesSum x s) :
    HasSeriesSum (fun n => x n / c) (s / c) := by
  rw [hss_iff] at *
  simpa [Finset.sum_div] using hs.div_const c

lemma hss_mul {x : ℕ → ℝ} {s : ℝ} (c : ℝ) (hs : HasSeriesSum x s) :
    HasSeriesSum (fun n => c * x n) (c * s) := by
  rw [hss_iff] at *
  simpa [Finset.mul_sum] using hs.const_mul c

/-! ### Playing two strategies against each other -/

noncomputable def stepI (s1 : Strategy1) (k : ℕ) (h : Fin (2 * k + 2) → ℝ) : ℝ :=
  if hp : (∀ i, 0 < h i) ∧ (∀ i : Fin (2 * k + 1), h i.succ < h i.castSucc) then
    (s1.next k h hp.1 hp.2).1 else 1

noncomputable def stepII (s2 : Strategy2) (k : ℕ) (h : Fin (2 * k + 1) → ℝ) : ℝ :=
  if hp : (∀ i, 0 < h i) ∧ (∀ i : Fin (2 * k), h i.succ < h i.castSucc) then
    (s2.next k h hp.1 hp.2).1 else 1

noncomputable def step (s1 : Strategy1) (s2 : Strategy2) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => s1.first.1
  | n + 1, y => if n % 2 = 0 then stepII s2 (n / 2) (fun i => y i.val)
      else stepI s1 (n / 2) (fun i => y i.val)

noncomputable def pre (s1 : Strategy1) (s2 : Strategy2) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i => if i < n then pre s1 s2 n i else step s1 s2 n (pre s1 s2 n)

noncomputable def play (s1 : Strategy1) (s2 : Strategy2) (n : ℕ) : ℝ :=
  step s1 s2 n (pre s1 s2 n)

lemma pre_eq (s1 : Strategy1) (s2 : Strategy2) : ∀ n i, i < n → pre s1 s2 n i = play s1 s2 i := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    simp only [pre]
    split_ifs with h
    · exact ih i h
    · have : i = n := by omega
      subst this
      rfl

lemma step_congr (s1 : Strategy1) (s2 : Strategy2) :
    ∀ n (y z : ℕ → ℝ), (∀ i < n, y i = z i) → step s1 s2 n y = step s1 s2 n z
  | 0, _, _, _ => rfl
  | n + 1, y, z, h => by
    simp only [step]
    split_ifs with hn
    · congr 1; funext i; exact h _ (by have := i.isLt; omega)
    · congr 1; funext i; exact h _ (by have := i.isLt; omega)

lemma play_eq (s1 : Strategy1) (s2 : Strategy2) (n : ℕ) :
    play s1 s2 n = step s1 s2 n (play s1 s2) :=
  step_congr s1 s2 n _ _ (fun i hi => pre_eq s1 s2 n i hi)

lemma step_spec (s1 : Strategy1) (s2 : Strategy2) (n : ℕ) (y : ℕ → ℝ)
    (h1 : ∀ i < n + 1, 0 < y i) (h2 : ∀ i, i + 1 < n + 1 → y (i + 1) < y i) :
    0 < step s1 s2 (n + 1) y ∧ step s1 s2 (n + 1) y < y n := by
  simp only [step]
  split_ifs with hn
  · unfold stepII
    split_ifs with hp
    · have hv := (s2.next (n / 2) (fun i : Fin (2 * (n / 2) + 1) => y i.val) hp.1 hp.2).2
      refine ⟨hv.1, hv.2.trans_eq ?_⟩
      show y (2 * (n / 2)) = y n
      congr 1; omega
    · exact (hp ⟨fun i => h1 _ (by have := i.isLt; omega),
        fun i => h2 _ (by have := i.isLt; omega)⟩).elim
  · unfold stepI
    split_ifs with hp
    · have hv := (s1.next (n / 2) (fun i : Fin (2 * (n / 2) + 2) => y i.val) hp.1 hp.2).2
      refine ⟨hv.1, hv.2.trans_eq ?_⟩
      show y (2 * (n / 2) + 1) = y n
      congr 1; omega
    · exact (hp ⟨fun i => h1 _ (by have := i.isLt; omega),
        fun i => h2 _ (by have := i.isLt; omega)⟩).elim

lemma play_legal (s1 : Strategy1) (s2 : Strategy2) : IsLegalPlay (play s1 s2) := by
  have key : ∀ n, 0 < play s1 s2 n ∧ ∀ m, n = m + 1 → play s1 s2 n < play s1 s2 m := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · exact ⟨s1.first.2, fun m hm => by omega⟩
      · rw [play_eq]
        obtain ⟨hA, hB⟩ := step_spec s1 s2 n (play s1 s2) (fun i hi => (ih i hi).1)
          (fun i hi => (ih (i + 1) hi).2 i rfl)
        refine ⟨hA, fun m hm => ?_⟩
        have : m = n := by omega
        subst this
        exact hB
  exact ⟨fun n => (key n).1, fun n => (key (n + 1)).2 n rfl⟩

lemma play_f1 (s1 : Strategy1) (s2 : Strategy2) :
    FollowsS1 s1 (play s1 s2) (play_legal s1 s2) := by
  refine ⟨rfl, fun k => ?_⟩
  have e1 : step s1 s2 (2 * k + 1 + 1) (play s1 s2) =
      stepI s1 ((2 * k + 1) / 2) (fun i => play s1 s2 i.val) := by
    simp only [step]
    rw [if_neg (show ¬ ((2 * k + 1) % 2 = 0) by omega)]
  have e3 : ∀ k', k' = k → stepI s1 k' (fun i => play s1 s2 i.val) =
      stepI s1 k (fun i => play s1 s2 i.val) := by
    rintro k' rfl; rfl
  calc play s1 s2 (2 * k + 2) = step s1 s2 (2 * k + 1 + 1) (play s1 s2) := play_eq s1 s2 _
    _ = stepI s1 ((2 * k + 1) / 2) (fun i => play s1 s2 i.val) := e1
    _ = stepI s1 k (fun i => play s1 s2 i.val) := e3 _ (by omega)
    _ = _ := by
      unfold stepI
      split_ifs with hp
      · rfl
      · exact (hp ⟨fun i => (play_legal s1 s2).1 _, fun i => (play_legal s1 s2).2 _⟩).elim

lemma play_f2 (s1 : Strategy1) (s2 : Strategy2) :
    FollowsS2 s2 (play s1 s2) (play_legal s1 s2) := by
  intro k
  have e1 : step s1 s2 (2 * k + 1) (play s1 s2) =
      stepII s2 ((2 * k) / 2) (fun i => play s1 s2 i.val) := by
    simp only [step]
    rw [if_pos (show (2 * k) % 2 = 0 by omega)]
  have e3 : ∀ k', k' = k → stepII s2 k' (fun i => play s1 s2 i.val) =
      stepII s2 k (fun i => play s1 s2 i.val) := by
    rintro k' rfl; rfl
  calc play s1 s2 (2 * k + 1) = step s1 s2 (2 * k + 1) (play s1 s2) := play_eq s1 s2 _
    _ = stepII s2 ((2 * k) / 2) (fun i => play s1 s2 i.val) := e1
    _ = stepII s2 k (fun i => play s1 s2 i.val) := e3 _ (by omega)
    _ = _ := by
      unfold stepII
      split_ifs with hp
      · rfl
      · exact (hp ⟨fun i => (play_legal s1 s2).1 _, fun i => (play_legal s1 s2).2 _⟩).elim

lemma excl (A : ℝ → Prop) : ¬ (Player1Wins A ∧ Player2Wins A) := by
  rintro ⟨⟨s1, h1⟩, ⟨s2, h2⟩⟩
  obtain ⟨s, hs, hA⟩ := h1 _ _ (play_f1 s1 s2)
  exact h2 _ _ (play_f2 s1 s2) s hs hA

noncomputable def s2triv : Strategy2 where
  next := fun k h hp _ => ⟨h (Fin.last _) / 2, half_pos (hp _), half_lt_self (hp _)⟩

lemma pos_of_win (A : ℝ → Prop) (h : Player1Wins A) : ∃ r : ℝ, 0 < r ∧ A r := by
  obtain ⟨s1, h1⟩ := h
  obtain ⟨s, hs, hA⟩ := h1 _ _ (play_f1 s1 s2triv)
  have hp := (play_legal s1 s2triv).1
  have := psum_lt hp hs 1
  simp only [Finset.sum_range_one] at this
  exact ⟨s, lt_trans (hp 0) this, hA⟩

lemma mono1 {A B : ℝ → Prop} (hAB : ∀ r, A r → B r) : Player1Wins A → Player1Wins B := by
  rintro ⟨s1, h⟩
  exact ⟨s1, fun x hl hf => by
    obtain ⟨s, hs, hA⟩ := h x hl hf
    exact ⟨s, hs, hAB s hA⟩⟩

lemma mono2 {A B : ℝ → Prop} (hAB : ∀ r, A r → B r) : Player2Wins B → Player2Wins A := by
  rintro ⟨s2, h⟩
  exact ⟨s2, fun x hl hf s hs hA => h x hl hf s hs (hAB s hA)⟩

/-! ### Scaling -/

noncomputable def scaleS1 (c : ℝ) (hc : 0 < c) (s1 : Strategy1) : Strategy1 where
  first := ⟨c * s1.first.1, mul_pos hc s1.first.2⟩
  next := fun k hh hp hl =>
    ⟨c * (s1.next k (fun i => hh i / c) (fun i => div_pos (hp i) hc)
      (fun i => div_lt_div_of_pos_right (hl i) hc)).1,
     mul_pos hc (s1.next k (fun i => hh i / c) (fun i => div_pos (hp i) hc)
      (fun i => div_lt_div_of_pos_right (hl i) hc)).2.1, by
      have h2 := (s1.next k (fun i => hh i / c) (fun i => div_pos (hp i) hc)
        (fun i => div_lt_div_of_pos_right (hl i) hc)).2.2
      have h3 : _ < hh (Fin.last (2 * k + 1)) / c := h2
      rw [lt_div_iff₀ hc] at h3
      rw [mul_comm]; exact h3⟩

noncomputable def scaleS2 (c : ℝ) (hc : 0 < c) (s2 : Strategy2) : Strategy2 where
  next := fun k hh hp hl =>
    ⟨c * (s2.next k (fun i => hh i / c) (fun i => div_pos (hp i) hc)
      (fun i => div_lt_div_of_pos_right (hl i) hc)).1,
     mul_pos hc (s2.next k (fun i => hh i / c) (fun i => div_pos (hp i) hc)
      (fun i => div_lt_div_of_pos_right (hl i) hc)).2.1, by
      have h2 := (s2.next k (fun i => hh i / c) (fun i => div_pos (hp i) hc)
        (fun i => div_lt_div_of_pos_right (hl i) hc)).2.2
      have h3 : _ < hh (Fin.last (2 * k)) / c := h2
      rw [lt_div_iff₀ hc] at h3
      rw [mul_comm]; exact h3⟩

lemma scale1 (c : ℝ) (hc : 0 < c) (A : ℝ → Prop) (h : Player1Wins A) :
    Player1Wins (fun r => A (r / c)) := by
  obtain ⟨s1, h⟩ := h
  refine ⟨scaleS1 c hc s1, fun x hl hf => ?_⟩
  have hly : IsLegalPlay (fun n => x n / c) :=
    ⟨fun n => div_pos (hl.1 n) hc, fun n => div_lt_div_of_pos_right (hl.2 n) hc⟩
  have hfy : FollowsS1 s1 (fun n => x n / c) hly := by
    refine ⟨?_, fun k => ?_⟩
    · show x 0 / c = _
      rw [hf.1]
      exact mul_div_cancel_left₀ _ hc.ne'
    · show x (2 * k + 2) / c = _
      rw [hf.2 k]
      exact mul_div_cancel_left₀ _ hc.ne'
  obtain ⟨s, hs, hA⟩ := h _ hly hfy
  refine ⟨c * s, ?_, ?_⟩
  · have := hss_mul c hs
    have e : (fun n => c * (x n / c)) = x := by
      funext n; field_simp
    rw [e] at this
    exact this
  · show A (c * s / c)
    rwa [mul_div_cancel_left₀ s hc.ne']

lemma scale2 (c : ℝ) (hc : 0 < c) (A : ℝ → Prop) (h : Player2Wins A) :
    Player2Wins (fun r => A (r / c)) := by
  obtain ⟨s2, h⟩ := h
  refine ⟨scaleS2 c hc s2, fun x hl hf s hs hA => ?_⟩
  have hly : IsLegalPlay (fun n => x n / c) :=
    ⟨fun n => div_pos (hl.1 n) hc, fun n => div_lt_div_of_pos_right (hl.2 n) hc⟩
  have hfy : FollowsS2 s2 (fun n => x n / c) hly := by
    intro k
    show x (2 * k + 1) / c = _
    rw [hf k]
    exact mul_div_cancel_left₀ _ hc.ne'
  exact h _ hly hfy (s / c) (hss_div c hs) hA

lemma scale_iff (c : ℝ) (hc : 0 < c) (A : ℝ → Prop) :
    (Player1Wins (fun r => A (r / c)) ↔ Player1Wins A) ∧
    (Player2Wins (fun r => A (r / c)) ↔ Player2Wins A) := by
  have hc0 : c ≠ 0 := hc.ne'
  have key : ∀ r, A r = A (r / c⁻¹ / c) := by
    intro r; congr 1; field_simp
  have e : A = fun r => A (r / c⁻¹ / c) := funext key
  refine ⟨⟨fun h => ?_, scale1 c hc A⟩, ⟨fun h => ?_, scale2 c hc A⟩⟩
  · rw [e]; exact scale1 c⁻¹ (inv_pos.2 hc) _ h
  · rw [e]; exact scale2 c⁻¹ (inv_pos.2 hc) _ h

/-! ### Player I strategies -/

noncomputable def IS (f : ℝ) (hf : 0 < f) (E : ℝ → ℝ) : Strategy1 where
  first := ⟨f, hf⟩
  next := fun k h hp _ =>
    ⟨if 0 < E (h ⟨1, by omega⟩) then min (h (Fin.last _) / 2) (E (h ⟨1, by omega⟩) / 2 ^ (k + 3))
      else h (Fin.last _) / 2, by
      have := hp (Fin.last (2 * k + 1))
      split_ifs with he
      · exact ⟨lt_min (by linarith) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      · exact ⟨by linarith, by linarith⟩⟩

lemma IS_spec (f : ℝ) (hf : 0 < f) (E : ℝ → ℝ) (x : ℕ → ℝ) (hleg : IsLegalPlay x)
    (hfo : FollowsS1 (IS f hf E) x hleg) (he : 0 < E (x 1)) :
    ∃ s, HasSeriesSum x s ∧ x 0 + x 1 < s ∧ s ≤ x 0 + x 1 + E (x 1) / 2 := by
  have hpos := hleg.1
  have hdec := hleg.2
  have hmove : ∀ k, x (2 * k + 2) ≤ E (x 1) / 2 ^ (k + 3) := by
    intro k
    rw [hfo.2 k]
    show (if 0 < E (x 1) then min (x (2 * k + 1) / 2) (E (x 1) / 2 ^ (k + 3))
      else x (2 * k + 1) / 2) ≤ _
    rw [if_pos he]
    exact min_le_right _ _
  have hpart : ∀ k, ∑ i ∈ range (2 * k + 2), x i ≤
      x 0 + x 1 + E (x 1) / 2 - E (x 1) / 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num [Finset.sum_range_succ]
    | succ k ih =>
      rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have h1 := hmove k
      have h2 := hdec (2 * k + 2)
      have h3 : E (x 1) / 2 ^ (k + 3) = E (x 1) / 2 ^ (k + 1) / 4 := by ring
      have h4 : E (x 1) / 2 ^ (k + 1 + 1) = E (x 1) / 2 ^ (k + 1) / 2 := by ring
      rw [h4]
      linarith
  have hb : ∀ n, ∑ i ∈ range n, x i ≤ x 0 + x 1 + E (x 1) / 2 := by
    intro n
    have h1 : ∑ i ∈ range n, x i ≤ ∑ i ∈ range (2 * n + 2), x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => (hpos i).le)
    have h2 := hpart n
    have h3 : 0 < E (x 1) / 2 ^ (n + 1) := by positivity
    linarith
  have hsum : Summable x := summable_of_sum_range_le (fun n => (hpos n).le) hb
  have hs : HasSeriesSum x (∑' n, x n) := (hss_iff _ _).2 hsum.hasSum.tendsto_sum_nat
  refine ⟨∑' n, x n, hs, ?_, Real.tsum_le_of_sum_range_le (fun n => (hpos n).le) hb⟩
  have := psum_lt hpos hs 2
  simpa [Finset.sum_range_succ] using this

lemma I_int (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (h2 : 2 * a ≤ b) :
    Player1Wins (fun r => a < r ∧ r < b) := by
  have hb : 0 < b / 2 := by linarith
  refine ⟨IS (b / 2) hb (fun t => b / 2 - t), fun x hleg hfo => ?_⟩
  have hx0 : x 0 = b / 2 := hfo.1
  have hx1 : x 1 < x 0 := hleg.2 0
  obtain ⟨s, hs, h1, h3⟩ := IS_spec _ hb _ x hleg hfo (by show 0 < b / 2 - x 1; linarith)
  refine ⟨s, hs, ?_, ?_⟩
  · linarith [hleg.1 1]
  · have : s ≤ x 0 + x 1 + (b / 2 - x 1) / 2 := h3
    linarith

lemma I_ray (a : ℝ) (ha : 0 ≤ a) : Player1Wins (fun r => a < r) := by
  have hb : 0 < a + 1 := by linarith
  refine ⟨IS (a + 1) hb (fun _ => 1), fun x hleg hfo => ?_⟩
  have hx0 : x 0 = a + 1 := hfo.1
  obtain ⟨s, hs, h1, _⟩ := IS_spec _ hb _ x hleg hfo (by show (0:ℝ) < 1; norm_num)
  exact ⟨s, hs, by linarith [hleg.1 1]⟩

/-! ### Player II strategies -/

noncomputable def IIs (η : ℝ → ℝ) : Strategy2 where
  next := fun k h hp _ =>
    ⟨if 0 < η (h ⟨0, by omega⟩) then min (h (Fin.last _) / 2) (η (h ⟨0, by omega⟩) / 2 ^ (k + 3))
      else h (Fin.last _) / 2, by
      have := hp (Fin.last (2 * k))
      split_ifs with he
      · exact ⟨lt_min (by linarith) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      · exact ⟨by linarith, by linarith⟩⟩

lemma IIs_spec (η : ℝ → ℝ) (x : ℕ → ℝ) (hleg : IsLegalPlay x)
    (hfo : FollowsS2 (IIs η) x hleg) (he : 0 < η (x 0)) (s : ℝ) (hs : HasSeriesSum x s) :
    x 0 < s ∧ s ≤ x 0 + η (x 0) / 2 := by
  have hpos := hleg.1
  have hdec := hleg.2
  have hmove : ∀ k, x (2 * k + 1) ≤ η (x 0) / 2 ^ (k + 3) := by
    intro k
    rw [hfo k]
    show (if 0 < η (x 0) then min (x (2 * k) / 2) (η (x 0) / 2 ^ (k + 3))
      else x (2 * k) / 2) ≤ _
    rw [if_pos he]
    exact min_le_right _ _
  have hpart : ∀ k, ∑ i ∈ range (2 * k + 1), x i ≤
      x 0 + η (x 0) / 2 - η (x 0) / 2 ^ (k + 1) := by
    intro k
    induction k with
    | zero => norm_num [Finset.sum_range_succ]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have h1 := hmove k
      have h2 := hdec (2 * k + 1)
      have h3 : η (x 0) / 2 ^ (k + 3) = η (x 0) / 2 ^ (k + 1) / 4 := by ring
      have h4 : η (x 0) / 2 ^ (k + 1 + 1) = η (x 0) / 2 ^ (k + 1) / 2 := by ring
      rw [h4]
      linarith
  have hb : ∀ n, ∑ i ∈ range n, x i ≤ x 0 + η (x 0) / 2 := by
    intro n
    have h1 : ∑ i ∈ range n, x i ≤ ∑ i ∈ range (2 * n + 1), x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => (hpos i).le)
    have h2 := hpart n
    have h3 : 0 < η (x 0) / 2 ^ (n + 1) := by positivity
    linarith
  refine ⟨?_, le_of_tendsto' ((hss_iff _ _).1 hs) hb⟩
  have := psum_lt hpos hs 1
  simpa using this

noncomputable def IIc (t : ℝ) : Strategy2 where
  next := fun k h hp _ =>
    ⟨if 0 < t ∧ t < h (Fin.last _) then t else h (Fin.last _) / 2, by
      have := hp (Fin.last (2 * k))
      split_ifs with ht
      · exact ht
      · exact ⟨by linarith, by linarith⟩⟩

lemma IIc_spec (t : ℝ) (x : ℕ → ℝ) (hleg : IsLegalPlay x)
    (hfo : FollowsS2 (IIc t) x hleg) (ht : 0 < t) (htx : t < x 0) : x 1 = t := by
  show x (2 * 0 + 1) = t
  rw [hfo 0]
  show (if 0 < t ∧ t < x (2 * 0) then t else x (2 * 0) / 2) = t
  rw [if_pos ⟨ht, htx⟩]

noncomputable def IIite (P : ℝ → Prop) [DecidablePred P] (sA sB : Strategy2) : Strategy2 where
  next := fun k h hp hl => if P (h ⟨0, by omega⟩) then sA.next k h hp hl else sB.next k h hp hl

lemma IIite_follows (P : ℝ → Prop) [DecidablePred P] (sA sB : Strategy2) (x : ℕ → ℝ)
    (hleg : IsLegalPlay x) (hfo : FollowsS2 (IIite P sA sB) x hleg) :
    (P (x 0) → FollowsS2 sA x hleg) ∧ (¬ P (x 0) → FollowsS2 sB x hleg) := by
  constructor
  · intro hP k
    rw [hfo k]
    show (if P (x 0) then sA.next k _ _ _ else sB.next k _ _ _).1 = _
    rw [if_pos hP]
  · intro hP k
    rw [hfo k]
    show (if P (x 0) then sA.next k _ _ _ else sB.next k _ _ _).1 = _
    rw [if_neg hP]

lemma II_int (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (h2 : b < 2 * a) :
    Player2Wins (fun r => a < r ∧ r < b) := by
  refine ⟨IIite (fun t => t < a) (IIs (fun t => a - t)) (IIc (b / 2)), ?_⟩
  intro x hleg hfo s hs ⟨has, hsb⟩
  obtain ⟨hA, hB⟩ := IIite_follows _ _ _ x hleg hfo
  by_cases h0 : x 0 < a
  · have := IIs_spec _ x hleg (hA h0) (by show 0 < a - x 0; linarith) s hs
    have h5 : s ≤ x 0 + (a - x 0) / 2 := this.2
    linarith
  · have hx1 : x 1 = b / 2 := IIc_spec _ x hleg (hB h0) (by linarith) (by linarith)
    have := psum_lt hleg.1 hs 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    linarith

lemma gap_ex (F : List ℝ) (t : ℝ) : ∃ η > 0, ∀ f ∈ F, t < f → t + η ≤ f := by
  induction F with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons g F ih =>
    obtain ⟨η, hη, h⟩ := ih
    refine ⟨min η (if t < g then g - t else 1), lt_min hη (by split_ifs <;> linarith), ?_⟩
    intro f hf htf
    rcases List.mem_cons.1 hf with hfg | hf
    · rw [hfg, if_pos (hfg ▸ htf)]
      linarith [min_le_right η (g - t)]
    · linarith [h f hf htf, min_le_left η (if t < g then g - t else 1)]

noncomputable def gap (F : List ℝ) (t : ℝ) : ℝ := Classical.choose (gap_ex F t)

lemma II_fin (F : List ℝ) : Player2Wins (fun r => r ∈ F) := by
  refine ⟨IIs (gap F), ?_⟩
  intro x hleg hfo s hs hF
  have hg := Classical.choose_spec (gap_ex F (x 0))
  have hη : 0 < gap F (x 0) := hg.1
  obtain ⟨h1, h2⟩ := IIs_spec _ x hleg hfo hη s hs
  have := hg.2 s hF h1
  have : x 0 + gap F (x 0) ≤ s := this
  linarith

end OMA.P_mo_281240

open OMA.P_mo_281240 in
theorem OMA.solution : type_of% @OMA.S_mo_281240.main := by
  refine ⟨⟨excl, fun A B hAB => ⟨mono1 hAB, mono2 hAB⟩, pos_of_win, scale_iff⟩,
    ⟨fun a b ha hab => ⟨⟨fun h => ?_, I_int a b ha hab⟩, ⟨fun h => ?_, II_int a b ha hab⟩⟩, I_ray⟩,
    II_fin, ⟨?_, ?_, ?_⟩⟩
  · by_contra hc
    push_neg at hc
    exact excl _ ⟨h, II_int a b ha hab hc⟩
  · by_contra hc
    push_neg at hc
    exact excl _ ⟨I_int a b ha hab hc, h⟩
  · refine ⟨fun r => 0 < r ∧ r < 3, fun r => 2 < r ∧ r < 6,
      I_int 0 3 le_rfl (by norm_num) (by norm_num), I_int 2 6 (by norm_num) (by norm_num) (by norm_num),
      mono2 (B := fun r => 2 < r ∧ r < 3) (fun r h => ⟨h.2.1, h.1.2⟩)
        (II_int 2 3 (by norm_num) (by norm_num) (by norm_num))⟩
  · refine ⟨fun r => 2 < r ∧ r < 7 / 2, fun r => 3 < r ∧ r < 5,
      II_int 2 (7 / 2) (by norm_num) (by norm_num) (by norm_num),
      II_int 3 5 (by norm_num) (by norm_num) (by norm_num),
      mono1 (A := fun r => 2 < r ∧ r < 5) (fun r h => ?_)
        (I_int 2 5 (by norm_num) (by norm_num) (by norm_num))⟩
    by_cases hr : r < 7 / 2
    · exact Or.inl ⟨h.1, hr⟩
    · exact Or.inr ⟨by linarith, h.2⟩
  · refine ⟨fun r => 0 < r ∧ r < 1, 2, I_int 0 1 le_rfl (by norm_num) (by norm_num),
      mono2 (B := fun r => 2 < r ∧ r < 3) (fun r h => ⟨by linarith [h.1], by linarith [h.2]⟩)
        (II_int 2 3 (by norm_num) (by norm_num) (by norm_num))⟩
