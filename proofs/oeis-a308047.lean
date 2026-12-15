import OMAStatements.S_oeis_a308047
import Mathlib

namespace OMA.Aux308047

open OMA.S_oeis_a308047 DihedralGroup Finset

variable {n : ℕ}

lemma wl_le {S : Set (DihedralGroup n)} {g : DihedralGroup n} (w : List (DihedralGroup n))
    (hw : ∀ x ∈ w, x ∈ S) (hp : w.prod = g) : wordLength S g ≤ w.length :=
  Nat.sInf_le ⟨w, hw, hp, rfl⟩

lemma wl_spec {S : Set (DihedralGroup n)}
    (hS : ∀ g : DihedralGroup n, ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g)
    (g : DihedralGroup n) :
    ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g ∧ w.length = wordLength S g := by
  obtain ⟨w, hw, hp⟩ := hS g
  have h := Nat.sInf_mem (s := {k | ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧
    w.prod = g ∧ w.length = k}) ⟨w.length, w, hw, hp, rfl⟩
  exact h

lemma wl_one (S : Set (DihedralGroup n)) : wordLength S 1 = 0 := by
  have := wl_le (S := S) (g := 1) [] (by simp) (by simp)
  simpa using this

lemma wl_mul_left {S : Set (DihedralGroup n)}
    (hS : ∀ g : DihedralGroup n, ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g)
    {s : DihedralGroup n} (hs : s ∈ S) (g : DihedralGroup n) :
    wordLength S (s * g) ≤ wordLength S g + 1 := by
  obtain ⟨w, hw, hp, hl⟩ := wl_spec hS g
  have := wl_le (S := S) (g := s * g) (s :: w)
    (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      · exact hw x hx)
    (by simp [hp])
  simp only [List.length_cons] at this
  omega

lemma wl_mul_right {S : Set (DihedralGroup n)}
    (hS : ∀ g : DihedralGroup n, ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g)
    {t : DihedralGroup n} (ht : t ∈ S) (g : DihedralGroup n) :
    wordLength S (g * t) ≤ wordLength S g + 1 := by
  obtain ⟨w, hw, hp, hl⟩ := wl_spec hS g
  have := wl_le (S := S) (g := g * t) (w ++ [t])
    (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hw x hx
      · rw [List.mem_singleton.mp hx]; exact ht)
    (by simp [hp])
  simp only [List.length_append, List.length_singleton] at this
  omega

lemma exists_refl {S : Set (DihedralGroup n)}
    (hS : ∀ g : DihedralGroup n, ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g) :
    ∃ j : ZMod n, sr j ∈ S := by
  obtain ⟨w, hw, hp⟩ := hS (sr 0)
  by_contra hcon
  push Not at hcon
  have key : ∀ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) → ∃ i, w.prod = r i := by
    intro w
    induction w with
    | nil => intro _; exact ⟨0, by rw [List.prod_nil, one_def]⟩
    | cons a l ih =>
      intro h
      obtain ⟨i, hi⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      have ha := h a List.mem_cons_self
      cases a with
      | r k => exact ⟨k + i, by rw [List.prod_cons, hi, r_mul_r]⟩
      | sr k => exact absurd ha (hcon k)
  obtain ⟨i, hi⟩ := key w hw
  rw [hp] at hi
  cases hi

noncomputable def mu (S : Set (DihedralGroup n)) (t g : DihedralGroup n) : ℕ :=
  min (wordLength S g) (wordLength S (g * t))

lemma mu_mul {S : Set (DihedralGroup n)} {t : DihedralGroup n} (htt : t * t = 1)
    (g : DihedralGroup n) : mu S t (g * t) = mu S t g := by
  unfold mu
  rw [mul_assoc, htt, mul_one, min_comm]

lemma closure {S : Set (DihedralGroup n)}
    (hS : ∀ g : DihedralGroup n, ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g)
    {t : DihedralGroup n} (k : ℕ)
    (hk : ∀ g, mu S t g ≤ k + 1 → mu S t g ≤ k) : ∀ g, mu S t g ≤ k := by
  have key : ∀ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) → mu S t w.prod ≤ k := by
    intro w
    induction w with
    | nil =>
      intro _
      simp only [List.prod_nil, mu, wl_one]
      omega
    | cons a l ih =>
      intro h
      have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      have ha := h a List.mem_cons_self
      apply hk
      rw [List.prod_cons]
      unfold mu at hl ⊢
      rcases le_total (wordLength S l.prod) (wordLength S (l.prod * t)) with h1 | h1
      · rw [min_eq_left h1] at hl
        have := wl_mul_left hS ha l.prod
        omega
      · rw [min_eq_right h1] at hl
        have := wl_mul_left hS ha (l.prod * t)
        rw [← mul_assoc] at this
        omega
  intro g
  obtain ⟨w, hw, hp⟩ := hS g
  rw [← hp]
  exact key w hw

lemma count [NeZero n] {S : Set (DihedralGroup n)}
    (hS : ∀ g : DihedralGroup n, ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g)
    {t : DihedralGroup n} (htS : t ∈ S) (htt : t * t = 1) (ht1 : t ≠ 1) :
    ∀ k, min (2 * n) (2 * k + 2) ≤ (univ.filter (fun g => mu S t g ≤ k)).card := by
  classical
  intro k
  induction k with
  | zero =>
    have h1 : mu S t 1 ≤ 0 := by
      unfold mu; rw [wl_one]; omega
    have h2 : mu S t t ≤ 0 := by
      unfold mu; rw [htt, wl_one]; omega
    have hsub : ({1, t} : Finset (DihedralGroup n)) ⊆ univ.filter (fun g => mu S t g ≤ 0) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa using h1
      · simpa using h2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm ht1)] at hc
    omega
  | succ k ih =>
    by_cases hfull : ∀ g, mu S t g ≤ k
    · have : univ.filter (fun g => mu S t g ≤ k + 1) = univ := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.le_succ_of_le (hfull g)
      rw [this, Finset.card_univ, DihedralGroup.card]
      omega
    · have hex : ∃ g, mu S t g ≤ k + 1 ∧ ¬ mu S t g ≤ k := by
        by_contra hne
        push Not at hne
        exact hfull (closure hS k hne)
      obtain ⟨g, hg1, hg2⟩ := hex
      have hgt1 : mu S t (g * t) ≤ k + 1 := by rw [mu_mul htt]; exact hg1
      have hgt2 : ¬ mu S t (g * t) ≤ k := by rw [mu_mul htt]; exact hg2
      have hne : g * t ≠ g := by
        intro h
        apply ht1
        have := congrArg (fun x => g⁻¹ * x) h
        simpa using this
      have hsub : insert g (insert (g * t) (univ.filter (fun g => mu S t g ≤ k))) ⊆
          univ.filter (fun g => mu S t g ≤ k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | rfl | hx
        · exact hg1
        · exact hgt1
        · exact Nat.le_succ_of_le hx
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem] at hc
      · omega
      · simpa using hgt2
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        exact ⟨Ne.symm hne, hg2⟩

lemma abel {α : Type*} [Fintype α] (μ : α → ℕ) (φ : ℕ → ℝ) (hφ : ∀ k, φ (k + 1) ≤ φ k)
    (n : ℕ) (hcard : Fintype.card α = 2 * n)
    (hc : ∀ k, min (2 * n) (2 * k + 2) ≤ (univ.filter (fun a => μ a ≤ k)).card) :
    2 * ∑ j ∈ range n, φ j ≤ ∑ a, φ (μ a) := by
  classical
  rcases n with _ | n
  · have : (univ : Finset α) = ∅ := by
      rw [Finset.univ_eq_empty_iff]
      exact Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    simp [this]
  set C : ℕ → ℝ := fun k => ∑ a, if μ a ≤ k then (1 : ℝ) else 0 with hC
  set T : ℕ → ℝ := fun k => ∑ a, if μ a ≤ k then φ (μ a) else 0 with hT
  have hCcard : ∀ k, C k = ((univ.filter (fun a => μ a ≤ k)).card : ℝ) := by
    intro k
    rw [Finset.card_filter]
    push_cast
    rfl
  have hstep : ∀ k, T (k + 1) = T k + (C (k + 1) - C k) * φ (k + 1) := by
    intro k
    simp only [hT, hC, sub_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h1 : μ a ≤ k
    · simp [h1, show μ a ≤ k + 1 by omega]
    · by_cases h2 : μ a ≤ k + 1
      · have h3 : μ a = k + 1 := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]
  have hT0 : T 0 = C 0 * φ 0 := by
    simp only [hT, hC, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h1 : μ a ≤ 0
    · have : μ a = 0 := by omega
      simp [this]
    · simp [h1]
  have hCk : ∀ k, k ≤ n → (2 * k + 2 : ℝ) ≤ C k := by
    intro k hk
    have := hc k
    rw [hCcard]
    have h' : 2 * k + 2 ≤ (univ.filter (fun a => μ a ≤ k)).card := by omega
    exact_mod_cast h'
  have claim : ∀ k, k ≤ n →
      2 * ∑ j ∈ range (k + 1), φ j + (C k - (2 * k + 2)) * φ k ≤ T k := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hT0]
      simp
      ring_nf
      rfl
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hck := hCk k (by omega)
      rw [hstep, Finset.sum_range_succ]
      have hm : (C k - (2 * k + 2)) * φ (k + 1) ≤ (C k - (2 * k + 2)) * φ k :=
        mul_le_mul_of_nonneg_left (hφ k) (by linarith)
      push_cast
      nlinarith
  have hfin := claim n le_rfl
  have hall : ∀ a, μ a ≤ n := by
    have h1 := hc n
    have h2 : (univ.filter (fun a => μ a ≤ n)).card = (univ : Finset α).card := by
      apply le_antisymm (Finset.card_le_card (Finset.filter_subset _ _))
      rw [Finset.card_univ, hcard]
      omega
    have h3 := Finset.eq_univ_of_card _ (h2.trans Finset.card_univ)
    intro a
    have : a ∈ univ.filter (fun a => μ a ≤ n) := by rw [h3]; exact Finset.mem_univ a
    simpa using this
  have hTn : T n = ∑ a, φ (μ a) := by
    simp only [hT]
    exact Finset.sum_congr rfl (fun a _ => by simp [hall a])
  have hCn : C n = 2 * (n + 1) := by
    simp only [hC]
    rw [Finset.sum_congr rfl (fun a _ => by simp [hall a] : ∀ a ∈ (univ : Finset α),
      (if μ a ≤ n then (1 : ℝ) else 0) = 1)]
    simp [hcard]
  rw [hTn, hCn] at hfin
  push_cast at hfin ⊢
  nlinarith

end OMA.Aux308047

namespace OMA.Aux308047

open OMA.S_oeis_a308047 DihedralGroup Finset Real

noncomputable def phi (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 2)

noncomputable def hsum (n : ℕ) : ℝ := ∑ j ∈ range n, phi j

lemma phi_anti (k : ℕ) : phi (k + 1) ≤ phi k := by
  unfold phi
  push_cast
  have h1 : 1 / ((k : ℝ) + 1 + 1) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1 / ((k : ℝ) + 1 + 2) ≤ 1 / ((k : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

lemma H_lower [NeZero n] (S : Set (DihedralGroup n))
    (hS : ∀ g : DihedralGroup n, ∃ w : List (DihedralGroup n), (∀ x ∈ w, x ∈ S) ∧ w.prod = g) :
    hsum n ≤ groupHarmonic S := by
  classical
  obtain ⟨j, hj⟩ := exists_refl hS
  have htt : sr j * sr j = 1 := sr_mul_self j
  have ht1 : sr j ≠ (1 : DihedralGroup n) := by rw [one_def]; intro h; cases h
  have hpair : ∀ g : DihedralGroup n, phi (mu S (sr j) g) ≤
      1 / ((wordLength S g : ℝ) + 1) + 1 / ((wordLength S (g * sr j) : ℝ) + 1) := by
    intro g
    have ha := wl_mul_right hS hj g
    have hb := wl_mul_right hS hj (g * sr j)
    rw [mul_assoc, htt, mul_one] at hb
    unfold phi mu
    rcases le_total (wordLength S g) (wordLength S (g * sr j)) with h | h
    · rw [min_eq_left h]
      have : 1 / ((wordLength S g : ℝ) + 2) ≤ 1 / ((wordLength S (g * sr j) : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (wordLength S (g * sr j) : ℝ) ≤ wordLength S g + 1 := by exact_mod_cast ha
        linarith
      push_cast
      linarith
    · rw [min_eq_right h]
      have : 1 / ((wordLength S (g * sr j) : ℝ) + 2) ≤ 1 / ((wordLength S g : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : (wordLength S g : ℝ) ≤ wordLength S (g * sr j) + 1 := by exact_mod_cast hb
        linarith
      push_cast
      linarith
  have e : ∑ g : DihedralGroup n, 1 / ((wordLength S (g * sr j) : ℝ) + 1) =
      ∑ g : DihedralGroup n, 1 / ((wordLength S g : ℝ) + 1) :=
    Equiv.sum_comp (Equiv.mulRight (sr j)) (fun g => 1 / ((wordLength S g : ℝ) + 1))
  have hsum2 : ∑ g, phi (mu S (sr j) g) ≤ 2 * groupHarmonic S := by
    calc ∑ g, phi (mu S (sr j) g)
        ≤ ∑ g, (1 / ((wordLength S g : ℝ) + 1) + 1 / ((wordLength S (g * sr j) : ℝ) + 1)) :=
          Finset.sum_le_sum (fun g _ => hpair g)
      _ = 2 * groupHarmonic S := by
          rw [Finset.sum_add_distrib, e, groupHarmonic]; ring
  have hab := abel (mu S (sr j)) phi phi_anti n DihedralGroup.card (count hS hj htt ht1)
  unfold hsum
  linarith

lemma Fmono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x + exp x * log x ≤ y + exp y * log y := by
  have h1 : log x ≤ log y := log_le_log (by linarith) hxy
  have h2 : 0 ≤ log x := log_nonneg hx
  have h3 : exp x ≤ exp y := exp_le_exp.mpr hxy
  have := mul_le_mul h3 h1 h2 (exp_pos y).le
  linarith

lemma chk {r E L : ℝ} (hr : 0 < r) (hE : E ≤ exp r) (hL : exp L ≤ r) (hL0 : 0 ≤ L) :
    r + E * L ≤ r + exp r * log r := by
  have h : L ≤ log r := (le_log_iff_exp_le hr).mpr hL
  have := mul_le_mul hE h hL0 (exp_pos r).le
  linarith

lemma exp_up (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    exp y ≤ (∑ m ∈ range 8, y ^ m / m.factorial) + y ^ 8 * (8 + 1) / ((8).factorial * 8) := by
  have := Real.exp_bound' h0 h1 (n := 8) (by norm_num)
  simpa using this

lemma exp_one_up : exp (1 : ℝ) ≤ 2.7182818286 := Real.exp_one_lt_d9.le

lemma cp1 : (3 : ℝ) ≤ 3 / 2 + exp (3 / 2) * log (3 / 2) := by
  have hE : (4.48 : ℝ) ≤ exp (3 / 2) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  have hL : exp (0.4 : ℝ) ≤ 3 / 2 := by
    refine (exp_up 0.4 (by norm_num) (by norm_num)).trans ?_
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  have := chk (by norm_num) hE hL (by norm_num)
  linarith

lemma cp2 : (11 : ℝ) ≤ 7 / 3 + exp (7 / 3) * log (7 / 3) := by
  have hE : (10.28 : ℝ) ≤ exp (7 / 3) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 16)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  have hL : exp (0.844 : ℝ) ≤ 7 / 3 := by
    refine (exp_up 0.844 (by norm_num) (by norm_num)).trans ?_
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  have := chk (by norm_num) hE hL (by norm_num)
  linarith

lemma exp_gt1 (y B : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1)
    (hB : 2.7182818286 * ((∑ m ∈ range 8, y ^ m / m.factorial) +
      y ^ 8 * (8 + 1) / ((8).factorial * 8)) ≤ B) : exp (1 + y) ≤ B := by
  rw [Real.exp_add]
  have h2 := exp_up y h0 h1
  have h3 := exp_one_up
  have h4 : 0 ≤ exp y := (exp_pos y).le
  have h5 : exp 1 * exp y ≤ 2.7182818286 * ((∑ m ∈ range 8, y ^ m / m.factorial) +
      y ^ 8 * (8 + 1) / ((8).factorial * 8)) :=
    mul_le_mul h3 h2 h4 (by norm_num)
  linarith

lemma cpg (r E y T : ℝ) (hr : 0 < r) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hE : E ≤ exp r)
    (hB : 2.7182818286 * ((∑ m ∈ range 8, y ^ m / m.factorial) +
      y ^ 8 * (8 + 1) / ((8).factorial * 8)) ≤ r)
    (hT : T ≤ r + E * (1 + y)) : T ≤ r + exp r * log r := by
  have hL := exp_gt1 y r hy0 hy1 hB
  have := chk hr hE hL (by linarith)
  linarith

lemma cp3 : (18 : ℝ) ≤ 2.9 + exp 2.9 * log 2.9 := by
  refine cpg 2.9 18 0 18 (by norm_num) le_rfl (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 16)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

lemma cp4 : (35 : ℝ) ≤ 3.35 + exp 3.35 * log 3.35 := by
  refine cpg 3.35 28.4 0.2 35 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 18)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

lemma cp5 : (38 : ℝ) ≤ 3.7 + exp 3.7 * log 3.7 := by
  refine cpg 3.7 40 0.2 38 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 18)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

lemma cp6 : (74 : ℝ) ≤ 4 + exp 4 * log 4 := by
  refine cpg 4 54.5 0.38 74 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

lemma cp7 : (117 : ℝ) ≤ 4.5 + exp 4.5 * log 4.5 := by
  refine cpg 4.5 89 0.5 117 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 20)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

lemma cp8 : (166 : ℝ) ≤ 4.9 + exp 4.9 * log 4.9 := by
  refine cpg 4.9 134 0.58 166 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 22)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

lemma cp9 : (298 : ℝ) ≤ 5.25 + exp 5.25 * log 5.25 := by
  refine cpg 5.25 190 0.65 298 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 22)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

lemma cp10 : (403 : ℝ) ≤ 5.6 + exp 5.6 * log 5.6 := by
  refine cpg 5.6 270 0.72 403 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 24)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

lemma cp11 : (533 : ℝ) ≤ 6 + exp 6 * log 6 := by
  refine cpg 6 403 0.79 533 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 24)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  · simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num

end OMA.Aux308047

namespace OMA.Aux308047

open OMA.S_oeis_a308047 DihedralGroup Finset Real

lemma inv_sq_sum (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Icc 1 m, 1 / ((d : ℝ) ^ 2) ≤ 5 / 3 - 1 / ((m : ℝ) + 1 / 2) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have key : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1 / 2) - 1 / ((m : ℝ) + 1 + 1 / 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

lemma idx_bound (n : ℕ) (hn : 1 ≤ n) :
    (indexSum n : ℝ) ≤ 5 / 3 * (n : ℝ) ^ 2 + 2 * n * (1 + Real.log n) := by
  unfold indexSum
  push_cast
  rw [← Nat.sum_div_divisors n (fun d => ((d : ℝ)) ^ 2 + 2 * d)]
  have h : ∀ d ∈ n.divisors, (((n / d : ℕ) : ℝ)) ^ 2 + 2 * ((n / d : ℕ) : ℝ) =
      (n : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) + 2 * n * (1 / (d : ℝ)) := by
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div hdvd hd0]
    field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsub : n.divisors ⊆ Icc 1 n := fun d hd =>
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have s1 : ∑ d ∈ n.divisors, 1 / (d : ℝ) ^ 2 ≤ 5 / 3 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have := inv_sq_sum n hn
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1 / 2) := by positivity
    linarith
  have s2 : ∑ d ∈ n.divisors, 1 / (d : ℝ) ≤ 1 + Real.log n := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have h1 := mul_le_mul_of_nonneg_left s1 (sq_nonneg (n : ℝ))
  have h2 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ 2 * n)
  linarith

lemma hsum_eq (n : ℕ) : hsum n = 2 * (∑ j ∈ range n, 1 / ((j : ℝ) + 1)) - 1 + 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp [hsum]
  | succ n ih =>
    unfold hsum at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold phi
    push_cast
    ring

lemma Hr_eq (n : ℕ) : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
  simp [harmonic, one_div]

lemma em20 : (0.55 : ℝ) ≤ Real.eulerMascheroniSeq 20 := by
  have e : Real.eulerMascheroniSeq 20 = 55835135 / 15519504 - Real.log 21 := by
    rw [Real.eulerMascheroniSeq]
    norm_num [harmonic, Finset.sum_range_succ]
  rw [e]
  have : Real.log 21 ≤ 3.0477 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 18)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
  norm_num
  linarith

lemma big (n : ℕ) (hn : 20 ≤ n) :
    (indexSum n : ℝ) ≤ hsum n + exp (hsum n) * log (hsum n) := by
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hH : Real.log ((n : ℝ) + 1) + 0.55 ≤ ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
    have h1 := Real.strictMono_eulerMascheroniSeq.monotone hn
    have h2 := em20
    have e : Real.eulerMascheroniSeq n = ((harmonic n : ℚ) : ℝ) - Real.log ((n : ℝ) + 1) := rfl
    rw [e, Hr_eq] at h1
    linarith
  have hs : 2 * Real.log ((n : ℝ) + 1) + 0.1 ≤ hsum n := by
    rw [hsum_eq]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hlog21 : 3 ≤ Real.log ((n : ℝ) + 1) := by
    have h1 : Real.log 21 ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : (3 : ℝ) ≤ Real.log 21 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have : exp (3 : ℝ) = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have h3 := exp_one_up
      have h4 : 0 ≤ exp (1 : ℝ) := (exp_pos 1).le
      calc exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ h4 h3 3
        _ ≤ 21 := by norm_num
    linarith
  have hexp : 1.1 * ((n : ℝ) + 1) ^ 2 ≤ exp (hsum n) := by
    have e1 : exp (2 * Real.log ((n : ℝ) + 1) + 0.1) = ((n : ℝ) + 1) ^ 2 * exp 0.1 := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log (by positivity)]
      ring
    have e2 : (1.1 : ℝ) ≤ exp 0.1 := by
      have := Real.add_one_le_exp (0.1 : ℝ)
      linarith
    have e3 : exp (2 * Real.log ((n : ℝ) + 1) + 0.1) ≤ exp (hsum n) := exp_le_exp.mpr hs
    rw [e1] at e3
    have : 1.1 * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * exp 0.1 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left e2 (by positivity)
    linarith
  have hlogh : 1.8 ≤ Real.log (hsum n) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : exp (1.8 : ℝ) ≤ 6.1 := by
      have := exp_gt1 0.8 6.1 (by norm_num) (by norm_num)
        (by simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num)
      norm_num at this ⊢
      exact this
    linarith
  have hidx := idx_bound n (by omega)
  have hlogn : Real.log n ≤ n / 7.3 + 1 := by
    have he2 : (7.3 : ℝ) ≤ exp 2 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9)
      simp_rw [Finset.sum_range_succ, Nat.factorial_succ]; norm_num
    have hpos : (0 : ℝ) < n := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos (exp_pos 2))
    rw [Real.log_div hpos.ne' (exp_pos 2).ne', Real.log_exp] at h1
    have h2 : (n : ℝ) / exp 2 ≤ n / 7.3 := div_le_div_of_nonneg_left hpos.le (by norm_num) he2
    linarith
  have hprod := mul_le_mul hexp hlogh (by norm_num) (exp_pos _).le
  have hlogn2 := mul_le_mul_of_nonneg_left hlogn (by positivity : (0 : ℝ) ≤ 2 * n)
  have hhs : 0 ≤ hsum n := by linarith
  have A : (indexSum n : ℝ) ≤ (5 / 3 + 2 / 7.3) * (n : ℝ) ^ 2 + 4 * n := by
    have e1 : 2 * (n : ℝ) * (1 + Real.log n) = 2 * n + 2 * n * Real.log n := by ring
    have e2 : 2 * (n : ℝ) * (n / 7.3 + 1) = 2 / 7.3 * (n : ℝ) ^ 2 + 2 * n := by ring
    rw [e1] at hidx
    rw [e2] at hlogn2
    linarith
  have B : 1.98 * ((n : ℝ) + 1) ^ 2 ≤ hsum n + exp (hsum n) * log (hsum n) := by
    have e3 : 1.1 * ((n : ℝ) + 1) ^ 2 * 1.8 = 1.98 * ((n : ℝ) + 1) ^ 2 := by ring
    rw [e3] at hprod
    linarith
  have C : (5 / 3 + 2 / 7.3) * (n : ℝ) ^ 2 + 4 * n ≤ 1.98 * ((n : ℝ) + 1) ^ 2 := by
    nlinarith
  linarith

lemma via (n : ℕ) (T r : ℝ) (hT : (indexSum n : ℝ) ≤ T) (hcp : T ≤ r + exp r * log r)
    (hr : 1 ≤ r) (hrh : r ≤ hsum n) :
    (indexSum n : ℝ) ≤ hsum n + exp (hsum n) * log (hsum n) :=
  hT.trans (hcp.trans (Fmono hr hrh))

lemma small (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 20) :
    (indexSum n : ℝ) ≤ hsum n + exp (hsum n) * log (hsum n) := by
  interval_cases n
  · exact via 1 3 (3 / 2) (by exact_mod_cast (by decide : indexSum 1 ≤ 3)) cp1 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 2 11 (7 / 3) (by exact_mod_cast (by decide : indexSum 2 ≤ 11)) cp2 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 3 18 2.9 (by exact_mod_cast (by decide : indexSum 3 ≤ 18)) cp3 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 4 35 3.35 (by exact_mod_cast (by decide : indexSum 4 ≤ 35)) cp4 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 5 38 3.7 (by exact_mod_cast (by decide : indexSum 5 ≤ 38)) cp5 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 6 74 4 (by exact_mod_cast (by decide : indexSum 6 ≤ 74)) cp6 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 7 74 4 (by exact_mod_cast (by decide : indexSum 7 ≤ 74)) cp6 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 8 117 4.5 (by exact_mod_cast (by decide : indexSum 8 ≤ 117)) cp7 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 9 117 4.5 (by exact_mod_cast (by decide : indexSum 9 ≤ 117)) cp7 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 10 166 4.9 (by exact_mod_cast (by decide : indexSum 10 ≤ 166)) cp8 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 11 166 4.9 (by exact_mod_cast (by decide : indexSum 11 ≤ 166)) cp8 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 12 298 5.25 (by exact_mod_cast (by decide : indexSum 12 ≤ 298)) cp9 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 13 298 5.25 (by exact_mod_cast (by decide : indexSum 13 ≤ 298)) cp9 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 14 298 5.25 (by exact_mod_cast (by decide : indexSum 14 ≤ 298)) cp9 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 15 403 5.6 (by exact_mod_cast (by decide : indexSum 15 ≤ 403)) cp10 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 16 403 5.6 (by exact_mod_cast (by decide : indexSum 16 ≤ 403)) cp10 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 17 403 5.6 (by exact_mod_cast (by decide : indexSum 17 ≤ 403)) cp10 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 18 533 6 (by exact_mod_cast (by decide : indexSum 18 ≤ 533)) cp11 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])
  · exact via 19 533 6 (by exact_mod_cast (by decide : indexSum 19 ≤ 533)) cp11 (by norm_num)
      (by norm_num [hsum, phi, Finset.sum_range_succ])

end OMA.Aux308047

open OMA.Aux308047

theorem OMA.solution : type_of% @OMA.S_oeis_a308047.main := by
  intro n hn S hS
  have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hH := H_lower S hS
  have h1 : 1 ≤ hsum n := by
    have : hsum 1 ≤ hsum n := by
      unfold hsum
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hpos)
        (fun j _ _ => by unfold phi; positivity)
    have h1' : hsum 1 = 3 / 2 := by norm_num [hsum, phi]
    linarith
  have key : (OMA.S_oeis_a308047.indexSum n : ℝ) ≤ hsum n + Real.exp (hsum n) * Real.log (hsum n) := by
    rcases Nat.lt_or_ge n 20 with h | h
    · exact small n hpos h
    · exact big n h
  exact key.trans (Fmono h1 hH)
