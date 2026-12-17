import OMAStatements.S_oeis_a344962

-- Problem: A344962: a(n) is the position in A341258 of the reversal of the n-th word in A341258.
-- Statement: statements/oeis-a344962.lean (declaration OMA.S_oeis_a344962.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)

namespace OMA.P_oeis_a344962

open OMA.S_oeis_a344962

/-! ### Golden ratio and Wythoff sequences -/

lemma g_sq : Real.goldenRatio * Real.goldenRatio = Real.goldenRatio + 1 := by
  have h := Real.goldenRatio_sq; rw [sq] at h; exact h

lemma g_irr (a b : ℕ) (ha : 0 < a) : (a : ℝ) * Real.goldenRatio ≠ b := by
  intro h; apply Real.goldenRatio_irrational; refine ⟨(b : ℚ) / a, ?_⟩
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast; rw [div_eq_iff ha'.ne']; linarith

noncomputable def s (m : ℕ) : ℕ := ⌊(m : ℝ) * Real.goldenRatio⌋₊

noncomputable def t (m : ℕ) : ℕ := s m + m

lemma s_le (m : ℕ) : (s m : ℝ) ≤ m * Real.goldenRatio :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) Real.goldenRatio_pos.le)

lemma s_lt (m : ℕ) (hm : 0 < m) : (s m : ℝ) < m * Real.goldenRatio :=
  lt_of_le_of_ne (s_le m) (fun h => g_irr m (s m) hm h.symm)

lemma s_eq (m n : ℕ) (h1 : (n : ℝ) ≤ m * Real.goldenRatio)
    (h2 : (m : ℝ) * Real.goldenRatio < n + 1) : s m = n :=
  (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg m) Real.goldenRatio_pos.le)).2 ⟨h1, h2⟩

lemma s_strictMono : StrictMono s := fun a b h => by
  have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
  have h2 := s_le a; have h3 := Real.one_lt_goldenRatio
  have : s a + 1 ≤ s b := Nat.le_floor (by push_cast; nlinarith)
  omega

lemma self_le_s (m : ℕ) : m ≤ s m :=
  Nat.le_floor (by have := Real.one_lt_goldenRatio; nlinarith [Nat.cast_nonneg (α := ℝ) m])

lemma s_one : s 1 = 1 :=
  s_eq 1 1 (by push_cast; linarith [Real.one_lt_goldenRatio])
    (by push_cast; linarith [Real.goldenRatio_lt_two])

lemma s_s_lt_t (n : ℕ) (hn : 0 < n) : s (s n) < t n := by
  have h1 := s_le (s n); have h2 := s_lt n hn
  have h3 := Real.one_lt_goldenRatio; have h4 := g_sq
  exact_mod_cast (show (s (s n) : ℝ) < (s n + n : ℕ) by push_cast; nlinarith)

lemma t_lt_s_s (n : ℕ) : t n < s (s n + 1) := by
  have h1 : (n : ℝ) * Real.goldenRatio < s n + 1 := Nat.lt_floor_add_one _
  have h2 := Real.one_lt_goldenRatio; have h3 := g_sq
  have : s n + n + 1 ≤ s (s n + 1) := Nat.le_floor (by push_cast; nlinarith)
  simp only [t]; omega

lemma t_ne_s (n m : ℕ) (hn : 0 < n) : t n ≠ s m := by
  intro h
  rcases Nat.lt_or_ge (s n) m with h1 | h1
  · have := s_strictMono.monotone (show s n + 1 ≤ m from h1); have := t_lt_s_s n; omega
  · have := s_strictMono.monotone h1; have := s_s_lt_t n hn; omega

lemma cover (n : ℕ) (hn : 1 ≤ n) : ∃ k, n = s (k + 1) ∨ n = t (k + 1) := by
  set m := ⌊(n : ℝ) / Real.goldenRatio⌋₊
  by_cases h : s (m + 1) = n
  · exact ⟨m, Or.inl h.symm⟩
  · have hg := Real.one_lt_goldenRatio; have hg0 := Real.goldenRatio_pos; have hsq := g_sq
    have h1 : (m : ℝ) * Real.goldenRatio ≤ n :=
      (le_div_iff₀ hg0).1 (Nat.floor_le (by positivity))
    have h3 : n ≤ s (m + 1) :=
      Nat.le_floor (by push_cast; exact ((div_lt_iff₀ hg0).1 (Nat.lt_floor_add_one _)).le)
    have h4 : (n : ℝ) + 1 ≤ s (m + 1) := by exact_mod_cast (show n + 1 ≤ s (m + 1) by omega)
    have h5 := s_lt (m + 1) (Nat.succ_pos m); push_cast at h5
    have hmn : m < n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact_mod_cast (show (m : ℝ) < n by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    obtain ⟨j, hj⟩ : ∃ j, n = m + (j + 1) := ⟨n - m - 1, by omega⟩
    have hj' : (n : ℝ) = m + (j + 1) := by exact_mod_cast hj
    have hs : s (j + 1) = m := s_eq _ _ (by push_cast; nlinarith) (by push_cast; nlinarith)
    exact ⟨j, Or.inr (by simp only [t, hs]; omega)⟩

/-! ### Counting functions and `w` recurrences -/

lemma inS_true (n : ℕ) : inS n = true ↔ ∃ k, n = s (k + 1) := by
  simp only [inS, s, decide_eq_true_eq]
  exact ⟨fun ⟨m, hm, h⟩ => ⟨m - 1, by rwa [Nat.sub_add_cancel hm]⟩,
    fun ⟨k, h⟩ => ⟨k + 1, Nat.succ_pos k, h⟩⟩

lemma inS_s (k : ℕ) : inS (s (k + 1)) = true := (inS_true _).2 ⟨k, rfl⟩

lemma inS_t (k : ℕ) : inS (t (k + 1)) = false := by
  rw [← Bool.not_eq_true, inS_true]
  rintro ⟨j, hj⟩; exact t_ne_s (k + 1) (j + 1) (Nat.succ_pos k) hj

lemma count_img {f : ℕ → ℕ} {b : Bool} (hf : StrictMono f) (h0 : 1 ≤ f 0)
    (hiff : ∀ x, 1 ≤ x → (inS x = b ↔ ∃ j, x = f j)) (k : ℕ) :
    ((Finset.Icc 1 (f k - 1)).filter (fun i => inS i = b)).card = k := by
  have h : (Finset.Icc 1 (f k - 1)).filter (fun i => inS i = b) = (Finset.range k).image f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi1, hi2⟩, hb⟩; obtain ⟨j, rfl⟩ := (hiff i hi1).1 hb
      exact ⟨j, hf.lt_iff_lt.1 (by omega), rfl⟩
    · rintro ⟨j, hj, rfl⟩; have := hf.monotone (Nat.zero_le j); have := hf hj
      exact ⟨⟨by omega, by omega⟩, (hiff _ (by omega)).2 ⟨j, rfl⟩⟩
  rw [h, Finset.card_image_of_injective _ hf.injective, Finset.card_range]

lemma sCount_s (k : ℕ) : sCount (s (k + 1)) = k :=
  count_img (f := fun j => s (j + 1)) (b := true)
    (fun _ _ h => s_strictMono (Nat.add_lt_add_right h 1)) (by rw [s_one])
    (fun x _ => inS_true x) k

lemma tCount_t (k : ℕ) : tCount (t (k + 1)) = k :=
  count_img (f := fun j => t (j + 1)) (b := false)
    (fun _ _ h => by have := s_strictMono (Nat.add_lt_add_right h 1); simp only [t]; omega)
    (by simp [t, s_one])
    (fun x hx => ⟨fun hf => by
      obtain ⟨j, rfl | rfl⟩ := cover x hx
      · simp [inS_s] at hf
      · exact ⟨j, rfl⟩, fun ⟨j, hj⟩ => hj ▸ inS_t j⟩) k

lemma w_zero : w 0 = [] := by rw [w]; simp

lemma w_s : ∀ k, w (s (k + 1)) = 0 :: w k
  | 0 => by rw [s_one, w_zero, w]; simp
  | k + 1 => by
    have := self_le_s (k + 2)
    have h2 : s (k + 2) ≠ 2 := fun h => t_ne_s 1 (k + 2) Nat.one_pos (by simp [t, s_one, h])
    rw [w]; simp [show s (k + 2) ≠ 0 by omega, show s (k + 2) ≠ 1 by omega, h2, inS_s, sCount_s]

lemma w_t : ∀ k, w (t (k + 1)) = 1 :: w k
  | 0 => by rw [show t 1 = 2 by simp [t, s_one], w_zero, w]; simp
  | k + 1 => by
    have := self_le_s (k + 2); have : t (k + 2) = s (k + 2) + (k + 2) := rfl
    rw [w]; simp [show t (k + 2) ≠ 0 by omega, show t (k + 2) ≠ 1 by omega,
      show t (k + 2) ≠ 2 by omega, inS_t, tCount_t]

/-! ### Fibonacci evaluation and shift lemma -/

def ev : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: c, j => d * Nat.fib j + ev c (j + 1)

lemma ev_add (c : List ℕ) (j : ℕ) : ev c (j + 2) = ev c j + ev c (j + 1) := by
  induction c generalizing j with
  | nil => rfl
  | cons d c ih => simp only [ev, ih (j + 1), Nat.fib_add_two]; ring

lemma sum_ev (l : List ℕ) (j : ℕ) :
    ∑ k ∈ Finset.range l.length, l.getD k 0 * Nat.fib (k + j) = ev l j := by
  induction l generalizing j with
  | nil => rfl
  | cons d l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have h : ∀ k, k + 1 + j = k + (j + 1) := fun k => by omega
    simp only [List.getD_cons_succ, List.getD_cons_zero, h, ih, ev, Nat.zero_add]; ring

lemma shift_real (c : List ℕ) (hc : ∀ d ∈ c, d < 2) :
    (ev c 3 : ℝ) + 1 < Real.goldenRatio * (ev c 2 + 1) ∧
      Real.goldenRatio * (ev c 2 + 1) < ev c 3 + 2 := by
  have h1 := Real.one_lt_goldenRatio; have h2 := Real.goldenRatio_lt_two
  induction c with
  | nil => simp [ev]; constructor <;> linarith
  | cons d c ih =>
    obtain ⟨i1, i2⟩ := ih (fun e he => hc e (List.mem_cons_of_mem d he))
    have hd : d < 2 := hc d List.mem_cons_self
    have hmul : (Real.goldenRatio - 1) * (Real.goldenRatio * ((ev c 2 : ℝ) + 1)) = ev c 2 + 1 := by
      linear_combination ((ev c 2 : ℝ) + 1) * g_sq
    have p1 : Real.goldenRatio * ((ev c 3 : ℝ) + 1) < ev c 2 + ev c 3 + 2 := by
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 i1)]
    have p2 : (ev c 2 : ℝ) + ev c 3 + 3 < Real.goldenRatio * (ev c 3 + 2) := by
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 i2)]
    have f3 : Nat.fib 3 = 2 := rfl
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
      (simp only [ev, zero_mul, one_mul, zero_add, Nat.fib_two, f3, ev_add c 2]; push_cast;
       constructor <;> linarith)

lemma shift (c : List ℕ) (hc : ∀ d ∈ c, d < 2) : s (ev c 2 + 1) = ev c 3 + 1 := by
  obtain ⟨i1, i2⟩ := shift_real c hc
  exact s_eq _ _ (by push_cast; linarith) (by push_cast; linarith)

/-! ### Word encoding and `A003754` identification -/

def enc : List ℕ → List ℕ
  | [] => []
  | 0 :: u => 1 :: enc u
  | _ :: u => 0 :: 1 :: enc u

lemma enc_append : ∀ u v : List ℕ, enc (u ++ v) = enc u ++ enc v
  | [], _ => rfl
  | 0 :: u, v => by simp [enc, enc_append u v]
  | (_ + 1) :: u, v => by simp [enc, enc_append u v]

lemma enc_noAdj : ∀ u : List ℕ, ¬ [0, 0] <:+: enc u
  | [] => by simp [enc]
  | 0 :: u => by simpa [enc, List.infix_cons_iff] using enc_noAdj u
  | (_ + 1) :: u => by simpa [enc, List.infix_cons_iff] using enc_noAdj u

lemma enc_lt_two : ∀ u : List ℕ, ∀ d ∈ enc u, d < 2
  | [], _, h => by simp [enc] at h
  | 0 :: u, d, h => by
    rcases List.mem_cons.1 h with rfl | h <;> [norm_num; exact enc_lt_two u d h]
  | (_ + 1) :: u, d, h => by
    rcases List.mem_cons.1 h with rfl | h
    · norm_num
    · rcases List.mem_cons.1 h with rfl | h <;> [norm_num; exact enc_lt_two u d h]

lemma enc_rev : ∀ u : List ℕ, u ≠ [] →
    ∃ d, enc u = d ++ [1] ∧ enc u.reverse = d.reverse ++ [1]
  | [], h => absurd rfl h
  | [0], _ => ⟨[], rfl, rfl⟩
  | [_ + 1], _ => ⟨[0], rfl, rfl⟩
  | 0 :: a :: t, _ => by
    obtain ⟨d, h1, h2⟩ := enc_rev (a :: t) (List.cons_ne_nil _ _)
    exact ⟨1 :: d, by simp [enc, h1], by rw [List.reverse_cons, enc_append, h2]; simp [enc]⟩
  | (_ + 1) :: a :: t, _ => by
    obtain ⟨d, h1, h2⟩ := enc_rev (a :: t) (List.cons_ne_nil _ _)
    exact ⟨0 :: 1 :: d, by simp [enc, h1], by rw [List.reverse_cons, enc_append, h2]; simp [enc]⟩

lemma w_bin (n : ℕ) : ∀ d ∈ w n, d = 0 ∨ d = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [w_zero]
    · obtain ⟨k, rfl | rfl⟩ := cover n hn
      · have := self_le_s (k + 1); rw [w_s]; intro d hd
        rcases List.mem_cons.1 hd with rfl | hd <;> [exact Or.inl rfl; exact ih k (by omega) d hd]
      · have := self_le_s (k + 1); have : t (k + 1) = s (k + 1) + (k + 1) := rfl
        rw [w_t]; intro d hd
        rcases List.mem_cons.1 hd with rfl | hd <;> [exact Or.inr rfl; exact ih k (by omega) d hd]

lemma w_ev_enc : ∀ u : List ℕ, (∀ d ∈ u, d = 0 ∨ d = 1) → w (ev (enc u) 2) = u
  | [], _ => w_zero
  | 0 :: u, h => by
    have ih := w_ev_enc u fun d hd => h d (List.mem_cons_of_mem _ hd)
    rw [enc, ev, one_mul, Nat.fib_two, add_comm, ← shift _ (enc_lt_two _), w_s, ih]
  | 1 :: u, h => by
    have ih := w_ev_enc u fun d hd => h d (List.mem_cons_of_mem _ hd)
    have hs := shift _ (enc_lt_two u)
    have f3 : Nat.fib 3 = 2 := rfl
    have hev : ev (enc (1 :: u)) 2 = t (ev (enc u) 2 + 1) := by
      simp only [enc, ev, zero_mul, one_mul, zero_add, f3, ev_add _ 2, t, hs]; ring
    rw [hev, w_t, ih]
  | (_ + 2) :: _, h => by rcases h _ List.mem_cons_self with h0 | h1 <;> omega

noncomputable def g (n : ℕ) : ℕ := Nat.ofDigits 2 (enc (w n))

lemma g_zero : g 0 = 0 := by simp [g, w_zero, enc]

lemma g_s (k : ℕ) : g (s (k + 1)) = 2 * g k + 1 := by simp [g, w_s, enc, Nat.ofDigits]; ring

lemma g_t (k : ℕ) : g (t (k + 1)) = 4 * g k + 2 := by simp [g, w_t, enc, Nat.ofDigits]; ring

lemma digits_g (n : ℕ) : Nat.digits 2 (g n) = enc (w n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [g_zero, w_zero, enc]
  · have hwne : w n ≠ [] := by obtain ⟨k, rfl | rfl⟩ := cover n hn <;> simp [w_s, w_t]
    obtain ⟨d, h1, _⟩ := enc_rev (w n) hwne
    exact Nat.digits_ofDigits 2 (by norm_num) _ (enc_lt_two _) (fun _ => by simp [h1])

lemma g_lt_succ (n : ℕ) : g n < g (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [g_zero, zero_add, ← s_one, g_s]; omega
    · obtain ⟨j, hj | hj⟩ := cover n hn <;> obtain ⟨k, hk | hk⟩ := cover (n + 1) (by omega)
      · have h1 : j + 1 < k + 1 := s_strictMono.lt_iff_lt.1 (by omega)
        have h2 : k + 1 ≤ j + 2 := s_strictMono.le_iff_le.1 (by
          have := s_strictMono (show j + 1 < j + 2 by omega); omega)
        have := self_le_s (j + 1); have := ih j (by omega)
        rw [hk, hj, show k = j + 1 by omega, g_s, g_s]; omega
      · have h1 := s_s_lt_t (k + 1) (Nat.succ_pos k); have h2 := t_lt_s_s (k + 1)
        have h3 : s (k + 1) ≤ j + 1 := s_strictMono.le_iff_le.1 (by omega)
        have h4 : j + 1 < s (k + 1) + 1 := s_strictMono.lt_iff_lt.1 (by omega)
        have := self_le_s (j + 1); have hlt := ih j (by omega)
        rw [show j + 1 = s (k + 1) by omega, g_s] at hlt
        rw [hk, hj, g_s, g_t]; omega
      · have h1 := s_s_lt_t (j + 1) (Nat.succ_pos j); have h2 := t_lt_s_s (j + 1)
        have h3 : s (j + 1) < k + 1 := s_strictMono.lt_iff_lt.1 (by omega)
        have h4 : k + 1 ≤ s (j + 1) + 1 := s_strictMono.le_iff_le.1 (by omega)
        rw [hk, hj, show k = s (j + 1) by omega, g_s, g_t, g_s]; omega
      · rcases le_or_gt k j with h | h
        · have := s_strictMono.monotone (show k + 1 ≤ j + 1 by omega); simp only [t] at *; omega
        · have := s_strictMono (show j + 1 < k + 1 by omega); simp only [t] at *; omega

lemma g_strictMono : StrictMono g := strictMono_nat_of_lt_succ g_lt_succ

lemma g_surj (m : ℕ) : NoAdjZeros m → ∃ n, g n = m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact ⟨0, g_zero⟩
    · rw [NoAdjZeros, Nat.digits_def' (by norm_num) hpos] at hm
      rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
      · rw [h2, Nat.digits_def' (by norm_num) (by omega)] at hm
        rcases Nat.mod_two_eq_zero_or_one (m / 2) with h4 | h4
        · rw [h4] at hm; exact absurd ⟨[], _, rfl⟩ hm
        · rw [h4, List.infix_cons_iff, List.infix_cons_iff] at hm
          obtain ⟨k, hk⟩ := ih (m / 2 / 2) (by omega) (by simpa [NoAdjZeros] using hm)
          exact ⟨t (k + 1), by rw [g_t, hk]; omega⟩
      · rw [h2, List.infix_cons_iff] at hm
        obtain ⟨k, hk⟩ := ih (m / 2) (by omega) (by simpa [NoAdjZeros] using hm)
        exact ⟨s (k + 1), by rw [g_s, hk]; omega⟩

lemma A003754_eq (n : ℕ) : A003754 (n + 1) = g n := by
  have hr : Set.range g = {m | NoAdjZeros m} := by
    ext m; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, hk⟩ => by rw [← hk, NoAdjZeros, digits_g]; exact enc_noAdj _, g_surj m⟩
  have hinf : {m | NoAdjZeros m}.Infinite := hr ▸ Set.infinite_range_of_injective g_strictMono.injective
  have h := (StrictMono.range_inj (Nat.nth_strictMono hinf) g_strictMono).1
    (by rw [Nat.range_nth_of_infinite hinf, hr])
  exact congrFun h n

end OMA.P_oeis_a344962

theorem OMA.solution : type_of% @OMA.S_oeis_a344962.main := by
  open OMA.S_oeis_a344962 OMA.P_oeis_a344962 in
  intro n hn
  have hwne : w n ≠ [] := by obtain ⟨k, rfl | rfl⟩ := cover n hn <;> simp [w_s, w_t]
  obtain ⟨d, h1, h2⟩ := enc_rev (w n) hwne
  have hdm' : Nat.digits 2 (A059893 (g n)) = enc (w n).reverse := by
    simp only [A059893, digits_g, h1, List.dropLast_concat, ← h2]
    exact Nat.digits_ofDigits 2 (by norm_num) _ (enc_lt_two _) (fun _ => by simp [h2])
  have hwk : w (ev (enc (w n).reverse) 2) = (w n).reverse :=
    w_ev_enc _ fun x hx => w_bin n x (List.mem_reverse.1 hx)
  have hset : {k : ℕ | 1 ≤ k ∧ w k = (w n).reverse} = {ev (enc (w n).reverse) 2} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hk⟩ => g_strictMono.injective (by simp only [g, hk, hwk]), ?_⟩
    rintro rfl; refine ⟨?_, hwk⟩
    by_contra h0; rw [show ev (enc (w n).reverse) 2 = 0 by omega, w_zero] at hwk
    exact hwne (List.reverse_eq_nil_iff.1 hwk.symm)
  rw [a, hset, csInf_singleton, A344682, if_neg (by omega), A003754_eq, A022290, sum_ev, hdm']
