import OMAStatements.S_oeis_a289241

open OMA.S_oeis_a289241 Filter List Nat

abbrev O := count (W · = 1)

def good : List ℕ → Prop
  | [] => True
  | [x] => x ≤ 1
  | x :: y :: l => x + y ≤ 1 ∧ good (y :: l)

lemma gt {x l} (h : good (x :: l)) : good l ∧ x ≤ 1 := by
  rcases l with _ | ⟨y, l⟩ <;> simp_all [good] <;> omega

lemma g0 {l} : good (0 :: l) ↔ good l := by
  rcases l with _ | ⟨y, l⟩ <;> simp [good]
  exact fun h => (gt h).2

lemma gp : ∀ l r, good (l ++ r) → good l
  | [], _, _ => trivial
  | [x], r, h => (gt h).2
  | x :: y :: l, r, h => ⟨h.1, gp (y :: l) r h.2⟩

lemma gs : ∀ l r, good (l ++ r) → good r
  | [], _, h => h
  | _ :: l, r, h => gs l r (gt h).1

lemma gq {l w : List ℕ} (h : l <+: w) (hw : good w) : good l := by
  obtain ⟨r, rfl⟩ := h
  exact gp _ _ hw

lemma pass : ∀ n u, u.length = 2 * n → good u →
    (∀ v, step (u ++ v) = step u ++ step v) ∧ good (step u) ∧ (step u).count 1 = n ∧
      (step u).length + u.count 1 = 4 * n ∧ u.count 1 ≤ n
  | 0, [], _, _ => by simp [step, good]
  | n + 1, x :: y :: u, h, hg => by
    have := pass n u (by simp at h; omega) (gt (gt hg).1).1
    have := hg.1
    rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> simp_all [step, good, g0] <;> omega
  | 0, _ :: _, h, _ | _ + 1, [], h, _ | _ + 1, [_], h, _ => by simp at h <;> omega

def E (l : List ℕ) := l.take (2 * (l.length / 2))

def chain : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => step (E (chain k))

lemma ep (l : List ℕ) : (E l).length = 2 * (l.length / 2) := by
  simp [E]; omega

lemma cg : ∀ k, good (chain k)
  | 0 => by simp [chain, good]
  | k + 1 => (pass _ _ (ep _) (gq (take_prefix _ _) (cg k))).2.1

lemma pre {u w : List ℕ} (n) (h : u <+: w) (hu : u.length = 2 * n) (hg : good u) :
    step u <+: step w := by
  obtain ⟨r, rfl⟩ := h
  rw [(pass n u hu hg).1]
  exact prefix_append _ _

lemma cpre (k) {w} (h : E (chain k) <+: w) :
    chain (k + 1) <+: step w :=
  pre _ h (ep _) (gq (take_prefix _ _) (cg k))

lemma cl : ∀ k, k + 4 ≤ (chain (k + 1)).length
  | 0 => by decide
  | k + 1 => by
    have := cl k
    have := pass _ _ (ep _) (gq (take_prefix _ _) (cg (k + 1)))
    show _ ≤ (step _).length
    omega

lemma ci : ∀ j k, k ≤ j → chain k <+: iter j
  | 0, 0, _ => prefix_rfl
  | j + 1, 0, _ => IsPrefix.trans (l₂ := chain 1) ⟨[1, 0], rfl⟩
      (cpre 0 ((take_prefix _ _).trans (ci j 0 (by omega))))
  | j + 1, k + 1, h => cpre k ((take_prefix _ _).trans (ci j k (by omega)))
  | 0, _ + 1, h => by omega

lemma pg {l w : List ℕ} (h : l <+: w) {i} (hi : i < l.length) : w.getD i 0 = l.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact getD_append _ _ _ _ hi

lemma hW {k L} (hL : L <+: chain k) (i) (hi : i < L.length) : W i = L.getD i 0 := by
  have := cl i
  have := hL.length_le
  rw [← pg hL hi, ← pg (ci (k + i + 1) k (by omega)) (by omega),
    pg (ci (k + i + 1) (i + 1) (by omega)) (by omega)]
  exact pg (ci _ _ le_rfl) (by omega)

lemma ct (L : List ℕ) (h : ∀ i < L.length, W i = L.getD i 0) :
    ∀ N ≤ L.length, O N = (L.take N).count 1
  | 0, _ => by simp
  | N + 1, hN => by
    rw [O, count_succ, ← O, ct L h N (by omega), h N (by omega), take_add_one, count_append]
    simp [getElem?_eq_getElem (by omega : N < L.length), getD_eq_getElem?_getD, count_singleton]

lemma a_of (t k : ℕ) (h : W t = 1) (hc : O t + 1 = k) : a k = t + 1 := by
  simp [a, ← hc]
  exact nth_count h

lemma pr (m : ℕ) : W (2 * m) + W (2 * m + 1) ≤ 1 ∧ O (2 * m) ≤ m ∧ ∃ t,
    t + O (2 * m) + W (2 * m) + 2 * W (2 * m + 1) = 4 * m + 2 ∧
    W t = 1 ∧ O t = m := by
  have hC := cl (2 * m)
  rcases h : (chain (2 * m + 1)).drop (2 * m) with _ | ⟨x, _ | ⟨y, r⟩⟩ <;>
    have hl := congrArg length h <;> simp at hl <;> try omega
  have e := take_append_drop (2 * m) (chain (2 * m + 1))
  have hu : ((chain (2 * m + 1)).take (2 * m)).length = 2 * m := by simp; omega
  rw [h] at e
  generalize (chain (2 * m + 1)).take (2 * m) = u at e hu
  have hL : u ++ [x, y] <+: chain (2 * m + 1) := ⟨r, by rw [← e]; simp⟩
  have hg := gq hL (cg _)
  have hxy : x + y ≤ 1 := (gs _ _ hg).1
  have hP := pass m u hu (gp _ _ hg)
  have hpre : step (u ++ [x, y]) <+: chain (2 * m + 2) :=
    pre (m + 1) (prefix_of_prefix_length_le hL (take_prefix _ _) (by simp [E]; omega))
      (by simp; omega) hg
  rw [hP.1] at hpre
  have hx : W (2 * m) = x ∧ W (2 * m + 1) = y := by
    simp [hW hL (2 * m) (by simp [hu]), hW hL (2 * m + 1) (by simp [hu]), hu]
  have hcu := ct _ (hW hL) (2 * m) (by simp [hu])
  simp [hu] at hcu
  have hWP := hW hpre
  have h1 : ∀ j < (step [x, y]).length, ((step [x, y]).take j).count 1 = 0 →
      (step [x, y]).getD j 0 = 1 → W ((step u).length + j) = 1 ∧
        O ((step u).length + j) = m := fun j hj h0 h2 =>
    ⟨by rw [hWP _ (by simp; omega), getD_append_right _ _ _ _ (by omega)]; simpa,
     by rw [ct _ hWP _ (by simp; omega), take_append, take_of_length_le (by omega),
        count_append, hP.2.2.1]; simpa using h0⟩
  refine ⟨by omega, by omega, _, by omega, h1 (2 - x - 2 * y) ?_ ?_ ?_⟩ <;>
    rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> first | omega | decide

lemma al (n N : ℕ) (hn : 1 ≤ n) : a n ≤ N ↔ n ≤ O N := by
  have : n - 1 < O N ↔ _ := lt_nth_iff_count_lt
    (Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => by
      obtain ⟨-, -, t, -, h1, h2⟩ := pr (B + 1)
      have := hB h1
      have : O t ≤ t := count_le _
      omega)
  unfold a
  omega

abbrev s m := sqrt (2 * m ^ 2)

lemma key (m j : ℕ) : m + 1 ≤ s (m + 1) ∧ s (m + 1) ≤ 2 * m + 1 ∧ (2 * j + s j ≤ 2 * m + 1 ↔ j + s (m + 1) ≤ 2 * m + 1) := by
  have := sqrt_le' (2 * (m + 1) ^ 2)
  have := lt_succ_sqrt' (2 * (m + 1) ^ 2)
  have := sqrt_le' (2 * j ^ 2)
  have := lt_succ_sqrt' (2 * j ^ 2)
  have : m + 1 ≤ s (m + 1) := by nlinarith
  exact ⟨this, by nlinarith, by constructor <;> intro <;> nlinarith⟩

lemma bnd (m : ℕ) : 2 * m + s m < a (m + 1) ∧ a (m + 1) ≤ 2 * (m + 1) + s (m + 1) := by
    obtain ⟨h11, hp, t, h3, h1, h2⟩ := pr m
    have := a_of t (m + 1) h1 (by omega)
    refine ⟨?_, ?_⟩
    · rcases m with _ | m
      · simp [a, s]
      have := key m 0
      rcases hc : O (2 * (m + 1)) with _ | j
      · omega
      have := (bnd j).1
      have := (al _ _ (by omega)).mpr hc.ge
      have := (key m j).2.2.mp (by omega)
      omega
    · have k1 : O (2 * m + 1) = O (2 * m) + if W (2 * m) = 1 then 1 else 0 := count_succ ..
      have := key m 0
      have : 2 * m + 1 - s (m + 1) ≤ O (2 * m + 1) := by
        rcases hk : 2 * m + 1 - s (m + 1) with _ | k
        · omega
        exact (al _ _ (by omega)).mp ((bnd k).2.trans ((key m (k + 1)).2.2.mpr (by omega)))
      split_ifs at k1 <;> omega

lemma window (n : ℕ) (hn : 1 ≤ n) : a n / n < 2 + √2 ∧ 2 + √2 - (2 + √2) / n < a n / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨hl, hu⟩ := bnd m
  have e : ∀ k : ℕ, √((2 * k ^ 2 : ℕ) : ℝ) = √2 * k := fun k => by
    push_cast; rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have h1 := Real.nat_sqrt_le_real_sqrt (a := 2 * (m + 1) ^ 2)
  have h2 := Real.real_sqrt_lt_nat_sqrt_succ (a := 2 * m ^ 2)
  have h3 := (irrational_sqrt_two.mul_natCast (by omega : m + 1 ≠ 0)).ne_nat (s (m + 1))
  rw [e] at h1 h2
  have := mono_cast (α := ℝ) hu
  have := mono_cast (α := ℝ) hl
  push_cast at *
  rw [div_lt_iff₀ (by positivity), sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]
  constructor <;> linarith [lt_of_le_of_ne h1 h3.symm]

theorem OMA.solution : type_of% @OMA.S_oeis_a289241.main := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 + √2)))
    tendsto_const_nhds (eventually_atTop.2 ⟨1, fun n hn => (window n hn).2.le⟩)
    (eventually_atTop.2 ⟨1, fun n hn => (window n hn).1.le⟩),
    fun n hn => ⟨by linarith [(window n hn).1], ?_⟩⟩
  have hs : √2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rcases le_or_gt 4 n with h4 | h4
  · have : (4 : ℝ) ≤ n := by exact_mod_cast h4
    linarith [(window n hn).2, (div_lt_one (by linarith)).mpr (by linarith : 2 + √2 < n)]
  interval_cases n <;> simp [a_of 2 1 (by decide) (by decide), a_of 5 2 (by decide) (by decide),
    a_of 7 3 (by decide) (by decide)] <;> linarith
