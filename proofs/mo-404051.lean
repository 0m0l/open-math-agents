import OMAStatements.S_mo_404051

open OMA.S_mo_404051

namespace HeisAux

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

lemma heis_mul (a b c a' b' c' : ℤ) :
    heis a b c * heis a' b' c' = heis (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heis, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma heis_zero : heis 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heis]

lemma heis_inj {a b c a' b' c' : ℤ} (h : heis a b c = heis a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 2
  have h3 := congrFun (congrFun h 0) 2
  simp [heis] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

def W (n : ℕ) (g : Mat) : Prop :=
  ∃ l : List Mat, (∀ x ∈ l, x ∈ gens) ∧ l.length ≤ n ∧ l.prod = g

lemma W_mul {m n : ℕ} {g h : Mat} (hg : W m g) (hh : W n h) : W (m + n) (g * h) := by
  obtain ⟨l1, a1, b1, c1⟩ := hg
  obtain ⟨l2, a2, b2, c2⟩ := hh
  refine ⟨l1 ++ l2, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact a1 x hx
    · exact a2 x hx
  · simp only [List.length_append]; omega
  · rw [List.prod_append, c1, c2]

lemma W_mono {m n : ℕ} {g : Mat} (h : W m g) (hmn : m ≤ n) : W n g := by
  obtain ⟨l, a, b, c⟩ := h
  exact ⟨l, a, b.trans hmn, c⟩

lemma W_congr {n : ℕ} {g h : Mat} (hg : W n g) (e : g = h) : W n h := e ▸ hg

lemma W_zero : W 0 (1 : Mat) := ⟨[], by simp, by simp, by simp⟩

lemma W_gen {g : Mat} (hg : g ∈ gens) : W 1 g := ⟨[g], by simpa using hg, by simp, by simp⟩

lemma W_X_nat (n : ℕ) : W n (heis n 0 0) ∧ W n (heis (-(n : ℤ)) 0 0) := by
  induction n with
  | zero => exact ⟨W_congr W_zero heis_zero.symm, W_congr W_zero (by simpa using heis_zero.symm)⟩
  | succ n ih =>
    have e1 : heis ((n + 1 : ℕ) : ℤ) 0 0 = heis 1 0 0 * heis n 0 0 := by
      rw [heis_mul]; congr 1; push_cast; ring
    have e2 : heis (-((n + 1 : ℕ) : ℤ)) 0 0 = heis (-1) 0 0 * heis (-(n : ℤ)) 0 0 := by
      rw [heis_mul]; congr 1; push_cast; ring
    have p1 := W_mul (W_gen (g := heis 1 0 0) (by simp [gens])) ih.1
    have p2 := W_mul (W_gen (g := heis (-1) 0 0) (by simp [gens])) ih.2
    exact ⟨W_congr (W_mono p1 (by omega)) e1.symm, W_congr (W_mono p2 (by omega)) e2.symm⟩

lemma W_Y_nat (n : ℕ) : W n (heis 0 n 0) ∧ W n (heis 0 (-(n : ℤ)) 0) := by
  induction n with
  | zero => exact ⟨W_congr W_zero heis_zero.symm, W_congr W_zero (by simpa using heis_zero.symm)⟩
  | succ n ih =>
    have e1 : heis 0 ((n + 1 : ℕ) : ℤ) 0 = heis 0 1 0 * heis 0 n 0 := by
      rw [heis_mul]; congr 1 <;> (push_cast; ring)
    have e2 : heis 0 (-((n + 1 : ℕ) : ℤ)) 0 = heis 0 (-1) 0 * heis 0 (-(n : ℤ)) 0 := by
      rw [heis_mul]; congr 1 <;> (push_cast; ring)
    have p1 := W_mul (W_gen (g := heis 0 1 0) (by simp [gens])) ih.1
    have p2 := W_mul (W_gen (g := heis 0 (-1) 0) (by simp [gens])) ih.2
    exact ⟨W_congr (W_mono p1 (by omega)) e1.symm, W_congr (W_mono p2 (by omega)) e2.symm⟩

lemma W_X (k : ℤ) : W k.natAbs (heis k 0 0) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using (W_X_nat n).1
  · simpa using (W_X_nat n).2

lemma W_Y (k : ℤ) : W k.natAbs (heis 0 k 0) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using (W_Y_nat n).1
  · simpa using (W_Y_nat n).2

lemma W_comm (k m : ℤ) : W (2 * k.natAbs + 2 * m.natAbs) (heis 0 0 (k * m)) := by
  have h := W_mul (W_mul (W_mul (W_X k) (W_Y m)) (W_X (-k))) (W_Y (-m))
  refine W_congr (W_mono h (by simp; omega)) ?_
  simp only [heis_mul]
  congr 1 <;> ring

lemma heis_central_mul (x y : ℤ) : heis 0 0 x * heis 0 0 y = heis 0 0 (x + y) := by
  rw [heis_mul]; congr 1; ring

lemma W_cen_nat (z : ℕ) (ε : ℤ) (hε : ε.natAbs ≤ 1) :
    W (8 * Nat.sqrt z + 2) (heis 0 0 (ε * z)) := by
  have h1 : Nat.sqrt z * Nat.sqrt z ≤ z := Nat.sqrt_le z
  have h2 : z < (Nat.sqrt z + 1) * (Nat.sqrt z + 1) := Nat.lt_succ_sqrt z
  set s := Nat.sqrt z with hs
  obtain ⟨r, hr⟩ : ∃ r, z = s * s + r := ⟨z - s * s, by omega⟩
  have hr2 : r ≤ 2 * s := by nlinarith
  have hzz : ε * (z : ℤ) = ((s : ℤ) * (ε * s)) + ((r : ℤ) * ε) := by
    rw [hr]; push_cast; ring
  have A := W_comm (s : ℤ) (ε * s)
  have B := W_comm (r : ℤ) ε
  have hA : (2 * (s : ℤ).natAbs + 2 * (ε * s).natAbs) ≤ 4 * s := by
    rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
    have : ε.natAbs * s ≤ 1 * s := Nat.mul_le_mul_right _ hε
    omega
  have hB : (2 * (r : ℤ).natAbs + 2 * ε.natAbs) ≤ 4 * s + 2 := by
    simp only [Int.natAbs_natCast]; omega
  have C := W_mul (W_mono A hA) (W_mono B hB)
  refine W_congr (W_mono C (by omega)) ?_
  rw [heis_central_mul, hzz]

lemma W_cen (z : ℤ) : W (8 * Nat.sqrt z.natAbs + 2) (heis 0 0 z) := by
  have h := W_cen_nat z.natAbs z.sign (by
    rcases Int.sign_trichotomy z with h | h | h <;> simp [h])
  refine W_congr h ?_
  rw [Int.sign_mul_natAbs]

lemma W_general (a b c : ℤ) :
    W (8 * Nat.sqrt (c - a * b).natAbs + 2 + a.natAbs + b.natAbs) (heis a b c) := by
  have h := W_mul (W_mul (W_cen (c - a * b)) (W_X a)) (W_Y b)
  refine W_congr (W_mono h (by omega)) ?_
  simp only [heis_mul]
  congr 1 <;> ring

lemma lower (l : List Mat) (hl : ∀ x ∈ l, x ∈ gens) :
    ∃ a b c : ℤ, l.prod = heis a b c ∧ |a| + |b| ≤ l.length ∧ |c| ≤ (l.length : ℤ) ^ 2 := by
  induction l with
  | nil => exact ⟨0, 0, 0, by simp [heis_zero], by simp, by simp⟩
  | cons x t ih =>
    obtain ⟨a, b, c, h, h1, h2⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx := hl x List.mem_cons_self
    rw [List.prod_cons, h]
    have hn : (((x :: t).length : ℕ) : ℤ) = (t.length : ℤ) + 1 := by simp
    rw [hn]
    have hb : |b| ≤ (t.length : ℤ) := by
      have := abs_nonneg a; linarith
    have ha : |a| ≤ (t.length : ℤ) := by
      have := abs_nonneg b; linarith
    simp only [gens, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨1 + a, b, c + b, by rw [heis_mul]; congr 1 <;> ring, ?_, ?_⟩
      · have := abs_add_le (1 : ℤ) a
        simp at this; linarith
      · have := abs_add_le c b
        nlinarith [abs_nonneg c]
    · refine ⟨-1 + a, b, c + 0 + (-1) * b, by rw [heis_mul]; congr 1 <;> ring, ?_, ?_⟩
      · have := abs_add_le (-1 : ℤ) a
        simp at this; linarith
      · have := abs_add_le c (-b)
        rw [abs_neg] at this
        have e : c + 0 + (-1) * b = c + -b := by ring
        rw [e]
        nlinarith [abs_nonneg c]
    · refine ⟨a, 1 + b, c, by rw [heis_mul]; congr 1 <;> ring, ?_, ?_⟩
      · have := abs_add_le (1 : ℤ) b
        simp at this; linarith
      · nlinarith [abs_nonneg c]
    · refine ⟨a, -1 + b, c, by rw [heis_mul]; congr 1 <;> ring, ?_, ?_⟩
      · have := abs_add_le (-1 : ℤ) b
        simp at this; linarith
      · nlinarith [abs_nonneg c]

end HeisAux

open HeisAux in
theorem OMA.solution : type_of% @OMA.S_mo_404051.main := by
  refine ⟨12, by norm_num, ?_⟩
  intro a b c
  have hW := W_general a b c
  have hne : {n | ∃ l : List Mat, (∀ x ∈ l, x ∈ gens) ∧ l.length = n ∧ l.prod = heis a b c}.Nonempty := by
    obtain ⟨l, h1, h2, h3⟩ := hW
    exact ⟨l.length, l, h1, rfl, h3⟩
  obtain ⟨l, hl1, hl2, hl3⟩ := Nat.sInf_mem hne
  obtain ⟨a', b', c', e, h1, h2⟩ := lower l hl1
  obtain ⟨rfl, rfl, rfl⟩ := heis_inj (hl3.symm.trans e)
  set n := wordLength (heis a b c) with hn
  have hn' : l.length = n := hl2
  rw [hn'] at h1 h2
  have hx1 : |(a : ℝ)| + |(b : ℝ)| ≤ n := by exact_mod_cast h1
  have hx2 : Real.sqrt |(c : ℝ)| ≤ n := by
    rw [Real.sqrt_le_left (by positivity)]
    have : |(c : ℝ)| ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2
    exact this
  have hx3 : 0 ≤ Real.sqrt |(c : ℝ)| := Real.sqrt_nonneg _
  constructor
  · rw [div_le_iff₀ (by norm_num)]
    linarith
  · -- upper bound
    by_cases hz : a = 0 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hz
      have : wordLength (heis 0 0 0) ≤ 0 := Nat.sInf_le ⟨[], by simp, rfl, by simp [heis_zero]⟩
      have h0 : (wordLength (heis 0 0 0) : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp this
      rw [h0]; simp
    · have hT : 1 ≤ |(a : ℝ)| + |(b : ℝ)| + Real.sqrt |(c : ℝ)| := by
        by_cases ha : a = 0
        · by_cases hb : b = 0
          · have hc : c ≠ 0 := fun hc => hz ⟨ha, hb, hc⟩
            have : (1 : ℝ) ≤ |(c : ℝ)| := by
              have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
              exact_mod_cast this
            have := Real.one_le_sqrt.mpr this
            linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
          · have : (1 : ℝ) ≤ |(b : ℝ)| := by
              have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
              exact_mod_cast this
            linarith [abs_nonneg (a : ℝ)]
        · have : (1 : ℝ) ≤ |(a : ℝ)| := by
            have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
            exact_mod_cast this
          linarith [abs_nonneg (b : ℝ)]
      -- bound on the integer sqrt
      set s := Nat.sqrt (c - a * b).natAbs with hs
      have hs2 : s * s ≤ (c - a * b).natAbs := Nat.sqrt_le _
      have hs3 : ((s : ℝ)) ^ 2 ≤ |(c : ℝ)| + |(a : ℝ)| * |(b : ℝ)| := by
        have : ((s * s : ℕ) : ℝ) ≤ (((c - a * b).natAbs : ℕ) : ℝ) := by exact_mod_cast hs2
        have e : (((c - a * b).natAbs : ℕ) : ℝ) = |((c - a * b : ℤ) : ℝ)| := by
          rw [Nat.cast_natAbs]; push_cast; rfl
        rw [e] at this
        push_cast at this
        have h4 : |(c : ℝ) - a * b| ≤ |(c : ℝ)| + |(a : ℝ)| * |(b : ℝ)| := by
          calc |(c : ℝ) - a * b| ≤ |(c : ℝ)| + |(a : ℝ) * b| := abs_sub _ _
            _ = _ := by rw [abs_mul]
        nlinarith
      have hsq : Real.sqrt |(c : ℝ)| ^ 2 = |(c : ℝ)| := Real.sq_sqrt (abs_nonneg _)
      have hs4 : (s : ℝ) ≤ Real.sqrt |(c : ℝ)| + (|(a : ℝ)| + |(b : ℝ)|) := by
        by_contra hcon
        push Not at hcon
        have hy : 0 ≤ Real.sqrt |(c : ℝ)| + (|(a : ℝ)| + |(b : ℝ)|) := by positivity
        have : (Real.sqrt |(c : ℝ)| + (|(a : ℝ)| + |(b : ℝ)|)) ^ 2 < (s : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hcon hy (by norm_num)
        nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ), mul_nonneg (abs_nonneg (a : ℝ)) (abs_nonneg (b : ℝ))]
      have hup : n ≤ 8 * s + 2 + a.natAbs + b.natAbs := by
        obtain ⟨l', k1, k2, k3⟩ := hW
        have := Nat.sInf_le (s := {n | ∃ l : List Mat, (∀ x ∈ l, x ∈ gens) ∧ l.length = n ∧
          l.prod = heis a b c}) ⟨l', k1, rfl, k3⟩
        exact this.trans k2
      have hup' : (n : ℝ) ≤ 8 * (s : ℝ) + 2 + |(a : ℝ)| + |(b : ℝ)| := by
        have : (n : ℝ) ≤ ((8 * s + 2 + a.natAbs + b.natAbs : ℕ) : ℝ) := by exact_mod_cast hup
        push_cast at this
        have e1 : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
        have e2 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
        rw [e1, e2] at this
        exact this
      nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
