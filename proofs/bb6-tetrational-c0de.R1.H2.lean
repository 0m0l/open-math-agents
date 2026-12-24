import OMAReductions.R_bb6_tetrational_c0de_R1

namespace OMA.P_bb6_tetrational_c0de_R1_H2

open OMA.S_bb6_tetrational_c0de
open OMA.R_bb6_tetrational_c0de_R1

def f (o : Option Cfg) : Option Cfg := o.bind step
def rep1 (k : ℕ) : List Bool := List.replicate k true
def rep0 (k : ℕ) : List Bool := List.replicate k false
def rep01 (k : ℕ) : List Bool := (List.replicate k [false, true]).flatten
def rep10 (k : ℕ) : List Bool := (List.replicate k [true, false]).flatten
def repK (k : ℕ) : List Bool := (List.replicate k [true, true, true, false, true]).flatten
def repKrev (k : ℕ) : List Bool := (List.replicate k [true, false, true, true, true]).flatten
def rep410 (k : ℕ) : List Bool := (List.replicate k [true, true, true, true, false]).flatten

def Reach0 (x y : Cfg) : Prop := ∃ m, f^[m] (some x) = some y
def Reach (x y : Cfg) : Prop := ∃ m, 0 < m ∧ f^[m] (some x) = some y

lemma f_add (m n : ℕ) (x : Option Cfg) : f^[m + n] x = f^[n] (f^[m] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma Reach0.refl (x : Cfg) : Reach0 x x := ⟨0, rfl⟩
lemma Reach.to0 {x y : Cfg} (h : Reach x y) : Reach0 x y := ⟨h.choose, h.choose_spec.2⟩

lemma Reach0.trans {x y z : Cfg} (h1 : Reach0 x y) (h2 : Reach0 y z) : Reach0 x z := by
  obtain ⟨m, hm⟩ := h1; obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, by rw [f_add, hm, hn]⟩

lemma Reach.trans0 {x y z : Cfg} (h1 : Reach x y) (h2 : Reach0 y z) : Reach x z := by
  obtain ⟨m, hm0, hm⟩ := h1; obtain ⟨n, hn⟩ := h2
  exact ⟨m + n, by omega, by rw [f_add, hm, hn]⟩

lemma rep1_snoc (k : ℕ) (L : List Bool) :
    rep1 k ++ (true :: L) = rep1 (k + 1) ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep1, List.replicate_succ, List.cons_append] at ih ⊢
    rw [ih]

lemma rep1_add (a b : ℕ) : rep1 (a + b) = rep1 a ++ rep1 b := List.replicate_add a b true

lemma rep10_snoc (k : ℕ) (R : List Bool) :
    rep10 k ++ (true :: false :: R) = rep10 (k + 1) ++ R := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep10, List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

lemma repKrev_snoc (k : ℕ) (L : List Bool) :
    repKrev k ++ (true :: false :: true :: true :: true :: L) = repKrev (k + 1) ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repKrev, List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

lemma rep10_shift (k : ℕ) (R : List Bool) :
    rep10 k ++ (true :: R) = true :: (rep01 k ++ R) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    simp only [rep01, rep10, List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

lemma repKrev_to_410 (k : ℕ) (L : List Bool) :
    repKrev k ++ (true :: false :: L) = true :: false :: (rep410 k ++ L) := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [repKrev, rep410, List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

lemma repK_snoc (k : ℕ) (R : List Bool) :
    repK k ++ (true :: true :: true :: false :: true :: R) = repK (k + 1) ++ R := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    simp only [repK, List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

lemma repKrev_to_K (k : ℕ) (R : List Bool) :
    repKrev k ++ (true :: false :: true :: R) = true :: false :: true :: (repK k ++ R) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    simp only [repKrev, repK, List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at ih ⊢
    rw [ih]

lemma sweep_right (n : ℕ) (L R : List Bool) :
    Reach0 ⟨.E, L, false, rep1 (n + 2) ++ R⟩ ⟨.E, rep1 n ++ L, false, true :: true :: R⟩ := by
  induction n generalizing L with
  | zero => exact Reach0.refl _
  | succ n ih =>
    have h5 : Reach0 ⟨.E, L, false, true :: true :: true :: (rep1 n ++ R)⟩
        ⟨.E, true :: L, false, true :: true :: (rep1 n ++ R)⟩ := ⟨5, rfl⟩
    have hR : rep1 (n + 1 + 2) ++ R = true :: true :: true :: (rep1 n ++ R) := by
      simp [rep1, List.replicate_succ]
    have hR2 : rep1 (n + 2) ++ R = true :: true :: (rep1 n ++ R) := by
      simp [rep1, List.replicate_succ]
    rw [hR]
    have h := h5.trans (by rw [← hR2]; exact ih (true :: L))
    rwa [rep1_snoc] at h

lemma sweep_E_left (n : ℕ) (L R : List Bool) :
    Reach0 ⟨.E, (rep1 n ++ L).tail, (rep1 n ++ L).headD false, R⟩
      ⟨.E, L.tail, L.headD false, rep1 n ++ R⟩ := by
  induction n generalizing R with
  | zero => exact Reach0.refl _
  | succ n ih =>
    have h1 : Reach0 ⟨.E, rep1 n ++ L, true, R⟩
        ⟨.E, (rep1 n ++ L).tail, (rep1 n ++ L).headD false, true :: R⟩ := ⟨1, rfl⟩
    have h := h1.trans (ih (true :: R))
    rwa [rep1_snoc] at h

lemma sweep_E_left_rep0 (n i : ℕ) (R : List Bool) :
    Reach0 ⟨.E, (rep1 n ++ rep0 i).tail, (rep1 n ++ rep0 i).headD false, R⟩
      ⟨.E, rep0 (i - 1), false, rep1 n ++ R⟩ := by
  have h := sweep_E_left n (rep0 i) R
  have htl : (rep0 i).tail = rep0 (i - 1) := by cases i <;> rfl
  have hhd : (rep0 i).headD false = false := by cases i <;> rfl
  rwa [htl, hhd] at h

lemma sweep_E_left_false (n : ℕ) (L R : List Bool) :
    Reach0 ⟨.E, (rep1 n ++ (false :: L)).tail, (rep1 n ++ (false :: L)).headD false, R⟩
      ⟨.E, L, false, rep1 n ++ R⟩ := by
  simpa using sweep_E_left n (false :: L) R

lemma sweep_right_k (k : ℕ) (L R : List Bool) :
    Reach0 ⟨.E, L, false, true :: (repK k ++ (true :: R))⟩
      ⟨.E, repKrev k ++ L, false, true :: true :: R⟩ := by
  induction k generalizing L with
  | zero => exact Reach0.refl _
  | succ k ih =>
    have h13 : Reach0 ⟨.E, L, false, true :: true :: true :: true :: false :: true :: (repK k ++ (true :: R))⟩
        ⟨.E, true :: false :: true :: true :: true :: L, false, true :: (repK k ++ (true :: R))⟩ := by
      cases k with
      | zero => exact ⟨13, rfl⟩
      | succ k' => exact ⟨13, rfl⟩
    have h := h13.trans (ih (true :: false :: true :: true :: true :: L))
    simpa [repK, List.replicate_succ, repKrev_snoc] using h

lemma sweep_A0_k (k : ℕ) (L R : List Bool) :
    Reach0 ⟨.A, rep410 k ++ L, false, true :: false :: R⟩
      ⟨.A, L, false, true :: false :: (repKrev k ++ R)⟩ := by
  induction k generalizing R with
  | zero => exact Reach0.refl _
  | succ k ih =>
    have h9 : Reach0 ⟨.A, true :: true :: true :: true :: false :: (rep410 k ++ L), false, true :: false :: R⟩
        ⟨.A, rep410 k ++ L, false, true :: false :: true :: false :: true :: true :: true :: R⟩ := ⟨9, rfl⟩
    have h := h9.trans (ih (true :: false :: true :: true :: true :: R))
    simpa [rep410, List.replicate_succ, repKrev_snoc] using h

lemma sweep_E0_k_to_A1 (k : ℕ) (L R : List Bool) :
    Reach0 ⟨.E, rep410 k ++ (true :: L), false, true :: false :: true :: false :: true :: true :: R⟩
      ⟨.A, L, true, true :: (repK (k + 1) ++ (true :: R))⟩ := by
  cases k with
  | zero =>
    exact ⟨5, rfl⟩
  | succ k =>
    have h9 : Reach0 ⟨.E, true :: true :: true :: true :: false :: (rep410 k ++ (true :: L)), false,
        true :: false :: true :: false :: true :: true :: R⟩
        ⟨.A, rep410 k ++ (true :: L), false,
        true :: false :: true :: false :: true :: true :: true :: true :: false :: true :: true :: R⟩ := ⟨9, rfl⟩
    have hk := sweep_A0_k k (true :: L) (true :: false :: true :: true :: true :: true :: false :: true :: true :: R)
    have hrew : repKrev k ++ (true :: false :: true :: true :: true :: true :: false :: true :: true :: R) =
        true :: false :: true :: (repK (k + 1) ++ (true :: R)) := by
      rw [repKrev_to_K, repK_snoc]
    rw [hrew] at hk
    have h5 : Reach0 ⟨.A, true :: L, false,
        true :: false :: true :: false :: true :: (repK (k + 1) ++ (true :: R))⟩
        ⟨.A, L, true, true :: (repK (k + 2) ++ (true :: R))⟩ := ⟨5, rfl⟩
    exact h9.trans (hk.trans h5)

lemma sweep_A1_pairs (m : ℕ) (L R : List Bool) :
    Reach0 ⟨.A, rep1 (2 * m) ++ L, true, R⟩
      ⟨.A, L, true, rep10 m ++ R⟩ := by
  induction m generalizing R with
  | zero => exact Reach0.refl _
  | succ m ih =>
    have h2 : Reach0 ⟨.A, true :: true :: (rep1 (2 * m) ++ L), true, R⟩
        ⟨.A, rep1 (2 * m) ++ L, true, true :: false :: R⟩ := ⟨2, rfl⟩
    have hrew : rep1 (2 * (m + 1)) ++ L = true :: true :: (rep1 (2 * m) ++ L) := by
      have : 2 * (m + 1) = 2 + 2 * m := by omega
      rw [this, rep1_add, List.append_assoc]; rfl
    rw [hrew]
    have h := h2.trans (ih (true :: false :: R))
    rwa [rep10_snoc] at h

lemma step_C1_rep0 (i : ℕ) (R : List Bool) :
    Reach0 ⟨.C, rep0 i, true, R⟩ ⟨.A, rep0 (i - 1), false, true :: R⟩ := by
  cases i <;> exact ⟨1, rfl⟩

lemma step_D1_rep0_r (L : List Bool) (j : ℕ) :
    Reach0 ⟨.D, L, true, rep0 j⟩ ⟨.E, true :: L, false, rep0 (j - 1)⟩ := by
  cases j <;> exact ⟨1, rfl⟩

lemma step_E0_rep0_r (L : List Bool) (j : ℕ) :
    Reach0 ⟨.E, L, false, rep0 j⟩ ⟨.B, true :: L, false, rep0 (j - 1)⟩ := by
  cases j <;> exact ⟨1, rfl⟩

lemma prefix_a1 (i : ℕ) (R : List Bool) :
    Reach ⟨.E, rep0 i, false, true :: false :: true :: false :: R⟩
      ⟨.E, true :: false :: true :: true :: true :: rep0 (i - 1), false, R⟩ := by
  have h4 : Reach ⟨.E, rep0 i, false, true :: false :: true :: false :: R⟩
      ⟨.C, rep0 i, true, true :: true :: true :: false :: R⟩ := ⟨4, by omega, rfl⟩
  have h1 := step_C1_rep0 i (true :: true :: true :: false :: R)
  have h13 : Reach0 ⟨.A, rep0 (i - 1), false, true :: true :: true :: true :: false :: R⟩
      ⟨.E, true :: false :: true :: true :: true :: rep0 (i - 1), false, R⟩ := ⟨13, rfl⟩
  exact h4.trans0 (h1.trans h13)

lemma prefix_a0 (i : ℕ) (R : List Bool) :
    Reach ⟨.E, rep0 i, false, false :: true :: false :: R⟩
      ⟨.E, true :: false :: true :: true :: rep0 (i - 1), false, R⟩ := by
  have h2 : Reach ⟨.E, rep0 i, false, false :: true :: false :: R⟩
      ⟨.C, rep0 i, true, true :: true :: false :: R⟩ := ⟨2, by omega, rfl⟩
  have h1 := step_C1_rep0 i (true :: true :: false :: R)
  have h8 : Reach0 ⟨.A, rep0 (i - 1), false, true :: true :: true :: false :: R⟩
      ⟨.E, true :: false :: true :: true :: rep0 (i - 1), false, R⟩ := ⟨8, rfl⟩
  exact h2.trans0 (h1.trans h8)

/-- Unified c>=2 middle+end for a=1 (t=3) and a=0 (t=2), with b = b' + 3. -/
lemma cge2_finish (t b' i : ℕ) (R : List Bool) :
    Reach0 ⟨.E, true :: false :: (rep1 t ++ rep0 i), false,
        rep1 (b' + 3) ++ (false :: true :: false :: true :: R)⟩
      ⟨.E, rep0 (i - 1), false,
        rep1 (b' + t) ++ (false :: true :: false :: rep1 7 ++ R)⟩ := by
  have h1 := sweep_right (b' + 1) (true :: false :: (rep1 t ++ rep0 i)) (false :: true :: false :: true :: R)
  have hturn1 : Reach0 ⟨.E, rep1 (b' + 1) ++ (true :: false :: (rep1 t ++ rep0 i)), false,
      true :: true :: false :: true :: false :: true :: R⟩
      ⟨.E, (rep1 (b' + 2) ++ (false :: (rep1 t ++ rep0 i))).tail,
        (rep1 (b' + 2) ++ (false :: (rep1 t ++ rep0 i))).headD false,
        false :: true :: false :: true :: true :: true :: true :: R⟩ := by
    rw [rep1_snoc]
    exact ⟨11, rfl⟩
  have hleft1 := sweep_E_left_false (b' + 2) (rep1 t ++ rep0 i)
    (false :: true :: false :: true :: true :: true :: true :: R)
  have h2 := sweep_right b' (rep1 t ++ rep0 i) (false :: true :: false :: true :: true :: true :: true :: R)
  have hturn2 : Reach0 ⟨.E, rep1 b' ++ (rep1 t ++ rep0 i), false,
      true :: true :: false :: true :: false :: true :: true :: true :: true :: R⟩
      ⟨.E, (rep1 (b' + t) ++ rep0 i).tail, (rep1 (b' + t) ++ rep0 i).headD false,
        false :: true :: false :: rep1 7 ++ R⟩ := by
    rw [rep1_add, List.append_assoc]
    exact ⟨11, rfl⟩
  have hleft2 := sweep_E_left_rep0 (b' + t) i (false :: true :: false :: rep1 7 ++ R)
  exact h1.trans (hturn1.trans (hleft1.trans (h2.trans (hturn2.trans hleft2))))

/-- Unified c=1 middle sweep to A>1 before sweep_A1_pairs. -/
lemma c1_to_A1 (b' k j : ℕ) (L0 : List Bool) :
    Reach0 ⟨.E, true :: false :: L0, false,
        rep1 (b' + 3) ++ (false :: true :: (repK k ++ (true :: rep0 j)))⟩
      ⟨.A, rep1 (b' + 2) ++ (false :: L0), true,
        true :: (repK (k + 1) ++ (true :: rep0 (j - 1 - 1)))⟩ := by
  have h1 := sweep_right (b' + 1) (true :: false :: L0) (false :: true :: (repK k ++ (true :: rep0 j)))
  have h3 : Reach0 ⟨.E, rep1 (b' + 1) ++ (true :: false :: L0), false,
      true :: true :: false :: true :: (repK k ++ (true :: rep0 j))⟩
      ⟨.E, true :: false :: (rep1 (b' + 3) ++ (false :: L0)), false,
        true :: (repK k ++ (true :: rep0 j))⟩ := by
    rw [rep1_snoc]
    have : rep1 (b' + 3) ++ (false :: L0) = true :: (rep1 (b' + 2) ++ (false :: L0)) := rfl
    rw [this]
    exact ⟨3, rfl⟩
  have hk := sweep_right_k k (true :: false :: (rep1 (b' + 3) ++ (false :: L0))) (rep0 j)
  rw [repKrev_to_410] at hk
  have ht1 : Reach0 ⟨.E, true :: false :: (rep410 k ++ (rep1 (b' + 3) ++ (false :: L0))), false, true :: true :: rep0 j⟩
      ⟨.D, false :: true :: true :: false :: (rep410 k ++ (rep1 (b' + 3) ++ (false :: L0))), true, rep0 j⟩ := ⟨2, rfl⟩
  have ht2 := step_D1_rep0_r (false :: true :: true :: false :: (rep410 k ++ (rep1 (b' + 3) ++ (false :: L0)))) j
  have ht3 := step_E0_rep0_r (true :: false :: true :: true :: false :: (rep410 k ++ (rep1 (b' + 3) ++ (false :: L0)))) (j - 1)
  have ht4 : Reach0 ⟨.B, true :: true :: false :: true :: true :: false :: (rep410 k ++ (rep1 (b' + 3) ++ (false :: L0))), false, rep0 (j - 1 - 1)⟩
      ⟨.E, rep410 k ++ (true :: (rep1 (b' + 2) ++ (false :: L0))), false,
        true :: false :: true :: false :: true :: true :: rep0 (j - 1 - 1)⟩ := ⟨6, rfl⟩
  have hback := sweep_E0_k_to_A1 k (rep1 (b' + 2) ++ (false :: L0)) (rep0 (j - 1 - 1))
  exact h1.trans (h3.trans (hk.trans (ht1.trans (ht2.trans (ht3.trans (ht4.trans hback))))))

end OMA.P_bb6_tetrational_c0de_R1_H2

open OMA.S_bb6_tetrational_c0de OMA.R_bb6_tetrational_c0de_R1 OMA.P_bb6_tetrational_c0de_R1_H2 in
theorem OMA.solution : OMA.R_bb6_tetrational_c0de_R1.H2 := by
  intro X hX F hF a b c k i j hcond
  have hXeq : ∀ a b c k i j, X a b c k i j = ⟨.E, rep0 i, false,
      rep1 a ++ (false :: true :: false :: (rep1 b ++ (rep01 c ++ (repK k ++ (true :: rep0 j)))))⟩ := by
    intro a b c k i j; rw [hX]; simp [rep1, rep0, rep01, repK, List.append_assoc]
  rw [hF]
  rcases hcond with ⟨rfl, hc3, rfl | hb3⟩ | ⟨rfl, rfl, rfl | ⟨hb3, hk1⟩⟩ |
    ⟨rfl, hc3, hb3⟩ | ⟨rfl, rfl, hb3, hk1⟩ |
    ⟨rfl, rfl, hbmod, hb3⟩ | ⟨rfl, rfl, ⟨hbmod, hb10⟩ | ⟨hbmod, hb5⟩⟩
  · -- 1a: a=1, b=1, c>=3 -> (2, 4, c-1, k)
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    simp only [show ¬ (2 ≤ (1 : ℕ)) by omega, show (2 : ℕ) ≤ c' + 2 by omega, and_self, if_false, if_true]
    have hR : Reach (X 1 1 (c' + 2) k i j) (X 2 4 (c' + 1) k (i - 1 - 1) j) := by
      rw [hXeq, hXeq]
      have hp := prefix_a1 i (true :: false :: true :: false :: true :: (rep01 c' ++ (repK k ++ (true :: rep0 j))))
      have h9 : Reach0 ⟨.E, true :: false :: true :: true :: true :: rep0 (i - 1), false,
          true :: false :: true :: false :: true :: (rep01 c' ++ (repK k ++ (true :: rep0 j)))⟩
          ⟨.E, (rep1 2 ++ rep0 (i - 1)).tail, (rep1 2 ++ rep0 (i - 1)).headD false,
            false :: true :: false :: rep1 4 ++ (false :: true :: (rep01 c' ++ (repK k ++ (true :: rep0 j))))⟩ := ⟨8, rfl⟩
      have hl := sweep_E_left_rep0 2 (i - 1) (false :: true :: false :: rep1 4 ++ (false :: true :: (rep01 c' ++ (repK k ++ (true :: rep0 j)))))
      simpa [rep1, rep01, List.replicate_succ, List.append_assoc] using hp.trans0 (h9.trans hl)
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1, j, hm, by change f^[m] _ = _; simpa [show c' + 2 - 1 = c' + 1 by omega] using hstep⟩
  · -- 1b: a=1, b>=3, c>=3 -> (b, 7, c-2, k)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 3 := ⟨c - 3, by omega⟩
    simp only [show ¬ (2 ≤ (1 : ℕ)) by omega, show (2 : ℕ) ≤ c' + 3 by omega,
      show b' + 3 ≠ 1 by omega, show c' + 3 ≠ 2 by omega, and_self, if_false, if_true]
    have hR : Reach (X 1 (b' + 3) (c' + 3) k i j) (X (b' + 3) 7 (c' + 1) k (i - 1 - 1) j) := by
      rw [hXeq, hXeq]
      have hp := prefix_a1 i (rep1 (b' + 3) ++ (false :: true :: false :: true :: (rep01 (c' + 1) ++ (repK k ++ (true :: rep0 j)))))
      have hf := cge2_finish 3 b' (i - 1) (rep01 (c' + 1) ++ (repK k ++ (true :: rep0 j)))
      simpa [rep1, rep01, List.replicate_succ, List.append_assoc] using hp.trans0 hf
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1, j, hm, by change f^[m] _ = _; simpa [show c' + 3 - 2 = c' + 1 by omega] using hstep⟩
  · -- 2a: a=1, b=1, c=2 -> (2, 4, 1, k)
    simp only [show ¬ (2 ≤ (1 : ℕ)) by omega, show (2 : ℕ) ≤ 2 by omega, and_self, if_false, if_true]
    have hR : Reach (X 1 1 2 k i j) (X 2 4 1 k (i - 1 - 1) j) := by
      rw [hXeq, hXeq]
      have hp := prefix_a1 i (true :: false :: true :: false :: true :: (repK k ++ (true :: rep0 j)))
      have h8 : Reach0 ⟨.E, true :: false :: true :: true :: true :: rep0 (i - 1), false,
          true :: false :: true :: false :: true :: (repK k ++ (true :: rep0 j))⟩
          ⟨.E, (rep1 2 ++ rep0 (i - 1)).tail, (rep1 2 ++ rep0 (i - 1)).headD false,
            false :: true :: false :: rep1 4 ++ (false :: true :: (repK k ++ (true :: rep0 j)))⟩ := ⟨8, rfl⟩
      have hl := sweep_E_left_rep0 2 (i - 1) (false :: true :: false :: rep1 4 ++ (false :: true :: (repK k ++ (true :: rep0 j))))
      simpa [rep1, rep01, List.append_assoc] using hp.trans0 (h8.trans hl)
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1, j, hm, hstep⟩
  · -- 2b: a=1, b>=3, c=2, k>=1 -> (b, 10, 1, k-1)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [show ¬ (2 ≤ (1 : ℕ)) by omega, show (2 : ℕ) ≤ 2 by omega,
      show b' + 3 ≠ 1 by omega, and_self, if_false, if_true, Nat.add_sub_cancel]
    have hR : Reach (X 1 (b' + 3) 2 (k' + 1) i j) (X (b' + 3) 10 1 k' (i - 1 - 1) j) := by
      rw [hXeq, hXeq]
      have hp := prefix_a1 i (rep1 (b' + 3) ++ (false :: true :: false :: true :: (repK (k' + 1) ++ (true :: rep0 j))))
      have hf := cge2_finish 3 b' (i - 1) (repK (k' + 1) ++ (true :: rep0 j))
      simpa [rep1, rep01, repK, List.replicate_succ, List.append_assoc] using hp.trans0 hf
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1, j, hm, hstep⟩
  · -- 3: a=0, b>=3, c>=3 -> (b-1, 7, c-2, k)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 3 := ⟨c - 3, by omega⟩
    simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, show (0 : ℕ) ≠ 1 by omega,
      show (2 : ℕ) ≤ c' + 3 by omega, show c' + 3 ≠ 2 by omega, false_and, and_self, if_false, if_true]
    have hR : Reach (X 0 (b' + 3) (c' + 3) k i j) (X (b' + 2) 7 (c' + 1) k (i - 1 - 1) j) := by
      rw [hXeq, hXeq]
      have hp := prefix_a0 i (rep1 (b' + 3) ++ (false :: true :: false :: true :: (rep01 (c' + 1) ++ (repK k ++ (true :: rep0 j)))))
      have hf := cge2_finish 2 b' (i - 1) (rep01 (c' + 1) ++ (repK k ++ (true :: rep0 j)))
      simpa [rep1, rep01, List.replicate_succ, List.append_assoc] using hp.trans0 hf
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1, j, hm, by change f^[m] _ = _; simpa [show b' + 3 - 1 = b' + 2 by omega, show c' + 3 - 2 = c' + 1 by omega] using hstep⟩
  · -- 4: a=0, b>=3, c=2, k>=1 -> (b-1, 10, 1, k-1)
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, show (0 : ℕ) ≠ 1 by omega,
      show (2 : ℕ) ≤ 2 by omega, false_and, and_self, if_false, if_true, Nat.add_sub_cancel]
    have hR : Reach (X 0 (b' + 3) 2 (k' + 1) i j) (X (b' + 2) 10 1 k' (i - 1 - 1) j) := by
      rw [hXeq, hXeq]
      have hp := prefix_a0 i (rep1 (b' + 3) ++ (false :: true :: false :: true :: (repK (k' + 1) ++ (true :: rep0 j))))
      have hf := cge2_finish 2 b' (i - 1) (repK (k' + 1) ++ (true :: rep0 j))
      simpa [rep1, rep01, repK, List.replicate_succ, List.append_assoc] using hp.trans0 hf
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1, j, hm, by change f^[m] _ = _; simpa [show b' + 3 - 1 = b' + 2 by omega] using hstep⟩
  · -- 5: a=1, c=1, b odd >= 3 -> (2, 1, (b-1)/2, k+1)
    obtain ⟨m', rfl⟩ : ∃ m', b = 2 * m' + 3 := ⟨(b - 3) / 2, by omega⟩
    simp only [show ¬ (2 ≤ (1 : ℕ)) by omega, show ¬ ((2 : ℕ) ≤ 1) by omega, and_false, if_false, if_true]
    have hR : Reach (X 1 (2 * m' + 3) 1 k i j) (X 2 1 (m' + 1) (k + 1) (i - 1 - 1) (j - 1 - 1)) := by
      rw [hXeq, hXeq]
      have hp := prefix_a1 i (rep1 (2 * m' + 3) ++ (false :: true :: (repK k ++ (true :: rep0 j))))
      have hmid := c1_to_A1 (2 * m') k j (rep1 3 ++ rep0 (i - 1))
      have hpairs := sweep_A1_pairs (m' + 1) (false :: (rep1 3 ++ rep0 (i - 1))) (true :: (repK (k + 1) ++ (true :: rep0 (j - 1 - 1))))
      rw [rep10_shift] at hpairs
      have hfin : Reach0 ⟨.A, false :: (rep1 3 ++ rep0 (i - 1)), true,
            true :: (rep01 (m' + 1) ++ (repK (k + 1) ++ (true :: rep0 (j - 1 - 1))))⟩
          ⟨.E, (rep1 2 ++ rep0 (i - 1)).tail, (rep1 2 ++ rep0 (i - 1)).headD false,
            false :: true :: false :: true :: (rep01 (m' + 1) ++ (repK (k + 1) ++ (true :: rep0 (j - 1 - 1))))⟩ := ⟨3, rfl⟩
      have hl := sweep_E_left_rep0 2 (i - 1) (false :: true :: false :: true :: (rep01 (m' + 1) ++ (repK (k + 1) ++ (true :: rep0 (j - 1 - 1)))))
      have h2m : 2 * (m' + 1) = 2 * m' + 2 := by omega
      rw [h2m] at hpairs
      simpa [rep1, rep01, List.append_assoc] using hp.trans0 (hmid.trans (hpairs.trans (hfin.trans hl)))
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1, j - 1 - 1, hm, by change f^[m] _ = _; simpa [show (2 * m' + 3 - 1) / 2 = m' + 1 by omega] using hstep⟩
  · -- 6a: a=0, c=1, b even >= 10 -> (5, 4, b/2 - 3, k+1)
    obtain ⟨m', rfl⟩ : ∃ m', b = 2 * m' + 10 := ⟨(b - 10) / 2, by omega⟩
    simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, show (0 : ℕ) ≠ 1 by omega, show ¬ ((2 : ℕ) ≤ 1) by omega,
      show (2 * m' + 10) % 2 = 0 by omega, false_and, and_false, if_false, if_true]
    have hR : Reach (X 0 (2 * m' + 10) 1 k i j) (X 5 4 (m' + 2) (k + 1) (i - 1 - 1 - 1 - 1) (j - 1 - 1)) := by
      rw [hXeq, hXeq]
      have hp := prefix_a0 i (rep1 (2 * m' + 10) ++ (false :: true :: (repK k ++ (true :: rep0 j))))
      have hmid := c1_to_A1 (2 * m' + 7) k j (rep1 2 ++ rep0 (i - 1))
      have hpairs := sweep_A1_pairs (m' + 4) (true :: false :: (rep1 2 ++ rep0 (i - 1))) (true :: (repK (k + 1) ++ (true :: rep0 (j - 1 - 1))))
      rw [rep10_shift] at hpairs
      -- Now at ⟨.A, true :: false :: true :: true :: rep0 (i - 1), true, true :: (rep01 (m' + 4) ++ ...)⟩
      -- Note m' + 4 = (m' + 2) + 2, so rep01 (m' + 4) = false :: true :: false :: true :: rep01 (m' + 2)!
      set tail0 := rep01 (m' + 2) ++ (repK (k + 1) ++ (true :: rep0 (j - 1 - 1)))
      have h1 : Reach0 ⟨.A, true :: false :: true :: true :: rep0 (i - 1), true,
            true :: false :: true :: false :: true :: tail0⟩
          ⟨.C, rep0 (i - 1), true, false :: true :: true :: true :: true :: false :: true :: false :: true :: tail0⟩ := ⟨8, rfl⟩
      have h2 := step_C1_rep0 (i - 1) (false :: true :: true :: true :: true :: false :: true :: false :: true :: tail0)
      have h3 : Reach0 ⟨.A, rep0 (i - 1 - 1), false,
            true :: false :: true :: true :: true :: true :: false :: true :: false :: true :: tail0⟩
          ⟨.C, rep0 (i - 1 - 1), true,
            true :: true :: true :: true :: true :: true :: false :: true :: false :: true :: tail0⟩ := ⟨4, rfl⟩
      have h4 := step_C1_rep0 (i - 1 - 1) (true :: true :: true :: true :: true :: true :: false :: true :: false :: true :: tail0)
      have h5 : Reach0 ⟨.A, rep0 (i - 1 - 1 - 1), false,
            true :: true :: true :: true :: true :: true :: true :: false :: true :: false :: true :: tail0⟩
          ⟨.E, (rep1 5 ++ rep0 (i - 1 - 1 - 1)).tail, (rep1 5 ++ rep0 (i - 1 - 1 - 1)).headD false,
            false :: true :: false :: rep1 4 ++ tail0⟩ := ⟨36, rfl⟩
      have hl := sweep_E_left_rep0 5 (i - 1 - 1 - 1) (false :: true :: false :: rep1 4 ++ tail0)
      have h2m : rep1 (2 * m' + 7 + 2) ++ (false :: (rep1 2 ++ rep0 (i - 1))) =
          rep1 (2 * (m' + 4)) ++ (true :: false :: (rep1 2 ++ rep0 (i - 1))) := by
        have : 2 * m' + 7 + 2 = 2 * (m' + 4) + 1 := by omega
        rw [this, rep1_add, List.append_assoc]; rfl
      rw [h2m] at hmid
      have hr01 : rep01 (m' + 4) ++ (repK (k + 1) ++ (true :: rep0 (j - 1 - 1))) =
          false :: true :: false :: true :: tail0 := by
        simp [tail0, rep01, List.replicate_succ, List.append_assoc]
      rw [hr01] at hpairs
      simpa [tail0, rep1, rep01, List.append_assoc] using
        hp.trans0 (hmid.trans (hpairs.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans hl)))))))
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1 - 1 - 1, j - 1 - 1, hm, by change f^[m] _ = _; simpa [show (2 * m' + 10) / 2 - 3 = m' + 2 by omega] using hstep⟩
  · -- 6b: a=0, c=1, b odd >= 5 -> (1, 1, (b-1)/2, k+1)
    obtain ⟨m', rfl⟩ : ∃ m', b = 2 * m' + 5 := ⟨(b - 5) / 2, by omega⟩
    simp only [show ¬ (2 ≤ (0 : ℕ)) by omega, show (0 : ℕ) ≠ 1 by omega, show ¬ ((2 : ℕ) ≤ 1) by omega,
      show (2 * m' + 5) % 2 ≠ 0 by omega, false_and, and_false, if_false]
    have hR : Reach (X 0 (2 * m' + 5) 1 k i j) (X 1 1 (m' + 2) (k + 1) (i - 1 - 1) (j - 1 - 1)) := by
      rw [hXeq, hXeq]
      have hp := prefix_a0 i (rep1 (2 * m' + 5) ++ (false :: true :: (repK k ++ (true :: rep0 j))))
      have hmid := c1_to_A1 (2 * m' + 2) k j (rep1 2 ++ rep0 (i - 1))
      have hpairs := sweep_A1_pairs (m' + 2) (false :: (rep1 2 ++ rep0 (i - 1))) (true :: (repK (k + 1) ++ (true :: rep0 (j - 1 - 1))))
      rw [rep10_shift] at hpairs
      have hfin : Reach0 ⟨.A, false :: (rep1 2 ++ rep0 (i - 1)), true,
            true :: (rep01 (m' + 2) ++ (repK (k + 1) ++ (true :: rep0 (j - 1 - 1))))⟩
          ⟨.E, (rep1 1 ++ rep0 (i - 1)).tail, (rep1 1 ++ rep0 (i - 1)).headD false,
            false :: true :: false :: true :: (rep01 (m' + 2) ++ (repK (k + 1) ++ (true :: rep0 (j - 1 - 1))))⟩ := ⟨3, rfl⟩
      have hl := sweep_E_left_rep0 1 (i - 1) (false :: true :: false :: true :: (rep01 (m' + 2) ++ (repK (k + 1) ++ (true :: rep0 (j - 1 - 1)))))
      have h2m : 2 * (m' + 2) = 2 * m' + 2 + 2 := by omega
      rw [h2m] at hpairs
      simpa [rep1, rep01, List.append_assoc] using hp.trans0 (hmid.trans (hpairs.trans (hfin.trans hl)))
    obtain ⟨m, hm, hstep⟩ := hR
    exact ⟨m, i - 1 - 1, j - 1 - 1, hm, by change f^[m] _ = _; simpa [show (2 * m' + 5 - 1) / 2 = m' + 2 by omega, show (2 * m' + 4) / 2 = m' + 2 by omega] using hstep⟩
