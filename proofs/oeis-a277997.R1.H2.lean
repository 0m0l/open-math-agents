import OMAReductions.R_oeis_a277997_R1

open OMA.S_oeis_a277997

namespace OMA.Proof_oeis_a277997_R1_H2

private lemma absDiff_add_left (h p : ℕ) : absDiff (h + p) h = p := by
  simp [absDiff]

private lemma next_spec (l : List ℕ) (hh : 1 ≤ l.headD 0) :
    let c := next l
    0 < c ∧ ¬ c.Prime ∧ c ∉ l ∧ (absDiff c (l.headD 0)).Prime ∧
      absDiff c (l.headD 0) ∉ diffs l := by
  set h := l.headD 0
  set N := l.sum + (diffs l).sum + 2
  have hne : h + 1 ≠ 0 := by omega
  have hcop : Nat.Coprime 1 (h + 1) := Nat.coprime_one_left _
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (n := N) hne hcop
  have hmem : (h + p) ∈ {c : ℕ | 0 < c ∧ ¬ c.Prime ∧ c ∉ l ∧ (absDiff c h).Prime ∧
      absDiff c h ∉ diffs l} := by
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro hcp
      have hdvd : (h + 1) ∣ (h + p) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        have : p % (h + 1) = 1 % (h + 1) := hp_mod
        rw [Nat.add_mod, this, ← Nat.add_mod, Nat.mod_self]
      rcases hcp.eq_one_or_self_of_dvd (h + 1) hdvd with h1 | h2
      · omega
      · have : 2 ≤ p := hp_prime.two_le
        omega
    · intro hc
      have hle : h + p ≤ l.sum := List.le_sum_of_mem hc
      omega
    · rw [absDiff_add_left]
      exact hp_prime
    · rw [absDiff_add_left]
      intro hd
      have hle : p ≤ (diffs l).sum := List.le_sum_of_mem hd
      omega
  exact Nat.sInf_mem ⟨h + p, hmem⟩

private lemma terms_headD_pos (k : ℕ) : 1 ≤ (terms k).headD 0 := by
  cases k with
  | zero => simp [terms]
  | succ k =>
    have ih := terms_headD_pos k
    have hspec := next_spec (terms k) ih
    simpa [terms] using Nat.succ_le_of_lt hspec.1

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

private lemma terms_ne_nil (k : ℕ) : terms k ≠ [] := by
  intro h
  have := terms_length k
  simp [h] at this

private lemma terms_headD_eq_a (k : ℕ) : (terms k).headD 0 = a (k + 1) := by
  unfold a
  have hlen := terms_length k
  rw [Nat.add_sub_cancel]
  cases ht : terms k with
  | nil => exact absurd ht (terms_ne_nil k)
  | cons x xs =>
    have hxs : xs.length = k := by
      have := terms_length k
      rw [ht] at this
      simpa using this
    simp [terms, List.reverse_cons, ht, List.getD_eq_getElem?_getD, hxs]

private lemma diffs_cons_cons (x y : ℕ) (l : List ℕ) :
    diffs (x :: y :: l) = absDiff x y :: diffs (y :: l) := by
  simp [diffs]

private lemma terms_invariants (k : ℕ) :
    (terms k).Nodup ∧ (diffs (terms k)).Nodup ∧
      (∀ x ∈ terms k, ¬ x.Prime) ∧ (∀ d ∈ diffs (terms k), d.Prime) := by
  induction k with
  | zero =>
    simp [terms, diffs, Nat.not_prime_one]
  | succ k ih =>
    rcases ih with ⟨hnd, hdnd, hnp, hp⟩
    have hpos := terms_headD_pos k
    have hspec := next_spec (terms k) hpos
    have hstep : terms (k + 1) = next (terms k) :: terms k := rfl
    rw [hstep]
    cases ht : terms k with
    | nil => exact absurd ht (terms_ne_nil k)
    | cons y ys =>
      rw [ht] at hnd hdnd hnp hp hspec
      simp only [List.headD_cons] at hspec
      rcases hspec with ⟨_, hc_np, hc_not, hd_p, hd_not⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨hc_not, hnd⟩
      · rw [diffs_cons_cons]
        exact List.nodup_cons.mpr ⟨hd_not, hdnd⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hc_np
        · exact hnp x hx
      · intro d hd
        rw [diffs_cons_cons] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hd_p
        · exact hp d hd

private lemma terms_reverse_getElem? (k m : ℕ) (hm : m ≤ k) :
    (terms k).reverse[m]? = some (a (m + 1)) := by
  induction k with
  | zero =>
    have : m = 0 := Nat.le_zero.mp hm
    subst this
    simp [terms, a]
  | succ k ih =>
    rw [terms, List.reverse_cons]
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · have hlen : (terms k).reverse.length = k + 1 := by
        simp [terms_length]
      rw [List.getElem?_append_right (by omega), hlen]
      simp [← terms_headD_eq_a (k + 1), terms]
    · have hlen : (terms k).reverse.length = k + 1 := by
        simp [terms_length]
      rw [List.getElem?_append_left (by omega)]
      exact ih (Nat.lt_succ_iff.mp hlt)

private lemma a_injective : Function.Injective (fun n => a (n + 1)) := by
  intro m n hmn
  dsimp at hmn
  set k := max m n
  have hnd : (terms k).reverse.Nodup := (List.nodup_reverse).mpr (terms_invariants k).1
  have hm_eq := terms_reverse_getElem? k m (le_max_left m n)
  have hn_eq := terms_reverse_getElem? k n (le_max_right m n)
  have hm_lt : m < (terms k).reverse.length := by simp [terms_length, k]
  have hn_lt : n < (terms k).reverse.length := by simp [terms_length, k]
  have hgetm : (terms k).reverse[m] = a (m + 1) := by
    rw [List.getElem?_eq_getElem hm_lt] at hm_eq
    exact Option.some.inj hm_eq
  have hgetn : (terms k).reverse[n] = a (n + 1) := by
    rw [List.getElem?_eq_getElem hn_lt] at hn_eq
    exact Option.some.inj hn_eq
  exact (List.Nodup.getElem_inj_iff hnd).mp (by rw [hgetm, hgetn, hmn])

private lemma diffs_reverse_getElem? (k m : ℕ) (hm : m < k) :
    (diffs (terms k)).reverse[m]? = some (absDiff (a (m + 2)) (a (m + 1))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hstep : diffs (terms (k + 1)) =
        absDiff (a (k + 2)) (a (k + 1)) :: diffs (terms k) := by
      change diffs (next (terms k) :: terms k) = _
      cases ht : terms k with
      | nil => exact absurd ht (terms_ne_nil k)
      | cons y ys =>
        rw [diffs_cons_cons]
        have h1 : next (terms k) = a (k + 2) := by
          have := terms_headD_eq_a (k + 1)
          simpa [terms] using this
        have h2 : y = a (k + 1) := by
          have := terms_headD_eq_a k
          simpa [ht] using this
        rw [← ht, h1, h2]
    rw [hstep, List.reverse_cons]
    have hlen : (diffs (terms k)).reverse.length = k := by
      have : ∀ j, (diffs (terms j)).length = j := by
        intro j
        induction j with
        | zero => simp [terms, diffs]
        | succ j ihj =>
          change (diffs (next (terms j) :: terms j)).length = j + 1
          cases htj : terms j with
          | nil => exact absurd htj (terms_ne_nil j)
          | cons y ys =>
            rw [diffs_cons_cons, List.length_cons, ← htj, ihj]
      simp [this]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [List.getElem?_append_left (by omega)]
      exact ih hlt
    · rw [List.getElem?_append_right (by omega), hlen]
      simp

private lemma diffs_length (k : ℕ) : (diffs (terms k)).length = k := by
  induction k with
  | zero => simp [terms, diffs]
  | succ k ih =>
    change (diffs (next (terms k) :: terms k)).length = k + 1
    cases ht : terms k with
    | nil => exact absurd ht (terms_ne_nil k)
    | cons y ys =>
      rw [diffs_cons_cons, List.length_cons, ← ht, ih]

private lemma diff_injective : Function.Injective (fun n => absDiff (a (n + 2)) (a (n + 1))) := by
  intro m n hmn
  dsimp at hmn
  set k := max m n + 1
  have hnd : (diffs (terms k)).reverse.Nodup := (List.nodup_reverse).mpr (terms_invariants k).2.1
  have hm_eq := diffs_reverse_getElem? k m (by omega)
  have hn_eq := diffs_reverse_getElem? k n (by omega)
  have hm_lt : m < (diffs (terms k)).reverse.length := by simp [diffs_length]; omega
  have hn_lt : n < (diffs (terms k)).reverse.length := by simp [diffs_length]; omega
  have hgetm : (diffs (terms k)).reverse[m] = absDiff (a (m + 2)) (a (m + 1)) := by
    rw [List.getElem?_eq_getElem hm_lt] at hm_eq
    exact Option.some.inj hm_eq
  have hgetn : (diffs (terms k)).reverse[n] = absDiff (a (n + 2)) (a (n + 1)) := by
    rw [List.getElem?_eq_getElem hn_lt] at hn_eq
    exact Option.some.inj hn_eq
  exact (List.Nodup.getElem_inj_iff hnd).mp (by rw [hgetm, hgetn, hmn])

private lemma a_not_prime (m : ℕ) : ¬ (a (m + 1)).Prime := by
  have hmem : a (m + 1) ∈ terms m := by
    rw [← terms_headD_eq_a m]
    cases ht : terms m with
    | nil => exact absurd ht (terms_ne_nil m)
    | cons y ys => simp
  exact (terms_invariants m).2.2.1 _ hmem

private lemma diff_prime (n : ℕ) : (absDiff (a (n + 2)) (a (n + 1))).Prime := by
  have hspec := next_spec (terms n) (terms_headD_pos n)
  have h1 : next (terms n) = a (n + 2) := by
    have := terms_headD_eq_a (n + 1)
    simpa [terms] using this
  have h2 : (terms n).headD 0 = a (n + 1) := terms_headD_eq_a n
  rw [h1, h2] at hspec
  exact hspec.2.2.2.1

end OMA.Proof_oeis_a277997_R1_H2

theorem OMA.solution : OMA.R_oeis_a277997_R1.H2 := by
  intro x _ y _ hxy
  cases x with
  | inl m =>
    cases y with
    | inl n =>
      exact congrArg Sum.inl (OMA.Proof_oeis_a277997_R1_H2.a_injective hxy)
    | inr n =>
      exfalso
      dsimp [termsAndDiffs] at hxy
      have hnp := OMA.Proof_oeis_a277997_R1_H2.a_not_prime m
      have hp := OMA.Proof_oeis_a277997_R1_H2.diff_prime n
      exact hnp (hxy ▸ hp)
  | inr m =>
    cases y with
    | inl n =>
      exfalso
      dsimp [termsAndDiffs] at hxy
      have hnp := OMA.Proof_oeis_a277997_R1_H2.a_not_prime n
      have hp := OMA.Proof_oeis_a277997_R1_H2.diff_prime m
      exact hnp (hxy.symm ▸ hp)
    | inr n =>
      exact congrArg Sum.inr (OMA.Proof_oeis_a277997_R1_H2.diff_injective hxy)
