import OMAReductions.R_oeis_a357433_R1

-- Credit: @GusEllerm

/-!
# Proof of `oeis-a357433.R1.H1`

We prove that every integer `m` with `1 ≤ m ≤ 20` occurs in OEIS A357433, by certifying the first
26 terms of the sequence (`terms 24`, largest term 33) via a verified fuel-bounded binary encoder
and Boolean infix checker.
-/

namespace OMA.P_oeis_a357433_R1_H1

open OMA.S_oeis_a357433 OMA.R_oeis_a357433_R1

/-- Structural-recursion big-endian binary representation matching `bin` below `2 ^ fuel`. -/
def binAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | fuel + 1, n + 1, acc => binAux fuel ((n + 1) / 2) (((n + 1) % 2) :: acc)

lemma binAux_eq (fuel n : ℕ) (acc : List ℕ) (h : n < 2 ^ fuel) :
    binAux fuel n acc = bin n ++ acc := by
  induction fuel generalizing n acc with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp [binAux, bin]
  | succ fuel ih =>
    cases n with
    | zero => simp [binAux, bin]
    | succ m =>
      simp only [binAux]
      have hdiv : (m + 1) / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih ((m + 1) / 2) (((m + 1) % 2) :: acc) hdiv]
      unfold bin
      rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < m + 1)]
      simp [List.reverse_cons, List.append_assoc]

/-- Fast computable binary encoder agreeing with `bin` on all `n < 1024`. -/
def binF (n : ℕ) : List ℕ := binAux 10 n []

lemma binF_eq (n : ℕ) (h : n < 1024) : binF n = bin n := by
  simpa [binF] using binAux_eq 10 n [] (by omega)

/-- Computable prefix test on lists of natural numbers. -/
def isPrefixB : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && isPrefixB xs ys

lemma isPrefixB_iff (s t : List ℕ) : isPrefixB s t = true ↔ s <+: t := by
  induction s generalizing t with
  | nil => simp [isPrefixB]
  | cons x xs ih =>
    cases t with
    | nil => simp [isPrefixB]
    | cons y ys => simp [isPrefixB, ih]

/-- Computable contiguous-substring (`List.IsInfix`) test. -/
def isInfixB (s : List ℕ) : List ℕ → Bool
  | [] => s.isEmpty
  | y :: ys => isPrefixB s (y :: ys) || isInfixB s ys

lemma isInfixB_iff (s t : List ℕ) : isInfixB s t = true ↔ s <:+: t := by
  induction t with
  | nil =>
    cases s with
    | nil => simp [isInfixB]
    | cons _ _ => simp [isInfixB]
  | cons y ys ih =>
    simp only [isInfixB, Bool.or_eq_true, isPrefixB_iff, ih]
    constructor
    · rintro (⟨v, hv⟩ | ⟨u, v, huv⟩)
      · exact ⟨[], v, by simpa using hv⟩
      · exact ⟨y :: u, v, by simpa [List.append_assoc] using huv⟩
    · intro ⟨u, v, huv⟩
      cases u with
      | nil => exact Or.inl ⟨v, by simpa using huv⟩
      | cons a u' =>
        have hcons : a :: (u' ++ s ++ v) = y :: ys := by
          simpa [List.append_assoc] using huv
        exact Or.inr ⟨u', v, by simpa [List.append_assoc] using (List.cons.inj hcons).2⟩

/-- Checks `p j = true` for all `j < n`. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allBelow n p

lemma allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) :
    ∀ j < n, p j = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

/-- Certifies that `next l = k`. -/
def checkStep (l : List ℕ) (k : ℕ) : Bool :=
  decide (0 < k) && !(l.elem k) && decide (k + l.sum < 1024) &&
    l.all (fun x => decide (x < 1024)) &&
    let c := (l.reverse.map binF).flatten
    isInfixB (binF (k + l.sum)) c &&
      allBelow k (fun j => decide (j = 0) || l.elem j || !(isInfixB (binF (j + l.sum)) c))

lemma checkStep_spec (l : List ℕ) (k : ℕ) (h : checkStep l k = true) : next l = k := by
  unfold checkStep at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.elem_eq_mem,
    List.all_eq_true, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨hkpos, hkmem⟩, hksum⟩, hall⟩, hinf, hbelow⟩ := h
  have hconc : (l.reverse.map binF).flatten = (l.reverse.map bin).flatten := by
    congr 1
    apply List.map_congr_left
    intro x hx
    exact binF_eq x (hall x (List.mem_reverse.mp hx))
  set S : Set ℕ :=
    {m | 0 < m ∧ m ∉ l ∧ List.IsInfix (bin (m + l.sum)) (l.reverse.map bin).flatten}
  have hkS : k ∈ S := by
    refine ⟨hkpos, hkmem, ?_⟩
    rw [← binF_eq (k + l.sum) hksum, ← hconc]
    exact (isInfixB_iff _ _).mp hinf
  have hmin : ∀ m ∈ S, k ≤ m := by
    intro m ⟨hmpos, hmmem, hminf⟩
    by_contra hlt
    have hmk : m < k := Nat.lt_of_not_ge hlt
    have hb := allBelow_spec hbelow m hmk
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.elem_eq_mem] at hb
    rcases hb with (hm0 | hmin) | hnotinf
    · omega
    · exact hmmem hmin
    · have hmsum : m + l.sum < 1024 := by omega
      have htrue : isInfixB (binF (m + l.sum)) (l.reverse.map binF).flatten = true := by
        rw [binF_eq (m + l.sum) hmsum, hconc]
        exact (isInfixB_iff _ _).mpr hminf
      rw [htrue] at hnotinf
      exact Bool.noConfusion hnotinf
  change sInf S = k
  exact le_antisymm (Nat.sInf_le hkS) (le_csInf ⟨k, hkS⟩ hmin)

/-- Certifies a sequence of consecutive `next` steps starting from `l`. -/
def checkTrace : List ℕ → List ℕ → Bool
  | _, [] => true
  | l, k :: ks => checkStep l k && checkTrace (k :: l) ks

lemma checkTrace_spec (ks : List ℕ) :
    ∀ (n : ℕ) (l : List ℕ), terms n = l → checkTrace l ks = true →
      terms (n + ks.length) = ks.reverse ++ l := by
  induction ks with
  | nil =>
    intro n l hl _
    simpa using hl
  | cons k ks ih =>
    intro n l hl hchk
    simp only [checkTrace, Bool.and_eq_true] at hchk
    have hnext : next l = k := checkStep_spec l k hchk.1
    have hstep : terms (n + 1) = k :: l := by
      change next (terms n) :: terms n = k :: l
      rw [hl, hnext]
    have hres := ih (n + 1) (k :: l) hstep hchk.2
    have hlen : n + (k :: ks).length = (n + 1) + ks.length := by simp; omega
    rw [hlen, hres]
    simp [List.reverse_cons, List.append_assoc]

/-- The 24 terms following `[2, 1]` in OEIS A357433. -/
def stepList : List ℕ :=
  [3, 5, 12, 4, 9, 10, 11, 16, 14, 6, 7, 18, 17, 13, 15, 8, 20, 22, 24, 33, 26, 31, 21, 19]

lemma checkTrace_stepList : checkTrace [2, 1] stepList = true := by decide

lemma terms_24 : terms 24 = stepList.reverse ++ [2, 1] := by
  simpa [stepList] using checkTrace_spec stepList 0 [2, 1] rfl checkTrace_stepList

lemma terms_24_reverse : (terms 24).reverse = [1, 2] ++ stepList := by
  rw [terms_24, List.reverse_append, List.reverse_reverse]
  rfl

lemma a_eq_24 (n : ℕ) (hn : 1 ≤ n) (hle : n ≤ 26) :
    a n = ([1, 2] ++ stepList).getD (n - 1) 0 := by
  rw [← terms_24_reverse]
  by_cases h24 : n ≤ 24
  · exact a_eq n 24 hn h24
  · have hd : 24 + (n - 24) = n := by omega
    unfold a
    have hpre := prefix_getD 24 (n - 24) (n - 1) (by omega)
    rwa [hd] at hpre

end OMA.P_oeis_a357433_R1_H1

theorem OMA.solution : OMA.R_oeis_a357433_R1.H1 := by
  intro m hm1 hm20
  have hcheck : ∀ k ∈ List.range 20,
      ∃ i ∈ List.range 26, ([1, 2] ++ OMA.P_oeis_a357433_R1_H1.stepList).getD i 0 = k + 1 := by
    decide
  obtain ⟨i, hi, heq⟩ := hcheck (m - 1) (List.mem_range.mpr (by omega))
  have hi26 : i < 26 := List.mem_range.mp hi
  refine ⟨i + 1, ?_⟩
  rw [OMA.P_oeis_a357433_R1_H1.a_eq_24 (i + 1) (by omega) (by omega)]
  have hm : m - 1 + 1 = m := by omega
  simpa [hm] using heq
