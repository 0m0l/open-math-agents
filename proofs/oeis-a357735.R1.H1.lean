import OMAReductions.R_oeis_a357735_R1

-- Step oeis-a357735.R1.H1: hypothesis H1 of reduction oeis-a357735.R1
-- Credit: @vavo

open OMA.S_oeis_a357735

private lemma greedy {l : List ℕ} {m p : ℕ} (hp : 1 < p) (hm : 0 < m)
    (fresh : m ∉ l) (ne : m ≠ l.sum) (a : p ∣ m) (b : p ∣ l.sum) :
    OMA.S_oeis_a357735.next l ≤ m := by
  apply Nat.sInf_le
  exact ⟨hm, fresh, ne, hp.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd a b))⟩

-- A late even choice cannot be a minimum of the remaining tail if all sums stay odd.
private lemma dropNext {l : List ℕ} {B k : ℕ} (hk : k = OMA.S_oeis_a357735.next l)
    (big : 2 * B < k) (old : ∀ x ∈ l, x % 2 = 1 → x ≤ B)
    (he : k % 2 = 0) (ho : l.sum % 2 = 1) (hg : 1 < Nat.gcd k l.sum) :
    OMA.S_oeis_a357735.next (k :: l) < k := by
  let p := Nat.gcd k l.sum
  have pk : p ∣ k := Nat.gcd_dvd_left _ _
  have ps : p ∣ l.sum := Nat.gcd_dvd_right _ _
  have hp : 1 < p := hg
  have odd : p % 2 = 1 := by
    by_contra h
    have : 2 ∣ p := by omega
    have := this.trans ps
    omega
  have lt : p < k := by
    have := Nat.le_of_dvd (by omega : 0 < k) pk
    omega
  have pd : p ∣ k-p := Nat.dvd_sub pk (dvd_refl p)
  have bound := Nat.le_of_dvd (by omega : 0 < k-p) pd
  have fresh : k-p ∉ l := fun h => by
    have := old _ h (by omega)
    omega
  by_cases eq : k-p = l.sum
  · refine lt_of_le_of_lt (greedy (p := p) (m := k-p) hp (by omega) ?_ ?_ pd ?_) (by omega)
    · simp [fresh, show k-p ≠ k by omega]
    · simp only [List.sum_cons]; omega
    · rw [List.sum_cons]; exact dvd_add pk ps
  · have := greedy hp (by omega : 0 < k-p) fresh eq pd ps
    omega

private noncomputable def pick (n : ℕ) := OMA.S_oeis_a357735.next (terms n)

private lemma sum_lb (n : ℕ) : 3 ≤ (terms n).sum := by
  induction n with
  | zero => decide
  | succ n ih => rw [terms, List.sum_cons]; omega

private lemma goodPick (n : ℕ) :
    0 < pick n ∧ pick n ∉ terms n ∧ pick n ≠ (terms n).sum ∧
      1 < Nat.gcd (pick n) (terms n).sum := by
  unfold pick OMA.S_oeis_a357735.next
  refine Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ k ∉ terms n ∧ k ≠ (terms n).sum ∧ 1 < Nat.gcd k (terms n).sum}) ?_
  have h := sum_lb n
  refine ⟨(terms n).sum + (terms n).sum, by omega, ?_, by omega, ?_⟩
  · intro hm
    have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm
    omega
  · simpa using (show 1 < (terms n).sum by omega)

private lemma memTerms {i n : ℕ} (hi : i < n) : pick i ∈ terms n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [terms, List.mem_cons]
    by_cases e : i = n
    · exact .inl (by rw [e]; rfl)
    · exact .inr (ih (by omega))

private lemma injPick : Function.Injective pick := by
  intro i j h
  rcases lt_trichotomy i j with l|e|l
  · exact ((goodPick j).2.1 (h ▸ memTerms l)).elim
  · exact e
  · exact ((goodPick i).2.1 (h.symm ▸ memTerms l)).elim

private lemma len (n : ℕ) : (terms n).reverse.length = n+2 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private lemma lookup (n i : ℕ) (hi : i < n+2) (m : ℕ) (hm : n ≤ m) :
    (terms m).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    rw [terms, List.reverse_cons, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [len]; omega), ← List.getD_eq_getElem?_getD, ih]

private lemma value (i : ℕ) : a (i+1) = (terms i).reverse.getD i 0 := by
  simp only [a, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  exact lookup i i (by omega) _ (by omega)

private lemma later (i : ℕ) : a (i+3) = pick i := by
  rw [value (i+2),lookup (i+1) (i+2) (by omega) _ (by omega), terms,
    List.reverse_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [len])]
  rw [len, Nat.sub_self]; rfl

private lemma occurs (m : ℕ) (n : ℕ) (h : m ∈ terms n) : ∃ i, 1 ≤ i ∧ a i = m := by
  induction n with
  | zero =>
    simp [terms] at h
    rcases h with rfl|rfl
    · exact ⟨2, by decide, by rw [value 1, lookup 0 1 (by decide) 1 (by decide)]; rfl⟩
    · exact ⟨1, by decide, by rw [value 0]; rfl⟩
  | succ n ih =>
    rw [terms, List.mem_cons] at h
    exact h.elim (fun e => ⟨n+3, by omega, (later n).trans e.symm⟩) ih

private lemma clean (n : ℕ) : (terms n).Nodup ∧ ∀ x ∈ terms n, 1 ≤ x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,List.nodup_cons,List.forall_mem_cons]
    exact ⟨⟨(goodPick n).2.1,ih.1⟩,(goodPick n).1,ih.2⟩

open Filter

private lemma allEven (m : ℕ) (hm : 0 < m) (he : Even m) : ∃ i, 1 ≤ i ∧ a i = m := by
  classical
  by_contra missing
  have grows : Tendsto pick atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using injPick.tendsto_cofinite
  obtain ⟨N,hN⟩ := eventually_atTop.1 (grows.eventually (eventually_gt_atTop m))
  have odd (i : ℕ) (hi : N+1 ≤ i) : (terms i).sum % 2 = 1 := by
    have lt : m < (terms i).sum := by
      cases i with
      | zero => omega
      | succ i =>
        rw [terms,List.sum_cons]
        exact (hN i (by omega)).trans_le (Nat.le_add_right _ _)
    by_contra hn
    have := greedy (l := terms i) (by decide : 1 < 2) hm
      (fun h => missing (occurs m i h)) lt.ne (even_iff_two_dvd.mp he) (by omega)
    exact (hN i (by omega)).not_ge this
  have ev (i : ℕ) (hi : N+1 ≤ i) : pick i % 2 = 0 := by
    have t := odd (i+1) (by omega)
    rw [terms,List.sum_cons] at t
    have := odd i hi
    unfold pick
    omega
  let B := (terms (N+1)).sum
  have old (i : ℕ) (hi : N+1 ≤ i) : ∀ x ∈ terms i, x % 2 = 1 → x ≤ B := by
    induction i, hi using Nat.le_induction with
    | base => exact fun x h _ => List.single_le_sum (fun _ _ => Nat.zero_le _) x h
    | succ i hi ih =>
      rw [terms, List.forall_mem_cons]
      exact ⟨fun h => False.elim (by have h' := ev i hi; unfold pick at h'; omega), ih⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 (grows.eventually (eventually_gt_atTop (2*B)))
  have ex : ∃ k, ∃ i ≥ K+N+1, pick i = k := ⟨_,K+N+1,le_rfl,rfl⟩
  obtain ⟨i,hi,eq⟩ := Nat.find_spec ex
  have drop := dropNext (l := terms i) (k := pick i) rfl (hK i (by omega))
    (old i (by omega)) (ev i (by omega)) (odd i (by omega)) (goodPick i).2.2.2
  have smaller : pick (i+1) < pick i := by
    unfold pick
    rw [terms]
    exact drop
  exact smaller.not_ge (eq.trans_le (Nat.find_min' ex ⟨i+1, by omega, rfl⟩))

theorem OMA.solution : OMA.R_oeis_a357735_R1.H1 := by
  refine ⟨?_, ?_, allEven⟩
  · rintro (_|i) hi
    · omega
    rw [value, List.getD_eq_getElem _ _ (by rw [len]; omega)]
    exact (clean i).2 _ (List.mem_reverse.mp (List.getElem_mem _))
  · rintro (_|i) hi (_|j) hj h
    · exact False.elim (by change 1 ≤ 0 at hi; omega)
    · exact False.elim (by change 1 ≤ 0 at hi; omega)
    · exact False.elim (by change 1 ≤ 0 at hj; omega)
    rw [value, value, ← lookup i i (by omega) (i+j) (by omega),
      ← lookup j j (by omega) (i+j) (by omega),
      List.getD_eq_getElem _ _ (by rw [len]; omega),
      List.getD_eq_getElem _ _ (by rw [len]; omega)] at h
    exact congrArg Nat.succ ((List.nodup_reverse.mpr (clean (i+j)).1).getElem_inj_iff.mp h)
