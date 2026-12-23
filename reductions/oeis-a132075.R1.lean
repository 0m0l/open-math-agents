import OMAStatements.S_oeis_a132075

/-!
Reduction oeis-a132075.R1 of OEIS A132075 (limit of reversed greedy prime-sum rows).

Unconditionally, every positive integer n has a greedy prime-sum row satisfying IsRow n r,
with distinct entries in 1..n. Once every reversed-row position stabilizes (H1), the
resulting limit sequence a automatically satisfies:
- full prefix stabilization of reversed rows,
- injectivity of a,
- the greedy prime-sum maximality property IsGreatest for every n, and
- uniqueness among all sequences containing infinitely many rows of A088643.

The remaining open obligations split cleanly into four necessary hypotheses:
- H1: pointwise stabilization of reversed rows,
- H2: every positive integer appears at a stabilized reversed-row position (surjectivity),
- H3: infinitely many rows stabilize as prefixes of all sufficiently large reversed rows,
- H4: the least-quarter bootstrap sequence continues indefinitely and agrees with all
  sufficiently large reversed rows.
-/

namespace OMA.R_oeis_a132075_R1

open OMA.S_oeis_a132075
  (Eligible IsRow prefixValues quarter ExtendsWith BuiltFromRows ContainsRow)

private lemma row_length_pos {n : ℕ} {r : List ℕ} (hhead : r.head? = some n) :
    0 < r.length := by
  cases r with
  | nil => simp at hhead
  | cons _ _ => simp

private lemma row_getD_zero {n : ℕ} {r : List ℕ} (hhead : r.head? = some n) :
    r.getD 0 0 = n := by
  cases r with
  | nil => simp at hhead
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp [hhead]

private lemma row_nodup_and_bounds {n : ℕ} {r : List ℕ}
    (hpos : 0 < n) (hhead : r.head? = some n)
    (hstep : ∀ j, j + 1 < r.length → IsGreatest {m | Eligible n r j m} (r.getD (j + 1) 0)) :
    r.Nodup ∧ (∀ x ∈ r, 0 < x ∧ x ≤ n) ∧ (∀ j, 0 < j → j < r.length → r.getD j 0 < n) := by
  have hlt : ∀ j, 0 < j → j < r.length → r.getD j 0 < n := by
    intro j hj hjl
    cases j with
    | zero => omega
    | succ j' =>
      have hel : Eligible n r j' (r.getD (j' + 1) 0) := (hstep j' hjl).1
      exact hel.2.1
  have hnodup : r.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    have hij : i = j := by
      by_contra hne
      wlog hlt_ij : i < j generalizing i j
      · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
      cases j with
      | zero => omega
      | succ j' =>
        have hel : Eligible n r j' (r.getD (j' + 1) 0) := (hstep j' hj).1
        have hnotmem : r[j' + 1] ∉ r.take (j' + 1) := by
          rw [← List.getD_eq_getElem r 0 hj]
          exact hel.2.2.1
        have hmem : r[i] ∈ r.take (j' + 1) := by
          have hi_take : i < (r.take (j' + 1)).length := by
            simp only [List.length_take]
            omega
          have hget : (r.take (j' + 1))[i]'hi_take = r[i] := List.getElem_take
          rw [← hget]
          exact List.getElem_mem hi_take
        rw [heq] at hmem
        exact hnotmem hmem
    exact Fin.ext hij
  have hbounds : ∀ x ∈ r, 0 < x ∧ x ≤ n := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    cases i with
    | zero =>
      have h0 : r[0] = n := by
        rw [← List.getD_eq_getElem r 0 hi]
        exact row_getD_zero hhead
      rw [h0]
      exact ⟨hpos, le_refl n⟩
    | succ j' =>
      have hel : Eligible n r j' (r.getD (j' + 1) 0) := (hstep j' hi).1
      rw [List.getD_eq_getElem r 0 hi] at hel
      exact ⟨hel.1, le_of_lt hel.2.1⟩
  exact ⟨hnodup, hbounds, hlt⟩

private lemma row_length_le {n : ℕ} {r : List ℕ}
    (hpos : 0 < n) (hhead : r.head? = some n)
    (hstep : ∀ j, j + 1 < r.length → IsGreatest {m | Eligible n r j m} (r.getD (j + 1) 0)) :
    r.length ≤ n := by
  obtain ⟨hnodup, hbounds, _⟩ := row_nodup_and_bounds hpos hhead hstep
  have hsub : r.toFinset ⊆ Finset.Icc 1 n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨h1, h2⟩ := hbounds x hx
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hcard : r.toFinset.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, Nat.card_Icc] at hcard
  omega

private lemma eligible_append_of_lt {n : ℕ} {r : List ℕ} {j m x : ℕ}
    (hj : j + 1 < r.length) :
    Eligible n (r ++ [x]) j m ↔ Eligible n r j m := by
  unfold Eligible
  have htake : (r ++ [x]).take (j + 1) = r.take (j + 1) := by
    rw [List.take_append_of_le_length (by omega)]
  have hget : (r ++ [x]).getD j 0 = r.getD j 0 := by
    have hj' : j < r.length := by omega
    have hj'' : j < (r ++ [x]).length := by simp; omega
    rw [List.getD_eq_getElem _ 0 hj'', List.getD_eq_getElem _ 0 hj',
      List.getElem_append_left hj']
  rw [htake, hget]

private lemma eligible_append_last {n : ℕ} {r : List ℕ} {m x : ℕ} (hr : 0 < r.length) :
    Eligible n (r ++ [x]) (r.length - 1) m ↔ Eligible n r (r.length - 1) m := by
  unfold Eligible
  have hlen : r.length - 1 + 1 = r.length := by omega
  have htake1 : (r ++ [x]).take (r.length - 1 + 1) = r := by
    rw [hlen, List.take_append_of_le_length (le_refl _), List.take_length]
  have htake2 : r.take (r.length - 1 + 1) = r := by
    rw [hlen, List.take_length]
  have hget : (r ++ [x]).getD (r.length - 1) 0 = r.getD (r.length - 1) 0 := by
    have hj : r.length - 1 < r.length := by omega
    have hj' : r.length - 1 < (r ++ [x]).length := by simp
    rw [List.getD_eq_getElem _ 0 hj', List.getD_eq_getElem _ 0 hj,
      List.getElem_append_left hj]
  rw [htake1, htake2, hget]

private lemma exists_isRow_of_partial (n : ℕ) (hn : 0 < n) :
    ∀ d r, n - r.length ≤ d → r.head? = some n →
      (∀ j, j + 1 < r.length → IsGreatest {m | Eligible n r j m} (r.getD (j + 1) 0)) →
      ∃ r', IsRow n r' := by
  intro d
  induction d with
  | zero =>
    intro r hd hhead hstep
    have hle : r.length ≤ n := row_length_le hn hhead hstep
    have heq_len : r.length = n := by omega
    refine ⟨r, hn, hhead, hstep, ?_⟩
    intro m hm
    obtain ⟨hnodup, hbounds, _⟩ := row_nodup_and_bounds hn hhead hstep
    have hsub : r.toFinset ⊆ Finset.Icc 1 n := by
      intro x hx
      rw [List.mem_toFinset] at hx
      exact Finset.mem_Icc.mpr (hbounds x hx)
    have hcard : r.toFinset.card = (Finset.Icc 1 n).card := by
      rw [List.toFinset_card_of_nodup hnodup, Nat.card_Icc]
      omega
    have heq_set : r.toFinset = Finset.Icc 1 n := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hm_mem : m ∈ r := by
      rw [← List.mem_toFinset, heq_set, Finset.mem_Icc]
      exact ⟨hm.1, le_of_lt hm.2.1⟩
    have htake : r.take (r.length - 1 + 1) = r := by
      have hrpos : 0 < r.length := row_length_pos hhead
      rw [show r.length - 1 + 1 = r.length by omega, List.take_length]
    exact hm.2.2.1 (by rwa [htake])
  | succ d ih =>
    intro r hd hhead hstep
    classical
    by_cases hex : ∃ m, Eligible n r (r.length - 1) m
    · let S : Finset ℕ := (Finset.range n).filter (fun m => Eligible n r (r.length - 1) m)
      have hS_ne : S.Nonempty := by
        obtain ⟨m, hm⟩ := hex
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.2.1, hm⟩⟩
      let M := S.max' hS_ne
      have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
      have hM_el : Eligible n r (r.length - 1) M := (Finset.mem_filter.mp hM_mem).2
      have hM_great : IsGreatest {m | Eligible n r (r.length - 1) m} M := by
        refine ⟨hM_el, ?_⟩
        intro m hm
        exact Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.2.1, hm⟩)
      have hrpos : 0 < r.length := row_length_pos hhead
      have hhead1 : (r ++ [M]).head? = some n := by
        cases r with
        | nil => simp at hhead
        | cons a t => simpa using hhead
      have hstep1 : ∀ j, j + 1 < (r ++ [M]).length →
          IsGreatest {m | Eligible n (r ++ [M]) j m} ((r ++ [M]).getD (j + 1) 0) := by
        intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt : j + 1 < r.length
        · have hget : (r ++ [M]).getD (j + 1) 0 = r.getD (j + 1) 0 := by
            have hj' : j + 1 < (r ++ [M]).length := by simp; omega
            rw [List.getD_eq_getElem _ 0 hj', List.getD_eq_getElem _ 0 hlt,
              List.getElem_append_left hlt]
          rw [hget]
          have hset : {m | Eligible n (r ++ [M]) j m} = {m | Eligible n r j m} := by
            ext m
            exact eligible_append_of_lt hlt
          rw [hset]
          exact hstep j hlt
        · have hj_eq : j = r.length - 1 := by omega
          subst hj_eq
          have hidx : r.length - 1 + 1 = r.length := by omega
          have hget : (r ++ [M]).getD (r.length - 1 + 1) 0 = M := by
            have hj' : r.length - 1 + 1 < (r ++ [M]).length := by simp; omega
            rw [List.getD_eq_getElem _ 0 hj']
            simp [hidx]
          rw [hget]
          have hset : {m | Eligible n (r ++ [M]) (r.length - 1) m} =
              {m | Eligible n r (r.length - 1) m} := by
            ext m
            exact eligible_append_last hrpos
          rw [hset]
          exact hM_great
      have hle1 : (r ++ [M]).length ≤ n := row_length_le hn hhead1 hstep1
      have hd1 : n - (r ++ [M]).length ≤ d := by
        simp only [List.length_append, List.length_singleton] at hle1 ⊢
        omega
      exact ih (r ++ [M]) hd1 hhead1 hstep1
    · exact ⟨r, hn, hhead, hstep, fun m hm => hex ⟨m, hm⟩⟩

private lemma exists_isRow (n : ℕ) (hn : 0 < n) : ∃ r, IsRow n r := by
  refine exists_isRow_of_partial n hn n [n] (by simp) (by simp) ?_
  intro j hj
  simp at hj

private lemma prefixValues_length (a : ℕ → ℕ) (k : ℕ) : (prefixValues a k).length = k := by
  simp [prefixValues]

private lemma prefixValues_getElem (a : ℕ → ℕ) {k i : ℕ} (hi : i < (prefixValues a k).length) :
    (prefixValues a k)[i] = a i := by
  simp [prefixValues]

private lemma prefix_stabilizes (a : ℕ → ℕ)
    (ha : ∀ i, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → i < r.length ∧ r.reverse.getD i 0 = a i) :
    ∀ k, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → r.reverse.take k = prefixValues a k := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp [prefixValues]⟩
  | succ k ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨N₂, hN₂⟩ := ha k
    refine ⟨max N₁ N₂, fun n hn r hr => ?_⟩
    have hprev := hN₁ n (le_trans (le_max_left _ _) hn) r hr
    obtain ⟨hk_lt, hk_val⟩ := hN₂ n (le_trans (le_max_right _ _) hn) r hr
    have hlen1 : (r.reverse.take (k + 1)).length = k + 1 := by
      rw [List.length_take, List.length_reverse]
      omega
    have hlen2 : (prefixValues a (k + 1)).length = k + 1 := prefixValues_length a (k + 1)
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    rw [prefixValues_getElem]
    rw [List.getElem_take]
    by_cases hik : i < k
    · have hi_prev : i < (r.reverse.take k).length := by
        rw [List.length_take, List.length_reverse]
        omega
      have h1 : (r.reverse.take k)[i]'hi_prev = r.reverse[i]'(by rw [List.length_reverse]; omega) :=
        List.getElem_take
      rw [← h1]
      have hi_pv : i < (prefixValues a k).length := by
        rw [prefixValues_length]; exact hik
      rw [show (r.reverse.take k)[i]'hi_prev = (prefixValues a k)[i]'hi_pv by simp [hprev]]
      exact prefixValues_getElem a hi_pv
    · have hi_eq : i = k := by omega
      subst hi_eq
      have hi_rev : i < r.reverse.length := by rw [List.length_reverse]; exact hk_lt
      rw [← List.getD_eq_getElem r.reverse 0 hi_rev]
      exact hk_val

private lemma limit_injective (a : ℕ → ℕ)
    (hstab : ∀ k, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → r.reverse.take k = prefixValues a k) :
    Function.Injective a := by
  intro i j hij
  let k := max i j + 1
  obtain ⟨N, hN⟩ := hstab k
  obtain ⟨r, hr⟩ := exists_isRow (max N 1) (by omega)
  have htake := hN (max N 1) (le_max_left _ _) r hr
  have hnodup : r.Nodup := (row_nodup_and_bounds hr.1 hr.2.1 hr.2.2.1).1
  have hnodup_pv : (prefixValues a k).Nodup := by
    rw [← htake]
    exact (List.nodup_reverse.mpr hnodup).take
  rw [List.nodup_iff_injective_getElem] at hnodup_pv
  have hi : i < (prefixValues a k).length := by rw [prefixValues_length]; omega
  have hj : j < (prefixValues a k).length := by rw [prefixValues_length]; omega
  have hget : (prefixValues a k)[i]'hi = (prefixValues a k)[j]'hj := by
    rw [prefixValues_getElem, prefixValues_getElem, hij]
  have hfin : (⟨i, hi⟩ : Fin (prefixValues a k).length) = ⟨j, hj⟩ := hnodup_pv hget
  exact congrArg Fin.val hfin

private lemma limit_isGreatest (a : ℕ → ℕ)
    (hstab : ∀ k, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → r.reverse.take k = prefixValues a k) :
    ∀ n, IsGreatest {m : ℕ | (∃ i ≤ n, a i = m) ∧ (m + a (n + 1)).Prime} (a n) := by
  intro n
  obtain ⟨N, hN⟩ := hstab (n + 2)
  let M := max N 1
  obtain ⟨r, hr⟩ := exists_isRow M (by omega)
  have htake := hN M (le_max_left _ _) r hr
  have hlen : n + 2 ≤ r.length := by
    have h1 := congrArg List.length htake
    rw [List.length_take, List.length_reverse, prefixValues_length] at h1
    omega
  obtain ⟨hnodup, hbounds, hlt⟩ := row_nodup_and_bounds hr.1 hr.2.1 hr.2.2.1
  have hrev_eq : ∀ i, i < n + 2 →
      r[r.length - 1 - i]'(by omega) = a i := by
    intro i hi
    have hi_rev : i < r.reverse.length := by rw [List.length_reverse]; omega
    have hi_take : i < (r.reverse.take (n + 2)).length := by
      rw [List.length_take, List.length_reverse]; omega
    have hi_pv : i < (prefixValues a (n + 2)).length := by
      rw [prefixValues_length]; exact hi
    have h1 : (r.reverse.take (n + 2))[i]'hi_take = (prefixValues a (n + 2))[i]'hi_pv := by
      simp [htake]
    rw [List.getElem_take, List.getElem_reverse, prefixValues_getElem] at h1
    exact h1
  let j := r.length - 2 - n
  have hj_lt : j + 1 < r.length := by omega
  have hj_get : r.getD j 0 = a (n + 1) := by
    rw [List.getD_eq_getElem r 0 (by omega)]
    have hidx : j = r.length - 1 - (n + 1) := by omega
    simpa [hidx] using hrev_eq (n + 1) (by omega)
  have hj1_get : r.getD (j + 1) 0 = a n := by
    rw [List.getD_eq_getElem r 0 hj_lt]
    have hidx : j + 1 = r.length - 1 - n := by omega
    simpa [hidx] using hrev_eq n (by omega)
  have hgreat := hr.2.2.1 j hj_lt
  rw [hj1_get] at hgreat
  refine ⟨⟨⟨n, le_refl n, rfl⟩, ?_⟩, ?_⟩
  · have hpr : (r.getD j 0 + a n).Prime := hgreat.1.2.2.2
    rw [hj_get, add_comm] at hpr
    exact hpr
  · rintro m ⟨⟨i, hi, rfl⟩, hpr⟩
    apply hgreat.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hmem : a i ∈ r := by
        rw [← hrev_eq i (by omega)]
        exact List.getElem_mem (by omega)
      exact (hbounds (a i) hmem).1
    · have hpos_idx : 0 < r.length - 1 - i := by omega
      have hlt_idx : r.length - 1 - i < r.length := by omega
      have hval := hlt (r.length - 1 - i) hpos_idx hlt_idx
      rw [List.getD_eq_getElem r 0 hlt_idx, hrev_eq i (by omega)] at hval
      exact hval
    · intro hmem_take
      obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.mp hmem_take
      rw [List.length_take] at ht
      rw [List.getElem_take] at hrt
      rw [← hrev_eq i (by omega)] at hrt
      rw [List.nodup_iff_injective_getElem] at hnodup
      have hfin : (⟨t, by omega⟩ : Fin r.length) = ⟨r.length - 1 - i, by omega⟩ := hnodup hrt
      have hteq : t = r.length - 1 - i := congrArg Fin.val hfin
      omega
    · rw [hj_get, add_comm]
      exact hpr

private lemma unique_of_infinite_containsRow (a : ℕ → ℕ)
    (hstab : ∀ k, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → r.reverse.take k = prefixValues a k) :
    ∀ b : ℕ → ℕ, {n | ContainsRow b n}.Infinite → b = a := by
  intro b hinf
  funext k
  obtain ⟨N, hN⟩ := hstab (k + 1)
  obtain ⟨n, hn_mem, hn_ge⟩ := hinf.exists_gt N
  obtain ⟨r, hr, hrev⟩ := hn_mem
  have htake := hN n (le_of_lt hn_ge) r hr
  have hlen : k + 1 ≤ r.length := by
    have h1 := congrArg List.length htake
    rw [List.length_take, List.length_reverse, prefixValues_length] at h1
    omega
  have htake_b : r.reverse.take (k + 1) = prefixValues b (k + 1) := by
    rw [hrev]
    apply List.ext_getElem
    · rw [List.length_take, prefixValues_length, prefixValues_length]
      omega
    · intro i hi1 hi2
      rw [List.getElem_take, prefixValues_getElem, prefixValues_getElem]
  have heq : prefixValues b (k + 1) = prefixValues a (k + 1) := htake_b.symm.trans htake
  have hk_b : k < (prefixValues b (k + 1)).length := by rw [prefixValues_length]; omega
  have hk_a : k < (prefixValues a (k + 1)).length := by rw [prefixValues_length]; omega
  have hget : (prefixValues b (k + 1))[k]'hk_b = (prefixValues a (k + 1))[k]'hk_a := by
    simp [heq]
  rw [prefixValues_getElem, prefixValues_getElem] at hget
  exact hget

def H1 : Prop :=
  ∀ k, ∃ v N, ∀ n ≥ N, ∀ r, IsRow n r → k < r.length ∧ r.reverse.getD k 0 = v

def H2 : Prop :=
  ∀ m, 0 < m → ∃ i N, ∀ n ≥ N, ∀ r, IsRow n r → i < r.length ∧ r.reverse.getD i 0 = m

def H3 : Prop :=
  {n | ∃ r, IsRow n r ∧
    ∃ N, ∀ m ≥ N, ∀ s, IsRow m s → s.reverse.take r.length = r.reverse}.Infinite

def H4 : Prop :=
  ∃ p : ℕ → List ℕ, p 0 = [1, 2, 3] ∧
    (∀ k, ∃ n r, IsLeast {m | ExtendsWith m (p k)} n ∧ IsRow n r ∧ p (k + 1) = quarter r) ∧
    ∀ k, ∃ N, ∀ m ≥ N, ∀ s, IsRow m s → s.reverse.take (p k).length = p k

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a132075.main := by
  intro h1 h2 h3 h4
  classical
  let a : ℕ → ℕ := fun k => Classical.choose (h1 k)
  have ha : ∀ k, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → k < r.length ∧ r.reverse.getD k 0 = a k :=
    fun k => Classical.choose_spec (h1 k)
  have hstab : ∀ k, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → r.reverse.take k = prefixValues a k :=
    prefix_stabilizes a ha
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, hstab⟩
  · obtain ⟨p, hp0, hpstep, hpagree⟩ := h4
    refine ⟨p, hp0, ?_, hpstep⟩
    intro k
    obtain ⟨N₁, hN₁⟩ := hpagree k
    obtain ⟨N₂, hN₂⟩ := hstab (p k).length
    let M := max (max N₁ N₂) 1
    obtain ⟨s, hs⟩ := exists_isRow M (by omega)
    have h1s := hN₁ M (le_trans (le_max_left _ _) (le_max_left _ _)) s hs
    have h2s := hN₂ M (le_trans (le_max_right _ _) (le_max_left _ _)) s hs
    exact h1s.symm.trans h2s
  · intro m hm
    obtain ⟨i, N₁, hN₁⟩ := h2 m hm
    obtain ⟨N₂, hN₂⟩ := ha i
    let M := max (max N₁ N₂) 1
    obtain ⟨r, hr⟩ := exists_isRow M (by omega)
    have h1r := (hN₁ M (le_trans (le_max_left _ _) (le_max_left _ _)) r hr).2
    have h2r := (hN₂ M (le_trans (le_max_right _ _) (le_max_left _ _)) r hr).2
    have haim : a i = m := h2r.symm.trans h1r
    refine ⟨i, haim, ?_⟩
    intro j hj
    exact limit_injective a hstab (hj.trans haim.symm)
  · exact limit_isGreatest a hstab
  · refine h3.mono ?_
    intro n hn
    obtain ⟨r, hr, N₁, hN₁⟩ := hn
    obtain ⟨N₂, hN₂⟩ := hstab r.length
    let M := max (max N₁ N₂) 1
    obtain ⟨s, hs⟩ := exists_isRow M (by omega)
    have h1s := hN₁ M (le_trans (le_max_left _ _) (le_max_left _ _)) s hs
    have h2s := hN₂ M (le_trans (le_max_right _ _) (le_max_left _ _)) s hs
    exact ⟨r, hr, h1s.symm.trans h2s⟩
  · exact unique_of_infinite_containsRow a hstab

theorem necessary : type_of% @OMA.S_oeis_a132075.main → H1 ∧ H2 ∧ H3 ∧ H4 := by
  rintro ⟨a, hbuilt, hbij, _, hinf, _, hstab⟩
  have hpt : ∀ k, ∃ N, ∀ n ≥ N, ∀ r, IsRow n r → k < r.length ∧ r.reverse.getD k 0 = a k := by
    intro k
    obtain ⟨N, hN⟩ := hstab (k + 1)
    refine ⟨N, fun n hn r hr => ?_⟩
    have htake := hN n hn r hr
    have hlen : k + 1 ≤ r.length := by
      have h1 := congrArg List.length htake
      rw [List.length_take, List.length_reverse, prefixValues_length] at h1
      omega
    have hk_rev : k < r.reverse.length := by rw [List.length_reverse]; omega
    have hk_take : k < (r.reverse.take (k + 1)).length := by
      rw [List.length_take, List.length_reverse]; omega
    have hk_pv : k < (prefixValues a (k + 1)).length := by
      rw [prefixValues_length]; omega
    have hget : (r.reverse.take (k + 1))[k]'hk_take = (prefixValues a (k + 1))[k]'hk_pv := by
      simp [htake]
    rw [List.getElem_take, prefixValues_getElem] at hget
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ 0 hk_rev]
    exact hget
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨a k, hpt k⟩
  · intro m hm
    obtain ⟨i, hi, _⟩ := hbij m hm
    obtain ⟨N, hN⟩ := hpt i
    exact ⟨i, N, fun n hn r hr => by simpa [hi] using hN n hn r hr⟩
  · refine hinf.mono ?_
    intro n hn
    obtain ⟨r, hr, hrev⟩ := hn
    obtain ⟨N, hN⟩ := hstab r.length
    exact ⟨r, hr, N, fun m hm s hs => (hN m hm s hs).trans hrev.symm⟩
  · obtain ⟨p, hp0, hpval, hpstep⟩ := hbuilt
    refine ⟨p, hp0, hpstep, ?_⟩
    intro k
    obtain ⟨N, hN⟩ := hstab (p k).length
    exact ⟨N, fun m hm s hs => (hN m hm s hs).trans (hpval k).symm⟩

end OMA.R_oeis_a132075_R1
