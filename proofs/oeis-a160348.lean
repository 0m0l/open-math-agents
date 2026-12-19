import OMAStatements.S_oeis_a160348

open OMA.S_oeis_a160348
open Function

namespace OMA.P_oeis_a160348

def oddIndex (n : ℕ) : ℕ := (oddPart n - 1) / 2

lemma oddPart_double (n : ℕ) (hn : n ≠ 0) :
    oddPart (2 * n) = oddPart n := by
  unfold oddPart
  rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hn, padicValNat_self,
    add_comm 1, pow_succ', Nat.mul_div_mul_left _ _ (by decide : 0 < (2 : ℕ))]

lemma oddIndex_odd (n : ℕ) (hn : ¬ 2 ∣ n) : oddIndex n = n / 2 := by
  unfold oddIndex oddPart
  rw [padicValNat.eq_zero_of_not_dvd hn, pow_zero, Nat.div_one]
  rw [Nat.dvd_iff_mod_eq_zero] at hn
  omega

lemma reached (k n : ℕ) (hn : 0 < n) (h : (collatz^[k]) n = 1) :
    ∃ j, (parent^[j]) (oddIndex n) = 0 := by
  induction k generalizing n with
  | zero =>
    change n = 1 at h
    subst n
    exact ⟨0, by rw [Function.iterate_zero_apply, oddIndex_odd 1 (by decide)]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    by_cases hd : 2 ∣ n
    · obtain ⟨m, hm⟩ := hd
      have hmpos : 0 < m := by omega
      have hc : collatz n = m := by
        unfold collatz
        rw [if_pos (show 2 ∣ n from ⟨m, hm⟩), hm]
        omega
      rw [hc] at h
      rw [hm, oddIndex, oddPart_double m (by omega)]
      exact ih m hmpos h
    · have hc : collatz n = 3 * n + 1 := by simp [collatz, hd]
      rw [hc] at h
      have he : n = 2 * (n / 2) + 1 := by
        rw [Nat.dvd_iff_mod_eq_zero] at hd
        omega
      have hf : 3 * n + 1 = 2 * (3 * (n / 2) + 2) := by omega
      obtain ⟨j, hj⟩ := ih (3 * n + 1) (by omega) h
      rw [hf, oddIndex, oddPart_double _ (by omega)] at hj
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, oddIndex_odd n hd]
      exact hj

lemma all_reach (hc : ∀ n : ℕ, 0 < n → ∃ k, (collatz^[k]) n = 1) :
    ∀ n : ℕ, ∃ k, (parent^[k]) n = 0 := by
  intro n
  obtain ⟨k, hk⟩ := hc (2 * n + 1) (by omega)
  have h := reached k (2 * n + 1) (by omega) hk
  rw [oddIndex_odd _ (by omega : ¬ 2 ∣ 2 * n + 1)] at h
  simpa only [show (2 * n + 1) / 2 = n by omega] using h

lemma path_mem (n : ℕ) (h : ∃ k, (parent^[k]) n = 0) : n ∈ path n := by
  classical
  unfold path
  rw [dif_pos h, List.mem_map]
  refine ⟨0, ?_, rfl⟩
  simp

lemma path_nodup (n : ℕ) (h : ∃ k, (parent^[k]) n = 0) :
    (path n).Nodup := by
  classical
  unfold path
  rw [dif_pos h]
  apply List.Nodup.map_on _ (List.nodup_reverse.mpr List.nodup_range)
  intro i hi j hj he
  simp only [List.mem_reverse, List.mem_range] at hi hj
  have no_lt : ∀ u v : ℕ, v ≤ Nat.find h → u < v →
      (parent^[u]) n ≠ (parent^[v]) n := by
    intro u v hv huv huv'
    have hz : (parent^[Nat.find h - v + u]) n = 0 := by
      rw [Function.iterate_add_apply, huv', ← Function.iterate_add_apply,
        show Nat.find h - v + v = Nat.find h by omega]
      exact Nat.find_spec h
    exact Nat.find_min h (by omega) hz
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (no_lt i j (by omega) hij he)
  · exact hij
  · exact False.elim (no_lt j i (by omega) hij he.symm)

lemma labeled_prefix (i j : ℕ) (h : i ≤ j) : labeled i <+: labeled j := by
  induction h with
  | refl => rfl
  | step h ih =>
    exact ih.trans (by rw [labeled]; apply List.prefix_append)

lemma labeled_mem (hr : ∀ n : ℕ, ∃ k, (parent^[k]) n = 0) (n : ℕ) :
    n ∈ labeled (n+1) := by
  classical
  rw [labeled, List.mem_append, List.mem_filter]
  by_cases hm : n ∈ labeled n
  · exact Or.inl hm
  · exact Or.inr ⟨path_mem n (hr n), by simp [hm]⟩

lemma labeled_nodup (hr : ∀ n : ℕ, ∃ k, (parent^[k]) n = 0) (n : ℕ) :
    (labeled n).Nodup := by
  classical
  induction n with
  | zero => simp [labeled]
  | succ n ih =>
    rw [labeled]
    apply ih.append ((path_nodup n (hr n)).filter _)
    rw [List.disjoint_left]
    intro x hx hy
    simp [hx] at hy

lemma label_eq (hr : ∀ n : ℕ, ∃ k, (parent^[k]) n = 0)
    (n t : ℕ) (hn : n ∈ labeled t) : a n = (labeled t).idxOf n := by
  unfold a
  rcases le_total (n+1) t with h | h
  · exact (labeled_prefix (n+1) t h).idxOf_eq_of_mem (labeled_mem hr n)
  · exact ((labeled_prefix t (n+1) h).idxOf_eq_of_mem hn).symm

end OMA.P_oeis_a160348

open OMA.P_oeis_a160348

theorem OMA.solution : type_of% @OMA.S_oeis_a160348.main := by
  classical
  intro hc
  have hr := all_reach hc
  constructor
  · intro x y h
    let t := max (x+1) (y+1)
    have hx : x ∈ labeled t :=
      (labeled_prefix (x+1) t (le_max_left _ _)).subset (labeled_mem hr x)
    have hy : y ∈ labeled t :=
      (labeled_prefix (y+1) t (le_max_right _ _)).subset (labeled_mem hr y)
    rw [label_eq hr x t hx, label_eq hr y t hy] at h
    have hx' := List.getElem?_idxOf hx
    have hy' := List.getElem?_idxOf hy
    rw [h, hy'] at hx'
    simpa using hx'.symm
  · intro k
    have hs : Finset.range (k+1) ⊆ (labeled (k+1)).toFinset := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [List.mem_toFinset]
      exact (labeled_prefix (x+1) (k+1) (by omega)).subset (labeled_mem hr x)
    have hb := Finset.card_le_card hs
    rw [Finset.card_range] at hb
    have hl : k < (labeled (k+1)).length := by
      have := List.toFinset_card_le (l := labeled (k+1))
      omega
    let i : Fin (labeled (k+1)).length := ⟨k, hl⟩
    let x := (labeled (k+1)).get i
    have hm : x ∈ labeled (k+1) := List.get_mem _ _
    exact ⟨x, (label_eq hr x (k+1) hm).trans
      (List.get_idxOf (labeled_nodup hr _) i)⟩
