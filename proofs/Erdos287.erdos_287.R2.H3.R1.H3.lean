import OMAReductions.R_Erdos287_erdos_287_R2_H3_R1

/-! The search clears denominators and tests divisibility before branching. -/
open Erdos287 Finset

private def total : ℕ := 5342931457063200
private def wt (x : ℕ) := total / x

private def factor (n : ℕ) : ℕ :=
  [5342931457063200, 5342931457063200, 2671465728531600, 890488576177200,
   445244288088600, 89048857617720, 89048857617720, 12721265373960,
   6360632686980, 2120210895660, 2120210895660, 192746445060, 192746445060,
   14826649620, 14826649620, 14826649620, 7413324810, 436077930, 436077930,
   22951470, 22951470, 22951470, 22951470, 997890, 997890, 199578, 199578,
   66526, 66526, 2294, 2294, 74, 37, 37, 37, 37, 37, 1][n]?.getD 1

set_option maxHeartbeats 2000000 in
private theorem factors : ∀ n x : Fin 38, 1 < x.val → x.val ≤ n.val →
    factor n.val ∣ wt x.val := by decide +kernel

private def search : ℕ → ℕ → ℕ → Bool
  | 0, r, _ => r == 0
  | n+1, r, t =>
    r == 0 || (decide (1 < n+1 ∧ t ≤ n+3 ∧ factor (n+1) ∣ r) &&
      ((decide (wt (n+1) ≤ r) && search n (r - wt (n+1)) (n+1)) ||
        search n r t))

set_option maxHeartbeats 2000000 in
private theorem exhausted : search 37 total 0 = false := by decide +kernel

private theorem complete (n : ℕ) (hn : n ≤ 37) (S : Finset ℕ)
    (hb : ∀ x ∈ S, 1 < x ∧ x ≤ n)
    (hg : ∀ y ∈ S, ∀ x ∈ S, x < y → ∃ z ∈ S, z < y ∧ y ≤ z+2)
    (t : ℕ) (ht : S.Nonempty → ∃ z ∈ S, t ≤ z+2) :
    search n (∑ x ∈ S, wt x) t = true := by
  induction n generalizing S t with
  | zero =>
    have : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      specialize hb x hx
      omega
    simp [this, search]
  | succ n ih =>
    rw [search, Bool.or_eq_true]
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    right
    obtain ⟨z,hz,htz⟩ := ht h
    have hzb := hb z hz
    have hd : factor (n+1) ∣ ∑ x ∈ S, wt x := by
      apply dvd_sum
      intro x hx
      obtain ⟨a,b⟩ := hb x hx
      exact factors ⟨n+1, by omega⟩ ⟨x, by omega⟩ a b
    refine (Bool.and_eq_true ..).mpr ⟨decide_eq_true ⟨by omega, by omega, hd⟩, ?_⟩
    rw [Bool.or_eq_true]
    by_cases hm : n+1 ∈ S
    · left
      rw [← add_sum_erase S wt hm, Nat.add_sub_cancel_left]
      refine (Bool.and_eq_true ..).mpr ⟨decide_eq_true (by omega), ?_⟩
      apply ih (by omega)
      · intro x hx
        obtain ⟨ne,hx⟩ := mem_erase.mp hx
        specialize hb x hx
        omega
      · intro y hy x hx lt
        obtain ⟨w,hw,l,u⟩ := hg y (mem_of_mem_erase hy) x (mem_of_mem_erase hx) lt
        have := hb y (mem_of_mem_erase hy)
        exact ⟨w, mem_erase.mpr ⟨by omega,hw⟩,l,u⟩
      · rintro ⟨x,hx⟩
        obtain ⟨ne,hx⟩ := mem_erase.mp hx
        have := hb x hx
        obtain ⟨w,hw,l,u⟩ := hg _ hm x hx (by omega)
        exact ⟨w, mem_erase.mpr ⟨by omega,hw⟩,u⟩
    · right
      refine ih (by omega) S ?_ hg t ht
      intro x hx
      have ne : x ≠ n+1 := fun e => hm (e ▸ hx)
      specialize hb x hx
      omega

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R2_H3_R1.H3 := by
  intro k hk s hs hb hsum
  by_contra! hgap
  let S := univ.image s
  have bound : ∀ x ∈ S, 1 < x ∧ x ≤ 37 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hb i
  have sumS : ∑ x ∈ S, wt x = total := by
    unfold S
    rw [sum_image hs.injective.injOn]
    suffices h : (↑(∑ i : Fin k, wt (s i)) : ℝ) = total by exact_mod_cast h
    rw [Nat.cast_sum]
    calc
      _ = ∑ i : Fin k, (total : ℝ) * (1 / (s i : ℝ)) := by
        apply sum_congr rfl
        intro i _
        have all : ∀ x : Fin 38, 1 < x.val → x.val ∣ total := by decide +kernel
        have hi := hb i
        have d : s i ∣ total := all ⟨s i, by omega⟩ hi.1
        rw [wt, Nat.cast_div d (by exact_mod_cast (show s i ≠ 0 by omega)),
          ← mul_div_assoc, mul_one]
      _ = _ := by rw [← mul_sum, hsum, mul_one]
  have gap : ∀ y ∈ S, ∀ x ∈ S, x < y → ∃ z ∈ S, z < y ∧ y ≤ z+2 := by
    intro y hy x hx lt
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have ji := Fin.lt_def.mp (hs.lt_iff_lt.mp lt)
    let p : Fin k := ⟨i.val-1, by omega⟩
    refine ⟨s p, mem_image_of_mem s (mem_univ p), hs (Fin.lt_def.mpr (by simp [p]; omega)), ?_⟩
    have step : s ⟨i.val-1+1, by omega⟩ - s p ≤ max_gap k s := by
      unfold max_gap
      exact Finset.le_sup (f := fun a : Fin (k-1) =>
        s ⟨a.val+1, by omega⟩ - s ⟨a.val, by omega⟩)
        (Finset.mem_univ (⟨i.val-1, by omega⟩ : Fin (k-1)))
    have e : (⟨i.val-1+1, by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
    rw [e] at step
    omega
  have h := complete 37 le_rfl S bound gap 0 (by
    rintro ⟨x,hx⟩
    exact ⟨x,hx, Nat.zero_le _⟩)
  rw [sumS, exhausted] at h
  contradiction
