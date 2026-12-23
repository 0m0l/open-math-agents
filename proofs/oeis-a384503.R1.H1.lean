import OMAReductions.R_oeis_a384503_R1

-- A384503, permutation step. Credit: @GearoidDC
-- Conjecture by David James Sycamore, statement credit Sudharsan Rajendiran.
-- Uses @Brean0's reduction lemmas. The escape argument b_large is adapted
-- from @fundedkaizen, proofs/oeis-a372975.R1.H1.lean (PR #153428).
-- A missing term forces the tail to use only the distance-two rule.
-- A common divisor then gives an unused competitor of controlled size.

namespace OMA.P384503
open OMA.S_oeis_a384503 OMA.R_oeis_a384503_R1

noncomputable def b (k : ℕ) := next (terms k)

lemma recent (k : ℕ) : terms (k+2) = b (k+1) :: b k :: terms k := rfl

lemma big (k : ℕ) : 3 < b k := by
  obtain ⟨j,i,t,e,hj,hi,_⟩ := histories_proper k
  have hp : 0 < b k := by
    unfold b
    rw [e]
    exact (next_valid hj hi).1
  have hu : b k ∉ terms 0 := fun h => next_unused k (history_mem_mono (Nat.zero_le k) h)
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hu
  omega

lemma b_inj : Function.Injective b := by
  suffices h : ∀ i j, i < j → b i ≠ b j by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (h i j l e).elim
    · exact l
    · exact (h j i l e.symm).elim
  intro i j h e
  have hi : b i ∈ terms (i+1) := List.mem_cons_self
  exact next_unused j (e ▸ history_mem_mono (show i+1 ≤ j from h) hi : b j ∈ terms j)

lemma b_large (B : ℕ) : ∃ N, ∀ k, N ≤ k → B < b k := by
  have hfin : (b ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage b_inj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  by_contra hle
  have hmem : k ∈ b ⁻¹' Set.Iic B := Nat.le_of_not_gt hle
  have := hN hmem
  omega

lemma rule (k : ℕ) :
    ((b k).gcd (b (k+1)) = 1 ∧ 1 < (b k).gcd (b (k+2))) ∨
    (1 < (b k).gcd (b (k+1)) ∧ (b (k+1)).gcd (b (k+2)) = 1) :=
  (next_valid (t := terms k) (show 1 < b (k+1) by have := big (k+1); omega)
    (show 1 < b k by have := big k; omega)).2.2

lemma compete (k w : ℕ) (hw : 0 < w) (unused : w ∉ terms (k+2))
    (ok : ((b k).gcd (b (k+1)) = 1 ∧ 1 < (b k).gcd w) ∨
      (1 < (b k).gcd (b (k+1)) ∧ (b (k+1)).gcd w = 1)) : b (k+2) ≤ w :=
  candidate_le (j := b (k+1)) (i := b k) (t := terms k) ⟨hw, unused, ok⟩

lemma occurs (m : ℕ) (hm : 3 < m) : ∃ k, b k = m := by
  classical
  by_contra miss
  have absent (k : ℕ) : m ∉ terms k := by
    intro h
    rcases initial_or_appended h with h0 | ⟨j,_,e⟩
    · simp [terms] at h0
      omega
    · exact miss ⟨j,e⟩
  obtain ⟨N,hN⟩ := b_large m
  have adj (k : ℕ) (hk : N ≤ k) : (b k).gcd (b (k+1)) = 1 := by
    rcases rule k with h|⟨h,h'⟩
    · exact h.1
    have hpos := Nat.gcd_pos_of_pos_right (b (k+1)) (show 0 < m by omega)
    by_cases e : (b (k+1)).gcd m = 1
    · exact ((hN (k+2) (by omega)).not_ge
        (compete k m (by omega) (absent _) (.inr ⟨h,e⟩))).elim
    · exact ((hN (k+3) (by omega)).not_ge
        (compete (k+1) m (by omega) (absent _) (.inl ⟨h',by omega⟩))).elim
  have cop (k : ℕ) (hk : N ≤ k) : (b k).gcd m = 1 := by
    have := Nat.gcd_pos_of_pos_right (b k) (show 0 < m by omega)
    by_contra e
    exact (hN (k+2) (by omega)).not_ge
      (compete k m (by omega) (absent _) (.inl ⟨adj k hk,by omega⟩))
  let W := m * ((terms N).sum + 1)
  have hW : (terms N).sum < W :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by omega : 0 < m))
  have bound (k d : ℕ) (hk : N ≤ k) (hd : 1 < d) (dvd : d ∣ b k) :
      b (k+2) ≤ d * W := by
    have hw : (terms N).sum < d * W :=
      hW.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have fresh : d * W ∉ terms (k+2) := by
      intro h
      rcases initial_or_appended h with h0 | ⟨j,_,e⟩
      · exact hw.not_ge (entry_le_sum (history_mem_mono (Nat.zero_le N) h0))
      change b j = d * W at e
      by_cases hj : j < N
      · have mem : b j ∈ terms (j+1) := List.mem_cons_self
        exact hw.not_ge (entry_le_sum (e ▸ history_mem_mono (show j+1 ≤ N from hj) mem))
      have div : m ∣ b j := e.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right m _) d
      have eq := cop j (by omega)
      rw [Nat.gcd_eq_right div] at eq
      omega
    apply compete k _ (by omega) fresh
    have hg := Nat.gcd_pos_of_pos_right (b k) (show 0 < d * W by omega)
    exact .inl ⟨adj k hk, hd.trans_le (Nat.le_of_dvd hg (Nat.dvd_gcd dvd (dvd_mul_right d W)))⟩
  obtain ⟨L,hL⟩ := b_large (W*W)
  let S := {x : ℕ | ∃ k, max N L ≤ k ∧ b k = x}
  have hs : S.Nonempty := ⟨_,max N L,le_rfl,rfl⟩
  obtain ⟨k,hk,ek⟩ := (Nat.sInf_mem hs : ∃ k, max N L ≤ k ∧ b k = sInf S)
  let d := (b k).gcd (b (k+2))
  have hd : 1 < d := (rule k).resolve_right (fun h => h.1.ne' (adj k (by omega))) |>.2
  have hdk : d ∣ b k := Nat.gcd_dvd_left _ _
  have hb := bound k d (by omega) hd hdk
  obtain ⟨t,ht⟩ := (show d ∣ b (k+2) from Nat.gcd_dvd_right _ _)
  rw [ht] at hb
  have htW := Nat.le_of_mul_le_mul_left hb (by omega : 0 < d)
  have ht1 : t = 1 := by
    have hpos := big (k+2)
    by_cases hz : t = 0
    · simp [hz] at ht
      omega
    by_contra hn
    have htdiv : t ∣ b (k+2) := by rw [ht]; exact dvd_mul_left _ _
    have hl := bound (k+2) t (by omega) (by omega) htdiv
    exact (hL (k+4) (by omega)).not_ge (hl.trans (Nat.mul_le_mul_right W htW))
  rw [ht1, mul_one] at ht
  have hmin : sInf S ≤ b (k+2) := Nat.sInf_le (show b (k+2) ∈ S from ⟨k+2,by omega,rfl⟩)
  have hdle := Nat.le_of_dvd (show 0 < b k by have := big k; omega) hdk
  have := b_inj (show b k = b (k+2) by omega)
  omega

lemma early (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3) : a n = n := by
  rw [a, if_neg (by omega), position_stable (k := 0) (by omega) (by omega)]
  interval_cases n <;> rfl

lemma later (n : ℕ) (hn : 4 ≤ n) : a n = b (n-4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
  rw [append_position, Nat.add_sub_cancel]
  rfl

theorem perm : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    by_cases h : n ≤ 3
    · rwa [early n hn h]
    rw [later n (by omega)]
    have := big (n-4)
    omega
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    by_cases h : i ≤ 3
    · rw [early i hi h] at he
      by_cases h' : j ≤ 3
      · rwa [early j hj h'] at he
      rw [later j (by omega)] at he
      have := big (j-4)
      omega
    rw [later i (by omega)] at he
    by_cases h' : j ≤ 3
    · rw [early j hj h'] at he
      have := big (i-4)
      omega
    rw [later j (by omega)] at he
    have := b_inj he
    omega
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m ≤ 3
    · exact ⟨m,hm,early m hm h⟩
    obtain ⟨k,hk⟩ := occurs m (by omega)
    exact ⟨k+4,show 1 ≤ k+4 by omega,(append_position k).trans hk⟩

end OMA.P384503

theorem OMA.solution : OMA.R_oeis_a384503_R1.H1 := OMA.P384503.perm
