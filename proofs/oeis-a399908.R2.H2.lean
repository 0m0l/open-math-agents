import OMAReductions.R_oeis_a399908_R2

namespace OMA.R_oeis_a399908_R2
open OMA.S_oeis_a399908

def xget : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i+1 => xget xs i

def xpref (P : List ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => xpref P j + xget P j

abbrev XDesc (a : ℕ → ℕ → ℕ) (s : ℕ) (P : List ℕ) (c m : ℕ) : Prop :=
  (∀ i < P.length, a s i = xget P i) ∧
    ∀ j, P.length ≤ j → partialSum a s j + m = (j+1+c).choose 2

abbrev xmem (P : List ℕ) (c m n : ℕ) : Prop :=
  (∃ i < P.length, xpref P (i+1) = n) ∨
    ∃ j < 40, 0 < j ∧ P.length ≤ j ∧ (j+1+c)*(j+1+c-1)/2 = n+m

def xD : ℕ → List ℕ × ℕ × ℕ
  | 0 => ([], 0, 0)
  | 1 => ([2], 1, 1)
  | 2 => ([4,3,1], 1, 2)
  | 3 => ([11,1,4,2,5,6,3,7,8,9], 1, 10)
  | 4 => ([17,5,2,1,6,7,3,8,9,4,10,11,13,12,14,15], 1, 16)
  | 5 => ([30,3,4,5,6,2,1,8,10,11,7,12,13,9,17,16,14,15,18,19,20,21,22,23,24,25,26,27,28], 1, 29)
  | _ => ([], 0, 0)

abbrev XBlk (r n : ℕ) : Prop := ∃ s < r, xmem (xD s).1 (xD s).2.1 (xD s).2.2 n

abbrev XCheck (r : ℕ) (Q : List ℕ) (v : ℕ) : Prop :=
  xpref Q Q.length + v < 700 ∧ 0 < v ∧ (∀ i < Q.length, xget Q i ≠ v) ∧
    ¬ XBlk r (xpref Q Q.length + v) ∧
    ∀ m < v, 0 < m → (∃ i < Q.length, xget Q i = m) ∨ XBlk r (xpref Q Q.length + m)

theorem xget_snoc (Q : List ℕ) (v i : ℕ) (h : i < Q.length) : xget (Q ++ [v]) i = xget Q i := by
  induction Q generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      show xget (xs ++ [v]) i = xget xs i
      exact ih i (by simp at h; omega)

theorem xget_snoc_len (Q : List ℕ) (v : ℕ) : xget (Q ++ [v]) Q.length = v := by
  induction Q with
  | nil => rfl
  | cons x xs ih => exact ih

theorem xps_pref {a : ℕ → ℕ → ℕ} {s : ℕ} {P : List ℕ} (h : ∀ i < P.length, a s i = xget P i) :
    ∀ j ≤ P.length, partialSum a s j = xpref P j := by
  intro j
  induction j with
  | zero => intro _; simp [partialSum, xpref]
  | succ j ih =>
    intro hj
    have hx : xpref P (j+1) = xpref P j + xget P j := rfl
    rw [sum_step, ih (by omega), h j (by omega), hx]

theorem xmem_iff {a : ℕ → ℕ → ℕ} {s : ℕ} {P : List ℕ} {c m n : ℕ} (h : XDesc a s P c m)
    (hn : n + m < 820) :
    (∃ j, 0 < j ∧ partialSum a s j = n) ↔ xmem P c m n := by
  have pp := xps_pref h.1
  constructor
  · rintro ⟨j, hj, e⟩
    by_cases hjK : j ≤ P.length
    · left
      refine ⟨j-1, by omega, ?_⟩
      rw [show j - 1 + 1 = j by omega, ← pp j hjK, e]
    · right
      have t := h.2 j (by omega)
      have big : j < 40 := by
        by_contra hc
        have mono := Nat.choose_le_choose 2 (show 41 ≤ j+1+c by omega)
        have v : Nat.choose 41 2 = 820 := by decide
        omega
      have ct := Nat.choose_two_right (j+1+c)
      exact ⟨j, big, hj, by omega, by omega⟩
  · rintro (⟨i, hi, e⟩ | ⟨j, hj40, hj, hK, e⟩)
    · exact ⟨i+1, by omega, by rw [pp (i+1) (by omega)]; exact e⟩
    · have t := h.2 j hK
      have ct := Nat.choose_two_right (j+1+c)
      exact ⟨j, hj, by omega⟩

theorem xblk_iff {a : ℕ → ℕ → ℕ} {r : ℕ}
    (hD : ∀ s < r, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2) (hr : r ≤ 7) (n : ℕ) (hn : n < 700) :
    (∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j) ↔ XBlk r n := by
  have Dm : ∀ s < 7, (xD s).2.2 ≤ 29 := by decide
  constructor
  · rintro ⟨s, hs, j, hj, e⟩
    exact ⟨s, hs, (xmem_iff (hD s hs) (by have := Dm s (by omega); omega)).1 ⟨j, hj, e.symm⟩⟩
  · rintro ⟨s, hs, hm⟩
    obtain ⟨j, hj, e⟩ := (xmem_iff (hD s hs) (by have := Dm s (by omega); omega)).2 hm
    exact ⟨s, hs, j, hj, e.symm⟩

theorem xpre_nil {a : ℕ → ℕ → ℕ} {r : ℕ} : ∀ i < ([] : List ℕ).length, a r i = xget [] i := by
  intro i hi
  simp at hi

theorem xstep {a : ℕ → ℕ → ℕ} {r : ℕ} {Q : List ℕ} (g : greedy a) (v : ℕ) (hr : r ≤ 7)
    (hD : ∀ s < r, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2)
    (hpre : ∀ i < Q.length, a r i = xget Q i)
    (hchk : XCheck r Q v) :
    ∀ i < (Q ++ [v]).length, a r i = xget (Q ++ [v]) i := by
  obtain ⟨hlt, hv, hnot, hfree, hall⟩ := hchk
  have S : partialSum a r Q.length = xpref Q Q.length := xps_pref hpre Q.length le_rfl
  have key : a r Q.length = v := by
    refine take_move (B := fun n => ∃ s < r, ∃ j, 0 < j ∧ n = partialSum a s j) g
      (fun _ => Iff.rfl) hv ?_ ?_ ?_
    · rintro ⟨i, hi, e⟩
      exact hnot i hi (by rw [← hpre i hi]; exact e)
    · rw [S]
      intro hb
      exact hfree ((xblk_iff hD hr _ (by omega)).1 hb)
    · intro m hm hmv
      rcases hall m hmv hm with ⟨i, hi, e⟩ | hb
      · exact Or.inl ⟨i, hi, by rw [hpre i hi]; exact e⟩
      · right
        rw [S]
        exact (xblk_iff hD hr _ (by omega)).2 hb
  intro i hi
  simp at hi
  by_cases hiQ : i < Q.length
  · rw [xget_snoc Q v i hiQ]; exact hpre i hiQ
  · have e : i = Q.length := by omega
    subst e
    rw [xget_snoc_len]; exact key

theorem xhD_succ {a : ℕ → ℕ → ℕ} {r : ℕ}
    (h : ∀ s < r, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2)
    (d : XDesc a r (xD r).1 (xD r).2.1 (xD r).2.2) :
    ∀ s < r+1, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2 := by
  intro s hs
  by_cases h' : s < r
  · exact h s h'
  · have e : s = r := by omega
    subst e
    exact d

theorem xdesc0 {a : ℕ → ℕ → ℕ} (g : greedy a) : XDesc a 0 [] 0 0 := by
  refine ⟨fun i hi => by simp at hi, fun j _ => ?_⟩
  simp [zero_sum g]

theorem xdesc1 {a : ℕ → ℕ → ℕ} (g : greedy a) (e10 : a 1 0 = 2) : XDesc a 1 [2] 1 1 := by
  have tl := tail_lock g (r := 1) (K := 1) (m := 1) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi => by
      have h0 : i = 0 := by omega
      subst h0
      exact ⟨by omega, by omega⟩)
    (fun s hs j => by
      have h0 : s = 0 := by omega
      subst h0
      exact Or.inr ⟨0, by norm_num, by norm_num, j, by simp [zero_sum g]⟩)
  refine ⟨?_, ?_⟩
  · intro i hi
    have h0 : i = 0 := by simp at hi; omega
    subst h0
    exact e10
  · intro j hj
    have h := tl.2.1 j (by simp at hj; omega)
    rw [show j + 1 + 1 = j + 2 by omega]
    exact h

theorem xdesc_of {a : ℕ → ℕ → ℕ} (g : greedy a) (R s : ℕ) (P : List ℕ) (m : ℕ)
    (sm : a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 2 1 = 3 ∧ a 2 2 = 1)
    (short : ∀ r, 3 ≤ r → r ≤ R → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0)
    (hs : 0 < s) (hsR : s ≤ R)
    (hp : ∀ i < P.length, a s i = xget P i)
    (hP0 : 0 < P.length ∧ xget P 0 = P.length + 1)
    (hm : (s = 2 ∧ m = 2) ∨ (s ≠ 2 ∧ m = P.length)) :
    XDesc a s P 1 m := by
  have e0 := hp 0 hP0.1
  rw [hP0.2] at e0
  refine ⟨hp, fun j hj => ?_⟩
  obtain ⟨_, h2, _⟩ := range_from_prefix g R sm short s hs hsR
  have e := h2 j (by omega)
  rw [show j + 1 + 1 = j + 2 by omega]
  rcases hm with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> split_ifs at e <;> omega

theorem xshort_of {a : ℕ → ℕ → ℕ} {r : ℕ} (P : List ℕ) (hp : ∀ i < P.length, a r i = xget P i)
    (hP : 0 < P.length ∧ xget P 0 = P.length + 1 ∧
      ∀ i < P.length, 0 < i → xget P i + 1 < P.length + 1) :
    ∀ i, 0 < i → i+1 < a r 0 → a r i + 1 < a r 0 := by
  obtain ⟨h1, h2, h3⟩ := hP
  have e0 := hp 0 h1
  rw [h2] at e0
  intro i hi hi2
  have ei := hp i (by omega)
  have ci := h3 i (by omega) hi
  omega

theorem h2_proof : H2 := by
  unfold H2
  intro a g
  have d0 : XDesc a 0 [] 0 0 := xdesc0 g
  have hD0 : ∀ s < 0, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2 :=
    fun s hs => absurd hs (Nat.not_lt_zero s)
  have hD1 : ∀ s < 1, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2 := xhD_succ hD0 d0
  have p := xstep g 2 (by norm_num) hD1 xpre_nil (by decide +kernel)
  have e10 : a 1 0 = 2 := p 0 (by decide)
  have d1 : XDesc a 1 [2] 1 1 := xdesc1 g e10
  have hD2 : ∀ s < 2, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2 := xhD_succ hD1 d1
  have p := xstep g 4 (by norm_num) hD2 xpre_nil (by decide +kernel)
  have p := xstep g 3 (by norm_num) hD2 p (by decide +kernel)
  have p := xstep g 1 (by norm_num) hD2 p (by decide +kernel)
  have e20 : a 2 0 = 4 := p 0 (by decide)
  have e21 : a 2 1 = 3 := p 1 (by decide)
  have e22 : a 2 2 = 1 := p 2 (by decide)
  have sm : a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 2 1 = 3 ∧ a 2 2 = 1 := ⟨e10, e20, e21, e22⟩
  have short2 : ∀ r, 3 ≤ r → r ≤ 2 → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0 :=
    fun r h1 h2 => absurd (le_trans h1 h2) (by decide)
  have d2 : XDesc a 2 [4,3,1] 1 2 :=
    xdesc_of g 2 2 _ 2 sm short2 (by norm_num) le_rfl p (by decide) (by decide)
  have hD3 : ∀ s < 3, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2 := xhD_succ hD2 d2
  have p := xstep g 11 (by norm_num) hD3 xpre_nil (by decide +kernel)
  have p := xstep g 1 (by norm_num) hD3 p (by decide +kernel)
  have p := xstep g 4 (by norm_num) hD3 p (by decide +kernel)
  have p := xstep g 2 (by norm_num) hD3 p (by decide +kernel)
  have p := xstep g 5 (by norm_num) hD3 p (by decide +kernel)
  have p := xstep g 6 (by norm_num) hD3 p (by decide +kernel)
  have p := xstep g 3 (by norm_num) hD3 p (by decide +kernel)
  have p := xstep g 7 (by norm_num) hD3 p (by decide +kernel)
  have p := xstep g 8 (by norm_num) hD3 p (by decide +kernel)
  have p := xstep g 9 (by norm_num) hD3 p (by decide +kernel)
  have e30 : a 3 0 = 11 := p 0 (by decide)
  have sh3 := xshort_of [11,1,4,2,5,6,3,7,8,9] p (by decide)
  have short3 : ∀ r, 3 ≤ r → r ≤ 3 → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0 := by
    intro r h1 h2
    obtain rfl : r = 3 := by omega
    exact sh3
  have d3 : XDesc a 3 [11,1,4,2,5,6,3,7,8,9] 1 10 :=
    xdesc_of g 3 3 _ 10 sm short3 (by norm_num) le_rfl p (by decide) (by decide)
  have hD4 : ∀ s < 4, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2 := xhD_succ hD3 d3
  have p := xstep g 17 (by norm_num) hD4 xpre_nil (by decide +kernel)
  have p := xstep g 5 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 2 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 1 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 6 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 7 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 3 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 8 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 9 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 4 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 10 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 11 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 13 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 12 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 14 (by norm_num) hD4 p (by decide +kernel)
  have p := xstep g 15 (by norm_num) hD4 p (by decide +kernel)
  have sh4 := xshort_of [17,5,2,1,6,7,3,8,9,4,10,11,13,12,14,15] p (by decide)
  have short4 : ∀ r, 3 ≤ r → r ≤ 4 → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0 := by
    intro r h1 h2
    interval_cases r <;> first | exact sh3 | exact sh4
  have d4 : XDesc a 4 [17,5,2,1,6,7,3,8,9,4,10,11,13,12,14,15] 1 16 :=
    xdesc_of g 4 4 _ 16 sm short4 (by norm_num) le_rfl p (by decide) (by decide)
  have hD5 : ∀ s < 5, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2 := xhD_succ hD4 d4
  have p := xstep g 30 (by norm_num) hD5 xpre_nil (by decide +kernel)
  have p := xstep g 3 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 4 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 5 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 6 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 2 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 1 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 8 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 10 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 11 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 7 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 12 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 13 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 9 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 17 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 16 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 14 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 15 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 18 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 19 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 20 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 21 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 22 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 23 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 24 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 25 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 26 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 27 (by norm_num) hD5 p (by decide +kernel)
  have p := xstep g 28 (by norm_num) hD5 p (by decide +kernel)
  have e50 : a 5 0 = 30 := p 0 (by decide)
  have sh5 := xshort_of [30,3,4,5,6,2,1,8,10,11,7,12,13,9,17,16,14,15,18,19,20,21,22,23,24,25,26,27,28] p (by decide)
  have short5 : ∀ r, 3 ≤ r → r ≤ 5 → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0 := by
    intro r h1 h2
    interval_cases r <;> first | exact sh3 | exact sh4 | exact sh5
  have d5 : XDesc a 5 [30,3,4,5,6,2,1,8,10,11,7,12,13,9,17,16,14,15,18,19,20,21,22,23,24,25,26,27,28] 1 29 :=
    xdesc_of g 5 5 _ 29 sm short5 (by norm_num) le_rfl p (by decide) (by decide)
  have hD6 : ∀ s < 6, XDesc a s (xD s).1 (xD s).2.1 (xD s).2.2 := xhD_succ hD5 d5
  have p := xstep g 40 (by norm_num) hD6 xpre_nil (by decide +kernel)
  have e60 : a 6 0 = 40 := p 0 (by decide)
  exact ⟨⟨by have h := zero_row g 0; omega, e10, e20, e30, e50, e60⟩, ⟨e21, e22⟩, short5⟩

end OMA.R_oeis_a399908_R2

theorem OMA.solution : OMA.R_oeis_a399908_R2.H2 := by
  exact OMA.R_oeis_a399908_R2.h2_proof
