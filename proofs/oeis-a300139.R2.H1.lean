import OMAReductions.R_oeis_a300139_R2

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a300139

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def rt (n : ℕ) : ℕ :=
  ([6,5,4,3,2,1,0] : List ℕ).foldl (fun a i =>
    let b := a + 2^i
    if b^2 ≤ n then b else a) 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem rt_sq (i : ℕ) (hi : i < 96) : rt (i^2) = i := by
  exact (show ∀ j : Fin 96, rt (j.val^2) = j.val by decide +kernel) ⟨i,hi⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def good (x y : ℕ) : Prop :=
  3*y ≤ 4*x ∧ (rt (4*x-3*y))^2 = 4*x-3*y ∧
    ((rt (10*x))^2 = 10*x ∨ (rt y)^2 = y)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private instance (x y : ℕ) : Decidable (good x y) := by unfold good; infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def ys (x : ℕ) : List ℕ := (List.range 96).filter fun y => decide (good x y)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def check (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∀ x : Fin 96, ∀ y ∈ ys x.val, ∀ z : Fin 96,
    let w := rt (n-x.val^2-y^2-z.val^2)
    x.val^2+y^2+z.val^2 ≤ n → z.val ≤ w →
      x.val^2+y^2+z.val^2+w^2 = n → (x.val,y,z.val,w) = q

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private instance (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Decidable (check n q) := by
  unfold check
  infer_instance

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def valid (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  q.1^2+q.2.1^2+q.2.2.1^2+q.2.2.2^2=n ∧ q.2.2.1 ≤ q.2.2.2 ∧
  (∃ s : ℤ, 4*(q.1:ℤ)-3*q.2.1 = s^2) ∧ (IsSquare (10*q.1) ∨ IsSquare q.2.1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem bound96 (x : ℕ) (h : x^2 ≤ 9080) : x < 96 := by
  by_contra! hn
  nlinarith

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem unique_count {n : ℕ} (hn : n ≤ 9080) (q : ℕ × ℕ × ℕ × ℕ)
    (hq : valid n q) (hc : check n q) : a n = 1 := by
  classical
  unfold a
  apply Finset.card_eq_one.mpr
  refine ⟨q, ?_⟩
  ext t
  rcases t with ⟨x,y,z,w⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_,he,hzw,⟨s,hs⟩,hsq⟩
    have hle : 3*y ≤ 4*x := by
      have := sq_nonneg s
      exact_mod_cast (show 3*(y:ℤ) ≤ 4*x by linarith)
    have he' : 4*x-3*y = s.natAbs^2 := by
      have h : 4*(x:ℤ) = 3*y+(s.natAbs:ℤ)^2 := by rw [Int.natAbs_sq]; linarith
      have h' : 4*x = 3*y+s.natAbs^2 := by exact_mod_cast h
      omega
    have sqnat (v : ℕ) (hv : v < 96^2) (h : IsSquare v) : (rt v)^2 = v := by
      obtain ⟨t,ht⟩ := h
      have ht' : t < 96 := by nlinarith
      rw [ht, ← pow_two, rt_sq t ht']
    have hx : x < 96 := bound96 x (by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w])
    have hy : y < 96 := bound96 y (by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w])
    have hz : z < 96 := bound96 z (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg w])
    have hg : good x y := by
      refine ⟨hle, ?_, ?_⟩
      · have hs' : s.natAbs < 96 := by
          by_contra! hh
          have hp := Nat.pow_le_pow_left hh 2
          have hp' : s.natAbs^2 ≤ 4*x := by omega
          omega
        rw [he', rt_sq _ hs']
      · exact hsq.imp (sqnat _ (by omega)) (sqnat _ (by omega))
    have hys : y ∈ ys x := by simpa [ys, List.mem_filter, hy] using hg
    have hw : rt (n-x^2-y^2-z^2) = w := by
      rw [show n-x^2-y^2-z^2 = w^2 by omega, rt_sq]
      exact bound96 w (by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z])
    have h := hc ⟨x,hx⟩ y hys ⟨z,hz⟩
    dsimp only at h
    rw [hw] at h
    exact h (by omega) hzw he
  · intro ht
    subst q
    have he := hq.1
    have hx : x < n+1 := by dsimp at he; nlinarith
    have hy : y < n+1 := by dsimp at he; nlinarith
    have hz : z < n+1 := by dsimp at he; nlinarith
    have hw : w < n+1 := by dsimp at he; nlinarith
    exact ⟨⟨hx,hy,hz,hw⟩,hq⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed0 : a 0 = 1 := by
  apply unique_count (by decide) (0,0,0,0)
  · exact ⟨by decide, by decide, ⟨0, by norm_num⟩, Or.inl ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed7 : a 7 = 1 := by
  apply unique_count (by decide) (1,1,1,2)
  · exact ⟨by decide, by decide, ⟨1, by norm_num⟩, Or.inr ⟨1, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed8 : a 8 = 1 := by
  apply unique_count (by decide) (0,0,2,2)
  · exact ⟨by decide, by decide, ⟨0, by norm_num⟩, Or.inl ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed13 : a 13 = 1 := by
  apply unique_count (by decide) (0,0,2,3)
  · exact ⟨by decide, by decide, ⟨0, by norm_num⟩, Or.inl ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed22 : a 22 = 1 := by
  apply unique_count (by decide) (1,1,2,4)
  · exact ⟨by decide, by decide, ⟨1, by norm_num⟩, Or.inr ⟨1, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed23 : a 23 = 1 := by
  apply unique_count (by decide) (3,1,2,3)
  · exact ⟨by decide, by decide, ⟨3, by norm_num⟩, Or.inr ⟨1, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed24 : a 24 = 1 := by
  apply unique_count (by decide) (4,0,2,2)
  · exact ⟨by decide, by decide, ⟨4, by norm_num⟩, Or.inr ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed31 : a 31 = 1 := by
  apply unique_count (by decide) (1,1,2,5)
  · exact ⟨by decide, by decide, ⟨1, by norm_num⟩, Or.inr ⟨1, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed44 : a 44 = 1 := by
  apply unique_count (by decide) (3,1,3,5)
  · exact ⟨by decide, by decide, ⟨3, by norm_num⟩, Or.inr ⟨1, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed56 : a 56 = 1 := by
  apply unique_count (by decide) (4,0,2,6)
  · exact ⟨by decide, by decide, ⟨4, by norm_num⟩, Or.inr ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed71 : a 71 = 1 := by
  apply unique_count (by decide) (3,1,5,6)
  · exact ⟨by decide, by decide, ⟨3, by norm_num⟩, Or.inr ⟨1, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed79 : a 79 = 1 := by
  apply unique_count (by decide) (7,1,2,5)
  · exact ⟨by decide, by decide, ⟨5, by norm_num⟩, Or.inr ⟨1, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed88 : a 88 = 1 := by
  apply unique_count (by decide) (4,0,6,6)
  · exact ⟨by decide, by decide, ⟨4, by norm_num⟩, Or.inr ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed109 : a 109 = 1 := by
  apply unique_count (by decide) (0,0,3,10)
  · exact ⟨by decide, by decide, ⟨0, by norm_num⟩, Or.inl ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed120 : a 120 = 1 := by
  apply unique_count (by decide) (4,0,2,10)
  · exact ⟨by decide, by decide, ⟨4, by norm_num⟩, Or.inr ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed152 : a 152 = 1 := by
  apply unique_count (by decide) (4,0,6,10)
  · exact ⟨by decide, by decide, ⟨4, by norm_num⟩, Or.inr ⟨0, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed184 : a 184 = 1 := by
  apply unique_count (by decide) (10,8,2,4)
  · exact ⟨by decide, by decide, ⟨4, by norm_num⟩, Or.inl ⟨10, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed472 : a 472 = 1 := by
  apply unique_count (by decide) (12,16,6,6)
  · exact ⟨by decide, by decide, ⟨0, by norm_num⟩, Or.inr ⟨4, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed1912 : a 1912 = 1 := by
  apply unique_count (by decide) (28,16,14,26)
  · exact ⟨by decide, by decide, ⟨8, by norm_num⟩, Or.inr ⟨4, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed6008 : a 6008 = 1 := by
  apply unique_count (by decide) (12,16,42,62)
  · exact ⟨by decide, by decide, ⟨0, by norm_num⟩, Or.inr ⟨4, by decide⟩⟩
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed9080 : a 9080 = 1 := by
  apply unique_count (by decide) (10,12,0,94)
  · exact ⟨by decide, by decide, ⟨2, by norm_num⟩, Or.inl ⟨10, by decide⟩⟩
  · decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_oeis_a300139_R2.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed0
  · exact seed7
  · exact seed8
  · exact seed13
  · exact seed22
  · exact seed23
  · exact seed24
  · exact seed31
  · exact seed44
  · exact seed56
  · exact seed71
  · exact seed79
  · exact seed88
  · exact seed109
  · exact seed120
  · exact seed152
  · exact seed184
  · exact seed472
  · exact seed1912
  · exact seed6008
  · exact seed9080

