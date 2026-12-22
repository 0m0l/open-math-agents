import OMAReductions.R_oeis_a282561_R2

-- Agent: codex
-- Model: gpt-6.2-astra


open OMA.S_oeis_a282561

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def rt (n : ℕ) : ℕ :=
  ([9,8,7,6,5,4,3,2,1,0] : List ℕ).foldl (fun a i =>
    let b := a + 2^i
    if b^2 ≤ n then b else a) 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem rt_sq (i : ℕ) (hi : i < 1024) : rt (i^2) = i := by
  exact (show ∀ j : Fin 1024, rt (j.val^2) = j.val by decide +kernel) ⟨i,hi⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem sqrt_ok (v : ℕ) (hv : v < 1024^2) (h : IsSquare v) :
    (rt v)^2 = v := by
  obtain ⟨t,ht⟩ := h
  have ht' : v = t^2 := by simpa [pow_two] using ht
  have hb : t < 1024 := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left hh 2
    omega
  rw [ht', rt_sq t hb]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def pairs : List (ℕ × ℕ) :=
  (List.range 51).flatMap fun x => (List.range 51).map fun y => (x,y)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem in_pairs {x y : ℕ} (hx : x < 51) (hy : y < 51) :
    (x,y) ∈ pairs :=
  List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def xs : List (ℕ × ℕ) := pairs.filter fun p =>
  decide (p.2 ≤ 2*p.1 ∧ (rt (2*p.1-p.2))^2 = 2*p.1-p.2)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def zs : List (ℕ × ℕ) := pairs.filter fun p =>
  (rt (4*p.1^2+724*p.1*p.2+p.2^2))^2 == 4*p.1^2+724*p.1*p.2+p.2^2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private def cert (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∀ p ∈ xs, ∀ r ∈ zs, p.1^2+p.2^2+r.1^2+r.2^2 = n → (p.1,p.2,r.1,r.2) = q

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private instance (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Decidable (cert n q) := by
  unfold cert
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem uniq (n : ℕ) (hn : n ≤ 2559) (q : ℕ × ℕ × ℕ × ℕ)
    (hq : P n q.1 q.2.1 q.2.2.1 q.2.2.2) (hc : cert n q) : a n = 1 := by
  classical
  apply Set.ncard_eq_one.mpr
  refine ⟨q, ?_⟩
  ext t
  rcases t with ⟨x,y,z,w⟩
  change P n x y z w ↔ (x,y,z,w) ∈ ({q} : Set (ℕ × ℕ × ℕ × ℕ))
  constructor
  · rintro ⟨he,⟨s,hs⟩,hzs⟩
    have hx : x < 51 := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      omega
    have hy : y < 51 := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      omega
    have hz : z < 51 := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      omega
    have hw : w < 51 := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      omega
    have hle : y ≤ 2*x := by
      have := sq_nonneg s
      exact_mod_cast (show (y:ℤ) ≤ 2*x by linarith)
    have he' : 2*x-y = s.natAbs^2 := by
      have h : (2:ℤ)*x = y+(s.natAbs:ℤ)^2 := by rw [Int.natAbs_sq]; linarith
      have h' : 2*x = y+s.natAbs^2 := by exact_mod_cast h
      omega
    have hs' : s.natAbs < 1024 := by
      by_contra! hh
      have := Nat.pow_le_pow_left hh 2
      omega
    have hxy : (x,y) ∈ xs := by
      apply List.mem_filter.mpr
      refine ⟨in_pairs hx hy, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨hle, by rw [he', rt_sq _ hs']⟩
    have hprod : 2*z*w ≤ z^2+w^2 := by
      exact_mod_cast (show (2:ℤ)*z*w ≤ (z:ℤ)^2+w^2 by
        nlinarith [sq_nonneg ((z:ℤ)-w)])
    have hbound : 4*z^2+724*z*w+w^2 < 1024^2 := by nlinarith
    have hzw : (z,w) ∈ zs := by
      apply List.mem_filter.mpr
      exact ⟨in_pairs hz hw, by simpa only [beq_iff_eq] using sqrt_ok _ hbound hzs⟩
    exact Set.mem_singleton_iff.mpr (hc (x,y) hxy (z,w) hzw he)
  · intro h
    have h' : (x,y,z,w) = q := Set.mem_singleton_iff.mp h
    rcases q with ⟨a,b,c,d⟩
    cases h'
    exact hq


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed0 : a 0 = 1 := by
  apply uniq 0 (by decide) (0,0,0,0)
  · exact ⟨by decide, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed7 : a 7 = 1 := by
  apply uniq 7 (by decide) (1,2,1,1)
  · exact ⟨by decide, ⟨0, by norm_num⟩, ⟨27, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed19 : a 19 = 1 := by
  apply uniq 19 (by decide) (1,1,1,4)
  · exact ⟨by decide, ⟨1, by norm_num⟩, ⟨54, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed67 : a 67 = 1 := by
  apply uniq 67 (by decide) (4,7,1,1)
  · exact ⟨by decide, ⟨1, by norm_num⟩, ⟨27, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed191 : a 191 = 1 := by
  apply uniq 191 (by decide) (9,2,5,9)
  · exact ⟨by decide, ⟨4, by norm_num⟩, ⟨181, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed235 : a 235 = 1 := by
  apply uniq 235 (by decide) (7,13,1,4)
  · exact ⟨by decide, ⟨1, by norm_num⟩, ⟨54, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed265 : a 265 = 1 := by
  apply uniq 265 (by decide) (4,7,10,10)
  · exact ⟨by decide, ⟨1, by norm_num⟩, ⟨270, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed347 : a 347 = 1 := by
  apply uniq 347 (by decide) (8,7,15,3)
  · exact ⟨by decide, ⟨3, by norm_num⟩, ⟨183, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed888 : a 888 = 1 := by
  apply uniq 888 (by decide) (14,12,8,22)
  · exact ⟨by decide, ⟨4, by norm_num⟩, ⟨358, by norm_num⟩⟩
  · decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
private theorem seed2559 : a 2559 = 1 := by
  apply uniq 2559 (by decide) (26,3,5,43)
  · exact ⟨by decide, ⟨7, by norm_num⟩, ⟨397, by norm_num⟩⟩
  · decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_oeis_a282561_R2.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed0
  · exact seed7
  · exact seed19
  · exact seed67
  · exact seed191
  · exact seed235
  · exact seed265
  · exact seed347
  · exact seed888
  · exact seed2559

