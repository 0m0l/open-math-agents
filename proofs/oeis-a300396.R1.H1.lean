import OMAReductions.R_oeis_a300396_R1

-- Agent: codex
-- Model: gpt-6.2-astra
open OMA.S_oeis_a300396

private def coords (k j : ℕ) (b : Bool) : ℕ × ℕ :=
  if b then (4^j/2, (2^(2*k+1) - 4^j/2)/63)
  else (2^(2*k+1) - 63*4^j, 4^j)

private def cert (n : ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∀ k : Fin 8, ∀ j : Fin 6, ∀ b : Bool,
    let xy := coords k j b
    xy.1 + 63*xy.2 = 2^(2*k.val+1) → xy.1^2+xy.2^2 ≤ n^2 →
      ∀ z : Fin (n+1),
        let w := Nat.sqrt (n^2-xy.1^2-xy.2^2-z.val^2)
        z.val ≤ w → xy.1^2+xy.2^2+z.val^2+w^2 = n^2 → (xy.1,xy.2,z.val,w) = q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem uniq (n : ℕ) (hn : n ≤ 1774) (q : ℕ × ℕ × ℕ × ℕ)
    (hq : P n q.1 q.2.1 q.2.2.1 q.2.2.2) (hc : cert n q) : a n = 1 := by
  classical
  apply Set.ncard_eq_one.mpr
  refine ⟨q, ?_⟩
  ext t
  rcases t with ⟨x,y,z,w⟩
  change P n x y z w ↔ (x,y,z,w) ∈ ({q} : Set (ℕ × ℕ × ℕ × ℕ))
  constructor
  · rintro ⟨he, hzw, hj, k, hk⟩
    have hx : x ≤ n := by nlinarith
    have hy : y ≤ n := by nlinarith
    have hz : z ≤ n := by nlinarith
    have hp : 2^(2*k+1) ≤ 64*n := by omega
    have hk8 : k < 8 := by
      by_contra! hh
      have hh' : (2:ℕ)^(2*8+1) ≤ 2^(2*k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hh'
      omega
    have hsum : x^2+y^2 ≤ n^2 := by omega
    have hw : Nat.sqrt (n^2-x^2-y^2-z^2) = w := by
      rw [show n^2-x^2-y^2-z^2 = w^2 by omega, Nat.sqrt_eq']
    have usecert (j : ℕ) (hj6 : j < 6) (b : Bool) (hxy : coords k j b = (x,y)) :
        (x,y,z,w) ∈ ({q} : Set (ℕ × ℕ × ℕ × ℕ)) := by
      have hh := hc ⟨k,hk8⟩ ⟨j,hj6⟩ b
      dsimp only at hh
      rw [hxy] at hh
      specialize hh hk hsum ⟨z,by omega⟩
      dsimp only at hh
      rw [hw] at hh
      exact Set.mem_singleton_iff.mpr (hh hzw he)
    rcases hj with ⟨j,hj⟩ | ⟨j,hj⟩
    · have hj6 : j < 6 := by
        by_contra! hh
        have hh' : (4:ℕ)^6 ≤ 4^j := Nat.pow_le_pow_right (by decide) hh
        norm_num at hh'
        omega
      apply usecert j hj6 true
      simp only [coords, ↓reduceIte, Prod.mk.injEq]
      omega
    · have hj6 : j < 6 := by
        by_contra! hh
        have hh' : (4:ℕ)^6 ≤ 4^j := Nat.pow_le_pow_right (by decide) hh
        norm_num at hh'
        omega
      apply usecert j hj6 false
      simp only [coords, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      omega
  · intro ht
    have : (x,y,z,w) = q := Set.mem_singleton_iff.mp ht
    rcases q with ⟨a,b,c,d⟩
    cases this
    exact hq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed2 : a 2 = 1 :=
  uniq 2 (by decide) (2,0,0,0) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 0, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed4 : a 4 = 1 :=
  uniq 4 (by decide) (2,2,2,2) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed5 : a 5 = 1 :=
  uniq 5 (by decide) (2,2,1,4) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed6 : a 6 = 1 :=
  uniq 6 (by decide) (2,0,4,4) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 0, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed10 : a 10 = 1 :=
  uniq 10 (by decide) (8,0,0,6) ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 1, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed13 : a 13 = 1 :=
  uniq 13 (by decide) (8,8,4,5) ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed14 : a 14 = 1 :=
  uniq 14 (by decide) (8,8,2,8) ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed22 : a 22 = 1 :=
  uniq 22 (by decide) (8,8,10,16) ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed25 : a 25 = 1 :=
  uniq 25 (by decide) (2,2,16,19) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed29 : a 29 = 1 :=
  uniq 29 (by decide) (2,2,7,28) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed30 : a 30 = 1 :=
  uniq 30 (by decide) (8,8,14,24) ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed38 : a 38 = 1 :=
  uniq 38 (by decide) (2,0,12,36) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 0, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed46 : a 46 = 1 :=
  uniq 46 (by decide) (32,32,2,8) ⟨by decide, by decide, Or.inl ⟨3,by decide⟩, 5, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed59 : a 59 = 1 :=
  uniq 59 (by decide) (32,32,8,37) ⟨by decide, by decide, Or.inl ⟨3,by decide⟩, 5, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed61 : a 61 = 1 :=
  uniq 61 (by decide) (8,8,28,53) ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed79 : a 79 = 1 :=
  uniq 79 (by decide) (8,8,28,73) ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed91 : a 91 = 1 :=
  uniq 91 (by decide) (2,2,23,88) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed95 : a 95 = 1 :=
  uniq 95 (by decide) (32,32,44,71) ⟨by decide, by decide, Or.inl ⟨3,by decide⟩, 5, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed101 : a 101 = 1 :=
  uniq 101 (by decide) (2,2,28,97) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed103 : a 103 = 1 :=
  uniq 103 (by decide) (2,2,20,101) ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed1315 : a 1315 = 1 :=
  uniq 1315 (by decide) (512,512,61,1096) ⟨by decide, by decide, Or.inl ⟨5,by decide⟩, 7, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem seed1774 : a 1774 = 1 :=
  uniq 1774 (by decide) (8,520,14,1696) ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 7, by decide⟩ (by unfold cert; decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double20 : 1 < a 20 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 20)).mpr
  exact ⟨(2,2,14,14), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (8,8,4,16), ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double52 : 1 < a 52 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 52)).mpr
  exact ⟨(2,2,14,50), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (32,32,16,20), ⟨by decide, by decide, Or.inl ⟨3,by decide⟩, 5, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double100 : 1 < a 100 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 100)).mpr
  exact ⟨(2,2,34,94), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (8,8,64,76), ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double116 : 1 < a 116 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 116)).mpr
  exact ⟨(2,2,62,98), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (2,2,82,82), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double236 : 1 < a 236 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 236)).mpr
  exact ⟨(2,2,122,202), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (2,130,34,194), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 6, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double244 : 1 < a 244 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 244)).mpr
  exact ⟨(32,32,112,212), ⟨by decide, by decide, Or.inl ⟨3,by decide⟩, 5, by decide⟩, (2,130,14,206), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 6, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double316 : 1 < a 316 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 316)).mpr
  exact ⟨(32,32,112,292), ⟨by decide, by decide, Or.inl ⟨3,by decide⟩, 5, by decide⟩, (2,130,34,286), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 6, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double364 : 1 < a 364 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 364)).mpr
  exact ⟨(2,2,38,362), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (8,8,92,352), ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double380 : 1 < a 380 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 380)).mpr
  exact ⟨(2,2,214,314), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (2,130,170,314), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 6, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double404 : 1 < a 404 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 404)).mpr
  exact ⟨(8,8,112,388), ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩, (2,130,254,286), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 6, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double412 : 1 < a 412 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 412)).mpr
  exact ⟨(2,2,70,406), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (8,8,80,404), ⟨by decide, by decide, Or.inl ⟨2,by decide⟩, 4, by decide⟩, by decide⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem double5260 : 1 < a 5260 := by
  unfold a
  apply (Set.one_lt_ncard (OMA.R_oeis_a300396_R1.finite_reps 5260)).mpr
  exact ⟨(2,2,3446,3974), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, (2,2,3514,3914), ⟨by decide, by decide, Or.inl ⟨1,by decide⟩, 3, by decide⟩, by decide⟩

theorem OMA.solution : OMA.R_oeis_a300396_R1.H1 := by
  constructor
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact seed2
    · exact seed4
    · exact seed5
    · exact seed6
    · exact seed10
    · exact seed13
    · exact seed14
    · exact seed22
    · exact seed25
    · exact seed29
    · exact seed30
    · exact seed38
    · exact seed46
    · exact seed59
    · exact seed61
    · exact seed79
    · exact seed91
    · exact seed95
    · exact seed101
    · exact seed103
    · exact seed1315
    · exact seed1774
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact double20
    · exact double52
    · exact double100
    · exact double116
    · exact double236
    · exact double244
    · exact double316
    · exact double364
    · exact double380
    · exact double404
    · exact double412
    · exact double5260

