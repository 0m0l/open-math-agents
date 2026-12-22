import OMAReductions.R_oeis_a393024_R1_H3_R1
import Mathlib.Data.List.GetD

-- Credit: @chaselario

private def cor : List ℕ → ℕ
  | [] => 0
  | a::l => a ||| cor l

private theorem cor_sound (l : List ℕ) {n : ℕ} (h : (cor l).testBit n = true) :
    ∃ v ∈ l, v.testBit n = true := by
  induction l with
  | nil => simp [cor] at h
  | cons a l ih =>
    simp only [cor, Nat.testBit_or, Bool.or_eq_true_iff] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨v,hv,htrue⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem a hv,htrue⟩

private def addLast (b e : ℕ) (old : List ℕ) : ℕ :=
  cor ((List.range 18).map fun j =>
    if 2 ≤ b ∧ 4 ≤ j ∧ e ≤ j ∧ b^j ≤ 4000000 then
      ((old.getD (j+1) 0) <<< b^j) % 2^4000001
    else 0)

private theorem addLast_sound (b e : ℕ) (old : List ℕ) {n : ℕ}
    (h : (addLast b e old).testBit n = true) :
    ∃ j : ℕ, 2 ≤ b ∧ 4 ≤ j ∧ e ≤ j ∧ j < 18 ∧ b^j ≤ n ∧
      (old.getD (j+1) 0).testBit (n-b^j) = true := by
  unfold addLast at h
  obtain ⟨v,hv,hbit⟩ := cor_sound _ h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have hj' := List.mem_range.mp hj
  split at hbit
  next hcond =>
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Bool.and_eq_true_iff, decide_eq_true_eq] at hbit
    exact ⟨j,hcond.1,hcond.2.1,hcond.2.2.1,hj',hbit.2.1,hbit.2.2⟩
  next _ => simp at hbit

private def coreCell (b : ℕ) (old : List ℕ) (e : ℕ) : ℕ :=
  old.getD e 0 ||| addLast b e old

private def coreRows : ℕ → List ℕ
  | 0 => List.replicate 19 3
  | b+1 => (List.range 19).map (coreCell (b+1) (coreRows b))

private theorem coreRows_get (b e : ℕ) (he : e < 19) :
    (coreRows (b+1)).getD e 0 = coreCell (b+1) (coreRows b) e := by
  simp [coreRows, List.getD_eq_getElem?_getD, List.getElem?_range he]

private def CorePack (b e n : ℕ) : Prop :=
  ∃ (u : Fin 2) (l : List (ℕ × ℕ)),
    (∀ p ∈ l, 2 ≤ p.1 ∧ p.1 ≤ b ∧ 4 ≤ p.2 ∧ e ≤ p.2) ∧
    l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
    u.val + (l.map (fun p => p.1 ^ p.2)).sum = n

private theorem coreRows_sound (b e n : ℕ) (he : e < 19)
    (hn : ((coreRows b).getD e 0).testBit n = true) : CorePack b e n := by
  induction b generalizing e n with
  | zero =>
    simp only [coreRows, List.getD_replicate 3 he] at hn
    change (2^2-1 : ℕ).testBit n = true at hn
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hn
    exact ⟨⟨n,hn⟩,[],by simp,by simp,by simp⟩
  | succ b ih =>
    rw [coreRows_get b e he] at hn
    simp only [coreCell, Nat.testBit_or, Bool.or_eq_true_iff] at hn
    rcases hn with hn | hn
    · obtain ⟨u,l,hl,hp,hs⟩ := ih e n he hn
      refine ⟨u,l,?_,hp,hs⟩
      intro p hp'
      have h := hl p hp'
      exact ⟨h.1,by omega,h.2.2⟩
    · obtain ⟨j,hb,hj,hej,hjt,hjn,ht⟩ := addLast_sound (b+1) e (coreRows b) hn
      obtain ⟨u,l,hl,hp,hs⟩ := ih (j+1) (n-(b+1)^j) (by omega) ht
      refine ⟨u,l++[(b+1,j)],?_,List.pairwise_append.mpr ⟨hp,by simp,?_⟩,?_⟩
      · intro p hp'
        rcases List.mem_append.mp hp' with hp' | hp'
        · have h := hl p hp'
          exact ⟨h.1,by omega,h.2.2.1,by omega⟩
        · have ee : p = (b+1,j) := by simpa using hp'
          subst p
          exact ⟨hb,le_rfl,hj,hej⟩
      · intro p hp' q hq'
        have ee : q = (b+1,j) := by simpa using hq'
        subst q
        have h := hl p hp'
        exact ⟨by omega,by omega⟩
      · simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,
          List.sum_cons,List.sum_nil,add_zero]
        omega

private def coreMask (b : ℕ) : ℕ := (coreRows (min b 44)).getD 4 0

private theorem coreMask_sound (b : ℕ) {n : ℕ}
    (h : (coreMask b).testBit n = true) :
    ∃ (u : Fin 2) (l : List (ℕ × ℕ)),
      (∀ p ∈ l, 2 ≤ p.1 ∧ p.1 ≤ b ∧ 4 ≤ p.2) ∧
      l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
      u.val + (l.map (fun p => p.1 ^ p.2)).sum = n := by
  obtain ⟨u,l,hl,hp,hs⟩ := coreRows_sound (min b 44) 4 n (by decide) h
  refine ⟨u,l,?_,hp,hs⟩
  intro p hp'
  have hh := hl p hp'
  exact ⟨hh.1,hh.2.1.trans (min_le_left _ _),hh.2.2.1⟩

private def h2Rebase (m a w c : ℕ) : ℕ :=
  if c ≤ a then (m >>> (a-c)) % 2^w
  else ((m % 2^(w-(c-a))) <<< (c-a))

private theorem h2Rebase_sound {m a w c i : ℕ}
    (h : (h2Rebase m a w c).testBit i = true) :
    ∃ n, m.testBit n = true ∧ n+c=a+i := by
  unfold h2Rebase at h
  split at h
  next hc =>
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Bool.and_eq_true_iff, decide_eq_true_eq] at h
    exact ⟨a-c+i,h.2,by omega⟩
  next hc =>
    simp only [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Bool.and_eq_true_iff, decide_eq_true_eq] at h
    exact ⟨i-(c-a),h.2.2,by omega⟩

private def h2CubeMask (a w j : ℕ) : ℕ :=
  let c := (j+2)^3
  if a+w ≤ c ∨ c+4000000 < a then 0
  else h2Rebase (coreMask (min (j+1) 44)) a w c

private def h2CoverMask (a w : ℕ) : ℕ :=
  h2Rebase (coreMask 44) a w 0 |||
    cor ((List.range 270).map (h2CubeMask a w))

private def h2Good (t : ℕ) : Prop :=
  ∃ (u : Fin 2) (l : List (ℕ × ℕ)),
    (∀ p ∈ l, 2 ≤ p.1 ∧ 3 ≤ p.2) ∧
    l.Pairwise (fun p s => p.1 < s.1 ∧ s.2 < p.2) ∧
    u.val + (l.map (fun p => p.1 ^ p.2)).sum = t

private theorem h2Cover_sound {a w i : ℕ}
    (h : (h2CoverMask a w).testBit i = true) : h2Good (a+i) := by
  simp only [h2CoverMask, Nat.testBit_or, Bool.or_eq_true_iff] at h
  rcases h with h | h
  · obtain ⟨n, hn, hval⟩ := h2Rebase_sound h
    obtain ⟨u, l, hl, hp, hs⟩ := coreMask_sound 44 hn
    refine ⟨u, l, ?_, hp, ?_⟩
    · intro p hp'
      obtain ⟨h1, _, h3⟩ := hl p hp'
      exact ⟨h1, by omega⟩
    · omega
  · obtain ⟨m, hm, hbit⟩ := cor_sound _ h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    change (if a+w ≤ (j+2)^3 ∨ (j+2)^3+4000000 < a then 0 else
      h2Rebase (coreMask (min (j+1) 44)) a w ((j+2)^3)).testBit i = true at hbit
    split at hbit
    next _ => simp at hbit
    next _ =>
      obtain ⟨n, hn, hval⟩ := h2Rebase_sound hbit
      obtain ⟨u, l, hl, hp, hs⟩ := coreMask_sound (min (j+1) 44) hn
      refine ⟨u, l++[(j+2,3)], ?_, ?_, ?_⟩
      · intro p hp'
        rcases List.mem_append.mp hp' with hp' | hp'
        · obtain ⟨h1, _, h3⟩ := hl p hp'
          exact ⟨h1, by omega⟩
        · have hh : p = (j+2,3) := List.mem_singleton.mp hp'
          subst p
          exact ⟨by omega, le_rfl⟩
      · refine List.pairwise_append.mpr ⟨hp, by simp, ?_⟩
        intro p hp' s hs'
        have hh : s = (j+2,3) := List.mem_singleton.mp hs'
        subst s
        obtain ⟨_, hb, he⟩ := hl p hp'
        have hmin : min (j+1) 44 ≤ j+1 := min_le_left _ _
        exact ⟨by omega, by omega⟩
      · simp only [List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [← Nat.add_assoc, hs]
        exact hval

private theorem h2Chunk {a w t : ℕ}
    (h : h2CoverMask a w = 2^w-1) (ha : a ≤ t) (ht : t < a+w) : h2Good t := by
  have hi : t-a < w := by omega
  have hb : (h2CoverMask a w).testBit (t-a) = true := by
    simp [h, Nat.testBit_two_pow_sub_one, hi]
  have he : a+(t-a)=t := by omega
  simpa only [he] using h2Cover_sound hb

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem h2Chunk0 : h2CoverMask 234656 3765345 = 2^3765345-1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem h2Chunk1 : h2CoverMask 4000001 4000000 = 2^4000000-1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem h2Chunk2 : h2CoverMask 8000001 4000000 = 2^4000000-1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem h2Chunk3 : h2CoverMask 12000001 4000000 = 2^4000000-1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem h2Chunk4 : h2CoverMask 16000001 4000000 = 2^4000000-1 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a393024_R1_H3_R1.H2 := by
  intro t hA hB
  change h2Good t
  by_cases h0 : t ≤ 4000000
  · exact h2Chunk h2Chunk0 hA (by omega)
  by_cases h1 : t ≤ 8000000
  · exact h2Chunk h2Chunk1 (by omega) (by omega)
  by_cases h2 : t ≤ 12000000
  · exact h2Chunk h2Chunk2 (by omega) (by omega)
  by_cases h3 : t ≤ 16000000
  · exact h2Chunk h2Chunk3 (by omega) (by omega)
  exact h2Chunk h2Chunk4 (by omega) (by omega)
