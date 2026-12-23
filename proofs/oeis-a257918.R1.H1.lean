import OMAReductions.R_oeis_a257918_R1
import Mathlib

/-!
The negative-coverage argument is adapted from @Brean0's theorem
`Kimberling.all_negative` in the merged reduction oeis-a257882.R1
(https://github.com/lefttosolve2/open-math-agents/pull/143458).
The bridge below proves the greedy optimality and history invariants for the
oldest-first lists and offset used by A257918.
-/
-- Credit: @lastguru-net

namespace OMA.A257918Negative

open OMA.S_oeis_a257918
open OMA.R_oeis_a257918_R1 (exists_pos_notMem d_add_two d_one injOn_d)

private theorem next_cases (A D : List ℤ) :
    let a := A.getLastD 0
    let h := nextH A D
    (1 - a ≤ h ∧ h < 0 ∧ h ∉ D ∧ a + h ∉ A ∧
      ∀ t, 1 - a ≤ t → t < 0 → t ∉ D → a + t ∉ A → t ≤ h) ∨
    (0 < h ∧ h ∉ D ∧ a + h ∉ A ∧
      (∀ t, 1 - a ≤ t → t < 0 → t ∉ D → a + t ∉ A → False) ∧
      ∀ t, 0 < t → t ∉ D → a + t ∉ A → h ≤ t) := by
  classical
  let a := A.getLastD 0
  let B : Set ℕ := {m | 1 ≤ m ∧ (m : ℤ) ≤ a - 1 ∧ -(m : ℤ) ∉ D ∧ a - m ∉ A}
  let F : Set ℕ := {m | 1 ≤ m ∧ (m : ℤ) ∉ D ∧ a + m ∉ A}
  have toB (t : ℤ) (hlo : 1 - a ≤ t) (hneg : t < 0) (hd : t ∉ D)
      (ha : a + t ∉ A) : (-t).toNat ∈ B := by
    have hc : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    change 1 ≤ (-t).toNat ∧ ((-t).toNat : ℤ) ≤ a - 1 ∧
      -((-t).toNat : ℤ) ∉ D ∧ a - ((-t).toNat : ℤ) ∉ A
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simpa only [hc, neg_neg] using hd
    · simpa only [hc, sub_neg_eq_add] using ha
  change (1 - a ≤ nextH A D ∧ _ ∧ _ ∧ _ ∧ _) ∨ _
  have hn : nextH A D =
      if B.Nonempty then -(↑(sInf B) : ℤ) else (↑(sInf F) : ℤ) := rfl
  by_cases hb : B.Nonempty
  · rw [hn, if_pos hb]
    have hm := Nat.sInf_mem hb
    change 1 ≤ sInf B ∧ (↑(sInf B : ℕ) : ℤ) ≤ a - 1 ∧
      -(↑(sInf B : ℕ) : ℤ) ∉ D ∧ a - (↑(sInf B : ℕ) : ℤ) ∉ A at hm
    refine Or.inl ⟨by omega, by omega, hm.2.2.1, ?_, ?_⟩
    · simpa only [sub_eq_add_neg] using hm.2.2.2
    · intro t ht1 ht2 ht3 ht4
      have h := Nat.sInf_le (toB t ht1 ht2 ht3 ht4)
      have ht : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      omega
  · rw [hn, if_neg hb]
    have hf : F.Nonempty := exists_pos_notMem A D
    have hm := Nat.sInf_mem hf
    change 1 ≤ sInf F ∧ (↑(sInf F : ℕ) : ℤ) ∉ D ∧ a + (↑(sInf F : ℕ) : ℤ) ∉ A at hm
    refine Or.inr ⟨by omega, hm.2.1, hm.2.2, ?_, ?_⟩
    · intro t ht1 ht2 ht3 ht4
      exact hb ⟨_, toB t ht1 ht2 ht3 ht4⟩
    · intro t ht htd hta
      have hc : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
      have htF : t.toNat ∈ F := by
        change 1 ≤ t.toNat ∧ (t.toNat : ℤ) ∉ D ∧ a + (t.toNat : ℤ) ∉ A
        exact ⟨by omega, hc ▸ htd, hc ▸ hta⟩
      have h := Nat.sInf_le htF
      omega

private noncomputable def X (n : ℕ) : ℤ := (terms n).1.getLastD 0
private noncomputable def Y (n : ℕ) : ℤ := d (n + 1)

private theorem Y_move (n : ℕ) : Y (n + 1) = nextH (terms n).1 (terms n).2 :=
  d_add_two n

private theorem X_move (n : ℕ) : X (n + 1) = X n + Y (n + 1) := by
  rw [Y_move]
  change ((terms n).1 ++ [X n + nextH (terms n).1 (terms n).2]).getLastD 0 = _
  simp

private theorem pos_mem (z : ℤ) (n : ℕ) :
    z ∈ (terms n).1 ↔ ∃ i ≤ n, X i = z := by
  induction n with
  | zero => simp [terms, X, eq_comm]
  | succ n ih =>
    change z ∈ (terms n).1 ++ [X n + nextH (terms n).1 (terms n).2] ↔ _
    rw [← Y_move, ← X_move, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, by omega, he⟩
      · exact ⟨_, le_rfl, he.symm⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inr he.symm
      · exact Or.inl ⟨i, by omega, he⟩

private theorem diff_mem (z : ℤ) (n : ℕ) :
    z ∈ (terms n).2 ↔ ∃ i ≤ n, Y i = z := by
  induction n with
  | zero => simp [terms, Y, d_one, eq_comm]
  | succ n ih =>
    change z ∈ (terms n).2 ++ [nextH (terms n).1 (terms n).2] ↔ _
    rw [← Y_move, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, by omega, he⟩
      · exact ⟨_, le_rfl, he.symm⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inr he.symm
      · exact Or.inl ⟨i, by omega, he⟩

private theorem choices (n : ℕ) :
    (1 - X n ≤ Y (n + 1) ∧ Y (n + 1) < 0 ∧
      (¬∃ i ≤ n, Y i = Y (n + 1)) ∧ (¬∃ i ≤ n, X i = X n + Y (n + 1)) ∧
      ∀ t, 1 - X n ≤ t → t < 0 → (¬∃ i ≤ n, Y i = t) →
        (¬∃ i ≤ n, X i = X n + t) → t ≤ Y (n + 1)) ∨
    (0 < Y (n + 1) ∧ (¬∃ i ≤ n, Y i = Y (n + 1)) ∧
      (¬∃ i ≤ n, X i = X n + Y (n + 1)) ∧
      (∀ t, 1 - X n ≤ t → t < 0 → (¬∃ i ≤ n, Y i = t) →
        (¬∃ i ≤ n, X i = X n + t) → False) ∧
      ∀ t, 0 < t → (¬∃ i ≤ n, Y i = t) → (¬∃ i ≤ n, X i = X n + t) →
        Y (n + 1) ≤ t) := by
  have h := next_cases (terms n).1 (terms n).2
  dsimp only at h
  change (1 - X n ≤ nextH (terms n).1 (terms n).2 ∧ _ ∧ _ ∧ _ ∧ _) ∨ _ at h
  simpa only [X, Y_move, diff_mem, pos_mem] using h

private theorem injX : Function.Injective X := by
  have fresh (n : ℕ) : ¬∃ i ≤ n, X i = X (n + 1) := by
    rw [X_move]
    rcases choices n with ⟨_, _, _, hx, _⟩ | ⟨_, _, hx, _⟩ <;> exact hx
  intro i j he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact fresh j ⟨i, by omega, he⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact fresh i ⟨j, by omega, he.symm⟩

private theorem injY : Function.Injective Y := by
  intro i j he
  have e : i + 1 = j + 1 := injOn_d (show 1 ≤ i + 1 by omega)
    (show 1 ≤ j + 1 by omega) he
  omega

private theorem nonneg (n : ℕ) : 0 ≤ X n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [X_move]
    rcases choices n with ⟨h,_,_,_,_⟩ | ⟨h,_,_,_,_⟩ <;> omega

private theorem nonzero (n : ℕ) : Y (n + 1) ≠ 0 := by
  rcases choices n with ⟨_,h,_,_,_⟩ | ⟨h,_,_,_,_⟩ <;> omega

/-- An injective integer sequence eventually leaves each bounded interval. -/
private theorem avoid_Icc (f : ℕ→ℤ) (hi:Function.Injective f) (l u : ℤ) :
    ∃ N : ℕ, ∀ n≥N, ¬(l≤f n ∧ f n≤u) := by
  have hfinite : (f ⁻¹' Set.Icc l u).Finite := Set.Finite.preimage hi.injOn (Set.finite_Icc ..)
  obtain ⟨b,hb⟩ := hfinite.bddAbove
  refine ⟨b+1,fun n hn hy => ?_⟩
  have := hb (show n∈f ⁻¹' Set.Icc l u from hy)
  omega

private theorem initial_bound (f : ℕ→ℤ) (b : ℕ) : ∃ K : ℤ, ∀ i≤b, f i≤K := by
  obtain ⟨K,hK⟩ := ((Set.finite_Iic b).image f).bddAbove
  exact ⟨K,fun i hi => hK ⟨i,hi,rfl⟩⟩

/-- The synchronized sequence of differences reaches every negative integer. -/
private theorem all_negative (h : ℤ) (hh : h < 0) : ∃ n : ℕ, Y n = h := by
  classical
  by_contra! missing
  let k := -h
  have hk : 0<k := by dsimp [k]; omega
  have move (n : ℕ) : X (n+1)=X n+Y (n+1) := X_move n
  obtain ⟨nx,ex⟩ := avoid_Icc X injX 0 k
  obtain ⟨ny,ey⟩ := avoid_Icc Y injY (-k) (-1)
  let N := max nx ny
  have predLate (n:ℕ) (hn : N≤n) : ∃ j<n, X j=X n-k := by
    have hx := ex n (by dsimp [N] at hn; omega)
    have hy := ey (n+1) (by dsimp [N] at hn; omega)
    have hx₀ : 0≤X n := nonneg n
    have hxk : 1-X n ≤ -k := by omega
    have never : ¬∃j≤n, Y j= -k := by
      rintro ⟨j,_,hj⟩
      exact missing j (by simpa [k] using hj)
    by_contra! bad
    have free : ¬∃j≤n, X j=X n+(-k) := by
      rintro ⟨j,hj,he⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|hlt
      · omega
      · exact bad j hlt (by omega)
    rcases choices n with ⟨_,neg,_,_,opt⟩|⟨_,_,_,back,_⟩
    · have force := opt (-k) hxk (by omega) never free
      change -k≤Y (n+1) at force
      change Y (n+1)<0 at neg
      omega
    · exact back (-k) hxk (by omega) never free
  obtain ⟨M,hM⟩ := initial_bound X N
  have pred (j:ℕ) (hj:M<X j) : ∃ i<j, X i=X j-k := by
    apply predLate
    by_contra! hbad
    exact (not_lt_of_ge (hM j hbad.le)) hj
  -- Within a residue class above M, each upward step of size k needs
  -- one more time index than its predecessor.
  have chain (n:ℕ) (hn:M<X n) (l:ℕ) :
      ∀ j : ℕ, X j=X n+(l:ℤ)*k → n+l≤j := by
    induction l with
    | zero =>
      intro j he
      have same := injX (show X j=X n by simpa using he)
      omega
    | succ l ih =>
      intro j he
      have same : X j=X n+(l:ℤ)*k+k := by push_cast at he; linarith
      have positive : 0≤(l:ℤ)*k := by positivity
      obtain ⟨i,hi,eq⟩ := pred j (by omega)
      have := ih i (by omega)
      omega
  obtain ⟨NX,large⟩ := avoid_Icc X injX 0 M
  have grows (n:ℕ) (hn:NX≤n) : M<X n := by
    have := large n hn
    have hn0 : 0≤X n := nonneg n
    omega
  obtain ⟨B,hB⟩ := initial_bound Y (NX+1)
  let l := B.natAbs+2
  let H : ℤ := (l:ℤ)*k
  have hl : 2≤l := by dsimp [l]; omega
  have hBl : B<(l:ℤ) := by dsimp [l]; omega
  have hlH : (l:ℤ)≤H := by
    change (l:ℤ)≤(l:ℤ)*k
    nlinarith [mul_nonneg (Int.natCast_nonneg l) (show 0≤k-1 by omega)]
  have Hpos : 0<H := by omega
  have noH (j:ℕ) : Y j≠H := by
    intro he
    by_cases hj : j≤NX+1
    · have := hB j hj
      omega
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      have e : X (i+1)=X i+(l:ℤ)*k := by rw [move,he]
      have := chain i (grows i (by omega)) l (i+1) e
      omega
  have smallForward (n:ℕ) (hn:NX≤n) (hp:0<Y (n+1)) : Y (n+1)≤H := by
    have hf : ¬∃i≤n, X i=X n+H := by
      rintro ⟨i,hi,he⟩
      have := chain n (grows n hn) l i he
      omega
    rcases choices n with ⟨_,neg,_,_,_⟩|⟨_,_,_,_,opt⟩
    · change Y (n+1)<0 at neg
      omega
    · apply opt H Hpos _ hf
      rintro ⟨i,_,hi⟩
      exact noH i hi
  obtain ⟨ny',ey'⟩ := avoid_Icc Y injY 1 H
  let t := max NX ny'
  have neg (n:ℕ) (hn:t≤n) : Y (n+1)<0 := by
    have hNZ : Y (n+1)≠0 := nonzero n
    have exc := ey' (n+1) (by dsimp [t] at hn; omega)
    by_contra! hbad
    have := smallForward n (by dsimp [t] at hn; omega) (by omega)
    omega
  have descend (i:ℕ) : X (t+i)+(i:ℤ)≤X t := by
    induction i with
    | zero => simp
    | succ i ih =>
      have stepNeg := neg (t+i) (by omega)
      have stepMove := move (t+i)
      rw [show t+(i+1)=t+i+1 by omega,Int.natCast_succ]
      omega
  let m := (X t).natAbs+1
  have bound := descend m
  have positive : 0≤X (t+m) := nonneg _
  have beyond : X t < (m:ℤ) := by dsimp [m]; omega
  omega


end OMA.A257918Negative

theorem OMA.solution : OMA.R_oeis_a257918_R1.H1 := by
  intro z hz
  obtain ⟨n, hn⟩ := OMA.A257918Negative.all_negative z hz
  exact ⟨n + 1, Nat.succ_pos _, hn⟩
