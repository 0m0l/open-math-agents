import OMAReductions.R_oeis_a177356_R1_H1_R1

-- Credit: @Dash-bee (TIQEN Open Math). Apache-2.0
-- At modulus 2t+1 the next transition identifies seeds modulo t+1.
-- Advance 129 raw steps to compare normalized images after 64 double steps.
namespace OMA.R_oeis_a177356_R1_H1_R1_H2_R2
open OMA.S_oeis_a177356

def H1 : Prop := ∀ t r : Nat, 27 < t → 0 < r → r ≤ t →
    ((t % 4 = 0 ∧ r % 4 = 1) ∨ (t % 4 = 2 ∧ r % 4 = 2)) →
    (∀ s, s < t → rumorSeq 2 (2*t+1) r 129 ≠
      rumorSeq 2 (2*t+1) (4*s % (2*t+1) % (t+1)) 129) →
    (∀ y, y < r → (t % 4 ≤ 1 → y ≠ t-2) →
      rumorSeq 2 (2*t+1) r 129 ≠ rumorSeq 2 (2*t+1) y 129) →
    ∃ m, rumorSeq 2 (2*t+1) r m = 0

def H2 : Prop := ∀ t r : Nat, 27 < t → 0 < r → r ≤ t →
    (t % 4 = 3 ∧ 2 ≤ r % 4) →
    (∀ s, s < t → rumorSeq 2 (2*t+1) r 129 ≠
      rumorSeq 2 (2*t+1) (4*s % (2*t+1) % (t+1)) 129) →
    (∀ y, y < r → (t % 4 ≤ 1 → y ≠ t-2) →
      rumorSeq 2 (2*t+1) r 129 ≠ rumorSeq 2 (2*t+1) y 129) →
    ∃ m, rumorSeq 2 (2*t+1) r m = 0

set_option maxHeartbeats 2000000 in
theorem classify (t r : Nat) (hr : 0 < r) (le : r ≤ t)
    (hp : ∀ s, s < t → 4*s % (2*t+1) % (t+1) ≠ r) :
    (2 < t ∧ t % 4 ≤ 1 ∧ r = t-2) ∨
    ((t % 4 = 0 ∧ r % 4 = 1) ∨ (t % 4 = 2 ∧ r % 4 = 2) ∨
     (t % 4 = 3 ∧ 2 ≤ r % 4) ∨ (t = 1 ∧ r = 1)) := by
  have skip (y : Nat) (hy : y < 2*t+1) (e : y % (t+1) = r) (k : Nat) :
      4*k ≠ y ∧ (4*k ≠ y+2*t+1 ∨ t ≤ k) := by
    constructor
    · intro h
      apply hp k (by omega)
      rw [h, Nat.mod_eq_of_lt hy, e]
    · by_cases h : 4*k = y+2*t+1
      · right
        apply Nat.le_of_not_gt; intro bad
        apply hp k bad
        rw [h, Nat.add_assoc y, Nat.add_mod_right, Nat.mod_eq_of_lt hy, e]
      · exact Or.inl h
  have a := skip r (by omega) (Nat.mod_eq_of_lt (by omega))
  have a0 := (a (r/4)).1
  have a1 := (a (r/4+2*(t/4)+1)).2
  have a2 := (a (r/4+2*(t/4)+2)).2
  by_cases h : r < t
  · have b := skip (r+(t+1)) (by omega) (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show r < t+1 by omega)])
    have b1 := (b (r/4+t/4+1)).1
    have ht : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
    have hz : r%4 = 0 ∨ r%4 = 1 ∨ r%4 = 2 ∨ r%4 = 3 := by omega
    clear a1 a2
    rcases ht with ht|ht|ht|ht <;> rcases hz with hz|hz|hz|hz
    · omega
    · omega
    · have q := (b (r/4+3*(t/4)+1)).2; omega
    · omega
    · omega
    · have q := (a (r/4+2*(t/4)+1)).2; omega
    · omega
    · have q := (b (r/4+3*(t/4)+2)).2; omega
    · omega
    · omega
    · omega
    · have q := (a (r/4+2*(t/4)+2)).2; omega
    · omega
    · have q := (a (r/4+2*(t/4)+2)).2; omega
    · omega
    · omega
  · omega

theorem shiftOne (n x k : Nat) :
    rumorSeq 2 n x (k+1) = rumorSeq 2 (n+1) (2*x % (n+1)) k := by
  induction k with
  | zero => simp [rumorSeq, Nat.add_comm]
  | succ k ih =>
    rw [rumorSeq, ih, rumorSeq, show k+1+1+n = k+1+(n+1) by omega]

theorem normalize (t x : Nat) :
    (∃ k, rumorSeq 2 (2*t+1) x k = 0) ↔
    (∃ k, rumorSeq 2 (2*t+1) (x % (t+1)) k = 0) := by
  have eq : 2*x % (2*t+1+1) = 2*(x % (t+1)) % (2*t+1+1) := by
    rw [show 2*t+1+1 = 2*(t+1) by omega, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  constructor
  · rintro ⟨_|k,h⟩
    · change x = 0 at h
      exact ⟨0, by simp [rumorSeq,h]⟩
    · exact ⟨k+1, by rw [shiftOne, ← eq, ← shiftOne]; exact h⟩
  · rintro ⟨_|k,h⟩
    · change x % (t+1) = 0 at h
      exact ⟨1, by rw [shiftOne, eq, h]; simp [rumorSeq]⟩
    · exact ⟨k+1, by rw [shiftOne, eq, ← shiftOne]; exact h⟩

open OMA.S_oeis_a177356

theorem block55 (x k n z : Nat) (h : rumorSeq 2 n x k = z) (d : Nat) :
    rumorSeq 2 n x (k+d) = rumorSeq 2 (n+k) z d := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [← Nat.add_assoc, rumorSeq, ih, rumorSeq, show k+d+1+n = d+1+(n+k) by omega]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem long55 : rumorSeq 2 55 26 12175 = 0 := by
  have h0 : rumorSeq 2 55 26 0 = 26 := rfl
  have h1000 : rumorSeq 2 55 26 1000 = 448 := (block55 _ _ _ _ h0 1000).trans (by decide +kernel)
  have h2000 : rumorSeq 2 55 26 2000 = 1136 := (block55 _ _ _ _ h1000 1000).trans (by decide +kernel)
  have h3000 : rumorSeq 2 55 26 3000 = 2609 := (block55 _ _ _ _ h2000 1000).trans (by decide +kernel)
  have h4000 : rumorSeq 2 55 26 4000 = 2009 := (block55 _ _ _ _ h3000 1000).trans (by decide +kernel)
  have h5000 : rumorSeq 2 55 26 5000 = 3021 := (block55 _ _ _ _ h4000 1000).trans (by decide +kernel)
  have h6000 : rumorSeq 2 55 26 6000 = 1136 := (block55 _ _ _ _ h5000 1000).trans (by decide +kernel)
  have h7000 : rumorSeq 2 55 26 7000 = 6636 := (block55 _ _ _ _ h6000 1000).trans (by decide +kernel)
  have h8000 : rumorSeq 2 55 26 8000 = 2096 := (block55 _ _ _ _ h7000 1000).trans (by decide +kernel)
  have h9000 : rumorSeq 2 55 26 9000 = 2496 := (block55 _ _ _ _ h8000 1000).trans (by decide +kernel)
  have h10000 : rumorSeq 2 55 26 10000 = 2560 := (block55 _ _ _ _ h9000 1000).trans (by decide +kernel)
  have h11000 : rumorSeq 2 55 26 11000 = 10332 := (block55 _ _ _ _ h10000 1000).trans (by decide +kernel)
  have h12000 : rumorSeq 2 55 26 12000 = 7248 := (block55 _ _ _ _ h11000 1000).trans (by decide +kernel)
  have h12175 : rumorSeq 2 55 26 12175 = 0 := (block55 _ _ _ _ h12000 175).trans (by decide +kernel)
  exact h12175

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem boundary55 : ∀ r : Nat, 0 < r → r ≤ 27 → ∃ m : Nat, rumorSeq 2 55 r m = 0 := by
  have h : ∀ x : Fin 28, x.val ≠ 26 → rumorSeq 2 55 x.val 337 = 0 := by decide +kernel
  intro r _ hr
  by_cases e : r = 26
  · exact ⟨12175, by rw [e]; exact long55⟩
  · exact ⟨337, h ⟨r,by omega⟩ e⟩

theorem advance (t x : Nat) (hx : x ≤ t) :
    (∃ k, rumorSeq 2 (2*t+1) x k = 0) ↔
    (∃ k, rumorSeq 2 (2*(t+1)+1) (4*x % (2*(t+1)+1) % (t+1+1)) k = 0) := by
  rw [← normalize (t+1) (4*x % (2*(t+1)+1))]
  have move (k : Nat) : rumorSeq 2 (2*t+1) x (k+1+1) =
      rumorSeq 2 (2*(t+1)+1) (4*x % (2*(t+1)+1)) k := by
    rw [shiftOne, Nat.mod_eq_of_lt (show 2*x < 2*t+1+1 by omega), shiftOne,
      show 2*t+1+1+1 = 2*(t+1)+1 by omega, show 2*(2*x) = 4*x by omega]
  constructor
  · rintro ⟨_|(_|k),h⟩
    · change x = 0 at h
      exact ⟨0, by simp [h, rumorSeq]⟩
    · rw [shiftOne, Nat.mod_eq_of_lt (show 2*x < 2*t+1+1 by omega)] at h
      change 2*x = 0 at h
      exact ⟨0, by simp [show x = 0 by omega, rumorSeq]⟩
    · exact ⟨k, (move k).symm.trans h⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1+1,(move k).trans h⟩

theorem forward (t x : Nat) (hx : x ≤ t) (ha : 3*t+5 ≤ 4*x) :
    4*x % (2*(t+1)+1) % (t+1+1) = 4*x-(3*t+5) := by
  have e : 4*x = 4*x-(3*t+5)+(t+1+1)+(2*(t+1)+1) := by omega
  rw [congrArg (fun y => y % (2*(t+1)+1) % (t+1+1)) e]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (show 4*x-(3*t+5)+(t+1+1) < 2*(t+1)+1 by omega),
    Nat.add_mod_right, Nat.mod_eq_of_lt (show 4*x-(3*t+5) < t+1+1 by omega)]

theorem smallStep (t x : Nat) (hx : 4*x ≤ t) :
    4*x % (2*(t+1)+1) % (t+1+1) = 4*x := by
  rw [Nat.mod_eq_of_lt (show 4*x < 2*(t+1)+1 by omega), Nat.mod_eq_of_lt (by omega)]

theorem collision (n x y k : Nat) (same : rumorSeq 2 n x k = rumorSeq 2 n y k)
    (hits : ∃ m, rumorSeq 2 n y m = 0) : ∃ m, rumorSeq 2 n x m = 0 := by
  have eq (j : Nat) : rumorSeq 2 n x (k+j) = rumorSeq 2 n y (k+j) := by
    induction j with
    | zero => exact same
    | succ j ih => rw [← Nat.add_assoc, rumorSeq, rumorSeq, ih]
  obtain ⟨m,h⟩ := hits
  have zero (j : Nat) : rumorSeq 2 n y (m+j) = 0 := by
    induction j with
    | zero => exact h
    | succ j ih => rw [← Nat.add_assoc, rumorSeq, ih, Nat.mul_zero, Nat.zero_mod]
  exact ⟨k+m, by rw [eq, Nat.add_comm, zero]⟩

theorem edgeSmall (t : Nat) (lo : 27 < t) (hi : t < 60) (ht : t%4 = 0)
    (other : ∀ x, x ≤ t → x ≠ t-2 → ∃ m, rumorSeq 2 (2*t+1) x m = 0) :
    ∃ m, rumorSeq 2 (2*t+1) (t-2) m = 0 := by
  have h : t=28 ∨ t=32 ∨ t=36 ∨ t=40 ∨ t=44 ∨ t=48 ∨ t=52 ∨ t=56 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact collision _ _ 18 7 (by decide) (other 18 (by decide) (by decide))
  · exact collision _ _ 1 7 (by decide) (other 1 (by decide) (by decide))
  · exact collision _ _ 31 7 (by decide) (other 31 (by decide) (by decide))
  · exact collision _ _ 12 17 (by decide) (other 12 (by decide) (by decide))
  · exact collision _ _ 20 7 (by decide) (other 20 (by decide) (by decide))
  · exact collision _ _ 27 21 (by decide) (other 27 (by decide) (by decide))
  · exact collision _ _ 19 7 (by decide) (other 19 (by decide) (by decide))
  · exact collision _ _ 17 7 (by decide) (other 17 (by decide) (by decide))

theorem edgeMerge (t : Nat) (lo : 27 < t) (ht : t%4 ≤ 1)
    (other : ∀ x, x ≤ t → x ≠ t-2 → ∃ m, rumorSeq 2 (2*t+1) x m = 0) :
    ∃ m, rumorSeq 2 (2*t+1) (t-2) m = 0 := by
  by_cases one : t%4 = 1
  · have alt := other ((t-13)/4) (by omega) (by omega)
    rw [advance t _ (by omega), smallStep t _ (by omega)] at alt
    rw [advance t _ (by omega), forward t _ (by omega) (by omega),
      show 4*(t-2)-(3*t+5) = 4*((t-13)/4) by omega]
    exact alt
  by_cases hi : t < 60
  · exact edgeSmall t lo hi (by omega) other
  let a := (t-60)/4
  have eq : 4*a = t-60 := by unfold a; omega
  have first := forward t (t-2) (by omega) (by omega)
  have prev : ∃ s, s < t+1 ∧ 4*s % (2*(t+1)+1) % (t+1+1) = a := by
    by_cases z : a = 0
    · exact ⟨0, by omega, by simp [z]⟩
    apply Classical.byContradiction
    intro missing
    have bad := classify (t+1) a (by omega) (by omega)
      (fun s hs h => missing ⟨s, hs, h⟩)
    omega
  obtain ⟨s,hs,e⟩ := prev
  have ne : s ≠ t-2 := by
    intro h
    rw [h,first] at e
    omega
  have alt := other s (by omega) ne
  rw [advance t s (by omega), e, advance (t+1) a (by omega), smallStep _ _ (by omega), eq] at alt
  rw [advance t _ (by omega), first, advance (t+1) _ (by omega),
    forward (t+1) _ (by omega) (by omega),
    show 4*(4*(t-2)-(3*t+5))-(3*(t+1)+5) = t-60 by omega]
  exact alt

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R1.H2 := by
  intro evenLayer oddLayer
  have allOdd (t x : Nat) (large : 27 ≤ t) : ∃ m, rumorSeq 2 (2*t+1) x m = 0 := by
    induction t generalizing x with
    | zero => omega
    | succ t ih =>
      apply (normalize (t+1) x).mpr
      let u := t+1
      by_cases start : u = 27
      · change ∃ m, rumorSeq 2 (2*u+1) (x % (u+1)) m = 0
        rw [start]
        by_cases h : x % 28 = 0
        · exact ⟨0,h⟩
        · exact boundary55 _ (by omega) (by omega)
      have lo : 27 < u := by omega
      have other (r : Nat) (le : r ≤ u) (ne : u % 4 ≤ 1 → r ≠ u-2) :
          ∃ m, rumorSeq 2 (2*u+1) r m = 0 := by
        induction r using Nat.strongRecOn with
        | ind r smaller =>
          by_cases z : r = 0
          · exact ⟨0,z⟩
          by_cases p : ∃ s, s < u ∧ rumorSeq 2 (2*u+1) r 129 =
              rumorSeq 2 (2*u+1) (4*s % (2*u+1) % (u+1)) 129
          · obtain ⟨s,hs,e⟩ := p
            exact collision _ _ _ _ e ((advance t s (by omega)).mp (ih s (by omega)))
          have old : ∀ s, s < u → rumorSeq 2 (2*u+1) r 129 ≠
              rumorSeq 2 (2*u+1) (4*s % (2*u+1) % (u+1)) 129 :=
            fun s hs e => p ⟨s,hs,e⟩
          by_cases q : ∃ y, y < r ∧ (u%4 ≤ 1 → y ≠ u-2) ∧
              rumorSeq 2 (2*u+1) r 129 = rumorSeq 2 (2*u+1) y 129
          · obtain ⟨y,hy,ny,e⟩ := q
            exact collision _ _ _ _ e (smaller y hy (by omega) ny)
          have same : ∀ y, y < r → (u%4 ≤ 1 → y ≠ u-2) →
              rumorSeq 2 (2*u+1) r 129 ≠ rumorSeq 2 (2*u+1) y 129 :=
            fun y hy ny e => q ⟨y,hy,ny,e⟩
          have none : ∀ s, s < u → 4*s % (2*u+1) % (u+1) ≠ r := by
            intro s hs eq
            exact old s hs (by rw [eq])
          rcases classify u r (by omega) le none with h|h|h|h|h
          · exact False.elim (ne h.2.1 h.2.2)
          · exact evenLayer u r lo (by omega) le (.inl h) old same
          · exact evenLayer u r lo (by omega) le (.inr h) old same
          · exact oddLayer u r lo (by omega) le h old same
          · omega
      let r := x % (u+1)
      have hr : r ≤ u := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
      by_cases he : u % 4 ≤ 1 ∧ r = u-2
      · change ∃ m, rumorSeq 2 (2*u+1) r m = 0
        rw [he.2]
        exact edgeMerge u lo he.1 (fun y hy ny => other y hy (fun _ => ny))
      · exact other r hr (fun h e => he ⟨h,e⟩)
  intro n x hn _ _
  by_cases h : n % 2 = 1
  · rw [show n = 2*(n/2)+1 by omega]
    exact allOdd _ _ (by omega)
  obtain ⟨k,hk⟩ := allOdd (n/2) (2*x % (n+1)) (by omega)
  exact ⟨k+1, by rw [show 2*(n/2)+1 = n+1 by omega] at hk; rw [shiftOne]; exact hk⟩
end OMA.R_oeis_a177356_R1_H1_R1_H2_R2
