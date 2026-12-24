import OMAStatements.S_oeis_a157616
import Mathlib

/-!
# Alternating paths from a corner, OEIS A157616

Original proof and construction by @DanielZagaynov.
Source: https://github.com/lefttosolve2/open-math-agents/blob/1a460bb365b3d181053bdbbae3242d07cc0095e5/proofs/oeis-a157616.lean
Shorter proof adapted by @William7743 with Codex.
-/

open OMA.S_oeis_a157616

def OMA.Good (n m : ℕ) : Prop :=
  ∃ p : ℕ → Cell, p 0 = (0, 0) ∧
    (∀ i, i < m → (p i).1 < n ∧ (p i).2 < n) ∧
    (∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j) ∧
    (∀ i, i + 1 < m →
      (i % 2 = 0 → VStep (p i) (p (i + 1))) ∧ (i % 2 = 1 → HStep (p i) (p (i + 1))))

theorem OMA.good_covers (n m : ℕ) (h : OMA.Good n m) :
    CoversFromCorner n m := by
  obtain ⟨p, h0, hb, hinj, hs⟩ := h
  refine ⟨p, h0, fun i hi => hb i hi,
    fun i hi j hj e => hinj i j hi hj (by rw [e]) (by rw [e]), fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact Or.inl ((hs i hi).1 h)
    · exact Or.inr ((hs i hi).2 h)
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact Or.inl ⟨(hs i (by omega)).1 h, (hs (i + 1) (by omega)).2 (by omega)⟩
    · exact Or.inr ⟨(hs i (by omega)).2 h, (hs (i + 1) (by omega)).1 (by omega)⟩

theorem OMA.good_band (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ 2 * n) : OMA.Good n m := by
  refine ⟨fun i => (((i + 1) / 2) % 2, i / 2), by simp, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    omega
  · intro i j hi hj e1 e2
    dsimp only at e1 e2
    omega
  · intro i hi
    simp only [VStep, HStep, Step]
    constructor <;> intro hpar <;> omega

set_option maxHeartbeats 1600000 in
theorem OMA.good_step (k e m : ℕ) (_hk : 1 ≤ k) (he : e ≤ 1) (h : OMA.Good (2 * k + e) m) :
    OMA.Good (2 * k + 2 + e) (m + 8 * k + 2 + 2 * e) := by
  obtain ⟨q, q0, qb, qinj, qs⟩ := h
  simp only [VStep, HStep, Step] at qs
  -- Three disjoint regions: the first two rows, the far strip below
  -- those rows, and a rotated copy of the old board.
  let L := 8 * k + 2 + 2 * e
  let P : ℕ → Cell := fun i =>
    if i < 4 * k + 3 then (((i + 1) / 2) % 2, i / 2)
    else if i < L then
      (2 + (i - (4 * k + 3)) / 2, if (i / 2) % 2 = 0 then 2 * k + 2 * e else 2 * k + 1)
    else (2 * k + e + 1 - (q (i - L)).1, 2 * k + e - 1 - (q (i - L)).2)
  have frame (i : ℕ) (hi : i < L) :
      (i < 4 * k + 3 ∧ (P i).1 = ((i+1)/2)%2 ∧ (P i).2 = i/2) ∨
      (4 * k + 3 ≤ i ∧ (P i).1 = 2 + (i - (4*k+3))/2 ∧
        (((i/2)%2 = 0 ∧ (P i).2 = 2*k+2*e) ∨ ((i/2)%2 = 1 ∧ (P i).2 = 2*k+1))) := by
    by_cases h : i < 4*k+3
    · exact Or.inl ⟨h, by simp [P,h]⟩
    right
    refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (i/2) with r|r <;> simp [P,h,hi,r]
  have inner (i : ℕ) (lo : L ≤ i) (hi : i < m+L) :
      2 ≤ (P i).1 ∧ (P i).1 < 2*k+2+e ∧ (P i).2 < 2*k+e ∧
      (P i).1 + (q (i-L)).1 = 2*k+e+1 ∧ (P i).2 + (q (i-L)).2 = 2*k+e-1 := by
    have := qb (i-L) (by omega)
    dsimp only [P]
    rw [if_neg (by omega), if_neg (by omega)]
    dsimp only
    omega
  refine ⟨P, by simp [P], ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i < L
    · have := frame i h
      omega
    · have := inner i (by omega) (by omega)
      omega
  · intro i j hi hj x y
    by_cases a : i < L
    · have fi := frame i a
      by_cases b : j < L
      · have := frame j b
        omega
      · have := inner j (by omega) (by omega)
        omega
    have gi := inner i (by omega) (by omega)
    by_cases b : j < L
    · have := frame j b
      omega
    have gj := inner j (by omega) (by omega)
    have := qinj (i-L) (j-L) (by omega) (by omega) (by omega) (by omega)
    omega
  · intro i hi
    simp only [VStep, HStep, Step]
    by_cases h : i+1 < L
    · have a := frame i (by omega)
      have b := frame (i+1) h
      constructor <;> intro <;> omega
    have b := inner (i+1) (by omega) (by omega)
    by_cases h' : i < L
    · have a := frame i h'
      rw [show i+1-L = 0 by omega, q0] at b
      dsimp only at b
      constructor <;> intro <;> omega
    have a := inner i (by omega) (by omega)
    rw [show i+1-L = i-L+1 by omega] at b
    have s := qs (i-L) (by omega)
    constructor <;> intro <;> omega


/-- Peeling a two-wide frame works for both parities. -/
theorem OMA.construct (n : ℕ) (hn : 1 ≤ n) : OMA.Good n (wf n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · interval_cases n
      · exact ⟨fun _ => (0,0), rfl, fun _ _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩,
          fun i j hi hj _ _ => by change i < 1 at hi; change j < 1 at hj; omega,
          fun i hi => by change i+1 < 1 at hi; omega⟩
      · exact OMA.good_band 2 4 (by decide) (by decide)
      · exact OMA.good_band 3 6 (by decide) (by decide)
    obtain ⟨k,e,hk,he,rfl⟩ : ∃ k e, 1 ≤ k ∧ e ≤ 1 ∧ n = 2*k+2+e :=
      ⟨n/2-1, n%2, by omega⟩
    have length : wf (2*k+2+e) = wf (2*k+e) + 8*k + 2 + 2*e := by
      have sq : (2*k+2+e)^2 = (2*k+e)^2 + 8*k + 4*e + 4 := by ring
      have : 2*(2*k+e) ≤ (2*k+e)^2 := by nlinarith
      unfold wf
      split_ifs <;> omega
    rw [length]
    exact OMA.good_step k e _ hk he (ih (2*k+e) (by omega) (by omega))

/-- The horizontal edge across columns 2b and 2b+1 in row r. -/

def OMA.EH (p : ℕ → Cell) (m r b : ℕ) : Prop :=
  ∃ i, i + 1 < m ∧ (p i).1 = r ∧ (p (i + 1)).1 = r ∧
    (((p i).2 = 2 * b ∧ (p (i + 1)).2 = 2 * b + 1) ∨
      ((p i).2 = 2 * b + 1 ∧ (p (i + 1)).2 = 2 * b))

theorem OMA.EH_idx {p : ℕ → Cell} {m r b : ℕ} (h : OMA.EH p m r b) :
    ∃ j jj, j < m ∧ jj < m ∧ (p j).1 = r ∧ (p j).2 = 2 * b ∧ (p jj).1 = r ∧
      (p jj).2 = 2 * b + 1 ∧ (j + 1 = jj ∨ jj + 1 = j) := by
  obtain ⟨i, hi, r1, r2, ⟨c1, c2⟩ | ⟨c1, c2⟩⟩ := h
  · exact ⟨i, i + 1, by omega, hi, r1, c1, r2, c2, Or.inl rfl⟩
  · exact ⟨i + 1, i, hi, by omega, r2, c2, r1, c1, Or.inr rfl⟩

theorem OMA.types (m : ℕ) (p : ℕ → Cell) (hm : 3 ≤ m)
    (halt : ∀ i, i + 2 < m →
      (VStep (p i) (p (i + 1)) ∧ HStep (p (i + 1)) (p (i + 1 + 1))) ∨
      (HStep (p i) (p (i + 1)) ∧ VStep (p (i + 1)) (p (i + 1 + 1)))) :
    ∃ ε, ε ≤ 1 ∧ (∀ i, i + 1 < m → i % 2 = ε → HStep (p i) (p (i + 1))) ∧
      (∀ i, i + 1 < m → i % 2 ≠ ε → VStep (p i) (p (i + 1))) := by
  obtain ⟨ε,hε,base⟩ : ∃ ε : ℕ, ε ≤ 1 ∧
      (0 = ε → HStep (p 0) (p 1)) ∧ (0 ≠ ε → VStep (p 0) (p 1)) := by
    rcases halt 0 (by omega) with ⟨v,_⟩ | ⟨h,_⟩
    · exact ⟨1, le_rfl, fun e => by omega, fun _ => v⟩
    · exact ⟨0, by decide, fun _ => h, fun e => absurd rfl e⟩
  have key (i : ℕ) (hi : i+1 < m) :
      (i%2 = ε → HStep (p i) (p (i+1))) ∧ (i%2 ≠ ε → VStep (p i) (p (i+1))) := by
    induction i with
    | zero => exact base
    | succ i ih =>
      have h := ih (by omega)
      have s := halt i (by omega)
      simp only [VStep, HStep, Step] at h s ⊢
      constructor <;> intro <;> omega
  exact ⟨ε,hε,fun i hi => (key i hi).1,fun i hi => (key i hi).2⟩


/-- Two perpendicular pairs of fully matched rows and columns would force a four-cycle. -/
theorem OMA.missing_edges (k m : ℕ) (p : ℕ → Cell)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j) :
    (∀ a, a < k → ∃ r b, r / 2 = a ∧ b < k ∧ ¬ OMA.EH p m r b) ∨
    (∀ a, a < k → ∃ r b, r / 2 = a ∧ b < k ∧
      ¬ OMA.EH (fun i => ((p i).2, (p i).1)) m r b) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨a, ha, hA⟩ := h1
  obtain ⟨b, hb, hB⟩ := h2
  obtain ⟨jw, jx, hjw, hjx, w1, w2, x1, x2, e1⟩ := OMA.EH_idx (hA (2 * a) b (by omega) hb)
  obtain ⟨jz, jy, hjz, hjy, z1, z2, y1, y2, e2⟩ := OMA.EH_idx (hA (2 * a + 1) b (by omega) hb)
  obtain ⟨kw, kz, hkw, hkz, w3, w4, z3, z4, e3⟩ := OMA.EH_idx (hB (2 * b) a (by omega) ha)
  obtain ⟨kx, ky, hkx, hky, x3, x4, y3, y4, e4⟩ := OMA.EH_idx (hB (2 * b + 1) a (by omega) ha)
  dsimp only at w3 w4 z3 z4 x3 x4 y3 y4
  have q1 : jw = kw := hinj _ _ hjw hkw (by omega) (by omega)
  have q2 : jx = kx := hinj _ _ hjx hkx (by omega) (by omega)
  have q3 : jz = kz := hinj _ _ hjz hkz (by omega) (by omega)
  have q4 : jy = ky := hinj _ _ hjy hky (by omega) (by omega)
  have d1 : jw ≠ jy := by
    rintro rfl
    omega
  have d2 : jx ≠ jz := by
    rintro rfl
    omega
  omega

/-- Count horizontal moves by their even endpoint, reserving a gap per pair of rows. -/
theorem OMA.edge_bound (k m : ℕ) (p : ℕ → Cell) (ε : ℕ) (hε : ε ≤ 1)
    (hb : ∀ i, i < m → (p i).1 < 2 * k ∧ (p i).2 < 2 * k)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j)
    (hH : ∀ i, i + 1 < m → i % 2 = ε → HStep (p i) (p (i + 1)))
    (hV : ∀ i, i + 1 < m → i % 2 ≠ ε → VStep (p i) (p (i + 1)))
    (hR : ∀ a, a < k → ∃ r b, r / 2 = a ∧ b < k ∧ ¬ OMA.EH p m r b) :
    m + 2 * k ≤ 4 * (k * k) + 2 := by
  classical
  have hR2 : ∀ a, a < k → ∃ r b, r / 2 = a ∧ b < k ∧ ¬ OMA.EH p m r b ∧
      ∀ c, c < b → OMA.EH p m r c := by
    intro a ha
    obtain ⟨r, b, h1, h2, h3⟩ := hR a ha
    have hex : ∃ b, ¬ OMA.EH p m r b := ⟨b, h3⟩
    refine ⟨r, Nat.find hex, h1, lt_of_le_of_lt (Nat.find_le h3) h2, Nat.find_spec hex, ?_⟩
    intro c hc
    exact not_not.mp (Nat.find_min hex hc)
  choose! R B hRB using hR2
  simp only [HStep, VStep, Step] at hH hV
  let h := (m - ε) / 2
  obtain ⟨jt, hjt⟩ : ∃ jt : ℕ → ℕ, jt = fun t =>
      if (p (2 * t + ε)).2 % 2 = 0 then 2 * t + ε else 2 * t + ε + 1 := ⟨_, rfl⟩
  have hj : ∀ t, t < h → (jt t = 2 * t + ε ∨ jt t = 2 * t + ε + 1) ∧ (p (jt t)).2 % 2 = 0 := by
    intro t ht
    have hs := hH (2 * t + ε) (by omega) (by omega)
    subst hjt
    dsimp only
    by_cases hc : (p (2 * t + ε)).2 % 2 = 0
    · rw [if_pos hc]
      exact ⟨Or.inl rfl, hc⟩
    · rw [if_neg hc]
      exact ⟨Or.inr rfl, by omega⟩
  have K2 : ∀ a, a < k → ∀ t, t < h → ¬ ((p (jt t)).1 = R a ∧ (p (jt t)).2 = 2 * B a) := by
    rintro a ha t ht ⟨g1, g2⟩
    obtain ⟨_, hBa, hno, hmin⟩ := hRB a ha
    have hi : 2 * t + ε + 1 < m := by omega
    have hs := hH (2 * t + ε) hi (by omega)
    rcases (hj t ht).1 with e | e
    · rw [e] at g1 g2
      rcases hs.1 with s | s
      · exact hno ⟨2 * t + ε, hi, g1, by omega, Or.inl ⟨g2, by omega⟩⟩
      · obtain ⟨u, hu, r1, r2, c⟩ := hmin (B a - 1) (by omega)
        rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have eu := hinj (u + 1) (2 * t + ε + 1) hu hi (by omega) (by omega)
          have eu2 : u = 2 * t + ε := by omega
          subst eu2
          omega
        · have eu := hinj u (2 * t + ε + 1) (by omega) hi (by omega) (by omega)
          have hv := hV u hu (by omega)
          omega
    · rw [e] at g1 g2
      rcases hs.1 with s | s
      · obtain ⟨u, hu, r1, r2, c⟩ := hmin (B a - 1) (by omega)
        rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have eu := hinj (u + 1) (2 * t + ε) hu (by omega) (by omega) (by omega)
          have hv := hV u hu (by omega)
          omega
        · have eu := hinj u (2 * t + ε) (by omega) (by omega) (by omega) (by omega)
          subst eu
          omega
      · exact hno ⟨2 * t + ε, hi, by omega, g1, Or.inr ⟨by omega, g2⟩⟩
  have jlt : ∀ t, t < h → jt t < m := by
    intro t ht
    have := (hj t ht).1
    omega
  -- Each pair of rows contributes a missing slot. Count the edge
  -- representatives in the complement of those k slots.
  let gap := fun a => (R a, B a)
  let board := Finset.range (2*k) ×ˢ Finset.range k
  have gaps : (Finset.range k).image gap ⊆ board := by
    simp only [Finset.image_subset_iff, Finset.mem_range, board, Finset.mem_product, gap]
    intro a ha
    obtain ⟨hr,hb',_⟩ := hRB a ha
    omega
  have distinct : Set.InjOn gap (Finset.range k : Set ℕ) := by
    intro a ha b hb' e
    exact (hRB a (Finset.mem_range.mp ha)).1.symm.trans
      ((congrArg (fun x : ℕ × ℕ => x.1/2) e).trans (hRB b (Finset.mem_range.mp hb')).1)
  let slot := fun t => ((p (jt t)).1, (p (jt t)).2 / 2)
  have within : ∀ t ∈ Finset.range h, slot t ∈ board \ (Finset.range k).image gap := by
    intro t ht
    rw [Finset.mem_range] at ht
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · simp only [board, Finset.mem_product, slot, Finset.mem_range]
      have := hb _ (jlt t ht)
      omega
    · intro hit
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hit
      simp only [slot,gap,Prod.mk.injEq] at e
      have := (hj t ht).2
      exact K2 a (Finset.mem_range.mp ha) t ht ⟨e.1.symm, by omega⟩
  have unique : Set.InjOn slot (Finset.range h : Set ℕ) := by
    intro t ht u hu e
    simp only [Finset.mem_coe, Finset.mem_range] at ht hu
    simp only [slot,Prod.mk.injEq] at e
    have a := hj t ht
    have b := hj u hu
    have := hinj _ _ (jlt t ht) (jlt u hu) e.1 (by omega)
    omega
  have size := Finset.card_le_card_of_injOn slot within unique
  rw [Finset.card_range, Finset.card_sdiff_of_subset gaps, Finset.card_image_of_injOn distinct,
    Finset.card_range] at size
  simp only [board, Finset.card_product, Finset.card_range, mul_assoc] at size
  have := Nat.le_mul_self k
  omega


theorem OMA.even_ub (k m : ℕ) (p : ℕ → Cell)
    (hb : ∀ i, i < m → (p i).1 < 2 * k ∧ (p i).2 < 2 * k)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j)
    (halt : ∀ i, i + 2 < m →
      (VStep (p i) (p (i + 1)) ∧ HStep (p (i + 1)) (p (i + 1 + 1))) ∨
      (HStep (p i) (p (i + 1)) ∧ VStep (p (i + 1)) (p (i + 1 + 1)))) :
    m + 2 * k ≤ 4 * (k * k) + 2 := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · have := Nat.le_mul_self k
    omega
  · obtain ⟨ε, hε, hH, hV⟩ := OMA.types m p hm halt
    rcases OMA.missing_edges k m p hinj with hR | hR
    · exact OMA.edge_bound k m p ε hε hb hinj hH hV hR
    · refine OMA.edge_bound k m (fun i => ((p i).2, (p i).1)) (1 - ε) (by omega) ?_ ?_ ?_ ?_ hR
      · intro i hi
        exact ⟨(hb i hi).2, (hb i hi).1⟩
      · intro i j hi hj h1 h2
        exact hinj i j hi hj h2 h1
      · intro i hi he
        exact hV i hi (by omega)
      · intro i hi he
        exact hH i hi (by omega)

theorem OMA.odd_ub (k m : ℕ) (p : ℕ → Cell) (h0 : p 0 = (0, 0))
    (hb : ∀ i, i < m → (p i).1 < 2 * k + 1 ∧ (p i).2 < 2 * k + 1)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j)
    (halt : ∀ i, i + 2 < m →
      (VStep (p i) (p (i + 1)) ∧ HStep (p (i + 1)) (p (i + 1 + 1))) ∨
      (HStep (p i) (p (i + 1)) ∧ VStep (p (i + 1)) (p (i + 1 + 1)))) :
    m ≤ 4 * (k * k) + 2 := by
  by_contra hlt
  have hlt2 : 4 * (k * k) + 2 < m := by omega
  have par : ∀ s, 2 * s < m → (p (2 * s)).1 % 2 = s % 2 ∧ (p (2 * s)).2 % 2 = s % 2 := by
    intro s
    induction s with
    | zero => intro _; simp [h0]
    | succ s ih =>
      intro hs
      have ihh := ih (by omega)
      have a := halt (2 * s) (by omega)
      simp only [VStep, HStep, Step] at a
      have e : 2 * (s + 1) = 2 * s + 1 + 1 := by ring
      rw [e]
      omega
  -- The positions 4t+2 have both coordinates odd. Halving them
  -- embeds their indices in a k by k board.
  have odd (t : ℕ) (ht : t < k*k+1) :
      4*t+2 < m ∧ (p (4*t+2)).1 % 2 = 1 ∧ (p (4*t+2)).2 % 2 = 1 := by
    have := par (2*t+1) (by omega)
    rw [show 2*(2*t+1) = 4*t+2 by omega] at this
    omega
  let f := fun t => ((p (4*t+2)).1/2, (p (4*t+2)).2/2)
  have maps : ∀ t ∈ Finset.range (k*k+1), f t ∈ Finset.range k ×ˢ Finset.range k := by
    simp only [Finset.mem_range, Finset.mem_product, f]
    intro t ht
    have o := odd t ht
    have := hb _ o.1
    omega
  have inj : Set.InjOn f (Finset.range (k*k+1) : Set ℕ) := by
    intro t ht u hu eq
    simp only [f,Prod.mk.injEq] at eq
    have a := odd t (Finset.mem_range.mp ht)
    have b := odd u (Finset.mem_range.mp hu)
    have := hinj _ _ a.1 b.1 (by omega) (by omega)
    omega
  have h := Finset.card_le_card_of_injOn f maps inj
  simp only [Finset.card_range, Finset.card_product] at h
  omega


theorem OMA.one_ub (m : ℕ) (p : ℕ → Cell)
    (hb : ∀ i, i < m → (p i).1 < 1 ∧ (p i).2 < 1)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j) :
    m ≤ 1 := by
  by_contra h
  have h0 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have := hinj 0 1 (by omega) (by omega) (by omega) (by omega)
  omega

theorem OMA.wf_even (k : ℕ) (_hk : 1 ≤ k) :
    wf (2 * k) + 2 * k = 4 * (k * k) + 2 := by
  unfold wf
  rw [if_neg (by omega), if_pos (by omega)]
  have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
  have h2 : k ≤ k * k := Nat.le_mul_self k
  rw [h1]
  omega

theorem OMA.wf_odd (k : ℕ) (_hk : 1 ≤ k) :
    wf (2 * k + 1) = 4 * (k * k) + 2 := by
  unfold wf
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * k) + 4 * k + 1 := by ring
  have h2 : k ≤ k * k := Nat.le_mul_self k
  rw [h1]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a157616.main := by
  intro n hn
  refine ⟨OMA.good_covers _ _ (OMA.construct n hn), ?_⟩
  rintro m ⟨p, h0, hb, inj, _, alt⟩
  have hi := fun i j h g x y => inj i h j g (Prod.ext x y)
  by_cases h : n = 1
  · subst n
    exact OMA.one_ub m p hb hi
  obtain ⟨k, hk⟩ : ∃ k, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  rcases hk with rfl | rfl
  · have len := OMA.wf_even k (by omega)
    have := OMA.even_ub k m p hb hi alt
    omega
  · rw [OMA.wf_odd k (by omega)]
    exact OMA.odd_ub k m p h0 hb hi alt

