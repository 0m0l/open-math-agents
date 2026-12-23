import OMAReductions.R_opg_strong_edge_colouring_conjecture_R2
import Mathlib

/-! Strong edge colouring with ten colours for maximum degree three, by the shortest cycle argument of
Induced matchings in cubic graphs, J. Graph Theory 17 (1993); five colours for maximum degree two. -/


namespace QACL

abbrev C := Fin 10

theorem pick {L S : Finset C} (h : S.card < L.card) : ∃ c ∈ L, c ∉ S := by
  by_contra hc
  push Not at hc
  have := Finset.card_le_card (fun c hc' => hc c hc')
  omega

/-! ## Line (caterpillar) greedy extension -/

structure LineOK (Ea La : ℕ → Finset C) (N : ℕ) (se sf : ℕ → C) : Prop where
  me : ∀ k ≤ N, se k ∈ Ea k
  mf : ∀ k ≤ N, sf k ∈ La k
  r0 : ∀ k ≤ N, se k ≠ sf k
  r1 : ∀ k, k + 1 ≤ N → se k ≠ se (k+1) ∧ se k ≠ sf (k+1) ∧ sf k ≠ se (k+1) ∧ sf k ≠ sf (k+1)
  r2 : ∀ k, k + 2 ≤ N → se k ≠ se (k+2) ∧ sf k ≠ se (k+2)

theorem line_step (Ea La : ℕ → Finset C) (hE : ∀ k, 5 ≤ (Ea k).card) (hL : ∀ k, 4 ≤ (La k).card)
    (N : ℕ) (hN : 1 ≤ N) (se sf : ℕ → C) (h : LineOK Ea La N se sf) :
    ∃ se' sf' : ℕ → C, LineOK Ea La (N+1) se' sf' ∧ (∀ k ≤ N, se' k = se k ∧ sf' k = sf k) := by
  obtain ⟨c, hcE, hcS⟩ := pick (L := Ea (N+1)) (S := {se N, se (N-1), sf (N-1), sf N})
    (lt_of_lt_of_le (lt_of_le_of_lt Finset.card_le_four (by norm_num)) (hE _))
  obtain ⟨d, hdL, hdS⟩ := pick (L := La (N+1)) (S := {sf N, se N, c})
    (lt_of_lt_of_le (lt_of_le_of_lt Finset.card_le_three (by norm_num)) (hL _))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcS hdS
  obtain ⟨c1, c2, c3, c4⟩ := hcS
  obtain ⟨d1, d2, d3⟩ := hdS
  refine ⟨fun k => if k = N+1 then c else se k, fun k => if k = N+1 then d else sf k,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · simp only [show k ≠ N + 1 by omega, if_false]; exact h.me k (by omega)
    · simpa using hcE
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · simp only [show k ≠ N + 1 by omega, if_false]; exact h.mf k (by omega)
    · simpa using hdL
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · simp only [show k ≠ N + 1 by omega, if_false]; exact h.r0 k (by omega)
    · simp only [if_true]; exact fun e => d3 e.symm
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk | hk
    · simp only [show k ≠ N + 1 by omega, show k + 1 ≠ N + 1 by omega, if_false]
      exact h.r1 k (by omega)
    · have hkN : k = N := by omega
      subst hkN
      simp only [show k ≠ k + 1 by omega, if_true, if_false]
      exact ⟨fun e => c1 e.symm, fun e => d2 e.symm, fun e => c4 e.symm, fun e => d1 e.symm⟩
  · intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk | hk
    · simp only [show k ≠ N + 1 by omega, show k + 2 ≠ N + 1 by omega, if_false]
      exact h.r2 k (by omega)
    · obtain rfl : k = N - 1 := by omega
      simp only [show N - 1 ≠ N + 1 by omega, show N - 1 + 2 = N + 1 by omega, if_true, if_false]
      exact ⟨fun e => c2 e.symm, fun e => c3 e.symm⟩
  · intro k hk
    simp [show k ≠ N + 1 by omega]

theorem line_exists (Ea La : ℕ → Finset C) (hE : ∀ k, 5 ≤ (Ea k).card)
    (hL : ∀ k, 4 ≤ (La k).card) (se sf : ℕ → C) (h1 : LineOK Ea La 1 se sf) :
    ∀ N, 1 ≤ N → ∃ se' sf' : ℕ → C, LineOK Ea La N se' sf' ∧
      se' 0 = se 0 ∧ sf' 0 = sf 0 ∧ se' 1 = se 1 ∧ sf' 1 = sf 1 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact ⟨se, sf, h1, rfl, rfl, rfl, rfl⟩
  | succ N hN ih =>
    obtain ⟨se', sf', h', h0, h0', h1', h1''⟩ := ih
    obtain ⟨se'', sf'', h'', hag⟩ := line_step Ea La hE hL N hN se' sf' h'
    refine ⟨se'', sf'', h'', ?_, ?_, ?_, ?_⟩
    · rw [(hag 0 (by omega)).1, h0]
    · rw [(hag 0 (by omega)).2, h0']
    · rw [(hag 1 hN).1, h1']
    · rw [(hag 1 hN).2, h1'']


/-! ## Window property and assembly -/

/-- The window property at positions 0..4: precolour `e3 f3 e4 f4`, and for every
path-end colours `p q r s` (pairwise distinct) finish `e1 f1 e2 f2`. -/
def WOK (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C) : Prop :=
  ∃ e3 f3 e4 f4 : C, e3 ∉ A2 ∧ e3 ∉ A3 ∧ f3 ∈ L3 ∧ e4 ∉ A3 ∧ e4 ∉ A4 ∧ f4 ∈ L4 ∧
    e3 ≠ f3 ∧ e3 ≠ e4 ∧ e3 ≠ f4 ∧ f3 ≠ e4 ∧ f3 ≠ f4 ∧ e4 ≠ f4 ∧
    ∀ p q r s : C, p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s → p ∉ A0 → q ∉ A0 →
      ∃ e1 f1 e2 f2 : C, e1 ∉ A0 ∧ e1 ∉ A1 ∧ f1 ∈ L1 ∧ e2 ∉ A1 ∧ e2 ∉ A2 ∧ f2 ∈ L2 ∧
        e1 ≠ f1 ∧ e1 ≠ e2 ∧ e1 ≠ f2 ∧ f1 ≠ e2 ∧ f1 ≠ f2 ∧ e2 ≠ f2 ∧
        e1 ≠ p ∧ e1 ≠ q ∧ e1 ≠ r ∧ e1 ≠ s ∧ f1 ≠ p ∧ f1 ≠ q ∧ e2 ≠ p ∧ e2 ≠ q ∧
        e1 ≠ e3 ∧ f1 ≠ e3 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e2 ≠ f3 ∧ f2 ≠ e3 ∧ f2 ≠ e4 ∧ f2 ≠ f3

/-- The ACL conclusion. -/
def Good (n : ℕ) (A L : ZMod n → Finset C) (ce cf : ZMod n → C) : Prop :=
  (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
    (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
      ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1))

theorem wrapmod {k d n : ℕ} (h1 : n ≤ k + d) (h2 : k + d < 2 * n) : (k + d) % n = k + d - n := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

theorem good_of_seq (n : ℕ) (hn : 2 ≤ n) (A L : ZMod n → Finset C) (SE SF : ℕ → C)
    (hm : ∀ k < n, SE k ∉ A ((k : ZMod n) + 2) ∧ SE k ∉ A ((k : ZMod n) + 3) ∧
      SF k ∈ L ((k : ZMod n) + 3))
    (h1 : ∀ k < n, SE k ≠ SE ((k + 1) % n) ∧ SE k ≠ SF ((k + 1) % n) ∧
      SF k ≠ SE ((k + 1) % n) ∧ SF k ≠ SF ((k + 1) % n))
    (h2 : ∀ k < n, SE k ≠ SE ((k + 2) % n) ∧ SF k ≠ SE ((k + 2) % n))
    (h0 : ∀ k < n, SE k ≠ SF k) :
    Good n A L (fun i => SE (i - 3).val) (fun i => SF (i - 3).val) := by
  have : NeZero n := ⟨by omega⟩
  have hidx : ∀ (i : ZMod n) (d : ℕ), (i + (d : ZMod n) - 3).val = ((i - 3).val + d) % n := by
    intro i d
    rw [show i + (d : ZMod n) - 3 = (i - 3) + (d : ZMod n) by ring, ZMod.val_add,
      ZMod.val_natCast, Nat.add_mod_mod]
  have hc : ∀ i : ZMod n, (((i - 3).val : ℕ) : ZMod n) = i - 3 := fun i => ZMod.natCast_zmod_val _
  have hlt : ∀ i : ZMod n, (i - 3).val < n := fun i => ZMod.val_lt _
  have e1 : ∀ i : ZMod n, (i + 1 - 3).val = ((i - 3).val + 1) % n := by
    intro i; have := hidx i 1; simpa using this
  have e2 : ∀ i : ZMod n, (i + 2 - 3).val = ((i - 3).val + 2) % n := by
    intro i; have := hidx i 2; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, b, _⟩ := hm _ (hlt i)
    rw [hc] at a b
    refine ⟨?_, ?_⟩
    · simpa [show i - 3 + 2 = i - 1 by ring] using a
    · simpa using b
  · intro i
    obtain ⟨_, _, c⟩ := hm _ (hlt i)
    rw [hc] at c
    simpa using c
  · intro i
    have A1 := h1 _ (hlt i)
    have A2 := h2 _ (hlt i)
    have B1 := h1 _ (hlt (i - 1))
    have B2 := h2 _ (hlt (i - 2))
    rw [← e1] at A1 B1
    rw [← e2] at A2 B2
    simp only [sub_add_cancel] at B1 B2
    exact ⟨A1.1, A2.1, B2.2.symm, B1.2.2.1.symm, h0 _ (hlt i), A1.2.1, A1.2.2.2⟩


theorem acl_of_wok (n : ℕ) (hn : 6 ≤ n) (A L : ZMod n → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hAL : ∀ i, Disjoint (A i) (L i))
    (W : WOK (A 0) (A 1) (A 2) (A 3) (A 4) (L 1) (L 2) (L 3) (L 4)) :
    ∃ ce cf, Good n A L ce cf := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e3, f3, e4, f4, he3a, he3b, hf3, he4a, he4b, hf4, q1, q2, q3, q4, q5, q6, hF⟩ := W
  set Ea : ℕ → Finset C := fun k => (A ((k : ZMod n) + 2) ∪ A ((k : ZMod n) + 3))ᶜ with hEa
  set La : ℕ → Finset C := fun k => L ((k : ZMod n) + 3) with hLa
  have hE : ∀ k, 5 ≤ (Ea k).card := by
    intro k
    simp only [hEa, Finset.card_compl, Fintype.card_fin]
    have := Finset.card_union_le (A ((k : ZMod n) + 2)) (A ((k : ZMod n) + 3))
    rw [hA, hA] at this
    omega
  have hL' : ∀ k, 4 ≤ (La k).card := fun k => hL _
  have h12 : (1 : ZMod n) + 2 = 3 := by norm_num
  have h13 : (1 : ZMod n) + 3 = 4 := by norm_num
  have base : LineOK Ea La 1 (fun k => if k = 0 then e3 else e4)
      (fun k => if k = 0 then f3 else f4) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      interval_cases k
      · simp [hEa, he3a, he3b]
      · simp [hEa, h12, he4a, he4b, h13]
    · intro k hk
      interval_cases k
      · simpa [hLa] using hf3
      · simpa [hLa, h13] using hf4
    · intro k hk
      interval_cases k
      · simpa using q1
      · simpa using q6
    · intro k hk
      obtain rfl : k = 0 := by omega
      simp [q2, q3, q4, q5]
    · intro k hk; omega
  obtain ⟨se, sf, hl, s0, s0', s1, s1'⟩ := line_exists Ea La hE hL' _ _ base (n - 3) (by omega)
  simp only [if_true, one_ne_zero, if_false] at s0 s0' s1 s1'
  have d1 := hl.r1 (n - 4) (by omega)
  rw [show n - 4 + 1 = n - 3 by omega] at d1
  have hn3 : ((n - 3 : ℕ) : ZMod n) + 3 = 0 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hp0 : se (n - 3) ∉ A 0 := by
    have := hl.me (n - 3) le_rfl
    simp only [hEa, hn3, Finset.mem_compl, Finset.mem_union, not_or] at this
    exact this.2
  have hq0 : sf (n - 3) ∉ A 0 := by
    have := hl.mf (n - 3) le_rfl
    simp only [hLa, hn3] at this
    exact fun h => Finset.disjoint_left.mp (hAL 0) h this
  obtain ⟨e1, f1, e2, f2, m1a, m1b, m2, m3a, m3b, m4, k1, k2, k3, k4, k5, k6,
    p1, p2, p3, p4, p5, p6, p7, p8, w1, w2, w3, w4, w5, w6, w7, w8⟩ :=
    hF (se (n - 3)) (sf (n - 3)) (se (n - 4)) (sf (n - 4)) (hl.r0 _ le_rfl)
      (hl.r0 _ (by omega)) (fun e => d1.1 e.symm) (fun e => d1.2.2.1 e.symm)
      (fun e => d1.2.1 e.symm) (fun e => d1.2.2.2 e.symm) hp0 hq0
  rw [← s0] at w1 w2 w3 w6
  rw [← s1] at w4 w7
  rw [← s0'] at w5 w8
  set SE : ℕ → C := fun k => if k = n - 2 then e1 else if k = n - 1 then e2 else se k with hSE
  set SF : ℕ → C := fun k => if k = n - 2 then f1 else if k = n - 1 then f2 else sf k with hSF
  have hl1 : ∀ k ≤ n - 3, SE k = se k ∧ SF k = sf k := by
    intro k hk
    simp [hSE, hSF, show k ≠ n - 2 by omega, show k ≠ n - 1 by omega]
  have hl2 : SE (n - 2) = e1 ∧ SF (n - 2) = f1 := by simp [hSE, hSF]
  have hl3 : SE (n - 1) = e2 ∧ SF (n - 1) = f2 := by
    simp [hSE, hSF, show n - 1 ≠ n - 2 by omega]
  have hn2 : ((n - 2 : ℕ) : ZMod n) = -2 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hn1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega)]; simp
  refine ⟨_, _, good_of_seq n (by omega) A L SE SF ?_ ?_ ?_ ?_⟩
  · intro k hk
    rcases (show k ≤ n - 3 ∨ k = n - 2 ∨ k = n - 1 by omega) with h | rfl | rfl
    · rw [(hl1 k h).1, (hl1 k h).2]
      have a := hl.me k h
      have b := hl.mf k h
      simp only [hEa, hLa, Finset.mem_compl, Finset.mem_union, not_or] at a b
      exact ⟨a.1, a.2, b⟩
    · rw [hl2.1, hl2.2, hn2]
      refine ⟨by simpa using m1a, ?_, ?_⟩
      · rw [show (-2 : ZMod n) + 3 = 1 by ring]; exact m1b
      · rw [show (-2 : ZMod n) + 3 = 1 by ring]; exact m2
    · rw [hl3.1, hl3.2, hn1]
      refine ⟨?_, ?_, ?_⟩
      · rw [show (-1 : ZMod n) + 2 = 1 by ring]; exact m3a
      · rw [show (-1 : ZMod n) + 3 = 2 by ring]; exact m3b
      · rw [show (-1 : ZMod n) + 3 = 2 by ring]; exact m4
  · intro k hk
    rcases (show k + 1 ≤ n - 3 ∨ k = n - 3 ∨ k = n - 2 ∨ k = n - 1 by omega) with h | rfl | rfl | rfl
    · rw [Nat.mod_eq_of_lt (by omega), (hl1 k (by omega)).1, (hl1 k (by omega)).2,
        (hl1 (k + 1) h).1, (hl1 (k + 1) h).2]
      exact hl.r1 k h
    · rw [show (n - 3 + 1) % n = n - 2 by rw [Nat.mod_eq_of_lt (by omega)]; omega,
        (hl1 _ le_rfl).1, (hl1 _ le_rfl).2, hl2.1, hl2.2]
      exact ⟨fun e => p1 e.symm, fun e => p5 e.symm, fun e => p2 e.symm, fun e => p6 e.symm⟩
    · rw [show (n - 2 + 1) % n = n - 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega,
        hl2.1, hl2.2, hl3.1, hl3.2]
      exact ⟨k2, k3, k4, k5⟩
    · rw [show (n - 1 + 1) % n = 0 by rw [show n - 1 + 1 = n by omega, Nat.mod_self],
        hl3.1, hl3.2, (hl1 0 (by omega)).1, (hl1 0 (by omega)).2]
      exact ⟨w3, w5, w6, w8⟩
  · intro k hk
    rcases (show k + 2 ≤ n - 3 ∨ k = n - 4 ∨ k = n - 3 ∨ k = n - 2 ∨ k = n - 1 by omega) with
      h | h | rfl | rfl | rfl
    · rw [Nat.mod_eq_of_lt (by omega), (hl1 k (by omega)).1, (hl1 k (by omega)).2,
        (hl1 (k + 2) h).1]
      exact hl.r2 k h
    · subst h
      rw [show (n - 4 + 2) % n = n - 2 by rw [Nat.mod_eq_of_lt (by omega)]; omega,
        (hl1 _ (by omega)).1, (hl1 _ (by omega)).2, hl2.1]
      exact ⟨fun e => p3 e.symm, fun e => p4 e.symm⟩
    · rw [show (n - 3 + 2) % n = n - 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega,
        (hl1 _ le_rfl).1, (hl1 _ le_rfl).2, hl3.1]
      exact ⟨fun e => p7 e.symm, fun e => p8 e.symm⟩
    · rw [show (n - 2 + 2) % n = 0 by rw [show n - 2 + 2 = n by omega, Nat.mod_self],
        hl2.1, hl2.2, (hl1 0 (by omega)).1]
      exact ⟨w1, w2⟩
    · rw [show (n - 1 + 2) % n = 1 by rw [wrapmod (by omega) (by omega)]; omega,
        hl3.1, hl3.2, (hl1 1 (by omega)).1]
      exact ⟨w4, w7⟩
  · intro k hk
    rcases (show k ≤ n - 3 ∨ k = n - 2 ∨ k = n - 1 by omega) with h | rfl | rfl
    · rw [(hl1 k h).1, (hl1 k h).2]; exact hl.r0 k h
    · rw [hl2.1, hl2.2]; exact k1
    · rw [hl3.1, hl3.2]; exact k6


/-! ## Counting helpers -/

theorem pickc {L S : Finset C} {m : ℕ} (hS : S.card ≤ m) (hL : m < L.card) : ∃ c ∈ L, c ∉ S :=
  pick (lt_of_le_of_lt hS hL)

theorem card_le5 (a b c d e : C) : ({a, b, c, d, e} : Finset C).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_four)

theorem card_le6 (a b c d e f : C) : ({a, b, c, d, e, f} : Finset C).card ≤ 6 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_le5 _ _ _ _ _))

theorem card_le7 (a b c d e f g : C) : ({a, b, c, d, e, f, g} : Finset C).card ≤ 7 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_le6 _ _ _ _ _ _))

theorem cE (X Y : Finset C) (hX : X.card = 2) (hY : Y.card = 2) : 6 ≤ (X ∪ Y)ᶜ.card := by
  rw [Finset.card_compl, Fintype.card_fin]
  have := Finset.card_union_le X Y
  omega

theorem cE8 (X : Finset C) (hX : X.card = 2) : 8 ≤ (X ∪ X)ᶜ.card := by
  rw [Finset.union_self, Finset.card_compl, Fintype.card_fin]
  omega

theorem cE7 (X Y : Finset C) (hX : X.card = 2) (hY : Y.card = 2) (y : C) (hy1 : y ∈ X)
    (hy2 : y ∈ Y) : 7 ≤ (X ∪ Y)ᶜ.card := by
  rw [Finset.card_compl, Fintype.card_fin]
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 : 1 ≤ (X ∩ Y).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hy1, hy2⟩⟩
  omega

/-! ## Strategy S1: `e3 = a ∈ A1 \ A2` with `a ∉ L2`, `f3 = g`, `e4 = c` free for `e2, f2`. -/

theorem wok_S1 (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (d1 : Disjoint A1 L1) (h13 : Disjoint A1 A3)
    (a g c : C) (ha1 : a ∈ A1) (ha2 : a ∉ A2) (haL2 : a ∉ L2) (hg1 : g ∈ L1) (hg3 : g ∈ L3)
    (hc3 : c ∉ A3) (hc4 : c ∉ A4) (hcA : c ∈ A1 ∪ A2) (hcL2 : c ∉ L2) (hca : c ≠ a)
    (hcg : c ≠ g) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have ha3 : a ∉ A3 := Finset.disjoint_left.mp h13 ha1
  have haL1 : a ∉ L1 := Finset.disjoint_left.mp d1 ha1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE A1 A2 hA1 hA2
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {a, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf4'
  casesm* _ ∧ _
  refine ⟨a, g, c, f4, ha2, ha3, hg3, hc3, hc4, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
  by_cases hg : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, e1, f1}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, e1, f1, f2}) (card_le5 _ _ _ _ _)
      (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf1' hf2' he2 he2' hcA
    casesm* _ ∧ _
    refine ⟨e1, f1, e2, f2, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · simp only [not_or] at hg
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, g, e1}) Finset.card_le_four
      (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, e1, e2}) Finset.card_le_three (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf2' he2 he2' hcA
    casesm* _ ∧ _
    refine ⟨e1, g, e2, f2, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))


/-! ## Strategy S1'': `e3 = a ∈ A1 \ A2`, `a ∉ L2`, `f3 = g ∈ A2`. -/

theorem wok_S1b (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2) (h13 : Disjoint A1 A3)
    (a g : C) (ha1 : a ∈ A1) (ha2 : a ∉ A2) (haL2 : a ∉ L2) (hg1 : g ∈ L1) (hg3 : g ∈ L3)
    (hgA2 : g ∈ A2) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have ha3 : a ∉ A3 := Finset.disjoint_left.mp h13 ha1
  have haL1 : a ∉ L1 := Finset.disjoint_left.mp d1 ha1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hgL2 : g ∉ L2 := Finset.disjoint_left.mp d2 hgA2
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE A1 A2 hA1 hA2
  have hE4 := cE A3 A4 hA3 hA4
  obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := {a, g}) Finset.card_le_two (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {a, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc hc' hf4'
  casesm* _ ∧ _
  refine ⟨a, g, c, f4, ha2, ha3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
  by_cases hg : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {c, e1, f1}) Finset.card_le_three (by omega)
    rcases hg with rfl | rfl
    · obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {q, c, e1, f1, f2})
        (card_le5 _ _ _ _ _) (by omega)
      refine ⟨e1, f1, e2, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at *
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, c, e1, f1, f2})
        (card_le5 _ _ _ _ _) (by omega)
      refine ⟨e1, f1, e2, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at *
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, e1}) Finset.card_le_four
      (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {c, e1, e2}) Finset.card_le_three (by omega)
    refine ⟨e1, g, e2, f2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

/-! ## Strategy S2: `A1 = {x, y}`, `x ∈ L2`, `y ∉ A2`: `f2 = x`, `e3 = y`, `f3 = g`. -/

theorem wok_S2 (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (d1 : Disjoint A1 L1) (h13 : Disjoint A1 A3)
    (x y g : C) (hx1 : x ∈ A1) (hy1 : y ∈ A1) (hxy : x ≠ y) (hxL2 : x ∈ L2) (hy2 : y ∉ A2)
    (hg1 : g ∈ L1) (hg3 : g ∈ L3) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have hy3 : y ∉ A3 := Finset.disjoint_left.mp h13 hy1
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d1 hx1
  have hyL1 : y ∉ L1 := Finset.disjoint_left.mp d1 hy1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE A1 A2 hA1 hA2
  have hE4 := cE A3 A4 hA3 hA4
  obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := {x, y, g}) Finset.card_le_three (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {y, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc hc' hf4'
  casesm* _ ∧ _
  refine ⟨y, g, c, f4, hy2, hy3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
  by_cases hg : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, e1, f1})
      (card_le5 _ _ _ _ _) (by omega)
    refine ⟨e1, f1, e2, x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, g, e1, c})
      (card_le5 _ _ _ _ _) (by omega)
    refine ⟨e1, g, e2, x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

/-! ## Strategy S4: `A1 = {x, y}`, `A2 ∋ y`, `x ∈ L2`: `f2 = x`, `e4 = y`, `e3 ∉ L1`. -/

theorem wok_S4 (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hL1 : 4 ≤ L1.card) (hL3 : 4 ≤ L3.card) (hL4 : 4 ≤ L4.card)
    (d1 : Disjoint A1 L1) (h13 : Disjoint A1 A3) (h24 : Disjoint A2 A4)
    (x y : C) (hx1 : x ∈ A1) (hy1 : y ∈ A1) (hy2 : y ∈ A2) (hxy : x ≠ y) (hxL2 : x ∈ L2) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have hy3 : y ∉ A3 := Finset.disjoint_left.mp h13 hy1
  have hy4 : y ∉ A4 := Finset.disjoint_left.mp h24 hy2
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d1 hx1
  have hyL1 : y ∉ L1 := Finset.disjoint_left.mp d1 hy1
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE7 A1 A2 hA1 hA2 y hy1 hy2
  have hE3 := cE A2 A3 hA2 hA3
  by_cases hL1c : L1.card ≤ 4
  · obtain ⟨c, hc, hc'⟩ := pickc (L := (A2 ∪ A3)ᶜ) (S := insert x L1) (Finset.card_insert_le _ _)
      (by omega)
    obtain ⟨f3, hf3, hf3'⟩ := pickc (L := L3) (S := {x, y, c}) Finset.card_le_three (by omega)
    obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {c, f3, y}) Finset.card_le_three (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at hc hc' hf3' hf4'
    casesm* _ ∧ _
    refine ⟨c, f3, y, f4, ‹_›, ‹_›, hf3, hy3, hy4, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, c}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, f3, e1, f1})
      (card_le6 _ _ _ _ _ _) (by omega)
    refine ⟨e1, f1, e2, x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · obtain ⟨c, hc, hc'⟩ := pickc (L := (A2 ∪ A3)ᶜ) (S := {x}) (Finset.card_le_one.mpr (by simp))
      (by omega)
    obtain ⟨f3, hf3, hf3'⟩ := pickc (L := L3) (S := {x, y, c}) Finset.card_le_three (by omega)
    obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {c, f3, y}) Finset.card_le_three (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at hc hc' hf3' hf4'
    casesm* _ ∧ _
    refine ⟨c, f3, y, f4, ‹_›, ‹_›, hf3, hy3, hy4, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, c}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1, c}) Finset.card_le_four (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, f3, e1, f1})
      (card_le6 _ _ _ _ _ _) (by omega)
    refine ⟨e1, f1, e2, x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

/-! ## Strategy WT: `A0 = A1`, `x ∈ A1 \ (A2 ∪ A3)`, `γ ∈ L1 ∩ L3`: `e3 = x`, `f3 = γ`. -/

theorem wok_WT (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2) (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (d1 : Disjoint A1 L1) (h01 : A0 = A1)
    (x g : C) (hx1 : x ∈ A1) (hx2 : x ∉ A2) (hx3 : x ∉ A3) (hg1 : g ∈ L1) (hg3 : g ∈ L3) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  subst h01
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d1 hx1
  have hgA1 : g ∉ A0 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hE1 := cE8 A0 hA1
  have hE2 := cE A0 A2 hA1 hA2
  have hE4 := cE A3 A4 hA3 hA4
  obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := {x, g}) Finset.card_le_two (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {x, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc hc' hf4'
  casesm* _ ∧ _
  refine ⟨x, g, c, f4, hx2, hx3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
  obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, x, c}) Finset.card_le_three (by omega)
  by_cases hg : g = p ∨ g = q
  · obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, f2}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A0 ∪ A2)ᶜ) (S := {p, q, c, f2, f1})
      (card_le5 _ _ _ _ _) (by omega)
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A0)ᶜ) (S := {p, q, r, s, f1, f2, e2})
      (card_le7 _ _ _ _ _ _ _) (by omega)
    refine ⟨e1, f1, e2, f2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · obtain ⟨e2, he2, he2'⟩ := pickc (L := (A0 ∪ A2)ᶜ) (S := {p, q, c, g, f2})
      (card_le5 _ _ _ _ _) (by omega)
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A0)ᶜ) (S := {p, q, r, s, g, f2, e2})
      (card_le7 _ _ _ _ _ _ _) (by omega)
    refine ⟨e1, g, e2, f2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

/-! ## Strategy S5: `e3 = x ∈ A1 ∩ A4 \ (A2 ∪ L2)`, `f3 = g ∈ L1 ∩ L3 \ L2`, `e4 ∉ L2`. -/

theorem wok_S5 (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : L2.card = 4) (hL4 : 4 ≤ L4.card)
    (d1 : Disjoint A1 L1) (h13 : Disjoint A1 A3)
    (x g : C) (hx1 : x ∈ A1) (hx2 : x ∉ A2) (hxL2 : x ∉ L2) (hx4 : x ∈ A4)
    (hg1 : g ∈ L1) (hg3 : g ∈ L3) (hgL2 : g ∉ L2) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have hx3 : x ∉ A3 := Finset.disjoint_left.mp h13 hx1
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d1 hx1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE A1 A2 hA1 hA2
  have hE4 := cE A3 A4 hA3 hA4
  obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := insert g L2) (Finset.card_insert_le _ _)
    (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {x, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc hc' hf4'
  casesm* _ ∧ _
  refine ⟨x, g, c, f4, hx2, hx3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
  by_cases hg : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, e1, f1})
      (card_le5 _ _ _ _ _) (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {e1, f1, e2}) Finset.card_le_three (by omega)
    refine ⟨e1, f1, e2, f2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union, Finset.mem_sdiff] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    all_goals rcases hg with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, g, e1})
      (card_le5 _ _ _ _ _) (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {e1, e2}) Finset.card_le_two (by omega)
    refine ⟨e1, g, e2, f2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union, Finset.mem_sdiff] at *
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

/-! ## Strategy WB: `A1 = A2`, `A0 = A3`, `A0 ∩ (A1 ∪ L1 ∪ L2) = ∅`, `g ∈ L1 ∩ L2 ∩ L3`.
`e3 = c3 ∈ W \ L1`, `f3 = g`, `e4 ∉ L2`; finish with `e2 = x ∈ A0`. -/

theorem wok_WB (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA4 : A4.card = 2)
    (hL1 : L1.card = 4) (hL2 : L2.card = 4) (hL4 : 4 ≤ L4.card)
    (h12 : A1 = A2) (h03 : A0 = A3)
    (d01 : Disjoint A0 A1) (d0L1 : Disjoint A0 L1) (d0L2 : Disjoint A0 L2)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2)
    (g : C) (hg1 : g ∈ L1) (hg2 : g ∈ L2) (hg3 : g ∈ L3) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  subst h12 h03
  have hW := cE A0 A1 hA0 hA1
  have hE4 := cE A0 A4 hA0 hA4
  have hgA0 : g ∉ A0 := fun h => Finset.disjoint_left.mp d0L1 h hg1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  obtain ⟨c3, hc3W, hc3L1, hc3⟩ : ∃ c3 ∈ (A0 ∪ A1)ᶜ, c3 ∉ L1 ∧
      (c3 ∉ L2 ∨ ∀ c ∈ (A0 ∪ A1)ᶜ, c ∈ L1 ∨ c ∈ L2) := by
    by_cases hex : ∃ c ∈ (A0 ∪ A1)ᶜ, c ∉ L1 ∧ c ∉ L2
    · obtain ⟨c, hc, h1, h2⟩ := hex
      exact ⟨c, hc, h1, Or.inl h2⟩
    · push Not at hex
      obtain ⟨c, hc, hc'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := L1) le_rfl (by omega)
      refine ⟨c, hc, hc', Or.inr ?_⟩
      intro c' hc'
      by_cases h : c' ∈ L1
      · exact Or.inl h
      · exact Or.inr (hex c' hc' h)
  obtain ⟨c4, hc4, hc4'⟩ := pickc (L := (A0 ∪ A4)ᶜ) (S := insert c3 L2) (Finset.card_insert_le _ _)
    (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {c3, g, c4}) Finset.card_le_three (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
  have hxA1 : x ∉ A1 := Finset.disjoint_left.mp d01 hx
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d0L1 hx
  have hxL2 : x ∉ L2 := Finset.disjoint_left.mp d0L2 hx
  have hW' := hc3W
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc3W hc4 hc4' hf4'
  casesm* _ ∧ _
  refine ⟨c3, g, c4, f4, ‹_›, ‹_›, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
  have hxp : x ≠ p := fun h => hp0 (h ▸ hx)
  have hxq : x ≠ q := fun h => hq0 (h ▸ hx)
  by_cases hgpq : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, c3})
      (card_le5 _ _ _ _ _) (by omega)
    rcases hc3 with hc3 | hcov
    · obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, e1, f1}) Finset.card_le_three
        (by omega)
      refine ⟨e1, f1, x, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union, Finset.mem_sdiff] at *
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      all_goals rcases hgpq with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · have hU : 6 ≤ (L1 ∪ L2).card := le_trans hW (Finset.card_le_card (fun c hc => by
        rcases hcov c hc with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h))
      have k1 := Finset.card_union_add_card_inter L1 L2
      have k2 := Finset.card_sdiff_add_card_inter L2 L1
      rw [Finset.inter_comm] at k2
      by_cases hf : ∃ f2 ∈ L2, f2 ∉ L1 ∧ f2 ≠ c3 ∧ f2 ≠ e1
      · obtain ⟨f2, hf2, hf2a, hf2b, hf2c⟩ := hf
        obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three
          (by omega)
        refine ⟨e1, f1, x, f2, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
          Finset.mem_union, Finset.mem_sdiff] at *
        casesm* _ ∧ _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
        all_goals rcases hgpq with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      · push Not at hf
        have he1L1 : e1 ∉ L1 := by
          intro he1L1
          have hsub : L2 \ L1 ⊆ {c3} := by
            intro c hc
            rw [Finset.mem_sdiff] at hc
            have := hf c hc.1 hc.2
            by_cases hcc : c = c3
            · simp [hcc]
            · exact absurd (this hcc ▸ he1L1) hc.2
          have := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at this
          omega
        obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, c3, e1}) Finset.card_le_three
          (by omega)
        obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, f2}) Finset.card_le_three
          (by omega)
        refine ⟨e1, f1, x, f2, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
          Finset.mem_union, Finset.mem_sdiff] at *
        casesm* _ ∧ _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
        all_goals rcases hgpq with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · simp only [not_or] at hgpq
    by_cases hgrs : g = r ∨ g = s
    · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, c3})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, c3, e1}) Finset.card_le_three
        (by omega)
      refine ⟨e1, g, x, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union, Finset.mem_sdiff] at *
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      all_goals rcases hgrs with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · simp only [not_or] at hgrs
      obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, g}) Finset.card_le_three (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, c3, f1}) Finset.card_le_three
        (by omega)
      refine ⟨g, f1, x, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union, Finset.mem_sdiff] at *
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

/-! ## Symmetries -/

theorem good_rot (n : ℕ) (A L : ZMod n → Finset C) (t : ZMod n) (ce cf : ZMod n → C)
    (h : Good n (fun i => A (i + t)) (fun i => L (i + t)) ce cf) :
    Good n A L (fun i => ce (i - t)) (fun i => cf (i - t)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := h1 (i - t)
    simp only [sub_add_cancel, show i - t - 1 + t = i - 1 by ring] at this
    exact this
  · have := h2 (i - t)
    simpa only [sub_add_cancel] using this
  · have := h3 (i - t)
    simp only [show i - t + 1 = i + 1 - t by ring, show i - t + 2 = i + 2 - t by ring,
      show i - t - 2 = i - 2 - t by ring, show i - t - 1 = i - 1 - t by ring] at this
    exact this

theorem good_ref (n : ℕ) (A L : ZMod n → Finset C) (ce cf : ZMod n → C)
    (h : Good n (fun i => A (5 - i)) (fun i => L (5 - i)) ce cf) :
    Good n A L (fun i => ce (6 - i)) (fun i => cf (5 - i)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := h1 (6 - i)
    simp only [show (5 : ZMod n) - (6 - i - 1) = i by ring,
      show (5 : ZMod n) - (6 - i) = i - 1 by ring] at this
    exact ⟨this.2, this.1⟩
  · have := h2 (5 - i)
    simpa only [show (5 : ZMod n) - (5 - i) = i by ring] using this
  · have a := h3 (5 - i)
    have b := h3 (4 - i)
    have c := h3 (6 - i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert a.1.symm using 2 <;> ring
    · convert b.2.1.symm using 2 <;> ring
    · convert c.2.2.2.2.2.1 using 2 <;> ring
    · convert c.2.2.2.2.1 using 2 <;> ring
    · convert c.2.2.2.1 using 2 <;> ring
    · convert c.2.2.1 using 2 <;> ring
    · convert b.2.2.2.2.2.2.symm using 2 <;> ring

theorem acl_rot1 (n : ℕ) (hn : 6 ≤ n) (A L : ZMod n → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hAL : ∀ i, Disjoint (A i) (L i))
    (W : WOK (A 1) (A 2) (A 3) (A 4) (A 5) (L 2) (L 3) (L 4) (L 5)) :
    ∃ ce cf, Good n A L ce cf := by
  have W' : WOK (A (0 + 1)) (A (1 + 1)) (A (2 + 1)) (A (3 + 1)) (A (4 + 1)) (L (1 + 1))
      (L (2 + 1)) (L (3 + 1)) (L (4 + 1)) := by norm_num; exact W
  obtain ⟨ce, cf, h⟩ := acl_of_wok n hn (fun i => A (i + 1)) (fun i => L (i + 1))
    (fun i => hA _) (fun i => hL _) (fun i => hAL _) W'
  exact ⟨_, _, good_rot n A L 1 ce cf h⟩

theorem acl_ref (n : ℕ) (hn : 6 ≤ n) (A L : ZMod n → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hAL : ∀ i, Disjoint (A i) (L i))
    (W : WOK (A 5) (A 4) (A 3) (A 2) (A 1) (L 4) (L 3) (L 2) (L 1)) :
    ∃ ce cf, Good n A L ce cf := by
  have W' : WOK (A (5 - 0)) (A (5 - 1)) (A (5 - 2)) (A (5 - 3)) (A (5 - 4)) (L (5 - 1))
      (L (5 - 2)) (L (5 - 3)) (L (5 - 4)) := by norm_num; exact W
  obtain ⟨ce, cf, h⟩ := acl_of_wok n hn (fun i => A (5 - i)) (fun i => L (5 - i))
    (fun i => hA _) (fun i => hL _) (fun i => hAL _) W'
  exact ⟨_, _, good_ref n A L ce cf h⟩

theorem acl_refrot1 (n : ℕ) (hn : 6 ≤ n) (A L : ZMod n → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hAL : ∀ i, Disjoint (A i) (L i))
    (W : WOK (A 4) (A 3) (A 2) (A 1) (A 0) (L 3) (L 2) (L 1) (L 0)) :
    ∃ ce cf, Good n A L ce cf := by
  have W' : WOK (A (5 - 1)) (A (5 - 2)) (A (5 - 3)) (A (5 - 4)) (A (5 - 5)) (L (5 - 2))
      (L (5 - 3)) (L (5 - 4)) (L (5 - 5)) := by norm_num; exact W
  obtain ⟨ce, cf, h⟩ := acl_rot1 n hn (fun i => A (5 - i)) (fun i => L (5 - i))
    (fun i => hA _) (fun i => hL _) (fun i => hAL _) W'
  exact ⟨_, _, good_ref n A L ce cf h⟩

/-! ## Left-side case analysis -/

theorem leftW (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hA4 : A4.card = 2)
    (hL1 : L1.card = 4) (hL2 : L2.card = 4) (hL3 : L3.card = 4) (hL4 : L4.card = 4)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2) (h13 : Disjoint A1 A3) (h24 : Disjoint A2 A4)
    (g : C) (hg1 : g ∈ L1) (hg3 : g ∈ L3) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 ∨ A1 = A2 ∨
      (Disjoint A1 A2 ∧ Disjoint A1 L2 ∧ A1 = A4 ∧ A2 = A3) := by
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA1
  have ha1 : a ∈ ({a, b} : Finset C) := by simp
  have hb1 : b ∈ ({a, b} : Finset C) := by simp
  have ha3 : a ∉ A3 := Finset.disjoint_left.mp h13 ha1
  have hb3 : b ∉ A3 := Finset.disjoint_left.mp h13 hb1
  have hag : a ≠ g := fun h => hgA1 (h ▸ ha1)
  have hbg : b ≠ g := fun h => hgA1 (h ▸ hb1)
  by_cases ha2 : a ∈ A2 <;> by_cases hb2 : b ∈ A2
  · right; left
    exact Finset.eq_of_subset_of_card_le (by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption) (by rw [hA2, hA1])
  · left
    by_cases hbL : b ∈ L2
    · exact wok_S4 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 (by omega) (by omega)
        (by omega) d1 h13 h24 b a hb1 ha1 ha2 (Ne.symm hab) hbL
    · exact wok_S1 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 (by omega) (by omega) (by omega)
        d1 h13 b g a hb1 hb2 hbL hg1 hg3 ha3 (Finset.disjoint_left.mp h24 ha2)
        (Finset.mem_union_left _ ha1) (Finset.disjoint_left.mp d2 ha2) hab hag
  · left
    by_cases haL : a ∈ L2
    · exact wok_S4 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 (by omega) (by omega)
        (by omega) d1 h13 h24 a b ha1 hb1 hb2 hab haL
    · exact wok_S1 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 (by omega) (by omega) (by omega)
        d1 h13 a g b ha1 ha2 haL hg1 hg3 hb3 (Finset.disjoint_left.mp h24 hb2)
        (Finset.mem_union_left _ hb1) (Finset.disjoint_left.mp d2 hb2) (Ne.symm hab) hbg
  · by_cases haL : a ∈ L2
    · left
      exact wok_S2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 hA4 (by omega) (by omega)
        (by omega) d1 h13 a b g ha1 hb1 hab haL hb2 hg1 hg3
    by_cases hbL : b ∈ L2
    · left
      exact wok_S2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 hA4 (by omega) (by omega)
        (by omega) d1 h13 b a g hb1 ha1 (Ne.symm hab) hbL ha2 hg1 hg3
    by_cases hgA2 : g ∈ A2
    · left
      exact wok_S1b A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 hA4 (by omega) (by omega)
        (by omega) d1 d2 h13 a g ha1 ha2 haL hg1 hg3 hgA2
    obtain ⟨c, d, hcd, hA2e⟩ := Finset.card_eq_two.mp hA2
    have hc2 : c ∈ A2 := by rw [hA2e]; simp
    have hd2 : d ∈ A2 := by rw [hA2e]; simp
    have hc4 : c ∉ A4 := Finset.disjoint_left.mp h24 hc2
    have hd4 : d ∉ A4 := Finset.disjoint_left.mp h24 hd2
    have hcL : c ∉ L2 := Finset.disjoint_left.mp d2 hc2
    have hdL : d ∉ L2 := Finset.disjoint_left.mp d2 hd2
    have hca : c ≠ a := fun h => ha2 (h ▸ hc2)
    have hda : d ≠ a := fun h => ha2 (h ▸ hd2)
    have hcg : c ≠ g := fun h => hgA2 (h ▸ hc2)
    have hdg : d ≠ g := fun h => hgA2 (h ▸ hd2)
    by_cases hc3 : c ∈ A3
    swap
    · left
      exact wok_S1 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 (by omega) (by omega) (by omega)
        d1 h13 a g c ha1 ha2 haL hg1 hg3 hc3 hc4 (Finset.mem_union_right _ hc2) hcL hca hcg
    by_cases hd3 : d ∈ A3
    swap
    · left
      exact wok_S1 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 (by omega) (by omega) (by omega)
        d1 h13 a g d ha1 ha2 haL hg1 hg3 hd3 hd4 (Finset.mem_union_right _ hd2) hdL hda hdg
    have h23 : A2 = A3 := Finset.eq_of_subset_of_card_le (by
      intro e he; rw [hA2e] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption) (by rw [hA2, hA3])
    by_cases hb4 : b ∈ A4
    swap
    · left
      exact wok_S1 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 (by omega) (by omega) (by omega)
        d1 h13 a g b ha1 ha2 haL hg1 hg3 hb3 hb4 (Finset.mem_union_left _ hb1) hbL
        (Ne.symm hab) hbg
    by_cases ha4 : a ∈ A4
    swap
    · left
      exact wok_S1 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 (by omega) (by omega) (by omega)
        d1 h13 b g a hb1 hb2 hbL hg1 hg3 ha3 ha4 (Finset.mem_union_left _ ha1) haL hab hag
    right; right
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [Finset.disjoint_left]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · rw [Finset.disjoint_left]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · exact Finset.eq_of_subset_of_card_le (by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption) (by rw [hA4, hA1])

/-! ## Main theorem with lists of size exactly 4 -/

theorem acl4 (n : ℕ) (hn : 6 ≤ n) (A L : ZMod n → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, (L i).card = 4) (hAL : ∀ i, Disjoint (A i) (L i))
    (h13 : Disjoint (A 1) (A 3)) (h24 : Disjoint (A 2) (A 4))
    (γ1 : C) (hγ1 : γ1 ∈ L 1) (hγ3 : γ1 ∈ L 3) (γ2 : C) (hγ2 : γ2 ∈ L 2) (hγ4 : γ2 ∈ L 4) :
    ∃ ce cf, Good n A L ce cf := by
  have hL' : ∀ i, 4 ≤ (L i).card := fun i => (hL i).ge
  rcases leftW (A 0) (A 1) (A 2) (A 3) (A 4) (L 1) (L 2) (L 3) (L 4) (hA _) (hA _) (hA _) (hA _)
    (hA _) (hL _) (hL _) (hL _) (hL _) (hAL _) (hAL _) h13 h24 γ1 hγ1 hγ3 with
    W | h12 | ⟨zl1, zl2, zl3, zl4⟩
  · exact acl_of_wok n hn A L hA hL' hAL W
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hA 2]; omega : 0 < (A 2).card)
    exact acl_rot1 n hn A L hA hL' hAL (wok_WT _ _ _ _ _ _ _ _ _ (hA _) (hA _) (hA _) (hA _)
      (hL' _) (hL' _) (hL' _) (hAL _) h12 x γ2 hx
      (fun h => Finset.disjoint_left.mp h13 (h12 ▸ hx) h) (Finset.disjoint_left.mp h24 hx)
      hγ2 hγ4)
  rcases leftW (A 5) (A 4) (A 3) (A 2) (A 1) (L 4) (L 3) (L 2) (L 1) (hA _) (hA _) (hA _) (hA _)
    (hA _) (hL _) (hL _) (hL _) (hL _) (hAL _) (hAL _) h24.symm h13.symm γ2 hγ4 hγ2 with
    W | h43 | ⟨zr1, zr2, zr3, zr4⟩
  · exact acl_ref n hn A L hA hL' hAL W
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hA 3]; omega : 0 < (A 3).card)
    exact acl_refrot1 n hn A L hA hL' hAL (wok_WT _ _ _ _ _ _ _ _ _ (hA _) (hA _) (hA _) (hA _)
      (hL' _) (hL' _) (hL' _) (hAL _) h43 x γ1 hx
      (fun h => Finset.disjoint_left.mp h24 h (h43 ▸ hx)) (Finset.disjoint_left.mp h13.symm hx)
      hγ3 hγ1)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hA 1]; omega : 0 < (A 1).card)
  by_cases hS5 : ∃ g ∈ L 1, g ∈ L 3 ∧ g ∉ L 2
  · obtain ⟨g, hg1, hg3, hg2⟩ := hS5
    exact acl_of_wok n hn A L hA hL' hAL (wok_S5 _ _ _ _ _ _ _ _ _ (hA _) (hA _) (hA _) (hA _)
      (hA _) (hL' _) (hL _) (hL' _) (hAL _) h13 x g hx (Finset.disjoint_left.mp zl1 hx)
      (Finset.disjoint_left.mp zl2 hx) (zl3 ▸ hx) hg1 hg3 hg2)
  have hy : x ∈ A 4 := zl3 ▸ hx
  by_cases hS5' : ∃ g ∈ L 4, g ∈ L 2 ∧ g ∉ L 3
  · obtain ⟨g, hg4, hg2, hg3⟩ := hS5'
    exact acl_ref n hn A L hA hL' hAL (wok_S5 _ _ _ _ _ _ _ _ _ (hA _) (hA _) (hA _) (hA _)
      (hA _) (hL' _) (hL _) (hL' _) (hAL _) h24.symm x g hy (Finset.disjoint_left.mp zr1 hy)
      (Finset.disjoint_left.mp zr2 hy) hx hg4 hg2 hg3)
  have hγ23 : γ2 ∈ L 3 := by
    by_contra h; exact hS5' ⟨γ2, hγ4, hγ2, h⟩
  exact acl_rot1 n hn A L hA hL' hAL (wok_WB _ _ _ _ _ _ _ _ _ (hA _) (hA _) (hA _) (hL _) (hL _)
    (hL' _) zl4 zl3 zl1 zl2 (zl3 ▸ zr2) (hAL _) (hAL _) γ2 hγ2 hγ23 hγ4)

/-! ## The abstract cyclic lemma -/

theorem acl (n : ℕ) (hn : 6 ≤ n) (A L : ZMod n → Finset (Fin 10))
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hAL : ∀ i, Disjoint (A i) (L i))
    (h13 : Disjoint (A 1) (A 3)) (h24 : Disjoint (A 2) (A 4))
    (hγ1 : ∃ γ ∈ L 1, γ ∈ L 3) (hγ2 : ∃ γ ∈ L 2, γ ∈ L 4) :
    ∃ ce cf : ZMod n → Fin 10, (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
      (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
        ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1)) := by
  obtain ⟨γ1, hγ1a, hγ1b⟩ := hγ1
  obtain ⟨γ2, hγ2a, hγ2b⟩ := hγ2
  let s : ZMod n → Finset C := fun i =>
    (L i).filter (fun c => (c = γ1 ∧ (i = 1 ∨ i = 3)) ∨ (c = γ2 ∧ (i = 2 ∨ i = 4)))
  have hs : ∀ i, (s i).card ≤ 4 := by
    intro i
    have : s i ⊆ {γ1, γ2} := by
      intro c hc
      simp only [s, Finset.mem_filter] at hc
      rcases hc.2 with h | h <;> simp [h.1]
    exact (Finset.card_le_card this).trans (Finset.card_le_two.trans (by norm_num))
  choose L' hsL' hL'L hL'c using fun i =>
    Finset.exists_subsuperset_card_eq (Finset.filter_subset _ (L i)) (hs i) (hL i)
  have mem : ∀ i c, c ∈ L i → ((c = γ1 ∧ (i = 1 ∨ i = 3)) ∨ (c = γ2 ∧ (i = 2 ∨ i = 4))) →
      c ∈ L' i := fun i c hc h => hsL' i (Finset.mem_filter.mpr ⟨hc, h⟩)
  obtain ⟨ce, cf, h1, h2, h3⟩ := acl4 n hn A L' hA hL'c
    (fun i => Finset.disjoint_of_subset_right (hL'L i) (hAL i)) h13 h24
    γ1 (mem 1 γ1 hγ1a (Or.inl ⟨rfl, Or.inl rfl⟩)) (mem 3 γ1 hγ1b (Or.inl ⟨rfl, Or.inr rfl⟩))
    γ2 (mem 2 γ2 hγ2a (Or.inr ⟨rfl, Or.inl rfl⟩)) (mem 4 γ2 hγ2b (Or.inr ⟨rfl, Or.inr rfl⟩))
  exact ⟨ce, cf, h1, fun i => hL'L i (h2 i), h3⟩

end QACL


namespace QACL
namespace K6
open Classical

abbrev C := Fin 10

theorem pick {L S : Finset C} (h : S.card < L.card) : ∃ c ∈ L, c ∉ S := by
  by_contra hc
  push Not at hc
  have := Finset.card_le_card (fun c hc' => hc c hc')
  omega

/-- The ACL conclusion. -/
def Good (n : ℕ) (A L : ZMod n → Finset C) (ce cf : ZMod n → C) : Prop :=
  (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
    (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
      ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1))

/-! ## Counting helpers -/

theorem pickc {L S : Finset C} {m : ℕ} (hS : S.card ≤ m) (hL : m < L.card) : ∃ c ∈ L, c ∉ S :=
  pick (lt_of_le_of_lt hS hL)

theorem card_le5 (a b c d e : C) : ({a, b, c, d, e} : Finset C).card ≤ 5 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_four)

theorem card_le6 (a b c d e f : C) : ({a, b, c, d, e, f} : Finset C).card ≤ 6 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_le5 _ _ _ _ _))

theorem card_le7 (a b c d e f g : C) : ({a, b, c, d, e, f, g} : Finset C).card ≤ 7 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_le6 _ _ _ _ _ _))

theorem cE (X Y : Finset C) (hX : X.card = 2) (hY : Y.card = 2) : 6 ≤ (X ∪ Y)ᶜ.card := by
  rw [Finset.card_compl, Fintype.card_fin]
  have := Finset.card_union_le X Y
  omega

theorem cE8 (X : Finset C) (hX : X.card = 2) : 8 ≤ (X ∪ X)ᶜ.card := by
  rw [Finset.union_self, Finset.card_compl, Fintype.card_fin]
  omega

theorem cE7 (X Y : Finset C) (hX : X.card = 2) (hY : Y.card = 2) (y : C) (hy1 : y ∈ X)
    (hy2 : y ∈ Y) : 7 ≤ (X ∪ Y)ᶜ.card := by
  rw [Finset.card_compl, Fintype.card_fin]
  have h1 := Finset.card_union_add_card_inter X Y
  have h2 : 1 ≤ (X ∩ Y).card := Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hy1, hy2⟩⟩
  omega



/-! ## Chord-aware window property for the six-cycle -/

/-- `k1`: chord `f1 ~ f4`; `k2`: chord `f2 ~ f5` (`s` is the colour of `f5`, chosen by the
strategy from the options `O`). -/
def WOKK (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C) : Prop :=
  ∃ e3 f3 e4 f4 : C, e3 ∉ A2 ∧ e3 ∉ A3 ∧ f3 ∈ L3 ∧ e4 ∉ A3 ∧ e4 ∉ A4 ∧ f4 ∈ L4 ∧
    e3 ≠ f3 ∧ e3 ≠ e4 ∧ e3 ≠ f4 ∧ f3 ≠ e4 ∧ f3 ≠ f4 ∧ e4 ≠ f4 ∧
    ∀ (r : C) (O : Finset C), r ≠ e3 → r ≠ e4 → r ≠ f3 → r ≠ f4 → r ∉ O → e4 ∉ O → f4 ∉ O →
      (k2 → 2 ≤ O.card) → O.Nonempty →
      ∃ s ∈ O, ∀ p q : C, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → p ∉ A0 → q ∉ A0 →
        p ≠ e4 → p ≠ f4 →
        ∃ e1 f1 e2 f2 : C, e1 ∉ A0 ∧ e1 ∉ A1 ∧ f1 ∈ L1 ∧ e2 ∉ A1 ∧ e2 ∉ A2 ∧ f2 ∈ L2 ∧
          e1 ≠ f1 ∧ e1 ≠ e2 ∧ e1 ≠ f2 ∧ f1 ≠ e2 ∧ f1 ≠ f2 ∧ e2 ≠ f2 ∧
          e1 ≠ p ∧ e1 ≠ q ∧ e1 ≠ r ∧ e1 ≠ s ∧ f1 ≠ p ∧ f1 ≠ q ∧ e2 ≠ p ∧ e2 ≠ q ∧
          e1 ≠ e3 ∧ f1 ≠ e3 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e2 ≠ f3 ∧ f2 ≠ e3 ∧ f2 ≠ e4 ∧ f2 ≠ f3 ∧
          (k1 → f1 ≠ f4) ∧ (k2 → f2 ≠ s)

theorem aclk6_of_wokk (K : ZMod 6 → Prop) (hKs : ∀ i, K i → K (i + 3))
    (A L : ZMod 6 → Finset C) (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card)
    (hLK : ∀ i, K i → 5 ≤ (L i).card) (hAL : ∀ i, Disjoint (A i) (L i))
    (W : WOKK (K 1) (K 2) (A 0) (A 1) (A 2) (A 3) (A 4) (L 1) (L 2) (L 3) (L 4)) :
    ∃ ce cf, Good 6 A L ce cf ∧ ∀ i, K i → cf i ≠ cf (i + 3) := by
  obtain ⟨e3, f3, e4, f4, he3a, he3b, hf3, he4a, he4b, hf4, q1, q2, q3, q4, q5, q6, hF⟩ := W
  have hE5 := cE (A 4) (A 5) (hA _) (hA _)
  have hE0 := cE (A 5) (A 0) (hA _) (hA _)
  obtain ⟨r, hr, hr'⟩ := pickc (L := (A 4 ∪ A 5)ᶜ) (S := {e3, e4, f3, f4}) Finset.card_le_four
    (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hr hr'
  obtain ⟨hr4, hr5⟩ := hr
  obtain ⟨r1, r2, r3, r4⟩ := hr'
  have h25 : K 2 → K 5 := fun h => hKs 2 h
  have h52 : K 5 → K 2 := fun h => hKs 5 h
  have hO : (L 5).card - 3 ≤ (L 5 \ {f4, e4, r}).card :=
    le_trans (Nat.sub_le_sub_left Finset.card_le_three _) (Finset.le_card_sdiff _ _)
  have hOK : K 2 → 2 ≤ (L 5 \ {f4, e4, r}).card := fun h => by
    have := hLK 5 (h25 h); omega
  have hON : (L 5 \ {f4, e4, r}).Nonempty := Finset.card_pos.mp (by have := hL 5; omega)
  obtain ⟨s, hsO, hF2⟩ := hF r (L 5 \ {f4, e4, r}) r1 r2 r3 r4 (by simp) (by simp) (by simp)
    hOK hON
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hsO
  obtain ⟨hs5, s1, s2, s3⟩ := hsO
  obtain ⟨p, hp, hp'⟩ := pickc (L := (A 5 ∪ A 0)ᶜ) (S := {e4, r, f4, s}) Finset.card_le_four
    (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hp hp'
  obtain ⟨hp5, hp0⟩ := hp
  obtain ⟨p1, p2, p3, p4⟩ := hp'
  obtain ⟨q, hq0, hq1, hq2, hq3, hq4⟩ : ∃ q ∈ L 0, q ≠ s ∧ q ≠ r ∧ q ≠ p ∧ (K 0 → q ≠ f3) := by
    by_cases hK0 : K 0
    · obtain ⟨q, hq, hq'⟩ := pickc (L := L 0) (S := {s, r, p, f3}) Finset.card_le_four
        (by have := hLK 0 hK0; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      exact ⟨q, hq, hq'.1, hq'.2.1, hq'.2.2.1, fun _ => hq'.2.2.2⟩
    · obtain ⟨q, hq, hq'⟩ := pickc (L := L 0) (S := {s, r, p}) Finset.card_le_three
        (by have := hL 0; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      exact ⟨q, hq, hq'.1, hq'.2.1, hq'.2.2, fun h => absurd h hK0⟩
  have hqA : q ∉ A 0 := fun h => Finset.disjoint_left.mp (hAL 0) h hq0
  obtain ⟨e1, f1, e2, f2, m1a, m1b, m2, m3a, m3b, m4, k1, k2, k3, k4, k5, k6,
    t1, t2, t3, t4, t5, t6, t7, t8, w1, w2, w3, w4, w5, w6, w7, w8, c1, c2⟩ :=
    hF2 p q (fun h => hq3 h.symm) p2 p4 hq2 hq1 hp0 hqA p1 p3
  refine ⟨![p, e1, e2, e3, e4, r], ![q, f1, f2, f3, f4, s], ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hp5, hp0⟩
    · exact ⟨m1a, m1b⟩
    · exact ⟨m3a, m3b⟩
    · exact ⟨he3a, he3b⟩
    · exact ⟨he4a, he4b⟩
    · exact ⟨hr4, hr5⟩
  · intro i
    fin_cases i
    · exact hq0
    · exact m2
    · exact m4
    · exact hf3
    · exact hf4
    · exact hs5
  · intro i
    fin_cases i
    all_goals
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first | assumption | exact Ne.symm ‹_›
  · intro i hK
    fin_cases i
    · exact hq4 hK
    · exact c1 hK
    · exact c2 hK
    · exact Ne.symm (hq4 (hKs 3 hK))
    · exact Ne.symm (c1 (hKs 4 hK))
    · exact Ne.symm (c2 (hKs 5 hK))

/-! ## Helpers for the chord-aware strategies -/

theorem shr (k : Prop) (L : Finset C) (z : C) (h4 : 4 ≤ L.card) (hk : k → 5 ≤ L.card) :
    ∃ L' : Finset C, L' ⊆ L ∧ 4 ≤ L'.card ∧ (k → z ∉ L') ∧ ∀ w ∈ L, w ≠ z → w ∈ L' := by
  by_cases h : k
  · refine ⟨L.erase z, Finset.erase_subset _ _, ?_, fun _ => Finset.notMem_erase _ _,
      fun w hw hwz => Finset.mem_erase.mpr ⟨hwz, hw⟩⟩
    have := Finset.pred_card_le_card_erase (s := L) (a := z)
    have := hk h
    omega
  · exact ⟨L, subset_rfl, h4, fun hk' => absurd hk' h, fun w hw _ => hw⟩

theorem pickO (k : Prop) (O : Finset C) (hne : O.Nonempty) (hk : k → 2 ≤ O.card) (x : C) :
    ∃ s ∈ O, k → s ≠ x := by
  by_cases h : k
  · obtain ⟨s, hs, hs'⟩ := pickc (L := O) (S := {x}) (Finset.card_singleton x).le
      (by have := hk h; omega)
    exact ⟨s, hs, fun _ h' => hs' (by simp [h'])⟩
  · obtain ⟨s, hs⟩ := hne
    exact ⟨s, hs, fun h' => absurd h' h⟩

theorem sdr3 (X Y Z : Finset C) (hX : 1 ≤ X.card) (hY : 2 ≤ Y.card) (hZ : 2 ≤ Z.card)
    (hU : 3 ≤ (X ∪ Y ∪ Z).card) :
    ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  obtain ⟨b, hb, hb'⟩ := pickc (L := Y) (S := {a}) (Finset.card_singleton a).le (by omega)
  simp only [Finset.mem_singleton] at hb'
  by_cases hc : ∃ c ∈ Z, c ≠ a ∧ c ≠ b
  · obtain ⟨c, hc, hca, hcb⟩ := hc
    exact ⟨a, ha, b, hb, c, hc, Ne.symm hb', Ne.symm hca, Ne.symm hcb⟩
  push Not at hc
  have hZs : Z ⊆ {a, b} := fun c hc' => by
    by_cases h : c = a
    · simp [h]
    · simp [hc c hc' h]
  have hZe : Z = {a, b} := Finset.eq_of_subset_of_card_le hZs
    (le_trans (Finset.card_le_two) hZ)
  -- every b' ∈ Y \ {a} equals b, else we are done
  by_cases hb2 : ∃ b' ∈ Y, b' ≠ a ∧ b' ≠ b
  · obtain ⟨b', hb'Y, hb'a, hb'b⟩ := hb2
    exact ⟨a, ha, b', hb'Y, b, by rw [hZe]; simp, Ne.symm hb'a, Ne.symm hb', hb'b⟩
  push Not at hb2
  have hYs : Y ⊆ {a, b} := fun c hc' => by
    by_cases h : c = a
    · simp [h]
    · simp [hb2 c hc' h]
  obtain ⟨a', ha', ha''⟩ := pickc (L := X ∪ Y ∪ Z) (S := {a, b}) Finset.card_le_two (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha''
  have ha'X : a' ∈ X := by
    rcases Finset.mem_union.mp ha' with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact h
      · have := hYs h; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h <;> simp_all
    · rw [hZe] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h <;> simp_all
  have haY : a ∈ Y := by
    by_contra h
    have : Y ⊆ {b} := fun c hc' => by
      have := hYs hc'; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact absurd hc' h
      · simp
    have := Finset.card_le_card this
    simp at this
    omega
  exact ⟨a', ha'X, a, haY, b, by rw [hZe]; simp, ha''.1, ha''.2, Ne.symm hb'⟩

theorem sd3 (L : Finset C) (u v w : C) (hu : u ∉ L) : L \ {v, w} ⊆ L \ {u, v, w} := by
  intro z hz
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at *
  exact ⟨hz.1, fun h => hu (h ▸ hz.1), hz.2.1, hz.2.2⟩

def WOK (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C) : Prop :=
  ∃ e3 f3 e4 f4 : C, e3 ∉ A2 ∧ e3 ∉ A3 ∧ f3 ∈ L3 ∧ e4 ∉ A3 ∧ e4 ∉ A4 ∧ f4 ∈ L4 ∧
    e3 ≠ f3 ∧ e3 ≠ e4 ∧ e3 ≠ f4 ∧ f3 ≠ e4 ∧ f3 ≠ f4 ∧ e4 ≠ f4 ∧
    ∀ p q r s : C, p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s → p ∉ A0 → q ∉ A0 →
      ∃ e1 f1 e2 f2 : C, e1 ∉ A0 ∧ e1 ∉ A1 ∧ f1 ∈ L1 ∧ e2 ∉ A1 ∧ e2 ∉ A2 ∧ f2 ∈ L2 ∧
        e1 ≠ f1 ∧ e1 ≠ e2 ∧ e1 ≠ f2 ∧ f1 ≠ e2 ∧ f1 ≠ f2 ∧ e2 ≠ f2 ∧
        e1 ≠ p ∧ e1 ≠ q ∧ e1 ≠ r ∧ e1 ≠ s ∧ f1 ≠ p ∧ f1 ≠ q ∧ e2 ≠ p ∧ e2 ≠ q ∧
        e1 ≠ e3 ∧ f1 ≠ e3 ∧ e2 ≠ e3 ∧ e2 ≠ e4 ∧ e2 ≠ f3 ∧ f2 ≠ e3 ∧ f2 ≠ e4 ∧ f2 ≠ f3


theorem wok_WB (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA4 : A4.card = 2)
    (hL1 : L1.card = 4) (hL2 : L2.card = 4) (hL4 : 4 ≤ L4.card)
    (h12 : A1 = A2) (h03 : A0 = A3)
    (d01 : Disjoint A0 A1) (d0L1 : Disjoint A0 L1) (d0L2 : Disjoint A0 L2)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2)
    (g : C) (hg1 : g ∈ L1) (hg2 : g ∈ L2) (hg3 : g ∈ L3) :
    WOK A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  subst h12 h03
  have hW := cE A0 A1 hA0 hA1
  have hE4 := cE A0 A4 hA0 hA4
  have hgA0 : g ∉ A0 := fun h => Finset.disjoint_left.mp d0L1 h hg1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  obtain ⟨c3, hc3W, hc3L1, hc3⟩ : ∃ c3 ∈ (A0 ∪ A1)ᶜ, c3 ∉ L1 ∧
      (c3 ∉ L2 ∨ ∀ c ∈ (A0 ∪ A1)ᶜ, c ∈ L1 ∨ c ∈ L2) := by
    by_cases hex : ∃ c ∈ (A0 ∪ A1)ᶜ, c ∉ L1 ∧ c ∉ L2
    · obtain ⟨c, hc, h1, h2⟩ := hex
      exact ⟨c, hc, h1, Or.inl h2⟩
    · push Not at hex
      obtain ⟨c, hc, hc'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := L1) le_rfl (by omega)
      refine ⟨c, hc, hc', Or.inr ?_⟩
      intro c' hc'
      by_cases h : c' ∈ L1
      · exact Or.inl h
      · exact Or.inr (hex c' hc' h)
  obtain ⟨c4, hc4, hc4'⟩ := pickc (L := (A0 ∪ A4)ᶜ) (S := insert c3 L2) (Finset.card_insert_le _ _)
    (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {c3, g, c4}) Finset.card_le_three (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
  have hxA1 : x ∉ A1 := Finset.disjoint_left.mp d01 hx
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d0L1 hx
  have hxL2 : x ∉ L2 := Finset.disjoint_left.mp d0L2 hx
  have hW' := hc3W
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc3W hc4 hc4' hf4'
  casesm* _ ∧ _
  refine ⟨c3, g, c4, f4, ‹_›, ‹_›, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro p q r s hpq hrs hpr hps hqr hqs hp0 hq0
  have hxp : x ≠ p := fun h => hp0 (h ▸ hx)
  have hxq : x ≠ q := fun h => hq0 (h ▸ hx)
  by_cases hgpq : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, c3})
      (card_le5 _ _ _ _ _) (by omega)
    rcases hc3 with hc3 | hcov
    · obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, e1, f1}) Finset.card_le_three
        (by omega)
      refine ⟨e1, f1, x, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union, Finset.mem_sdiff] at *
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      all_goals rcases hgpq with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · have hU : 6 ≤ (L1 ∪ L2).card := le_trans hW (Finset.card_le_card (fun c hc => by
        rcases hcov c hc with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h))
      have k1 := Finset.card_union_add_card_inter L1 L2
      have k2 := Finset.card_sdiff_add_card_inter L2 L1
      rw [Finset.inter_comm] at k2
      by_cases hf : ∃ f2 ∈ L2, f2 ∉ L1 ∧ f2 ≠ c3 ∧ f2 ≠ e1
      · obtain ⟨f2, hf2, hf2a, hf2b, hf2c⟩ := hf
        obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three
          (by omega)
        refine ⟨e1, f1, x, f2, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
          Finset.mem_union, Finset.mem_sdiff] at *
        casesm* _ ∧ _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
        all_goals rcases hgpq with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      · push Not at hf
        have he1L1 : e1 ∉ L1 := by
          intro he1L1
          have hsub : L2 \ L1 ⊆ {c3} := by
            intro c hc
            rw [Finset.mem_sdiff] at hc
            have := hf c hc.1 hc.2
            by_cases hcc : c = c3
            · simp [hcc]
            · exact absurd (this hcc ▸ he1L1) hc.2
          have := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at this
          omega
        obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, c3, e1}) Finset.card_le_three
          (by omega)
        obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, f2}) Finset.card_le_three
          (by omega)
        refine ⟨e1, f1, x, f2, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
          Finset.mem_union, Finset.mem_sdiff] at *
        casesm* _ ∧ _
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
        all_goals rcases hgpq with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · simp only [not_or] at hgpq
    by_cases hgrs : g = r ∨ g = s
    · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, c3})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, c3, e1}) Finset.card_le_three
        (by omega)
      refine ⟨e1, g, x, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union, Finset.mem_sdiff] at *
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      all_goals rcases hgrs with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · simp only [not_or] at hgrs
      obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, g}) Finset.card_le_three (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {g, c3, f1}) Finset.card_le_three
        (by omega)
      refine ⟨g, f1, x, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union, Finset.mem_sdiff] at *
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

theorem wokk_of_wok (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C) (n1 : ¬k1)
    (n2 : ¬k2) (W : WOK A0 A1 A2 A3 A4 L1 L2 L3 L4) : WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  obtain ⟨e3, f3, e4, f4, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hF⟩ := W
  refine ⟨e3, f3, e4, f4, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_⟩
  intro r O _ _ _ _ hrO _ _ _ hOn
  obtain ⟨s, hsO⟩ := hOn
  refine ⟨s, hsO, ?_⟩
  intro p q hpq hpr hps hqr hqs hp0 hq0 _ _
  obtain ⟨e1, f1, e2, f2, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28⟩ :=
    hF p q r s hpq (fun h => hrO (h ▸ hsO)) hpr hps hqr hqs hp0 hq0
  exact ⟨e1, f1, e2, f2, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
    x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, fun h => absurd h n1,
    fun h => absurd h n2⟩

/-! ## Chord-aware strategies -/

theorem wokk_S1 (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (hk1 : k1 → 5 ≤ L1.card) (hk2 : k2 → 5 ≤ L2.card)
    (d1 : Disjoint A1 L1) (h13 : Disjoint A1 A3)
    (a g c : C) (ha1 : a ∈ A1) (ha2 : a ∉ A2) (haL2 : a ∉ L2) (hg1 : g ∈ L1) (hg3 : g ∈ L3)
    (hc3 : c ∉ A3) (hc4 : c ∉ A4) (hcA : c ∈ A1 ∪ A2) (hcL2 : c ∉ L2) (hca : c ≠ a)
    (hcg : c ≠ g) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have ha3 : a ∉ A3 := Finset.disjoint_left.mp h13 ha1
  have haL1 : a ∉ L1 := Finset.disjoint_left.mp d1 ha1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE A1 A2 hA1 hA2
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {a, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf4'
  casesm* _ ∧ _
  refine ⟨a, g, c, f4, ha2, ha3, hg3, hc3, hc4, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
  obtain ⟨s, hsO⟩ := hOn
  have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
  have hsf4 : s ≠ f4 := fun h => hf4O (h ▸ hsO)
  refine ⟨s, hsO, ?_⟩
  intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
  obtain ⟨L1', hL1s, hL1c, hL1z, -⟩ := shr k1 L1 f4 hL1 hk1
  obtain ⟨L2', hL2s, hL2c, hL2z, -⟩ := shr k2 L2 s hL2 hk2
  by_cases hg : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1') (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2') (S := {g, e1, f1}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, e1, f1, f2}) (card_le5 _ _ _ _ _)
      (by omega)
    have c1 : k1 → f1 ≠ f4 := fun hk h => hL1z hk (h ▸ hf1)
    have c2 : k2 → f2 ≠ s := fun hk h => hL2z hk (h ▸ hf2)
    have hf1L := hL1s hf1
    have hf2L := hL2s hf2
    clear hL1z hL2z hL1s hL2s hf1 hf2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf1' hf2' he2 he2' hcA
    casesm* _ ∧ _
    refine ⟨e1, f1, e2, f2, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · simp only [not_or] at hg
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, g, e1}) Finset.card_le_four
      (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2') (S := {g, e1, e2}) Finset.card_le_three (by omega)
    have c2 : k2 → f2 ≠ s := fun hk h => hL2z hk (h ▸ hf2)
    have hf2L := hL2s hf2
    clear hL1z hL2z hL1s hL2s hf2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf2' he2 he2' hcA
    casesm* _ ∧ _
    refine ⟨e1, g, e2, f2, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

theorem wokk_S1b (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (hk1 : k1 → 5 ≤ L1.card) (hk2 : k2 → 5 ≤ L2.card)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2) (h13 : Disjoint A1 A3)
    (a g : C) (ha1 : a ∈ A1) (ha2 : a ∉ A2) (haL2 : a ∉ L2) (hg1 : g ∈ L1) (hg3 : g ∈ L3)
    (hgA2 : g ∈ A2) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have ha3 : a ∉ A3 := Finset.disjoint_left.mp h13 ha1
  have haL1 : a ∉ L1 := Finset.disjoint_left.mp d1 ha1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hgL2 : g ∉ L2 := Finset.disjoint_left.mp d2 hgA2
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE A1 A2 hA1 hA2
  have hE4 := cE A3 A4 hA3 hA4
  obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := {a, g}) Finset.card_le_two (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {a, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc hc' hf4'
  casesm* _ ∧ _
  refine ⟨a, g, c, f4, ha2, ha3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
  obtain ⟨s, hsO⟩ := hOn
  have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
  have hsf4 : s ≠ f4 := fun h => hf4O (h ▸ hsO)
  refine ⟨s, hsO, ?_⟩
  intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
  obtain ⟨L1', hL1s, hL1c, hL1z, -⟩ := shr k1 L1 f4 hL1 hk1
  obtain ⟨L2', hL2s, hL2c, hL2z, -⟩ := shr k2 L2 s hL2 hk2
  by_cases hg : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1') (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2') (S := {c, e1, f1}) Finset.card_le_three (by omega)
    have c1 : k1 → f1 ≠ f4 := fun hk h => hL1z hk (h ▸ hf1)
    have c2 : k2 → f2 ≠ s := fun hk h => hL2z hk (h ▸ hf2)
    have hf1L := hL1s hf1
    have hf2L := hL2s hf2
    clear hL1z hL2z hL1s hL2s hf1 hf2
    rcases hg with rfl | rfl
    · obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {q, c, e1, f1, f2})
        (card_le5 _ _ _ _ _) (by omega)
      refine ⟨e1, f1, e2, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at he1 he1' hf1' hf2' he2 he2'
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, c, e1, f1, f2})
        (card_le5 _ _ _ _ _) (by omega)
      refine ⟨e1, f1, e2, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at he1 he1' hf1' hf2' he2 he2'
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · simp only [not_or] at hg
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, e1}) Finset.card_le_four
      (by omega)
    obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2') (S := {c, e1, e2}) Finset.card_le_three (by omega)
    have c2 : k2 → f2 ≠ s := fun hk h => hL2z hk (h ▸ hf2)
    have hf2L := hL2s hf2
    clear hL1z hL2z hL1s hL2s hf2
    refine ⟨e1, g, e2, f2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf2' he2 he2'
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

theorem wokk_S2 (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (hk1 : k1 → 5 ≤ L1.card)
    (d1 : Disjoint A1 L1) (h13 : Disjoint A1 A3)
    (x y g : C) (hx1 : x ∈ A1) (hy1 : y ∈ A1) (hxy : x ≠ y) (hxL2 : x ∈ L2) (hy2 : y ∉ A2)
    (hg1 : g ∈ L1) (hg3 : g ∈ L3) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have hy3 : y ∉ A3 := Finset.disjoint_left.mp h13 hy1
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d1 hx1
  have hyL1 : y ∉ L1 := Finset.disjoint_left.mp d1 hy1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE A1 A2 hA1 hA2
  have hE4 := cE A3 A4 hA3 hA4
  obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := {x, y, g}) Finset.card_le_three (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {y, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc hc' hf4'
  casesm* _ ∧ _
  refine ⟨y, g, c, f4, hy2, hy3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
  obtain ⟨s, hsO, hsx⟩ := pickO k2 O hOn hOk x
  have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
  have hsf4 : s ≠ f4 := fun h => hf4O (h ▸ hsO)
  have c2 : k2 → x ≠ s := fun hk => Ne.symm (hsx hk)
  refine ⟨s, hsO, ?_⟩
  intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
  obtain ⟨L1', hL1s, hL1c, hL1z, -⟩ := shr k1 L1 f4 hL1 hk1
  by_cases hg : g = p ∨ g = q
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1') (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, e1, f1})
      (card_le5 _ _ _ _ _) (by omega)
    have c1 : k1 → f1 ≠ f4 := fun hk h => hL1z hk (h ▸ hf1)
    have hf1L := hL1s hf1
    clear hL1z hL1s hf1 hsx
    refine ⟨e1, f1, e2, x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf1' he2 he2'
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, g, e1, c})
      (card_le5 _ _ _ _ _) (by omega)
    clear hL1z hL1s hsx
    refine ⟨e1, g, e2, x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' he2 he2' hg
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

theorem wokk_WT (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2) (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (hk1 : k1 → 5 ≤ L1.card) (hk2 : k2 → 5 ≤ L2.card)
    (d1 : Disjoint A1 L1) (h01 : A0 = A1)
    (x g : C) (hx1 : x ∈ A1) (hx2 : x ∉ A2) (hx3 : x ∉ A3) (hg1 : g ∈ L1) (hg3 : g ∈ L3) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  subst h01
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d1 hx1
  have hgA1 : g ∉ A0 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hE1 := cE8 A0 hA1
  have hE2 := cE A0 A2 hA1 hA2
  have hE4 := cE A3 A4 hA3 hA4
  obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := {x, g}) Finset.card_le_two (by omega)
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {x, g, c}) Finset.card_le_three (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc hc' hf4'
  casesm* _ ∧ _
  refine ⟨x, g, c, f4, hx2, hx3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
  obtain ⟨s, hsO⟩ := hOn
  have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
  have hsf4 : s ≠ f4 := fun h => hf4O (h ▸ hsO)
  refine ⟨s, hsO, ?_⟩
  intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
  obtain ⟨L1', hL1s, hL1c, hL1z, -⟩ := shr k1 L1 f4 hL1 hk1
  obtain ⟨L2', hL2s, hL2c, hL2z, -⟩ := shr k2 L2 s hL2 hk2
  obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2') (S := {g, x, c}) Finset.card_le_three (by omega)
  have c2 : k2 → f2 ≠ s := fun hk h => hL2z hk (h ▸ hf2)
  have hf2L := hL2s hf2
  by_cases hg : g = p ∨ g = q
  · obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1') (S := {p, q, f2}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A0 ∪ A2)ᶜ) (S := {p, q, c, f2, f1})
      (card_le5 _ _ _ _ _) (by omega)
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A0)ᶜ) (S := {p, q, r, s, f1, f2, e2})
      (card_le7 _ _ _ _ _ _ _) (by omega)
    have c1 : k1 → f1 ≠ f4 := fun hk h => hL1z hk (h ▸ hf1)
    have hf1L := hL1s hf1
    clear hL1z hL2z hL1s hL2s hf1 hf2
    refine ⟨e1, f1, e2, f2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf1' hf2' he2 he2'
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · obtain ⟨e2, he2, he2'⟩ := pickc (L := (A0 ∪ A2)ᶜ) (S := {p, q, c, g, f2})
      (card_le5 _ _ _ _ _) (by omega)
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A0)ᶜ) (S := {p, q, r, s, g, f2, e2})
      (card_le7 _ _ _ _ _ _ _) (by omega)
    clear hL1z hL2z hL1s hL2s hf2
    refine ⟨e1, g, e2, f2, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf2' he2 he2' hg
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

theorem wokk_S4 (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hL1 : 4 ≤ L1.card) (hL3 : 4 ≤ L3.card) (hL4 : 4 ≤ L4.card)
    (hk1 : k1 → 5 ≤ L1.card)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2) (h13 : Disjoint A1 A3) (h24 : Disjoint A2 A4)
    (x y : C) (hx1 : x ∈ A1) (hy1 : y ∈ A1) (hy2 : y ∈ A2) (hxy : x ≠ y) (hxL2 : x ∈ L2)
    (γ : C) (hγ2 : γ ∈ L2) (hγ4 : γ ∈ L4) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have hy3 : y ∉ A3 := Finset.disjoint_left.mp h13 hy1
  have hy4 : y ∉ A4 := Finset.disjoint_left.mp h24 hy2
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d1 hx1
  have hyL1 : y ∉ L1 := Finset.disjoint_left.mp d1 hy1
  have hx2 : x ∉ A2 := fun h => Finset.disjoint_left.mp d2 h hxL2
  have hx3 : x ∉ A3 := Finset.disjoint_left.mp h13 hx1
  have hyγ : y ≠ γ := fun h => Finset.disjoint_left.mp d2 hy2 (h ▸ hγ2)
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE7 A1 A2 hA1 hA2 y hy1 hy2
  have hE3 := cE A2 A3 hA2 hA3
  by_cases hL1c : L1.card ≤ 4
  · have nk1 : ¬k1 := fun h => by have := hk1 h; omega
    obtain ⟨c, hc, hc'⟩ := pickc (L := (A2 ∪ A3)ᶜ) (S := insert x L1) (Finset.card_insert_le _ _)
      (by omega)
    obtain ⟨f3, hf3, hf3'⟩ := pickc (L := L3) (S := {x, y, c}) Finset.card_le_three (by omega)
    obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {c, f3, y}) Finset.card_le_three (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at hc hc' hf3' hf4'
    casesm* _ ∧ _
    refine ⟨c, f3, y, f4, ‹_›, ‹_›, hf3, hy3, hy4, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
    obtain ⟨s, hsO, hsx⟩ := pickO k2 O hOn hOk x
    have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
    have c2 : k2 → x ≠ s := fun hk => Ne.symm (hsx hk)
    refine ⟨s, hsO, ?_⟩
    intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
    obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, c}) (card_le5 _ _ _ _ _)
      (by omega)
    obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1}) Finset.card_le_three (by omega)
    obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, f3, e1, f1})
      (card_le6 _ _ _ _ _ _) (by omega)
    have c1 : k1 → f1 ≠ f4 := fun h => absurd h nk1
    clear hsx
    refine ⟨e1, f1, e2, x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at he1 he1' hf1' he2 he2'
    casesm* _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · by_cases hxL4 : x ∈ L4
    · obtain ⟨c, hc, hc'⟩ := pickc (L := (A2 ∪ A3)ᶜ) (S := {x}) (Finset.card_singleton x).le
        (by omega)
      obtain ⟨f3, hf3, hf3'⟩ := pickc (L := L3) (S := {x, y, c}) Finset.card_le_three (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at hc hc' hf3'
      casesm* _ ∧ _
      refine ⟨c, f3, y, x, ‹_›, ‹_›, hf3, hy3, hy4, hxL4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
      obtain ⟨s, hsO⟩ := hOn
      have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
      have hsx : s ≠ x := fun h => hf4O (h ▸ hsO)
      refine ⟨s, hsO, ?_⟩
      intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
      obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, c})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1, c}) Finset.card_le_four
        (by omega)
      obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, f3, e1, f1})
        (card_le6 _ _ _ _ _ _) (by omega)
      have c1 : k1 → f1 ≠ x := fun _ h => hxL1 (h ▸ hf1)
      refine ⟨e1, f1, e2, x, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at he1 he1' hf1' he2 he2'
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · have hxγ : x ≠ γ := fun h => hxL4 (h ▸ hγ4)
      obtain ⟨f3, hf3, hf3'⟩ := pickc (L := L3) (S := {x, y, γ}) Finset.card_le_three (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf3'
      casesm* _ ∧ _
      refine ⟨x, f3, y, γ, hx2, hx3, hf3, hy3, hy4, hγ4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
      obtain ⟨s, hsO⟩ := hOn
      have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
      have hsγ : s ≠ γ := fun h => hf4O (h ▸ hsO)
      refine ⟨s, hsO, ?_⟩
      intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
      obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, γ})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1) (S := {p, q, e1, γ}) Finset.card_le_four
        (by omega)
      obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, f3, e1, f1, γ})
        (card_le6 _ _ _ _ _ _) (by omega)
      refine ⟨e1, f1, e2, γ, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at he1 he1' hf1' he2 he2'
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

theorem wokk_S5 (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (hk1 : k1 → 5 ≤ L1.card) (hk2 : k2 → 5 ≤ L2.card)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2) (d12 : Disjoint A1 L2) (h13 : Disjoint A1 A3)
    (x g : C) (hx1 : x ∈ A1) (hx2 : x ∉ A2) (hx4 : x ∈ A4)
    (hg1 : g ∈ L1) (hg3 : g ∈ L3) (hgL2 : g ∉ L2) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  have hx3 : x ∉ A3 := Finset.disjoint_left.mp h13 hx1
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d1 hx1
  have hxL2 : x ∉ L2 := Finset.disjoint_left.mp d12 hx1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hE1 := cE A0 A1 hA0 hA1
  have hE2 := cE A1 A2 hA1 hA2
  have hE4 := cE A3 A4 hA3 hA4
  by_cases h5 : 5 ≤ L2.card
  · obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := {g}) (Finset.card_singleton g).le
      (by omega)
    obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {x, g, c}) Finset.card_le_three (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at hc hc' hf4'
    casesm* _ ∧ _
    refine ⟨x, g, c, f4, hx2, hx3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
    obtain ⟨s, hsO⟩ := hOn
    have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
    have hsf4 : s ≠ f4 := fun h => hf4O (h ▸ hsO)
    refine ⟨s, hsO, ?_⟩
    intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
    obtain ⟨L1', hL1s, hL1c, hL1z, -⟩ := shr k1 L1 f4 hL1 hk1
    by_cases hg : g = p ∨ g = q
    · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
        (by omega)
      obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1') (S := {p, q, e1}) Finset.card_le_three
        (by omega)
      have c1 : k1 → f1 ≠ f4 := fun hk h => hL1z hk (h ▸ hf1)
      have hf1L := hL1s hf1
      clear hL1z hL1s hf1
      have hT : 2 ≤ (L2 \ {c, e1, f1}).card := by
        have := Finset.le_card_sdiff {c, e1, f1} L2
        have := Finset.card_le_three (a := c) (b := e1) (c := f1)
        omega
      have mT : ∀ t ∈ L2 \ {c, e1, f1}, t ∈ L2 ∧ t ≠ c ∧ t ≠ e1 ∧ t ≠ f1 ∧ t ∉ A1 ∧ t ∉ A2 ∧
          t ≠ g ∧ t ≠ x := by
        intro t ht
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, fun h => Finset.disjoint_left.mp d12 h ht.1,
          fun h => Finset.disjoint_left.mp d2 h ht.1, fun h => hgL2 (h ▸ ht.1),
          fun h => hxL2 (h ▸ ht.1)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at he1 he1' hf1'
      casesm* _ ∧ _
      rcases hg with rfl | rfl
      · by_cases hqT : q ∈ L2 \ {c, e1, f1}
        · obtain ⟨e2, he2, he2'⟩ := pickc (L := L2 \ {c, e1, f1}) (S := {q})
            (Finset.card_singleton q).le (by omega)
          obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := mT e2 he2
          obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := mT q hqT
          simp only [Finset.mem_singleton] at he2'
          refine ⟨e1, f1, e2, q, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
        · obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2 \ {c, e1, f1}) (S := {s})
            (Finset.card_singleton s).le (by omega)
          obtain ⟨e2, he2, he2'⟩ := pickc (L := L2 \ {c, e1, f1}) (S := {f2})
            (Finset.card_singleton f2).le (by omega)
          have hqe2 : e2 ≠ q := fun h => hqT (h ▸ he2)
          obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := mT e2 he2
          obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := mT f2 hf2
          simp only [Finset.mem_singleton] at he2' hf2'
          refine ⟨e1, f1, e2, f2, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      · by_cases hpT : p ∈ L2 \ {c, e1, f1}
        · obtain ⟨e2, he2, he2'⟩ := pickc (L := L2 \ {c, e1, f1}) (S := {p})
            (Finset.card_singleton p).le (by omega)
          obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := mT e2 he2
          obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := mT p hpT
          simp only [Finset.mem_singleton] at he2'
          refine ⟨e1, f1, e2, p, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
        · obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2 \ {c, e1, f1}) (S := {s})
            (Finset.card_singleton s).le (by omega)
          obtain ⟨e2, he2, he2'⟩ := pickc (L := L2 \ {c, e1, f1}) (S := {f2})
            (Finset.card_singleton f2).le (by omega)
          have hpe2 : e2 ≠ p := fun h => hpT (h ▸ he2)
          obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := mT e2 he2
          obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := mT f2 hf2
          simp only [Finset.mem_singleton] at he2' hf2'
          refine ⟨e1, f1, e2, f2, ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · simp only [not_or] at hg
      obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, g, e1})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {c, e1, e2, s}) Finset.card_le_four
        (by omega)
      clear hL1z hL1s
      refine ⟨e1, g, e2, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at he1 he1' hf2' he2 he2' hg
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  · have nk2 : ¬k2 := fun h => h5 (hk2 h)
    obtain ⟨c, hc, hc'⟩ := pickc (L := (A3 ∪ A4)ᶜ) (S := insert g L2) (Finset.card_insert_le _ _)
      (by omega)
    obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {x, g, c}) Finset.card_le_three (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
      Finset.mem_union] at hc hc' hf4'
    casesm* _ ∧ _
    refine ⟨x, g, c, f4, hx2, hx3, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
    obtain ⟨s, hsO⟩ := hOn
    have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
    refine ⟨s, hsO, ?_⟩
    intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
    obtain ⟨L1', hL1s, hL1c, hL1z, -⟩ := shr k1 L1 f4 hL1 hk1
    by_cases hg : g = p ∨ g = q
    · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s}) Finset.card_le_four
        (by omega)
      obtain ⟨f1, hf1, hf1'⟩ := pickc (L := L1') (S := {p, q, e1}) Finset.card_le_three
        (by omega)
      obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, e1, f1})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {e1, f1, e2}) Finset.card_le_three
        (by omega)
      have c1 : k1 → f1 ≠ f4 := fun hk h => hL1z hk (h ▸ hf1)
      have c2 : k2 → f2 ≠ s := fun h => absurd h nk2
      have hf1L := hL1s hf1
      clear hL1z hL1s hf1
      refine ⟨e1, f1, e2, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at he1 he1' hf1' hf2' he2 he2'
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
      all_goals rcases hg with rfl | rfl <;> (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
    · obtain ⟨e1, he1, he1'⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := {p, q, r, s, g})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨e2, he2, he2'⟩ := pickc (L := (A1 ∪ A2)ᶜ) (S := {p, q, c, g, e1})
        (card_le5 _ _ _ _ _) (by omega)
      obtain ⟨f2, hf2, hf2'⟩ := pickc (L := L2) (S := {e1, e2}) Finset.card_le_two (by omega)
      have c2 : k2 → f2 ≠ s := fun h => absurd h nk2
      clear hL1z hL1s
      refine ⟨e1, g, e2, f2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
        Finset.mem_union] at he1 he1' hf2' he2 he2' hg
      casesm* _ ∧ _
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

theorem sd3b (L : Finset C) (u v w : C) (hu : u ∉ L) : L \ {v, w} ⊆ L \ {v, u, w} := by
  intro z hz
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at *
  exact ⟨hz.1, hz.2.1, fun h => hu (h ▸ hz.1), hz.2.2⟩

theorem wokk_WBa (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA4 : A4.card = 2)
    (hL1 : L1.card = 5) (hL2 : 4 ≤ L2.card) (hL2u : L2.card ≤ 5) (hL4 : 4 ≤ L4.card)
    (hk2 : k2 → 5 ≤ L2.card)
    (h12 : A1 = A2) (h03 : A0 = A3)
    (d01 : Disjoint A0 A1) (d0L1 : Disjoint A0 L1) (d0L2 : Disjoint A0 L2)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2)
    (g : C) (hg1 : g ∈ L1) (hg2 : g ∈ L2) (hg3 : g ∈ L3) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  subst h12 h03
  have hW := cE A0 A1 hA0 hA1
  have hE4 := cE A0 A4 hA0 hA4
  have hgA0 : g ∉ A0 := fun h => Finset.disjoint_left.mp d0L1 h hg1
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  have hL1W : ∀ z ∈ L1, z ∉ A0 ∧ z ∉ A1 := fun z hz =>
    ⟨fun h => Finset.disjoint_left.mp d0L1 h hz, fun h => Finset.disjoint_left.mp d1 h hz⟩
  obtain ⟨c3, hc3W, hc3L1⟩ := pickc (L := (A0 ∪ A1)ᶜ) (S := L1) le_rfl (by omega)
  obtain ⟨c4, hc4, hc4c3, hc4g, hc34⟩ : ∃ c4 ∈ (A0 ∪ A4)ᶜ, c4 ≠ c3 ∧ c4 ≠ g ∧
      (c3 ∉ L2 ∨ c4 ∉ L2) := by
    by_cases hc3L2 : c3 ∈ L2
    · obtain ⟨c4, hc4, hc4'⟩ := pickc (L := (A0 ∪ A4)ᶜ) (S := L2) le_rfl (by omega)
      exact ⟨c4, hc4, fun h => hc4' (h ▸ hc3L2), fun h => hc4' (h ▸ hg2), Or.inr hc4'⟩
    · obtain ⟨c4, hc4, hc4'⟩ := pickc (L := (A0 ∪ A4)ᶜ) (S := {c3, g}) Finset.card_le_two
        (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc4'
      exact ⟨c4, hc4, hc4'.1, hc4'.2, Or.inl hc3L2⟩
  obtain ⟨f4, hf4, hf4'⟩ := pickc (L := L4) (S := {c3, g, c4}) Finset.card_le_three (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
  have hxA1 : x ∉ A1 := Finset.disjoint_left.mp d01 hx
  have hxL1 : x ∉ L1 := Finset.disjoint_left.mp d0L1 hx
  have hxL2 : x ∉ L2 := Finset.disjoint_left.mp d0L2 hx
  have hW' := hc3W
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Finset.mem_compl,
    Finset.mem_union] at hc3W hc4 hf4'
  casesm* _ ∧ _
  refine ⟨c3, g, c4, f4, ‹_›, ‹_›, hg3, ‹_›, ‹_›, hf4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))
  intro r O hr1 hr2 hr3 hr4 hrO he4O hf4O hOk hOn
  obtain ⟨s, hsO⟩ := hOn
  have hrs : r ≠ s := fun h => hrO (h ▸ hsO)
  have hsf4 : s ≠ f4 := fun h => hf4O (h ▸ hsO)
  refine ⟨s, hsO, ?_⟩
  intro p q hpq hpr hps hqr hqs hp0 hq0 hpe4 hpf4
  have hxp : x ≠ p := fun h => hp0 (h ▸ hx)
  have hxq : x ≠ q := fun h => hq0 (h ▸ hx)
  obtain ⟨L1', hL1s, hL1c, hL1z, hL1m⟩ := shr k1 L1 f4 (by omega) (fun _ => by omega)
  obtain ⟨L2', hL2s, hL2c, hL2z, -⟩ := shr k2 L2 s hL2 hk2
  have hX : 1 ≤ ((A0 ∪ A1)ᶜ \ {p, q, r, s, c3}).card := by
    have := Finset.le_card_sdiff {p, q, r, s, c3} (A0 ∪ A1)ᶜ
    have := card_le5 p q r s c3
    omega
  have hY : 2 ≤ (L1' \ {p, q}).card := by
    have := Finset.le_card_sdiff {p, q} L1'
    have := Finset.card_le_two (a := p) (b := q)
    omega
  have hZ : 2 ≤ (L2' \ {c3, c4, g}).card := by
    rcases hc34 with h | h
    · have := Finset.card_le_card (sd3 L2' c3 c4 g (fun h' => h (hL2s h')))
      have := Finset.le_card_sdiff {c4, g} L2'
      have := Finset.card_le_two (a := c4) (b := g)
      omega
    · have := Finset.card_le_card (sd3b L2' c4 c3 g (fun h' => h (hL2s h')))
      have := Finset.le_card_sdiff {c3, g} L2'
      have := Finset.card_le_two (a := c3) (b := g)
      omega
  have hU : 3 ≤ (((A0 ∪ A1)ᶜ \ {p, q, r, s, c3}) ∪ (L1' \ {p, q}) ∪ (L2' \ {c3, c4, g})).card := by
    have hsub : L1 \ {p, q} ⊆
        ((A0 ∪ A1)ᶜ \ {p, q, r, s, c3}) ∪ (L1' \ {p, q}) ∪ (L2' \ {c3, c4, g}) := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      obtain ⟨hz1, hzp, hzq⟩ := hz
      by_cases hzf : z = f4
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        subst hzf
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
          Finset.mem_compl, Finset.mem_union]
        exact ⟨⟨(hL1W _ hz1).1, (hL1W _ hz1).2⟩, hzp, hzq, Ne.symm hr4, Ne.symm hsf4,
          fun h => hc3L1 (h ▸ hz1)⟩
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hL1m z hz1 hzf, hzp, hzq⟩
    have := Finset.card_le_card hsub
    have := Finset.le_card_sdiff {p, q} L1
    have := Finset.card_le_two (a := p) (b := q)
    omega
  obtain ⟨e1, he1, f1, hf1, f2, hf2, n1, n2, n3⟩ := sdr3 _ _ _ hX hY hZ hU
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
    Finset.mem_compl, Finset.mem_union] at he1 hf1 hf2
  obtain ⟨⟨he1a, he1b⟩, he1p, he1q, he1r, he1s, he1c⟩ := he1
  obtain ⟨hf1m, hf1p, hf1q⟩ := hf1
  obtain ⟨hf2m, hf2c3, hf2c4, hf2g⟩ := hf2
  have c1 : k1 → f1 ≠ f4 := fun hk h => hL1z hk (h ▸ hf1m)
  have c2 : k2 → f2 ≠ s := fun hk h => hL2z hk (h ▸ hf2m)
  have hf1L := hL1s hf1m
  have hf2L := hL2s hf2m
  clear hL1z hL2z hL1s hL2s hL1m hf1m hf2m hX hY hZ hU hL1W
  refine ⟨e1, f1, x, f2, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (first | assumption | exact Ne.symm ‹_› | exact fun _ => ‹_› | exact fun _ => Ne.symm ‹_› | (intro hh; subst hh; first | contradiction | exact absurd rfl ‹_› | simp_all))

theorem wokk_WB (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL4 : 4 ≤ L4.card)
    (hL1u : L1.card ≤ 5) (hL2u : L2.card ≤ 5)
    (hk1 : k1 → 5 ≤ L1.card) (hk2 : k2 → 5 ≤ L2.card)
    (hn1 : ¬k1 → L1.card = 4) (hn2 : ¬k2 → L2.card = 4) (hk : k1 ∨ ¬k2)
    (h12 : A1 = A2) (h03 : A0 = A3)
    (d01 : Disjoint A0 A1) (d0L1 : Disjoint A0 L1) (d0L2 : Disjoint A0 L2)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2)
    (g : C) (hg1 : g ∈ L1) (hg2 : g ∈ L2) (hg3 : g ∈ L3) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 := by
  by_cases h1 : k1
  · exact wokk_WBa k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA4 (by have := hk1 h1; omega) hL2
      hL2u hL4 hk2 h12 h03 d01 d0L1 d0L2 d1 d2 g hg1 hg2 hg3
  · have h2 : ¬k2 := hk.resolve_left h1
    exact wokk_of_wok k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 h1 h2 (wok_WB A0 A1 A2 A3 A4 L1 L2 L3 L4
      hA0 hA1 hA4 (hn1 h1) (hn2 h2) hL4 h12 h03 d01 d0L1 d0L2 d1 d2 g hg1 hg2 hg3)

theorem leftWK (k1 k2 : Prop) (A0 A1 A2 A3 A4 L1 L2 L3 L4 : Finset C)
    (hA0 : A0.card = 2) (hA1 : A1.card = 2) (hA2 : A2.card = 2) (hA3 : A3.card = 2)
    (hA4 : A4.card = 2)
    (hL1 : 4 ≤ L1.card) (hL2 : 4 ≤ L2.card) (hL3 : 4 ≤ L3.card) (hL4 : 4 ≤ L4.card)
    (hk1 : k1 → 5 ≤ L1.card) (hk2 : k2 → 5 ≤ L2.card)
    (d1 : Disjoint A1 L1) (d2 : Disjoint A2 L2) (h13 : Disjoint A1 A3) (h24 : Disjoint A2 A4)
    (g : C) (hg1 : g ∈ L1) (hg3 : g ∈ L3) (γ : C) (hγ2 : γ ∈ L2) (hγ4 : γ ∈ L4) :
    WOKK k1 k2 A0 A1 A2 A3 A4 L1 L2 L3 L4 ∨ A1 = A2 ∨
      (Disjoint A1 A2 ∧ Disjoint A1 L2 ∧ A1 = A4 ∧ A2 = A3) := by
  have hgA1 : g ∉ A1 := fun h => Finset.disjoint_left.mp d1 h hg1
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA1
  have ha1 : a ∈ ({a, b} : Finset C) := by simp
  have hb1 : b ∈ ({a, b} : Finset C) := by simp
  have ha3 : a ∉ A3 := Finset.disjoint_left.mp h13 ha1
  have hb3 : b ∉ A3 := Finset.disjoint_left.mp h13 hb1
  have hag : a ≠ g := fun h => hgA1 (h ▸ ha1)
  have hbg : b ≠ g := fun h => hgA1 (h ▸ hb1)
  by_cases ha2 : a ∈ A2 <;> by_cases hb2 : b ∈ A2
  · right; left
    exact Finset.eq_of_subset_of_card_le (by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption) (by rw [hA2, hA1])
  · left
    by_cases hbL : b ∈ L2
    · exact wokk_S4 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 hL1 hL3 hL4 hk1
        d1 d2 h13 h24 b a hb1 ha1 ha2 (Ne.symm hab) hbL γ hγ2 hγ4
    · exact wokk_S1 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hL1 hL2 hL4 hk1 hk2
        d1 h13 b g a hb1 hb2 hbL hg1 hg3 ha3 (Finset.disjoint_left.mp h24 ha2)
        (Finset.mem_union_left _ ha1) (Finset.disjoint_left.mp d2 ha2) hab hag
  · left
    by_cases haL : a ∈ L2
    · exact wokk_S4 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 hL1 hL3 hL4 hk1
        d1 d2 h13 h24 a b ha1 hb1 hb2 hab haL γ hγ2 hγ4
    · exact wokk_S1 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hL1 hL2 hL4 hk1 hk2
        d1 h13 a g b ha1 ha2 haL hg1 hg3 hb3 (Finset.disjoint_left.mp h24 hb2)
        (Finset.mem_union_left _ hb1) (Finset.disjoint_left.mp d2 hb2) (Ne.symm hab) hbg
  · by_cases haL : a ∈ L2
    · left
      exact wokk_S2 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 hA4 hL1 hL2 hL4 hk1
        d1 h13 a b g ha1 hb1 hab haL hb2 hg1 hg3
    by_cases hbL : b ∈ L2
    · left
      exact wokk_S2 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 hA4 hL1 hL2 hL4 hk1
        d1 h13 b a g hb1 ha1 (Ne.symm hab) hbL ha2 hg1 hg3
    by_cases hgA2 : g ∈ A2
    · left
      exact wokk_S1b k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hA3 hA4 hL1 hL2 hL4 hk1 hk2
        d1 d2 h13 a g ha1 ha2 haL hg1 hg3 hgA2
    obtain ⟨c, d, hcd, hA2e⟩ := Finset.card_eq_two.mp hA2
    have hc2 : c ∈ A2 := by rw [hA2e]; simp
    have hd2 : d ∈ A2 := by rw [hA2e]; simp
    have hc4 : c ∉ A4 := Finset.disjoint_left.mp h24 hc2
    have hd4 : d ∉ A4 := Finset.disjoint_left.mp h24 hd2
    have hcL : c ∉ L2 := Finset.disjoint_left.mp d2 hc2
    have hdL : d ∉ L2 := Finset.disjoint_left.mp d2 hd2
    have hca : c ≠ a := fun h => ha2 (h ▸ hc2)
    have hda : d ≠ a := fun h => ha2 (h ▸ hd2)
    have hcg : c ≠ g := fun h => hgA2 (h ▸ hc2)
    have hdg : d ≠ g := fun h => hgA2 (h ▸ hd2)
    by_cases hc3 : c ∈ A3
    swap
    · left
      exact wokk_S1 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hL1 hL2 hL4 hk1 hk2
        d1 h13 a g c ha1 ha2 haL hg1 hg3 hc3 hc4 (Finset.mem_union_right _ hc2) hcL hca hcg
    by_cases hd3 : d ∈ A3
    swap
    · left
      exact wokk_S1 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hL1 hL2 hL4 hk1 hk2
        d1 h13 a g d ha1 ha2 haL hg1 hg3 hd3 hd4 (Finset.mem_union_right _ hd2) hdL hda hdg
    have h23 : A2 = A3 := Finset.eq_of_subset_of_card_le (by
      intro e he; rw [hA2e] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption) (by rw [hA2, hA3])
    by_cases hb4 : b ∈ A4
    swap
    · left
      exact wokk_S1 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hL1 hL2 hL4 hk1 hk2
        d1 h13 a g b ha1 ha2 haL hg1 hg3 hb3 hb4 (Finset.mem_union_left _ hb1) hbL
        (Ne.symm hab) hbg
    by_cases ha4 : a ∈ A4
    swap
    · left
      exact wokk_S1 k1 k2 A0 {a, b} A2 A3 A4 L1 L2 L3 L4 hA0 hA1 hA2 hL1 hL2 hL4 hk1 hk2
        d1 h13 b g a hb1 hb2 hbL hg1 hg3 ha3 ha4 (Finset.mem_union_left _ ha1) haL hab hag
    right; right
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [Finset.disjoint_left]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · rw [Finset.disjoint_left]; intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · exact Finset.eq_of_subset_of_card_le (by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption) (by rw [hA4, hA1])

/-! ## Symmetries with chords -/

theorem good_rot (n : ℕ) (A L : ZMod n → Finset C) (t : ZMod n) (ce cf : ZMod n → C)
    (h : Good n (fun i => A (i + t)) (fun i => L (i + t)) ce cf) :
    Good n A L (fun i => ce (i - t)) (fun i => cf (i - t)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := h1 (i - t)
    simp only [sub_add_cancel, show i - t - 1 + t = i - 1 by ring] at this
    exact this
  · have := h2 (i - t)
    simpa only [sub_add_cancel] using this
  · have := h3 (i - t)
    simp only [show i - t + 1 = i + 1 - t by ring, show i - t + 2 = i + 2 - t by ring,
      show i - t - 2 = i - 2 - t by ring, show i - t - 1 = i - 1 - t by ring] at this
    exact this

theorem good_ref (n : ℕ) (A L : ZMod n → Finset C) (ce cf : ZMod n → C)
    (h : Good n (fun i => A (5 - i)) (fun i => L (5 - i)) ce cf) :
    Good n A L (fun i => ce (6 - i)) (fun i => cf (5 - i)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := h1 (6 - i)
    simp only [show (5 : ZMod n) - (6 - i - 1) = i by ring,
      show (5 : ZMod n) - (6 - i) = i - 1 by ring] at this
    exact ⟨this.2, this.1⟩
  · have := h2 (5 - i)
    simpa only [show (5 : ZMod n) - (5 - i) = i by ring] using this
  · have a := h3 (5 - i)
    have b := h3 (4 - i)
    have c := h3 (6 - i)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert a.1.symm using 2 <;> ring
    · convert b.2.1.symm using 2 <;> ring
    · convert c.2.2.2.2.2.1 using 2 <;> ring
    · convert c.2.2.2.2.1 using 2 <;> ring
    · convert c.2.2.2.1 using 2 <;> ring
    · convert c.2.2.1 using 2 <;> ring
    · convert b.2.2.2.2.2.2.symm using 2 <;> ring

theorem z6a : ∀ i : ZMod 6, 5 - i + 3 = 5 - (i + 3) := by decide

theorem concl_rot (K : ZMod 6 → Prop) (A L : ZMod 6 → Finset C) (t : ZMod 6)
    (h : ∃ ce cf, Good 6 (fun i => A (i + t)) (fun i => L (i + t)) ce cf ∧
      ∀ i, K (i + t) → cf i ≠ cf (i + 3)) :
    ∃ ce cf, Good 6 A L ce cf ∧ ∀ i, K i → cf i ≠ cf (i + 3) := by
  obtain ⟨ce, cf, hg, hc⟩ := h
  refine ⟨_, _, good_rot 6 A L t ce cf hg, fun i hK => ?_⟩
  have := hc (i - t) (by rwa [sub_add_cancel])
  show cf (i - t) ≠ cf (i + 3 - t)
  rwa [show i + 3 - t = i - t + 3 by ring]

theorem concl_ref (K : ZMod 6 → Prop) (A L : ZMod 6 → Finset C)
    (h : ∃ ce cf, Good 6 (fun i => A (5 - i)) (fun i => L (5 - i)) ce cf ∧
      ∀ i, K (5 - i) → cf i ≠ cf (i + 3)) :
    ∃ ce cf, Good 6 A L ce cf ∧ ∀ i, K i → cf i ≠ cf (i + 3) := by
  obtain ⟨ce, cf, hg, hc⟩ := h
  refine ⟨_, _, good_ref 6 A L ce cf hg, fun i hK => ?_⟩
  have := hc (5 - i) (by rwa [show (5 : ZMod 6) - (5 - i) = i by ring])
  show cf (5 - i) ≠ cf (5 - (i + 3))
  rwa [← z6a]

theorem aclk6_rot1 (K : ZMod 6 → Prop) (hKs : ∀ i, K i → K (i + 3)) (A L : ZMod 6 → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hLK : ∀ i, K i → 5 ≤ (L i).card)
    (hAL : ∀ i, Disjoint (A i) (L i))
    (W : WOKK (K 2) (K 3) (A 1) (A 2) (A 3) (A 4) (A 5) (L 2) (L 3) (L 4) (L 5)) :
    ∃ ce cf, Good 6 A L ce cf ∧ ∀ i, K i → cf i ≠ cf (i + 3) := by
  have W' : WOKK (K (1 + 1)) (K (2 + 1)) (A (0 + 1)) (A (1 + 1)) (A (2 + 1)) (A (3 + 1))
      (A (4 + 1)) (L (1 + 1)) (L (2 + 1)) (L (3 + 1)) (L (4 + 1)) := by norm_num; exact W
  exact concl_rot K A L 1 (aclk6_of_wokk (fun i => K (i + 1))
    (fun i h => by have := hKs _ h; rwa [add_right_comm] at this) (fun i => A (i + 1))
    (fun i => L (i + 1)) (fun i => hA _) (fun i => hL _) (fun i h => hLK _ h) (fun i => hAL _) W')

theorem aclk6_ref (K : ZMod 6 → Prop) (hKs : ∀ i, K i → K (i + 3)) (A L : ZMod 6 → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hLK : ∀ i, K i → 5 ≤ (L i).card)
    (hAL : ∀ i, Disjoint (A i) (L i))
    (W : WOKK (K 4) (K 3) (A 5) (A 4) (A 3) (A 2) (A 1) (L 4) (L 3) (L 2) (L 1)) :
    ∃ ce cf, Good 6 A L ce cf ∧ ∀ i, K i → cf i ≠ cf (i + 3) := by
  have W' : WOKK (K (5 - 1)) (K (5 - 2)) (A (5 - 0)) (A (5 - 1)) (A (5 - 2)) (A (5 - 3))
      (A (5 - 4)) (L (5 - 1)) (L (5 - 2)) (L (5 - 3)) (L (5 - 4)) := by norm_num; exact W
  exact concl_ref K A L (aclk6_of_wokk (fun i => K (5 - i))
    (fun i h => by have := hKs _ h; rwa [z6a] at this) (fun i => A (5 - i))
    (fun i => L (5 - i)) (fun i => hA _) (fun i => hL _) (fun i h => hLK _ h) (fun i => hAL _) W')

theorem aclk6_refrot1 (K : ZMod 6 → Prop) (hKs : ∀ i, K i → K (i + 3))
    (A L : ZMod 6 → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hLK : ∀ i, K i → 5 ≤ (L i).card)
    (hAL : ∀ i, Disjoint (A i) (L i))
    (W : WOKK (K 3) (K 2) (A 4) (A 3) (A 2) (A 1) (A 0) (L 3) (L 2) (L 1) (L 0)) :
    ∃ ce cf, Good 6 A L ce cf ∧ ∀ i, K i → cf i ≠ cf (i + 3) := by
  have W' : WOKK (K (5 - 2)) (K (5 - 3)) (A (5 - 1)) (A (5 - 2)) (A (5 - 3)) (A (5 - 4))
      (A (5 - 5)) (L (5 - 2)) (L (5 - 3)) (L (5 - 4)) (L (5 - 5)) := by norm_num; exact W
  exact concl_ref K A L (aclk6_rot1 (fun i => K (5 - i))
    (fun i h => by have := hKs _ h; rwa [z6a] at this) (fun i => A (5 - i))
    (fun i => L (5 - i)) (fun i => hA _) (fun i => hL _) (fun i h => hLK _ h) (fun i => hAL _) W')

/-! ## Main theorem with lists of size exactly `4 + [K i]` -/

theorem aclk6_4 (K : ZMod 6 → Prop) (hKs : ∀ i, K i → K (i + 3)) (A L : ZMod 6 → Finset C)
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hLK : ∀ i, K i → 5 ≤ (L i).card)
    (hLu : ∀ i, (L i).card ≤ 5) (hLn : ∀ i, ¬K i → (L i).card = 4)
    (hAL : ∀ i, Disjoint (A i) (L i))
    (h13 : Disjoint (A 1) (A 3)) (h24 : Disjoint (A 2) (A 4))
    (γ1 : C) (hγ1 : γ1 ∈ L 1) (hγ3 : γ1 ∈ L 3) (γ2 : C) (hγ2 : γ2 ∈ L 2) (hγ4 : γ2 ∈ L 4) :
    ∃ ce cf, Good 6 A L ce cf ∧ ∀ i, K i → cf i ≠ cf (i + 3) := by
  rcases leftWK (K 1) (K 2) (A 0) (A 1) (A 2) (A 3) (A 4) (L 1) (L 2) (L 3) (L 4) (hA _) (hA _)
    (hA _) (hA _) (hA _) (hL _) (hL _) (hL _) (hL _) (hLK _) (hLK _) (hAL _) (hAL _) h13 h24
    γ1 hγ1 hγ3 γ2 hγ2 hγ4 with W | h12 | ⟨zl1, zl2, zl3, zl4⟩
  · exact aclk6_of_wokk K hKs A L hA hL hLK hAL W
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hA 2]; omega : 0 < (A 2).card)
    exact aclk6_rot1 K hKs A L hA hL hLK hAL (wokk_WT _ _ _ _ _ _ _ _ _ _ _ (hA _) (hA _) (hA _)
      (hA _) (hL _) (hL _) (hL _) (hLK _) (hLK _) (hAL _) h12 x γ2 hx
      (fun h => Finset.disjoint_left.mp h13 (h12 ▸ hx) h) (Finset.disjoint_left.mp h24 hx)
      hγ2 hγ4)
  rcases leftWK (K 4) (K 3) (A 5) (A 4) (A 3) (A 2) (A 1) (L 4) (L 3) (L 2) (L 1) (hA _) (hA _)
    (hA _) (hA _) (hA _) (hL _) (hL _) (hL _) (hL _) (hLK _) (hLK _) (hAL _) (hAL _) h24.symm
    h13.symm γ2 hγ4 hγ2 γ1 hγ3 hγ1 with W | h43 | ⟨zr1, zr2, zr3, zr4⟩
  · exact aclk6_ref K hKs A L hA hL hLK hAL W
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hA 3]; omega : 0 < (A 3).card)
    exact aclk6_refrot1 K hKs A L hA hL hLK hAL (wokk_WT _ _ _ _ _ _ _ _ _ _ _ (hA _) (hA _)
      (hA _) (hA _) (hL _) (hL _) (hL _) (hLK _) (hLK _) (hAL _) h43 x γ1 hx
      (fun h => Finset.disjoint_left.mp h24 h (h43 ▸ hx)) (Finset.disjoint_left.mp h13.symm hx)
      hγ3 hγ1)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hA 1]; omega : 0 < (A 1).card)
  by_cases hS5 : ∃ g ∈ L 1, g ∈ L 3 ∧ g ∉ L 2
  · obtain ⟨g, hg1, hg3, hg2⟩ := hS5
    exact aclk6_of_wokk K hKs A L hA hL hLK hAL (wokk_S5 _ _ _ _ _ _ _ _ _ _ _ (hA _) (hA _)
      (hA _) (hA _) (hA _) (hL _) (hL _) (hL _) (hLK _) (hLK _) (hAL _) (hAL _) zl2 h13 x g hx
      (Finset.disjoint_left.mp zl1 hx) (zl3 ▸ hx) hg1 hg3 hg2)
  have hy : x ∈ A 4 := zl3 ▸ hx
  by_cases hS5' : ∃ g ∈ L 4, g ∈ L 2 ∧ g ∉ L 3
  · obtain ⟨g, hg4, hg2, hg3⟩ := hS5'
    exact aclk6_ref K hKs A L hA hL hLK hAL (wokk_S5 _ _ _ _ _ _ _ _ _ _ _ (hA _) (hA _)
      (hA _) (hA _) (hA _) (hL _) (hL _) (hL _) (hLK _) (hLK _) (hAL _) (hAL _) zr2 h24.symm x g
      hy (Finset.disjoint_left.mp zr1 hy) hx hg4 hg2 hg3)
  have hγ23 : γ2 ∈ L 3 := by
    by_contra h
    exact hS5' ⟨γ2, hγ4, hγ2, h⟩
  have hγ12 : γ1 ∈ L 2 := by
    by_contra h
    exact hS5 ⟨γ1, hγ1, hγ3, h⟩
  by_cases hk : K 2 ∨ ¬K 3
  · exact aclk6_rot1 K hKs A L hA hL hLK hAL (wokk_WB _ _ _ _ _ _ _ _ _ _ _ (hA _) (hA _) (hA _)
      (hL _) (hL _) (hL _) (hLu _) (hLu _) (hLK _) (hLK _) (hLn _) (hLn _) hk
      zl4 zl3 zl1 zl2 (zl3 ▸ zr2) (hAL _) (hAL _) γ2 hγ2 hγ23 hγ4)
  · have hk' : K 3 ∨ ¬K 2 := Or.inl (by
      by_contra h
      exact hk (Or.inr h))
    exact aclk6_refrot1 K hKs A L hA hL hLK hAL (wokk_WB _ _ _ _ _ _ _ _ _ _ _ (hA _) (hA _)
      (hA _) (hL _) (hL _) (hL _) (hLu _) (hLu _) (hLK _) (hLK _) (hLn _) (hLn _) hk'
      zl4.symm zl3.symm zr1 zr2 (zl3 ▸ zl2) (hAL _) (hAL _) γ1 hγ3 hγ12 hγ1)

end K6

/-! ## The abstract cyclic lemma for the six-cycle with chords -/

open Classical in
theorem aclk6 : ∀ (K : ZMod 6 → Prop), (∀ i, K i → K (i + 3)) →
    ∀ (A L : ZMod 6 → Finset (Fin 10))
      (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 + (if K i then 1 else 0) ≤ (L i).card)
      (hAL : ∀ i, Disjoint (A i) (L i))
      (h13 : Disjoint (A 1) (A 3)) (h24 : Disjoint (A 2) (A 4))
      (hγ1 : ∃ γ ∈ L 1, γ ∈ L 3) (hγ2 : ∃ γ ∈ L 2, γ ∈ L 4),
      ∃ ce cf : ZMod 6 → Fin 10, (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
        (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
          ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1)) ∧
        (∀ i, K i → cf i ≠ cf (i + 3)) := by
  intro K hKs A L hA hL hAL h13 h24 hγ1 hγ2
  obtain ⟨γ1, hγ1a, hγ1b⟩ := hγ1
  obtain ⟨γ2, hγ2a, hγ2b⟩ := hγ2
  let s : ZMod 6 → Finset (Fin 10) := fun i =>
    (L i).filter (fun c => (c = γ1 ∧ (i = 1 ∨ i = 3)) ∨ (c = γ2 ∧ (i = 2 ∨ i = 4)))
  have hs : ∀ i, (s i).card ≤ 4 + (if K i then 1 else 0) := by
    intro i
    have : s i ⊆ {γ1, γ2} := by
      intro c hc
      simp only [s, Finset.mem_filter] at hc
      rcases hc.2 with h | h <;> simp [h.1]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  choose L' hsL' hL'L hL'c using fun i =>
    Finset.exists_subsuperset_card_eq (Finset.filter_subset _ (L i)) (hs i) (hL i)
  have mem : ∀ i c, c ∈ L i → ((c = γ1 ∧ (i = 1 ∨ i = 3)) ∨ (c = γ2 ∧ (i = 2 ∨ i = 4))) →
      c ∈ L' i := fun i c hc h => hsL' i (Finset.mem_filter.mpr ⟨hc, h⟩)
  obtain ⟨ce, cf, ⟨h1, h2, h3⟩, h4⟩ := K6.aclk6_4 K hKs A L' hA
    (fun i => by have := hL'c i; split_ifs at this <;> omega)
    (fun i hK => by have := hL'c i; rw [if_pos hK] at this; omega)
    (fun i => by have := hL'c i; split_ifs at this <;> omega)
    (fun i hK => by have := hL'c i; rw [if_neg hK] at this; omega)
    (fun i => Finset.disjoint_of_subset_right (hL'L i) (hAL i)) h13 h24
    γ1 (mem 1 γ1 hγ1a (Or.inl ⟨rfl, Or.inl rfl⟩)) (mem 3 γ1 hγ1b (Or.inl ⟨rfl, Or.inr rfl⟩))
    γ2 (mem 2 γ2 hγ2a (Or.inr ⟨rfl, Or.inl rfl⟩)) (mem 4 γ2 hγ2b (Or.inr ⟨rfl, Or.inr rfl⟩))
  exact ⟨ce, cf, h1, fun i => hL'L i (h2 i), h3, h4⟩

end QACL


namespace QSEC
open Finset Classical

variable {V : Type} [Fintype V]


/-- Two edges are in conflict: an endpoint of one equals or is adjacent to an endpoint of the other. -/
def Conf (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ x ∈ e, ∃ y ∈ f, x = y ∨ G.Adj x y

/-- A strong colouring with ten colours. -/
def Strong {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → Conf G e f → c e ≠ c f

/-- An edge meets the vertex set `S`. -/
def Inc (S : Set V) (e : Sym2 V) : Prop := ∃ x ∈ e, x ∈ S

lemma Conf.symm {G : SimpleGraph V} {e f : Sym2 V} (h : Conf G e f) : Conf G f e := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨y, hy, x, hx, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

/-- Gluing a colouring of the old edges with a colouring of the edges meeting `S`. -/
lemma extend {k : ℕ} (G G' : SimpleGraph V) (S : Set V) (c' : Sym2 V → Fin k) (hc' : Strong G' c')
    (hG' : ∀ x y, G.Adj x y → x ∉ S → y ∉ S → G'.Adj x y)
    (φ : Sym2 V → Fin k)
    (h1 : ∀ e ∈ G.edgeSet, Inc S e → ∀ f ∈ G.edgeSet, ¬ Inc S f → Conf G e f → φ e ≠ c' f)
    (h2 : ∀ e ∈ G.edgeSet, Inc S e → ∀ f ∈ G.edgeSet, Inc S f → e ≠ f → Conf G e f →
      φ e ≠ φ f) :
    Strong G (fun e => if Inc S e then φ e else c' e) := by
  intro e he f hf hef hc
  by_cases hSe : Inc S e <;> by_cases hSf : Inc S f <;> simp only [hSe, hSf, if_true, if_false]
  · exact h2 e he hSe f hf hSf hef hc
  · exact h1 e he hSe f hf hSf hc
  · exact (h1 f hf hSf e he hSe hc.symm).symm
  · have hold : ∀ g ∈ G.edgeSet, ¬ Inc S g → g ∈ G'.edgeSet := by
      intro g hg hS
      induction g using Sym2.ind with
      | _ a b =>
        exact hG' a b hg (fun h => hS ⟨a, Sym2.mem_mk_left a b, h⟩)
          (fun h => hS ⟨b, Sym2.mem_mk_right a b, h⟩)
    refine hc' e (hold e he hSe) f (hold f hf hSf) hef ?_
    obtain ⟨x, hx, y, hy, h⟩ := hc
    refine ⟨x, hx, y, hy, h.imp id (fun hxy => hG' x y hxy (fun h => hSe ⟨x, hx, h⟩)
      (fun h => hSf ⟨y, hy, h⟩))⟩

/-- Old edges at a vertex. -/
noncomputable def OE (G : SimpleGraph V) (S : Set V) (x : V) : Finset (Sym2 V) :=
  (G.neighborFinset x).filter (fun y => x ∉ S ∧ y ∉ S) |>.image (fun y => s(x, y))

lemma mem_OE {G : SimpleGraph V} {S : Set V} {x : V} {f : Sym2 V} (hf : f ∈ G.edgeSet)
    (hS : ¬ Inc S f) (hx : x ∈ f) : f ∈ OE G S x := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  simp only [OE, mem_image, mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨y, ⟨hf, fun h => hS ⟨x, Sym2.mem_mk_left x y, h⟩, fun h => hS ⟨y, Sym2.mem_mk_right x y, h⟩⟩, rfl⟩

lemma OE_of_mem {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∈ S) : OE G S x = ∅ := by
  simp [OE, hx]

lemma mem_OE_iff {G : SimpleGraph V} {S : Set V} {x : V} {f : Sym2 V} :
    f ∈ OE G S x ↔ ∃ y, G.Adj x y ∧ x ∉ S ∧ y ∉ S ∧ s(x, y) = f := by
  simp [OE, and_assoc]

lemma card_OE_le (G : SimpleGraph V) (S : Set V) (x : V) :
    (OE G S x).card ≤ ((G.neighborFinset x).filter (fun y => x ∉ S ∧ y ∉ S)).card :=
  card_image_le

/-- If `x` has a neighbour in `S`, it has at most `deg x - 1` old edges. -/
lemma card_OE_le_pred (G : SimpleGraph V) (S : Set V) {x w : V} (hw : G.Adj x w) (hwS : w ∈ S) :
    (OE G S x).card ≤ G.degree x - 1 := by
  refine (card_OE_le G S x).trans ?_
  rw [← G.card_neighborFinset_eq_degree]
  have : (G.neighborFinset x).filter (fun y => x ∉ S ∧ y ∉ S) ⊆ (G.neighborFinset x).erase w := by
    intro y hy
    simp only [mem_filter] at hy
    exact mem_erase.mpr ⟨fun h => hy.2.2 (h ▸ hwS), hy.1⟩
  refine (card_le_card this).trans ?_
  rw [card_erase_of_mem (by simpa using hw)]

/-- For a neighbour `z` of `y`, at most `deg z - 1` old edges at `z` are not at `y`. -/
lemma card_OE_sdiff_le (G : SimpleGraph V) (S : Set V) {y z : V} (h : G.Adj z y) :
    (OE G S z \ OE G S y).card ≤ G.degree z - 1 := by
  by_cases hyS : y ∈ S
  · exact (card_le_card sdiff_subset).trans (card_OE_le_pred G S h hyS)
  by_cases hzS : z ∈ S
  · rw [OE_of_mem hzS]; simp
  have hmem : s(z, y) ∈ OE G S z ∩ OE G S y := by
    simp only [mem_inter, mem_OE_iff]
    exact ⟨⟨y, h, hzS, hyS, rfl⟩, ⟨z, h.symm, hyS, hzS, Sym2.eq_swap⟩⟩
  have h1 : (OE G S z \ OE G S y).card < (OE G S z).card := by
    apply card_lt_card
    refine ⟨sdiff_subset, fun hsub => ?_⟩
    have := hsub (mem_inter.mp hmem).1
    simp only [mem_sdiff] at this
    exact this.2 (mem_inter.mp hmem).2
  have h2 : (OE G S z).card ≤ G.degree z := by
    refine (card_OE_le G S z).trans ?_
    rw [← G.card_neighborFinset_eq_degree]
    exact card_filter_le _ _
  omega

/-- Colours of old edges at a vertex. -/
noncomputable def col {k : ℕ} (G : SimpleGraph V) (S : Set V) (c : Sym2 V → Fin k) (x : V) :
    Finset (Fin k) := (OE G S x).image c

/-- The forbidden colours of an edge: colours of old edges in conflict with it. -/
noncomputable def Forb {k : ℕ} (G : SimpleGraph V) (S : Set V) (c : Sym2 V → Fin k) (e : Sym2 V) :
    Finset (Fin k) :=
  ((Finset.univ : Finset (Sym2 V)).filter (fun f => f ∈ G.edgeSet ∧ ¬ Inc S f ∧ Conf G e f)).image c

lemma not_mem_Forb {k : ℕ} {G : SimpleGraph V} {S : Set V} {c : Sym2 V → Fin k} {e f : Sym2 V}
    {a : Fin k} (ha : a ∉ Forb G S c e) (hf : f ∈ G.edgeSet) (hS : ¬ Inc S f)
    (hc : Conf G e f) : a ≠ c f := by
  rintro rfl
  exact ha (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf, hS, hc⟩, rfl⟩)

/-- Translating to the statement's notion. -/
lemma toIsStrong {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) (hc : Strong G c) :
    ∀ e f : G.edgeSet, e ≠ f → c e = c f →
      ∀ x ∈ (e : Sym2 V), ∀ y ∈ (f : Sym2 V), x ≠ y ∧ ¬ G.Adj x y := by
  intro e f hef hcef x hx y hy
  have hne : (e : Sym2 V) ≠ f := fun h => hef (Subtype.ext h)
  constructor
  · rintro rfl
    exact hc e e.2 f f.2 hne ⟨x, hx, x, hy, Or.inl rfl⟩ hcef
  · intro hxy
    exact hc e e.2 f f.2 hne ⟨x, hx, y, hy, Or.inr hxy⟩ hcef


/-- Old edges in conflict with an edge. -/
noncomputable def OC (G : SimpleGraph V) (S : Set V) (e : Sym2 V) : Finset (Sym2 V) :=
  (Finset.univ : Finset (Sym2 V)).filter (fun f => f ∈ G.edgeSet ∧ ¬ Inc S f ∧ Conf G e f)

lemma Forb_eq {k : ℕ} (G : SimpleGraph V) (S : Set V) (c : Sym2 V → Fin k) (e : Sym2 V) :
    Forb G S c e = (OC G S e).image c := rfl

lemma OC_subset (G : SimpleGraph V) (S : Set V) (x y : V) :
    OC G S s(x, y) ⊆ OE G S x ∪ OE G S y ∪
      (((G.neighborFinset x).erase y).biUnion (fun z => OE G S z \ OE G S x)) ∪
      (((G.neighborFinset y).erase x).biUnion (fun z => OE G S z \ OE G S y)) := by
  intro f hf
  simp only [OC, mem_filter, mem_univ, true_and] at hf
  obtain ⟨hfE, hfS, p, hp, q, hq, hpq⟩ := hf
  have key : ∀ a b, (a = x ∧ b = y) ∨ (a = y ∧ b = x) → p = a →
      f ∈ OE G S x ∪ OE G S y ∪
      (((G.neighborFinset x).erase y).biUnion (fun z => OE G S z \ OE G S x)) ∪
      (((G.neighborFinset y).erase x).biUnion (fun z => OE G S z \ OE G S y)) := by
    intro a b hab hpa
    subst hpa
    rcases hpq with rfl | hadj
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [mem_OE hfE hfS hq]
      · simp [mem_OE hfE hfS hq]
    · by_cases hqb : q = b
      · subst hqb
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [mem_OE hfE hfS hq]
        · simp [mem_OE hfE hfS hq]
      · have hfq := mem_OE hfE hfS hq
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · by_cases hfp : f ∈ OE G S p
          · simp [hfp]
          · refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨q, ?_, ?_⟩))
            · simp [hqb, hadj]
            · simp [hfq, hfp]
        · by_cases hfp : f ∈ OE G S p
          · simp [hfp]
          · refine mem_union_right _ (mem_biUnion.mpr ⟨q, ?_, ?_⟩)
            · simp [hqb, hadj]
            · simp [hfq, hfp]
  rcases Sym2.mem_iff.mp hp with h | h
  · exact key x y (Or.inl ⟨rfl, rfl⟩) h
  · exact key y x (Or.inr ⟨rfl, rfl⟩) h


/-- The general counting bound for a subcubic graph. -/
lemma card_OC_le (G : SimpleGraph V) (S : Set V) (hdeg : ∀ v, G.degree v ≤ 3) (x y : V) :
    (OC G S s(x, y)).card ≤ (OE G S x).card + (OE G S y).card +
      2 * ((G.neighborFinset x).erase y).card + 2 * ((G.neighborFinset y).erase x).card := by
  refine (card_le_card (OC_subset G S x y)).trans ?_
  refine (card_union_le _ _).trans ?_
  refine add_le_add ((card_union_le _ _).trans (add_le_add (card_union_le _ _) ?_)) ?_
  · refine card_biUnion_le.trans ?_
    rw [mul_comm]
    refine sum_le_card_nsmul _ _ _ (fun z hz => ?_)
    have hz' : G.Adj z x := (G.mem_neighborFinset x z).mp (mem_of_mem_erase hz) |>.symm
    have := card_OE_sdiff_le G S hz'
    have := hdeg z
    omega
  · refine card_biUnion_le.trans ?_
    rw [mul_comm]
    refine sum_le_card_nsmul _ _ _ (fun z hz => ?_)
    have hz' : G.Adj z y := (G.mem_neighborFinset y z).mp (mem_of_mem_erase hz) |>.symm
    have := card_OE_sdiff_le G S hz'
    have := hdeg z
    omega


/-- `G` with all edges meeting `S` removed, plus extra edges `P`. -/
def Gm (G : SimpleGraph V) (S : Set V) (P : V → V → Prop) (hPs : ∀ x y, P x y → P y x)
    (hPi : ∀ x, ¬ P x x) : SimpleGraph V where
  Adj x y := (G.Adj x y ∧ x ∉ S ∧ y ∉ S) ∨ P x y
  symm := ⟨fun x y (h : (G.Adj x y ∧ x ∉ S ∧ y ∉ S) ∨ P x y) =>
    h.elim (fun h => Or.inl ⟨h.1.symm, h.2.2, h.2.1⟩) (fun h => Or.inr (hPs _ _ h))⟩
  loopless := ⟨fun x (h : (G.Adj x x ∧ x ∉ S ∧ x ∉ S) ∨ P x x) =>
    h.elim (fun h => G.irrefl h.1) (fun h => hPi x h)⟩

lemma Gm_adj {G : SimpleGraph V} {S : Set V} {P : V → V → Prop} {hPs hPi} {x y : V} :
    (Gm G S P hPs hPi).Adj x y ↔ (G.Adj x y ∧ x ∉ S ∧ y ∉ S) ∨ P x y := Iff.rfl

/-- The edge set of `Gm` is covered by old edges and the edges of `P`. -/
lemma Gm_edgeSet_subset (G : SimpleGraph V) (S : Set V) (P : V → V → Prop) (hPs hPi) :
    (Gm G S P hPs hPi).edgeSet ⊆ {e | e ∈ G.edgeSet ∧ ¬ Inc S e} ∪
      {e | ∃ x y, P x y ∧ e = s(x, y)} := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    rcases he with ⟨hab, ha, hb⟩ | hP
    · left
      refine ⟨hab, ?_⟩
      rintro ⟨z, hz, hzS⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ha hzS
      · exact hb hzS
    · right; exact ⟨a, b, hP, rfl⟩

lemma ncard_Gm_lt (G : SimpleGraph V) (S : Set V) (P : V → V → Prop) (hPs hPi)
    (k : ℕ) (hk : {e | ∃ x y, P x y ∧ e = s(x, y)}.ncard ≤ k)
    (hS : k < {e | e ∈ G.edgeSet ∧ Inc S e}.ncard) :
    (Gm G S P hPs hPi).edgeSet.ncard < G.edgeSet.ncard := by
  have hfin : ∀ s : Set (Sym2 V), s.Finite := fun s => Set.toFinite s
  have h1 := Set.ncard_le_ncard (Gm_edgeSet_subset G S P hPs hPi) (hfin _)
  have h2 := Set.ncard_union_le {e | e ∈ G.edgeSet ∧ ¬ Inc S e} {e | ∃ x y, P x y ∧ e = s(x, y)}
  have h3 : {e | e ∈ G.edgeSet ∧ ¬ Inc S e}.ncard + {e | e ∈ G.edgeSet ∧ Inc S e}.ncard =
      G.edgeSet.ncard := by
    rw [← Set.ncard_union_eq _ (hfin _) (hfin _)]
    · congr 1
      ext e; simp only [Set.mem_union, Set.mem_setOf_eq]; tauto
    · rw [Set.disjoint_left]; intro e h1 h2; exact h1.2 h2.2
  omega

lemma Gm_degree_le (G : SimpleGraph V) (S : Set V) (hdeg : ∀ v, G.degree v ≤ 3) (v : V) :
    (Gm G S (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)).degree v ≤ 3 := by
  refine le_trans ?_ (hdeg v)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  simp only [SimpleGraph.mem_neighborFinset, Gm_adj, or_false] at hy ⊢
  exact hy.1

/-- Reduction at a vertex of degree one or two, for any number of colours. -/
lemma reduce_low_gen {k : ℕ} (G : SimpleGraph V) (v : V) (h1 : 1 ≤ G.degree v)
    (h2 : G.degree v ≤ 2) (c' : Sym2 V → Fin k)
    (hc' : Strong (Gm G {v} (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)) c')
    (hF : ∀ a, G.Adj v a → (Forb G {v} c' s(v, a)).card + 2 ≤ k) :
    ∃ c : Sym2 V → Fin k, Strong G c := by
  set S : Set V := {v} with hSdef
  have hex : ∀ a, G.Adj v a → ∀ T : Finset (Fin k), T.card ≤ 1 →
      ∃ p : Fin k, p ∉ Forb G S c' s(v, a) ∧ p ∉ T := by
    intro a ha T hT
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset (Fin k)) ⊆ Forb G S c' s(v, a) ∪ T := by
      intro p _
      by_cases hp : p ∈ Forb G S c' s(v, a)
      · exact mem_union_left _ hp
      · exact mem_union_right _ (hcon p hp)
    have := (card_le_card this).trans (card_union_le _ _)
    simp only [card_univ, Fintype.card_fin] at this
    have := hF a ha
    omega
  obtain ⟨a, ha⟩ : ∃ a, G.Adj v a := by
    have : 0 < (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨a, ha⟩ := card_pos.mp this
    exact ⟨a, by simpa using ha⟩
  obtain ⟨p, hp, -⟩ := hex a ha ∅ (by simp)
  have hNa : ∀ b, G.Adj v b → b ≠ a → ∀ b', G.Adj v b' → b' ≠ a → b' = b := by
    intro b hb hba b' hb' hb'a
    by_contra hne
    have : ({a, b, b'} : Finset V) ⊆ G.neighborFinset v := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simpa
    have := card_le_card this
    rw [card_insert_of_notMem (by simp [hba.symm, hb'a.symm]), card_pair (Ne.symm hne)] at this
    rw [← G.card_neighborFinset_eq_degree] at h2
    omega
  obtain ⟨q, hq⟩ : ∃ q : Fin k, ∀ b, G.Adj v b → b ≠ a → q ∉ Forb G S c' s(v, b) ∧ q ≠ p := by
    by_cases hb : ∃ b, G.Adj v b ∧ b ≠ a
    · obtain ⟨b, hb, hba⟩ := hb
      obtain ⟨q, hq1, hq2⟩ := hex b hb {p} (by simp)
      refine ⟨q, fun b' hb' hb'a => ?_⟩
      rw [hNa b hb hba b' hb' hb'a]; exact ⟨hq1, by simpa using hq2⟩
    · push Not at hb
      exact ⟨p, fun b hb' hba => absurd (hb b hb') hba⟩
  have hedge : ∀ e ∈ G.edgeSet, Inc S e → ∃ b, G.Adj v b ∧ e = s(v, b) := by
    intro e he hS
    obtain ⟨x, hx, hxS⟩ := hS
    rw [hSdef, Set.mem_singleton_iff] at hxS
    subst hxS
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact ⟨b, he, rfl⟩
  have hne' : ∀ b, G.Adj v b → b ≠ a → s(v, b) ≠ s(v, a) := by
    intro b hb hba h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨_, h2⟩
    · exact hba h
    · subst h2; exact G.irrefl hb
  let φ : Sym2 V → Fin k := fun e => if e = s(v, a) then p else q
  have hφ : ∀ b, G.Adj v b → φ s(v, b) ∉ Forb G S c' s(v, b) := by
    intro b hb
    by_cases hba : b = a
    · subst hba; simp [φ, hp]
    · simp only [φ, hne' b hb hba, if_false]; exact (hq b hb hba).1
  refine ⟨_, extend G _ S c' hc' (fun x y hxy hx hy => Gm_adj.mpr (Or.inl ⟨hxy, hx, hy⟩)) φ ?_ ?_⟩
  · intro e he hS f hf hfS hc
    obtain ⟨b, hb, rfl⟩ := hedge e he hS
    exact not_mem_Forb (hφ b hb) hf hfS hc
  · intro e he hS f hf hfS hef _
    obtain ⟨b, hb, rfl⟩ := hedge e he hS
    obtain ⟨b', hb', rfl⟩ := hedge f hf hfS
    have hbb : b ≠ b' := fun h => hef (h ▸ rfl)
    by_cases hba : b = a
    · subst hba
      simp only [φ, hne' b' hb' (Ne.symm hbb), if_true, if_false]; exact (hq b' hb' (Ne.symm hbb)).2.symm
    · by_cases hb'a : b' = a
      · subst hb'a
        simp only [φ, hne' b hb hba, if_true, if_false]; exact (hq b hb hba).2
      · exact absurd (hNa b hb hba b' hb' hb'a) (Ne.symm hbb)

/-- Reduction at a vertex of degree one or two (ten colours, maximum degree three). -/
lemma reduce_low (G : SimpleGraph V) (hdeg : ∀ v, G.degree v ≤ 3) (v : V) (h1 : 1 ≤ G.degree v)
    (h2 : G.degree v ≤ 2) (c' : Sym2 V → Fin 10)
    (hc' : Strong (Gm G {v} (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)) c') :
    ∃ c : Sym2 V → Fin 10, Strong G c := by
  refine reduce_low_gen G v h1 h2 c' hc' (fun a ha => ?_)
  have : (Forb G {v} c' s(v, a)).card ≤ 8 := by
    refine card_image_le.trans ((card_OC_le G {v} hdeg v a).trans ?_)
    have h0 : (OE G {v} v).card = 0 := by rw [OE_of_mem (by simp)]; simp
    have hA : (OE G {v} a).card ≤ 2 := by
      have := card_OE_le_pred G {v} ha.symm (show v ∈ ({v} : Set V) by simp); have := hdeg a; omega
    have hNv : ((G.neighborFinset v).erase a).card ≤ 1 := by
      rw [card_erase_of_mem (by simpa using ha), G.card_neighborFinset_eq_degree]; omega
    have hNa : ((G.neighborFinset a).erase v).card ≤ 2 := by
      rw [card_erase_of_mem (by simpa using ha.symm), G.card_neighborFinset_eq_degree]
      have := hdeg a; omega
    omega
  omega



/-- A graph in which every vertex has degree `0` or `3` and which has an edge has a cycle. -/
lemma not_acyclic (G : SimpleGraph V) (hdeg : ∀ v, G.degree v = 0 ∨ G.degree v = 3)
    (hE : ∃ x y, G.Adj x y) : ¬ G.IsAcyclic := by
  intro hac
  obtain ⟨x0, y0, hxy0⟩ := hE
  haveI : Nonempty V := ⟨x0⟩
  obtain ⟨a, b, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hlen : 1 ≤ p.length := by
    have := hmax x0 y0 (SimpleGraph.Walk.cons hxy0 SimpleGraph.Walk.nil)
      (by simp [SimpleGraph.Walk.isPath_def, hxy0.ne])
    simpa using this
  have hnil : ¬ p.Nil := by
    intro h; rw [SimpleGraph.Walk.nil_iff_length_eq] at h; omega
  -- every neighbour of `b` is the penultimate vertex
  have hall : ∀ w, G.Adj b w → w = p.penultimate := by
    intro w hw
    apply hac.eq_penultimate_of_adj_end hp hw
    by_contra hns
    have := hmax a w (p.concat hw) (hp.concat hns hw)
    simp at this
  have hpos : 0 < G.degree b := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨p.penultimate, by simpa using (p.adj_penultimate hnil).symm⟩
  have h3 : G.degree b = 3 := (hdeg b).resolve_left (by omega)
  have : G.neighborFinset b ⊆ {p.penultimate} := by
    intro w hw; simp only [mem_singleton]; exact hall w (by simpa using hw)
  have := card_le_card this
  rw [G.card_neighborFinset_eq_degree, h3] at this
  simp at this

/-- A cycle of length `m` given by an injective map from `ZMod m`. -/
def HasCyc (G : SimpleGraph V) (m : ℕ) : Prop :=
  3 ≤ m ∧ ∃ f : ZMod m → V, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (i + 1))

lemma hasCyc_of_walk (G : SimpleGraph V) {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    HasCyc G w.length := by
  have h3 := hw.three_le_length
  refine ⟨h3, ?_⟩
  have : NeZero w.length := ⟨by omega⟩
  refine ⟨fun i => w.getVert i.val, ?_, ?_⟩
  · intro i j hij
    have hi := ZMod.val_lt i
    have hj := ZMod.val_lt j
    have := hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij
    exact ZMod.val_injective _ this
  · intro i
    have hi := ZMod.val_lt i
    by_cases hlt : i.val + 1 < w.length
    · have hv : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega)]; exact Nat.mod_eq_of_lt hlt
      simp only [hv]
      exact w.adj_getVert_succ (by omega)
    · have heq : i.val + 1 = w.length := by omega
      have hv : (i + 1).val = 0 := by
        rw [ZMod.val_add, ZMod.val_one'' (by omega), heq, Nat.mod_self]
      simp only [hv, SimpleGraph.Walk.getVert_zero]
      have := w.adj_getVert_succ (i := i.val) (by omega)
      rwa [heq, SimpleGraph.Walk.getVert_length] at this

/-- Building a cycle from a function on `ℕ`. -/
lemma hasCyc_of_nat (G : SimpleGraph V) (m : ℕ) (hm : 3 ≤ m) (g : ℕ → V)
    (hinj : ∀ i j, i < m → j < m → g i = g j → i = j)
    (hadj : ∀ k, k + 1 < m → G.Adj (g k) (g (k + 1))) (hcl : G.Adj (g (m - 1)) (g 0)) :
    HasCyc G m := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨hm, fun i => g i.val, fun i j hij => ZMod.val_injective _ (hinj _ _ (ZMod.val_lt i)
    (ZMod.val_lt j) hij), fun i => ?_⟩
  have hi := ZMod.val_lt i
  by_cases hlt : i.val + 1 < m
  · have hv : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega)]; exact Nat.mod_eq_of_lt hlt
    simp only [hv]; exact hadj _ hlt
  · have heq : i.val = m - 1 := by omega
    have hv : (i + 1).val = 0 := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega), heq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hv, heq]; exact hcl


/-- Data of a shortest cycle. -/
structure SC (G : SimpleGraph V) (n : ℕ) where
  v : ZMod n → V
  inj : Function.Injective v
  adj : ∀ i, G.Adj (v i) (v (i + 1))
  three : 3 ≤ n
  min : ∀ m, m < n → ¬ HasCyc G m
  deg : ∀ x, G.degree x = 0 ∨ G.degree x = 3

variable {G : SimpleGraph V} {n : ℕ}

lemma SC.neZero (C : SC G n) : NeZero n := ⟨by have := C.three; omega⟩

/-- The arc bound: an arc of the shortest cycle closed by an outside path of `k` vertices. -/
lemma SC.arc_bound (C : SC G n) (a : ZMod n) (d : ℕ) (hd : d < n) (k : ℕ) (w : ℕ → V)
    (hout : ∀ j, j < k → ∀ i, w j ≠ C.v i)
    (hwinj : ∀ j j', j < k → j' < k → w j = w j' → j = j')
    (hch : ∀ j, j + 1 < k → G.Adj (w j) (w (j + 1)))
    (hs : 0 < k → G.Adj (C.v (a + d)) (w 0))
    (he : 0 < k → G.Adj (w (k - 1)) (C.v a))
    (h0 : k = 0 → G.Adj (C.v (a + d)) (C.v a))
    (h3 : 3 ≤ d + k + 1) : n ≤ d + k + 1 := by
  have := C.neZero
  by_contra hlt
  push Not at hlt
  apply C.min (d + k + 1) hlt
  refine hasCyc_of_nat G (d + k + 1) h3 (fun j => if j ≤ d then C.v (a + j) else w (j - d - 1))
    ?_ ?_ ?_
  · intro i j hi hj hij
    by_cases hid : i ≤ d <;> by_cases hjd : j ≤ d <;> simp only [hid, hjd, if_true, if_false] at hij
    · have h := C.inj hij
      have h2 : ((i : ℕ) : ZMod n) = (j : ℕ) := by linear_combination h
      rw [ZMod.natCast_eq_natCast_iff'] at h2
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    · exact absurd hij.symm (hout _ (by omega) _)
    · exact absurd hij (hout _ (by omega) _)
    · have := hwinj _ _ (by omega) (by omega) hij; omega
  · intro j hj
    by_cases hjd : j + 1 ≤ d
    · simp only [show j ≤ d by omega, hjd, if_true]
      have := C.adj (a + j)
      rwa [add_assoc, ← Nat.cast_one, ← Nat.cast_add] at this
    · by_cases hjd' : j ≤ d
      · have hjeq : j = d := by omega
        subst hjeq
        simp only [le_refl, if_true, show ¬ j + 1 ≤ j by omega, if_false,
          show j + 1 - j - 1 = 0 by omega]
        exact hs (by omega)
      · simp only [hjd', hjd, if_false]
        have := hch (j - d - 1) (by omega)
        rwa [show j - d - 1 + 1 = j + 1 - d - 1 by omega] at this
  · by_cases hk : k = 0
    · subst hk
      simp only [Nat.add_zero, Nat.add_sub_cancel, le_refl, if_true, Nat.zero_le, Nat.cast_zero,
        add_zero]
      exact h0 rfl
    · simp only [show ¬ d + k + 1 - 1 ≤ d by omega, if_false, Nat.zero_le, if_true,
        Nat.cast_zero, add_zero]
      rw [show d + k + 1 - 1 - d - 1 = k - 1 by omega]
      exact he (by omega)

/-- No chords. -/
lemma SC.chord (C : SC G n) {a b : ZMod n} (h : G.Adj (C.v a) (C.v b)) : b = a + 1 ∨ a = b + 1 := by
  have := C.neZero
  set d := (b - a).val with hd
  have hdlt : d < n := ZMod.val_lt _
  have hb : b = a + (d : ℕ) := by rw [hd, ZMod.natCast_zmod_val]; ring
  by_cases h1 : d = 1
  · left; rw [hb, h1]; simp
  by_cases h2 : d = n - 1
  · right
    rw [hb, h2, Nat.cast_sub (by have := C.three; omega)]; simp
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0] at hb; simp at hb; subst hb; exact G.irrefl h
  exfalso
  have := C.arc_bound a d hdlt 0 (fun _ => C.v 0) (fun j hj => absurd hj (by omega))
    (fun j _ hj => absurd hj (by omega)) (fun j hj => absurd hj (by omega))
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    (fun _ => by rw [← hb]; exact h.symm) (by omega)
  omega


lemma natCast_inj_lt {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n) :
    ((a : ZMod n) = (b : ZMod n)) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

lemma SC.sub_eq (C : SC G n) (a b : ZMod n) : b = a + (((b - a).val : ℕ) : ZMod n) := by
  have := C.neZero; rw [ZMod.natCast_zmod_val]; ring

lemma SC.pm_ne (C : SC G n) (i : ZMod n) : i - 1 ≠ i + 1 := by
  have := C.neZero
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by push_cast; linear_combination -h
  rw [natCast_inj_lt (by have := C.three; omega) (by have := C.three; omega)] at h2
  omega

lemma SC.deg3 (C : SC G n) (i : ZMod n) : G.degree (C.v i) = 3 := by
  refine (C.deg _).resolve_left (fun h => ?_)
  have : 0 < G.degree (C.v i) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨C.v (i + 1), by simpa using C.adj i⟩
  omega

lemma SC.adj' (C : SC G n) (i : ZMod n) : G.Adj (C.v i) (C.v (i - 1)) := by
  have := C.adj (i - 1); rw [sub_add_cancel] at this; exact this.symm

lemma SC.exists_u (C : SC G n) (i : ZMod n) :
    ∃ u, G.Adj (C.v i) u ∧ u ≠ C.v (i - 1) ∧ u ≠ C.v (i + 1) := by
  by_contra hcon
  push Not at hcon
  have hsub : G.neighborFinset (C.v i) ⊆ {C.v (i - 1), C.v (i + 1)} := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [mem_insert, mem_singleton]
    by_cases h : w = C.v (i - 1)
    · exact Or.inl h
    · exact Or.inr (hcon w hw h)
  have := (card_le_card hsub).trans (card_le_two)
  rw [G.card_neighborFinset_eq_degree, C.deg3] at this
  omega

/-- The third neighbour. -/
noncomputable def SC.u (C : SC G n) (i : ZMod n) : V := Classical.choose (C.exists_u i)

lemma SC.u_spec (C : SC G n) (i : ZMod n) :
    G.Adj (C.v i) (C.u i) ∧ C.u i ≠ C.v (i - 1) ∧ C.u i ≠ C.v (i + 1) :=
  Classical.choose_spec (C.exists_u i)

lemma SC.nbr (C : SC G n) (i : ZMod n) (w : V) :
    G.Adj (C.v i) w ↔ w = C.v (i - 1) ∨ w = C.v (i + 1) ∨ w = C.u i := by
  constructor
  · intro hw
    by_contra hcon
    push Not at hcon
    have hsub : insert w ({C.v (i - 1), C.v (i + 1), C.u i} : Finset V) ⊆
        G.neighborFinset (C.v i) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl
      · exact hw
      · exact C.adj' i
      · exact C.adj i
      · exact (C.u_spec i).1
    have h := card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, C.deg3, card_insert_of_notMem (by simp [hcon.1, hcon.2.1, hcon.2.2]),
      card_insert_of_notMem (by simp [C.inj.ne (C.pm_ne i), (C.u_spec i).2.1.symm]),
      card_pair (C.u_spec i).2.2.symm] at h
    omega
  · rintro (rfl | rfl | rfl)
    · exact C.adj' i
    · exact C.adj i
    · exact (C.u_spec i).1

lemma SC.u_out (C : SC G n) (i j : ZMod n) : C.u i ≠ C.v j := by
  intro h
  have hadj := (C.u_spec i).1
  rw [h] at hadj
  rcases C.chord hadj with rfl | rfl
  · exact (C.u_spec i).2.2 h
  · have := (C.u_spec (j + 1)).2.1; rw [add_sub_cancel_right] at this; exact this h

lemma SC.u_inj (C : SC G n) (h5 : 5 ≤ n) {i j : ZMod n} (h : C.u i = C.u j) : i = j := by
  have := C.neZero
  by_contra hij
  have key : ∀ a b : ZMod n, a ≠ b → C.u a = C.u b → (b - a).val ≤ n - 3 → False := by
    intro a b hab hu hd
    have hb := C.sub_eq a b
    have hd0 : (b - a).val ≠ 0 := by
      intro h0; rw [h0] at hb; simp at hb; exact hab hb.symm
    have := C.arc_bound a (b - a).val (ZMod.val_lt _) 1 (fun _ => C.u a)
      (fun j _ i => C.u_out a i) (fun j j' hj hj' _ => by omega) (fun j hj => absurd hj (by omega))
      (fun _ => by rw [← hb, hu]; exact (C.u_spec b).1)
      (fun _ => (C.u_spec a).1.symm) (fun h => absurd h (by omega)) (by omega)
    omega
  by_cases hd : (j - i).val ≤ n - 3
  · exact key i j hij h hd
  · apply key j i (Ne.symm hij) h.symm
    have h1 : (i - j).val = n - (j - i).val := by
      rw [show i - j = -(j - i) by ring, ZMod.neg_val, if_neg]
      intro h0; rw [sub_eq_zero] at h0; exact hij h0.symm
    have := ZMod.val_lt (j - i)
    omega

lemma SC.v_adj_u (C : SC G n) (h5 : 5 ≤ n) {i j : ZMod n} (h : G.Adj (C.v j) (C.u i)) : j = i := by
  rcases (C.nbr j _).mp h with h | h | h
  · exact absurd h (C.u_out _ _)
  · exact absurd h (C.u_out _ _)
  · exact (C.u_inj h5 h).symm

lemma SC.u_nadj (C : SC G n) (h7 : 7 ≤ n) (i j : ZMod n) : ¬ G.Adj (C.u i) (C.u j) := by
  have := C.neZero
  intro hadj
  have hij : i ≠ j := by rintro rfl; exact G.irrefl hadj
  have key : ∀ a b : ZMod n, a ≠ b → G.Adj (C.u a) (C.u b) → (b - a).val ≤ n - 4 → False := by
    intro a b hab hu hd
    have hb := C.sub_eq a b
    have hne : C.u b ≠ C.u a := fun h => hab (C.u_inj (by omega) h).symm
    have := C.arc_bound a (b - a).val (ZMod.val_lt _) 2 (fun j => if j = 0 then C.u b else C.u a)
      (fun j _ i => by split_ifs <;> exact C.u_out _ i)
      (fun j j' hj hj' hjj => by
        by_contra hne'
        have : (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp at hjj; exact hne hjj
        · simp at hjj; exact hne hjj.symm)
      (fun j hj => by
        have : j = 0 := by omega
        subst this; simp; exact hu.symm)
      (fun _ => by simpa [← hb] using (C.u_spec b).1)
      (fun _ => by simp; exact (C.u_spec a).1.symm) (fun h => absurd h (by omega)) (by
        have : (b - a).val ≠ 0 := by
          intro h0; rw [h0] at hb; simp at hb; exact hab hb.symm
        omega)
    omega
  by_cases hd : (j - i).val ≤ n - 4
  · exact key i j hij hadj hd
  · apply key j i (Ne.symm hij) hadj.symm
    have h1 : (i - j).val = n - (j - i).val := by
      rw [show i - j = -(j - i) by ring, ZMod.neg_val, if_neg]
      intro h0; rw [sub_eq_zero] at h0; exact hij h0.symm
    have := ZMod.val_lt (j - i)
    omega



/-- The cycle edges and pendant edges. -/
def SC.E (C : SC G n) (i : ZMod n) : Sym2 V := s(C.v (i - 1), C.v i)
noncomputable def SC.F (C : SC G n) (i : ZMod n) : Sym2 V := s(C.v i, C.u i)

lemma SC.E_inj (C : SC G n) {i j : ZMod n} (h : C.E i = C.E j) : i = j := by
  have := C.neZero
  simp only [SC.E, Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact C.inj h
  · have h1' := C.inj h1
    have h2' := C.inj h2
    exfalso
    apply C.pm_ne i
    have h3 : i = i - 1 - 1 := by rw [h1']; exact h2'
    linear_combination -h3

lemma SC.E_ne_F (C : SC G n) (i j : ZMod n) : C.E i ≠ C.F j := by
  intro h
  simp only [SC.E, SC.F] at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨h, _⟩
  · exact C.u_out j i h.symm
  · exact C.u_out j _ h.symm

lemma SC.F_inj (C : SC G n) {i j : ZMod n} (h : C.F i = C.F j) : i = j := by
  simp only [SC.F, Sym2.eq_iff] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact C.inj h
  · exact absurd h.symm (C.u_out _ _)

lemma SC.E_mem (C : SC G n) (i : ZMod n) : C.E i ∈ G.edgeSet := C.adj' i |>.symm

lemma SC.F_mem (C : SC G n) (i : ZMod n) : C.F i ∈ G.edgeSet := (C.u_spec i).1

/-- Every edge meeting the cycle is a cycle edge or a pendant edge. -/
lemma SC.inc_cases (C : SC G n) (e : Sym2 V) (he : e ∈ G.edgeSet) (hS : Inc (Set.range C.v) e) :
    (∃ i, e = C.E i) ∨ (∃ i, e = C.F i) := by
  obtain ⟨x, hx, j, rfl⟩ := hS
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  rcases (C.nbr j y).mp he with rfl | rfl | rfl
  · left; exact ⟨j, Sym2.eq_swap⟩
  · left; refine ⟨j + 1, ?_⟩; simp [SC.E]
  · right; exact ⟨j, rfl⟩

/-- The generic extension step for the cycle. -/
lemma SC.extend_cycle (C : SC G n) (P : V → V → Prop) (hPs hPi)
    (c' : Sym2 V → Fin 10) (hc' : Strong (Gm G (Set.range C.v) P hPs hPi) c')
    (ce cf : ZMod n → Fin 10)
    (hce : ∀ i, ce i ∉ Forb G (Set.range C.v) c' (C.E i))
    (hcf : ∀ i, cf i ∉ Forb G (Set.range C.v) c' (C.F i))
    (hEE : ∀ i j, i ≠ j → Conf G (C.E i) (C.E j) → ce i ≠ ce j)
    (hEF : ∀ i j, Conf G (C.E i) (C.F j) → ce i ≠ cf j)
    (hFF : ∀ i j, i ≠ j → Conf G (C.F i) (C.F j) → cf i ≠ cf j) :
    ∃ c : Sym2 V → Fin 10, Strong G c := by
  set S := Set.range C.v
  let φ : Sym2 V → Fin 10 := fun e =>
    if h : ∃ i, e = C.E i then ce (Classical.choose h)
    else if h' : ∃ i, e = C.F i then cf (Classical.choose h') else 0
  have hφE : ∀ i, φ (C.E i) = ce i := by
    intro i
    have h : ∃ j, C.E i = C.E j := ⟨i, rfl⟩
    simp only [φ, h, dif_pos]
    rw [C.E_inj (Classical.choose_spec h).symm]
  have hφF : ∀ i, φ (C.F i) = cf i := by
    intro i
    have h : ¬ ∃ j, C.F i = C.E j := fun ⟨j, hj⟩ => C.E_ne_F j i hj.symm
    have h' : ∃ j, C.F i = C.F j := ⟨i, rfl⟩
    simp only [φ, h, h', dif_pos, dif_neg, not_false_eq_true]
    rw [C.F_inj (Classical.choose_spec h').symm]
  refine ⟨_, extend G _ S c' hc' (fun x y hxy hx hy => Gm_adj.mpr (Or.inl ⟨hxy, hx, hy⟩)) φ ?_ ?_⟩
  · intro e he hS f hf hfS hc
    rcases C.inc_cases e he hS with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [hφE]; exact not_mem_Forb (hce i) hf hfS hc
    · rw [hφF]; exact not_mem_Forb (hcf i) hf hfS hc
  · intro e he hS f hf hfS hef hc
    rcases C.inc_cases e he hS with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases C.inc_cases f hf hfS with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hφE, hφE]; exact hEE i j (fun h => hef (h ▸ rfl)) hc
    · rw [hφE, hφF]; exact hEF i j hc
    · rw [hφF, hφE]; exact (hEF j i hc.symm).symm
    · rw [hφF, hφF]; exact hFF i j (fun h => hef (h ▸ rfl)) hc



/-- The abstract cyclic lemma (proved separately). -/
def ACLn (n : ℕ) : Prop := ∀ (A L : ZMod n → Finset (Fin 10))
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card) (hAL : ∀ i, Disjoint (A i) (L i))
    (h13 : Disjoint (A 1) (A 3)) (h24 : Disjoint (A 2) (A 4))
    (hγ1 : ∃ γ ∈ L 1, γ ∈ L 3) (hγ2 : ∃ γ ∈ L 2, γ ∈ L 4),
    ∃ ce cf : ZMod n → Fin 10, (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
      (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
        ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1))

/-- The abstract cyclic lemma with list bonuses `q` and extra pendant conflicts `R`. -/
def ACLG (n : ℕ) (q : ZMod n → ℕ) (R : ZMod n → ZMod n → Prop) : Prop :=
  ∀ (A L : ZMod n → Finset (Fin 10))
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 + q i ≤ (L i).card) (hAL : ∀ i, Disjoint (A i) (L i))
    (h13 : Disjoint (A 1) (A 3)) (h24 : Disjoint (A 2) (A 4))
    (hγ1 : ∃ γ ∈ L 1, γ ∈ L 3) (hγ2 : ∃ γ ∈ L 2, γ ∈ L 4),
    ∃ ce cf : ZMod n → Fin 10, (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
      (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
        ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1)) ∧ (∀ i j, R i j → cf i ≠ cf j)

/-- The abstract cyclic lemma for long cycles (proved separately). -/
def ACLStmt : Prop := ∀ n : ℕ, 6 ≤ n → ACLn n

lemma SC.v_adj_u' (C : SC G n) (hI : Function.Injective C.u) {i j : ZMod n}
    (h : G.Adj (C.v j) (C.u i)) : j = i := by
  rcases (C.nbr j _).mp h with h | h | h
  · exact absurd h (C.u_out _ _)
  · exact absurd h (C.u_out _ _)
  · exact (hI h).symm

/-- Index relation coming from equality or adjacency of cycle vertices. -/
lemma SC.rel (C : SC G n) {a b : ZMod n} (h : C.v a = C.v b ∨ G.Adj (C.v a) (C.v b)) :
    b = a ∨ b = a + 1 ∨ a = b + 1 := by
  rcases h with h | h
  · exact Or.inl (C.inj h).symm
  · rcases C.chord h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

lemma SC.conf_EE (C : SC G n) {i j : ZMod n} (hij : i ≠ j) (h : Conf G (C.E i) (C.E j)) :
    j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  simp only [SC.E, Sym2.mem_iff] at hx hy
  have key : ∀ a b : ZMod n, (a = i - 1 ∨ a = i) → (b = j - 1 ∨ b = j) →
      (b = a ∨ b = a + 1 ∨ a = b + 1) → j = i + 1 ∨ j = i + 2 ∨ i = j + 1 ∨ i = j + 2 := by
    intro a b ha hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hab with h | h | h
    all_goals first
      | (exfalso; apply hij; linear_combination h)
      | (exfalso; apply hij; linear_combination -h)
      | (left; linear_combination h)
      | (left; linear_combination -h)
      | (right; left; linear_combination h)
      | (right; left; linear_combination -h)
      | (right; right; left; linear_combination h)
      | (right; right; left; linear_combination -h)
      | (right; right; right; linear_combination h)
      | (right; right; right; linear_combination -h)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact key _ _ (Or.inl rfl) (Or.inl rfl) (C.rel hxy)
  · exact key _ _ (Or.inl rfl) (Or.inr rfl) (C.rel hxy)
  · exact key _ _ (Or.inr rfl) (Or.inl rfl) (C.rel hxy)
  · exact key _ _ (Or.inr rfl) (Or.inr rfl) (C.rel hxy)


lemma SC.conf_EF (C : SC G n) (hI : Function.Injective C.u) {i j : ZMod n} (h : Conf G (C.E i) (C.F j)) :
    j = i - 2 ∨ j = i - 1 ∨ j = i ∨ j = i + 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  simp only [SC.E, SC.F, Sym2.mem_iff] at hx hy
  have key : ∀ a : ZMod n, (a = i - 1 ∨ a = i) → (j = a ∨ j = a + 1 ∨ a = j + 1) →
      j = i - 2 ∨ j = i - 1 ∨ j = i ∨ j = i + 1 := by
    intro a ha hab
    rcases ha with rfl | rfl <;> rcases hab with h | h | h
    all_goals first
      | (left; linear_combination h)
      | (right; left; linear_combination h)
      | (right; right; left; linear_combination h)
      | (right; right; right; linear_combination h)
      | (left; linear_combination -h)
      | (right; left; linear_combination -h)
      | (right; right; left; linear_combination -h)
      | (right; right; right; linear_combination -h)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact key _ (Or.inl rfl) (C.rel hxy)
  · rcases hxy with h | h
    · exact absurd h.symm (C.u_out _ _)
    · exact key _ (Or.inl rfl) (Or.inl (C.v_adj_u' hI h).symm)
  · exact key _ (Or.inr rfl) (C.rel hxy)
  · rcases hxy with h | h
    · exact absurd h.symm (C.u_out _ _)
    · exact key _ (Or.inr rfl) (Or.inl (C.v_adj_u' hI h).symm)

lemma SC.conf_FF (C : SC G n) (hI : Function.Injective C.u) (hU : ∀ i j, ¬ G.Adj (C.u i) (C.u j)) {i j : ZMod n}
    (hij : i ≠ j) (h : Conf G (C.F i) (C.F j)) : j = i + 1 ∨ i = j + 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  simp only [SC.F, Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rcases C.rel hxy with h | h | h
    · exact absurd h.symm hij
    · exact Or.inl h
    · exact Or.inr h
  · rcases hxy with h | h
    · exact absurd h.symm (C.u_out _ _)
    · exact absurd (C.v_adj_u' hI h) hij
  · rcases hxy with h | h
    · exact absurd h (C.u_out _ _)
    · exact absurd (C.v_adj_u' hI h.symm).symm hij
  · rcases hxy with h | h
    · exact absurd (hI h) hij
    · exact absurd h (hU _ _)



lemma old_mem_Gm {G : SimpleGraph V} {S : Set V} {P : V → V → Prop}
    {hPs : ∀ x y, P x y → P y x} {hPi : ∀ x, ¬ P x x} {f : Sym2 V}
    (hf : f ∈ G.edgeSet) (hS : ¬ Inc S f) : f ∈ (Gm G S P hPs hPi).edgeSet := by
  induction f using Sym2.ind with
  | _ a b =>
    show (Gm G S P hPs hPi).Adj a b
    exact Or.inl ⟨hf, fun h => hS ⟨a, Sym2.mem_mk_left a b, h⟩,
      fun h => hS ⟨b, Sym2.mem_mk_right a b, h⟩⟩

lemma OE_sub_edgeSet {G : SimpleGraph V} {S : Set V} {x : V} {f : Sym2 V} (hf : f ∈ OE G S x) :
    f ∈ G.edgeSet ∧ ¬ Inc S f ∧ x ∈ f := by
  obtain ⟨y, hxy, hx, hy, rfl⟩ := mem_OE_iff.mp hf
  refine ⟨hxy, ?_, Sym2.mem_mk_left x y⟩
  rintro ⟨z, hz, hzS⟩
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact hx hzS
  · exact hy hzS

/-- Degree bound for `Gm` with extra edges. -/
lemma Gm_degree_le' (G : SimpleGraph V) (S : Set V) (P : V → V → Prop) (hPs hPi)
    (hdeg : ∀ v, G.degree v ≤ 3)
    (hP : ∀ x y, P x y → (∃ w ∈ S, G.Adj x w) ∧ ∀ y', P x y' → y' = y) (x : V) :
    (Gm G S P hPs hPi).degree x ≤ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hx : ∃ y, P x y
  · obtain ⟨y0, hy0⟩ := hx
    obtain ⟨⟨w, hwS, hxw⟩, huniq⟩ := hP x y0 hy0
    have hsub : (Gm G S P hPs hPi).neighborFinset x ⊆ insert y0 ((G.neighborFinset x).erase w) := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset, Gm_adj] at hz
      rcases hz with ⟨hxz, _, hzS⟩ | hP'
      · refine mem_insert_of_mem (mem_erase.mpr ⟨?_, by simpa using hxz⟩)
        rintro rfl; exact hzS hwS
      · rw [huniq z hP']; exact mem_insert_self _ _
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    rw [card_erase_of_mem (by simpa using hxw), G.card_neighborFinset_eq_degree]
    have := hdeg x; omega
  · push Not at hx
    have hsub : (Gm G S P hPs hPi).neighborFinset x ⊆ G.neighborFinset x := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset, Gm_adj] at hz
      rcases hz with ⟨hxz, _⟩ | hP'
      · simpa using hxz
      · exact absurd hP' (hx z)
    refine (card_le_card hsub).trans ?_
    rw [G.card_neighborFinset_eq_degree]; exact hdeg x

variable {G : SimpleGraph V} {n : ℕ}

/-- Old edges conflicting with a cycle edge sit at `u (i-1)` or `u i`. -/
lemma SC.old_conf_E (C : SC G n) {i : ZMod n} {f : Sym2 V} (hf : f ∈ G.edgeSet)
    (hS : ¬ Inc (Set.range C.v) f) (hc : Conf G (C.E i) f) :
    f ∈ OE G (Set.range C.v) (C.u (i - 1)) ∨ f ∈ OE G (Set.range C.v) (C.u i) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  have hyS : y ∉ Set.range C.v := fun h => hS ⟨y, hy, h⟩
  simp only [SC.E, Sym2.mem_iff] at hx
  have key : ∀ a, x = C.v a → f ∈ OE G (Set.range C.v) (C.u a) := by
    intro a hxa
    subst hxa
    rcases hxy with rfl | hadj
    · exact absurd ⟨a, rfl⟩ hyS
    · rcases (C.nbr a y).mp hadj with rfl | rfl | rfl
      · exact absurd ⟨_, rfl⟩ hyS
      · exact absurd ⟨_, rfl⟩ hyS
      · exact mem_OE hf hS hy
  rcases hx with h | h
  · exact Or.inl (key _ h)
  · exact Or.inr (key _ h)

/-- Old edges conflicting with a pendant edge. -/
lemma SC.old_conf_F (C : SC G n) {i : ZMod n} {f : Sym2 V} (hf : f ∈ G.edgeSet)
    (hS : ¬ Inc (Set.range C.v) f) (hc : Conf G (C.F i) f) :
    f ∈ OE G (Set.range C.v) (C.u i) ∨
      ∃ z, G.Adj (C.u i) z ∧ z ∉ Set.range C.v ∧ f ∈ OE G (Set.range C.v) z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hc
  have hyS : y ∉ Set.range C.v := fun h => hS ⟨y, hy, h⟩
  simp only [SC.F, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · rcases hxy with rfl | hadj
    · exact absurd ⟨i, rfl⟩ hyS
    · rcases (C.nbr i y).mp hadj with rfl | rfl | rfl
      · exact absurd ⟨_, rfl⟩ hyS
      · exact absurd ⟨_, rfl⟩ hyS
      · exact Or.inl (mem_OE hf hS hy)
  · rcases hxy with rfl | hadj
    · exact Or.inl (mem_OE hf hS hy)
    · exact Or.inr ⟨y, hadj, hyS, mem_OE hf hS hy⟩

lemma SC.deg_u (C : SC G n) (i : ZMod n) : G.degree (C.u i) = 3 := by
  refine (C.deg _).resolve_left (fun h => ?_)
  have : 0 < G.degree (C.u i) := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨C.v i, by simpa using (C.u_spec i).1.symm⟩
  omega

/-- The forbidden set of a pendant edge has at most six colours. -/
lemma SC.card_Forb_F (C : SC G n) (c' : Sym2 V → Fin 10) (hdeg : ∀ x, G.degree x ≤ 3) (i : ZMod n) :
    (Forb G (Set.range C.v) c' (C.F i)).card ≤ 6 := by
  set S := Set.range C.v
  have hsub : OC G S (C.F i) ⊆ OE G S (C.u i) ∪
      ((G.neighborFinset (C.u i)).filter (fun z => z ∉ S)).biUnion (fun z => OE G S z \ OE G S (C.u i)) := by
    intro f hf
    simp only [OC, mem_filter, mem_univ, true_and] at hf
    rcases C.old_conf_F hf.1 hf.2.1 hf.2.2 with h | ⟨z, hz, hzS, hfz⟩
    · exact mem_union_left _ h
    · by_cases hfu : f ∈ OE G S (C.u i)
      · exact mem_union_left _ hfu
      · exact mem_union_right _ (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨by simpa using hz, hzS⟩, mem_sdiff.mpr ⟨hfz, hfu⟩⟩)
  rw [Forb_eq]
  refine card_image_le.trans ((card_le_card hsub).trans ((card_union_le _ _).trans ?_))
  have h1 : (OE G S (C.u i)).card ≤ 2 := by
    have := card_OE_le_pred G S (C.u_spec i).1.symm (show C.v i ∈ S from ⟨i, rfl⟩)
    have := C.deg_u i; omega
  have h2 : ((G.neighborFinset (C.u i)).filter (fun z => z ∉ S)).card ≤ 2 := by
    have : (G.neighborFinset (C.u i)).filter (fun z => z ∉ S) ⊆ (G.neighborFinset (C.u i)).erase (C.v i) := by
      intro z hz
      simp only [mem_filter] at hz
      exact mem_erase.mpr ⟨fun h => hz.2 (h ▸ ⟨i, rfl⟩), hz.1⟩
    refine (card_le_card this).trans ?_
    rw [card_erase_of_mem (by simpa using (C.u_spec i).1.symm), G.card_neighborFinset_eq_degree, C.deg_u]
  have h3 : (((G.neighborFinset (C.u i)).filter (fun z => z ∉ S)).biUnion
      (fun z => OE G S z \ OE G S (C.u i))).card ≤ 4 := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 (fun z hz => ?_)).trans ?_)
    · simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hz
      have := card_OE_sdiff_le G S hz.1.symm
      have := hdeg z
      omega
    · simp only [smul_eq_mul]; omega
  omega


variable {G : SimpleGraph V} {n : ℕ}

lemma SC.card_OE_u (C : SC G n) (hdeg : ∀ x, G.degree x ≤ 3) (i : ZMod n) :
    (OE G (Set.range C.v) (C.u i)).card ≤ 2 := by
  have := card_OE_le_pred G (Set.range C.v) (C.u_spec i).1.symm (show C.v i ∈ Set.range C.v from ⟨i, rfl⟩)
  have := hdeg (C.u i); omega

lemma SC.Forb_E_sub (C : SC G n) (c' : Sym2 V → Fin 10) (i : ZMod n) :
    Forb G (Set.range C.v) c' (C.E i) ⊆
      (OE G (Set.range C.v) (C.u (i - 1))).image c' ∪ (OE G (Set.range C.v) (C.u i)).image c' := by
  intro a hmem
  rw [Forb_eq] at hmem
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hmem
  simp only [OC, mem_filter, mem_univ, true_and] at hf
  rcases C.old_conf_E hf.1 hf.2.1 hf.2.2 with h | h
  · exact mem_union_left _ (mem_image_of_mem c' h)
  · exact mem_union_right _ (mem_image_of_mem c' h)

lemma SC.card_Forb_E (C : SC G n) (c' : Sym2 V → Fin 10) (hdeg : ∀ x, G.degree x ≤ 3) (i : ZMod n) :
    (Forb G (Set.range C.v) c' (C.E i)).card ≤ 4 := by
  refine (card_le_card (C.Forb_E_sub c' i)).trans ((card_union_le _ _).trans ?_)
  have h1 : ((OE G (Set.range C.v) (C.u (i - 1))).image c').card ≤ 2 :=
    card_image_le.trans (C.card_OE_u hdeg (i - 1))
  have h2 : ((OE G (Set.range C.v) (C.u i)).image c').card ≤ 2 :=
    card_image_le.trans (C.card_OE_u hdeg i)
  omega

/-- The induction hypothesis applied to `G` minus the cycle. -/
lemma SC.colour_minus (C : SC G n) (hdeg : ∀ x, G.degree x ≤ 3)
    (IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c) :
    ∃ c' : Sym2 V → Fin 10,
      Strong (Gm G (Set.range C.v) (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)) c' := by
  apply IH _ _ (Gm_degree_le G _ hdeg)
  apply ncard_Gm_lt G _ _ _ _ 0 (by simp)
  rw [Set.ncard_pos (Set.toFinite _)]
  exact ⟨C.E 0, C.E_mem 0, C.v 0, Sym2.mem_mk_right _ _, ⟨0, rfl⟩⟩

/-- Distinct representatives by first fit. -/
lemma greedy_distinct : ∀ (m : ℕ) (L : Fin m → Finset (Fin 10)), (∀ i : Fin m, (i : ℕ) < (L i).card) →
    ∃ c : Fin m → Fin 10, Function.Injective c ∧ ∀ i, c i ∈ L i
  | 0, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, L, hL => by
    obtain ⟨c, hc, hcL⟩ := greedy_distinct m (fun i => L i.castSucc) (fun i => hL i.castSucc)
    have : ((univ : Finset (Fin m)).image c).card < (L (Fin.last m)).card := by
      refine card_image_le.trans_lt ?_
      simpa using hL (Fin.last m)
    obtain ⟨a, haL, hanot⟩ := exists_mem_notMem_of_card_lt_card this
    refine ⟨Fin.lastCases a c, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · rfl
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact absurd (mem_image.mpr ⟨_, mem_univ _, hij.symm⟩) hanot
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hij
        exact absurd (mem_image.mpr ⟨_, mem_univ _, hij⟩) hanot
      · simp only [Fin.lastCases_castSucc] at hij
        rw [hc hij]
    · intro i
      induction i using Fin.lastCases
      · simpa using haL
      · simpa using hcL _

/-- Triangles. -/
lemma SC.tri (C : SC G 3) (hdeg : ∀ x, G.degree x ≤ 3)
    (IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c) :
    ∃ c : Sym2 V → Fin 10, Strong G c := by
  obtain ⟨c', hc'⟩ := C.colour_minus hdeg IH
  let LE : ZMod 3 → Finset (Fin 10) := fun i => univ \ Forb G (Set.range C.v) c' (C.E i)
  let LF : ZMod 3 → Finset (Fin 10) := fun i => univ \ Forb G (Set.range C.v) c' (C.F i)
  have hLE : ∀ i, 6 ≤ (LE i).card := by
    intro i
    have := C.card_Forb_E c' hdeg i
    simp only [LE, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hLF : ∀ i, 4 ≤ (LF i).card := by
    intro i
    have := C.card_Forb_F c' hdeg i
    simp only [LF, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  let L : Fin 6 → Finset (Fin 10) := fun k =>
    if k.val < 3 then LF ((k.val : ℕ) : ZMod 3) else LE ((k.val - 3 : ℕ) : ZMod 3)
  obtain ⟨c, hc, hcL⟩ := greedy_distinct 6 L (by
    intro k
    simp only [L]
    split_ifs with h
    · have := hLF ((k.val : ℕ) : ZMod 3); omega
    · have := hLE ((k.val - 3 : ℕ) : ZMod 3); have := k.isLt; omega)
  have hv : ∀ i : ZMod 3, i.val < 3 := fun i => ZMod.val_lt i
  let cf : ZMod 3 → Fin 10 := fun i => c ⟨i.val, by have := hv i; omega⟩
  let ce : ZMod 3 → Fin 10 := fun i => c ⟨i.val + 3, by have := hv i; omega⟩
  have hcf : ∀ i, cf i ∈ LF i := by
    intro i
    have := hcL ⟨i.val, by have := hv i; omega⟩
    simp only [L, hv i, if_true, ZMod.natCast_zmod_val] at this
    exact this
  have hce : ∀ i, ce i ∈ LE i := by
    intro i
    have := hcL ⟨i.val + 3, by have := hv i; omega⟩
    simp only [L, show ¬ (i.val + 3 < 3) by omega, if_false,
      Nat.add_sub_cancel, ZMod.natCast_zmod_val] at this
    exact this
  apply C.extend_cycle _ _ _ c' hc' ce cf
  · intro i h; have := hce i; simp only [LE, mem_sdiff] at this; exact this.2 h
  · intro i h; have := hcf i; simp only [LF, mem_sdiff] at this; exact this.2 h
  · intro i j hij _ h
    have := hc h
    simp only [Fin.mk.injEq, add_left_inj] at this
    exact hij (ZMod.val_injective 3 this)
  · intro i j _ h
    have := hc h
    simp only [Fin.mk.injEq] at this
    have := hv j; omega
  · intro i j hij _ h
    have := hc h
    simp only [Fin.mk.injEq] at this
    exact hij (ZMod.val_injective 3 this)



lemma card_compl_ge {Y : Finset (Fin 10)} {k : ℕ} (h : Y.card ≤ k) : 10 - k ≤ (univ \ Y).card := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega

/-- Abstract four-cycle lemma: eight distinct colours. -/
lemma n4_abs (A LF LE : ZMod 4 → Finset (Fin 10)) (hA : ∀ i, (A i).card ≤ 2)
    (hopp : ∀ i, (A i ∩ A (i + 2)).card ≤ 1) (hLF : ∀ i, 4 ≤ (LF i).card)
    (hLE : ∀ i, univ \ (A (i - 1) ∪ A i) ⊆ LE i) :
    ∃ ce cf : ZMod 4 → Fin 10, (∀ i, ce i ∈ LE i) ∧ (∀ i, cf i ∈ LF i) ∧
      Function.Injective ce ∧ Function.Injective cf ∧ ∀ i j, ce i ≠ cf j := by
  have hE6 : ∀ i, 6 ≤ (LE i).card := by
    intro i
    refine le_trans ?_ (card_le_card (hLE i))
    have := card_compl_ge (Y := A (i - 1) ∪ A i) (k := 4) ((card_union_le _ _).trans (by have := hA (i - 1); have := hA i; omega))
    omega
  -- three of the four cycle edges
  have d2 : ∀ j : ZMod 4, j + 2 ≠ j := by decide
  have d1 : ∀ j : ZMod 4, j + 1 ≠ j := by decide
  have h3 : ∀ j : ZMod 4, 7 ≤ ((univ.erase j).biUnion LE).card := by
    intro j
    have hsub : univ \ (A (j + 1) ∪ (A j ∩ A (j + 2))) ⊆ (univ.erase j).biUnion LE := by
      intro c hc
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_inter, not_or, not_and] at hc
      rw [mem_biUnion]
      by_cases hj : c ∈ A j
      · refine ⟨j + 2, mem_erase.mpr ⟨d2 j, mem_univ _⟩, hLE _ ?_⟩
        simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
        exact ⟨by rw [show j + 2 - 1 = j + 1 by ring]; exact hc.1, hc.2 hj⟩
      · refine ⟨j + 1, mem_erase.mpr ⟨d1 j, mem_univ _⟩, hLE _ ?_⟩
        simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
        exact ⟨by rw [show j + 1 - 1 = j by ring]; exact hj, hc.1⟩
    refine le_trans ?_ (card_le_card hsub)
    have := card_compl_ge (Y := A (j + 1) ∪ (A j ∩ A (j + 2))) (k := 3) ((card_union_le _ _).trans (by have := hA (j + 1); have := hopp j; omega))
    omega
  have h4 : 8 ≤ (univ.biUnion LE).card := by
    have hsub : univ \ ((A 0 ∩ A 2) ∪ (A 1 ∩ A 3)) ⊆ univ.biUnion LE := by
      intro c hc
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_inter, not_or, not_and] at hc
      rw [mem_biUnion]
      have k : ∀ i : ZMod 4, c ∉ A (i - 1) → c ∉ A i → ∃ a ∈ univ, c ∈ LE a :=
        fun i h1 h2 => ⟨i, mem_univ _, hLE i (by simp [h1, h2])⟩
      by_cases h1 : c ∈ A 1
      · by_cases h2 : c ∈ A 2
        · exact k 0 (hc.2 h1) (fun h0 => hc.1 h0 h2)
        · exact k 3 h2 (hc.2 h1)
      · by_cases h0 : c ∈ A 0
        · exact k 2 h1 (hc.1 h0)
        · exact k 1 h0 h1
    refine le_trans ?_ (card_le_card hsub)
    have h13 : (A 1 ∩ A 3).card ≤ 1 := by have := hopp 1; rwa [show (1 : ZMod 4) + 2 = 3 by decide] at this
    have := card_compl_ge (Y := (A 0 ∩ A 2) ∪ (A 1 ∩ A 3)) (k := 2) ((card_union_le _ _).trans (by have := hopp 0; simp at this; omega))
    omega
  let t : ZMod 4 ⊕ ZMod 4 → Finset (Fin 10) := Sum.elim LE LF
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro s
    have hsplit := card_toLeft_add_card_toRight (u := s)
    have hR : s.toRight.card ≤ 4 := (card_le_univ _).trans (by simp)
    have hTsub : s.toLeft.biUnion LE ⊆ s.biUnion t := by
      intro c hc
      obtain ⟨i, hi, hci⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨.inl i, mem_toLeft.mp hi, hci⟩
    by_cases hT : s.toLeft = ∅
    · rw [hT, card_empty] at hsplit
      by_cases hRe : s.toRight = ∅
      · rw [hRe, card_empty] at hsplit; omega
      · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hRe
        refine le_trans ?_ (card_le_card (subset_biUnion_of_mem t (mem_toRight.mp hj)))
        have := hLF j; simp only [t, Sum.elim_inr]; omega
    · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hT
      have h6 : 6 ≤ (s.biUnion t).card :=
        (hE6 i).trans (card_le_card (subset_biUnion_of_mem t (mem_toLeft.mp hi)))
      by_cases hs : s.card ≤ 6
      · omega
      by_cases hTu : s.toLeft = univ
      · have := (h4.trans (card_le_card (hTu ▸ hTsub)))
        have : s.card ≤ 8 := by
          have : s.toLeft.card ≤ 4 := (card_le_univ _).trans (by simp)
          omega
        omega
      · obtain ⟨j, hj⟩ : ∃ j, j ∉ s.toLeft := by
          by_contra hcon; push Not at hcon
          exact hTu (eq_univ_of_forall hcon)
        have hsubT : s.toLeft ⊆ univ.erase j := fun x hx => mem_erase.mpr ⟨fun h => hj (h ▸ hx), mem_univ _⟩
        have hc3 : s.toLeft.card ≤ 3 := (card_le_card hsubT).trans (by simp)
        have hT3 : s.toLeft = univ.erase j := eq_of_subset_of_card_le hsubT (by simp; omega)
        have := (h3 j).trans (card_le_card (hT3 ▸ hTsub))
        omega)
  refine ⟨fun i => f (.inl i), fun i => f (.inr i), fun i => hft (.inl i), fun i => hft (.inr i),
    fun a b h => Sum.inl_injective (hf h), fun a b h => Sum.inr_injective (hf h),
    fun i j h => Sum.inl_ne_inr (hf h)⟩



/-- The abstract lemma for five-cycles (proved separately); `K i` marks a chord from `i` to `i + 2`. -/
def N5Stmt : Prop := ∀ (K : ZMod 5 → Prop) (A L : ZMod 5 → Finset (Fin 10)),
    (∀ i, (A i).card = 2) →
    (∀ i, 4 + (if K i then 1 else 0) + (if K (i - 2) then 1 else 0) ≤ (L i).card) →
    (∀ i, Disjoint (A i) (L i)) →
    ∃ ce cf : ZMod 5 → Fin 10, (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
      (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
        ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1)) ∧
      (∀ i, K i → cf i ≠ cf (i + 2))

variable {G : SimpleGraph V} {n : ℕ}

/-- Adjacent pendant ends are far apart along the cycle. -/
lemma SC.u_adj_dist (C : SC G n) {i j : ZMod n} (hij : i ≠ j) (h : G.Adj (C.u i) (C.u j)) :
    n ≤ (j - i).val + 3 := by
  have := C.neZero
  have hne : C.u j ≠ C.u i := fun e => G.irrefl (e ▸ h)
  have hb := C.arc_bound i (j - i).val (ZMod.val_lt _) 2 (fun k => if k = 0 then C.u j else C.u i)
    (fun k _ l => by split_ifs <;> exact C.u_out _ _)
    (fun k k' hk hk' e => by
      split_ifs at e with h1 h2 h2
      · omega
      · exact absurd e hne
      · exact absurd e.symm hne
      · omega)
    (fun k hk => by
      have : k = 0 := by omega
      subst this; simp only [if_true, show (0 + 1 = 0) = False by simp, if_false]; exact h.symm)
    (fun _ => by rw [← C.sub_eq i j]; simp only [if_true]; exact (C.u_spec j).1)
    (fun _ => by simp only [show (2 - 1 = 0) = False by simp, if_false]; exact (C.u_spec i).1.symm)
    (fun h => by omega) (by omega)
  omega

lemma SC.card_OE_sdiff_u (C : SC G n) (hdeg : ∀ x, G.degree x ≤ 3) {i j : ZMod n}
    (h : G.Adj (C.u i) (C.u j)) :
    (OE G (Set.range C.v) (C.u j) \ OE G (Set.range C.v) (C.u i)).card ≤ 1 := by
  have huS : ∀ k, C.u k ∉ Set.range C.v := by rintro k ⟨l, hl⟩; exact C.u_out k l hl.symm
  have hmem : s(C.u j, C.u i) ∈ OE G (Set.range C.v) (C.u j) := mem_OE (G.mem_edgeSet.mpr h.symm) (by
    rintro ⟨z, hz, hzS⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact huS _ hzS
    · exact huS _ hzS) (Sym2.mem_mk_left _ _)
  have hmem' : s(C.u j, C.u i) ∈ OE G (Set.range C.v) (C.u i) := mem_OE (G.mem_edgeSet.mpr h.symm) (by
    rintro ⟨z, hz, hzS⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact huS _ hzS
    · exact huS _ hzS) (Sym2.mem_mk_right _ _)
  have hsub : OE G (Set.range C.v) (C.u j) \ OE G (Set.range C.v) (C.u i) ⊆
      (OE G (Set.range C.v) (C.u j)).erase (s(C.u j, C.u i)) := by
    intro f hf
    rw [mem_sdiff] at hf
    exact mem_erase.mpr ⟨fun e => hf.2 (e ▸ hmem'), hf.1⟩
  refine (card_le_card hsub).trans ?_
  rw [card_erase_of_mem hmem]
  have := C.card_OE_u hdeg j
  omega

/-- Forbidden colours of a pendant edge, with chords. -/
lemma SC.card_Forb_F_chord (C : SC G n) (c' : Sym2 V → Fin 10) (hdeg : ∀ x, G.degree x ≤ 3)
    (i : ZMod n) (Q : Finset V) (hQ : ∀ z ∈ Q, ∃ j, z = C.u j ∧ G.Adj (C.u i) z) :
    (Forb G (Set.range C.v) c' (C.F i)).card + Q.card ≤ 6 := by
  set S := Set.range C.v
  set Z := (G.neighborFinset (C.u i)).filter (fun z => z ∉ S)
  have hsub : OC G S (C.F i) ⊆ OE G S (C.u i) ∪ Z.biUnion (fun z => OE G S z \ OE G S (C.u i)) := by
    intro f hf
    simp only [OC, mem_filter, mem_univ, true_and] at hf
    rcases C.old_conf_F hf.1 hf.2.1 hf.2.2 with h | ⟨z, hz, hzS, hfz⟩
    · exact mem_union_left _ h
    · by_cases hfu : f ∈ OE G S (C.u i)
      · exact mem_union_left _ hfu
      · exact mem_union_right _ (mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨by simpa using hz, hzS⟩,
          mem_sdiff.mpr ⟨hfz, hfu⟩⟩)
  have hQZ : Q ⊆ Z := by
    intro z hz
    obtain ⟨j, rfl, hadj⟩ := hQ z hz
    exact mem_filter.mpr ⟨by simpa using hadj, by rintro ⟨l, hl⟩; exact C.u_out j l hl.symm⟩
  have hZ : Z.card ≤ 2 := by
    have : Z ⊆ (G.neighborFinset (C.u i)).erase (C.v i) := by
      intro z hz
      simp only [Z, mem_filter] at hz
      exact mem_erase.mpr ⟨fun h => hz.2 (h ▸ ⟨i, rfl⟩), hz.1⟩
    refine (card_le_card this).trans ?_
    rw [card_erase_of_mem (by simpa using (C.u_spec i).1.symm), G.card_neighborFinset_eq_degree, C.deg_u]
  have hU : (Z.biUnion (fun z => OE G S z \ OE G S (C.u i))).card ≤ 2 * Z.card - Q.card := by
    refine card_biUnion_le.trans ?_
    rw [← sum_sdiff hQZ]
    have h1 : ∑ z ∈ Z \ Q, (OE G S z \ OE G S (C.u i)).card ≤ (Z \ Q).card * 2 :=
      sum_le_card_nsmul _ _ 2 (fun z hz => by
        simp only [Z, mem_sdiff, mem_filter, SimpleGraph.mem_neighborFinset] at hz
        have := card_OE_sdiff_le G S hz.1.1.symm
        have := hdeg z
        omega)
    have h2 : ∑ z ∈ Q, (OE G S z \ OE G S (C.u i)).card ≤ Q.card * 1 :=
      sum_le_card_nsmul _ _ 1 (fun z hz => by
        obtain ⟨j, rfl, hadj⟩ := hQ z hz
        exact C.card_OE_sdiff_u hdeg hadj)
    have h3 := card_sdiff_add_card_eq_card hQZ
    have h4 := card_le_card hQZ
    omega
  rw [Forb_eq]
  have h0 : (OE G S (C.u i)).card ≤ 2 := C.card_OE_u hdeg i
  have h5 : (image c' (OC G S (C.F i))).card ≤ (OE G S (C.u i)).card +
      (Z.biUnion (fun z => OE G S z \ OE G S (C.u i))).card :=
    card_image_le.trans ((card_le_card hsub).trans (card_union_le _ _))
  have := card_le_card hQZ
  omega



variable {G : SimpleGraph V} {n : ℕ}

lemma zmod_ne_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := fun h => hab ((natCast_inj_lt ha hb).mp h)

lemma zmod_ne_of_sub {n a b : ℕ} (hab : a < b) (hb : b - a < n) : (a : ZMod n) ≠ (b : ZMod n) := by
  intro h
  have := (ZMod.natCast_eq_natCast_iff' a b n).mp h
  have hd : n ∣ b - a := (Nat.modEq_iff_dvd' hab.le).mp this
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- Two old edges at the ends of an extra edge get different colours. -/
lemma conf_via_extra {G' : SimpleGraph V} {c' : Sym2 V → Fin 10} (hc' : Strong G' c')
    {f g : Sym2 V} (hf : f ∈ G'.edgeSet) (hg : g ∈ G'.edgeSet) (hfg : f ≠ g) {x y : V}
    (hx : x ∈ f) (hy : y ∈ g) (hxy : x = y ∨ G'.Adj x y) : c' f ≠ c' g :=
  hc' f hf g hg hfg ⟨x, hx, y, hy, hxy⟩

lemma SC.card_A (C : SC G n) (hI : Function.Injective C.u) {G' : SimpleGraph V} {c' : Sym2 V → Fin 10}
    (hc' : Strong G' c') (hold : ∀ f ∈ G.edgeSet, ¬ Inc (Set.range C.v) f → f ∈ G'.edgeSet)
    (i : ZMod n) : ((OE G (Set.range C.v) (C.u i)).image c').card = 2 := by
  set S := Set.range C.v
  have huS : C.u i ∉ S := by rintro ⟨j, hj⟩; exact C.u_out i j hj.symm
  have hfil : (G.neighborFinset (C.u i)).filter (fun y => C.u i ∉ S ∧ y ∉ S) =
      (G.neighborFinset (C.u i)).erase (C.v i) := by
    ext y
    simp only [mem_filter, mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hy, _, hyS⟩; exact ⟨fun h => hyS (h ▸ ⟨i, rfl⟩), hy⟩
    · rintro ⟨hne, hy⟩
      refine ⟨hy, huS, ?_⟩
      rintro ⟨j, rfl⟩
      exact hne (by rw [C.v_adj_u' hI hy.symm])
  have hcard : (OE G S (C.u i)).card = 2 := by
    rw [OE, card_image_of_injective _ (fun a b h => by
      simp only [Sym2.eq_iff, true_and] at h
      rcases h with h | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1), hfil,
      card_erase_of_mem (by simpa using (C.u_spec i).1.symm), G.card_neighborFinset_eq_degree, C.deg_u]
  rw [card_image_of_injOn, hcard]
  intro f hf g hg hfg
  by_contra hne
  have hf' := OE_sub_edgeSet hf
  have hg' := OE_sub_edgeSet hg
  exact conf_via_extra hc' (hold f hf'.1 hf'.2.1) (hold g hg'.1 hg'.2.1) hne hf'.2.2 hg'.2.2
    (Or.inl rfl) hfg


/-- The large case: the shortest cycle has length at least six and no two pendant ends are
adjacent. -/
lemma SC.largeG (C : SC G n) (h4 : 4 ≤ n) (hI : Function.Injective C.u)
    (hn13 : ¬ G.Adj (C.u 1) (C.u 3)) (hn24 : ¬ G.Adj (C.u 2) (C.u 4))
    (R : ZMod n → ZMod n → Prop) (q : ZMod n → ℕ)
    (hFFc : ∀ i j, i ≠ j → Conf G (C.F i) (C.F j) → j = i + 1 ∨ i = j + 1 ∨ R i j)
    (hq : ∀ i, ∃ Q : Finset V, Q.card = q i ∧ ∀ z ∈ Q, ∃ j, z = C.u j ∧ G.Adj (C.u i) z)
    (hacl : ACLG n q R)
    (hdeg : ∀ x, G.degree x ≤ 3)
    (IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c) :
    ∃ c : Sym2 V → Fin 10, Strong G c := by
  have := C.neZero
  set S := Set.range C.v with hSdef
  set u1 := C.u 1
  set u2 := C.u 2
  set u3 := C.u 3
  set u4 := C.u 4
  have d13 : u1 ≠ u3 := by
    intro h; have := hI h; exact zmod_ne_of_sub (n := n) (a := 1) (b := 3) (by omega) (by omega) (by exact_mod_cast this)
  have d24 : u2 ≠ u4 := by
    intro h; have := hI h; exact zmod_ne_of_sub (n := n) (a := 2) (b := 4) (by omega) (by omega) (by exact_mod_cast this)
  have d12 : u1 ≠ u2 := by
    intro h; have := hI h; exact zmod_ne_of_sub (n := n) (a := 1) (b := 2) (by omega) (by omega) (by exact_mod_cast this)
  have d14 : u1 ≠ u4 := by
    intro h; have := hI h; exact zmod_ne_of_sub (n := n) (a := 1) (b := 4) (by omega) (by omega) (by exact_mod_cast this)
  have d23 : u2 ≠ u3 := by
    intro h; have := hI h; exact zmod_ne_of_sub (n := n) (a := 2) (b := 3) (by omega) (by omega) (by exact_mod_cast this)
  have d34 : u3 ≠ u4 := by
    intro h; have := hI h; exact zmod_ne_of_sub (n := n) (a := 3) (b := 4) (by omega) (by omega) (by exact_mod_cast this)
  let P : V → V → Prop := fun x y =>
    (x = u1 ∧ y = u3) ∨ (x = u3 ∧ y = u1) ∨ (x = u2 ∧ y = u4) ∨ (x = u4 ∧ y = u2)
  have hPs : ∀ x y, P x y → P y x := by
    intro x y h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  have hPi : ∀ x, ¬ P x x := by
    intro x h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact d13 (h1.symm.trans h2)
    · exact d13 (h2.symm.trans h1)
    · exact d24 (h1.symm.trans h2)
    · exact d24 (h2.symm.trans h1)
  set G' := Gm G S P hPs hPi with hG'def
  have huS : ∀ i, C.u i ∉ S := by rintro i ⟨j, hj⟩; exact C.u_out i j hj.symm
  -- degrees
  have hdeg' : ∀ x, G'.degree x ≤ 3 := by
    apply Gm_degree_le' G S P hPs hPi hdeg
    intro x y hxy
    have hw : ∀ k : ZMod n, x = C.u k → ∃ w ∈ S, G.Adj x w :=
      fun k hk => ⟨C.v k, ⟨k, rfl⟩, hk ▸ (C.u_spec k).1.symm⟩
    refine ⟨?_, ?_⟩
    · rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hw _ h1
    · intro y' hy'
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hy' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        first
        | (rw [h2, h4]; done)
        | (exfalso; have hh := h1.symm.trans h3; first | exact d13 hh | exact d13 hh.symm | exact d24 hh | exact d24 hh.symm | exact d12 hh | exact d12 hh.symm | exact d14 hh | exact d14 hh.symm | exact d23 hh | exact d23 hh.symm | exact d34 hh | exact d34 hh.symm)
  -- fewer edges
  have hlt : G'.edgeSet.ncard < G.edgeSet.ncard := by
    apply ncard_Gm_lt G S P hPs hPi 2
    · have : {e | ∃ x y, P x y ∧ e = s(x, y)} ⊆ ({s(u1, u3), s(u2, u4)} : Finset (Sym2 V)) := by
        rintro e ⟨x, y, hxy, rfl⟩
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rfl
        · left; exact Sym2.eq_swap
        · right; rfl
        · right; exact Sym2.eq_swap
      refine (Set.ncard_le_ncard this (Set.toFinite _)).trans ?_
      rw [Set.ncard_coe_finset]; exact card_le_two
    · have hsub : (({C.E 0, C.E 1, C.E 2} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
          {e | e ∈ G.edgeSet ∧ Inc S e} := by
        intro e he
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl <;>
          exact ⟨C.E_mem _, C.v _, Sym2.mem_mk_right _ _, ⟨_, rfl⟩⟩
      refine lt_of_lt_of_le ?_ (Set.ncard_le_ncard hsub (Set.toFinite _))
      rw [Set.ncard_coe_finset]
      have e01 : C.E 0 ≠ C.E 1 := fun h => by
        have := C.E_inj h
        exact zmod_ne_of_lt (n := n) (a := 0) (b := 1) (by omega) (by omega) (by omega) (by simpa using this)
      have e02 : C.E 0 ≠ C.E 2 := fun h => by
        have := C.E_inj h
        exact zmod_ne_of_lt (n := n) (a := 0) (b := 2) (by omega) (by omega) (by omega) (by simpa using this)
      have e12 : C.E 1 ≠ C.E 2 := fun h => by
        have := C.E_inj h
        exact zmod_ne_of_lt (n := n) (a := 1) (b := 2) (by omega) (by omega) (by omega) (by simpa using this)
      rw [card_insert_of_notMem (by simp [e01, e02]), card_pair e12]
      omega
  obtain ⟨c', hc'⟩ := IH G' hlt hdeg'
  have hold : ∀ f ∈ G.edgeSet, ¬ Inc S f → f ∈ G'.edgeSet := fun f hf hS => old_mem_Gm hf hS
  have hg : ∀ x y, P x y → s(x, y) ∈ G'.edgeSet := fun x y h => Or.inr h
  have hgnot : ∀ x y, P x y → ¬ G.Adj x y := by
    intro x y hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn13
    · exact fun h => hn13 h.symm
    · exact hn24
    · exact fun h => hn24 h.symm
  -- lists
  let A : ZMod n → Finset (Fin 10) := fun i => (OE G S (C.u i)).image c'
  let L : ZMod n → Finset (Fin 10) := fun i => univ \ Forb G S c' (C.F i)
  have hA : ∀ i, (A i).card = 2 := fun i => C.card_A hI hc' hold i
  have hL : ∀ i, 4 + q i ≤ (L i).card := by
    intro i
    obtain ⟨Q, hQc, hQ⟩ := hq i
    have := C.card_Forb_F_chord c' hdeg i Q hQ
    rw [← hSdef, hQc] at this
    simp only [L, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hAL : ∀ i, Disjoint (A i) (L i) := by
    intro i
    rw [disjoint_left]
    intro a ha haL
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
    have hf' := OE_sub_edgeSet hf
    simp only [L, mem_sdiff, mem_univ, true_and] at haL
    exact haL (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf'.1, hf'.2.1,
      ⟨C.u i, Sym2.mem_mk_right _ _, C.u i, hf'.2.2, Or.inl rfl⟩⟩, rfl⟩)
  have hdisj : ∀ i j : ZMod n, P (C.u i) (C.u j) → Disjoint (A i) (A j) := by
    intro i j hP
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
    obtain ⟨g, hg', hfg⟩ := mem_image.mp hb
    have hf' := OE_sub_edgeSet hf
    have hg'' := OE_sub_edgeSet hg'
    have hne : f ≠ g := by
      rintro rfl
      obtain ⟨y, hxy, -, -, rfl⟩ := mem_OE_iff.mp hf
      rcases Sym2.mem_iff.mp hg''.2.2 with h | h
      · rw [h] at hP; exact hPi _ hP
      · rw [← h] at hxy; exact hgnot _ _ hP hxy
    exact conf_via_extra hc' (hold f hf'.1 hf'.2.1) (hold g hg''.1 hg''.2.1) hne hf'.2.2 hg''.2.2
      (Or.inr (by rw [hG'def]; exact Gm_adj.mpr (Or.inr hP))) hfg.symm
  have hgam : ∀ i j : ZMod n, P (C.u i) (C.u j) → c' s(C.u i, C.u j) ∈ L i := by
    intro i j hP
    simp only [L, mem_sdiff, mem_univ, true_and, Forb_eq]
    intro hmem
    obtain ⟨f, hf, hfc⟩ := mem_image.mp hmem
    simp only [OC, mem_filter, mem_univ, true_and] at hf
    obtain ⟨hfE, hfS, hfc'⟩ := hf
    have hne : f ≠ s(C.u i, C.u j) := by rintro rfl; exact hgnot _ _ hP hfE
    rcases C.old_conf_F hfE hfS hfc' with h | ⟨z, hz, hzS, hfz⟩
    · exact conf_via_extra hc' (hold f hfE hfS) (hg _ _ hP) hne (OE_sub_edgeSet h).2.2
        (Sym2.mem_mk_left _ _) (Or.inl rfl) hfc
    · exact conf_via_extra hc' (hold f hfE hfS) (hg _ _ hP) hne (OE_sub_edgeSet hfz).2.2
        (Sym2.mem_mk_left _ _) (Or.inr (Or.inl ⟨hz.symm, hzS, huS i⟩)) hfc
  have hP13 : P u1 u3 := Or.inl ⟨rfl, rfl⟩
  have hP31 : P u3 u1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hP24 : P u2 u4 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hP42 : P u4 u2 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have h13 : Disjoint (A 1) (A 3) := hdisj _ _ hP13
  have h24 : Disjoint (A 2) (A 4) := hdisj _ _ hP24
  have hγ1 : ∃ γ ∈ L 1, γ ∈ L 3 := by
    refine ⟨c' s(u1, u3), hgam _ _ hP13, ?_⟩
    have := hgam _ _ hP31; rw [Sym2.eq_swap] at this; exact this
  have hγ2 : ∃ γ ∈ L 2, γ ∈ L 4 := by
    refine ⟨c' s(u2, u4), hgam _ _ hP24, ?_⟩
    have := hgam _ _ hP42; rw [Sym2.eq_swap] at this; exact this
  obtain ⟨ce, cf, hce, hcf, hcon, hR⟩ := hacl A L hA hL hAL h13 h24 hγ1 hγ2
  apply C.extend_cycle P hPs hPi c' hc' ce cf
  · intro i hmem
    rw [Forb_eq] at hmem
    obtain ⟨f, hf, hfc⟩ := mem_image.mp hmem
    simp only [OC, mem_filter, mem_univ, true_and] at hf
    rcases C.old_conf_E hf.1 hf.2.1 hf.2.2 with h | h
    · exact (hce i).1 (hfc ▸ mem_image_of_mem c' h)
    · exact (hce i).2 (hfc ▸ mem_image_of_mem c' h)
  · intro i hmem
    have := hcf i
    simp only [L, mem_sdiff] at this
    exact this.2 hmem
  · intro i j hij hc
    rcases C.conf_EE hij hc with rfl | rfl | rfl | rfl
    · exact (hcon i).1
    · exact (hcon i).2.1
    · exact ((hcon j).1).symm
    · exact ((hcon j).2.1).symm
  · intro i j hc
    rcases C.conf_EF hI hc with rfl | rfl | rfl | rfl
    · exact (hcon _).2.2.1
    · exact (hcon _).2.2.2.1
    · exact (hcon _).2.2.2.2.1
    · exact (hcon _).2.2.2.2.2.1
  · intro i j hij hc
    rcases hFFc i j hij hc with rfl | rfl | hr
    · exact (hcon i).2.2.2.2.2.2
    · exact ((hcon j).2.2.2.2.2.2).symm
    · exact hR i j hr


lemma SC.large (C : SC G n) (h4 : 4 ≤ n) (hI : Function.Injective C.u)
    (hU : ∀ i j, ¬ G.Adj (C.u i) (C.u j)) (hacl : ACLn n) (hdeg : ∀ x, G.degree x ≤ 3)
    (IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c) :
    ∃ c : Sym2 V → Fin 10, Strong G c :=
  C.largeG h4 hI (hU _ _) (hU _ _) (fun _ _ => False) (fun _ => 0)
    (fun i j hij hc => by
      rcases C.conf_FF hI hU hij hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
    (fun i => ⟨∅, rfl, by simp⟩)
    (fun A L hA hL hAL h13 h24 hγ1 hγ2 => by
      obtain ⟨ce, cf, h1, h2, h3⟩ := hacl A L hA (fun i => by have := hL i; omega) hAL h13 h24 hγ1 hγ2
      exact ⟨ce, cf, h1, h2, h3, fun _ _ h => h.elim⟩)
    hdeg IH



/-- Colours allowed on the cycle edge `E i` of a five-cycle. -/
def LE5 (A : ZMod 5 → Finset (Fin 10)) (i : ZMod 5) : Finset (Fin 10) := univ \ (A (i - 1) ∪ A i)

lemma card_LE5 (A : ZMod 5 → Finset (Fin 10)) (hA : ∀ i, (A i).card = 2) (i : ZMod 5) :
    6 ≤ (LE5 A i).card := by
  have := card_compl_ge (Y := A (i - 1) ∪ A i) (k := 4)
    ((card_union_le _ _).trans (by rw [hA, hA]))
  exact this

/-- Validity in terms of colour coincidences. -/
lemma n5_good (K : ZMod 5 → Prop) (A L : ZMod 5 → Finset (Fin 10)) (ce cf : ZMod 5 → Fin 10)
    (hce : ∀ i, ce i ∈ LE5 A i) (hcf : ∀ i, cf i ∈ L i) (hEi : Function.Injective ce)
    (hEF : ∀ i j, ce i = cf j → j = i + 2)
    (hFF : ∀ i j, i ≠ j → cf i = cf j → (j = i + 2 ∧ ¬ K i) ∨ (i = j + 2 ∧ ¬ K j)) :
    (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
      (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
        ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1)) ∧
      (∀ i, K i → cf i ≠ cf (i + 2)) := by
  refine ⟨fun i => ?_, hcf, fun i => ?_, fun i hk h => ?_⟩
  · have := hce i
    simp only [LE5, mem_sdiff, mem_univ, true_and, mem_union, not_or] at this
    exact this
  · have d1 : ∀ i : ZMod 5, i ≠ i + 1 := by decide
    have d2 : ∀ i : ZMod 5, i ≠ i + 2 := by decide
    have d3 : ∀ i : ZMod 5, i - 2 ≠ i + 2 := by decide
    have d4 : ∀ i : ZMod 5, i - 1 ≠ i + 2 := by decide
    have d5 : ∀ i : ZMod 5, i + 1 ≠ i + 2 := by decide
    have d6 : ∀ i : ZMod 5, i ≠ i + 1 + 2 := by decide
    refine ⟨fun h => d1 i (hEi h), fun h => d2 i (hEi h), fun h => d3 i (hEF _ _ h),
      fun h => d4 i (hEF _ _ h), fun h => d2 i (hEF _ _ h), fun h => d5 i (hEF _ _ h),
      fun h => ?_⟩
    rcases hFF i (i + 1) (d1 i) h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact d5 i h1
    · exact d6 i h1
  · have d2 : ∀ i : ZMod 5, i ≠ i + 2 := by decide
    have d7 : ∀ i : ZMod 5, i ≠ i + 2 + 2 := by decide
    rcases hFF i (i + 2) (d2 i) h with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact h1 hk
    · exact d7 i h1

/-- A maximum partial system of distinct representatives. -/
lemma exists_max_psdr (B : ZMod 5 → Finset (Fin 10)) :
    ∃ J : Finset (ZMod 5), ∃ a : ZMod 5 → Fin 10, (∀ j ∈ J, a j ∈ B j) ∧ Set.InjOn a J ∧
      ∀ i ∉ J, B i ⊆ J.image a := by
  let P := (univ : Finset (Finset (ZMod 5) × (ZMod 5 → Fin 10))).filter
    (fun p => (∀ j ∈ p.1, p.2 j ∈ B j) ∧ Set.InjOn p.2 p.1)
  have hne : P.Nonempty := ⟨(∅, fun _ => 0), by simp [P]⟩
  obtain ⟨⟨J, a⟩, hmem, hmax⟩ := exists_max_image P (fun p => p.1.card) hne
  simp only [P, mem_filter, mem_univ, true_and] at hmem
  refine ⟨J, a, hmem.1, hmem.2, fun i hi c hc => ?_⟩
  by_contra hnot
  have hmem' : (insert i J, Function.update a i c) ∈ P := by
    simp only [P, mem_filter, mem_univ, true_and]
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases mem_insert.mp hj with rfl | hj'
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hi hj')]; exact hmem.1 j hj'
    · intro x hx y hy hxy
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hi hy)] at hxy
        exact absurd (mem_image.mpr ⟨y, hy, hxy.symm⟩) hnot
      · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hi hx)] at hxy
        exact absurd (mem_image.mpr ⟨x, hx, hxy⟩) hnot
      · rw [Function.update_of_ne (by rintro rfl; exact hi hx), Function.update_of_ne (by rintro rfl; exact hi hy)] at hxy
        exact hmem.2 hx hy hxy
  have := hmax _ hmem'
  simp only [card_insert_of_notMem hi] at this
  omega


lemma card_I5 (J : Finset (ZMod 5)) : Fintype.card {i : ZMod 5 // i ∉ J} = 5 - J.card := by
  rw [Fintype.card_subtype, show univ.filter (fun i : ZMod 5 => i ∉ J) = Jᶜ by ext; simp,
    card_compl, ZMod.card]

/-- Hall's condition for the unpaired edges, outside the structured case. -/
lemma n5_hall (A L : ZMod 5 → Finset (Fin 10)) (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 ≤ (L i).card)
    (J : Finset (ZMod 5)) (W : Finset (Fin 10)) (hW : W.card = J.card)
    (hmax : ∀ i ∉ J, L i ∩ LE5 A (i - 2) ⊆ W)
    (hns : ¬ ((univ : Finset {i : ZMod 5 // i ∉ J}).Nonempty ∧
      ((univ : Finset {i : ZMod 5 // i ∉ J}).biUnion (fun i => L i \ W)).card + J.card ≤ 4)) :
    ∀ s : Finset ({i : ZMod 5 // i ∉ J} ⊕ {i : ZMod 5 // i ∉ J}),
      s.card ≤ (s.biUnion (Sum.elim (fun i => L i \ W) (fun i => LE5 A (i - 2) \ W))).card := by
  intro s
  set t := Sum.elim (fun i : {i : ZMod 5 // i ∉ J} => L i \ W)
    (fun i : {i : ZMod 5 // i ∉ J} => LE5 A (i - 2) \ W)
  change s.card ≤ (s.biUnion t).card
  have hI := card_I5 J
  have hsl : ∀ i : {i : ZMod 5 // i ∉ J}, (L i).card - J.card ≤ (L i \ W).card :=
    fun i => hW ▸ le_card_sdiff _ _
  have hse : ∀ i : ZMod 5, 6 - J.card ≤ (LE5 A (i - 2) \ W).card :=
    fun i => by
      have h1 := card_LE5 A hA (i - 2)
      have h2 : (LE5 A (i - 2)).card - W.card ≤ (LE5 A (i - 2) \ W).card := le_card_sdiff _ _
      omega
  have hsub : ∀ x ∈ s, t x ⊆ s.biUnion t := fun x hx => subset_biUnion_of_mem t hx
  have hsplit := card_toLeft_add_card_toRight (u := s)
  by_cases ha : ∃ i, i ∈ s.toLeft ∧ i ∈ s.toRight
  · obtain ⟨i, hl, hr⟩ := ha
    have hdisj : Disjoint (L i \ W) (LE5 A (i - 2) \ W) := by
      rw [disjoint_left]
      intro c h1 h2
      exact (mem_sdiff.mp h1).2 (hmax i i.2 (mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩))
    have hu : (L i \ W) ∪ (LE5 A (i - 2) \ W) ⊆ s.biUnion t :=
      union_subset (hsub _ (mem_toLeft.mp hl)) (hsub _ (mem_toRight.mp hr))
    have := card_le_card hu
    rw [card_union_of_disjoint hdisj] at this
    have hs : s.card ≤ 2 * (5 - J.card) := by
      have h1 : s.toLeft.card ≤ 5 - J.card := hI ▸ card_le_univ _
      have h2 : s.toRight.card ≤ 5 - J.card := hI ▸ card_le_univ _
      omega
    have := hsl i; have := hse i; have := hL i
    omega
  · push Not at ha
    have hdis : Disjoint s.toLeft s.toRight := disjoint_left.mpr ha
    have hs : s.card ≤ 5 - J.card := by
      have := card_union_of_disjoint hdis
      have := card_le_univ (s.toLeft ∪ s.toRight)
      omega
    by_cases hr : s.toRight.Nonempty
    · obtain ⟨i, hi⟩ := hr
      have h1 : (LE5 A (i - 2) \ W).card ≤ (s.biUnion t).card := card_le_card (hsub _ (mem_toRight.mp hi))
      have := hse i
      omega
    · rw [not_nonempty_iff_eq_empty] at hr
      rw [hr, card_empty] at hsplit
      by_cases hl : s.toLeft.Nonempty
      · obtain ⟨i, hi⟩ := hl
        have h1 : (L i \ W).card ≤ (s.biUnion t).card := card_le_card (hsub _ (mem_toLeft.mp hi))
        have := hsl i; have := hL i
        by_cases hlt : s.card + J.card ≤ 4
        · omega
        · have hfull : s.toLeft = univ := eq_univ_of_card _ (by
            rw [hI]; have := card_le_univ s.toLeft; rw [hI] at this; omega)
          have hsup : (univ : Finset {i : ZMod 5 // i ∉ J}).biUnion (fun i => L i \ W) ⊆
              s.biUnion t := by
            intro c hc
            obtain ⟨j, -, hj⟩ := mem_biUnion.mp hc
            have : j ∈ s.toLeft := hfull ▸ mem_univ j
            exact hsub _ (mem_toLeft.mp this) hj
          have := card_le_card hsup
          have : ¬ (((univ : Finset {i : ZMod 5 // i ∉ J}).biUnion (fun i => L i \ W)).card +
              J.card ≤ 4) := fun h => hns ⟨⟨i, mem_univ _⟩, h⟩
          omega
      · rw [not_nonempty_iff_eq_empty] at hl
        rw [hl, card_empty] at hsplit
        omega


/-- The conclusion of the five-cycle lemma. -/
def N5Concl (K : ZMod 5 → Prop) (A L : ZMod 5 → Finset (Fin 10)) : Prop :=
  ∃ ce cf : ZMod 5 → Fin 10, (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
      (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
        ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1)) ∧
      (∀ i, K i → cf i ≠ cf (i + 2))

lemma n5_sol1 (K : ZMod 5 → Prop) (A L : ZMod 5 → Finset (Fin 10)) (J : Finset (ZMod 5))
    (a : ZMod 5 → Fin 10) (hB : ∀ j ∈ J, a j ∈ L j ∩ LE5 A (j - 2)) (hinj : Set.InjOn a J)
    (f : {i : ZMod 5 // i ∉ J} ⊕ {i : ZMod 5 // i ∉ J} → Fin 10) (hf : Function.Injective f)
    (hft : ∀ x, f x ∈ Sum.elim (fun i : {i : ZMod 5 // i ∉ J} => L i \ J.image a)
      (fun i : {i : ZMod 5 // i ∉ J} => LE5 A (i - 2) \ J.image a) x) :
    N5Concl K A L := by
  have hfl : ∀ i : {i : ZMod 5 // i ∉ J}, f (.inl i) ∈ L i \ J.image a := fun i => hft (.inl i)
  have hfr : ∀ i : {i : ZMod 5 // i ∉ J}, f (.inr i) ∈ LE5 A (i - 2) \ J.image a :=
    fun i => hft (.inr i)
  have hW : ∀ j ∈ J, a j ∈ J.image a := fun j hj => mem_image_of_mem a hj
  let cf : ZMod 5 → Fin 10 := fun i => if h : i ∈ J then a i else f (.inl ⟨i, h⟩)
  let ce : ZMod 5 → Fin 10 := fun k => if h : k + 2 ∈ J then a (k + 2) else f (.inr ⟨k + 2, h⟩)
  have e22 : ∀ k : ZMod 5, k + 2 - 2 = k := fun k => by ring
  refine ⟨ce, cf, n5_good K A L ce cf ?_ ?_ ?_ ?_ ?_⟩
  · intro k
    simp only [ce]
    split_ifs with h
    · have := (mem_inter.mp (hB _ h)).2; rwa [e22] at this
    · have := (mem_sdiff.mp (hfr ⟨k + 2, h⟩)).1; rwa [e22] at this
  · intro i
    simp only [cf]
    split_ifs with h
    · exact (mem_inter.mp (hB _ h)).1
    · exact (mem_sdiff.mp (hfl ⟨i, h⟩)).1
  · intro k k' hkk
    simp only [ce] at hkk
    split_ifs at hkk with h1 h2 h2
    · have := hinj (mem_coe.mpr h1) (mem_coe.mpr h2) hkk; linear_combination this
    · exact absurd (hkk ▸ hW _ h1) (mem_sdiff.mp (hfr _)).2
    · exact absurd (hkk.symm ▸ hW _ h2) (mem_sdiff.mp (hfr _)).2
    · have := hf hkk; simp only [Sum.inr.injEq, Subtype.mk.injEq] at this; linear_combination this
  · intro i j hij
    simp only [ce, cf] at hij
    split_ifs at hij with h1 h2 h2
    · exact (hinj (mem_coe.mpr h1) (mem_coe.mpr h2) hij).symm
    · exact absurd (hij ▸ hW _ h1) (mem_sdiff.mp (hfl _)).2
    · exact absurd (hij.symm ▸ hW _ h2) (mem_sdiff.mp (hfr _)).2
    · exact absurd (hf hij) (by simp)
  · intro i j hne hij
    exfalso
    simp only [cf] at hij
    split_ifs at hij with h1 h2 h2
    · exact hne (hinj (mem_coe.mpr h1) (mem_coe.mpr h2) hij)
    · exact (mem_sdiff.mp (hfl _)).2 (hij ▸ hW _ h1)
    · exact (mem_sdiff.mp (hfl _)).2 (hij.symm ▸ hW _ h2)
    · have := hf hij; simp only [Sum.inl.injEq, Subtype.mk.injEq] at this; exact hne this


lemma z5_orbit : ∀ J : Finset (ZMod 5), J.Nonempty → (∀ j ∈ J, j + 2 ∈ J) → J = univ := by decide

/-- The structured case: a pendant edge outside the pairing shares the colour of a paired one. -/
lemma n5_sol2 (K : ZMod 5 → Prop) (A L : ZMod 5 → Finset (Fin 10)) (hA : ∀ i, (A i).card = 2)
    (hL : ∀ i, 4 + (if K i then 1 else 0) + (if K (i - 2) then 1 else 0) ≤ (L i).card)
    (hAL : ∀ i, Disjoint (A i) (L i))
    (J : Finset (ZMod 5)) (a : ZMod 5 → Fin 10) (hB : ∀ j ∈ J, a j ∈ L j ∩ LE5 A (j - 2))
    (hinj : Set.InjOn a J) (hmax : ∀ i ∉ J, L i ∩ LE5 A (i - 2) ⊆ J.image a)
    (hI : (univ : Finset {i : ZMod 5 // i ∉ J}).Nonempty)
    (hst : ((univ : Finset {i : ZMod 5 // i ∉ J}).biUnion (fun i => L i \ J.image a)).card +
      J.card ≤ 4) :
    N5Concl K A L := by
  set W := J.image a with hWdef
  set Z := (univ : Finset {i : ZMod 5 // i ∉ J}).biUnion (fun i => L i \ W) with hZdef
  have hWc : W.card = J.card := card_image_of_injOn hinj
  have hW : ∀ j ∈ J, a j ∈ W := fun j hj => mem_image_of_mem a hj
  have hZW : Disjoint Z W := by
    rw [disjoint_left]; intro c hc
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hc
    exact (mem_sdiff.mp hi).2
  -- each unpaired list is W ∪ Z with exactly four colours
  have hLi : ∀ i ∉ J, L i \ W = Z ∧ (L i).card = 4 ∧ W ⊆ L i := by
    intro i hi
    have hsub : L i \ W ⊆ Z := subset_biUnion_of_mem (fun i : {i : ZMod 5 // i ∉ J} => L i \ W)
      (mem_univ (⟨i, hi⟩ : {i : ZMod 5 // i ∉ J}))
    have h1 : (L i).card - W.card ≤ (L i \ W).card := le_card_sdiff _ _
    have h2 := card_le_card hsub
    have h3 := hL i
    have h4 : (L i \ W).card + (L i ∩ W).card = (L i).card := card_sdiff_add_card_inter _ _
    have h5 : (L i ∩ W).card ≤ W.card := card_le_card inter_subset_right
    have heq : L i \ W = Z := eq_of_subset_of_card_le hsub (by split_ifs at h3 <;> omega)
    refine ⟨heq, by split_ifs at h3 <;> omega, ?_⟩
    have : L i ∩ W = W := eq_of_subset_of_card_le inter_subset_right (by split_ifs at h3 <;> omega)
    rw [← this]; exact inter_subset_left
  have hnoK : ∀ i ∉ J, ¬ K i ∧ ¬ K (i - 2) := by
    intro i hi
    have := hL i; rw [(hLi i hi).2.1] at this
    constructor <;> intro h <;> simp [h] at this <;> split_ifs at this <;> omega
  have hZLE : ∀ i ∉ J, Disjoint Z (LE5 A (i - 2)) := by
    intro i hi
    rw [disjoint_left]; intro c hc hce
    have hcL : c ∈ L i := by rw [← (hLi i hi).1] at hc; exact (mem_sdiff.mp hc).1
    exact disjoint_left.mp hZW hc (hmax i hi (mem_inter.mpr ⟨hcL, hce⟩))
  -- J is nonempty
  have hJne : J.Nonempty := by
    by_contra hJ
    rw [not_nonempty_iff_eq_empty] at hJ
    subst hJ
    obtain ⟨k, hk⟩ : ∃ k : ZMod 5, True := ⟨0, trivial⟩
    have hk2 : k + 2 ∉ (∅ : Finset (ZMod 5)) := by simp
    have hZ : Z = L (k + 2) := by have := (hLi _ hk2).1; simpa [W] using this.symm
    have hZc : Z.card = 4 := by rw [hZ]; exact (hLi _ hk2).2.1
    have hsub : Z ⊆ A (k - 1) := by
      intro c hc
      have h1 : c ∉ LE5 A k := by
        have := disjoint_left.mp (hZLE _ hk2) hc; rwa [show k + 2 - 2 = k by ring] at this
      have h2 : c ∉ A k := by
        have hk' : c ∈ L k := by
          have hk3 : k ∉ (∅ : Finset (ZMod 5)) := by simp
          have := (hLi k hk3).1; simp only [W, image_empty, sdiff_empty] at this
          rw [this]; exact hc
        exact fun h => disjoint_left.mp (hAL k) h hk'
      simp only [LE5, mem_sdiff, mem_univ, true_and, mem_union, not_or] at h1
      tauto
    have := card_le_card hsub; rw [hA, hZc] at this; omega
  obtain ⟨⟨i1, hi1⟩, -⟩ := hI
  -- a paired index whose pentagram successor is unpaired
  obtain ⟨j0, hj0, hi0⟩ : ∃ j0 ∈ J, j0 + 2 ∉ J := by
    by_contra hcon; push Not at hcon
    have := z5_orbit J hJne hcon
    exact hi1 (by rw [this]; exact mem_univ _)
  set i0 := j0 + 2 with hi0def
  -- free pendant edges get colours of Z
  let IF := {i : ZMod 5 // i ∉ J ∧ i ≠ i0}
  have hcardIF : Fintype.card IF ≤ Fintype.card Z := by
    have h1 : Fintype.card IF = (univ.filter (fun i : ZMod 5 => i ∉ J ∧ i ≠ i0)).card :=
      Fintype.card_subtype _
    have h2 : univ.filter (fun i : ZMod 5 => i ∉ J ∧ i ≠ i0) = (Jᶜ).erase i0 := by
      ext x; simp [and_comm]
    rw [h1, h2, card_erase_of_mem (by simpa using hi0), card_compl, ZMod.card, Fintype.card_coe]
    have h3 := hLi i0 hi0
    have h5 : (L i0).card - W.card ≤ (L i0 \ W).card := le_card_sdiff _ _
    rw [h3.1, h3.2.1, hWc] at h5
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcardIF
  -- free cycle edges
  let IE := {k : ZMod 5 // k + 2 ∉ J ∨ k + 2 = j0}
  let M : IE → Finset (Fin 10) := fun k => LE5 A k \ (W ∪ Z)
  obtain ⟨h, hh, hhM⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective M).mp (by
    intro s
    have hcard : s.card ≤ 6 - J.card := by
      refine (card_le_univ s).trans (le_of_eq ?_)
      rw [Fintype.card_subtype]
      have : univ.filter (fun k : ZMod 5 => k + 2 ∉ J ∨ k + 2 = j0) =
          insert (j0 - 2) ((Jᶜ).image (fun i => i - 2)) := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image, mem_compl]
        constructor
        · rintro (h | h)
          · exact Or.inr ⟨k + 2, h, by ring⟩
          · exact Or.inl (by rw [← h]; ring)
        · rintro (h | ⟨i, hi, rfl⟩)
          · exact Or.inr (by rw [h]; ring)
          · exact Or.inl (by rwa [show i - 2 + 2 = i by ring])
      rw [this, card_insert_of_notMem, card_image_of_injective _ (fun x y h => by
        simpa using h), card_compl, ZMod.card]
      · have := card_le_univ J; simp only [ZMod.card] at this; omega
      · simp only [mem_image, mem_compl, not_exists, not_and]
        intro i hi he
        have : i = j0 := by linear_combination he
        exact hi (this ▸ hj0)
    by_cases hs : ∃ k ∈ s, k.1 + 2 ∉ J
    · obtain ⟨k, hk, hkJ⟩ := hs
      have hsub := subset_biUnion_of_mem M hk
      have hM : 6 - J.card ≤ (M k).card := by
        have hd : Disjoint Z (LE5 A k) := by
          have := hZLE _ hkJ; rwa [show k.1 + 2 - 2 = k.1 by ring] at this
        have : M k = LE5 A k \ W := by
          simp only [M]; ext c; simp only [mem_sdiff, mem_union, not_or]
          constructor
          · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun h3 => disjoint_left.mp hd h3 h1⟩
        rw [this]
        have := card_LE5 A hA k
        have : (LE5 A k).card - W.card ≤ (LE5 A k \ W).card := le_card_sdiff _ _
        omega
      have := card_le_card hsub
      omega
    · push Not at hs
      have hs1 : s.card ≤ 1 := by
        refine card_le_one.mpr (fun x hx y hy => Subtype.ext ?_)
        have hx' := (x.2.resolve_left (not_not.mpr (hs x hx)))
        have hy' := (y.2.resolve_left (not_not.mpr (hs y hy)))
        linear_combination hx' - hy'
      rcases s.eq_empty_or_nonempty with he | ⟨k, hk⟩
      · simp [he]
      · have hsub := subset_biUnion_of_mem M hk
        have : 2 ≤ (M k).card := by
          have h1 := card_LE5 A hA k
          have h2 : (M k).card + ((W ∪ Z) ∩ LE5 A k).card ≥ (LE5 A k).card := by
            have := card_sdiff_add_card_inter (LE5 A k) (W ∪ Z)
            simp only [M]; rw [inter_comm]; omega
          have h3 : ((W ∪ Z) ∩ LE5 A k).card ≤ W.card + Z.card :=
            (card_le_card inter_subset_left).trans (card_union_le _ _)
          omega
        have := card_le_card hsub
        omega)
  -- assemble
  have hhW : ∀ k, h k ∉ W ∧ h k ∉ Z ∧ h k ∈ LE5 A k := by
    intro k
    have := hhM k
    simp only [M, mem_sdiff, mem_union, not_or] at this
    exact ⟨this.2.1, this.2.2, this.1⟩
  have hgZ : ∀ i, (g i : Fin 10) ∈ Z := fun i => (g i).2
  let cf : ZMod 5 → Fin 10 := fun i =>
    if hi : i ∈ J then a i else if h0 : i = i0 then a j0 else g ⟨i, hi, h0⟩
  let ce : ZMod 5 → Fin 10 := fun k =>
    if hk : k + 2 ∈ J ∧ k + 2 ≠ j0 then a (k + 2) else h ⟨k, by tauto⟩
  have hcfWZ : ∀ j, cf j ∈ W ∪ Z := by
    intro j
    simp only [cf]
    split_ifs with h1 h2
    · exact mem_union_left _ (hW _ h1)
    · exact mem_union_left _ (hW _ hj0)
    · exact mem_union_right _ (hgZ _)
  refine ⟨ce, cf, n5_good K A L ce cf ?_ ?_ ?_ ?_ ?_⟩
  · intro k
    simp only [ce]
    split_ifs with hk
    · have := (mem_inter.mp (hB _ hk.1)).2; rwa [show k + 2 - 2 = k by ring] at this
    · exact (hhW _).2.2
  · intro i
    simp only [cf]
    split_ifs with hi h0
    · exact (mem_inter.mp (hB _ hi)).1
    · rw [h0]; exact (hLi i0 hi0).2.2 (hW _ hj0)
    · have h' : (g ⟨i, hi, h0⟩ : Fin 10) ∈ L i \ W := by rw [(hLi i hi).1]; exact hgZ _
      exact (mem_sdiff.mp h').1
  · intro k k' hkk
    simp only [ce] at hkk
    split_ifs at hkk with h1 h2 h2
    · have := hinj (mem_coe.mpr h1.1) (mem_coe.mpr h2.1) hkk; linear_combination this
    · exact absurd (by rw [← hkk]; exact hW _ h1.1) (hhW _).1
    · exact absurd (by rw [hkk]; exact hW _ h2.1) (hhW _).1
    · exact congrArg Subtype.val (hh hkk)
  · intro i j hij
    by_cases h1 : i + 2 ∈ J ∧ i + 2 ≠ j0
    · have hce : ce i = a (i + 2) := by simp only [ce]; rw [dif_pos h1]
      rw [hce] at hij
      simp only [cf] at hij
      by_cases h2 : j ∈ J
      · rw [dif_pos h2] at hij; exact (hinj (mem_coe.mpr h1.1) (mem_coe.mpr h2) hij).symm
      · rw [dif_neg h2] at hij
        by_cases h3 : j = i0
        · rw [dif_pos h3] at hij
          exact absurd (hinj (mem_coe.mpr h1.1) (mem_coe.mpr hj0) hij) h1.2
        · rw [dif_neg h3] at hij
          exact absurd (hgZ _) (disjoint_right.mp hZW (by rw [← hij]; exact hW _ h1.1))
    · have hce : ce i = h ⟨i, by tauto⟩ := by simp only [ce]; rw [dif_neg h1]
      have := hcfWZ j
      rw [← hij, hce] at this
      rcases mem_union.mp this with h5 | h5
      · exact absurd h5 (hhW _).1
      · exact absurd h5 (hhW _).2.1
  · intro i j hne hij
    simp only [cf] at hij
    have hgW : ∀ (x : IF) (c : Fin 10), c ∈ W → (g x : Fin 10) ≠ c :=
      fun x c hc he => disjoint_right.mp hZW (he ▸ hc) (hgZ x)
    have hi0' : i0 - 2 = j0 := by rw [hi0def]; ring
    by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
    · rw [dif_pos hi, dif_pos hj] at hij
      exact absurd (hinj (mem_coe.mpr hi) (mem_coe.mpr hj) hij) hne
    · rw [dif_pos hi, dif_neg hj] at hij
      by_cases h3 : j = i0
      · rw [dif_pos h3] at hij
        have := hinj (mem_coe.mpr hi) (mem_coe.mpr hj0) hij
        refine Or.inl ⟨by rw [h3, this], fun hk => (hnoK _ hi0).2 ?_⟩
        rw [hi0', ← this]; exact hk
      · rw [dif_neg h3] at hij; exact absurd hij.symm (hgW _ _ (hW _ hi))
    · rw [dif_neg hi, dif_pos hj] at hij
      by_cases h3 : i = i0
      · rw [dif_pos h3] at hij
        have := hinj (mem_coe.mpr hj0) (mem_coe.mpr hj) hij
        refine Or.inr ⟨by rw [h3, ← this], fun hk => (hnoK _ hi0).2 ?_⟩
        rw [hi0', this]; exact hk
      · rw [dif_neg h3] at hij; exact absurd hij (hgW _ _ (hW _ hj))
    · rw [dif_neg hi, dif_neg hj] at hij
      by_cases h3 : i = i0 <;> by_cases h4 : j = i0
      · exact absurd (h3.trans h4.symm) hne
      · rw [dif_pos h3, dif_neg h4] at hij; exact absurd hij.symm (hgW _ _ (hW _ hj0))
      · rw [dif_neg h3, dif_pos h4] at hij; exact absurd hij (hgW _ _ (hW _ hj0))
      · rw [dif_neg h3, dif_neg h4] at hij
        have := g.injective (Subtype.ext hij)
        exact absurd (congrArg Subtype.val this) hne



theorem n5_proof : N5Stmt := by
  intro K A L hA hL hAL
  obtain ⟨J, a, hB, hinj, hmax⟩ := exists_max_psdr (fun j => L j ∩ LE5 A (j - 2))
  have hL4 : ∀ i, 4 ≤ (L i).card := fun i => by have := hL i; split_ifs at this <;> omega
  by_cases hst : (univ : Finset {i : ZMod 5 // i ∉ J}).Nonempty ∧
      ((univ : Finset {i : ZMod 5 // i ∉ J}).biUnion (fun i => L i \ J.image a)).card + J.card ≤ 4
  · exact n5_sol2 K A L hA hL hAL J a hB hinj hmax hst.1 hst.2
  · obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp
      (n5_hall A L hA hL4 J (J.image a) (card_image_of_injOn hinj) hmax hst)
    exact n5_sol1 K A L J a hB hinj f hf hft


variable {G : SimpleGraph V} {n : ℕ}

lemma z5_dist : ∀ i j : ZMod 5, i ≠ j → 5 ≤ (j - i).val + 3 → 5 ≤ (i - j).val + 3 →
    j = i + 2 ∨ i = j + 2 := by decide

lemma SC.conf_FF5 (C : SC G 5) {i j : ZMod 5} (hij : i ≠ j) (h : Conf G (C.F i) (C.F j)) :
    j = i + 1 ∨ i = j + 1 ∨ (G.Adj (C.u i) (C.u (i + 2)) ∧ j = i + 2) ∨
      (G.Adj (C.u j) (C.u (j + 2)) ∧ i = j + 2) := by
  have hI : Function.Injective C.u := fun a b h => C.u_inj le_rfl h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  simp only [SC.F, Sym2.mem_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rcases C.rel hxy with h | h | h
    · exact absurd h.symm hij
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hxy with h | h
    · exact absurd h.symm (C.u_out _ _)
    · exact absurd (C.v_adj_u' hI h) hij
  · rcases hxy with h | h
    · exact absurd h (C.u_out _ _)
    · exact absurd (C.v_adj_u' hI h.symm).symm hij
  · rcases hxy with h | h
    · exact absurd (hI h) hij
    · rcases z5_dist i j hij (C.u_adj_dist hij h) (C.u_adj_dist (Ne.symm hij) h.symm) with e | e
      · exact Or.inr (Or.inr (Or.inl ⟨e ▸ h, e⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [← e]; exact h.symm, e⟩))

/-- Five-cycles. -/
lemma SC.five (C : SC G 5) (hn5 : N5Stmt) (hdeg : ∀ x, G.degree x ≤ 3)
    (IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c) :
    ∃ c : Sym2 V → Fin 10, Strong G c := by
  have hI : Function.Injective C.u := fun a b h => C.u_inj le_rfl h
  obtain ⟨c', hc'⟩ := C.colour_minus hdeg IH
  set S := Set.range C.v with hSdef
  have hold : ∀ f ∈ G.edgeSet, ¬ Inc S f →
      f ∈ (Gm G S (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)).edgeSet :=
    fun f hf hS => old_mem_Gm hf hS
  let K : ZMod 5 → Prop := fun i => G.Adj (C.u i) (C.u (i + 2))
  let A : ZMod 5 → Finset (Fin 10) := fun i => (OE G S (C.u i)).image c'
  let L : ZMod 5 → Finset (Fin 10) := fun i => univ \ Forb G S c' (C.F i)
  have hA : ∀ i, (A i).card = 2 := fun i => C.card_A hI hc' hold i
  have hL : ∀ i, 4 + (if K i then 1 else 0) + (if K (i - 2) then 1 else 0) ≤ (L i).card := by
    intro i
    have hz : ∀ k : ZMod 5, k + 2 ≠ k - 2 := by decide
    have hne : C.u (i + 2) ≠ C.u (i - 2) := fun e => absurd (hI e) (hz i)
    have key : ∀ Q : Finset V, (∀ z ∈ Q, ∃ j, z = C.u j ∧ G.Adj (C.u i) z) →
        4 + Q.card ≤ (L i).card := by
      intro Q hQ
      have := C.card_Forb_F_chord c' hdeg i Q hQ
      rw [← hSdef] at this
      simp only [L, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    have e2 : i - 2 + 2 = i := by ring
    by_cases h1 : K i <;> by_cases h2 : K (i - 2) <;> simp only [h1, h2, if_true, if_false]
    · have := key {C.u (i + 2), C.u (i - 2)} (by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨_, rfl, h1⟩
        · refine ⟨_, rfl, ?_⟩
          have := h2; simp only [K, e2] at this; exact this.symm)
      rw [card_pair hne] at this; omega
    · have := key {C.u (i + 2)} (by
        intro z hz
        rw [mem_singleton] at hz; subst hz; exact ⟨_, rfl, h1⟩)
      simp at this; omega
    · have := key {C.u (i - 2)} (by
        intro z hz
        rw [mem_singleton] at hz; subst hz
        refine ⟨_, rfl, ?_⟩
        have := h2; simp only [K, e2] at this; exact this.symm)
      simp at this; omega
    · have := key ∅ (by simp); simp at this; omega
  have hAL : ∀ i, Disjoint (A i) (L i) := by
    intro i
    rw [disjoint_left]
    intro a ha haL
    obtain ⟨f, hf, rfl⟩ := mem_image.mp ha
    have hf' := OE_sub_edgeSet hf
    simp only [L, mem_sdiff, mem_univ, true_and] at haL
    exact haL (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf'.1, hf'.2.1,
      ⟨C.u i, Sym2.mem_mk_right _ _, C.u i, hf'.2.2, Or.inl rfl⟩⟩, rfl⟩)
  obtain ⟨ce, cf, hce, hcf, hcon, hK⟩ := hn5 K A L hA hL hAL
  apply C.extend_cycle _ _ _ c' hc' ce cf
  · intro i hmem
    rcases mem_union.mp (C.Forb_E_sub c' i hmem) with h | h
    · exact (hce i).1 h
    · exact (hce i).2 h
  · intro i hmem
    have := hcf i
    simp only [L, mem_sdiff] at this
    exact this.2 hmem
  · intro i j hij hc
    rcases C.conf_EE hij hc with rfl | rfl | rfl | rfl
    · exact (hcon i).1
    · exact (hcon i).2.1
    · exact ((hcon j).1).symm
    · exact ((hcon j).2.1).symm
  · intro i j hc
    rcases C.conf_EF hI hc with rfl | rfl | rfl | rfl
    · exact (hcon _).2.2.1
    · exact (hcon _).2.2.2.1
    · exact (hcon _).2.2.2.2.1
    · exact (hcon _).2.2.2.2.2.1
  · intro i j hij hc
    rcases C.conf_FF5 hij hc with rfl | rfl | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · exact (hcon i).2.2.2.2.2.2
    · exact ((hcon j).2.2.2.2.2.2).symm
    · exact hK i hk
    · exact (hK j hk).symm



/-- The abstract cyclic lemma for six-cycles with chords `u i ~ u (i + 3)` (proved separately). -/
def ACLK6Stmt : Prop := ∀ (K : ZMod 6 → Prop), (∀ i, K i → K (i + 3)) →
  ∀ (A L : ZMod 6 → Finset (Fin 10))
    (hA : ∀ i, (A i).card = 2) (hL : ∀ i, 4 + (if K i then 1 else 0) ≤ (L i).card)
    (hAL : ∀ i, Disjoint (A i) (L i))
    (h13 : Disjoint (A 1) (A 3)) (h24 : Disjoint (A 2) (A 4))
    (hγ1 : ∃ γ ∈ L 1, γ ∈ L 3) (hγ2 : ∃ γ ∈ L 2, γ ∈ L 4),
    ∃ ce cf : ZMod 6 → Fin 10, (∀ i, ce i ∉ A (i - 1) ∧ ce i ∉ A i) ∧ (∀ i, cf i ∈ L i) ∧
      (∀ i, ce i ≠ ce (i + 1) ∧ ce i ≠ ce (i + 2) ∧ ce i ≠ cf (i - 2) ∧ ce i ≠ cf (i - 1) ∧
        ce i ≠ cf i ∧ ce i ≠ cf (i + 1) ∧ cf i ≠ cf (i + 1)) ∧ (∀ i, K i → cf i ≠ cf (i + 3))

variable {G : SimpleGraph V} {n : ℕ}

lemma z6_dist : ∀ i j : ZMod 6, i ≠ j → 6 ≤ (j - i).val + 3 → 6 ≤ (i - j).val + 3 →
    j = i + 3 := by decide

lemma SC.six (C : SC G 6) (hK6 : ACLK6Stmt) (hdeg : ∀ x, G.degree x ≤ 3)
    (IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c) :
    ∃ c : Sym2 V → Fin 10, Strong G c := by
  have hI : Function.Injective C.u := fun a b h => C.u_inj (by omega) h
  have hfar : ∀ i j, G.Adj (C.u i) (C.u j) → j = i + 3 := by
    intro i j h
    have hij : i ≠ j := by rintro rfl; exact G.irrefl h
    exact z6_dist i j hij (C.u_adj_dist hij h) (C.u_adj_dist (Ne.symm hij) h.symm)
  let K : ZMod 6 → Prop := fun i => G.Adj (C.u i) (C.u (i + 3))
  have h33 : ∀ i : ZMod 6, i + 3 + 3 = i := by decide
  have hKs : ∀ i, K i → K (i + 3) := by
    intro i h; simp only [K, h33]; exact h.symm
  refine C.largeG (by omega) hI (fun h => absurd (hfar _ _ h) (by decide))
    (fun h => absurd (hfar _ _ h) (by decide)) (fun i j => G.Adj (C.u i) (C.u j))
    (fun i => if K i then 1 else 0) ?_ ?_ ?_ hdeg IH
  · intro i j hij h
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    simp only [SC.F, Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rcases C.rel hxy with h | h | h
      · exact absurd h.symm hij
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hxy with h | h
      · exact absurd h.symm (C.u_out _ _)
      · exact absurd (C.v_adj_u' hI h) hij
    · rcases hxy with h | h
      · exact absurd h (C.u_out _ _)
      · exact absurd (C.v_adj_u' hI h.symm).symm hij
    · rcases hxy with h | h
      · exact absurd (hI h) hij
      · exact Or.inr (Or.inr h)
  · intro i
    by_cases hk : K i
    · refine ⟨{C.u (i + 3)}, by simp [hk], ?_⟩
      intro z hz
      rw [mem_singleton] at hz; subst hz
      exact ⟨_, rfl, hk⟩
    · exact ⟨∅, by simp [hk], by simp⟩
  · intro A L hA hL hAL h13 h24 hγ1 hγ2
    obtain ⟨ce, cf, h1, h2, h3, h4⟩ := hK6 K hKs A L hA hL hAL h13 h24 hγ1 hγ2
    refine ⟨ce, cf, h1, h2, h3, fun i j hij => ?_⟩
    have := hfar i j hij
    subst this
    exact h4 i hij


variable {G : SimpleGraph V} {n : ℕ}

lemma SC.u_ne_succ (C : SC G n) (h4 : 4 ≤ n) (i : ZMod n) : C.u i ≠ C.u (i + 1) := by
  intro h
  have := C.arc_bound i 1 (by omega) 1 (fun _ => C.u i) (fun j _ k => C.u_out i k)
    (fun j j' hj hj' _ => by omega) (fun j hj => by omega)
    (fun _ => by rw [Nat.cast_one, h]; exact (C.u_spec (i + 1)).1)
    (fun _ => (C.u_spec i).1.symm) (fun h => by omega) (by omega)
  omega

/-- Colours at two `G'`-adjacent pendant ends share at most one colour. -/
lemma inter_card_le_one {G G' : SimpleGraph V} {S : Set V} {c' : Sym2 V → Fin 10}
    (hc' : Strong G' c') (hold : ∀ f ∈ G.edgeSet, ¬ Inc S f → f ∈ G'.edgeSet) {x y : V}
    (hxy : x ≠ y) (hadj : G'.Adj x y) :
    ((OE G S x).image c' ∩ (OE G S y).image c').card ≤ 1 := by
  refine card_le_one.mpr (fun a ha b hb => ?_)
  have key : ∀ a ∈ (OE G S x).image c' ∩ (OE G S y).image c', a = c' s(x, y) := by
    intro a ha
    obtain ⟨f, hf, rfl⟩ := mem_image.mp (mem_inter.mp ha).1
    obtain ⟨g, hg, hfg⟩ := mem_image.mp (mem_inter.mp ha).2
    have hf' := OE_sub_edgeSet hf
    have hg' := OE_sub_edgeSet hg
    by_cases hne : f = g
    · subst hne
      obtain ⟨z, -, -, -, rfl⟩ := mem_OE_iff.mp hf
      rcases Sym2.mem_iff.mp hg'.2.2 with h | h
      · exact absurd h.symm hxy
      · rw [h]
    · exact absurd hfg.symm (conf_via_extra hc' (hold f hf'.1 hf'.2.1) (hold g hg'.1 hg'.2.1) hne
        hf'.2.2 hg'.2.2 (Or.inr hadj))
  rw [key a ha, key b hb]

lemma SC.card_OE_two_cyc (C : SC G n) {i j : ZMod n} (hij : i ≠ j) (h : C.u i = C.u j) :
    (OE G (Set.range C.v) (C.u i)).card ≤ 1 := by
  refine (card_OE_le G _ _).trans ?_
  have hsub : (G.neighborFinset (C.u i)).filter (fun y => C.u i ∉ Set.range C.v ∧ y ∉ Set.range C.v) ⊆
      ((G.neighborFinset (C.u i)).erase (C.v i)).erase (C.v j) := by
    intro y hy
    simp only [mem_filter] at hy
    refine mem_erase.mpr ⟨fun h => hy.2.2 ⟨j, h.symm⟩, mem_erase.mpr ⟨fun h => hy.2.2 ⟨i, h.symm⟩, hy.1⟩⟩
  refine (card_le_card hsub).trans ?_
  have hvj : C.v j ∈ (G.neighborFinset (C.u i)).erase (C.v i) := by
    refine mem_erase.mpr ⟨fun h => hij (C.inj h).symm, ?_⟩
    rw [h]; simpa using (C.u_spec j).1.symm
  rw [card_erase_of_mem hvj, card_erase_of_mem (by simpa using (C.u_spec i).1.symm),
    G.card_neighborFinset_eq_degree, C.deg_u]

/-- Four-cycles. -/
lemma SC.four (C : SC G 4) (hdeg : ∀ x, G.degree x ≤ 3)
    (IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c) :
    ∃ c : Sym2 V → Fin 10, Strong G c := by
  set S := Set.range C.v with hSdef
  have hne1 : ∀ i, C.u i ≠ C.u (i + 1) := C.u_ne_succ le_rfl
  have hne1' : ∀ i, C.u (i + 1) ≠ C.u i := fun i h => hne1 i h.symm
  have h22 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  have h2ne : ∀ i : ZMod 4, i ≠ i + 2 := by decide
  let Q : ZMod 4 → Prop := fun i => C.u i ≠ C.u (i + 2) ∧ ¬ G.Adj (C.u i) (C.u (i + 2))
  have hQ : ∀ i, Q i → Q (i + 2) := by
    intro i ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h, h22]), fun h => h2 (by rw [h22] at h; exact h.symm)⟩
  let P : V → V → Prop := fun x y => ∃ i, x = C.u i ∧ y = C.u (i + 2) ∧ Q i
  have hPs : ∀ x y, P x y → P y x := by
    rintro x y ⟨i, rfl, rfl, hq⟩
    exact ⟨i + 2, rfl, by rw [h22], hQ i hq⟩
  have hPi : ∀ x, ¬ P x x := by
    rintro x ⟨i, rfl, h, hq⟩
    exact hq.1 h
  set G' := Gm G S P hPs hPi with hG'def
  -- index facts in ZMod 4
  have hcases : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 := by decide
  have hu_eq : ∀ i j, C.u i = C.u j → j = i ∨ j = i + 2 := by
    intro i j h
    rcases hcases i j with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd h (hne1 i)
    · exact Or.inr rfl
    · exact absurd h (hne1' j)
  have hdeg' : ∀ x, G'.degree x ≤ 3 := by
    apply Gm_degree_le' G S P hPs hPi hdeg
    rintro x y ⟨i, rfl, rfl, hq⟩
    refine ⟨⟨C.v i, ⟨i, rfl⟩, (C.u_spec i).1.symm⟩, ?_⟩
    rintro y' ⟨j, hj, rfl, hq'⟩
    rcases hu_eq i j hj with rfl | rfl
    · rfl
    · exact absurd (by rw [h22]; exact hj.symm) hq'.1
  have hlt : G'.edgeSet.ncard < G.edgeSet.ncard := by
    apply ncard_Gm_lt G S P hPs hPi 2
    · have : {e | ∃ x y, P x y ∧ e = s(x, y)} ⊆
          ({s(C.u 0, C.u 2), s(C.u 1, C.u 3)} : Finset (Sym2 V)) := by
        rintro e ⟨x, y, ⟨i, rfl, rfl, -⟩, rfl⟩
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases i
        · left; rfl
        · right; rfl
        · left; exact Sym2.eq_swap
        · right; exact Sym2.eq_swap
      refine (Set.ncard_le_ncard this (Set.toFinite _)).trans ?_
      rw [Set.ncard_coe_finset]; exact card_le_two
    · have hsub : (({C.E 0, C.E 1, C.E 2} : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
          {e | e ∈ G.edgeSet ∧ Inc S e} := by
        intro e he
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl | rfl <;>
          exact ⟨C.E_mem _, C.v _, Sym2.mem_mk_right _ _, ⟨_, rfl⟩⟩
      refine lt_of_lt_of_le ?_ (Set.ncard_le_ncard hsub (Set.toFinite _))
      rw [Set.ncard_coe_finset]
      have e01 : C.E 0 ≠ C.E 1 := fun h => absurd (C.E_inj h) (by decide)
      have e02 : C.E 0 ≠ C.E 2 := fun h => absurd (C.E_inj h) (by decide)
      have e12 : C.E 1 ≠ C.E 2 := fun h => absurd (C.E_inj h) (by decide)
      rw [card_insert_of_notMem (by simp [e01, e02]), card_pair e12]
      omega
  obtain ⟨c', hc'⟩ := IH G' hlt hdeg'
  have hold : ∀ f ∈ G.edgeSet, ¬ Inc S f → f ∈ G'.edgeSet := fun f hf hS => old_mem_Gm hf hS
  let A : ZMod 4 → Finset (Fin 10) := fun i => (OE G S (C.u i)).image c'
  have hA : ∀ i, (A i).card ≤ 2 := fun i => card_image_le.trans (C.card_OE_u hdeg i)
  have hopp : ∀ i, (A i ∩ A (i + 2)).card ≤ 1 := by
    intro i
    by_cases he : C.u i = C.u (i + 2)
    · exact (card_le_card inter_subset_left).trans
        (card_image_le.trans (C.card_OE_two_cyc (h2ne i) he))
    · refine inter_card_le_one hc' hold he ?_
      by_cases ha : G.Adj (C.u i) (C.u (i + 2))
      · have huS : ∀ k, C.u k ∉ S := by rintro k ⟨j, hj⟩; exact C.u_out k j hj.symm
        exact Gm_adj.mpr (Or.inl ⟨ha, huS _, huS _⟩)
      · exact Gm_adj.mpr (Or.inr ⟨i, rfl, rfl, he, ha⟩)
  have hLF : ∀ i, 4 ≤ (univ \ Forb G S c' (C.F i)).card := by
    intro i
    have := C.card_Forb_F c' hdeg i
    rw [← hSdef] at this
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hLE : ∀ i, univ \ (A (i - 1) ∪ A i) ⊆ univ \ Forb G S c' (C.E i) :=
    fun i => sdiff_subset_sdiff subset_rfl (C.Forb_E_sub c' i)
  obtain ⟨ce, cf, hce, hcf, hie, hif, hef⟩ := n4_abs A _ _ hA hopp hLF hLE
  apply C.extend_cycle P hPs hPi c' hc' ce cf
  · intro i h; have := hce i; simp only [mem_sdiff] at this; exact this.2 h
  · intro i h; have := hcf i; simp only [mem_sdiff] at this; exact this.2 h
  · intro i j hij _ h; exact hij (hie h)
  · intro i j _ h; exact hef i j h
  · intro i j hij _ h; exact hij (hif h)



lemma SC.dispatch (hacl : ACLStmt) (hn5 : N5Stmt) (hK6 : ACLK6Stmt) {G : SimpleGraph V}
    {n : ℕ} (C : SC G n) (hdeg : ∀ x, G.degree x ≤ 3)
    (IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c) : ∃ c : Sym2 V → Fin 10, Strong G c := by
  by_cases hbig : 7 ≤ n
  · exact C.large (by omega) (fun i j h => C.u_inj (by omega) h) (C.u_nadj hbig) (hacl n (by omega))
      hdeg IH
  have h3 := C.three
  by_cases hn3 : n = 3
  · subst hn3; exact C.tri hdeg IH
  by_cases hn4 : n = 4
  · subst hn4; exact C.four hdeg IH
  by_cases hn5' : n = 5
  · subst hn5'; exact C.five hn5 hdeg IH
  by_cases hn6 : n = 6
  · subst hn6; exact C.six hK6 hdeg IH
  have hU : ∀ i j, ¬ G.Adj (C.u i) (C.u j) := C.u_nadj (by omega)
  exact C.large (by omega) (fun i j h => C.u_inj (by omega) h) hU (hacl n (by omega)) hdeg IH

theorem main_thm (hacl : ACLStmt) (hn5 : N5Stmt) (hK6 : ACLK6Stmt) :
    ∀ G : SimpleGraph V, (∀ v, G.degree v ≤ 3) → ∃ c : Sym2 V → Fin 10, Strong G c := by
  intro G
  induction h : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | _ k IHk =>
  intro hdeg
  have IH : ∀ G' : SimpleGraph V, G'.edgeSet.ncard < G.edgeSet.ncard → (∀ v, G'.degree v ≤ 3) →
      ∃ c : Sym2 V → Fin 10, Strong G' c := fun G' hlt hd => IHk _ (h ▸ hlt) G' rfl hd
  -- a vertex of degree one or two
  by_cases hlow : ∃ v, 1 ≤ G.degree v ∧ G.degree v ≤ 2
  · obtain ⟨v, h1, h2⟩ := hlow
    obtain ⟨c', hc'⟩ := IH _ (by
        apply ncard_Gm_lt G {v} _ _ _ 0 (by
          simp)
        obtain ⟨a, ha⟩ : ∃ a, G.Adj v a := by
          have : 0 < (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; omega
          obtain ⟨a, ha⟩ := card_pos.mp this
          exact ⟨a, by simpa using ha⟩
        rw [Set.ncard_pos (Set.toFinite _)]
        exact ⟨s(v, a), ha, v, Sym2.mem_mk_left _ _, rfl⟩)
      (Gm_degree_le G {v} hdeg)
    exact reduce_low G hdeg v h1 h2 c' hc'
  push Not at hlow
  have hdeg03 : ∀ x, G.degree x = 0 ∨ G.degree x = 3 := by
    intro x
    have := hdeg x
    by_cases h0 : G.degree x = 0
    · exact Or.inl h0
    · have := hlow x (by omega); omega
  by_cases hE : ∃ x y, G.Adj x y
  · have hna := not_acyclic G hdeg03 hE
    obtain ⟨a, w, hw, -⟩ := (SimpleGraph.exists_girth_eq_length).mpr hna
    have hex : ∃ m, HasCyc G m := ⟨_, hasCyc_of_walk G w hw⟩
    set n := Nat.find hex with hn
    have hcyc : HasCyc G n := Nat.find_spec hex
    obtain ⟨h3, f, hfinj, hfadj⟩ := hcyc
    let C : SC G n := ⟨f, hfinj, hfadj, h3, fun m hm => Nat.find_min hex hm, hdeg03⟩
    exact C.dispatch hacl hn5 hK6 hdeg IH
  · push Not at hE
    refine ⟨fun _ => 0, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ a b => exact absurd he (hE a b)

lemma deg_eq_natCard (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = Nat.card (G.neighborSet v) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Nat.card_eq_fintype_card]

/-- The statement in the form of the problem (all degrees zero or three). -/
theorem cubic_form (hacl : ACLStmt) (hn5 : N5Stmt) (hK6 : ACLK6Stmt) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ v : V, G.degree v = 0 ∨ G.degree v = 3) :
    ∃ c : G.edgeSet → Fin 10, ∀ e f : G.edgeSet, e ≠ f → c e = c f →
      ∀ x ∈ (e : Sym2 V), ∀ y ∈ (f : Sym2 V), x ≠ y ∧ ¬ G.Adj x y := by
  obtain ⟨c, hc⟩ := main_thm hacl hn5 hK6 G (fun v => by
    have := hG v
    rw [deg_eq_natCard] at this ⊢
    omega)
  exact ⟨fun e => c e, toIsStrong G c hc⟩

/-- Maximum degree at most three. -/
theorem subcubic_form (hacl : ACLStmt) (hn5 : N5Stmt) (hK6 : ACLK6Stmt) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.maxDegree ≤ 3) :
    ∃ c : G.edgeSet → Fin 10, ∀ e f : G.edgeSet, e ≠ f → c e = c f →
      ∀ x ∈ (e : Sym2 V), ∀ y ∈ (f : Sym2 V), x ≠ y ∧ ¬ G.Adj x y := by
  obtain ⟨c, hc⟩ := main_thm hacl hn5 hK6 G (fun v => by
    have := (G.degree_le_maxDegree v).trans hG
    rw [deg_eq_natCard] at this ⊢
    omega)
  exact ⟨fun e => c e, toIsStrong G c hc⟩



lemma card_OC_le_gen (G : SimpleGraph V) (S : Set V) (d : ℕ) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (x y : V) :
    (OC G S s(x, y)).card ≤ (OE G S x).card + (OE G S y).card +
      d * ((G.neighborFinset x).erase y).card + d * ((G.neighborFinset y).erase x).card := by
  refine (card_le_card (OC_subset G S x y)).trans ?_
  refine (card_union_le _ _).trans ?_
  refine add_le_add ((card_union_le _ _).trans (add_le_add (card_union_le _ _) ?_)) ?_
  · refine card_biUnion_le.trans ?_
    rw [mul_comm]
    refine sum_le_card_nsmul _ _ _ (fun z hz => ?_)
    have hz' : G.Adj z x := (G.mem_neighborFinset x z).mp (mem_of_mem_erase hz) |>.symm
    have := card_OE_sdiff_le G S hz'
    have := hdeg z
    omega
  · refine card_biUnion_le.trans ?_
    rw [mul_comm]
    refine sum_le_card_nsmul _ _ _ (fun z hz => ?_)
    have hz' : G.Adj z y := (G.mem_neighborFinset y z).mp (mem_of_mem_erase hz) |>.symm
    have := card_OE_sdiff_le G S hz'
    have := hdeg z
    omega

/-- Every graph of maximum degree at most two has a strong edge colouring with five colours. -/
theorem deg2_five : ∀ G : SimpleGraph V, (∀ v, G.degree v ≤ 2) →
    ∃ c : Sym2 V → Fin 5, Strong G c := by
  intro G
  induction h : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | _ k IHk =>
  intro hdeg
  by_cases hE : ∃ v, 1 ≤ G.degree v
  · obtain ⟨v, h1⟩ := hE
    have h2 := hdeg v
    obtain ⟨a, ha⟩ : ∃ a, G.Adj v a := by
      have : 0 < (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; omega
      obtain ⟨a, ha⟩ := card_pos.mp this
      exact ⟨a, by simpa using ha⟩
    have hlt : (Gm G {v} (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)).edgeSet.ncard < k := by
      rw [← h]
      apply ncard_Gm_lt G {v} _ _ _ 0 (by simp)
      rw [Set.ncard_pos (Set.toFinite _)]
      exact ⟨s(v, a), ha, v, Sym2.mem_mk_left _ _, rfl⟩
    have hdeg' : ∀ x, (Gm G {v} (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)).degree x ≤ 2 := by
      intro x
      refine le_trans ?_ (hdeg x)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      apply card_le_card
      intro y hy
      simp only [SimpleGraph.mem_neighborFinset, Gm_adj, or_false] at hy ⊢
      exact hy.1
    obtain ⟨c', hc'⟩ := IHk _ hlt _ rfl hdeg'
    refine reduce_low_gen G v h1 h2 c' hc' (fun b hb => ?_)
    have : (Forb G {v} c' s(v, b)).card ≤ 3 := by
      refine card_image_le.trans ((card_OC_le_gen G {v} 1 hdeg v b).trans ?_)
      have h0 : (OE G {v} v).card = 0 := by rw [OE_of_mem (by simp)]; simp
      have hA : (OE G {v} b).card ≤ 1 := by
        have := card_OE_le_pred G {v} hb.symm (show v ∈ ({v} : Set V) by simp)
        have := hdeg b; omega
      have hNv : ((G.neighborFinset v).erase b).card ≤ 1 := by
        rw [card_erase_of_mem (by simpa using hb), G.card_neighborFinset_eq_degree]; omega
      have hNa : ((G.neighborFinset b).erase v).card ≤ 1 := by
        rw [card_erase_of_mem (by simpa using hb.symm), G.card_neighborFinset_eq_degree]
        have := hdeg b; omega
      omega
    omega
  · push Not at hE
    refine ⟨fun _ => 0, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, he⟩
      have := hE a; omega



theorem acl_stmt : ACLStmt := fun n hn A L hA hL hAL h13 h24 hγ1 hγ2 =>
  QACL.acl n hn A L hA hL hAL h13 h24 hγ1 hγ2

/-- Maximum degree two or three, in the form of the first reduction. -/
theorem r1_form (hK6 : ACLK6Stmt) (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : 2 ≤ G.maxDegree) (h3 : G.maxDegree ≤ 3) :
    ∃ (m : ℕ) (c : G.edgeSet → Fin m),
      (∀ e f : G.edgeSet, e ≠ f → c e = c f →
        ∀ x ∈ (e : Sym2 V), ∀ y ∈ (f : Sym2 V), x ≠ y ∧ ¬ G.Adj x y) ∧
      (Even G.maxDegree → 4 * m ≤ 5 * G.maxDegree ^ 2) ∧
      (Odd G.maxDegree → 4 * m + 2 * G.maxDegree ≤ 5 * G.maxDegree ^ 2 + 1) := by
  by_cases hd : G.maxDegree = 2
  · obtain ⟨c, hc⟩ := deg2_five G (fun v => by
      have := (G.degree_le_maxDegree v).trans hd.le
      rw [deg_eq_natCard] at this ⊢
      exact this)
    exact ⟨5, fun e => c e, toIsStrong G c hc, fun _ => by rw [hd]; norm_num,
      fun ho => by rw [hd] at ho; exact absurd ho (by decide)⟩
  · have hd3 : G.maxDegree = 3 := by omega
    obtain ⟨c, hc⟩ := subcubic_form acl_stmt n5_proof hK6 G h3
    exact ⟨10, c, hc, fun he => by rw [hd3] at he; exact absurd he (by decide), fun _ => by rw [hd3]; norm_num⟩


end QSEC

namespace QSEC
theorem aclk6_proof : ACLK6Stmt := QACL.aclk6
end QSEC

theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R2.H2 := by
  intro V _ G _ hG
  exact QSEC.cubic_form QSEC.acl_stmt QSEC.n5_proof QSEC.aclk6_proof G hG
