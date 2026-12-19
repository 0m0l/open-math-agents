import OMAStatements.S_mse_2280024

open Set
open scoped BigOperators Matrix

namespace OMA.S_mse_2280024

theorem bank_stock (b : Board) : zoneCards (bank b) .stock = zoneCards b .stock := by
  ext c
  simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : b.location c with
  | stock => simp [bank, h]
  | book p => simp [bank, h]
  | hand p => by_cases hh : completeRank b p c.1 <;> simp [bank, h, hh]

theorem bank_hand (b : Board) (p : Bool) :
    zoneCards (bank b) (.hand p) ⊆ zoneCards b (.hand p) := by
  intro c hc
  have hh := (Finset.mem_filter.mp hc).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  cases h : b.location c with
  | stock => simp [bank, h] at hh
  | book p => simp [bank, h] at hh
  | hand q =>
    by_cases hq : completeRank b q c.1
    · simp [bank, h, hq] at hh
    · simpa [bank, h, hq] using hh

theorem cards_card_le (b : Board) (z : Zone) : (zoneCards b z).card ≤ 52 := by
  exact (Finset.card_le_univ _).trans_eq (by decide)

theorem transfer_decreases (b : Board) (r : Rank)
    (h : ∃ c : Card, c.1 = r ∧ b.location c = .hand (!b.turn)) :
    potential (transfer b r) < potential b := by
  let raw : Board :=
    { b with location := fun c => if c.1 = r ∧ b.location c = .hand (!b.turn)
        then .hand b.turn else b.location c }
  have hs : zoneCards raw .stock = zoneCards b .stock := by
    ext c
    simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and, raw]
    split <;> simp_all
  have hh : zoneCards raw (.hand (!b.turn)) ⊂ zoneCards b (.hand (!b.turn)) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro c
      simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and, raw]
      split <;> simp_all
    · obtain ⟨c, hcr, hch⟩ := h
      intro e
      have hc : c ∈ zoneCards b (.hand (!b.turn)) := by simp [zoneCards, hch]
      rw [← e] at hc
      simp [zoneCards, raw, hcr, hch] at hc
  change potential (bank raw) < potential b
  unfold potential
  rw [bank_stock, hs]
  exact Nat.add_lt_add_left
    ((Finset.card_le_card (bank_hand raw (!b.turn))).trans_lt (Finset.card_lt_card hh)) _

theorem takeStock_decreases (b : Board) (c : Card) (k : Bool)
    (hc : b.location c = .stock) : potential (takeStock b c k) < potential b := by
  let raw : Board := { location := fun a => if a = c then .hand b.turn else b.location a
                       turn := if k then b.turn else !b.turn }
  have hs : zoneCards raw .stock = (zoneCards b .stock).erase c := by
    ext a
    simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, raw]
    split <;> simp_all
  have hpos : c ∈ zoneCards b .stock := by simp [zoneCards, hc]
  have hstrict : (zoneCards raw .stock).card < (zoneCards b .stock).card := by
    rw [hs]
    exact Finset.card_lt_card (Finset.erase_ssubset hpos)
  have hbound := cards_card_le (bank raw) (.hand (!(bank raw).turn))
  change potential (bank raw) < potential b
  unfold potential
  rw [bank_stock]
  omega

theorem nextStock_location {b : Board} {d : Deck} {c : Card}
    (h : nextStock b d = some c) : b.location c = .stock := by
  simpa using (List.find?_some h)

theorem requestRank_eq (b : Board) (r : Rank) :
    requestRank b r = if canAsk b r then some r else
      (List.finRange 13).find? fun a => decide (canAsk b a) := by
  have h (a : Rank) : hasRank (zoneCards b (.hand b.turn)) a ↔ canAsk b a := by
    simp [hasRank, canAsk, zoneCards]
  have hd : (fun a => decide (hasRank (zoneCards b (.hand b.turn)) a)) =
      fun a => decide (canAsk b a) := by
    funext a
    by_cases ha : canAsk b a
    · simp [ha, (h a).mpr ha]
    · simp [ha, mt (h a).mp ha]
  unfold requestRank requestFromHand
  by_cases hh : canAsk b r
  · rw [if_pos hh, if_pos ((h r).mpr hh)]
  · rw [if_neg hh, if_neg (mt (h r).mp hh), hd]

theorem step_decreases {b b' : Board} {d : Deck} {r : Rank} (h : step b d r = some b') :
    potential b' < potential b := by
  cases hr : requestRank b r with
  | none =>
    cases hs : nextStock b d with
    | none => simp [step, hr, hs] at h
    | some c =>
      simp [step, hr, hs] at h
      subst b'
      exact takeStock_decreases b c true (nextStock_location hs)
  | some a =>
    by_cases ha : hasAnswer b a
    · simp [step, hr, ha] at h
      subst b'
      exact transfer_decreases b a ha
    · cases hs : nextStock b d with
      | none => simp [step, hr, ha, hs] at h
      | some c =>
        simp [step, hr, ha, hs] at h
        subst b'
        exact takeStock_decreases b c (c.1 == a) (nextStock_location hs)

theorem bank_normalized (b : Board) : normalized (bank b) := by
  intro p r hr
  have hb : completeRank b p r := by
    intro s
    exact (Finset.mem_filter.mp (bank_hand b p
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (r, s), hr s⟩))).2
  have hbad := hr (0 : Fin 4)
  simp [bank, hb, hb 0] at hbad

theorem bank_bookClosed (b : Board) (hb : bookClosed b) : bookClosed (bank b) := by
  intro r s p h t
  unfold bank at h ⊢
  cases hs : b.location (r, s) with
  | stock => simp [hs] at h
  | hand q =>
    by_cases hq : completeRank b q r
    · simp [hs, hq] at h
      subst p
      simp [hq, hq t]
    · simp [hs, hq] at h
  | book q =>
    simp [hs] at h
    subst p
    simp [hb r s q hs t]

theorem transfer_bookClosed (b : Board) (r : Rank) (h : bookClosed b) :
    bookClosed (transfer b r) := by
  apply bank_bookClosed
  intro a s p hs t
  simp only at hs ⊢
  split at hs
  · contradiction
  · rw [if_neg]
    · exact h a s p hs t
    · rw [h a s p hs t]
      simp

theorem takeStock_bookClosed (b : Board) (c : Card) (keep : Bool)
    (h : bookClosed b) (hc : b.location c = .stock) :
    bookClosed (takeStock b c keep) := by
  apply bank_bookClosed
  intro a s p hs t
  simp only at hs ⊢
  split at hs
  · contradiction
  · rw [if_neg]
    · exact h a s p hs t
    · intro e
      have hh := h a s p hs t
      rw [e, hc] at hh
      contradiction

theorem initial_bookClosed (d : Deck) (p : Bool) : bookClosed (initial d p) := by
  apply bank_bookClosed
  intro r s q h
  simp only at h
  split at h <;> try contradiction
  split at h <;> contradiction

theorem answers_without_stock (b : Board) (r : Rank) (hb : bookClosed b)
    (hn : normalized b) (hs : ∀ c, b.location c ≠ .stock) (hr : canAsk b r) :
    hasAnswer b r := by
  obtain ⟨⟨a, suit⟩, ha, h⟩ := hr
  change a = r at ha
  subst a
  by_contra ho
  apply hn b.turn r
  intro t
  cases ht : b.location (r, t) with
  | stock => exact (hs (r, t) ht).elim
  | book p =>
    have hbook := hb r t p ht suit
    rw [h] at hbook
    contradiction
  | hand p =>
    by_cases hp : p = b.turn
    · simp [hp]
    · have hp' : p = !b.turn := by revert hp; cases p <;> cases b.turn <;> simp
      exact (ho ⟨(r, t), rfl, hp' ▸ ht⟩).elim

theorem requestRank_some {b : Board} {r a : Rank} (h : requestRank b r = some a) : canAsk b a := by
  rw [requestRank_eq] at h
  split at h
  · rename_i hh
    simpa [← Option.some.inj h] using hh
  · simpa using List.find?_some h

theorem requestRank_none {b : Board} {r : Rank} (h : requestRank b r = none) :
    ∀ a, ¬ canAsk b a := by
  rw [requestRank_eq] at h
  split at h
  · contradiction
  · intro a
    simpa using (List.find?_eq_none.mp h a (by simp))

theorem nextStock_none {b : Board} {d : Deck} (h : nextStock b d = none) :
    ∀ c, b.location c ≠ .stock := by
  intro c
  have hc : c ∈ List.ofFn d := List.mem_ofFn.mpr ⟨d.symm c, d.apply_symm_apply c⟩
  simpa using List.find?_eq_none.mp h c hc

theorem step_valid {b b' : Board} {d : Deck} {r : Rank}
    (hb : bookClosed b) (h : step b d r = some b') : bookClosed b' ∧ normalized b' := by
  cases hr : requestRank b r with
  | none =>
    cases hs : nextStock b d with
    | none => simp [step, hr, hs] at h
    | some c =>
      simp [step, hr, hs] at h
      subst b'
      exact ⟨takeStock_bookClosed b c true hb (nextStock_location hs), bank_normalized _⟩
  | some a =>
    by_cases ha : hasAnswer b a
    · simp [step, hr, ha] at h
      subst b'
      exact ⟨transfer_bookClosed b a hb, bank_normalized _⟩
    · cases hs : nextStock b d with
      | none => simp [step, hr, ha, hs] at h
      | some c =>
        simp [step, hr, ha, hs] at h
        subst b'
        exact ⟨takeStock_bookClosed b c (c.1 == a) hb (nextStock_location hs), bank_normalized _⟩

theorem step_none_books {b : Board} {d : Deck} {r : Rank}
    (hb : bookClosed b) (hn : normalized b) (h : step b d r = none) :
    ∀ c, ∃ p, b.location c = .book p := by
  have hs : nextStock b d = none := by
    cases hr : requestRank b r with
    | none => simpa [step, hr] using h
    | some a =>
      by_cases ha : hasAnswer b a
      · simp [step, hr, ha] at h
      · simpa [step, hr, ha] using h
  have har : requestRank b r = none := by
    cases hr : requestRank b r with
    | none => rfl
    | some a =>
      have ha := answers_without_stock b a hb hn (nextStock_none hs) (requestRank_some hr)
      simp [step, hr, ha] at h
  rintro ⟨a, u⟩
  cases hu : b.location (a, u) with
  | stock => exact (nextStock_none hs _ hu).elim
  | book p => exact ⟨p, rfl⟩
  | hand p =>
    exfalso
    have hp : p ≠ b.turn := by
      intro hh
      exact requestRank_none har a ⟨(a, u), rfl, hh ▸ hu⟩
    have hc : p = !b.turn := by revert hp; cases p <;> cases b.turn <;> simp
    apply hn p a
    intro t
    cases ht : b.location (a, t) with
    | stock => exact (nextStock_none hs _ ht).elim
    | book q =>
      have hh := hb a t q ht u
      rw [hu] at hh
      contradiction
    | hand q =>
      have hq : q ≠ b.turn := by
        intro hh
        exact requestRank_none har a ⟨(a, t), rfl, hh ▸ ht⟩
      have hh : q = !b.turn := by revert hq; cases q <;> cases b.turn <;> simp
      simp [hh, hc]

theorem potential_bound (b : Board) : potential b < 2809 := by
  have hstock := cards_card_le b .stock
  have hwaiting := cards_card_le b (.hand (!b.turn))
  unfold potential
  omega

theorem follow_decreases {d : Deck} {policy : Bool → Policy} {i : ℕ} {s t : Session}
    (h : follow d policy i s = some t) : potential t.board < potential s.board := by
  unfold follow at h
  cases hs : step s.board d (policy s.board.turn (s.history s.board.turn)) with
  | none => simp [hs] at h
  | some b =>
    have ht : b = t.board := by
      have hh := congrArg (Option.map Session.board) h
      simpa [hs] using hh
    rw [← ht]
    exact step_decreases hs

theorem follow_none_iff (d : Deck) (p : Bool → Policy) (i j : ℕ) (s : Session) :
    follow d p i s = none ↔ follow d p j s = none := by
  simp [follow]

theorem play_valid (d : Deck) (p : Bool → Policy) (n i : ℕ) (s : Session)
    (h : bookClosed s.board ∧ normalized s.board) :
    bookClosed (play d p n i s).board ∧ normalized (play d p n i s).board := by
  induction n generalizing i s with
  | zero => exact h
  | succ n ih =>
    cases hs : follow d p i s with
    | none => simpa [play, hs] using h
    | some t =>
      have hstep : step s.board d (p s.board.turn (s.history s.board.turn)) = some t.board := by
        have hh := congrArg (Option.map Session.board) hs
        simpa [follow, Option.map_map, Function.comp_def] using hh
      simpa [play, hs] using ih (i + 1) t (step_valid h.1 hstep)

theorem play_stops (d : Deck) (p : Bool → Policy) (n i : ℕ) (s : Session)
    (h : potential s.board < n) (j : ℕ) : follow d p j (play d p n i s) = none := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    cases hs : follow d p i s with
    | none => simpa [play, hs] using (follow_none_iff d p i j s).mp hs
    | some t =>
      simpa [play, hs] using ih (i + 1) t (by have := follow_decreases hs; omega)

theorem finish_all_books (d : Deck) (p : Bool → Policy) (starter : Bool) :
    let b := (play d p 2809 1 (newSession d starter)).board
    ∀ c, ∃ q, b.location c = .book q := by
  let s := newSession d starter
  have hv : bookClosed s.board ∧ normalized s.board :=
    ⟨initial_bookClosed d starter, bank_normalized _⟩
  have ht := play_valid d p 2809 1 s hv
  have hs := play_stops d p 2809 1 s (potential_bound s.board) 2810
  have hh := Option.map_eq_none_iff.mp hs
  exact step_none_books ht.1 ht.2 hh

theorem payoff_bounds (d : Deck) (starter : Bool) (p q : Policy) :
    payoff d starter p q ∈ Set.Icc (-1 : ℤ) 1 := by
  unfold payoff
  dsimp only
  split
  · norm_num
  · split <;> norm_num

theorem payoffMatrix_bounds (starter : Bool) (p q : Policy) :
    payoffMatrix starter p q ∈ Set.Icc (-1 : ℚ) 1 := by
  have e : Deck := Fintype.equivOfCardEq (by decide)
  let _ : Nonempty Deck := ⟨e⟩
  have hc : 0 < (Fintype.card Deck : ℚ) := by exact_mod_cast Fintype.card_pos
  change -1 ≤ (∑ d : Deck, (payoff d starter p q : ℚ)) / (Fintype.card Deck : ℚ) ∧
    (∑ d : Deck, (payoff d starter p q : ℚ)) / (Fintype.card Deck : ℚ) ≤ 1
  refine ⟨(le_div_iff₀ hc).mpr ?_, (div_le_iff₀ hc).mpr ?_⟩
  · calc
      (-1 : ℚ) * (Fintype.card Deck : ℚ) = ∑ _ : Deck, (-1 : ℚ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun d _ => by exact_mod_cast (payoff_bounds d starter p q).1
  · calc
      _ ≤ ∑ _ : Deck, (1 : ℚ) := Finset.sum_le_sum fun d _ => by exact_mod_cast (payoff_bounds d starter p q).2
      _ = 1 * (Fintype.card Deck : ℚ) := by simp

theorem score_sum_of_booked (b : Board) (hb : bookClosed b)
    (hall : ∀ c, ∃ p, b.location c = .book p) : score b false + score b true = 13 := by
  let ranks (p : Bool) : Finset Rank :=
    Finset.univ.filter fun r => b.location (r, 0) = .book p
  have hcards (p : Bool) : zoneCards b (.book p) = (ranks p).product (Finset.univ : Finset (Fin 4)) := by
    ext ⟨r, s⟩
    simp only [zoneCards, Finset.product_eq_sprod, Finset.mem_product, ranks,
      Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => hb r s p h 0, fun h => hb r 0 p h s⟩
  have hscore (p : Bool) : score b p = (ranks p).card := by
    simp [score, hcards]
  have hdisj : Disjoint (ranks false) (ranks true) := by
    rw [Finset.disjoint_left]
    intro r h₀ h₁
    simp only [ranks, Finset.mem_filter, Finset.mem_univ, true_and] at h₀ h₁
    rw [h₀] at h₁
    contradiction
  have hunion : ranks false ∪ ranks true = Finset.univ := by
    ext r
    obtain ⟨p, hp⟩ := hall (r, 0)
    cases p <;> simp [ranks, hp]
  have htotal := Finset.card_union_of_disjoint hdisj
  rw [hunion, ← hscore, ← hscore] at htotal
  exact htotal.symm

namespace Certificate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem tight_separates (A : Matrix κ ι ℝ) (rhs : κ → ℝ) {x : ι → ℝ}
    (hx : x ∈ (feasible A rhs).extremePoints ℝ)
    {d : ι → ℝ} (hd : ∀ i, A i ⬝ᵥ x = rhs i → A i ⬝ᵥ d = 0) : d = 0 := by
  classical
  obtain ⟨hxf, hxe⟩ := mem_extremePoints_iff_left.mp hx
  let loose := {i : κ // A i ⬝ᵥ x < rhs i}
  let N : Set ℝ := ⋂ i : loose, {t | A i.val ⬝ᵥ (x + t • d) < rhs i.val}
  have cn (i : loose) : Continuous fun t : ℝ => A i.val ⬝ᵥ (x + t • d) := by
    unfold dotProduct
    fun_prop
  have hn : IsOpen N := by
    exact isOpen_iInter_of_finite fun i => isOpen_lt (cn i) continuous_const
  have h0 : 0 ∈ N := by
    simpa [N] using (fun i : loose => i.property)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hn 0 h0
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hbound (s : ℝ) (hs : |s| < ε) : x + s • d ∈ feasible A rhs := by
    have hsN : s ∈ N := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    intro i
    by_cases hi : A i ⬝ᵥ x = rhs i
    · rw [dotProduct_add, dotProduct_smul, hd i hi, smul_zero, add_zero, hi]
    · exact (mem_iInter.mp hsN ⟨i, lt_of_le_of_ne (hxf i) hi⟩).le
  have hpos : x + t • d ∈ feasible A rhs :=
    hbound t (by rw [abs_of_pos ht]; dsimp [t]; linarith)
  have hneg : x + (-t) • d ∈ feasible A rhs :=
    hbound (-t) (by rw [abs_neg, abs_of_pos ht]; dsimp [t]; linarith)
  have hin : x ∈ openSegment ℝ (x + t • d) (x + (-t) • d) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  have he := hxe _ hpos _ hneg hin
  ext i
  have hei := congrFun he i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hei ⊢
  by_contra hnz
  rcases lt_or_gt_of_ne hnz with hneg | hpos
  · nlinarith [mul_neg_of_pos_of_neg ht hneg]
  · nlinarith [mul_pos ht hpos]

theorem optimize_at_extreme {C : Set (ι → ℝ)} (hC : IsCompact C) (hne : C.Nonempty)
    (score : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ x ∈ C.extremePoints ℝ, ∀ y ∈ C, score y ≤ score x := by
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn hne score.continuous.continuousOn
  let T := C ∩ {x | score x = score z}
  have hT : IsCompact T := hC.inter_right (isClosed_eq score.continuous continuous_const)
  obtain ⟨x, hx⟩ := hT.extremePoints_nonempty ⟨z, hz, rfl⟩
  obtain ⟨⟨hxC, hxs⟩, hxe⟩ := mem_extremePoints_iff_left.mp hx
  change score x = score z at hxs
  refine ⟨x, mem_extremePoints_iff_left.mpr ⟨hxC, ?_⟩, ?_⟩
  · intro u hu v hv hm
    obtain ⟨a, b, ha, hb, hab, he⟩ := hm
    have hs := congrArg score he
    simp only [map_add, map_smul, smul_eq_mul] at hs
    rw [hxs] at hs
    have hmu := hmax hu
    have hmv := hmax hv
    have hscore : a * score z + b * score z = score z := by rw [← add_mul, hab, one_mul]
    have hu' : score u = score z := by
      by_contra hnu
      have hn := mul_pos ha (sub_pos.mpr (lt_of_le_of_ne hmu hnu))
      have hp := mul_nonneg hb.le (sub_nonneg.mpr hmv)
      nlinarith only [hs, hscore, hn, hp]
    have hv' : score v = score z := by
      rw [hu'] at hs
      have hmul : b * (score v - score z) = 0 := by nlinarith only [hs, hscore]
      rcases mul_eq_zero.mp hmul with (hzero | hzero)
      · exact (hb.ne' hzero).elim
      · linarith
    exact hxe u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ ⟨a, b, ha, hb, hab, he⟩
  · intro y hy
    rw [hxs]
    exact hmax hy

variable [DecidableEq ι] [DecidableEq κ]

theorem cast_mulVec {α ν : Type*} [Fintype ν] (M : Matrix α ν ℚ) (v : ν → ℚ) :
    realVec (M *ᵥ v) = M.map (Rat.castHom ℝ) *ᵥ realVec v := by
  ext i
  simp [Matrix.mulVec, dotProduct, realVec]

theorem extreme_is_candidate (A : Matrix κ ι ℚ) (rhs : κ → ℚ) {x : ι → ℝ}
    (hx : x ∈ (feasible (A.map (Rat.castHom ℝ)) (realVec rhs)).extremePoints ℝ) :
    ∃ J : Finset κ, (gram A J).det ≠ 0 ∧ realVec (candidate A rhs J) = x := by
  classical
  let Ar := A.map (Rat.castHom ℝ)
  let J := Finset.univ.filter fun i => Ar i ⬝ᵥ x = realVec rhs i
  let Mq := chosenRows A J
  let M := Mq.map (Rat.castHom ℝ)
  have hactive {i : κ} : i ∈ J ↔ Ar i ⬝ᵥ x = realVec rhs i := by simp [J]
  have hrow (i : κ) : M i = if i ∈ J then Ar i else 0 := by
    funext j
    by_cases hi : i ∈ J <;> simp [M, Mq, chosenRows, Ar, hi]
  have hinj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro d hd
    rw [Submodule.mem_bot]
    apply tight_separates Ar (realVec rhs) hx
    intro i hi
    have hd' := congrFun (LinearMap.mem_ker.mp hd) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, hrow, hactive.mpr hi] using hd'
  let G := Mᵀ * M
  have hG : Function.Injective (Matrix.mulVec G) := by
    change Function.Injective G.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [Matrix.ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr hinj
  have hGq : (gram A J).map (Rat.castHom ℝ) = G := by
    ext i j
    simp [gram, G, M, Mq, Matrix.mul_apply]
  have hqdet : (gram A J).det ≠ 0 := by
    intro hz
    have hdet := (Matrix.isUnit_iff_isUnit_det G).mp (Matrix.mulVec_injective_iff_isUnit.mp hG)
    apply (isUnit_iff_ne_zero.mp hdet)
    rw [← hGq]
    change ((Rat.castHom ℝ).mapMatrix (gram A J)).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  have hMx : M *ᵥ x = realVec (chosenRhs rhs J) := by
    ext i
    by_cases hi : i ∈ J
    · simpa [Matrix.mulVec, hrow, hi, realVec, chosenRhs] using hactive.mp hi
    · simp [Matrix.mulVec, hrow, hi, realVec, chosenRhs]
  have hGx : G *ᵥ x = realVec (Mqᵀ *ᵥ chosenRhs rhs J) := by
    rw [← Matrix.mulVec_mulVec, hMx, cast_mulVec]
    rfl
  have hrat : gram A J *ᵥ candidate A rhs J = Mqᵀ *ᵥ chosenRhs rhs J := by
    rw [candidate, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
      inv_mul_cancel₀ hqdet, one_smul]
  have hGcan : G *ᵥ realVec (candidate A rhs J) = realVec (Mqᵀ *ᵥ chosenRhs rhs J) := by
    rw [← hGq, ← cast_mulVec, hrat]
  exact ⟨J, hqdet, hG (hGcan.trans hGx.symm)⟩

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem rational_feasible_iff (A : Matrix κ ι ℚ) (rhs : κ → ℚ) (x : ι → ℚ) :
    (∀ i, A i ⬝ᵥ x ≤ rhs i) ↔ realVec x ∈ feasible (A.map (Rat.castHom ℝ)) (realVec rhs) := by
  have hh (i : κ) : ((A i ⬝ᵥ x : ℚ) : ℝ) = (A.map (Rat.castHom ℝ)) i ⬝ᵥ realVec x := by
    simpa only [realVec, Matrix.mulVec] using congrFun (cast_mulVec A x) i
  simp only [feasible, mem_ofPred_eq, ← hh, realVec, Rat.cast_le]

theorem bestKeys_optimize (A : Matrix κ ι ℚ) (rhs : κ → ℚ) (obj : ι)
    (hC : IsCompact (feasible (A.map (Rat.castHom ℝ)) (realVec rhs)))
    (hne : (feasible (A.map (Rat.castHom ℝ)) (realVec rhs)).Nonempty) :
    ∃ J ∈ bestKeys A rhs obj, ∀ y ∈ feasible (A.map (Rat.castHom ℝ)) (realVec rhs),
      y obj ≤ realVec (candidate A rhs J) obj := by
  obtain ⟨x, hx, hmax⟩ := optimize_at_extreme hC hne (ContinuousLinearMap.proj obj)
  obtain ⟨J, hdet, hJ⟩ := extreme_is_candidate A rhs hx
  have hfeas : J ∈ feasibleKeys A rhs := by
    simp only [feasibleKeys, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hdet, (rational_feasible_iff A rhs _).mpr ?_⟩
    rw [hJ]
    exact extremePoints_subset hx
  refine ⟨J, Finset.mem_filter.mpr ⟨hfeas, ?_⟩, fun y hy => ?_⟩
  · intro K hK
    have hK' := (Finset.mem_filter.mp hK).2.2
    have hKr := (rational_feasible_iff A rhs _).mp hK'
    have h := hmax _ hKr
    change realVec (candidate A rhs K) obj ≤ x obj at h
    rw [← hJ] at h
    simp only [realVec] at h
    exact_mod_cast h
  · rw [hJ]
    exact hmax y hy

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem gameFeasible_iff (A : Matrix m n ℚ) (x : Option m → ℝ) : x ∈ gameFeasible A ↔
    (fun i => x (some i)) ∈ stdSimplex ℝ m ∧
      (∀ j, x none ≤ columnPayoff A (fun i => x (some i)) j) ∧ x none ∈ Icc (-1 : ℝ) 1 := by
  change (∀ k, ((gameRows A).map (Rat.castHom ℝ)) k ⬝ᵥ x ≤ realVec gameRhs k) ↔ _
  have hs (a : m) :
      (∑ i, x (some i) * ((if i = a then -1 else 0 : ℚ) : ℝ)) = -x (some a) := by
    calc
      _ = ∑ i, if i = a then -x (some a) else 0 :=
        Finset.sum_congr rfl fun i _ => by by_cases h : i = a <;> simp [h]
      _ = _ := by simp
  simp only [Sum.forall, Fin.forall_fin_succ, Fin.isValue]
  simp only [Matrix.map_apply, gameRows, realVec, gameRhs, dotProduct, Fintype.sum_option,
    Fin.isValue, Option.some.injEq, ↓reduceIte, Rat.cast_zero,
    Option.isSome_none, Option.isSome_some, Option.isNone_none, Option.isNone_some,
    Fin.zero_eq_one_iff]
  have he (a b : ℝ) : a = b ↔ a ≤ b ∧ b ≤ a := le_antisymm_iff
  simp [stdSimplex, columnPayoff, mul_comm, Finset.sum_neg_distrib, ← sub_eq_add_neg,
    neg_le, hs, and_assoc, and_left_comm, and_comm, he]

omit [Fintype n] [DecidableEq n] in
theorem isCompact_gameFeasible (A : Matrix m n ℚ) : IsCompact (gameFeasible A) := by
  have hclosed : IsClosed (gameFeasible A) := by
    have hset : gameFeasible A = ⋂ k : Constraint m n,
        {x | ((gameRows A).map (Rat.castHom ℝ)) k ⬝ᵥ x ≤ realVec gameRhs k} := by
      ext x
      simp [gameFeasible, feasible]
    rw [hset]
    apply isClosed_iInter
    intro k
    apply isClosed_le _ continuous_const
    unfold dotProduct
    fun_prop
  apply (isCompact_Icc (a := (fun o : Option m => if o.isSome then 0 else -1))
    (b := fun _ => 1)).of_isClosed_subset hclosed
  intro x hx
  obtain ⟨hweights, _, hlo, hhi⟩ := (gameFeasible_iff A x).mp hx
  have hb := stdSimplex_subset_Icc ℝ hweights
  show x ∈ Icc (fun o : Option m => if o.isSome then 0 else -1) (fun _ => 1)
  exact ⟨fun o => by cases o with | none => exact hlo | some i => exact hb.1 i,
    fun o => by cases o with | none => exact hhi | some i => exact hb.2 i⟩

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem columnPayoff_mem_Icc (A : Matrix m n ℚ) (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1)
    {p : m → ℝ} (hp : p ∈ stdSimplex ℝ m) (j : n) :
    columnPayoff A p j ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hpn, hpsum⟩ := hp
  refine ⟨?_, ?_⟩
  · calc
      (-1 : ℝ) = ∑ i, p i * (-1) := by rw [← Finset.sum_mul, hpsum, one_mul]
      _ ≤ columnPayoff A p j := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast (hA i j).1) (hpn i)
  · calc
      columnPayoff A p j ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by exact_mod_cast (hA i j).2) (hpn i)
      _ = 1 := by rw [← Finset.sum_mul, hpsum, one_mul]

omit [Fintype n] [DecidableEq n] in
theorem gameFeasible_nonempty [Nonempty m] (A : Matrix m n ℚ)
    (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1) : (gameFeasible A).Nonempty := by
  let i := Classical.choice (inferInstance : Nonempty m)
  let p : m → ℝ := Pi.single i 1
  have hp : p ∈ stdSimplex ℝ m := single_mem_stdSimplex ℝ i
  refine ⟨atGuarantee p (-1), (gameFeasible_iff A _).mpr ⟨hp, ?_, by norm_num [atGuarantee]⟩⟩
  exact fun j => (columnPayoff_mem_Icc A hA hp j).1

theorem gameBestKeys_nonempty [Nonempty m] (A : Matrix m n ℚ)
    (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1) : (gameBestKeys A).Nonempty := by
  obtain ⟨J, hJ, _⟩ := bestKeys_optimize (gameRows A) gameRhs none
    (isCompact_gameFeasible A) (gameFeasible_nonempty A hA)
  exact ⟨J, hJ⟩

theorem gameBestKeys_correct [Nonempty m] [Nonempty n] (A : Matrix m n ℚ)
    (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1) (J : Finset (Constraint m n))
    (hJ : J ∈ gameBestKeys A) :
    let x := realVec (candidate (gameRows A) gameRhs J)
    let p := fun i => x (some i)
    p ∈ stdSimplex ℝ m ∧ (∀ j, x none ≤ columnPayoff A p j) ∧
      ∀ q ∈ stdSimplex ℝ m, ∃ j, columnPayoff A q j ≤ x none := by
  dsimp only
  obtain ⟨K, hK, hopt⟩ := bestKeys_optimize (gameRows A) gameRhs none
    (isCompact_gameFeasible A) (gameFeasible_nonempty A hA)
  have hfeas := (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2.2
  have hkfeas := (Finset.mem_filter.mp hK).1
  have hval := (Finset.mem_filter.mp hJ).2 K hkfeas
  have hval' : realVec (candidate (gameRows A) gameRhs K) none ≤
      realVec (candidate (gameRows A) gameRhs J) none := by
    simp only [realVec]
    exact_mod_cast hval
  have hx := (gameFeasible_iff A _).mp ((rational_feasible_iff _ _ _).mp hfeas)
  refine ⟨hx.1, hx.2.1, fun p hp => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image (Finset.univ : Finset n)
    (columnPayoff A p) Finset.univ_nonempty
  refine ⟨j, (hopt (atGuarantee p (columnPayoff A p j)) ?_).trans hval'⟩
  exact (gameFeasible_iff A _).mpr ⟨hp, fun i => hj i (Finset.mem_univ i),
    columnPayoff_mem_Icc A hA hp j⟩

theorem certifiedValue_eq (A : Matrix m n ℚ) (J : Finset (Constraint m n))
    (hJ : J ∈ gameBestKeys A) : certifiedValue A = valueAt A J := by
  have h (K : Finset (Constraint m n)) (hK : K ∈ gameBestKeys A) : valueAt A K = valueAt A J :=
    le_antisymm ((Finset.mem_filter.mp hJ).2 K (Finset.mem_filter.mp hK).1)
      ((Finset.mem_filter.mp hK).2 J (Finset.mem_filter.mp hJ).1)
  have hc : ((gameBestKeys A).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨J, hJ⟩)
  rw [certifiedValue, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  field_simp

omit [DecidableEq m] [DecidableEq n] in
theorem expectedPayoff_swap (A : Matrix m n ℚ) (p : m → ℝ) (q : n → ℝ) :
    expectedPayoff A p q = ∑ i, p i * (∑ j, q j * (A i j : ℝ)) := by
  unfold expectedPayoff columnPayoff
  simp only [Finset.mul_sum, mul_left_comm]
  exact Finset.sum_comm

omit [DecidableEq m] [DecidableEq n] in
theorem expectedPayoff_neg_transpose (A : Matrix m n ℚ) (p : m → ℝ) (q : n → ℝ) :
    expectedPayoff (-Aᵀ) q p = -expectedPayoff A p q := by
  rw [expectedPayoff_swap A]
  simp [expectedPayoff, columnPayoff, Finset.sum_neg_distrib]

omit [DecidableEq m] [DecidableEq n] in
theorem expectedPayoff_lower (A : Matrix m n ℚ) (p : m → ℝ) (q : n → ℝ)
    (hq : q ∈ stdSimplex ℝ n) (v : ℝ) (h : ∀ j, v ≤ columnPayoff A p j) :
    v ≤ expectedPayoff A p q :=
  calc
    v = ∑ j, q j * v := by rw [← Finset.sum_mul, hq.2, one_mul]
    _ ≤ expectedPayoff A p q := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h j) (hq.1 j)

omit [DecidableEq m] [DecidableEq n] in
theorem real_game_saddle [Nonempty m] [Nonempty n] (A : Matrix m n ℚ) :
    ∃ q ∈ stdSimplex ℝ n, ∃ p ∈ stdSimplex ℝ m,
      IsSaddlePointOn (stdSimplex ℝ n) (stdSimplex ℝ m) (fun q p => expectedPayoff A p q) q p := by
  classical
  let left (q : n → ℝ) : (m → ℝ) →L[ℝ] ℝ :=
    ∑ i : m, (∑ j, q j * (A i j : ℝ)) • ContinuousLinearMap.proj i
  let right (p : m → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
    ∑ j : n, columnPayoff A p j • ContinuousLinearMap.proj j
  have hleft (q : n → ℝ) : (left q : (m → ℝ) → ℝ) = fun p => expectedPayoff A p q := by
    funext p
    rw [expectedPayoff_swap]
    simp [left, mul_comm]
  have hright (p : m → ℝ) : (right p : (n → ℝ) → ℝ) = expectedPayoff A p := by
    funext q
    simp [right, expectedPayoff, mul_comm]
  have hsₘ : (stdSimplex ℝ m).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.choice inferInstance)⟩
  have hsₙ : (stdSimplex ℝ n).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.choice inferInstance)⟩
  refine Sion.exists_isSaddlePointOn hsₙ (convex_stdSimplex ℝ n) (isCompact_stdSimplex ℝ n)
    (fun p _ => ?_) (fun p _ => ?_) (convex_stdSimplex ℝ m) hsₘ (isCompact_stdSimplex ℝ m)
    (fun q _ => ?_) (fun q _ => ?_)
  · change LowerSemicontinuousOn (expectedPayoff A p) _
    rw [← hright]
    exact (right p).continuous.lowerSemicontinuous.lowerSemicontinuousOn _
  · change QuasiconvexOn ℝ _ (expectedPayoff A p)
    rw [← hright]
    exact ((right p).toLinearMap.convexOn (convex_stdSimplex ℝ n)).quasiconvexOn
  · rw [← hleft]
    exact (left q).continuous.upperSemicontinuous.upperSemicontinuousOn _
  · rw [← hleft]
    exact ((left q).toLinearMap.concaveOn (convex_stdSimplex ℝ m)).quasiconcaveOn

omit [DecidableEq m] in
theorem expectedPayoff_single (A : Matrix m n ℚ) (p : m → ℝ) (j : n) :
    expectedPayoff A p (Pi.single j 1) = columnPayoff A p j := by
  simp [expectedPayoff, Pi.single_apply, ite_mul, Finset.sum_ite_eq']

theorem exact_game_certificate [Nonempty m] [Nonempty n] (A : Matrix m n ℚ)
    (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1) :
    (gameBestKeys A).Nonempty ∧ (gameBestKeys (-Aᵀ)).Nonempty ∧
    ∀ J ∈ gameBestKeys A, ∀ K ∈ gameBestKeys (-Aᵀ),
      let p := realVec (policyAt A J)
      let q := realVec (policyAt (-Aᵀ) K)
      let v := valueAt A J
      p ∈ stdSimplex ℝ m ∧ q ∈ stdSimplex ℝ n ∧ valueAt (-Aᵀ) K = -v ∧
      (∀ p' ∈ stdSimplex ℝ m, expectedPayoff A p' q ≤ v) ∧
      (∀ q' ∈ stdSimplex ℝ n, v ≤ expectedPayoff A p q') := by
  have hAt (i : n) (j : m) : (-Aᵀ) i j ∈ Icc (-1 : ℚ) 1 := by
    have h := hA j i
    change -1 ≤ -A j i ∧ -A j i ≤ 1
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  refine ⟨gameBestKeys_nonempty A hA, gameBestKeys_nonempty (-Aᵀ) hAt, ?_⟩
  intro J hJ K hK
  obtain ⟨hp, hpmin, hpopt⟩ := gameBestKeys_correct A hA J hJ
  obtain ⟨hq, hqmin, hqopt⟩ := gameBestKeys_correct (-Aᵀ) hAt K hK
  let p := realVec (policyAt A J)
  let q := realVec (policyAt (-Aᵀ) K)
  let lo : ℝ := valueAt A J
  let hi : ℝ := -(valueAt (-Aᵀ) K : ℝ)
  have hlow (q' : n → ℝ) (hq' : q' ∈ stdSimplex ℝ n) :
      lo ≤ expectedPayoff A p q' := expectedPayoff_lower A _ q' hq' _ hpmin
  have hhigh (p' : m → ℝ) (hp' : p' ∈ stdSimplex ℝ m) :
      expectedPayoff A p' q ≤ hi := by
    have ht := expectedPayoff_lower (-Aᵀ) _ p' hp' _ hqmin
    rw [expectedPayoff_neg_transpose] at ht
    have ht' : (valueAt (-Aᵀ) K : ℝ) ≤ -expectedPayoff A p' q := ht
    exact le_neg.mp ht'
  obtain ⟨q₀, hq₀, p₀, hp₀, hs⟩ := real_game_saddle A
  obtain ⟨j, hj⟩ := hpopt p₀ hp₀
  obtain ⟨i, hi₀⟩ := hqopt q₀ hq₀
  have hslo : expectedPayoff A p₀ q₀ ≤ lo := by
    have hh : expectedPayoff A p₀ q₀ ≤ expectedPayoff A p₀ (Pi.single j 1) :=
      hs (Pi.single j 1) (single_mem_stdSimplex ℝ j) p₀ hp₀
    rw [expectedPayoff_single] at hh
    exact hh.trans hj
  have hshi : hi ≤ expectedPayoff A p₀ q₀ := by
    have hh : expectedPayoff A (Pi.single i 1) q₀ ≤ expectedPayoff A p₀ q₀ :=
      hs q₀ hq₀ (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    have ht := neg_le_neg hh
    simp only [← expectedPayoff_neg_transpose, expectedPayoff_single] at ht
    rw [expectedPayoff_neg_transpose] at ht
    exact neg_le.mpr (ht.trans hi₀)
  have heq : lo = hi := le_antisymm ((hlow q hq).trans (hhigh p hp)) (hshi.trans hslo)
  have heq' : valueAt (-Aᵀ) K = -valueAt A J := by
    have hh := congrArg Neg.neg heq.symm
    change -(-(valueAt (-Aᵀ) K : ℝ)) = -(valueAt A J : ℝ) at hh
    simp only [neg_neg] at hh
    exact_mod_cast hh
  dsimp only
  exact ⟨hp, hq, heq', fun p' hp' => (hhigh p' hp').trans_eq heq.symm, hlow⟩

theorem exact_game_value [Nonempty m] [Nonempty n] (A : Matrix m n ℚ)
    (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1) :
    (gameBestKeys A).Nonempty ∧ (gameBestKeys (-Aᵀ)).Nonempty ∧
    ∀ J ∈ gameBestKeys A, ∀ K ∈ gameBestKeys (-Aᵀ),
      let p := realVec (policyAt A J)
      let q := realVec (policyAt (-Aᵀ) K)
      let v : ℝ := certifiedValue A
      p ∈ stdSimplex ℝ m ∧ q ∈ stdSimplex ℝ n ∧
      (∀ p' ∈ stdSimplex ℝ m, expectedPayoff A p' q ≤ v) ∧
      (∀ q' ∈ stdSimplex ℝ n, v ≤ expectedPayoff A p q') := by
  have h := exact_game_certificate A hA
  refine ⟨h.1, h.2.1, ?_⟩
  intro J hJ K hK
  obtain ⟨hp, hq, _, hupper, hlower⟩ := h.2.2 J hJ K hK
  refine ⟨hp, hq, ?_, ?_⟩
  · intro p' hp'
    rw [certifiedValue_eq A J hJ]
    exact hupper p' hp'
  · intro q' hq'
    rw [certifiedValue_eq A J hJ]
    exact hlower q' hq'

end Certificate

end OMA.S_mse_2280024

open OMA.S_mse_2280024

theorem OMA.solution : type_of% @OMA.S_mse_2280024.main := by
  constructor
  · intro d policy starter
    have hall := finish_all_books d policy starter
    have hvalid := play_valid d policy 2809 1 (newSession d starter)
      ⟨initial_bookClosed d starter, bank_normalized _⟩
    exact ⟨hall, score_sum_of_booked _ hvalid.1 hall⟩
  · intro starter
    exact Certificate.exact_game_value (payoffMatrix starter) (payoffMatrix_bounds starter)
