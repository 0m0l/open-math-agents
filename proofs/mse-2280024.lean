import OMAStatements.S_mse_2280024

open Set
open scoped BigOperators Matrix

namespace OMA.S_mse_2280024

lemma bank_stock (b : Board) : zoneCards (bank b) .stock = zoneCards b .stock := by
  ext c; simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : b.location c with
  | hand _ => simp only [bank, h]; split <;> simp
  | _ => simp [bank, h]

lemma bank_hand (b : Board) (p : Bool) : zoneCards (bank b) (.hand p) ⊆ zoneCards b (.hand p) := by
  intro c hc; simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  cases h : b.location c <;> simp [bank, h] at hc ⊢
  split at hc <;> simp_all

lemma bank_norm (b : Board) : normalized (bank b) := fun p r hr => by
  have hb : completeRank b p r := fun s =>
    (Finset.mem_filter.mp (bank_hand b p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr s⟩))).2
  have := hr 0; simp [bank, hb, hb 0] at this

lemma bank_closed {b : Board} (hb : bookClosed b) : bookClosed (bank b) := fun r s p h t => by
  simp only [bank] at h ⊢
  cases hs : b.location (r, s) <;> simp [hs] at h
  · split at h
    · rename_i hq; cases h; simp [hq, hq t]
    · contradiction
  · subst h; simp [hb r s _ hs t]

lemma transfer_prop (b : Board) (r : Rank) (hb : bookClosed b) (h : hasAnswer b r) :
    potential (transfer b r) < potential b ∧ bookClosed (transfer b r) := by
  let raw : Board :=
    { b with location := fun c => if c.1 = r ∧ b.location c = .hand (!b.turn)
        then .hand b.turn else b.location c }
  have hs : zoneCards raw .stock = zoneCards b .stock := by
    ext c; simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and, raw]; split <;> simp_all
  have hsub : zoneCards raw (.hand (!b.turn)) ⊆ zoneCards b (.hand (!b.turn)) := fun c hc => by
    simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and, raw] at hc ⊢
    split at hc <;> simp_all
  obtain ⟨c, hcr, hch⟩ := h
  have hlt : (zoneCards raw (.hand (!b.turn))).card < (zoneCards b (.hand (!b.turn))).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨c, by simp [zoneCards, hch], by simp [zoneCards, raw, hcr, hch]⟩)
  refine ⟨?_, bank_closed fun a s p h' t => ?_⟩
  · change potential (bank raw) < potential b
    unfold potential; rw [bank_stock, hs]
    exact Nat.add_lt_add_left ((Finset.card_le_card (bank_hand raw _)).trans_lt hlt) _
  · simp only at h' ⊢; split at h'
    · contradiction
    · rw [if_neg (by rw [hb a s p h' t]; simp)]; exact hb a s p h' t

lemma takeStock_prop (b : Board) (c : Card) (k : Bool) (hb : bookClosed b)
    (hc : b.location c = .stock) :
    potential (takeStock b c k) < potential b ∧ bookClosed (takeStock b c k) := by
  let raw : Board := { location := fun a => if a = c then .hand b.turn else b.location a
                       turn := if k then b.turn else !b.turn }
  have hs : zoneCards raw .stock = (zoneCards b .stock).erase c := by
    ext a; simp only [zoneCards, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, raw]
    split <;> simp_all
  have hstrict : (zoneCards raw .stock).card < (zoneCards b .stock).card :=
    hs ▸ Finset.card_lt_card (Finset.erase_ssubset (by simp [zoneCards, hc]))
  have hbound : (zoneCards (bank raw) (.hand (!(bank raw).turn))).card ≤ 52 :=
    (Finset.card_le_univ _).trans_eq (by decide)
  refine ⟨?_, bank_closed fun a s p h' t => ?_⟩
  · change potential (bank raw) < potential b; unfold potential; rw [bank_stock]; omega
  · simp only at h' ⊢; split at h'
    · contradiction
    · rw [if_neg fun e => by have := hb a s p h' t; rw [e, hc] at this; contradiction]
      exact hb a s p h' t

lemma step_prop {b b' : Board} {d : Deck} {r : Rank} (hb : bookClosed b)
    (h : step b d r = some b') : potential b' < potential b ∧ bookClosed b' ∧ normalized b' := by
  unfold step at h
  cases hr : requestRank b r with
  | none =>
    cases hs : nextStock b d with
    | none => simp [hr, hs] at h
    | some c =>
      simp [hr, hs] at h; subst b'
      have ⟨h1, h2⟩ := takeStock_prop b c true hb (by simpa using List.find?_some hs)
      exact ⟨h1, h2, bank_norm _⟩
  | some a =>
    by_cases ha : hasAnswer b a
    · simp [hr, ha] at h; subst b'
      have ⟨h1, h2⟩ := transfer_prop b a hb ha; exact ⟨h1, h2, bank_norm _⟩
    · cases hs : nextStock b d with
      | none => simp [hr, ha, hs] at h
      | some c =>
        simp [hr, ha, hs] at h; subst b'
        have ⟨h1, h2⟩ := takeStock_prop b c (c.1 == a) hb (by simpa using List.find?_some hs)
        exact ⟨h1, h2, bank_norm _⟩

lemma no_hand {b : Board} (hb : bookClosed b) (hn : normalized b)
    (hs : ∀ c, b.location c ≠ .stock) {p : Bool} {r : Rank}
    (ho : ∀ c : Card, c.1 = r → b.location c ≠ .hand (!p)) (s : Fin 4) :
    b.location (r, s) ≠ .hand p := fun h => hn p r fun t => by
  cases ht : b.location (r, t) with
  | stock => exact (hs _ ht).elim
  | book q => exact absurd (h ▸ hb r t q ht s) (by simp)
  | hand q =>
    by_cases hq : q = p
    · simp [hq]
    · exact (ho (r, t) rfl (by cases p <;> cases q <;> simp_all)).elim

lemma step_none_books {b : Board} {d : Deck} {r : Rank}
    (hb : bookClosed b) (hn : normalized b) (h : step b d r = none) :
    ∀ c, ∃ p, b.location c = .book p := by
  have hns : ∀ c, b.location c ≠ .stock := by
    have hs : nextStock b d = none := by
      cases hr : requestRank b r with
      | none => simpa [step, hr] using h
      | some a => by_cases ha : hasAnswer b a <;> simp [step, hr, ha] at h; exact h
    intro c; simpa using List.find?_eq_none.mp hs c (List.mem_ofFn.mpr ⟨d.symm c, d.apply_symm_apply c⟩)
  have hask (a : Rank) : hasRank (zoneCards b (.hand b.turn)) a ↔ canAsk b a := by
    simp [hasRank, zoneCards, canAsk]
  have hreq : ∀ a, ¬ canAsk b a := by
    cases hr : requestRank b r with
    | none =>
      unfold requestRank requestFromHand at hr; split at hr
      · contradiction
      · intro a; simpa [hask] using List.find?_eq_none.mp hr a (by simp)
    | some a =>
      have ha : ¬ hasAnswer b a := fun ha => by simp [step, hr, ha] at h
      have hca : canAsk b a := by
        unfold requestRank requestFromHand at hr; split at hr
        · exact (hask a).mp (by simpa [← Option.some.inj hr])
        · exact (hask a).mp (by simpa using List.find?_some hr)
      obtain ⟨⟨r', s⟩, hr', hs⟩ := hca; cases hr'
      exact (no_hand hb hn hns (fun c hc h' => ha ⟨c, hc, h'⟩) s hs).elim
  rintro ⟨a, u⟩
  cases hu : b.location (a, u) with
  | stock => exact (hns _ hu).elim
  | book p => exact ⟨p, rfl⟩
  | hand p =>
    exfalso
    by_cases hp : p = b.turn
    · exact hreq a ⟨(a, u), rfl, hp ▸ hu⟩
    · have hp' : p = !b.turn := by revert hp; cases p <;> cases b.turn <;> simp
      exact no_hand hb hn hns (p := !b.turn)
        (fun c hc h' => hreq a ⟨c, hc, by simpa using h'⟩) u (hp' ▸ hu)

lemma play_spec (d : Deck) (p : Bool → Policy) (n i : ℕ) (s : Session)
    (hv : bookClosed s.board ∧ normalized s.board) (hp : potential s.board < n) :
    bookClosed (play d p n i s).board ∧ normalized (play d p n i s).board ∧
      step (play d p n i s).board d
        (p (play d p n i s).board.turn ((play d p n i s).history (play d p n i s).board.turn)) = none := by
  induction n generalizing i s with
  | zero => omega
  | succ n ih =>
    unfold play
    cases hs : follow d p i s with
    | none => exact ⟨hv.1, hv.2, Option.map_eq_none_iff.mp hs⟩
    | some t =>
      have hstep : step s.board d (p s.board.turn (s.history s.board.turn)) = some t.board := by
        simpa [follow, Option.map_map, Function.comp_def] using congrArg (Option.map Session.board) hs
      have ⟨hdec, hbc, hnm⟩ := step_prop hv.1 hstep
      exact ih (i + 1) t ⟨hbc, hnm⟩ (by omega)

lemma score_sum_of_booked (b : Board) (hb : bookClosed b)
    (hall : ∀ c, ∃ p, b.location c = .book p) : score b false + score b true = 13 := by
  let ranks (p : Bool) : Finset Rank := Finset.univ.filter fun r => b.location (r, 0) = .book p
  have hscore (p : Bool) : score b p = (ranks p).card := by
    have hcards : zoneCards b (.book p) = (ranks p) ×ˢ (Finset.univ : Finset (Fin 4)) := by
      ext ⟨r, s⟩; simp [zoneCards, ranks]; exact ⟨fun h => hb r s p h 0, fun h => hb r 0 p h s⟩
    simp [score, hcards]
  have hdisj : Disjoint (ranks false) (ranks true) := Finset.disjoint_left.mpr fun r h₀ h₁ => by
    simp [ranks] at h₀ h₁; rw [h₀] at h₁; contradiction
  have hunion : ranks false ∪ ranks true = Finset.univ := by
    ext r; obtain ⟨p, hp⟩ := hall (r, 0); cases p <;> simp [ranks, hp]
  simpa [hunion, hscore] using (Finset.card_union_of_disjoint hdisj).symm

lemma payoffMatrix_bounds (starter : Bool) (p q : Policy) :
    payoffMatrix starter p q ∈ Icc (-1 : ℚ) 1 := by
  have : Nonempty Deck := ⟨Fintype.equivOfCardEq (by decide)⟩
  have hc : 0 < (Fintype.card Deck : ℚ) := by exact_mod_cast Fintype.card_pos
  have hb (d : Deck) : (payoff d starter p q : ℚ) ∈ Icc (-1 : ℚ) 1 := by
    unfold payoff; dsimp; split <;> [norm_num; split <;> norm_num]
  refine ⟨(le_div_iff₀ hc).mpr ?_, (div_le_iff₀ hc).mpr ?_⟩
  · simpa [mul_comm] using Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => (hb d).1
  · simpa using Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => (hb d).2

namespace Certificate

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma tight_separates (A : Matrix κ ι ℝ) (rhs : κ → ℝ) {x : ι → ℝ}
    (hx : x ∈ (feasible A rhs).extremePoints ℝ)
    {d : ι → ℝ} (hd : ∀ i, A i ⬝ᵥ x = rhs i → A i ⬝ᵥ d = 0) : d = 0 := by
  classical
  obtain ⟨hxf, hxe⟩ := mem_extremePoints_iff_left.mp hx
  let N : Set ℝ := ⋂ i : {i : κ // A i ⬝ᵥ x < rhs i}, {t | A i.1 ⬝ᵥ (x + t • d) < rhs i.1}
  have hn : IsOpen N := isOpen_iInter_of_finite fun i =>
    isOpen_lt (by unfold dotProduct; fun_prop) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hn 0 (by simp [N])
  have hmem (s : ℝ) (hs : |s| < ε) : x + s • d ∈ feasible A rhs := fun i => by
    by_cases hi : A i ⬝ᵥ x = rhs i
    · rw [dotProduct_add, dotProduct_smul, hd i hi, smul_zero, add_zero, hi]
    · exact (mem_iInter.mp (hball (by simpa [Metric.mem_ball, Real.dist_eq] using hs))
        ⟨i, lt_of_le_of_ne (hxf i) hi⟩).le
  have he := hxe _ (hmem (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith))
    _ (hmem (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext i; simp; ring⟩
  ext i; have hei := congrFun he i; simp at hei; exact hei.resolve_left hε.ne'

lemma optimize_at_extreme {C : Set (ι → ℝ)} (hC : IsCompact C) (hne : C.Nonempty)
    (score : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ x ∈ C.extremePoints ℝ, ∀ y ∈ C, score y ≤ score x := by
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn hne score.continuous.continuousOn
  obtain ⟨x, hx⟩ := (hC.inter_right (isClosed_eq score.continuous continuous_const)).extremePoints_nonempty ⟨z, hz, rfl⟩
  obtain ⟨⟨hxC, hxs⟩, hxe⟩ := mem_extremePoints_iff_left.mp hx
  have hxs' : score x = score z := hxs
  refine ⟨x, mem_extremePoints_iff_left.mpr ⟨hxC, fun u hu v hv ⟨a, b, ha, hb, hab, he⟩ => ?_⟩,
    fun y hy => hxs'.symm ▸ hmax hy⟩
  have hs : a * score u + b * score v = score z := by simpa [hxs'] using congrArg score he
  have hmu : score u ≤ score z := hmax hu
  have hmv : score v ≤ score z := hmax hv
  have hsz : a * score z + b * score z = score z := by rw [← add_mul, hab, one_mul]
  have hu' : score u = score z := le_antisymm hmu (by
    by_contra h; push Not at h; linarith [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_left hmv hb.le])
  have hv' : score v = score z := le_antisymm hmv (by
    by_contra h; push Not at h; rw [hu'] at hs; linarith [mul_lt_mul_of_pos_left h hb])
  exact hxe u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ ⟨a, b, ha, hb, hab, he⟩

variable [DecidableEq ι] [DecidableEq κ]

lemma cast_mulVec {α ν : Type*} [Fintype ν] (M : Matrix α ν ℚ) (v : ν → ℚ) :
    realVec (M *ᵥ v) = M.map (Rat.castHom ℝ) *ᵥ realVec v := by
  ext i; simp [Matrix.mulVec, dotProduct, realVec]

lemma extreme_is_candidate (A : Matrix κ ι ℚ) (rhs : κ → ℚ) {x : ι → ℝ}
    (hx : x ∈ (feasible (A.map (Rat.castHom ℝ)) (realVec rhs)).extremePoints ℝ) :
    ∃ J : Finset κ, (gram A J).det ≠ 0 ∧ realVec (candidate A rhs J) = x := by
  classical
  let Ar := A.map (Rat.castHom ℝ)
  let J := Finset.univ.filter fun i => Ar i ⬝ᵥ x = realVec rhs i
  let Mq := chosenRows A J; let M := Mq.map (Rat.castHom ℝ); let G := Mᵀ * M
  have hactive {i : κ} : i ∈ J ↔ Ar i ⬝ᵥ x = realVec rhs i := by simp [J]
  have hrow (i : κ) : M i = if i ∈ J then Ar i else 0 := by
    funext j; by_cases hi : i ∈ J <;> simp [M, Mq, chosenRows, Ar, hi]
  have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp <|
    le_antisymm (fun d hd => (Submodule.mem_bot ℝ).mpr <| tight_separates Ar (realVec rhs) hx fun i hi => by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, hrow, hactive.mpr hi] using congrFun (LinearMap.mem_ker.mp hd) i) bot_le
  have hG : Function.Injective G.mulVecLin := LinearMap.ker_eq_bot.mp <| by
    rw [Matrix.ker_mulVecLin_transpose_mul_self]; exact LinearMap.ker_eq_bot.mpr hinj
  have hGq : (gram A J).map (Rat.castHom ℝ) = G := by ext i j; simp [gram, G, M, Mq, Matrix.mul_apply]
  have hqdet : (gram A J).det ≠ 0 := fun hz => by
    have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det G).mp (Matrix.mulVec_injective_iff_isUnit.mp hG))
    apply hdet; rw [← hGq]; change ((Rat.castHom ℝ).mapMatrix (gram A J)).det = 0
    rw [← RingHom.map_det, hz, map_zero]
  have hMx : M *ᵥ x = realVec (chosenRhs rhs J) := by
    ext i; by_cases hi : i ∈ J
    · simpa [Matrix.mulVec, hrow, hi, realVec, chosenRhs] using hactive.mp hi
    · simp [Matrix.mulVec, hrow, hi, realVec, chosenRhs]
  have hrat : gram A J *ᵥ candidate A rhs J = Mqᵀ *ᵥ chosenRhs rhs J := by
    rw [candidate, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hqdet, one_smul]
  refine ⟨J, hqdet, hG ?_⟩
  change G *ᵥ realVec (candidate A rhs J) = G *ᵥ x
  rw [← hGq, ← cast_mulVec, hrat, cast_mulVec, hGq, ← Matrix.mulVec_mulVec, hMx]; rfl

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
lemma rational_feasible_iff (A : Matrix κ ι ℚ) (rhs : κ → ℚ) (x : ι → ℚ) :
    (∀ i, A i ⬝ᵥ x ≤ rhs i) ↔ realVec x ∈ feasible (A.map (Rat.castHom ℝ)) (realVec rhs) := by
  have hh (i : κ) : ((A i ⬝ᵥ x : ℚ) : ℝ) = (A.map (Rat.castHom ℝ)) i ⬝ᵥ realVec x := by
    simpa only [realVec, Matrix.mulVec] using congrFun (cast_mulVec A x) i
  simp only [feasible, mem_ofPred_eq, ← hh, realVec, Rat.cast_le]

lemma bestKeys_optimize (A : Matrix κ ι ℚ) (rhs : κ → ℚ) (obj : ι)
    (hC : IsCompact (feasible (A.map (Rat.castHom ℝ)) (realVec rhs)))
    (hne : (feasible (A.map (Rat.castHom ℝ)) (realVec rhs)).Nonempty) :
    ∃ J ∈ bestKeys A rhs obj, ∀ y ∈ feasible (A.map (Rat.castHom ℝ)) (realVec rhs),
      y obj ≤ realVec (candidate A rhs J) obj := by
  obtain ⟨x, hx, hmax⟩ := optimize_at_extreme hC hne (ContinuousLinearMap.proj obj)
  obtain ⟨J, hdet, hJ⟩ := extreme_is_candidate A rhs hx
  have hfeas : J ∈ feasibleKeys A rhs := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hdet, (rational_feasible_iff A rhs _).mpr (hJ.symm ▸ extremePoints_subset hx)⟩
  refine ⟨J, Finset.mem_filter.mpr ⟨hfeas, fun K hK => ?_⟩, fun y hy => hJ.symm ▸ hmax y hy⟩
  have h := hmax _ ((rational_feasible_iff A rhs _).mp (Finset.mem_filter.mp hK).2.2)
  change realVec (candidate A rhs K) obj ≤ x obj at h
  rw [← hJ] at h; simp only [realVec] at h; exact_mod_cast h

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
lemma gameFeasible_iff (A : Matrix m n ℚ) (x : Option m → ℝ) : x ∈ gameFeasible A ↔
    (fun i => x (some i)) ∈ stdSimplex ℝ m ∧
      (∀ j, x none ≤ columnPayoff A (fun i => x (some i)) j) ∧ x none ∈ Icc (-1 : ℝ) 1 := by
  change (∀ k, ((gameRows A).map (Rat.castHom ℝ)) k ⬝ᵥ x ≤ realVec gameRhs k) ↔ _
  have hs (a : m) : (∑ i, x (some i) * ((if i = a then -1 else 0 : ℚ) : ℝ)) = -x (some a) := by
    simp [apply_ite, Finset.sum_ite_eq']
  simp only [Sum.forall, Fin.forall_fin_succ, Fin.isValue]
  simp only [Matrix.map_apply, gameRows, realVec, gameRhs, dotProduct, Fintype.sum_option,
    Fin.isValue, Option.some.injEq, ↓reduceIte, Rat.cast_zero,
    Option.isSome_none, Option.isSome_some, Option.isNone_none, Option.isNone_some, Fin.zero_eq_one_iff]
  have he (a b : ℝ) : a = b ↔ a ≤ b ∧ b ≤ a := le_antisymm_iff
  simp [stdSimplex, columnPayoff, mul_comm, Finset.sum_neg_distrib, ← sub_eq_add_neg,
    neg_le, hs, and_assoc, and_left_comm, and_comm, he]

omit [Fintype n] [DecidableEq n] in
lemma isCompact_gameFeasible (A : Matrix m n ℚ) : IsCompact (gameFeasible A) := by
  have hclosed : IsClosed (gameFeasible A) := by
    rw [show gameFeasible A = ⋂ k : Constraint m n,
      {x | ((gameRows A).map (Rat.castHom ℝ)) k ⬝ᵥ x ≤ realVec gameRhs k} by ext; simp [gameFeasible, feasible]]
    exact isClosed_iInter fun k => isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  refine (isCompact_Icc (a := fun o : Option m => if o.isSome then 0 else -1) (b := fun _ => 1)).of_isClosed_subset hclosed fun x hx => ?_
  obtain ⟨hw, _, hlo, hhi⟩ := (gameFeasible_iff A x).mp hx
  have hb := stdSimplex_subset_Icc ℝ hw
  exact ⟨fun o => by cases o <;> [exact hlo; exact hb.1 _], fun o => by cases o <;> [exact hhi; exact hb.2 _]⟩

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma columnPayoff_mem_Icc (A : Matrix m n ℚ) (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1)
    {p : m → ℝ} (hp : p ∈ stdSimplex ℝ m) (j : n) : columnPayoff A p j ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · unfold columnPayoff
    simpa [← Finset.sum_mul, hp.2] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (show (-1 : ℝ) ≤ A i j by exact_mod_cast (hA i j).1) (hp.1 i)
  · unfold columnPayoff
    simpa [← Finset.sum_mul, hp.2] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (show (A i j : ℝ) ≤ 1 by exact_mod_cast (hA i j).2) (hp.1 i)

omit [Fintype n] [DecidableEq n] in
lemma gameFeasible_nonempty [Nonempty m] (A : Matrix m n ℚ)
    (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1) : (gameFeasible A).Nonempty := by
  have hp := single_mem_stdSimplex ℝ (Classical.choice (inferInstance : Nonempty m))
  exact ⟨atGuarantee _ (-1), (gameFeasible_iff A _).mpr ⟨hp, fun j => (columnPayoff_mem_Icc A hA hp j).1, by norm_num [atGuarantee]⟩⟩

lemma gameBestKeys_correct [Nonempty m] [Nonempty n] (A : Matrix m n ℚ)
    (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1) (J : Finset (Constraint m n))
    (hJ : J ∈ gameBestKeys A) :
    let x := realVec (candidate (gameRows A) gameRhs J)
    (fun i => x (some i)) ∈ stdSimplex ℝ m ∧ (∀ j, x none ≤ columnPayoff A (fun i => x (some i)) j) ∧
      ∀ q ∈ stdSimplex ℝ m, ∃ j, columnPayoff A q j ≤ x none := by
  dsimp only
  obtain ⟨K, hK, hopt⟩ := bestKeys_optimize (gameRows A) gameRhs none
    (isCompact_gameFeasible A) (gameFeasible_nonempty A hA)
  have hval : realVec (candidate (gameRows A) gameRhs K) none ≤ realVec (candidate (gameRows A) gameRhs J) none := by
    simp only [realVec]; exact_mod_cast (Finset.mem_filter.mp hJ).2 K (Finset.mem_filter.mp hK).1
  have hx := (gameFeasible_iff A _).mp ((rational_feasible_iff _ _ _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hJ).1).2.2)
  refine ⟨hx.1, hx.2.1, fun p hp => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (columnPayoff A p) Finset.univ_nonempty
  exact ⟨j, (hopt (atGuarantee p (columnPayoff A p j))
    ((gameFeasible_iff A _).mpr ⟨hp, fun i => hj i (Finset.mem_univ i), columnPayoff_mem_Icc A hA hp j⟩)).trans hval⟩

omit [DecidableEq m] [DecidableEq n] in
lemma expectedPayoff_neg_transpose (A : Matrix m n ℚ) (p : m → ℝ) (q : n → ℝ) :
    expectedPayoff (-Aᵀ) q p = -expectedPayoff A p q := by
  have h : expectedPayoff A p q = ∑ i, p i * ∑ j, q j * (A i j : ℝ) := by
    unfold expectedPayoff columnPayoff; simp only [Finset.mul_sum, mul_left_comm]; exact Finset.sum_comm
  rw [h]; simp [expectedPayoff, columnPayoff, Finset.sum_neg_distrib]

omit [DecidableEq m] [DecidableEq n] in
lemma expectedPayoff_lower (A : Matrix m n ℚ) (p : m → ℝ) (q : n → ℝ)
    (hq : q ∈ stdSimplex ℝ n) (v : ℝ) (h : ∀ j, v ≤ columnPayoff A p j) :
    v ≤ expectedPayoff A p q := by
  unfold expectedPayoff
  simpa [← Finset.sum_mul, hq.2] using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h j) (hq.1 j)

omit [DecidableEq m] [DecidableEq n] in
lemma real_game_saddle [Nonempty m] [Nonempty n] (A : Matrix m n ℚ) :
    ∃ q ∈ stdSimplex ℝ n, ∃ p ∈ stdSimplex ℝ m,
      IsSaddlePointOn (stdSimplex ℝ n) (stdSimplex ℝ m) (fun q p => expectedPayoff A p q) q p := by
  classical
  let left (q : n → ℝ) : (m → ℝ) →L[ℝ] ℝ := ∑ i, (∑ j, q j * (A i j : ℝ)) • ContinuousLinearMap.proj i
  let right (p : m → ℝ) : (n → ℝ) →L[ℝ] ℝ := ∑ j, columnPayoff A p j • ContinuousLinearMap.proj j
  have hl (q) : (left q : (m → ℝ) → ℝ) = fun p => expectedPayoff A p q := funext fun p => by
    rw [show expectedPayoff A p q = ∑ i, p i * ∑ j, q j * (A i j : ℝ) from by
      unfold expectedPayoff columnPayoff; simp only [Finset.mul_sum, mul_left_comm]; exact Finset.sum_comm]
    simp [left, mul_comm]
  have hr (p) : (right p : (n → ℝ) → ℝ) = expectedPayoff A p := funext fun q => by simp [right, expectedPayoff, mul_comm]
  exact Sion.exists_isSaddlePointOn
    ⟨_, single_mem_stdSimplex ℝ (Classical.choice inferInstance)⟩ (convex_stdSimplex ℝ n) (isCompact_stdSimplex ℝ n)
    (fun p _ => hr p ▸ (right p).continuous.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun p _ => hr p ▸ ((right p).toLinearMap.convexOn (convex_stdSimplex ℝ n)).quasiconvexOn)
    (convex_stdSimplex ℝ m) ⟨_, single_mem_stdSimplex ℝ (Classical.choice inferInstance)⟩ (isCompact_stdSimplex ℝ m)
    (fun q _ => hl q ▸ (left q).continuous.upperSemicontinuous.upperSemicontinuousOn _)
    (fun q _ => hl q ▸ ((left q).toLinearMap.concaveOn (convex_stdSimplex ℝ m)).quasiconcaveOn)

lemma exact_game_value [Nonempty m] [Nonempty n] (A : Matrix m n ℚ)
    (hA : ∀ i j, A i j ∈ Icc (-1 : ℚ) 1) :
    (gameBestKeys A).Nonempty ∧ (gameBestKeys (-Aᵀ)).Nonempty ∧
    ∀ J ∈ gameBestKeys A, ∀ K ∈ gameBestKeys (-Aᵀ),
      let p := realVec (policyAt A J)
      let q := realVec (policyAt (-Aᵀ) K)
      let v : ℝ := certifiedValue A
      p ∈ stdSimplex ℝ m ∧ q ∈ stdSimplex ℝ n ∧
      (∀ p' ∈ stdSimplex ℝ m, expectedPayoff A p' q ≤ v) ∧
      (∀ q' ∈ stdSimplex ℝ n, v ≤ expectedPayoff A p q') := by
  have hAt (i : n) (j : m) : (-Aᵀ) i j ∈ Icc (-1 : ℚ) 1 := by
    have h := hA j i; change -1 ≤ -A j i ∧ -A j i ≤ 1
    exact ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hneA := bestKeys_optimize (gameRows A) gameRhs none (isCompact_gameFeasible A) (gameFeasible_nonempty A hA)
  have hneB := bestKeys_optimize (gameRows (-Aᵀ)) gameRhs none (isCompact_gameFeasible (-Aᵀ)) (gameFeasible_nonempty (-Aᵀ) hAt)
  refine ⟨⟨hneA.choose, hneA.choose_spec.1⟩, ⟨hneB.choose, hneB.choose_spec.1⟩, fun J hJ K hK => ?_⟩
  obtain ⟨hp, hpmin, hpopt⟩ := gameBestKeys_correct A hA J hJ
  obtain ⟨hq, hqmin, hqopt⟩ := gameBestKeys_correct (-Aᵀ) hAt K hK
  have hcv : certifiedValue A = valueAt A J := by
    have h (L : Finset (Constraint m n)) (hL : L ∈ gameBestKeys A) : valueAt A L = valueAt A J :=
      le_antisymm ((Finset.mem_filter.mp hJ).2 L (Finset.mem_filter.mp hL).1)
        ((Finset.mem_filter.mp hL).2 J (Finset.mem_filter.mp hJ).1)
    have hc : ((gameBestKeys A).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨J, hJ⟩)
    rw [certifiedValue, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]; field_simp
  let p := realVec (policyAt A J); let q := realVec (policyAt (-Aᵀ) K)
  let lo : ℝ := valueAt A J; let hi : ℝ := -(valueAt (-Aᵀ) K : ℝ)
  have hlow (q' : n → ℝ) (hq' : q' ∈ stdSimplex ℝ n) : lo ≤ expectedPayoff A p q' :=
    expectedPayoff_lower A _ q' hq' _ hpmin
  have hhigh (p' : m → ℝ) (hp' : p' ∈ stdSimplex ℝ m) : expectedPayoff A p' q ≤ hi := by
    have ht := expectedPayoff_lower (-Aᵀ) _ p' hp' _ hqmin
    rw [expectedPayoff_neg_transpose] at ht; exact le_neg.mp ht
  obtain ⟨q₀, hq₀, p₀, hp₀, hs⟩ := real_game_saddle A
  obtain ⟨j, hj⟩ := hpopt p₀ hp₀; obtain ⟨i, hi₀⟩ := hqopt q₀ hq₀
  have hslo : expectedPayoff A p₀ q₀ ≤ lo := by
    have hh : expectedPayoff A p₀ q₀ ≤ expectedPayoff A p₀ (Pi.single j 1) :=
      hs (Pi.single j 1) (single_mem_stdSimplex ℝ j) p₀ hp₀
    rw [show expectedPayoff A p₀ (Pi.single j 1) = columnPayoff A p₀ j by
      simp [expectedPayoff, Pi.single_apply, ite_mul, Finset.sum_ite_eq']] at hh
    exact hh.trans hj
  have hshi : hi ≤ expectedPayoff A p₀ q₀ := by
    have ht : -expectedPayoff A p₀ q₀ ≤ -expectedPayoff A (Pi.single i 1) q₀ :=
      neg_le_neg (hs q₀ hq₀ (Pi.single i 1) (single_mem_stdSimplex ℝ i))
    simp only [← expectedPayoff_neg_transpose] at ht
    rw [expectedPayoff_neg_transpose, show expectedPayoff (-Aᵀ) q₀ (Pi.single i 1) = columnPayoff (-Aᵀ) q₀ i by
      simp [expectedPayoff, Pi.single_apply, ite_mul, Finset.sum_ite_eq']] at ht
    exact neg_le.mpr (ht.trans hi₀)
  have heq : lo = hi := le_antisymm ((hlow q hq).trans (hhigh p hp)) (hshi.trans hslo)
  dsimp only; rw [hcv]
  exact ⟨hp, hq, fun p' hp' => (hhigh p' hp').trans_eq heq.symm, hlow⟩

end Certificate

end OMA.S_mse_2280024

open OMA.S_mse_2280024 in
theorem OMA.solution : type_of% @OMA.S_mse_2280024.main :=
  ⟨fun d policy starter => by
    have ⟨hbc, hnm, hst⟩ := play_spec d policy 2809 1 (newSession d starter)
      ⟨bank_closed fun _ _ _ h => by simp only at h; split at h <;> [contradiction; (split at h <;> contradiction)],
       bank_norm _⟩
      (by have h1 : (zoneCards (newSession d starter).board .stock).card ≤ 52 := (Finset.card_le_univ _).trans_eq (by decide)
          have h2 : (zoneCards (newSession d starter).board (.hand (!(newSession d starter).board.turn))).card ≤ 52 :=
            (Finset.card_le_univ _).trans_eq (by decide)
          unfold potential; omega)
    have hall := step_none_books hbc hnm hst
    exact ⟨hall, score_sum_of_booked _ hbc hall⟩,
   fun starter => Certificate.exact_game_value (payoffMatrix starter) (payoffMatrix_bounds starter)⟩
