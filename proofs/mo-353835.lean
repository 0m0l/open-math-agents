import OMAStatements.S_mo_353835

open OMA.S_mo_353835

namespace OMA.P_mo_353835

lemma run_zero {states tapes n : ℕ} (machine : Machine states tapes) (word : Fin n → Bool) :
    machine.run word 0 = machine.initial := rfl

lemma run_succ {states tapes n : ℕ} (machine : Machine states tapes) (word : Fin n → Bool) (t : ℕ) :
    machine.run word (t + 1) = machine.step word (machine.run word t) := by
  simp [Machine.run, Function.iterate_succ_apply']

lemma run_eq_of_halt {states tapes n : ℕ} (machine : Machine states tapes) (word : Fin n → Bool)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (hhalt : machine.halt (machine.run word t₁).state = true) :
    machine.run word t₂ = machine.run word t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, run_succ, ih, Machine.step, hhalt]
    simp

lemma inputHead_le {states tapes n : ℕ} (machine : Machine states tapes) (word : Fin n → Bool) :
    ∀ t, (machine.run word t).inputHead ≤ n + 1
  | 0 => by simp [run_zero, Machine.initial]
  | t + 1 => by
    rw [run_succ, Machine.step]
    split_ifs
    · exact inputHead_le machine word t
    · exact Nat.min_le_left _ _

lemma inputHead_step_bound {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (t : ℕ) :
    (machine.run word (t + 1)).inputHead ≤ (machine.run word t).inputHead + 1 ∧
    (machine.run word t).inputHead ≤ (machine.run word (t + 1)).inputHead + 1 := by
  have hle : (machine.run word t).inputHead ≤ n + 1 := inputHead_le machine word t
  rw [run_succ, Machine.step]
  split_ifs
  · omega
  · dsimp only
    cases (machine.transition (machine.run word t).state
      (inputSymbol word (machine.run word t).inputHead)
      (fun tape => (machine.run word t).work tape ((machine.run word t).workHead tape))).inputMove
      <;> simp [Move.apply] <;> omega

lemma work_eq_none_of_ge {states tapes n W : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) {time : ℕ}
    (hW : ∀ t ≤ time, ∀ tape, (machine.run word t).workHead tape < W) :
    ∀ t ≤ time, ∀ tape cell, W ≤ cell → (machine.run word t).work tape cell = none
  | 0, _, _, _, _ => rfl
  | t + 1, ht, tape, cell, hcell => by
    rw [run_succ, Machine.step]
    split_ifs
    · exact work_eq_none_of_ge machine word hW t (by omega) tape cell hcell
    · dsimp only
      have hne : cell ≠ (machine.run word t).workHead tape := by
        have := hW t (by omega) tape
        omega
      simp [hne]
      exact work_eq_none_of_ge machine word hW t (by omega) tape cell hcell

def emitsAt {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (t : ℕ) : Option Bool :=
  let c := machine.run word t
  if machine.halt c.state then none
  else (machine.transition c.state (inputSymbol word c.inputHead)
    (fun tape => c.work tape (c.workHead tape))).emit

lemma reverseOutput_succ {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (t : ℕ) :
    (machine.run word (t + 1)).reverseOutput =
      match emitsAt machine word t with
      | none => (machine.run word t).reverseOutput
      | some b => b :: (machine.run word t).reverseOutput := by
  rw [run_succ, Machine.step, emitsAt]
  split_ifs <;> rfl

lemma reverseOutput_length_mono {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (machine.run word t₁).reverseOutput.length ≤ (machine.run word t₂).reverseOutput.length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, reverseOutput_succ]
    cases emitsAt machine word (t₁ + k) with
    | none => exact ih
    | some b => simp; omega

lemma reverseOutput_reverse_getElem?_of_le {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) {t₁ t₂ i : ℕ} (h : t₁ ≤ t₂)
    (hi : i < (machine.run word t₁).reverseOutput.length) :
    (machine.run word t₂).reverseOutput.reverse[i]? =
      (machine.run word t₁).reverseOutput.reverse[i]? := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    have hi' : i < (machine.run word (t₁ + k)).reverseOutput.length :=
      lt_of_lt_of_le hi (reverseOutput_length_mono machine word (Nat.le_add_right _ _))
    rw [← Nat.add_assoc, reverseOutput_succ]
    cases emitsAt machine word (t₁ + k) with
    | none => exact ih
    | some b =>
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hi')]
      exact ih

lemma reverseOutput_reverse_getElem?_of_emits {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) {t time : ℕ} {b : Bool} (ht : t < time)
    (he : emitsAt machine word t = some b) :
    (machine.run word time).reverseOutput.reverse[(machine.run word t).reverseOutput.length]? =
      some b := by
  have h1 : (machine.run word (t + 1)).reverseOutput = b :: (machine.run word t).reverseOutput := by
    rw [reverseOutput_succ, he]
  have hlt : (machine.run word t).reverseOutput.length <
      (machine.run word (t + 1)).reverseOutput.length := by
    rw [h1]; simp
  rw [reverseOutput_reverse_getElem?_of_le machine word (Nat.succ_le_of_lt ht) hlt, h1,
    List.reverse_cons, List.getElem?_append_right (by simp)]
  simp

lemma exists_emit_time {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) :
    ∀ time k, k < (machine.run word time).reverseOutput.length →
      ∃ t < time, (machine.run word t).reverseOutput.length = k ∧
        (emitsAt machine word t).isSome = true
  | 0, k, hk => by simp [run_zero, Machine.initial] at hk
  | time + 1, k, hk => by
    rw [reverseOutput_succ] at hk
    cases he : emitsAt machine word time with
    | none =>
      rw [he] at hk
      obtain ⟨t, ht, hlen, his⟩ := exists_emit_time machine word time k hk
      exact ⟨t, Nat.lt_succ_of_lt ht, hlen, his⟩
    | some b =>
      rw [he] at hk
      simp only [List.length_cons] at hk
      by_cases hlt : k < (machine.run word time).reverseOutput.length
      · obtain ⟨t, ht, hlen, his⟩ := exists_emit_time machine word time k hlt
        exact ⟨t, Nat.lt_succ_of_lt ht, hlen, his⟩
      · have hkeq : k = (machine.run word time).reverseOutput.length := by omega
        exact ⟨time, Nat.lt_succ_self _, hkeq.symm, by simp [he]⟩

lemma emit_time_inj {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) {t₁ t₂ : ℕ}
    (he₁ : (emitsAt machine word t₁).isSome = true)
    (he₂ : (emitsAt machine word t₂).isSome = true)
    (hlen : (machine.run word t₁).reverseOutput.length =
      (machine.run word t₂).reverseOutput.length) :
    t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp he₁
    have h1 : (machine.run word t₁).reverseOutput.length + 1 =
        (machine.run word (t₁ + 1)).reverseOutput.length := by
      rw [reverseOutput_succ, hb]; simp
    have h2 : (machine.run word (t₁ + 1)).reverseOutput.length ≤
        (machine.run word t₂).reverseOutput.length :=
      reverseOutput_length_mono machine word (Nat.succ_le_of_lt hlt)
    omega
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp he₂
    have h1 : (machine.run word t₂).reverseOutput.length + 1 =
        (machine.run word (t₂ + 1)).reverseOutput.length := by
      rw [reverseOutput_succ, hb]; simp
    have h2 : (machine.run word (t₂ + 1)).reverseOutput.length ≤
        (machine.run word t₁).reverseOutput.length :=
      reverseOutput_length_mono machine word (Nat.succ_le_of_lt hgt)
    omega

def ConfigEq {states tapes : ℕ} (c₁ c₂ : Configuration states tapes) : Prop :=
  c₁.state = c₂.state ∧ c₁.inputHead = c₂.inputHead ∧
  c₁.workHead = c₂.workHead ∧ c₁.work = c₂.work ∧
  c₁.reverseOutput.length = c₂.reverseOutput.length

lemma configEq_step {states tapes n : ℕ} (machine : Machine states tapes)
    {x y : Fin n → Bool} {c₁ c₂ : Configuration states tapes}
    (heq : ConfigEq c₁ c₂)
    (hsym : inputSymbol x c₁.inputHead = inputSymbol y c₂.inputHead) :
    ConfigEq (machine.step x c₁) (machine.step y c₂) := by
  rcases heq with ⟨hst, hih, hwh, hw, hlen⟩
  rw [hih] at hsym
  unfold ConfigEq Machine.step
  rw [hst]
  split_ifs
  · exact ⟨hst, hih, hwh, hw, hlen⟩
  · simp only [hih, hwh, hw, hsym, true_and]
    cases (machine.transition c₂.state (inputSymbol y c₂.inputHead)
      (fun tape => c₂.work tape (c₂.workHead tape))).emit <;> simp [hlen]

lemma emitsAt_eq_of_configEq {states tapes n : ℕ} (machine : Machine states tapes)
    {x y : Fin n → Bool} {t₁ t₂ : ℕ}
    (heq : ConfigEq (machine.run x t₁) (machine.run y t₂))
    (hsym : inputSymbol x (machine.run x t₁).inputHead =
      inputSymbol y (machine.run y t₂).inputHead) :
    emitsAt machine x t₁ = emitsAt machine y t₂ := by
  rcases heq with ⟨hst, _, hwh, hw, _⟩
  simp only [emitsAt, hst, hwh, hw, hsym]

def isExit {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (R : ℕ → Prop) [DecidablePred R] (t : ℕ) : Bool :=
  decide (R (machine.run word t).inputHead ∧ ¬ R (machine.run word (t + 1)).inputHead)

def exitTimes {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (R : ℕ → Prop) [DecidablePred R] (time : ℕ) : List ℕ :=
  (List.range time).filter (isExit machine word R)

lemma not_in_region_of_no_exit {p : ℕ → ℕ} {R : ℕ → Prop} {start t_x : ℕ}
    (hstart : start ≤ t_x)
    (hend : ¬ R (p t_x))
    (hno : ∀ u, start ≤ u → u < t_x → ¬ (R (p u) ∧ ¬ R (p (u + 1)))) :
    ∀ u, start ≤ u → u ≤ t_x → ¬ R (p u) := by
  intro u hsu hut
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hut
  induction k generalizing u with
  | zero =>
    have : u = t_x := by omega
    rwa [this]
  | succ k ih =>
    have h1 : ¬ R (p (u + 1)) := ih (u + 1) (by omega) (by omega) (by omega)
    intro hru
    exact hno u hsu (by omega) ⟨hru, h1⟩

lemma exitTimes_prefix {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (R : ℕ → Prop) [DecidablePred R] {t time : ℕ} (ht : t ≤ time) :
    ∃ rest, exitTimes machine word R time = exitTimes machine word R t ++ rest := by
  refine ⟨((List.range (time - t)).map (· + t)).filter (isExit machine word R), ?_⟩
  simp only [exitTimes]
  have hrange : List.range time = List.range t ++ (List.range (time - t)).map (· + t) := by
    conv_lhs => rw [← Nat.add_sub_of_le ht]
    rw [List.range_add]
    congr 1
    exact List.map_congr_left (fun a _ => Nat.add_comm t a)
  rw [hrange, List.filter_append]

lemma exitTimes_pairwise_lt {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (R : ℕ → Prop) [DecidablePred R] (time : ℕ) :
    (exitTimes machine word R time).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

abbrev Snapshot (states tapes n W m : ℕ) :=
  Fin states × Fin (n + 2) × (Fin tapes → Fin W) × (Fin tapes → Fin W → Option Bool) × Fin (m + 1)

noncomputable def mkSnapshot {states tapes n W m : ℕ} (c : Configuration states tapes)
    (hi : c.inputHead < n + 2) (hwh : ∀ tape, c.workHead tape < W)
    (hl : c.reverseOutput.length < m + 1) : Snapshot states tapes n W m :=
  (c.state, ⟨c.inputHead, hi⟩, fun tape => ⟨c.workHead tape, hwh tape⟩,
    fun tape cell => c.work tape cell.val, ⟨c.reverseOutput.length, hl⟩)

lemma configEq_of_mkSnapshot_eq {states tapes n W m : ℕ}
    {c₁ c₂ : Configuration states tapes}
    {hi₁ : c₁.inputHead < n + 2} {hi₂ : c₂.inputHead < n + 2}
    {hwh₁ : ∀ tape, c₁.workHead tape < W} {hwh₂ : ∀ tape, c₂.workHead tape < W}
    {hl₁ : c₁.reverseOutput.length < m + 1} {hl₂ : c₂.reverseOutput.length < m + 1}
    (hw₁ : ∀ tape cell, W ≤ cell → c₁.work tape cell = none)
    (hw₂ : ∀ tape cell, W ≤ cell → c₂.work tape cell = none)
    (heq : mkSnapshot c₁ hi₁ hwh₁ hl₁ = mkSnapshot c₂ hi₂ hwh₂ hl₂) :
    ConfigEq c₁ c₂ := by
  simp only [mkSnapshot, Prod.mk.injEq] at heq
  rcases heq with ⟨hst, hih, hwh, hw, hlen⟩
  refine ⟨hst, ?_, ?_, ?_, ?_⟩
  · exact congrArg Fin.val hih
  · funext tape
    exact congrArg Fin.val (congrFun hwh tape)
  · funext tape cell
    by_cases hlt : cell < W
    · exact congrFun (congrFun hw tape) ⟨cell, hlt⟩
    · rw [hw₁ tape cell (by omega), hw₂ tape cell (by omega)]
  · exact congrArg Fin.val hlen

noncomputable def exitSnapshots {states tapes n W m : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (R : ℕ → Prop) [DecidablePred R] (time : ℕ)
    (hW : ∀ t ≤ time, ∀ tape, (machine.run word t).workHead tape < W)
    (hm : (machine.run word time).reverseOutput.length = m) :
    List (Snapshot states tapes n W m) :=
  (exitTimes machine word R time).attach.map fun ⟨t, ht⟩ =>
    have htlt : t < time := by
      simp only [exitTimes, List.mem_filter, List.mem_range] at ht
      exact ht.1
    mkSnapshot (machine.run word (t + 1))
      (Nat.lt_succ_of_le (inputHead_le machine word (t + 1)))
      (hW (t + 1) (Nat.succ_le_of_lt htlt))
      (Nat.lt_succ_of_le (hm ▸ reverseOutput_length_mono machine word (Nat.succ_le_of_lt htlt)))

lemma exitSnapshots_length {states tapes n W m : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (R : ℕ → Prop) [DecidablePred R] (time : ℕ)
    (hW : ∀ t ≤ time, ∀ tape, (machine.run word t).workHead tape < W)
    (hm : (machine.run word time).reverseOutput.length = m) :
    (exitSnapshots machine word R time hW hm).length = (exitTimes machine word R time).length := by
  simp [exitSnapshots]

lemma sim_outside {states tapes n : ℕ} (machine : Machine states tapes)
    {x y : Fin n → Bool} {R : ℕ → Prop}
    (hagree : ∀ pos, ¬ R pos → inputSymbol x pos = inputSymbol y pos)
    {sx sy : ℕ} (hinit : ConfigEq (machine.run x sx) (machine.run y sy))
    (k : ℕ) (hout : ∀ Δ ≤ k, ¬ R (machine.run x (sx + Δ)).inputHead) :
    ConfigEq (machine.run x (sx + k)) (machine.run y (sy + k)) := by
  induction k with
  | zero => simpa using hinit
  | succ k ih =>
    have hprev := ih (fun Δ hΔ => hout Δ (by omega))
    rw [← Nat.add_assoc, ← Nat.add_assoc, run_succ, run_succ]
    refine configEq_step machine hprev ?_
    have hih : (machine.run x (sx + k)).inputHead = (machine.run y (sy + k)).inputHead :=
      hprev.2.1
    rw [← hih]
    exact hagree _ (hout k (Nat.le_succ k))

lemma outside_emit_agrees {states tapes n W m : ℕ} (machine : Machine states tapes)
    {x y : Fin n → Bool} {R : ℕ → Prop} [DecidablePred R]
    {tx ty : ℕ}
    (hW_x : ∀ t ≤ tx, ∀ tape, (machine.run x t).workHead tape < W)
    (hW_y : ∀ t ≤ ty, ∀ tape, (machine.run y t).workHead tape < W)
    (hm_x : (machine.run x tx).reverseOutput.length = m)
    (hm_y : (machine.run y ty).reverseOutput.length = m)
    (hhalt_y : machine.halt (machine.run y ty).state = true)
    (hagree : ∀ pos, ¬ R pos → inputSymbol x pos = inputSymbol y pos)
    (hsnaps : exitSnapshots machine x R tx hW_x hm_x = exitSnapshots machine y R ty hW_y hm_y)
    {t : ℕ} (ht : t < tx)
    (hout : ¬ R (machine.run x t).inputHead)
    {b : Bool} (he : emitsAt machine x t = some b) :
    (machine.run y ty).reverseOutput.reverse[(machine.run x t).reverseOutput.length]? = some b := by
  have hnot_halt_x : machine.halt (machine.run x t).state = false := by
    by_contra hh
    have htrue : machine.halt (machine.run x t).state = true := by
      cases h : machine.halt (machine.run x t).state <;> simp_all
    simp [emitsAt, htrue] at he
  set ex := exitTimes machine x R t
  have hpref := exitTimes_prefix machine x R (le_of_lt ht)
  obtain ⟨rest, hrest⟩ := hpref
  have hconfig : ∃ sy, ConfigEq (machine.run x t) (machine.run y sy) := by
    cases hlen : ex.length with
    | zero =>
      have hex_nil : ex = [] := List.eq_nil_of_length_eq_zero hlen
      have hno : ∀ u, 0 ≤ u → u < t →
          ¬ (R (machine.run x u).inputHead ∧ ¬ R (machine.run x (u + 1)).inputHead) := by
        intro u _ hut hru
        have hmem : u ∈ ex := by
          simp only [ex, exitTimes, List.mem_filter, List.mem_range, isExit, decide_eq_true_eq]
          exact ⟨hut, hru⟩
        rw [hex_nil] at hmem
        cases hmem
      have hall : ∀ u, 0 ≤ u → u ≤ t → ¬ R (machine.run x u).inputHead :=
        not_in_region_of_no_exit (Nat.zero_le t) hout hno
      have hinit : ConfigEq (machine.run x 0) (machine.run y 0) :=
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hsim := sim_outside machine hagree hinit t (fun Δ hΔ => by
        simpa using hall Δ (Nat.zero_le _) hΔ)
      exact ⟨t, by simpa using hsim⟩
    | succ e =>
      have he_lt_ex : e < ex.length := by omega
      have he_lt_ex' : e < (exitTimes machine x R t).length := he_lt_ex
      have he_lt_x : e < (exitTimes machine x R tx).length := by
        rw [hrest, List.length_append]; omega
      have hlen_eq : (exitTimes machine x R tx).length = (exitTimes machine y R ty).length := by
        have := congrArg List.length hsnaps
        simpa [exitSnapshots_length] using this
      have he_lt_y : e < (exitTimes machine y R ty).length := hlen_eq ▸ he_lt_x
      set t₀ := ex[e]'he_lt_ex
      set s₀ := (exitTimes machine y R ty)[e]'he_lt_y
      have ht₀_eq : (exitTimes machine x R tx)[e]'he_lt_x = t₀ := by
        have h1 : (exitTimes machine x R tx)[e]'he_lt_x =
            (exitTimes machine x R t ++ rest)[e]'(by rw [← hrest]; exact he_lt_x) := by
          congr 1
        rw [h1, List.getElem_append_left he_lt_ex']
      have ht₀_lt : t₀ < t := by
        have hmem : t₀ ∈ ex := List.getElem_mem he_lt_ex
        simp only [ex, exitTimes, List.mem_filter, List.mem_range] at hmem
        exact hmem.1
      have hs₀_lt : s₀ < ty := by
        have hmem : s₀ ∈ exitTimes machine y R ty := List.getElem_mem he_lt_y
        simp only [exitTimes, List.mem_filter, List.mem_range] at hmem
        exact hmem.1
      have hsnap_eq : (exitSnapshots machine x R tx hW_x hm_x)[e]'(by
            rw [exitSnapshots_length]; exact he_lt_x) =
          (exitSnapshots machine y R ty hW_y hm_y)[e]'(by
            rw [exitSnapshots_length]; exact he_lt_y) := by
        congr 1
      have hmk_eq :
          mkSnapshot (machine.run x (t₀ + 1))
            (Nat.lt_succ_of_le (inputHead_le machine x (t₀ + 1)))
            (hW_x (t₀ + 1) (by omega))
            (Nat.lt_succ_of_le (le_trans (reverseOutput_length_mono machine x (by omega)) (le_of_eq hm_x))) =
          mkSnapshot (machine.run y (s₀ + 1))
            (Nat.lt_succ_of_le (inputHead_le machine y (s₀ + 1)))
            (hW_y (s₀ + 1) (by omega))
            (Nat.lt_succ_of_le (le_trans (reverseOutput_length_mono machine y (by omega)) (le_of_eq hm_y))) := by
        simpa [exitSnapshots, ht₀_eq, s₀] using hsnap_eq
      have hinit : ConfigEq (machine.run x (t₀ + 1)) (machine.run y (s₀ + 1)) :=
        configEq_of_mkSnapshot_eq
          (work_eq_none_of_ge machine x hW_x (t₀ + 1) (by omega))
          (work_eq_none_of_ge machine y hW_y (s₀ + 1) (by omega))
          hmk_eq
      have hno : ∀ u, t₀ + 1 ≤ u → u < t →
          ¬ (R (machine.run x u).inputHead ∧ ¬ R (machine.run x (u + 1)).inputHead) := by
        intro u hlu hut hru
        have hmem : u ∈ ex := by
          simp only [ex, exitTimes, List.mem_filter, List.mem_range, isExit, decide_eq_true_eq]
          exact ⟨hut, hru⟩
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        have hpw := exitTimes_pairwise_lt machine x R t
        by_cases hcmp : idx < e
        · have : ex[idx]'hidx < ex[e]'he_lt_ex :=
            List.pairwise_iff_getElem.mp hpw idx e hidx he_lt_ex hcmp
          omega
        · have : idx = e := by omega
          subst this
          omega
      have hall : ∀ u, t₀ + 1 ≤ u → u ≤ t → ¬ R (machine.run x u).inputHead :=
        not_in_region_of_no_exit (by omega) hout hno
      have hsim := sim_outside machine hagree hinit (t - (t₀ + 1)) (fun Δ hΔ =>
        hall (t₀ + 1 + Δ) (by omega) (by omega))
      have hadd : t₀ + 1 + (t - (t₀ + 1)) = t := by omega
      rw [hadd] at hsim
      exact ⟨s₀ + 1 + (t - (t₀ + 1)), hsim⟩
  obtain ⟨sy, hsy⟩ := hconfig
  have hsy_lt : sy < ty := by
    by_contra hge
    have hle : ty ≤ sy := by omega
    have hrun_eq := run_eq_of_halt machine y hle hhalt_y
    have hh : machine.halt (machine.run y sy).state = true := by rw [hrun_eq]; exact hhalt_y
    rw [← hsy.1] at hh
    rw [hnot_halt_x] at hh
    cases hh
  have hsym : inputSymbol x (machine.run x t).inputHead =
      inputSymbol y (machine.run y sy).inputHead := by
    rw [← hsy.2.1]
    exact hagree _ hout
  have he_y : emitsAt machine y sy = some b := by
    rw [← emitsAt_eq_of_configEq machine hsy hsym, he]
  rw [hsy.2.2.2.2]
  exact reverseOutput_reverse_getElem?_of_emits machine y hsy_lt he_y

def crossesCut {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (c t : ℕ) : Prop :=
  ((machine.run word t).inputHead = c ∧ (machine.run word (t + 1)).inputHead = c + 1) ∨
  ((machine.run word t).inputHead = c + 1 ∧ (machine.run word (t + 1)).inputHead = c)

instance {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) (c t : ℕ) : Decidable (crossesCut machine word c t) := by
  unfold crossesCut
  infer_instance

lemma crossesCut_unique {states tapes n : ℕ} (machine : Machine states tapes)
    (word : Fin n → Bool) {c₁ c₂ t : ℕ}
    (h₁ : crossesCut machine word c₁ t) (h₂ : crossesCut machine word c₂ t) :
    c₁ = c₂ := by
  rcases h₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> omega

lemma exists_good_shift {states tapes n d L : ℕ} (hL : 0 < L)
    (machine : Machine states tapes) (word : Fin n → Bool) (time : ℕ) :
    ∃ s : Fin L,
      ((Finset.univ : Finset (Fin time)).filter (fun t =>
        ∃ k : Fin (d + 2), crossesCut machine word (s.val + k.val * L) t.val)).card ≤ time / L := by
  have hsum :
      ∑ s : Fin L,
        ((Finset.univ : Finset (Fin time)).filter (fun t =>
          ∃ k : Fin (d + 2), crossesCut machine word (s.val + k.val * L) t.val)).card ≤ time := by
    have hdisj :
        ((Finset.univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint (fun s =>
          (Finset.univ : Finset (Fin time)).filter (fun t =>
            ∃ k : Fin (d + 2), crossesCut machine word (s.val + k.val * L) t.val)) := by
      intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      obtain ⟨k₁, hk₁⟩ := ht₁
      obtain ⟨k₂, hk₂⟩ := ht₂
      have hceq := crossesCut_unique machine word hk₁ hk₂
      have hmod : (s₁.val + k₁.val * L) % L = (s₂.val + k₂.val * L) % L := congrArg (· % L) hceq
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s₁.isLt,
        Nat.mod_eq_of_lt s₂.isLt] at hmod
      exact hne (Fin.ext hmod)
    rw [← Finset.card_biUnion hdisj]
    calc ((Finset.univ : Finset (Fin L)).biUnion _).card
        ≤ (Finset.univ : Finset (Fin time)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = time := by simp
  by_contra h
  push_neg at h
  have hge : ∀ s : Fin L, time / L + 1 ≤
      ((Finset.univ : Finset (Fin time)).filter (fun t =>
        ∃ k : Fin (d + 2), crossesCut machine word (s.val + k.val * L) t.val)).card :=
    fun s => Nat.succ_le_of_lt (h s)
  have hsum_ge : L * (time / L + 1) ≤
      ∑ s : Fin L,
        ((Finset.univ : Finset (Fin time)).filter (fun t =>
          ∃ k : Fin (d + 2), crossesCut machine word (s.val + k.val * L) t.val)).card := by
    calc L * (time / L + 1)
        = ∑ _s : Fin L, (time / L + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun s _ => hge s)
  have hlt : time < L * (time / L + 1) := by
    have := Nat.div_add_mod time L
    have := Nat.mod_lt time hL
    nlinarith
  omega

def region (L : ℕ) (s : Fin L) (j : Fin (d + 1)) (pos : ℕ) : Prop :=
  s.val + j.val * L < pos ∧ pos ≤ s.val + (j.val + 1) * L

instance {d L : ℕ} (s : Fin L) (j : Fin (d + 1)) : DecidablePred (region L s j) := by
  intro pos
  unfold region
  infer_instance

lemma exit_implies_crossesCut {states tapes n d L : ℕ}
    (machine : Machine states tapes) (word : Fin n → Bool)
    (s : Fin L) (j : Fin (d + 1)) {t : ℕ}
    (hex : isExit machine word (region L s j) t = true) :
    ∃ k : Fin (d + 2), crossesCut machine word (s.val + k.val * L) t := by
  unfold isExit at hex
  rw [decide_eq_true_eq] at hex
  unfold region at hex
  rcases hex with ⟨⟨h1, h2⟩, hnot⟩
  have hstep := inputHead_step_bound machine word t
  by_cases hle : (machine.run word (t + 1)).inputHead ≤ s.val + j.val * L
  · refine ⟨⟨j.val, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · have hgt : s.val + (j.val + 1) * L < (machine.run word (t + 1)).inputHead := by omega
    refine ⟨⟨j.val + 1, by omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩

lemma exists_good_block {states tapes n d L m : ℕ}
    (machine : Machine states tapes) (word : Fin n → Bool) (s : Fin L) (time : ℕ)
    (hm : (machine.run word time).reverseOutput.length = m) :
    ∃ j : Fin (d + 1),
      (d + 1) * ((Finset.univ : Finset (Fin time)).filter (fun t =>
        (emitsAt machine word t.val).isSome = true ∧
        region L s j (machine.run word t.val).inputHead)).card ≤ m := by
  have hsum :
      ∑ j : Fin (d + 1),
        ((Finset.univ : Finset (Fin time)).filter (fun t =>
          (emitsAt machine word t.val).isSome = true ∧
          region L s j (machine.run word t.val).inputHead)).card ≤ m := by
    have hdisj :
        ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))).PairwiseDisjoint (fun j =>
          (Finset.univ : Finset (Fin time)).filter (fun t =>
            (emitsAt machine word t.val).isSome = true ∧
            region L s j (machine.run word t.val).inputHead)) := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_filter] at ht₁ ht₂
      rcases ht₁.2 with ⟨_, ha₁, hb₁⟩
      rcases ht₂.2 with ⟨_, ha₂, hb₂⟩
      have hjne : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have : (j₁.val + 1) * L ≤ j₂.val * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
        omega
      · have : (j₂.val + 1) * L ≤ j₁.val * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hgt)
        omega
    rw [← Finset.card_biUnion hdisj]
    have hsub : ((Finset.univ : Finset (Fin (d + 1))).biUnion (fun j =>
        (Finset.univ : Finset (Fin time)).filter (fun t =>
          (emitsAt machine word t.val).isSome = true ∧
          region L s j (machine.run word t.val).inputHead))) ⊆
        (Finset.univ : Finset (Fin time)).filter (fun t =>
          (emitsAt machine word t.val).isSome = true) := by
      intro t ht
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at ht ⊢
      obtain ⟨_, he, _⟩ := ht
      exact he
    refine le_trans (Finset.card_le_card hsub) ?_
    have hinj : Function.Injective (fun t : {t : Fin time //
        (emitsAt machine word t.val).isSome = true} =>
        (⟨(machine.run word t.val.val).reverseOutput.length, by
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp t.property
          have h1 : (machine.run word t.val.val).reverseOutput.length + 1 =
              (machine.run word (t.val.val + 1)).reverseOutput.length := by
            rw [reverseOutput_succ, hb]; simp
          have h2 : (machine.run word (t.val.val + 1)).reverseOutput.length ≤ m := by
            rw [← hm]
            exact reverseOutput_length_mono machine word (Nat.succ_le_of_lt t.val.isLt)
          omega⟩ : Fin m)) := by
      intro a b hab
      have hlen : (machine.run word a.val.val).reverseOutput.length =
          (machine.run word b.val.val).reverseOutput.length := congrArg Fin.val hab
      exact Subtype.ext (Fin.ext (emit_time_inj machine word a.property b.property hlen))
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_subtype] using hcard
  by_contra h
  push_neg at h
  have hsum_gt : (d + 1) * m < (d + 1) *
      ∑ j : Fin (d + 1),
        ((Finset.univ : Finset (Fin time)).filter (fun t =>
          (emitsAt machine word t.val).isSome = true ∧
          region L s j (machine.run word t.val).inputHead)).card := by
    rw [Finset.mul_sum]
    calc (d + 1) * m
        = ∑ _j : Fin (d + 1), m := by simp
      _ < ∑ j : Fin (d + 1), (d + 1) * ((Finset.univ : Finset (Fin time)).filter _).card := by
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => h j)
  have hmul := Nat.mul_le_mul_left (d + 1) hsum
  omega

def restrictOutside {n d L : ℕ} (hLn : (d + 2) * L ≤ n)
    (s : Fin L) (j : Fin (d + 1)) (x : Fin n → Bool) : Fin (n - L) → Bool :=
  fun k =>
    if h : k.val < s.val + j.val * L then
      x ⟨k.val, by
        have h1 : s.val + j.val * L < (d + 2) * L := by
          have : (j.val + 1) * L ≤ (d + 1) * L := Nat.mul_le_mul_right L (by omega)
          nlinarith [s.isLt]
        omega⟩
    else
      x ⟨k.val + L, by
        have : L ≤ n := by nlinarith
        omega⟩

lemma inputSymbol_eq_of_restrictOutside_eq {n d L : ℕ} (hLn : (d + 2) * L ≤ n)
    (s : Fin L) (j : Fin (d + 1)) {x y : Fin n → Bool}
    (hres : restrictOutside hLn s j x = restrictOutside hLn s j y) :
    ∀ pos, ¬ region L s j pos → inputSymbol x pos = inputSymbol y pos := by
  intro pos hnot
  unfold inputSymbol
  split_ifs with h0 hlt
  · rfl
  · congr 1
    simp only [region] at hnot
    have hbound : s.val + (j.val + 1) * L < n := by
      have : (j.val + 1) * L ≤ (d + 1) * L := Nat.mul_le_mul_right L (by omega)
      nlinarith [s.isLt]
    by_cases hleft : pos - 1 < s.val + j.val * L
    · have hk : pos - 1 < n - L := by
        have : s.val + j.val * L + L = s.val + (j.val + 1) * L := by ring
        omega
      have heq := congrFun hres ⟨pos - 1, hk⟩
      simpa [restrictOutside, hleft] using heq
    · have hright : s.val + (j.val + 1) * L ≤ pos - 1 := by omega
      have hL_le : L ≤ s.val + (j.val + 1) * L := by
        calc L = 1 * L := (one_mul L).symm
          _ ≤ (j.val + 1) * L := Nat.mul_le_mul_right L (by omega)
          _ ≤ s.val + (j.val + 1) * L := Nat.le_add_left _ _
      have hge : s.val + j.val * L ≤ pos - 1 - L := by
        have : s.val + j.val * L + L = s.val + (j.val + 1) * L := by ring
        omega
      have hk : pos - 1 - L < n - L := by omega
      have heq := congrFun hres ⟨pos - 1 - L, hk⟩
      have hnotlt : ¬ (pos - 1 - L < s.val + j.val * L) := by omega
      have hadd : pos - 1 - L + L = pos - 1 := by omega
      simpa [restrictOutside, hnotlt, hadd] using heq
  · rfl

def padList {α : Type*} (R : ℕ) (l : List α) : Fin R → Option α :=
  fun i => l[i.val]?

lemma padList_inj {α : Type*} {R : ℕ} {l₁ l₂ : List α}
    (h₁ : l₁.length ≤ R) (h₂ : l₂.length ≤ R)
    (heq : padList R l₁ = padList R l₂) : l₁ = l₂ := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < R
  · exact congrFun heq ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

lemma counting_bound {states tapes d wMult n m F : ℕ}
    (hd : 0 < d) (hm : 0 < m)
    (machine : Machine states tapes)
    (encode : (Fin n → Bool) → (Fin m → Bool))
    (hdist : ∀ x y : Fin n → Bool, x ≠ y → m ≤ d * hammingDist (encode x) (encode y))
    (hrun : ∀ x : Fin n → Bool, ∃ time : ℕ, time ≤ n * F ∧
      machine.halt (machine.run x time).state = true ∧
      (machine.run x time).reverseOutput.reverse = List.ofFn (encode x) ∧
      ∀ t ≤ time, ∀ tape, (machine.run x t).workHead tape < wMult * logSize n)
    (hn : d + 2 ≤ n) :
    2 ^ (n / (d + 2)) ≤
      (n / (d + 2)) * (d + 1) *
        (Fintype.card (Snapshot states tapes n (wMult * logSize n) m) + 1) ^
          ((n * F) / (n / (d + 2))) := by
  set L := n / (d + 2)
  set W := wMult * logSize n
  set R_bound := (n * F) / L
  have hL : 0 < L := Nat.div_pos hn (by omega)
  have hLn : (d + 2) * L ≤ n := Nat.mul_div_le n (d + 2)
  have hL_le_n : L ≤ n := by nlinarith
  have hchoose : ∀ x : Fin n → Bool,
      ∃ (time : ℕ) (s : Fin L) (j : Fin (d + 1)),
        time ≤ n * F ∧
        machine.halt (machine.run x time).state = true ∧
        (machine.run x time).reverseOutput.reverse = List.ofFn (encode x) ∧
        (∀ t ≤ time, ∀ tape, (machine.run x t).workHead tape < W) ∧
        (exitTimes machine x (region L s j) time).length ≤ R_bound ∧
        (d + 1) * ((Finset.univ : Finset (Fin time)).filter (fun t =>
          (emitsAt machine x t.val).isSome = true ∧
          region L s j (machine.run x t.val).inputHead)).card ≤ m := by
    intro x
    obtain ⟨time, htime, hhalt, hout, hW⟩ := hrun x
    have hmlen : (machine.run x time).reverseOutput.length = m := by
      have := congrArg List.length hout
      simpa using this
    obtain ⟨s, hs⟩ := exists_good_shift (d := d) hL machine x time
    obtain ⟨j, hj⟩ := exists_good_block machine x s time hmlen
    refine ⟨time, s, j, htime, hhalt, hout, hW, ?_, hj⟩
    have hex_le : (exitTimes machine x (region L s j) time).length ≤
        ((Finset.univ : Finset (Fin time)).filter (fun t =>
          ∃ k : Fin (d + 2), crossesCut machine x (s.val + k.val * L) t.val)).card := by
      have hcard_eq : (exitTimes machine x (region L s j) time).length =
          ((Finset.univ : Finset (Fin time)).filter (fun t =>
            isExit machine x (region L s j) t.val = true)).card := by
        rw [exitTimes, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_bij (fun a ha => ⟨a, by simp at ha; exact ha.1⟩) ?_ ?_ ?_
        · intro a ha; simp at ha ⊢; exact ha.2
        · intro a₁ _ a₂ _ h; exact congrArg Fin.val h
        · intro b hb
          refine ⟨b.val, ?_, rfl⟩
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨b.isLt, hb⟩
      rw [hcard_eq]
      refine Finset.card_le_card (fun t ht => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact exit_implies_crossesCut machine x s j ht
    exact le_trans hex_le (le_trans hs (Nat.div_le_div_right htime))
  choose time s j htime hhalt hout hW hex_len hblock using hchoose
  have hmlen : ∀ x, (machine.run x (time x)).reverseOutput.length = m := by
    intro x
    have := congrArg List.length (hout x)
    simpa using this
  let sig : (Fin n → Bool) →
      Fin L × Fin (d + 1) × (Fin (n - L) → Bool) × (Fin R_bound → Option (Snapshot states tapes n W m)) :=
    fun x => (s x, j x, restrictOutside hLn (s x) (j x) x,
      padList R_bound (exitSnapshots machine x (region L (s x) (j x)) (time x) (hW x) (hmlen x)))
  have hsig_inj : Function.Injective sig := by
    intro x y hxy
    by_contra hne
    simp only [sig, Prod.mk.injEq] at hxy
    rcases hxy with ⟨hs_eq, hj_eq, hres_eq, hpad_eq⟩
    have hsnaps_eq :
        exitSnapshots machine x (region L (s x) (j x)) (time x) (hW x) (hmlen x) =
        exitSnapshots machine y (region L (s x) (j x)) (time y) (hW y) (hmlen y) := by
      have h1 : (exitSnapshots machine x (region L (s x) (j x)) (time x) (hW x) (hmlen x)).length ≤
          R_bound := by
        rw [exitSnapshots_length]; exact hex_len x
      have h2 : (exitSnapshots machine y (region L (s x) (j x)) (time y) (hW y) (hmlen y)).length ≤
          R_bound := by
        rw [exitSnapshots_length, hs_eq, hj_eq]; exact hex_len y
      apply padList_inj h1 h2
      simpa [hs_eq, hj_eq] using hpad_eq
    have hres_eq' : restrictOutside hLn (s x) (j x) x = restrictOutside hLn (s x) (j x) y := by
      simpa [hs_eq, hj_eq] using hres_eq
    have hagree := inputSymbol_eq_of_restrictOutside_eq hLn (s x) (j x) hres_eq'
    have hham_le : hammingDist (encode x) (encode y) ≤
        ((Finset.univ : Finset (Fin (time x))).filter (fun t =>
          (emitsAt machine x t.val).isSome = true ∧
          region L (s x) (j x) (machine.run x t.val).inputHead)).card := by
      unfold hammingDist
      have hexist : ∀ k : Fin m, encode x k ≠ encode y k →
          ∃ t : Fin (time x),
            (machine.run x t.val).reverseOutput.length = k.val ∧
            (emitsAt machine x t.val).isSome = true ∧
            region L (s x) (j x) (machine.run x t.val).inputHead := by
        intro k hk
        obtain ⟨t, ht, hlen, his⟩ := exists_emit_time machine x (time x) k.val (by rw [hmlen x]; exact k.isLt)
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp his
        refine ⟨⟨t, ht⟩, hlen, his, ?_⟩
        by_contra hnot
        have hx_bit : (machine.run x (time x)).reverseOutput.reverse[k.val]? = some b := by
          rw [← hlen]
          exact reverseOutput_reverse_getElem?_of_emits machine x ht hb
        have hy_bit : (machine.run y (time y)).reverseOutput.reverse[k.val]? = some b := by
          rw [← hlen]
          exact outside_emit_agrees machine (hW x) (hW y) (hmlen x) (hmlen y)
            (hhalt y) hagree hsnaps_eq ht hnot hb
        rw [hout x] at hx_bit
        rw [hout y] at hy_bit
        simp only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] at hx_bit hy_bit
        exact hk (hx_bit.trans hy_bit.symm)
      choose f hf_len hf_em hf_reg using hexist
      refine Finset.card_le_card_of_injOn (fun k => if hk : encode x k ≠ encode y k then f k hk else
          ⟨0, by
            by_contra h0
            have ht0 : time x = 0 := by omega
            have := hmlen x
            rw [ht0, run_zero, Machine.initial] at this
            simp at this
            omega⟩) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        rw [dif_pos hk]
        exact ⟨hf_em k hk, hf_reg k hk⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        dsimp only at heq
        rw [dif_pos hk₁, dif_pos hk₂] at heq
        have h1 := hf_len k₁ hk₁
        have h2 := hf_len k₂ hk₂
        rw [heq] at h1
        exact Fin.ext (h1.symm.trans h2)
    have hdist_xy := hdist x y hne
    have hmul_le : d * hammingDist (encode x) (encode y) ≤
        d * ((Finset.univ : Finset (Fin (time x))).filter (fun t =>
          (emitsAt machine x t.val).isSome = true ∧
          region L (s x) (j x) (machine.run x t.val).inputHead)).card :=
      Nat.mul_le_mul_left d hham_le
    have hblk := hblock x
    nlinarith
  have hcard := Fintype.card_le_of_injective sig hsig_inj
  have hcard_dom : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hcard_cod :
      Fintype.card (Fin L × Fin (d + 1) × (Fin (n - L) → Bool) ×
        (Fin R_bound → Option (Snapshot states tapes n W m))) =
      L * (d + 1) * (Fintype.card (Snapshot states tapes n W m) + 1) ^ R_bound * 2 ^ (n - L) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    ring
  rw [hcard_dom, hcard_cod] at hcard
  have hpow : 2 ^ n = 2 ^ L * 2 ^ (n - L) := by
    rw [← pow_add, Nat.add_sub_of_le hL_le_n]
  rw [hpow] at hcard
  have hpos : 0 < 2 ^ (n - L) := by positivity
  exact Nat.le_of_mul_le_mul_right hcard hpos

lemma factor_le_sqrt {factor : ℕ → ℕ}
    (hf : PolylogFactor factor ∨ SubpolynomialFactor factor) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, (factor n : ℝ) ≤ M * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) := by
  rcases hf with ⟨mult, hmult, e, hpoly⟩ | hsub
  · by_cases he : e = 0
    · refine ⟨max 1 (mult : ℝ), le_max_left _ _, fun n => ?_⟩
      have h1 : (factor n : ℝ) ≤ mult := by
        have := hpoly n
        rw [he, pow_zero, mul_one] at this
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      calc (factor n : ℝ) ≤ mult := h1
        _ ≤ max 1 (mult : ℝ) := le_max_right _ _
        _ = max 1 (mult : ℝ) * 1 := (mul_one _).symm
        _ ≤ max 1 (mult : ℝ) * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left h2 (le_trans zero_le_one (le_max_left _ _))
    · have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
      set C : ℝ := 4 * (e : ℝ) + 1
      have hC_pos : 0 < C := by positivity
      refine ⟨max 1 ((mult : ℝ) * C ^ e * 2), le_max_left _ _, fun n => ?_⟩
      have hn2_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hlog2 : (Nat.log2 (n + 2) : ℝ) ≤ 4 * (e : ℝ) * (n + 2 : ℝ) ^ ((1 : ℝ) / (2 * (e : ℝ))) := by
        have h2pow : (2 : ℝ) ^ Nat.log2 (n + 2) ≤ (n + 2 : ℝ) := by
          rw [Nat.log2_eq_log_two]
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
        have hlog_le : (Nat.log2 (n + 2) : ℝ) * Real.log 2 ≤ Real.log (n + 2 : ℝ) := by
          have := Real.log_le_log (by positivity) h2pow
          rwa [Real.log_pow] at this
        have hlog_rpow : Real.log ((n + 2 : ℝ) ^ ((1 : ℝ) / (2 * (e : ℝ)))) ≤
            (n + 2 : ℝ) ^ ((1 : ℝ) / (2 * (e : ℝ))) :=
          le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn2_pos _)) (by linarith)
        rw [Real.log_rpow hn2_pos] at hlog_rpow
        have hlog_bound : Real.log (n + 2 : ℝ) ≤
            2 * (e : ℝ) * (n + 2 : ℝ) ^ ((1 : ℝ) / (2 * (e : ℝ))) := by
          have h2e : (0 : ℝ) < 2 * (e : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_left hlog_rpow (le_of_lt h2e)
          rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt h2e), one_mul] at this
        have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
          linarith [Real.log_two_gt_d9]
        have hnat_nonneg : (0 : ℝ) ≤ (Nat.log2 (n + 2) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hone_le : (1 : ℝ) ≤ (n + 2 : ℝ) ^ ((1 : ℝ) / (2 * (e : ℝ))) :=
        Real.one_le_rpow (by linarith) (by positivity)
      have hlogSize_le : (logSize n : ℝ) ≤ C * (n + 2 : ℝ) ^ ((1 : ℝ) / (2 * (e : ℝ))) := by
        simp only [logSize, Nat.cast_add, Nat.cast_one]
        nlinarith
      have hpow_le : (logSize n : ℝ) ^ e ≤ C ^ e * (n + 2 : ℝ) ^ ((1 : ℝ) / 2) := by
        calc (logSize n : ℝ) ^ e
            ≤ (C * (n + 2 : ℝ) ^ ((1 : ℝ) / (2 * (e : ℝ)))) ^ e :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hlogSize_le e
          _ = C ^ e * ((n + 2 : ℝ) ^ ((1 : ℝ) / (2 * (e : ℝ)))) ^ e := mul_pow _ _ _
          _ = C ^ e * (n + 2 : ℝ) ^ ((1 : ℝ) / 2) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn2_pos)]
              congr 1
              field_simp
      have hn2_le : (n + 2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : (n + 2 : ℝ) ≤ 2 * (n + 1 : ℝ) := by linarith
        have h2 : (n + 2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 * (n + 1 : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (le_of_lt hn2_pos) h1 (by positivity)
        rw [Real.mul_rpow (by norm_num) (le_of_lt hn1_pos)] at h2
        have hsqrt2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
          have : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this
        nlinarith [Real.rpow_nonneg (le_of_lt hn1_pos) ((1 : ℝ) / 2)]
      have hfac : (factor n : ℝ) ≤ (mult : ℝ) * (logSize n : ℝ) ^ e := by
        exact_mod_cast hpoly n
      calc (factor n : ℝ)
          ≤ (mult : ℝ) * (C ^ e * (n + 2 : ℝ) ^ ((1 : ℝ) / 2)) :=
            le_trans hfac (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
        _ ≤ (mult : ℝ) * (C ^ e * (2 * (n + 1 : ℝ) ^ ((1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn2_le (by positivity))
              (Nat.cast_nonneg _)
        _ = ((mult : ℝ) * C ^ e * 2) * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) := by ring
        _ ≤ max 1 ((mult : ℝ) * C ^ e * 2) * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (le_of_lt hn1_pos) _)
  · obtain ⟨mult, hmult, hle⟩ := hsub ((1 : ℝ) / 2) (by norm_num)
    refine ⟨max 1 mult, le_max_left _ _, fun n => ?_⟩
    exact le_trans (hle n)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))

lemma snapshot_card_bound (states tapes wMult : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∃ (K : ℝ) (A : ℕ), 1 ≤ K ∧ ∀ n m : ℕ, (m : ℝ) ≤ (n : ℝ) * M * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) →
      (Fintype.card (Snapshot states tapes n (wMult * logSize n) m) + 1 : ℝ) ≤
        K * (n + 2 : ℝ) ^ A := by
  let K : ℝ := (states : ℝ) * (wMult : ℝ) ^ tapes * (3 : ℝ) ^ (tapes * wMult) * (M + 1) + 1
  let A : ℕ := 1 + tapes + 2 * tapes * wMult + 2
  refine ⟨K, A, by
    have : 0 ≤ (states : ℝ) * (wMult : ℝ) ^ tapes * (3 : ℝ) ^ (tapes * wMult) * (M + 1) := by
      positivity
    linarith, fun n m hm => ?_⟩
  have hn2_ge1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hlog_le : (logSize n : ℝ) ≤ (n + 2 : ℝ) := by
    have h1 : Nat.log2 (n + 2) < n + 2 := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
    have h2 : logSize n ≤ n + 2 := by unfold logSize; omega
    exact_mod_cast h2
  have h3log : (3 : ℝ) ^ Nat.log2 (n + 2) ≤ (n + 2 : ℝ) ^ 2 := by
    have h2pow : (2 : ℝ) ^ Nat.log2 (n + 2) ≤ (n + 2 : ℝ) := by
      rw [Nat.log2_eq_log_two]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
    calc (3 : ℝ) ^ Nat.log2 (n + 2)
        ≤ (4 : ℝ) ^ Nat.log2 (n + 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((2 : ℝ) ^ Nat.log2 (n + 2)) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      _ ≤ (n + 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2pow 2
  have h3W : (3 : ℝ) ^ (tapes * (wMult * logSize n)) ≤
      (3 : ℝ) ^ (tapes * wMult) * (n + 2 : ℝ) ^ (2 * tapes * wMult) := by
    have hsplit : tapes * (wMult * logSize n) =
        tapes * wMult + (Nat.log2 (n + 2)) * (tapes * wMult) := by
      unfold logSize; ring
    rw [hsplit, pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (3 : ℝ) ^ (Nat.log2 (n + 2) * (tapes * wMult))
        = ((3 : ℝ) ^ Nat.log2 (n + 2)) ^ (tapes * wMult) := pow_mul _ _ _
      _ ≤ ((n + 2 : ℝ) ^ 2) ^ (tapes * wMult) := pow_le_pow_left₀ (by positivity) h3log _
      _ = (n + 2 : ℝ) ^ (2 * tapes * wMult) := by rw [← pow_mul]; ring_nf
  have hm_le : (m + 1 : ℝ) ≤ (M + 1) * (n + 2 : ℝ) ^ 2 := by
    have hsqrt : (n + 1 : ℝ) ^ ((1 : ℝ) / 2) ≤ (n + 2 : ℝ) := by
      have h1 : (n + 1 : ℝ) ^ ((1 : ℝ) / 2) ≤ (n + 1 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h1
      linarith
    have h1 : (m : ℝ) ≤ (n + 2 : ℝ) * M * (n + 2 : ℝ) := by
      calc (m : ℝ) ≤ (n : ℝ) * M * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) := hm
        _ ≤ (n + 2 : ℝ) * M * (n + 2 : ℝ) := by
            have : (n : ℝ) * M ≤ (n + 2 : ℝ) * M := by nlinarith
            exact mul_le_mul this hsqrt (Real.rpow_nonneg (by positivity) _) (by positivity)
    nlinarith
  have hW_pow : ((wMult * logSize n : ℕ) : ℝ) ^ tapes ≤ (wMult : ℝ) ^ tapes * (n + 2 : ℝ) ^ tapes := by
    rw [Nat.cast_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_le tapes) (by positivity)
  have hcard_eq : (Fintype.card (Snapshot states tapes n (wMult * logSize n) m) : ℝ) =
      (states : ℝ) * (n + 2 : ℝ) * ((wMult * logSize n : ℕ) : ℝ) ^ tapes *
        (3 : ℝ) ^ (tapes * (wMult * logSize n)) * (m + 1 : ℝ) := by
    simp only [Snapshot, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_option, Fintype.card_bool]
    push_cast
    rw [← pow_mul, mul_comm (wMult * logSize n) tapes]
    ring
  rw [hcard_eq]
  have hterm :
      (states : ℝ) * (n + 2 : ℝ) * ((wMult * logSize n : ℕ) : ℝ) ^ tapes *
        (3 : ℝ) ^ (tapes * (wMult * logSize n)) * (m + 1 : ℝ) ≤
      (states : ℝ) * (wMult : ℝ) ^ tapes * (3 : ℝ) ^ (tapes * wMult) * (M + 1) *
        (n + 2 : ℝ) ^ A := by
    have h1 := mul_le_mul_of_nonneg_left hW_pow (by positivity : 0 ≤ (states : ℝ) * (n + 2 : ℝ))
    have h2 := mul_le_mul h1 h3W (by positivity) (by positivity)
    have h3 := mul_le_mul h2 hm_le (by positivity) (by positivity)
    refine le_trans h3 (le_of_eq ?_)
    simp only [A]
    ring
  have hpow_ge1 : (1 : ℝ) ≤ (n + 2 : ℝ) ^ A := one_le_pow₀ hn2_ge1
  simp only [K]
  nlinarith

end OMA.P_mo_353835

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353835.main) := by
  rintro ⟨factor, hfac_bound, states, tapes, d, wMult, machine, length, encode,
    hd, hwMult, henc⟩
  obtain ⟨M, hM, hM_bound⟩ := OMA.P_mo_353835.factor_le_sqrt hfac_bound
  obtain ⟨K, A, hK, hsnap⟩ := OMA.P_mo_353835.snapshot_card_bound states tapes wMult hM
  let C : ℝ := 8 + (d + 1 : ℝ) + 4 * (d + 2 : ℝ) * M * (K + 8 * (A : ℝ))
  have hC_pos : 0 < C := by positivity
  let N : ℕ := max (2 * (d + 2)) (Nat.ceil (4 * (d + 2 : ℝ) * C) + 1)
  have hN_ge1 : 1 ≤ N := by
    have : 2 * (d + 2) ≤ N := le_max_left _ _
    omega
  have hN_gt : 4 * (d + 2 : ℝ) * C < (N : ℝ) := by
    have h1 : Nat.ceil (4 * (d + 2 : ℝ) * C) + 1 ≤ N := le_max_right _ _
    have h2 : 4 * (d + 2 : ℝ) * C ≤ (Nat.ceil (4 * (d + 2 : ℝ) * C) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (4 * (d + 2 : ℝ) * C) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  let n : ℕ := N ^ 4
  have hn_pos : 0 < n := by positivity
  have hn_ge : 2 * (d + 2) ≤ n := by
    have h1 : 2 * (d + 2) ≤ N := le_max_left _ _
    have h2 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
    omega
  obtain ⟨hm_pos, hm_le, hdist, hrun⟩ := henc n hn_pos
  have hcount := OMA.P_mo_353835.counting_bound hd hm_pos machine (encode n) hdist hrun
    (by omega : d + 2 ≤ n)
  set L := n / (d + 2)
  set R_bound := (n * factor n) / L
  have hL_pos : 0 < L := Nat.div_pos (by omega) (by omega)
  have hL_ge : (n : ℝ) / (2 * (d + 2 : ℝ)) ≤ (L : ℝ) := by
    have hdiv : n < (L + 1) * (d + 2) := by
      have h1 := Nat.div_add_mod n (d + 2)
      have h2 := Nat.mod_lt n (by omega : 0 < d + 2)
      change (d + 2) * L + n % (d + 2) = n at h1
      nlinarith
    have h2L : L + 1 ≤ 2 * L := by omega
    have h2 : n ≤ 2 * L * (d + 2) := by nlinarith
    have h2' : (n : ℝ) ≤ 2 * (L : ℝ) * (d + 2 : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hL_le : (L : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_le_self n (d + 2)
  have hm_bound : (length n : ℝ) ≤ (n : ℝ) * M * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (length n : ℝ) ≤ (n : ℝ) * (factor n : ℝ) := by exact_mod_cast hm_le
    calc (length n : ℝ) ≤ (n : ℝ) * (factor n : ℝ) := h1
      _ ≤ (n : ℝ) * (M * (n + 1 : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hM_bound n) (Nat.cast_nonneg _)
      _ = (n : ℝ) * M * (n + 1 : ℝ) ^ ((1 : ℝ) / 2) := by ring
  have hsnap_n := hsnap n (length n) hm_bound
  have hcount_real : (2 : ℝ) ^ L ≤
      (L : ℝ) * (d + 1 : ℝ) * (K * (n + 2 : ℝ) ^ A) ^ R_bound := by
    have h1 : (2 : ℝ) ^ L ≤
        (L : ℝ) * (d + 1 : ℝ) *
          ((Fintype.card (OMA.P_mo_353835.Snapshot states tapes n (wMult * logSize n) (length n)) + 1 : ℕ) : ℝ) ^
            R_bound := by
      exact_mod_cast hcount
    refine le_trans h1 ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ R_bound
    simpa [Nat.cast_add, Nat.cast_one] using hsnap_n
  have hlog_ineq : (L : ℝ) * Real.log 2 ≤
      Real.log (L : ℝ) + Real.log (d + 1 : ℝ) +
        (R_bound : ℝ) * (Real.log K + (A : ℝ) * Real.log (n + 2 : ℝ)) := by
    have hpos_lhs : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hlog := Real.log_le_log hpos_lhs hcount_real
    rw [Real.log_pow] at hlog
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hlog
    exact hlog
  have hlhs : (N : ℝ) ^ 4 / (4 * (d + 2 : ℝ)) ≤ (L : ℝ) * Real.log 2 := by
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn_eq : (n : ℝ) = (N : ℝ) ^ 4 := by simp [n]
    rw [← hn_eq]
    calc (n : ℝ) / (4 * (d + 2 : ℝ))
        = (n : ℝ) / (2 * (d + 2 : ℝ)) * ((1 : ℝ) / 2) := by field_simp; ring
      _ ≤ (L : ℝ) * Real.log 2 := mul_le_mul hL_ge hlog2 (by norm_num) (by positivity)
  have hlog_n2 : Real.log (n + 2 : ℝ) ≤ 8 * (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    have hle4 : (n + 2 : ℝ) ≤ (2 * (N : ℝ)) ^ 4 := by
      have hn_eq : (n : ℝ) = (N : ℝ) ^ 4 := by simp [n]
      rw [hn_eq]
      have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
      nlinarith
    have h1 : Real.log (n + 2 : ℝ) ≤ Real.log ((2 * (N : ℝ)) ^ 4) :=
      Real.log_le_log (by positivity) hle4
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    linarith
  have hlog_L : Real.log (L : ℝ) ≤ 8 * (N : ℝ) := by
    refine le_trans (Real.log_le_log (by positivity) (by linarith : (L : ℝ) ≤ (n + 2 : ℝ))) hlog_n2
  have hlog_d : Real.log (d + 1 : ℝ) ≤ (d + 1 : ℝ) :=
    le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  have hlog_K : Real.log K ≤ K :=
    le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  have hR_le : (R_bound : ℝ) ≤ 4 * (d + 2 : ℝ) * M * (N : ℝ) ^ 2 := by
    have h1 : (R_bound : ℝ) ≤ ((n : ℝ) * (factor n : ℝ)) / (L : ℝ) := by
      have hdiv : R_bound * L ≤ n * factor n := Nat.div_mul_le_self (n * factor n) L
      have hdiv' : (R_bound : ℝ) * (L : ℝ) ≤ (n : ℝ) * (factor n : ℝ) := by exact_mod_cast hdiv
      rwa [le_div_iff₀ (by positivity)]
    have h2 : ((n : ℝ) * (factor n : ℝ)) / (L : ℝ) ≤ 2 * (d + 2 : ℝ) * (factor n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hL_ge' : (n : ℝ) ≤ 2 * (d + 2 : ℝ) * (L : ℝ) := by
        rw [div_le_iff₀ (by positivity)] at hL_ge
        linarith
      calc (n : ℝ) * (factor n : ℝ)
          ≤ (2 * (d + 2 : ℝ) * (L : ℝ)) * (factor n : ℝ) :=
            mul_le_mul_of_nonneg_right hL_ge' (Nat.cast_nonneg _)
        _ = 2 * (d + 2 : ℝ) * (factor n : ℝ) * (L : ℝ) := by ring
    have hsqrt : (n + 1 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (N : ℝ) ^ 2 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      have hle2 : (n + 1 : ℝ) ≤ (2 * (N : ℝ) ^ 2) ^ (2 : ℕ) := by
        have hn_eq : (n : ℝ) = (N : ℝ) ^ 4 := by simp [n]
        rw [hn_eq]
        have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
        nlinarith
      have hpow := Real.rpow_le_rpow (by positivity) hle2 (by positivity : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
      simpa using hpow
    calc (R_bound : ℝ)
        ≤ 2 * (d + 2 : ℝ) * (factor n : ℝ) := le_trans h1 h2
      _ ≤ 2 * (d + 2 : ℝ) * (M * (n + 1 : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (hM_bound n) (by positivity)
      _ ≤ 2 * (d + 2 : ℝ) * (M * (2 * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity)
      _ = 4 * (d + 2 : ℝ) * M * (N : ℝ) ^ 2 := by ring
  have hrhs :
      Real.log (L : ℝ) + Real.log (d + 1 : ℝ) +
        (R_bound : ℝ) * (Real.log K + (A : ℝ) * Real.log (n + 2 : ℝ)) ≤
      C * (N : ℝ) ^ 3 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    have hN_le_N3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
      calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hN1) (by positivity)
        _ = (N : ℝ) ^ 3 := by ring
    have h1_le_N3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
    have hN2_le_N3 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
      calc (N : ℝ) ^ 2 = (N : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) := mul_le_mul_of_nonneg_left hN1 (by positivity)
        _ = (N : ℝ) ^ 3 := by ring
    have hprod : (R_bound : ℝ) * (Real.log K + (A : ℝ) * Real.log (n + 2 : ℝ)) ≤
        4 * (d + 2 : ℝ) * M * (N : ℝ) ^ 2 * (K + 8 * (A : ℝ) * (N : ℝ)) := by
      have hinner : Real.log K + (A : ℝ) * Real.log (n + 2 : ℝ) ≤ K + 8 * (A : ℝ) * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_n2 (Nat.cast_nonneg A)
        linarith
      exact mul_le_mul hR_le hinner
        (add_nonneg (Real.log_nonneg hK) (mul_nonneg (Nat.cast_nonneg A)
          (Real.log_nonneg (by linarith))))
        (by positivity)
    have hprod2 : 4 * (d + 2 : ℝ) * M * (N : ℝ) ^ 2 * (K + 8 * (A : ℝ) * (N : ℝ)) ≤
        4 * (d + 2 : ℝ) * M * (K + 8 * (A : ℝ)) * (N : ℝ) ^ 3 := by
      have h1 : (N : ℝ) ^ 2 * (K + 8 * (A : ℝ) * (N : ℝ)) ≤ (K + 8 * (A : ℝ)) * (N : ℝ) ^ 3 := by
        have hK_le : K * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hN2_le_N3 (by positivity)
        linarith
      calc 4 * (d + 2 : ℝ) * M * (N : ℝ) ^ 2 * (K + 8 * (A : ℝ) * (N : ℝ))
          = (4 * (d + 2 : ℝ) * M) * ((N : ℝ) ^ 2 * (K + 8 * (A : ℝ) * (N : ℝ))) := by ring
        _ ≤ (4 * (d + 2 : ℝ) * M) * ((K + 8 * (A : ℝ)) * (N : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * (d + 2 : ℝ) * M * (K + 8 * (A : ℝ)) * (N : ℝ) ^ 3 := by ring
    have hd_le : (d + 1 : ℝ) ≤ (d + 1 : ℝ) * (N : ℝ) ^ 3 := by
      calc (d + 1 : ℝ) = (d + 1 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (d + 1 : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h1_le_N3 (by positivity)
    simp only [C]
    linarith
  have hfinal : (N : ℝ) ^ 4 / (4 * (d + 2 : ℝ)) ≤ C * (N : ℝ) ^ 3 :=
    le_trans hlhs (le_trans hlog_ineq hrhs)
  have hfinal' : (N : ℝ) * (N : ℝ) ^ 3 ≤ (4 * (d + 2 : ℝ) * C) * (N : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by positivity)] at hfinal
    linarith
  have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
  have hcontra : (N : ℝ) ≤ 4 * (d + 2 : ℝ) * C := le_of_mul_le_mul_right hfinal' hN3_pos
  linarith
