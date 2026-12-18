import OMAStatements.S_mo_307288
import Mathlib

namespace OMA.S_mo_307288

theorem mem_allWords : ∀ (n : Nat) (u : List Bool), u ∈ allWordsUpTo n ↔ u.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro u
    rw [show allWordsUpTo 0 = [[]] from rfl]
    cases u with
    | nil => simp
    | cons b w => simp
  | succ n ih =>
    intro u
    rw [show allWordsUpTo (n + 1) = allWordsUpTo n ++
      (allWordsUpTo n).flatMap (fun w => [false :: w, true :: w]) from rfl]
    rw [List.mem_append, List.mem_flatMap]
    constructor
    · rintro (h | ⟨w, hw, hu⟩)
      · have := (ih u).mp h
        omega
      · have hw' := (ih w).mp hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with hu | hu <;> (rw [hu, List.length_cons]; omega)
    · intro h
      cases u with
      | nil => exact Or.inl ((ih []).mpr (Nat.zero_le n))
      | cons b w =>
        right
        have hw : w.length ≤ n := by
          rw [List.length_cons] at h
          omega
        refine ⟨w, (ih w).mpr hw, ?_⟩
        cases b <;> simp

theorem fold_props (g : List Bool → Option Nat) (F : Nat → List Bool → Nat)
    (h1 : ∀ acc u, g u = none → F acc u = acc)
    (h2 : ∀ acc u t, g u = some t → F acc u = max acc t) :
    ∀ (l : List (List Bool)) (acc : Nat),
      acc ≤ l.foldl F acc ∧
      (∀ u t, u ∈ l → g u = some t → t ≤ l.foldl F acc) ∧
      (l.foldl F acc = acc ∨ ∃ u, u ∈ l ∧ g u = some (l.foldl F acc)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    refine ⟨Nat.le_refl _, ?_, Or.inl rfl⟩
    intro u t hu
    simp at hu
  | cons u l ih =>
    intro acc
    rw [List.foldl_cons]
    obtain ⟨i1, i2, i3⟩ := ih (F acc u)
    have hacc : acc ≤ F acc u := by
      cases hg : g u with
      | none => rw [h1 acc u hg]
      | some t =>
        rw [h2 acc u t hg]
        exact Nat.le_max_left _ _
    refine ⟨Nat.le_trans hacc i1, ?_, ?_⟩
    · intro v t hv hgv
      rcases List.mem_cons.mp hv with hvu | hv'
      · rw [hvu] at hgv
        have h3 : t ≤ F acc u := by
          rw [h2 acc u t hgv]
          exact Nat.le_max_right _ _
        exact Nat.le_trans h3 i1
      · exact i2 v t hv' hgv
    · rcases i3 with h | ⟨v, hv, hgv⟩
      · cases hg : g u with
        | none =>
          left
          rw [h, h1 acc u hg]
        | some t =>
          rw [h, h2 acc u t hg]
          rcases Nat.le_total acc t with hle | hle
          · right
            refine ⟨u, List.mem_cons.mpr (Or.inl rfl), ?_⟩
            rw [Nat.max_eq_right hle]
            exact hg
          · left
            exact Nat.max_eq_left hle
      · right
        exact ⟨v, List.mem_cons_of_mem _ hv, hgv⟩

theorem fab_some_iff (M : NTM) (u : List Bool) (k t : Nat) :
    firstAcceptBelow M u k = some t ↔ t ≤ k ∧ MinAcceptTime M u t := by
  unfold firstAcceptBelow MinAcceptTime
  rw [List.find?_range_eq_some]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, h1, fun s hs => ?_⟩
    · have := List.mem_range.mp h2
      omega
    · have := h3 s hs
      simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, List.mem_range.mpr (by omega), fun j hj => ?_⟩
    have := h3 j hj
    simpa using this

theorem approx_props (M : NTM) (k n : Nat) :
    (∀ u t, u.length ≤ n → firstAcceptBelow M u k = some t → t ≤ approxTimeFn M k n) ∧
    (approxTimeFn M k n = 0 ∨
      ∃ u, u.length ≤ n ∧ firstAcceptBelow M u k = some (approxTimeFn M k n)) := by
  have h : (∀ u t, u ∈ allWordsUpTo n → firstAcceptBelow M u k = some t →
        t ≤ approxTimeFn M k n) ∧
      (approxTimeFn M k n = 0 ∨
        ∃ u, u ∈ allWordsUpTo n ∧ firstAcceptBelow M u k = some (approxTimeFn M k n)) := by
    unfold approxTimeFn
    exact (fold_props (fun u => firstAcceptBelow M u k) _
      (fun acc u h => by first | simp only [h] | simp [h])
      (fun acc u t h => by first | simp only [h] | simp [h]) (allWordsUpTo n) 0).2
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun u t hu => h1 u t ((mem_allWords n u).mpr hu), ?_⟩
  rcases h2 with h0 | ⟨u, hu, hf⟩
  · exact Or.inl h0
  · exact Or.inr ⟨u, (mem_allWords n u).mp hu, hf⟩

theorem uniq_min (M : NTM) (u : List Bool) (t t' : Nat) (h : MinAcceptTime M u t)
    (h' : MinAcceptTime M u t') : t = t' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  rcases Nat.lt_trichotomy t t' with hlt | heq | hgt
  · exact absurd (h1.symm.trans (h2' t hlt)) (by decide)
  · exact heq
  · exact absurd (h1'.symm.trans (h2 t' hgt)) (by decide)

theorem exists_min (M : NTM) (u : List Bool) (h : Accepts M u) : ∃ t, MinAcceptTime M u t := by
  classical
  have h' : ∃ t : Nat, AcceptsIn M u t = true := h
  refine ⟨Nat.find h', And.intro (Nat.find_spec h') (fun s hs => ?_)⟩
  have := Nat.find_min h' hs
  simpa using this

theorem exists_bound (M : NTM) : ∀ l : List (List Bool),
    ∃ B, ∀ u, u ∈ l → ∀ t, MinAcceptTime M u t → t ≤ B := by
  intro l
  induction l with
  | nil =>
    refine ⟨0, fun u hu => ?_⟩
    simp at hu
  | cons v l ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases hv : ∃ t, MinAcceptTime M v t
    · obtain ⟨t0, ht0⟩ := hv
      refine ⟨max B t0, fun u hu t ht => ?_⟩
      rcases List.mem_cons.mp hu with hu1 | hu'
      · rw [hu1] at ht
        have := uniq_min M v t t0 ht ht0
        omega
      · have := hB u hu' t ht
        omega
    · refine ⟨B, fun u hu t ht => ?_⟩
      rcases List.mem_cons.mp hu with hu1 | hu'
      · rw [hu1] at ht
        exact absurd ⟨t, ht⟩ hv
      · exact hB u hu' t ht

theorem rel_le (M : NTM) (m n y₁ y₂ : Nat) (hmn : m ≤ n) (h1 : TimeFnRel M m y₁)
    (h2 : TimeFnRel M n y₂) : y₁ ≤ y₂ := by
  obtain ⟨h1a, _⟩ := h1
  obtain ⟨_, h2b⟩ := h2
  rcases h1a with ⟨h0, _⟩ | ⟨u, hu, hmin⟩
  · rw [h0]
    exact Nat.zero_le _
  · exact h2b u y₁ (Nat.le_trans hu hmn) hmin

theorem approx_mono (M : NTM) (k₁ k₂ n₁ n₂ : Nat) (hk : k₁ ≤ k₂) (hn : n₁ ≤ n₂) :
    approxTimeFn M k₁ n₁ ≤ approxTimeFn M k₂ n₂ := by
  obtain ⟨_, hatt⟩ := approx_props M k₁ n₁
  obtain ⟨hge, _⟩ := approx_props M k₂ n₂
  rcases hatt with h0 | ⟨u, hu, hf⟩
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨hk1, hmin⟩ := (fab_some_iff M u k₁ _).mp hf
    exact hge u _ (Nat.le_trans hu hn)
      ((fab_some_iff M u k₂ _).mpr ⟨Nat.le_trans hk1 hk, hmin⟩)

theorem rel_of_bound (M : NTM) (n B : Nat)
    (hB : ∀ u : List Bool, ∀ t : Nat, u.length ≤ n → MinAcceptTime M u t → t ≤ B) :
    TimeFnRel M n (approxTimeFn M B n) := by
  obtain ⟨hge, hatt⟩ := approx_props M B n
  have h2 : ∀ u : List Bool, ∀ t : Nat, u.length ≤ n → MinAcceptTime M u t →
      t ≤ approxTimeFn M B n :=
    fun u t hu hmin => hge u t hu ((fab_some_iff M u B t).mpr ⟨hB u t hu hmin, hmin⟩)
  unfold TimeFnRel
  refine ⟨?_, h2⟩
  rcases hatt with h0 | ⟨u, hu, hf⟩
  · by_cases hex : ∃ u : List Bool, u.length ≤ n ∧ Accepts M u
    · obtain ⟨u, hu, hacc⟩ := hex
      obtain ⟨t, ht⟩ := exists_min M u hacc
      have ht0 : t = 0 := by
        have := h2 u t hu ht
        omega
      right
      refine ⟨u, hu, ?_⟩
      rw [h0, ← ht0]
      exact ht
    · left
      exact ⟨h0, fun u hu hacc => hex ⟨u, hu, hacc⟩⟩
  · right
    exact ⟨u, hu, ((fab_some_iff M u B _).mp hf).2⟩

theorem exists_rel (M : NTM) (n : Nat) : ∃ y, TimeFnRel M n y := by
  obtain ⟨B, hB⟩ := exists_bound M (allWordsUpTo n)
  exact ⟨approxTimeFn M B n,
    rel_of_bound M n B (fun u t hu hmin => hB u ((mem_allWords n u).mpr hu) t hmin)⟩

theorem rel_approx (M : NTM) (n y : Nat) (h : TimeFnRel M n y) :
    ∀ k, y ≤ k → approxTimeFn M k n = y := by
  intro k hk
  obtain ⟨hge, hatt⟩ := approx_props M k n
  obtain ⟨h1, h2⟩ := h
  apply Nat.le_antisymm
  · rcases hatt with h0 | ⟨u, hu, hf⟩
    · rw [h0]
      exact Nat.zero_le _
    · exact h2 u _ hu ((fab_some_iff M u k _).mp hf).2
  · rcases h1 with ⟨h0, _⟩ | ⟨u, hu, hmin⟩
    · rw [h0]
      exact Nat.zero_le _
    · exact hge u y hu ((fab_some_iff M u k y).mpr ⟨hk, hmin⟩)

theorem rel_iff (M : NTM) (n y : Nat) :
    TimeFnRel M n y ↔ ∃ K : Nat, ∀ k : Nat, K ≤ k → approxTimeFn M k n = y := by
  constructor
  · intro h
    exact ⟨y, rel_approx M n y h⟩
  · rintro ⟨K, hK⟩
    obtain ⟨y', hy'⟩ := exists_rel M n
    have e1 := hK (max K y') (Nat.le_max_left _ _)
    have e2 := rel_approx M n y' hy' (max K y') (Nat.le_max_right _ _)
    have e3 : y = y' := e1.symm.trans e2
    rw [e3]
    exact hy'

theorem flatMap_len (M : NTM) (b : Nat)
    (hb : ∀ q : Fin M.numStates, ∀ s : Option Bool, (M.trans q s).length ≤ b) :
    ∀ l : List (Cfg M.numStates), (l.flatMap (stepCfg M)).length ≤ l.length * b := by
  intro l
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc : (stepCfg M c).length ≤ b := by
      unfold stepCfg
      rw [List.length_map]
      exact hb _ _
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem reach_len (M : NTM) (b : Nat)
    (hb : ∀ q : Fin M.numStates, ∀ s : Option Bool, (M.trans q s).length ≤ b)
    (u : List Bool) : ∀ t, (reach M u t).length ≤ b ^ t := by
  intro t
  induction t with
  | zero => simp [reach]
  | succ t ih =>
    have h1 := flatMap_len M b hb (reach M u t)
    have h2 : reach M u (t + 1) = (reach M u t).flatMap (stepCfg M) := rfl
    rw [h2, Nat.pow_succ]
    exact Nat.le_trans h1 (Nat.mul_le_mul_right b ih)

def scanM (c : Nat) : NTM where
  numStates := c + 2
  start := ⟨0, by omega⟩
  accept := ⟨c + 1, by omega⟩
  trans := fun q s =>
    if q.val = 0 then
      (match s with
       | some b => [(q, some b, Dir.right)]
       | none => [(⟨1, by omega⟩, none, Dir.right)])
    else [(⟨min (q.val + 1) (c + 1), by omega⟩, none, Dir.right)]

theorem trans_zero_some (c : Nat) (q : Fin (c + 2)) (b : Bool) (h0 : q.val = 0) :
    (scanM c).trans q (some b) = [(q, some b, Dir.right)] := by
  first
    | simp [scanM, h0]
    | exact (if_pos h0).trans rfl

theorem trans_zero_none (c : Nat) (q : Fin (c + 2)) (h0 : q.val = 0) :
    ∃ q' : Fin (c + 2), q'.val = 1 ∧ (scanM c).trans q none = [(q', none, Dir.right)] :=
  ⟨⟨1, by omega⟩, rfl, by
    first
      | simp [scanM, h0]
      | exact (if_pos h0).trans rfl⟩

theorem trans_pos (c : Nat) (q : Fin (c + 2)) (s : Option Bool) (h0 : q.val ≠ 0) :
    ∃ q' : Fin (c + 2), q'.val = min (q.val + 1) (c + 1) ∧
      (scanM c).trans q s = [(q', none, Dir.right)] :=
  ⟨⟨min (q.val + 1) (c + 1), by omega⟩, rfl, by
    first
      | simp [scanM, h0]
      | exact (if_neg h0).trans rfl⟩

theorem step_right (c : Nat) (st : Fin (c + 2)) (l : List (Option Bool)) (hd : Option Bool)
    (rt : List (Option Bool)) (q' : Fin (c + 2)) (sym' : Option Bool)
    (h : (scanM c).trans st hd = [(q', sym', Dir.right)]) :
    stepCfg (scanM c) ⟨st, l, hd, rt⟩ = [⟨q', sym' :: l, rt.headD none, rt.tail⟩] := by
  cases rt with
  | nil =>
    simp [stepCfg, h]
    rfl
  | cons r rs =>
    simp [stepCfg, h]
    rfl

theorem head_some (u : List Bool) (t : Nat) (h : t < u.length) :
    ∃ b, (u.map some).getD t none = some b := by
  refine ⟨u[t], ?_⟩
  simp [List.getD_eq_getElem?_getD, h]

theorem head_none (u : List Bool) (t : Nat) (h : u.length ≤ t) :
    (u.map some).getD t none = none := by
  have h1 : u[t]? = none := List.getElem?_eq_none h
  simp [List.getD_eq_getElem?_getD, h1]

theorem headD_drop {α : Type} (d : α) (w : List α) (n : Nat) :
    (w.drop n).headD d = w.getD n d := by
  simp [List.getD_eq_getElem?_getD]

theorem scan_inv (c : Nat) (u : List Bool) : ∀ t, ∃ (st : Fin (c + 2)) (l : List (Option Bool)),
    reach (scanM c) u t =
      [⟨st, l, (u.map some).getD t none, (u.map some).drop (t + 1)⟩] ∧
    st.val = min (t - u.length) (c + 1) := by
  intro t
  induction t with
  | zero =>
    refine ⟨⟨0, by omega⟩, [], ?_, ?_⟩
    · cases u with
      | nil => first | rfl | simp [reach, initCfg, scanM]
      | cons b bs => first | rfl | simp [reach, initCfg, scanM]
    · show (0 : Nat) = min (0 - u.length) (c + 1)
      omega
  | succ t ih =>
    obtain ⟨st, l, hr, hs⟩ := ih
    have hreach : reach (scanM c) u (t + 1) = stepCfg (scanM c)
        ⟨st, l, (u.map some).getD t none, (u.map some).drop (t + 1)⟩ := by
      show (reach (scanM c) u t).flatMap (stepCfg (scanM c)) = _
      rw [hr]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have key : ∀ (q' : Fin (c + 2)) (sym' : Option Bool),
        (scanM c).trans st ((u.map some).getD t none) = [(q', sym', Dir.right)] →
        q'.val = min (t + 1 - u.length) (c + 1) →
        ∃ (st' : Fin (c + 2)) (l' : List (Option Bool)),
          reach (scanM c) u (t + 1) =
            [⟨st', l', (u.map some).getD (t + 1) none, (u.map some).drop (t + 1 + 1)⟩] ∧
          st'.val = min (t + 1 - u.length) (c + 1) := by
      intro q' sym' htr hq'
      refine ⟨q', sym' :: l, ?_, hq'⟩
      rw [hreach, step_right c st l _ _ q' sym' htr, headD_drop, List.tail_drop]
    by_cases h1 : t < u.length
    · obtain ⟨b, hb⟩ := head_some u t h1
      have hs0 : st.val = 0 := by
        rw [hs]
        omega
      refine key st (some b) ?_ (by rw [hs0]; omega)
      rw [hb]
      exact trans_zero_some c st b hs0
    · by_cases h2 : t = u.length
      · have hn := head_none u t (by omega)
        have hs0 : st.val = 0 := by
          rw [hs]
          omega
        obtain ⟨q', hq', htr⟩ := trans_zero_none c st hs0
        refine key q' none ?_ (by rw [hq']; omega)
        rw [hn]
        exact htr
      · have hs1 : st.val ≠ 0 := by
          rw [hs]
          omega
        obtain ⟨q', hq', htr⟩ := trans_pos c st ((u.map some).getD t none) hs1
        exact key q' none htr (by rw [hq', hs]; omega)

theorem acc_iff (c : Nat) (u : List Bool) (t : Nat) :
    AcceptsIn (scanM c) u t = true ↔ u.length + c + 1 ≤ t := by
  obtain ⟨st, l, hr, hs⟩ := scan_inv c u t
  unfold AcceptsIn
  rw [hr]
  simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
  constructor
  · intro h
    have h' : st.val = c + 1 := congrArg Fin.val h
    omega
  · intro h
    apply Fin.ext
    show st.val = c + 1
    omega

theorem scan_min (c : Nat) (u : List Bool) : MinAcceptTime (scanM c) u (u.length + c + 1) :=
  And.intro ((acc_iff c u _).mpr (Nat.le_refl _))
    (fun s hs => Bool.eq_false_iff.mpr (fun h => by
      have := (acc_iff c u s).mp h
      omega))

theorem scan_rel (c n : Nat) : TimeFnRel (scanM c) n (n + c + 1) := by
  unfold TimeFnRel
  refine ⟨Or.inr ⟨List.replicate n false, by simp, ?_⟩, ?_⟩
  · have := scan_min c (List.replicate n false)
    rw [List.length_replicate] at this
    exact this
  · intro u t hu hmin
    have := uniq_min (scanM c) u t _ hmin (scan_min c u)
    omega

end OMA.S_mo_307288

theorem OMA.solution : type_of% @OMA.S_mo_307288.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun M n => OMA.S_mo_307288.exists_rel M n
  · exact fun M n y₁ y₂ h1 h2 =>
      Nat.le_antisymm (OMA.S_mo_307288.rel_le M n n y₁ y₂ (Nat.le_refl n) h1 h2)
        (OMA.S_mo_307288.rel_le M n n y₂ y₁ (Nat.le_refl n) h2 h1)
  · exact fun M m n y₁ y₂ hmn h1 h2 => OMA.S_mo_307288.rel_le M m n y₁ y₂ hmn h1 h2
  · exact fun M k₁ k₂ n₁ n₂ hk hn => OMA.S_mo_307288.approx_mono M k₁ k₂ n₁ n₂ hk hn
  · exact fun M n y => OMA.S_mo_307288.rel_iff M n y
  · exact fun M n B hB => OMA.S_mo_307288.rel_of_bound M n B hB
  · exact fun M b hb u t => OMA.S_mo_307288.reach_len M b hb u t
  · exact fun c => ⟨OMA.S_mo_307288.scanM c, fun n => OMA.S_mo_307288.scan_rel c n⟩
