import OMAReductions.R_oeis_a290642_R1

-- Step oeis-a290642.R1.H1
-- Credit: @Cameron-Lyons

open OMA.S_oeis_a290642

private def ctrlScore : Bool × Bool → ℕ
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

private def prog (n : ℕ) (hn : 0 < n) : Program n :=
  fun i a b =>
    if i = ⟨0, hn⟩ then
      (a = (false, false) ∧ b = (false, true)) ∨
      (a = (false, true) ∧ b = (true, false)) ∨
      (a = (true, false) ∧ b = (true, true))
    else
      a = (true, false) ∧ b = (false, true)

private def pot {n : ℕ} (hn : 0 < n) (s : State n) : ℕ :=
  3 * (∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (s.2 i).toNat) + ctrlScore (s.1, s.2 ⟨0, hn⟩)

private lemma pot_step {n : ℕ} (hn : 0 < n) {s u : State n}
    (h : Step (prog n hn) s u) : pot hn u = pot hn s + 1 := by
  obtain ⟨i, hi, hrest⟩ := h
  unfold prog at hi
  by_cases hi0 : i = ⟨0, hn⟩
  · subst hi0
    simp only [↓reduceIte] at hi
    have hsum : (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, (u.2 j).toNat) =
        ∑ j ∈ Finset.univ.erase ⟨0, hn⟩, (s.2 j).toNat := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hrest j (Finset.ne_of_mem_erase hj)]
    unfold pot
    rw [hsum]
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> simp [ctrlScore]
  · simp only [hi0, ↓reduceIte] at hi
    rcases hi with ⟨ha, hb⟩
    have hs1 : s.1 = true := congrArg Prod.fst ha
    have hsi : s.2 i = false := congrArg Prod.snd ha
    have hu1 : u.1 = false := congrArg Prod.fst hb
    have hui : u.2 i = true := congrArg Prod.snd hb
    have hu0 : u.2 ⟨0, hn⟩ = s.2 ⟨0, hn⟩ := (hrest ⟨0, hn⟩ (Ne.symm hi0)).symm
    have hi_mem : i ∈ Finset.univ.erase ⟨0, hn⟩ := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
    have hsum : (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, (u.2 j).toNat) =
        (∑ j ∈ Finset.univ.erase ⟨0, hn⟩, (s.2 j).toNat) + 1 := by
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
      have hrest_sum :
          (∑ j ∈ (Finset.univ.erase ⟨0, hn⟩).erase i, (u.2 j).toNat) =
            ∑ j ∈ (Finset.univ.erase ⟨0, hn⟩).erase i, (s.2 j).toNat := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hrest j (Finset.ne_of_mem_erase hj)]
      rw [hrest_sum, hsi, hui]
      simp [Nat.add_comm]
    unfold pot
    rw [hsum, hs1, hu1, hu0]
    cases s.2 ⟨0, hn⟩ <;> simp [ctrlScore] <;> omega

private lemma pot_path {n : ℕ} (hn : 0 < n) :
    ∀ k (s t : State n), PathLength (prog n hn) k s t → pot hn t = pot hn s + k := by
  intro k
  induction k with
  | zero =>
    intro s t h
    change s = t at h
    subst h
    simp
  | succ k ih =>
    intro s t h
    obtain ⟨u, hsu, hut⟩ := h
    have h1 := pot_step hn hsu
    have h2 := ih u t hut
    omega

private lemma path_append {n : ℕ} {P : Program n} :
    ∀ k₁ k₂ {s u t : State n},
      PathLength P k₁ s u → PathLength P k₂ u t → PathLength P (k₁ + k₂) s t := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ s u t h1 h2
    change s = u at h1
    subst h1
    simpa using h2
  | succ k₁ ih =>
    intro k₂ s u t h1 h2
    obtain ⟨v, hsv, hvu⟩ := h1
    rw [Nat.succ_add]
    exact ⟨v, hsv, ih k₂ hvu h2⟩

private lemma worker_cycle {n : ℕ} (hn : 0 < n) (L : Fin n → Bool)
    (h0 : L ⟨0, hn⟩ = false) (i : Fin n) (hi0 : i ≠ ⟨0, hn⟩) (hiF : L i = false) :
    PathLength (prog n hn) 3 (false, L) (false, Function.update L i true) := by
  let L1 : Fin n → Bool := Function.update L ⟨0, hn⟩ true
  have hstep1 : Step (prog n hn) (false, L) (false, L1) := by
    refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · simp [prog, L1, h0]
    · intro j hj
      simp [L1, Function.update_of_ne hj]
  have hstep2 : Step (prog n hn) (false, L1) (true, L) := by
    refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · simp [prog, L1, h0]
    · intro j hj
      simp [L1, Function.update_of_ne hj]
  have hstep3 : Step (prog n hn) (true, L) (false, Function.update L i true) := by
    refine ⟨i, ?_, ?_⟩
    · simp [prog, hi0, hiF]
    · intro j hj
      simp [Function.update_of_ne hj]
  exact ⟨(false, L1), hstep1, (true, L), hstep2, (false, Function.update L i true), hstep3, rfl⟩

private lemma final_ctrl {n : ℕ} (hn : 0 < n) (L : Fin n → Bool)
    (h0 : L ⟨0, hn⟩ = false) :
    PathLength (prog n hn) 3 (false, L) (true, Function.update L ⟨0, hn⟩ true) := by
  let L1 : Fin n → Bool := Function.update L ⟨0, hn⟩ true
  have hstep1 : Step (prog n hn) (false, L) (false, L1) := by
    refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · simp [prog, L1, h0]
    · intro j hj
      simp [L1, Function.update_of_ne hj]
  have hstep2 : Step (prog n hn) (false, L1) (true, L) := by
    refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · simp [prog, L1, h0]
    · intro j hj
      simp [L1, Function.update_of_ne hj]
  have hstep3 : Step (prog n hn) (true, L) (true, L1) := by
    refine ⟨⟨0, hn⟩, ?_, ?_⟩
    · simp [prog, L1, h0]
    · intro j hj
      simp [L1, Function.update_of_ne hj]
  exact ⟨(false, L1), hstep1, (true, L), hstep2, (true, L1), hstep3, rfl⟩

private lemma reach_all_workers {n : ℕ} (hn : 0 < n) :
    ∀ m (L : Fin n → Bool),
      L ⟨0, hn⟩ = false →
      ((Finset.univ.erase ⟨0, hn⟩).filter (fun i => L i = false)).card = m →
      PathLength (prog n hn) (3 * m) (false, L)
        (false, fun j => if j = ⟨0, hn⟩ then false else true) := by
  intro m
  induction m with
  | zero =>
    intro L h0 hcard
    simp only [Nat.mul_zero]
    change (false, L) = (false, fun j => if j = ⟨0, hn⟩ then false else true)
    congr 1
    funext j
    by_cases hj : j = ⟨0, hn⟩
    · simp [hj, h0]
    · simp only [hj, ↓reduceIte]
      by_contra hne
      have hjF : L j = false := by cases hL : L j <;> simp_all
      have hmem : j ∈ (Finset.univ.erase ⟨0, hn⟩).filter (fun i => L i = false) := by
        simp [hj, hjF]
      rw [Finset.card_eq_zero.mp hcard] at hmem
      simp at hmem
  | succ m ih =>
    intro L h0 hcard
    have hne : ((Finset.univ.erase ⟨0, hn⟩).filter (fun i => L i = false)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    have hi_mem : i ∈ Finset.univ.erase ⟨0, hn⟩ := (Finset.mem_filter.mp hi).1
    have hi0 : i ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hi_mem
    have hiF : L i = false := (Finset.mem_filter.mp hi).2
    let L' := Function.update L i true
    have h0' : L' ⟨0, hn⟩ = false := by
      simp [L', Function.update_of_ne (Ne.symm hi0), h0]
    have hfilt : (Finset.univ.erase ⟨0, hn⟩).filter (fun j => L' j = false) =
        ((Finset.univ.erase ⟨0, hn⟩).filter (fun j => L j = false)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
      by_cases hji : j = i
      · subst hji
        simp [L']
      · simp [L', hji]
    have hcard' : ((Finset.univ.erase ⟨0, hn⟩).filter (fun j => L' j = false)).card = m := by
      rw [hfilt, Finset.card_erase_of_mem hi, hcard]
      omega
    have h1 := worker_cycle hn L h0 i hi0 hiF
    have h2 := ih L' h0' hcard'
    rw [show 3 * (m + 1) = 3 + 3 * m by omega]
    exact path_append 3 (3 * m) h1 h2

theorem OMA.solution : OMA.R_oeis_a290642_R1.H1 := by
  intro n hn
  let s : State n := (false, fun _ => false)
  let t : State n := (true, fun _ => true)
  refine ⟨prog n hn, s, t, ?_, ?_⟩
  · have hcard : ((Finset.univ.erase ⟨0, hn⟩).filter (fun (_ : Fin n) => false = false)).card = n - 1 := by
      simp
    have h1 := reach_all_workers hn (n - 1) (fun _ => false) rfl hcard
    have h2 := final_ctrl hn (fun j => if j = ⟨0, hn⟩ then false else true) (by simp)
    have ht_eq : Function.update (fun j : Fin n => if j = ⟨0, hn⟩ then false else true) ⟨0, hn⟩ true =
        fun _ => true := by
      funext j
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simp
      · simp [hj]
    rw [ht_eq] at h2
    have hpath := path_append (3 * (n - 1)) 3 h1 h2
    rw [show 3 * (n - 1) + 3 = 3 * n by omega] at hpath
    exact hpath
  · intro j hj
    have hpot := pot_path hn j s t hj
    have hs : pot hn s = 0 := by
      simp [pot, s, ctrlScore]
    have ht : pot hn t = 3 * n := by
      unfold pot
      have hsum : (∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (t.2 i).toNat) = n - 1 := by
        simp [t]
      rw [hsum]
      simp only [t, ctrlScore]
      omega
    omega
