import OMAStatements.S_mo_349856
import Mathlib

-- Problem: mo-349856
-- Upstream: https://mathoverflow.net/questions/349856
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H349856
open OMA.S_mo_349856

theorem ws_shift (l : List Nat) : ∀ s, weightedSum (s+1) l = weightedSum s l + listSum l := by
  induction l with
  | nil => intro s; rfl
  | cons a r ih =>
    intro s
    simp only [weightedSum, listSum, ih (s+1), Nat.succ_mul]
    omega

theorem age_eq (n : Nat) (l : List Nat) : ∀ o, ageDoubleAux n o l = n * weightedSum o l := by
  induction l with
  | nil => intro o; simp [ageDoubleAux, weightedSum]
  | cons a r ih => intro o; simp only [ageDoubleAux, weightedSum, ih (o+1), Nat.mul_add]

theorem ws_zero_nil (L : List Nat) : ∀ s, 1 ≤ s → weightedSum s L = 0 →
    (∀ x, L.getLast? = some x → x ≠ 0) → L = [] := by
  induction L with
  | nil => intros; rfl
  | cons a r ih =>
    intro s hs hz hl
    simp only [weightedSum] at hz
    cases r with
    | nil =>
      have ha := hl a rfl
      have : s * a = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h | h <;> omega
    | cons b r' =>
      have h2 := ih (s+1) (by omega) (by omega) (fun x hx => hl x (by simpa [List.getLast?_cons_cons] using hx))
      exact absurd h2 (List.cons_ne_nil _ _)

theorem fock_last {b : Nat} (x : FockMonomial b) :
    ∀ y, (x.rows.map (finSum b)).getLast? = some y → y ≠ 0 := by
  intro y hy
  rw [List.getLast?_map] at hy
  cases hget : x.rows.getLast? with
  | none => rw [hget] at hy; exact nomatch hy
  | some v => rw [hget] at hy; cases hy; exact x.noTrail v hget

theorem cp_pos (l : List Nat) : ∀ s, 1 ≤ s → 0 < centralizerProd s l := by
  have hf : ∀ m, 0 < natFact m := by
    intro m; induction m with
    | zero => exact Nat.zero_lt_one
    | succ m ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  induction l with
  | nil => intros; exact Nat.zero_lt_one
  | cons a r ih =>
    intro s hs
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hs) (hf a)) (ih (s+1) (by omega))

theorem ws_rep (j : Nat) : ∀ s, weightedSum s (List.replicate j 0 ++ [1]) = s + j := by
  induction j with
  | zero => intro s; simp [weightedSum]
  | succ j ih => intro s; simp only [List.replicate_succ, List.cons_append, weightedSum, ih]; omega

theorem ls_rep (j : Nat) : listSum (List.replicate j 0 ++ [1]) = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [List.replicate_succ, List.cons_append, listSum, ih]

theorem cp_rep (j : Nat) : ∀ s, centralizerProd s (List.replicate j 0 ++ [1]) = s + j := by
  induction j with
  | zero => intro s; simp [centralizerProd, natFact]
  | succ j ih => intro s; simp only [List.replicate_succ, List.cons_append, centralizerProd, ih, Nat.pow_zero, natFact]; omega

theorem sd0 (b : Nat) : symDim b 0 = 1 := by cases b <;> simp [symDim]

theorem sdS (b m : Nat) : symDim (b+1) (m+1) = symDim b (m+1) + symDim (b+1) m := by simp [symDim]

theorem sd1 (b : Nat) : symDim b 1 = b := by
  induction b with
  | zero => simp [symDim]
  | succ b ih => rw [sdS, ih, sd0]

theorem sd2 (b : Nat) : 2 * symDim b 2 = b * (b + 1) := by
  induction b with
  | zero => simp [symDim]
  | succ b ih =>
    rw [sdS, sd1]
    simp only [Nat.reduceAdd, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
    omega

theorem sd3 (b : Nat) : 6 * symDim b 3 = b * (b + 1) * (b + 2) := by
  induction b with
  | zero => simp [symDim]
  | succ b ih =>
    have h2 := sd2 (b+1)
    rw [sdS]
    simp only [Nat.reduceAdd, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_assoc] at *
    omega

theorem fs_e (c : Nat) (b : Nat) : finSum b (fun i => if i.val = 0 then c else 0) = if 0 < b then c else 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [finSum]
    rw [ih]
    cases b with
    | zero => simp
    | succ b => simp

theorem fs_z (b : Nat) : finSum b (fun _ => 0) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [finSum]; rw [ih]

theorem exists_fock (b k d : Nat) (hb : 1 ≤ b) (hk : 1 ≤ k) (hkd : k ≤ d) :
    ∃ x : FockMonomial b, x.order = k ∧ x.tDegree = d := by
  have he : ∀ c, finSum b (fun i => if i.val = 0 then c else 0) = c := by
    intro c; rw [fs_e]; simp; omega
  by_cases h : d = k
  · subst h
    refine ⟨⟨[fun i => if i.val = 0 then d else 0], ?_⟩, ?_, ?_⟩
    · intro last hl
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl; rw [he]; omega
    · simp [FockMonomial.order, listSum, he]
    · simp [FockMonomial.tDegree, weightedSum, he]
  · refine ⟨⟨([fun i => if i.val = 0 then k - 1 else 0] ++ List.replicate (d-k-1) (fun _ => 0)) ++
        [fun i => if i.val = 0 then 1 else 0], ?_⟩, ?_, ?_⟩
    · intro last hl
      rw [List.getLast?_concat] at hl
      cases hl; rw [he]; omega
    · simp only [FockMonomial.order, List.map_append, List.map_replicate, List.map_cons, List.map_nil, he, fs_z,
        List.cons_append, List.nil_append]
      rw [listSum, ls_rep]
      omega
    · simp only [FockMonomial.tDegree, List.map_append, List.map_replicate, List.map_cons, List.map_nil, he, fs_z,
        List.cons_append, List.nil_append, weightedSum, Nat.reduceAdd, ws_rep]
      omega

theorem cohom_eq {b : Nat} (y : OrbBasisElem b) : y.cohom.map (finSum b) = y.sector.mults := by
  apply List.ext_getElem
  · simp [y.hlen]
  · intro i h1 h2
    simp only [List.getElem_map]
    exact y.hdeg i (by simpa using h1)

end OMA.H349856

open OMA.S_mo_349856 OMA.H349856 in
theorem OMA.solution : type_of% @OMA.S_mo_349856.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro b x
    exact ⟨by cases x; rfl, rfl, rfl⟩
  · intro b y
    have hm := cohom_eq y
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨⟨mults, nt⟩, cohom, hlen, hdeg⟩ := y
      simp only at hm
      subst hm
      rfl
    · simp only [FockMonomial.tDegree, orbToFock, CycleProfile.symDeg, hm]
    · simp only [FockMonomial.order, orbToFock, CycleProfile.numCycles, hm]
  · intro b
    have h2 := sd2 b
    have h3 := sd3 b
    simp only [sectorDim, sd0, sd1, Nat.mul_one, Nat.one_mul, true_and]
    refine ⟨?_, ?_⟩
    · simp only [Nat.mul_add, Nat.add_mul] at *; omega
    · simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at *; omega
  · intro lam; exact cp_pos _ 1 (Nat.le_refl 1)
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [CycleProfile.symDeg, singleCycleProfile, ws_rep]; omega
    · simp only [CycleProfile.numCycles, singleCycleProfile, ls_rep]
    · simp only [CycleProfile.centralizerOrder, singleCycleProfile, cp_rep]; omega
    · intro n; simp only [CycleProfile.ageDouble, singleCycleProfile, age_eq, ws_rep]; congr 1; omega
  · intro m hm
    simp [CycleProfile.symDeg, CycleProfile.numCycles, CycleProfile.centralizerOrder, untwistedProfile,
      weightedSum, listSum, centralizerProd]
  · intro n lam
    simp only [CycleProfile.ageDouble, CycleProfile.symDeg, CycleProfile.numCycles, age_eq, ws_shift]
    congr 1; omega
  · intro n hn lam
    simp only [CycleProfile.ageDouble, CycleProfile.symDeg, CycleProfile.numCycles, age_eq, ws_shift]
    constructor
    · intro h
      rcases Nat.mul_eq_zero.mp h with h | h <;> omega
    · intro h
      have : weightedSum 0 lam.mults = 0 := by omega
      rw [this, Nat.mul_zero]
  · intro b d hb
    have hx : ∃ x : FockMonomial b, x.tDegree = d := by
      by_cases hd : d = 0
      · exact ⟨fockEmpty b, by subst hd; rfl⟩
      · obtain ⟨x, _, hx⟩ := exists_fock b 1 d hb (Nat.le_refl 1) (by omega)
        exact ⟨x, hx⟩
    obtain ⟨x, hx⟩ := hx
    refine ⟨fun m => ⟨fun _ => m, x⟩, fun m => hx, ?_⟩
    intro m1 m2 h
    exact congrArg (fun z => z.zeroExp ⟨0, hb⟩) h
  · intro b x hx
    have := ws_zero_nil _ 1 (Nat.le_refl 1) hx (fock_last x)
    cases x with
    | mk rows nt =>
      cases rows with
      | nil => rfl
      | cons a r => exact absurd this (List.cons_ne_nil _ _)
  · intro b x
    have hs := ws_shift (x.rows.map (finSum b)) 0
    simp only [FockMonomial.order, FockMonomial.tDegree, hs]
    refine ⟨by omega, ?_⟩
    constructor
    · intro h
      have hz : weightedSum 0 (x.rows.map (finSum b)) = 0 := by omega
      have hl := fock_last x
      cases hr : x.rows with
      | nil => simp
      | cons a r =>
        rw [hr] at hz hl
        simp only [List.map_cons, weightedSum, Nat.zero_mul, Nat.zero_add] at hz
        have := ws_zero_nil _ 1 (Nat.le_refl 1) hz (fun y hy => hl y (by
          cases r with
          | nil => exact nomatch hy
          | cons c r' => simp only [List.map_cons, List.getLast?_cons_cons] at hy ⊢; exact hy))
        simp at this
        simp [this]
    · intro h
      cases hr : x.rows with
      | nil => simp [listSum, weightedSum]
      | cons a r =>
        rw [hr] at h
        cases r with
        | nil => simp [listSum, weightedSum]
        | cons c r' => simp at h
  · intro b k d hb hk hkd
    exact exists_fock b k d hb hk hkd
