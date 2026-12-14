import OMAReductions.R_oeis_a393032_R1

/-!
# Proof of `OMA.R_oeis_a393032_R1.H1` (`ways 2879 = 5`)

We show that `{L : List (ℕ × ℕ) | Rep 2879 L}` consists of the exact five lists:
* `[(1, 7), (2, 6), (4, 4), (13, 3), (19, 2)]`
* `[(1, 10), (2, 9), (3, 5), (6, 4), (7, 3), (22, 2)]`
* `[(2, 9), (3, 5), (5, 4), (7, 3), (34, 2)]`
* `[(2, 11), (3, 4), (5, 3), (25, 2)]`
* `[(3, 6), (5, 3), (45, 2)]`

Completeness is established by a structurally recursive bounded enumerator over exponents
descending from `11` down to `2` (verified in the Lean kernel by `rfl`, without `native_decide`).
-/

namespace OMA.Proof_oeis_a393032_R1_H1

open OMA.S_oeis_a393032 OMA.R_oeis_a393032_R1

private def L1 : List (ℕ × ℕ) := [(1, 7), (2, 6), (4, 4), (13, 3), (19, 2)]
private def L2 : List (ℕ × ℕ) := [(1, 10), (2, 9), (3, 5), (6, 4), (7, 3), (22, 2)]
private def L3 : List (ℕ × ℕ) := [(2, 9), (3, 5), (5, 4), (7, 3), (34, 2)]
private def L4 : List (ℕ × ℕ) := [(2, 11), (3, 4), (5, 3), (25, 2)]
private def L5 : List (ℕ × ℕ) := [(3, 6), (5, 3), (45, 2)]

private def GoodTail (minS maxX rem : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧
    (∀ a ∈ L, minS ≤ a.1 ∧ 2 ≤ a.2 ∧ a.2 ≤ maxX) ∧
    (L.map (fun a => a.1 ^ a.2)).sum = rem

/-- Structural binary search for an exact square root `s ∈ [lo, hi]` with `s * s = m`. -/
private def findSqrt (m : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, lo, _ => if lo * lo = m then some lo else none
  | d + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * mid < m then findSqrt m d (mid + 1) hi
    else findSqrt m d lo mid

private lemma findSqrt_complete (m : ℕ) :
    ∀ d lo hi s : ℕ, lo ≤ s → s ≤ hi → hi - lo < 2 ^ d → s * s = m →
      findSqrt m d lo hi = some s := by
  intro d
  induction d with
  | zero =>
    intro lo hi s hlo hhi hspan hsq
    have hpow : (2 : ℕ) ^ 0 = 1 := rfl
    have heq : lo = s := by omega
    subst heq
    simp [findSqrt, hsq]
  | succ d ih =>
    intro lo hi s hlo hhi hspan hsq
    dsimp [findSqrt]
    set mid := (lo + hi) / 2
    by_cases hlt : mid * mid < m
    · rw [if_pos hlt]
      have hms : mid < s := by
        by_contra hge
        have hle : s ≤ mid := by omega
        have : s * s ≤ mid * mid := Nat.mul_le_mul hle hle
        omega
      apply ih (mid + 1) hi s (by omega) hhi _ hsq
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    · rw [if_neg hlt]
      have hsm : s ≤ mid := by
        by_contra hgt
        have hltm : mid < s := by omega
        have : mid * mid < s * s := Nat.mul_lt_mul'' hltm hltm
        omega
      apply ih lo mid s hlo hsm _ hsq
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega

private def enumLoop (rem maxX s : ℕ) (rec : ℕ → ℕ → List (List (ℕ × ℕ))) :
    ℕ → List (List (ℕ × ℕ))
  | 0 => []
  | fuel + 1 =>
    if s ^ maxX ≤ rem then
      ((rec (rem - s ^ maxX) (s + 1)).map ((s, maxX) :: ·)) ++
        enumLoop rem maxX (s + 1) rec fuel
    else []

private lemma enumLoop_mem {rem maxX s : ℕ}
    (hle : s ^ maxX ≤ rem) {rec : ℕ → ℕ → List (List (ℕ × ℕ))}
    {t : List (ℕ × ℕ)} (ht : t ∈ rec (rem - s ^ maxX) (s + 1)) :
    ∀ (s0 fuel : ℕ), s0 ≤ s → s - s0 < fuel →
      (s, maxX) :: t ∈ enumLoop rem maxX s0 rec fuel := by
  intro s0 fuel hs0 hfuel
  induction fuel generalizing s0 with
  | zero => omega
  | succ fuel ih =>
    dsimp [enumLoop]
    have hsd : s0 ^ maxX ≤ s ^ maxX := Nat.pow_le_pow_left hs0 maxX
    rw [if_pos (le_trans hsd hle)]
    rcases eq_or_lt_of_le hs0 with rfl | hlt
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    · exact List.mem_append_right _ (ih (s0 + 1) (by omega) (by omega))

private def enumNoOne : ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _, _ => [[]]
  | _ + 1, _, 0 => []
  | _ + 1, _, 1 => []
  | rem + 1, minS, 2 =>
    match findSqrt (rem + 1) 12 minS (rem + 1) with
    | some s => [[(s, 2)]]
    | none => []
  | rem + 1, minS, k + 3 =>
    enumNoOne (rem + 1) minS (k + 2) ++
      enumLoop (rem + 1) (k + 3) minS (fun r m => enumNoOne r m (k + 2)) (rem + 2)

private lemma goodTail_cons {minS maxX rem s y : ℕ} {M : List (ℕ × ℕ)}
    (h : GoodTail minS maxX rem ((s, y) :: M)) :
    minS ≤ s ∧ 2 ≤ y ∧ y ≤ maxX ∧ s ^ y ≤ rem ∧
      GoodTail (s + 1) (y - 1) (rem - s ^ y) M := by
  rcases h with ⟨hpw, hmem, hsum⟩
  rw [List.pairwise_cons] at hpw
  rcases hpw with ⟨hmems, hpwM⟩
  have ha := hmem (s, y) (List.mem_cons_self ..)
  simp only [List.map_cons, List.sum_cons] at hsum
  have hle : s ^ y ≤ rem := by omega
  refine ⟨ha.1, ha.2.1, ha.2.2, hle, hpwM, fun b hb => ?_, by omega⟩
  have hbM := hmem b (List.mem_cons_of_mem _ hb)
  have hrel := hmems b hb
  omega

private lemma enumNoOne_complete :
    ∀ (maxX rem minS : ℕ) (L : List (ℕ × ℕ)),
      2 ≤ minS → rem ≤ 2879 → GoodTail minS maxX rem L → L ∈ enumNoOne rem minS maxX := by
  intro maxX
  induction maxX with
  | zero =>
    intro rem minS L hmin _ hgood
    cases rem with
    | zero =>
      cases L with
      | nil => exact List.mem_singleton.mpr rfl
      | cons a M =>
        obtain ⟨_, _, _, hle, _⟩ := goodTail_cons hgood
        have hpos : 0 < a.1 ^ a.2 := Nat.pow_pos (by omega)
        omega
    | succ r =>
      cases L with
      | nil =>
        rcases hgood with ⟨_, _, hsum⟩
        simp at hsum
      | cons a M =>
        obtain ⟨_, _, ha0, _, _⟩ := goodTail_cons hgood
        omega
  | succ maxX ih =>
    intro rem minS L hmin hrem hgood
    cases rem with
    | zero =>
      cases L with
      | nil => exact List.mem_singleton.mpr rfl
      | cons a M =>
        obtain ⟨hsa, _, _, hle, _⟩ := goodTail_cons hgood
        have hpos : 0 < a.1 ^ a.2 := Nat.pow_pos (by omega)
        omega
    | succ r =>
      cases L with
      | nil =>
        rcases hgood with ⟨_, _, hsum⟩
        simp at hsum
      | cons a M =>
        rcases a with ⟨s, y⟩
        obtain ⟨hs, hy2, hy_le, hle, hM⟩ := goodTail_cons hgood
        match maxX with
        | 0 => omega
        | 1 =>
          have hy_eq : y = 2 := by omega
          subst hy_eq
          cases M with
          | nil =>
            rcases hM with ⟨_, _, hsumM⟩
            simp only [List.map_nil, List.sum_nil] at hsumM
            have hsq : s * s = r + 1 := by
              have : s ^ 2 = r + 1 := by omega
              linarith [show s ^ 2 = s * s from sq s]
            have hs_le : s ≤ r + 1 := by nlinarith
            have hfs : findSqrt (r + 1) 12 minS (r + 1) = some s :=
              findSqrt_complete (r + 1) 12 minS (r + 1) s hs hs_le (by omega) hsq
            dsimp [enumNoOne]
            rw [hfs, List.mem_singleton]
          | cons b M' =>
            have hb := hM.2.1 b (List.mem_cons_self ..)
            omega
        | k + 2 =>
          dsimp [enumNoOne]
          rcases Nat.lt_or_eq_of_le hy_le with hlt | heq
          · refine List.mem_append_left _ (ih (r + 1) minS ((s, y) :: M) hmin hrem ?_)
            rcases hgood with ⟨hpw, hmem, hsum⟩
            refine ⟨hpw, fun b hb => ?_, hsum⟩
            rcases List.mem_cons.mp hb with rfl | hbM
            · exact ⟨hs, hy2, by omega⟩
            · have := hmem b (List.mem_cons_of_mem _ hbM)
              have hrel := (List.pairwise_cons.mp hpw).1 b hbM
              exact ⟨this.1, this.2.1, by omega⟩
          · subst heq
            refine List.mem_append_right _ ?_
            have hM_in : M ∈ enumNoOne (r + 1 - s ^ (k + 3)) (s + 1) (k + 2) := by
              apply ih _ _ M (by omega) (by omega)
              simpa only [Nat.add_sub_cancel] using hM
            have hs_le_r : s ≤ r + 1 :=
              le_trans (Nat.le_self_pow (by omega : k + 3 ≠ 0) s) hle
            exact enumLoop_mem hle hM_in minS (r + 2) hs (by omega)

private lemma tail_exp_le_eleven {L : List (ℕ × ℕ)} (hmin : ∀ a ∈ L, 2 ≤ a.1)
    (hsum : (L.map (fun a => a.1 ^ a.2)).sum ≤ 2879) :
    ∀ a ∈ L, a.2 ≤ 11 := by
  intro a ha
  have hs : 2 ≤ a.1 := hmin a ha
  have hmem_pow : a.1 ^ a.2 ∈ L.map (fun b => b.1 ^ b.2) := List.mem_map.mpr ⟨a, ha, rfl⟩
  have hle_sum : a.1 ^ a.2 ≤ (L.map (fun b => b.1 ^ b.2)).sum := List.le_sum_of_mem hmem_pow
  have h2pow : 2 ^ a.2 ≤ a.1 ^ a.2 := Nat.pow_le_pow_left hs a.2
  by_contra hgt
  have h12 : 12 ≤ a.2 := by omega
  have hpow12 : 2 ^ 12 ≤ 2 ^ a.2 := Nat.pow_le_pow_right (by omega) h12
  omega

private lemma enum_2879_eq :
    enumNoOne 2879 2 11 = [L5, L3, L4] := by
  rfl

private lemma enum_2878_eq :
    enumNoOne 2878 2 11 = [
      [(2, 6), (4, 4), (13, 3), (19, 2)],
      [(2, 9), (3, 5), (6, 4), (7, 3), (22, 2)]
    ] := by
  rfl

private lemma rep_2879_iff (L : List (ℕ × ℕ)) :
    Rep 2879 L ↔ L = L1 ∨ L = L2 ∨ L = L3 ∨ L = L4 ∨ L = L5 := by
  constructor
  · rintro ⟨hne, hpw, hpos, hsum, hsingle, hcons⟩
    cases L with
    | nil => exact (hne rfl).elim
    | cons a M =>
      rcases a with ⟨s, x⟩
      have hsa : 0 < s ∧ 1 < x := hpos (s, x) (List.mem_cons_self ..)
      by_cases hs1 : s = 1
      · subst hs1
        cases M with
        | nil =>
          have hx2 := hsingle x rfl
          subst hx2
          simp at hsum
        | cons b M' =>
          have hx := hcons x b M' rfl
          have hpw_cons := List.pairwise_cons.mp hpw
          have h1b : 1 < b.1 := (hpw_cons.1 b (List.mem_cons_self ..)).1
          have hminM : ∀ c ∈ b :: M', 2 ≤ c.1 := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc'
            · omega
            · have hbc := (List.pairwise_cons.mp hpw_cons.2).1 c hc'
              omega
          have hsumM : ((b :: M').map (fun a => a.1 ^ a.2)).sum = 2878 := by
            simp only [List.map_cons, List.sum_cons, one_pow] at hsum ⊢
            omega
          have hexpM : ∀ c ∈ b :: M', c.2 ≤ 11 :=
            tail_exp_le_eleven hminM (by omega)
          have hGoodM : GoodTail 2 11 2878 (b :: M') := by
            refine ⟨hpw_cons.2, fun c hc => ?_, hsumM⟩
            exact ⟨hminM c hc, (hpos c (List.mem_cons_of_mem _ hc)).2, hexpM c hc⟩
          have hMem := enumNoOne_complete 11 2878 2 (b :: M') (by omega) (by omega) hGoodM
          rw [enum_2878_eq] at hMem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
          rcases hMem with hM1 | hM2
          · left
            have hb : b = (2, 6) := (List.cons.inj hM1).1
            rw [hM1, hx, hb]
            rfl
          · right; left
            have hb : b = (2, 9) := (List.cons.inj hM2).1
            rw [hM2, hx, hb]
            rfl
      · have hminL : ∀ c ∈ (s, x) :: M, 2 ≤ c.1 := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hcM
          · omega
          · have hrel := (List.pairwise_cons.mp hpw).1 c hcM
            omega
        have hexpL : ∀ c ∈ (s, x) :: M, c.2 ≤ 11 :=
          tail_exp_le_eleven hminL hsum.le
        have hGoodL : GoodTail 2 11 2879 ((s, x) :: M) := by
          refine ⟨hpw, fun c hc => ?_, hsum⟩
          exact ⟨hminL c hc, (hpos c hc).2, hexpL c hc⟩
        have hMem := enumNoOne_complete 11 2879 2 ((s, x) :: M) (by omega) (by omega) hGoodL
        rw [enum_2879_eq] at hMem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨by decide, by decide, by decide, by norm_num [L1], (fun _ h => by cases h), ?_⟩
      intro _ _ _ h; cases h; rfl
    · refine ⟨by decide, by decide, by decide, by norm_num [L2], (fun _ h => by cases h), ?_⟩
      intro _ _ _ h; cases h; rfl
    · refine ⟨by decide, by decide, by decide, by norm_num [L3], (fun _ h => by cases h), ?_⟩
      intro _ _ _ h; cases h
    · refine ⟨by decide, by decide, by decide, by norm_num [L4], (fun _ h => by cases h), ?_⟩
      intro _ _ _ h; cases h
    · refine ⟨by decide, by decide, by decide, by norm_num [L5], (fun _ h => by cases h), ?_⟩
      intro _ _ _ h; cases h

private theorem h1_proof : H1 := by
  dsimp [H1, ways]
  have hset : {L : List (ℕ × ℕ) | Rep 2879 L} = ({L1, L2, L3, L4, L5} : Finset (List (ℕ × ℕ))) := by
    ext L
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact rep_2879_iff L
  rw [hset, Set.ncard_coe_finset]
  decide

end OMA.Proof_oeis_a393032_R1_H1

theorem OMA.solution : OMA.R_oeis_a393032_R1.H1 :=
  OMA.Proof_oeis_a393032_R1_H1.h1_proof
